import Feijoa.CLI.Check

/-!
# Pure Unified Import Resolution & Specification Theorems (`Feijoa/CLI/Import.lean`)

Single pure import-resolution algorithm shared by batch (`Main.lean`), the LSP server
(`Feijoa/LSP/IO.lean`), and the agent-tool `feijoa resolve` CLI (Issue #30):

- `candidatePathsIn dir mp`: canonical lookup order `dir/A/B.fj`, `dir/B.fj`, `dir/A.B.fj`.
- `isOfferFor headerOf mp entry`: an existing file offers `mp` iff its header names `mp`
  or cannot be read (`none`).
- `dirOffer candidates headerOf files dir mp`: first candidate under `dir` that exists and
  offers `mp`.
- `resolveImport candidates headerOf roots fallbackDir? files mp`:
  1. Collects offers from every `r ∈ roots` and deduplicates by `realPath`.
  2. One unique real path → `.offered path entry`.
  3. Two distinct real paths → `.ambiguous mp first second` (`AMBIGUOUS_MODULE`).
  4. Zero root offers → consults `fallbackDir?` the same way; if still none, returns the
     first existing candidate (`.nonOfferFallback path entry`, so the checker reports
     `MODULE_NAME_MISMATCH`) or `.missing`.

All four specification theorems (`dirOffer_spec`, `resolveImport_ambiguous_iff`,
`resolveImport_root_order_indep`, `resolveImport_fallback_only_when_no_root_offers`) are
proved polymorphically over `(Dir Path RealPath Mod : Type)` strictly within
`[propext, Quot.sound]` (zero `Classical.choice`, zero `IO`, zero `partial`).
-/

namespace Feijoa.CLI

/-! ## 1. Pure Data Structures & Candidate Paths -/

/-- A file found at a candidate path: its canonical `realPath` (after symlink resolution)
    and its readable content (`none` when reading failed). -/
structure FileEntry (RealPath : Type) where
  realPath : RealPath
  content? : Option String
  deriving DecidableEq, Repr

/-- Pure outcome of resolving one imported module `mod`. -/
inductive ResolveImportResult (Path RealPath Mod : Type) where
  | offered (path : Path) (entry : FileEntry RealPath)
  | nonOfferFallback (path : Path) (entry : FileEntry RealPath)
  | missing
  | ambiguous (mod : Mod) (first second : Path × FileEntry RealPath)
  deriving DecidableEq, Repr

/-- The paths at which an import of module `mp` is looked up under `dir`, in canonical order:
    `dir/A/B.fj`, `dir/B.fj`, `dir/A.B.fj`. Shared by batch (`Main.lean`), `feijoa lsp`, and
    `feijoa resolve`. -/
def candidatePathsIn (dir : System.FilePath) (mp : ModulePath) : List System.FilePath :=
  match (mp.splitOn ".").reverse with
  | [] => []
  | last :: revInit =>
      [(revInit.reverse.foldl (fun p seg => p / seg) dir) / s!"{last}.fj",
       dir / s!"{last}.fj", dir / s!"{mp}.fj"]

/-! ## 2. Pure Unified Import Resolution (`resolveImport`) -/

/-- An existing file offers module `mp` iff its header names `mp` or cannot be read (`none`).
    A file whose header names a different module is not an offer. -/
def isOfferFor {RealPath Mod : Type} [DecidableEq Mod]
    (headerOf : String → Option Mod) (mp : Mod) (e : FileEntry RealPath) : Bool :=
  match e.content?.bind headerOf with
  | some h => decide (h = mp)
  | none => true

/-- First candidate path in `cs` that exists in `files` and offers `mp`. -/
def firstOfferIn {Path RealPath Mod : Type} [DecidableEq Mod]
    (headerOf : String → Option Mod)
    (files : Path → Option (FileEntry RealPath)) (mp : Mod) :
    List Path → Option (Path × FileEntry RealPath)
  | [] => none
  | p :: ps =>
      match files p with
      | some e => if isOfferFor headerOf mp e then some (p, e) else firstOfferIn headerOf files mp ps
      | none => firstOfferIn headerOf files mp ps

/-- The file `dir` offers for module `mp`: its first existing candidate path whose header
    names `mp` or cannot be read. -/
def dirOffer {Dir Path RealPath Mod : Type} [DecidableEq Mod]
    (candidates : Dir → Mod → List Path)
    (headerOf : String → Option Mod)
    (files : Path → Option (FileEntry RealPath))
    (dir : Dir) (mp : Mod) : Option (Path × FileEntry RealPath) :=
  firstOfferIn headerOf files mp (candidates dir mp)

/-- Deduplicate candidate offers by `realPath`, preserving first occurrence order. -/
def dedupOffersByRealPathAux {Path RealPath : Type} [DecidableEq RealPath]
    (acc : List (Path × FileEntry RealPath)) :
    List (Path × FileEntry RealPath) → List (Path × FileEntry RealPath)
  | [] => acc
  | o :: os =>
      if acc.any (fun a => decide (a.2.realPath = o.2.realPath)) then
        dedupOffersByRealPathAux acc os
      else
        dedupOffersByRealPathAux (acc ++ [o]) os

/-- Deduplicate candidate offers by `realPath`. -/
def collectDistinctOffers {Path RealPath : Type} [DecidableEq RealPath]
    (offers : List (Path × FileEntry RealPath)) : List (Path × FileEntry RealPath) :=
  dedupOffersByRealPathAux [] offers

/-- First candidate path in `cs` that exists in `files` (regardless of its module header). -/
def firstExisting {Path RealPath : Type}
    (files : Path → Option (FileEntry RealPath)) :
    List Path → Option (Path × FileEntry RealPath)
  | [] => none
  | p :: ps =>
      match files p with
      | some e => some (p, e)
      | none => firstExisting files ps

/-- Unified pure import resolver for batch (`Main.lean`), `feijoa lsp`, and `feijoa resolve`. -/
def resolveImport {Dir Path RealPath Mod : Type} [DecidableEq RealPath] [DecidableEq Mod]
    (candidates : Dir → Mod → List Path)
    (headerOf : String → Option Mod)
    (roots : List Dir)
    (fallbackDir? : Option Dir)
    (files : Path → Option (FileEntry RealPath))
    (mp : Mod) : ResolveImportResult Path RealPath Mod :=
  let rawOffers := roots.filterMap (fun r => dirOffer candidates headerOf files r mp)
  match collectDistinctOffers rawOffers with
  | [(p, e)] => .offered p e
  | o1 :: o2 :: _ => .ambiguous mp o1 o2
  | [] =>
      match fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
      | some (p, e) => .offered p e
      | none =>
          let searchDirs := match fallbackDir? with | some fb => roots ++ [fb] | none => roots
          let allCands := searchDirs.foldr (fun d acc => candidates d mp ++ acc) []
          match firstExisting files allCands with
          | some (p, e) => .nonOfferFallback p e
          | none => .missing

/-! ## 3. Specification Proofs (Strictly `[propext, Quot.sound]`) -/

private theorem isOfferFor_eq_true_iff {RealPath Mod : Type} [DecidableEq Mod]
    (headerOf : String → Option Mod) (mp : Mod) (e : FileEntry RealPath) :
    isOfferFor headerOf mp e = true ↔
      (e.content?.bind headerOf = some mp ∨ e.content?.bind headerOf = none) := by
  unfold isOfferFor
  cases h : e.content?.bind headerOf with
  | none => simp
  | some hMod => simp [decide_eq_true_eq]

private theorem isOfferFor_eq_false_iff {RealPath Mod : Type} [DecidableEq Mod]
    (headerOf : String → Option Mod) (mp : Mod) (e : FileEntry RealPath) :
    isOfferFor headerOf mp e = false ↔ ∃ hMod, e.content?.bind headerOf = some hMod ∧ hMod ≠ mp := by
  unfold isOfferFor
  cases h : e.content?.bind headerOf with
  | none => simp
  | some hMod => simp [decide_eq_false_iff_not]

private theorem firstOfferIn_spec {Path RealPath Mod : Type} [DecidableEq Mod]
    (headerOf : String → Option Mod)
    (files : Path → Option (FileEntry RealPath)) (mp : Mod)
    (cs : List Path) (p : Path) (e : FileEntry RealPath) :
    firstOfferIn headerOf files mp cs = some (p, e) ↔
      ∃ pre suf, cs = pre ++ p :: suf ∧
        files p = some e ∧
        (e.content?.bind headerOf = some mp ∨ e.content?.bind headerOf = none) ∧
        (∀ q ∈ pre, files q = none ∨
          ∃ e' hMod, files q = some e' ∧ e'.content?.bind headerOf = some hMod ∧ hMod ≠ mp) := by
  induction cs with
  | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨pre, suf, hEq, _⟩; cases pre <;> cases hEq
  | cons c rest ih =>
      constructor
      · intro h
        unfold firstOfferIn at h
        cases hf : files c with
        | none =>
            rw [hf] at h
            dsimp only at h
            obtain ⟨pre, suf, hEq, hfp, hoff, hpre⟩ := ih.mp h
            refine ⟨c :: pre, suf, by simp [hEq], hfp, hoff, ?_⟩
            intro q hq
            cases hq with
            | head => exact Or.inl hf
            | tail _ hq' => exact hpre q hq'
        | some ec =>
            rw [hf] at h
            dsimp only at h
            cases ho : isOfferFor headerOf mp ec with
            | true =>
                rw [ho] at h
                simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact ⟨[], rest, rfl, hf, (isOfferFor_eq_true_iff headerOf mp ec).mp ho, fun _ hq => by cases hq⟩
            | false =>
                rw [ho] at h
                simp only [Bool.false_eq_true, ite_false] at h
                obtain ⟨pre, suf, hEq, hfp, hoff, hpre⟩ := ih.mp h
                obtain ⟨hMod, hH, hNe⟩ := (isOfferFor_eq_false_iff headerOf mp ec).mp ho
                refine ⟨c :: pre, suf, by simp [hEq], hfp, hoff, ?_⟩
                intro q hq
                cases hq with
                | head => exact Or.inr ⟨ec, hMod, hf, hH, hNe⟩
                | tail _ hq' => exact hpre q hq'
      · rintro ⟨pre, suf, hEq, hfp, hoff, hpre⟩
        cases pre with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at hEq
            rcases hEq with ⟨rfl, rfl⟩
            unfold firstOfferIn
            rw [hfp]
            dsimp only
            rw [(isOfferFor_eq_true_iff headerOf mp e).mpr hoff]
            rfl
        | cons c' pre' =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            rcases hEq with ⟨rfl, hrest⟩
            unfold firstOfferIn
            have hc := hpre c (List.Mem.head _)
            have hTail : firstOfferIn headerOf files mp rest = some (p, e) :=
              ih.mpr ⟨pre', suf, hrest, hfp, hoff, fun q hq => hpre q (List.Mem.tail _ hq)⟩
            rcases hc with hnone | ⟨ec, hMod, hf, hH, hNe⟩
            · rw [hnone]; exact hTail
            · rw [hf]
              dsimp only
              rw [(isOfferFor_eq_false_iff headerOf mp ec).mpr ⟨hMod, hH, hNe⟩]
              exact hTail

/-- **Theorem 1 (Offer specification):**
    `dirOffer candidates headerOf files dir mp = some (p, e)` if and only if `p` is the first
    candidate in `candidates dir mp` that exists in `files` and whose header either names `mp`
    or cannot be read (`none`), with every earlier candidate either absent or naming another
    module (`hMod ≠ mp`). -/
theorem dirOffer_spec {Dir Path RealPath Mod : Type} [DecidableEq Mod]
    (candidates : Dir → Mod → List Path)
    (headerOf : String → Option Mod)
    (files : Path → Option (FileEntry RealPath))
    (dir : Dir) (mp : Mod) (p : Path) (e : FileEntry RealPath) :
    dirOffer candidates headerOf files dir mp = some (p, e) ↔
      ∃ pre suf, candidates dir mp = pre ++ p :: suf ∧
        files p = some e ∧
        (e.content?.bind headerOf = some mp ∨ e.content?.bind headerOf = none) ∧
        (∀ q ∈ pre, files q = none ∨
          ∃ e' hMod, files q = some e' ∧ e'.content?.bind headerOf = some hMod ∧ hMod ≠ mp) :=
  firstOfferIn_spec headerOf files mp (candidates dir mp) p e

private theorem dedupOffersByRealPathAux_mem_realPath {Path RealPath : Type} [DecidableEq RealPath]
    (acc os : List (Path × FileEntry RealPath)) (rp : RealPath) :
    (∃ o ∈ dedupOffersByRealPathAux acc os, o.2.realPath = rp) ↔
      (∃ o ∈ acc, o.2.realPath = rp) ∨ (∃ o ∈ os, o.2.realPath = rp) := by
  induction os generalizing acc with
  | nil =>
      simp [dedupOffersByRealPathAux]
  | cons x xs ih =>
      unfold dedupOffersByRealPathAux
      cases hIn : acc.any (fun a => decide (a.2.realPath = x.2.realPath)) with
      | true =>
          simp only [↓reduceIte, ih]
          constructor
          · rintro (h | ⟨o, ho, hrp⟩)
            · exact Or.inl h
            · exact Or.inr ⟨o, List.Mem.tail _ ho, hrp⟩
          · rintro (h | ⟨o, ho, hrp⟩)
            · exact Or.inl h
            · cases ho with
              | head =>
                  rw [List.any_eq_true] at hIn
                  obtain ⟨a, ha, hEq⟩ := hIn
                  rw [decide_eq_true_eq] at hEq
                  exact Or.inl ⟨a, ha, hEq.trans hrp⟩
              | tail _ ho' => exact Or.inr ⟨o, ho', hrp⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ih]
          constructor
          · rintro (⟨o, ho, hrp⟩ | ⟨o, ho, hrp⟩)
            · rw [List.mem_append] at ho
              rcases ho with ho | ho
              · exact Or.inl ⟨o, ho, hrp⟩
              · simp only [List.mem_singleton] at ho
                subst ho
                exact Or.inr ⟨o, List.Mem.head _, hrp⟩
            · exact Or.inr ⟨o, List.Mem.tail _ ho, hrp⟩
          · rintro (⟨o, ho, hrp⟩ | ⟨o, ho, hrp⟩)
            · exact Or.inl ⟨o, List.mem_append_left _ ho, hrp⟩
            · cases ho with
              | head => exact Or.inl ⟨x, List.mem_append_right _ (List.Mem.head _), hrp⟩
              | tail _ ho' => exact Or.inr ⟨o, ho', hrp⟩

private theorem dedupOffersByRealPathAux_subset {Path RealPath : Type} [DecidableEq RealPath]
    (acc os : List (Path × FileEntry RealPath)) :
    ∀ o ∈ dedupOffersByRealPathAux acc os, o ∈ acc ∨ o ∈ os := by
  induction os generalizing acc with
  | nil => intro o ho; exact Or.inl ho
  | cons x xs ih =>
      intro o ho
      unfold dedupOffersByRealPathAux at ho
      cases hIn : acc.any (fun a => decide (a.2.realPath = x.2.realPath)) with
      | true =>
          rw [hIn] at ho
          simp only [↓reduceIte] at ho
          rcases ih acc o ho with h | h
          · exact Or.inl h
          · exact Or.inr (List.Mem.tail _ h)
      | false =>
          rw [hIn] at ho
          simp only [Bool.false_eq_true, ↓reduceIte] at ho
          rcases ih (acc ++ [x]) o ho with h | h
          · rw [List.mem_append] at h
            rcases h with h | h
            · exact Or.inl h
            · simp only [List.mem_singleton] at h; subst h; exact Or.inr (List.Mem.head _)
          · exact Or.inr (List.Mem.tail _ h)

private theorem dedupOffersByRealPathAux_pairwise_ne {Path RealPath : Type} [DecidableEq RealPath]
    (acc os : List (Path × FileEntry RealPath))
    (hAcc : acc.Pairwise (fun a b => a.2.realPath ≠ b.2.realPath)) :
    (dedupOffersByRealPathAux acc os).Pairwise (fun a b => a.2.realPath ≠ b.2.realPath) := by
  induction os generalizing acc with
  | nil => exact hAcc
  | cons x xs ih =>
      unfold dedupOffersByRealPathAux
      cases hIn : acc.any (fun a => decide (a.2.realPath = x.2.realPath)) with
      | true =>
          simp only [↓reduceIte]; exact ih acc hAcc
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply ih
          rw [List.pairwise_append]
          refine ⟨hAcc, List.pairwise_singleton _ _, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb
          rw [hb]
          intro hEq
          have hTrue : acc.any (fun a => decide (a.2.realPath = x.2.realPath)) = true :=
            List.any_eq_true.mpr ⟨a, ha, decide_eq_true hEq⟩
          rw [hIn] at hTrue
          cases hTrue

private theorem collectDistinctOffers_mem_realPath {Path RealPath : Type} [DecidableEq RealPath]
    (os : List (Path × FileEntry RealPath)) (rp : RealPath) :
    (∃ o ∈ collectDistinctOffers os, o.2.realPath = rp) ↔ (∃ o ∈ os, o.2.realPath = rp) := by
  unfold collectDistinctOffers
  rw [dedupOffersByRealPathAux_mem_realPath]
  simp

private theorem collectDistinctOffers_subset {Path RealPath : Type} [DecidableEq RealPath]
    (os : List (Path × FileEntry RealPath)) :
    ∀ o ∈ collectDistinctOffers os, o ∈ os := by
  intro o ho
  rcases dedupOffersByRealPathAux_subset [] os o ho with h | h
  · cases h
  · exact h

private theorem collectDistinctOffers_pairwise_ne {Path RealPath : Type} [DecidableEq RealPath]
    (os : List (Path × FileEntry RealPath)) :
    (collectDistinctOffers os).Pairwise (fun a b => a.2.realPath ≠ b.2.realPath) :=
  dedupOffersByRealPathAux_pairwise_ne [] os List.Pairwise.nil

private theorem collectDistinctOffers_nil_iff {Path RealPath : Type} [DecidableEq RealPath]
    (os : List (Path × FileEntry RealPath)) :
    collectDistinctOffers os = [] ↔ os = [] := by
  constructor
  · intro h
    cases os with
    | nil => rfl
    | cons x xs =>
        have hx : ∃ o ∈ collectDistinctOffers (x :: xs), o.2.realPath = x.2.realPath :=
          (collectDistinctOffers_mem_realPath _ _).mpr ⟨x, List.Mem.head _, rfl⟩
        rw [h] at hx
        obtain ⟨_, hm, _⟩ := hx
        cases hm
  · intro h; subst h; rfl

private theorem collectDistinctOffers_ge_two_iff {Path RealPath : Type} [DecidableEq RealPath]
    (os : List (Path × FileEntry RealPath)) :
    (∃ o1 o2 rest, collectDistinctOffers os = o1 :: o2 :: rest) ↔
      ∃ o1 ∈ os, ∃ o2 ∈ os, o1.2.realPath ≠ o2.2.realPath := by
  constructor
  · rintro ⟨o1, o2, rest, hEq⟩
    have hPw := collectDistinctOffers_pairwise_ne os
    rw [hEq] at hPw
    cases hPw with
    | cons h1 _ =>
        have hne : o1.2.realPath ≠ o2.2.realPath := h1 o2 (List.Mem.head _)
        have hm1 : o1 ∈ os := collectDistinctOffers_subset os o1 (by rw [hEq]; exact List.Mem.head _)
        have hm2 : o2 ∈ os := collectDistinctOffers_subset os o2 (by rw [hEq]; exact List.Mem.tail _ (List.Mem.head _))
        exact ⟨o1, hm1, o2, hm2, hne⟩
  · rintro ⟨a, ha, b, hb, hne⟩
    cases hEq : collectDistinctOffers os with
    | nil =>
        have := (collectDistinctOffers_nil_iff os).mp hEq
        subst this; cases ha
    | cons o1 rest =>
        cases rest with
        | nil =>
            have ha' : ∃ o ∈ collectDistinctOffers os, o.2.realPath = a.2.realPath :=
              (collectDistinctOffers_mem_realPath _ _).mpr ⟨a, ha, rfl⟩
            have hb' : ∃ o ∈ collectDistinctOffers os, o.2.realPath = b.2.realPath :=
              (collectDistinctOffers_mem_realPath _ _).mpr ⟨b, hb, rfl⟩
            rw [hEq] at ha' hb'
            obtain ⟨x1, hx1, h1⟩ := ha'
            obtain ⟨x2, hx2, h2⟩ := hb'
            simp only [List.mem_singleton] at hx1 hx2
            subst hx1; subst hx2
            exact False.elim (hne (h1.symm.trans h2))
        | cons o2 rest' => exact ⟨o1, o2, rest', rfl⟩

/-- **Theorem 2 (`AMBIGUOUS_MODULE` characterization):**
    `resolveImport` returns `.ambiguous mp o1 o2` if and only if two roots in `roots` offer
    files with distinct `realPath`s (and when it does, `o1` and `o2` are distinct-realPath
    offers from `roots`). -/
theorem resolveImport_ambiguous_iff {Dir Path RealPath Mod : Type}
    [DecidableEq RealPath] [DecidableEq Mod]
    (candidates : Dir → Mod → List Path)
    (headerOf : String → Option Mod)
    (roots : List Dir) (fallbackDir? : Option Dir)
    (files : Path → Option (FileEntry RealPath)) (mp : Mod) :
    (∃ o1 o2, resolveImport candidates headerOf roots fallbackDir? files mp = .ambiguous mp o1 o2) ↔
      ∃ r1 ∈ roots, ∃ r2 ∈ roots, ∃ p1 e1 p2 e2,
        dirOffer candidates headerOf files r1 mp = some (p1, e1) ∧
        dirOffer candidates headerOf files r2 mp = some (p2, e2) ∧
        e1.realPath ≠ e2.realPath := by
  unfold resolveImport
  dsimp only
  let raw := roots.filterMap (fun r => dirOffer candidates headerOf files r mp)
  have hMatch :
      (∃ o1 o2,
        (match collectDistinctOffers raw with
        | [(p, e)] => .offered p e
        | o1 :: o2 :: _ => .ambiguous mp o1 o2
        | [] =>
            match fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
            | some (p, e) => .offered p e
            | none =>
                let searchDirs := match fallbackDir? with | some fb => roots ++ [fb] | none => roots
                let allCands := searchDirs.foldr (fun d acc => candidates d mp ++ acc) []
                match firstExisting files allCands with
                | some (p, e) => .nonOfferFallback p e
                | none => .missing) = ResolveImportResult.ambiguous mp o1 o2) ↔
      (∃ o1 o2 rest, collectDistinctOffers raw = o1 :: o2 :: rest) := by
    cases hd : collectDistinctOffers raw with
    | nil =>
        constructor
        · rintro ⟨o1, o2, h⟩
          cases hfb : fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
          | some pe => rw [hfb] at h; cases h
          | none =>
              rw [hfb] at h
              dsimp only at h
              cases hfe : firstExisting files
                ((match fallbackDir? with | some fb => roots ++ [fb] | none => roots).foldr
                  (fun d acc => candidates d mp ++ acc) []) with
              | some pe => rw [hfe] at h; cases h
              | none => rw [hfe] at h; cases h
        · rintro ⟨_, _, _, h⟩; cases h
    | cons a rest =>
        cases rest with
        | nil =>
            constructor
            · rintro ⟨_, _, h⟩; cases h
            · rintro ⟨_, _, _, h⟩; cases h
        | cons b rest' =>
            constructor
            · intro _; exact ⟨a, b, rest', rfl⟩
            · intro _; exact ⟨a, b, rfl⟩
  rw [hMatch, collectDistinctOffers_ge_two_iff]
  constructor
  · rintro ⟨⟨p1, e1⟩, h1, ⟨p2, e2⟩, h2, hne⟩
    rw [List.mem_filterMap] at h1 h2
    obtain ⟨r1, hr1, hd1⟩ := h1
    obtain ⟨r2, hr2, hd2⟩ := h2
    exact ⟨r1, hr1, r2, hr2, p1, e1, p2, e2, hd1, hd2, hne⟩
  · rintro ⟨r1, hr1, r2, hr2, p1, e1, p2, e2, hd1, hd2, hne⟩
    refine ⟨(p1, e1), ?_, (p2, e2), ?_, hne⟩
    · rw [List.mem_filterMap]; exact ⟨r1, hr1, hd1⟩
    · rw [List.mem_filterMap]; exact ⟨r2, hr2, hd2⟩

private theorem firstExisting_isSome_iff {Path RealPath : Type}
    (files : Path → Option (FileEntry RealPath)) (cs : List Path) :
    (firstExisting files cs).isSome = true ↔ ∃ p ∈ cs, (files p).isSome = true := by
  induction cs with
  | nil => simp [firstExisting]
  | cons c rest ih =>
      unfold firstExisting
      cases hf : files c with
      | some e =>
          simp only [Option.isSome_some, true_iff]
          exact ⟨c, List.Mem.head _, by simp [hf]⟩
      | none =>
          rw [ih]
          constructor
          · rintro ⟨p, hp, hfp⟩; exact ⟨p, List.Mem.tail _ hp, hfp⟩
          · rintro ⟨p, hp, hfp⟩
            cases hp with
            | head => simp [hf] at hfp
            | tail _ hp' => exact ⟨p, hp', hfp⟩

private theorem mem_foldr_cands {Dir Path Mod : Type}
    (candidates : Dir → Mod → List Path) (mp : Mod) (dirs : List Dir) (p : Path) :
    p ∈ dirs.foldr (fun d acc => candidates d mp ++ acc) [] ↔
      ∃ d ∈ dirs, p ∈ candidates d mp := by
  induction dirs with
  | nil => simp
  | cons d ds ih =>
      simp only [List.foldr_cons, List.mem_append, ih]
      constructor
      · rintro (h | ⟨d', hd', hp⟩)
        · exact ⟨d, List.Mem.head _, h⟩
        · exact ⟨d', List.Mem.tail _ hd', hp⟩
      · rintro ⟨d', hd', hp⟩
        cases hd' with
        | head => exact Or.inl hp
        | tail _ hd'' => exact Or.inr ⟨d', hd'', hp⟩

private theorem dirOffer_files_some {Dir Path RealPath Mod : Type} [DecidableEq Mod]
    (candidates : Dir → Mod → List Path) (headerOf : String → Option Mod)
    (files : Path → Option (FileEntry RealPath)) (dir : Dir) (mp : Mod)
    (p : Path) (e : FileEntry RealPath)
    (h : dirOffer candidates headerOf files dir mp = some (p, e)) :
    files p = some e := by
  obtain ⟨_, _, _, hf, _, _⟩ := (dirOffer_spec candidates headerOf files dir mp p e).mp h
  exact hf

/-- **Theorem 3 (Root-order & duplicate-root independence):**
    Whenever two `--root` lists `roots₁` and `roots₂` contain the same set of directories
    (`∀ r, r ∈ roots₁ ↔ r ∈ roots₂`) and `files` assigns consistent content to each `realPath`,
    `resolveImport` yields the exact same verdict:
    - the same offered `realPath` and `content?`,
    - the same `AMBIGUOUS_MODULE` decision,
    - the same `MISSING_MODULE` decision, and
    - the same non-offer fallback (`MODULE_NAME_MISMATCH`) decision. -/
theorem resolveImport_root_order_indep {Dir Path RealPath Mod : Type}
    [DecidableEq RealPath] [DecidableEq Mod]
    (candidates : Dir → Mod → List Path)
    (headerOf : String → Option Mod)
    (roots₁ roots₂ : List Dir) (fallbackDir? : Option Dir)
    (files : Path → Option (FileEntry RealPath)) (mp : Mod)
    (hSameRoots : ∀ r, r ∈ roots₁ ↔ r ∈ roots₂)
    (hConsistent : ∀ p₁ p₂ e₁ e₂, files p₁ = some e₁ → files p₂ = some e₂ →
      e₁.realPath = e₂.realPath → e₁.content? = e₂.content?) :
    let res₁ := resolveImport candidates headerOf roots₁ fallbackDir? files mp
    let res₂ := resolveImport candidates headerOf roots₂ fallbackDir? files mp
    (∀ rp c,
      (∃ p e, res₁ = .offered p e ∧ e.realPath = rp ∧ e.content? = c) ↔
      (∃ p e, res₂ = .offered p e ∧ e.realPath = rp ∧ e.content? = c)) ∧
    ((∃ o1 o2, res₁ = .ambiguous mp o1 o2) ↔ (∃ o1 o2, res₂ = .ambiguous mp o1 o2)) ∧
    (res₁ = .missing ↔ res₂ = .missing) ∧
    ((∃ p e, res₁ = .nonOfferFallback p e) ↔ (∃ p e, res₂ = .nonOfferFallback p e)) := by
  let raw₁ := roots₁.filterMap (fun r => dirOffer candidates headerOf files r mp)
  let raw₂ := roots₂.filterMap (fun r => dirOffer candidates headerOf files r mp)
  have hRawMem : ∀ o, o ∈ raw₁ ↔ o ∈ raw₂ := by
    intro o
    simp only [raw₁, raw₂, List.mem_filterMap]
    constructor
    · rintro ⟨r, hr, hd⟩; exact ⟨r, (hSameRoots r).mp hr, hd⟩
    · rintro ⟨r, hr, hd⟩; exact ⟨r, (hSameRoots r).mpr hr, hd⟩
  have hAmb : (∃ o1 o2, resolveImport candidates headerOf roots₁ fallbackDir? files mp = .ambiguous mp o1 o2) ↔
      (∃ o1 o2, resolveImport candidates headerOf roots₂ fallbackDir? files mp = .ambiguous mp o1 o2) := by
    rw [resolveImport_ambiguous_iff, resolveImport_ambiguous_iff]
    constructor
    · rintro ⟨r1, hr1, r2, hr2, p1, e1, p2, e2, hd1, hd2, hne⟩
      exact ⟨r1, (hSameRoots r1).mp hr1, r2, (hSameRoots r2).mp hr2, p1, e1, p2, e2, hd1, hd2, hne⟩
    · rintro ⟨r1, hr1, r2, hr2, p1, e1, p2, e2, hd1, hd2, hne⟩
      exact ⟨r1, (hSameRoots r1).mpr hr1, r2, (hSameRoots r2).mpr hr2, p1, e1, p2, e2, hd1, hd2, hne⟩
  have hNilEquiv : collectDistinctOffers raw₁ = [] ↔ collectDistinctOffers raw₂ = [] := by
    rw [collectDistinctOffers_nil_iff, collectDistinctOffers_nil_iff]
    constructor
    · intro h
      cases h2 : raw₂ with
      | nil => rfl
      | cons x _ =>
          have hx : x ∈ raw₁ := (hRawMem x).mpr (by rw [h2]; exact List.Mem.head _)
          rw [h] at hx; cases hx
    · intro h
      cases h1 : raw₁ with
      | nil => rfl
      | cons x _ =>
          have hx : x ∈ raw₂ := (hRawMem x).mp (by rw [h1]; exact List.Mem.head _)
          rw [h] at hx; cases hx
  have hGeTwoEquiv :
      (∃ o1 o2 rest, collectDistinctOffers raw₁ = o1 :: o2 :: rest) ↔
      (∃ o1 o2 rest, collectDistinctOffers raw₂ = o1 :: o2 :: rest) := by
    rw [collectDistinctOffers_ge_two_iff, collectDistinctOffers_ge_two_iff]
    constructor
    · rintro ⟨a, ha, b, hb, hne⟩; exact ⟨a, (hRawMem a).mp ha, b, (hRawMem b).mp hb, hne⟩
    · rintro ⟨a, ha, b, hb, hne⟩; exact ⟨a, (hRawMem a).mpr ha, b, (hRawMem b).mpr hb, hne⟩
  have hCandsExist :
      (firstExisting files
        ((match fallbackDir? with | some fb => roots₁ ++ [fb] | none => roots₁).foldr
          (fun d acc => candidates d mp ++ acc) [])).isSome = true ↔
      (firstExisting files
        ((match fallbackDir? with | some fb => roots₂ ++ [fb] | none => roots₂).foldr
          (fun d acc => candidates d mp ++ acc) [])).isSome = true := by
    rw [firstExisting_isSome_iff, firstExisting_isSome_iff]
    constructor
    · rintro ⟨p, hp, hfp⟩
      rw [mem_foldr_cands] at hp
      obtain ⟨d, hd, hpc⟩ := hp
      refine ⟨p, (mem_foldr_cands candidates mp _ p).mpr ⟨d, ?_, hpc⟩, hfp⟩
      cases fallbackDir? with
      | none => exact (hSameRoots d).mp hd
      | some fb =>
          rw [List.mem_append] at hd ⊢
          rcases hd with hd | hd
          · exact Or.inl ((hSameRoots d).mp hd)
          · exact Or.inr hd
    · rintro ⟨p, hp, hfp⟩
      rw [mem_foldr_cands] at hp
      obtain ⟨d, hd, hpc⟩ := hp
      refine ⟨p, (mem_foldr_cands candidates mp _ p).mpr ⟨d, ?_, hpc⟩, hfp⟩
      cases fallbackDir? with
      | none => exact (hSameRoots d).mpr hd
      | some fb =>
          rw [List.mem_append] at hd ⊢
          rcases hd with hd | hd
          · exact Or.inl ((hSameRoots d).mpr hd)
          · exact Or.inr hd
  refine ⟨?_, hAmb, ?_, ?_⟩
  · -- Offered (realPath, content?) equivalence
    intro rp c
    unfold resolveImport
    change (∃ p e, (match collectDistinctOffers raw₁ with
      | [(p, e)] => .offered p e
      | o1 :: o2 :: _ => .ambiguous mp o1 o2
      | [] =>
          match fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
          | some (p, e) => .offered p e
          | none =>
              match firstExisting files
                ((match fallbackDir? with | some fb => roots₁ ++ [fb] | none => roots₁).foldr
                  (fun d acc => candidates d mp ++ acc) []) with
              | some (p, e) => .nonOfferFallback p e
              | none => .missing) = ResolveImportResult.offered p e ∧ e.realPath = rp ∧ e.content? = c) ↔
      (∃ p e, (match collectDistinctOffers raw₂ with
      | [(p, e)] => .offered p e
      | o1 :: o2 :: _ => .ambiguous mp o1 o2
      | [] =>
          match fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
          | some (p, e) => .offered p e
          | none =>
              match firstExisting files
                ((match fallbackDir? with | some fb => roots₂ ++ [fb] | none => roots₂).foldr
                  (fun d acc => candidates d mp ++ acc) []) with
              | some (p, e) => .nonOfferFallback p e
              | none => .missing) = ResolveImportResult.offered p e ∧ e.realPath = rp ∧ e.content? = c)
    cases h1 : collectDistinctOffers raw₁ with
    | nil =>
        have h2 : collectDistinctOffers raw₂ = [] := hNilEquiv.mp h1
        rw [h2]
        cases hfb : fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
        | some pe => rfl
        | none =>
            constructor
            · rintro ⟨p, e, h, _⟩
              cases hfe : firstExisting files
                ((match fallbackDir? with | some fb => roots₁ ++ [fb] | none => roots₁).foldr
                  (fun d acc => candidates d mp ++ acc) []) <;> rw [hfe] at h <;> cases h
            · rintro ⟨p, e, h, _⟩
              cases hfe : firstExisting files
                ((match fallbackDir? with | some fb => roots₂ ++ [fb] | none => roots₂).foldr
                  (fun d acc => candidates d mp ++ acc) []) <;> rw [hfe] at h <;> cases h
    | cons a1 rest1 =>
        cases rest1 with
        | cons b1 tail1 =>
            obtain ⟨a2, b2, tail2, h2⟩ := hGeTwoEquiv.mp ⟨a1, b1, tail1, h1⟩
            rw [h2]
            constructor <;> (rintro ⟨_, _, h, _⟩; cases h)
        | nil =>
            cases h2 : collectDistinctOffers raw₂ with
            | nil => have := hNilEquiv.mpr h2; rw [h1] at this; cases this
            | cons a2 rest2 =>
                cases rest2 with
                | cons b2 tail2 =>
                    obtain ⟨_, _, _, hc⟩ := hGeTwoEquiv.mpr ⟨a2, b2, tail2, h2⟩
                    rw [h1] at hc; cases hc
                | nil =>
                    have ha1Raw : a1 ∈ raw₁ := collectDistinctOffers_subset raw₁ a1 (by rw [h1]; exact List.Mem.head _)
                    have ha1In2 : ∃ o ∈ collectDistinctOffers raw₂, o.2.realPath = a1.2.realPath :=
                      (collectDistinctOffers_mem_realPath _ _).mpr ⟨a1, (hRawMem a1).mp ha1Raw, rfl⟩
                    rw [h2] at ha1In2
                    obtain ⟨x, hx, hRpEq⟩ := ha1In2
                    simp only [List.mem_singleton] at hx
                    rw [hx] at hRpEq
                    have ha2Raw : a2 ∈ raw₂ := collectDistinctOffers_subset raw₂ a2 (by rw [h2]; exact List.Mem.head _)
                    rw [List.mem_filterMap] at ha1Raw ha2Raw
                    obtain ⟨r1, _, hd1⟩ := ha1Raw
                    obtain ⟨r2, _, hd2⟩ := ha2Raw
                    have hf1 := dirOffer_files_some candidates headerOf files r1 mp a1.1 a1.2 hd1
                    have hf2 := dirOffer_files_some candidates headerOf files r2 mp a2.1 a2.2 hd2
                    have hCEq : a2.2.content? = a1.2.content? := hConsistent a2.1 a1.1 a2.2 a1.2 hf2 hf1 hRpEq
                    constructor
                    · rintro ⟨p, e, h, hrp, hc⟩
                      cases h
                      exact ⟨a2.1, a2.2, rfl, hRpEq.trans hrp, hCEq.trans hc⟩
                    · rintro ⟨p, e, h, hrp, hc⟩
                      cases h
                      exact ⟨a1.1, a1.2, rfl, hRpEq.symm.trans hrp, hCEq.symm.trans hc⟩
  · -- Missing equivalence
    unfold resolveImport
    change (match collectDistinctOffers raw₁ with
      | [(p, e)] => .offered p e
      | o1 :: o2 :: _ => .ambiguous mp o1 o2
      | [] =>
          match fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
          | some (p, e) => .offered p e
          | none =>
              match firstExisting files
                ((match fallbackDir? with | some fb => roots₁ ++ [fb] | none => roots₁).foldr
                  (fun d acc => candidates d mp ++ acc) []) with
              | some (p, e) => .nonOfferFallback p e
              | none => .missing) = ResolveImportResult.missing ↔
      (match collectDistinctOffers raw₂ with
      | [(p, e)] => .offered p e
      | o1 :: o2 :: _ => .ambiguous mp o1 o2
      | [] =>
          match fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
          | some (p, e) => .offered p e
          | none =>
              match firstExisting files
                ((match fallbackDir? with | some fb => roots₂ ++ [fb] | none => roots₂).foldr
                  (fun d acc => candidates d mp ++ acc) []) with
              | some (p, e) => .nonOfferFallback p e
              | none => .missing) = ResolveImportResult.missing
    cases h1 : collectDistinctOffers raw₁ with
    | nil =>
        rw [hNilEquiv.mp h1]
        cases hfb : fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
        | some _ => simp
        | none =>
            cases hfe1 : firstExisting files
              ((match fallbackDir? with | some fb => roots₁ ++ [fb] | none => roots₁).foldr
                (fun d acc => candidates d mp ++ acc) []) <;>
            cases hfe2 : firstExisting files
              ((match fallbackDir? with | some fb => roots₂ ++ [fb] | none => roots₂).foldr
                (fun d acc => candidates d mp ++ acc) [])
            · simp
            · exfalso; have := hCandsExist.mpr (by rw [hfe2]; rfl); rw [hfe1] at this; cases this
            · exfalso; have := hCandsExist.mp (by rw [hfe1]; rfl); rw [hfe2] at this; cases this
            · simp
    | cons a1 rest1 =>
        cases h2 : collectDistinctOffers raw₂ with
        | nil => have := hNilEquiv.mpr h2; rw [h1] at this; cases this
        | cons a2 rest2 =>
            cases rest1 <;> cases rest2 <;> simp
  · -- Non-offer fallback equivalence
    unfold resolveImport
    change (∃ p e, (match collectDistinctOffers raw₁ with
      | [(p, e)] => .offered p e
      | o1 :: o2 :: _ => .ambiguous mp o1 o2
      | [] =>
          match fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
          | some (p, e) => .offered p e
          | none =>
              match firstExisting files
                ((match fallbackDir? with | some fb => roots₁ ++ [fb] | none => roots₁).foldr
                  (fun d acc => candidates d mp ++ acc) []) with
              | some (p, e) => .nonOfferFallback p e
              | none => .missing) = ResolveImportResult.nonOfferFallback p e) ↔
      (∃ p e, (match collectDistinctOffers raw₂ with
      | [(p, e)] => .offered p e
      | o1 :: o2 :: _ => .ambiguous mp o1 o2
      | [] =>
          match fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
          | some (p, e) => .offered p e
          | none =>
              match firstExisting files
                ((match fallbackDir? with | some fb => roots₂ ++ [fb] | none => roots₂).foldr
                  (fun d acc => candidates d mp ++ acc) []) with
              | some (p, e) => .nonOfferFallback p e
              | none => .missing) = ResolveImportResult.nonOfferFallback p e)
    cases h1 : collectDistinctOffers raw₁ with
    | nil =>
        rw [hNilEquiv.mp h1]
        cases hfb : fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
        | some _ => simp
        | none =>
            cases hfe1 : firstExisting files
              ((match fallbackDir? with | some fb => roots₁ ++ [fb] | none => roots₁).foldr
                (fun d acc => candidates d mp ++ acc) []) <;>
            cases hfe2 : firstExisting files
              ((match fallbackDir? with | some fb => roots₂ ++ [fb] | none => roots₂).foldr
                (fun d acc => candidates d mp ++ acc) [])
            · simp
            · exfalso; have := hCandsExist.mpr (by rw [hfe2]; rfl); rw [hfe1] at this; cases this
            · exfalso; have := hCandsExist.mp (by rw [hfe1]; rfl); rw [hfe2] at this; cases this
            · simp
    | cons a1 rest1 =>
        cases h2 : collectDistinctOffers raw₂ with
        | nil => have := hNilEquiv.mpr h2; rw [h1] at this; cases this
        | cons a2 rest2 =>
            cases rest1 <;> cases rest2 <;> simp

/-- **Theorem 4 (Fallback isolation):**
    Whenever at least one root in `roots` offers `mp`, `resolveImport` does not consult
    `fallbackDir?` at all (the result is identically equal for any two fallback choices). -/
theorem resolveImport_fallback_only_when_no_root_offers {Dir Path RealPath Mod : Type}
    [DecidableEq RealPath] [DecidableEq Mod]
    (candidates : Dir → Mod → List Path)
    (headerOf : String → Option Mod)
    (roots : List Dir) (fb₁ fb₂ : Option Dir)
    (files : Path → Option (FileEntry RealPath)) (mp : Mod)
    (hRoot : ∃ r ∈ roots, (dirOffer candidates headerOf files r mp).isSome = true) :
    resolveImport candidates headerOf roots fb₁ files mp =
    resolveImport candidates headerOf roots fb₂ files mp := by
  unfold resolveImport
  dsimp only
  let raw := roots.filterMap (fun r => dirOffer candidates headerOf files r mp)
  obtain ⟨r, hr, hSome⟩ := hRoot
  cases hd : dirOffer candidates headerOf files r mp with
  | none => rw [hd] at hSome; cases hSome
  | some pe =>
      have hMem : pe ∈ raw := (List.mem_filterMap).mpr ⟨r, hr, hd⟩
      cases hColl : collectDistinctOffers raw with
      | nil =>
          have hEmpty := (collectDistinctOffers_nil_iff raw).mp hColl
          rw [hEmpty] at hMem; cases hMem
      | cons o1 rest =>
          cases rest <;> rfl

end Feijoa.CLI
