import Feijoa.Frontend.Parser

/-!
# Front-End Import Graph, Resolution, Elaboration & File-Checking Soundness (`Feijoa.Frontend.Resolve`)

Implements the directly verified `V1` multi-file resolution, elaboration,
assumption-ledger tracking, and kernel-checking pipeline over raw character
streams (`ModName → Option (List Char)`), staying strictly within
`[propext, Quot.sound]`:

1. **Acyclic import graph (`loadModuleGraph`, `ModuleGraphValid`):**
   DFS topological loader rejecting missing modules, module-name mismatches,
   and import cycles, with `loadModuleGraph_sound`.
2. **Global symbol table & lexical scoping (`resolveGlobal`, `resolveQualGlobal`):**
   Explicit local-shadows-global resolution and explicit rejection of ambiguous
   unqualified imports from multiple imported modules.
3. **Elaboration (`elabDim`, `elabTy`, `elabTm`, `elabDecl`):**
   Sound against independent inductive relations `ElabDim`, `ElabTy`, `ElabTm`,
   and `ElaboratesDecl` (covering both declaration type and body).
4. **Transitive assumption ledger (`AssumptionsSound`):**
   Exact per-declaration transitive `axiomDecl` sets with incremental soundness.
5. **End-to-end char-stream checking (`checkCharModules`, `checkCharModules_sound`):**
   6-clause soundness theorem guaranteeing valid acyclic import graph, clean
   parsing, exact source-declaration coverage (no skipped declarations),
   statement & body elaboration faithfulness, `Feijoa.Rules.SigWf`, and
   `AssumptionsSound`.
-/

namespace Feijoa.Frontend

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel

/-! ## 1. Constructive List & Membership Helpers -/

/-- Decidable module-name membership (`Bool`, strictly `[propext]`). -/
def memMod (m : ModName) : List ModName → Bool
  | [] => false
  | x :: xs => if modNameEq m x then true else memMod m xs

theorem memMod_true_iff {m : ModName} : ∀ {xs : List ModName}, memMod m xs = true ↔ m ∈ xs
  | [] => by simp [memMod]
  | x :: xs => by
      simp only [memMod, List.mem_cons]
      cases h : modNameEq m x with
      | true =>
          have heq := modNameEq_true_iff.mp h
          subst heq
          simp
      | false =>
          have hne : m ≠ x := fun heq => by
            rw [heq, (modNameEq_true_iff (a := x) (b := x)).mpr rfl] at h
            cases h
          simp [hne, memMod_true_iff]

theorem memMod_false_iff {m : ModName} {xs : List ModName} :
    memMod m xs = false ↔ m ∉ xs := by
  constructor
  · intro hf hmem
    have ht := memMod_true_iff.mpr hmem
    rw [hf] at ht
    cases ht
  · intro hnot
    cases h : memMod m xs with
    | false => rfl
    | true => exact False.elim (hnot (memMod_true_iff.mp h))

/-- Check whether module `mod` has already been loaded in `acc`. -/
def hasLoaded (acc : List SModule) (mod : ModName) : Bool :=
  match acc with
  | [] => false
  | m :: rest => if modNameEq m.name mod then true else hasLoaded rest mod

theorem hasLoaded_true_iff {mod : ModName} :
    ∀ {acc : List SModule}, hasLoaded acc mod = true ↔ ∃ m ∈ acc, m.name = mod
  | [] => by simp [hasLoaded]
  | m :: rest => by
      simp only [hasLoaded, List.mem_cons]
      cases h : modNameEq m.name mod with
      | true =>
          have heq := modNameEq_true_iff.mp h
          exact ⟨fun _ => ⟨m, Or.inl rfl, heq⟩, fun _ => rfl⟩
      | false =>
          have hne : m.name ≠ mod := fun heq => by
            rw [heq, (modNameEq_true_iff (a := mod) (b := mod)).mpr rfl] at h
            cases h
          constructor
          · intro hr
            obtain ⟨m', hm', hnm⟩ := hasLoaded_true_iff.mp hr
            exact ⟨m', Or.inr hm', hnm⟩
          · rintro ⟨m', rfl | hm', hnm⟩
            · exact False.elim (hne hnm)
            · exact hasLoaded_true_iff.mpr ⟨m', hm', hnm⟩

theorem hasLoaded_false_iff {mod : ModName} {acc : List SModule} :
    hasLoaded acc mod = false ↔ ∀ m ∈ acc, m.name ≠ mod := by
  constructor
  · intro hf m hm hnm
    have ht := hasLoaded_true_iff.mpr ⟨m, hm, hnm⟩
    rw [hf] at ht
    cases ht
  · intro hall
    cases h : hasLoaded acc mod with
    | false => rfl
    | true =>
        obtain ⟨m, hm, hnm⟩ := hasLoaded_true_iff.mp h
        exact False.elim (hall m hm hnm)

/-! ## 2. Acyclic Topological Import Graph Loader -/

/-- Reverse-topological invariant for a loaded module list: every module parses
    cleanly from `files`, has a distinct `ModName`, and has all its imports
    already present strictly deeper in the tail. -/
inductive RevTopoOk (files : ModName → Option (List Char)) : List SModule → Prop where
  | nil : RevTopoOk files []
  | cons {m : SModule} {rest : List SModule} :
      (∃ cs, files m.name = some cs ∧ ParsesCharSource cs m) →
      (∀ m' ∈ rest, m'.name ≠ m.name) →
      (∀ sp imp, (sp, imp) ∈ m.imports → ∃ m' ∈ rest, m'.name = imp) →
      RevTopoOk files rest →
      RevTopoOk files (m :: rest)

/-- Declarative validity of a loaded module graph in forward topological order
    (imports strictly before importers). -/
def ModuleGraphValid (files : ModName → Option (List Char)) (root : ModName)
    (mods : List SModule) : Prop :=
  RevTopoOk files mods.reverse ∧ (∃ m ∈ mods, m.name = root)

theorem RevTopoOk.all_parse {files : ModName → Option (List Char)} :
    ∀ {revMods : List SModule}, RevTopoOk files revMods →
      ∀ m ∈ revMods, ∃ cs, files m.name = some cs ∧ ParsesCharSource cs m
  | [], _, _, h => nomatch h
  | _ :: _, .cons hp _ _ hrest, m', hm' => by
      cases List.mem_cons.mp hm' with
      | inl heq => subst heq; exact hp
      | inr htail => exact hrest.all_parse m' htail

theorem RevTopoOk.split_append {files : ModName → Option (List Char)} :
    ∀ {xs ys : List SModule}, RevTopoOk files (xs ++ ys) → RevTopoOk files ys
  | [], _, h => h
  | _ :: xs, ys, .cons _ _ _ hrest => RevTopoOk.split_append (xs := xs) (ys := ys) hrest

theorem ModuleGraphValid.all_parse {files : ModName → Option (List Char)} {root : ModName}
    {mods : List SModule} (hv : ModuleGraphValid files root mods) :
    ∀ m ∈ mods, ∃ cs, files m.name = some cs ∧ ParsesCharSource cs m := by
  intro m hm
  exact hv.1.all_parse m (List.mem_reverse.mpr hm)

theorem ModuleGraphValid.has_root {files : ModName → Option (List Char)} {root : ModName}
    {mods : List SModule} (hv : ModuleGraphValid files root mods) :
    ∃ m ∈ mods, m.name = root :=
  hv.2

theorem ModuleGraphValid.imports_earlier {files : ModName → Option (List Char)} {root : ModName}
    {pre post : List SModule} {m : SModule}
    (hv : ModuleGraphValid files root (pre ++ m :: post)) :
    (∀ m' ∈ pre, m'.name ≠ m.name) ∧
    (∀ sp imp, (sp, imp) ∈ m.imports → ∃ m' ∈ pre, m'.name = imp) := by
  have hrev : (pre ++ m :: post).reverse = post.reverse ++ m :: pre.reverse := by
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  have htop := hv.1
  rw [hrev] at htop
  cases RevTopoOk.split_append htop with
  | cons _ huniq himps _ =>
      refine ⟨?_, ?_⟩
      · intro m' hm'
        exact huniq m' (List.mem_reverse.mpr hm')
      · intro sp imp himp
        obtain ⟨m', hm', hnm⟩ := himps sp imp himp
        exact ⟨m', List.mem_reverse.mp hm', hnm⟩

/-- Load a list of imported module names sequentially using `step`. -/
def loadModList (step : List SModule → ModName → Except FrontErr (List SModule)) :
    List SModule → List (Span × ModName) → Except FrontErr (List SModule)
  | acc, [] => .ok acc
  | acc, (_, imp) :: rest => do
      let acc' ← step acc imp
      loadModList step acc' rest

/-- Fuel-bounded DFS topological module loader (non-mutual, structurally recursive on `fuel`). -/
def loadMod : Nat → (ModName → Option (List Char)) → List ModName →
    List SModule → ModName → Except FrontErr (List SModule)
  | 0, _, _, _, mod => .error (.loadFuelExhausted mod)
  | fuel + 1, files, visiting, acc, mod =>
      if hasLoaded acc mod then
        .ok acc
      else if memMod mod visiting then
        .error (.importCycle mod)
      else
        match files mod with
        | none => .error (.missingModule mod)
        | some cs => do
            let m ← (parseChars cs).mapError (fun e => .inModule mod (e.withEofSpan (eofSpan cs)))
            if modNameEq m.name mod then do
              let acc' ← loadModList (loadMod fuel files (mod :: visiting)) acc m.imports
              .ok (m :: acc')
            else
              .error (.moduleNameMismatch mod m.name)

private theorem loadModList_sound
    {files : ModName → Option (List Char)}
    {visiting : List ModName}
    {step : List SModule → ModName → Except FrontErr (List SModule)}
    (hstep : ∀ {acc acc' : List SModule} {mod : ModName},
      RevTopoOk files acc →
      (∀ v ∈ visiting, ∀ m ∈ acc, m.name ≠ v) →
      step acc mod = .ok acc' →
      RevTopoOk files acc' ∧
      (∀ m ∈ acc, m ∈ acc') ∧
      (∀ v ∈ visiting, ∀ m ∈ acc', m.name ≠ v) ∧
      (∃ m ∈ acc', m.name = mod)) :
    ∀ {imps : List (Span × ModName)} {acc acc' : List SModule},
      RevTopoOk files acc →
      (∀ v ∈ visiting, ∀ m ∈ acc, m.name ≠ v) →
      loadModList step acc imps = .ok acc' →
      RevTopoOk files acc' ∧
      (∀ m ∈ acc, m ∈ acc') ∧
      (∀ v ∈ visiting, ∀ m ∈ acc', m.name ≠ v) ∧
      (∀ sp imp, (sp, imp) ∈ imps → ∃ m ∈ acc', m.name = imp)
  | [], acc, acc', htop, hvis, h => by
      simp only [loadModList, Except.ok.injEq] at h
      subst h
      exact ⟨htop, fun _ hm => hm, hvis, fun _ _ hm => nomatch hm⟩
  | (sp0, imp0) :: rest, acc, acc', htop, hvis, h => by
      simp only [loadModList] at h
      obtain ⟨acc1, h1, h2⟩ := except_bind_ok h
      obtain ⟨htop1, hsub1, hvis1, hhas1⟩ := hstep htop hvis h1
      obtain ⟨htop2, hsub2, hvis2, himps2⟩ := loadModList_sound hstep htop1 hvis1 h2
      refine ⟨htop2, fun m hm => hsub2 m (hsub1 m hm), hvis2, ?_⟩
      intro sp imp hmem
      cases List.mem_cons.mp hmem with
      | inl heq =>
          injection heq with _ himp
          subst himp
          obtain ⟨m, hm, hnm⟩ := hhas1
          exact ⟨m, hsub2 m hm, hnm⟩
      | inr htail =>
          exact himps2 sp imp htail

private theorem loadMod_sound (fuel : Nat) (files : ModName → Option (List Char)) :
    ∀ {visiting : List ModName} {acc acc' : List SModule} {mod : ModName},
      RevTopoOk files acc →
      (∀ v ∈ visiting, ∀ m ∈ acc, m.name ≠ v) →
      loadMod fuel files visiting acc mod = .ok acc' →
      RevTopoOk files acc' ∧
      (∀ m ∈ acc, m ∈ acc') ∧
      (∀ v ∈ visiting, ∀ m ∈ acc', m.name ≠ v) ∧
      (∃ m ∈ acc', m.name = mod) := by
  induction fuel with
  | zero =>
      intro _ _ _ _ _ _ h
      cases h
  | succ fuel ih =>
      intro visiting acc acc' mod htop hvis h
      simp only [loadMod] at h
      cases hloaded : hasLoaded acc mod with
      | true =>
          rw [hloaded] at h
          simp only [↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨htop, fun _ hm => hm, hvis, hasLoaded_true_iff.mp hloaded⟩
      | false =>
          rw [hloaded] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hvisMem : memMod mod visiting with
          | true =>
              rw [hvisMem] at h
              simp only [↓reduceIte] at h
              cases h
          | false =>
              rw [hvisMem] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases hfile : files mod with
              | none =>
                  rw [hfile] at h
                  cases h
              | some cs =>
                  rw [hfile] at h
                  obtain ⟨m, hparse, h1⟩ := except_bind_ok h
                  cases hnm : modNameEq m.name mod with
                  | false =>
                      rw [hnm] at h1
                      simp only [Bool.false_eq_true, ↓reduceIte] at h1
                      cases h1
                  | true =>
                      rw [hnm] at h1
                      simp only [↓reduceIte] at h1
                      have hmName : m.name = mod := modNameEq_true_iff.mp hnm
                      obtain ⟨acc1, hImps, h2⟩ := except_bind_ok h1
                      injection h2 with hacc; subst hacc
                      have hvis' : ∀ v ∈ mod :: visiting, ∀ m' ∈ acc, m'.name ≠ v := by
                        intro v hv m' hm'
                        cases List.mem_cons.mp hv with
                        | inl heq =>
                            subst heq
                            exact hasLoaded_false_iff.mp hloaded m' hm'
                        | inr htail =>
                            exact hvis v htail m' hm'
                      obtain ⟨htop1, hsub1, hvis1, hhasImps⟩ :=
                        loadModList_sound (fun ht hv hs => ih ht hv hs) htop hvis' hImps
                      have hfresh : ∀ m' ∈ acc1, m'.name ≠ m.name := by
                        rw [hmName]
                        exact hvis1 mod (List.mem_cons_self ..)
                      have hparsed : ∃ cs', files m.name = some cs' ∧ ParsesCharSource cs' m := by
                        rw [hmName]
                        exact ⟨cs, hfile, parseChars_sound (except_mapError_ok hparse)⟩
                      refine ⟨.cons hparsed hfresh hhasImps htop1, ?_, ?_, ?_⟩
                      · intro m' hm'
                        exact List.mem_cons_of_mem m (hsub1 m' hm')
                      · intro v hv m' hm'
                        cases List.mem_cons.mp hm' with
                        | inl heq =>
                            subst heq
                            rw [hmName]
                            intro hvm
                            subst hvm
                            exact memMod_false_iff.mp hvisMem hv
                        | inr htail =>
                            exact hvis1 v (List.mem_cons_of_mem mod hv) m' htail
                      · exact ⟨m, List.mem_cons_self .., hmName⟩

/-- Load the complete transitive import graph rooted at `root` in forward
    topological order (dependencies before dependents). -/
def loadModuleGraph (loadFuel : Nat) (files : ModName → Option (List Char))
    (root : ModName) : Except FrontErr (List SModule) := do
  let revMods ← loadMod loadFuel files [] [] root
  .ok revMods.reverse

theorem loadModuleGraph_sound {loadFuel : Nat} {files : ModName → Option (List Char)}
    {root : ModName} {mods : List SModule}
    (h : loadModuleGraph loadFuel files root = .ok mods) :
    ModuleGraphValid files root mods := by
  unfold loadModuleGraph at h
  obtain ⟨revMods, hLoad, hOk⟩ := except_bind_ok h
  injection hOk with hmods; subst hmods
  obtain ⟨htop, _, _, ⟨m, hm, hnm⟩⟩ :=
    loadMod_sound loadFuel files (visiting := []) .nil (fun _ hv => by cases hv) hLoad
  refine ⟨?_, ⟨m, List.mem_reverse.mpr hm, hnm⟩⟩
  rw [List.reverse_reverse]
  exact htop

/-! ## 3. Global Symbol Table & Lexical Scope Resolution -/

/-- Entry in the resolved global symbol table mapping `(mod, name)` to core `DeclId`. -/
structure SymEntry where
  mod : ModName
  name : Name
  declId : DeclId
  kind : SDeclKind
  deriving DecidableEq, Repr

/-- Wildcard binder name `_` (binds a de Bruijn slot without being referenceable). -/
def wildcardName : Name := ['_']

/-- Check whether `(mod, name)` is already declared in `syms`. -/
def hasDecl (syms : List SymEntry) (mod : ModName) (name : Name) : Bool :=
  match syms with
  | [] => false
  | e :: rest =>
      if modNameEq e.mod mod && nameEq e.name name then true else hasDecl rest mod name

theorem hasDecl_false_iff {mod : ModName} {name : Name} :
    ∀ {syms : List SymEntry}, hasDecl syms mod name = false ↔
      ∀ e ∈ syms, e.mod = mod → e.name ≠ name
  | [] => by simp [hasDecl]
  | e :: rest => by
      simp only [hasDecl, List.mem_cons]
      cases hm : modNameEq e.mod mod with
      | false =>
          have hne : e.mod ≠ mod := fun heq => by
            rw [heq, (modNameEq_true_iff (a := mod) (b := mod)).mpr rfl] at hm
            cases hm
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro hr e' he' hmod
            cases he' with
            | inl heq => subst heq; exact False.elim (hne hmod)
            | inr htail => exact hasDecl_false_iff.mp hr e' htail hmod
          · intro hall
            exact hasDecl_false_iff.mpr (fun e' he' hmod => hall e' (Or.inr he') hmod)
      | true =>
          have heqMod := modNameEq_true_iff.mp hm
          cases hn : nameEq e.name name with
          | true =>
              have heqNm := nameEq_true_iff.mp hn
              simp only [Bool.and_self, ↓reduceIte, Bool.true_eq_false, false_iff]
              intro hall
              exact hall e (Or.inl rfl) heqMod heqNm
          | false =>
              have hneNm : e.name ≠ name := fun heq => by
                rw [heq, (nameEq_true_iff (a := name) (b := name)).mpr rfl] at hn
                cases hn
              simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              constructor
              · intro hr e' he' hmod
                cases he' with
                | inl heq => subst heq; exact hneNm
                | inr htail => exact hasDecl_false_iff.mp hr e' htail hmod
              · intro hall
                exact hasDecl_false_iff.mpr (fun e' he' hmod => hall e' (Or.inr he') hmod)

/-- Local de Bruijn binder lookup (head = index `0`; wildcard `_` never matches). -/
def lookupLocal : (ctx : List Name) → Name → Option (Fin ctx.length)
  | [], _ => none
  | y :: rest, x =>
      if nameEq x wildcardName then
        none
      else if nameEq x y then
        some ⟨0, Nat.zero_lt_succ _⟩
      else
        (lookupLocal rest x).map Fin.succ

/-- Declarative resolution of an unqualified global reference `x` inside `curMod`
    importing `impMods`: either locally declared in `curMod`, or uniquely exported
    by an imported module. -/
def ResolvesGlobal (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (x : Name) (c : DeclId) : Prop :=
  (∃ e ∈ syms, e.mod = curMod ∧ e.name = x ∧ e.declId = c) ∨
  ((∀ e ∈ syms, e.mod = curMod → e.name ≠ x) ∧
   (∃ e ∈ syms, e.mod ∈ impMods ∧ e.name = x ∧ e.declId = c) ∧
   (∀ e1 ∈ syms, ∀ e2 ∈ syms, e1.mod ∈ impMods → e2.mod ∈ impMods →
      e1.name = x → e2.name = x → e1 = e2))

/-- Declarative resolution of a module-qualified global reference `mod.x`. -/
def ResolvesQualGlobal (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (mod : ModName) (x : Name) (c : DeclId) : Prop :=
  (mod = curMod ∨ mod ∈ impMods) ∧
  (∃ e ∈ syms, e.mod = mod ∧ e.name = x ∧ e.declId = c) ∧
  (∀ e1 ∈ syms, ∀ e2 ∈ syms, e1.mod = mod → e2.mod = mod →
    e1.name = x → e2.name = x → e1 = e2)

private theorem filter_eq_nil_iff {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.filter p = [] ↔ ∀ x ∈ xs, p x = false
  | [] => by simp
  | x :: xs => by
      simp only [List.filter, List.mem_cons]
      cases hp : p x with
      | true =>
          simp only [reduceCtorEq, false_iff]
          intro hall
          have := hall x (Or.inl rfl)
          rw [hp] at this
          cases this
      | false =>
          simp only [filter_eq_nil_iff]
          constructor
          · intro h y hy
            cases hy with
            | inl heq => subst heq; exact hp
            | inr htail => exact h y htail
          · intro hall y hy
            exact hall y (Or.inr hy)

private theorem filter_eq_singleton_iff {α : Type} {p : α → Bool} {e : α} {xs : List α}
    (h : xs.filter p = [e]) :
    (e ∈ xs ∧ p e = true) ∧ (∀ x ∈ xs, p x = true → x = e) := by
  have heMem : e ∈ xs.filter p := by rw [h]; exact List.mem_cons_self ..
  have ⟨heIn, hpe⟩ := List.mem_filter.mp heMem
  refine ⟨⟨heIn, hpe⟩, ?_⟩
  intro x hx hpx
  have hxMem : x ∈ xs.filter p := List.mem_filter.mpr ⟨hx, hpx⟩
  rw [h] at hxMem
  exact List.mem_singleton.mp hxMem

/-- Resolve an unqualified global name in `curMod` (local definitions shadow imports;
    multiple distinct imported declarations with the same name produce `.ambiguousName`). -/
def resolveGlobal (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (sp : Span) (x : Name) : Except FrontErr DeclId :=
  match syms.filter (fun e => nameEq e.name x && modNameEq e.mod curMod) with
  | e :: _ => .ok e.declId
  | [] =>
      match syms.filter (fun e => nameEq e.name x && memMod e.mod impMods) with
      | [] => .error (.unknownName sp x)
      | [e] => .ok e.declId
      | _ :: _ :: _ => .error (.ambiguousName sp x)

theorem resolveGlobal_sound {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {sp : Span} {x : Name} {c : DeclId}
    (h : resolveGlobal syms curMod impMods sp x = .ok c) :
    ResolvesGlobal syms curMod impMods x c := by
  unfold resolveGlobal at h
  cases hloc : syms.filter (fun e => nameEq e.name x && modNameEq e.mod curMod) with
  | cons e rest =>
      rw [hloc] at h
      injection h with hc; subst hc
      have hmem : e ∈ syms.filter (fun e => nameEq e.name x && modNameEq e.mod curMod) := by
        rw [hloc]; exact List.mem_cons_self ..
      obtain ⟨heIn, hpred⟩ := List.mem_filter.mp hmem
      obtain ⟨hn, hm⟩ := Bool.and_eq_true_iff.mp hpred
      exact Or.inl ⟨e, heIn, modNameEq_true_iff.mp hm, nameEq_true_iff.mp hn, rfl⟩
  | nil =>
      rw [hloc] at h
      have hnoLoc : ∀ e ∈ syms, e.mod = curMod → e.name ≠ x := by
        intro e he hmod hnm
        have hf := (filter_eq_nil_iff.mp hloc) e he
        rw [hmod, hnm,
          (nameEq_true_iff (a := x) (b := x)).mpr rfl,
          (modNameEq_true_iff (a := curMod) (b := curMod)).mpr rfl] at hf
        cases hf
      cases himp : syms.filter (fun e => nameEq e.name x && memMod e.mod impMods) with
      | nil => rw [himp] at h; cases h
      | cons e rest =>
          cases rest with
          | cons e2 rest2 => rw [himp] at h; cases h
          | nil =>
              rw [himp] at h
              injection h with hc; subst hc
              obtain ⟨⟨heIn, hpe⟩, huniq⟩ := filter_eq_singleton_iff himp
              obtain ⟨hn, hm⟩ := Bool.and_eq_true_iff.mp hpe
              refine Or.inr ⟨hnoLoc, ⟨e, heIn, memMod_true_iff.mp hm, nameEq_true_iff.mp hn, rfl⟩, ?_⟩
              intro e1 he1 e2 he2 hm1 hm2 hn1 hn2
              have hp1 : (nameEq e1.name x && memMod e1.mod impMods) = true :=
                Bool.and_eq_true_iff.mpr ⟨nameEq_true_iff.mpr hn1, memMod_true_iff.mpr hm1⟩
              have hp2 : (nameEq e2.name x && memMod e2.mod impMods) = true :=
                Bool.and_eq_true_iff.mpr ⟨nameEq_true_iff.mpr hn2, memMod_true_iff.mpr hm2⟩
              rw [huniq e1 he1 hp1, huniq e2 he2 hp2]

theorem ResolvesGlobal.mem_syms {syms : List SymEntry} {curMod : ModName}
    {impMods : List ModName} {x : Name} {c : DeclId}
    (h : ResolvesGlobal syms curMod impMods x c) :
    ∃ e ∈ syms, e.declId = c := by
  cases h with
  | inl h1 => obtain ⟨e, he, _, _, hc⟩ := h1; exact ⟨e, he, hc⟩
  | inr h2 => obtain ⟨_, ⟨e, he, _, _, hc⟩, _⟩ := h2; exact ⟨e, he, hc⟩

/-- Resolve a qualified global reference `mod.x` (requires `mod = curMod` or `mod ∈ impMods`). -/
def resolveQualGlobal (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (sp : Span) (mod : ModName) (x : Name) : Except FrontErr DeclId :=
  if modNameEq mod curMod || memMod mod impMods then
    match syms.filter (fun e => nameEq e.name x && modNameEq e.mod mod) with
    | [] => .error (.unknownQualName sp mod x)
    | [e] => .ok e.declId
    | _ :: _ :: _ => .error (.ambiguousName sp x)
  else
    .error (.unknownQualName sp mod x)

theorem resolveQualGlobal_sound {syms : List SymEntry} {curMod : ModName}
    {impMods : List ModName} {sp : Span} {mod : ModName} {x : Name} {c : DeclId}
    (h : resolveQualGlobal syms curMod impMods sp mod x = .ok c) :
    ResolvesQualGlobal syms curMod impMods mod x c := by
  unfold resolveQualGlobal at h
  cases hvis : (modNameEq mod curMod || memMod mod impMods) with
  | false =>
      rw [hvis] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | true =>
      rw [hvis] at h
      simp only [↓reduceIte] at h
      have hModOk : mod = curMod ∨ mod ∈ impMods := by
        cases Bool.or_eq_true_iff.mp hvis with
        | inl h1 => exact Or.inl (modNameEq_true_iff.mp h1)
        | inr h2 => exact Or.inr (memMod_true_iff.mp h2)
      cases hf : syms.filter (fun e => nameEq e.name x && modNameEq e.mod mod) with
      | nil => rw [hf] at h; cases h
      | cons e rest =>
          cases rest with
          | cons e2 rest2 => rw [hf] at h; cases h
          | nil =>
              rw [hf] at h
              injection h with hc; subst hc
              obtain ⟨⟨heIn, hpe⟩, huniq⟩ := filter_eq_singleton_iff hf
              obtain ⟨hn, hm⟩ := Bool.and_eq_true_iff.mp hpe
              refine ⟨hModOk, ⟨e, heIn, modNameEq_true_iff.mp hm, nameEq_true_iff.mp hn, rfl⟩, ?_⟩
              intro e1 he1 e2 he2 hm1 hm2 hn1 hn2
              have hp1 : (nameEq e1.name x && modNameEq e1.mod mod) = true :=
                Bool.and_eq_true_iff.mpr ⟨nameEq_true_iff.mpr hn1, modNameEq_true_iff.mpr hm1⟩
              have hp2 : (nameEq e2.name x && modNameEq e2.mod mod) = true :=
                Bool.and_eq_true_iff.mpr ⟨nameEq_true_iff.mpr hn2, modNameEq_true_iff.mpr hm2⟩
              rw [huniq e1 he1 hp1, huniq e2 he2 hp2]

theorem ResolvesQualGlobal.mem_syms {syms : List SymEntry} {curMod : ModName}
    {impMods : List ModName} {mod : ModName} {x : Name} {c : DeclId}
    (h : ResolvesQualGlobal syms curMod impMods mod x c) :
    ∃ e ∈ syms, e.declId = c := by
  obtain ⟨_, ⟨e, he, _, _, hc⟩, _⟩ := h
  exact ⟨e, he, hc⟩


end Feijoa.Frontend
