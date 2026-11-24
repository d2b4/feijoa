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
            let m ← parseChars cs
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
                        exact ⟨cs, hfile, parseChars_sound hparse⟩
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
  match syms.filter (fun e => modNameEq e.mod curMod && nameEq e.name x) with
  | e :: _ => .ok e.declId
  | [] =>
      match syms.filter (fun e => memMod e.mod impMods && nameEq e.name x) with
      | [] => .error (.unknownName sp x)
      | [e] => .ok e.declId
      | _ :: _ :: _ => .error (.ambiguousName sp x)

theorem resolveGlobal_sound {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {sp : Span} {x : Name} {c : DeclId}
    (h : resolveGlobal syms curMod impMods sp x = .ok c) :
    ResolvesGlobal syms curMod impMods x c := by
  unfold resolveGlobal at h
  cases hloc : syms.filter (fun e => modNameEq e.mod curMod && nameEq e.name x) with
  | cons e rest =>
      rw [hloc] at h
      injection h with hc; subst hc
      have hmem : e ∈ syms.filter (fun e => modNameEq e.mod curMod && nameEq e.name x) := by
        rw [hloc]; exact List.mem_cons_self ..
      obtain ⟨heIn, hpred⟩ := List.mem_filter.mp hmem
      obtain ⟨hm, hn⟩ := Bool.and_eq_true_iff.mp hpred
      exact Or.inl ⟨e, heIn, modNameEq_true_iff.mp hm, nameEq_true_iff.mp hn, rfl⟩
  | nil =>
      rw [hloc] at h
      have hnoLoc : ∀ e ∈ syms, e.mod = curMod → e.name ≠ x := by
        intro e he hmod hnm
        have hf := (filter_eq_nil_iff.mp hloc) e he
        rw [hmod, hnm,
          (modNameEq_true_iff (a := curMod) (b := curMod)).mpr rfl,
          (nameEq_true_iff (a := x) (b := x)).mpr rfl] at hf
        cases hf
      cases himp : syms.filter (fun e => memMod e.mod impMods && nameEq e.name x) with
      | nil => rw [himp] at h; cases h
      | cons e rest =>
          cases rest with
          | cons e2 rest2 => rw [himp] at h; cases h
          | nil =>
              rw [himp] at h
              injection h with hc; subst hc
              obtain ⟨⟨heIn, hpe⟩, huniq⟩ := filter_eq_singleton_iff himp
              obtain ⟨hm, hn⟩ := Bool.and_eq_true_iff.mp hpe
              refine Or.inr ⟨hnoLoc, ⟨e, heIn, memMod_true_iff.mp hm, nameEq_true_iff.mp hn, rfl⟩, ?_⟩
              intro e1 he1 e2 he2 hm1 hm2 hn1 hn2
              have hp1 : (memMod e1.mod impMods && nameEq e1.name x) = true :=
                Bool.and_eq_true_iff.mpr ⟨memMod_true_iff.mpr hm1, nameEq_true_iff.mpr hn1⟩
              have hp2 : (memMod e2.mod impMods && nameEq e2.name x) = true :=
                Bool.and_eq_true_iff.mpr ⟨memMod_true_iff.mpr hm2, nameEq_true_iff.mpr hn2⟩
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
    match syms.filter (fun e => modNameEq e.mod mod && nameEq e.name x) with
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
      cases hf : syms.filter (fun e => modNameEq e.mod mod && nameEq e.name x) with
      | nil => rw [hf] at h; cases h
      | cons e rest =>
          cases rest with
          | cons e2 rest2 => rw [hf] at h; cases h
          | nil =>
              rw [hf] at h
              injection h with hc; subst hc
              obtain ⟨⟨heIn, hpe⟩, huniq⟩ := filter_eq_singleton_iff hf
              obtain ⟨hm, hn⟩ := Bool.and_eq_true_iff.mp hpe
              refine ⟨hModOk, ⟨e, heIn, modNameEq_true_iff.mp hm, nameEq_true_iff.mp hn, rfl⟩, ?_⟩
              intro e1 he1 e2 he2 hm1 hm2 hn1 hn2
              have hp1 : (modNameEq e1.mod mod && nameEq e1.name x) = true :=
                Bool.and_eq_true_iff.mpr ⟨modNameEq_true_iff.mpr hm1, nameEq_true_iff.mpr hn1⟩
              have hp2 : (modNameEq e2.mod mod && nameEq e2.name x) = true :=
                Bool.and_eq_true_iff.mpr ⟨modNameEq_true_iff.mpr hm2, nameEq_true_iff.mpr hn2⟩
              rw [huniq e1 he1 hp1, huniq e2 he2 hp2]

theorem ResolvesQualGlobal.mem_syms {syms : List SymEntry} {curMod : ModName}
    {impMods : List ModName} {mod : ModName} {x : Name} {c : DeclId}
    (h : ResolvesQualGlobal syms curMod impMods mod x c) :
    ∃ e ∈ syms, e.declId = c := by
  obtain ⟨_, ⟨e, he, _, _, hc⟩, _⟩ := h
  exact ⟨e, he, hc⟩

/-! ## 4. Independent Elaboration Relation & Verified Elaborator -/

/-- Declarative dimension elaboration relation. -/
inductive ElabDim (dctx : List Name) : SDim → Dim dctx.length → Prop where
  | zero : ElabDim dctx .zero .zero
  | one : ElabDim dctx .one .one
  | var {x : Name} {i : Fin dctx.length} :
      lookupLocal dctx x = some i → ElabDim dctx (.var x) (.var i)

/-- Declarative Cartesian cofibration elaboration relation. -/
inductive ElabCof : (dctx : List Name) → SCof → Cof dctx.length → Prop where
  | eq {dctx sr ss r s} :
      ElabDim dctx sr r → ElabDim dctx ss s → ElabCof dctx (.eq sr ss) (.ceq r s)
  | or {dctx sa sb a b} :
      ElabCof dctx sa a → ElabCof dctx sb b → ElabCof dctx (.or sa sb) (.cor a b)
  | and {dctx sa sb a b} :
      ElabCof dctx sa a → ElabCof dctx sb b → ElabCof dctx (.and sa sb) (.cand a b)
  | all {dctx i sa a} :
      ElabCof (i :: dctx) sa a → ElabCof dctx (.all i sa) (.call a)

/-- Declarative universe-level elaboration relation against declaration level parameters `lctx`. -/
inductive ElabLvl (lctx : List Name) : SLvl → Lvl → Prop where
  | nat {n} : ElabLvl lctx (.nat n) (.ofNat n)
  | var {x} {i : Fin lctx.length} :
      lookupLocal lctx x = some i → ElabLvl lctx (.var x) (.lvar i.val)
  | succ {sl l} : ElabLvl lctx sl l → ElabLvl lctx (.succ sl) (.succ l)
  | lmax {sa sb a b} :
      ElabLvl lctx sa a → ElabLvl lctx sb b → ElabLvl lctx (.lmax sa sb) (.lmax a b)

/-- Declarative elaboration of a level instantiation list. -/
inductive ElabLvls (lctx : List Name) : List SLvl → List Lvl → Prop where
  | nil : ElabLvls lctx [] []
  | cons {sl sls l ls} :
      ElabLvl lctx sl l → ElabLvls lctx sls ls → ElabLvls lctx (sl :: sls) (l :: ls)

/-- Pairwise distinctness of declaration level parameter names. -/
def DistinctNames : List Name → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ DistinctNames xs

mutual
  /-- Declarative `V1` surface-to-core type elaboration relation. -/
  inductive ElabTy (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) :
      (dctx tctx : List Name) → SExpr → Ty dctx.length tctx.length → Prop where
    | empty {dctx tctx} : ElabTy syms curMod impMods lctx dctx tctx .empty .empty
    | unit {dctx tctx} : ElabTy syms curMod impMods lctx dctx tctx .unit .unit
    | bool {dctx tctx} : ElabTy syms curMod impMods lctx dctx tctx .bool .bool
    | nat {dctx tctx} : ElabTy syms curMod impMods lctx dctx tctx .nat .nat
    | sum {dctx tctx sA sB A B} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx tctx sB B →
        ElabTy syms curMod impMods lctx dctx tctx (.sum sA sB) (.sum A B)
    | pi {dctx tctx x sA sB A B} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sB B →
        ElabTy syms curMod impMods lctx dctx tctx (.pi x sA sB) (.pi A B)
    | sigma {dctx tctx x sA sB A B} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sB B →
        ElabTy syms curMod impMods lctx dctx tctx (.sigma x sA sB) (.sigma A B)
    | pathP {dctx tctx i sA sa0 sa1 A a0 a1} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabTm syms curMod impMods lctx dctx tctx sa0 a0 →
        ElabTm syms curMod impMods lctx dctx tctx sa1 a1 →
        ElabTy syms curMod impMods lctx dctx tctx (.pathP i sA sa0 sa1) (.pathP A a0 a1)
    | u {dctx tctx sl l} :
        ElabLvl lctx sl l →
        ElabTy syms curMod impMods lctx dctx tctx (.u sl) (.u l)
    | el {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTy syms curMod impMods lctx dctx tctx (.el sa) (.el a)
    | glue {dctx tctx sφ sT se sB φ T e B} :
        ElabCof dctx sφ φ →
        ElabTy syms curMod impMods lctx dctx tctx sT T →
        ElabTm syms curMod impMods lctx dctx tctx se e →
        ElabTy syms curMod impMods lctx dctx tctx sB B →
        ElabTy syms curMod impMods lctx dctx tctx (.glue sφ sT se sB) (.glue φ T e B)
    | list {dctx tctx sA A} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx tctx (.list sA) (.list A)
    | s1 {dctx tctx} :
        ElabTy syms curMod impMods lctx dctx tctx .s1 .s1
    | susp {dctx tctx sA A} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx tctx (.susp sA) (.susp A)
    | trunc {dctx tctx sA A} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx tctx (.trunc sA) (.trunc A)
    | id {dctx tctx sA sa0 sa1 A a0 a1} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTm syms curMod impMods lctx dctx tctx sa0 a0 →
        ElabTm syms curMod impMods lctx dctx tctx sa1 a1 →
        ElabTy syms curMod impMods lctx dctx tctx (.id sA sa0 sa1) (.id A a0 a1)

  /-- Declarative `V1` surface-to-core term elaboration relation. -/
  inductive ElabTm (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) :
      (dctx tctx : List Name) → SExpr → Tm dctx.length tctx.length → Prop where
    | var_local {dctx tctx x idx} :
        lookupLocal tctx x = some idx →
        ElabTm syms curMod impMods lctx dctx tctx (.var x []) (.var idx)
    | var_global {dctx tctx x sls c ls} :
        lookupLocal tctx x = none →
        ResolvesGlobal syms curMod impMods x c →
        ElabLvls lctx sls ls →
        ElabTm syms curMod impMods lctx dctx tctx (.var x sls) (.const c ls)
    | qvar {dctx tctx mod x sls c ls} :
        ResolvesQualGlobal syms curMod impMods mod x c →
        ElabLvls lctx sls ls →
        ElabTm syms curMod impMods lctx dctx tctx (.qvar mod x sls) (.const c ls)
    | emptyRec {dctx tctx x sC st C t} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.emptyRec x sC st) (.emptyRec C t)
    | tt {dctx tctx} : ElabTm syms curMod impMods lctx dctx tctx .tt .tt
    | true {dctx tctx} : ElabTm syms curMod impMods lctx dctx tctx .true .true
    | false {dctx tctx} : ElabTm syms curMod impMods lctx dctx tctx .false .false
    | boolRec {dctx tctx x sC st su0 su1 C t u0 u1} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx su0 u0 →
        ElabTm syms curMod impMods lctx dctx tctx su1 u1 →
        ElabTm syms curMod impMods lctx dctx tctx (.boolRec x sC st su0 su1) (.boolRec C t u0 u1)
    | zero {dctx tctx} : ElabTm syms curMod impMods lctx dctx tctx .zero .zero
    | succ {dctx tctx st t} :
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.succ st) (.succ t)
    | natRec {dctx tctx x sC sz k r ss st C z s t} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx sz z →
        ElabTm syms curMod impMods lctx dctx (r :: k :: tctx) ss s →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.natRec x sC sz k r ss st) (.natRec C z s t)
    | inl {dctx tctx st t} :
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.inl st) (.inl t)
    | inr {dctx tctx st t} :
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.inr st) (.inr t)
    | sumRec {dctx tctx x sC a su b sv st C u v t} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx (a :: tctx) su u →
        ElabTm syms curMod impMods lctx dctx (b :: tctx) sv v →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.sumRec x sC a su b sv st) (.sumRec C u v t)
    | lam {dctx tctx x sA st A t} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTm syms curMod impMods lctx dctx (x :: tctx) st t →
        ElabTm syms curMod impMods lctx dctx tctx (.lam x sA st) (.lam A t)
    | app {dctx tctx sf su f u} :
        ElabTm syms curMod impMods lctx dctx tctx sf f →
        ElabTm syms curMod impMods lctx dctx tctx su u →
        ElabTm syms curMod impMods lctx dctx tctx (.app sf su) (.app f u)
    | pair {dctx tctx st su t u} :
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx su u →
        ElabTm syms curMod impMods lctx dctx tctx (.pair st su) (.pair t u)
    | fst {dctx tctx sp p} :
        ElabTm syms curMod impMods lctx dctx tctx sp p →
        ElabTm syms curMod impMods lctx dctx tctx (.fst sp) (.fst p)
    | snd {dctx tctx sp p} :
        ElabTm syms curMod impMods lctx dctx tctx sp p →
        ElabTm syms curMod impMods lctx dctx tctx (.snd sp) (.snd p)
    | plam {dctx tctx i st t} :
        ElabTm syms curMod impMods lctx (i :: dctx) tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.plam i st) (.plam t)
    | papp {dctx tctx sp sr p r} :
        ElabTm syms curMod impMods lctx dctx tctx sp p →
        ElabDim dctx sr r →
        ElabTm syms curMod impMods lctx dctx tctx (.papp sp sr) (.papp p r)
    | abort {dctx tctx} :
        ElabTm syms curMod impMods lctx dctx tctx .abort .abort
    | split {dctx tctx sφ st sψ su φ t ψ u} :
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabCof dctx sψ ψ →
        ElabTm syms curMod impMods lctx dctx tctx su u →
        ElabTm syms curMod impMods lctx dctx tctx (.split sφ st sψ su) (.split φ t ψ u)
    | com {dctx tctx i sA sr sr' sφ j st sb A r r' φ t b} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx (j :: dctx) tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.com i sA sr sr' sφ j st sb) (.com A r r' φ t b)
    | fhcom {dctx tctx sA sr sr' sφ j st sb A r r' φ t b} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx (j :: dctx) tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.fhcom sA sr sr' sφ j st sb) (.fhcom A r r' φ t b)
    | coe {dctx tctx i sA sr sr' sb A r r' b} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.coe i sA sr sr' sb) (Tm.coe A r r' b)
    | hcom {dctx tctx sA sr sr' sφ j st sb A r r' φ t b} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx (j :: dctx) tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.hcom sA sr sr' sφ j st sb) (Tm.hcom A r r' φ t b)
    | ann {dctx tctx st sA t A} :
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTm syms curMod impMods lctx dctx tctx (.ann st sA) (.ann t A)
    | cEmpty {dctx tctx sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx dctx tctx (.cEmpty sl) (.cEmpty l)
    | cUnit {dctx tctx sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx dctx tctx (.cUnit sl) (.cUnit l)
    | cBool {dctx tctx sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx dctx tctx (.cBool sl) (.cBool l)
    | cNat {dctx tctx sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx dctx tctx (.cNat sl) (.cNat l)
    | cU {dctx tctx sl sj l j} :
        ElabLvl lctx sl l →
        ElabLvl lctx sj j →
        ElabTm syms curMod impMods lctx dctx tctx (.cU sl sj) (.cU l j)
    | cSum {dctx tctx sa sb a b} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.cSum sa sb) (.cSum a b)
    | cPi {dctx tctx x sa sb a b} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx (x :: tctx) sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.cPi x sa sb) (.cPi a b)
    | cSigma {dctx tctx x sa sb a b} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx (x :: tctx) sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.cSigma x sa sb) (.cSigma a b)
    | cPathP {dctx tctx i sa sa0 sa1 a a0 a1} :
        ElabTm syms curMod impMods lctx (i :: dctx) tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx sa0 a0 →
        ElabTm syms curMod impMods lctx dctx tctx sa1 a1 →
        ElabTm syms curMod impMods lctx dctx tctx (.cPathP i sa sa0 sa1) (.cPathP a a0 a1)
    | cGlue {dctx tctx sφ st se sb φ t e b} :
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx se e →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.cGlue sφ st se sb) (.cGlue φ t e b)
    | lift {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.lift sa) (.lift a)
    | glueTm {dctx tctx sφ sT se st sB sa φ T e t B a} :
        ElabCof dctx sφ φ →
        ElabTy syms curMod impMods lctx dctx tctx sT T →
        ElabTm syms curMod impMods lctx dctx tctx se e →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTy syms curMod impMods lctx dctx tctx sB B →
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.glueTm sφ sT se st sB sa) (.glueTm φ T e B t a)
    | unglue {dctx tctx sφ se sB sg φ e B g} :
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx dctx tctx se e →
        ElabTy syms curMod impMods lctx dctx tctx sB B →
        ElabTm syms curMod impMods lctx dctx tctx sg g →
        ElabTm syms curMod impMods lctx dctx tctx (.unglue sφ se sB sg) (.unglue φ e B g)
    | nil {dctx tctx} :
        ElabTm syms curMod impMods lctx dctx tctx .nil .nil
    | cons {dctx tctx sh st h t} :
        ElabTm syms curMod impMods lctx dctx tctx sh h →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.cons sh st) (.cons h t)
    | listRec {dctx tctx x sC sz h t r sc sxs C z c xs} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx sz z →
        ElabTm syms curMod impMods lctx dctx (r :: t :: h :: tctx) sc c →
        ElabTm syms curMod impMods lctx dctx tctx sxs xs →
        ElabTm syms curMod impMods lctx dctx tctx (.listRec x sC sz h t r sc sxs) (.listRec C z c xs)
    | cList {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.cList sa) (.cList a)
    | cS1 {dctx tctx sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx dctx tctx (.cS1 sl) (.cS1 l)
    | base {dctx tctx} :
        ElabTm syms curMod impMods lctx dctx tctx .base .base
    | loop {dctx tctx sr r} :
        ElabDim dctx sr r →
        ElabTm syms curMod impMods lctx dctx tctx (.loop sr) (.loop r)
    | s1Rec {dctx tctx x sC sb i sl sx C b l x'} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx (i :: dctx) tctx sl l →
        ElabTm syms curMod impMods lctx dctx tctx sx x' →
        ElabTm syms curMod impMods lctx dctx tctx (.s1Rec x sC sb i sl sx) (.s1Rec C b l x')
    | cSusp {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.cSusp sa) (.cSusp a)
    | north {dctx tctx} :
        ElabTm syms curMod impMods lctx dctx tctx .north .north
    | south {dctx tctx} :
        ElabTm syms curMod impMods lctx dctx tctx .south .south
    | merid {dctx tctx sa sr a r} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabDim dctx sr r →
        ElabTm syms curMod impMods lctx dctx tctx (.merid sa sr) (.merid a r)
    | suspRec {dctx tctx x sC sn ss a i sm sx C nT sT m x'} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx sn nT →
        ElabTm syms curMod impMods lctx dctx tctx ss sT →
        ElabTm syms curMod impMods lctx (i :: dctx) (a :: tctx) sm m →
        ElabTm syms curMod impMods lctx dctx tctx sx x' →
        ElabTm syms curMod impMods lctx dctx tctx (.suspRec x sC sn ss a i sm sx) (.suspRec C nT sT m x')
    | coeSusp {dctx tctx i sA sr sr' sb A r r' b} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.coeSusp i sA sr sr' sb) (.coeSusp A r r' b)
    | cTrunc {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.cTrunc sa) (.cTrunc a)
    | inTrunc {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.inTrunc sa) (.inTrunc a)
    | squash {dctx tctx sx sy sr x y r} :
        ElabTm syms curMod impMods lctx dctx tctx sx x →
        ElabTm syms curMod impMods lctx dctx tctx sy y →
        ElabDim dctx sr r →
        ElabTm syms curMod impMods lctx dctx tctx (.squash sx sy sr) (.squash x y r)
    | truncRec {dctx tctx x sC a sf ssq sx C f sq x'} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx (a :: tctx) sf f →
        ElabTm syms curMod impMods lctx dctx tctx ssq sq →
        ElabTm syms curMod impMods lctx dctx tctx sx x' →
        ElabTm syms curMod impMods lctx dctx tctx (.truncRec x sC a sf ssq sx) (.truncRec C f sq x')
    | coeTrunc {dctx tctx i sA sr sr' sb A r r' b} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.coeTrunc i sA sr sr' sb) (.coeTrunc A r r' b)
    | cId {dctx tctx sa sa0 sa1 a a0 a1} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx sa0 a0 →
        ElabTm syms curMod impMods lctx dctx tctx sa1 a1 →
        ElabTm syms curMod impMods lctx dctx tctx (.cId sa sa0 sa1) (.cId a a0 a1)
    | idIn {dctx tctx sφ sp φ p} :
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx dctx tctx sp p →
        ElabTm syms curMod impMods lctx dctx tctx (.idIn sφ sp) (.idIn φ p)
    | idRec {dctx tctx y p sC sA sa0 sd se C A a0 dTerm e} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTm syms curMod impMods lctx dctx tctx sa0 a0 →
        ElabTy syms curMod impMods lctx dctx (p :: y :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx sd dTerm →
        ElabTm syms curMod impMods lctx dctx tctx se e →
        ElabTm syms curMod impMods lctx dctx tctx (.idRec y p sC sA sa0 sd se) (.idRec A a0 C dTerm e)
    | coeId {dctx tctx i sA sa0 sa1 sr sr' sb A a0 a1 r r' b} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabTm syms curMod impMods lctx (i :: dctx) tctx sa0 a0 →
        ElabTm syms curMod impMods lctx (i :: dctx) tctx sa1 a1 →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.coeId i sA sa0 sa1 sr sr' sb) (.coeId A a0 a1 r r' b)
end

/-- Declarative faithfulness of top-level declaration elaboration: binds the
    declaration's level parameters, statement type, and body/transparency kind. -/
inductive ElaboratesDecl (syms : List SymEntry) (curMod : ModName) (impMods : List ModName) :
    SDecl → Decl → Prop where
  | defDecl {sd : SDecl} {sb : SExpr} {ty : Ty 0 0} {body : Tm 0 0} :
      sd.kind = .defDecl → sd.body = some sb →
      DistinctNames sd.levelParams →
      ElabTy syms curMod impMods sd.levelParams [] [] sd.ty ty →
      ElabTm syms curMod impMods sd.levelParams [] [] sb body →
      ElaboratesDecl syms curMod impMods sd ⟨ty, .defDecl body, sd.levelParams.length⟩
  | opaqueDecl {sd : SDecl} {sb : SExpr} {ty : Ty 0 0} {body : Tm 0 0} :
      sd.kind = .opaqueDecl → sd.body = some sb →
      DistinctNames sd.levelParams →
      ElabTy syms curMod impMods sd.levelParams [] [] sd.ty ty →
      ElabTm syms curMod impMods sd.levelParams [] [] sb body →
      ElaboratesDecl syms curMod impMods sd ⟨ty, .opaqueDecl body, sd.levelParams.length⟩
  | theoremDecl {sd : SDecl} {sb : SExpr} {ty : Ty 0 0} {body : Tm 0 0} :
      sd.kind = .theoremDecl → sd.body = some sb →
      DistinctNames sd.levelParams →
      ElabTy syms curMod impMods sd.levelParams [] [] sd.ty ty →
      ElabTm syms curMod impMods sd.levelParams [] [] sb body →
      ElaboratesDecl syms curMod impMods sd ⟨ty, .opaqueDecl body, sd.levelParams.length⟩
  | axiomDecl {sd : SDecl} {ty : Ty 0 0} :
      sd.kind = .axiomDecl → sd.body = none →
      DistinctNames sd.levelParams →
      ElabTy syms curMod impMods sd.levelParams [] [] sd.ty ty →
      ElaboratesDecl syms curMod impMods sd ⟨ty, .axiomDecl, sd.levelParams.length⟩

/-- Elaborate a surface dimension expression into `Dim dctx.length`. -/
def elabDim (dctx : List Name) (sp : Span) : SDim → Except FrontErr (Dim dctx.length)
  | .zero => .ok .zero
  | .one => .ok .one
  | .var x =>
      match lookupLocal dctx x with
      | some i => .ok (.var i)
      | none => .error (.unknownDimVar sp x)

theorem elabDim_sound {dctx : List Name} {sp : Span} {sr : SDim} {r : Dim dctx.length}
    (h : elabDim dctx sp sr = .ok r) : ElabDim dctx sr r := by
  cases sr with
  | zero => simp [elabDim] at h; subst h; exact .zero
  | one => simp [elabDim] at h; subst h; exact .one
  | var x =>
      simp only [elabDim] at h
      cases hl : lookupLocal dctx x with
      | none => rw [hl] at h; cases h
      | some i => rw [hl] at h; injection h with hr; subst hr; exact .var hl

/-- Elaborate a surface cofibration formula into `Cof dctx.length`. -/
def elabCof (dctx : List Name) (sp : Span) : SCof → Except FrontErr (Cof dctx.length)
  | .eq sr ss => do
      let r ← elabDim dctx sp sr
      let s ← elabDim dctx sp ss
      .ok (.ceq r s)
  | .or sa sb => do
      let a ← elabCof dctx sp sa
      let b ← elabCof dctx sp sb
      .ok (.cor a b)
  | .and sa sb => do
      let a ← elabCof dctx sp sa
      let b ← elabCof dctx sp sb
      .ok (.cand a b)
  | .all i sa => do
      let a ← elabCof (i :: dctx) sp sa
      .ok (.call a)

theorem elabCof_sound {sp : Span} :
    ∀ {dctx : List Name} {sc : SCof} {c : Cof dctx.length},
      elabCof dctx sp sc = .ok c → ElabCof dctx sc c
  | _, .eq _ _, _, h => by
      simp only [elabCof] at h
      obtain ⟨r, hr, h1⟩ := except_bind_ok h
      obtain ⟨s, hs, h2⟩ := except_bind_ok h1
      injection h2 with hc; subst hc
      exact .eq (elabDim_sound hr) (elabDim_sound hs)
  | _, .or _ _, _, h => by
      simp only [elabCof] at h
      obtain ⟨a, ha, h1⟩ := except_bind_ok h
      obtain ⟨b, hb, h2⟩ := except_bind_ok h1
      injection h2 with hc; subst hc
      exact .or (elabCof_sound ha) (elabCof_sound hb)
  | _, .and _ _, _, h => by
      simp only [elabCof] at h
      obtain ⟨a, ha, h1⟩ := except_bind_ok h
      obtain ⟨b, hb, h2⟩ := except_bind_ok h1
      injection h2 with hc; subst hc
      exact .and (elabCof_sound ha) (elabCof_sound hb)
  | _, .all _ _, _, h => by
      simp only [elabCof] at h
      obtain ⟨a, ha, h1⟩ := except_bind_ok h
      injection h1 with hc; subst hc
      exact .all (elabCof_sound ha)

/-- Elaborate a surface universe level expression against declaration level parameters `lctx`. -/
def elabLvl (lctx : List Name) (sp : Span) : SLvl → Except FrontErr Lvl
  | .nat n => .ok (.ofNat n)
  | .var x =>
      match lookupLocal lctx x with
      | some i => .ok (.lvar i.val)
      | none => .error (.unknownLevelVar sp x)
  | .succ sl => do
      let l ← elabLvl lctx sp sl
      .ok (.succ l)
  | .lmax sa sb => do
      let a ← elabLvl lctx sp sa
      let b ← elabLvl lctx sp sb
      .ok (.lmax a b)

theorem elabLvl_sound {lctx : List Name} {sp : Span} :
    ∀ {sl : SLvl} {l : Lvl}, elabLvl lctx sp sl = .ok l → ElabLvl lctx sl l
  | .nat _, _, h => by simp [elabLvl] at h; subst h; exact .nat
  | .var x, _, h => by
      simp only [elabLvl] at h
      cases hl : lookupLocal lctx x with
      | none => rw [hl] at h; cases h
      | some i => rw [hl] at h; injection h with hl'; subst hl'; exact .var hl
  | .succ _, _, h => by
      simp only [elabLvl] at h
      obtain ⟨l, hl, h1⟩ := except_bind_ok h
      injection h1 with hr; subst hr
      exact .succ (elabLvl_sound hl)
  | .lmax _ _, _, h => by
      simp only [elabLvl] at h
      obtain ⟨a, ha, h1⟩ := except_bind_ok h
      obtain ⟨b, hb, h2⟩ := except_bind_ok h1
      injection h2 with hr; subst hr
      exact .lmax (elabLvl_sound ha) (elabLvl_sound hb)

/-- Elaborate a list of surface universe levels against `lctx`. -/
def elabLvls (lctx : List Name) (sp : Span) : List SLvl → Except FrontErr (List Lvl)
  | [] => .ok []
  | sl :: rest => do
      let l ← elabLvl lctx sp sl
      let ls ← elabLvls lctx sp rest
      .ok (l :: ls)

theorem elabLvls_sound {lctx : List Name} {sp : Span} :
    ∀ {sls : List SLvl} {ls : List Lvl}, elabLvls lctx sp sls = .ok ls → ElabLvls lctx sls ls
  | [], _, h => by simp [elabLvls] at h; subst h; exact .nil
  | _ :: _, _, h => by
      simp only [elabLvls] at h
      obtain ⟨l, hl, h1⟩ := except_bind_ok h
      obtain ⟨ls, hls, h2⟩ := except_bind_ok h1
      injection h2 with hr; subst hr
      exact .cons (elabLvl_sound hl) (elabLvls_sound hls)

private def hasName (x : Name) : List Name → Bool
  | [] => false
  | y :: ys => if x = y then true else hasName x ys

private theorem hasName_false_iff {x : Name} :
    ∀ {xs : List Name}, hasName x xs = false → ∀ y ∈ xs, x ≠ y
  | [], _, _, hy => nomatch hy
  | y :: ys, h, z, hz => by
      simp only [hasName] at h
      by_cases hxy : x = y
      · simp [hxy] at h
      · simp [hxy] at h
        cases List.mem_cons.mp hz with
        | inl heq => subst heq; exact hxy
        | inr htail => exact hasName_false_iff h z htail

/-- Check that declaration level parameters are pairwise distinct. -/
def checkDistinctNames (sp : Span) : List Name → Except FrontErr Unit
  | [] => .ok ()
  | x :: xs =>
      if hasName x xs then .error (.duplicateLevelParam sp x)
      else checkDistinctNames sp xs

theorem checkDistinctNames_sound {sp : Span} :
    ∀ {xs : List Name}, checkDistinctNames sp xs = .ok () → DistinctNames xs
  | [], _ => trivial
  | x :: xs, h => by
      simp only [checkDistinctNames] at h
      cases hh : hasName x xs with
      | true => rw [hh] at h; simp at h
      | false =>
          rw [hh] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact ⟨hasName_false_iff hh, checkDistinctNames_sound h⟩

mutual
  /-- Structurally recursive `V1` type elaborator. -/
  def elabTy (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) (sp : Span) (dctx tctx : List Name) :
      SExpr → Except FrontErr (Ty dctx.length tctx.length)
    | .empty => .ok .empty
    | .unit => .ok .unit
    | .bool => .ok .bool
    | .nat => .ok .nat
    | .sum sA sB => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        .ok (.sum A B)
    | .pi x sA sB => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let B ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sB
        .ok (.pi A B)
    | .sigma x sA sB => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let B ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sB
        .ok (.sigma A B)
    | .pathP i sA sa0 sa1 => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        .ok (.pathP A a0 a1)
    | .u sl => do
        let l ← elabLvl lctx sp sl
        .ok (.u l)
    | .el sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.el a)
    | .glue sφ sT se sB => do
        let φ ← elabCof dctx sp sφ
        let T ← elabTy syms curMod impMods lctx sp dctx tctx sT
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        .ok (.glue φ T e B)
    | .list sA => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        .ok (.list A)
    | .s1 => .ok .s1
    | .susp sA => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        .ok (.susp A)
    | .trunc sA => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        .ok (.trunc A)
    | .id sA sa0 sa1 => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        .ok (.id A a0 a1)
    | _ => .error (.expectedType sp)

  /-- Structurally recursive `V1` term elaborator. -/
  def elabTm (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) (sp : Span) (dctx tctx : List Name) :
      SExpr → Except FrontErr (Tm dctx.length tctx.length)
    | .var x sls =>
        match lookupLocal tctx x with
        | some idx =>
            match sls with
            | [] => .ok (.var idx)
            | _ :: _ => .error (.expectedTerm sp)
        | none => do
            let c ← resolveGlobal syms curMod impMods sp x
            let ls ← elabLvls lctx sp sls
            .ok (.const c ls)
    | .qvar mod x sls => do
        let c ← resolveQualGlobal syms curMod impMods sp mod x
        let ls ← elabLvls lctx sp sls
        .ok (.const c ls)
    | .emptyRec x sC st => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.emptyRec C t)
    | .tt => .ok .tt
    | .true => .ok .true
    | .false => .ok .false
    | .boolRec x sC st su0 su1 => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let u0 ← elabTm syms curMod impMods lctx sp dctx tctx su0
        let u1 ← elabTm syms curMod impMods lctx sp dctx tctx su1
        .ok (.boolRec C t u0 u1)
    | .zero => .ok .zero
    | .succ st => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.succ t)
    | .natRec x sC sz k r ss st => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let z ← elabTm syms curMod impMods lctx sp dctx tctx sz
        let s ← elabTm syms curMod impMods lctx sp dctx (r :: k :: tctx) ss
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.natRec C z s t)
    | .inl st => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.inl t)
    | .inr st => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.inr t)
    | .sumRec x sC a su b sv st => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let u ← elabTm syms curMod impMods lctx sp dctx (a :: tctx) su
        let v ← elabTm syms curMod impMods lctx sp dctx (b :: tctx) sv
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.sumRec C u v t)
    | .lam x sA st => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let t ← elabTm syms curMod impMods lctx sp dctx (x :: tctx) st
        .ok (.lam A t)
    | .app sf su => do
        let f ← elabTm syms curMod impMods lctx sp dctx tctx sf
        let u ← elabTm syms curMod impMods lctx sp dctx tctx su
        .ok (.app f u)
    | .pair st su => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let u ← elabTm syms curMod impMods lctx sp dctx tctx su
        .ok (.pair t u)
    | .fst sp' => do
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        .ok (.fst p)
    | .snd sp' => do
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        .ok (.snd p)
    | .plam i st => do
        let t ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx st
        .ok (.plam t)
    | .papp sp' sr => do
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        let r ← elabDim dctx sp sr
        .ok (.papp p r)
    | .abort => .ok .abort
    | .split sφ st sψ su => do
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let ψ ← elabCof dctx sp sψ
        let u ← elabTm syms curMod impMods lctx sp dctx tctx su
        .ok (.split φ t ψ u)
    | .com i sA sr sr' sφ j st sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp (j :: dctx) tctx st
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.com A r r' φ t b)
    | .fhcom sA sr sr' sφ j st sb => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp (j :: dctx) tctx st
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.fhcom A r r' φ t b)
    | .coe i sA sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (Tm.coe A r r' b)
    | .hcom sA sr sr' sφ j st sb => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp (j :: dctx) tctx st
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (Tm.hcom A r r' φ t b)
    | .ann st sA => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        .ok (.ann t A)
    | .cEmpty sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cEmpty l)
    | .cUnit sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cUnit l)
    | .cBool sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cBool l)
    | .cNat sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cNat l)
    | .cU sl sj => do
        let l ← elabLvl lctx sp sl
        let j ← elabLvl lctx sp sj
        .ok (.cU l j)
    | .cSum sa sb => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.cSum a b)
    | .cPi x sa sb => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let b ← elabTm syms curMod impMods lctx sp dctx (x :: tctx) sb
        .ok (.cPi a b)
    | .cSigma x sa sb => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let b ← elabTm syms curMod impMods lctx sp dctx (x :: tctx) sb
        .ok (.cSigma a b)
    | .cPathP i sa sa0 sa1 => do
        let a ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sa
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        .ok (.cPathP a a0 a1)
    | .cGlue sφ st se sb => do
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.cGlue φ t e b)
    | .lift sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.lift a)
    | .glueTm sφ sT se st sB sa => do
        let φ ← elabCof dctx sp sφ
        let T ← elabTy syms curMod impMods lctx sp dctx tctx sT
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.glueTm φ T e B t a)
    | .unglue sφ se sB sg => do
        let φ ← elabCof dctx sp sφ
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        let g ← elabTm syms curMod impMods lctx sp dctx tctx sg
        .ok (.unglue φ e B g)
    | .nil => .ok .nil
    | .cons sh st => do
        let h ← elabTm syms curMod impMods lctx sp dctx tctx sh
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.cons h t)
    | .listRec x sC sz h t r sc sxs => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let z ← elabTm syms curMod impMods lctx sp dctx tctx sz
        let c ← elabTm syms curMod impMods lctx sp dctx (r :: t :: h :: tctx) sc
        let xs ← elabTm syms curMod impMods lctx sp dctx tctx sxs
        .ok (.listRec C z c xs)
    | .cList sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.cList a)
    | .cS1 sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cS1 l)
    | .base => .ok .base
    | .loop sr => do
        let r ← elabDim dctx sp sr
        .ok (.loop r)
    | .s1Rec x sC sb i sl sx => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        let l ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sl
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.s1Rec C b l x')
    | .cSusp sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.cSusp a)
    | .north => .ok .north
    | .south => .ok .south
    | .merid sa sr => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let r ← elabDim dctx sp sr
        .ok (.merid a r)
    | .suspRec x sC sn ss a i sm sx => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let nT ← elabTm syms curMod impMods lctx sp dctx tctx sn
        let sT ← elabTm syms curMod impMods lctx sp dctx tctx ss
        let m ← elabTm syms curMod impMods lctx sp (i :: dctx) (a :: tctx) sm
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.suspRec C nT sT m x')
    | .coeSusp i sA sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coeSusp A r r' b)
    | .cTrunc sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.cTrunc a)
    | .inTrunc sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.inTrunc a)
    | .squash sx sy sr => do
        let x ← elabTm syms curMod impMods lctx sp dctx tctx sx
        let y ← elabTm syms curMod impMods lctx sp dctx tctx sy
        let r ← elabDim dctx sp sr
        .ok (.squash x y r)
    | .truncRec x sC a sf ssq sx => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let f ← elabTm syms curMod impMods lctx sp dctx (a :: tctx) sf
        let sq ← elabTm syms curMod impMods lctx sp dctx tctx ssq
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.truncRec C f sq x')
    | .coeTrunc i sA sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coeTrunc A r r' b)
    | .cId sa sa0 sa1 => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        .ok (.cId a a0 a1)
    | .idIn sφ sp' => do
        let φ ← elabCof dctx sp sφ
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        .ok (.idIn φ p)
    | .idRec y p sC sA sa0 sd se => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let C ← elabTy syms curMod impMods lctx sp dctx (p :: y :: tctx) sC
        let dTerm ← elabTm syms curMod impMods lctx sp dctx tctx sd
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        .ok (.idRec A a0 C dTerm e)
    | .coeId i sA sa0 sa1 sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let a0 ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sa1
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coeId A a0 a1 r r' b)
    | _ => .error (.expectedTerm sp)
end

mutual
  theorem elabTy_sound {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
      {lctx : List Name} {sp : Span} {dctx tctx : List Name} :
      ∀ {se : SExpr} {A : Ty dctx.length tctx.length},
        elabTy syms curMod impMods lctx sp dctx tctx se = .ok A →
        ElabTy syms curMod impMods lctx dctx tctx se A
    | .empty, _, h => by simp [elabTy] at h; subst h; exact .empty
    | .unit, _, h => by simp [elabTy] at h; subst h; exact .unit
    | .bool, _, h => by simp [elabTy] at h; subst h; exact .bool
    | .nat, _, h => by simp [elabTy] at h; subst h; exact .nat
    | .sum sA sB, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨B, hB, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .sum (elabTy_sound hA) (elabTy_sound hB)
    | .pi x sA sB, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨B, hB, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .pi (elabTy_sound hA) (elabTy_sound hB)
    | .sigma x sA sB, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨B, hB, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .sigma (elabTy_sound hA) (elabTy_sound hB)
    | .pathP i sA sa0 sa1, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨a0, ha0, h2⟩ := except_bind_ok h1
        obtain ⟨a1, ha1, h3⟩ := except_bind_ok h2
        injection h3 with hE; subst hE
        exact .pathP (elabTy_sound hA) (elabTm_sound ha0) (elabTm_sound ha1)
    | .u sl, _, h => by
        simp only [elabTy] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .u (elabLvl_sound hl)
    | .el sa, _, h => by
        simp only [elabTy] at h
        obtain ⟨a, ha, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .el (elabTm_sound ha)
    | .glue sφ sT se sB, _, h => by
        simp only [elabTy] at h
        obtain ⟨φ, hφ, h1⟩ := except_bind_ok h
        obtain ⟨T, hT, h2⟩ := except_bind_ok h1
        obtain ⟨e, he, h3⟩ := except_bind_ok h2
        obtain ⟨B, hB, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .glue (elabCof_sound hφ) (elabTy_sound hT) (elabTm_sound he) (elabTy_sound hB)
    | .list sA, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .list (elabTy_sound hA)
    | .s1, _, h => by simp [elabTy] at h; subst h; exact .s1
    | .susp sA, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .susp (elabTy_sound hA)
    | .trunc sA, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .trunc (elabTy_sound hA)
    | .id sA sa0 sa1, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨a0, h0, h2⟩ := except_bind_ok h1
        obtain ⟨a1, h1', h3⟩ := except_bind_ok h2
        injection h3 with hE; subst hE
        exact .id (elabTy_sound hA) (elabTm_sound h0) (elabTm_sound h1')
    | .var _ _, _, h | .qvar _ _ _, _, h | .emptyRec _ _ _, _, h | .tt, _, h
    | .true, _, h | .false, _, h | .boolRec _ _ _ _ _, _, h | .zero, _, h
    | .succ _, _, h | .natRec _ _ _ _ _ _ _, _, h | .inl _, _, h | .inr _, _, h
    | .sumRec _ _ _ _ _ _ _, _, h | .lam _ _ _, _, h | .app _ _, _, h
    | .pair _ _, _, h | .fst _, _, h | .snd _, _, h | .plam _ _, _, h
    | .papp _ _, _, h | .abort, _, h | .split _ _ _ _, _, h
    | .com _ _ _ _ _ _ _ _, _, h | .fhcom _ _ _ _ _ _ _, _, h
    | .coe _ _ _ _ _, _, h | .hcom _ _ _ _ _ _ _, _, h | .ann _ _, _, h
    | .cEmpty _, _, h | .cUnit _, _, h | .cBool _, _, h | .cNat _, _, h
    | .cU _ _, _, h | .cSum _ _, _, h | .cPi _ _ _, _, h | .cSigma _ _ _, _, h
    | .cPathP _ _ _ _, _, h | .cGlue _ _ _ _, _, h | .lift _, _, h
    | .glueTm _ _ _ _ _ _, _, h | .unglue _ _ _ _, _, h
    | .nil, _, h | .cons _ _, _, h | .listRec _ _ _ _ _ _ _ _, _, h | .cList _, _, h
    | .cS1 _, _, h | .base, _, h | .loop _, _, h | .s1Rec _ _ _ _ _ _, _, h
    | .cSusp _, _, h | .north, _, h | .south, _, h | .merid _ _, _, h
    | .suspRec _ _ _ _ _ _ _ _, _, h | .coeSusp _ _ _ _ _, _, h
    | .cTrunc _, _, h | .inTrunc _, _, h | .squash _ _ _, _, h
    | .truncRec _ _ _ _ _ _, _, h | .coeTrunc _ _ _ _ _, _, h
    | .cId _ _ _, _, h | .idIn _ _, _, h
    | .idRec _ _ _ _ _ _ _, _, h | .coeId _ _ _ _ _ _ _, _, h => by
        simp [elabTy] at h

  theorem elabTm_sound {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
      {lctx : List Name} {sp : Span} {dctx tctx : List Name} :
      ∀ {se : SExpr} {t : Tm dctx.length tctx.length},
        elabTm syms curMod impMods lctx sp dctx tctx se = .ok t →
        ElabTm syms curMod impMods lctx dctx tctx se t
    | .var x sls, _, h => by
        simp only [elabTm] at h
        cases hl : lookupLocal tctx x with
        | some idx =>
            rw [hl] at h
            cases sls with
            | nil =>
                injection h with ht; subst ht
                exact .var_local hl
            | cons _ _ => cases h
        | none =>
            rw [hl] at h
            obtain ⟨c, hc, h1⟩ := except_bind_ok h
            obtain ⟨ls, hls, h2⟩ := except_bind_ok h1
            injection h2 with ht; subst ht
            exact .var_global hl (resolveGlobal_sound hc) (elabLvls_sound hls)
    | .qvar mod x sls, _, h => by
        simp only [elabTm] at h
        obtain ⟨c, hc, h1⟩ := except_bind_ok h
        obtain ⟨ls, hls, h2⟩ := except_bind_ok h1
        injection h2 with ht; subst ht
        exact .qvar (resolveQualGlobal_sound hc) (elabLvls_sound hls)
    | .emptyRec x sC st, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨t, ht, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .emptyRec (elabTy_sound hC) (elabTm_sound ht)
    | .tt, _, h => by simp [elabTm] at h; subst h; exact .tt
    | .true, _, h => by simp [elabTm] at h; subst h; exact .true
    | .false, _, h => by simp [elabTm] at h; subst h; exact .false
    | .boolRec x sC st su0 su1, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨t, ht, h2⟩ := except_bind_ok h1
        obtain ⟨u0, hu0, h3⟩ := except_bind_ok h2
        obtain ⟨u1, hu1, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .boolRec (elabTy_sound hC) (elabTm_sound ht) (elabTm_sound hu0) (elabTm_sound hu1)
    | .zero, _, h => by simp [elabTm] at h; subst h; exact .zero
    | .succ st, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .succ (elabTm_sound ht)
    | .natRec x sC sz k r ss st, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨z, hz, h2⟩ := except_bind_ok h1
        obtain ⟨s, hs, h3⟩ := except_bind_ok h2
        obtain ⟨t, ht, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .natRec (elabTy_sound hC) (elabTm_sound hz) (elabTm_sound hs) (elabTm_sound ht)
    | .inl st, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .inl (elabTm_sound ht)
    | .inr st, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .inr (elabTm_sound ht)
    | .sumRec x sC a su b sv st, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨u, hu, h2⟩ := except_bind_ok h1
        obtain ⟨v, hv, h3⟩ := except_bind_ok h2
        obtain ⟨t, ht, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .sumRec (elabTy_sound hC) (elabTm_sound hu) (elabTm_sound hv) (elabTm_sound ht)
    | .lam x sA st, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨t, ht, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .lam (elabTy_sound hA) (elabTm_sound ht)
    | .app sf su, _, h => by
        simp only [elabTm] at h
        obtain ⟨f, hf, h1⟩ := except_bind_ok h
        obtain ⟨u, hu, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .app (elabTm_sound hf) (elabTm_sound hu)
    | .pair st su, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        obtain ⟨u, hu, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .pair (elabTm_sound ht) (elabTm_sound hu)
    | .fst sp', _, h => by
        simp only [elabTm] at h
        obtain ⟨p, hp, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .fst (elabTm_sound hp)
    | .snd sp', _, h => by
        simp only [elabTm] at h
        obtain ⟨p, hp, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .snd (elabTm_sound hp)
    | .plam i st, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .plam (elabTm_sound ht)
    | .papp sp' sr, _, h => by
        simp only [elabTm] at h
        obtain ⟨p, hp, h1⟩ := except_bind_ok h
        obtain ⟨r, hr, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .papp (elabTm_sound hp) (elabDim_sound hr)
    | .abort, _, h => by simp [elabTm] at h; subst h; exact .abort
    | .split sφ st sψ su, _, h => by
        simp only [elabTm] at h
        obtain ⟨φ, hφ, h1⟩ := except_bind_ok h
        obtain ⟨t, ht, h2⟩ := except_bind_ok h1
        obtain ⟨ψ, hψ, h3⟩ := except_bind_ok h2
        obtain ⟨u, hu, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .split (elabCof_sound hφ) (elabTm_sound ht) (elabCof_sound hψ) (elabTm_sound hu)
    | .com i sA sr sr' sφ j st sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hr, h2⟩ := except_bind_ok h1
        obtain ⟨r', hr', h3⟩ := except_bind_ok h2
        obtain ⟨φ, hφ, h4⟩ := except_bind_ok h3
        obtain ⟨t, ht, h5⟩ := except_bind_ok h4
        obtain ⟨b, hb, h6⟩ := except_bind_ok h5
        injection h6 with hE; subst hE
        exact .com (elabTy_sound hA) (elabDim_sound hr) (elabDim_sound hr')
          (elabCof_sound hφ) (elabTm_sound ht) (elabTm_sound hb)
    | .fhcom sA sr sr' sφ j st sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hr, h2⟩ := except_bind_ok h1
        obtain ⟨r', hr', h3⟩ := except_bind_ok h2
        obtain ⟨φ, hφ, h4⟩ := except_bind_ok h3
        obtain ⟨t, ht, h5⟩ := except_bind_ok h4
        obtain ⟨b, hb, h6⟩ := except_bind_ok h5
        injection h6 with hE; subst hE
        exact .fhcom (elabTy_sound hA) (elabDim_sound hr) (elabDim_sound hr')
          (elabCof_sound hφ) (elabTm_sound ht) (elabTm_sound hb)
    | .coe i sA sr sr' sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hr, h2⟩ := except_bind_ok h1
        obtain ⟨r', hr', h3⟩ := except_bind_ok h2
        obtain ⟨b, hb, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .coe (elabTy_sound hA) (elabDim_sound hr) (elabDim_sound hr') (elabTm_sound hb)
    | .hcom sA sr sr' sφ j st sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hr, h2⟩ := except_bind_ok h1
        obtain ⟨r', hr', h3⟩ := except_bind_ok h2
        obtain ⟨φ, hφ, h4⟩ := except_bind_ok h3
        obtain ⟨t, ht, h5⟩ := except_bind_ok h4
        obtain ⟨b, hb, h6⟩ := except_bind_ok h5
        injection h6 with hE; subst hE
        exact .hcom (elabTy_sound hA) (elabDim_sound hr) (elabDim_sound hr')
          (elabCof_sound hφ) (elabTm_sound ht) (elabTm_sound hb)
    | .ann st sA, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        obtain ⟨A, hA, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .ann (elabTm_sound ht) (elabTy_sound hA)
    | .cEmpty sl, _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .cEmpty (elabLvl_sound hl)
    | .cUnit sl, _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .cUnit (elabLvl_sound hl)
    | .cBool sl, _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .cBool (elabLvl_sound hl)
    | .cNat sl, _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .cNat (elabLvl_sound hl)
    | .cU sl sj, _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        obtain ⟨j, hj, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .cU (elabLvl_sound hl) (elabLvl_sound hj)
    | .cSum sa sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, ha, h1⟩ := except_bind_ok h
        obtain ⟨b, hb, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .cSum (elabTm_sound ha) (elabTm_sound hb)
    | .cPi x sa sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, ha, h1⟩ := except_bind_ok h
        obtain ⟨b, hb, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .cPi (elabTm_sound ha) (elabTm_sound hb)
    | .cSigma x sa sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, ha, h1⟩ := except_bind_ok h
        obtain ⟨b, hb, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .cSigma (elabTm_sound ha) (elabTm_sound hb)
    | .cPathP i sa sa0 sa1, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, ha, h1⟩ := except_bind_ok h
        obtain ⟨a0, ha0, h2⟩ := except_bind_ok h1
        obtain ⟨a1, ha1, h3⟩ := except_bind_ok h2
        injection h3 with hE; subst hE
        exact .cPathP (elabTm_sound ha) (elabTm_sound ha0) (elabTm_sound ha1)
    | .cGlue sφ st se sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨φ, hφ, h1⟩ := except_bind_ok h
        obtain ⟨t, ht, h2⟩ := except_bind_ok h1
        obtain ⟨e, he, h3⟩ := except_bind_ok h2
        obtain ⟨b, hb, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .cGlue (elabCof_sound hφ) (elabTm_sound ht) (elabTm_sound he) (elabTm_sound hb)
    | .lift sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, ha, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .lift (elabTm_sound ha)
    | .glueTm sφ sT se st sB sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨φ, hφ, h1⟩ := except_bind_ok h
        obtain ⟨T, hT, h2⟩ := except_bind_ok h1
        obtain ⟨e, he, h3⟩ := except_bind_ok h2
        obtain ⟨t, ht, h4⟩ := except_bind_ok h3
        obtain ⟨B, hB, h5⟩ := except_bind_ok h4
        obtain ⟨a, ha, h6⟩ := except_bind_ok h5
        injection h6 with hE; subst hE
        exact .glueTm (elabCof_sound hφ) (elabTy_sound hT) (elabTm_sound he)
          (elabTm_sound ht) (elabTy_sound hB) (elabTm_sound ha)
    | .unglue sφ se sB sg, _, h => by
        simp only [elabTm] at h
        obtain ⟨φ, hφ, h1⟩ := except_bind_ok h
        obtain ⟨e, he, h2⟩ := except_bind_ok h1
        obtain ⟨B, hB, h3⟩ := except_bind_ok h2
        obtain ⟨g, hg, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .unglue (elabCof_sound hφ) (elabTm_sound he) (elabTy_sound hB) (elabTm_sound hg)
    | .nil, _, h => by
        simp only [elabTm] at h; injection h with ht; subst ht; exact .nil
    | .cons sh st, _, h => by
        simp only [elabTm] at h
        obtain ⟨hd, hH, h1⟩ := except_bind_ok h
        obtain ⟨tl, hT, h2⟩ := except_bind_ok h1
        injection h2 with ht; subst ht
        exact .cons (elabTm_sound hH) (elabTm_sound hT)
    | .listRec x sC sz h0 t0 r0 sc sxs, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨z, hZ, h2⟩ := except_bind_ok h1
        obtain ⟨c, hSc, h3⟩ := except_bind_ok h2
        obtain ⟨xs, hXs, h4⟩ := except_bind_ok h3
        injection h4 with ht; subst ht
        exact .listRec (elabTy_sound hC) (elabTm_sound hZ) (elabTm_sound hSc) (elabTm_sound hXs)
    | .cList sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .cList (elabTm_sound hA)
    | .cS1 sl, _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .cS1 (elabLvl_sound hl)
    | .base, _, h => by
        simp only [elabTm] at h; injection h with ht; subst ht; exact .base
    | .loop sr, _, h => by
        simp only [elabTm] at h
        obtain ⟨r, hR, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .loop (elabDim_sound hR)
    | .s1Rec x sC sb i sl sx, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨b, hB, h2⟩ := except_bind_ok h1
        obtain ⟨l, hL, h3⟩ := except_bind_ok h2
        obtain ⟨x', hX, h4⟩ := except_bind_ok h3
        injection h4 with ht; subst ht
        exact .s1Rec (elabTy_sound hC) (elabTm_sound hB) (elabTm_sound hL) (elabTm_sound hX)
    | .cSusp sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .cSusp (elabTm_sound hA)
    | .north, _, h => by
        simp only [elabTm] at h; injection h with ht; subst ht; exact .north
    | .south, _, h => by
        simp only [elabTm] at h; injection h with ht; subst ht; exact .south
    | .merid sa sr, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hR, h2⟩ := except_bind_ok h1
        injection h2 with ht; subst ht
        exact .merid (elabTm_sound hA) (elabDim_sound hR)
    | .suspRec x sC sn ss a i sm sx, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨nT, hN, h2⟩ := except_bind_ok h1
        obtain ⟨sT, hS, h3⟩ := except_bind_ok h2
        obtain ⟨m, hM, h4⟩ := except_bind_ok h3
        obtain ⟨x', hX, h5⟩ := except_bind_ok h4
        injection h5 with ht; subst ht
        exact .suspRec (elabTy_sound hC) (elabTm_sound hN) (elabTm_sound hS) (elabTm_sound hM) (elabTm_sound hX)
    | .coeSusp i sA sr sr' sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hR, h2⟩ := except_bind_ok h1
        obtain ⟨r', hR', h3⟩ := except_bind_ok h2
        obtain ⟨b, hB, h4⟩ := except_bind_ok h3
        injection h4 with ht; subst ht
        exact .coeSusp (elabTy_sound hA) (elabDim_sound hR) (elabDim_sound hR') (elabTm_sound hB)
    | .cTrunc sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .cTrunc (elabTm_sound hA)
    | .inTrunc sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .inTrunc (elabTm_sound hA)
    | .squash sx sy sr, _, h => by
        simp only [elabTm] at h
        obtain ⟨x, hX, h1⟩ := except_bind_ok h
        obtain ⟨y, hY, h2⟩ := except_bind_ok h1
        obtain ⟨r, hR, h3⟩ := except_bind_ok h2
        injection h3 with ht; subst ht
        exact .squash (elabTm_sound hX) (elabTm_sound hY) (elabDim_sound hR)
    | .truncRec x sC a sf ssq sx, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨f, hF, h2⟩ := except_bind_ok h1
        obtain ⟨sq, hSq, h3⟩ := except_bind_ok h2
        obtain ⟨x', hX, h4⟩ := except_bind_ok h3
        injection h4 with ht; subst ht
        exact .truncRec (elabTy_sound hC) (elabTm_sound hF) (elabTm_sound hSq) (elabTm_sound hX)
    | .coeTrunc i sA sr sr' sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hR, h2⟩ := except_bind_ok h1
        obtain ⟨r', hR', h3⟩ := except_bind_ok h2
        obtain ⟨b, hB, h4⟩ := except_bind_ok h3
        injection h4 with ht; subst ht
        exact .coeTrunc (elabTy_sound hA) (elabDim_sound hR) (elabDim_sound hR') (elabTm_sound hB)
    | .cId sa sa0 sa1, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        obtain ⟨a0, h0, h2⟩ := except_bind_ok h1
        obtain ⟨a1, h1', h3⟩ := except_bind_ok h2
        injection h3 with ht; subst ht
        exact .cId (elabTm_sound hA) (elabTm_sound h0) (elabTm_sound h1')
    | .idIn sφ sp', _, h => by
        simp only [elabTm] at h
        obtain ⟨φ, hφ, h1⟩ := except_bind_ok h
        obtain ⟨p, hP, h2⟩ := except_bind_ok h1
        injection h2 with ht; subst ht
        exact .idIn (elabCof_sound hφ) (elabTm_sound hP)
    | .idRec y p sC sA sa0 sd se, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨a0, h0, h2⟩ := except_bind_ok h1
        obtain ⟨C, hC, h3⟩ := except_bind_ok h2
        obtain ⟨dTerm, hD, h4⟩ := except_bind_ok h3
        obtain ⟨e, hE, h5⟩ := except_bind_ok h4
        injection h5 with ht; subst ht
        exact .idRec (elabTy_sound hA) (elabTm_sound h0) (elabTy_sound hC) (elabTm_sound hD) (elabTm_sound hE)
    | .coeId i sA sa0 sa1 sr sr' sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨a0, h0, h2⟩ := except_bind_ok h1
        obtain ⟨a1, h1', h3⟩ := except_bind_ok h2
        obtain ⟨r, hR, h4⟩ := except_bind_ok h3
        obtain ⟨r', hR', h5⟩ := except_bind_ok h4
        obtain ⟨b, hB, h6⟩ := except_bind_ok h5
        injection h6 with ht; subst ht
        exact .coeId (elabTy_sound hA) (elabTm_sound h0) (elabTm_sound h1')
          (elabDim_sound hR) (elabDim_sound hR') (elabTm_sound hB)
    | .empty, _, h | .unit, _, h | .bool, _, h | .nat, _, h
    | .sum _ _, _, h | .pi _ _ _, _, h | .sigma _ _ _, _, h | .pathP _ _ _ _, _, h
    | .u _, _, h | .el _, _, h | .glue _ _ _ _, _, h | .list _, _, h | .s1, _, h
    | .susp _, _, h | .trunc _, _, h | .id _ _ _, _, h => by
        simp [elabTm] at h
end

/-- Elaborate a top-level surface declaration into a core `Decl`. -/
def elabDecl (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (sd : SDecl) : Except FrontErr Decl := do
  checkDistinctNames sd.span sd.levelParams
  let lctx := sd.levelParams
  let ty ← elabTy syms curMod impMods lctx sd.span [] [] sd.ty
  match sd.kind, sd.body with
  | .defDecl, some sb => do
      let body ← elabTm syms curMod impMods lctx sd.span [] [] sb
      .ok ⟨ty, .defDecl body, lctx.length⟩
  | .opaqueDecl, some sb => do
      let body ← elabTm syms curMod impMods lctx sd.span [] [] sb
      .ok ⟨ty, .opaqueDecl body, lctx.length⟩
  | .theoremDecl, some sb => do
      let body ← elabTm syms curMod impMods lctx sd.span [] [] sb
      .ok ⟨ty, .opaqueDecl body, lctx.length⟩
  | .axiomDecl, none =>
      .ok ⟨ty, .axiomDecl, lctx.length⟩
  | _, _ => .error (.expectedTerm sd.span)

theorem elabDecl_sound {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {sd : SDecl} {d : Decl}
    (h : elabDecl syms curMod impMods sd = .ok d) :
    ElaboratesDecl syms curMod impMods sd d := by
  unfold elabDecl at h
  obtain ⟨u, hDist, h0⟩ := except_bind_ok h
  cases u
  obtain ⟨ty, hTy, h1⟩ := except_bind_ok h0
  have hD := checkDistinctNames_sound hDist
  cases hk : sd.kind with
  | defDecl =>
      cases hb : sd.body with
      | none => rw [hk, hb] at h1; cases h1
      | some sb =>
          rw [hk, hb] at h1
          obtain ⟨body, hBody, h2⟩ := except_bind_ok h1
          injection h2 with hd; subst hd
          exact .defDecl hk hb hD (elabTy_sound hTy) (elabTm_sound hBody)
  | opaqueDecl =>
      cases hb : sd.body with
      | none => rw [hk, hb] at h1; cases h1
      | some sb =>
          rw [hk, hb] at h1
          obtain ⟨body, hBody, h2⟩ := except_bind_ok h1
          injection h2 with hd; subst hd
          exact .opaqueDecl hk hb hD (elabTy_sound hTy) (elabTm_sound hBody)
  | theoremDecl =>
      cases hb : sd.body with
      | none => rw [hk, hb] at h1; cases h1
      | some sb =>
          rw [hk, hb] at h1
          obtain ⟨body, hBody, h2⟩ := except_bind_ok h1
          injection h2 with hd; subst hd
          exact .theoremDecl hk hb hD (elabTy_sound hTy) (elabTm_sound hBody)
  | axiomDecl =>
      cases hb : sd.body with
      | some sb => rw [hk, hb] at h1; cases h1
      | none =>
          rw [hk, hb] at h1
          injection h1 with hd; subst hd
          exact .axiomDecl hk hb hD (elabTy_sound hTy)

/-! ## 5. Syntactic Dependencies & Transitive Assumption Ledger -/

mutual
  /-- Direct `DeclId` references occurring syntactically in a core type. -/
  def tyDeps {d n : Nat} : Ty d n → List DeclId
    | .empty | .unit | .bool | .nat | .u _ | .s1 => []
    | .el a => tmDeps a
    | .glue _ T e B => tyDeps T ++ tmDeps e ++ tyDeps B
    | .sum A B => tyDeps A ++ tyDeps B
    | .pi A B => tyDeps A ++ tyDeps B
    | .sigma A B => tyDeps A ++ tyDeps B
    | .pathP A a0 a1 => tyDeps A ++ tmDeps a0 ++ tmDeps a1
    | .list A => tyDeps A
    | .susp A => tyDeps A
    | .trunc A => tyDeps A
    | .id A a0 a1 => tyDeps A ++ tmDeps a0 ++ tmDeps a1

  /-- Direct `DeclId` references occurring syntactically in a core term. -/
  def tmDeps {d n : Nat} : Tm d n → List DeclId
    | .var _ => []
    | .const c _ => [c]
    | .emptyRec C t => tyDeps C ++ tmDeps t
    | .tt | .true | .false | .zero => []
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .cS1 _ => []
    | .cSum a b | .cPi a b | .cSigma a b => tmDeps a ++ tmDeps b
    | .cPathP a a0 a1 => tmDeps a ++ tmDeps a0 ++ tmDeps a1
    | .cGlue _ t e b => tmDeps t ++ tmDeps e ++ tmDeps b
    | .lift a => tmDeps a
    | .glueTm _ T e B t a => tyDeps T ++ tmDeps e ++ tyDeps B ++ tmDeps t ++ tmDeps a
    | .unglue _ e B g => tmDeps e ++ tyDeps B ++ tmDeps g
    | .boolRec C t u0 u1 => tyDeps C ++ tmDeps t ++ tmDeps u0 ++ tmDeps u1
    | .succ t => tmDeps t
    | .natRec C z s t => tyDeps C ++ tmDeps z ++ tmDeps s ++ tmDeps t
    | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _ => tmDeps t
    | .sumRec C u v t => tyDeps C ++ tmDeps u ++ tmDeps v ++ tmDeps t
    | .lam A t => tyDeps A ++ tmDeps t
    | .app f u | .pair f u => tmDeps f ++ tmDeps u
    | .ann t A => tmDeps t ++ tyDeps A
    | .abort => []
    | .split _ t _ u => tmDeps t ++ tmDeps u
    | .com A _ _ _ t b | .fhcom A _ _ _ t b => tyDeps A ++ tmDeps t ++ tmDeps b
    | .nil => []
    | .cons h t => tmDeps h ++ tmDeps t
    | .listRec C z c xs => tyDeps C ++ tmDeps z ++ tmDeps c ++ tmDeps xs
    | .cList a => tmDeps a
    | .base | .loop _ => []
    | .s1Rec C b l x => tyDeps C ++ tmDeps b ++ tmDeps l ++ tmDeps x
    | .north | .south => []
    | .merid a _ => tmDeps a
    | .suspRec C nT sT m x => tyDeps C ++ tmDeps nT ++ tmDeps sT ++ tmDeps m ++ tmDeps x
    | .coeSusp A _ _ b => tyDeps A ++ tmDeps b
    | .cSusp a => tmDeps a
    | .inTrunc a => tmDeps a
    | .squash x y _ => tmDeps x ++ tmDeps y
    | .truncRec C f sq x => tyDeps C ++ tmDeps f ++ tmDeps sq ++ tmDeps x
    | .coeTrunc A _ _ b => tyDeps A ++ tmDeps b
    | .cTrunc a => tmDeps a
    | .idIn _ p => tmDeps p
    | .idRec A a0 C dTerm e => tyDeps A ++ tmDeps a0 ++ tyDeps C ++ tmDeps dTerm ++ tmDeps e
    | .coeId A a0 a1 _ _ b => tyDeps A ++ tmDeps a0 ++ tmDeps a1 ++ tmDeps b
    | .cId a a0 a1 => tmDeps a ++ tmDeps a0 ++ tmDeps a1
end

/-- Direct `DeclId` references occurring in a core declaration's type or body. -/
def declDeps (d : Decl) : List DeclId :=
  match d.kind with
  | .defDecl body => tyDeps d.ty ++ tmDeps body
  | .opaqueDecl body => tyDeps d.ty ++ tmDeps body
  | .axiomDecl => tyDeps d.ty

mutual
  private theorem tyDeps_dsubst {k d n : Nat} (σ : DSub k d) :
      ∀ (A : Ty d n), tyDeps (A.dsubst σ) = tyDeps A
    | .empty | .unit | .bool | .nat | .u _ | .s1 => rfl
    | .el a => by simp [Ty.dsubst, tyDeps, tmDeps_dsubst σ a]
    | .glue _ T e B => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ T, tmDeps_dsubst σ e, tyDeps_dsubst σ B]
    | .sum A B | .pi A B | .sigma A B => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ A, tyDeps_dsubst σ B]
    | .pathP A a0 a1 => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst (DSub.lift σ) A, tmDeps_dsubst σ a0, tmDeps_dsubst σ a1]
    | .list A => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ A]
    | .susp A => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ A]
    | .trunc A => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ A]
    | .id A a0 a1 => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ A, tmDeps_dsubst σ a0, tmDeps_dsubst σ a1]

  private theorem tmDeps_dsubst {k d n : Nat} (σ : DSub k d) :
      ∀ (t : Tm d n), tmDeps (t.dsubst σ) = tmDeps t
    | .var _ | .const _ _ | .tt | .true | .false | .zero | .abort
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .cS1 _ | .base | .loop _
    | .north | .south => rfl
    | .cSum a b | .cPi a b | .cSigma a b => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ a, tmDeps_dsubst σ b]
    | .cPathP a a0 a1 => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst (DSub.lift σ) a, tmDeps_dsubst σ a0, tmDeps_dsubst σ a1]
    | .cGlue _ t e b => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ t, tmDeps_dsubst σ e, tmDeps_dsubst σ b]
    | .lift a => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ a]
    | .glueTm _ T e B t a => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ T, tmDeps_dsubst σ e, tyDeps_dsubst σ B,
          tmDeps_dsubst σ t, tmDeps_dsubst σ a]
    | .unglue _ e B g => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ e, tyDeps_dsubst σ B, tmDeps_dsubst σ g]
    | .emptyRec C t | .lam C t => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ t]
    | .boolRec C t u0 u1 => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ t, tmDeps_dsubst σ u0, tmDeps_dsubst σ u1]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .papp t _ | .merid t _ | .cSusp t
    | .inTrunc t | .cTrunc t => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ t]
    | .plam t => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst (DSub.lift σ) t]
    | .natRec C z s t | .sumRec C z s t => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ z, tmDeps_dsubst σ s, tmDeps_dsubst σ t]
    | .app f u | .pair f u | .split _ f _ u => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ f, tmDeps_dsubst σ u]
    | .ann t A => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ t, tyDeps_dsubst σ A]
    | .com A _ _ _ t b => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst (DSub.lift σ) A, tmDeps_dsubst (DSub.lift σ) t, tmDeps_dsubst σ b]
    | .fhcom A _ _ _ t b => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ A, tmDeps_dsubst (DSub.lift σ) t, tmDeps_dsubst σ b]
    | .nil => rfl
    | .cons h t => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ h, tmDeps_dsubst σ t]
    | .listRec C z c xs => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ z, tmDeps_dsubst σ c, tmDeps_dsubst σ xs]
    | .cList a => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ a]
    | .s1Rec C b l x => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ b, tmDeps_dsubst (DSub.lift σ) l,
          tmDeps_dsubst σ x]
    | .suspRec C nT sT m x => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ nT, tmDeps_dsubst σ sT,
          tmDeps_dsubst (DSub.lift σ) m, tmDeps_dsubst σ x]
    | .coeSusp A _ _ b => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst (DSub.lift σ) A, tmDeps_dsubst σ b]
    | .squash x y _ => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ x, tmDeps_dsubst σ y]
    | .truncRec C f sq x => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ f, tmDeps_dsubst σ sq, tmDeps_dsubst σ x]
    | .coeTrunc A _ _ b => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst (DSub.lift σ) A, tmDeps_dsubst σ b]
    | .idIn _ p => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ p]
    | .idRec A a0 C dTerm e => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ A, tmDeps_dsubst σ a0, tyDeps_dsubst σ C,
          tmDeps_dsubst σ dTerm, tmDeps_dsubst σ e]
    | .coeId A a0 a1 _ _ b => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst (DSub.lift σ) A, tmDeps_dsubst (DSub.lift σ) a0,
          tmDeps_dsubst (DSub.lift σ) a1, tmDeps_dsubst σ b]
    | .cId a a0 a1 => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ a, tmDeps_dsubst σ a0, tmDeps_dsubst σ a1]
end

mutual
  private theorem elabTy_deps_lt {syms : List SymEntry} {curMod : ModName}
      {impMods : List ModName} {lctx : List Name} {bound : Nat}
      (hB : ∀ e ∈ syms, e.declId < bound) :
      ∀ {dctx tctx : List Name} {se : SExpr} {A : Ty dctx.length tctx.length},
        ElabTy syms curMod impMods lctx dctx tctx se A →
        ∀ dep ∈ tyDeps A, dep < bound
    | _, _, _, _, .empty, _, h => nomatch h
    | _, _, _, _, .unit, _, h => nomatch h
    | _, _, _, _, .bool, _, h => nomatch h
    | _, _, _, _, .nat, _, h => nomatch h
    | _, _, _, _, .sum hA hB', dep, h => by
        simp only [tyDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTy_deps_lt hB hB' dep h2
    | _, _, _, _, .pi hA hB', dep, h => by
        simp only [tyDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTy_deps_lt hB hB' dep h2
    | _, _, _, _, .sigma hA hB', dep, h => by
        simp only [tyDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTy_deps_lt hB hB' dep h2
    | _, _, _, _, .pathP hA ha0 ha1, dep, h => by
        simp only [tyDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTm_deps_lt hB ha0 dep h2
        · exact elabTm_deps_lt hB ha1 dep h3
    | _, _, _, _, .u _, _, h => nomatch h
    | _, _, _, _, .el ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .glue _ hT he hB', dep, h => by
        simp only [tyDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTy_deps_lt hB hT dep h1
        · exact elabTm_deps_lt hB he dep h2
        · exact elabTy_deps_lt hB hB' dep h3
    | _, _, _, _, .list hA, dep, h => elabTy_deps_lt hB hA dep h
    | _, _, _, _, .s1, _, h => nomatch h
    | _, _, _, _, .susp hA, dep, h => elabTy_deps_lt hB hA dep h
    | _, _, _, _, .trunc hA, dep, h => elabTy_deps_lt hB hA dep h
    | _, _, _, _, .id hA h0 h1, dep, h => by
        simp only [tyDeps, List.mem_append] at h
        rcases h with (h1' | h2') | h3'
        · exact elabTy_deps_lt hB hA dep h1'
        · exact elabTm_deps_lt hB h0 dep h2'
        · exact elabTm_deps_lt hB h1 dep h3'

  private theorem elabTm_deps_lt {syms : List SymEntry} {curMod : ModName}
      {impMods : List ModName} {lctx : List Name} {bound : Nat}
      (hB : ∀ e ∈ syms, e.declId < bound) :
      ∀ {dctx tctx : List Name} {se : SExpr} {t : Tm dctx.length tctx.length},
        ElabTm syms curMod impMods lctx dctx tctx se t →
        ∀ dep ∈ tmDeps t, dep < bound
    | _, _, _, _, .var_local _, _, h => nomatch h
    | _, _, _, _, .var_global _ hres _, dep, h => by
        simp only [tmDeps, List.mem_singleton] at h
        subst h
        obtain ⟨e, he, hc⟩ := hres.mem_syms
        rw [← hc]; exact hB e he
    | _, _, _, _, .qvar hres _, dep, h => by
        simp only [tmDeps, List.mem_singleton] at h
        subst h
        obtain ⟨e, he, hc⟩ := hres.mem_syms
        rw [← hc]; exact hB e he
    | _, _, _, _, .emptyRec hC ht, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hC dep h1
        | inr h2 => exact elabTm_deps_lt hB ht dep h2
    | _, _, _, _, .tt, _, h => nomatch h
    | _, _, _, _, .true, _, h => nomatch h
    | _, _, _, _, .false, _, h => nomatch h
    | _, _, _, _, .boolRec hC ht hu0 hu1, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB ht dep h2
        · exact elabTm_deps_lt hB hu0 dep h3
        · exact elabTm_deps_lt hB hu1 dep h4
    | _, _, _, _, .zero, _, h => nomatch h
    | _, _, _, _, .succ ht, dep, h => elabTm_deps_lt hB ht dep h
    | _, _, _, _, .natRec hC hz hs ht, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hz dep h2
        · exact elabTm_deps_lt hB hs dep h3
        · exact elabTm_deps_lt hB ht dep h4
    | _, _, _, _, .inl ht, dep, h => elabTm_deps_lt hB ht dep h
    | _, _, _, _, .inr ht, dep, h => elabTm_deps_lt hB ht dep h
    | _, _, _, _, .sumRec hC hu hv ht, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hu dep h2
        · exact elabTm_deps_lt hB hv dep h3
        · exact elabTm_deps_lt hB ht dep h4
    | _, _, _, _, .lam hA ht, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTm_deps_lt hB ht dep h2
    | _, _, _, _, .app hf hu, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB hf dep h1
        | inr h2 => exact elabTm_deps_lt hB hu dep h2
    | _, _, _, _, .pair ht hu, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB ht dep h1
        | inr h2 => exact elabTm_deps_lt hB hu dep h2
    | _, _, _, _, .fst hp, dep, h => elabTm_deps_lt hB hp dep h
    | _, _, _, _, .snd hp, dep, h => elabTm_deps_lt hB hp dep h
    | _, _, _, _, .plam ht, dep, h => elabTm_deps_lt hB ht dep h
    | _, _, _, _, .papp hp _, dep, h => elabTm_deps_lt hB hp dep h
    | _, _, _, _, .abort, _, h => nomatch h
    | _, _, _, _, .split _ ht _ hu, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB ht dep h1
        | inr h2 => exact elabTm_deps_lt hB hu dep h2
    | _, _, _, _, .com hA _ _ _ ht hb, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTm_deps_lt hB ht dep h2
        · exact elabTm_deps_lt hB hb dep h3
    | _, _, _, _, .fhcom hA _ _ _ ht hb, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTm_deps_lt hB ht dep h2
        · exact elabTm_deps_lt hB hb dep h3
    | _, _, _, _, .coe hA _ _ hb, dep, h => by
        simp only [Tm.coe, tmDeps, List.append_nil, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTm_deps_lt hB hb dep h2
    | _, _, _, _, .hcom hA _ _ _ ht hb, dep, h => by
        simp only [Tm.hcom, tmDeps, tyDeps_dsubst, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTm_deps_lt hB ht dep h2
        · exact elabTm_deps_lt hB hb dep h3
    | _, _, _, _, .ann ht hA, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB ht dep h1
        | inr h2 => exact elabTy_deps_lt hB hA dep h2
    | _, _, _, _, .cEmpty _, _, h | _, _, _, _, .cUnit _, _, h | _, _, _, _, .cBool _, _, h
    | _, _, _, _, .cNat _, _, h | _, _, _, _, .cU _ _, _, h => nomatch h
    | _, _, _, _, .cSum ha hb, dep, h | _, _, _, _, .cPi ha hb, dep, h
    | _, _, _, _, .cSigma ha hb, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB ha dep h1
        | inr h2 => exact elabTm_deps_lt hB hb dep h2
    | _, _, _, _, .cPathP ha ha0 ha1, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTm_deps_lt hB ha dep h1
        · exact elabTm_deps_lt hB ha0 dep h2
        · exact elabTm_deps_lt hB ha1 dep h3
    | _, _, _, _, .cGlue _ ht he hb, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTm_deps_lt hB ht dep h1
        · exact elabTm_deps_lt hB he dep h2
        · exact elabTm_deps_lt hB hb dep h3
    | _, _, _, _, .lift ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .glueTm _ hT he ht hB' ha, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (((h1 | h2) | h3) | h4) | h5
        · exact elabTy_deps_lt hB hT dep h1
        · exact elabTm_deps_lt hB he dep h2
        · exact elabTy_deps_lt hB hB' dep h3
        · exact elabTm_deps_lt hB ht dep h4
        · exact elabTm_deps_lt hB ha dep h5
    | _, _, _, _, .unglue _ he hB' hg, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTm_deps_lt hB he dep h1
        · exact elabTy_deps_lt hB hB' dep h2
        · exact elabTm_deps_lt hB hg dep h3
    | _, _, _, _, .nil, _, h => nomatch h
    | _, _, _, _, .cons hh ht, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB hh dep h1
        | inr h2 => exact elabTm_deps_lt hB ht dep h2
    | _, _, _, _, .listRec hC hz hc hxs, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hz dep h2
        · exact elabTm_deps_lt hB hc dep h3
        · exact elabTm_deps_lt hB hxs dep h4
    | _, _, _, _, .cList ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .cS1 _, _, h => nomatch h
    | _, _, _, _, .base, _, h => nomatch h
    | _, _, _, _, .loop _, _, h => nomatch h
    | _, _, _, _, .s1Rec hC hb hl hx, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hb dep h2
        · exact elabTm_deps_lt hB hl dep h3
        · exact elabTm_deps_lt hB hx dep h4
    | _, _, _, _, .cSusp ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .north, _, h => nomatch h
    | _, _, _, _, .south, _, h => nomatch h
    | _, _, _, _, .merid ha _, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .suspRec hC hn hs hm hx, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (((h1 | h2) | h3) | h4) | h5
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hn dep h2
        · exact elabTm_deps_lt hB hs dep h3
        · exact elabTm_deps_lt hB hm dep h4
        · exact elabTm_deps_lt hB hx dep h5
    | _, _, _, _, .coeSusp hA _ _ hb, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTm_deps_lt hB hb dep h2
    | _, _, _, _, .cTrunc ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .inTrunc ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .squash hx hy _, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB hx dep h1
        | inr h2 => exact elabTm_deps_lt hB hy dep h2
    | _, _, _, _, .truncRec hC hf hsq hx, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hf dep h2
        · exact elabTm_deps_lt hB hsq dep h3
        · exact elabTm_deps_lt hB hx dep h4
    | _, _, _, _, .coeTrunc hA _ _ hb, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTm_deps_lt hB hb dep h2
    | _, _, _, _, .cId ha h0 h1, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1' | h2') | h3'
        · exact elabTm_deps_lt hB ha dep h1'
        · exact elabTm_deps_lt hB h0 dep h2'
        · exact elabTm_deps_lt hB h1 dep h3'
    | _, _, _, _, .idIn _ hp, dep, h => elabTm_deps_lt hB hp dep h
    | _, _, _, _, .idRec hA h0 hC hd he, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (((h1 | h2) | h3) | h4) | h5
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTm_deps_lt hB h0 dep h2
        · exact elabTy_deps_lt hB hC dep h3
        · exact elabTm_deps_lt hB hd dep h4
        · exact elabTm_deps_lt hB he dep h5
    | _, _, _, _, .coeId hA h0 h1 _ _ hb, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1' | h2') | h3') | h4'
        · exact elabTy_deps_lt hB hA dep h1'
        · exact elabTm_deps_lt hB h0 dep h2'
        · exact elabTm_deps_lt hB h1 dep h3'
        · exact elabTm_deps_lt hB hb dep h4'
end

private theorem elabDecl_deps_lt {syms : List SymEntry} {curMod : ModName}
    {impMods : List ModName} {bound : Nat}
    (hB : ∀ e ∈ syms, e.declId < bound)
    {sd : SDecl} {d : Decl} (hElab : ElaboratesDecl syms curMod impMods sd d) :
    ∀ dep ∈ declDeps d, dep < bound := by
  cases hElab with
  | defDecl _ _ _ hTy hBody | opaqueDecl _ _ _ hTy hBody | theoremDecl _ _ _ hTy hBody =>
      intro dep hmem
      simp only [declDeps, List.mem_append] at hmem
      cases hmem with
      | inl h1 => exact elabTy_deps_lt hB hTy dep h1
      | inr h2 => exact elabTm_deps_lt hB hBody dep h2
  | axiomDecl _ _ _ hTy =>
      intro dep hmem
      exact elabTy_deps_lt hB hTy dep hmem

/-- Constructive `DeclId` list membership. -/
def memId (c : DeclId) : List DeclId → Bool
  | [] => false
  | x :: xs => if c = x then true else memId c xs

theorem memId_true_iff {c : DeclId} : ∀ {xs : List DeclId}, memId c xs = true ↔ c ∈ xs
  | [] => by simp [memId]
  | x :: xs => by
      simp only [memId, List.mem_cons]
      by_cases h : c = x
      · subst h; simp
      · simp [h, memId_true_iff]

/-- Deduplicating insertion into a `DeclId` list. -/
def insertId (c : DeclId) (xs : List DeclId) : List DeclId :=
  if memId c xs then xs else c :: xs

theorem mem_insertId_iff {a c : DeclId} {xs : List DeclId} :
    a ∈ insertId c xs ↔ a = c ∨ a ∈ xs := by
  unfold insertId
  cases hm : memId c xs with
  | true =>
      have hc : c ∈ xs := memId_true_iff.mp hm
      simp only [↓reduceIte]
      constructor
      · exact Or.inr
      · rintro (rfl | ha)
        · exact hc
        · exact ha
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]

/-- Deduplicating union of two `DeclId` lists. -/
def unionIds : List DeclId → List DeclId → List DeclId
  | [], ys => ys
  | x :: xs, ys => unionIds xs (insertId x ys)

theorem mem_unionIds_iff {a : DeclId} :
    ∀ {xs ys : List DeclId}, a ∈ unionIds xs ys ↔ a ∈ xs ∨ a ∈ ys
  | [], ys => by simp [unionIds]
  | x :: xs, ys => by
      simp only [unionIds, mem_unionIds_iff, mem_insertId_iff, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

/-- Look up the cached transitive axiom list for `c` in `ledger`. -/
def lookupAssumptions : List (DeclId × List DeclId) → DeclId → List DeclId
  | [], _ => []
  | (k, v) :: rest, c => if c = k then v else lookupAssumptions rest c

theorem lookupAssumptions_cons_eq (k : DeclId) (v : List DeclId)
    (rest : List (DeclId × List DeclId)) :
    lookupAssumptions ((k, v) :: rest) k = v := by
  simp [lookupAssumptions]

theorem lookupAssumptions_cons_ne {k c : DeclId} (hne : c ≠ k)
    (v : List DeclId) (rest : List (DeclId × List DeclId)) :
    lookupAssumptions ((k, v) :: rest) c = lookupAssumptions rest c := by
  simp [lookupAssumptions, hne]

/-- Collect the union of transitive assumptions across a list of direct dependencies. -/
def collectDepAssumps (ledger : List (DeclId × List DeclId)) :
    List DeclId → List DeclId → List DeclId
  | [], acc => acc
  | dep :: rest, acc => collectDepAssumps ledger rest (unionIds (lookupAssumptions ledger dep) acc)

private theorem mem_collectDepAssumps_iff {ledger : List (DeclId × List DeclId)} {a : DeclId} :
    ∀ {deps acc : List DeclId},
      a ∈ collectDepAssumps ledger deps acc ↔
        (∃ dep ∈ deps, a ∈ lookupAssumptions ledger dep) ∨ a ∈ acc
  | [], acc => by simp [collectDepAssumps]
  | dep0 :: rest, acc => by
      simp only [collectDepAssumps, mem_collectDepAssumps_iff, mem_unionIds_iff]
      constructor
      · rintro (⟨dep, hmem, ha⟩ | (ha0 | hacc))
        · exact Or.inl ⟨dep, List.mem_cons_of_mem dep0 hmem, ha⟩
        · exact Or.inl ⟨dep0, List.mem_cons_self .., ha0⟩
        · exact Or.inr hacc
      · rintro (⟨dep, hmem, ha⟩ | hacc)
        · cases List.mem_cons.mp hmem with
          | inl heq => subst heq; exact Or.inr (Or.inl ha)
          | inr htail => exact Or.inl ⟨dep, htail, ha⟩
        · exact Or.inr (Or.inr hacc)

/-- Compute the transitive axiom list for a new declaration `d` at index `c`. -/
def computeDeclAssumps (ledger : List (DeclId × List DeclId)) (c : DeclId) (d : Decl) :
    List DeclId :=
  let depAssumps := collectDepAssumps ledger (declDeps d) []
  match d.kind with
  | .axiomDecl => insertId c depAssumps
  | _ => depAssumps

/-- Soundness and completeness of the transitive assumption ledger for `S`:
    1. Every recorded assumption is an `axiomDecl` in `S`.
    2. Every `axiomDecl` records itself.
    3. Every declaration inherits all assumptions of every declaration it references. -/
def AssumptionsSound (S : Sig) (ledger : List (DeclId × List DeclId)) : Prop :=
  (∀ c a, a ∈ lookupAssumptions ledger c → ∃ ty u, S.lookup a = some ⟨ty, .axiomDecl, u⟩) ∧
  (∀ c ty u, S.lookup c = some ⟨ty, .axiomDecl, u⟩ → c ∈ lookupAssumptions ledger c) ∧
  (∀ c d dep a, S.lookup c = some d → dep ∈ declDeps d →
    a ∈ lookupAssumptions ledger dep → a ∈ lookupAssumptions ledger c)

private theorem assumptionsSound_nil : AssumptionsSound .nil [] := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ h; simp [lookupAssumptions] at h
  · intro _ _ _ h; cases h
  · intro _ _ _ _ h; cases h

private theorem assumptionsSound_snoc {S : Sig} {ledger : List (DeclId × List DeclId)} {d : Decl}
    (hSound : AssumptionsSound S ledger)
    (hSigDeps : ∀ c d', S.lookup c = some d' → ∀ dep ∈ declDeps d', dep < S.len)
    (hNewDeps : ∀ dep ∈ declDeps d, dep < S.len) :
    AssumptionsSound (S.snoc d) ((S.len, computeDeclAssumps ledger S.len d) :: ledger) := by
  obtain ⟨hAllAx, hSelfAx, hClosed⟩ := hSound
  let v := computeDeclAssumps ledger S.len d
  have hv_mem : ∀ a, a ∈ v ↔
      (d.kind = .axiomDecl ∧ a = S.len) ∨
      (∃ dep ∈ declDeps d, a ∈ lookupAssumptions ledger dep) := by
    intro a
    change a ∈ computeDeclAssumps ledger S.len d ↔ _
    unfold computeDeclAssumps
    cases hk : d.kind with
    | axiomDecl =>
        simp only [mem_insertId_iff, mem_collectDepAssumps_iff, List.not_mem_nil, or_false,
          true_and]
    | defDecl _ | opaqueDecl _ =>
        simp only [mem_collectDepAssumps_iff, List.not_mem_nil, or_false, reduceCtorEq, false_and,
          false_or]
  refine ⟨?_, ?_, ?_⟩
  · -- Clause 1: every recorded assumption is an axiom in `S.snoc d`
    intro c a ha
    by_cases hc : c = S.len
    · subst hc
      rw [lookupAssumptions_cons_eq] at ha
      cases (hv_mem a).mp ha with
      | inl hax =>
          obtain ⟨hk, rfl⟩ := hax
          refine ⟨d.ty, d.levelParams, ?_⟩
          rw [Sig.lookup_snoc_eq]
          cases d; simp only at hk; subst hk; rfl
      | inr hdep =>
          obtain ⟨dep, _, haDep⟩ := hdep
          obtain ⟨ty, u, hLook⟩ := hAllAx dep a haDep
          exact ⟨ty, u, Sig.lookup_snoc_of_some hLook⟩
    · rw [lookupAssumptions_cons_ne hc] at ha
      obtain ⟨ty, u, hLook⟩ := hAllAx c a ha
      exact ⟨ty, u, Sig.lookup_snoc_of_some hLook⟩
  · -- Clause 2: every axiom records itself
    intro c ty u hLook
    by_cases hc : c = S.len
    · subst hc
      rw [Sig.lookup_snoc_eq] at hLook
      injection hLook with hd
      rw [lookupAssumptions_cons_eq]
      exact (hv_mem S.len).mpr (Or.inl ⟨by rw [hd], rfl⟩)
    · rw [Sig.lookup_snoc_of_ne hc] at hLook
      rw [lookupAssumptions_cons_ne hc]
      exact hSelfAx c ty u hLook
  · -- Clause 3: closed under syntactic references
    intro c d' dep a hLook hDep haDep
    by_cases hc : c = S.len
    · subst hc
      rw [Sig.lookup_snoc_eq] at hLook
      injection hLook with hd; subst hd
      have hDepNe : dep ≠ S.len := Nat.ne_of_lt (hNewDeps dep hDep)
      rw [lookupAssumptions_cons_ne hDepNe] at haDep
      rw [lookupAssumptions_cons_eq]
      exact (hv_mem a).mpr (Or.inr ⟨dep, hDep, haDep⟩)
    · rw [Sig.lookup_snoc_of_ne hc] at hLook
      have hDepNe : dep ≠ S.len := Nat.ne_of_lt (hSigDeps c d' hLook dep hDep)
      rw [lookupAssumptions_cons_ne hDepNe] at haDep
      rw [lookupAssumptions_cons_ne hc]
      exact hClosed c d' dep a hLook hDep haDep

/-! ## 6. Complete Multi-Module Checker & 6-Clause Soundness Theorem -/

/-- Verified record of one elaborated and kernel-checked top-level declaration. -/
structure CheckedDecl where
  mod : ModName
  source : SDecl
  declId : DeclId
  core : Decl
  symsBefore : List SymEntry
  impMods : List ModName
  assumptions : List DeclId
  deriving DecidableEq, Repr

/-- Complete verified output of `checkCharModules`. -/
structure CheckCharReport where
  modules : List SModule
  decls : List CheckedDecl
  syms : List SymEntry
  sig : Sig
  ledger : List (DeclId × List DeclId)
  deriving DecidableEq, Repr

/-- Exact source-order sequence of `(moduleName, SDecl)` across a module list. -/
def allSourceDecls (mods : List SModule) : List (ModName × SDecl) :=
  mods.foldr (fun m acc => (m.decls.map (fun d => (m.name, d))) ++ acc) []

/-- Internal accumulator state while checking modules and declarations in order. -/
structure CheckState where
  revDecls : List CheckedDecl
  syms : List SymEntry
  sig : Sig
  ledger : List (DeclId × List DeclId)

def initCheckState : CheckState :=
  { revDecls := [], syms := [], sig := .nil, ledger := [] }

/-- Elaborate, kernel-check, and record one top-level declaration. -/
def checkOneDecl (fuel : Nat) (curMod : ModName) (impMods : List ModName)
    (st : CheckState) (sd : SDecl) : Except FrontErr CheckState :=
  if hasDecl st.syms curMod sd.name then
    .error (.duplicateDecl sd.span curMod sd.name)
  else do
    let coreDecl ← elabDecl st.syms curMod impMods sd
    match checkDecl fuel st.sig coreDecl with
    | .error kerr => .error (.kernelError sd.span curMod sd.name kerr)
    | .outOfFuel stage => .error (.kernelOutOfFuel sd.span curMod sd.name stage)
    | .ok () =>
        let c := st.sig.len
        let assumps := computeDeclAssumps st.ledger c coreDecl
        let cd : CheckedDecl := {
          mod := curMod
          source := sd
          declId := c
          core := coreDecl
          symsBefore := st.syms
          impMods := impMods
          assumptions := assumps
        }
        let entry : SymEntry := {
          mod := curMod
          name := sd.name
          declId := c
          kind := sd.kind
        }
        .ok {
          revDecls := cd :: st.revDecls
          syms := entry :: st.syms
          sig := st.sig.snoc coreDecl
          ledger := (c, assumps) :: st.ledger
        }

/-- Check all declarations of a single module in exact source order. -/
def checkModDecls (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    CheckState → List SDecl → Except FrontErr CheckState
  | st, [] => .ok st
  | st, sd :: rest => do
      let st' ← checkOneDecl fuel curMod impMods st sd
      checkModDecls fuel curMod impMods st' rest

/-- Check a topologically ordered list of modules in exact order. -/
def checkModList (fuel : Nat) : CheckState → List SModule → Except FrontErr CheckState
  | st, [] => .ok st
  | st, m :: rest => do
      let st' ← checkModDecls fuel m.name (m.imports.map Prod.snd) st m.decls
      checkModList fuel st' rest

/-- Complete state invariant maintained across `checkOneDecl`, `checkModDecls`, and `checkModList`. -/
private structure StateInv (modsAll : List SModule) (st : CheckState) : Prop where
  sigWf : SigWf st.sig
  lenEq : st.sig.len = st.revDecls.length
  symsLt : ∀ e ∈ st.syms, e.declId < st.sig.len
  symsUnique : ∀ e1 ∈ st.syms, ∀ e2 ∈ st.syms, e1.mod = e2.mod → e1.name = e2.name → e1 = e2
  symsMatch : ∀ e ∈ st.syms, ∃ cd ∈ st.revDecls,
    cd.mod = e.mod ∧ cd.source.name = e.name ∧ cd.declId = e.declId ∧ cd.source.kind = e.kind
  sigDepsLt : ∀ c d, st.sig.lookup c = some d → ∀ dep ∈ declDeps d, dep < st.sig.len
  assumps : AssumptionsSound st.sig st.ledger
  declsOk : ∀ cd ∈ st.revDecls,
    st.sig.lookup cd.declId = some cd.core ∧
    cd.assumptions = lookupAssumptions st.ledger cd.declId ∧
    ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
    (∃ m ∈ modsAll, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)

private theorem stateInv_init (modsAll : List SModule) : StateInv modsAll initCheckState where
  sigWf := .nil
  lenEq := rfl
  symsLt := fun _ h => nomatch h
  symsUnique := fun _ h => nomatch h
  symsMatch := fun _ h => nomatch h
  sigDepsLt := fun _ _ h => nomatch h
  assumps := assumptionsSound_nil
  declsOk := fun _ h => nomatch h

private theorem checkOneDecl_sound {modsAll : List SModule} {fuel : Nat}
    {m : SModule} (hm : m ∈ modsAll)
    {st st' : CheckState} {sd : SDecl}
    (hInv : StateInv modsAll st)
    (h : checkOneDecl fuel m.name (m.imports.map Prod.snd) st sd = .ok st') :
    StateInv modsAll st' ∧
    st'.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) =
      st.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) ++ [(m.name, sd)] := by
  unfold checkOneDecl at h
  cases hdup : hasDecl st.syms m.name sd.name with
  | true =>
      rw [hdup] at h
      simp only [↓reduceIte] at h
      cases h
  | false =>
      rw [hdup] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨coreDecl, hElab, h1⟩ := except_bind_ok h
      cases hchk : checkDecl fuel st.sig coreDecl with
      | error kerr => rw [hchk] at h1; cases h1
      | outOfFuel stage => rw [hchk] at h1; cases h1
      | ok u =>
          cases u
          rw [hchk] at h1
          injection h1 with hst; subst hst
          have hElabRel := elabDecl_sound hElab
          have hNewDeps := elabDecl_deps_lt hInv.symsLt hElabRel
          have hFreshDecl := hasDecl_false_iff.mp hdup
          refine ⟨?_, ?_⟩
          · refine {
              sigWf := checkDecl_sound hInv.sigWf fuel coreDecl hchk
              lenEq := by simp [Sig.len, hInv.lenEq]
              symsLt := ?_
              symsUnique := ?_
              symsMatch := ?_
              sigDepsLt := ?_
              assumps := assumptionsSound_snoc hInv.assumps hInv.sigDepsLt hNewDeps
              declsOk := ?_
            }
            · intro e he
              cases List.mem_cons.mp he with
              | inl heq => subst heq; exact Nat.lt_succ_self _
              | inr htail => exact Nat.lt_succ_of_lt (hInv.symsLt e htail)
            · intro e1 he1 e2 he2 hmod hnm
              cases List.mem_cons.mp he1 with
              | inl h1 =>
                  subst h1
                  cases List.mem_cons.mp he2 with
                  | inl h2 => subst h2; rfl
                  | inr ht2 =>
                      exact False.elim (hFreshDecl e2 ht2 hmod.symm hnm.symm)
              | inr ht1 =>
                  cases List.mem_cons.mp he2 with
                  | inl h2 =>
                      subst h2
                      exact False.elim (hFreshDecl e1 ht1 hmod hnm)
                  | inr ht2 =>
                      exact hInv.symsUnique e1 ht1 e2 ht2 hmod hnm
            · intro e he
              cases List.mem_cons.mp he with
              | inl heq =>
                  subst heq
                  exact ⟨_, List.mem_cons_self .., rfl, rfl, rfl, rfl⟩
              | inr htail =>
                  obtain ⟨cd, hcd, h1, h2, h3, h4⟩ := hInv.symsMatch e htail
                  exact ⟨cd, List.mem_cons_of_mem _ hcd, h1, h2, h3, h4⟩
            · intro c d' hLook dep hDep
              by_cases hc : c = st.sig.len
              · subst hc
                rw [Sig.lookup_snoc_eq] at hLook
                injection hLook with hd; subst hd
                exact Nat.lt_succ_of_lt (hNewDeps dep hDep)
              · rw [Sig.lookup_snoc_of_ne hc] at hLook
                exact Nat.lt_succ_of_lt (hInv.sigDepsLt c d' hLook dep hDep)
            · intro cd hcd
              cases List.mem_cons.mp hcd with
              | inl heq =>
                  subst heq
                  refine ⟨Sig.lookup_snoc_eq st.sig coreDecl, ?_, hElabRel, ⟨m, hm, rfl, rfl⟩⟩
                  exact (lookupAssumptions_cons_eq st.sig.len _ st.ledger).symm
              | inr htail =>
                  obtain ⟨hLook, hAss, hEl, hMod⟩ := hInv.declsOk cd htail
                  have hlt := Sig.lookup_lt hLook
                  refine ⟨Sig.lookup_snoc_of_some hLook, ?_, hEl, hMod⟩
                  rw [lookupAssumptions_cons_ne (Nat.ne_of_lt hlt)]
                  exact hAss
          · simp [List.reverse_cons, List.map_append]

private theorem checkModDecls_sound {modsAll : List SModule} {fuel : Nat}
    {m : SModule} (hm : m ∈ modsAll) :
    ∀ {ds : List SDecl} {st st' : CheckState},
      StateInv modsAll st →
      checkModDecls fuel m.name (m.imports.map Prod.snd) st ds = .ok st' →
      StateInv modsAll st' ∧
      st'.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) =
        st.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) ++
          ds.map (fun d => (m.name, d))
  | [], st, st', hInv, h => by
      simp only [checkModDecls, Except.ok.injEq] at h
      subst h
      exact ⟨hInv, by simp⟩
  | sd :: rest, st, st', hInv, h => by
      simp only [checkModDecls] at h
      obtain ⟨st1, h1, h2⟩ := except_bind_ok h
      obtain ⟨hInv1, hMap1⟩ := checkOneDecl_sound hm hInv h1
      obtain ⟨hInv2, hMap2⟩ := checkModDecls_sound hm hInv1 h2
      refine ⟨hInv2, ?_⟩
      rw [hMap2, hMap1, List.append_assoc]
      rfl

private theorem checkModList_sound {modsAll : List SModule} {fuel : Nat} :
    ∀ {mods : List SModule} {st st' : CheckState},
      (∀ m ∈ mods, m ∈ modsAll) →
      StateInv modsAll st →
      checkModList fuel st mods = .ok st' →
      StateInv modsAll st' ∧
      st'.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) =
        st.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) ++ allSourceDecls mods
  | [], st, st', _, hInv, h => by
      simp only [checkModList, Except.ok.injEq] at h
      subst h
      exact ⟨hInv, by simp [allSourceDecls]⟩
  | m :: rest, st, st', hsub, hInv, h => by
      simp only [checkModList] at h
      obtain ⟨st1, h1, h2⟩ := except_bind_ok h
      have hm : m ∈ modsAll := hsub m (List.mem_cons_self ..)
      have hrest : ∀ m' ∈ rest, m' ∈ modsAll := fun m' hm' =>
        hsub m' (List.mem_cons_of_mem m hm')
      obtain ⟨hInv1, hMap1⟩ := checkModDecls_sound hm hInv h1
      obtain ⟨hInv2, hMap2⟩ := checkModList_sound hrest hInv1 h2
      refine ⟨hInv2, ?_⟩
      rw [hMap2, hMap1, List.append_assoc]
      rfl

/-- Build a `CheckCharReport` from a checked module list and final `CheckState`. -/
def reportOfCheckState (mods : List SModule) (st : CheckState) : CheckCharReport :=
  { modules := mods
    decls := st.revDecls.reverse
    syms := st.syms.reverse
    sig := st.sig
    ledger := st.ledger }

/-- Exact bind-composition for `checkModDecls` across concatenated declaration lists. -/
theorem checkModDecls_append (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    ∀ (st : CheckState) (ds1 ds2 : List SDecl),
      checkModDecls fuel curMod impMods st (ds1 ++ ds2) =
        (checkModDecls fuel curMod impMods st ds1 >>= fun st1 =>
          checkModDecls fuel curMod impMods st1 ds2)
  | _, [], _ => by simp [checkModDecls, bind, Except.bind]
  | st, sd :: rest, ds2 => by
      simp only [List.cons_append, checkModDecls, bind, Except.bind]
      cases h1 : checkOneDecl fuel curMod impMods st sd with
      | error e => rfl
      | ok st1 => exact checkModDecls_append fuel curMod impMods st1 rest ds2

/-- Exact bind-composition for `checkModList` across concatenated module lists. -/
theorem checkModList_append (fuel : Nat) :
    ∀ (st : CheckState) (ms1 ms2 : List SModule),
      checkModList fuel st (ms1 ++ ms2) =
        (checkModList fuel st ms1 >>= fun st1 => checkModList fuel st1 ms2)
  | _, [], _ => by simp [checkModList, bind, Except.bind]
  | st, m :: rest, ms2 => by
      simp only [List.cons_append, checkModList, bind, Except.bind]
      cases h1 : checkModDecls fuel m.name (m.imports.map Prod.snd) st m.decls with
      | error e => rfl
      | ok st1 => exact checkModList_append fuel st1 rest ms2

/-- Check a module's declarations while recording the verified `CheckState` snapshot
    immediately after each checked declaration (for `V3` LSP incremental prefix reuse). -/
def checkModDeclsTrace (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    CheckState → List SDecl → Except FrontErr (CheckState × List (SDecl × CheckState))
  | st, [] => .ok (st, [])
  | st, sd :: rest => do
      let st1 ← checkOneDecl fuel curMod impMods st sd
      let (stEnd, more) ← checkModDeclsTrace fuel curMod impMods st1 rest
      .ok (stEnd, (sd, st1) :: more)

/-- Every prefix state produced by `checkModDeclsTrace` agrees exactly with `checkModDecls`. -/
theorem checkModDeclsTrace_end_eq (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    ∀ {st stEnd : CheckState} {ds : List SDecl} {tr : List (SDecl × CheckState)},
      checkModDeclsTrace fuel curMod impMods st ds = .ok (stEnd, tr) →
      checkModDecls fuel curMod impMods st ds = .ok stEnd
  | st, stEnd, [], tr, h => by
      simp only [checkModDeclsTrace, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      rfl
  | st, stEnd, sd :: rest, tr, h => by
      simp only [checkModDeclsTrace] at h
      obtain ⟨st1, h1, h2⟩ := except_bind_ok h
      obtain ⟨p, htr, h3⟩ := except_bind_ok h2
      rcases p with ⟨stEnd', more⟩
      simp only [Except.ok.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, _⟩ := h3
      simp only [checkModDecls, h1, bind, Except.bind]
      exact checkModDeclsTrace_end_eq fuel curMod impMods htr

/-- Check an already-parsed topologically ordered list of canonical `V1` `SModule`s
    through the verified resolver, elaborator, cubical kernel, and assumption ledger.
    Reused by the certifying `V2` front end (`Feijoa.Frontend.V2`) so `V2` inherits
    `ElaboratesDecl`, `SigWf`, `AssumptionsSound`, and symbol-table uniqueness with zero duplication. -/
def checkSModules (mods : List SModule) (fuel : Nat) : Except FrontErr CheckCharReport := do
  let st ← checkModList fuel initCheckState mods
  .ok (reportOfCheckState mods st)

/-- Resume module-list checking from an already-verified prefix state `stPref` for `pref`. -/
def checkSModulesFrom (pref suffix : List SModule) (stPref : CheckState) (fuel : Nat) :
    Except FrontErr CheckCharReport := do
  let st ← checkModList fuel stPref suffix
  .ok (reportOfCheckState (pref ++ suffix) st)

/-- Resume checking within a final module `m` from an already-verified declaration prefix
    state `stDecls` (covering `deps` followed by `prefDecls` of `m`). -/
def checkDeclPrefixFrom (deps : List SModule) (m : SModule) (prefDecls tailDecls : List SDecl)
    (stDecls : CheckState) (fuel : Nat) : Except FrontErr CheckCharReport := do
  let st ← checkModDecls fuel m.name (m.imports.map Prod.snd) stDecls tailDecls
  .ok (reportOfCheckState (deps ++ [{ m with decls := prefDecls ++ tailDecls }]) st)

/-- **Canonical `V1` Module-List Checking Soundness (strictly `[propext, Quot.sound]`):**
    Whenever `checkSModules mods fuel = .ok report`, `report.modules = mods` and all
    declaration coverage, `ElaboratesDecl`, `SigWf`, and `AssumptionsSound` invariants hold. -/
theorem checkSModules_sound {mods : List SModule} {fuel : Nat} {report : CheckCharReport}
    (h : checkSModules mods fuel = .ok report) :
    report.modules = mods ∧
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls mods ∧
     report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ mods, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId) := by
  unfold checkSModules reportOfCheckState at h
  obtain ⟨st, hMods, hEq⟩ := except_bind_ok h
  injection hEq with hrep; subst hrep
  obtain ⟨hInv, hMap⟩ := checkModList_sound (fun _ hm => hm) (stateInv_init mods) hMods
  simp only [initCheckState, List.reverse_nil, List.map_nil, List.nil_append] at hMap
  refine ⟨rfl, ⟨hMap, ?_⟩, ?_, hInv.sigWf, ⟨hInv.assumps, ?_⟩⟩
  · simp [hInv.lenEq]
  · intro cd hcd
    obtain ⟨hLook, _, hElab, hMod⟩ := hInv.declsOk cd (List.mem_reverse.mp hcd)
    exact ⟨hLook, hElab, hMod⟩
  · intro cd hcd
    obtain ⟨_, hAss, _, _⟩ := hInv.declsOk cd (List.mem_reverse.mp hcd)
    exact hAss

/-- **Verified Module-Prefix Resumption Soundness (`V3`, ADR-16, strictly `[propext, Quot.sound]`):**
    Resuming `checkSModulesFrom` from a verified prefix state `stPref` produces the exact same
    `CheckCharReport` as checking `pref ++ suffix` from scratch, and establishes full 5-clause
    `checkSModules_sound` (`allSourceDecls`, `ElaboratesDecl`, `SigWf`, `AssumptionsSound`). -/
theorem checkSModules_resume_sound {pref suffix : List SModule} {stPref : CheckState}
    {fuel : Nat} {report : CheckCharReport}
    (hPref : checkModList fuel initCheckState pref = .ok stPref)
    (hResume : checkSModulesFrom pref suffix stPref fuel = .ok report) :
    checkSModules (pref ++ suffix) fuel = .ok report ∧
    report.modules = pref ++ suffix ∧
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls (pref ++ suffix) ∧
     report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ pref ++ suffix, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId) := by
  unfold checkSModulesFrom at hResume
  obtain ⟨st, hSuf, hEq⟩ := except_bind_ok hResume
  injection hEq with hrep; subst hrep
  have hFull : checkSModules (pref ++ suffix) fuel = .ok (reportOfCheckState (pref ++ suffix) st) := by
    unfold checkSModules
    rw [checkModList_append, hPref]
    simp only [bind, Except.bind, hSuf]
  exact ⟨hFull, checkSModules_sound hFull⟩

/-- **Verified Declaration-Prefix Resumption Soundness (`V3`, ADR-16, strictly `[propext, Quot.sound]`):**
    Resuming `checkDeclPrefixFrom` within module `m` (whose declarations split as `prefDecls ++ tailDecls`)
    from verified checkpoints `stDeps` and `stDecls` produces the exact same `CheckCharReport` as checking
    `deps ++ [m]` from scratch, establishing full `SigWf`, `ElaboratesDecl`, and `AssumptionsSound`. -/
theorem checkDeclPrefix_resume_sound {deps : List SModule} {m : SModule}
    {prefDecls tailDecls : List SDecl} {stDeps stDecls : CheckState}
    {fuel : Nat} {report : CheckCharReport}
    (hDecls : m.decls = prefDecls ++ tailDecls)
    (hDeps : checkModList fuel initCheckState deps = .ok stDeps)
    (hPref : checkModDecls fuel m.name (m.imports.map Prod.snd) stDeps prefDecls = .ok stDecls)
    (hResume : checkDeclPrefixFrom deps m prefDecls tailDecls stDecls fuel = .ok report) :
    checkSModules (deps ++ [m]) fuel = .ok report ∧
    report.modules = deps ++ [m] ∧
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls (deps ++ [m]) ∧
     report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m' ∈ deps ++ [m], m'.name = cd.mod ∧ cd.impMods = m'.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId) := by
  unfold checkDeclPrefixFrom at hResume
  obtain ⟨st, hTail, hEq⟩ := except_bind_ok hResume
  injection hEq with hrep; subst hrep
  have hmEq : ({ m with decls := prefDecls ++ tailDecls } : SModule) = m := by
    cases m; simp only at hDecls; simp [hDecls]
  rw [hmEq]
  have hFull : checkSModules (deps ++ [m]) fuel = .ok (reportOfCheckState (deps ++ [m]) st) := by
    unfold checkSModules
    rw [checkModList_append, hDeps]
    simp only [bind, Except.bind, checkModList, hDecls, checkModDecls_append, hPref, hTail]
  exact ⟨hFull, checkSModules_sound hFull⟩

/-- Symbol-table uniqueness & signature correspondence for `checkSModules`. -/
theorem checkSModules_syms_sound {mods : List SModule} {fuel : Nat} {report : CheckCharReport}
    (h : checkSModules mods fuel = .ok report) :
    (∀ e1 ∈ report.syms, ∀ e2 ∈ report.syms, e1.mod = e2.mod → e1.name = e2.name → e1 = e2) ∧
    (∀ e ∈ report.syms, ∃ cd ∈ report.decls,
      cd.mod = e.mod ∧ cd.source.name = e.name ∧ cd.declId = e.declId ∧
      cd.source.kind = e.kind ∧ report.sig.lookup e.declId = some cd.core) := by
  unfold checkSModules at h
  obtain ⟨st, hMods, hEq⟩ := except_bind_ok h
  injection hEq with hrep; subst hrep
  obtain ⟨hInv, _⟩ := checkModList_sound (fun _ hm => hm) (stateInv_init mods) hMods
  refine ⟨?_, ?_⟩
  · intro e1 he1 e2 he2 hmod hnm
    exact hInv.symsUnique e1 (List.mem_reverse.mp he1) e2 (List.mem_reverse.mp he2) hmod hnm
  · intro e he
    obtain ⟨cd, hcd, h1, h2, h3, h4⟩ := hInv.symsMatch e (List.mem_reverse.mp he)
    obtain ⟨hLook, _, _, _⟩ := hInv.declsOk cd hcd
    exact ⟨cd, List.mem_reverse.mpr hcd, h1, h2, h3, h4, by rw [← h3]; exact hLook⟩

/-- Top-level pure character-stream checker: loads the acyclic import graph rooted
    at `root`, lexes and parses every module, resolves names and elaborates every
    declaration, kernel-checks every declaration under budget `fuel`, and computes
    exact per-declaration transitive assumptions. -/
def checkCharModules (files : ModName → Option (List Char)) (root : ModName)
    (fuel : Nat) : Except FrontErr CheckCharReport := do
  let mods ← loadModuleGraph (fuel + 64) files root
  let st ← checkModList fuel initCheckState mods
  .ok {
    modules := mods
    decls := st.revDecls.reverse
    syms := st.syms.reverse
    sig := st.sig
    ledger := st.ledger
  }

/-- **6-Clause End-to-End Front-End File-Checking Soundness (strictly `[propext, Quot.sound]`):**
    Whenever `checkCharModules files root fuel = .ok report`:
    1. `ModuleGraphValid files root report.modules` (finite, acyclic, complete import graph rooted at `root`).
    2. Every module in `report.modules` parses cleanly from `files` (`ParsesCharSource`).
    3. Exact source-declaration coverage: `report.decls` corresponds 1-to-1 in topological +
       source order to `allSourceDecls report.modules` (no skipped or reordered declarations),
       and `report.sig.len = report.decls.length`.
    4. Statement & body elaboration faithfulness: every checked declaration `cd ∈ report.decls`
       satisfies `ElaboratesDecl` and appears at `report.sig.lookup cd.declId = some cd.core`.
    5. Core signature validity: `Feijoa.Rules.SigWf report.sig`.
    6. Transitive assumption soundness: `AssumptionsSound report.sig report.ledger` and every
       `cd.assumptions` matches `lookupAssumptions report.ledger cd.declId`. -/
theorem checkCharModules_sound
    {files : ModName → Option (List Char)} {root : ModName} {fuel : Nat}
    {report : CheckCharReport}
    (h : checkCharModules files root fuel = .ok report) :
    ModuleGraphValid files root report.modules ∧
    (∀ m ∈ report.modules, ∃ cs, files m.name = some cs ∧ ParsesCharSource cs m) ∧
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.modules ∧
     report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId) := by
  unfold checkCharModules at h
  obtain ⟨mods, hGraph, h1⟩ := except_bind_ok h
  obtain ⟨st, hMods, h2⟩ := except_bind_ok h1
  injection h2 with hrep; subst hrep
  have hGraphValid := loadModuleGraph_sound hGraph
  obtain ⟨hInv, hMap⟩ := checkModList_sound (fun _ hm => hm) (stateInv_init mods) hMods
  simp only [initCheckState, List.reverse_nil, List.map_nil, List.nil_append] at hMap
  refine ⟨hGraphValid, hGraphValid.all_parse, ⟨hMap, ?_⟩, ?_, hInv.sigWf, ⟨hInv.assumps, ?_⟩⟩
  · simp [hInv.lenEq]
  · intro cd hcd
    obtain ⟨hLook, _, hElab, hMod⟩ := hInv.declsOk cd (List.mem_reverse.mp hcd)
    exact ⟨hLook, hElab, hMod⟩
  · intro cd hcd
    obtain ⟨_, hAss, _, _⟩ := hInv.declsOk cd (List.mem_reverse.mp hcd)
    exact hAss

/-- Symbol table uniqueness & signature correspondence for verified `checkCharModules` output
    (used by extraction entry-point lookup in `Feijoa.CLI.Extract`). -/
theorem checkCharModules_syms_sound
    {files : ModName → Option (List Char)} {root : ModName} {fuel : Nat}
    {report : CheckCharReport}
    (h : checkCharModules files root fuel = .ok report) :
    (∀ e1 ∈ report.syms, ∀ e2 ∈ report.syms, e1.mod = e2.mod → e1.name = e2.name → e1 = e2) ∧
    (∀ e ∈ report.syms, ∃ cd ∈ report.decls,
      cd.mod = e.mod ∧ cd.source.name = e.name ∧ cd.declId = e.declId ∧
      cd.source.kind = e.kind ∧ report.sig.lookup e.declId = some cd.core) := by
  unfold checkCharModules at h
  obtain ⟨mods, _, h1⟩ := except_bind_ok h
  obtain ⟨st, hMods, h2⟩ := except_bind_ok h1
  injection h2 with hrep; subst hrep
  obtain ⟨hInv, _⟩ := checkModList_sound (fun _ hm => hm) (stateInv_init mods) hMods
  refine ⟨?_, ?_⟩
  · intro e1 he1 e2 he2 hmod hnm
    exact hInv.symsUnique e1 (List.mem_reverse.mp he1) e2 (List.mem_reverse.mp he2) hmod hnm
  · intro e he
    obtain ⟨cd, hcd, h1, h2, h3, h4⟩ := hInv.symsMatch e (List.mem_reverse.mp he)
    obtain ⟨hLook, _, _, _⟩ := hInv.declsOk cd hcd
    exact ⟨cd, List.mem_reverse.mpr hcd, h1, h2, h3, h4, by rw [← h3]; exact hLook⟩

end Feijoa.Frontend
