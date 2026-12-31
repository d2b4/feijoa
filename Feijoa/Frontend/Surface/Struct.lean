import Feijoa.Frontend.Surface.AST

/-!
# Named Structures (`structure` / `extends` / `.field`) (`Feijoa.Frontend.Surface.Struct`, `M10.3`)

Pure, total specification for surface named structures over right-nested dependent `Σ` types:
1. `expandStructDecl`: deterministically expands a parsed `SurfaceStructDecl` into ordinary `SurfaceDecl`s:
   - `def S.{ls} params : retTy := <nested Σ>` (folded named type head, carrying `structMeta?`)
   - `def S_mk.{ls} {params} (f1 : A1) ... (fk : Ak) : @S.{ls} params := (f1, (f2, ... fk))`
   - `def S_<f_i>.{ls} {params} (self : @S.{ls} params) : A_i[proj_j self / f_j] := proj_i self`
     for every `extends` parent field and own field.
2. `resolveStructField`: deterministic inheritance-chain lookup shared by both `Elab.lean` and
   `Validate.lean` (rejecting unknown, ambiguous diamond, and unimported parent fields).
3. Specification theorems (`pickFreshSelfName_fresh`, `expandStructDecl_names`,
   `expandStructDecl_head`, `expandStructDecl_proj_modes`) proved strictly within `[propext]`.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Frontend

/-- One own field `name : ty` inside a `structure ... where ... end` declaration. -/
structure SurfaceStructField where
  span : Span
  name : Name
  ty : SurfaceExpr

/-- One `extends` parent `[fieldName :] Parent args...` on a `structure` declaration. -/
structure SurfaceStructParent where
  span : Span
  fieldName : Name
  parentMod? : Option ModName := none
  parentName : Name
  ty : SurfaceExpr

/-- Parsed `structure` declaration prior to deterministic expansion into `SurfaceDecl`s. -/
structure SurfaceStructDecl where
  span : Span
  name : Name
  levelParams : List Name := []
  params : List SurfaceParam
  retTy : SurfaceExpr
  parents : List SurfaceStructParent := []
  fields : List SurfaceStructField

/-- Canonical constructor declaration name `S_mk`. -/
def structMkName (sName : Name) : Name :=
  sName ++ ['_', 'm', 'k']

/-- Canonical projection declaration name `S_<field>`. -/
def structProjName (sName field : Name) : Name :=
  sName ++ ['_'] ++ field

/-- Default parent field name `to<Parent>`. -/
def defaultParentFieldName (parentName : Name) : Name :=
  ['t', 'o'] ++ parentName

/-! ## 1. Capture-Free Fresh `self` Binder Selection -/

private def digitCharStruct (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

private theorem digitCharStruct_inj {a b : Nat} (ha : a < 10) (hb : b < 10)
    (h : digitCharStruct a = digitCharStruct b) : a = b := by
  have : ∀ x y : Fin 10, digitCharStruct x.val = digitCharStruct y.val → x = y := by decide
  exact congrArg Fin.val (this ⟨a, ha⟩ ⟨b, hb⟩ h)

private def natDigitsRev (n : Nat) : List Char :=
  if h : n = 0 then []
  else digitCharStruct (n % 10) :: natDigitsRev (n / 10)
termination_by n
decreasing_by omega

private theorem natDigitsRev_inj : ∀ a b : Nat, natDigitsRev a = natDigitsRev b → a = b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b heq
      unfold natDigitsRev at heq
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · omega
      · simp only [ha, hb, ↓reduceDIte] at heq; cases heq
      · simp only [ha, hb, ↓reduceDIte] at heq; cases heq
      · simp only [ha, hb, ↓reduceDIte, List.cons.injEq] at heq
        have hmod := digitCharStruct_inj (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega)) heq.1
        have hdiv := ih (a / 10) (by omega) (b / 10) heq.2
        omega

private def natToCharsStruct (n : Nat) : List Char :=
  match n with
  | 0 => ['0']
  | k + 1 => (natDigitsRev (k + 1)).reverse

private theorem natToCharsStruct_inj {a b : Nat} (h : natToCharsStruct a = natToCharsStruct b) : a = b := by
  cases a with
  | zero =>
      cases b with
      | zero => rfl
      | succ k =>
          simp only [natToCharsStruct] at h
          have hrev : natDigitsRev (k + 1) = ['0'] := by
            have := congrArg List.reverse h
            simpa using this.symm
          unfold natDigitsRev at hrev
          simp only [Nat.add_one_ne_zero, ↓reduceDIte, List.cons.injEq] at hrev
          have hq : (k + 1) / 10 = 0 := by
            cases hdiv : (k + 1) / 10 with
            | zero => rfl
            | succ m =>
                rw [hdiv] at hrev
                have hne := hrev.2
                unfold natDigitsRev at hne
                simp only [Nat.add_one_ne_zero, ↓reduceDIte] at hne
                cases hne
          have hr : (k + 1) % 10 = 0 :=
            digitCharStruct_inj (Nat.mod_lt _ (by omega)) (by omega) hrev.1
          omega
  | succ k =>
      cases b with
      | zero =>
          simp only [natToCharsStruct] at h
          have hrev : natDigitsRev (k + 1) = ['0'] := by
            have := congrArg List.reverse h
            simpa using this
          unfold natDigitsRev at hrev
          simp only [Nat.add_one_ne_zero, ↓reduceDIte, List.cons.injEq] at hrev
          have hq : (k + 1) / 10 = 0 := by
            cases hdiv : (k + 1) / 10 with
            | zero => rfl
            | succ m =>
                rw [hdiv] at hrev
                have hne := hrev.2
                unfold natDigitsRev at hne
                simp only [Nat.add_one_ne_zero, ↓reduceDIte] at hne
                cases hne
          have hr : (k + 1) % 10 = 0 :=
            digitCharStruct_inj (Nat.mod_lt _ (by omega)) (by omega) hrev.1
          omega
      | succ m =>
          simp only [natToCharsStruct] at h
          have hrev : natDigitsRev (k + 1) = natDigitsRev (m + 1) := by
            have := congrArg List.reverse h
            simpa using this
          exact natDigitsRev_inj (k + 1) (m + 1) hrev

/-- Candidate `self` binder names: `"self"`, `"_s0"`, `"_s1"`, ... -/
def selfCandName (k : Nat) : Name :=
  match k with
  | 0 => ['s', 'e', 'l', 'f']
  | n + 1 => ['_', 's'] ++ natToCharsStruct n

theorem selfCandName_inj {a b : Nat} (h : selfCandName a = selfCandName b) : a = b := by
  cases a with
  | zero =>
      cases b with
      | zero => rfl
      | succ n => simp [selfCandName] at h
  | succ m =>
      cases b with
      | zero => simp [selfCandName] at h
      | succ n =>
          simp only [selfCandName, List.cons_append, List.nil_append, List.cons.injEq] at h
          exact congrArg Nat.succ (natToCharsStruct_inj h.2.2)

theorem selfCandName_ne_wildcard (k : Nat) : selfCandName k ≠ wildcardName := by
  cases k <;> simp [selfCandName, wildcardName]

private def nameInList (x : Name) : List Name → Bool
  | [] => false
  | y :: ys => nameEq x y || nameInList x ys

private theorem nameInList_true_iff {x : Name} :
    ∀ {xs : List Name}, nameInList x xs = true ↔ x ∈ xs
  | [] => by simp [nameInList]
  | y :: ys => by
      simp only [nameInList, Bool.or_eq_true, nameEq_true_iff, nameInList_true_iff, List.mem_cons]

private def pickSelfLoop (avoid : List Name) : Nat → Nat → Name
  | 0, k => selfCandName k
  | fuel + 1, k =>
      let cand := selfCandName k
      if nameInList cand avoid then pickSelfLoop avoid fuel (k + 1)
      else cand

/-- Pick a fresh `self` binder name guaranteed not to appear in `avoid` (and never `_`). -/
def pickFreshSelfName (avoid : List Name) : Name :=
  pickSelfLoop avoid (avoid.length + 1) 0

private theorem pickSelfLoop_not_mem (avoid : List Name) :
    ∀ (fuel k : Nat),
      (avoid.filter (fun x => (List.range fuel).any (fun j => nameEq x (selfCandName (k + j))))).length < fuel →
      pickSelfLoop avoid fuel k ∉ avoid := by
  intro fuel
  induction fuel with
  | zero => intro _ h; omega
  | succ fuel ih =>
      intro k hlt
      simp only [pickSelfLoop]
      cases hmem : nameInList (selfCandName k) avoid with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro hin
          have := nameInList_true_iff.mpr hin
          rw [this] at hmem; cases hmem
      | true =>
          simp only [↓reduceIte]
          apply ih (k + 1)
          have hin : selfCandName k ∈ avoid := nameInList_true_iff.mp hmem
          have hsub :
              ∀ (xs : List Name),
                (xs.filter (fun x => (List.range fuel).any (fun j => nameEq x (selfCandName (k + 1 + j))))).length +
                (if selfCandName k ∈ xs then 1 else 0) ≤
                (xs.filter (fun x => (List.range (fuel + 1)).any (fun j => nameEq x (selfCandName (k + j))))).length := by
            intro xs
            induction xs with
            | nil => simp
            | cons y ys ihy =>
                simp only [List.filter_cons, List.mem_cons]
                have hrange : ∀ z,
                    (List.range (fuel + 1)).any (fun j => nameEq z (selfCandName (k + j))) =
                    (nameEq z (selfCandName k) || (List.range fuel).any (fun j => nameEq z (selfCandName (k + 1 + j)))) := by
                  intro z
                  rw [List.range_succ_eq_map, List.any_cons, List.any_map]
                  simp only [Nat.add_zero, Function.comp_def]
                  congr 1
                  congr 1
                  funext j
                  have : k + (j + 1) = k + 1 + j := by omega
                  rw [this]
                rw [hrange y]
                by_cases hy : y = selfCandName k
                · subst hy
                  have hnot : (List.range fuel).any (fun j => nameEq (selfCandName k) (selfCandName (k + 1 + j))) = false := by
                    rw [List.any_eq_false]
                    intro j _
                    simp only [Bool.not_eq_true]
                    cases hEq : nameEq (selfCandName k) (selfCandName (k + 1 + j)) with
                    | false => rfl
                    | true =>
                        have := selfCandName_inj (nameEq_true_iff.mp hEq)
                        omega
                  have heqT : nameEq (selfCandName k) (selfCandName k) = true := nameEq_true_iff.mpr rfl
                  rw [hnot, heqT]
                  simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.length_cons, true_or]
                  have hmono :
                      (ys.filter (fun x => (List.range fuel).any (fun j => nameEq x (selfCandName (k + 1 + j))))).length ≤
                      (ys.filter (fun x => (List.range (fuel + 1)).any (fun j => nameEq x (selfCandName (k + j))))).length := by
                    by_cases hys : selfCandName k ∈ ys <;> simp only [hys, ↓reduceIte] at ihy <;> omega
                  omega
                · have heqF : nameEq y (selfCandName k) = false := by
                    cases hEq : nameEq y (selfCandName k) with
                    | false => rfl
                    | true => exact absurd (nameEq_true_iff.mp hEq) hy
                  rw [heqF, Bool.false_or]
                  have hmemEq : (selfCandName k = y ∨ selfCandName k ∈ ys) ↔ selfCandName k ∈ ys := by
                    constructor
                    · intro h; cases h with | inl h' => exact absurd h'.symm hy | inr h' => exact h'
                    · exact Or.inr
                  simp only [hmemEq]
                  cases htail : (List.range fuel).any (fun j => nameEq y (selfCandName (k + 1 + j))) <;>
                    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
          have h1 := hsub avoid
          simp only [hin, ↓reduceIte] at h1
          omega

/-- `pickFreshSelfName avoid` never collides with any name in `avoid` (strictly `[propext]`). -/
theorem pickFreshSelfName_fresh (avoid : List Name) :
    pickFreshSelfName avoid ∉ avoid := by
  unfold pickFreshSelfName
  apply pickSelfLoop_not_mem
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-! ## 2. Collecting All Names and Capture-Free Field Substitution -/

/-- Collect every term identifier occurring (free or bound) in a `SurfaceExpr` in linear time (#148). -/
def surfaceExprAllNames (e : SurfaceExpr) : List Name :=
  SurfaceExpr.foldAcc (fun _ x _ acc => x :: acc) (· :: ·) e []

private def dropName (x : Name) (env : List (Name × SurfaceExpr)) : List (Name × SurfaceExpr) :=
  if nameEq x wildcardName then env
  else env.filter (fun p => !nameEq p.1 x)

private def dropNames (xs : List Name) (env : List (Name × SurfaceExpr)) : List (Name × SurfaceExpr) :=
  xs.foldl (fun acc x => dropName x acc) env

private def lookupSubst (x : Name) : List (Name × SurfaceExpr) → Option SurfaceExpr
  | [] => none
  | (k, v) :: rest => if nameEq x k then some v else lookupSubst x rest

private def surfaceSubstFieldsSpec : SurfaceMapSpec (List (Name × SurfaceExpr)) :=
  { onVar := fun env noImp x ls? =>
      if noImp then .noImpVar x ls?
      else
        match ls? with
        | none =>
            match lookupSubst x env with
            | some rep => rep
            | none => .var x none
        | some ls => .var x (some ls)
    onQVar := fun env noImp m last ls? =>
      if noImp then .noImpQVar m last ls?
      else
        match m, ls? with
        | hd :: rest, none =>
            match lookupSubst hd env with
            | some rep => (rest ++ [last]).foldl .proj rep
            | none => .qvar (hd :: rest) last none
        | _, _ => .qvar m last ls?
    enterTerm := dropName
    enterPat := fun p env => dropNames (surfacePatNames p) env
    mapTactics := false }

/-- Capture-free substitution of earlier structure field names by `fst`/`snd` projections on a
    fresh `self` variable (stopping under any binder that shadows a field name, `#148`). -/
def surfaceSubstFields (env : List (Name × SurfaceExpr)) (e : SurfaceExpr) : SurfaceExpr :=
  SurfaceExpr.mapScoped surfaceSubstFieldsSpec e env

/-! ## 3. Deterministic `structure` Expansion into `SurfaceDecl`s -/

private def appSpineSurface (fn : SurfaceExpr) : List SurfaceExpr → SurfaceExpr
  | [] => fn
  | a :: rest => appSpineSurface (.app fn a) rest

/-- Build the right-nested `Σ` type for structure fields (`[]` → `Unit`, `[(_, A)]` → `A`,
    `(f, A) :: rest` → `Sigma (f : A) * ...`). -/
def structSigmaBody : List (Span × Name × SurfaceExpr) → SurfaceExpr
  | [] => .leaf .unit
  | [(_, _, ty)] => ty
  | (_, nm, ty) :: rest => .sigma nm ty (structSigmaBody rest)

/-- Build the right-nested pair tuple for `S_mk` (`[]` → `tt`, `[(_, f, _)]` → `f`,
    `(f :: rest)` → `(f, ...)`). -/
def structPairBody : List (Span × Name × SurfaceExpr) → SurfaceExpr
  | [] => .leaf .tt
  | [(_, nm, _)] => .var nm none
  | (_, nm, _) :: rest => .binOp .pair (.var nm none) (structPairBody rest)

/-- Projection expression extracting field `idx` out of `total` right-nested `Σ` fields from `base`. -/
def structProjExpr : Nat → Nat → SurfaceExpr → SurfaceExpr
  | 0, 1, base => base
  | 0, _ + 2, base => .unOp .fst base
  | idx + 1, total + 1, base => structProjExpr idx total (.unOp .snd base)
  | _, 0, base => base

/-- All names occurring anywhere in a `SurfaceStructDecl` (avoided when choosing the `self` binder). -/
def structDeclAvoidNames (sd : SurfaceStructDecl) : List Name :=
  sd.name ::
  sd.params.map (·.name) ++
  (sd.params.map (fun p => surfaceExprAllNames p.ty)).flatten ++
  surfaceExprAllNames sd.retTy ++
  sd.parents.map (·.fieldName) ++
  (sd.parents.map (fun p => surfaceExprAllNames p.ty)).flatten ++
  sd.fields.map (·.name) ++
  (sd.fields.map (fun f => surfaceExprAllNames f.ty)).flatten

private def buildProjDecls (sd : SurfaceStructDecl) (impParams : List SurfaceParam)
    (selfName : Name) (structApp : SurfaceExpr) (total : Nat) :
    Nat → List (Name × SurfaceExpr) → List (Span × Name × SurfaceExpr) → List SurfaceDecl
  | _, _, [] => []
  | idx, substEnv, (fsp, fn, fty) :: rest =>
      let projBody := structProjExpr idx total (.var selfName none)
      let retTy := surfaceSubstFields substEnv fty
      let decl : SurfaceDecl :=
        { span := fsp
          kind := .defDecl
          name := structProjName sd.name fn
          levelParams := sd.levelParams
          params := impParams ++ [{ mode := .explicit, name := selfName, ty := structApp }]
          retTy := retTy
          body := some projBody }
      decl :: buildProjDecls sd impParams selfName structApp total (idx + 1) ((fn, projBody) :: substEnv) rest

/-- Deterministic expansion of a `structure` declaration into ordinary `SurfaceDecl`s:
    `[S, S_mk, S_<p1>, ..., S_<fk>]`. -/
def expandStructDecl (sd : SurfaceStructDecl) : List SurfaceDecl :=
  let allFields : List (Span × Name × SurfaceExpr) :=
    sd.parents.map (fun p => (p.span, p.fieldName, p.ty)) ++
    sd.fields.map (fun f => (f.span, f.name, f.ty))
  let sMeta : SurfaceStructMeta :=
    { paramCount := sd.params.length
      parents := sd.parents.map (fun p => ⟨p.fieldName, p.parentMod?, p.parentName⟩)
      ownFields := sd.fields.map (·.name) }
  let lvlInst? : Option (List SLvl) :=
    if sd.levelParams.isEmpty then none else some (sd.levelParams.map SLvl.var)
  let structApp : SurfaceExpr :=
    appSpineSurface (.noImpVar sd.name lvlInst?) (sd.params.map fun p => .var p.name none)
  let impParams : List SurfaceParam := sd.params.map fun p => { p with mode := .implicit }
  let selfName := pickFreshSelfName (structDeclAvoidNames sd)
  let typeDecl : SurfaceDecl :=
    { span := sd.span
      kind := .defDecl
      name := sd.name
      levelParams := sd.levelParams
      params := sd.params
      retTy := sd.retTy
      body := some (structSigmaBody allFields)
      structMeta? := some sMeta }
  let mkDecl : SurfaceDecl :=
    { span := sd.span
      kind := .defDecl
      name := structMkName sd.name
      levelParams := sd.levelParams
      params := impParams ++ allFields.map (fun (_, fn, fty) => { mode := .explicit, name := fn, ty := fty })
      retTy := structApp
      body := some (structPairBody allFields) }
  let projDecls := buildProjDecls sd impParams selfName structApp allFields.length 0 [] allFields
  typeDecl :: mkDecl :: projDecls

private theorem buildProjDecls_names (sd : SurfaceStructDecl) (impParams : List SurfaceParam)
    (selfName : Name) (structApp : SurfaceExpr) (total : Nat) :
    ∀ (idx : Nat) (substEnv : List (Name × SurfaceExpr)) (fs : List (Span × Name × SurfaceExpr)),
      (buildProjDecls sd impParams selfName structApp total idx substEnv fs).map (·.name) =
      fs.map (fun (_, fn, _) => structProjName sd.name fn)
  | _, _, [] => rfl
  | idx, substEnv, (fsp, fn, fty) :: rest => by
      simp only [buildProjDecls, List.map_cons, buildProjDecls_names sd impParams selfName structApp total (idx + 1)]

private theorem buildProjDecls_modes (sd : SurfaceStructDecl) (impParams : List SurfaceParam)
    (selfName : Name) (structApp : SurfaceExpr) (total : Nat) :
    ∀ (idx : Nat) (substEnv : List (Name × SurfaceExpr)) (fs : List (Span × Name × SurfaceExpr)) (d : SurfaceDecl),
      d ∈ buildProjDecls sd impParams selfName structApp total idx substEnv fs →
      d.params.map (·.mode) = impParams.map (·.mode) ++ [.explicit]
  | _, _, [], _, h => by cases h
  | idx, substEnv, (_, _, _) :: rest, d, h => by
      simp only [buildProjDecls, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; simp [List.map_append]
      | inr htail => exact buildProjDecls_modes sd impParams selfName structApp total (idx + 1) _ rest d htail

/-- Specification 1: `expandStructDecl sd` emits exactly `[S, S_mk, S_<p1>, ..., S_<fk>]` in order. -/
theorem expandStructDecl_names (sd : SurfaceStructDecl) :
    (expandStructDecl sd).map (·.name) =
      sd.name :: structMkName sd.name ::
        (sd.parents.map (fun p => structProjName sd.name p.fieldName) ++
         sd.fields.map (fun f => structProjName sd.name f.name)) := by
  unfold expandStructDecl
  simp only [List.map_cons, buildProjDecls_names, List.map_append, List.map_map]
  rfl

/-- Specification 2: the head declaration of `expandStructDecl sd` preserves the exact structure
    header (`name`, `levelParams`, `params`, `retTy`) and attaches `structMeta?`. -/
theorem expandStructDecl_head (sd : SurfaceStructDecl) :
    ∃ d rest, expandStructDecl sd = d :: rest ∧
      d.kind = .defDecl ∧
      d.name = sd.name ∧
      d.levelParams = sd.levelParams ∧
      d.params = sd.params ∧
      d.retTy = sd.retTy ∧
      d.structMeta? = some
        { paramCount := sd.params.length
          parents := sd.parents.map (fun p => ⟨p.fieldName, p.parentMod?, p.parentName⟩)
          ownFields := sd.fields.map (·.name) } := by
  unfold expandStructDecl
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Specification 3: every generated projection declaration takes all structure parameters
    implicitly followed by a single explicit `self` parameter. -/
theorem expandStructDecl_proj_modes (sd : SurfaceStructDecl) :
    ∀ d ∈ (expandStructDecl sd).drop 2,
      d.params.map (·.mode) = sd.params.map (fun _ => BinderMode.implicit) ++ [.explicit] := by
  intro d hd
  unfold expandStructDecl at hd
  simp only [List.drop_succ_cons, List.drop_zero] at hd
  have hm := buildProjDecls_modes sd (sd.params.map fun p => { p with mode := .implicit })
    (pickFreshSelfName (structDeclAvoidNames sd)) _ _ 0 [] _ d hd
  simpa [List.map_map, Function.comp_def] using hm

/-! ## 4. Shared Deterministic Inheritance & `.field` Resolution (`Elab` + `Validate`) -/

/-- Import-spec-aware parent module resolution (`Phase 11.4`): resolves an unqualified parent
    structure name only against `curMod` or uniquely visible imports under `specs`. -/
def resolveStructParentModSpecs (env : SurfaceMetaEnv) (curMod : ModName) (specs : List SurfaceImportSpec)
    (p : SurfaceStructParentMeta) : SurfaceStructParentMeta :=
  match p.parentMod? with
  | some _ => p
  | none =>
      match resolveMetaUnqual env curMod specs p.parentName with
      | .inCurMod e | .uniqueImport e =>
          if e.structMeta?.isSome then { p with parentMod? := some e.mod } else p
      | .ambiguous | .none => p

def resolveStructMetaParentsSpecs (env : SurfaceMetaEnv) (curMod : ModName) (specs : List SurfaceImportSpec)
    (sm : SurfaceStructMeta) : SurfaceStructMeta :=
  { sm with parents := sm.parents.map (resolveStructParentModSpecs env curMod specs) }

/-- Look up the `SurfaceStructMeta` of structure `(sMod, sName)` in `env`. -/
def lookupStructMeta (env : SurfaceMetaEnv) (sMod : ModName) (sName : Name) : Option SurfaceStructMeta :=
  (env.find? (fun e => e.structMeta?.isSome && nameEq e.name sName && modNameEq e.mod sMod)).bind (·.structMeta?)

/-- Result of resolving `.field` on structure `(sMod, sName)` under visibility `(curMod, impMods)`. -/
inductive StructFieldRes where
  | ok (chain : List (ModName × Name))
  | notFound
  | ambiguous
  | notImported (mod : ModName)
  deriving DecidableEq, Repr

private def hasDirectStructField (sm : SurfaceStructMeta) (field : Name) : Bool :=
  sm.parents.any (fun p => nameEq p.fieldName field) ||
  sm.ownFields.any (fun f => nameEq f field)

/-- How often a field was found, and by which projections if it was once. -/
inductive FieldHits where
  | none
  | one (chain : List (ModName × Name))
  | many

/-- The hits of two searches together. -/
def FieldHits.join : FieldHits → FieldHits → FieldHits
  | .none, h | h, .none => h
  | _, _ => .many

/-- A structure that the search for a field has come to, and the projections that lead there, the last one first. -/
structure FieldPlace where
  mod : ModName
  name : Name
  back : List (ModName × Name)

/-- Whether two places are the same structure. -/
def FieldPlace.sameStruct (p q : FieldPlace) : Bool := nameEq p.name q.name && modNameEq p.mod q.mod

/-- `ps` with `p` in front, unless `ps` has two places with the structure of `p`. A third way to the same structure
    changes nothing: if the field is there, two ways are ambiguous already. -/
def FieldPlace.addTo (p : FieldPlace) (ps : List FieldPlace) : List FieldPlace :=
  if Nat.ble 2 (ps.countP p.sameStruct) then ps else p :: ps

/-- One step of the search from `p`: a hit, or the parents of the structure. -/
def FieldPlace.step (env : SurfaceMetaEnv) (field : Name) (p : FieldPlace) : FieldHits × List FieldPlace :=
  match lookupStructMeta env p.mod p.name with
  | none => (.none, [])
  | some sm =>
      if hasDirectStructField sm field then
        (.one ((p.mod, structProjName p.name field) :: p.back).reverse, [])
      else
        (.none, sm.parents.filterMap fun q => q.parentMod?.map fun m =>
          ⟨m, q.parentName, (p.mod, structProjName p.name q.fieldName) :: p.back⟩)

/-- `step` from each of `ps`. -/
def stepAll (step : FieldPlace → FieldHits × List FieldPlace) : List FieldPlace → FieldHits × List FieldPlace
  | [] => (.none, [])
  | p :: ps =>
      let (h, next) := step p
      let (hs, nexts) := stepAll step ps
      (h.join hs, next.foldr FieldPlace.addTo nexts)

/-- The search from the places `ps`, at most `fuel` levels up, with `step` for one level (`FieldPlace.step`). It goes up level by level, with at most two
    places for each structure, so that it takes polynomial time also where structures extend each other in many ways.
    The number of these ways can double with each level (`findStructFieldPaths`). -/
def searchField (step : FieldPlace → FieldHits × List FieldPlace) : Nat → FieldHits → List FieldPlace → FieldHits
  | 0, hits, _ => hits
  | _, .many, _ => .many
  | _, hits, [] => hits
  | fuel + 1, hits, ps =>
      let (hs, next) := stepAll step ps
      searchField step fuel (hits.join hs) next

private def firstUnimportedMod (curMod : ModName) (impMods : List ModName) :
    List (ModName × Name) → Option ModName
  | [] => none
  | (m, _) :: rest =>
      if modNameEq m curMod || memMod m impMods then firstUnimportedMod curMod impMods rest
      else some m

/-- Deterministic `.field` inheritance resolution shared by `Elab.lean` and `Validate.lean`. -/
def resolveStructField (env : SurfaceMetaEnv) (curMod : ModName) (impMods : List ModName)
    (sMod : ModName) (sName : Name) (field : Name) : StructFieldRes :=
  match searchField (FieldPlace.step env field) (env.length + 1) .none [⟨sMod, sName, []⟩] with
  | .none => .notFound
  | .one chain =>
      match firstUnimportedMod curMod impMods chain with
      | some m => .notImported m
      | none => .ok chain
  | .many => .ambiguous

/-- All chains of projections from the structure `(sMod, sName)` to `field`. This says what `searchField` has to find
    (`searchField_eq`). Nothing runs it, since there can be exponentially many. -/
def findStructFieldPaths (env : SurfaceMetaEnv) (field : Name) :
    Nat → ModName → Name → List (List (ModName × Name))
  | 0, _, _ => []
  | fuel + 1, sMod, sName =>
      match lookupStructMeta env sMod sName with
      | none => []
      | some sm =>
          if hasDirectStructField sm field then [[(sMod, structProjName sName field)]]
          else sm.parents.flatMap fun p => match p.parentMod? with
            | some m => (findStructFieldPaths env field fuel m p.parentName).map ((sMod, structProjName sName p.fieldName) :: ·)
            | none => []

/-! ### The search finds the field if exactly one chain leads to it -/

/-- `none` for no chain, `one` for one, `many` for more. -/
def FieldHits.of : List (List (ModName × Name)) → FieldHits
  | [] => .none
  | [c] => .one c
  | _ => .many

namespace FieldHits

private theorem none_join (a : FieldHits) : FieldHits.none.join a = a := by cases a <;> rfl
private theorem join_none (a : FieldHits) : a.join .none = a := by cases a <;> rfl
private theorem join_comm (a b : FieldHits) : a.join b = b.join a := by cases a <;> cases b <;> rfl
private theorem join_assoc (a b c : FieldHits) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem join_left_comm (a b c : FieldHits) : a.join (b.join c) = b.join (a.join c) := by
  rw [← join_assoc, join_comm a b, join_assoc]
private theorem many_join (a : FieldHits) : FieldHits.many.join a = .many := by cases a <;> rfl

private theorem of_append : ∀ xs ys, of (xs ++ ys) = (of xs).join (of ys)
  | [], _ => (none_join _).symm
  | [_], [] | [_], [_] | [_], _ :: _ :: _ => rfl
  | _ :: _ :: _, _ => (many_join _).symm

end FieldHits

section
variable (env : SurfaceMetaEnv) (field : Name)

/-- The chains through `p`. -/
private def chains (fuel : Nat) (p : FieldPlace) : List (List (ModName × Name)) :=
  (findStructFieldPaths env field fuel p.mod p.name).map (p.back.reverse ++ ·)

private def chainsOf (fuel : Nat) (ps : List FieldPlace) : FieldHits := .of (ps.flatMap (chains env field fuel))

private theorem chainsOf_cons (fuel p ps) :
    chainsOf env field fuel (p :: ps) = (FieldHits.of (chains env field fuel p)).join (chainsOf env field fuel ps) := by
  unfold chainsOf; rw [List.flatMap_cons, FieldHits.of_append]

private theorem chains_same {fuel p q} (h : FieldPlace.sameStruct p q = true) (hp : chains env field fuel p ≠ []) :
    FieldHits.of (chains env field fuel q) ≠ .none := by
  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  unfold chains at hp ⊢
  rw [← nameEq_true_iff.mp h1, ← modNameEq_true_iff.mp h2]
  cases hc : findStructFieldPaths env field fuel p.mod p.name with
  | nil => rw [hc] at hp; exact absurd rfl hp
  | cons a as => cases as <;> exact nofun

/-- One place with the structure of `p`, if there is a chain through `p`, is a hit, and two are ambiguous. -/
private theorem chainsOf_count {fuel p} (hp : chains env field fuel p ≠ []) : ∀ ps : List FieldPlace,
    (1 ≤ ps.countP p.sameStruct → chainsOf env field fuel ps ≠ .none) ∧
    (2 ≤ ps.countP p.sameStruct → chainsOf env field fuel ps = .many)
  | [] => ⟨fun h => absurd h (Nat.not_succ_le_zero _), fun h => absurd h (Nat.not_succ_le_zero _)⟩
  | q :: ps => by
      have ⟨h1, h2⟩ := chainsOf_count hp ps
      rw [chainsOf_cons, List.countP_cons]
      by_cases h : FieldPlace.sameStruct p q = true
      · have hq := chains_same env field h hp
        rw [ite_eq_left h]
        refine ⟨fun _ => ?_, fun h3 => ?_⟩
        · revert hq
          cases FieldHits.of (chains env field fuel q) <;> cases chainsOf env field fuel ps <;>
            first | exact fun h => absurd rfl h | exact fun _ => nofun
        · have h4 := h1 (Nat.le_of_succ_le_succ h3)
          revert hq h4
          cases FieldHits.of (chains env field fuel q) <;> cases chainsOf env field fuel ps <;>
            first | exact fun h => absurd rfl h | exact fun _ h => absurd rfl h | exact fun _ _ => rfl
      · rw [ite_eq_right h]
        refine ⟨fun h3 => ?_, fun h3 => ?_⟩
        · have h4 := h1 h3
          revert h4
          cases FieldHits.of (chains env field fuel q) <;> cases chainsOf env field fuel ps <;>
            first | exact fun h => absurd rfl h | exact fun _ => nofun
        · rw [h2 h3, FieldHits.join_comm]; exact FieldHits.many_join _

private theorem chainsOf_addTo (fuel p ps) :
    chainsOf env field fuel (p.addTo ps) = (FieldHits.of (chains env field fuel p)).join (chainsOf env field fuel ps) := by
  unfold FieldPlace.addTo
  split
  · rename_i h
    by_cases hp : chains env field fuel p = []
    · rw [hp]; exact (FieldHits.none_join _).symm
    · rw [(chainsOf_count env field hp ps).2 (Nat.le_of_ble_eq_true h), FieldHits.join_comm]
      exact (FieldHits.many_join _).symm
  · exact chainsOf_cons env field fuel p ps

private theorem chainsOf_foldr (fuel) : ∀ next ps : List FieldPlace, chainsOf env field fuel (next.foldr FieldPlace.addTo ps) =
    (chainsOf env field fuel next).join (chainsOf env field fuel ps)
  | [], _ => (FieldHits.none_join _).symm
  | p :: next, ps => by
      rw [List.foldr_cons, chainsOf_addTo, chainsOf_foldr fuel next ps, chainsOf_cons, FieldHits.join_assoc]

private theorem step_right (fuel) (p : FieldPlace) : FieldHits.of (chains env field (fuel + 1) p) =
    (p.step env field).1.join (chainsOf env field fuel (p.step env field).2) := by
  unfold chains findStructFieldPaths FieldPlace.step
  cases lookupStructMeta env p.mod p.name with
  | none => rfl
  | some sm =>
      dsimp only
      split
      · simp only [List.map, List.reverse_cons]; rfl
      · rw [FieldHits.none_join]
        unfold chainsOf
        congr 1
        induction sm.parents with
        | nil => rfl
        | cons q qs ih =>
            rw [List.flatMap_cons, List.map_append, ih, List.filterMap_cons]
            cases q.parentMod? with
            | none => rfl
            | some m =>
                simp only [Option.map_some, List.flatMap_cons, chains, List.map_map]
                congr 1
                refine List.map_congr_left fun c _ => ?_
                simp only [Function.comp_apply, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem stepAll_right (fuel) : ∀ ps : List FieldPlace, chainsOf env field (fuel + 1) ps =
    (stepAll (FieldPlace.step env field) ps).1.join (chainsOf env field fuel (stepAll (FieldPlace.step env field) ps).2)
  | [] => rfl
  | p :: ps => by
      rw [chainsOf_cons, stepAll_right fuel ps, step_right]
      show _ = ((p.step env field).1.join (stepAll (FieldPlace.step env field) ps).1).join (chainsOf env field fuel
        ((p.step env field).2.foldr FieldPlace.addTo (stepAll (FieldPlace.step env field) ps).2))
      rw [chainsOf_foldr, FieldHits.join_assoc, FieldHits.join_assoc, FieldHits.join_left_comm (chainsOf ..)]

private theorem searchField_right : ∀ (fuel hits) (ps : List FieldPlace),
    searchField (FieldPlace.step env field) fuel hits ps = hits.join (chainsOf env field fuel ps)
  | 0, hits, ps => by
      have h : chainsOf env field 0 ps = .none := by
        unfold chainsOf
        have h : ps.flatMap (chains env field 0) = [] := List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
        rw [h]
        rfl
      rw [h, FieldHits.join_none]
      cases hits <;> cases ps <;> rfl
  | fuel + 1, hits, ps => by
      unfold searchField
      split
      · rename_i h; cases h
      · exact (FieldHits.many_join _).symm
      · exact (FieldHits.join_none _).symm
      · rename_i h _ _
        cases h
        dsimp only
        rw [searchField_right fuel, stepAll_right, FieldHits.join_assoc]

/-- **The search finds a field exactly if one chain of projections leads to it**, and tells no chain from several. -/
theorem searchField_eq (fuel : Nat) (sMod : ModName) (sName : Name) :
    searchField (FieldPlace.step env field) fuel .none [⟨sMod, sName, []⟩] = .of (findStructFieldPaths env field fuel sMod sName) := by
  rw [searchField_right, FieldHits.none_join]
  unfold chainsOf chains
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_nil, List.nil_append, List.map_id']

end

/-- Given a projection declaration `(pMod, pDeclName)`, find the unique structure `(pMod, sName)`
    in `env` that declares a direct field `f` with `structProjName sName f = pDeclName`. -/
def findStructOfProj (env : SurfaceMetaEnv) (pMod : ModName) (pDeclName : Name) :
    Option (ModName × Name) :=
  let rec go : SurfaceMetaEnv → Option (ModName × Name)
    | [] => none
    | e :: rest =>
        if modNameEq e.mod pMod then
          match e.structMeta? with
          | some sm =>
              let directNames := sm.parents.map (·.fieldName) ++ sm.ownFields
              if directNames.any (fun f => nameEq (structProjName e.name f) pDeclName) then
                some (e.mod, e.name)
              else go rest
          | none => go rest
        else go rest
  go env

/-- The structures of `env` in `curMod` or an imported module that declare a direct field `f`, an
    own field or an `extends` parent field, as `findStructOfProj` reads them: the classes whose
    method `f` would be (ADR-19 rule 3, `docs/design/instance-args.md`). -/
def methodStructs (env : SurfaceMetaEnv) (curMod : ModName) (impMods : List ModName) (f : Name) :
    List (ModName × Name) :=
  env.filterMap fun e =>
    match e.structMeta? with
    | some sm =>
        if (modNameEq e.mod curMod || memMod e.mod impMods) &&
            (sm.parents.any (fun p => nameEq p.fieldName f) || sm.ownFields.any (fun g => nameEq g f))
        then some (e.mod, e.name) else none
    | none => none

/-- The one visible structure that declares the field `f` (`methodStructs`), or `none` when there
    is no such structure or several: a method name is resolved only when it is unique, shared by
    `Elab.lean` and `Validate.lean`. -/
def resolveMethod (env : SurfaceMetaEnv) (curMod : ModName) (impMods : List ModName) (f : Name) :
    Option (ModName × Name) :=
  match methodStructs env curMod impMods f with
  | [s] => some s
  | _ => none

/-- The binder modes of a method: those of its projection, with the receiver at index `n`, after
    the `n` implicit structure parameters, turned into an instance slot. -/
def methodModes : Nat → List BinderMode → List BinderMode
  | 0, _ :: ms => .inst :: ms
  | n + 1, m :: ms => m :: methodModes n ms
  | _, [] => []

/-! ## 5. Module-Aware Dot & Alias Disambiguation (`M.decl`, `Alias.decl` vs `e.field`) -/

/-- Look up a module prefix or import alias `m` in `modAliases` (returning its canonical `ModName`). -/
def lookupModAlias (modAliases : List (ModName × ModName)) (m : ModName) : Option ModName :=
  match modAliases.find? (fun p => modNameEq p.1 m) with
  | some p => some p.2
  | none => none

private def findKnownModPrefix (modAliases : List (ModName × ModName)) (segs : List Name) :
    Option (ModName × Name × List Name) :=
  -- Try longest prefix `p` with `1 ≤ p.length < segs.length` matching `modAliases`.
  let rec go : Nat → Option (ModName × Name × List Name)
    | 0 => none
    | n + 1 =>
        let len := n + 1
        let pref := segs.take len
        match lookupModAlias modAliases pref with
        | some targetMod =>
            match segs.drop len with
            | decl :: projs => some (targetMod, decl, projs)
            | [] => go n
        | none => go n
  if segs.length ≤ 1 then none else go (segs.length - 1)

private def foldProj (base : SurfaceExpr) : List Name → SurfaceExpr
  | [] => base
  | f :: fs => foldProj (.proj base f) fs

private def rewriteKnownModSpec (modAliases : List (ModName × ModName)) : SurfaceMapSpec Unit :=
  { onQVar := fun _ noImp mod last lvls? =>
      if noImp then
        match lookupModAlias modAliases mod with
        | some targetMod => .noImpQVar targetMod last lvls?
        | none => .noImpQVar mod last lvls?
      else
        let segs := mod ++ [last]
        match findKnownModPrefix modAliases segs with
        | some (targetMod, decl, []) => .qvar targetMod decl lvls?
        | some (targetMod, decl, projs) =>
            match lvls? with
            | none => foldProj (.qvar targetMod decl none) projs
            | some _ => .qvar mod last lvls?
        | none =>
            match lvls?, segs with
            | none, hd :: fs => foldProj (.var hd none) fs
            | _, _ => .qvar mod last lvls?
    mapTactics := true }

/-- Disambiguate dotted identifier chains `.qvar mod last lvls?` and expand import aliases
    using `modAliases` (`(prefix, canonicalMod)` pairs for the current module, imported modules,
    and `import ... as Alias` aliases): a chain whose prefix matches `modAliases` becomes
    `.qvar canonicalMod decl` (with any trailing segments as `.proj`), while a level-free chain
    with no matching prefix becomes `.proj` on `.var hd none`. Also expands `@Alias.decl` (#148). -/
def rewriteKnownModExpr (modAliases : List (ModName × ModName)) (e : SurfaceExpr) : SurfaceExpr :=
  SurfaceExpr.mapScoped (rewriteKnownModSpec modAliases) e ()

def rewriteKnownModDecl (modAliases : List (ModName × ModName)) (d : SurfaceDecl) : SurfaceDecl :=
  { d with
    params := d.params.map fun p => { p with ty := rewriteKnownModExpr modAliases p.ty }
    retTy := rewriteKnownModExpr modAliases d.retTy
    body := d.body.map (rewriteKnownModExpr modAliases) }

def rewriteKnownModDecls (modAliases : List (ModName × ModName)) (ds : List SurfaceDecl) : List SurfaceDecl :=
  ds.map (rewriteKnownModDecl modAliases)

end Feijoa.Frontend.Surface
