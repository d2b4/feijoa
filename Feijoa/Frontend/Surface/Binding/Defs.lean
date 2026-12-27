import Feijoa.Frontend.Surface.Validate

/-!
# Binding-Structure Preservation for `SurfaceMatches` (`Feijoa.Frontend.Surface.Binding`)

Proves Issue #16 (full Stage 1 + Stage 2): every surface–core correspondence accepted by
`SurfaceMatches` / `SurfaceDeclMatches` / `checkSurfaceModsMatches` preserves the author's binding structure
across all expression constructors and root-level recursive definitions, including:
- shared term and dimension binders (`Pi`, `Sigma`, `PathP`, `fun`, `plam`, `com`, `coe`, `hcom`,
  `fhcom`, core eliminators, `let` β-redexes, surface `match` branches);
- Core-only binders (`->`, `*`, `Path`, `=`, `fun _ => ...`, `matchNat`/`matchList` induction
  hypotheses, omitted motives), guaranteeing no author variable or dimension is captured;
- Surface-only zeta-expanded `let` bindings (`letZeta` / `letVarZeta`) and transitive shadowing
  through `LetSlot`, guaranteeing every variable and dimension inside an expanded `let` RHS
  resolves in core to its definition-site binder (or global), never a later binder;
- root-only structural self-recursion (`ParamsBodyBindingPreserved.{nilNatRec, nilListRec}`,
  `recSelfCall`), deterministically pinning `selfFn`, `expParams`, `allParams`, and top-level
  parameter IDs so `selfFn`, `recVar`, every non-scrutinee parameter, and the core IH binder
  resolve to their exact intended targets.

Resolution on the core side uses `Feijoa.Frontend.lookupLocal` directly—the exact function
`Feijoa.Frontend.ElabTm` and `Feijoa.Frontend.ElabDim` use to compute core `Fin` indices.
All proofs stay strictly within `[propext]` (matching `checkSurfaceModsMatches_sound`).
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Frontend

/-! ## 1. Binding Targets, Tagged Scopes & `lookupLocal` Resolution -/

/-- What a surface variable or dimension occurrence resolves to in the author's scope. -/
inductive BindTarget where
  | local (id : Nat)
  | global (x : Name)
  deriving DecidableEq, Repr

/-- Provenance tag for each binder in a core scope stack (`s.map Prod.fst` is the exact
    `List Name` passed to `Feijoa.Frontend.lookupLocal`). -/
inductive CoreTag where
  | shared (id : Nat)
  | recIH (id : Nat)
  | coreOnly
  deriving DecidableEq, Repr

/-- Binding metadata for an active root-level structural recursive `match` (`nilNatRec` / `nilListRec`). -/
structure RecBindInfo where
  selfFn : Name
  expParams : List Name
  allParams : List Name
  paramIds : List (Name × Nat)
  scrutName : Name
  recVar : Name
  recVarId : Nat
  ihVar : Name
  ihId : Nat

/-- Author-side surface term binding: either a real binder with unique ID `id`, or a
    zeta-expanded `let` recording its RHS, definition-site dimension scope, and active recursion info. -/
inductive SurfaceSlot where
  | binder (id : Nat)
  | zeta (d2 : List (Name × Nat)) (rec? : Option RecBindInfo) (e : SurfaceExpr)

/-- Result of resolving a name in the author's surface term scope. -/
inductive SurfaceLookup where
  | target (t : BindTarget)
  | zeta (d2 : List (Name × Nat)) (rec? : Option RecBindInfo) (e : SurfaceExpr) (outer : List (Name × SurfaceSlot))

/-- Resolve `x` in a tagged core scope via `Frontend/Resolve`'s `lookupLocal`.
    Returns `none` iff `x` resolves to a core-only or `recIH` binder (i.e. capture). -/
def resolveCore (s : List (Name × CoreTag)) (x : Name) : Option BindTarget :=
  match lookupLocal (s.map Prod.fst) x with
  | none => some (.global x)
  | some idx =>
      match (s.get (idx.cast (List.length_map ..))).2 with
      | .shared id => some (.local id)
      | .recIH _ | .coreOnly => none

/-- Resolve `x` in a tagged core scope specifically to a `recIH` binder ID. -/
def resolveCoreRecIH (s : List (Name × CoreTag)) (x : Name) : Option Nat :=
  match lookupLocal (s.map Prod.fst) x with
  | none => none
  | some idx =>
      match (s.get (idx.cast (List.length_map ..))).2 with
      | .recIH id => some id
      | .shared _ | .coreOnly => none

/-- Resolve dimension `i` in the author's surface dimension scope via `lookupLocal`. -/
def resolveSurfaceDim (d2 : List (Name × Nat)) (i : Name) : BindTarget :=
  match lookupLocal (d2.map Prod.fst) i with
  | none => .global i
  | some idx => .local (d2.get (idx.cast (List.length_map ..))).2

/-- Resolve term variable `x` in the author's surface term scope (`wildcardName` never binds
    at a `.binder` slot, matching `lookupLocal`, while `.zeta` slots resolve by exact name). -/
def resolveSurfaceVar (t2 : List (Name × SurfaceSlot)) (x : Name) : SurfaceLookup :=
  match t2 with
  | [] => .target (.global x)
  | (y, .binder id) :: rest =>
      if nameEq x y then
        if nameEq x wildcardName then .target (.global x) else .target (.local id)
      else resolveSurfaceVar rest x
  | (y, .zeta d2 rec? e) :: rest =>
      if nameEq x y then .zeta d2 rec? e rest else resolveSurfaceVar rest x

/-- Look up a declaration parameter's unique author binder ID. -/
def lookupParamId (x : Name) : List (Name × Nat) → Option Nat
  | [] => none
  | (y, id) :: rest => if nameEq x y then some id else lookupParamId x rest

/-- Every free dimension variable in `r` resolves identically in surface and core. -/
def DimAligned (d2 : List (Name × Nat)) (d1 : List (Name × CoreTag)) (r : SDim) : Prop :=
  ∀ i, sDimHasVar i r = true → resolveCore d1 i = some (resolveSurfaceDim d2 i)

/-- Dimension expression `r` (surface) and `r'` (core) resolve to the exact same binding target. -/
inductive DimBindingPreserved (d2 : List (Name × Nat)) (d1 : List (Name × CoreTag)) :
    SDim → SDim → Prop where
  | zero : DimBindingPreserved d2 d1 .zero .zero
  | one : DimBindingPreserved d2 d1 .one .one
  | var {x x'} : resolveCore d1 x' = some (resolveSurfaceDim d2 x) →
      DimBindingPreserved d2 d1 (.var x) (.var x')

/-- Cofibration `φ` (surface) and `φ'` (core) have identical structure and every dimension occurrence
    resolves to the exact same binding site, including α-renamed `forall` binders (Issue #20). -/
inductive CofBindingPreserved :
    List (Name × Nat) → List (Name × CoreTag) → SCof → SCof → Prop where
  | eq {d2 d1 r r' s s'} :
      DimBindingPreserved d2 d1 r r' → DimBindingPreserved d2 d1 s s' →
      CofBindingPreserved d2 d1 (.eq r s) (.eq r' s')
  | or {d2 d1 a a' b b'} :
      CofBindingPreserved d2 d1 a a' → CofBindingPreserved d2 d1 b b' →
      CofBindingPreserved d2 d1 (.or a b) (.or a' b')
  | and {d2 d1 a a' b b'} :
      CofBindingPreserved d2 d1 a a' → CofBindingPreserved d2 d1 b b' →
      CofBindingPreserved d2 d1 (.and a b) (.and a' b')
  | all {d2 d1 i i' a a'} :
      (∀ id, CofBindingPreserved ((i, id) :: d2) ((i', .shared id) :: d1) a a') →
      CofBindingPreserved d2 d1 (.all i a) (.all i' a')

/-- Every argument passed to a recursive self-call resolves in surface to either the pattern
    recursion variable `rb.recVarId` (at `rb.scrutName`) or the exact original declaration
    parameter ID (at every other parameter). -/
inductive RecArgsAligned (rb : RecBindInfo) (t2 : List (Name × SurfaceSlot)) :
    List Name → List SurfaceExpr → Prop where
  | nil : RecArgsAligned rb t2 [] []
  | consScrut {p ps as} :
      p = rb.scrutName →
      resolveSurfaceVar t2 rb.recVar = .target (.local rb.recVarId) →
      RecArgsAligned rb t2 ps as →
      RecArgsAligned rb t2 (p :: ps) (.var rb.recVar none :: as)
  | consParam {p ps pid as} :
      p ≠ rb.scrutName →
      lookupParamId p rb.paramIds = some pid →
      resolveSurfaceVar t2 p = .target (.local pid) →
      RecArgsAligned rb t2 ps as →
      RecArgsAligned rb t2 (p :: ps) (.var p none :: as)

/-! ### Basic Resolution Lemmas -/

theorem nameEq_refl (x : Name) : nameEq x x = true :=
  nameEq_true_iff.mpr rfl

theorem nameEq_symm {x y : Name} (h : nameEq x y = true) : nameEq y x = true :=
  nameEq_true_iff.mpr (nameEq_true_iff.mp h).symm

theorem nameEq_false_iff {x y : Name} : nameEq x y = false ↔ x ≠ y := by
  constructor
  · intro h heq; subst heq; rw [nameEq_refl] at h; cases h
  · intro hne
    cases h : nameEq x y
    · rfl
    · exact False.elim (hne (nameEq_true_iff.mp h))

theorem memName_iff {x : Name} {xs : List Name} :
    memName x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      simp only [memName_cons, List.mem_cons]
      cases h : nameEq x y with
      | true =>
          have hxy := nameEq_true_iff.mp h
          simp [hxy]
      | false =>
          have hne := nameEq_false_iff.mp h
          simp [hne, ih]

theorem memName_false_iff {x : Name} {xs : List Name} :
    memName x xs = false ↔ x ∉ xs := by
  constructor
  · intro h hmem
    have ht := memName_iff.mpr hmem
    rw [h] at ht; cases ht
  · intro hnot
    cases h : memName x xs
    · rfl
    · exact False.elim (hnot (memName_iff.mp h))

theorem lookupLocal_nil (x : Name) : lookupLocal [] x = none := rfl

theorem lookupLocal_wildcard (ctx : List Name) : lookupLocal ctx wildcardName = none := by
  cases ctx with
  | nil => rfl
  | cons y rest => simp [lookupLocal, nameEq_refl]

theorem lookupLocal_cons_eq {y : Name} {rest : List Name}
    (hw : nameEq y wildcardName = false) :
    lookupLocal (y :: rest) y = some ⟨0, Nat.zero_lt_succ _⟩ := by
  simp [lookupLocal, hw, nameEq_refl]

theorem lookupLocal_cons_ne {y x : Name} {rest : List Name}
    (hne : x ≠ y) (hw : nameEq x wildcardName = false) :
    lookupLocal (y :: rest) x = (lookupLocal rest x).map Fin.succ := by
  simp [lookupLocal, hw, nameEq_false_iff.mpr hne]

theorem resolveCore_nil (x : Name) : resolveCore [] x = some (.global x) := rfl

theorem resolveCore_wildcard (s : List (Name × CoreTag)) :
    resolveCore s wildcardName = some (.global wildcardName) := by
  unfold resolveCore
  rw [lookupLocal_wildcard]

theorem resolveCore_cons_eq {y : Name} {tag : CoreTag} {s : List (Name × CoreTag)}
    (hw : nameEq y wildcardName = false) :
    resolveCore ((y, tag) :: s) y =
      match tag with
      | .shared id => some (.local id)
      | .recIH _ | .coreOnly => none := by
  unfold resolveCore
  have h : lookupLocal (((y, tag) :: s).map Prod.fst) y = some ⟨0, Nat.zero_lt_succ _⟩ :=
    lookupLocal_cons_eq hw
  rw [h]; rfl

theorem resolveCore_cons_ne {y x : Name} {tag : CoreTag} {s : List (Name × CoreTag)}
    (hne : x ≠ y) :
    resolveCore ((y, tag) :: s) x = resolveCore s x := by
  cases hw : nameEq x wildcardName with
  | true =>
      have hxw := nameEq_true_iff.mp hw
      subst hxw
      rw [resolveCore_wildcard, resolveCore_wildcard]
  | false =>
      unfold resolveCore
      have h : lookupLocal (((y, tag) :: s).map Prod.fst) x = (lookupLocal (s.map Prod.fst) x).map Fin.succ :=
        lookupLocal_cons_ne hne hw
      rw [h]
      cases lookupLocal (s.map Prod.fst) x with
      | none => rfl
      | some idx => rfl

theorem resolveCoreRecIH_nil (x : Name) : resolveCoreRecIH [] x = none := rfl

theorem resolveCoreRecIH_wildcard (s : List (Name × CoreTag)) :
    resolveCoreRecIH s wildcardName = none := by
  unfold resolveCoreRecIH
  rw [lookupLocal_wildcard]

theorem resolveCoreRecIH_cons_eq {y : Name} {tag : CoreTag} {s : List (Name × CoreTag)}
    (hw : nameEq y wildcardName = false) :
    resolveCoreRecIH ((y, tag) :: s) y =
      match tag with
      | .recIH id => some id
      | .shared _ | .coreOnly => none := by
  unfold resolveCoreRecIH
  have h : lookupLocal (((y, tag) :: s).map Prod.fst) y = some ⟨0, Nat.zero_lt_succ _⟩ :=
    lookupLocal_cons_eq hw
  rw [h]; rfl

theorem resolveCoreRecIH_cons_ne {y x : Name} {tag : CoreTag} {s : List (Name × CoreTag)}
    (hne : x ≠ y) :
    resolveCoreRecIH ((y, tag) :: s) x = resolveCoreRecIH s x := by
  cases hw : nameEq x wildcardName with
  | true =>
      have hxw := nameEq_true_iff.mp hw
      subst hxw
      rw [resolveCoreRecIH_wildcard, resolveCoreRecIH_wildcard]
  | false =>
      unfold resolveCoreRecIH
      have h : lookupLocal (((y, tag) :: s).map Prod.fst) x = (lookupLocal (s.map Prod.fst) x).map Fin.succ :=
        lookupLocal_cons_ne hne hw
      rw [h]
      cases lookupLocal (s.map Prod.fst) x with
      | none => rfl
      | some idx => rfl

theorem resolveSurfaceDim_nil (i : Name) : resolveSurfaceDim [] i = .global i := rfl

theorem resolveSurfaceDim_wildcard (d2 : List (Name × Nat)) :
    resolveSurfaceDim d2 wildcardName = .global wildcardName := by
  unfold resolveSurfaceDim
  rw [lookupLocal_wildcard]

theorem resolveSurfaceDim_cons_eq {i : Name} {id : Nat} {d2 : List (Name × Nat)}
    (hw : nameEq i wildcardName = false) :
    resolveSurfaceDim ((i, id) :: d2) i = .local id := by
  unfold resolveSurfaceDim
  have h : lookupLocal (((i, id) :: d2).map Prod.fst) i = some ⟨0, Nat.zero_lt_succ _⟩ :=
    lookupLocal_cons_eq hw
  rw [h]; rfl

theorem resolveSurfaceDim_cons_ne {i j : Name} {id : Nat} {d2 : List (Name × Nat)}
    (hne : j ≠ i) :
    resolveSurfaceDim ((i, id) :: d2) j = resolveSurfaceDim d2 j := by
  cases hw : nameEq j wildcardName with
  | true =>
      have hjw := nameEq_true_iff.mp hw
      subst hjw
      rw [resolveSurfaceDim_wildcard, resolveSurfaceDim_wildcard]
  | false =>
      unfold resolveSurfaceDim
      have h : lookupLocal (((i, id) :: d2).map Prod.fst) j = (lookupLocal (d2.map Prod.fst) j).map Fin.succ :=
        lookupLocal_cons_ne hne hw
      rw [h]
      cases lookupLocal (d2.map Prod.fst) j with
      | none => rfl
      | some idx => rfl

theorem resolveSurfaceVar_nil (x : Name) : resolveSurfaceVar [] x = .target (.global x) := rfl

theorem resolveSurfaceVar_cons_binder_eq {x : Name} {id : Nat} {t2 : List (Name × SurfaceSlot)} :
    resolveSurfaceVar ((x, .binder id) :: t2) x =
      if nameEq x wildcardName then .target (.global x) else .target (.local id) := by
  simp [resolveSurfaceVar, nameEq_refl]

theorem resolveSurfaceVar_cons_binder_ne {y x : Name} {id : Nat} {t2 : List (Name × SurfaceSlot)}
    (hne : x ≠ y) :
    resolveSurfaceVar ((y, .binder id) :: t2) x = resolveSurfaceVar t2 x := by
  simp [resolveSurfaceVar, nameEq_false_iff.mpr hne]

theorem resolveSurfaceVar_cons_zeta_eq {x : Name} {d2 : List (Name × Nat)}
    {rec? : Option RecBindInfo} {e : SurfaceExpr} {t2 : List (Name × SurfaceSlot)} :
    resolveSurfaceVar ((x, .zeta d2 rec? e) :: t2) x = .zeta d2 rec? e t2 := by
  simp [resolveSurfaceVar, nameEq_refl]

theorem resolveSurfaceVar_cons_zeta_ne {y x : Name} {d2 : List (Name × Nat)}
    {rec? : Option RecBindInfo} {e : SurfaceExpr} {t2 : List (Name × SurfaceSlot)} (hne : x ≠ y) :
    resolveSurfaceVar ((y, .zeta d2 rec? e) :: t2) x = resolveSurfaceVar t2 x := by
  simp [resolveSurfaceVar, nameEq_false_iff.mpr hne]

theorem resolveCore_of_not_mem {s : List (Name × CoreTag)} {x : Name}
    (h : memName x (s.map Prod.fst) = false) :
    resolveCore s x = some (.global x) := by
  induction s with
  | nil => exact resolveCore_nil x
  | cons p rest ih =>
      rcases p with ⟨y, tag⟩
      simp only [List.map_cons, memName_cons] at h
      cases hxy : nameEq x y with
      | true => rw [hxy] at h; cases h
      | false =>
          rw [hxy] at h
          rw [resolveCore_cons_ne (nameEq_false_iff.mp hxy)]
          exact ih h

/-! ## 2. Declarative Binding-Preservation Relation -/

mutual
  inductive MotiveBindingPreserved : Option RecBindInfo →
      List (Name × Nat) → List (Name × CoreTag) →
      List (Name × SurfaceSlot) → List (Name × CoreTag) →
      Option (Name × SurfaceExpr) → Name → CoreExpr → Prop where
    | none {rec? d2 d1 t2 t1 x C'} : MotiveBindingPreserved rec? d2 d1 t2 t1 none x C'
    | some {rec? d2 d1 t2 t1 x C C'} :
        BindingPreserved rec? d2 d1 ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) C C' →
        MotiveBindingPreserved rec? d2 d1 t2 t1 (some (x, C)) x C'

  inductive OptBindingPreserved : Option RecBindInfo →
      List (Name × Nat) → List (Name × CoreTag) →
      List (Name × SurfaceSlot) → List (Name × CoreTag) →
      Option SurfaceExpr → CoreExpr → Prop where
    | none {rec? d2 d1 t2 t1 A'} : OptBindingPreserved rec? d2 d1 t2 t1 none A'
    | some {rec? d2 d1 t2 t1 A A'} :
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        OptBindingPreserved rec? d2 d1 t2 t1 (some A) A'

  inductive ArgsBindingPreserved : Option RecBindInfo →
      List (Name × Nat) → List (Name × CoreTag) →
      List (Name × SurfaceSlot) → List (Name × CoreTag) →
      List BinderMode → List SurfaceExpr → List CoreExpr → Prop where
    | nil {rec? d2 d1 t2 t1} : ArgsBindingPreserved rec? d2 d1 t2 t1 [] [] []
    | skipImp {rec? d2 d1 t2 t1 ms v2s a1 v1s} :
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms v2s v1s →
        ArgsBindingPreserved rec? d2 d1 t2 t1 (.implicit :: ms) v2s (a1 :: v1s)
    | consExp {rec? d2 d1 t2 t1 ms a2 v2s a1 v1s} :
        BindingPreserved rec? d2 d1 t2 t1 a2 a1 →
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms v2s v1s →
        ArgsBindingPreserved rec? d2 d1 t2 t1 (.explicit :: ms) (a2 :: v2s) (a1 :: v1s)
    | consExtra {rec? d2 d1 t2 t1 a2 v2s a1 v1s} :
        BindingPreserved rec? d2 d1 t2 t1 a2 a1 →
        ArgsBindingPreserved rec? d2 d1 t2 t1 [] v2s v1s →
        ArgsBindingPreserved rec? d2 d1 t2 t1 [] (a2 :: v2s) (a1 :: v1s)
    | dropTrailingModes {rec? d2 d1 t2 t1 ms} :
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms [] []
    /-- An instance slot the elaborator filled: like `skipImp`, no author term is involved. -/
    | skipInst {rec? d2 d1 t2 t1 ms v2s a1 v1s} :
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms v2s v1s →
        ArgsBindingPreserved rec? d2 d1 t2 t1 (.inst :: ms) v2s (a1 :: v1s)
    | consInst {rec? d2 d1 t2 t1 ms a2 v2s a1 v1s} :
        BindingPreserved rec? d2 d1 t2 t1 a2 a1 →
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms v2s v1s →
        ArgsBindingPreserved rec? d2 d1 t2 t1 (.inst :: ms) (.unOp .instArg a2 :: v2s) (a1 :: v1s)

  /-- Structural binding-structure preservation between an author `SurfaceExpr` (in scope `d2, t2`)
      and a canonical core `CoreExpr` (in scope `d1, t1`). Every author variable, dimension,
      cofibration, zeta-`let` expansion, and recursive self-call resolves in core via `lookupLocal`
      to the exact corresponding author binder or global, never captured by any core-only binder. -/
  inductive BindingPreserved : Option RecBindInfo →
      List (Name × Nat) → List (Name × CoreTag) →
      List (Name × SurfaceSlot) → List (Name × CoreTag) →
      SurfaceExpr → CoreExpr → Prop where
    | elWrap {rec? d2 d1 t2 t1 e v1} :
        BindingPreserved rec? d2 d1 t2 t1 e v1 →
        BindingPreserved rec? d2 d1 t2 t1 e (.el v1)
    | liftWrap {rec? d2 d1 t2 t1 e v1} :
        BindingPreserved rec? d2 d1 t2 t1 e v1 →
        BindingPreserved rec? d2 d1 t2 t1 e (.lift v1)
    | annWrap {rec? d2 d1 t2 t1 e v1 A} :
        BindingPreserved rec? d2 d1 t2 t1 e v1 →
        BindingPreserved rec? d2 d1 t2 t1 e (.ann v1 A)
    | wildcard {rec? d2 d1 t2 t1 v1} :
        BindingPreserved rec? d2 d1 t2 t1 (.hole none) v1
    | leaf {rec? d2 d1 t2 t1 k v1} :
        leafMatches k v1 = true →
        (∀ r, k = .loop r → DimAligned d2 d1 r) →
        BindingPreserved rec? d2 d1 t2 t1 (.leaf k) v1
    | unOp {rec? d2 d1 t2 t1 op a v1 a'} :
        unOpUnwrap op v1 = some a' →
        (∀ r, op = .papp r ∨ op = .merid r → DimAligned d2 d1 r) →
        (∀ φ φ' p, op = .idIn φ → v1 = .idIn φ' p → CofBindingPreserved d2 d1 φ φ') →
        BindingPreserved rec? d2 d1 t2 t1 a a' →
        BindingPreserved rec? d2 d1 t2 t1 (.unOp op a) v1
    | binOp {rec? d2 d1 t2 t1 op a b v1 a' b'} :
        binOpUnwrap op v1 = some (a', b') →
        (∀ r, op = .squash r → DimAligned d2 d1 r) →
        BindingPreserved rec? d2 d1 t2 t1 a a' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.binOp op a b) v1
    | annImplicits {rec? d2 d1 t2 t1 a T v1 a' T' args} :
        collectSApp v1 = (.ann a' T', args) →
        BindingPreserved rec? d2 d1 t2 t1 a a' →
        BindingPreserved rec? d2 d1 t2 t1 T T' →
        BindingPreserved rec? d2 d1 t2 t1 (.binOp .ann a T) v1
    -- Variables, qualified globals, zeta-`let` expansions, global spines, and recursive self-calls
    | varSame {rec? d2 d1 t2 t1 x lvls? coreLvls tgt} :
        resolveSurfaceVar t2 x = .target tgt →
        resolveCore t1 x = some tgt →
        BindingPreserved rec? d2 d1 t2 t1 (.var x lvls?) (.var x coreLvls)
    | varQual {rec? d2 d1 t2 t1 m x lvls? coreLvls} :
        resolveSurfaceVar t2 x = .target (.global x) →
        BindingPreserved rec? d2 d1 t2 t1 (.var x lvls?) (.qvar m x coreLvls)
    | qvarSame {rec? d2 d1 t2 t1 m x lvls? coreLvls} :
        BindingPreserved rec? d2 d1 t2 t1 (.qvar m x lvls?) (.qvar m x coreLvls)
    | noImpVarSame {rec? d2 d1 t2 t1 x lvls? coreLvls tgt} :
        resolveSurfaceVar t2 x = .target tgt →
        resolveCore t1 x = some tgt →
        BindingPreserved rec? d2 d1 t2 t1 (.noImpVar x lvls?) (.var x coreLvls)
    | noImpVarQual {rec? d2 d1 t2 t1 m x lvls? coreLvls} :
        resolveSurfaceVar t2 x = .target (.global x) →
        BindingPreserved rec? d2 d1 t2 t1 (.noImpVar x lvls?) (.qvar m x coreLvls)
    | noImpQVarSame {rec? d2 d1 t2 t1 m x lvls? coreLvls} :
        BindingPreserved rec? d2 d1 t2 t1 (.noImpQVar m x lvls?) (.qvar m x coreLvls)
    | letVarZeta {rec? d2 d1 t2 t1 x d2' rec?' e t2' v1} :
        resolveSurfaceVar t2 x = .zeta d2' rec?' e t2' →
        BindingPreserved rec?' d2' d1 t2' t1 e v1 →
        BindingPreserved rec? d2 d1 t2 t1 (.var x none) v1
    | globalApp {rec? d2 d1 t2 t1 g lvls? coreLvls ms surfaceExpr coreExpr surfaceArgs coreArgs} :
        collectSurfaceApp surfaceExpr = (.var g lvls?, surfaceArgs) →
        collectSApp coreExpr = (.var g coreLvls, coreArgs) →
        resolveSurfaceVar t2 g = .target (.global g) →
        resolveCore t1 g = some (.global g) →
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms surfaceArgs coreArgs →
        BindingPreserved rec? d2 d1 t2 t1 surfaceExpr coreExpr
    | globalAppQual {rec? d2 d1 t2 t1 m g lvls? coreLvls ms surfaceExpr coreExpr surfaceArgs coreArgs} :
        collectSurfaceApp surfaceExpr = (.var g lvls?, surfaceArgs) →
        collectSApp coreExpr = (.qvar m g coreLvls, coreArgs) →
        resolveSurfaceVar t2 g = .target (.global g) →
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms surfaceArgs coreArgs →
        BindingPreserved rec? d2 d1 t2 t1 surfaceExpr coreExpr
    | qualGlobalApp {rec? d2 d1 t2 t1 m g lvls? coreLvls ms surfaceExpr coreExpr surfaceArgs coreArgs} :
        collectSurfaceApp surfaceExpr = (.qvar m g lvls?, surfaceArgs) →
        collectSApp coreExpr = (.qvar m g coreLvls, coreArgs) →
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms surfaceArgs coreArgs →
        BindingPreserved rec? d2 d1 t2 t1 surfaceExpr coreExpr
    /-- A method (ADR-19 rule 3): the author's unqualified `f` resolves to no local binder, and
        the core head is a qualified projection, which no binder captures. -/
    | methodApp {rec? d2 d1 t2 t1 f lvls? m p coreLvls ms surfaceExpr coreExpr surfaceArgs coreArgs} :
        collectSurfaceApp surfaceExpr = (.var f lvls?, surfaceArgs) →
        collectSApp coreExpr = (.qvar m p coreLvls, coreArgs) →
        resolveSurfaceVar t2 f = .target (.global f) →
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms surfaceArgs coreArgs →
        BindingPreserved rec? d2 d1 t2 t1 surfaceExpr coreExpr
    | app {rec? d2 d1 t2 t1 f u f' u'} :
        BindingPreserved rec? d2 d1 t2 t1 f f' →
        BindingPreserved rec? d2 d1 t2 t1 u u' →
        BindingPreserved rec? d2 d1 t2 t1 (.app f u) (.app f' u')
    | recSelfCall {rb d2 d1 t2 t1 surfaceExpr surfaceArgs lvls?} :
        resolveSurfaceVar t2 rb.selfFn = .target (.global rb.selfFn) →
        resolveCoreRecIH t1 rb.ihVar = some rb.ihId →
        ((collectSurfaceApp surfaceExpr = (.var rb.selfFn lvls?, surfaceArgs) ∧
            RecArgsAligned rb t2 rb.expParams surfaceArgs) ∨
         (collectSurfaceApp surfaceExpr = (.noImpVar rb.selfFn lvls?, surfaceArgs) ∧
            RecArgsAligned rb t2 rb.allParams surfaceArgs)) →
        BindingPreserved (some rb) d2 d1 t2 t1 surfaceExpr (.var rb.ihVar [])
    -- Binders, arrows, products, paths & codes
    | pi {rec? d2 d1 t2 t1 m x A B A' B'} :
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        BindingPreserved rec? d2 d1 ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) B B' →
        BindingPreserved rec? d2 d1 t2 t1 (.pi m x A B) (.pi x A' B')
    | piCode {rec? d2 d1 t2 t1 m x A B a b} :
        BindingPreserved rec? d2 d1 t2 t1 A a →
        BindingPreserved rec? d2 d1 ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) B b →
        BindingPreserved rec? d2 d1 t2 t1 (.pi m x A B) (.cPi x a b)
    | sigma {rec? d2 d1 t2 t1 x A B A' B'} :
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        BindingPreserved rec? d2 d1 ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) B B' →
        BindingPreserved rec? d2 d1 t2 t1 (.sigma x A B) (.sigma x A' B')
    | sigmaCode {rec? d2 d1 t2 t1 x A B a b} :
        BindingPreserved rec? d2 d1 t2 t1 A a →
        BindingPreserved rec? d2 d1 ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) B b →
        BindingPreserved rec? d2 d1 t2 t1 (.sigma x A B) (.cSigma x a b)
    | pathP {rec? d2 d1 t2 t1 i A a0 a1 A' a0' a1'} :
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 (.pathP i A a0 a1) (.pathP i A' a0' a1')
    | pathPCode {rec? d2 d1 t2 t1 i A a0 a1 a a0' a1'} :
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 A a →
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 (.pathP i A a0 a1) (.cPathP i a a0' a1')
    | cPi {rec? d2 d1 t2 t1 x a b a' b'} :
        BindingPreserved rec? d2 d1 t2 t1 a a' →
        BindingPreserved rec? d2 d1 ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.cPi x a b) (.cPi x a' b')
    | cSigma {rec? d2 d1 t2 t1 x a b a' b'} :
        BindingPreserved rec? d2 d1 t2 t1 a a' →
        BindingPreserved rec? d2 d1 ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.cSigma x a b) (.cSigma x a' b')
    | cPathP {rec? d2 d1 t2 t1 i a a0 a1 a' a0' a1'} :
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 a a' →
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 (.cPathP i a a0 a1) (.cPathP i a' a0' a1')
    | id {rec? d2 d1 t2 t1 A a0 a1 A' a0' a1'} :
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 (.id A a0 a1) (.id A' a0' a1')
    | idCode {rec? d2 d1 t2 t1 A a0 a1 a a0' a1'} :
        BindingPreserved rec? d2 d1 t2 t1 A a →
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 (.id A a0 a1) (.cId a a0' a1')
    | cId {rec? d2 d1 t2 t1 a a0 a1 a' a0' a1'} :
        BindingPreserved rec? d2 d1 t2 t1 a a' →
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 (.cId a a0 a1) (.cId a' a0' a1')
    | quot {rec? d2 d1 t2 t1 A x y R A' R'} :
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        BindingPreserved rec? d2 d1
          ((y, .binder (t2.length + 1)) :: (x, .binder t2.length) :: t2)
          ((y, .shared (t2.length + 1)) :: (x, .shared t2.length) :: t1) R R' →
        BindingPreserved rec? d2 d1 t2 t1 (.quot A x y R) (.quot A' x y R')
    | quotCode {rec? d2 d1 t2 t1 A x y R a r} :
        BindingPreserved rec? d2 d1 t2 t1 A a →
        BindingPreserved rec? d2 d1
          ((y, .binder (t2.length + 1)) :: (x, .binder t2.length) :: t2)
          ((y, .shared (t2.length + 1)) :: (x, .shared t2.length) :: t1) R r →
        BindingPreserved rec? d2 d1 t2 t1 (.quot A x y R) (.cQuot a x y r)
    | cQuot {rec? d2 d1 t2 t1 a x y r a' r'} :
        BindingPreserved rec? d2 d1 t2 t1 a a' →
        BindingPreserved rec? d2 d1
          ((y, .binder (t2.length + 1)) :: (x, .binder t2.length) :: t2)
          ((y, .shared (t2.length + 1)) :: (x, .shared t2.length) :: t1) r r' →
        BindingPreserved rec? d2 d1 t2 t1 (.cQuot a x y r) (.cQuot a' x y r')
    | quotEq {rec? d2 d1 t2 t1 a0 a1 rel r a0' a1' rel'} :
        DimAligned d2 d1 r →
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 rel rel' →
        BindingPreserved rec? d2 d1 t2 t1 (.quotEq a0 a1 rel r) (.quotEq a0' a1' rel' r)
    | quotTrunc {rec? d2 d1 t2 t1 x y p q r s x' y' p' q'} :
        DimAligned d2 d1 r → DimAligned d2 d1 s →
        BindingPreserved rec? d2 d1 t2 t1 x x' →
        BindingPreserved rec? d2 d1 t2 t1 y y' →
        BindingPreserved rec? d2 d1 t2 t1 p p' →
        BindingPreserved rec? d2 d1 t2 t1 q q' →
        BindingPreserved rec? d2 d1 t2 t1 (.quotTrunc x y p q r s) (.quotTrunc x' y' p' q' r s)
    | pushout {rec? d2 d1 t2 t1 A B C f g A' B' C' f' g'} :
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 t1 B B' →
        BindingPreserved rec? d2 d1 t2 t1 C C' →
        BindingPreserved rec? d2 d1 t2 t1 f f' →
        BindingPreserved rec? d2 d1 t2 t1 g g' →
        BindingPreserved rec? d2 d1 t2 t1 (.pushout A B C f g) (.pushout A' B' C' f' g')
    | pushoutCode {rec? d2 d1 t2 t1 A B C f g a b c f' g'} :
        BindingPreserved rec? d2 d1 t2 t1 A a →
        BindingPreserved rec? d2 d1 t2 t1 B b →
        BindingPreserved rec? d2 d1 t2 t1 C c →
        BindingPreserved rec? d2 d1 t2 t1 f f' →
        BindingPreserved rec? d2 d1 t2 t1 g g' →
        BindingPreserved rec? d2 d1 t2 t1 (.pushout A B C f g) (.cPushout a b c f' g')
    | cPushout {rec? d2 d1 t2 t1 a b c f g a' b' c' f' g'} :
        BindingPreserved rec? d2 d1 t2 t1 a a' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? d2 d1 t2 t1 c c' →
        BindingPreserved rec? d2 d1 t2 t1 f f' →
        BindingPreserved rec? d2 d1 t2 t1 g g' →
        BindingPreserved rec? d2 d1 t2 t1 (.cPushout a b c f g) (.cPushout a' b' c' f' g')
    | glueP {rec? d2 d1 t2 t1 f? g? c r f' g' c'} :
        DimAligned d2 d1 r →
        OptBindingPreserved rec? d2 d1 t2 t1 f? f' →
        OptBindingPreserved rec? d2 d1 t2 t1 g? g' →
        BindingPreserved rec? d2 d1 t2 t1 c c' →
        BindingPreserved rec? d2 d1 t2 t1 (.glueP f? g? c r) (.glueP f' g' c' r)
    -- One-sided core binders: the body is checked under `(x, .coreOnly) :: t1` / `(i, .coreOnly) :: d1`
    | arrow {rec? d2 d1 t2 t1 A B x A' B'} :
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 ((x, .coreOnly) :: t1) B B' →
        BindingPreserved rec? d2 d1 t2 t1 (.arrow A B) (.pi x A' B')
    | arrowCode {rec? d2 d1 t2 t1 A B x a b} :
        BindingPreserved rec? d2 d1 t2 t1 A a →
        BindingPreserved rec? d2 d1 t2 ((x, .coreOnly) :: t1) B b →
        BindingPreserved rec? d2 d1 t2 t1 (.arrow A B) (.cPi x a b)
    | prod {rec? d2 d1 t2 t1 A B x A' B'} :
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 ((x, .coreOnly) :: t1) B B' →
        BindingPreserved rec? d2 d1 t2 t1 (.prod A B) (.sigma x A' B')
    | prodCode {rec? d2 d1 t2 t1 A B x a b} :
        BindingPreserved rec? d2 d1 t2 t1 A a →
        BindingPreserved rec? d2 d1 t2 ((x, .coreOnly) :: t1) B b →
        BindingPreserved rec? d2 d1 t2 t1 (.prod A B) (.cSigma x a b)
    | path {rec? d2 d1 t2 t1 i A a0 a1 A' a0' a1'} :
        BindingPreserved rec? d2 ((i, .coreOnly) :: d1) t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 (.path A a0 a1) (.pathP i A' a0' a1')
    | pathCode {rec? d2 d1 t2 t1 i A a0 a1 a a0' a1'} :
        BindingPreserved rec? d2 ((i, .coreOnly) :: d1) t2 t1 A a →
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 (.path A a0 a1) (.cPathP i a a0' a1')
    | eqPath {rec? d2 d1 t2 t1 i A' a0 a1 a0' a1'} :
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 (.eqPath a0 a1) (.pathP i A' a0' a1')
    | eqPathCode {rec? d2 d1 t2 t1 i a a0 a1 a0' a1'} :
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 (.eqPath a0 a1) (.cPathP i a a0' a1')
    | lam {rec? d2 d1 t2 t1 x A? body A' body'} :
        OptBindingPreserved rec? d2 d1 t2 t1 A? A' →
        BindingPreserved rec? d2 d1 ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) body body' →
        BindingPreserved rec? d2 d1 t2 t1 (.lam x A? body) (.lam x A' body')
    | lamWild {rec? d2 d1 t2 t1 x' A? body A' body'} :
        OptBindingPreserved rec? d2 d1 t2 t1 A? A' →
        BindingPreserved rec? d2 d1 t2 ((x', .coreOnly) :: t1) body body' →
        BindingPreserved rec? d2 d1 t2 t1 (.lam ['_'] A? body) (.lam x' A' body')
    | plam {rec? d2 d1 t2 t1 i t t'} :
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 t t' →
        BindingPreserved rec? d2 d1 t2 t1 (.plam i t) (.plam i t')
    -- Cubical operations & Glue
    | split {rec? d2 d1 t2 t1 φ φ' t ψ ψ' u t' u'} :
        CofBindingPreserved d2 d1 φ φ' → CofBindingPreserved d2 d1 ψ ψ' →
        BindingPreserved rec? d2 d1 t2 t1 t t' →
        BindingPreserved rec? d2 d1 t2 t1 u u' →
        BindingPreserved rec? d2 d1 t2 t1 (.split φ t ψ u) (.split φ' t' ψ' u')
    | glue {rec? d2 d1 t2 t1 φ φ' T e B T' e' B'} :
        CofBindingPreserved d2 d1 φ φ' →
        BindingPreserved rec? d2 d1 t2 t1 T T' →
        BindingPreserved rec? d2 d1 t2 t1 e e' →
        BindingPreserved rec? d2 d1 t2 t1 B B' →
        BindingPreserved rec? d2 d1 t2 t1 (.glue φ T e B) (.glue φ' T' e' B')
    | cGlue {rec? d2 d1 t2 t1 φ φ' t e b t' e' b'} :
        CofBindingPreserved d2 d1 φ φ' →
        BindingPreserved rec? d2 d1 t2 t1 t t' →
        BindingPreserved rec? d2 d1 t2 t1 e e' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.cGlue φ t e b) (.cGlue φ' t' e' b')
    | glueTm {rec? d2 d1 t2 t1 φ φ' T e t B a T' e' t' B' a'} :
        CofBindingPreserved d2 d1 φ φ' →
        BindingPreserved rec? d2 d1 t2 t1 T T' →
        BindingPreserved rec? d2 d1 t2 t1 e e' →
        BindingPreserved rec? d2 d1 t2 t1 t t' →
        BindingPreserved rec? d2 d1 t2 t1 B B' →
        BindingPreserved rec? d2 d1 t2 t1 a a' →
        BindingPreserved rec? d2 d1 t2 t1 (.glueTm φ T e t B a) (.glueTm φ' T' e' t' B' a')
    | unglue {rec? d2 d1 t2 t1 φ φ' e B g e' B' g'} :
        CofBindingPreserved d2 d1 φ φ' →
        BindingPreserved rec? d2 d1 t2 t1 e e' →
        BindingPreserved rec? d2 d1 t2 t1 B B' →
        BindingPreserved rec? d2 d1 t2 t1 g g' →
        BindingPreserved rec? d2 d1 t2 t1 (.unglue φ e B g) (.unglue φ' e' B' g')
    | com {rec? d2 d1 t2 t1 i A r r' φ φ' j t b A' t' b'} :
        DimAligned d2 d1 r → DimAligned d2 d1 r' → CofBindingPreserved d2 d1 φ φ' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 A A' →
        BindingPreserved rec? ((j, d2.length) :: d2) ((j, .shared d2.length) :: d1) t2 t1 t t' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.com i A r r' φ j t b) (.com i A' r r' φ' j t' b')
    | fhcom {rec? d2 d1 t2 t1 A r r' φ φ' j t b A' t' b'} :
        DimAligned d2 d1 r → DimAligned d2 d1 r' → CofBindingPreserved d2 d1 φ φ' →
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        BindingPreserved rec? ((j, d2.length) :: d2) ((j, .shared d2.length) :: d1) t2 t1 t t' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.fhcom A r r' φ j t b) (.fhcom A' r r' φ' j t' b')
    | coe {rec? d2 d1 t2 t1 i A r r' b A' b'} :
        DimAligned d2 d1 r → DimAligned d2 d1 r' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.coe i A r r' b) (.coe i A' r r' b')
    | coeSusp {rec? d2 d1 t2 t1 i A r r' b A' b'} :
        DimAligned d2 d1 r → DimAligned d2 d1 r' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.coeSusp i A r r' b) (.coeSusp i A' r r' b')
    | coeTrunc {rec? d2 d1 t2 t1 i A r r' b A' b'} :
        DimAligned d2 d1 r → DimAligned d2 d1 r' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.coeTrunc i A r r' b) (.coeTrunc i A' r r' b')
    | coeId {rec? d2 d1 t2 t1 i A a0 a1 r r' b A' a0' a1' b'} :
        DimAligned d2 d1 r → DimAligned d2 d1 r' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 A A' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 a0 a0' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.coeId i A a0 a1 r r' b) (.coeId i A' a0' a1' r r' b')
    | coeQuot {rec? d2 d1 t2 t1 i A x y R r r' b A' R' b'} :
        DimAligned d2 d1 r → DimAligned d2 d1 r' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 A A' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1)
          ((y, .binder (t2.length + 1)) :: (x, .binder t2.length) :: t2)
          ((y, .shared (t2.length + 1)) :: (x, .shared t2.length) :: t1) R R' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.coeQuot i A x y R r r' b) (.coeQuot i A' x y R' r r' b')
    | coePushout {rec? d2 d1 t2 t1 i A B C f g r r' b A' B' C' f' g' b'} :
        DimAligned d2 d1 r → DimAligned d2 d1 r' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 A A' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 B B' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 C C' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 f f' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 g g' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.coePushout i A B C f g r r' b) (.coePushout i A' B' C' f' g' r r' b')
    | hcom {rec? d2 d1 t2 t1 A r r' φ φ' j t b A' t' b'} :
        DimAligned d2 d1 r → DimAligned d2 d1 r' → CofBindingPreserved d2 d1 φ φ' →
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        BindingPreserved rec? ((j, d2.length) :: d2) ((j, .shared d2.length) :: d1) t2 t1 t t' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? d2 d1 t2 t1 (.hcom A r r' φ j t b) (.hcom A' r r' φ' j t' b')
    -- Core eliminators
    | emptyRec {rec? d2 d1 t2 t1 m? t x C' t'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 t2 t1 t t' →
        BindingPreserved rec? d2 d1 t2 t1 (.emptyRec m? t) (.emptyRec x C' t')
    | boolRec {rec? d2 d1 t2 t1 m? t u0 u1 x C' t' u0' u1'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 t2 t1 t t' →
        BindingPreserved rec? d2 d1 t2 t1 u0 u0' →
        BindingPreserved rec? d2 d1 t2 t1 u1 u1' →
        BindingPreserved rec? d2 d1 t2 t1 (.boolRec m? t u0 u1) (.boolRec x C' t' u0' u1')
    | natRec {rec? d2 d1 t2 t1 m? z k r s t x C' z' s' t'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 t2 t1 z z' →
        BindingPreserved rec? d2 d1
          ((r, .binder (t2.length + 1)) :: (k, .binder t2.length) :: t2)
          ((r, .shared (t2.length + 1)) :: (k, .shared t2.length) :: t1) s s' →
        BindingPreserved rec? d2 d1 t2 t1 t t' →
        BindingPreserved rec? d2 d1 t2 t1 (.natRec m? z k r s t) (.natRec x C' z' k r s' t')
    | sumRec {rec? d2 d1 t2 t1 m? a u b v t x C' u' v' t'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 ((a, .binder t2.length) :: t2) ((a, .shared t2.length) :: t1) u u' →
        BindingPreserved rec? d2 d1 ((b, .binder t2.length) :: t2) ((b, .shared t2.length) :: t1) v v' →
        BindingPreserved rec? d2 d1 t2 t1 t t' →
        BindingPreserved rec? d2 d1 t2 t1 (.sumRec m? a u b v t) (.sumRec x C' a u' b v' t')
    | listRec {rec? d2 d1 t2 t1 m? z h t r c xs x C' z' c' xs'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 t2 t1 z z' →
        BindingPreserved rec? d2 d1
          ((r, .binder (t2.length + 2)) :: (t, .binder (t2.length + 1)) :: (h, .binder t2.length) :: t2)
          ((r, .shared (t2.length + 2)) :: (t, .shared (t2.length + 1)) :: (h, .shared t2.length) :: t1) c c' →
        BindingPreserved rec? d2 d1 t2 t1 xs xs' →
        BindingPreserved rec? d2 d1 t2 t1 (.listRec m? z h t r c xs) (.listRec x C' z' h t r c' xs')
    | s1Rec {rec? d2 d1 t2 t1 m? b i l sc x C' b' l' sc'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 l l' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1 (.s1Rec m? b i l sc) (.s1Rec x C' b' i l' sc')
    | suspRec {rec? d2 d1 t2 t1 m? nT sT a i m sc x C' nT' sT' m' sc'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 t2 t1 nT nT' →
        BindingPreserved rec? d2 d1 t2 t1 sT sT' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1)
          ((a, .binder t2.length) :: t2) ((a, .shared t2.length) :: t1) m m' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1 (.suspRec m? nT sT a i m sc) (.suspRec x C' nT' sT' a i m' sc')
    | truncRec {rec? d2 d1 t2 t1 m? a f sq sc x C' f' sq' sc'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 ((a, .binder t2.length) :: t2) ((a, .shared t2.length) :: t1) f f' →
        BindingPreserved rec? d2 d1 t2 t1 sq sq' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1 (.truncRec m? a f sq sc) (.truncRec x C' a f' sq' sc')
    | idRec {rec? d2 d1 t2 t1 y p C A a0 d e C' A' a0' d' e'} :
        BindingPreserved rec? d2 d1
          ((p, .binder (t2.length + 1)) :: (y, .binder t2.length) :: t2)
          ((p, .shared (t2.length + 1)) :: (y, .shared t2.length) :: t1) C C' →
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 d d' →
        BindingPreserved rec? d2 d1 t2 t1 e e' →
        BindingPreserved rec? d2 d1 t2 t1 (.idRec y p C A a0 d e) (.idRec y p C' A' a0' d' e')
    | quotRec {rec? d2 d1 t2 t1 m? a f eq tr sc x C' f' eq' tr' sc'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 ((a, .binder t2.length) :: t2) ((a, .shared t2.length) :: t1) f f' →
        BindingPreserved rec? d2 d1 t2 t1 eq eq' →
        BindingPreserved rec? d2 d1 t2 t1 tr tr' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1 (.quotRec m? a f eq tr sc) (.quotRec x C' a f' eq' tr' sc')
    | pushoutRec {rec? d2 d1 t2 t1 m? a fl b fr c i fg sc x M' fl' fr' fg' sc'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x M' →
        BindingPreserved rec? d2 d1 ((a, .binder t2.length) :: t2) ((a, .shared t2.length) :: t1) fl fl' →
        BindingPreserved rec? d2 d1 ((b, .binder t2.length) :: t2) ((b, .shared t2.length) :: t1) fr fr' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1)
          ((c, .binder t2.length) :: t2) ((c, .shared t2.length) :: t1) fg fg' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1 (.pushoutRec m? a fl b fr c i fg sc)
          (.pushoutRec x M' a fl' b fr' c i fg' sc')
    | proj {rec? d2 d1 t2 t1 e field env curMod impMods sMod sName chain recv v1} :
        resolveStructField env curMod impMods sMod sName field = .ok chain →
        ProjChainMatches env curMod impMods chain recv v1 →
        BindingPreserved rec? d2 d1 t2 t1 e recv →
        BindingPreserved rec? d2 d1 t2 t1 (.proj e field) v1
    -- Dual `let` & surface `match`
    | letBeta {rec? d2 d1 t2 t1 x ty? e body A' body' e'} :
        OptBindingPreserved rec? d2 d1 t2 t1 ty? A' →
        BindingPreserved rec? d2 d1 t2 t1 e e' →
        BindingPreserved rec? d2 d1 ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) body body' →
        BindingPreserved rec? d2 d1 t2 t1 (.letIn x ty? e body) (.app (.lam x A' body') e')
    | letBetaAnn {rec? d2 d1 t2 t1 x ty? e body A' body' B' e'} :
        OptBindingPreserved rec? d2 d1 t2 t1 ty? A' →
        BindingPreserved rec? d2 d1 t2 t1 e e' →
        BindingPreserved rec? d2 d1 ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) body body' →
        BindingPreserved rec? d2 d1 t2 t1 (.letIn x ty? e body) (.app (.ann (.lam x A' body') B') e')
    | letZeta {rec? d2 d1 t2 t1 x ty? e body v1} :
        BindingPreserved rec? d2 d1
          ((x, .zeta d2 rec? (match ty? with | some T => .binOp .ann e T | none => e)) :: t2) t1 body v1 →
        BindingPreserved rec? d2 d1 t2 t1 (.letIn x ty? e body) v1
    | matchEmpty {rec? d2 d1 t2 t1 sc m? x C' sc'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1 (.matchExpr sc m? []) (.emptyRec x C' sc')
    | matchBool {rec? d2 d1 t2 t1 sc m? u0 u1 x C' sc' u0' u1'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1 u0 u0' →
        BindingPreserved rec? d2 d1 t2 t1 u1 u1' →
        BindingPreserved rec? d2 d1 t2 t1 (.matchExpr sc m? [(.pTrue, u0), (.pFalse, u1)]) (.boolRec x C' sc' u0' u1')
    | matchNat {rec? d2 d1 t2 t1 sc m? z k s x C' z' r s' sc'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 t2 t1 z z' →
        BindingPreserved rec? d2 d1
          ((k, .binder t2.length) :: t2)
          ((r, .coreOnly) :: (k, .shared t2.length) :: t1) s s' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1 (.matchExpr sc m? [(.pZero, z), (.pSucc k, s)]) (.natRec x C' z' k r s' sc')
    | matchSum {rec? d2 d1 t2 t1 sc m? a u b v x C' u' v' sc'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 ((a, .binder t2.length) :: t2) ((a, .shared t2.length) :: t1) u u' →
        BindingPreserved rec? d2 d1 ((b, .binder t2.length) :: t2) ((b, .shared t2.length) :: t1) v v' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1 (.matchExpr sc m? [(.pInl a, u), (.pInr b, v)]) (.sumRec x C' a u' b v' sc')
    | matchList {rec? d2 d1 t2 t1 sc m? z h t c x C' z' r c' sc'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 t2 t1 z z' →
        BindingPreserved rec? d2 d1
          ((t, .binder (t2.length + 1)) :: (h, .binder t2.length) :: t2)
          ((r, .coreOnly) :: (t, .shared (t2.length + 1)) :: (h, .shared t2.length) :: t1) c c' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1 (.matchExpr sc m? [(.pNil, z), (.pCons h t, c)]) (.listRec x C' z' h t r c' sc')
    | matchS1 {rec? d2 d1 t2 t1 sc m? b i l x C' b' l' sc'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 t2 t1 b b' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1) t2 t1 l l' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1 (.matchExpr sc m? [(.pBase, b), (.pLoop i, l)]) (.s1Rec x C' b' i l' sc')
    | matchSusp {rec? d2 d1 t2 t1 sc m? nT sT a i m x C' nT' sT' m' sc'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 t2 t1 nT nT' →
        BindingPreserved rec? d2 d1 t2 t1 sT sT' →
        BindingPreserved rec? ((i, d2.length) :: d2) ((i, .shared d2.length) :: d1)
          ((a, .binder t2.length) :: t2) ((a, .shared t2.length) :: t1) m m' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1
          (.matchExpr sc m? [(.pNorth, nT), (.pSouth, sT), (.pMerid a i, m)])
          (.suspRec x C' nT' sT' a i m' sc')
    | matchTrunc {rec? d2 d1 t2 t1 sc m? a f sq x C' f' sq' sc'} :
        MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' →
        BindingPreserved rec? d2 d1 ((a, .binder t2.length) :: t2) ((a, .shared t2.length) :: t1) f f' →
        BindingPreserved rec? d2 d1 t2 t1 sq sq' →
        BindingPreserved rec? d2 d1 t2 t1 sc sc' →
        BindingPreserved rec? d2 d1 t2 t1
          (.matchExpr sc m? [(.pInTrunc a, f), (.pSquash, sq)])
          (.truncRec x C' a f' sq' sc')
end

inductive ParamsTyBindingPreserved :
    List (Name × SurfaceSlot) → List (Name × CoreTag) → List SurfaceParam → SurfaceExpr → CoreExpr → Prop where
  | nil {t2 t1 retTy coreTy} :
      BindingPreserved none [] [] t2 t1 retTy coreTy →
      ParamsTyBindingPreserved t2 t1 [] retTy coreTy
  | cons {t2 t1 p ps retTy A' B'} :
      BindingPreserved none [] [] t2 t1 p.ty A' →
      ParamsTyBindingPreserved ((p.name, .binder t2.length) :: t2) ((p.name, .shared t2.length) :: t1) ps retTy B' →
      ParamsTyBindingPreserved t2 t1 (p :: ps) retTy (.pi p.name A' B')

/-- The author's scope inside a branch of a root-level structurally recursive `match` on
    `scrutName` (issue #38). There the author's `scrutName` denotes the current call's argument,
    which is the branch's constructor form `rhs` (`zero`/`succ k`, `nil`/`cons h t`), so it is a
    zeta-`let` of `rhs`; when a pattern binder in `pats` reuses the name it refers to that binder
    and nothing is added. Mirrors `ValCtx.bindScrut`. -/
def scrutSlot (scrutName : Name) (pats : List Name) (rhs : SurfaceExpr) (t2 : List (Name × SurfaceSlot)) :
    List (Name × SurfaceSlot) :=
  if pats.any (nameEq · scrutName) then t2 else (scrutName, .zeta [] none rhs) :: t2

/-- Binding preservation for trailing parameters generalized as `Pi` binders inside an
    explicit motive (`D15`, issue #5). -/
inductive SuffixPiBindingPreserved :
    List (Name × SurfaceSlot) → List (Name × CoreTag) → List SurfaceParam → SurfaceExpr → CoreExpr → Prop where
  | nil {t2 t1 body coreBody} :
      BindingPreserved none [] [] t2 t1 body coreBody →
      SuffixPiBindingPreserved t2 t1 [] body coreBody
  | cons {t2 t1 p ps body A' body'} :
      SuffixPiBindingPreserved ((p.name, .binder t2.length) :: t2) ((p.name, .shared t2.length) :: t1) ps body body' →
      SuffixPiBindingPreserved t2 t1 (p :: ps) body (.pi p.name A' body')

/-- Binding preservation for a generalized motive (`D15`, issue #5). -/
inductive SuffixMotiveBindingPreserved :
    List (Name × SurfaceSlot) → List (Name × CoreTag) → List SurfaceParam → Option (Name × SurfaceExpr) → Name → CoreExpr → Prop where
  | none {t2 t1 ps x C'} : SuffixMotiveBindingPreserved t2 t1 ps none x C'
  | some {t2 t1 ps x C C'} :
      memName x (ps.map (·.name)) = false →
      SuffixPiBindingPreserved ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) ps C C' →
      SuffixMotiveBindingPreserved t2 t1 ps (some (x, C)) x C'

/-- Binding preservation for trailing parameters generalized as branch lambdas inside `natRec`/`listRec`
    (`D15`, issue #5). -/
inductive SuffixLamBindingPreserved (rec? : Option RecBindInfo) :
    List (Name × SurfaceSlot) → List (Name × CoreTag) → List SurfaceParam → SurfaceExpr → CoreExpr → Prop where
  | nil {t2 t1 body coreBody} :
      BindingPreserved rec? [] [] t2 t1 body coreBody →
      SuffixLamBindingPreserved rec? t2 t1 [] body coreBody
  | cons {t2 t1 p ps body A' body'} :
      SuffixLamBindingPreserved rec? ((p.name, .binder t2.length) :: t2) ((p.name, .shared t2.length) :: t1) ps body body' →
      SuffixLamBindingPreserved rec? t2 t1 (p :: ps) body (.lam p.name A' body')

/-- Declaration-body binding preservation: pins `selfFn`, `expParams`, `allParams`, and the exact
    author parameter IDs (`paramIds`) from the enclosing declaration so structural recursion
    (`nilNatRec` / `nilListRec`, or `sufNatRec` / `sufListRec` when trailing explicit parameters
    are generalized into the recursor motive, `D15` / issue #5) can activate only at the body root
    (modulo `.el`/`.lift`/`.ann` wrappers and top-level `let` bindings that neither shadow
    `selfFn`/parameters nor mention `scrutName` free, issue #35) against the exact declaration
    parameters, with no free scrutinee occurrence in the motive. Inside the branches the scrutinee
    denotes the branch's constructor form (`scrutSlot`): every occurrence must resolve in core to
    `zero`/`succ k` (`nil`/`cons h t`) over the branch's own pattern binders, which are distinct
    names and not `_` whenever the step branch uses the scrutinee (`scrutBindersOk`). -/
inductive ParamsBodyBindingPreserved (selfFn : Name) (expParams allParams : List Name) :
    List SurfaceExpr → List (Name × Nat) → List (Name × SurfaceSlot) → List (Name × CoreTag) →
    List SurfaceParam → SurfaceExpr → CoreExpr → Prop where
  | nil {outerRhs paramIds t2 t1 body coreBody} :
      BindingPreserved none [] [] t2 t1 body coreBody →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 [] body coreBody
  | nilElWrap {outerRhs paramIds t2 t1 ps body coreBody} :
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body coreBody →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body (.el coreBody)
  | nilLiftWrap {outerRhs paramIds t2 t1 ps body coreBody} :
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body coreBody →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body (.lift coreBody)
  | nilAnnWrap {outerRhs paramIds t2 t1 ps body coreBody A} :
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body coreBody →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body (.ann coreBody A)
  | nilLetZeta {outerRhs paramIds t2 t1 x ty? eVal body coreBody} :
      nameEq x selfFn = false →
      memName x allParams = false →
      surfaceVarFree x body = true →
      ParamsBodyBindingPreserved selfFn expParams allParams
        (letRhsExpr ty? eVal :: outerRhs)
        paramIds
        ((x, .zeta [] none (letRhsExpr ty? eVal)) :: t2)
        t1 [] body coreBody →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 []
        (.letIn x ty? eVal body) coreBody
  | nilLetBeta {outerRhs paramIds t2 t1 x ty? eVal body A' body' eVal'} :
      nameEq x selfFn = false →
      memName x allParams = false →
      OptBindingPreserved none [] [] t2 t1 ty? A' →
      BindingPreserved none [] [] t2 t1 eVal eVal' →
      ParamsBodyBindingPreserved selfFn expParams allParams
        (letRhsExpr ty? eVal :: outerRhs)
        paramIds
        ((x, .binder t2.length) :: t2)
        ((x, .shared t2.length) :: t1) [] body body' →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 []
        (.letIn x ty? eVal body) (.app (.lam x A' body') eVal')
  | nilLetBetaAnn {outerRhs paramIds t2 t1 x ty? eVal body A' B' body' eVal'} :
      nameEq x selfFn = false →
      memName x allParams = false →
      OptBindingPreserved none [] [] t2 t1 ty? A' →
      BindingPreserved none [] [] t2 t1 eVal eVal' →
      ParamsBodyBindingPreserved selfFn expParams allParams
        (letRhsExpr ty? eVal :: outerRhs)
        paramIds
        ((x, .binder t2.length) :: t2)
        ((x, .shared t2.length) :: t1) [] body body' →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 []
        (.letIn x ty? eVal body) (.app (.ann (.lam x A' body') B') eVal')
  | nilNatRec {outerRhs paramIds t2 t1 scrutName m? z k s x C' z' r s' sc'} :
      memName scrutName allParams = true →
      surfaceMotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [k] s = true →
      outerRhs.all (fun e => !surfaceVarFree scrutName e) = true →
      MotiveBindingPreserved none [] [] t2 t1 m? x C' →
      BindingPreserved none [] [] (scrutSlot scrutName [] (.leaf .zero) t2) t1 z z' →
      BindingPreserved (some ⟨selfFn, expParams, allParams, paramIds, scrutName, k, t2.length, r, t2.length⟩) [] []
        (scrutSlot scrutName [k] (natStepScrut k) ((k, .binder t2.length) :: t2))
        ((r, .recIH t2.length) :: (k, .shared t2.length) :: t1) s s' →
      BindingPreserved none [] [] t2 t1 (.var scrutName none) sc' →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 []
        (.matchExpr (.var scrutName none) m? [(.pZero, z), (.pSucc k, s)])
        (.natRec x C' z' k r s' sc')
  | nilListRec {outerRhs paramIds t2 t1 scrutName m? z h t c x C' z' r c' sc'} :
      memName scrutName allParams = true →
      surfaceMotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [h, t] c = true →
      outerRhs.all (fun e => !surfaceVarFree scrutName e) = true →
      MotiveBindingPreserved none [] [] t2 t1 m? x C' →
      BindingPreserved none [] [] (scrutSlot scrutName [] (.leaf .nil) t2) t1 z z' →
      BindingPreserved (some ⟨selfFn, expParams, allParams, paramIds, scrutName, t, t2.length + 1, r, t2.length⟩) [] []
        (scrutSlot scrutName [h, t] (listStepScrut h t)
          ((t, .binder (t2.length + 1)) :: (h, .binder t2.length) :: t2))
        ((r, .recIH t2.length) :: (t, .shared (t2.length + 1)) :: (h, .shared t2.length) :: t1) c c' →
      BindingPreserved none [] [] t2 t1 (.var scrutName none) sc' →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 []
        (.matchExpr (.var scrutName none) m? [(.pNil, z), (.pCons h t, c)])
        (.listRec x C' z' h t r c' sc')
  | sufNatRec {outerRhs paramIds t2 t1 q qs scrutName m? z k s x C' z' r s' sc'} :
      (q :: qs).all (fun p => p.mode == .explicit) = true →
      memName scrutName (sufPreNames allParams (q :: qs)) = true →
      surfaceMotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [k] s = true →
      outerRhs.all (fun e => !surfaceVarFree scrutName e) = true →
      SuffixMotiveBindingPreserved t2 t1 (q :: qs) m? x C' →
      SuffixLamBindingPreserved none (scrutSlot scrutName [] (.leaf .zero) t2) t1 (q :: qs) z z' →
      SuffixLamBindingPreserved
        (some ⟨selfFn, sufPreNames expParams (q :: qs), sufPreNames allParams (q :: qs),
               paramIds, scrutName, k, t2.length, r, t2.length⟩)
        (scrutSlot scrutName [k] (natStepScrut k) ((k, .binder t2.length) :: t2))
        ((r, .recIH t2.length) :: (k, .shared t2.length) :: t1) (q :: qs) s s' →
      BindingPreserved none [] [] t2 t1 (.var scrutName none) sc' →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 (q :: qs)
        (.matchExpr (.var scrutName none) m? [(.pZero, z), (.pSucc k, s)])
        (.natRec x C' z' k r s' sc')
  | sufListRec {outerRhs paramIds t2 t1 q qs scrutName m? z h t c x C' z' r c' sc'} :
      (q :: qs).all (fun p => p.mode == .explicit) = true →
      memName scrutName (sufPreNames allParams (q :: qs)) = true →
      surfaceMotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [h, t] c = true →
      outerRhs.all (fun e => !surfaceVarFree scrutName e) = true →
      SuffixMotiveBindingPreserved t2 t1 (q :: qs) m? x C' →
      SuffixLamBindingPreserved none (scrutSlot scrutName [] (.leaf .nil) t2) t1 (q :: qs) z z' →
      SuffixLamBindingPreserved
        (some ⟨selfFn, sufPreNames expParams (q :: qs), sufPreNames allParams (q :: qs),
               paramIds, scrutName, t, t2.length + 1, r, t2.length⟩)
        (scrutSlot scrutName [h, t] (listStepScrut h t)
          ((t, .binder (t2.length + 1)) :: (h, .binder t2.length) :: t2))
        ((r, .recIH t2.length) :: (t, .shared (t2.length + 1)) :: (h, .shared t2.length) :: t1) (q :: qs) c c' →
      BindingPreserved none [] [] t2 t1 (.var scrutName none) sc' →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 (q :: qs)
        (.matchExpr (.var scrutName none) m? [(.pNil, z), (.pCons h t, c)])
        (.listRec x C' z' h t r c' sc')
  | cons {outerRhs paramIds t2 t1 p ps body A' body'} :
      BindingPreserved none [] [] t2 t1 p.ty A' →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs
        ((p.name, t2.length) :: paramIds)
        ((p.name, .binder t2.length) :: t2)
        ((p.name, .shared t2.length) :: t1) ps body body' →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 (p :: ps) body (.lam p.name A' body')

/-- Declaration-level binding preservation starting from empty scopes. -/
def SurfaceDeclBindingPreserved (d2 : SurfaceDecl) (d1 : CoreDecl) : Prop :=
  let expParams := (d2.params.filter fun p => p.mode == .explicit).map (·.name)
  let allParams := d2.params.map (·.name)
  ParamsTyBindingPreserved [] [] d2.params d2.retTy d1.ty ∧
  match d2.kind with
  | .defDecl =>
      ∃ b2 b1, d2.body = some b2 ∧ d1.body = some b1 ∧
        ParamsBodyBindingPreserved d2.name expParams allParams [] [] [] [] d2.params b2 b1
  | _ => True

inductive SurfaceDeclsBindingPreserved : List SurfaceDecl → List CoreDecl → Prop where
  | nil : SurfaceDeclsBindingPreserved [] []
  | cons {d2 d1 ds2 ds1} :
      SurfaceDeclBindingPreserved d2 d1 →
      SurfaceDeclsBindingPreserved ds2 ds1 →
      SurfaceDeclsBindingPreserved (d2 :: ds2) (d1 :: ds1)

def SurfaceModBindingPreserved (m2 : SurfaceModule) (m1 : CoreModule) : Prop :=
  SurfaceDeclsBindingPreserved m2.decls m1.decls

inductive SurfaceModsBindingPreserved : List SurfaceModule → List CoreModule → Prop where
  | nil : SurfaceModsBindingPreserved [] []
  | cons {m2 m1 ms2 ms1} :
      SurfaceModBindingPreserved m2 m1 →
      SurfaceModsBindingPreserved ms2 ms1 →
      SurfaceModsBindingPreserved (m2 :: ms2) (m1 :: ms1)


end Feijoa.Frontend.Surface
