import Feijoa.Frontend.V2.Validate

/-!
# Binding-Structure Preservation for `V2Matches` (`Feijoa.Frontend.V2.Binding`)

Proves Issue #16 (full Stage 1 + Stage 2): every `V2`–`V1` correspondence accepted by
`V2Matches` / `V2DeclMatches` / `checkV2ModsMatches` preserves the author's binding structure
across all expression constructors and root-level recursive definitions, including:
- shared term and dimension binders (`Pi`, `Sigma`, `PathP`, `fun`, `plam`, `com`, `coe`, `hcom`,
  `fhcom`, core eliminators, `let` β-redexes, surface `match` branches);
- `V1`-only binders (`->`, `*`, `Path`, `=`, `fun _ => ...`, `matchNat`/`matchList` induction
  hypotheses, omitted motives), guaranteeing no author variable or dimension is captured;
- `V2`-only zeta-expanded `let` bindings (`letZeta` / `letVarZeta`) and transitive shadowing
  through `LetSlot`, guaranteeing every variable and dimension inside an expanded `let` RHS
  resolves in `V1` to its definition-site binder (or global), never a later binder;
- root-only structural self-recursion (`ParamsBodyBindingPreserved.{nilNatRec, nilListRec}`,
  `recSelfCall`), deterministically pinning `selfFn`, `expParams`, `allParams`, and top-level
  parameter IDs so `selfFn`, `recVar`, every non-scrutinee parameter, and the `V1` IH binder
  resolve to their exact intended targets.

Resolution on the `V1` side uses `Feijoa.Frontend.lookupLocal` directly—the exact function
`Feijoa.Frontend.ElabTm` and `Feijoa.Frontend.ElabDim` use to compute core `Fin` indices.
All proofs stay strictly within `[propext]` (matching `checkV2ModsMatches_sound`).
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

/-! ## 1. Binding Targets, Tagged Scopes & `lookupLocal` Resolution -/

/-- What a surface variable or dimension occurrence resolves to in the author's scope. -/
inductive BindTarget where
  | local (id : Nat)
  | global (x : Name)
  deriving DecidableEq, Repr

/-- Provenance tag for each binder in a `V1` scope stack (`s.map Prod.fst` is the exact
    `List Name` passed to `Feijoa.Frontend.lookupLocal`). -/
inductive V1Tag where
  | shared (id : Nat)
  | recIH (id : Nat)
  | v1Only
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

/-- Author-side `V2` term binding: either a real binder with unique ID `id`, or a
    zeta-expanded `let` recording its RHS, definition-site dimension scope, and active recursion info. -/
inductive V2Slot where
  | binder (id : Nat)
  | zeta (d2 : List (Name × Nat)) (rec? : Option RecBindInfo) (e : V2Expr)

/-- Result of resolving a name in the author's `V2` term scope. -/
inductive V2Lookup where
  | target (t : BindTarget)
  | zeta (d2 : List (Name × Nat)) (rec? : Option RecBindInfo) (e : V2Expr) (outer : List (Name × V2Slot))

/-- Resolve `x` in a tagged `V1` scope via `Frontend/Resolve`'s `lookupLocal`.
    Returns `none` iff `x` resolves to a `V1`-only or `recIH` binder (i.e. capture). -/
def resolveV1 (s : List (Name × V1Tag)) (x : Name) : Option BindTarget :=
  match lookupLocal (s.map Prod.fst) x with
  | none => some (.global x)
  | some idx =>
      match (s.get (idx.cast (List.length_map ..))).2 with
      | .shared id => some (.local id)
      | .recIH _ | .v1Only => none

/-- Resolve `x` in a tagged `V1` scope specifically to a `recIH` binder ID. -/
def resolveV1RecIH (s : List (Name × V1Tag)) (x : Name) : Option Nat :=
  match lookupLocal (s.map Prod.fst) x with
  | none => none
  | some idx =>
      match (s.get (idx.cast (List.length_map ..))).2 with
      | .recIH id => some id
      | .shared _ | .v1Only => none

/-- Resolve dimension `i` in the author's `V2` dimension scope via `lookupLocal`. -/
def resolveV2Dim (d2 : List (Name × Nat)) (i : Name) : BindTarget :=
  match lookupLocal (d2.map Prod.fst) i with
  | none => .global i
  | some idx => .local (d2.get (idx.cast (List.length_map ..))).2

/-- Resolve term variable `x` in the author's `V2` term scope (`wildcardName` never binds
    at a `.binder` slot, matching `lookupLocal`, while `.zeta` slots resolve by exact name). -/
def resolveV2Var (t2 : List (Name × V2Slot)) (x : Name) : V2Lookup :=
  match t2 with
  | [] => .target (.global x)
  | (y, .binder id) :: rest =>
      if nameEq x y then
        if nameEq x wildcardName then .target (.global x) else .target (.local id)
      else resolveV2Var rest x
  | (y, .zeta d2 rec? e) :: rest =>
      if nameEq x y then .zeta d2 rec? e rest else resolveV2Var rest x

/-- Look up a declaration parameter's unique author binder ID. -/
def lookupParamId (x : Name) : List (Name × Nat) → Option Nat
  | [] => none
  | (y, id) :: rest => if nameEq x y then some id else lookupParamId x rest

/-- Every free dimension variable in `r` resolves identically in `V2` and `V1`. -/
def DimAligned (d2 : List (Name × Nat)) (d1 : List (Name × V1Tag)) (r : SDim) : Prop :=
  ∀ i, sDimHasVar i r = true → resolveV1 d1 i = some (resolveV2Dim d2 i)

/-- Dimension expression `r` (`V2`) and `r'` (`V1`) resolve to the exact same binding target. -/
inductive DimBindingPreserved (d2 : List (Name × Nat)) (d1 : List (Name × V1Tag)) :
    SDim → SDim → Prop where
  | zero : DimBindingPreserved d2 d1 .zero .zero
  | one : DimBindingPreserved d2 d1 .one .one
  | var {x x'} : resolveV1 d1 x' = some (resolveV2Dim d2 x) →
      DimBindingPreserved d2 d1 (.var x) (.var x')

/-- Cofibration `φ` (`V2`) and `φ'` (`V1`) have identical structure and every dimension occurrence
    resolves to the exact same binding site, including α-renamed `forall` binders (Issue #20). -/
inductive CofBindingPreserved :
    List (Name × Nat) → List (Name × V1Tag) → SCof → SCof → Prop where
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

/-- Every argument passed to a recursive self-call resolves in `V2` to either the pattern
    recursion variable `rb.recVarId` (at `rb.scrutName`) or the exact original declaration
    parameter ID (at every other parameter). -/
inductive RecArgsAligned (rb : RecBindInfo) (t2 : List (Name × V2Slot)) :
    List Name → List V2Expr → Prop where
  | nil : RecArgsAligned rb t2 [] []
  | consScrut {p ps as} :
      p = rb.scrutName →
      resolveV2Var t2 rb.recVar = .target (.local rb.recVarId) →
      RecArgsAligned rb t2 ps as →
      RecArgsAligned rb t2 (p :: ps) (.var rb.recVar none :: as)
  | consParam {p ps pid as} :
      p ≠ rb.scrutName →
      lookupParamId p rb.paramIds = some pid →
      resolveV2Var t2 p = .target (.local pid) →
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

theorem resolveV1_nil (x : Name) : resolveV1 [] x = some (.global x) := rfl

theorem resolveV1_wildcard (s : List (Name × V1Tag)) :
    resolveV1 s wildcardName = some (.global wildcardName) := by
  unfold resolveV1
  rw [lookupLocal_wildcard]

theorem resolveV1_cons_eq {y : Name} {tag : V1Tag} {s : List (Name × V1Tag)}
    (hw : nameEq y wildcardName = false) :
    resolveV1 ((y, tag) :: s) y =
      match tag with
      | .shared id => some (.local id)
      | .recIH _ | .v1Only => none := by
  unfold resolveV1
  have h : lookupLocal (((y, tag) :: s).map Prod.fst) y = some ⟨0, Nat.zero_lt_succ _⟩ :=
    lookupLocal_cons_eq hw
  rw [h]; rfl

theorem resolveV1_cons_ne {y x : Name} {tag : V1Tag} {s : List (Name × V1Tag)}
    (hne : x ≠ y) :
    resolveV1 ((y, tag) :: s) x = resolveV1 s x := by
  cases hw : nameEq x wildcardName with
  | true =>
      have hxw := nameEq_true_iff.mp hw
      subst hxw
      rw [resolveV1_wildcard, resolveV1_wildcard]
  | false =>
      unfold resolveV1
      have h : lookupLocal (((y, tag) :: s).map Prod.fst) x = (lookupLocal (s.map Prod.fst) x).map Fin.succ :=
        lookupLocal_cons_ne hne hw
      rw [h]
      cases lookupLocal (s.map Prod.fst) x with
      | none => rfl
      | some idx => rfl

theorem resolveV1RecIH_nil (x : Name) : resolveV1RecIH [] x = none := rfl

theorem resolveV1RecIH_wildcard (s : List (Name × V1Tag)) :
    resolveV1RecIH s wildcardName = none := by
  unfold resolveV1RecIH
  rw [lookupLocal_wildcard]

theorem resolveV1RecIH_cons_eq {y : Name} {tag : V1Tag} {s : List (Name × V1Tag)}
    (hw : nameEq y wildcardName = false) :
    resolveV1RecIH ((y, tag) :: s) y =
      match tag with
      | .recIH id => some id
      | .shared _ | .v1Only => none := by
  unfold resolveV1RecIH
  have h : lookupLocal (((y, tag) :: s).map Prod.fst) y = some ⟨0, Nat.zero_lt_succ _⟩ :=
    lookupLocal_cons_eq hw
  rw [h]; rfl

theorem resolveV1RecIH_cons_ne {y x : Name} {tag : V1Tag} {s : List (Name × V1Tag)}
    (hne : x ≠ y) :
    resolveV1RecIH ((y, tag) :: s) x = resolveV1RecIH s x := by
  cases hw : nameEq x wildcardName with
  | true =>
      have hxw := nameEq_true_iff.mp hw
      subst hxw
      rw [resolveV1RecIH_wildcard, resolveV1RecIH_wildcard]
  | false =>
      unfold resolveV1RecIH
      have h : lookupLocal (((y, tag) :: s).map Prod.fst) x = (lookupLocal (s.map Prod.fst) x).map Fin.succ :=
        lookupLocal_cons_ne hne hw
      rw [h]
      cases lookupLocal (s.map Prod.fst) x with
      | none => rfl
      | some idx => rfl

theorem resolveV2Dim_nil (i : Name) : resolveV2Dim [] i = .global i := rfl

theorem resolveV2Dim_wildcard (d2 : List (Name × Nat)) :
    resolveV2Dim d2 wildcardName = .global wildcardName := by
  unfold resolveV2Dim
  rw [lookupLocal_wildcard]

theorem resolveV2Dim_cons_eq {i : Name} {id : Nat} {d2 : List (Name × Nat)}
    (hw : nameEq i wildcardName = false) :
    resolveV2Dim ((i, id) :: d2) i = .local id := by
  unfold resolveV2Dim
  have h : lookupLocal (((i, id) :: d2).map Prod.fst) i = some ⟨0, Nat.zero_lt_succ _⟩ :=
    lookupLocal_cons_eq hw
  rw [h]; rfl

theorem resolveV2Dim_cons_ne {i j : Name} {id : Nat} {d2 : List (Name × Nat)}
    (hne : j ≠ i) :
    resolveV2Dim ((i, id) :: d2) j = resolveV2Dim d2 j := by
  cases hw : nameEq j wildcardName with
  | true =>
      have hjw := nameEq_true_iff.mp hw
      subst hjw
      rw [resolveV2Dim_wildcard, resolveV2Dim_wildcard]
  | false =>
      unfold resolveV2Dim
      have h : lookupLocal (((i, id) :: d2).map Prod.fst) j = (lookupLocal (d2.map Prod.fst) j).map Fin.succ :=
        lookupLocal_cons_ne hne hw
      rw [h]
      cases lookupLocal (d2.map Prod.fst) j with
      | none => rfl
      | some idx => rfl

theorem resolveV2Var_nil (x : Name) : resolveV2Var [] x = .target (.global x) := rfl

theorem resolveV2Var_cons_binder_eq {x : Name} {id : Nat} {t2 : List (Name × V2Slot)} :
    resolveV2Var ((x, .binder id) :: t2) x =
      if nameEq x wildcardName then .target (.global x) else .target (.local id) := by
  simp [resolveV2Var, nameEq_refl]

theorem resolveV2Var_cons_binder_ne {y x : Name} {id : Nat} {t2 : List (Name × V2Slot)}
    (hne : x ≠ y) :
    resolveV2Var ((y, .binder id) :: t2) x = resolveV2Var t2 x := by
  simp [resolveV2Var, nameEq_false_iff.mpr hne]

theorem resolveV2Var_cons_zeta_eq {x : Name} {d2 : List (Name × Nat)}
    {rec? : Option RecBindInfo} {e : V2Expr} {t2 : List (Name × V2Slot)} :
    resolveV2Var ((x, .zeta d2 rec? e) :: t2) x = .zeta d2 rec? e t2 := by
  simp [resolveV2Var, nameEq_refl]

theorem resolveV2Var_cons_zeta_ne {y x : Name} {d2 : List (Name × Nat)}
    {rec? : Option RecBindInfo} {e : V2Expr} {t2 : List (Name × V2Slot)} (hne : x ≠ y) :
    resolveV2Var ((y, .zeta d2 rec? e) :: t2) x = resolveV2Var t2 x := by
  simp [resolveV2Var, nameEq_false_iff.mpr hne]

theorem resolveV1_of_not_mem {s : List (Name × V1Tag)} {x : Name}
    (h : memName x (s.map Prod.fst) = false) :
    resolveV1 s x = some (.global x) := by
  induction s with
  | nil => exact resolveV1_nil x
  | cons p rest ih =>
      rcases p with ⟨y, tag⟩
      simp only [List.map_cons, memName_cons] at h
      cases hxy : nameEq x y with
      | true => rw [hxy] at h; cases h
      | false =>
          rw [hxy] at h
          rw [resolveV1_cons_ne (nameEq_false_iff.mp hxy)]
          exact ih h

/-! ## 2. Declarative Binding-Preservation Relation -/

mutual
  inductive MotiveBindingPreserved : Option RecBindInfo →
      List (Name × Nat) → List (Name × V1Tag) →
      List (Name × V2Slot) → List (Name × V1Tag) →
      Option (Name × V2Expr) → Name → SExpr → Prop where
    | none {rec? d2 d1 t2 t1 x C'} : MotiveBindingPreserved rec? d2 d1 t2 t1 none x C'
    | some {rec? d2 d1 t2 t1 x C C'} :
        BindingPreserved rec? d2 d1 ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) C C' →
        MotiveBindingPreserved rec? d2 d1 t2 t1 (some (x, C)) x C'

  inductive OptBindingPreserved : Option RecBindInfo →
      List (Name × Nat) → List (Name × V1Tag) →
      List (Name × V2Slot) → List (Name × V1Tag) →
      Option V2Expr → SExpr → Prop where
    | none {rec? d2 d1 t2 t1 A'} : OptBindingPreserved rec? d2 d1 t2 t1 none A'
    | some {rec? d2 d1 t2 t1 A A'} :
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        OptBindingPreserved rec? d2 d1 t2 t1 (some A) A'

  inductive ArgsBindingPreserved : Option RecBindInfo →
      List (Name × Nat) → List (Name × V1Tag) →
      List (Name × V2Slot) → List (Name × V1Tag) →
      List BinderMode → List V2Expr → List SExpr → Prop where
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

  /-- Structural binding-structure preservation between an author `V2Expr` (in scope `d2, t2`)
      and a canonical `V1` `SExpr` (in scope `d1, t1`). Every author variable, dimension,
      cofibration, zeta-`let` expansion, and recursive self-call resolves in `V1` via `lookupLocal`
      to the exact corresponding author binder or global, never captured by any `V1`-only binder. -/
  inductive BindingPreserved : Option RecBindInfo →
      List (Name × Nat) → List (Name × V1Tag) →
      List (Name × V2Slot) → List (Name × V1Tag) →
      V2Expr → SExpr → Prop where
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
    | varSame {rec? d2 d1 t2 t1 x lvls? v1Lvls tgt} :
        resolveV2Var t2 x = .target tgt →
        resolveV1 t1 x = some tgt →
        BindingPreserved rec? d2 d1 t2 t1 (.var x lvls?) (.var x v1Lvls)
    | varQual {rec? d2 d1 t2 t1 m x lvls? v1Lvls} :
        resolveV2Var t2 x = .target (.global x) →
        BindingPreserved rec? d2 d1 t2 t1 (.var x lvls?) (.qvar m x v1Lvls)
    | qvarSame {rec? d2 d1 t2 t1 m x lvls? v1Lvls} :
        BindingPreserved rec? d2 d1 t2 t1 (.qvar m x lvls?) (.qvar m x v1Lvls)
    | noImpVarSame {rec? d2 d1 t2 t1 x lvls? v1Lvls tgt} :
        resolveV2Var t2 x = .target tgt →
        resolveV1 t1 x = some tgt →
        BindingPreserved rec? d2 d1 t2 t1 (.noImpVar x lvls?) (.var x v1Lvls)
    | noImpVarQual {rec? d2 d1 t2 t1 m x lvls? v1Lvls} :
        resolveV2Var t2 x = .target (.global x) →
        BindingPreserved rec? d2 d1 t2 t1 (.noImpVar x lvls?) (.qvar m x v1Lvls)
    | noImpQVarSame {rec? d2 d1 t2 t1 m x lvls? v1Lvls} :
        BindingPreserved rec? d2 d1 t2 t1 (.noImpQVar m x lvls?) (.qvar m x v1Lvls)
    | letVarZeta {rec? d2 d1 t2 t1 x d2' rec?' e t2' v1} :
        resolveV2Var t2 x = .zeta d2' rec?' e t2' →
        BindingPreserved rec?' d2' d1 t2' t1 e v1 →
        BindingPreserved rec? d2 d1 t2 t1 (.var x none) v1
    | globalApp {rec? d2 d1 t2 t1 g lvls? v1Lvls ms v2Expr v1Expr v2Args v1Args} :
        collectV2App v2Expr = (.var g lvls?, v2Args) →
        collectSApp v1Expr = (.var g v1Lvls, v1Args) →
        resolveV2Var t2 g = .target (.global g) →
        resolveV1 t1 g = some (.global g) →
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms v2Args v1Args →
        BindingPreserved rec? d2 d1 t2 t1 v2Expr v1Expr
    | globalAppQual {rec? d2 d1 t2 t1 m g lvls? v1Lvls ms v2Expr v1Expr v2Args v1Args} :
        collectV2App v2Expr = (.var g lvls?, v2Args) →
        collectSApp v1Expr = (.qvar m g v1Lvls, v1Args) →
        resolveV2Var t2 g = .target (.global g) →
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms v2Args v1Args →
        BindingPreserved rec? d2 d1 t2 t1 v2Expr v1Expr
    | qualGlobalApp {rec? d2 d1 t2 t1 m g lvls? v1Lvls ms v2Expr v1Expr v2Args v1Args} :
        collectV2App v2Expr = (.qvar m g lvls?, v2Args) →
        collectSApp v1Expr = (.qvar m g v1Lvls, v1Args) →
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms v2Args v1Args →
        BindingPreserved rec? d2 d1 t2 t1 v2Expr v1Expr
    /-- A method (ADR-19 rule 3): the author's unqualified `f` resolves to no local binder, and
        the `V1` head is a qualified projection, which no binder captures. -/
    | methodApp {rec? d2 d1 t2 t1 f lvls? m p v1Lvls ms v2Expr v1Expr v2Args v1Args} :
        collectV2App v2Expr = (.var f lvls?, v2Args) →
        collectSApp v1Expr = (.qvar m p v1Lvls, v1Args) →
        resolveV2Var t2 f = .target (.global f) →
        ArgsBindingPreserved rec? d2 d1 t2 t1 ms v2Args v1Args →
        BindingPreserved rec? d2 d1 t2 t1 v2Expr v1Expr
    | app {rec? d2 d1 t2 t1 f u f' u'} :
        BindingPreserved rec? d2 d1 t2 t1 f f' →
        BindingPreserved rec? d2 d1 t2 t1 u u' →
        BindingPreserved rec? d2 d1 t2 t1 (.app f u) (.app f' u')
    | recSelfCall {rb d2 d1 t2 t1 v2Expr v2Args lvls?} :
        resolveV2Var t2 rb.selfFn = .target (.global rb.selfFn) →
        resolveV1RecIH t1 rb.ihVar = some rb.ihId →
        ((collectV2App v2Expr = (.var rb.selfFn lvls?, v2Args) ∧
            RecArgsAligned rb t2 rb.expParams v2Args) ∨
         (collectV2App v2Expr = (.noImpVar rb.selfFn lvls?, v2Args) ∧
            RecArgsAligned rb t2 rb.allParams v2Args)) →
        BindingPreserved (some rb) d2 d1 t2 t1 v2Expr (.var rb.ihVar [])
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
    -- One-sided `V1` binders: the body is checked under `(x, .v1Only) :: t1` / `(i, .v1Only) :: d1`
    | arrow {rec? d2 d1 t2 t1 A B x A' B'} :
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 ((x, .v1Only) :: t1) B B' →
        BindingPreserved rec? d2 d1 t2 t1 (.arrow A B) (.pi x A' B')
    | arrowCode {rec? d2 d1 t2 t1 A B x a b} :
        BindingPreserved rec? d2 d1 t2 t1 A a →
        BindingPreserved rec? d2 d1 t2 ((x, .v1Only) :: t1) B b →
        BindingPreserved rec? d2 d1 t2 t1 (.arrow A B) (.cPi x a b)
    | prod {rec? d2 d1 t2 t1 A B x A' B'} :
        BindingPreserved rec? d2 d1 t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 ((x, .v1Only) :: t1) B B' →
        BindingPreserved rec? d2 d1 t2 t1 (.prod A B) (.sigma x A' B')
    | prodCode {rec? d2 d1 t2 t1 A B x a b} :
        BindingPreserved rec? d2 d1 t2 t1 A a →
        BindingPreserved rec? d2 d1 t2 ((x, .v1Only) :: t1) B b →
        BindingPreserved rec? d2 d1 t2 t1 (.prod A B) (.cSigma x a b)
    | path {rec? d2 d1 t2 t1 i A a0 a1 A' a0' a1'} :
        BindingPreserved rec? d2 ((i, .v1Only) :: d1) t2 t1 A A' →
        BindingPreserved rec? d2 d1 t2 t1 a0 a0' →
        BindingPreserved rec? d2 d1 t2 t1 a1 a1' →
        BindingPreserved rec? d2 d1 t2 t1 (.path A a0 a1) (.pathP i A' a0' a1')
    | pathCode {rec? d2 d1 t2 t1 i A a0 a1 a a0' a1'} :
        BindingPreserved rec? d2 ((i, .v1Only) :: d1) t2 t1 A a →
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
        BindingPreserved rec? d2 d1 t2 ((x', .v1Only) :: t1) body body' →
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
          ((r, .v1Only) :: (k, .shared t2.length) :: t1) s s' →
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
          ((r, .v1Only) :: (t, .shared (t2.length + 1)) :: (h, .shared t2.length) :: t1) c c' →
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
    List (Name × V2Slot) → List (Name × V1Tag) → List V2Param → V2Expr → SExpr → Prop where
  | nil {t2 t1 retTy v1Ty} :
      BindingPreserved none [] [] t2 t1 retTy v1Ty →
      ParamsTyBindingPreserved t2 t1 [] retTy v1Ty
  | cons {t2 t1 p ps retTy A' B'} :
      BindingPreserved none [] [] t2 t1 p.ty A' →
      ParamsTyBindingPreserved ((p.name, .binder t2.length) :: t2) ((p.name, .shared t2.length) :: t1) ps retTy B' →
      ParamsTyBindingPreserved t2 t1 (p :: ps) retTy (.pi p.name A' B')

/-- The author's scope inside a branch of a root-level structurally recursive `match` on
    `scrutName` (issue #38). There the author's `scrutName` denotes the current call's argument,
    which is the branch's constructor form `rhs` (`zero`/`succ k`, `nil`/`cons h t`), so it is a
    zeta-`let` of `rhs`; when a pattern binder in `pats` reuses the name it refers to that binder
    and nothing is added. Mirrors `ValCtx.bindScrut`. -/
def scrutSlot (scrutName : Name) (pats : List Name) (rhs : V2Expr) (t2 : List (Name × V2Slot)) :
    List (Name × V2Slot) :=
  if pats.any (nameEq · scrutName) then t2 else (scrutName, .zeta [] none rhs) :: t2

/-- Binding preservation for trailing parameters generalized as `Pi` binders inside an
    explicit motive (`D15`, issue #5). -/
inductive SuffixPiBindingPreserved :
    List (Name × V2Slot) → List (Name × V1Tag) → List V2Param → V2Expr → SExpr → Prop where
  | nil {t2 t1 body v1Body} :
      BindingPreserved none [] [] t2 t1 body v1Body →
      SuffixPiBindingPreserved t2 t1 [] body v1Body
  | cons {t2 t1 p ps body A' body'} :
      SuffixPiBindingPreserved ((p.name, .binder t2.length) :: t2) ((p.name, .shared t2.length) :: t1) ps body body' →
      SuffixPiBindingPreserved t2 t1 (p :: ps) body (.pi p.name A' body')

/-- Binding preservation for a generalized motive (`D15`, issue #5). -/
inductive SuffixMotiveBindingPreserved :
    List (Name × V2Slot) → List (Name × V1Tag) → List V2Param → Option (Name × V2Expr) → Name → SExpr → Prop where
  | none {t2 t1 ps x C'} : SuffixMotiveBindingPreserved t2 t1 ps none x C'
  | some {t2 t1 ps x C C'} :
      memName x (ps.map (·.name)) = false →
      SuffixPiBindingPreserved ((x, .binder t2.length) :: t2) ((x, .shared t2.length) :: t1) ps C C' →
      SuffixMotiveBindingPreserved t2 t1 ps (some (x, C)) x C'

/-- Binding preservation for trailing parameters generalized as branch lambdas inside `natRec`/`listRec`
    (`D15`, issue #5). -/
inductive SuffixLamBindingPreserved (rec? : Option RecBindInfo) :
    List (Name × V2Slot) → List (Name × V1Tag) → List V2Param → V2Expr → SExpr → Prop where
  | nil {t2 t1 body v1Body} :
      BindingPreserved rec? [] [] t2 t1 body v1Body →
      SuffixLamBindingPreserved rec? t2 t1 [] body v1Body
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
    denotes the branch's constructor form (`scrutSlot`): every occurrence must resolve in `V1` to
    `zero`/`succ k` (`nil`/`cons h t`) over the branch's own pattern binders, which are distinct
    names and not `_` whenever the step branch uses the scrutinee (`scrutBindersOk`). -/
inductive ParamsBodyBindingPreserved (selfFn : Name) (expParams allParams : List Name) :
    List V2Expr → List (Name × Nat) → List (Name × V2Slot) → List (Name × V1Tag) →
    List V2Param → V2Expr → SExpr → Prop where
  | nil {outerRhs paramIds t2 t1 body v1Body} :
      BindingPreserved none [] [] t2 t1 body v1Body →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 [] body v1Body
  | nilElWrap {outerRhs paramIds t2 t1 ps body v1Body} :
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body v1Body →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body (.el v1Body)
  | nilLiftWrap {outerRhs paramIds t2 t1 ps body v1Body} :
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body v1Body →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body (.lift v1Body)
  | nilAnnWrap {outerRhs paramIds t2 t1 ps body v1Body A} :
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body v1Body →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body (.ann v1Body A)
  | nilLetZeta {outerRhs paramIds t2 t1 x ty? eVal body v1Body} :
      nameEq x selfFn = false →
      memName x allParams = false →
      v2VarFree x body = true →
      ParamsBodyBindingPreserved selfFn expParams allParams
        (letRhsExpr ty? eVal :: outerRhs)
        paramIds
        ((x, .zeta [] none (letRhsExpr ty? eVal)) :: t2)
        t1 [] body v1Body →
      ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 []
        (.letIn x ty? eVal body) v1Body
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
      v2MotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [k] s = true →
      outerRhs.all (fun e => !v2VarFree scrutName e) = true →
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
      v2MotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [h, t] c = true →
      outerRhs.all (fun e => !v2VarFree scrutName e) = true →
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
      v2MotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [k] s = true →
      outerRhs.all (fun e => !v2VarFree scrutName e) = true →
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
      v2MotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [h, t] c = true →
      outerRhs.all (fun e => !v2VarFree scrutName e) = true →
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
def V2DeclBindingPreserved (d2 : V2Decl) (d1 : SDecl) : Prop :=
  let expParams := (d2.params.filter fun p => p.mode == .explicit).map (·.name)
  let allParams := d2.params.map (·.name)
  ParamsTyBindingPreserved [] [] d2.params d2.retTy d1.ty ∧
  match d2.kind with
  | .defDecl =>
      ∃ b2 b1, d2.body = some b2 ∧ d1.body = some b1 ∧
        ParamsBodyBindingPreserved d2.name expParams allParams [] [] [] [] d2.params b2 b1
  | _ => True

inductive V2DeclsBindingPreserved : List V2Decl → List SDecl → Prop where
  | nil : V2DeclsBindingPreserved [] []
  | cons {d2 d1 ds2 ds1} :
      V2DeclBindingPreserved d2 d1 →
      V2DeclsBindingPreserved ds2 ds1 →
      V2DeclsBindingPreserved (d2 :: ds2) (d1 :: ds1)

def V2ModBindingPreserved (m2 : V2Module) (m1 : SModule) : Prop :=
  V2DeclsBindingPreserved m2.decls m1.decls

inductive V2ModsBindingPreserved : List V2Module → List SModule → Prop where
  | nil : V2ModsBindingPreserved [] []
  | cons {m2 m1 ms2 ms1} :
      V2ModBindingPreserved m2 m1 →
      V2ModsBindingPreserved ms2 ms1 →
      V2ModsBindingPreserved (m2 :: ms2) (m1 :: ms1)


end Feijoa.Frontend.V2
