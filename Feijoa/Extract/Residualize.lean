import Feijoa.Extract.CoreIR
import Feijoa.Extract.Reduce
import Feijoa.Rules.Inversion

/-!
# Stage 1 Static Residualization, Proof Erasure & `extract_sound` (`Feijoa.Extract.Residualize`)

Implements certified lowering from checked Fragment `F1`–`F3` core signatures
(`Feijoa.Syntax.Sig` with `Feijoa.Rules.SigWf`) to typed `CoreIR` (`Feijoa.Extract.CoreIR`),
strictly within `[propext, Quot.sound]`:

1. **Type normalization & erasure (`extNormTy`, `eraseTyOpt`, `eraseCoreTy`):**
   Decodes Tarski `El`/codes and static `Glue` heads, erases computationally irrelevant
   `PathP` proofs (`none`), stripping proof components from dependent pairs
   (`Sigma (s : Nat) * PathP ... ↦ Nat`) and proof arguments (`Pi (_ : PathP ...) -> B ↦ B`),
   invariant under `dsubst`, `tsubst`, and `TyEq`.
2. **Admissibility & dependency chains (`ExtractErr`):**
   Rejects any computationally reachable `axiomDecl` or `opaqueDecl` with the exact
   call chain `[entry, ..., offending]`, rejects non-`DataTy` export boundaries, and
   rejects live unreduced cubical operations (`liveCubicalOp`).
3. **Computational weak-head & big-step evaluation (`CStep`, `CSteps`, `BigEval`):**
   Strictly `defDecl`-only reduction (including `F3` static `Glue`/`ua`/`El` reduction
   and `--lift-bool` universe-path scrutinee steps) preserving both `HasType` and `TmEq`.
4. **Logical relation (`ExtRel`) & verified lowerer (`lowerTm`, `extractToIRWith`, `extractToIR`):**
   Proves `extractToIR_sound_erased` / `extractToIRWith_sound_erased` and
   `extract_sound` / `extractWith_sound` universally quantified over all post-compilation inputs.
-/

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Structured Extraction Errors & Type Erasure -/

/-- Structured extraction failure reasons (zero `String` in verified core). -/
inductive ExtractErr where
  | unknownEntry (c : DeclId)
  | dependsOnAxiom (chain : List DeclId) (offending : DeclId)
  | dependsOnOpaque (chain : List DeclId) (offending : DeclId)
  | liveCubicalOp (chain : List DeclId)
  | unsupportedEmptyType
  | erasedExportType
  | nonDataExportType
  | fuelExhausted (chain : List DeclId)
  | cannotInfer
  | expectedPi
  | expectedSigma
  | expectedSum
  | expectedList
  | irTypeMismatch
  deriving DecidableEq, Repr

/-- Erasure shape indexing the extraction logical relation `ExtRelSh`.
    Each constructor determines an exact `Option IRTy` (`sh.toIR`) and is invariant
    under arbitrary `F3` type conversions (`TyEq`) without relying on syntactic head
    preservation (`sameTyHead`) or type-measure invariance (`tyMeasure`). -/
inductive EShape where
  | erased
  | unit
  | bool
  | nat
  | sum (s1 s2 : EShape)
  | list (s : EShape)
  | sigL (s1 : EShape)
  | sigR (s2 : EShape)
  | sigB (s1 s2 : EShape)
  | piDrop (s2 : EShape)
  | piKeep (s1 s2 : EShape)
  deriving DecidableEq, Repr

/-- Erase an `EShape` to its optional `CoreIR` target type. -/
def EShape.toIR : EShape → Option IRTy
  | .erased => none
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .sum s1 s2 => some (.sum (s1.toIR.getD .unit) (s2.toIR.getD .unit))
  | .list s => some (.list (s.toIR.getD .unit))
  | .sigL s1 => s1.toIR
  | .sigR s2 => s2.toIR
  | .sigB s1 s2 =>
      match s1.toIR, s2.toIR with
      | some T1, some T2 => some (.pair T1 T2)
      | _, _ => none
  | .piDrop s2 => s2.toIR
  | .piKeep s1 s2 =>
      match s1.toIR, s2.toIR with
      | some T1, some T2 => some (.arr T1 T2)
      | _, _ => none

/-- True if `s` contains any erased component (used to detect erased proof obligations
    inside contravariant/input domains). -/
def EShape.hasErased : EShape → Bool
  | .erased | .sigL _ | .sigR _ | .piDrop _ => true
  | .unit | .bool | .nat => false
  | .sum s1 s2 | .sigB s1 s2 | .piKeep s1 s2 => s1.hasErased || s2.hasErased
  | .list s => s.hasErased

/-- True if evaluating a value of erasure shape `s` requires the caller to supply any
    erased proof witness (either as an erased `Pi` argument `.piDrop` anywhere in
    positive position, or as an erased component inside a `Pi` domain).
    Erased proof fields in positive (`Sigma`/`Sum`/`List`) return positions are
    guaranteed postconditions rather than caller preconditions. -/
def EShape.hasErasedInput : EShape → Bool
  | .piDrop _ => true
  | .piKeep s1 s2 => s1.hasErased || s2.hasErasedInput
  | .sigL s1 => s1.hasErasedInput
  | .sigR s2 => s2.hasErasedInput
  | .sigB s1 s2 => s1.hasErasedInput || s2.hasErasedInput
  | .sum s1 s2 => s1.hasErasedInput || s2.hasErasedInput
  | .list s => s.hasErasedInput
  | .erased | .unit | .bool | .nat => false

/-- Syntactic erasure shape of a core type (`erased` on `Empty`, `PathP`, and `F3` type heads). -/
def eraseShape {d n : Nat} : Ty d n → EShape
  | .empty | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ => .erased
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .sum A B => .sum (eraseShape A) (eraseShape B)
  | .list A => .list (eraseShape A)
  | .sigma A B =>
      let s1 := eraseShape A
      let s2 := eraseShape B
      if s1 = .erased then (if s2 = .erased then .erased else .sigR s2)
      else (if s2 = .erased then .sigL s1 else .sigB s1 s2)
  | .pi A B =>
      let s1 := eraseShape A
      let s2 := eraseShape B
      if s2 = .erased then .erased
      else if s1 = .erased then .piDrop s2
      else .piKeep s1 s2

theorem eraseShape_toIR_none {d n : Nat} :
    ∀ (A : Ty d n), (eraseShape A).toIR = none ↔ eraseShape A = .erased
  | .empty | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .unit | .bool | .nat | .sum _ _ | .list _ =>
      ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | .sigma A B => by
      have ihA := eraseShape_toIR_none A
      have ihB := eraseShape_toIR_none B
      dsimp only [eraseShape]
      by_cases h1 : eraseShape A = .erased
      · by_cases h2 : eraseShape B = .erased
        · simp [h1, h2, EShape.toIR]
        · simp only [h1, h2, ↓reduceIte, EShape.toIR]
          exact ⟨fun h => False.elim (h2 (ihB.mp h)), fun h => by cases h⟩
      · by_cases h2 : eraseShape B = .erased
        · simp only [h1, h2, ↓reduceIte, EShape.toIR]
          exact ⟨fun h => False.elim (h1 (ihA.mp h)), fun h => by cases h⟩
        · simp only [h1, h2, ↓reduceIte, EShape.toIR]
          cases h1ir : (eraseShape A).toIR with
          | none => exact False.elim (h1 (ihA.mp h1ir))
          | some T1 =>
              cases h2ir : (eraseShape B).toIR with
              | none => exact False.elim (h2 (ihB.mp h2ir))
              | some T2 => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | .pi A B => by
      have ihA := eraseShape_toIR_none A
      have ihB := eraseShape_toIR_none B
      dsimp only [eraseShape]
      by_cases h2 : eraseShape B = .erased
      · simp [h2, EShape.toIR]
      · by_cases h1 : eraseShape A = .erased
        · simp only [h1, h2, ↓reduceIte, EShape.toIR]
          exact ⟨fun h => False.elim (h2 (ihB.mp h)), fun h => by cases h⟩
        · simp only [h1, h2, ↓reduceIte, EShape.toIR]
          cases h1ir : (eraseShape A).toIR with
          | none => exact False.elim (h1 (ihA.mp h1ir))
          | some T1 =>
              cases h2ir : (eraseShape B).toIR with
              | none => exact False.elim (h2 (ihB.mp h2ir))
              | some T2 => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- Total type-erasure skeleton: `none` denotes a computationally irrelevant proof type
    (`PathP`, `Sigma` of two irrelevant types, `Pi` returning irrelevant); `some T`
    denotes computational `CoreIR` type `T`. -/
def eraseTyOpt {d n : Nat} (A : Ty d n) : Option IRTy :=
  (eraseShape A).toIR

private theorem eraseShape_eq_erased_of_toIR_none {d n : Nat} {A : Ty d n}
    (h : eraseTyOpt A = none) : eraseShape A = .erased :=
  (eraseShape_toIR_none A).mp h

private theorem eraseShape_ne_erased_of_toIR_some {d n : Nat} {A : Ty d n} {T : IRTy}
    (h : eraseTyOpt A = some T) : eraseShape A ≠ .erased := by
  intro heq; have h' := (eraseShape_toIR_none A).mpr heq; rw [eraseTyOpt] at h; rw [h'] at h; cases h

private theorem eraseShape_sigma_nn {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)}
    (hA : eraseTyOpt A = none) (hB : eraseTyOpt B = none) :
    eraseShape (.sigma A B) = .erased := by
  simp [eraseShape, eraseShape_eq_erased_of_toIR_none hA, eraseShape_eq_erased_of_toIR_none hB]

private theorem eraseShape_sigma_sn {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T1 : IRTy}
    (hA : eraseTyOpt A = some T1) (hB : eraseTyOpt B = none) :
    eraseShape (.sigma A B) = .sigL (eraseShape A) := by
  simp [eraseShape, eraseShape_ne_erased_of_toIR_some hA, eraseShape_eq_erased_of_toIR_none hB]

private theorem eraseShape_sigma_ns {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T2 : IRTy}
    (hA : eraseTyOpt A = none) (hB : eraseTyOpt B = some T2) :
    eraseShape (.sigma A B) = .sigR (eraseShape B) := by
  simp [eraseShape, eraseShape_eq_erased_of_toIR_none hA, eraseShape_ne_erased_of_toIR_some hB]

private theorem eraseShape_sigma_ss {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T1 T2 : IRTy}
    (hA : eraseTyOpt A = some T1) (hB : eraseTyOpt B = some T2) :
    eraseShape (.sigma A B) = .sigB (eraseShape A) (eraseShape B) := by
  simp [eraseShape, eraseShape_ne_erased_of_toIR_some hA, eraseShape_ne_erased_of_toIR_some hB]

private theorem eraseShape_pi_n {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)}
    (hB : eraseTyOpt B = none) :
    eraseShape (.pi A B) = .erased := by
  simp [eraseShape, eraseShape_eq_erased_of_toIR_none hB]

private theorem eraseShape_pi_ns {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T2 : IRTy}
    (hA : eraseTyOpt A = none) (hB : eraseTyOpt B = some T2) :
    eraseShape (.pi A B) = .piDrop (eraseShape B) := by
  simp [eraseShape, eraseShape_eq_erased_of_toIR_none hA, eraseShape_ne_erased_of_toIR_some hB]

private theorem eraseShape_pi_ss {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T1 T2 : IRTy}
    (hA : eraseTyOpt A = some T1) (hB : eraseTyOpt B = some T2) :
    eraseShape (.pi A B) = .piKeep (eraseShape A) (eraseShape B) := by
  simp [eraseShape, eraseShape_ne_erased_of_toIR_some hA, eraseShape_ne_erased_of_toIR_some hB]

/-- Check whether `Ty.empty` occurs anywhere outside erased `PathP` subterms. -/
def hasEmpty {d n : Nat} : Ty d n → Bool
  | .empty => true
  | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ => false
  | .sum A B | .sigma A B | .pi A B => hasEmpty A || hasEmpty B
  | .list A => hasEmpty A

/-- Checked erasure shape rejecting `.empty` and unreduced `F3` type heads outside erased `PathP`. -/
def eraseCoreShape {d n : Nat} (A : Ty d n) : Except ExtractErr EShape :=
  if hasEmpty A then .error .unsupportedEmptyType
  else if !A.isF2Skeleton then .error (.liveCubicalOp [])
  else .ok (eraseShape A)

/-- Checked type erasure rejecting `.empty` and unreduced `F3` type heads outside erased `PathP`. -/
def eraseCoreTy {d n : Nat} (A : Ty d n) : Except ExtractErr (Option IRTy) := do
  let sh ← eraseCoreShape A
  .ok sh.toIR

theorem isF2Skeleton_dsubst {k d n : Nat} (σ : DSub k d) :
    ∀ (A : Ty d n), (A.dsubst σ).isF2Skeleton = A.isF2Skeleton
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ => rfl
  | .sum A B | .pi A B | .sigma A B => by
      simp [Ty.dsubst, Ty.isF2Skeleton, isF2Skeleton_dsubst σ A, isF2Skeleton_dsubst σ B]
  | .list A => by
      simp [Ty.dsubst, Ty.isF2Skeleton, isF2Skeleton_dsubst σ A]

theorem isF2Skeleton_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (A : Ty d n), (A.tsubst γ).isF2Skeleton = A.isF2Skeleton
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ => rfl
  | .sum A B => by simp [Ty.tsubst, Ty.isF2Skeleton, isF2Skeleton_tsubst γ A, isF2Skeleton_tsubst γ B]
  | .pi A B | .sigma A B => by
      simp [Ty.tsubst, Ty.isF2Skeleton, isF2Skeleton_tsubst γ A, isF2Skeleton_tsubst (TSub.lift γ) B]
  | .list A => by
      simp [Ty.tsubst, Ty.isF2Skeleton, isF2Skeleton_tsubst γ A]

theorem eraseShape_dsubst {k d n : Nat} (σ : DSub k d) :
    ∀ (A : Ty d n), eraseShape (A.dsubst σ) = eraseShape A
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ => rfl
  | .sum A B | .sigma A B | .pi A B => by
      simp [Ty.dsubst, eraseShape, eraseShape_dsubst σ A, eraseShape_dsubst σ B]
  | .list A => by
      simp [Ty.dsubst, eraseShape, eraseShape_dsubst σ A]

theorem eraseShape_tren {d m n : Nat} (ρ : TRen m n) :
    ∀ (A : Ty d n), eraseShape (A.tren ρ) = eraseShape A
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ => rfl
  | .sum A B => by simp [Ty.tren, eraseShape, eraseShape_tren ρ A, eraseShape_tren ρ B]
  | .sigma A B | .pi A B => by
      simp [Ty.tren, eraseShape, eraseShape_tren ρ A, eraseShape_tren (TRen.lift ρ) B]
  | .list A => by
      simp [Ty.tren, eraseShape, eraseShape_tren ρ A]

theorem eraseShape_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (A : Ty d n), eraseShape (A.tsubst γ) = eraseShape A
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ => rfl
  | .sum A B => by simp [Ty.tsubst, eraseShape, eraseShape_tsubst γ A, eraseShape_tsubst γ B]
  | .sigma A B | .pi A B => by
      simp [Ty.tsubst, eraseShape, eraseShape_tsubst γ A, eraseShape_tsubst (TSub.lift γ) B]
  | .list A => by
      simp [Ty.tsubst, eraseShape, eraseShape_tsubst γ A]

theorem eraseShape_tshift {d n : Nat} (A : Ty d n) : eraseShape A.tshift = eraseShape A :=
  eraseShape_tren TRen.shift A

theorem eraseShape_tsubst1 {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) :
    eraseShape (A.tsubst1 u) = eraseShape A :=
  eraseShape_tsubst (TSub.single u) A

theorem eraseShape_closedShift {d n : Nat} (A : Ty 0 0) :
    eraseShape (A.closedShift (d := d) (n := n)) = eraseShape A := by
  unfold Ty.closedShift
  rw [eraseShape_tren, eraseShape_dsubst]

theorem eraseTyOpt_dsubst {k d n : Nat} (σ : DSub k d) (A : Ty d n) :
    eraseTyOpt (A.dsubst σ) = eraseTyOpt A := by
  simp only [eraseTyOpt, eraseShape_dsubst]

theorem eraseTyOpt_tren {d m n : Nat} (ρ : TRen m n) (A : Ty d n) :
    eraseTyOpt (A.tren ρ) = eraseTyOpt A := by
  simp only [eraseTyOpt, eraseShape_tren]

theorem eraseTyOpt_tsubst {d m n : Nat} (γ : TSub d m n) (A : Ty d n) :
    eraseTyOpt (A.tsubst γ) = eraseTyOpt A := by
  simp only [eraseTyOpt, eraseShape_tsubst]

theorem eraseTyOpt_tshift {d n : Nat} (A : Ty d n) : eraseTyOpt A.tshift = eraseTyOpt A :=
  eraseTyOpt_tren TRen.shift A

theorem eraseTyOpt_tsubst1 {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) :
    eraseTyOpt (A.tsubst1 u) = eraseTyOpt A :=
  eraseTyOpt_tsubst (TSub.single u) A

theorem eraseTyOpt_closedShift {d n : Nat} (A : Ty 0 0) :
    eraseTyOpt (A.closedShift (d := d) (n := n)) = eraseTyOpt A := by
  simp only [eraseTyOpt, eraseShape_closedShift]

/-- Canonical `EShape` of a first-order observable `DataTy`. -/
def DataTy.toEShape : DataTy → EShape
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .sigB A.toEShape B.toEShape
  | .sum A B => .sum A.toEShape B.toEShape
  | .list A => .list A.toEShape

theorem DataTy.toEShape_ne_erased : ∀ (D : DataTy), D.toEShape ≠ .erased
  | .unit | .bool | .nat | .pair _ _ | .sum _ _ | .list _ => fun h => by cases h

theorem DataTy.toEShape_toIR : ∀ (D : DataTy), D.toEShape.toIR = some D.toIR
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [DataTy.toEShape, EShape.toIR, DataTy.toIR, A.toEShape_toIR, B.toEShape_toIR]
  | .sum A B => by simp [DataTy.toEShape, EShape.toIR, DataTy.toIR, A.toEShape_toIR, B.toEShape_toIR]
  | .list A => by simp [DataTy.toEShape, EShape.toIR, DataTy.toIR, A.toEShape_toIR]

theorem eraseShape_dataTy {d n : Nat} :
    ∀ (D : DataTy), eraseShape (D.toTy (d := d) (n := n)) = D.toEShape
  | .unit | .bool | .nat => rfl
  | .pair A B => by
      simp [DataTy.toTy, DataTy.toEShape, eraseShape, eraseShape_dataTy A, eraseShape_dataTy B,
        A.toEShape_ne_erased, B.toEShape_ne_erased]
  | .sum A B => by
      simp [DataTy.toTy, DataTy.toEShape, eraseShape, eraseShape_dataTy A, eraseShape_dataTy B]
  | .list A => by
      simp [DataTy.toTy, DataTy.toEShape, eraseShape, eraseShape_dataTy A]

theorem eraseTyOpt_dataTy {d n : Nat} (D : DataTy) :
    eraseTyOpt (D.toTy (d := d) (n := n)) = some D.toIR := by
  simp only [eraseTyOpt, eraseShape_dataTy, DataTy.toEShape_toIR]

theorem hasEmpty_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (A : Ty d n), hasEmpty (A.tsubst γ) = hasEmpty A
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ => rfl
  | .sum A B => by
      simp [Ty.tsubst, hasEmpty, hasEmpty_tsubst γ A, hasEmpty_tsubst γ B]
  | .pi A B | .sigma A B => by
      simp [Ty.tsubst, hasEmpty, hasEmpty_tsubst γ A, hasEmpty_tsubst (TSub.lift γ) B]
  | .list A => by
      simp [Ty.tsubst, hasEmpty, hasEmpty_tsubst γ A]

theorem eraseCoreShape_ok_eq {d n : Nat} {A : Ty d n} {sh : EShape}
    (h : eraseCoreShape A = .ok sh) : sh = eraseShape A ∧ A.isF2Skeleton = true := by
  unfold eraseCoreShape at h
  cases he : hasEmpty A with
  | true => rw [he] at h; simp at h
  | false =>
      rw [he] at h
      cases hf : A.isF2Skeleton with
      | false => rw [hf] at h; simp at h
      | true => rw [hf] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Except.ok.injEq] at h; exact ⟨h.symm, rfl⟩

theorem eraseCoreShape_ok_noEmpty {d n : Nat} {A : Ty d n} {sh : EShape}
    (h : eraseCoreShape A = .ok sh) : hasEmpty A = false := by
  unfold eraseCoreShape at h
  cases he : hasEmpty A with
  | true => rw [he] at h; simp at h
  | false => rfl

theorem eraseCoreTy_ok_eq {d n : Nat} {A : Ty d n} {e : Option IRTy}
    (h : eraseCoreTy A = .ok e) : e = eraseTyOpt A := by
  unfold eraseCoreTy at h
  cases hsh : eraseCoreShape A with
  | error _ => rw [hsh] at h; cases h
  | ok sh =>
      rw [hsh] at h
      simp only [bind, Except.bind, Except.ok.injEq] at h
      rw [← h, (eraseCoreShape_ok_eq hsh).1]; rfl

theorem eraseCoreTy_ok_f2 {d n : Nat} {A : Ty d n} {e : Option IRTy}
    (h : eraseCoreTy A = .ok e) : A.isF2Skeleton = true := by
  unfold eraseCoreTy at h
  cases hsh : eraseCoreShape A with
  | error _ => rw [hsh] at h; cases h
  | ok sh => exact (eraseCoreShape_ok_eq hsh).2

private theorem except_ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## 2. Optional `CoreIR` Denotation & Erased Context (`ECtx`) -/

/-- Runtime denotation of an optionally erased `IRTy` (`Unit` when erased). -/
@[reducible] def OptDenote : Option IRTy → Type
  | none => Unit
  | some T => T.denote

/-- Optionally erased `CoreIR` expression in context `irΓ`. -/
inductive OptIRExpr (irΓ : List IRTy) : Option IRTy → Type where
  | erased : OptIRExpr irΓ none
  | kept {T : IRTy} (e : IRExpr irΓ T) : OptIRExpr irΓ (some T)
  deriving DecidableEq, Repr

def OptIRExpr.eval {irΓ : List IRTy} : ∀ {e : Option IRTy}, OptIRExpr irΓ e → EnvIR irΓ → OptDenote e
  | none, .erased, _ => ()
  | some _, .kept expr, ρ => expr.eval ρ

def OptIRExpr.weakenClosed {irΓ : List IRTy} : ∀ {e : Option IRTy}, OptIRExpr [] e → OptIRExpr irΓ e
  | none, .erased => .erased
  | some _, .kept expr => .kept expr.weakenClosed

theorem OptIRExpr.eval_weakenClosed {irΓ : List IRTy} :
    ∀ {e : Option IRTy} (o : OptIRExpr [] e) (ρ : EnvIR irΓ),
      (o.weakenClosed (irΓ := irΓ)).eval ρ = o.eval ()
  | none, .erased, _ => rfl
  | some _, .kept expr, ρ => expr.eval_weakenClosed ρ

/-- Mapping from a core local context `Γ : Ctx 0 n` to a proof-erased `CoreIR` context `irΓ`. -/
inductive ECtx : (n : Nat) → Ctx 0 n → List IRTy → Type where
  | nil : ECtx 0 .nil []
  | keep {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {A : Ty 0 n} {T : IRTy} :
      eraseTyOpt A = some T →
      ECtx n Γ irΓ →
      ECtx (n + 1) (.snoc Γ A) (T :: irΓ)
  | drop {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {A : Ty 0 n} :
      eraseTyOpt A = none →
      ECtx n Γ irΓ →
      ECtx (n + 1) (.snoc Γ A) irΓ

/-- Result of looking up a core de Bruijn variable `x : Fin n` in `ECtx`. -/
inductive ELookup (A : Ty 0 n) (irΓ : List IRTy) where
  | erased (h : eraseTyOpt A = none)
  | kept (T : IRTy) (h : eraseTyOpt A = some T) (m : IRMem irΓ T)

def ECtx.lookup : ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy},
    ECtx n Γ irΓ → (x : Fin n) → ELookup (Γ.lookup x) irΓ
  | _ + 1, .snoc _ A, _, .keep hA _, ⟨0, _⟩ =>
      .kept _ (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact hA) .here
  | _ + 1, .snoc _ A, _, .drop hA _, ⟨0, _⟩ =>
      .erased (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact hA)
  | _ + 1, .snoc _ _, _, .keep _ ec', ⟨k + 1, hk⟩ =>
      match ec'.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with
      | .erased h => .erased (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact h)
      | .kept T h m => .kept T (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact h) (.there m)
  | _ + 1, .snoc _ _, _, .drop _ ec', ⟨k + 1, hk⟩ =>
      match ec'.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with
      | .erased h => .erased (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact h)
      | .kept T h m => .kept T (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact h) m

/-! ## 3. Computational `defDecl`-Only Reduction (`CStep`, `CSteps`, `BigEval`) -/

/-- One-step computational weak-head reduction (unfolds ONLY transparent `defDecl`;
    never unfolds `opaqueDecl` or `axiomDecl`). -/
inductive CStep (S : Sig) : Tm 0 0 → Tm 0 0 → Prop where
  | const_def {c : DeclId} {ls : List Lvl} {A : Ty 0 0} {body : Tm 0 0} {u : Nat} :
      S.lookup c = some ⟨A, .defDecl body, u⟩ → ls.length = u →
      CStep S (.const c ls) (body.lsubst ls)
  | ann_beta {t : Tm 0 0} {A : Ty 0 0} :
      CStep S (.ann t A) t
  | boolRec_step {C : Ty 0 1} {t t' u0 u1 : Tm 0 0} :
      CStep S t t' → CStep S (.boolRec C t u0 u1) (.boolRec C t' u0 u1)
  | boolRec_true {C : Ty 0 1} {u0 u1 : Tm 0 0} :
      CStep S (.boolRec C .true u0 u1) u0
  | boolRec_false {C : Ty 0 1} {u0 u1 : Tm 0 0} :
      CStep S (.boolRec C .false u0 u1) u1
  | natRec_step {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} {t t' : Tm 0 0} :
      CStep S t t' → CStep S (.natRec C z s t) (.natRec C z s t')
  | natRec_zero {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} :
      CStep S (.natRec C z s .zero) z
  | natRec_succ {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} {t : Tm 0 0} :
      CStep S (.natRec C z s (.succ t)) (s.tsubst2 t (.natRec C z s t))
  | sumRec_step {C : Ty 0 1} {u v : Tm 0 1} {t t' : Tm 0 0} :
      CStep S t t' → CStep S (.sumRec C u v t) (.sumRec C u v t')
  | sumRec_inl {C : Ty 0 1} {u v : Tm 0 1} {a : Tm 0 0} :
      CStep S (.sumRec C u v (.inl a)) (u.tsubst1 a)
  | sumRec_inr {C : Ty 0 1} {u v : Tm 0 1} {b : Tm 0 0} :
      CStep S (.sumRec C u v (.inr b)) (v.tsubst1 b)
  | listRec_step {C : Ty 0 1} {z : Tm 0 0} {c : Tm 0 3} {xs xs' : Tm 0 0} :
      CStep S xs xs' → CStep S (.listRec C z c xs) (.listRec C z c xs')
  | listRec_nil {C : Ty 0 1} {z : Tm 0 0} {c : Tm 0 3} :
      CStep S (.listRec C z c .nil) z
  | listRec_cons {C : Ty 0 1} {z : Tm 0 0} {c : Tm 0 3} {h t : Tm 0 0} :
      CStep S (.listRec C z c (.cons h t)) (c.tsubst3 h t (.listRec C z c t))
  | app_step {f f' u : Tm 0 0} :
      CStep S f f' → CStep S (.app f u) (.app f' u)
  | pi_beta {A : Ty 0 0} {t : Tm 0 1} {u : Tm 0 0} :
      CStep S (.app (.lam A t) u) (t.tsubst1 u)
  | fst_step {p p' : Tm 0 0} :
      CStep S p p' → CStep S (.fst p) (.fst p')
  | sigma_fst {t u : Tm 0 0} :
      CStep S (.fst (.pair t u)) t
  | snd_step {p p' : Tm 0 0} :
      CStep S p p' → CStep S (.snd p) (.snd p')
  | sigma_snd {t u : Tm 0 0} :
      CStep S (.snd (.pair t u)) u
  | papp_step {p p' : Tm 0 0} {r : Dim 0} :
      CStep S p p' → CStep S (.papp p r) (.papp p' r)
  | papp_plam {t : Tm 1 0} {r : Dim 0} :
      CStep S (.papp (.plam t) r) (t.dsubst1 r)
  | split_l {φ ψ : Cof 0} {t u : Tm 0 0} :
      extCofEval0 φ = true → CStep S (.split φ t ψ u) t
  | split_r {φ ψ : Cof 0} {t u : Tm 0 0} :
      extCofEval0 ψ = true → CStep S (.split φ t ψ u) u
  | com_refl {A : Ty 1 0} {r : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com A r r φ t b) b
  | com_face {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      extCofEval0 φ = true → CStep S (.com A r r' φ t b) (t.dsubst1 r')
  | com_cap_step {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b b' : Tm 0 0} :
      CStep S b b' → CStep S (.com A r r' φ t b) (.com A r r' φ t b')
  | com_unit {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com .unit r r' φ t b) .tt
  | com_pi {A : Ty 1 0} {B : Ty 1 1} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b)
  | com_sigma {A : Ty 1 0} {B : Ty 1 1} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b)
  | com_pathP {A : Ty 2 0} {a0 a1 : Tm 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com (.pathP A a0 a1) r r' φ t b) (comPathPReduct A a0 a1 r r' φ t b)
  | com_fhcom {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      A.isDiscreteHead = true → CStep S (.com A.dshift r r' φ t b) (.fhcom A r r' φ t b)
  | com_sum_inl {A B : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {u : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.com (.sum A B) r r' φ t (.inl u)) (.inl (.com A r r' φ .abort u))
  | com_sum_inr {A B : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {v : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.com (.sum A B) r r' φ t (.inr v)) (.inr (.com B r r' φ .abort v))
  | com_list_nil {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true →
      CStep S (.com (.list A) r r' φ t .nil) .nil
  | com_list_cons {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {bh bt : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.com (.list A) r r' φ t (.cons bh bt))
        (.cons (.com A r r' φ .abort bh) (.com (.list A) r r' φ .abort bt))
  | fhcom_refl {A : Ty 0 0} {r : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.fhcom A r r φ t b) b
  | fhcom_face {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      extCofEval0 φ = true → CStep S (.fhcom A r r' φ t b) (t.dsubst1 r')
  | fhcom_cap_step {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b b' : Tm 0 0} :
      CStep S b b' → CStep S (.fhcom A r r' φ t b) (.fhcom A r r' φ t b')
  | fhcom_true {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true → CStep S (.fhcom .bool r r' φ t .true) .true
  | fhcom_false {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true → CStep S (.fhcom .bool r r' φ t .false) .false
  | fhcom_zero {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true → CStep S (.fhcom .nat r r' φ t .zero) .zero
  | fhcom_succ {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {u : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom .nat r r' φ t (.succ u)) (.succ (.fhcom .nat r r' φ .abort u))
  | fhcom_inl {A B : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {u : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom (.sum A B) r r' φ t (.inl u)) (.inl (.com A.dshift r r' φ .abort u))
  | fhcom_inr {A B : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {v : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom (.sum A B) r r' φ t (.inr v)) (.inr (.com B.dshift r r' φ .abort v))
  | fhcom_nil {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom (.list A) r r' φ t .nil) .nil
  | fhcom_cons {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {bh bt : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom (.list A) r r' φ t (.cons bh bt))
        (.cons (.com A.dshift r r' φ .abort bh) (.fhcom (.list A) r r' φ .abort bt))
  -- F3: open defDecl-only reduction & --lift-bool universe-path scrutinee steps
  | red {t t' : Tm 0 0} :
      TmRed S t t' → CStep S t t'
  | com_el_papp_boolRec_step {C : Ty 1 1} {s s' : Tm 0 0} {p1 p2 : Tm 1 0} {q : Dim 1}
      {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S s s' →
      CStep S (.com (.el (.papp (.boolRec C s.dshift p1 p2) q)) r r' φ t b)
              (.com (.el (.papp (.boolRec C s'.dshift p1 p2) q)) r r' φ t b)

/-- Reflexive-transitive closure of `CStep S`. -/
inductive CSteps (S : Sig) : Tm 0 0 → Tm 0 0 → Prop where
  | refl {t : Tm 0 0} : CSteps S t t
  | step {t1 t2 t3 : Tm 0 0} : CStep S t1 t2 → CSteps S t2 t3 → CSteps S t1 t3

theorem CSteps.single {S : Sig} {t1 t2 : Tm 0 0} (h : CStep S t1 t2) : CSteps S t1 t2 :=
  .step h .refl

theorem CSteps.trans {S : Sig} {t1 t2 t3 : Tm 0 0}
    (h1 : CSteps S t1 t2) (h2 : CSteps S t2 t3) : CSteps S t1 t3 := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem CSteps.boolRec {S : Sig} {C : Ty 0 1} {t t' u0 u1 : Tm 0 0}
    (h : CSteps S t t') : CSteps S (.boolRec C t u0 u1) (.boolRec C t' u0 u1) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.boolRec_step hs) ih

theorem CSteps.natRec {S : Sig} {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} {t t' : Tm 0 0}
    (h : CSteps S t t') : CSteps S (.natRec C z s t) (.natRec C z s t') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.natRec_step hs) ih

theorem CSteps.sumRec {S : Sig} {C : Ty 0 1} {u v : Tm 0 1} {t t' : Tm 0 0}
    (h : CSteps S t t') : CSteps S (.sumRec C u v t) (.sumRec C u v t') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.sumRec_step hs) ih

theorem CSteps.listRec {S : Sig} {C : Ty 0 1} {z : Tm 0 0} {c : Tm 0 3} {xs xs' : Tm 0 0}
    (h : CSteps S xs xs') : CSteps S (.listRec C z c xs) (.listRec C z c xs') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.listRec_step hs) ih

theorem CSteps.app {S : Sig} {f f' u : Tm 0 0} (h : CSteps S f f') :
    CSteps S (.app f u) (.app f' u) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.app_step hs) ih

theorem CSteps.fst {S : Sig} {p p' : Tm 0 0} (h : CSteps S p p') :
    CSteps S (.fst p) (.fst p') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.fst_step hs) ih

theorem CSteps.snd {S : Sig} {p p' : Tm 0 0} (h : CSteps S p p') :
    CSteps S (.snd p) (.snd p') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.snd_step hs) ih

theorem CSteps.com_cap {S : Sig} {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0}
    {b b' : Tm 0 0} (h : CSteps S b b') : CSteps S (.com A r r' φ t b) (.com A r r' φ t b') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.com_cap_step hs) ih

theorem CSteps.fhcom_cap {S : Sig} {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0}
    {b b' : Tm 0 0} (h : CSteps S b b') : CSteps S (.fhcom A r r' φ t b) (.fhcom A r r' φ t b') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.fhcom_cap_step hs) ih

theorem CSteps.com_el_papp_boolRec {S : Sig} {C : Ty 1 1} {s s' : Tm 0 0} {p1 p2 : Tm 1 0}
    {q : Dim 1} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0}
    (h : CSteps S s s') :
    CSteps S (.com (.el (.papp (.boolRec C s.dshift p1 p2) q)) r r' φ t b)
             (.com (.el (.papp (.boolRec C s'.dshift p1 p2) q)) r r' φ t b) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.com_el_papp_boolRec_step hs) ih

private theorem tm_closedShift_zero (t : Tm 0 0) : t.closedShift (d := 0) (n := 0) = t := by
  unfold Tm.closedShift
  have hd : DSub.closed (d := 0) = DSub.id := funext (fun i => Fin.elim0 i)
  have hr : TRen.closed (n := 0) = TRen.id := funext (fun i => Fin.elim0 i)
  rw [hd, hr, Tm.dsubst_id, Tm.tren_id]

private theorem ty_closedShift_zero (A : Ty 0 0) : A.closedShift (d := 0) (n := 0) = A := by
  unfold Ty.closedShift
  have hd : DSub.closed (d := 0) = DSub.id := funext (fun i => Fin.elim0 i)
  have hr : TRen.closed (n := 0) = TRen.id := funext (fun i => Fin.elim0 i)
  rw [hd, hr, Ty.dsubst_id, Ty.tren_id]

private theorem tyWf_inv_sigma {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.sigma A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .sigma hA hB => ⟨hA, hB⟩

private theorem tyWf_inv_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.pi A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .pi hA hB => ⟨hA, hB⟩

private theorem tyWf_inv_sum {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} :
    TyWf S Φ Γ (.sum A B) → TyWf S Φ Γ A ∧ TyWf S Φ Γ B
  | .sum hA hB => ⟨hA, hB⟩

private theorem tyWf_inv_pathP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
    TyWf S Φ Γ (.pathP A a0 a1) →
      TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ Γ a0 (A.dsubst1 .zero) ∧ HasType S Φ Γ a1 (A.dsubst1 .one)
  | .pathP hA h0 h1 => ⟨hA, h0, h1⟩

private theorem sigWf_lookup_def {S : Sig} (hSig : SigWf S) :
    ∀ {c : DeclId} {A : Ty 0 0} {body : Tm 0 0} {u : Nat},
      S.lookup c = some ⟨A, .defDecl body, u⟩ →
      A.lvlScoped u = true ∧ body.lvlScoped u = true ∧ HasType S [] .nil body A := by
  induction hSig with
  | nil => intro _ _ _ _ h; cases h
  | @defDecl S' A' body' u' _ hScA hScB _ hBody ih =>
      intro c A body u hc
      by_cases heq : c = S'.len
      · subst heq
        rw [Sig.lookup_snoc_eq] at hc
        injection hc with hd; injection hd with hA hK hu; injection hK with hB
        subst hA; subst hB; subst hu
        exact ⟨hScA, hScB, hBody.sigWeaken (SigPrefix.snoc S' _)⟩
      · rw [Sig.lookup_snoc_of_ne heq] at hc
        obtain ⟨h1, h2, h3⟩ := ih hc
        exact ⟨h1, h2, h3.sigWeaken (SigPrefix.snoc S' _)⟩
  | @opaqueDecl S' _ _ _ _ _ _ _ _ ih =>
      intro c A body u hc
      by_cases heq : c = S'.len
      · subst heq; rw [Sig.lookup_snoc_eq] at hc; cases hc
      · rw [Sig.lookup_snoc_of_ne heq] at hc
        obtain ⟨h1, h2, h3⟩ := ih hc
        exact ⟨h1, h2, h3.sigWeaken (SigPrefix.snoc S' _)⟩
  | @axiomDecl S' _ _ _ _ _ ih =>
      intro c A body u hc
      by_cases heq : c = S'.len
      · subst heq; rw [Sig.lookup_snoc_eq] at hc; cases hc
      · rw [Sig.lookup_snoc_of_ne heq] at hc
        obtain ⟨h1, h2, h3⟩ := ih hc
        exact ⟨h1, h2, h3.sigWeaken (SigPrefix.snoc S' _)⟩

private theorem hasType_inv_ground {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ t T) :
    (t = .tt → TyEq S Φ Γ .unit T) ∧
    (t = .true → TyEq S Φ Γ .bool T) ∧
    (t = .false → TyEq S Φ Γ .bool T) ∧
    (t = .zero → TyEq S Φ Γ .nat T) := by
  match h with
  | .tt hΓ => exact ⟨fun _ => .refl (.unit hΓ), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | .true hΓ => exact ⟨(fun h => by cases h), fun _ => .refl (.bool hΓ), (fun h => by cases h), (fun h => by cases h)⟩
  | .false hΓ => exact ⟨(fun h => by cases h), (fun h => by cases h), fun _ => .refl (.bool hΓ), (fun h => by cases h)⟩
  | .zero hΓ => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), fun _ => .refl (.nat hΓ)⟩
  | .conv h' hEq =>
      have ih := hasType_inv_ground h'
      exact ⟨fun ht => (ih.1 ht).trans hEq, fun ht => (ih.2.1 ht).trans hEq,
        fun ht => (ih.2.2.1 ht).trans hEq, fun ht => (ih.2.2.2 ht).trans hEq⟩
  | .var _ _ | .const _ _ _ | .emptyRec _ _ | .boolRec _ _ _ _ | .succ _
  | .natRec _ _ _ _ | .inl _ _ _ | .inr _ _ _ | .sumRec _ _ _ _ _ _ | .lam _ _
  | .app _ _ | .pair _ _ _ _ | .fst _ | .snd _ | .plam _ _ _ _ | .papp _ _
  | .abort _ _ | .split _ _ _ _ _ | .com _ _ _ _ | .fhcom _ _ _ _ _ | .ann _ _
  | .cEmpty _ _ | .cUnit _ _ | .cBool _ _ | .cNat _ _ | .cU _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _
  | .lift _ | .glueTm _ _ _ _ _ _ | .unglue _ _ _ _ | .nil _ | .cons _ _ | .listRec _ _ _ _ _ | .cList _
  | .base _ | .loop _ _ | .s1Rec _ _ _ _ _ _ | .cS1 _ _
  | .north _ | .south _ | .merid _ _ | .suspRec _ _ _ _ _ _ _ _ | .coeSusp _ _ | .cSusp _
  | .inTrunc _ | .squash _ _ _ | .truncRec _ _ _ _ _ | .coeTrunc _ _ | .cTrunc _ =>
      exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
termination_by structural h

/-- Every `CStep` on a well-typed closed term preserves both `TmEq` and `HasType`. -/
theorem CStep.preserves {S : Sig} (hSig : SigWf S) {t t' : Tm 0 0} {T : Ty 0 0}
    (hstep : CStep S t t') (ht : HasType S [] .nil t T) :
    TmEq S [] .nil t t' T ∧ HasType S [] .nil t' T := by
  induction hstep generalizing T with
  | @const_def c ls A body u hc hlen =>
      obtain ⟨decl, hc', _, hEq⟩ := ht.inv_const hSig
      rw [hc] at hc'; injection hc' with hd; subst hd
      have hdelta : TmEq S [] .nil (.const c ls) (body.lsubst ls).closedShift (A.lsubst ls).closedShift :=
        TmEq.const_delta (S := S) (d := 0) (n := 0) (Φ := []) .nil hc hlen
      rw [tm_closedShift_zero, ty_closedShift_zero] at hdelta
      rw [ty_closedShift_zero] at hEq
      have hteq := TmEq.conv hdelta hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | ann_beta =>
      obtain ⟨hA, ht', hEq⟩ := ht.inv_ann hSig
      have hteq := (TmEq.ann_beta hA ht').conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | boolRec_step hs ih =>
      obtain ⟨hC, hscr, h0, h1, hEq⟩ := ht.inv_boolRec hSig
      obtain ⟨hteq, _⟩ := ih hscr
      have hcon := (TmEq.boolRec_cong (.refl hC) hteq (.refl h0) (.refl h1)).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | boolRec_true =>
      obtain ⟨hC, _, h0, h1, hEq⟩ := ht.inv_boolRec hSig
      have hteq := (TmEq.boolRec_true hC h0 h1).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | boolRec_false =>
      obtain ⟨hC, _, h0, h1, hEq⟩ := ht.inv_boolRec hSig
      have hteq := (TmEq.boolRec_false hC h0 h1).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | natRec_step hs ih =>
      obtain ⟨hC, hz, hstep', hscr, hEq⟩ := ht.inv_natRec hSig
      obtain ⟨hteq, _⟩ := ih hscr
      have hcon := (TmEq.natRec_cong hC (.refl hC) (.refl hz) (.refl hstep') hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | natRec_zero =>
      obtain ⟨hC, hz, hstep', _, hEq⟩ := ht.inv_natRec hSig
      have hteq := (TmEq.natRec_zero hC hz hstep').conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | natRec_succ =>
      obtain ⟨hC, hz, hstep', hscr, hEq⟩ := ht.inv_natRec hSig
      obtain ⟨ht', _⟩ := hscr.inv_succ hSig
      have hteq := (TmEq.natRec_succ hC hz hstep' ht').conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | sumRec_step hs ih =>
      obtain ⟨A, B, hA, hB, hC, hu, hv, hscr, hEq⟩ := ht.inv_sumRec hSig
      obtain ⟨hteq, _⟩ := ih hscr
      have hcon := (TmEq.sumRec_cong hA hB (.refl hC) (.refl hu) (.refl hv) hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | sumRec_inl =>
      obtain ⟨A, B, hA, hB, hC, hu, hv, hscr, hEq⟩ := ht.inv_sumRec hSig
      obtain ⟨A', B', _, _, ha, hsum⟩ := hscr.inv_inl hSig
      obtain ⟨hAA', _⟩ := hsum.sum_inj hSig
      have hteq := (TmEq.sumRec_inl hA hB hC hu hv (.conv ha hAA')).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | sumRec_inr =>
      obtain ⟨A, B, hA, hB, hC, hu, hv, hscr, hEq⟩ := ht.inv_sumRec hSig
      obtain ⟨A', B', _, _, hb, hsum⟩ := hscr.inv_inr hSig
      obtain ⟨_, hBB'⟩ := hsum.sum_inj hSig
      have hteq := (TmEq.sumRec_inr hA hB hC hu hv (.conv hb hBB')).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | listRec_step hs ih =>
      obtain ⟨A, hA, hC, hz, hc, hscr, hEq⟩ := ht.inv_listRec hSig
      obtain ⟨hteq, _⟩ := ih hscr
      have hcon := (TmEq.listRec_cong hA hC (.refl hC) (.refl hz) (.refl hc) hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | listRec_nil =>
      obtain ⟨A, hA, hC, hz, hc, _, hEq⟩ := ht.inv_listRec hSig
      have hteq := (TmEq.listRec_nil hA hC hz hc).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | listRec_cons =>
      obtain ⟨A, hA, hC, hz, hc, hscr, hEq⟩ := ht.inv_listRec hSig
      obtain ⟨_, _, hh, htl, hlist⟩ := hscr.inv_cons hSig
      have hteq := (TmEq.listRec_cons hA hC hz hc (.conv hh hlist.list_inj) (.conv htl hlist)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | app_step hs ih =>
      obtain ⟨A, B, hf, hu, hEq⟩ := ht.inv_app hSig
      obtain ⟨hteq, _⟩ := ih hf
      have hcon := (TmEq.app_cong hteq (.refl hu)).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | pi_beta =>
      obtain ⟨A, B, hf, hu, hEq⟩ := ht.inv_app hSig
      obtain ⟨B', hA', hbody, hpi⟩ := hf.inv_lam hSig
      obtain ⟨hA'A, hB'B⟩ := hpi.pi_inj hSig
      have hu' : HasType S [] .nil _ _ := .conv hu hA'A.sym
      have hbeta := TmEq.pi_beta hA' hbody hu'
      have hBsub : TyEq S [] .nil (B'.tsubst1 _) (B.tsubst1 _) := hB'B.tsubst1 .nil hu'
      have hteq := (hbeta.conv hBsub).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | fst_step hs ih =>
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_fst hSig
      obtain ⟨hteq, _⟩ := ih hp
      have hcon := (TmEq.fst_cong hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | sigma_fst =>
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_fst hSig
      obtain ⟨A', B', hA', hB', ht1, ht2, hsig⟩ := hp.inv_pair hSig
      obtain ⟨hA'A, _⟩ := hsig.sigma_inj hSig
      have hteq := ((TmEq.sigma_fst_beta hA' hB' ht1 ht2).conv hA'A).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | snd_step hs ih =>
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_snd hSig
      obtain ⟨hteq, _⟩ := ih hp
      have hcon := (TmEq.snd_cong hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | sigma_snd =>
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_snd hSig
      obtain ⟨A', B', hA', hB', ht1, ht2, hsig⟩ := hp.inv_pair hSig
      obtain ⟨hA'A, hB'B⟩ := hsig.sigma_inj hSig
      have hbeta := TmEq.sigma_snd_beta hA' hB' ht1 ht2
      have hBsub1 : TyEq S [] .nil (B'.tsubst1 _) (B.tsubst1 _) := hB'B.tsubst1 .nil ht1
      have hBwf : TyWf S [] (.snoc .nil A) B := (tyWf_inv_sigma (hp.tyWf hSig)).2
      have hfstEq : TmEq S [] .nil (.fst (.pair _ _)) _ A :=
        (TmEq.sigma_fst_beta hA' hB' ht1 ht2).conv hA'A
      have hBsub2 : TyEq S [] .nil (B.tsubst1 _) (B.tsubst1 (.fst (.pair _ _))) :=
        (TyEq.tsubst1_cong .nil hBwf (.fst hp) hfstEq).sym
      have hteq := ((hbeta.conv hBsub1).conv hBsub2).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | papp_step hs ih =>
      obtain ⟨A, a0, a1, hp, hEq⟩ := ht.inv_papp hSig
      obtain ⟨hteq, _⟩ := ih hp
      have hcon := (TmEq.papp_cong hteq (.refl _)).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | @papp_plam _ r =>
      obtain ⟨A, a0, a1, hp, hEq⟩ := ht.inv_papp hSig
      obtain ⟨A', a0', a1', hA', hbody, h0, h1, hpath⟩ := hp.inv_plam hSig
      have hA'A := hpath.pathP_inj hSig
      have hbeta := TmEq.papp_plam r hA' hbody h0 h1
      have hteq := (hbeta.conv (hA'A.dsubst1 r)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | split_l hφ =>
      obtain ⟨_, hTwf, ht1, hu1, hov⟩ := ht.inv_split hSig
      have hteq := TmEq.split_l (extCofEval0_sound hφ) hTwf ht1 hu1 hov
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | split_r hψ =>
      obtain ⟨_, hTwf, ht1, hu1, hov⟩ := ht.inv_split hSig
      have hteq := TmEq.split_r (extCofEval0_sound hψ) hTwf ht1 hu1 hov
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_refl =>
      obtain ⟨hA, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hteq := (TmEq.com_refl (.refl _) hA ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_face hφ =>
      obtain ⟨hA, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hteq := (TmEq.com_face (extCofEval0_sound hφ) hA ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_cap_step hs ih =>
      obtain ⟨hA, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hbeq, _⟩ := ih hb
      have hcon := (TmEq.com_cong (.refl hA) (.refl _) (.refl _)
        ⟨.head [] _, .head [] _⟩ (.refl ht1) hbeq hcap).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | @com_unit _ r' _ _ _ =>
      obtain ⟨_, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hteq := TmEq.conv (TmEq.com_unit (r' := r') ht1 hb hcap) hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_pi =>
      obtain ⟨hPi, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_pi hPi
      have hteq := (TmEq.com_pi hA hB ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_sigma =>
      obtain ⟨hSigTy, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sigma hSigTy
      have hteq := (TmEq.com_sigma hA hB ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_pathP =>
      obtain ⟨hPathTy, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, h0, h1⟩ := tyWf_inv_pathP hPathTy
      have hteq := (TmEq.com_pathP hA h0 h1 ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_fhcom A r r' φ t0 b hd =>
      obtain ⟨hAd, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hA : TyWf S [] .nil A := by
        have h' := hAd.dsubst (DSub.single r)
        simp only [Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h'
        exact h'
      have hb' : HasType S [] .nil b A := by
        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at hb
        exact hb
      have hcap' : TmEq S [φ] .nil (t0.dsubst1 r) b A := by
        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at hcap
        exact hcap
      have hEq' : TyEq S [] .nil A T := by
        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at hEq
        exact hEq
      have hteq := (TmEq.com_fhcom (r' := r') hd hA ht1 hb' hcap').conv hEq'
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_sum_inl A B r r' φ t0 u href =>
      obtain ⟨hSum, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sum hSum
      obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hb.inv_inl hSig
      obtain ⟨hA0A, _⟩ := hSumEq.sum_inj hSig
      have hu : HasType S [] .nil u (A.dsubst1 r) := .conv hu0 hA0A
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0 : HasType S [φ.dshift] .nil .abort A := .abort hbotD (hA.faceCons _)
      have htEq : TmEq S [φ.dshift] .nil t0 (.inl .abort) (.sum A B) :=
        .absurd hbotD ht1 (.inl (hA.faceCons _) (hB.faceCons _) ht0)
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u (A.dsubst1 r) :=
        .absurd hbot (.abort hbot ((hA.dsubst1 r).faceCons _)) (hu.faceCons _)
      have hteq := (TmEq.com_sum_inl hA hB ht1 ht0 htEq hb hu (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_sum_inr A B r r' φ t0 v href =>
      obtain ⟨hSum, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sum hSum
      obtain ⟨_, _, _, _, hv0, hSumEq⟩ := hb.inv_inr hSig
      obtain ⟨_, hB0B⟩ := hSumEq.sum_inj hSig
      have hv : HasType S [] .nil v (B.dsubst1 r) := .conv hv0 hB0B
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0 : HasType S [φ.dshift] .nil .abort B := .abort hbotD (hB.faceCons _)
      have htEq : TmEq S [φ.dshift] .nil t0 (.inr .abort) (.sum A B) :=
        .absurd hbotD ht1 (.inr (hA.faceCons _) (hB.faceCons _) ht0)
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) v (B.dsubst1 r) :=
        .absurd hbot (.abort hbot ((hB.dsubst1 r).faceCons _)) (hv.faceCons _)
      have hteq := (TmEq.com_sum_inr hA hB ht1 ht0 htEq hb hv (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_list_nil A r r' φ t0 href =>
      obtain ⟨hList, ht1, hb, _, hEq⟩ := ht.inv_com hSig
      have hA := hList.inv_list
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .nil (.list A) :=
        .absurd hbotD ht1 (.nil (hA.faceCons _))
      have hteq := (TmEq.com_list_nil (r := r) (r' := r') hA ht1 htEq hb (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_list_cons A r r' φ t0 bh bt href =>
      obtain ⟨hList, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hA := hList.inv_list
      obtain ⟨_, _, hbh0, hbt0, hListEq⟩ := hb.inv_cons hSig
      have hbh : HasType S [] .nil bh (A.dsubst1 r) := .conv hbh0 hListEq.list_inj
      have hbt : HasType S [] .nil bt (.list (A.dsubst1 r)) := .conv hbt0 hListEq
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have hth : HasType S [φ.dshift] .nil .abort A := .abort hbotD (hA.faceCons _)
      have htt : HasType S [φ.dshift] .nil .abort (.list A) := .abort hbotD (.list (hA.faceCons _))
      have htEq : TmEq S [φ.dshift] .nil t0 (.cons .abort .abort) (.list A) :=
        .absurd hbotD ht1 (.cons hth htt)
      have hcapH : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bh (A.dsubst1 r) :=
        .absurd hbot (.abort hbot ((hA.dsubst1 r).faceCons _)) (hbh.faceCons _)
      have hcapT : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bt (.list (A.dsubst1 r)) :=
        .absurd hbot (.abort hbot (.list ((hA.dsubst1 r).faceCons _))) (hbt.faceCons _)
      have hteq := (TmEq.com_list_cons (r' := r') hA ht1 hth htt htEq hb hbh hbt (.refl hb) hcap hcapH hcapT).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | fhcom_refl =>
      obtain ⟨hd, hA, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      have hteq := (TmEq.fhcom_refl hd (.refl _) hA ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_face _ _ r' _ _ _ hφ =>
      obtain ⟨hd, hA, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      have hteq := (TmEq.fhcom_face (r' := r') hd (extCofEval0_sound hφ) hA ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_cap_step _ r r' _ _ _ _ hs ih =>
      obtain ⟨hd, hA, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      obtain ⟨hbeq, _⟩ := ih hb
      have hcon := (TmEq.fhcom_cong hd hd (.refl hA) (.refl r) (.refl r')
        ⟨.head [] _, .head [] _⟩ (.refl ht1) hbeq hcap).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | @fhcom_true r r' φ t0 href =>
      obtain ⟨_, _, ht1, hb, _, hEq⟩ := ht.inv_fhcom hSig
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .true .bool := .absurd hbotD ht1 (.true .nil)
      have hteq := (TmEq.fhcom_true (r := r) (r' := r') ht1 hb htEq (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_false r r' φ t0 href =>
      obtain ⟨_, _, ht1, hb, _, hEq⟩ := ht.inv_fhcom hSig
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .false .bool := .absurd hbotD ht1 (.false .nil)
      have hteq := (TmEq.fhcom_false (r := r) (r' := r') ht1 hb htEq (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_zero r r' φ t0 href =>
      obtain ⟨_, _, ht1, hb, _, hEq⟩ := ht.inv_fhcom hSig
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .zero .nat := .absurd hbotD ht1 (.zero .nil)
      have hteq := (TmEq.fhcom_zero (r := r) (r' := r') ht1 hb htEq (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_succ r r' φ t0 u href =>
      obtain ⟨_, _, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      obtain ⟨hu, _⟩ := hb.inv_succ hSig
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0' : HasType S [φ.dshift] .nil .abort .nat := .abort hbotD (.nat .nil)
      have htEq : TmEq S [φ.dshift] .nil t0 (.succ .abort) .nat := .absurd hbotD ht1 (.succ ht0')
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u .nat :=
        .absurd hbot (.abort hbot (.nat .nil)) (hu.faceCons _)
      have hteq := (TmEq.fhcom_succ (r' := r') ht1 ht0' htEq hb hu (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_inl A B r r' φ t0 u href =>
      obtain ⟨_, hSum, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sum hSum
      obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hb.inv_inl hSig
      obtain ⟨hA0A, _⟩ := hSumEq.sum_inj hSig
      have hu : HasType S [] .nil u A := .conv hu0 hA0A
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0' : HasType S [φ.dshift] .nil .abort A.dshift := .abort hbotD (hA.dshift.faceCons _)
      have htEq : TmEq S [φ.dshift] .nil t0 (.inl .abort) (Ty.sum A B).dshift :=
        .absurd hbotD ht1 (.inl (hA.dshift.faceCons _) (hB.dshift.faceCons _) ht0')
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u A :=
        .absurd hbot (.abort hbot (hA.faceCons _)) (hu.faceCons _)
      have hteq := (TmEq.fhcom_inl (r' := r') hA hB ht1 ht0' htEq hb hu (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_inr A B r r' φ t0 v href =>
      obtain ⟨_, hSum, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sum hSum
      obtain ⟨_, _, _, _, hv0, hSumEq⟩ := hb.inv_inr hSig
      obtain ⟨_, hB0B⟩ := hSumEq.sum_inj hSig
      have hv : HasType S [] .nil v B := .conv hv0 hB0B
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0' : HasType S [φ.dshift] .nil .abort B.dshift := .abort hbotD (hB.dshift.faceCons _)
      have htEq : TmEq S [φ.dshift] .nil t0 (.inr .abort) (Ty.sum A B).dshift :=
        .absurd hbotD ht1 (.inr (hA.dshift.faceCons _) (hB.dshift.faceCons _) ht0')
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) v B :=
        .absurd hbot (.abort hbot (hB.faceCons _)) (hv.faceCons _)
      have hteq := (TmEq.fhcom_inr (r' := r') hA hB ht1 ht0' htEq hb hv (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_nil A r r' φ t0 href =>
      obtain ⟨_, hList, ht1, hb, _, hEq⟩ := ht.inv_fhcom hSig
      have hA := hList.inv_list
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .nil (Ty.list A).dshift :=
        .absurd hbotD ht1 (.nil (hA.dshift.faceCons _))
      have hteq := (TmEq.fhcom_nil (r := r) (r' := r') hA ht1 htEq hb (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_cons A r r' φ t0 bh bt href =>
      obtain ⟨_, hList, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      have hA := hList.inv_list
      obtain ⟨_, _, hbh0, hbt0, hListEq⟩ := hb.inv_cons hSig
      have hbh : HasType S [] .nil bh A := .conv hbh0 hListEq.list_inj
      have hbt : HasType S [] .nil bt (.list A) := .conv hbt0 hListEq
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have hth : HasType S [φ.dshift] .nil .abort A.dshift := .abort hbotD (hA.dshift.faceCons _)
      have htt : HasType S [φ.dshift] .nil .abort (Ty.list A).dshift :=
        .abort hbotD (.list (hA.dshift.faceCons _))
      have htEq : TmEq S [φ.dshift] .nil t0 (.cons .abort .abort) (Ty.list A).dshift :=
        .absurd hbotD ht1 (.cons hth htt)
      have hcapH : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bh A :=
        .absurd hbot (.abort hbot (hA.faceCons _)) (hbh.faceCons _)
      have hcapT : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bt (.list A) :=
        .absurd hbot (.abort hbot (.list (hA.faceCons _))) (hbt.faceCons _)
      have hteq := (TmEq.fhcom_cons (r' := r') hA ht1 hth htt htEq hb hbh hbt (.refl hb) hcap hcapH hcapT).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | red hred =>
      exact hred.sound hSig ht
  | @com_el_papp_boolRec_step C s s' p1 p2 q r r' φ t0 b hs ih =>
      obtain ⟨hAwf, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨l, hpapp⟩ := hAwf.inv_el
      obtain ⟨Ap, a0, a1, hbr, hApEq⟩ := hpapp.inv_papp hSig
      obtain ⟨hC, hscrD, hp1, hp2, hCEq⟩ := hbr.inv_boolRec hSig
      have hscr0 : HasType S [] .nil s .bool := by
        have h0 := hscrD.dsubst (DSub.single (.zero (d := 0)))
        simp only [Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id, Ty.dsubst,
          FaceCtx.dshift, Ctx.dshift, Ctx.dsubst, FaceCtx.dsubst] at h0
        exact h0
      obtain ⟨hsEq, _⟩ := ih hscr0
      have hsEqD : TmEq S [] .nil s.dshift s'.dshift .bool := hsEq.dsubst DSub.shift
      have hbrEq : TmEq S [] .nil (.boolRec C s.dshift p1 p2) (.boolRec C s'.dshift p1 p2) (.pathP Ap a0 a1) :=
        (TmEq.boolRec_cong (.refl hC) hsEqD (.refl hp1) (.refl hp2)).conv hCEq
      have hpappEq : TmEq S [] .nil (.papp (.boolRec C s.dshift p1 p2) q) (.papp (.boolRec C s'.dshift p1 p2) q) (.u l) :=
        (TmEq.papp_cong hbrEq (.refl q)).conv hApEq
      have hTyStep : TyEq S [] .nil (.el (.papp (.boolRec C s.dshift p1 p2) q)) (.el (.papp (.boolRec C s'.dshift p1 p2) q)) :=
        TyEq.el_cong hpappEq
      have hteq := (TmEq.com_cong hTyStep (.refl r) (.refl r')
        ⟨.head [] φ, .head [] φ⟩ (.refl ht1) (.refl hb) hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩

theorem CSteps.preserves {S : Sig} (hSig : SigWf S) {t t' : Tm 0 0} {T : Ty 0 0}
    (hsteps : CSteps S t t') (ht : HasType S [] .nil t T) :
    TmEq S [] .nil t t' T ∧ HasType S [] .nil t' T := by
  induction hsteps with
  | refl => exact ⟨.refl ht, ht⟩
  | step hs _ ih =>
      obtain ⟨h1, ht2⟩ := hs.preserves hSig ht
      obtain ⟨h2, ht3⟩ := ih ht2
      exact ⟨h1.trans h2, ht3⟩

/-- Canonical big-step evaluation of a closed `F1` term to a canonical `DataTy` value
    using strictly `defDecl`-only `CSteps`. -/
inductive BigEval (S : Sig) : DataTy → Tm 0 0 → Tm 0 0 → Prop where
  | unit {t : Tm 0 0} : CSteps S t .tt → BigEval S .unit t .tt
  | bTrue {t : Tm 0 0} : CSteps S t .true → BigEval S .bool t .true
  | bFalse {t : Tm 0 0} : CSteps S t .false → BigEval S .bool t .false
  | zero {t : Tm 0 0} : CSteps S t .zero → BigEval S .nat t .zero
  | succ {t u v : Tm 0 0} :
      CSteps S t (.succ u) → BigEval S .nat u v → BigEval S .nat t (.succ v)
  | pair {A B : DataTy} {t t1 t2 v1 v2 : Tm 0 0} :
      CSteps S t (.pair t1 t2) → BigEval S A t1 v1 → BigEval S B t2 v2 →
      BigEval S (.pair A B) t (.pair v1 v2)
  | inl {A B : DataTy} {t u v : Tm 0 0} :
      CSteps S t (.inl u) → BigEval S A u v → BigEval S (.sum A B) t (.inl v)
  | inr {A B : DataTy} {t u v : Tm 0 0} :
      CSteps S t (.inr u) → BigEval S B u v → BigEval S (.sum A B) t (.inr v)
  | nil {A : DataTy} {t : Tm 0 0} :
      CSteps S t .nil → BigEval S (.list A) t .nil
  | cons {A : DataTy} {t h tl vh vtl : Tm 0 0} :
      CSteps S t (.cons h tl) → BigEval S A h vh → BigEval S (.list A) tl vtl →
      BigEval S (.list A) t (.cons vh vtl)

theorem BigEval.expand {S : Sig} {D : DataTy} {t1 t2 v : Tm 0 0}
    (hsteps : CSteps S t1 t2) (hb : BigEval S D t2 v) : BigEval S D t1 v := by
  cases hb with
  | unit h => exact .unit (hsteps.trans h)
  | bTrue h => exact .bTrue (hsteps.trans h)
  | bFalse h => exact .bFalse (hsteps.trans h)
  | zero h => exact .zero (hsteps.trans h)
  | succ h hu => exact .succ (hsteps.trans h) hu
  | pair h h1 h2 => exact .pair (hsteps.trans h) h1 h2
  | inl h hu => exact .inl (hsteps.trans h) hu
  | inr h hu => exact .inr (hsteps.trans h) hu
  | nil h => exact .nil (hsteps.trans h)
  | cons h h1 h2 => exact .cons (hsteps.trans h) h1 h2

theorem BigEval.tmEq_nat {S : Sig} (hSig : SigWf S) {t v : Tm 0 0}
    (hb : BigEval S .nat t v) (ht : HasType S [] .nil t .nat) :
    TmEq S [] .nil t v .nat := by
  generalize hD : DataTy.nat = D at hb
  induction hb with
  | zero hst => exact (hst.preserves hSig ht).1
  | succ hst hbu ih =>
      obtain ⟨h1, hts⟩ := hst.preserves hSig ht
      obtain ⟨hu, _⟩ := hts.inv_succ hSig
      exact h1.trans (.succ_cong (ih hu rfl))
  | unit _ | bTrue _ | bFalse _ | pair _ _ _ | inl _ _ | inr _ _ | nil _ | cons _ _ _ => cases hD

/-! ## 4. Shape-Indexed Extraction Logical Relation (`ExtRelSh`, `ExtRel`) -/

/-- Elementwise extraction relation on lists parameterized by an element predicate `ElemRel`. -/
def ExtRelList (S : Sig) (A0 : Ty 0 0) {T : IRTy}
    (ElemRel : Tm 0 0 → T.denote → Prop) : Tm 0 0 → List T.denote → Prop
  | t, [] =>
      CSteps S t .nil ∧ TmEq S [] .nil t .nil (.list A0)
  | t, x :: xs =>
      ∃ h r : Tm 0 0,
        CSteps S t (.cons h r) ∧ TmEq S [] .nil t (.cons h r) (.list A0) ∧
        ElemRel h x ∧ ExtRelList S A0 ElemRel r xs

private theorem ExtRelList.expand {S : Sig} {A0 : Ty 0 0} {T : IRTy}
    {ElemRel : Tm 0 0 → T.denote → Prop} {t t' : Tm 0 0} {xs : List T.denote}
    (hsteps : CSteps S t t') (hteq : TmEq S [] .nil t t' (.list A0))
    (h : ExtRelList S A0 ElemRel t' xs) : ExtRelList S A0 ElemRel t xs := by
  cases xs with
  | nil => exact ⟨hsteps.trans h.1, hteq.trans h.2⟩
  | cons _ _ =>
      obtain ⟨hd, tl, hst, heq, hhd, htl⟩ := h
      exact ⟨hd, tl, hsteps.trans hst, hteq.trans heq, hhd, htl⟩

private theorem ExtRelList.map {S : Sig} {A0 B0 : Ty 0 0} {T : IRTy}
    {P Q : Tm 0 0 → T.denote → Prop}
    (hTy : TyEq S [] .nil (.list A0) (.list B0))
    (hPQ : ∀ h x, P h x → Q h x) :
    ∀ {t : Tm 0 0} {xs : List T.denote},
      ExtRelList S A0 P t xs → ExtRelList S B0 Q t xs
  | _, [], ⟨hst, heq⟩ => ⟨hst, heq.conv hTy⟩
  | _, _ :: _, ⟨hd, tl, hst, heq, hhd, htl⟩ =>
      ⟨hd, tl, hst, heq.conv hTy, hPQ hd _ hhd, ExtRelList.map hTy hPQ htl⟩

/-- Shape-indexed extraction logical relation between a closed term `t : A` and its erased
    `CoreIR` host value `v : OptDenote e`. Terminates strictly structurally on `sh : EShape`
    and is invariant under arbitrary `F3` type conversions (`TyEq`). -/
def ExtRelSh (S : Sig) (A : Ty 0 0) (t : Tm 0 0) :
    (sh : EShape) → (e : Option IRTy) → OptDenote e → Prop
  | .erased, none, _ => HasType S [] .nil t A
  | .unit, some .unit, () =>
      HasType S [] .nil t A ∧ TyEq S [] .nil A .unit ∧
      CSteps S t .tt ∧ TmEq S [] .nil t .tt .unit
  | .bool, some .bool, b =>
      HasType S [] .nil t A ∧ TyEq S [] .nil A .bool ∧
      CSteps S t (DataTy.reify .bool b) ∧ TmEq S [] .nil t (DataTy.reify .bool b) .bool
  | .nat, some .nat, n =>
      HasType S [] .nil t A ∧ TyEq S [] .nil A .nat ∧
      BigEval S .nat t (reifyNat n) ∧ TmEq S [] .nil t (reifyNat n) .nat
  | .sum s1 s2, some (.sum T1 T2), v =>
      HasType S [] .nil t A ∧
      ∃ A1 A2 : Ty 0 0, TyEq S [] .nil A (.sum A1 A2) ∧
        match v with
        | .inl v1 =>
            ∃ u, CSteps S t (.inl u) ∧ TmEq S [] .nil t (.inl u) (.sum A1 A2) ∧
              match s1.toIR with
              | none => T1 = .unit ∧ HasType S [] .nil u A1
              | some T1' => ∃ h : T1' = T1, ExtRelSh S A1 u s1 (some T1') (h ▸ v1)
        | .inr v2 =>
            ∃ u, CSteps S t (.inr u) ∧ TmEq S [] .nil t (.inr u) (.sum A1 A2) ∧
              match s2.toIR with
              | none => T2 = .unit ∧ HasType S [] .nil u A2
              | some T2' => ∃ h : T2' = T2, ExtRelSh S A2 u s2 (some T2') (h ▸ v2)
  | .list s, some (.list T), xs =>
      HasType S [] .nil t A ∧
      ∃ A0 : Ty 0 0, TyEq S [] .nil A (.list A0) ∧
        ExtRelList S A0 (fun h x =>
          match s.toIR with
          | none => T = .unit ∧ HasType S [] .nil h A0
          | some T' => ∃ heq : T' = T, ExtRelSh S A0 h s (some T') (heq ▸ x)) t xs
  | .sigL s1, some T, v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.sigma A1 A2) ∧
        ExtRelSh S A1 (.fst t) s1 (some T) v
  | .sigR s2, some T, v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.sigma A1 A2) ∧
        ExtRelSh S (A2.tsubst1 (.fst t)) (.snd t) s2 (some T) v
  | .sigB s1 s2, some (.pair T1 T2), v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.sigma A1 A2) ∧
        ∃ t1 t2, CSteps S t (.pair t1 t2) ∧ TmEq S [] .nil t (.pair t1 t2) (.sigma A1 A2) ∧
          ExtRelSh S A1 t1 s1 (some T1) v.1 ∧
          ExtRelSh S (A2.tsubst1 t1) t2 s2 (some T2) v.2
  | .piDrop s2, some T, v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.pi A1 A2) ∧
        ∀ u, HasType S [] .nil u A1 →
          ExtRelSh S (A2.tsubst1 u) (.app t u) s2 (some T) v
  | .piKeep s1 s2, some (.arr T1 T2), v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.pi A1 A2) ∧
        ∀ u x, ExtRelSh S A1 u s1 (some T1) x →
          ExtRelSh S (A2.tsubst1 u) (.app t u) s2 (some T2) (v x)
  | _, _, _ => False

/-- Extraction logical relation between a closed core term `t : A` and its erased
    `CoreIR` host value `v : OptDenote e` (existential over `EShape`). -/
def ExtRel (S : Sig) (A : Ty 0 0) (t : Tm 0 0) (e : Option IRTy) (v : OptDenote e) : Prop :=
  ∃ sh : EShape, ExtRelSh S A t sh e v

theorem ExtRelSh.hasType {S : Sig} {A : Ty 0 0} {t : Tm 0 0} {sh : EShape}
    {e : Option IRTy} {v : OptDenote e} (h : ExtRelSh S A t sh e v) :
    HasType S [] .nil t A := by
  cases sh <;> cases e
  all_goals try exact h
  all_goals try exact False.elim h
  all_goals try exact h.1
  all_goals rename_i T; cases T <;> first | exact h.1 | exact False.elim h

theorem ExtRel.hasType {S : Sig} {A : Ty 0 0} {t : Tm 0 0} {e : Option IRTy} {v : OptDenote e}
    (h : ExtRel S A t e v) : HasType S [] .nil t A :=
  let ⟨_, hsh⟩ := h; hsh.hasType

/-- Arbitrary `TyEq` conversion for `ExtRelSh` (non-recursive, works across all `F3` types). -/
theorem ExtRelSh.conv {S : Sig} {A B : Ty 0 0} (hAB : TyEq S [] .nil A B)
    {t : Tm 0 0} {sh : EShape} {e : Option IRTy} {v : OptDenote e}
    (hrel : ExtRelSh S A t sh e v) : ExtRelSh S B t sh e v := by
  cases sh with
  | erased =>
      cases e with
      | none => exact HasType.conv hrel hAB
      | some _ => exact False.elim hrel
  | unit =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | unit => exact ⟨.conv hrel.1 hAB, hAB.sym.trans hrel.2.1, hrel.2.2⟩
          | _ => exact False.elim hrel
  | bool =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | bool => exact ⟨.conv hrel.1 hAB, hAB.sym.trans hrel.2.1, hrel.2.2⟩
          | _ => exact False.elim hrel
  | nat =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | nat => exact ⟨.conv hrel.1 hAB, hAB.sym.trans hrel.2.1, hrel.2.2⟩
          | _ => exact False.elim hrel
  | sum s1 s2 =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | sum T1 T2 =>
              obtain ⟨ht, A1, A2, hEq, hrest⟩ := hrel
              exact ⟨.conv ht hAB, A1, A2, hAB.sym.trans hEq, hrest⟩
          | _ => exact False.elim hrel
  | list s =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | list T0 =>
              obtain ⟨ht, A0, hEq, hlist⟩ := hrel
              exact ⟨.conv ht hAB, A0, hAB.sym.trans hEq, hlist⟩
          | _ => exact False.elim hrel
  | sigL s1 =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          obtain ⟨ht, A1, A2, hEq, hrest⟩ := hrel
          exact ⟨.conv ht hAB, A1, A2, hAB.sym.trans hEq, hrest⟩
  | sigR s2 =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          obtain ⟨ht, A1, A2, hEq, hrest⟩ := hrel
          exact ⟨.conv ht hAB, A1, A2, hAB.sym.trans hEq, hrest⟩
  | sigB s1 s2 =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | pair T1 T2 =>
              obtain ⟨ht, A1, A2, hEq, hrest⟩ := hrel
              exact ⟨.conv ht hAB, A1, A2, hAB.sym.trans hEq, hrest⟩
          | _ => exact False.elim hrel
  | piDrop s2 =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          obtain ⟨ht, A1, A2, hEq, hrest⟩ := hrel
          exact ⟨.conv ht hAB, A1, A2, hAB.sym.trans hEq, hrest⟩
  | piKeep s1 s2 =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | arr T1 T2 =>
              obtain ⟨ht, A1, A2, hEq, hrest⟩ := hrel
              exact ⟨.conv ht hAB, A1, A2, hAB.sym.trans hEq, hrest⟩
          | _ => exact False.elim hrel

/-- Backward expansion (`CSteps` + `TmEq`) for `ExtRelSh` (structural induction on `sh`). -/
theorem ExtRelSh.expand {S : Sig} (hSig : SigWf S) :
    ∀ {sh : EShape} {A : Ty 0 0} {t t' : Tm 0 0} {e : Option IRTy} {v : OptDenote e},
      HasType S [] .nil t A → CSteps S t t' → TmEq S [] .nil t t' A →
      ExtRelSh S A t' sh e v → ExtRelSh S A t sh e v
  | .erased, _, _, _, none, _, ht, _, _, _ => ht
  | .erased, _, _, _, some _, _, _, _, _, hrel => False.elim hrel
  | .unit, _, _, _, some .unit, (), ht, hsteps, hteq, hrel =>
      ⟨ht, hrel.2.1, hsteps.trans hrel.2.2.1, (TmEq.conv hteq hrel.2.1).trans hrel.2.2.2⟩
  | .unit, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .unit, _, _, _, some .bool, _, _, _, _, hrel
  | .unit, _, _, _, some .nat, _, _, _, _, hrel
  | .unit, _, _, _, some (.pair _ _), _, _, _, _, hrel
  | .unit, _, _, _, some (.sum _ _), _, _, _, _, hrel
  | .unit, _, _, _, some (.list _), _, _, _, _, hrel
  | .unit, _, _, _, some (.arr _ _), _, _, _, _, hrel => False.elim hrel
  | .bool, _, _, _, some .bool, _, ht, hsteps, hteq, hrel =>
      ⟨ht, hrel.2.1, hsteps.trans hrel.2.2.1, (TmEq.conv hteq hrel.2.1).trans hrel.2.2.2⟩
  | .bool, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .bool, _, _, _, some .unit, _, _, _, _, hrel
  | .bool, _, _, _, some .nat, _, _, _, _, hrel
  | .bool, _, _, _, some (.pair _ _), _, _, _, _, hrel
  | .bool, _, _, _, some (.sum _ _), _, _, _, _, hrel
  | .bool, _, _, _, some (.list _), _, _, _, _, hrel
  | .bool, _, _, _, some (.arr _ _), _, _, _, _, hrel => False.elim hrel
  | .nat, _, _, _, some .nat, _, ht, hsteps, hteq, hrel =>
      ⟨ht, hrel.2.1, hrel.2.2.1.expand hsteps, (TmEq.conv hteq hrel.2.1).trans hrel.2.2.2⟩
  | .nat, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .nat, _, _, _, some .unit, _, _, _, _, hrel
  | .nat, _, _, _, some .bool, _, _, _, _, hrel
  | .nat, _, _, _, some (.pair _ _), _, _, _, _, hrel
  | .nat, _, _, _, some (.sum _ _), _, _, _, _, hrel
  | .nat, _, _, _, some (.list _), _, _, _, _, hrel
  | .nat, _, _, _, some (.arr _ _), _, _, _, _, hrel => False.elim hrel
  | .sum s1 s2, _, _, _, some (.sum T1 T2), v, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A1, A2, hEq, hrest⟩ := hrel
      refine ⟨ht, A1, A2, hEq, ?_⟩
      cases v with
      | inl v1 =>
          obtain ⟨u, hst, heq, hu⟩ := hrest
          exact ⟨u, hsteps.trans hst, (TmEq.conv hteq hEq).trans heq, hu⟩
      | inr v2 =>
          obtain ⟨u, hst, heq, hu⟩ := hrest
          exact ⟨u, hsteps.trans hst, (TmEq.conv hteq hEq).trans heq, hu⟩
  | .sum _ _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .sum _ _, _, _, _, some .unit, _, _, _, _, hrel
  | .sum _ _, _, _, _, some .bool, _, _, _, _, hrel
  | .sum _ _, _, _, _, some .nat, _, _, _, _, hrel
  | .sum _ _, _, _, _, some (.pair _ _), _, _, _, _, hrel
  | .sum _ _, _, _, _, some (.list _), _, _, _, _, hrel
  | .sum _ _, _, _, _, some (.arr _ _), _, _, _, _, hrel => False.elim hrel
  | .list s, _, _, _, some (.list T), xs, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A0, hEq, hlist⟩ := hrel
      exact ⟨ht, A0, hEq, ExtRelList.expand hsteps (TmEq.conv hteq hEq) hlist⟩
  | .list _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .list _, _, _, _, some .unit, _, _, _, _, hrel
  | .list _, _, _, _, some .bool, _, _, _, _, hrel
  | .list _, _, _, _, some .nat, _, _, _, _, hrel
  | .list _, _, _, _, some (.pair _ _), _, _, _, _, hrel
  | .list _, _, _, _, some (.sum _ _), _, _, _, _, hrel
  | .list _, _, _, _, some (.arr _ _), _, _, _, _, hrel => False.elim hrel
  | .sigL s1, _, _, _, some T, _, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A1, A2, hEq, hr⟩ := hrel
      have htS := HasType.conv ht hEq
      exact ⟨ht, A1, A2, hEq,
        ExtRelSh.expand hSig (.fst htS) hsteps.fst (.fst_cong (TmEq.conv hteq hEq)) hr⟩
  | .sigL _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .sigR s2, _, _, _, some T, _, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A1, A2, hEq, hr⟩ := hrel
      have htS := HasType.conv ht hEq
      have hA2wf : TyWf S [] (.snoc .nil A1) A2 := (tyWf_inv_sigma (htS.tyWf hSig)).2
      have hTyConv : TyEq S [] .nil (A2.tsubst1 (.fst _)) (A2.tsubst1 (.fst _)) :=
        (TyEq.tsubst1_cong .nil hA2wf (.fst htS) (.fst_cong (TmEq.conv hteq hEq))).sym
      have hr' := ExtRelSh.conv hTyConv hr
      exact ⟨ht, A1, A2, hEq,
        ExtRelSh.expand hSig (.snd htS) hsteps.snd (.snd_cong (TmEq.conv hteq hEq)) hr'⟩
  | .sigR _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .sigB s1 s2, _, _, _, some (.pair T1 T2), _, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A1, A2, hEq, t1, t2, hst, heq, h1r, h2r⟩ := hrel
      exact ⟨ht, A1, A2, hEq, t1, t2, hsteps.trans hst, (TmEq.conv hteq hEq).trans heq, h1r, h2r⟩
  | .sigB _ _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .sigB _ _, _, _, _, some .unit, _, _, _, _, hrel
  | .sigB _ _, _, _, _, some .bool, _, _, _, _, hrel
  | .sigB _ _, _, _, _, some .nat, _, _, _, _, hrel
  | .sigB _ _, _, _, _, some (.sum _ _), _, _, _, _, hrel
  | .sigB _ _, _, _, _, some (.list _), _, _, _, _, hrel
  | .sigB _ _, _, _, _, some (.arr _ _), _, _, _, _, hrel => False.elim hrel
  | .piDrop s2, _, _, _, some T, _, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A1, A2, hEq, hr⟩ := hrel
      have htP := HasType.conv ht hEq
      exact ⟨ht, A1, A2, hEq, fun u hu =>
        ExtRelSh.expand hSig (.app htP hu) hsteps.app (.app_cong (TmEq.conv hteq hEq) (.refl hu)) (hr u hu)⟩
  | .piDrop _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .piKeep s1 s2, _, _, _, some (.arr T1 T2), _, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A1, A2, hEq, hr⟩ := hrel
      have htP := HasType.conv ht hEq
      exact ⟨ht, A1, A2, hEq, fun u x hux =>
        ExtRelSh.expand hSig (.app htP hux.hasType) hsteps.app
          (.app_cong (TmEq.conv hteq hEq) (.refl hux.hasType)) (hr u x hux)⟩
  | .piKeep _ _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .piKeep _ _, _, _, _, some .unit, _, _, _, _, hrel
  | .piKeep _ _, _, _, _, some .bool, _, _, _, _, hrel
  | .piKeep _ _, _, _, _, some .nat, _, _, _, _, hrel
  | .piKeep _ _, _, _, _, some (.pair _ _), _, _, _, _, hrel
  | .piKeep _ _, _, _, _, some (.sum _ _), _, _, _, _, hrel
  | .piKeep _ _, _, _, _, some (.list _), _, _, _, _, hrel => False.elim hrel

theorem ExtRel.expand {S : Sig} (hSig : SigWf S) {A : Ty 0 0} {t t' : Tm 0 0}
    {e : Option IRTy} {v : OptDenote e}
    (ht : HasType S [] .nil t A) (hsteps : CSteps S t t') (hteq : TmEq S [] .nil t t' A)
    (hrel : ExtRel S A t' e v) : ExtRel S A t e v :=
  let ⟨sh, hsh⟩ := hrel; ⟨sh, ExtRelSh.expand hSig ht hsteps hteq hsh⟩

theorem ExtRel.conv {S : Sig} {A B : Ty 0 0} (hAB : TyEq S [] .nil A B)
    {t : Tm 0 0} {e : Option IRTy} {v : OptDenote e}
    (hrel : ExtRel S A t e v) : ExtRel S B t e v :=
  let ⟨sh, hsh⟩ := hrel; ⟨sh, ExtRelSh.conv hAB hsh⟩

/-! ### Canonical Head Eliminators for `ExtRelSh` -/

private theorem ExtRelSh.elim_sum {S : Sig} (hSig : SigWf S) {A1 A2 : Ty 0 0} {t : Tm 0 0}
    {s1 s2 : EShape} {T1 T2 : IRTy} {v : (IRTy.sum T1 T2).denote}
    (h : ExtRelSh S (.sum A1 A2) t (.sum s1 s2) (some (.sum T1 T2)) v) :
    match v with
    | .inl v1 =>
        ∃ u, CSteps S t (.inl u) ∧ TmEq S [] .nil t (.inl u) (.sum A1 A2) ∧
          match s1.toIR with
          | none => T1 = .unit ∧ HasType S [] .nil u A1
          | some T1' => ∃ h : T1' = T1, ExtRelSh S A1 u s1 (some T1') (h ▸ v1)
    | .inr v2 =>
        ∃ u, CSteps S t (.inr u) ∧ TmEq S [] .nil t (.inr u) (.sum A1 A2) ∧
          match s2.toIR with
          | none => T2 = .unit ∧ HasType S [] .nil u A2
          | some T2' => ∃ h : T2' = T2, ExtRelSh S A2 u s2 (some T2') (h ▸ v2) := by
  obtain ⟨_, B1, B2, hEq, hrest⟩ := h
  obtain ⟨h1, h2⟩ := hEq.sum_inj hSig
  cases v with
  | inl v1 =>
      obtain ⟨u, hst, heq, hu⟩ := hrest
      refine ⟨u, hst, TmEq.conv heq hEq.sym, ?_⟩
      cases hs1 : s1.toIR with
      | none => rw [hs1] at hu; exact ⟨hu.1, .conv hu.2 h1.sym⟩
      | some T1' =>
          rw [hs1] at hu
          obtain ⟨rfl, hru⟩ := hu
          exact ⟨rfl, ExtRelSh.conv h1.sym hru⟩
  | inr v2 =>
      obtain ⟨u, hst, heq, hu⟩ := hrest
      refine ⟨u, hst, TmEq.conv heq hEq.sym, ?_⟩
      cases hs2 : s2.toIR with
      | none => rw [hs2] at hu; exact ⟨hu.1, .conv hu.2 h2.sym⟩
      | some T2' =>
          rw [hs2] at hu
          obtain ⟨rfl, hru⟩ := hu
          exact ⟨rfl, ExtRelSh.conv h2.sym hru⟩

private theorem ExtRelSh.elim_list {S : Sig} {A0 : Ty 0 0} {t : Tm 0 0}
    {s : EShape} {T : IRTy} {xs : List T.denote}
    (h : ExtRelSh S (.list A0) t (.list s) (some (.list T)) xs) :
    ExtRelList S A0 (fun h x =>
      match s.toIR with
      | none => T = .unit ∧ HasType S [] .nil h A0
      | some T' => ∃ heq : T' = T, ExtRelSh S A0 h s (some T') (heq ▸ x)) t xs := by
  obtain ⟨_, B0, hEq, hlist⟩ := h
  have hAB := hEq.list_inj
  refine ExtRelList.map hEq.sym (fun hd x hp => ?_) hlist
  cases hs : s.toIR with
  | none => rw [hs] at hp; exact ⟨hp.1, .conv hp.2 hAB.sym⟩
  | some T' =>
      rw [hs] at hp
      obtain ⟨rfl, hrel⟩ := hp
      exact ⟨rfl, ExtRelSh.conv hAB.sym hrel⟩

private theorem ExtRelSh.elim_sigL {S : Sig} (hSig : SigWf S) {A1 : Ty 0 0} {A2 : Ty 0 1}
    {t : Tm 0 0} {s1 : EShape} {T : IRTy} {v : T.denote}
    (h : ExtRelSh S (.sigma A1 A2) t (.sigL s1) (some T) v) :
    ExtRelSh S A1 (.fst t) s1 (some T) v := by
  obtain ⟨_, B1, B2, hEq, hr⟩ := h
  obtain ⟨h1, _⟩ := hEq.sigma_inj hSig
  exact ExtRelSh.conv h1.sym hr

private theorem ExtRelSh.elim_sigR {S : Sig} (hSig : SigWf S) {A1 : Ty 0 0} {A2 : Ty 0 1}
    {t : Tm 0 0} {s2 : EShape} {T : IRTy} {v : T.denote}
    (h : ExtRelSh S (.sigma A1 A2) t (.sigR s2) (some T) v) :
    ExtRelSh S (A2.tsubst1 (.fst t)) (.snd t) s2 (some T) v := by
  obtain ⟨ht, B1, B2, hEq, hr⟩ := h
  obtain ⟨_, h2⟩ := hEq.sigma_inj hSig
  exact ExtRelSh.conv (h2.sym.tsubst1 .nil (.fst ht)) hr

private theorem ExtRelSh.elim_sigB {S : Sig} (hSig : SigWf S) {A1 : Ty 0 0} {A2 : Ty 0 1}
    {t : Tm 0 0} {s1 s2 : EShape} {T1 T2 : IRTy} {v : (IRTy.pair T1 T2).denote}
    (h : ExtRelSh S (.sigma A1 A2) t (.sigB s1 s2) (some (.pair T1 T2)) v) :
    ∃ t1 t2, CSteps S t (.pair t1 t2) ∧ TmEq S [] .nil t (.pair t1 t2) (.sigma A1 A2) ∧
      ExtRelSh S A1 t1 s1 (some T1) v.1 ∧
      ExtRelSh S (A2.tsubst1 t1) t2 s2 (some T2) v.2 := by
  obtain ⟨_, B1, B2, hEq, t1, t2, hst, heq, h1r, h2r⟩ := h
  obtain ⟨h1, h2⟩ := hEq.sigma_inj hSig
  have h1r' := ExtRelSh.conv h1.sym h1r
  have h2r' := ExtRelSh.conv (h2.sym.tsubst1 .nil h1r'.hasType) h2r
  exact ⟨t1, t2, hst, TmEq.conv heq hEq.sym, h1r', h2r'⟩

private theorem ExtRelSh.elim_piDrop {S : Sig} (hSig : SigWf S) {A1 : Ty 0 0} {A2 : Ty 0 1}
    {t : Tm 0 0} {s2 : EShape} {T : IRTy} {v : T.denote}
    (h : ExtRelSh S (.pi A1 A2) t (.piDrop s2) (some T) v) :
    ∀ u, HasType S [] .nil u A1 → ExtRelSh S (A2.tsubst1 u) (.app t u) s2 (some T) v := by
  obtain ⟨_, B1, B2, hEq, hr⟩ := h
  obtain ⟨h1, h2⟩ := hEq.pi_inj hSig
  intro u hu
  exact ExtRelSh.conv (h2.sym.tsubst1 .nil hu) (hr u (.conv hu h1))

private theorem ExtRelSh.elim_piKeep {S : Sig} (hSig : SigWf S) {A1 : Ty 0 0} {A2 : Ty 0 1}
    {t : Tm 0 0} {s1 s2 : EShape} {T1 T2 : IRTy} {v : (IRTy.arr T1 T2).denote}
    (h : ExtRelSh S (.pi A1 A2) t (.piKeep s1 s2) (some (.arr T1 T2)) v) :
    ∀ u x, ExtRelSh S A1 u s1 (some T1) x →
      ExtRelSh S (A2.tsubst1 u) (.app t u) s2 (some T2) (v x) := by
  obtain ⟨_, B1, B2, hEq, hr⟩ := h
  obtain ⟨h1, h2⟩ := hEq.pi_inj hSig
  intro u x hux
  exact ExtRelSh.conv (h2.sym.tsubst1 .nil hux.hasType) (hr u x (ExtRelSh.conv h1 hux))

/-- Every canonical `Rep D t h` value belongs to `ExtRelSh S D.toTy t D.toEShape (some D.toIR) h`. -/
theorem Rep.extRelSh {S : Sig} :
    ∀ {D : DataTy} {t : Tm 0 0} {h : HostTy D},
      Rep D t h → ExtRelSh S D.toTy t D.toEShape (some D.toIR) h
  | .unit, _, _, .unit =>
      ⟨.tt .nil, .refl (.unit .nil), .refl, .refl (.tt .nil)⟩
  | .bool, _, _, .bTrue =>
      ⟨.true .nil, .refl (.bool .nil), .refl, .refl (.true .nil)⟩
  | .bool, _, _, .bFalse =>
      ⟨.false .nil, .refl (.bool .nil), .refl, .refl (.false .nil)⟩
  | .nat, _, _, .zero =>
      ⟨.zero .nil, .refl (.nat .nil), .zero .refl, .refl (.zero .nil)⟩
  | .nat, _, _, .succ hr => by
      have ih := hr.extRelSh (S := S)
      exact ⟨.succ ih.1, .refl (.nat .nil), .succ .refl ih.2.2.1, .succ_cong ih.2.2.2⟩
  | .pair A B, _, _, .pair ha hb => by
      have iha := ha.extRelSh (S := S)
      have ihb := hb.extRelSh (S := S)
      have hpair := (Rep.pair ha hb).hasType (S := S)
      refine ⟨hpair, A.toTy, B.toTy, .refl (DataTy.toTy_wf (.pair A B) .nil), _, _, .refl, .refl hpair, iha, ?_⟩
      rw [Ty.tsubst1, DataTy.toTy_tsubst]; exact ihb
  | .sum A B, _, _, .inl ha => by
      have iha := ha.extRelSh (S := S)
      have hinl := (Rep.inl (B := B) ha).hasType (S := S)
      refine ⟨hinl, A.toTy, B.toTy, .refl (DataTy.toTy_wf (.sum A B) .nil), _, .refl, .refl hinl, ?_⟩
      simp only [DataTy.toEShape_toIR]
      exact ⟨trivial, iha⟩
  | .sum A B, _, _, .inr hb => by
      have ihb := hb.extRelSh (S := S)
      have hinr := (Rep.inr (A := A) hb).hasType (S := S)
      refine ⟨hinr, A.toTy, B.toTy, .refl (DataTy.toTy_wf (.sum A B) .nil), _, .refl, .refl hinr, ?_⟩
      simp only [DataTy.toEShape_toIR]
      exact ⟨trivial, ihb⟩
  | .list A, _, _, .nil =>
      ⟨.nil (A.toTy_wf .nil), A.toTy, .refl (.list (A.toTy_wf .nil)), .refl, .refl (.nil (A.toTy_wf .nil))⟩
  | .list A, _, _, .cons ha hxs => by
      have iha := ha.extRelSh (S := S)
      have ihxs := hxs.extRelSh (S := S)
      have hcons := (Rep.cons ha hxs).hasType (S := S)
      refine ⟨hcons, A.toTy, .refl (.list (A.toTy_wf .nil)), _, _, .refl, .refl hcons, ?_,
        ExtRelSh.elim_list ihxs⟩
      simp only [DataTy.toEShape_toIR]
      exact ⟨trivial, iha⟩

/-- Extract canonical `BigEval` + `TmEq` + `Rep` from `ExtRelSh` at any observable `DataTy`. -/
theorem ExtRelSh.toData {S : Sig} (hSig : SigWf S) :
    ∀ (D : DataTy) {t : Tm 0 0} {h : HostTy D},
      ExtRelSh S D.toTy t D.toEShape (some D.toIR) h →
      BigEval S D t (D.reify h) ∧ TmEq S [] .nil t (D.reify h) D.toTy ∧ Rep D (D.reify h) h
  | .unit, t, (), hr => ⟨.unit hr.2.2.1, hr.2.2.2, .unit⟩
  | .bool, t, true, hr => ⟨.bTrue hr.2.2.1, hr.2.2.2, .bTrue⟩
  | .bool, t, false, hr => ⟨.bFalse hr.2.2.1, hr.2.2.2, .bFalse⟩
  | .nat, t, n, hr => ⟨hr.2.2.1, hr.2.2.2, Rep.reifyNat n⟩
  | .pair A B, t, (a, b), hr => by
      obtain ⟨t1, t2, hst, heq, hr1, hr2⟩ := ExtRelSh.elim_sigB hSig hr
      rw [Ty.tsubst1, DataTy.toTy_tsubst] at hr2
      obtain ⟨hb1, heq1, hrep1⟩ := ExtRelSh.toData hSig A hr1
      obtain ⟨hb2, heq2, hrep2⟩ := ExtRelSh.toData hSig B hr2
      have hA := A.toTy_wf (S := S) (d := 0) (n := 0) (Φ := []) .nil
      have hB := B.toTy_wf (S := S) (d := 0) (n := 1) (Φ := []) (.snoc .nil hA)
      have heq2' : TmEq S [] .nil t2 (B.reify b) (B.toTy.tsubst1 t1) := by
        rw [Ty.tsubst1, DataTy.toTy_tsubst]; exact heq2
      exact ⟨.pair hst hb1 hb2, heq.trans (.pair_cong hA hB heq1 heq2'), .pair hrep1 hrep2⟩
  | .sum A B, t, .inl a, hr => by
      obtain ⟨u, hst, heq, hu⟩ := ExtRelSh.elim_sum hSig hr
      simp only [DataTy.toEShape_toIR] at hu
      obtain ⟨_, hru⟩ := hu
      obtain ⟨hbu, hequ, hrepu⟩ := ExtRelSh.toData hSig A hru
      exact ⟨.inl hst hbu, heq.trans (.inl_cong (A.toTy_wf .nil) (B.toTy_wf .nil) hequ), .inl hrepu⟩
  | .sum A B, t, .inr b, hr => by
      obtain ⟨u, hst, heq, hu⟩ := ExtRelSh.elim_sum hSig hr
      simp only [DataTy.toEShape_toIR] at hu
      obtain ⟨_, hru⟩ := hu
      obtain ⟨hbu, hequ, hrepu⟩ := ExtRelSh.toData hSig B hru
      exact ⟨.inr hst hbu, heq.trans (.inr_cong (A.toTy_wf .nil) (B.toTy_wf .nil) hequ), .inr hrepu⟩
  | .list A, t, xs, hr => by
      have hlist := ExtRelSh.elim_list hr
      have aux : ∀ (ys : List (HostTy A)) (w : Tm 0 0),
          ExtRelList S A.toTy (fun h x =>
            match A.toEShape.toIR with
            | none => A.toIR = .unit ∧ HasType S [] .nil h A.toTy
            | some T' => ∃ heq : T' = A.toIR, ExtRelSh S A.toTy h A.toEShape (some T') (heq ▸ x)) w ys →
          BigEval S (.list A) w (reifyList A.reify ys) ∧
          TmEq S [] .nil w (reifyList A.reify ys) (.list A.toTy) ∧
          Rep (.list A) (reifyList A.reify ys) ys := by
        intro ys
        induction ys with
        | nil =>
            intro w ⟨hst, heq⟩
            exact ⟨.nil hst, heq, .nil⟩
        | cons y yr ih =>
            intro w ⟨hd, tl, hst, heq, hhd, htl⟩
            simp only [DataTy.toEShape_toIR] at hhd
            obtain ⟨_, hrhd⟩ := hhd
            obtain ⟨hbhd, heqhd, hrephd⟩ := ExtRelSh.toData hSig A hrhd
            obtain ⟨hbtl, heqtl, hreptl⟩ := ih tl htl
            exact ⟨.cons hst hbhd hbtl, heq.trans (.cons_cong heqhd heqtl), .cons hrephd hreptl⟩
      exact aux xs t hlist

/-! ### Stage 1 `com`/`fhcom` Refutable-Tube (`coe`) Elimination Theorems -/

private theorem dsub_lift_single_comp_wk1 (r : Dim 0) :
    DSub.comp (DSub.lift (DSub.single r)) (DSub.wk1 (d := 0)) = DSub.id := by
  funext i
  refine Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem fhcom_nat_extRelSh {S : Sig} (hSig : SigWf S) {r r' : Dim 0} {φ : Cof 0}
    (href : isRefutable0 φ = true) :
    ∀ {k : Nat} {t : Tm 1 0} {b : Tm 0 0},
      HasType S [φ.dshift] .nil t .nat →
      ExtRelSh S .nat b .nat (some .nat) k →
      ExtRelSh S .nat (.fhcom .nat r r' φ t b) .nat (some .nat) k
  | 0, t, b, ht, hrel => by
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      obtain ⟨hb, _, hbig, hbeq⟩ := hrel
      cases hbig with
      | zero hst =>
          have hcap : TmEq S [φ] .nil (t.dsubst1 r) b .nat :=
            .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r) (hb.faceCons _)
          have hfhTy : HasType S [] .nil (.fhcom .nat r r' φ t b) .nat :=
            .fhcom rfl (.nat .nil) ht hb hcap
          have hfhSt : CSteps S (.fhcom .nat r r' φ t b) .zero :=
            (CSteps.fhcom_cap hst).trans (.single (.fhcom_zero href))
          have hfhEq : TmEq S [] .nil (.fhcom .nat r r' φ t b) .zero .nat :=
            TmEq.fhcom_zero ht hb (.absurd hbotD ht (.zero .nil)) hbeq
          exact ⟨hfhTy, .refl (.nat .nil), .zero hfhSt, hfhEq⟩
  | k + 1, t, b, ht, hrel => by
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      obtain ⟨hb, _, hbig, hbeq⟩ := hrel
      cases hbig with
      | @succ _ u _ hst hbu =>
          obtain ⟨hbst, htsucc⟩ := hst.preserves hSig hb
          obtain ⟨hu, _⟩ := htsucc.inv_succ hSig
          have hueq := hbu.tmEq_nat hSig hu
          have hcap : TmEq S [φ] .nil (t.dsubst1 r) b .nat :=
            .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r) (hb.faceCons _)
          have hfhTy : HasType S [] .nil (.fhcom .nat r r' φ t b) .nat :=
            .fhcom rfl (.nat .nil) ht hb hcap
          have hAbortTy : HasType S [φ.dshift] .nil .abort .nat := .abort hbotD (.nat .nil)
          have hSubRel := fhcom_nat_extRelSh hSig (r := r) (r' := r') href (k := k) hAbortTy
            ⟨hu, .refl (.nat .nil), hbu, hueq⟩
          have hfhSt : CSteps S (.fhcom .nat r r' φ t b) (.succ (.fhcom .nat r r' φ .abort u)) :=
            (CSteps.fhcom_cap hst).trans (.single (.fhcom_succ href))
          have htEq : TmEq S [φ.dshift] .nil t (.succ .abort) .nat :=
            .absurd hbotD ht (.succ hAbortTy)
          have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u .nat :=
            .absurd hbot (.abort hbot (.nat .nil)) (hu.faceCons _)
          have hfhEq1 : TmEq S [] .nil (.fhcom .nat r r' φ t b)
              (.succ (.fhcom .nat r r' φ .abort u)) .nat :=
            TmEq.fhcom_succ ht hAbortTy htEq hb hu hbst hcap hcap0
          exact ⟨hfhTy, .refl (.nat .nil), .succ hfhSt hSubRel.2.2.1, hfhEq1.trans (.succ_cong hSubRel.2.2.2)⟩

private def shSize : EShape → Nat
  | .erased => 0
  | .unit | .bool | .nat => 1
  | .sum s1 s2 => shSize s1 + shSize s2 + 1
  | .list s => shSize s + 1
  | .sigL s1 => shSize s1 + 1
  | .sigR s2 => shSize s2 + 1
  | .sigB s1 s2 => shSize s1 + shSize s2 + 1
  | .piDrop s2 => shSize s2 + 1
  | .piKeep s1 s2 => shSize s1 + shSize s2 + 1

private theorem shSize_eq_zero {sh : EShape} (h : shSize sh = 0) : sh = .erased := by
  cases sh <;> first | rfl | (simp [shSize] at h)

private theorem com_refutable_extRelSh_aux {S : Sig} (hSig : SigWf S) :
    ∀ (k : Nat) {A : Ty 1 0}, shSize (eraseShape A) ≤ k → A.isF2Skeleton = true →
      ∀ {r r' : Dim 0} {φ : Cof 0}, isRefutable0 φ = true →
      ∀ {t : Tm 1 0} {b : Tm 0 0} {e : Option IRTy} {v : OptDenote e},
        TyWf S [] .nil A →
        HasType S [φ.dshift] .nil t A →
        ExtRelSh S (A.dsubst1 r) b (eraseShape A) e v →
        ExtRelSh S (A.dsubst1 r') (.com A r r' φ t b) (eraseShape A) e v
  | 0, A, hle, _, r, r', φ, href, t, b, e, v, hA, ht, hrel => by
      have hsh : eraseShape A = .erased := shSize_eq_zero (Nat.eq_zero_of_le_zero hle)
      rw [hsh] at hrel ⊢
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hb : HasType S [] .nil b (A.dsubst1 r) := hrel.hasType
      have hcap : TmEq S [φ] .nil (t.dsubst1 r) b (A.dsubst1 r) :=
        .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r) (hb.faceCons _)
      cases e with
      | none => exact .com hA ht hb hcap
      | some _ => exact False.elim hrel
  | k + 1, A, hle, hf2, r, r', φ, href, t, b, e, v, hA, ht, hrel => by
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have hb : HasType S [] .nil b (A.dsubst1 r) := hrel.hasType
      have hcap : TmEq S [φ] .nil (t.dsubst1 r) b (A.dsubst1 r) :=
        .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r) (hb.faceCons _)
      have hcomTy : HasType S [] .nil (.com A r r' φ t b) (A.dsubst1 r') :=
        .com hA ht hb hcap
      cases A with
      | u _ | el _ | glue _ _ _ _ | s1 | susp _ | trunc _ => simp [Ty.isF2Skeleton] at hf2
      | empty | pathP _ _ _ =>
          cases e with
          | none => exact hcomTy
          | some _ => exact False.elim hrel
      | list A1 =>
          have hA1 := hA.inv_list
          have hle1 : shSize (eraseShape A1) ≤ k := by simp [eraseShape, shSize] at hle; omega
          cases e with
          | none => exact False.elim hrel
          | some T =>
              cases T with
              | list T0 =>
                  have hlist := ExtRelSh.elim_list (A0 := A1.dsubst1 r) hrel
                  refine ⟨hcomTy, A1.dsubst1 r', .refl (.list (hA1.dsubst1 r')), ?_⟩
                  have aux : ∀ (ys : List T0.denote) (t0 : Tm 1 0) (b0 : Tm 0 0),
                      HasType S [φ.dshift] .nil t0 (.list A1) →
                      HasType S [] .nil b0 (.list (A1.dsubst1 r)) →
                      ExtRelList S (A1.dsubst1 r) (fun h x =>
                        match (eraseShape A1).toIR with
                        | none => T0 = .unit ∧ HasType S [] .nil h (A1.dsubst1 r)
                        | some T' => ∃ heq : T' = T0, ExtRelSh S (A1.dsubst1 r) h (eraseShape A1) (some T') (heq ▸ x)) b0 ys →
                      ExtRelList S (A1.dsubst1 r') (fun h x =>
                        match (eraseShape A1).toIR with
                        | none => T0 = .unit ∧ HasType S [] .nil h (A1.dsubst1 r')
                        | some T' => ∃ heq : T' = T0, ExtRelSh S (A1.dsubst1 r') h (eraseShape A1) (some T') (heq ▸ x))
                        (.com (.list A1) r r' φ t0 b0) ys := by
                    intro ys
                    induction ys with
                    | nil =>
                        intro t0 b0 ht0 hb0 ⟨hst, heq⟩
                        have htEq : TmEq S [φ.dshift] .nil t0 .nil (.list A1) :=
                          .absurd hbotD ht0 (.nil (hA1.faceCons _))
                        exact ⟨(CSteps.com_cap hst).trans (.single (.com_list_nil href)),
                          TmEq.com_list_nil hA1 ht0 htEq hb0 heq⟩
                    | cons y yr ih =>
                        intro t0 b0 ht0 hb0 ⟨bh, bt, hst, heq, hhd, htl⟩
                        have hcap0 : TmEq S [φ] .nil (t0.dsubst1 r) b0 (.list (A1.dsubst1 r)) :=
                          .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht0 r) (hb0.faceCons _)
                        have hConsTy := (heq.hasTypes hSig).2
                        obtain ⟨_, _, hbh0, hbt0, hLEq⟩ := hConsTy.inv_cons hSig
                        have hbh : HasType S [] .nil bh (A1.dsubst1 r) := .conv hbh0 hLEq.list_inj
                        have hbt : HasType S [] .nil bt (.list (A1.dsubst1 r)) := .conv hbt0 hLEq
                        have hAbortH : HasType S [φ.dshift] .nil .abort A1 := .abort hbotD (hA1.faceCons _)
                        have hAbortT : HasType S [φ.dshift] .nil .abort (.list A1) :=
                          .abort hbotD (.list (hA1.faceCons _))
                        have htEq : TmEq S [φ.dshift] .nil t0 (.cons .abort .abort) (.list A1) :=
                          .absurd hbotD ht0 (.cons hAbortH hAbortT)
                        have hcapH : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bh (A1.dsubst1 r) :=
                          .absurd hbot (.abort hbot ((hA1.dsubst1 r).faceCons _)) (hbh.faceCons _)
                        have hcapT : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bt (.list (A1.dsubst1 r)) :=
                          .absurd hbot (.abort hbot (.list ((hA1.dsubst1 r).faceCons _))) (hbt.faceCons _)
                        refine ⟨.com A1 r r' φ .abort bh, .com (.list A1) r r' φ .abort bt,
                          (CSteps.com_cap hst).trans (.single (.com_list_cons href)),
                          TmEq.com_list_cons hA1 ht0 hAbortH hAbortT htEq hb0 hbh hbt heq hcap0 hcapH hcapT,
                          ?_, ih .abort bt hAbortT hbt htl⟩
                        cases he1 : (eraseShape A1).toIR with
                        | none =>
                            rw [he1] at hhd
                            exact ⟨hhd.1, .com hA1 hAbortH hhd.2 hcapH⟩
                        | some T' =>
                            rw [he1] at hhd
                            obtain ⟨rfl, hru⟩ := hhd
                            exact ⟨rfl, com_refutable_extRelSh_aux hSig k hle1 hf2 href hA1 hAbortH hru⟩
                  exact aux v t b ht hb hlist
              | _ => exact False.elim hrel
      | unit =>
          cases e with
          | none => exact False.elim hrel
          | some T =>
              cases T with
              | unit =>
                  cases v
                  exact ⟨hcomTy, .refl (.unit .nil), .single .com_unit, TmEq.com_unit ht hb hcap⟩
              | _ => exact False.elim hrel
      | bool =>
          cases e with
          | none => exact False.elim hrel
          | some T =>
              cases T with
              | bool =>
                  obtain ⟨_, _, hst, heq⟩ := hrel
                  have hcomFh : CStep S (.com .bool r r' φ t b) (.fhcom .bool r r' φ t b) :=
                    .com_fhcom (A := .bool) rfl
                  have hcomFhEq : TmEq S [] .nil (.com .bool r r' φ t b) (.fhcom .bool r r' φ t b) .bool :=
                    TmEq.com_fhcom (A := .bool) rfl (.bool .nil) ht hb hcap
                  cases v with
                  | true =>
                      have hfhSt : CSteps S (.com .bool r r' φ t b) .true :=
                        .step hcomFh ((CSteps.fhcom_cap hst).trans (.single (.fhcom_true href)))
                      have hfhEq : TmEq S [] .nil (.fhcom .bool r r' φ t b) .true .bool :=
                        TmEq.fhcom_true ht hb (.absurd hbotD ht (.true .nil)) heq
                      exact ⟨hcomTy, .refl (.bool .nil), hfhSt, hcomFhEq.trans hfhEq⟩
                  | false =>
                      have hfhSt : CSteps S (.com .bool r r' φ t b) .false :=
                        .step hcomFh ((CSteps.fhcom_cap hst).trans (.single (.fhcom_false href)))
                      have hfhEq : TmEq S [] .nil (.fhcom .bool r r' φ t b) .false .bool :=
                        TmEq.fhcom_false ht hb (.absurd hbotD ht (.false .nil)) heq
                      exact ⟨hcomTy, .refl (.bool .nil), hfhSt, hcomFhEq.trans hfhEq⟩
              | _ => exact False.elim hrel
      | nat =>
          cases e with
          | none => exact False.elim hrel
          | some T =>
              cases T with
              | nat =>
                  have hfhRel := fhcom_nat_extRelSh hSig href (r := r) (r' := r') ht hrel
                  have hcomFh : CStep S (.com .nat r r' φ t b) (.fhcom .nat r r' φ t b) :=
                    .com_fhcom (A := .nat) rfl
                  have hcomFhEq : TmEq S [] .nil (.com .nat r r' φ t b) (.fhcom .nat r r' φ t b) .nat :=
                    TmEq.com_fhcom (A := .nat) rfl (.nat .nil) ht hb hcap
                  exact ExtRelSh.expand hSig hcomTy (.single hcomFh) hcomFhEq hfhRel
              | _ => exact False.elim hrel
      | sum A1 A2 =>
          simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
          obtain ⟨hf2_1, hf2_2⟩ := hf2
          obtain ⟨hA1, hA2⟩ := tyWf_inv_sum hA
          have hle1 : shSize (eraseShape A1) ≤ k := by simp [eraseShape, shSize] at hle; omega
          have hle2 : shSize (eraseShape A2) ≤ k := by simp [eraseShape, shSize] at hle; omega
          cases e with
          | none => exact False.elim hrel
          | some T =>
              cases T with
              | sum T1 T2 =>
                  have hsum := ExtRelSh.elim_sum hSig (A1 := A1.dsubst1 r) (A2 := A2.dsubst1 r) hrel
                  refine ⟨hcomTy, A1.dsubst1 r', A2.dsubst1 r',
                    .refl (.sum (hA1.dsubst1 r') (hA2.dsubst1 r')), ?_⟩
                  cases v with
                  | inl v1 =>
                      obtain ⟨u, hst, heq, hu⟩ := hsum
                      have hAbort1 : HasType S [φ.dshift] .nil .abort A1 := .abort hbotD (hA1.faceCons _)
                      have htEq : TmEq S [φ.dshift] .nil t (.inl .abort) (.sum A1 A2) :=
                        .absurd hbotD ht (.inl (hA1.faceCons _) (hA2.faceCons _) hAbort1)
                      have hStepAll : CSteps S (.com (.sum A1 A2) r r' φ t b) (.inl (.com A1 r r' φ .abort u)) :=
                        (CSteps.com_cap hst).trans (.single (.com_sum_inl href))
                      have huTy : HasType S [] .nil u (A1.dsubst1 r) := by
                        have hInlTy := (heq.hasTypes hSig).2
                        obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hInlTy.inv_inl hSig
                        exact .conv hu0 (hSumEq.sum_inj hSig).1
                      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u (A1.dsubst1 r) :=
                        .absurd hbot (.abort hbot ((hA1.dsubst1 r).faceCons _)) (huTy.faceCons _)
                      have hEqAll : TmEq S [] .nil (.com (.sum A1 A2) r r' φ t b)
                          (.inl (.com A1 r r' φ .abort u)) (.sum (A1.dsubst1 r') (A2.dsubst1 r')) :=
                        TmEq.com_sum_inl hA1 hA2 ht hAbort1 htEq hb huTy heq hcap hcap0
                      refine ⟨.com A1 r r' φ .abort u, hStepAll, hEqAll, ?_⟩
                      cases he1 : (eraseShape A1).toIR with
                      | none =>
                          rw [he1] at hu
                          exact ⟨hu.1, .com hA1 hAbort1 hu.2 hcap0⟩
                      | some T1' =>
                          rw [he1] at hu
                          obtain ⟨rfl, hru⟩ := hu
                          exact ⟨rfl, com_refutable_extRelSh_aux hSig k hle1 hf2_1 href hA1 hAbort1 hru⟩
                  | inr v2 =>
                      obtain ⟨u, hst, heq, hu⟩ := hsum
                      have hAbort2 : HasType S [φ.dshift] .nil .abort A2 := .abort hbotD (hA2.faceCons _)
                      have htEq : TmEq S [φ.dshift] .nil t (.inr .abort) (.sum A1 A2) :=
                        .absurd hbotD ht (.inr (hA1.faceCons _) (hA2.faceCons _) hAbort2)
                      have hStepAll : CSteps S (.com (.sum A1 A2) r r' φ t b) (.inr (.com A2 r r' φ .abort u)) :=
                        (CSteps.com_cap hst).trans (.single (.com_sum_inr href))
                      have huTy : HasType S [] .nil u (A2.dsubst1 r) := by
                        have hInrTy := (heq.hasTypes hSig).2
                        obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hInrTy.inv_inr hSig
                        exact .conv hu0 (hSumEq.sum_inj hSig).2
                      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u (A2.dsubst1 r) :=
                        .absurd hbot (.abort hbot ((hA2.dsubst1 r).faceCons _)) (huTy.faceCons _)
                      have hEqAll : TmEq S [] .nil (.com (.sum A1 A2) r r' φ t b)
                          (.inr (.com A2 r r' φ .abort u)) (.sum (A1.dsubst1 r') (A2.dsubst1 r')) :=
                        TmEq.com_sum_inr hA1 hA2 ht hAbort2 htEq hb huTy heq hcap hcap0
                      refine ⟨.com A2 r r' φ .abort u, hStepAll, hEqAll, ?_⟩
                      cases he2 : (eraseShape A2).toIR with
                      | none =>
                          rw [he2] at hu
                          exact ⟨hu.1, .com hA2 hAbort2 hu.2 hcap0⟩
                      | some T2' =>
                          rw [he2] at hu
                          obtain ⟨rfl, hru⟩ := hu
                          exact ⟨rfl, com_refutable_extRelSh_aux hSig k hle2 hf2_2 href hA2 hAbort2 hru⟩
              | _ => exact False.elim hrel
      | sigma A1 A2 =>
          simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
          obtain ⟨hf2_1, hf2_2⟩ := hf2
          obtain ⟨hA1, hA2⟩ := tyWf_inv_sigma hA
          have hEqSig : TmEq S [] .nil (.com (.sigma A1 A2) r r' φ t b)
              (comSigmaReduct A1 A2 r r' φ t b) (.sigma (A1.dsubst1 r') (A2.dsubst1 r')) :=
            TmEq.com_sigma hA1 hA2 ht hb hcap
          have hRedTy := (hEqSig.hasTypes hSig).2
          unfold comSigmaReduct at hEqSig hRedTy
          dsimp only at hEqSig hRedTy
          let fstFill : Tm 1 0 :=
            .com (A1.dsubst DSub.wk1) r.dshift (.var 0) φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst b.dshift)
          let p1 : Tm 0 0 := .com A1 r r' φ (.fst t) (.fst b)
          let p2 : Tm 0 0 := .com (A2.tsubst1 fstFill) r r' φ (.snd t) (.snd b)
          obtain ⟨_, _, _, _, hp1_0, hp2_0, hPairEq⟩ := hRedTy.inv_pair hSig
          obtain ⟨hP1Ty, hP2Ty⟩ := hPairEq.sigma_inj hSig
          have hp1 : HasType S [] .nil p1 (A1.dsubst1 r') := .conv hp1_0 hP1Ty
          have hp2 : HasType S [] .nil p2 ((A2.dsubst1 r').tsubst1 p1) :=
            .conv hp2_0 (hP2Ty.tsubst1 .nil hp1_0)
          obtain ⟨hA2Fill, hSndT, _, _, hA2Fill_r'⟩ := hp2.inv_com hSig
          have hFstFill_r : fstFill.dsubst1 r = .com A1 r r φ (.fst t) (.fst b) := by
            simp only [fstFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
              dsub_lift_single_comp_wk1, Ty.dsubst_id, Tm.dsubst_id,
              Dim.dshift, DSub.single_shift, Cof.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero]
            cases r with
            | zero | one => rfl
            | var i => exact Fin.elim0 i
          have hFstFillEq_r : TmEq S [] .nil (fstFill.dsubst1 r) (.fst b) (A1.dsubst1 r) := by
            rw [hFstFill_r]
            exact TmEq.com_refl (.refl r) hA1 (.fst ht) (.fst hb) (.fst_cong hcap)
          have hA2r : TyWf S [] (.snoc .nil (A1.dsubst1 r)) (A2.dsubst1 r) :=
            hA2.dsubst (DSub.single r)
          have hA2Fill_r_eq : TyEq S [] .nil ((A2.dsubst1 r).tsubst1 (.fst b))
              ((A2.tsubst1 fstFill).dsubst1 r) := by
            simp only [Ty.dsubst1]
            rw [Ty.tsubst1_dsubst]
            exact TyEq.tsubst1_cong .nil hA2r (.fst hb) hFstFillEq_r.sym
          have hf2_fill : (A2.tsubst1 fstFill).isF2Skeleton = true := by
            rw [Ty.tsubst1, isF2Skeleton_tsubst]; exact hf2_2
          have hA1r' : TyWf S [] .nil (A1.dsubst1 r') := hA1.dsubst (DSub.single r')
          have hA2r' : TyWf S [] (.snoc .nil (A1.dsubst1 r')) (A2.dsubst1 r') :=
            hA2.dsubst (DSub.single r')
          have hshFill : eraseShape (A2.tsubst1 fstFill) = eraseShape A2 := eraseShape_tsubst1 A2 fstFill
          have hSigWf' : TyWf S [] .nil (.sigma (A1.dsubst1 r') (A2.dsubst1 r')) := .sigma hA1r' hA2r'
          cases he1 : eraseTyOpt A1 with
          | none =>
              cases he2 : eraseTyOpt A2 with
              | none =>
                  have hSh := eraseShape_sigma_nn he1 he2
                  rw [hSh] at hrel ⊢
                  cases e with
                  | none => exact hcomTy
                  | some _ => exact False.elim hrel
              | some T2' =>
                  have hSh := eraseShape_sigma_ns he1 he2
                  rw [hSh] at hle hrel ⊢
                  cases e with
                  | none => exact False.elim hrel
                  | some T =>
                      have hle2 : shSize (eraseShape (A2.tsubst1 fstFill)) ≤ k := by
                        rw [hshFill]; simp [shSize] at hle; omega
                      have hr2 := ExtRelSh.elim_sigR hSig (A1 := A1.dsubst1 r) (A2 := A2.dsubst1 r) hrel
                      have hp2Rel0 := com_refutable_extRelSh_aux hSig k hle2 hf2_fill (r' := r') href hA2Fill hSndT
                        (by rw [hshFill]; exact ExtRelSh.conv hA2Fill_r_eq hr2)
                      rw [hshFill] at hp2Rel0
                      have hp2Rel := ExtRelSh.conv hA2Fill_r' hp2Rel0
                      have hFstComEq : TmEq S [] .nil (.fst (.com (.sigma A1 A2) r r' φ t b)) p1 (A1.dsubst1 r') :=
                        (TmEq.fst_cong hEqSig).trans (TmEq.sigma_fst_beta hA1r' hA2r' hp1 hp2)
                      have hSndTyEq : TyEq S [] .nil ((A2.dsubst1 r').tsubst1 p1)
                          ((A2.dsubst1 r').tsubst1 (.fst (.com (.sigma A1 A2) r r' φ t b))) :=
                        (TyEq.tsubst1_cong .nil hA2r' (.fst hcomTy) hFstComEq).sym
                      have hSndSt : CSteps S (.snd (.com (.sigma A1 A2) r r' φ t b)) p2 :=
                        (CSteps.snd (.single .com_sigma)).trans (.single .sigma_snd)
                      have hSndEq : TmEq S [] .nil (.snd (.com (.sigma A1 A2) r r' φ t b)) p2
                          ((A2.dsubst1 r').tsubst1 (.fst (.com (.sigma A1 A2) r r' φ t b))) :=
                        (TmEq.snd_cong hEqSig).trans
                          ((TmEq.sigma_snd_beta hA1r' hA2r' hp1 hp2).conv
                            ((TyEq.tsubst1_cong .nil hA2r' (.fst (.pair hA1r' hA2r' hp1 hp2))
                              (TmEq.sigma_fst_beta hA1r' hA2r' hp1 hp2)).sym.trans
                                (TyEq.tsubst1_cong .nil hA2r' (.fst hcomTy) (.fst_cong hEqSig)).sym))
                      exact ⟨hcomTy, A1.dsubst1 r', A2.dsubst1 r', .refl hSigWf',
                        ExtRelSh.expand hSig (.snd hcomTy) hSndSt hSndEq (ExtRelSh.conv hSndTyEq hp2Rel)⟩
          | some T1' =>
              cases he2 : eraseTyOpt A2 with
              | none =>
                  have hSh := eraseShape_sigma_sn he1 he2
                  rw [hSh] at hle hrel ⊢
                  cases e with
                  | none => exact False.elim hrel
                  | some T =>
                      have hle1 : shSize (eraseShape A1) ≤ k := by simp [shSize] at hle; omega
                      have hr1 := ExtRelSh.elim_sigL hSig (A1 := A1.dsubst1 r) (A2 := A2.dsubst1 r) hrel
                      have hp1Rel := com_refutable_extRelSh_aux hSig k hle1 hf2_1 (r' := r') href hA1 (.fst ht) hr1
                      have hFstSt : CSteps S (.fst (.com (.sigma A1 A2) r r' φ t b)) p1 :=
                        (CSteps.fst (.single .com_sigma)).trans (.single .sigma_fst)
                      have hFstEq : TmEq S [] .nil (.fst (.com (.sigma A1 A2) r r' φ t b)) p1 (A1.dsubst1 r') :=
                        (TmEq.fst_cong hEqSig).trans (TmEq.sigma_fst_beta hA1r' hA2r' hp1 hp2)
                      exact ⟨hcomTy, A1.dsubst1 r', A2.dsubst1 r', .refl hSigWf',
                        ExtRelSh.expand hSig (.fst hcomTy) hFstSt hFstEq hp1Rel⟩
              | some T2' =>
                  have hSh := eraseShape_sigma_ss he1 he2
                  rw [hSh] at hle hrel ⊢
                  cases e with
                  | none => exact False.elim hrel
                  | some T =>
                      cases T with
                      | pair T1 T2 =>
                          have hle1 : shSize (eraseShape A1) ≤ k := by simp [shSize] at hle; omega
                          have hle2 : shSize (eraseShape (A2.tsubst1 fstFill)) ≤ k := by
                            rw [hshFill]; simp [shSize] at hle; omega
                          obtain ⟨t1, t2, hst, heq, hr1, hr2⟩ :=
                            ExtRelSh.elim_sigB hSig (A1 := A1.dsubst1 r) (A2 := A2.dsubst1 r) hrel
                          have hA1r : TyWf S [] .nil (A1.dsubst1 r) := hA1.dsubst (DSub.single r)
                          have hFstSt_b : CSteps S (.fst b) t1 := (CSteps.fst hst).trans (.single .sigma_fst)
                          have hFstEq_b : TmEq S [] .nil (.fst b) t1 (A1.dsubst1 r) :=
                            (TmEq.fst_cong heq).trans (TmEq.sigma_fst_beta hA1r hA2r hr1.hasType hr2.hasType)
                          have hFstRel_b := ExtRelSh.expand hSig (.fst hb) hFstSt_b hFstEq_b hr1
                          have hSndSt_b : CSteps S (.snd b) t2 := (CSteps.snd hst).trans (.single .sigma_snd)
                          have hTyConv_b1 :=
                            (TyEq.tsubst1_cong .nil hA2r (.fst (.pair hA1r hA2r hr1.hasType hr2.hasType))
                              (TmEq.sigma_fst_beta hA1r hA2r hr1.hasType hr2.hasType)).sym
                          have hTyConv_b2 := (TyEq.tsubst1_cong .nil hA2r (.fst hb) (.fst_cong heq)).sym
                          have hSndEq_b : TmEq S [] .nil (.snd b) t2 ((A2.dsubst1 r).tsubst1 (.fst b)) :=
                            (TmEq.snd_cong heq).trans
                              (((TmEq.sigma_snd_beta hA1r hA2r hr1.hasType hr2.hasType).conv hTyConv_b1).conv hTyConv_b2)
                          have hSndRel_b := ExtRelSh.expand hSig (.snd hb) hSndSt_b hSndEq_b
                            (ExtRelSh.conv (hTyConv_b1.trans hTyConv_b2) hr2)
                          have hp1Rel := com_refutable_extRelSh_aux hSig k hle1 hf2_1 (r' := r') href hA1 (.fst ht) hFstRel_b
                          have hp2Rel0 := com_refutable_extRelSh_aux hSig k hle2 hf2_fill (r' := r') href hA2Fill hSndT
                            (by rw [hshFill]; exact ExtRelSh.conv hA2Fill_r_eq hSndRel_b)
                          rw [hshFill] at hp2Rel0
                          have hp2Rel := ExtRelSh.conv hA2Fill_r' hp2Rel0
                          exact ⟨hcomTy, A1.dsubst1 r', A2.dsubst1 r', .refl hSigWf',
                            p1, p2, .single .com_sigma, hEqSig, hp1Rel, hp2Rel⟩
                      | _ => exact False.elim hrel
      | pi A1 A2 =>
          simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
          obtain ⟨hf2_1, hf2_2⟩ := hf2
          obtain ⟨hA1, hA2⟩ := tyWf_inv_pi hA
          have hEqPi : TmEq S [] .nil (.com (.pi A1 A2) r r' φ t b)
              (comPiReduct A1 A2 r r' φ t b) (.pi (A1.dsubst1 r') (A2.dsubst1 r')) :=
            TmEq.com_pi hA1 hA2 ht hb hcap
          have hRedTy := (hEqPi.hasTypes hSig).2
          unfold comPiReduct at hEqPi hRedTy
          dsimp only at hEqPi hRedTy
          let back : Tm 1 1 := Tm.coe (A1.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)
          let backAtR : Tm 0 1 := Tm.coe A1.tshift r' r (.var 0)
          let B' : Ty 1 1 := A2.tsubst (TSub.replace0 back)
          let tube : Tm 1 1 := .app t.tshift back
          let cap : Tm 0 1 := .app b.tshift backAtR
          obtain ⟨B0, _, hBody0, hPiEq⟩ := hRedTy.inv_lam hSig
          obtain ⟨_, hB0Eq⟩ := hPiEq.pi_inj hSig
          have hBody : HasType S [] (.snoc .nil (A1.dsubst1 r'))
              (.com B' r r' φ tube cap) (A2.dsubst1 r') := .conv hBody0 hB0Eq
          have hPiWf' : TyWf S [] .nil (.pi (A1.dsubst1 r') (A2.dsubst1 r')) :=
            .pi (hA1.dsubst (DSub.single r')) (hA2.dsubst (DSub.single r'))
          have hStepApp : ∀ {u : Tm 0 0} {T2 : IRTy} {v2 : T2.denote},
              shSize (eraseShape A2) ≤ k →
              ∀ (hu : HasType S [] .nil u (A1.dsubst1 r')),
              ExtRelSh S ((A2.dsubst1 r).tsubst1 (Tm.coe A1 r' r u))
                (.app b (Tm.coe A1 r' r u)) (eraseShape A2) (some T2) v2 →
              ExtRelSh S ((A2.dsubst1 r').tsubst1 u)
                (.app (.com (.pi A1 A2) r r' φ t b) u) (eraseShape A2) (some T2) v2 := by
            intro u T2 v2 hle2 hu hAppBRel
            have hSubBody : HasType S [] .nil ((Tm.com B' r r' φ tube cap).tsubst1 u)
                ((A2.dsubst1 r').tsubst1 u) := hBody.tsubst1 .nil hu
            simp only [Tm.tsubst1, Tm.tsubst] at hSubBody
            obtain ⟨hBuWf, hTubeU, _, _, hBuR'⟩ := hSubBody.inv_com hSig
            have hCapU_eq : cap.tsubst (TSub.single u) = .app b (Tm.coe A1 r' r u) := by
              simp only [cap, backAtR, Tm.coe, Tm.tsubst, Tm.tshift, Tm.tsubst_tren,
                Ty.tshift, Ty.tsubst_tren, TSub.single, Fin.cases_zero]
              have h1 : (fun x : Fin 0 => Fin.cases u Tm.var (TRen.shift x)) = TSub.id :=
                funext (fun i => Fin.elim0 i)
              have h2 : (fun x : Fin 0 => (TSub.single u).dshift (TRen.shift x)) = TSub.id :=
                funext (fun i => Fin.elim0 i)
              rw [h1, h2, Tm.tsubst_id, Ty.tsubst_id]
            have hBu_r_eq : (B'.tsubst (TSub.dshift (TSub.single u))).dsubst1 r =
                (A2.dsubst1 r).tsubst1 (Tm.coe A1 r' r u) := by
              simp only [B', Ty.tsubst_comp, Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.tsubst1]
              congr 1; funext x
              refine Fin.cases ?_ (fun j => Fin.elim0 j) x
              simp only [TSub.dsubst, TSub.comp, TSub.replace0, TSub.dshift, TSub.single,
                Fin.cases_zero, back, Tm.coe, Tm.tsubst, Tm.dsubst, Tm.dsubst_comp,
                Ty.tshift, Dim.dshift, DSub.single_shift,
                Dim.subst, DSub.single, Cof.dsubst, Tm.dsubst_id]
              have hA1sub : (Ty.dsubst (DSub.single r).lift
                  (Ty.tsubst (TSub.dsubst DSub.shift (TSub.dsubst DSub.shift (TSub.single u)))
                    (Ty.dsubst DSub.wk1 (Ty.tren TRen.shift A1)))) = A1 := by
                rw [Ty.dsubst_tren_comm, Ty.tsubst_tren]
                have h0 : (fun y : Fin 0 =>
                    TSub.dsubst DSub.shift (TSub.dsubst DSub.shift (TSub.single u)) (TRen.shift y)) = TSub.id :=
                  funext (fun i => Fin.elim0 i)
                rw [h0, Ty.tsubst_id, Ty.dsubst_comp, dsub_lift_single_comp_wk1, Ty.dsubst_id]
              rw [hA1sub]
              cases r' with
              | zero | one => rfl
              | var i => exact Fin.elim0 i
            have hshBu : eraseShape (B'.tsubst (TSub.dshift (TSub.single u))) = eraseShape A2 := by
              simp [B', eraseShape_tsubst]
            have hleBu : shSize (eraseShape (B'.tsubst (TSub.dshift (TSub.single u)))) ≤ k := by
              rw [hshBu]; exact hle2
            have hf2_bu : (B'.tsubst (TSub.dshift (TSub.single u))).isF2Skeleton = true := by
              simp [B', hf2_2]
            have hCapU_rel : ExtRelSh S ((B'.tsubst (TSub.dshift (TSub.single u))).dsubst1 r)
                (cap.tsubst (TSub.single u)) (eraseShape (B'.tsubst (TSub.dshift (TSub.single u))))
                (some T2) v2 := by
              rw [hCapU_eq, hBu_r_eq, hshBu]; exact hAppBRel
            have hComU_rel :=
              com_refutable_extRelSh_aux hSig k hleBu hf2_bu (r' := r') href hBuWf hTubeU hCapU_rel
            rw [hshBu] at hComU_rel
            have hComU_rel' := ExtRelSh.conv hBuR' hComU_rel
            have hAppSt : CSteps S (.app (.com (.pi A1 A2) r r' φ t b) u)
                ((Tm.com B' r r' φ tube cap).tsubst1 u) :=
              (CSteps.app (.single .com_pi)).trans (.single .pi_beta)
            have hAppEq : TmEq S [] .nil (.app (.com (.pi A1 A2) r r' φ t b) u)
                ((Tm.com B' r r' φ tube cap).tsubst1 u) ((A2.dsubst1 r').tsubst1 u) :=
              (TmEq.app_cong hEqPi (.refl hu)).trans (TmEq.pi_beta (hA1.dsubst (DSub.single r')) hBody hu)
            exact ExtRelSh.expand hSig (.app hcomTy hu) hAppSt hAppEq hComU_rel'
          cases he2 : eraseTyOpt A2 with
          | none =>
              have hSh := eraseShape_pi_n (A := A1) he2
              rw [hSh] at hrel ⊢
              cases e with
              | none => exact hcomTy
              | some _ => exact False.elim hrel
          | some T2' =>
              cases he1 : eraseTyOpt A1 with
              | none =>
                  have hSh := eraseShape_pi_ns he1 he2
                  rw [hSh] at hle hrel ⊢
                  cases e with
                  | none => exact False.elim hrel
                  | some T =>
                      have hle2 : shSize (eraseShape A2) ≤ k := by simp [shSize] at hle; omega
                      have hr := ExtRelSh.elim_piDrop hSig (A1 := A1.dsubst1 r) (A2 := A2.dsubst1 r) hrel
                      refine ⟨hcomTy, A1.dsubst1 r', A2.dsubst1 r', .refl hPiWf', fun u hu => ?_⟩
                      have hAbortA1 : HasType S [Cof.cbot.dshift] .nil .abort A1 :=
                        .abort (CofEntails.head [] .cbot).dshift (hA1.faceCons _)
                      have hCoeU : HasType S [] .nil (Tm.coe A1 r' r u) (A1.dsubst1 r) :=
                        .com hA1 hAbortA1 hu (.absurd (CofEntails.head [] .cbot)
                          (.abort (CofEntails.head [] .cbot) ((hA1.dsubst (DSub.single r')).faceCons _)) (hu.faceCons _))
                      exact hStepApp hle2 hu (hr (Tm.coe A1 r' r u) hCoeU)
              | some T1' =>
                  have hSh := eraseShape_pi_ss he1 he2
                  rw [hSh] at hle hrel ⊢
                  cases e with
                  | none => exact False.elim hrel
                  | some T =>
                      cases T with
                      | arr T1 T2 =>
                          have hle1 : shSize (eraseShape A1) ≤ k := by simp [shSize] at hle; omega
                          have hle2 : shSize (eraseShape A2) ≤ k := by simp [shSize] at hle; omega
                          have hr := ExtRelSh.elim_piKeep hSig (A1 := A1.dsubst1 r) (A2 := A2.dsubst1 r) hrel
                          refine ⟨hcomTy, A1.dsubst1 r', A2.dsubst1 r', .refl hPiWf', fun u x hux => ?_⟩
                          have hAbortA1 : HasType S [Cof.cbot.dshift] .nil .abort A1 :=
                            .abort (CofEntails.head [] .cbot).dshift (hA1.faceCons _)
                          have hCoeRel := com_refutable_extRelSh_aux hSig k hle1 hf2_1
                            (r := r') (r' := r) (φ := .cbot) rfl hA1 hAbortA1 hux
                          exact hStepApp hle2 hux.hasType (hr (Tm.coe A1 r' r u) x hCoeRel)
                      | _ => exact False.elim hrel

private theorem com_refutable_extRelSh {S : Sig} (hSig : SigWf S) {A : Ty 1 0}
    (hf2 : A.isF2Skeleton = true)
    {r r' : Dim 0} {φ : Cof 0} (href : isRefutable0 φ = true)
    {t : Tm 1 0} {b : Tm 0 0} {e : Option IRTy} {v : OptDenote e}
    (hA : TyWf S [] .nil A) (ht : HasType S [φ.dshift] .nil t A)
    (hrel : ExtRelSh S (A.dsubst1 r) b (eraseShape A) e v) :
    ExtRelSh S (A.dsubst1 r') (.com A r r' φ t b) (eraseShape A) e v :=
  com_refutable_extRelSh_aux hSig (shSize (eraseShape A)) (Nat.le_refl _) hf2 href hA ht hrel

private theorem fhcom_refutable_extRelSh {S : Sig} (hSig : SigWf S) {A : Ty 0 0}
    (hd : A.hasFhcom = true) (hf2 : A.isF2Skeleton = true)
    {r r' : Dim 0} {φ : Cof 0} (href : isRefutable0 φ = true)
    {t : Tm 1 0} {b : Tm 0 0} {e : Option IRTy} {v : OptDenote e}
    (hA : TyWf S [] .nil A) (ht : HasType S [φ.dshift] .nil t A.dshift)
    (hrel : ExtRelSh S A b (eraseShape A) e v) :
    ExtRelSh S A (.fhcom A r r' φ t b) (eraseShape A) e v := by
  have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
  have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
  have hb := hrel.hasType
  have hcap : TmEq S [φ] .nil (t.dsubst1 r) b A := by
    have ht' := HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r
    simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at ht'
    exact .absurd hbot ht' (hb.faceCons _)
  have hfhTy : HasType S [] .nil (.fhcom A r r' φ t b) A := .fhcom hd hA ht hb hcap
  cases A with
  | empty | s1 | susp _ | trunc _ =>
      cases e with
      | none => exact hfhTy
      | some _ => exact False.elim hrel
  | bool =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | bool =>
              obtain ⟨_, _, hst, heq⟩ := hrel
              cases v with
              | true =>
                  exact ⟨hfhTy, .refl (.bool .nil),
                    (CSteps.fhcom_cap hst).trans (.single (.fhcom_true href)),
                    TmEq.fhcom_true ht hb (.absurd hbotD ht (.true .nil)) heq⟩
              | false =>
                  exact ⟨hfhTy, .refl (.bool .nil),
                    (CSteps.fhcom_cap hst).trans (.single (.fhcom_false href)),
                    TmEq.fhcom_false ht hb (.absurd hbotD ht (.false .nil)) heq⟩
          | _ => exact False.elim hrel
  | nat =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | nat => exact fhcom_nat_extRelSh hSig href ht hrel
          | _ => exact False.elim hrel
  | sum A1 A2 =>
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
      obtain ⟨hf2_1, hf2_2⟩ := hf2
      obtain ⟨hA1, hA2⟩ := tyWf_inv_sum hA
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | sum T1 T2 =>
              have hsum := ExtRelSh.elim_sum hSig hrel
              refine ⟨hfhTy, A1, A2, .refl (.sum hA1 hA2), ?_⟩
              cases v with
              | inl v1 =>
                  obtain ⟨u, hst, heq, hu⟩ := hsum
                  have hAbort1 : HasType S [φ.dshift] .nil .abort A1.dshift :=
                    .abort hbotD (hA1.dshift.faceCons _)
                  have htEq : TmEq S [φ.dshift] .nil t (.inl .abort) (Ty.sum A1 A2).dshift :=
                    .absurd hbotD ht (.inl (hA1.dshift.faceCons _) (hA2.dshift.faceCons _) hAbort1)
                  have huTy : HasType S [] .nil u A1 := by
                    have hInlTy := (heq.hasTypes hSig).2
                    obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hInlTy.inv_inl hSig
                    exact .conv hu0 (hSumEq.sum_inj hSig).1
                  have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u A1 :=
                    .absurd hbot (.abort hbot (hA1.faceCons _)) (huTy.faceCons _)
                  have hStepAll : CSteps S (.fhcom (.sum A1 A2) r r' φ t b) (.inl (.com A1.dshift r r' φ .abort u)) :=
                    (CSteps.fhcom_cap hst).trans (.single (.fhcom_inl href))
                  have hEqAll : TmEq S [] .nil (.fhcom (.sum A1 A2) r r' φ t b)
                      (.inl (.com A1.dshift r r' φ .abort u)) (.sum A1 A2) :=
                    TmEq.fhcom_inl hA1 hA2 ht hAbort1 htEq hb huTy heq hcap hcap0
                  refine ⟨.com A1.dshift r r' φ .abort u, hStepAll, hEqAll, ?_⟩
                  cases he1 : (eraseShape A1).toIR with
                  | none =>
                      rw [he1] at hu
                      have hcom1 : HasType S [] .nil (.com A1.dshift r r' φ .abort u) A1 := by
                        have h0 := HasType.com (r' := r') hA1.dshift hAbort1 (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hu.2) (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hcap0)
                        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
                        exact h0
                      exact ⟨hu.1, hcom1⟩
                  | some T1' =>
                      rw [he1] at hu
                      obtain ⟨rfl, hru⟩ := hu
                      have hf2_1d : A1.dshift.isF2Skeleton = true := by
                        rw [Ty.dshift, isF2Skeleton_dsubst]; exact hf2_1
                      have hcom1 := com_refutable_extRelSh hSig hf2_1d (A := A1.dshift) (r := r) (r' := r') href
                        hA1.dshift hAbort1 (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
                            eraseShape_dsubst]; exact hru)
                      simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
                        eraseShape_dsubst] at hcom1
                      exact ⟨rfl, hcom1⟩
              | inr v2 =>
                  obtain ⟨u, hst, heq, hu⟩ := hsum
                  have hAbort2 : HasType S [φ.dshift] .nil .abort A2.dshift :=
                    .abort hbotD (hA2.dshift.faceCons _)
                  have htEq : TmEq S [φ.dshift] .nil t (.inr .abort) (Ty.sum A1 A2).dshift :=
                    .absurd hbotD ht (.inr (hA1.dshift.faceCons _) (hA2.dshift.faceCons _) hAbort2)
                  have huTy : HasType S [] .nil u A2 := by
                    have hInrTy := (heq.hasTypes hSig).2
                    obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hInrTy.inv_inr hSig
                    exact .conv hu0 (hSumEq.sum_inj hSig).2
                  have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u A2 :=
                    .absurd hbot (.abort hbot (hA2.faceCons _)) (huTy.faceCons _)
                  have hStepAll : CSteps S (.fhcom (.sum A1 A2) r r' φ t b) (.inr (.com A2.dshift r r' φ .abort u)) :=
                    (CSteps.fhcom_cap hst).trans (.single (.fhcom_inr href))
                  have hEqAll : TmEq S [] .nil (.fhcom (.sum A1 A2) r r' φ t b)
                      (.inr (.com A2.dshift r r' φ .abort u)) (.sum A1 A2) :=
                    TmEq.fhcom_inr hA1 hA2 ht hAbort2 htEq hb huTy heq hcap hcap0
                  refine ⟨.com A2.dshift r r' φ .abort u, hStepAll, hEqAll, ?_⟩
                  cases he2 : (eraseShape A2).toIR with
                  | none =>
                      rw [he2] at hu
                      have hcom2 : HasType S [] .nil (.com A2.dshift r r' φ .abort u) A2 := by
                        have h0 := HasType.com (r' := r') hA2.dshift hAbort2 (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hu.2) (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hcap0)
                        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
                        exact h0
                      exact ⟨hu.1, hcom2⟩
                  | some T2' =>
                      rw [he2] at hu
                      obtain ⟨rfl, hru⟩ := hu
                      have hf2_2d : A2.dshift.isF2Skeleton = true := by
                        rw [Ty.dshift, isF2Skeleton_dsubst]; exact hf2_2
                      have hcom2 := com_refutable_extRelSh hSig hf2_2d (A := A2.dshift) (r := r) (r' := r') href
                        hA2.dshift hAbort2 (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
                            eraseShape_dsubst]; exact hru)
                      simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
                        eraseShape_dsubst] at hcom2
                      exact ⟨rfl, hcom2⟩
          | _ => exact False.elim hrel
  | list A1 =>
      have hA1 := hA.inv_list
      have hf2_1d : A1.dshift.isF2Skeleton = true := by
        rw [Ty.dshift, isF2Skeleton_dsubst]; exact hf2
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | list T0 =>
              have hlist := ExtRelSh.elim_list (A0 := A1) hrel
              refine ⟨hfhTy, A1, .refl (.list hA1), ?_⟩
              have aux : ∀ (ys : List T0.denote) (t0 : Tm 1 0) (b0 : Tm 0 0),
                  HasType S [φ.dshift] .nil t0 (Ty.list A1).dshift →
                  HasType S [] .nil b0 (.list A1) →
                  ExtRelList S A1 (fun h x =>
                    match (eraseShape A1).toIR with
                    | none => T0 = .unit ∧ HasType S [] .nil h A1
                    | some T' => ∃ heq : T' = T0, ExtRelSh S A1 h (eraseShape A1) (some T') (heq ▸ x)) b0 ys →
                  ExtRelList S A1 (fun h x =>
                    match (eraseShape A1).toIR with
                    | none => T0 = .unit ∧ HasType S [] .nil h A1
                    | some T' => ∃ heq : T' = T0, ExtRelSh S A1 h (eraseShape A1) (some T') (heq ▸ x))
                    (.fhcom (.list A1) r r' φ t0 b0) ys := by
                intro ys
                induction ys with
                | nil =>
                    intro t0 b0 ht0 hb0 ⟨hst, heq⟩
                    have htEq : TmEq S [φ.dshift] .nil t0 .nil (Ty.list A1).dshift :=
                      .absurd hbotD ht0 (.nil (hA1.dshift.faceCons _))
                    exact ⟨(CSteps.fhcom_cap hst).trans (.single (.fhcom_nil href)),
                      TmEq.fhcom_nil hA1 ht0 htEq hb0 heq⟩
                | cons y yr ih =>
                    intro t0 b0 ht0 hb0 ⟨bh, bt, hst, heq, hhd, htl⟩
                    have hcap0 : TmEq S [φ] .nil (t0.dsubst1 r) b0 (.list A1) := by
                      have ht' := HasType.dsubst1_face (Φ := []) (Γ := .nil) ht0 r
                      simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at ht'
                      exact .absurd hbot ht' (hb0.faceCons _)
                    have hConsTy := (heq.hasTypes hSig).2
                    obtain ⟨_, _, hbh0, hbt0, hLEq⟩ := hConsTy.inv_cons hSig
                    have hbh : HasType S [] .nil bh A1 := .conv hbh0 hLEq.list_inj
                    have hbt : HasType S [] .nil bt (.list A1) := .conv hbt0 hLEq
                    have hAbortH : HasType S [φ.dshift] .nil .abort A1.dshift :=
                      .abort hbotD (hA1.dshift.faceCons _)
                    have hAbortT : HasType S [φ.dshift] .nil .abort (Ty.list A1).dshift :=
                      .abort hbotD (.list (hA1.dshift.faceCons _))
                    have htEq : TmEq S [φ.dshift] .nil t0 (.cons .abort .abort) (Ty.list A1).dshift :=
                      .absurd hbotD ht0 (.cons hAbortH hAbortT)
                    have hcapH : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bh A1 :=
                      .absurd hbot (.abort hbot (hA1.faceCons _)) (hbh.faceCons _)
                    have hcapT : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bt (.list A1) :=
                      .absurd hbot (.abort hbot (.list (hA1.faceCons _))) (hbt.faceCons _)
                    refine ⟨.com A1.dshift r r' φ .abort bh, .fhcom (.list A1) r r' φ .abort bt,
                      (CSteps.fhcom_cap hst).trans (.single (.fhcom_cons href)),
                      TmEq.fhcom_cons hA1 ht0 hAbortH hAbortT htEq hb0 hbh hbt heq hcap0 hcapH hcapT,
                      ?_, ih .abort bt hAbortT hbt htl⟩
                    cases he1 : (eraseShape A1).toIR with
                    | none =>
                        rw [he1] at hhd
                        have hcom1 : HasType S [] .nil (.com A1.dshift r r' φ .abort bh) A1 := by
                          have h0 := HasType.com (r' := r') hA1.dshift hAbortH (by
                            simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hhd.2) (by
                            simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hcapH)
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
                          exact h0
                        exact ⟨hhd.1, hcom1⟩
                    | some T' =>
                        rw [he1] at hhd
                        obtain ⟨rfl, hru⟩ := hhd
                        have hcom1 := com_refutable_extRelSh hSig hf2_1d (A := A1.dshift) (r := r) (r' := r') href
                          hA1.dshift hAbortH (by
                            simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
                              eraseShape_dsubst]; exact hru)
                        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
                          eraseShape_dsubst] at hcom1
                        exact ⟨rfl, hcom1⟩
              exact aux v t b ht hb hlist
          | _ => exact False.elim hrel
  | unit | pi _ _ | sigma _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ =>
      simp [Ty.hasFhcom] at hd

/-! ## 5. Closing Substitution Relation (`SubExtRel`) -/

/-- Drop the innermost binder `0` from a closing term substitution. -/
def TSub.tail {d m n : Nat} (γ : TSub d m (n + 1)) : TSub d m n :=
  fun j => γ j.succ

/-- Prepend term `u` at index `0` onto a substitution `γ`. -/
def TSub.cons {d m n : Nat} (u : Tm d m) (γ : TSub d m n) : TSub d m (n + 1) :=
  Fin.cases u γ

private theorem tsub_cons_tail {d m n : Nat} (u : Tm d m) (γ : TSub d m n) :
    TSub.tail (TSub.cons u γ) = γ :=
  funext (fun _ => rfl)

private theorem ty_tshift_tsubst_tail {d m n : Nat} (A : Ty d n) (γ : TSub d m (n + 1)) :
    A.tshift.tsubst γ = A.tsubst (TSub.tail γ) := by
  rw [Ty.tshift, Ty.tsubst_tren]
  rfl

private theorem ty_tsubst_cons {d m n : Nat} (B : Ty d (n + 1)) (u : Tm d m) (γ : TSub d m n) :
    B.tsubst (TSub.cons u γ) = (B.tsubst (TSub.lift γ)).tsubst1 u := by
  rw [Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.cons, Fin.cases_succ, TSub.comp, TSub.lift, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem tm_tsubst_cons {d m n : Nat} (t : Tm d (n + 1)) (u : Tm d m) (γ : TSub d m n) :
    t.tsubst (TSub.cons u γ) = (t.tsubst (TSub.lift γ)).tsubst1 u := by
  rw [Tm.tsubst1, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.cons, Fin.cases_succ, TSub.comp, TSub.lift, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem tm_tsubst_cons2 {d m n : Nat} (s : Tm d (n + 2)) (u1 u0 : Tm d m) (γ : TSub d m n) :
    s.tsubst (TSub.cons u0 (TSub.cons u1 γ)) = (s.tsubst (TSub.lift2 γ)).tsubst2 u1 u0 := by
  rw [Tm.tsubst2, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun j => ?_) y
  simp only [TSub.cons, Fin.cases_succ, TSub.comp, TSub.lift2, TSub.lift, Tm.tsubst_tren,
    Tm.tren_comp]
  exact (Tm.tsubst_id (γ j)).symm

private theorem tm_tsubst_cons3 {d m n : Nat} (c : Tm d (n + 3)) (u2 u1 u0 : Tm d m) (γ : TSub d m n) :
    c.tsubst (TSub.cons u0 (TSub.cons u1 (TSub.cons u2 γ))) =
      (c.tsubst (TSub.lift3 γ)).tsubst3 u2 u1 u0 := by
  rw [Tm.tsubst3, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun z => ?_) y
  refine Fin.cases rfl (fun j => ?_) z
  simp only [TSub.cons, Fin.cases_succ, TSub.comp, TSub.lift3, TSub.lift2, TSub.lift, Tm.tsubst_tren,
    Tm.tren_comp]
  exact (Tm.tsubst_id (γ j)).symm

private theorem ty_tren_listMotive_cons2 {d m n : Nat} (C : Ty d (n + 1))
    (u2 u1 : Tm d m) (γ : TSub d m n) :
    (C.tren TRen.listMotive).tsubst (TSub.cons u1 (TSub.cons u2 γ)) =
      (C.tsubst (TSub.lift γ)).tsubst1 u1 := by
  rw [Ty.tsubst_tren, Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.lift, TSub.cons, TSub.single, TRen.listMotive, Fin.cases_succ,
    Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem ty_tsubst_listStep_cons3 {d m n : Nat} (C : Ty d (n + 1))
    (u2 u1 u0 : Tm d m) (γ : TSub d m n) :
    (C.tsubst TSub.listStep).tsubst (TSub.cons u0 (TSub.cons u1 (TSub.cons u2 γ))) =
      (C.tsubst (TSub.lift γ)).tsubst1 (.cons u2 u1) := by
  rw [Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.listStep, TSub.lift, TSub.cons, TSub.single, Fin.cases_succ,
    Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem ty_tsubst_natStep_cons2 {d m n : Nat} (C : Ty d (n + 1))
    (u1 u0 : Tm d m) (γ : TSub d m n) :
    (C.tsubst TSub.natStep).tsubst (TSub.cons u0 (TSub.cons u1 γ)) =
      (C.tsubst (TSub.lift γ)).tsubst1 (.succ u1) := by
  rw [Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.natStep, TSub.lift, TSub.cons, TSub.single, Fin.cases_succ,
    Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem ty_tsubst_inlSub_cons {d m n : Nat} (C : Ty d (n + 1))
    (a : Tm d m) (γ : TSub d m n) :
    (C.tsubst TSub.inlSub).tsubst (TSub.cons a γ) =
      (C.tsubst (TSub.lift γ)).tsubst1 (.inl a) := by
  rw [Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.inlSub, TSub.lift, TSub.cons, TSub.single, Fin.cases_succ,
    Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem ty_tsubst_inrSub_cons {d m n : Nat} (C : Ty d (n + 1))
    (b : Tm d m) (γ : TSub d m n) :
    (C.tsubst TSub.inrSub).tsubst (TSub.cons b γ) =
      (C.tsubst (TSub.lift γ)).tsubst1 (.inr b) := by
  rw [Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.inrSub, TSub.lift, TSub.cons, TSub.single, Fin.cases_succ,
    Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem tm_tsubst_tsubst1 {d m n : Nat} (t : Tm d (n + 1)) (u : Tm d n) (γ : TSub d m n) :
    (t.tsubst1 u).tsubst γ = (t.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ) := by
  rw [Tm.tsubst1, Tm.tsubst1, Tm.tsubst_comp, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.single, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem ty_tsubst_tsubst1 {d m n : Nat} (A : Ty d (n + 1)) (u : Tm d n) (γ : TSub d m n) :
    (A.tsubst1 u).tsubst γ = (A.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ) := by
  rw [Ty.tsubst1, Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.single, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem tm_tsubst_dsubst1 {d m n : Nat} (t : Tm (d + 1) n) (r : Dim d) (γ : TSub d m n) :
    (t.dsubst1 r).tsubst γ = (t.tsubst (TSub.dshift γ)).dsubst1 r := by
  rw [Tm.dsubst1, Tm.dsubst1, Tm.tsubst_dsubst_comm]
  congr 1
  funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

private theorem ty_tsubst_dsubst1 {d m n : Nat} (A : Ty (d + 1) n) (r : Dim d) (γ : TSub d m n) :
    (A.dsubst1 r).tsubst γ = (A.tsubst (TSub.dshift γ)).dsubst1 r := by
  rw [Ty.dsubst1, Ty.dsubst1, Ty.tsubst_dsubst_comm]
  congr 1
  funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

/-- Pointwise extraction relation between closing core substitution `γ` and `CoreIR` env `ρ`. -/
def SubExtRel (S : Sig) : ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy},
    ECtx n Γ irΓ → TSub 0 0 n → EnvIR irΓ → Prop
  | _, _, _, .nil, _, () => True
  | _, _, _, .keep (A := A) (T := T) _ ec', γ, (v, ρ) =>
      ExtRelSh S (A.tsubst (TSub.tail γ)) (γ 0) (eraseShape A) (some T) v ∧ SubExtRel S ec' (TSub.tail γ) ρ
  | _, _, _, .drop (A := A) _ ec', γ, ρ =>
      HasType S [] .nil (γ 0) (A.tsubst (TSub.tail γ)) ∧ SubExtRel S ec' (TSub.tail γ) ρ

theorem SubExtRel.subValid {S : Sig} :
    ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
      {γ : TSub 0 0 n} {ρ : EnvIR irΓ},
      SubExtRel S ec γ ρ → SubValid S [] .nil Γ γ
  | 0, .nil, [], .nil, _, (), _ => fun x => Fin.elim0 x
  | _ + 1, .snoc _ A, _, .keep _ ec', γ, (_, _), h => by
      let ⟨h0, hrest⟩ := h
      intro x
      exact Fin.cases
        (by rw [Ctx.lookup_zero, ty_tshift_tsubst_tail]; exact h0.hasType)
        (fun j => by rw [Ctx.lookup_succ, ty_tshift_tsubst_tail]; exact hrest.subValid j)
        x
  | _ + 1, .snoc _ A, _, .drop _ ec', γ, _, h => by
      let ⟨h0, hrest⟩ := h
      intro x
      exact Fin.cases
        (by rw [Ctx.lookup_zero, ty_tshift_tsubst_tail]; exact h0)
        (fun j => by rw [Ctx.lookup_succ, ty_tshift_tsubst_tail]; exact hrest.subValid j)
        x

theorem SubExtRel.lookup_sound {S : Sig} :
    ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ)
      {γ : TSub 0 0 n} {ρ : EnvIR irΓ}, SubExtRel S ec γ ρ → ∀ (x : Fin n),
      match ec.lookup x with
      | .erased _ => HasType S [] .nil (γ x) ((Γ.lookup x).tsubst γ)
      | .kept T _ m => ExtRelSh S ((Γ.lookup x).tsubst γ) (γ x) (eraseShape (Γ.lookup x)) (some T) (EnvIR.get m ρ)
  | _ + 1, .snoc _ _, _, .keep _ _, γ, (v, _), h, ⟨0, _⟩ => by
      let ⟨h0, _⟩ := h
      simp only [ECtx.lookup, Ctx.lookup, ty_tshift_tsubst_tail, eraseShape_tshift, EnvIR.get]
      exact h0
  | _ + 1, .snoc _ _, _, .drop _ _, γ, _, h, ⟨0, _⟩ => by
      let ⟨h0, _⟩ := h
      simp only [ECtx.lookup, Ctx.lookup, ty_tshift_tsubst_tail]
      exact h0
  | _ + 1, .snoc _ _, _, .keep _ ec', γ, (_, ρ), h, ⟨k + 1, hk⟩ => by
      let ⟨_, hrest⟩ := h
      have ih := hrest.lookup_sound ec' ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      simp only [ECtx.lookup, Ctx.lookup, ty_tshift_tsubst_tail, eraseShape_tshift]
      cases hL : ec'.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with
      | erased hE => rw [hL] at ih; exact ih
      | kept T hE m => rw [hL] at ih; exact ih
  | _ + 1, .snoc _ _, _, .drop _ ec', γ, ρ, h, ⟨k + 1, hk⟩ => by
      let ⟨_, hrest⟩ := h
      have ih := hrest.lookup_sound ec' ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      simp only [ECtx.lookup, Ctx.lookup, ty_tshift_tsubst_tail, eraseShape_tshift]
      cases hL : ec'.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with
      | erased hE => rw [hL] at ih; exact ih
      | kept T hE m => rw [hL] at ih; exact ih

/-! ## 6. Type-Directed Verified Lowerer (`lowerTmWith`, `lowerTm`) -/

/-- Result of lowering a core term `t : Tm 0 n` in erased context `irΓ`. -/
structure LowerRes (n : Nat) (irΓ : List IRTy) where
  ty : Ty 0 n
  irTy : Option IRTy
  expr : OptIRExpr irΓ irTy

/-- Cast a lowered expression's `irTy` along a type equality witness `h : e1 = e2`. -/
def castOptIR {irΓ : List IRTy} {e1 e2 : Option IRTy} (h : e1 = e2)
    (o : OptIRExpr irΓ e1) : OptIRExpr irΓ e2 :=
  h ▸ o

/-- Finalize a synthesized `LowerRes` against an optional expected core type `E`. -/
def finishLower {n : Nat} {irΓ : List IRTy}
    (expected : Option (Ty 0 n)) (res : LowerRes n irΓ) :
    Except ExtractErr (LowerRes n irΓ) :=
  match expected with
  | none => .ok res
  | some E => do
      let shE ← eraseCoreShape E
      if eraseShape res.ty = shE then
        if h : res.irTy = shE.toIR then
          .ok { ty := E, irTy := shE.toIR, expr := castOptIR h res.expr }
        else
          .error .irTypeMismatch
      else
        .error .irTypeMismatch

/-- Require a `LowerRes` to have a specific `IRTy` `T`. -/
def expectIR {n : Nat} {irΓ : List IRTy} (T : IRTy) (res : LowerRes n irΓ) :
    Except ExtractErr (IRExpr irΓ T) :=
  match res with
  | ⟨_, none, .erased⟩ => .error .irTypeMismatch
  | ⟨_, some T', .kept e⟩ =>
      if h : T' = T then .ok (h ▸ e) else .error .irTypeMismatch

private theorem expectIR_ok {n : Nat} {irΓ : List IRTy} {T : IRTy} {res : LowerRes n irΓ}
    {e : IRExpr irΓ T} (h : expectIR T res = .ok e) :
    res = { ty := res.ty, irTy := some T, expr := .kept e } := by
  cases res with
  | mk rty rir rex =>
      cases rex with
      | erased => simp [expectIR] at h
      | kept e' =>
          rename_i T'
          simp only [expectIR] at h
          by_cases hT : T' = T
          · subst hT
            simp only [↓reduceDIte, Except.ok.injEq] at h
            subst h; rfl
          · simp [hT] at h

/-- Soundness predicate for a lowered result `res` of term `t : T_true` in context `ec`. -/
private def LowerSound (S : Sig) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (T_true : Ty 0 n)
    (expected : Option (Ty 0 n)) (res : LowerRes n irΓ) : Prop :=
  res.irTy = eraseTyOpt res.ty ∧
  TyEq S [] Γ res.ty T_true ∧
  (∀ E, expected = some E → E.isF2Skeleton = true → res.ty = E) ∧
  (∀ γ ρ, SubExtRel S ec γ ρ →
    ExtRelSh S (res.ty.tsubst γ) (t.tsubst γ) (eraseShape res.ty) res.irTy (res.expr.eval ρ))

private theorem finishLower_sound {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t : Tm 0 n} {T_true : Ty 0 n} (expected : Option (Ty 0 n))
    (hExp : ∀ E, expected = some E → T_true = E)
    {res out : LowerRes n irΓ}
    (hRes : LowerSound S ec t T_true none res)
    (hFin : finishLower expected res = .ok out) :
    LowerSound S ec t T_true expected out := by
  obtain ⟨hIr, hTyEq, _, hRel⟩ := hRes
  cases expected with
  | none =>
      simp only [finishLower, Except.ok.injEq] at hFin
      subst hFin
      exact ⟨hIr, hTyEq, (fun _ h _ => by cases h), hRel⟩
  | some E =>
      simp only [finishLower] at hFin
      obtain ⟨shE, hEraseE, h1⟩ := except_ok_bind hFin
      by_cases hSh : eraseShape res.ty = shE
      · simp only [hSh, ↓reduceIte] at h1
        by_cases heq : res.irTy = shE.toIR
        · simp only [heq, ↓reduceDIte, Except.ok.injEq] at h1
          subst h1
          have hTE : T_true = E := hExp E rfl
          subst T_true
          have hShE : shE = eraseShape E := (eraseCoreShape_ok_eq hEraseE).1
          refine ⟨by dsimp only; rw [hShE]; rfl, .refl (hTyEq.tyWfs hSig).2, fun _ hE _ => by cases hE; rfl, ?_⟩
          intro γ ρ hρ
          have hRel0 := hRel γ ρ hρ
          have hTySub : TyEq S [] .nil (res.ty.tsubst γ) (E.tsubst γ) := hTyEq.tsubst .nil hρ.subValid
          have hConv := ExtRelSh.conv hTySub hRel0
          rw [hSh, hShE] at hConv
          cases res with
          | mk rty rir rex =>
              dsimp only at heq hConv ⊢
              cases heq
              exact hConv
        · simp [heq] at h1
      · simp [hSh] at h1

private theorem lowerSound_of_tmRed {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t t' : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)} {res : LowerRes n irΓ}
    (ht : HasType S [] Γ t T_true) (hred : TmRed S t t')
    (hS : LowerSound S ec t' T_true exp res) :
    LowerSound S ec t T_true exp res := by
  obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := hS
  refine ⟨hIr, hRTy, hRExp, fun γ ρ hρ => ?_⟩
  have hOrigTy : HasType S [] .nil (t.tsubst γ) (res.ty.tsubst γ) :=
    (HasType.conv ht hRTy.sym).tsubst .nil hρ.subValid
  have hStep : CStep S (t.tsubst γ) (t'.tsubst γ) := .red (hred.tsubst γ)
  obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hOrigTy
  exact ExtRelSh.expand hSig hOrigTy (.single hStep) hTmEq (hRRel γ ρ hρ)

private theorem tyEq_closedShift {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A B : Ty 0 0} (hΓ : CtxWf S [] Γ) (h : TyEq S [] .nil A B) :
    TyEq S [] Γ (A.closedShift (d := d) (n := n)) (B.closedShift (d := d) (n := n)) := by
  unfold Ty.closedShift
  exact (h.dsubst DSub.closed).tren hΓ (fun x => Fin.elim0 x)

private theorem lowerRes_ir_extRelSh {S : Sig}
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)} {res : LowerRes n irΓ}
    {T : IRTy} {e : IRExpr irΓ T}
    (hS : LowerSound S ec t T_true exp res) (hEx : expectIR T res = .ok e)
    {γ : TSub 0 0 n} {ρ : EnvIR irΓ} (hρ : SubExtRel S ec γ ρ) :
    ExtRelSh S (T_true.tsubst γ) (t.tsubst γ) (eraseShape res.ty) (some T) (e.eval ρ) := by
  obtain ⟨_, hTyEq, _, hRel⟩ := hS
  have hEq := expectIR_ok hEx
  have hConv := ExtRelSh.conv (hTyEq.tsubst .nil hρ.subValid) (hRel γ ρ hρ)
  rw [hEq] at hConv
  exact hConv

private theorem extRelSh_erased {S : Sig} {n : Nat} {A : Ty 0 0} {B : Ty 0 n} {t : Tm 0 0}
    (hEr : eraseTyOpt B = none) (ht : HasType S [] .nil t A) :
    ExtRelSh S A t (eraseShape B) none () := by
  rw [eraseShape_eq_erased_of_toIR_none hEr]; exact ht

/-- Helper lowering one branch of `sumRec` into `IRExpr (eX.getD .unit :: irΓ) T`. -/
def lowerSumBranch {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (X : Ty 0 n) (eX : Option IRTy) (hX : eraseTyOpt X = eX)
    (T : IRTy)
    (run : {irΓ' : List IRTy} → ECtx (n + 1) (.snoc Γ X) irΓ' → Except ExtractErr (LowerRes (n + 1) irΓ')) :
    Except ExtractErr (IRExpr (eX.getD .unit :: irΓ) T) :=
  match eX, hX with
  | some _, h => do
      let r ← run (.keep h ec)
      expectIR T r
  | none, h => do
      let r ← run (.drop h ec)
      let ir0 ← expectIR T r
      .ok (ir0.weaken1 (B := .unit))

/-- Helper lowering the `cons` branch of `listRec` into
    `IRExpr (T :: .list (eA.getD .unit) :: eA.getD .unit :: irΓ) T`. -/
def lowerListBranch {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (A : Ty 0 n) (C' : Ty 0 (n + 1))
    (eA : Option IRTy) (hA : eraseTyOpt A = eA)
    (T : IRTy) (hC : eraseTyOpt C' = some T)
    (run : {irΓ' : List IRTy} →
      ECtx (n + 3) (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive)) irΓ' →
      Except ExtractErr (LowerRes (n + 3) irΓ')) :
    Except ExtractErr (IRExpr (T :: .list (eA.getD .unit) :: eA.getD .unit :: irΓ) T) :=
  match eA, hA with
  | some tA, h =>
      let ec1 : ECtx (n + 1) (.snoc Γ A) (tA :: irΓ) := .keep h ec
      let hLA : eraseTyOpt (.list A.tshift) = some (.list tA) := by
        simp only [eraseTyOpt, eraseShape, EShape.toIR, eraseShape_tshift]
        rw [show (eraseShape A).toIR = some tA from h]; rfl
      let ec2 : ECtx (n + 2) (.snoc (.snoc Γ A) (.list A.tshift)) (.list tA :: tA :: irΓ) :=
        .keep hLA ec1
      let hCm : eraseTyOpt (C'.tren TRen.listMotive) = some T := by
        rw [eraseTyOpt_tren]; exact hC
      let ec3 : ECtx (n + 3) (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive))
          (T :: .list tA :: tA :: irΓ) := .keep hCm ec2
      do
        let r ← run ec3
        expectIR T r
  | none, h =>
      let ec1 : ECtx (n + 1) (.snoc Γ A) irΓ := .drop h ec
      let hLA : eraseTyOpt (.list A.tshift) = some (.list .unit) := by
        simp only [eraseTyOpt, eraseShape, EShape.toIR, eraseShape_tshift]
        rw [show (eraseShape A).toIR = none from h]; rfl
      let ec2 : ECtx (n + 2) (.snoc (.snoc Γ A) (.list A.tshift)) (.list .unit :: irΓ) :=
        .keep hLA ec1
      let hCm : eraseTyOpt (C'.tren TRen.listMotive) = some T := by
        rw [eraseTyOpt_tren]; exact hC
      let ec3 : ECtx (n + 3) (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive))
          (T :: .list .unit :: irΓ) := .keep hCm ec2
      do
        let r ← run ec3
        let ir0 ← expectIR T r
        .ok (ir0.rename (IRRen.lift (IRRen.lift (fun m => .there m))))

/-- Lower a core term `t : Tm 0 n` structurally on `t`, performing `F3` type normalization,
    static `Glue`/`ua`/`com`/`Π`/`Σ` residualization, `IRExpr.letIn` β-sharing, and
    opt-in `--lift-bool` hoisting (`liftBool = true`), delegating recursive reductions
    and `.const` unfolding to `lowerNext`. -/
def lowerTmWith (liftBool : Bool) (normFuel : Nat)
    (lowerNext : List DeclId → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
      ECtx n Γ irΓ → Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ))
    (S : Sig) (chain : List DeclId)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (expected : Option (Ty 0 n)) :
    Except ExtractErr (LowerRes n irΓ) :=
  -- Short-circuit: normalize expected type (decoding `El`/static `Glue`) and erase irrelevant types directly!
  match expected with
  | some E =>
      match extNormTy normFuel S E with
      | none => .error (.fuelExhausted chain)
      | some E' =>
          match eraseCoreTy E' with
          | .error err => .error err
          | .ok none => .ok { ty := E', irTy := none, expr := .erased }
          | .ok (some _) => lowerBody t (some E')
  | none => lowerBody t none
where
  lowerBody : Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ)
    | .var x, exp =>
        match ec.lookup x with
        | .erased _ =>
            finishLower exp { ty := Γ.lookup x, irTy := none, expr := .erased }
        | .kept T _ m =>
            finishLower exp { ty := Γ.lookup x, irTy := some T, expr := .kept (.var m) }
    | .const c ls, exp =>
        match S.lookup c with
        | none => .error (.unknownEntry c)
        | some ⟨_, .axiomDecl, _⟩ => .error (.dependsOnAxiom (chain ++ [c]) c)
        | some ⟨_, .opaqueDecl _, _⟩ => .error (.dependsOnOpaque (chain ++ [c]) c)
        | some ⟨A, .defDecl body, u⟩ =>
            if ls.length = u then
              let A_inst := A.lsubst ls
              let body_inst := body.lsubst ls
              match extNormTy normFuel S A_inst with
              | none => .error (.fuelExhausted (chain ++ [c]))
              | some A' =>
                  match eraseCoreTy A' with
                  | .error err => .error err
                  | .ok none =>
                      finishLower exp { ty := A'.closedShift, irTy := none, expr := .erased }
                  | .ok (some _) => do
                      let res ← lowerNext (chain ++ [c]) .nil body_inst (some A')
                      finishLower exp
                        { ty := A'.closedShift, irTy := res.irTy, expr := res.expr.weakenClosed }
            else
              .error .nonDataExportType
    | .emptyRec _ _, _ => .error .unsupportedEmptyType
    | .tt, exp => finishLower exp { ty := .unit, irTy := some .unit, expr := .kept .unitLit }
    | .true, exp => finishLower exp { ty := .bool, irTy := some .bool, expr := .kept (.bLit true) }
    | .false, exp => finishLower exp { ty := .bool, irTy := some .bool, expr := .kept (.bLit false) }
    | .boolRec C scr u0 u1, exp =>
        match extNormTy normFuel S C with
        | none => .error (.fuelExhausted chain)
        | some C' => do
            let eC ← eraseCoreTy C'
            match eC with
            | none => finishLower exp { ty := C'.tsubst1 scr, irTy := none, expr := .erased }
            | some T => do
                let rScr ← lowerNext chain ec scr (some .bool)
                let irScr ← expectIR .bool rScr
                let r0 ← lowerNext chain ec u0 (some (C'.tsubst1 .true))
                let ir0 ← expectIR T r0
                let r1 ← lowerNext chain ec u1 (some (C'.tsubst1 .false))
                let ir1 ← expectIR T r1
                finishLower exp { ty := C'.tsubst1 scr, irTy := some T, expr := .kept (.ite irScr ir0 ir1) }
    | .zero, exp => finishLower exp { ty := .nat, irTy := some .nat, expr := .kept (.nLit 0) }
    | .succ u, exp => do
        let rU ← lowerNext chain ec u (some .nat)
        let irU ← expectIR .nat rU
        finishLower exp { ty := .nat, irTy := some .nat, expr := .kept (.succ irU) }
    | .natRec C z s scr, exp =>
        match extNormTy normFuel S C with
        | none => .error (.fuelExhausted chain)
        | some C' =>
            match hC : eraseCoreTy C' with
            | .error err => .error err
            | .ok none => finishLower exp { ty := C'.tsubst1 scr, irTy := none, expr := .erased }
            | .ok (some T) => do
                let rScr ← lowerNext chain ec scr (some .nat)
                let irScr ← expectIR .nat rScr
                let rZ ← lowerNext chain ec z (some (C'.tsubst1 .zero))
                let irZ ← expectIR T rZ
                let ec1 : ECtx (n + 1) (.snoc Γ .nat) (.nat :: irΓ) := .keep rfl ec
                let ec2 : ECtx (n + 2) (.snoc (.snoc Γ .nat) C') (T :: .nat :: irΓ) :=
                  .keep (eraseCoreTy_ok_eq hC).symm ec1
                let rS ← lowerNext chain ec2 s (some (C'.tsubst TSub.natStep))
                let irS ← expectIR T rS
                finishLower exp
                  { ty := C'.tsubst1 scr, irTy := some T, expr := .kept (.natFold irZ irS irScr) }
    | .inl u, some (.sum A B) => do
        let eA ← eraseCoreTy A
        let eB ← eraseCoreTy B
        let tB := eB.getD .unit
        match eA with
        | none => .ok { ty := .sum A B, irTy := some (.sum .unit tB), expr := .kept (.inl .unitLit) }
        | some tA => do
            let rU ← lowerNext chain ec u (some A)
            let irU ← expectIR tA rU
            .ok { ty := .sum A B, irTy := some (.sum tA tB), expr := .kept (.inl irU) }
    | .inl _, some _ => .error .expectedSum
    | .inl _, none => .error .cannotInfer
    | .inr v, some (.sum A B) => do
        let eA ← eraseCoreTy A
        let eB ← eraseCoreTy B
        let tA := eA.getD .unit
        match eB with
        | none => .ok { ty := .sum A B, irTy := some (.sum tA .unit), expr := .kept (.inr .unitLit) }
        | some tB => do
            let rV ← lowerNext chain ec v (some B)
            let irV ← expectIR tB rV
            .ok { ty := .sum A B, irTy := some (.sum tA tB), expr := .kept (.inr irV) }
    | .inr _, some _ => .error .expectedSum
    | .inr _, none => .error .cannotInfer
    | .sumRec C u v scr, exp =>
        match extNormTy normFuel S C with
        | none => .error (.fuelExhausted chain)
        | some C' => do
            let eC ← eraseCoreTy C'
            match eC with
            | none => finishLower exp { ty := C'.tsubst1 scr, irTy := none, expr := .erased }
            | some T => do
                let rScr ← lowerNext chain ec scr none
                match rScr.ty with
                | .sum A B =>
                    match hA : eraseCoreTy A, hB : eraseCoreTy B with
                    | .error err, _ => .error err
                    | _, .error err => .error err
                    | .ok eA, .ok eB => do
                        let irScr ← expectIR (.sum (eA.getD .unit) (eB.getD .unit)) rScr
                        let irU ← lowerSumBranch ec A eA (eraseCoreTy_ok_eq hA).symm T
                          (fun ecA => lowerNext chain ecA u (some (C'.tsubst TSub.inlSub)))
                        let irV ← lowerSumBranch ec B eB (eraseCoreTy_ok_eq hB).symm T
                          (fun ecB => lowerNext chain ecB v (some (C'.tsubst TSub.inrSub)))
                        finishLower exp
                          { ty := C'.tsubst1 scr, irTy := some T, expr := .kept (.sumCase irU irV irScr) }
                | _ => .error .expectedSum
    | .lam A body, exp =>
        match extNormTy normFuel S A with
        | none => .error (.fuelExhausted chain)
        | some A' =>
            match hA : eraseCoreTy A' with
            | .error err => .error err
            | .ok (some tA) =>
                let ecA : ECtx (n + 1) (.snoc Γ A') (tA :: irΓ) :=
                  .keep (eraseCoreTy_ok_eq hA).symm ec
                match exp with
                | some (.pi A0 B0) => do
                    let rB ← lowerNext chain ecA body (some B0)
                    let lamRes : LowerRes n irΓ :=
                      match rB with
                      | ⟨_, none, .erased⟩ => { ty := .pi A' B0, irTy := none, expr := .erased }
                      | ⟨_, some tB, .kept eB⟩ =>
                          { ty := .pi A' B0, irTy := some (.arr tA tB), expr := .kept (.lam eB) }
                    finishLower (some (.pi A0 B0)) lamRes
                | some _ => .error .expectedPi
                | none => do
                    let rB ← lowerNext chain ecA body none
                    match rB with
                    | ⟨rBty, none, .erased⟩ => .ok { ty := .pi A' rBty, irTy := none, expr := .erased }
                    | ⟨rBty, some tB, .kept eB⟩ =>
                        .ok { ty := .pi A' rBty, irTy := some (.arr tA tB), expr := .kept (.lam eB) }
            | .ok none =>
                let ecA : ECtx (n + 1) (.snoc Γ A') irΓ :=
                  .drop (eraseCoreTy_ok_eq hA).symm ec
                match exp with
                | some (.pi A0 B0) => do
                    let rB ← lowerNext chain ecA body (some B0)
                    finishLower (some (.pi A0 B0))
                      { ty := .pi A' B0, irTy := rB.irTy, expr := rB.expr }
                | some _ => .error .expectedPi
                | none => do
                    let rB ← lowerNext chain ecA body none
                    .ok { ty := .pi A' rB.ty, irTy := rB.irTy, expr := rB.expr }
    | .app f u, exp =>
        match f with
        | .lam A body =>
            match extNormTy normFuel S A with
            | none => .error (.fuelExhausted chain)
            | some A' =>
                match hA : eraseCoreTy A' with
                | .ok (some tA) => do
                    let rU ← lowerNext chain ec u (some A')
                    let irU ← expectIR tA rU
                    let ecA : ECtx (n + 1) (.snoc Γ A') (tA :: irΓ) :=
                      .keep (eraseCoreTy_ok_eq hA).symm ec
                    match lowerNext chain ecA body none with
                    | .ok ⟨rBty, none, .erased⟩ =>
                        finishLower exp { ty := rBty.tsubst1 u, irTy := none, expr := .erased }
                    | .ok ⟨rBty, some tB, .kept eB⟩ =>
                        finishLower exp
                          { ty := rBty.tsubst1 u, irTy := some tB, expr := .kept (.letIn irU eB) }
                    | .error .cannotInfer | .error (.liveCubicalOp _) =>
                        lowerNext chain ec (body.tsubst1 u) exp
                    | .error err => .error err
                | _ => lowerNext chain ec (body.tsubst1 u) exp
        | _ =>
            let appDirect : Except ExtractErr (LowerRes n irΓ) :=
              match lowerNext chain ec f none with
              | .ok rF =>
                  match rF.ty with
                  | .pi A B => do
                      let eA ← eraseCoreTy A
                      let eB ← eraseCoreTy B
                      match eB with
                      | none => finishLower exp { ty := B.tsubst1 u, irTy := none, expr := .erased }
                      | some tB =>
                          match eA with
                          | none => do
                              let irF ← expectIR tB rF
                              finishLower exp { ty := B.tsubst1 u, irTy := some tB, expr := .kept irF }
                          | some tA => do
                              let irF ← expectIR (.arr tA tB) rF
                              let rU ← lowerNext chain ec u (some A)
                              let irU ← expectIR tA rU
                              finishLower exp
                                { ty := B.tsubst1 u, irTy := some tB, expr := .kept (.app irF irU) }
                  | _ => .error .expectedPi
              | .error err => .error err
            match appDirect with
            | .ok res => .ok res
            | .error (.liveCubicalOp _) | .error .cannotInfer | .error .irTypeMismatch | .error .expectedPi =>
                match extWhnfTm normFuel S f with
                | none => .error (.fuelExhausted chain)
                | some f' =>
                    if f' = f then appDirect
                    else lowerNext chain ec (.app f' u) exp
            | .error err => .error err
    | .pair u v, some (.sigma A B) => do
        let eA ← eraseCoreTy A
        let eB ← eraseCoreTy B
        match eA, eB with
        | none, none => .ok { ty := .sigma A B, irTy := none, expr := .erased }
        | some tA, none => do
            let rU ← lowerNext chain ec u (some A)
            let irU ← expectIR tA rU
            .ok { ty := .sigma A B, irTy := some tA, expr := .kept irU }
        | none, some tB => do
            let rV ← lowerNext chain ec v (some (B.tsubst1 u))
            let irV ← expectIR tB rV
            .ok { ty := .sigma A B, irTy := some tB, expr := .kept irV }
        | some tA, some tB => do
            let rU ← lowerNext chain ec u (some A)
            let irU ← expectIR tA rU
            let rV ← lowerNext chain ec v (some (B.tsubst1 u))
            let irV ← expectIR tB rV
            .ok { ty := .sigma A B, irTy := some (.pair tA tB), expr := .kept (.pair irU irV) }
    | .pair _ _, some _ => .error .expectedSigma
    | .pair _ _, none => .error .cannotInfer
    | .fst p, exp =>
        match extWhnfTm normFuel S p with
        | none => .error (.fuelExhausted chain)
        | some (.pair a _) => lowerNext chain ec a exp
        | some p' =>
            match lowerNext chain ec p none with
            | .ok rP =>
                match rP.ty with
                | .sigma A B => do
                    let eA ← eraseCoreTy A
                    let eB ← eraseCoreTy B
                    match eA, eB with
                    | none, _ => finishLower exp { ty := A, irTy := none, expr := .erased }
                    | some tA, none => do
                        let irP ← expectIR tA rP
                        finishLower exp { ty := A, irTy := some tA, expr := .kept irP }
                    | some tA, some tB => do
                        let irP ← expectIR (.pair tA tB) rP
                        finishLower exp { ty := A, irTy := some tA, expr := .kept (.fst irP) }
                | _ => .error .expectedSigma
            | .error (.liveCubicalOp _) =>
                if p' = p then .error (.liveCubicalOp chain)
                else lowerNext chain ec (.fst p') exp
            | .error err => .error err
    | .snd p, exp =>
        match extWhnfTm normFuel S p with
        | none => .error (.fuelExhausted chain)
        | some (.pair _ b) => lowerNext chain ec b exp
        | some p' =>
            match lowerNext chain ec p none with
            | .ok rP =>
                match rP.ty with
                | .sigma A B => do
                    let eA ← eraseCoreTy A
                    let eB ← eraseCoreTy B
                    match eA, eB with
                    | _, none => finishLower exp { ty := B.tsubst1 (.fst p), irTy := none, expr := .erased }
                    | none, some tB => do
                        let irP ← expectIR tB rP
                        finishLower exp { ty := B.tsubst1 (.fst p), irTy := some tB, expr := .kept irP }
                    | some tA, some tB => do
                        let irP ← expectIR (.pair tA tB) rP
                        finishLower exp { ty := B.tsubst1 (.fst p), irTy := some tB, expr := .kept (.snd irP) }
                | _ => .error .expectedSigma
            | .error (.liveCubicalOp _) =>
                if p' = p then .error (.liveCubicalOp chain)
                else lowerNext chain ec (.snd p') exp
            | .error err => .error err
    | .plam _, _ => .error .cannotInfer
    | .papp p r, exp =>
        match p with
        | .plam body => lowerNext chain ec (body.dsubst1 r) exp
        | _ =>
            match extWhnfTm normFuel S p with
            | none => .error (.fuelExhausted chain)
            | some (.plam body) => lowerNext chain ec (body.dsubst1 r) exp
            | some _ => .error (.liveCubicalOp chain)
    | .abort, _ => .error (.liveCubicalOp chain)
    | .split φ t ψ u, exp =>
        if extCofEval0 φ then
          lowerNext chain ec t exp
        else if extCofEval0 ψ then
          lowerNext chain ec u exp
        else
          .error (.liveCubicalOp chain)
    | .com A r r' φ t b, exp =>
        if r = r' then
          lowerNext chain ec b exp
        else if extCofEval0 φ then
          lowerNext chain ec (t.dsubst1 r') exp
        else
          match extNormTy normFuel S A with
          | none => .error (.fuelExhausted chain)
          | some A' =>
              if isRefutable0 φ && A'.isF2Skeleton then do
                let rB ← lowerNext chain ec b (some (A'.dsubst1 r))
                finishLower exp { ty := A'.dsubst1 r', irTy := rB.irTy, expr := rB.expr }
              else
                match A' with
                | .glue α T e B =>
                    lowerNext chain ec (comGlueReduct α T e B r r' φ t b) exp
                | .pi A1 B1 =>
                    lowerNext chain ec (comPiReduct A1 B1 r r' φ t b) exp
                | .sigma A1 B1 =>
                    lowerNext chain ec (comSigmaReduct A1 B1 r r' φ t b) exp
                | .u _ =>
                    lowerNext chain ec (comUReduct r r' φ t b) exp
                | .el (.papp (.boolRec C scr p1 p2) (.var 0)) =>
                    if liftBool && isRefutable0 φ then
                      match tryUnshiftTm0 scr, tryUnshiftTyVar0 C with
                      | some scr0, some _ => do
                          let rScr ← lowerNext chain ec scr0 (some .bool)
                          let irScr ← expectIR .bool rScr
                          let r0 ← lowerNext chain ec (.com (.el (.papp p1 (.var 0))) r r' φ t b) exp
                          let r1 ← lowerNext chain ec (.com (.el (.papp p2 (.var 0))) r r' φ t b) (some r0.ty)
                          match r0 with
                          | ⟨r0ty, none, .erased⟩ =>
                              finishLower exp { ty := r0ty, irTy := none, expr := .erased }
                          | ⟨r0ty, some T, .kept ir0⟩ => do
                              if eraseShape r1.ty = eraseShape r0ty then
                                let ir1 ← expectIR T r1
                                finishLower exp { ty := r0ty, irTy := some T, expr := .kept (.ite irScr ir0 ir1) }
                              else
                                .error .irTypeMismatch
                      | _, _ => .error (.liveCubicalOp chain)
                    else
                      .error (.liveCubicalOp chain)
                | _ => .error (.liveCubicalOp chain)
    | .fhcom A r r' φ t b, exp =>
        if r = r' then
          lowerNext chain ec b exp
        else if extCofEval0 φ then
          lowerNext chain ec (t.dsubst1 r') exp
        else if isRefutable0 φ && A.isF2Skeleton then do
          let rB ← lowerNext chain ec b (some A)
          finishLower exp rB
        else
          .error (.liveCubicalOp chain)
    | .ann u A, exp =>
        match extNormTy normFuel S A with
        | none => .error (.fuelExhausted chain)
        | some A' => do
            let rU ← lowerNext chain ec u (some A')
            finishLower exp rU
    | .glueTm φ _ _ _ u _, exp =>
        if extCofEval0 φ then
          lowerNext chain ec u exp
        else
          .error (.liveCubicalOp chain)
    | .unglue φ e B g, exp =>
        if extCofEval0 φ then
          lowerNext chain ec (.app (.fst e) g) exp
        else
          match extWhnfTm normFuel S g with
          | none => .error (.fuelExhausted chain)
          | some (.glueTm φ' _ e' B' _ a) =>
              if φ' = φ && e' = e && B' = B then
                lowerNext chain ec a exp
              else
                .error (.liveCubicalOp chain)
          | some _ => .error (.liveCubicalOp chain)
    | .nil, some (.list A) => do
        let eA ← eraseCoreTy A
        .ok { ty := .list A, irTy := some (.list (eA.getD .unit)), expr := .kept .nil }
    | .nil, some _ => .error .expectedList
    | .nil, none => .error .cannotInfer
    | .cons h t, some (.list A) => do
        let eA ← eraseCoreTy A
        match eA with
        | none => do
            let rT ← lowerNext chain ec t (some (.list A))
            let irT ← expectIR (.list .unit) rT
            .ok { ty := .list A, irTy := some (.list .unit), expr := .kept (.cons .unitLit irT) }
        | some tA => do
            let rH ← lowerNext chain ec h (some A)
            let irH ← expectIR tA rH
            let rT ← lowerNext chain ec t (some (.list A))
            let irT ← expectIR (.list tA) rT
            .ok { ty := .list A, irTy := some (.list tA), expr := .kept (.cons irH irT) }
    | .cons _ _, some _ => .error .expectedList
    | .cons h t, none =>
        match lowerNext chain ec h none with
        | .ok rH => do
            let A := rH.ty
            let eA ← eraseCoreTy A
            match eA with
            | none => do
                let rT ← lowerNext chain ec t (some (.list A))
                let irT ← expectIR (.list .unit) rT
                .ok { ty := .list A, irTy := some (.list .unit), expr := .kept (.cons .unitLit irT) }
            | some tA => do
                let irH ← expectIR tA rH
                let rT ← lowerNext chain ec t (some (.list A))
                let irT ← expectIR (.list tA) rT
                .ok { ty := .list A, irTy := some (.list tA), expr := .kept (.cons irH irT) }
        | .error .cannotInfer => do
            let rT ← lowerNext chain ec t none
            match rT.ty with
            | .list A => do
                let eA ← eraseCoreTy A
                match eA with
                | none => do
                    let irT ← expectIR (.list .unit) rT
                    .ok { ty := .list A, irTy := some (.list .unit), expr := .kept (.cons .unitLit irT) }
                | some tA => do
                    let rH ← lowerNext chain ec h (some A)
                    let irH ← expectIR tA rH
                    let irT ← expectIR (.list tA) rT
                    .ok { ty := .list A, irTy := some (.list tA), expr := .kept (.cons irH irT) }
            | _ => .error .expectedList
        | .error err => .error err
    | .listRec C z c scr, exp =>
        match extNormTy normFuel S C with
        | none => .error (.fuelExhausted chain)
        | some C' =>
            match hC : eraseCoreTy C' with
            | .error err => .error err
            | .ok none => finishLower exp { ty := C'.tsubst1 scr, irTy := none, expr := .erased }
            | .ok (some T) => do
                let rScr ← lowerNext chain ec scr none
                match rScr.ty with
                | .list A =>
                    match hA : eraseCoreTy A with
                    | .error err => .error err
                    | .ok eA => do
                        let irScr ← expectIR (.list (eA.getD .unit)) rScr
                        let rZ ← lowerNext chain ec z (some (C'.tsubst1 .nil))
                        let irZ ← expectIR T rZ
                        let irC ← lowerListBranch ec A C' eA (eraseCoreTy_ok_eq hA).symm T
                          (eraseCoreTy_ok_eq hC).symm
                          (fun ecC => lowerNext chain ecC c (some (C'.tsubst TSub.listStep)))
                        finishLower exp
                          { ty := C'.tsubst1 scr, irTy := some T, expr := .kept (.listFold irZ irC irScr) }
                | _ => .error .expectedList
    | .s1Rec C b l x, exp =>
        match extWhnfTm normFuel S (.s1Rec C b l x) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .s1Rec C b l x then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .suspRec C nTerm sTerm m x, exp =>
        match extWhnfTm normFuel S (.suspRec C nTerm sTerm m x) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .suspRec C nTerm sTerm m x then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .coeSusp A r r' b, exp =>
        match extWhnfTm normFuel S (.coeSusp A r r' b) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .coeSusp A r r' b then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .truncRec C f sq x, exp =>
        match extWhnfTm normFuel S (.truncRec C f sq x) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .truncRec C f sq x then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .coeTrunc A r r' b, exp =>
        match extWhnfTm normFuel S (.coeTrunc A r r' b) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .coeTrunc A r r' b then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .cEmpty _, _ | .cUnit _, _ | .cBool _, _ | .cNat _, _ | .cU _ _, _
    | .cSum _ _, _ | .cPi _ _, _ | .cSigma _ _, _ | .cPathP _ _ _, _ | .cGlue _ _ _ _, _
    | .lift _, _ | .cList _, _ | .base, _ | .loop _, _ | .cS1 _, _
    | .north, _ | .south, _ | .merid _ _, _ | .cSusp _, _
    | .inTrunc _, _ | .squash _ _ _, _ | .cTrunc _, _ =>
        .error (.liveCubicalOp chain)

/-- Fuel-bounded certified lowerer (`fuel` bounds transparent `.const` unfolding,
    static cubical residualization, and `F3` type normalization; strictly lazy in `fuel`). -/
def lowerTm (liftBool : Bool := false) : Nat → Sig → List DeclId → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
    ECtx n Γ irΓ → Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ)
  | 0, _, chain, _, _, _, _, _, _ => .error (.fuelExhausted chain)
  | fuel + 1, S, chain, _, _, _, ec, t, expected =>
      lowerTmWith liftBool (fuel + 1)
        (fun ch {_ _ _} ec' t' exp' => lowerTm liftBool fuel S ch ec' t' exp')
        S chain ec t expected


/-! ## 7. Soundness Proof (`lowerTmWith_sound`, `lowerTm_sound`) -/

private theorem tm_dshift_tsubst_dshift {d m n : Nat} (γ : TSub d m n) (t : Tm d n) :
    t.dshift.tsubst (TSub.dshift γ) = (t.tsubst γ).dshift := by
  rw [Tm.dshift, Tm.dshift, Tm.tsubst_dsubst_comm]; rfl

private theorem subValid_natStep {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} (hΓ : CtxWf S Φ Γ) (hC : TyWf S Φ (.snoc Γ .nat) C) :
    SubValid S Φ (.snoc (.snoc Γ .nat) C) (.snoc Γ .nat) TSub.natStep := by
  intro x
  have hCtx : CtxWf S Φ (.snoc (.snoc Γ .nat) C) := .snoc (.snoc hΓ (.nat hΓ)) hC
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc (.snoc Γ .nat) C) (.succ (.var 1)) .nat
    have hv : HasType S Φ (.snoc (.snoc Γ .nat) C) (.var 1) .nat := .var hCtx 1
    exact .succ hv
  · change HasType S Φ (.snoc (.snoc Γ .nat) C) (.var j.succ.succ)
      ((Γ.lookup j).tshift.tsubst TSub.natStep)
    have hEq : (Γ.lookup j).tshift.tsubst TSub.natStep = (Γ.lookup j).tshift.tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.natStep (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) (TRen.comp TRen.shift TRen.shift) := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen, ← Ty.tren_comp]
    rw [hEq]
    exact .var hCtx j.succ.succ

private theorem subValid_inlSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) :
    SubValid S Φ (.snoc Γ A) (.snoc Γ (.sum A B)) TSub.inlSub := by
  intro x
  have hCtx : CtxWf S Φ (.snoc Γ A) := .snoc hA.ctxWf hA
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ A) (.inl (.var 0)) ((Ty.sum A B).tshift.tsubst TSub.inlSub)
    have hEq : (Ty.sum A B).tshift.tsubst TSub.inlSub = .sum A.tshift B.tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.inlSub (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) TRen.shift := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen]; rfl
    rw [hEq]
    exact .inl (TyWf.tshift hA.ctxWf hA hA) (TyWf.tshift hA.ctxWf hA hB) (.var hCtx 0)
  · change HasType S Φ (.snoc Γ A) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inlSub)
    have hEq : (Γ.lookup j).tshift.tsubst TSub.inlSub = (Γ.lookup j).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.inlSub (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) TRen.shift := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen]
    rw [hEq]
    exact .var hCtx j.succ

private theorem subValid_inrSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) :
    SubValid S Φ (.snoc Γ B) (.snoc Γ (.sum A B)) TSub.inrSub := by
  intro x
  have hCtx : CtxWf S Φ (.snoc Γ B) := .snoc hB.ctxWf hB
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ B) (.inr (.var 0)) ((Ty.sum A B).tshift.tsubst TSub.inrSub)
    have hEq : (Ty.sum A B).tshift.tsubst TSub.inrSub = .sum A.tshift B.tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.inrSub (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) TRen.shift := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen]; rfl
    rw [hEq]
    exact .inr (TyWf.tshift hB.ctxWf hB hA) (TyWf.tshift hB.ctxWf hB hB) (.var hCtx 0)
  · change HasType S Φ (.snoc Γ B) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inrSub)
    have hEq : (Γ.lookup j).tshift.tsubst TSub.inrSub = (Γ.lookup j).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.inrSub (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) TRen.shift := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen]
    rw [hEq]
    exact .var hCtx j.succ

private theorem subValid_listStep {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)} (hA : TyWf S Φ Γ A) (hC : TyWf S Φ (.snoc Γ (.list A)) C) :
    SubValid S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
      (.snoc Γ (.list A)) TSub.listStep := by
  intro x
  have hΓ := hA.ctxWf
  have hAs : TyWf S Φ (.snoc Γ A) A.tshift := hA.tshift hΓ hA
  have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) := .snoc (.snoc hΓ hA) (.list hAs)
  have hCm : TyWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive) :=
    hC.tren hΓ2 (RenValid.listMotive Γ A)
  have hCtx : CtxWf S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive)) :=
    .snoc hΓ2 hCm
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ _ (.cons (.var 2) (.var 1)) ((Ty.list A).tshift.tsubst TSub.listStep)
    have hEq : (Ty.list A).tshift.tsubst TSub.listStep = .list A.tshift.tshift.tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.listStep (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift)) := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen, ← Ty.tren_comp, ← Ty.tren_comp]; rfl
    rw [hEq]
    have hv2 : HasType S Φ _ (.var 2) A.tshift.tshift.tshift := .var hCtx 2
    have hv1 : HasType S Φ _ (.var 1) (.list A.tshift.tshift.tshift) := .var hCtx 1
    exact .cons hv2 hv1
  · change HasType S Φ _ (.var j.succ.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.listStep)
    have hEq : (Γ.lookup j).tshift.tsubst TSub.listStep = (Γ.lookup j).tshift.tshift.tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.listStep (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift)) := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen, ← Ty.tren_comp, ← Ty.tren_comp]
    rw [hEq]
    exact .var hCtx j.succ.succ.succ

private theorem liftBool_com_branch_hasType {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {C : Ty 1 (n + 1)} {scr p1 p2 : Tm 1 n}
    {r r' : Dim 0} {φ : Cof 0} {t1 : Tm 1 n} {b1 : Tm 0 n} {T_true : Ty 0 n}
    {scr0 : Tm 0 n} {C0 : Ty 1 n}
    (ht : HasType S [] Γ (.com (.el (.papp (.boolRec C scr p1 p2) (.var 0))) r r' φ t1 b1) T_true)
    (href : isRefutable0 φ = true)
    (hscr : tryUnshiftTm0 scr = some scr0)
    (hC0 : tryUnshiftTyVar0 C = some C0) :
    HasType S [] Γ scr0 .bool ∧
    HasType S [] Γ (.com (.el (.papp p1 (.var 0))) r r' φ t1 b1)
      ((Ty.el (.papp p1 (.var 0))).dsubst1 r') ∧
    HasType S [] Γ (.com (.el (.papp p2 (.var 0))) r r' φ t1 b1)
      ((Ty.el (.papp p2 (.var 0))).dsubst1 r') ∧
    TyEq S [] Γ ((Ty.el (.papp p1 (.var 0))).dsubst1 r') T_true ∧
    TyEq S [] Γ ((Ty.el (.papp p2 (.var 0))).dsubst1 r')
      ((Ty.el (.papp p1 (.var 0))).dsubst1 r') := by
  let A : Ty 1 n := .el (.papp (.boolRec C scr p1 p2) (.var 0))
  let A1 : Ty 1 n := .el (.papp p1 (.var 0))
  let A2 : Ty 1 n := .el (.papp p2 (.var 0))
  obtain ⟨hAwf, ht1, hb1, _, hTyEq⟩ := ht.inv_com hSig
  obtain ⟨l, hpapp⟩ := hAwf.inv_el
  obtain ⟨Ap, a0, a1, hbr, hApEq⟩ := hpapp.inv_papp hSig
  obtain ⟨_, hscrD, hp1, hp2, hCEq⟩ := hbr.inv_boolRec hSig
  have hscrEq : scr0.dshift = scr := tryUnshiftTm0_sound hscr
  have hC0Eq : C0.tshift = C := tryUnshiftTyVar0_sound hC0
  have htsub_tshift : ∀ (u : Tm 1 n), C.tsubst1 u = C0 := by
    intro u
    rw [← hC0Eq, Ty.tsubst1, Ty.tshift, Ty.tsubst_tren]
    have hcomp : (fun k => TSub.single u (TRen.shift k)) = TSub.id := by funext k; rfl
    rw [hcomp, Ty.tsubst_id]
  rw [htsub_tshift scr] at hCEq
  rw [htsub_tshift .true] at hp1
  rw [htsub_tshift .false] at hp2
  have hp1' : HasType S [] Γ.dshift p1 (.pathP Ap a0 a1) := .conv hp1 hCEq
  have hp2' : HasType S [] Γ.dshift p2 (.pathP Ap a0 a1) := .conv hp2 hCEq
  have hA1 : TyWf S [] Γ.dshift A1 := TyWf.el (.conv (.papp hp1' (.var 0)) hApEq)
  have hA2 : TyWf S [] Γ.dshift A2 := TyWf.el (.conv (.papp hp2' (.var 0)) hApEq)
  have hscr0 : HasType S [] Γ scr0 .bool := by
    have h0 := hscrD.dsubst (DSub.single (.zero (d := 0)))
    rw [← hscrEq] at h0
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id,
      Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Ty.dsubst] at h0
    exact h0
  have hEndEq : ∀ (q : Dim 0) (p : Tm 1 n),
      HasType S [] Γ.dshift p (.pathP Ap a0 a1) →
      TyEq S [] Γ (A.dsubst1 q) ((Ty.el (.papp p (.var 0))).dsubst1 q) := by
    intro q p hp
    have hApAt : (Ap.dsubst (DSub.lift (DSub.single q))).dsubst1 q = (Ap.dsubst1 (.var 0)).dsubst1 q := by
      simp only [Ty.dsubst1, Ty.dsubst_comp]
      congr 1; funext j
      refine Fin.cases rfl (fun k => ?_) j
      have hk : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt))
      subst hk
      cases q with
      | zero => rfl
      | one => rfl
      | var i => exact Fin.elim0 i
    have hApEqQ : TyEq S [] Γ ((Ap.dsubst (DSub.lift (DSub.single q))).dsubst1 q) (.u l) := by
      have h0 := hApEq.dsubst (DSub.single q)
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst] at h0
      rw [hApAt]; exact h0
    have hbrQ : HasType S [] Γ ((Tm.boolRec C scr p1 p2).dsubst1 q)
        (.pathP (Ap.dsubst (DSub.lift (DSub.single q))) (a0.dsubst1 q) (a1.dsubst1 q)) := by
      have h0 := hbr.dsubst (DSub.single q)
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst] at h0
      exact h0
    have hpQ : HasType S [] Γ (p.dsubst1 q)
        (.pathP (Ap.dsubst (DSub.lift (DSub.single q))) (a0.dsubst1 q) (a1.dsubst1 q)) := by
      have h0 := hp.dsubst (DSub.single q)
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst] at h0
      exact h0
    cases q with
    | zero =>
        have e1 := (TmEq.papp_zero hbrQ).conv hApEqQ
        have e2 := (TmEq.papp_zero hpQ).conv hApEqQ
        exact TyEq.el_cong (e1.trans e2.sym)
    | one =>
        have e1 := (TmEq.papp_one hbrQ).conv hApEqQ
        have e2 := (TmEq.papp_one hpQ).conv hApEqQ
        exact TyEq.el_cong (e1.trans e2.sym)
    | var i => exact Fin.elim0 i
  have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
  have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
  have hEqr1 := hEndEq r p1 hp1'
  have hEqr2 := hEndEq r p2 hp2'
  have hEqr'1 := hEndEq r' p1 hp1'
  have hEqr'2 := hEndEq r' p2 hp2'
  have ht1_1 : HasType S [φ.dshift] Γ.dshift t1 A1 :=
    .conv ht1 (.absurd hbotD (hAwf.faceCons _) (hA1.faceCons _))
  have hb1_1 : HasType S [] Γ b1 (A1.dsubst1 r) := .conv hb1 hEqr1
  have hcap_1 : TmEq S [φ] Γ (t1.dsubst1 r) b1 (A1.dsubst1 r) :=
    .absurd hbot (ht1_1.dsubst1_face r) (hb1_1.faceCons _)
  have ht1_2 : HasType S [φ.dshift] Γ.dshift t1 A2 :=
    .conv ht1 (.absurd hbotD (hAwf.faceCons _) (hA2.faceCons _))
  have hb1_2 : HasType S [] Γ b1 (A2.dsubst1 r) := .conv hb1 hEqr2
  have hcap_2 : TmEq S [φ] Γ (t1.dsubst1 r) b1 (A2.dsubst1 r) :=
    .absurd hbot (ht1_2.dsubst1_face r) (hb1_2.faceCons _)
  exact ⟨hscr0, .com hA1 ht1_1 hb1_1 hcap_1, .com hA2 ht1_2 hb1_2 hcap_2,
    hEqr'1.sym.trans hTyEq, hEqr'2.sym.trans hEqr'1⟩

private theorem lowerTmWith_sound {S : Sig} (hSig : SigWf S)
    (liftBool : Bool) (normFuel : Nat)
    {lowerNext : List DeclId → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
      ECtx n Γ irΓ → Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ)}
    (ihNext : ∀ {ch : List DeclId} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
      {ec : ECtx n Γ irΓ} {t : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)}
      {res : LowerRes n irΓ},
      HasType S [] Γ t T_true → (∀ E, exp = some E → T_true = E) →
      lowerNext ch ec t exp = .ok res → LowerSound S ec t T_true exp res)
    {chain : List DeclId} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) {T_true : Ty 0 n} (exp : Option (Ty 0 n))
    {res : LowerRes n irΓ}
    (ht : HasType S [] Γ t T_true) (hExp : ∀ E, exp = some E → T_true = E)
    (h : lowerTmWith liftBool normFuel lowerNext S chain ec t exp = .ok res) :
    LowerSound S ec t T_true exp res := by
  let ihSub : ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
      (ec : ECtx n Γ irΓ) (t : Tm 0 n) {T_true : Ty 0 n} (exp : Option (Ty 0 n))
      {res : LowerRes n irΓ},
      HasType S [] Γ t T_true → (∀ E, exp = some E → T_true = E) →
      lowerNext chain ec t exp = .ok res → LowerSound S ec t T_true exp res :=
    fun {_ _ _} _ _ {_} _ {_} ht' hExp' h' => ihNext ht' hExp' h'
  -- Step 1: peel the top-level expected-type normalization + erasure short-circuit.
  suffices hBody : ∀ {T_b : Ty 0 n} (exp_b : Option (Ty 0 n)),
      HasType S [] Γ t T_b →
      (∀ E, exp_b = some E → T_b = E ∧ E.isF2Skeleton = true) →
      lowerTmWith.lowerBody liftBool normFuel lowerNext S chain ec t exp_b = .ok res →
      LowerSound S ec t T_b exp_b res by
    unfold lowerTmWith at h
    cases exp with
    | none => exact hBody none ht (fun _ h0 => nomatch h0) h
    | some E =>
        dsimp only at h
        have hTE := hExp E rfl; subst T_true
        cases hNormE : extNormTy normFuel S E with
        | none => rw [hNormE] at h; cases h
        | some E' =>
            rw [hNormE] at h; dsimp only at h
            obtain ⟨hEE', _⟩ := (extNormTy_red normFuel S hNormE).sound hSig (ht.tyWf hSig)
            have htE' : HasType S [] Γ t E' := .conv ht hEE'
            cases hErE : eraseCoreTy E' with
            | error err => rw [hErE] at h; cases h
            | ok eE =>
                cases eE with
                | none =>
                    rw [hErE] at h; injection h with hr; subst hr
                    refine ⟨eraseCoreTy_ok_eq hErE, hEE'.sym, ?_, ?_⟩
                    · intro E0 hEq hf2
                      injection hEq with hEq; subst hEq
                      have hid := extNormTy_id_of_f2 normFuel S hf2
                      rw [hid] at hNormE; injection hNormE with he; exact he.symm
                    · intro γ ρ hρ
                      exact extRelSh_erased (eraseCoreTy_ok_eq hErE).symm (htE'.tsubst .nil hρ.subValid)
                | some _ =>
                    rw [hErE] at h
                    have hf2E' := eraseCoreTy_ok_f2 hErE
                    obtain ⟨hIr, hRTy, hRExp, hRRel⟩ :=
                      hBody (some E') htE' (fun _ h0 => by cases h0; exact ⟨rfl, hf2E'⟩) h
                    refine ⟨hIr, hRTy.trans hEE'.sym, ?_, hRRel⟩
                    intro E0 hEq hf2
                    injection hEq with hEq; subst hEq
                    have hid := extNormTy_id_of_f2 normFuel S hf2
                    rw [hid] at hNormE; injection hNormE with he; subst he
                    exact hRExp E rfl hf2
  intro T_b exp_b ht_b hExp_b hB
  have hExpOnly : ∀ E, exp_b = some E → T_b = E := fun E h0 => (hExp_b E h0).1
  match t with
  | .var x =>
      simp only [lowerTmWith.lowerBody] at hB
      have hInv := ht_b.inv_var hSig
      cases hL : ec.lookup x with
      | erased hEr =>
          rw [hL] at hB
          refine finishLower_sound hSig exp_b hExpOnly ⟨hEr.symm, hInv, (fun _ h _ => nomatch h), ?_⟩ hB
          intro γ ρ hρ
          have hLk := hρ.lookup_sound ec x
          rw [hL] at hLk
          exact extRelSh_erased hEr hLk
      | kept T hEr m =>
          rw [hL] at hB
          refine finishLower_sound hSig exp_b hExpOnly ⟨hEr.symm, hInv, (fun _ h _ => nomatch h), ?_⟩ hB
          intro γ ρ hρ
          have hLk := hρ.lookup_sound ec x
          rw [hL] at hLk
          exact hLk
  | .const c ls =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hc : S.lookup c with
      | none => rw [hc] at hB; cases hB
      | some decl =>
          cases decl with
          | mk A kind u =>
              cases kind with
              | axiomDecl => rw [hc] at hB; cases hB
              | opaqueDecl _ => rw [hc] at hB; cases hB
              | defDecl body =>
                  rw [hc] at hB
                  dsimp only at hB
                  obtain ⟨decl', hc', hlen, hTyEq⟩ := ht_b.inv_const hSig
                  rw [hc] at hc'; injection hc' with hd; subst hd
                  dsimp only at hlen hTyEq
                  simp only [hlen, ↓reduceIte] at hB
                  cases hNormA : extNormTy normFuel S (A.lsubst ls) with
                  | none => rw [hNormA] at hB; cases hB
                  | some A' =>
                      rw [hNormA] at hB; dsimp only at hB
                      have hBodyTy : HasType S [] .nil (body.lsubst ls) (A.lsubst ls) :=
                        (sigWf_lookup_def hSig hc).2.2.lsubst ls
                      obtain ⟨hAA', _⟩ := (extNormTy_red normFuel S hNormA).sound hSig (hBodyTy.tyWf hSig)
                      have hBodyTy' : HasType S [] .nil (body.lsubst ls) A' := .conv hBodyTy hAA'
                      have hTyEq' : TyEq S [] Γ (A'.closedShift (d := 0) (n := n)) T_b :=
                        (tyEq_closedShift ht_b.ctxWf hAA'.sym).trans hTyEq
                      cases hA : eraseCoreTy A' with
                      | error err => rw [hA] at hB; cases hB
                      | ok eA =>
                          cases eA with
                          | none =>
                              rw [hA] at hB
                              have hErShift : eraseTyOpt (A'.closedShift (d := 0) (n := n)) = none := by
                                rw [eraseTyOpt_closedShift]; exact (eraseCoreTy_ok_eq hA).symm
                              refine finishLower_sound hSig exp_b hExpOnly
                                ⟨hErShift.symm, hTyEq', (fun _ h _ => nomatch h), ?_⟩ hB
                              intro γ ρ hρ
                              have hConstA' : HasType S [] Γ (.const c ls) (A'.closedShift (d := 0) (n := n)) :=
                                .conv (.const ht_b.ctxWf hc hlen) (tyEq_closedShift ht_b.ctxWf hAA')
                              exact extRelSh_erased hErShift (hConstA'.tsubst .nil hρ.subValid)
                          | some T =>
                              rw [hA] at hB
                              obtain ⟨rBody, hrBody, hFin⟩ := except_ok_bind hB
                              obtain ⟨hBodyIr, _, hBodyTyEq, hBodyRel⟩ :=
                                ihNext hBodyTy' (fun _ h => by cases h; rfl) hrBody
                              have hBodyEqA : rBody.ty = A' := hBodyTyEq A' rfl (eraseCoreTy_ok_f2 hA)
                              have hIrShift : rBody.irTy = eraseTyOpt (A'.closedShift (d := 0) (n := n)) := by
                                rw [eraseTyOpt_closedShift, ← hBodyEqA]; exact hBodyIr
                              refine finishLower_sound hSig exp_b hExpOnly
                                ⟨hIrShift, hTyEq', (fun _ h _ => nomatch h), ?_⟩ hFin
                              intro γ ρ hρ
                              have hATsub : (A'.closedShift (d := 0) (n := n)).tsubst γ = A' := by
                                unfold Ty.closedShift
                                rw [Ty.tsubst_tren]
                                have hd : DSub.closed (d := 0) = DSub.id := funext (fun i => Fin.elim0 i)
                                have hcomp : (fun x => γ (TRen.closed (n := n) x)) = TSub.id :=
                                  funext (fun i => Fin.elim0 i)
                                rw [hd, Ty.dsubst_id, hcomp, Ty.tsubst_id]
                              rw [Tm.tsubst, hATsub, eraseShape_closedShift, OptIRExpr.eval_weakenClosed]
                              have hbr := hBodyRel TSub.id () trivial
                              rw [hBodyEqA, Ty.tsubst_id, Tm.tsubst_id] at hbr
                              have hcTy : HasType S [] .nil (.const c ls) A' := by
                                have h0 : HasType S [] .nil (.const c ls) (A.lsubst ls).closedShift :=
                                  HasType.const (S := S) (d := 0) (n := 0) (Φ := []) .nil hc hlen
                                rw [ty_closedShift_zero] at h0
                                exact .conv h0 hAA'
                              have hdelta : TmEq S [] .nil (.const c ls) (body.lsubst ls) A' := by
                                have h0 : TmEq S [] .nil (.const c ls) (body.lsubst ls).closedShift (A.lsubst ls).closedShift :=
                                  TmEq.const_delta (S := S) (d := 0) (n := 0) (Φ := []) .nil hc hlen
                                rw [tm_closedShift_zero, ty_closedShift_zero] at h0
                                exact TmEq.conv h0 hAA'
                              exact ExtRelSh.expand hSig hcTy (.single (.const_def hc hlen)) hdelta hbr
  | .emptyRec _ _ => simp [lowerTmWith.lowerBody] at hB
  | .tt =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, (hasType_inv_ground ht_b).1 rfl, (fun _ h _ => nomatch h), ?_⟩ hB
      intro γ ρ _
      exact ⟨.tt .nil, .refl (.unit .nil), .refl, .refl (.tt .nil)⟩
  | .true =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, (hasType_inv_ground ht_b).2.1 rfl, (fun _ h _ => nomatch h), ?_⟩ hB
      intro γ ρ _
      exact ⟨.true .nil, .refl (.bool .nil), .refl, .refl (.true .nil)⟩
  | .false =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, (hasType_inv_ground ht_b).2.2.1 rfl, (fun _ h _ => nomatch h), ?_⟩ hB
      intro γ ρ _
      exact ⟨.false .nil, .refl (.bool .nil), .refl, .refl (.false .nil)⟩
  | .zero =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, (hasType_inv_ground ht_b).2.2.2 rfl, (fun _ h _ => nomatch h), ?_⟩ hB
      intro γ ρ _
      exact ⟨.zero .nil, .refl (.nat .nil), .zero .refl, .refl (.zero .nil)⟩
  | .succ u =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨rU, hrU, h1⟩ := except_ok_bind hB
      obtain ⟨irU, hirU, hFin⟩ := except_ok_bind h1
      obtain ⟨hu, hTyEq⟩ := ht_b.inv_succ hSig
      have hSU := ihSub ec u (some .nat) hu (fun _ h => by cases h; rfl) hrU
      refine finishLower_sound hSig exp_b hExpOnly ⟨rfl, hTyEq, (fun _ h _ => nomatch h), ?_⟩ hFin
      intro γ ρ hρ
      have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
      rw [hSU.2.2.1 .nat rfl rfl] at hRelU
      exact ⟨.succ hRelU.1, .refl (.nat .nil), .succ .refl hRelU.2.2.1, .succ_cong hRelU.2.2.2⟩
  | .boolRec C scr u0 u1 =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨hCwf, hScrTy, h0Ty, h1Ty, hTyEq⟩ := ht_b.inv_boolRec hSig
      cases hNormC : extNormTy normFuel S C with
      | none => rw [hNormC] at hB; cases hB
      | some C' =>
          rw [hNormC] at hB; dsimp only at hB
          obtain ⟨hCC', hC'wf⟩ := (extNormTy_red normFuel S hNormC).sound hSig hCwf
          have h0Ty' : HasType S [] Γ u0 (C'.tsubst1 .true) :=
            .conv h0Ty (hCC'.tsubst1 ht_b.ctxWf (.true ht_b.ctxWf))
          have h1Ty' : HasType S [] Γ u1 (C'.tsubst1 .false) :=
            .conv h1Ty (hCC'.tsubst1 ht_b.ctxWf (.false ht_b.ctxWf))
          have hTyEq' : TyEq S [] Γ (C'.tsubst1 scr) T_b :=
            (hCC'.sym.tsubst1 ht_b.ctxWf hScrTy).trans hTyEq
          obtain ⟨eC, hEC, h1⟩ := except_ok_bind hB
          have hECeq := eraseCoreTy_ok_eq hEC
          have hC'f2 := eraseCoreTy_ok_f2 hEC
          cases eC with
          | none =>
              have hEr : eraseTyOpt (C'.tsubst1 scr) = none := by rw [eraseTyOpt_tsubst1]; exact hECeq.symm
              refine finishLower_sound hSig exp_b hExpOnly ⟨hEr.symm, hTyEq', (fun _ h _ => nomatch h), ?_⟩ h1
              intro γ ρ hρ
              have hTerm' : HasType S [] Γ (.boolRec C scr u0 u1) (C'.tsubst1 scr) :=
                .conv (.boolRec hCwf hScrTy h0Ty h1Ty) (hCC'.tsubst1 ht_b.ctxWf hScrTy)
              exact extRelSh_erased hEr (hTerm'.tsubst .nil hρ.subValid)
          | some T =>
              obtain ⟨rScr, hrScr, h2⟩ := except_ok_bind h1
              obtain ⟨irScr, hirScr, h3⟩ := except_ok_bind h2
              obtain ⟨r0, hr0, h4⟩ := except_ok_bind h3
              obtain ⟨ir0, hir0, h5⟩ := except_ok_bind h4
              obtain ⟨r1, hr1, h6⟩ := except_ok_bind h5
              obtain ⟨ir1, hir1, hFin⟩ := except_ok_bind h6
              have hSScr := ihSub ec scr (some .bool) hScrTy
                (fun _ h => by cases h; rfl) hrScr
              have hS0 := ihSub ec u0 (some (C'.tsubst1 .true)) h0Ty'
                (fun _ h => by cases h; rfl) hr0
              have hS1 := ihSub ec u1 (some (C'.tsubst1 .false)) h1Ty'
                (fun _ h => by cases h; rfl) hr1
              refine finishLower_sound hSig exp_b hExpOnly
                ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq', (fun _ h _ => nomatch h), ?_⟩ hFin
              intro γ ρ hρ
              have hSub := hρ.subValid
              have hCγ : TyWf S [] (.snoc .nil .bool) (C.tsubst (TSub.lift γ)) :=
                hCwf.tsubst (.snoc .nil (.bool .nil)) (hSub.lift .nil .bool (.bool .nil))
              have hC'γ : TyWf S [] (.snoc .nil .bool) (C'.tsubst (TSub.lift γ)) :=
                hC'wf.tsubst (.snoc .nil (.bool .nil)) (hSub.lift .nil .bool (.bool .nil))
              have hCC'γ : TyEq S [] (.snoc .nil .bool) (C.tsubst (TSub.lift γ)) (C'.tsubst (TSub.lift γ)) :=
                hCC'.tsubst (.snoc .nil (.bool .nil)) (hSub.lift .nil .bool (.bool .nil))
              have hScr' := hScrTy.tsubst .nil hSub
              have h0' := h0Ty.tsubst .nil hSub
              have h1' := h1Ty.tsubst .nil hSub
              rw [ty_tsubst_tsubst1] at h0' h1'
              have hRelScr := lowerRes_ir_extRelSh hSScr hirScr hρ
              rw [hSScr.2.2.1 .bool rfl rfl] at hRelScr
              have hRel0 := lowerRes_ir_extRelSh hS0 hir0 hρ
              rw [hS0.2.2.1 (C'.tsubst1 .true) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                eraseShape_tsubst1] at hRel0
              have hRel1 := lowerRes_ir_extRelSh hS1 hir1 hρ
              rw [hS1.2.2.1 (C'.tsubst1 .false) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                eraseShape_tsubst1] at hRel1
              rw [ty_tsubst_tsubst1] at hRel0 hRel1 ⊢
              rw [eraseShape_tsubst1]
              have hTerm : HasType S [] .nil
                  (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                  ((C'.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
                .conv (.boolRec hCγ hScr' h0' h1') (hCC'γ.tsubst1 .nil hScr')
              simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst]
              cases hb : irScr.eval ρ with
              | true =>
                  rw [hb] at hRelScr
                  simp only [↓reduceIte]
                  have hCeq := (TyEq.tsubst1_cong .nil hCγ hScr' hRelScr.2.2.2).sym
                  have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hScr' hRelScr.2.2.2).sym
                  have hst : CSteps S
                      (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                      (u0.tsubst γ) :=
                    (CSteps.boolRec hRelScr.2.2.1).trans (.single .boolRec_true)
                  have hteq : TmEq S [] .nil
                      (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                      (u0.tsubst γ) ((C'.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
                    ((TmEq.boolRec_cong (.refl hCγ) hRelScr.2.2.2 (.refl h0') (.refl h1')).trans
                      ((TmEq.boolRec_true hCγ h0' h1').conv hCeq)).conv (hCC'γ.tsubst1 .nil hScr')
                  exact ExtRelSh.expand hSig hTerm hst hteq (ExtRelSh.conv hC'eq hRel0)
              | false =>
                  rw [hb] at hRelScr
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hCeq := (TyEq.tsubst1_cong .nil hCγ hScr' hRelScr.2.2.2).sym
                  have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hScr' hRelScr.2.2.2).sym
                  have hst : CSteps S
                      (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                      (u1.tsubst γ) :=
                    (CSteps.boolRec hRelScr.2.2.1).trans (.single .boolRec_false)
                  have hteq : TmEq S [] .nil
                      (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                      (u1.tsubst γ) ((C'.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
                    ((TmEq.boolRec_cong (.refl hCγ) hRelScr.2.2.2 (.refl h0') (.refl h1')).trans
                      ((TmEq.boolRec_false hCγ h0' h1').conv hCeq)).conv (hCC'γ.tsubst1 .nil hScr')
                  exact ExtRelSh.expand hSig hTerm hst hteq (ExtRelSh.conv hC'eq hRel1)
  | .natRec C z s scr =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨hCwf, hZTy, hSTy, hScrTy, hTyEq⟩ := ht_b.inv_natRec hSig
      cases hNormC : extNormTy normFuel S C with
      | none => rw [hNormC] at hB; cases hB
      | some C' =>
          rw [hNormC] at hB; dsimp only at hB
          obtain ⟨hCC', hC'wf⟩ := (extNormTy_red normFuel S hNormC).sound hSig hCwf
          have hZTy' : HasType S [] Γ z (C'.tsubst1 .zero) :=
            .conv hZTy (hCC'.tsubst1 ht_b.ctxWf (.zero ht_b.ctxWf))
          have hSTy' : HasType S [] (.snoc (.snoc Γ .nat) C') s (C'.tsubst TSub.natStep) :=
            .conv (hSTy.ctxConv1 hC'wf hCC'.sym)
              (hCC'.tsubst (.snoc (.snoc ht_b.ctxWf (.nat ht_b.ctxWf)) hC'wf)
                (subValid_natStep ht_b.ctxWf hC'wf))
          have hTyEq' : TyEq S [] Γ (C'.tsubst1 scr) T_b :=
            (hCC'.sym.tsubst1 ht_b.ctxWf hScrTy).trans hTyEq
          split at hB
          · cases hB
          · next hC =>
              have hECeq := eraseCoreTy_ok_eq hC
              have hEr : eraseTyOpt (C'.tsubst1 scr) = none := by rw [eraseTyOpt_tsubst1]; exact hECeq.symm
              refine finishLower_sound hSig exp_b hExpOnly ⟨hEr.symm, hTyEq', (fun _ h _ => nomatch h), ?_⟩ hB
              intro γ ρ hρ
              have hTerm' : HasType S [] Γ (.natRec C z s scr) (C'.tsubst1 scr) :=
                .conv (.natRec hCwf hZTy hSTy hScrTy) (hCC'.tsubst1 ht_b.ctxWf hScrTy)
              exact extRelSh_erased hEr (hTerm'.tsubst .nil hρ.subValid)
          · next T hC =>
              have hECeq := eraseCoreTy_ok_eq hC
              have hC'f2 := eraseCoreTy_ok_f2 hC
              obtain ⟨rScr, hrScr, h1⟩ := except_ok_bind hB
              obtain ⟨irScr, hirScr, h2⟩ := except_ok_bind h1
              obtain ⟨rZ, hrZ, h3⟩ := except_ok_bind h2
              obtain ⟨irZ, hirZ, h4⟩ := except_ok_bind h3
              obtain ⟨rS, hrS, h5⟩ := except_ok_bind h4
              obtain ⟨irS, hirS, hFin⟩ := except_ok_bind h5
              let ec1 : ECtx (n + 1) (.snoc Γ .nat) (.nat :: irΓ) := .keep rfl ec
              let ec2 : ECtx (n + 2) (.snoc (.snoc Γ .nat) C') (T :: .nat :: irΓ) :=
                .keep hECeq.symm ec1
              have hSScr := ihSub ec scr (some .nat) hScrTy
                (fun _ h => by cases h; rfl) hrScr
              have hSZ := ihSub ec z (some (C'.tsubst1 .zero)) hZTy'
                (fun _ h => by cases h; rfl) hrZ
              have hSS := ihSub ec2 s (some (C'.tsubst TSub.natStep)) hSTy'
                (fun _ h => by cases h; rfl) hrS
              refine finishLower_sound hSig exp_b hExpOnly
                ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq', (fun _ h _ => nomatch h), ?_⟩ hFin
              intro γ ρ hρ
              have hSub := hρ.subValid
              let Cγ : Ty 0 1 := C.tsubst (TSub.lift γ)
              let C'γ : Ty 0 1 := C'.tsubst (TSub.lift γ)
              let z' : Tm 0 0 := z.tsubst γ
              let s' : Tm 0 2 := s.tsubst (TSub.lift2 γ)
              have hCγ : TyWf S [] (.snoc .nil .nat) Cγ :=
                hCwf.tsubst (.snoc .nil (.nat .nil)) (hSub.lift .nil .nat (.nat .nil))
              have hC'γ : TyWf S [] (.snoc .nil .nat) C'γ :=
                hC'wf.tsubst (.snoc .nil (.nat .nil)) (hSub.lift .nil .nat (.nat .nil))
              have hCC'γ : TyEq S [] (.snoc .nil .nat) Cγ C'γ :=
                hCC'.tsubst (.snoc .nil (.nat .nil)) (hSub.lift .nil .nat (.nat .nil))
              have hz' : HasType S [] .nil z' (Cγ.tsubst1 .zero) := by
                have h0 := hZTy.tsubst .nil hSub
                rw [ty_tsubst_tsubst1] at h0; exact h0
              have hs' : HasType S [] (.snoc (.snoc .nil .nat) Cγ) s' (Cγ.tsubst TSub.natStep) := by
                have hSub1 := hSub.lift .nil .nat (.nat .nil)
                have hSub2 := hSub1.lift (.snoc .nil (.nat .nil)) C hCγ
                have h0 := hSTy.tsubst (.snoc (.snoc .nil (.nat .nil)) hCγ) hSub2
                have hNatStep : (C.tsubst TSub.natStep).tsubst (TSub.lift (TSub.lift γ)) = Cγ.tsubst TSub.natStep := by
                  simp only [Cγ, Ty.tsubst_comp]
                  congr 1; funext x
                  refine Fin.cases rfl (fun j => ?_) x
                  simp only [TSub.comp, TSub.natStep, TSub.lift, Fin.cases_succ,
                    Tm.tsubst, Tm.tsubst_tren, Tm.tren_comp]
                  exact (Tm.tsubst_ofRen (TRen.shift ∘ TRen.shift) (γ j)).symm
                rw [hNatStep] at h0; exact h0
              have hRelZ : ExtRelSh S (C'γ.tsubst1 .zero) z' (eraseShape C') (some T) (irZ.eval ρ) := by
                have h0 := lowerRes_ir_extRelSh hSZ hirZ hρ
                rw [hSZ.2.2.1 (C'.tsubst1 .zero) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                  eraseShape_tsubst1, ty_tsubst_tsubst1] at h0; exact h0
              have hRelScr := lowerRes_ir_extRelSh hSScr hirScr hρ
              rw [hSScr.2.2.1 .nat rfl rfl] at hRelScr
              simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst, ty_tsubst_tsubst1, eraseShape_tsubst1]
              have hInd : ∀ (k : Nat) (w : Tm 0 0),
                  HasType S [] .nil w .nat → BigEval S .nat w (reifyNat k) →
                  ExtRelSh S (C'γ.tsubst1 w) (.natRec Cγ z' s' w) (eraseShape C') (some T)
                    (natFoldHost (irZ.eval ρ) (fun k' ih => irS.eval (ih, k', ρ)) k) := by
                intro k
                induction k with
                | zero =>
                    intro w hw hbw
                    cases hbw with
                    | zero hst =>
                        have hweq := (hst.preserves hSig hw).1
                        have hCeq := (TyEq.tsubst1_cong .nil hCγ hw hweq).sym
                        have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hw hweq).sym
                        have hRecTy : HasType S [] .nil (.natRec Cγ z' s' w) (C'γ.tsubst1 w) :=
                          .conv (.natRec hCγ hz' hs' hw) (hCC'γ.tsubst1 .nil hw)
                        have hRecSt : CSteps S (.natRec Cγ z' s' w) z' :=
                          (CSteps.natRec hst).trans (.single .natRec_zero)
                        have hRecEq : TmEq S [] .nil (.natRec Cγ z' s' w) z' (C'γ.tsubst1 w) :=
                          ((TmEq.natRec_cong hCγ (.refl hCγ) (.refl hz') (.refl hs') hweq).trans
                            ((TmEq.natRec_zero hCγ hz' hs').conv hCeq)).conv (hCC'γ.tsubst1 .nil hw)
                        exact ExtRelSh.expand hSig hRecTy hRecSt hRecEq (ExtRelSh.conv hC'eq hRelZ)
                | succ k ihk =>
                    intro w hw hbw
                    cases hbw with
                    | @succ _ u _ hst hbu =>
                        obtain ⟨hweq, htsucc⟩ := hst.preserves hSig hw
                        obtain ⟨hu, _⟩ := htsucc.inv_succ hSig
                        have hueq := hbu.tmEq_nat hSig hu
                        have hRelU : ExtRelSh S .nat u .nat (some .nat) k :=
                          ⟨hu, .refl (.nat .nil), hbu, hueq⟩
                        have hIH := ihk u hu hbu
                        let ihVal := natFoldHost (irZ.eval ρ) (fun k' ih => irS.eval (ih, k', ρ)) k
                        let ihTm := Tm.natRec Cγ z' s' u
                        let γ1 : TSub 0 0 (n + 1) := TSub.cons u γ
                        let γ2 : TSub 0 0 (n + 2) := TSub.cons ihTm γ1
                        have hSub1 : SubExtRel S ec1 γ1 (k, ρ) := by
                          refine ⟨?_, ?_⟩
                          · simp only [γ1, TSub.cons, Fin.cases_zero, Ty.tsubst, eraseShape]
                            exact hRelU
                          · rw [tsub_cons_tail]; exact hρ
                        have hSub2 : SubExtRel S ec2 γ2 (ihVal, k, ρ) := by
                          refine ⟨?_, ?_⟩
                          · simp only [γ2, TSub.cons, Fin.cases_zero]
                            rw [tsub_cons_tail, ty_tsubst_cons]
                            exact hIH
                          · rw [tsub_cons_tail]; exact hSub1
                        have hStepRel := lowerRes_ir_extRelSh hSS hirS hSub2
                        rw [hSS.2.2.1 (C'.tsubst TSub.natStep) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                          eraseShape_tsubst, tm_tsubst_cons2, ty_tsubst_natStep_cons2] at hStepRel
                        rw [natFoldHost_succ]
                        have hCeq := (TyEq.tsubst1_cong .nil hCγ hw hweq).sym
                        have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hw hweq).sym
                        have hRecTy : HasType S [] .nil (.natRec Cγ z' s' w) (C'γ.tsubst1 w) :=
                          .conv (.natRec hCγ hz' hs' hw) (hCC'γ.tsubst1 .nil hw)
                        have hRecSt : CSteps S (.natRec Cγ z' s' w) (s'.tsubst2 u ihTm) :=
                          (CSteps.natRec hst).trans (.single .natRec_succ)
                        have hRecEq : TmEq S [] .nil (.natRec Cγ z' s' w) (s'.tsubst2 u ihTm) (C'γ.tsubst1 w) :=
                          ((TmEq.natRec_cong hCγ (.refl hCγ) (.refl hz') (.refl hs') hweq).trans
                            ((TmEq.natRec_succ hCγ hz' hs' hu).conv hCeq)).conv (hCC'γ.tsubst1 .nil hw)
                        exact ExtRelSh.expand hSig hRecTy hRecSt hRecEq (ExtRelSh.conv hC'eq hStepRel)
              exact hInd (irScr.eval ρ) (scr.tsubst γ) hRelScr.1 hRelScr.2.2.1
  | .inl u =>
      cases exp_b with
      | none => simp [lowerTmWith.lowerBody] at hB
      | some E =>
          have hTE := hExpOnly E rfl; subst T_b
          cases E with
          | sum A B =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              obtain ⟨eB, hEB, h2⟩ := except_ok_bind h1
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hEBeq := eraseCoreTy_ok_eq hEB
              obtain ⟨A', B', _, _, hu', hSumEq⟩ := ht_b.inv_inl hSig
              obtain ⟨hA'A, _⟩ := hSumEq.sum_inj hSig
              have huA : HasType S [] Γ u A := .conv hu' hA'A
              cases eA with
              | none =>
                  injection h2 with hr; subst hr
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = none from hEAeq.symm, show (eraseShape B).toIR = eB from hEBeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hInlTy := ht_b.tsubst .nil hρ.subValid
                  refine ⟨hInlTy, A.tsubst γ, B.tsubst γ, .refl (hInlTy.tyWf hSig),
                    u.tsubst γ, .refl, .refl hInlTy, ?_⟩
                  rw [show (eraseShape A).toIR = none from hEAeq.symm]
                  exact ⟨rfl, huA.tsubst .nil hρ.subValid⟩
              | some tA =>
                  obtain ⟨rU, hrU, h3⟩ := except_ok_bind h2
                  obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                  injection h4 with hr; subst hr
                  have hSU := ihSub ec u (some A) huA
                    (fun _ h => by cases h; rfl) hrU
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm, show (eraseShape B).toIR = eB from hEBeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hInlTy := ht_b.tsubst .nil hρ.subValid
                  have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                  rw [hSU.2.2.1 A rfl (eraseCoreTy_ok_f2 hEA)] at hRelU
                  refine ⟨hInlTy, A.tsubst γ, B.tsubst γ, .refl (hInlTy.tyWf hSig),
                    u.tsubst γ, .refl, .refl hInlTy, ?_⟩
                  rw [show (eraseShape A).toIR = some tA from hEAeq.symm]
                  exact ⟨rfl, hRelU⟩
          | empty | unit | bool | nat | pi _ _ | sigma _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | list _ | s1 | susp _ | trunc _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .inr v =>
      cases exp_b with
      | none => simp [lowerTmWith.lowerBody] at hB
      | some E =>
          have hTE := hExpOnly E rfl; subst T_b
          cases E with
          | sum A B =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              obtain ⟨eB, hEB, h2⟩ := except_ok_bind h1
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hEBeq := eraseCoreTy_ok_eq hEB
              obtain ⟨A', B', _, _, hv', hSumEq⟩ := ht_b.inv_inr hSig
              obtain ⟨_, hB'B⟩ := hSumEq.sum_inj hSig
              have hvB : HasType S [] Γ v B := .conv hv' hB'B
              cases eB with
              | none =>
                  injection h2 with hr; subst hr
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = eA from hEAeq.symm, show (eraseShape B).toIR = none from hEBeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hInrTy := ht_b.tsubst .nil hρ.subValid
                  refine ⟨hInrTy, A.tsubst γ, B.tsubst γ, .refl (hInrTy.tyWf hSig),
                    v.tsubst γ, .refl, .refl hInrTy, ?_⟩
                  rw [show (eraseShape B).toIR = none from hEBeq.symm]
                  exact ⟨rfl, hvB.tsubst .nil hρ.subValid⟩
              | some tB =>
                  obtain ⟨rV, hrV, h3⟩ := except_ok_bind h2
                  obtain ⟨irV, hirV, h4⟩ := except_ok_bind h3
                  injection h4 with hr; subst hr
                  have hSV := ihSub ec v (some B) hvB
                    (fun _ h => by cases h; rfl) hrV
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = eA from hEAeq.symm, show (eraseShape B).toIR = some tB from hEBeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hInrTy := ht_b.tsubst .nil hρ.subValid
                  have hRelV := lowerRes_ir_extRelSh hSV hirV hρ
                  rw [hSV.2.2.1 B rfl (eraseCoreTy_ok_f2 hEB)] at hRelV
                  refine ⟨hInrTy, A.tsubst γ, B.tsubst γ, .refl (hInrTy.tyWf hSig),
                    v.tsubst γ, .refl, .refl hInrTy, ?_⟩
                  rw [show (eraseShape B).toIR = some tB from hEBeq.symm]
                  exact ⟨rfl, hRelV⟩
          | empty | unit | bool | nat | pi _ _ | sigma _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | list _ | s1 | susp _ | trunc _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .sumRec C u v scr =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨A0, B0, hA0wf, hB0wf, hCwf, huTy, hvTy, hScrTy, hTyEq⟩ := ht_b.inv_sumRec hSig
      cases hNormC : extNormTy normFuel S C with
      | none => rw [hNormC] at hB; cases hB
      | some C' =>
          rw [hNormC] at hB; dsimp only at hB
          obtain ⟨hCC', hC'wf⟩ := (extNormTy_red normFuel S hNormC).sound hSig hCwf
          have hTyEq' : TyEq S [] Γ (C'.tsubst1 scr) T_b :=
            (hCC'.sym.tsubst1 ht_b.ctxWf hScrTy).trans hTyEq
          obtain ⟨eC, hEC, h1⟩ := except_ok_bind hB
          have hECeq := eraseCoreTy_ok_eq hEC
          have hC'f2 := eraseCoreTy_ok_f2 hEC
          cases eC with
          | none =>
              have hEr : eraseTyOpt (C'.tsubst1 scr) = none := by rw [eraseTyOpt_tsubst1]; exact hECeq.symm
              refine finishLower_sound hSig exp_b hExpOnly ⟨hEr.symm, hTyEq', (fun _ h _ => nomatch h), ?_⟩ h1
              intro γ ρ hρ
              have hTerm' : HasType S [] Γ (.sumRec C u v scr) (C'.tsubst1 scr) :=
                .conv (.sumRec hA0wf hB0wf hCwf huTy hvTy hScrTy) (hCC'.tsubst1 ht_b.ctxWf hScrTy)
              exact extRelSh_erased hEr (hTerm'.tsubst .nil hρ.subValid)
          | some T =>
              obtain ⟨rScr, hrScr, h2⟩ := except_ok_bind h1
              have hSScr := ihSub ec scr none hScrTy (fun _ h => nomatch h) hrScr
              cases hRty : rScr.ty with
              | empty | unit | bool | nat | pi _ _ | sigma _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | list _ | s1 | susp _ | trunc _ =>
                  rw [hRty] at h2; cases h2
              | sum A B =>
                  rw [hRty] at h2
                  have hSumEq : TyEq S [] Γ (.sum A B) (.sum A0 B0) := by
                    rw [← hRty]; exact hSScr.2.1
                  obtain ⟨hAA0, hBB0⟩ := hSumEq.sum_inj hSig
                  have hAwf : TyWf S [] Γ A := (hAA0.tyWfs hSig).1
                  have hBwf : TyWf S [] Γ B := (hBB0.tyWfs hSig).1
                  have hCC'_AB : TyEq S [] (.snoc Γ (.sum A B)) C C' :=
                    hCC'.ctxConv1 (.sum hAwf hBwf) hSumEq
                  have huA : HasType S [] (.snoc Γ A) u (C.tsubst TSub.inlSub) :=
                    huTy.ctxConv1 hAwf hAA0
                  have hvB : HasType S [] (.snoc Γ B) v (C.tsubst TSub.inrSub) :=
                    hvTy.ctxConv1 hBwf hBB0
                  have huA' : HasType S [] (.snoc Γ A) u (C'.tsubst TSub.inlSub) :=
                    .conv huA (hCC'_AB.tsubst (.snoc hAwf.ctxWf hAwf) (subValid_inlSub hAwf hBwf))
                  have hvB' : HasType S [] (.snoc Γ B) v (C'.tsubst TSub.inrSub) :=
                    .conv hvB (hCC'_AB.tsubst (.snoc hBwf.ctxWf hBwf) (subValid_inrSub hAwf hBwf))
                  dsimp only at h2
                  split at h2
                  · cases h2
                  · cases h2
                  · next eA eB hA hB' =>
                      have hEAeq := eraseCoreTy_ok_eq hA
                      have hEBeq := eraseCoreTy_ok_eq hB'
                      obtain ⟨irScr, hirScr, h3⟩ := except_ok_bind h2
                      obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                      obtain ⟨irV, hirV, hFin⟩ := except_ok_bind h4
                      refine finishLower_sound hSig exp_b hExpOnly
                        ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq', (fun _ h _ => nomatch h), ?_⟩ hFin
                      intro γ ρ hρ
                      have hSub := hρ.subValid
                      let Cγ : Ty 0 1 := C.tsubst (TSub.lift γ)
                      let C'γ : Ty 0 1 := C'.tsubst (TSub.lift γ)
                      let u' : Tm 0 1 := u.tsubst (TSub.lift γ)
                      let v' : Tm 0 1 := v.tsubst (TSub.lift γ)
                      have hA' : TyWf S [] .nil (A.tsubst γ) := hAwf.tsubst .nil hSub
                      have hB'wf : TyWf S [] .nil (B.tsubst γ) := hBwf.tsubst .nil hSub
                      have hA0' : TyWf S [] .nil (A0.tsubst γ) := hA0wf.tsubst .nil hSub
                      have hB0' : TyWf S [] .nil (B0.tsubst γ) := hB0wf.tsubst .nil hSub
                      have hCγ0 : TyWf S [] (.snoc .nil (.sum (A0.tsubst γ) (B0.tsubst γ))) Cγ :=
                        hCwf.tsubst (.snoc .nil (.sum hA0' hB0')) (hSub.lift .nil (.sum A0 B0) (.sum hA0' hB0'))
                      have hCγ : TyWf S [] (.snoc .nil (.sum (A.tsubst γ) (B.tsubst γ))) Cγ :=
                        hCγ0.ctxConv1 (.sum hA' hB'wf) (hSumEq.tsubst .nil hSub)
                      have hCC'γ : TyEq S [] (.snoc .nil (.sum (A.tsubst γ) (B.tsubst γ))) Cγ C'γ :=
                        hCC'_AB.tsubst (.snoc .nil (.sum hA' hB'wf)) (hSub.lift .nil (.sum A B) (.sum hA' hB'wf))
                      have hC'γ : TyWf S [] (.snoc .nil (.sum (A.tsubst γ) (B.tsubst γ))) C'γ :=
                        (hCC'γ.tyWfs hSig).2
                      have hu' : HasType S [] (.snoc .nil (A.tsubst γ)) u' (Cγ.tsubst TSub.inlSub) := by
                        have h0 := huA.tsubst (.snoc .nil hA') (hSub.lift .nil A hA')
                        have hInl : (C.tsubst TSub.inlSub).tsubst (TSub.lift γ) = Cγ.tsubst TSub.inlSub := by
                          simp only [Cγ, Ty.tsubst_comp]; congr 1; funext x
                          refine Fin.cases rfl (fun j => ?_) x
                          simp only [TSub.comp, TSub.inlSub, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
                          exact (Tm.tsubst_ofRen TRen.shift (γ j)).symm
                        rw [hInl] at h0; exact h0
                      have hv' : HasType S [] (.snoc .nil (B.tsubst γ)) v' (Cγ.tsubst TSub.inrSub) := by
                        have h0 := hvB.tsubst (.snoc .nil hB'wf) (hSub.lift .nil B hB'wf)
                        have hInr : (C.tsubst TSub.inrSub).tsubst (TSub.lift γ) = Cγ.tsubst TSub.inrSub := by
                          simp only [Cγ, Ty.tsubst_comp]; congr 1; funext x
                          refine Fin.cases rfl (fun j => ?_) x
                          simp only [TSub.comp, TSub.inrSub, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
                          exact (Tm.tsubst_ofRen TRen.shift (γ j)).symm
                        rw [hInr] at h0; exact h0
                      have hRelScr0 := lowerRes_ir_extRelSh hSScr hirScr hρ
                      rw [hRty] at hRelScr0
                      have hRelScr := ExtRelSh.conv (hSumEq.sym.tsubst .nil hSub) hRelScr0
                      have hScrT := hRelScr.hasType
                      have hRecTy : HasType S [] .nil (.sumRec Cγ u' v' (scr.tsubst γ))
                          (C'γ.tsubst1 (scr.tsubst γ)) :=
                        .conv (.sumRec hA' hB'wf hCγ hu' hv' hScrT) (hCC'γ.tsubst1 .nil hScrT)
                      simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst, ty_tsubst_tsubst1, eraseShape_tsubst1]
                      cases hVal : irScr.eval ρ with
                      | inl aVal =>
                          rw [hVal] at hRelScr
                          obtain ⟨aTm, hstA, heqA, haRel⟩ := ExtRelSh.elim_sum hSig hRelScr
                          have hCeq := (TyEq.tsubst1_cong .nil hCγ hScrT heqA).sym
                          have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hScrT heqA).sym
                          have hRecSt : CSteps S (.sumRec Cγ u' v' (scr.tsubst γ)) (u'.tsubst1 aTm) :=
                            (CSteps.sumRec hstA).trans (.single .sumRec_inl)
                          have hRecEq : ∀ haTy : HasType S [] .nil aTm (A.tsubst γ),
                              TmEq S [] .nil (.sumRec Cγ u' v' (scr.tsubst γ)) (u'.tsubst1 aTm)
                                (C'γ.tsubst1 (scr.tsubst γ)) := fun haTy =>
                            ((TmEq.sumRec_cong hA' hB'wf (.refl hCγ) (.refl hu') (.refl hv') heqA).trans
                              ((TmEq.sumRec_inl hA' hB'wf hCγ hu' hv' haTy).conv hCeq)).conv
                              (hCC'γ.tsubst1 .nil hScrT)
                          cases eA with
                          | some tA' =>
                              simp only [lowerSumBranch, Option.getD_some] at hirU aVal ⊢
                              obtain ⟨rU, hrU, hExU⟩ := except_ok_bind hirU
                              have hSU := ihSub (.keep hEAeq.symm ec) u
                                (some (C'.tsubst TSub.inlSub)) huA' (fun _ h => by cases h; rfl) hrU
                              rw [show (eraseShape A).toIR = some tA' from hEAeq.symm] at haRel
                              obtain ⟨_, haExt⟩ := haRel
                              have hSubA : SubExtRel S (.keep hEAeq.symm ec) (TSub.cons aTm γ) (aVal, ρ) := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact haExt
                                · rw [tsub_cons_tail]; exact hρ
                              have hURel := lowerRes_ir_extRelSh hSU hExU hSubA
                              rw [hSU.2.2.1 (C'.tsubst TSub.inlSub) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                                eraseShape_tsubst, tm_tsubst_cons, ty_tsubst_inlSub_cons] at hURel
                              exact ExtRelSh.expand hSig hRecTy hRecSt (hRecEq haExt.hasType)
                                (ExtRelSh.conv hC'eq hURel)
                          | none =>
                              simp only [lowerSumBranch, Option.getD_none] at hirU aVal ⊢
                              obtain ⟨rU, hrU, h5⟩ := except_ok_bind hirU
                              obtain ⟨irU0, hExU, h6⟩ := except_ok_bind h5
                              injection h6 with hUeq; subst hUeq
                              have hSU := ihSub (.drop hEAeq.symm ec) u
                                (some (C'.tsubst TSub.inlSub)) huA' (fun _ h => by cases h; rfl) hrU
                              rw [show (eraseShape A).toIR = none from hEAeq.symm] at haRel
                              obtain ⟨_, haTy⟩ := haRel
                              have hSubA : SubExtRel S (.drop hEAeq.symm ec) (TSub.cons aTm γ) ρ := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact haTy
                                · rw [tsub_cons_tail]; exact hρ
                              have hURel := lowerRes_ir_extRelSh hSU hExU hSubA
                              rw [hSU.2.2.1 (C'.tsubst TSub.inlSub) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                                eraseShape_tsubst, tm_tsubst_cons, ty_tsubst_inlSub_cons] at hURel
                              rw [IRExpr.eval_weaken1]
                              exact ExtRelSh.expand hSig hRecTy hRecSt (hRecEq haTy)
                                (ExtRelSh.conv hC'eq hURel)
                      | inr bVal =>
                          rw [hVal] at hRelScr
                          obtain ⟨bTm, hstB, heqB, hbRel⟩ := ExtRelSh.elim_sum hSig hRelScr
                          have hCeq := (TyEq.tsubst1_cong .nil hCγ hScrT heqB).sym
                          have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hScrT heqB).sym
                          have hRecSt : CSteps S (.sumRec Cγ u' v' (scr.tsubst γ)) (v'.tsubst1 bTm) :=
                            (CSteps.sumRec hstB).trans (.single .sumRec_inr)
                          have hRecEq : ∀ hbTy : HasType S [] .nil bTm (B.tsubst γ),
                              TmEq S [] .nil (.sumRec Cγ u' v' (scr.tsubst γ)) (v'.tsubst1 bTm)
                                (C'γ.tsubst1 (scr.tsubst γ)) := fun hbTy =>
                            ((TmEq.sumRec_cong hA' hB'wf (.refl hCγ) (.refl hu') (.refl hv') heqB).trans
                              ((TmEq.sumRec_inr hA' hB'wf hCγ hu' hv' hbTy).conv hCeq)).conv
                              (hCC'γ.tsubst1 .nil hScrT)
                          cases eB with
                          | some tB' =>
                              simp only [lowerSumBranch, Option.getD_some] at hirV bVal ⊢
                              obtain ⟨rV, hrV, hExV⟩ := except_ok_bind hirV
                              have hSV := ihSub (.keep hEBeq.symm ec) v
                                (some (C'.tsubst TSub.inrSub)) hvB' (fun _ h => by cases h; rfl) hrV
                              rw [show (eraseShape B).toIR = some tB' from hEBeq.symm] at hbRel
                              obtain ⟨_, hbExt⟩ := hbRel
                              have hSubB : SubExtRel S (.keep hEBeq.symm ec) (TSub.cons bTm γ) (bVal, ρ) := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hbExt
                                · rw [tsub_cons_tail]; exact hρ
                              have hVRel := lowerRes_ir_extRelSh hSV hExV hSubB
                              rw [hSV.2.2.1 (C'.tsubst TSub.inrSub) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                                eraseShape_tsubst, tm_tsubst_cons, ty_tsubst_inrSub_cons] at hVRel
                              exact ExtRelSh.expand hSig hRecTy hRecSt (hRecEq hbExt.hasType)
                                (ExtRelSh.conv hC'eq hVRel)
                          | none =>
                              simp only [lowerSumBranch, Option.getD_none] at hirV bVal ⊢
                              obtain ⟨rV, hrV, h5⟩ := except_ok_bind hirV
                              obtain ⟨irV0, hExV, h6⟩ := except_ok_bind h5
                              injection h6 with hVeq; subst hVeq
                              have hSV := ihSub (.drop hEBeq.symm ec) v
                                (some (C'.tsubst TSub.inrSub)) hvB' (fun _ h => by cases h; rfl) hrV
                              rw [show (eraseShape B).toIR = none from hEBeq.symm] at hbRel
                              obtain ⟨_, hbTy⟩ := hbRel
                              have hSubB : SubExtRel S (.drop hEBeq.symm ec) (TSub.cons bTm γ) ρ := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hbTy
                                · rw [tsub_cons_tail]; exact hρ
                              have hVRel := lowerRes_ir_extRelSh hSV hExV hSubB
                              rw [hSV.2.2.1 (C'.tsubst TSub.inrSub) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                                eraseShape_tsubst, tm_tsubst_cons, ty_tsubst_inrSub_cons] at hVRel
                              rw [IRExpr.eval_weaken1]
                              exact ExtRelSh.expand hSig hRecTy hRecSt (hRecEq hbTy)
                                (ExtRelSh.conv hC'eq hVRel)
  | .lam A body =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨B0, hAwf, hBodyTy0, hPiEq⟩ := ht_b.inv_lam hSig
      cases hNormA : extNormTy normFuel S A with
      | none => rw [hNormA] at hB; cases hB
      | some A' =>
          rw [hNormA] at hB; dsimp only at hB
          obtain ⟨hAA', hA'wf⟩ := (extNormTy_red normFuel S hNormA).sound hSig hAwf
          have hBodyTyA' : HasType S [] (.snoc Γ A') body B0 := hBodyTy0.ctxConv1 hA'wf hAA'.sym
          have hPiEq' : TyEq S [] Γ (.pi A' B0) T_b :=
            (TyEq.pi hA'wf hAA'.sym (.refl (hBodyTyA'.tyWf hSig))).trans hPiEq
          split at hB
          · cases hB
          · next tA hA =>
              have hEAeq := eraseCoreTy_ok_eq hA
              cases exp_b with
              | some E =>
                  obtain ⟨hTE, hf2E⟩ := hExp_b E rfl; subst T_b
                  cases E with
                  | pi A0 B0' =>
                      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2E
                      obtain ⟨hA'A0, hB0B0'⟩ := hPiEq'.pi_inj hSig
                      have hBodyB' : HasType S [] (.snoc Γ A') body B0' := .conv hBodyTyA' hB0B0'
                      have hBodyB'_A : HasType S [] (.snoc Γ A) body B0' := hBodyB'.ctxConv1 hAwf hAA'
                      obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                      have hSB := ihSub (.keep hEAeq.symm ec) body (some B0')
                        hBodyB' (fun _ h => by cases h; rfl) hrB
                      have hRBty : rB.ty = B0' := hSB.2.2.1 B0' rfl hf2E.2
                      cases rB with
                      | mk rty rir rex =>
                          simp only at hRBty; subst hRBty
                          cases rex with
                          | erased =>
                              have hErB : eraseTyOpt rty = none := hSB.1.symm
                              have hPiSh : eraseShape (.pi A' rty) = .erased := eraseShape_pi_n hErB
                              refine finishLower_sound hSig (some (.pi A0 rty)) hExpOnly ?_ hFin
                              refine ⟨by simp [eraseTyOpt, hPiSh, EShape.toIR],
                                .pi hA'wf hA'A0 (.refl (hBodyB'.tyWf hSig)), (fun _ h _ => nomatch h), ?_⟩
                              intro γ ρ hρ
                              rw [hPiSh]
                              have hLamTy : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                                .conv (.lam hAwf hBodyB'_A) (.pi hAwf hAA' (.refl (hBodyB'_A.tyWf hSig)))
                              exact hLamTy.tsubst .nil hρ.subValid
                          | kept eB =>
                              rename_i tB
                              have hErB : eraseTyOpt rty = some tB := hSB.1.symm
                              have hPiSh : eraseShape (.pi A' rty) = .piKeep (eraseShape A') (eraseShape rty) :=
                                eraseShape_pi_ss hEAeq.symm hErB
                              change finishLower (some (.pi A0 rty)) ⟨.pi A' rty, some (.arr tA tB), .kept (.lam eB)⟩ = .ok res at hFin
                              refine finishLower_sound hSig (some (.pi A0 rty)) hExpOnly ?_ hFin
                              refine ⟨by simp only [eraseTyOpt, hPiSh, EShape.toIR]; rw [show (eraseShape A').toIR = some tA from hEAeq.symm, show (eraseShape rty).toIR = some tB from hErB],
                                .pi hA'wf hA'A0 (.refl (hBodyB'.tyWf hSig)), (fun _ h _ => nomatch h), ?_⟩
                              intro γ ρ hρ
                              have hLamTy0 : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                                .conv (.lam hAwf hBodyB'_A) (.pi hAwf hAA' (.refl (hBodyB'_A.tyWf hSig)))
                              have hLamTy := hLamTy0.tsubst .nil hρ.subValid
                              rw [hPiSh]
                              refine ⟨hLamTy, A'.tsubst γ, rty.tsubst (TSub.lift γ),
                                .refl (hLamTy.tyWf hSig), fun u x hux => ?_⟩
                              have hSubA : SubExtRel S (.keep hEAeq.symm ec) (TSub.cons u γ) (x, ρ) := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hux
                                · rw [tsub_cons_tail]; exact hρ
                              have hBRel := hSB.2.2.2 (TSub.cons u γ) (x, ρ) hSubA
                              rw [ty_tsubst_cons, tm_tsubst_cons] at hBRel
                              have hAppTy : HasType S [] .nil (.app ((Tm.lam A body).tsubst γ) u)
                                  ((rty.tsubst (TSub.lift γ)).tsubst1 u) := .app hLamTy hux.hasType
                              have hAγ := hAwf.tsubst .nil hρ.subValid
                              have hBodyγ := hBodyB'_A.tsubst (.snoc .nil hAγ) (hρ.subValid.lift .nil A hAγ)
                              have huA := HasType.conv hux.hasType (hAA'.sym.tsubst .nil hρ.subValid)
                              have hBeta := TmEq.pi_beta hAγ hBodyγ huA
                              exact ExtRelSh.expand hSig hAppTy (.single .pi_beta) hBeta hBRel
                  | empty | unit | bool | nat | sum _ _ | sigma _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | list _ | s1 | susp _ | trunc _ => cases hB
              | none =>
                  obtain ⟨rB, hrB, h1⟩ := except_ok_bind hB
                  have hSB := ihSub (.keep hEAeq.symm ec) body none hBodyTyA'
                    (fun _ h => nomatch h) hrB
                  cases rB with
                  | mk rty rir rex =>
                      cases rex with
                      | erased =>
                          injection h1 with hr; subst hr
                          have hErB : eraseTyOpt rty = none := hSB.1.symm
                          have hPiSh : eraseShape (.pi A' rty) = .erased := eraseShape_pi_n hErB
                          have hBodyR : HasType S [] (.snoc Γ A') body rty := .conv hBodyTyA' hSB.2.1.sym
                          have hBodyR_A : HasType S [] (.snoc Γ A) body rty := hBodyR.ctxConv1 hAwf hAA'
                          refine ⟨by simp [eraseTyOpt, hPiSh, EShape.toIR],
                            (TyEq.pi hA'wf (.refl hA'wf) hSB.2.1).trans hPiEq', (fun _ h _ => nomatch h), ?_⟩
                          intro γ ρ hρ
                          rw [hPiSh]
                          have hLamTy : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                            .conv (.lam hAwf hBodyR_A) (.pi hAwf hAA' (.refl (hBodyR_A.tyWf hSig)))
                          exact hLamTy.tsubst .nil hρ.subValid
                      | kept eB =>
                          rename_i tB
                          injection h1 with hr; subst hr
                          have hErB : eraseTyOpt rty = some tB := hSB.1.symm
                          have hPiSh : eraseShape (.pi A' rty) = .piKeep (eraseShape A') (eraseShape rty) :=
                            eraseShape_pi_ss hEAeq.symm hErB
                          have hBodyR : HasType S [] (.snoc Γ A') body rty := .conv hBodyTyA' hSB.2.1.sym
                          have hBodyR_A : HasType S [] (.snoc Γ A) body rty := hBodyR.ctxConv1 hAwf hAA'
                          refine ⟨by simp only [eraseTyOpt, hPiSh, EShape.toIR]; rw [show (eraseShape A').toIR = some tA from hEAeq.symm, show (eraseShape rty).toIR = some tB from hErB],
                            (TyEq.pi hA'wf (.refl hA'wf) hSB.2.1).trans hPiEq', (fun _ h _ => nomatch h), ?_⟩
                          intro γ ρ hρ
                          have hLamTy0 : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                            .conv (.lam hAwf hBodyR_A) (.pi hAwf hAA' (.refl (hBodyR_A.tyWf hSig)))
                          have hLamTy := hLamTy0.tsubst .nil hρ.subValid
                          rw [hPiSh]
                          refine ⟨hLamTy, A'.tsubst γ, rty.tsubst (TSub.lift γ),
                            .refl (hLamTy.tyWf hSig), fun u x hux => ?_⟩
                          have hSubA : SubExtRel S (.keep hEAeq.symm ec) (TSub.cons u γ) (x, ρ) := by
                            refine ⟨?_, ?_⟩
                            · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hux
                            · rw [tsub_cons_tail]; exact hρ
                          have hBRel := hSB.2.2.2 (TSub.cons u γ) (x, ρ) hSubA
                          rw [ty_tsubst_cons, tm_tsubst_cons] at hBRel
                          have hAppTy : HasType S [] .nil (.app ((Tm.lam A body).tsubst γ) u)
                              ((rty.tsubst (TSub.lift γ)).tsubst1 u) := .app hLamTy hux.hasType
                          have hAγ := hAwf.tsubst .nil hρ.subValid
                          have hBodyγ := hBodyR_A.tsubst (.snoc .nil hAγ) (hρ.subValid.lift .nil A hAγ)
                          have huA := HasType.conv hux.hasType (hAA'.sym.tsubst .nil hρ.subValid)
                          have hBeta := TmEq.pi_beta hAγ hBodyγ huA
                          exact ExtRelSh.expand hSig hAppTy (.single .pi_beta) hBeta hBRel
          · next hA =>
              have hEAeq := eraseCoreTy_ok_eq hA
              cases exp_b with
              | some E =>
                  obtain ⟨hTE, hf2E⟩ := hExp_b E rfl; subst T_b
                  cases E with
                  | pi A0 B0' =>
                      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2E
                      obtain ⟨hA'A0, hB0B0'⟩ := hPiEq'.pi_inj hSig
                      have hBodyB' : HasType S [] (.snoc Γ A') body B0' := .conv hBodyTyA' hB0B0'
                      have hBodyB'_A : HasType S [] (.snoc Γ A) body B0' := hBodyB'.ctxConv1 hAwf hAA'
                      obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                      have hSB := ihSub (.drop hEAeq.symm ec) body (some B0')
                        hBodyB' (fun _ h => by cases h; rfl) hrB
                      have hRBty : rB.ty = B0' := hSB.2.2.1 B0' rfl hf2E.2
                      have hErB : eraseTyOpt B0' = rB.irTy := by rw [← hRBty]; exact hSB.1.symm
                      have hLamSound : LowerSound S ec (.lam A body) (.pi A0 B0') none
                          ⟨.pi A' B0', rB.irTy, rB.expr⟩ := by
                        cases rB with
                        | mk rty rir rex =>
                            simp only at hRBty hErB ⊢
                            subst hRBty
                            cases rex with
                            | erased =>
                                have hPiSh : eraseShape (.pi A' rty) = .erased := eraseShape_pi_n hErB
                                refine ⟨by simp [eraseTyOpt, hPiSh, EShape.toIR],
                                  .pi hA'wf hA'A0 (.refl (hBodyB'.tyWf hSig)), (fun _ h _ => nomatch h), ?_⟩
                                intro γ ρ hρ
                                rw [hPiSh]
                                have hLamTy : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                                  .conv (.lam hAwf hBodyB'_A) (.pi hAwf hAA' (.refl (hBodyB'_A.tyWf hSig)))
                                exact hLamTy.tsubst .nil hρ.subValid
                            | kept eB =>
                                rename_i tB
                                have hPiSh : eraseShape (.pi A' rty) = .piDrop (eraseShape rty) :=
                                  eraseShape_pi_ns hEAeq.symm hErB
                                refine ⟨by simp [eraseTyOpt, hPiSh, EShape.toIR, ← hErB],
                                  .pi hA'wf hA'A0 (.refl (hBodyB'.tyWf hSig)), (fun _ h _ => nomatch h), ?_⟩
                                intro γ ρ hρ
                                have hLamTy0 : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                                  .conv (.lam hAwf hBodyB'_A) (.pi hAwf hAA' (.refl (hBodyB'_A.tyWf hSig)))
                                have hLamTy := hLamTy0.tsubst .nil hρ.subValid
                                rw [hPiSh]
                                refine ⟨hLamTy, A'.tsubst γ, rty.tsubst (TSub.lift γ),
                                  .refl (hLamTy.tyWf hSig), fun u hu => ?_⟩
                                have hSubA : SubExtRel S (.drop hEAeq.symm ec) (TSub.cons u γ) ρ := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hu
                                  · rw [tsub_cons_tail]; exact hρ
                                have hBRel := hSB.2.2.2 (TSub.cons u γ) ρ hSubA
                                rw [ty_tsubst_cons, tm_tsubst_cons] at hBRel
                                have hAppTy : HasType S [] .nil (.app ((Tm.lam A body).tsubst γ) u)
                                    ((rty.tsubst (TSub.lift γ)).tsubst1 u) := .app hLamTy hu
                                have hAγ := hAwf.tsubst .nil hρ.subValid
                                have hBodyγ := hBodyB'_A.tsubst (.snoc .nil hAγ) (hρ.subValid.lift .nil A hAγ)
                                have huA := HasType.conv hu (hAA'.sym.tsubst .nil hρ.subValid)
                                have hBeta := TmEq.pi_beta hAγ hBodyγ huA
                                exact ExtRelSh.expand hSig hAppTy (.single .pi_beta) hBeta hBRel
                      exact finishLower_sound hSig (some (.pi A0 B0')) hExpOnly hLamSound hFin
                  | empty | unit | bool | nat | sum _ _ | sigma _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | list _ | s1 | susp _ | trunc _ => cases hB
              | none =>
                  obtain ⟨rB, hrB, h1⟩ := except_ok_bind hB
                  injection h1 with hr; subst hr
                  have hSB := ihSub (.drop hEAeq.symm ec) body none hBodyTyA'
                    (fun _ h => nomatch h) hrB
                  have hErB : eraseTyOpt rB.ty = rB.irTy := hSB.1.symm
                  have hBodyR : HasType S [] (.snoc Γ A') body rB.ty := .conv hBodyTyA' hSB.2.1.sym
                  have hBodyR_A : HasType S [] (.snoc Γ A) body rB.ty := hBodyR.ctxConv1 hAwf hAA'
                  cases rB with
                  | mk rty rir rex =>
                      simp only at hErB hBodyR hBodyR_A ⊢
                      cases rex with
                      | erased =>
                          have hPiSh : eraseShape (.pi A' rty) = .erased := eraseShape_pi_n hErB
                          refine ⟨by simp [eraseTyOpt, hPiSh, EShape.toIR],
                            (TyEq.pi hA'wf (.refl hA'wf) hSB.2.1).trans hPiEq', (fun _ h _ => nomatch h), ?_⟩
                          intro γ ρ hρ
                          rw [hPiSh]
                          have hLamTy : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                            .conv (.lam hAwf hBodyR_A) (.pi hAwf hAA' (.refl (hBodyR_A.tyWf hSig)))
                          exact hLamTy.tsubst .nil hρ.subValid
                      | kept eB =>
                          rename_i tB
                          have hPiSh : eraseShape (.pi A' rty) = .piDrop (eraseShape rty) :=
                            eraseShape_pi_ns hEAeq.symm hErB
                          refine ⟨by simp [eraseTyOpt, hPiSh, EShape.toIR, ← hErB],
                            (TyEq.pi hA'wf (.refl hA'wf) hSB.2.1).trans hPiEq', (fun _ h _ => nomatch h), ?_⟩
                          intro γ ρ hρ
                          have hLamTy0 : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                            .conv (.lam hAwf hBodyR_A) (.pi hAwf hAA' (.refl (hBodyR_A.tyWf hSig)))
                          have hLamTy := hLamTy0.tsubst .nil hρ.subValid
                          rw [hPiSh]
                          refine ⟨hLamTy, A'.tsubst γ, rty.tsubst (TSub.lift γ),
                            .refl (hLamTy.tyWf hSig), fun u hu => ?_⟩
                          have hSubA : SubExtRel S (.drop hEAeq.symm ec) (TSub.cons u γ) ρ := by
                            refine ⟨?_, ?_⟩
                            · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hu
                            · rw [tsub_cons_tail]; exact hρ
                          have hBRel := hSB.2.2.2 (TSub.cons u γ) ρ hSubA
                          rw [ty_tsubst_cons, tm_tsubst_cons] at hBRel
                          have hAppTy : HasType S [] .nil (.app ((Tm.lam A body).tsubst γ) u)
                              ((rty.tsubst (TSub.lift γ)).tsubst1 u) := .app hLamTy hu
                          have hAγ := hAwf.tsubst .nil hρ.subValid
                          have hBodyγ := hBodyR_A.tsubst (.snoc .nil hAγ) (hρ.subValid.lift .nil A hAγ)
                          have huA := HasType.conv hu (hAA'.sym.tsubst .nil hρ.subValid)
                          have hBeta := TmEq.pi_beta hAγ hBodyγ huA
                          exact ExtRelSh.expand hSig hAppTy (.single .pi_beta) hBeta hBRel
  | .app f u =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨A0, B0, hfTy, huTy, hTyEq⟩ := ht_b.inv_app hSig
      have hAppGeneral :
          (let appDirect : Except ExtractErr (LowerRes n irΓ) :=
            match lowerNext chain ec f none with
            | .ok rF =>
                match rF.ty with
                | .pi A B => do
                    let eA ← eraseCoreTy A
                    let eB ← eraseCoreTy B
                    match eB with
                    | none => finishLower exp_b { ty := B.tsubst1 u, irTy := none, expr := .erased }
                    | some tB =>
                        match eA with
                        | none => do
                            let irF ← expectIR tB rF
                            finishLower exp_b { ty := B.tsubst1 u, irTy := some tB, expr := .kept irF }
                        | some tA => do
                            let irF ← expectIR (.arr tA tB) rF
                            let rU ← lowerNext chain ec u (some A)
                            let irU ← expectIR tA rU
                            finishLower exp_b
                              { ty := B.tsubst1 u, irTy := some tB, expr := .kept (.app irF irU) }
                | _ => .error .expectedPi
            | .error err => .error err
           match appDirect with
           | .ok res => Except.ok res
           | .error (.liveCubicalOp _) | .error .cannotInfer | .error .irTypeMismatch | .error .expectedPi =>
               match extWhnfTm normFuel S f with
               | none => Except.error (ExtractErr.fuelExhausted chain)
               | some f' =>
                   if f' = f then appDirect
                   else lowerNext chain ec (.app f' u) exp_b
           | .error err => Except.error err) = .ok res →
          LowerSound S ec (.app f u) T_b exp_b res := by
        intro hG
        have hDirectSound : ∀ {res' : LowerRes n irΓ},
            (match lowerNext chain ec f none with
             | .ok rF =>
                 match rF.ty with
                 | .pi A B => do
                     let eA ← eraseCoreTy A
                     let eB ← eraseCoreTy B
                     match eB with
                     | none => finishLower exp_b { ty := B.tsubst1 u, irTy := none, expr := .erased }
                     | some tB =>
                         match eA with
                         | none => do
                             let irF ← expectIR tB rF
                             finishLower exp_b { ty := B.tsubst1 u, irTy := some tB, expr := .kept irF }
                         | some tA => do
                             let irF ← expectIR (.arr tA tB) rF
                             let rU ← lowerNext chain ec u (some A)
                             let irU ← expectIR tA rU
                             finishLower exp_b
                               { ty := B.tsubst1 u, irTy := some tB, expr := .kept (.app irF irU) }
                 | _ => .error .expectedPi
             | .error err => .error err) = .ok res' →
            LowerSound S ec (.app f u) T_b exp_b res' := by
          intro res' hD
          cases hrF : lowerNext chain ec f none with
          | error err => rw [hrF] at hD; cases hD
          | ok rF =>
              rw [hrF] at hD; dsimp only at hD
              have hSF := ihSub ec f none hfTy (fun _ h => nomatch h) hrF
              cases hRty : rF.ty with
              | empty | unit | bool | nat | sum _ _ | sigma _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | list _ | s1 | susp _ | trunc _ =>
                  rw [hRty] at hD; cases hD
              | pi A B =>
                  rw [hRty] at hD
                  have hPiEq : TyEq S [] Γ (.pi A B) (.pi A0 B0) := by rw [← hRty]; exact hSF.2.1
                  obtain ⟨hAA0, hBB0⟩ := hPiEq.pi_inj hSig
                  have huA : HasType S [] Γ u A := .conv huTy hAA0.sym
                  have hBsubEq : TyEq S [] Γ (B.tsubst1 u) T_b :=
                    (hBB0.tsubst1 ht_b.ctxWf huA).trans hTyEq
                  obtain ⟨eA, hEA, h2⟩ := except_ok_bind hD
                  obtain ⟨eB, hEB, h3⟩ := except_ok_bind h2
                  have hEAeq := eraseCoreTy_ok_eq hEA
                  have hEBeq := eraseCoreTy_ok_eq hEB
                  cases eB with
                  | none =>
                      have hEr : eraseTyOpt (B.tsubst1 u) = none := by rw [eraseTyOpt_tsubst1]; exact hEBeq.symm
                      refine finishLower_sound hSig exp_b hExpOnly ⟨hEr.symm, hBsubEq, (fun _ h _ => nomatch h), ?_⟩ h3
                      intro γ ρ hρ
                      have hfAB : HasType S [] Γ f (.pi A B) := .conv hfTy hPiEq.sym
                      exact extRelSh_erased hEr ((HasType.app hfAB huA).tsubst .nil hρ.subValid)
                  | some tB =>
                      cases eA with
                      | none =>
                          obtain ⟨irF, hirF, hFin⟩ := except_ok_bind h3
                          refine finishLower_sound hSig exp_b hExpOnly
                            ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBsubEq, (fun _ h _ => nomatch h), ?_⟩ hFin
                          intro γ ρ hρ
                          have hRelF0 := lowerRes_ir_extRelSh hSF hirF hρ
                          rw [hRty, eraseShape_pi_ns hEAeq.symm hEBeq.symm] at hRelF0
                          have hRelF := ExtRelSh.conv (hPiEq.sym.tsubst .nil hρ.subValid) hRelF0
                          have hfAll := ExtRelSh.elim_piDrop hSig hRelF
                          rw [ty_tsubst_tsubst1, eraseShape_tsubst1]
                          exact hfAll (u.tsubst γ) (huA.tsubst .nil hρ.subValid)
                      | some tA =>
                          obtain ⟨irF, hirF, h4⟩ := except_ok_bind h3
                          obtain ⟨rU, hrU, h5⟩ := except_ok_bind h4
                          obtain ⟨irU, hirU, hFin⟩ := except_ok_bind h5
                          have hSU := ihSub ec u (some A) huA
                            (fun _ h => by cases h; rfl) hrU
                          refine finishLower_sound hSig exp_b hExpOnly
                            ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBsubEq, (fun _ h _ => nomatch h), ?_⟩ hFin
                          intro γ ρ hρ
                          have hRelF0 := lowerRes_ir_extRelSh hSF hirF hρ
                          rw [hRty, eraseShape_pi_ss hEAeq.symm hEBeq.symm] at hRelF0
                          have hRelF := ExtRelSh.conv (hPiEq.sym.tsubst .nil hρ.subValid) hRelF0
                          have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                          rw [hSU.2.2.1 A rfl (eraseCoreTy_ok_f2 hEA)] at hRelU
                          have hfAll := ExtRelSh.elim_piKeep hSig hRelF
                          rw [ty_tsubst_tsubst1, eraseShape_tsubst1]
                          exact hfAll (u.tsubst γ) (irU.eval ρ) hRelU
        dsimp only at hG
        generalize hDir : (match lowerNext chain ec f none with
          | .ok rF =>
              match rF.ty with
              | .pi A B => do
                  let eA ← eraseCoreTy A
                  let eB ← eraseCoreTy B
                  match eB with
                  | none => finishLower exp_b { ty := B.tsubst1 u, irTy := none, expr := .erased }
                  | some tB =>
                      match eA with
                      | none => do
                          let irF ← expectIR tB rF
                          finishLower exp_b { ty := B.tsubst1 u, irTy := some tB, expr := .kept irF }
                      | some tA => do
                          let irF ← expectIR (.arr tA tB) rF
                          let rU ← lowerNext chain ec u (some A)
                          let irU ← expectIR tA rU
                          finishLower exp_b
                            { ty := B.tsubst1 u, irTy := some tB, expr := .kept (.app irF irU) }
              | _ => .error .expectedPi
          | .error err => .error err) = dirRes at hG
        cases dirRes with
        | ok res' =>
            cases hG
            exact hDirectSound hDir
        | error err =>
            cases err with
            | liveCubicalOp _ | cannotInfer | irTypeMismatch | expectedPi =>
                cases hwh : extWhnfTm normFuel S f with
                | none => rw [hwh] at hG; cases hG
                | some f' =>
                    rw [hwh] at hG
                    by_cases hsame : f' = f
                    · simp [hsame] at hG
                    · simp only [hsame, ↓reduceIte] at hG
                      have hred : TmRed S (.app f u) (.app f' u) := .app_step (extWhnfTm_red normFuel S hwh)
                      exact lowerSound_of_tmRed hSig ht_b hred
                        (ihNext (hred.sound hSig ht_b).2 hExpOnly hG)
            | unknownEntry _ | dependsOnAxiom _ _ | dependsOnOpaque _ _ | unsupportedEmptyType
            | erasedExportType | nonDataExportType | fuelExhausted _
            | expectedSigma | expectedSum | expectedList => cases hG
      cases f with
      | lam A body =>
          dsimp only at hB
          obtain ⟨B1, hAwf, hBodyTy, hPiEq⟩ := hfTy.inv_lam hSig
          obtain ⟨hAA0, hB1B0⟩ := hPiEq.pi_inj hSig
          cases hNormA : extNormTy normFuel S A with
          | none => rw [hNormA] at hB; cases hB
          | some A' =>
              rw [hNormA] at hB; dsimp only at hB
              obtain ⟨hAA', hA'wf⟩ := (extNormTy_red normFuel S hNormA).sound hSig hAwf
              split at hB
              · next tA hA =>
                  have hEAeq := eraseCoreTy_ok_eq hA
                  obtain ⟨rU, hrU, h1⟩ := except_ok_bind hB
                  obtain ⟨irU, hirU, h2⟩ := except_ok_bind h1
                  have huA' : HasType S [] Γ u A' := .conv huTy (hAA0.sym.trans hAA')
                  have hSU := ihSub ec u (some A') huA' (fun _ h => by cases h; rfl) hrU
                  have hRUty : rU.ty = A' := hSU.2.2.1 A' rfl (eraseCoreTy_ok_f2 hA)
                  let ecA : ECtx (n + 1) (.snoc Γ A') (tA :: irΓ) := .keep hEAeq.symm ec
                  have hBodyA' : HasType S [] (.snoc Γ A') body B1 := hBodyTy.ctxConv1 hA'wf hAA'.sym
                  cases hrB : lowerNext chain ecA body none with
                  | error err =>
                      rw [hrB] at h2
                      cases err with
                      | cannotInfer | liveCubicalOp _ =>
                          exact lowerSound_of_tmRed hSig ht_b .pi_beta
                            (ihNext (TmRed.pi_beta.sound hSig ht_b).2 hExpOnly h2)
                      | unknownEntry _ | dependsOnAxiom _ _ | dependsOnOpaque _ _ | unsupportedEmptyType
                      | erasedExportType | nonDataExportType | fuelExhausted _
                      | expectedPi | expectedSigma | expectedSum | expectedList | irTypeMismatch => cases h2
                  | ok rB =>
                      rw [hrB] at h2
                      have hSB := ihSub ecA body none hBodyA' (fun _ h => nomatch h) hrB
                      cases rB with
                      | mk rBty rBir rBex =>
                          have hBsubEq : TyEq S [] Γ (rBty.tsubst1 u) T_b :=
                            ((hSB.2.1.trans (hB1B0.ctxConv1 hA'wf hAA'.sym)).tsubst1 ht_b.ctxWf huA').trans hTyEq
                          cases rBex with
                          | erased =>
                              have hEr : eraseTyOpt (rBty.tsubst1 u) = none := by
                                rw [eraseTyOpt_tsubst1]; exact hSB.1.symm
                              refine finishLower_sound hSig exp_b hExpOnly
                                ⟨hEr.symm, hBsubEq, (fun _ h _ => nomatch h), ?_⟩ h2
                              intro γ ρ hρ
                              exact extRelSh_erased hEr
                                ((HasType.conv ht_b hBsubEq.sym).tsubst .nil hρ.subValid)
                          | kept eB =>
                              rename_i tB
                              refine finishLower_sound hSig exp_b hExpOnly
                                ⟨by rw [eraseTyOpt_tsubst1]; exact hSB.1, hBsubEq, (fun _ h _ => nomatch h), ?_⟩ h2
                              intro γ ρ hρ
                              have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                              rw [hRUty] at hRelU
                              have hSubA : SubExtRel S ecA (TSub.cons (u.tsubst γ) γ) (irU.eval ρ, ρ) := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hRelU
                                · rw [tsub_cons_tail]; exact hρ
                              have hRelB := hSB.2.2.2 (TSub.cons (u.tsubst γ) γ) (irU.eval ρ, ρ) hSubA
                              rw [ty_tsubst_cons, tm_tsubst_cons] at hRelB
                              have hOrigTy : HasType S [] .nil ((Tm.app (.lam A body) u).tsubst γ)
                                  ((rBty.tsubst1 u).tsubst γ) :=
                                (HasType.conv ht_b hBsubEq.sym).tsubst .nil hρ.subValid
                              rw [ty_tsubst_tsubst1] at hOrigTy ⊢
                              rw [eraseShape_tsubst1]
                              have hStep : CStep S ((Tm.app (.lam A body) u).tsubst γ)
                                  ((body.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ)) := .pi_beta
                              obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hOrigTy
                              exact ExtRelSh.expand hSig hOrigTy (.single hStep) hTmEq hRelB
              · exact lowerSound_of_tmRed hSig ht_b .pi_beta
                  (ihNext (TmRed.pi_beta.sound hSig ht_b).2 hExpOnly hB)
      | var _ | const _ _ | emptyRec _ _ | tt | true | false | boolRec _ _ _ _ | zero | succ _
      | natRec _ _ _ _ | inl _ | inr _ | sumRec _ _ _ _ | app _ _ | pair _ _
      | fst _ | snd _ | plam _ | papp _ _ | abort | split _ _ _ _ | com _ _ _ _ _ _
      | fhcom _ _ _ _ _ _ | ann _ _
      | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
      | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _ | cGlue _ _ _ _
      | lift _ | glueTm _ _ _ _ _ _ | unglue _ _ _ _ | nil | cons _ _ | listRec _ _ _ _ | cList _
| base | loop _ | s1Rec _ _ _ _ | cS1 _ | north | south | merid _ _ | suspRec _ _ _ _ _ | coeSusp _ _ _ _ | cSusp _ | inTrunc _ | squash _ _ _ | truncRec _ _ _ _ | coeTrunc _ _ _ _ | cTrunc _ =>
          exact hAppGeneral hB
  | .pair u v =>
      cases exp_b with
      | none => simp [lowerTmWith.lowerBody] at hB
      | some E =>
          have hTE := hExpOnly E rfl; subst T_b
          cases E with
          | sigma A B =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              obtain ⟨eB, hEB, h2⟩ := except_ok_bind h1
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hEBeq := eraseCoreTy_ok_eq hEB
              have hAf2 := eraseCoreTy_ok_f2 hEA
              have hBf2 := eraseCoreTy_ok_f2 hEB
              obtain ⟨A0, B0, hA0, hB0, hu0, hv0, hSigEq⟩ := ht_b.inv_pair hSig
              obtain ⟨hA0A, hB0B⟩ := hSigEq.sigma_inj hSig
              have huA : HasType S [] Γ u A := .conv hu0 hA0A
              have hvB : HasType S [] Γ v (B.tsubst1 u) :=
                .conv hv0 (hB0B.tsubst1 ht_b.ctxWf hu0)
              cases eA with
              | none =>
                  cases eB with
                  | none =>
                      injection h2 with hr; subst hr
                      have hSigSh : eraseShape (.sigma A B) = .erased :=
                        eraseShape_sigma_nn hEAeq.symm hEBeq.symm
                      refine ⟨by simp [eraseTyOpt, hSigSh, EShape.toIR],
                        .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                      intro γ ρ hρ; rw [hSigSh]; exact ht_b.tsubst .nil hρ.subValid
                  | some tB =>
                      obtain ⟨rV, hrV, h3⟩ := except_ok_bind h2
                      obtain ⟨irV, hirV, h4⟩ := except_ok_bind h3
                      injection h4 with hr; subst hr
                      have hSV := ihSub ec v (some (B.tsubst1 u)) hvB
                        (fun _ h => by cases h; rfl) hrV
                      have hSigSh : eraseShape (.sigma A B) = .sigR (eraseShape B) :=
                        eraseShape_sigma_ns hEAeq.symm hEBeq.symm
                      refine ⟨by simp only [eraseTyOpt, hSigSh, EShape.toIR]; exact hEBeq,
                        .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                      intro γ ρ hρ
                      have hPairTy := ht_b.tsubst .nil hρ.subValid
                      have hRelV := lowerRes_ir_extRelSh hSV hirV hρ
                      rw [hSV.2.2.1 (B.tsubst1 u) rfl (by rw [isF2Skeleton_tsubst]; exact hBf2),
                        eraseShape_tsubst1, ty_tsubst_tsubst1] at hRelV
                      rw [hSigSh]
                      refine ⟨hPairTy, A.tsubst γ, B.tsubst (TSub.lift γ), .refl (hPairTy.tyWf hSig), ?_⟩
                      have hAwf : TyWf S [] .nil (A.tsubst γ) := (tyWf_inv_sigma (hPairTy.tyWf hSig)).1
                      have hBwf : TyWf S [] (.snoc .nil (A.tsubst γ)) (B.tsubst (TSub.lift γ)) :=
                        (tyWf_inv_sigma (hPairTy.tyWf hSig)).2
                      have huγ := huA.tsubst .nil hρ.subValid
                      have hvγ := hvB.tsubst .nil hρ.subValid
                      rw [ty_tsubst_tsubst1] at hvγ
                      have hfstEq := TmEq.sigma_fst_beta hAwf hBwf huγ hvγ
                      have hTyConv := (TyEq.tsubst1_cong .nil hBwf (.fst hPairTy) hfstEq).sym
                      have hsndBeta := (TmEq.sigma_snd_beta hAwf hBwf huγ hvγ).conv hTyConv
                      have hRelV' := ExtRelSh.conv hTyConv hRelV
                      exact ExtRelSh.expand hSig (.snd hPairTy) (.single .sigma_snd) hsndBeta hRelV'
              | some tA =>
                  cases eB with
                  | none =>
                      obtain ⟨rU, hrU, h3⟩ := except_ok_bind h2
                      obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                      injection h4 with hr; subst hr
                      have hSU := ihSub ec u (some A) huA
                        (fun _ h => by cases h; rfl) hrU
                      have hSigSh : eraseShape (.sigma A B) = .sigL (eraseShape A) :=
                        eraseShape_sigma_sn hEAeq.symm hEBeq.symm
                      refine ⟨by simp only [eraseTyOpt, hSigSh, EShape.toIR]; exact hEAeq,
                        .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                      intro γ ρ hρ
                      have hPairTy := ht_b.tsubst .nil hρ.subValid
                      have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                      rw [hSU.2.2.1 A rfl hAf2] at hRelU
                      rw [hSigSh]
                      refine ⟨hPairTy, A.tsubst γ, B.tsubst (TSub.lift γ), .refl (hPairTy.tyWf hSig), ?_⟩
                      have hAwf : TyWf S [] .nil (A.tsubst γ) := (tyWf_inv_sigma (hPairTy.tyWf hSig)).1
                      have hBwf : TyWf S [] (.snoc .nil (A.tsubst γ)) (B.tsubst (TSub.lift γ)) :=
                        (tyWf_inv_sigma (hPairTy.tyWf hSig)).2
                      have huγ := huA.tsubst .nil hρ.subValid
                      have hvγ := hvB.tsubst .nil hρ.subValid
                      rw [ty_tsubst_tsubst1] at hvγ
                      have hfstBeta := TmEq.sigma_fst_beta hAwf hBwf huγ hvγ
                      exact ExtRelSh.expand hSig (.fst hPairTy) (.single .sigma_fst) hfstBeta hRelU
                  | some tB =>
                      obtain ⟨rU, hrU, h3⟩ := except_ok_bind h2
                      obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                      obtain ⟨rV, hrV, h5⟩ := except_ok_bind h4
                      obtain ⟨irV, hirV, h6⟩ := except_ok_bind h5
                      injection h6 with hr; subst hr
                      have hSU := ihSub ec u (some A) huA
                        (fun _ h => by cases h; rfl) hrU
                      have hSV := ihSub ec v (some (B.tsubst1 u)) hvB
                        (fun _ h => by cases h; rfl) hrV
                      have hSigSh : eraseShape (.sigma A B) = .sigB (eraseShape A) (eraseShape B) :=
                        eraseShape_sigma_ss hEAeq.symm hEBeq.symm
                      refine ⟨by simp only [eraseTyOpt, hSigSh, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm, show (eraseShape B).toIR = some tB from hEBeq.symm],
                        .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                      intro γ ρ hρ
                      have hPairTy := ht_b.tsubst .nil hρ.subValid
                      have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                      rw [hSU.2.2.1 A rfl hAf2] at hRelU
                      have hRelV := lowerRes_ir_extRelSh hSV hirV hρ
                      rw [hSV.2.2.1 (B.tsubst1 u) rfl (by rw [isF2Skeleton_tsubst]; exact hBf2),
                        eraseShape_tsubst1, ty_tsubst_tsubst1] at hRelV
                      rw [hSigSh]
                      exact ⟨hPairTy, A.tsubst γ, B.tsubst (TSub.lift γ), .refl (hPairTy.tyWf hSig),
                        u.tsubst γ, v.tsubst γ, .refl, .refl hPairTy, hRelU, hRelV⟩
          | empty | unit | bool | nat | sum _ _ | pi _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | list _ | s1 | susp _ | trunc _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .fst p =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨A0, B0, hpTy, hTyEq⟩ := ht_b.inv_fst hSig
      cases hwh : extWhnfTm normFuel S p with
      | none => rw [hwh] at hB; cases hB
      | some p' =>
          rw [hwh] at hB
          have hredP : TmRed S p p' := extWhnfTm_red normFuel S hwh
          have hFstGeneral :
              (match lowerNext chain ec p none with
               | .ok rP =>
                   match rP.ty with
                   | .sigma A B => do
                       let eA ← eraseCoreTy A
                       let eB ← eraseCoreTy B
                       match eA, eB with
                       | none, _ => finishLower exp_b { ty := A, irTy := none, expr := .erased }
                       | some tA, none => do
                           let irP ← expectIR tA rP
                           finishLower exp_b { ty := A, irTy := some tA, expr := .kept irP }
                       | some tA, some tB => do
                           let irP ← expectIR (.pair tA tB) rP
                           finishLower exp_b { ty := A, irTy := some tA, expr := .kept (.fst irP) }
                   | _ => .error .expectedSigma
               | .error (.liveCubicalOp _) =>
                   if p' = p then .error (.liveCubicalOp chain)
                   else lowerNext chain ec (.fst p') exp_b
               | .error err => .error err) = .ok res →
              LowerSound S ec (.fst p) T_b exp_b res := by
            intro hG
            cases hrP : lowerNext chain ec p none with
            | error err =>
                rw [hrP] at hG
                cases err with
                | liveCubicalOp _ =>
                    by_cases hsame : p' = p
                    · simp [hsame] at hG
                    · simp only [hsame, ↓reduceIte] at hG
                      have hred : TmRed S (.fst p) (.fst p') := .fst_step hredP
                      exact lowerSound_of_tmRed hSig ht_b hred
                        (ihNext (hred.sound hSig ht_b).2 hExpOnly hG)
                | unknownEntry _ | dependsOnAxiom _ _ | dependsOnOpaque _ _ | unsupportedEmptyType
                | erasedExportType | nonDataExportType | fuelExhausted _ | cannotInfer
                | expectedPi | expectedSigma | expectedSum | expectedList | irTypeMismatch => cases hG
            | ok rP =>
                rw [hrP] at hG; dsimp only at hG
                have hSP := ihSub ec p none hpTy (fun _ h => nomatch h) hrP
                cases hRty : rP.ty with
                | empty | unit | bool | nat | sum _ _ | pi _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | list _ | s1 | susp _ | trunc _ =>
                    rw [hRty] at hG; cases hG
                | sigma A B =>
                    rw [hRty] at hG
                    have hSigEq : TyEq S [] Γ (.sigma A B) (.sigma A0 B0) := by rw [← hRty]; exact hSP.2.1
                    obtain ⟨hAA0, _⟩ := hSigEq.sigma_inj hSig
                    have hAT : TyEq S [] Γ A T_b := hAA0.trans hTyEq
                    obtain ⟨eA, hEA, h2⟩ := except_ok_bind hG
                    obtain ⟨eB, hEB, h3⟩ := except_ok_bind h2
                    have hEAeq := eraseCoreTy_ok_eq hEA
                    have hEBeq := eraseCoreTy_ok_eq hEB
                    cases eA with
                    | none =>
                        refine finishLower_sound hSig exp_b hExpOnly ⟨hEAeq, hAT, (fun _ h _ => nomatch h), ?_⟩ h3
                        intro γ ρ hρ
                        have hpAB : HasType S [] Γ p (.sigma A B) := .conv hpTy hSigEq.sym
                        exact extRelSh_erased hEAeq.symm ((HasType.fst hpAB).tsubst .nil hρ.subValid)
                    | some tA =>
                        cases eB with
                        | none =>
                            obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                            refine finishLower_sound hSig exp_b hExpOnly ⟨hEAeq, hAT, (fun _ h _ => nomatch h), ?_⟩ hFin
                            intro γ ρ hρ
                            have hRelP0 := lowerRes_ir_extRelSh hSP hirP hρ
                            rw [hRty, eraseShape_sigma_sn hEAeq.symm hEBeq.symm] at hRelP0
                            have hRelP := ExtRelSh.conv (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                            exact ExtRelSh.elim_sigL hSig hRelP
                        | some tB =>
                            obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                            refine finishLower_sound hSig exp_b hExpOnly ⟨hEAeq, hAT, (fun _ h _ => nomatch h), ?_⟩ hFin
                            intro γ ρ hρ
                            have hRelP0 := lowerRes_ir_extRelSh hSP hirP hρ
                            rw [hRty, eraseShape_sigma_ss hEAeq.symm hEBeq.symm] at hRelP0
                            have hRelP := ExtRelSh.conv (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                            have hPγ := hRelP.hasType
                            obtain ⟨t1, t2, hst, heq, h1r, h2r⟩ := ExtRelSh.elim_sigB hSig hRelP
                            have hFstSt : CSteps S (.fst (p.tsubst γ)) t1 :=
                              (CSteps.fst hst).trans (.single .sigma_fst)
                            have hAwf := (tyWf_inv_sigma (hPγ.tyWf hSig)).1
                            have hBwf := (tyWf_inv_sigma (hPγ.tyWf hSig)).2
                            have hFstEq : TmEq S [] .nil (.fst (p.tsubst γ)) t1 (A.tsubst γ) :=
                              (TmEq.fst_cong heq).trans (TmEq.sigma_fst_beta hAwf hBwf h1r.hasType h2r.hasType)
                            exact ExtRelSh.expand hSig (.fst hPγ) hFstSt hFstEq h1r
          cases p' with
          | pair a b =>
              have hred : TmRed S (.fst p) a := (TmRed.fst_step hredP).trans .sigma_fst
              exact lowerSound_of_tmRed hSig ht_b hred
                (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
          | var _ | const _ _ | emptyRec _ _ | tt | true | false | boolRec _ _ _ _ | zero | succ _
          | natRec _ _ _ _ | inl _ | inr _ | sumRec _ _ _ _ | lam _ _ | app _ _
          | fst _ | snd _ | plam _ | papp _ _ | abort | split _ _ _ _ | com _ _ _ _ _ _
          | fhcom _ _ _ _ _ _ | ann _ _
          | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
          | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _ | cGlue _ _ _ _
          | lift _ | glueTm _ _ _ _ _ _ | unglue _ _ _ _ | nil | cons _ _ | listRec _ _ _ _ | cList _
| base | loop _ | s1Rec _ _ _ _ | cS1 _ | north | south | merid _ _ | suspRec _ _ _ _ _ | coeSusp _ _ _ _ | cSusp _ | inTrunc _ | squash _ _ _ | truncRec _ _ _ _ | coeTrunc _ _ _ _ | cTrunc _ =>
              exact hFstGeneral hB
  | .snd p =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨A0, B0, hpTy, hTyEq⟩ := ht_b.inv_snd hSig
      cases hwh : extWhnfTm normFuel S p with
      | none => rw [hwh] at hB; cases hB
      | some p' =>
          rw [hwh] at hB
          have hredP : TmRed S p p' := extWhnfTm_red normFuel S hwh
          have hSndGeneral :
              (match lowerNext chain ec p none with
               | .ok rP =>
                   match rP.ty with
                   | .sigma A B => do
                       let eA ← eraseCoreTy A
                       let eB ← eraseCoreTy B
                       match eA, eB with
                       | _, none => finishLower exp_b { ty := B.tsubst1 (.fst p), irTy := none, expr := .erased }
                       | none, some tB => do
                           let irP ← expectIR tB rP
                           finishLower exp_b { ty := B.tsubst1 (.fst p), irTy := some tB, expr := .kept irP }
                       | some tA, some tB => do
                           let irP ← expectIR (.pair tA tB) rP
                           finishLower exp_b { ty := B.tsubst1 (.fst p), irTy := some tB, expr := .kept (.snd irP) }
                   | _ => .error .expectedSigma
               | .error (.liveCubicalOp _) =>
                   if p' = p then .error (.liveCubicalOp chain)
                   else lowerNext chain ec (.snd p') exp_b
               | .error err => .error err) = .ok res →
              LowerSound S ec (.snd p) T_b exp_b res := by
            intro hG
            cases hrP : lowerNext chain ec p none with
            | error err =>
                rw [hrP] at hG
                cases err with
                | liveCubicalOp _ =>
                    by_cases hsame : p' = p
                    · simp [hsame] at hG
                    · simp only [hsame, ↓reduceIte] at hG
                      have hred : TmRed S (.snd p) (.snd p') := .snd_step hredP
                      exact lowerSound_of_tmRed hSig ht_b hred
                        (ihNext (hred.sound hSig ht_b).2 hExpOnly hG)
                | unknownEntry _ | dependsOnAxiom _ _ | dependsOnOpaque _ _ | unsupportedEmptyType
                | erasedExportType | nonDataExportType | fuelExhausted _ | cannotInfer
                | expectedPi | expectedSigma | expectedSum | expectedList | irTypeMismatch => cases hG
            | ok rP =>
                rw [hrP] at hG; dsimp only at hG
                have hSP := ihSub ec p none hpTy (fun _ h => nomatch h) hrP
                cases hRty : rP.ty with
                | empty | unit | bool | nat | sum _ _ | pi _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | list _ | s1 | susp _ | trunc _ =>
                    rw [hRty] at hG; cases hG
                | sigma A B =>
                    rw [hRty] at hG
                    have hSigEq : TyEq S [] Γ (.sigma A B) (.sigma A0 B0) := by rw [← hRty]; exact hSP.2.1
                    obtain ⟨_, hBB0⟩ := hSigEq.sigma_inj hSig
                    have hpAB : HasType S [] Γ p (.sigma A B) := .conv hpTy hSigEq.sym
                    have hBT : TyEq S [] Γ (B.tsubst1 (.fst p)) T_b :=
                      (hBB0.tsubst1 ht_b.ctxWf (.fst hpAB)).trans hTyEq
                    obtain ⟨eA, hEA, h2⟩ := except_ok_bind hG
                    obtain ⟨eB, hEB, h3⟩ := except_ok_bind h2
                    have hEAeq := eraseCoreTy_ok_eq hEA
                    have hEBeq := eraseCoreTy_ok_eq hEB
                    cases eB with
                    | none =>
                        have hEr : eraseTyOpt (B.tsubst1 (.fst p)) = none := by
                          rw [eraseTyOpt_tsubst1]; exact hEBeq.symm
                        refine finishLower_sound hSig exp_b hExpOnly ⟨hEr.symm, hBT, (fun _ h _ => nomatch h), ?_⟩ h3
                        intro γ ρ hρ
                        exact extRelSh_erased hEr ((HasType.snd hpAB).tsubst .nil hρ.subValid)
                    | some tB =>
                        cases eA with
                        | none =>
                            obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                            refine finishLower_sound hSig exp_b hExpOnly
                              ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBT, (fun _ h _ => nomatch h), ?_⟩ hFin
                            intro γ ρ hρ
                            have hRelP0 := lowerRes_ir_extRelSh hSP hirP hρ
                            rw [hRty, eraseShape_sigma_ns hEAeq.symm hEBeq.symm] at hRelP0
                            have hRelP := ExtRelSh.conv (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                            rw [ty_tsubst_tsubst1, eraseShape_tsubst1]
                            exact ExtRelSh.elim_sigR hSig hRelP
                        | some tA =>
                            obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                            refine finishLower_sound hSig exp_b hExpOnly
                              ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBT, (fun _ h _ => nomatch h), ?_⟩ hFin
                            intro γ ρ hρ
                            have hRelP0 := lowerRes_ir_extRelSh hSP hirP hρ
                            rw [hRty, eraseShape_sigma_ss hEAeq.symm hEBeq.symm] at hRelP0
                            have hRelP := ExtRelSh.conv (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                            have hPγ := hRelP.hasType
                            obtain ⟨t1, t2, hst, heq, h1r, h2r⟩ := ExtRelSh.elim_sigB hSig hRelP
                            have hAwf := (tyWf_inv_sigma (hPγ.tyWf hSig)).1
                            have hBwf := (tyWf_inv_sigma (hPγ.tyWf hSig)).2
                            have hFstPair : HasType S [] .nil (.fst (.pair t1 t2)) (A.tsubst γ) :=
                              .fst (.pair hAwf hBwf h1r.hasType h2r.hasType)
                            have hFstEq1 : TmEq S [] .nil (.fst (p.tsubst γ)) (.fst (.pair t1 t2)) (A.tsubst γ) :=
                              .fst_cong heq
                            have hFstEq2 : TmEq S [] .nil (.fst (.pair t1 t2)) t1 (A.tsubst γ) :=
                              TmEq.sigma_fst_beta hAwf hBwf h1r.hasType h2r.hasType
                            have hTyConv1 := (TyEq.tsubst1_cong .nil hBwf hFstPair hFstEq2).sym
                            have hTyConv2 := (TyEq.tsubst1_cong .nil hBwf (.fst hPγ) hFstEq1).sym
                            have hSndSt : CSteps S (.snd (p.tsubst γ)) t2 :=
                              (CSteps.snd hst).trans (.single .sigma_snd)
                            have hSndEq : TmEq S [] .nil (.snd (p.tsubst γ)) t2
                                ((B.tsubst (TSub.lift γ)).tsubst1 (.fst (p.tsubst γ))) :=
                              (TmEq.snd_cong heq).trans
                                (((TmEq.sigma_snd_beta hAwf hBwf h1r.hasType h2r.hasType).conv hTyConv1).conv hTyConv2)
                            have h2r' := ExtRelSh.conv (hTyConv1.trans hTyConv2) h2r
                            rw [ty_tsubst_tsubst1, eraseShape_tsubst1]
                            exact ExtRelSh.expand hSig (.snd hPγ) hSndSt hSndEq h2r'
          cases p' with
          | pair a b =>
              have hred : TmRed S (.snd p) b := (TmRed.snd_step hredP).trans .sigma_snd
              exact lowerSound_of_tmRed hSig ht_b hred
                (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
          | var _ | const _ _ | emptyRec _ _ | tt | true | false | boolRec _ _ _ _ | zero | succ _
          | natRec _ _ _ _ | inl _ | inr _ | sumRec _ _ _ _ | lam _ _ | app _ _
          | fst _ | snd _ | plam _ | papp _ _ | abort | split _ _ _ _ | com _ _ _ _ _ _
          | fhcom _ _ _ _ _ _ | ann _ _
          | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
          | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _ | cGlue _ _ _ _
          | lift _ | glueTm _ _ _ _ _ _ | unglue _ _ _ _ | nil | cons _ _ | listRec _ _ _ _ | cList _
| base | loop _ | s1Rec _ _ _ _ | cS1 _ | north | south | merid _ _ | suspRec _ _ _ _ _ | coeSusp _ _ _ _ | cSusp _ | inTrunc _ | squash _ _ _ | truncRec _ _ _ _ | coeTrunc _ _ _ _ | cTrunc _ =>
              exact hSndGeneral hB
  | .plam _ => simp [lowerTmWith.lowerBody] at hB
  | .papp p r =>
      simp only [lowerTmWith.lowerBody] at hB
      have hPappWhnf :
          (match extWhnfTm normFuel S p with
           | none => Except.error (ExtractErr.fuelExhausted chain)
           | some (.plam body) => lowerNext chain ec (body.dsubst1 r) exp_b
           | some _ => Except.error (ExtractErr.liveCubicalOp chain)) = .ok res →
          LowerSound S ec (.papp p r) T_b exp_b res := by
        intro hW
        cases hwh : extWhnfTm normFuel S p with
        | none => rw [hwh] at hW; cases hW
        | some p' =>
            rw [hwh] at hW
            cases p' with
            | plam body =>
                have hred : TmRed S (.papp p r) (body.dsubst1 r) :=
                  (TmRed.papp_step (extWhnfTm_red normFuel S hwh)).trans .papp_plam
                exact lowerSound_of_tmRed hSig ht_b hred
                  (ihNext (hred.sound hSig ht_b).2 hExpOnly hW)
            | var _ | const _ _ | emptyRec _ _ | tt | true | false | boolRec _ _ _ _ | zero | succ _
            | natRec _ _ _ _ | inl _ | inr _ | sumRec _ _ _ _ | lam _ _ | app _ _ | pair _ _
            | fst _ | snd _ | papp _ _ | abort | split _ _ _ _ | com _ _ _ _ _ _
            | fhcom _ _ _ _ _ _ | ann _ _
            | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
            | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _ | cGlue _ _ _ _
            | lift _ | glueTm _ _ _ _ _ _ | unglue _ _ _ _ | nil | cons _ _ | listRec _ _ _ _ | cList _
| base | loop _ | s1Rec _ _ _ _ | cS1 _ | north | south | merid _ _ | suspRec _ _ _ _ _ | coeSusp _ _ _ _ | cSusp _ | inTrunc _ | squash _ _ _ | truncRec _ _ _ _ | coeTrunc _ _ _ _ | cTrunc _ => cases hW
      cases p with
      | plam body =>
          exact lowerSound_of_tmRed hSig ht_b .papp_plam
            (ihNext (TmRed.papp_plam.sound hSig ht_b).2 hExpOnly hB)
      | var _ | const _ _ | emptyRec _ _ | tt | true | false | boolRec _ _ _ _ | zero | succ _
      | natRec _ _ _ _ | inl _ | inr _ | sumRec _ _ _ _ | lam _ _ | app _ _ | pair _ _
      | fst _ | snd _ | papp _ _ | abort | split _ _ _ _ | com _ _ _ _ _ _
      | fhcom _ _ _ _ _ _ | ann _ _
      | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
      | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _ | cGlue _ _ _ _
      | lift _ | glueTm _ _ _ _ _ _ | unglue _ _ _ _ | nil | cons _ _ | listRec _ _ _ _ | cList _
| base | loop _ | s1Rec _ _ _ _ | cS1 _ | north | south | merid _ _ | suspRec _ _ _ _ _ | coeSusp _ _ _ _ | cSusp _ | inTrunc _ | squash _ _ _ | truncRec _ _ _ _ | coeTrunc _ _ _ _ | cTrunc _ =>
          exact hPappWhnf hB
  | .abort => simp [lowerTmWith.lowerBody] at hB
  | .split φ t1 ψ u1 =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hφ : extCofEval0 φ with
      | true =>
          rw [hφ] at hB; simp only [↓reduceIte] at hB
          have hred : TmRed S (.split φ t1 ψ u1) t1 := .split_l hφ
          exact lowerSound_of_tmRed hSig ht_b hred
            (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
      | false =>
          rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
          cases hψ : extCofEval0 ψ with
          | true =>
              rw [hψ] at hB; simp only [↓reduceIte] at hB
              have hred : TmRed S (.split φ t1 ψ u1) u1 := .split_r hψ
              exact lowerSound_of_tmRed hSig ht_b hred
                (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
          | false => rw [hψ] at hB; simp at hB
  | .com A r r' φ t1 b1 =>
      simp only [lowerTmWith.lowerBody] at hB
      by_cases hrr' : r = r'
      · subst hrr'
        simp only [↓reduceIte] at hB
        exact lowerSound_of_tmRed hSig ht_b .com_refl
          (ihNext (TmRed.com_refl.sound hSig ht_b).2 hExpOnly hB)
      · simp only [hrr', ↓reduceIte] at hB
        cases hφ : extCofEval0 φ with
        | true =>
            rw [hφ] at hB; simp only [↓reduceIte] at hB
            have hred : TmRed S (.com A r r' φ t1 b1) (t1.dsubst1 r') := .com_face hφ
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
        | false =>
            rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
            cases hNormA : extNormTy normFuel S A with
            | none => rw [hNormA] at hB; cases hB
            | some A' =>
                rw [hNormA] at hB; dsimp only at hB
                have hStepA : TmRed S (.com A r r' φ t1 b1) (.com A' r r' φ t1 b1) :=
                  .com_ty_step (extNormTy_red normFuel S hNormA)
                have htA' : HasType S [] Γ (.com A' r r' φ t1 b1) T_b :=
                  (hStepA.sound hSig ht_b).2
                refine lowerSound_of_tmRed hSig ht_b hStepA ?_
                cases hguard : (isRefutable0 φ && A'.isF2Skeleton) with
                | true =>
                    rw [hguard] at hB; simp only [↓reduceIte] at hB
                    simp only [Bool.and_eq_true] at hguard
                    obtain ⟨href, hf2⟩ := hguard
                    obtain ⟨hA'wf, ht1, hb1, _, hTyEq⟩ := htA'.inv_com hSig
                    obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                    have hSB := ihSub ec b1 (some (A'.dsubst1 r)) hb1
                      (fun _ h => by cases h; rfl) hrB
                    have hRBty : rB.ty = A'.dsubst1 r :=
                      hSB.2.2.1 (A'.dsubst1 r) rfl (by rw [Ty.dsubst1, isF2Skeleton_dsubst]; exact hf2)
                    have hIrEq : rB.irTy = eraseTyOpt (A'.dsubst1 r') := by
                      rw [hSB.1, hRBty, Ty.dsubst1, Ty.dsubst1, eraseTyOpt_dsubst, eraseTyOpt_dsubst]
                    have hComSound : LowerSound S ec (.com A' r r' φ t1 b1) T_b none
                        ⟨A'.dsubst1 r', rB.irTy, rB.expr⟩ := by
                      refine ⟨hIrEq, hTyEq, (fun _ h _ => nomatch h), ?_⟩
                      intro γ ρ hρ
                      have hRelB := hSB.2.2.2 γ ρ hρ
                      rw [hRBty, ty_tsubst_dsubst1, Ty.dsubst1, eraseShape_dsubst] at hRelB
                      rw [ty_tsubst_dsubst1, Tm.tsubst, Ty.dsubst1, eraseShape_dsubst]
                      have hAγ : TyWf S [] .nil (A'.tsubst (TSub.dshift γ)) :=
                        hA'wf.tsubst .nil hρ.subValid.dshift
                      have htγ : HasType S [φ.dshift] .nil (t1.tsubst (TSub.dshift γ)) (A'.tsubst (TSub.dshift γ)) :=
                        ht1.tsubst .nil (hρ.subValid.dshift.faceCons φ.dshift)
                      have hf2γ : (A'.tsubst (TSub.dshift γ)).isF2Skeleton = true := by
                        rw [isF2Skeleton_tsubst]; exact hf2
                      have hres := com_refutable_extRelSh hSig hf2γ (r' := r') href hAγ htγ
                        (by rw [eraseShape_tsubst]; exact hRelB)
                      rw [eraseShape_tsubst] at hres; exact hres
                    exact finishLower_sound hSig exp_b hExpOnly hComSound hFin
                | false =>
                    rw [hguard] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
                    cases A' with
                    | glue α T e B =>
                        exact lowerSound_of_tmRed hSig htA' .com_glue
                          (ihNext (TmRed.com_glue.sound hSig htA').2 hExpOnly hB)
                    | pi A1 B1 =>
                        exact lowerSound_of_tmRed hSig htA' .com_pi
                          (ihNext (TmRed.com_pi.sound hSig htA').2 hExpOnly hB)
                    | sigma A1 B1 =>
                        exact lowerSound_of_tmRed hSig htA' .com_sigma
                          (ihNext (TmRed.com_sigma.sound hSig htA').2 hExpOnly hB)
                    | u l =>
                        exact lowerSound_of_tmRed hSig htA' .com_u
                          (ihNext (TmRed.com_u.sound hSig htA').2 hExpOnly hB)
                    | el a =>
                        cases a with
                        | papp p d0 =>
                            cases p with
                            | boolRec C scr p1 p2 =>
                                cases d0 with
                                | var i =>
                                    have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
                                    subst hi
                                    cases hLift : (liftBool && isRefutable0 φ) with
                                    | false => rw [hLift] at hB; simp at hB
                                    | true =>
                                        rw [hLift] at hB; simp only [↓reduceIte] at hB
                                        simp only [Bool.and_eq_true] at hLift
                                        obtain ⟨_, href⟩ := hLift
                                        cases hscr : tryUnshiftTm0 scr with
                                        | none => rw [hscr] at hB; cases hB
                                        | some scr0 =>
                                            cases hC0 : tryUnshiftTyVar0 C with
                                            | none => rw [hscr, hC0] at hB; cases hB
                                            | some C0 =>
                                                rw [hscr, hC0] at hB
                                                obtain ⟨rScr, hrScr, h1⟩ := except_ok_bind hB
                                                obtain ⟨irScr, hirScr, h2⟩ := except_ok_bind h1
                                                obtain ⟨r0, hr0, h3⟩ := except_ok_bind h2
                                                obtain ⟨r1, hr1, h4⟩ := except_ok_bind h3
                                                obtain ⟨hscr0, hCom1, hCom2, hA1T, hA2A1⟩ :=
                                                  liftBool_com_branch_hasType hSig htA' href hscr hC0
                                                have hSScr := ihSub ec scr0 (some .bool) hscr0
                                                  (fun _ h => by cases h; rfl) hrScr
                                                have hCom1T : HasType S [] Γ (.com (.el (.papp p1 (.var 0))) r r' φ t1 b1) T_b :=
                                                  .conv hCom1 hA1T
                                                have hS0 := ihSub ec (.com (.el (.papp p1 (.var 0))) r r' φ t1 b1)
                                                  exp_b hCom1T hExpOnly hr0
                                                have hCom2R0 : HasType S [] Γ (.com (.el (.papp p2 (.var 0))) r r' φ t1 b1) r0.ty :=
                                                  .conv hCom2 ((hA2A1.trans hA1T).trans hS0.2.1.sym)
                                                have hS1 := ihSub ec (.com (.el (.papp p2 (.var 0))) r r' φ t1 b1)
                                                  (some r0.ty) hCom2R0 (fun _ h => by cases h; rfl) hr1
                                                have hscrEq : scr0.dshift = scr := tryUnshiftTm0_sound hscr
                                                cases r0 with
                                                | mk r0ty r0ir r0ex =>
                                                    cases r0ex with
                                                    | erased =>
                                                        have hEr : eraseTyOpt r0ty = none := hS0.1.symm
                                                        refine finishLower_sound hSig exp_b hExpOnly
                                                          ⟨hEr.symm, hS0.2.1, (fun _ h _ => nomatch h), ?_⟩ h4
                                                        intro γ ρ hρ
                                                        exact extRelSh_erased hEr
                                                          ((HasType.conv htA' hS0.2.1.sym).tsubst .nil hρ.subValid)
                                                    | kept ir0 =>
                                                        rename_i T
                                                        by_cases hShEq : eraseShape r1.ty = eraseShape r0ty
                                                        · simp only [hShEq, ↓reduceIte] at h4
                                                          obtain ⟨ir1, hir1, hFin⟩ := except_ok_bind h4
                                                          refine finishLower_sound hSig exp_b hExpOnly
                                                            (res := ⟨r0ty, some T, .kept (.ite irScr ir0 ir1)⟩)
                                                            ⟨hS0.1, hS0.2.1, (fun _ h _ => nomatch h), ?_⟩ hFin
                                                          intro γ ρ hρ
                                                          have hRelScr := lowerRes_ir_extRelSh hSScr hirScr hρ
                                                          rw [hSScr.2.2.1 .bool rfl rfl] at hRelScr
                                                          have hRel0 := hS0.2.2.2 γ ρ hρ
                                                          have hRel1 := lowerRes_ir_extRelSh hS1 hir1 hρ
                                                          rw [hShEq] at hRel1
                                                          have hComTy : HasType S [] .nil
                                                              ((Tm.com (.el (.papp (.boolRec C scr p1 p2) (.var 0))) r r' φ t1 b1).tsubst γ)
                                                              (r0ty.tsubst γ) :=
                                                            (HasType.conv htA' hS0.2.1.sym).tsubst .nil hρ.subValid
                                                          have hScrSub : scr.tsubst (TSub.dshift γ) = (scr0.tsubst γ).dshift := by
                                                            rw [← hscrEq, tm_dshift_tsubst_dshift]
                                                          simp only [OptIRExpr.eval, IRExpr.eval]
                                                          cases hb : irScr.eval ρ with
                                                          | true =>
                                                              rw [hb] at hRelScr
                                                              simp only [↓reduceIte]
                                                              have hSt1 : CSteps S
                                                                  ((Tm.com (.el (.papp (.boolRec C scr p1 p2) (.var 0))) r r' φ t1 b1).tsubst γ)
                                                                  ((Tm.com (.el (.papp p1 (.var 0))) r r' φ t1 b1).tsubst γ) := by
                                                                simp only [Tm.tsubst, Ty.tsubst, hScrSub]
                                                                exact (CSteps.com_el_papp_boolRec hRelScr.2.2.1).trans
                                                                  (.single (.red (.com_ty_step (.el_cong (.papp_step .boolRec_true)))))
                                                              obtain ⟨hTmEq, _⟩ := hSt1.preserves hSig hComTy
                                                              exact ExtRelSh.expand hSig hComTy hSt1 hTmEq hRel0
                                                          | false =>
                                                              rw [hb] at hRelScr
                                                              simp only [Bool.false_eq_true, ↓reduceIte]
                                                              have hSt2 : CSteps S
                                                                  ((Tm.com (.el (.papp (.boolRec C scr p1 p2) (.var 0))) r r' φ t1 b1).tsubst γ)
                                                                  ((Tm.com (.el (.papp p2 (.var 0))) r r' φ t1 b1).tsubst γ) := by
                                                                simp only [Tm.tsubst, Ty.tsubst, hScrSub]
                                                                exact (CSteps.com_el_papp_boolRec hRelScr.2.2.1).trans
                                                                  (.single (.red (.com_ty_step (.el_cong (.papp_step .boolRec_false)))))
                                                              obtain ⟨hTmEq, _⟩ := hSt2.preserves hSig hComTy
                                                              exact ExtRelSh.expand hSig hComTy hSt2 hTmEq hRel1
                                                        · simp [hShEq] at h4
                                | zero | one => cases hB
                            | var _ | const _ _ | emptyRec _ _ | tt | true | false | zero | succ _
                            | natRec _ _ _ _ | inl _ | inr _ | sumRec _ _ _ _ | lam _ _ | app _ _ | pair _ _
                            | fst _ | snd _ | plam _ | papp _ _ | abort | split _ _ _ _ | com _ _ _ _ _ _
                            | fhcom _ _ _ _ _ _ | ann _ _
                            | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
                            | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _ | cGlue _ _ _ _
                            | lift _ | glueTm _ _ _ _ _ _ | unglue _ _ _ _ | nil | cons _ _ | listRec _ _ _ _ | cList _
| base | loop _ | s1Rec _ _ _ _ | cS1 _ | north | south | merid _ _ | suspRec _ _ _ _ _ | coeSusp _ _ _ _ | cSusp _ | inTrunc _ | squash _ _ _ | truncRec _ _ _ _ | coeTrunc _ _ _ _ | cTrunc _ => cases hB
                        | var _ | const _ _ | emptyRec _ _ | tt | true | false | boolRec _ _ _ _ | zero | succ _
                        | natRec _ _ _ _ | inl _ | inr _ | sumRec _ _ _ _ | lam _ _ | app _ _ | pair _ _
                        | fst _ | snd _ | plam _ | abort | split _ _ _ _ | com _ _ _ _ _ _
                        | fhcom _ _ _ _ _ _ | ann _ _
                        | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
                        | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _ | cGlue _ _ _ _
                        | lift _ | glueTm _ _ _ _ _ _ | unglue _ _ _ _ | nil | cons _ _ | listRec _ _ _ _ | cList _
| base | loop _ | s1Rec _ _ _ _ | cS1 _ | north | south | merid _ _ | suspRec _ _ _ _ _ | coeSusp _ _ _ _ | cSusp _ | inTrunc _ | squash _ _ _ | truncRec _ _ _ _ | coeTrunc _ _ _ _ | cTrunc _ => cases hB
                    | empty | unit | bool | nat | sum _ _ | pathP _ _ _ | list _ | s1 | susp _ | trunc _ => cases hB
  | .fhcom A r r' φ t1 b1 =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨hd, hAwf, ht1, hb1, hcap, hTyEq⟩ := ht_b.inv_fhcom hSig
      by_cases hrr' : r = r'
      · subst hrr'
        simp only [↓reduceIte] at hB
        have hb1T : HasType S [] Γ b1 T_b := .conv hb1 hTyEq
        obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := ihNext hb1T hExpOnly hB
        refine ⟨hIr, hRTy, hRExp, fun γ ρ hρ => ?_⟩
        have hFhTy : HasType S [] .nil ((Tm.fhcom A r r φ t1 b1).tsubst γ) (res.ty.tsubst γ) :=
          (HasType.conv ht_b hRTy.sym).tsubst .nil hρ.subValid
        have hStep : CStep S ((Tm.fhcom A r r φ t1 b1).tsubst γ) (b1.tsubst γ) := .fhcom_refl
        obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hFhTy
        exact ExtRelSh.expand hSig hFhTy (.single hStep) hTmEq (hRRel γ ρ hρ)
      · simp only [hrr', ↓reduceIte] at hB
        cases hφ : extCofEval0 φ with
        | true =>
            rw [hφ] at hB; simp only [↓reduceIte] at hB
            have hφE := extCofEval0_sound hφ
            have ht1r' : HasType S [] Γ (t1.dsubst1 r') T_b := by
              have h0 := (ht1.dsubst1_face r').faceCut
                (fun c hc => by cases hc with | head => exact hφE | tail _ hm => nomatch hm)
              simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
              exact .conv h0 hTyEq
            obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := ihNext ht1r' hExpOnly hB
            refine ⟨hIr, hRTy, hRExp, fun γ ρ hρ => ?_⟩
            have hRelT := hRRel γ ρ hρ
            rw [tm_tsubst_dsubst1] at hRelT
            have hFhTy : HasType S [] .nil ((Tm.fhcom A r r' φ t1 b1).tsubst γ) (res.ty.tsubst γ) :=
              (HasType.conv ht_b hRTy.sym).tsubst .nil hρ.subValid
            have hStep : CStep S ((Tm.fhcom A r r' φ t1 b1).tsubst γ)
                ((t1.tsubst (TSub.dshift γ)).dsubst1 r') := .fhcom_face hφ
            obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hFhTy
            exact ExtRelSh.expand hSig hFhTy (.single hStep) hTmEq hRelT
        | false =>
            rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
            cases hguard : (isRefutable0 φ && A.isF2Skeleton) with
            | true =>
                rw [hguard] at hB; simp only [↓reduceIte] at hB
                simp only [Bool.and_eq_true] at hguard
                obtain ⟨href, hf2⟩ := hguard
                obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                have hSB := ihSub ec b1 (some A) hb1 (fun _ h => by cases h; rfl) hrB
                have hRBty : rB.ty = A := hSB.2.2.1 A rfl hf2
                have hFhSound : LowerSound S ec (.fhcom A r r' φ t1 b1) T_b none rB := by
                  refine ⟨hSB.1, by rw [hRBty]; exact hTyEq, (fun _ h _ => nomatch h), ?_⟩
                  intro γ ρ hρ
                  have hRelB := hSB.2.2.2 γ ρ hρ
                  rw [hRBty] at hRelB ⊢
                  have hdγ : (A.tsubst γ).hasFhcom = true := by
                    cases A <;> simp [Ty.hasFhcom, Ty.tsubst] at hd ⊢
                  have hf2γ : (A.tsubst γ).isF2Skeleton = true := by
                    rw [isF2Skeleton_tsubst]; exact hf2
                  have hAγ : TyWf S [] .nil (A.tsubst γ) := hAwf.tsubst .nil hρ.subValid
                  have htγ : HasType S [φ.dshift] .nil (t1.tsubst (TSub.dshift γ)) (A.tsubst γ).dshift := by
                    have h0 := ht1.tsubst .nil (hρ.subValid.dshift.faceCons φ.dshift)
                    have hAd : A.dshift.tsubst (TSub.dshift γ) = (A.tsubst γ).dshift := by
                      rw [Ty.dshift, Ty.dshift, Ty.tsubst_dsubst_comm]; rfl
                    rw [hAd] at h0; exact h0
                  have hres := fhcom_refutable_extRelSh hSig hdγ hf2γ (r := r) (r' := r') href hAγ htγ
                    (by rw [eraseShape_tsubst]; exact hRelB)
                  rw [eraseShape_tsubst] at hres; exact hres
                exact finishLower_sound hSig exp_b hExpOnly hFhSound hFin
            | false => rw [hguard] at hB; simp at hB
  | .ann u A =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨hAwf, huA, hTyEq⟩ := ht_b.inv_ann hSig
      cases hNormA : extNormTy normFuel S A with
      | none => rw [hNormA] at hB; cases hB
      | some A' =>
          rw [hNormA] at hB; dsimp only at hB
          obtain ⟨hAA', _⟩ := (extNormTy_red normFuel S hNormA).sound hSig hAwf
          have huA' : HasType S [] Γ u A' := .conv huA hAA'
          obtain ⟨rU, hrU, hFin⟩ := except_ok_bind hB
          have hSU := ihSub ec u (some A') huA' (fun _ h => by cases h; rfl) hrU
          have hAnnSound : LowerSound S ec (.ann u A) T_b none rU := by
            refine ⟨hSU.1, (hSU.2.1.trans hAA'.sym).trans hTyEq, (fun _ h _ => nomatch h), ?_⟩
            intro γ ρ hρ
            have hRelU := hSU.2.2.2 γ ρ hρ
            have hAToRU : TyEq S [] Γ A rU.ty := hAA'.trans hSU.2.1.sym
            have hAnnTy : HasType S [] .nil ((Tm.ann u A).tsubst γ) (rU.ty.tsubst γ) :=
              (HasType.conv (.ann hAwf huA) hAToRU).tsubst .nil hρ.subValid
            have hBeta : TmEq S [] .nil ((Tm.ann u A).tsubst γ) (u.tsubst γ) (rU.ty.tsubst γ) :=
              ((TmEq.ann_beta hAwf huA).conv hAToRU).tsubst .nil hρ.subValid
            exact ExtRelSh.expand hSig hAnnTy (.single .ann_beta) hBeta hRelU
          exact finishLower_sound hSig exp_b hExpOnly hAnnSound hFin
  | .glueTm φ T e B u a =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hφ : extCofEval0 φ with
      | true =>
          rw [hφ] at hB; simp only [↓reduceIte] at hB
          have hred : TmRed S (.glueTm φ T e B u a) u := .glueTm_face hφ
          exact lowerSound_of_tmRed hSig ht_b hred
            (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
      | false => rw [hφ] at hB; simp at hB
  | .unglue φ e B g =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hφ : extCofEval0 φ with
      | true =>
          rw [hφ] at hB; simp only [↓reduceIte] at hB
          have hred : TmRed S (.unglue φ e B g) (.app (.fst e) g) := .unglue_face hφ
          exact lowerSound_of_tmRed hSig ht_b hred
            (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
      | false =>
          rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
          cases hwh : extWhnfTm normFuel S g with
          | none => rw [hwh] at hB; cases hB
          | some g' =>
              rw [hwh] at hB
              have hredG := extWhnfTm_red normFuel S hwh
              cases g' with
              | glueTm φ' T' e' B' u' a' =>
                  by_cases hmatch : (φ' = φ && e' = e && B' = B) = true
                  · simp only [hmatch, ↓reduceIte] at hB
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
                    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmatch
                    have hred : TmRed S (.unglue φ' e' B' g) a' :=
                      (TmRed.unglue_step hredG).trans .unglue_beta
                    exact lowerSound_of_tmRed hSig ht_b hred
                      (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
                  · have hmf : (decide (φ' = φ) && decide (e' = e) && decide (B' = B)) = false :=
                      Bool.eq_false_iff.mpr hmatch
                    simp [hmf] at hB
              | var _ | const _ _ | emptyRec _ _ | tt | true | false | boolRec _ _ _ _ | zero | succ _
              | natRec _ _ _ _ | inl _ | inr _ | sumRec _ _ _ _ | lam _ _ | app _ _ | pair _ _
              | fst _ | snd _ | plam _ | papp _ _ | abort | split _ _ _ _ | com _ _ _ _ _ _
              | fhcom _ _ _ _ _ _ | ann _ _
              | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
              | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _ | cGlue _ _ _ _
              | lift _ | unglue _ _ _ _ | nil | cons _ _ | listRec _ _ _ _ | cList _
              | base | loop _ | s1Rec _ _ _ _ | cS1 _ | north | south | merid _ _ | suspRec _ _ _ _ _ | coeSusp _ _ _ _ | cSusp _ | inTrunc _ | squash _ _ _ | truncRec _ _ _ _ | coeTrunc _ _ _ _ | cTrunc _ => cases hB
  | .nil =>
      cases exp_b with
      | none => simp [lowerTmWith.lowerBody] at hB
      | some E =>
          have hTE := hExpOnly E rfl; subst T_b
          cases E with
          | list A =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              have hEAeq := eraseCoreTy_ok_eq hEA
              injection h1 with hr; subst hr
              refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = eA from hEAeq.symm],
                .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
              intro γ ρ hρ
              have hNilTy := ht_b.tsubst .nil hρ.subValid
              exact ⟨hNilTy, A.tsubst γ, .refl (hNilTy.tyWf hSig), .refl, .refl hNilTy⟩
          | empty | unit | bool | nat | sum _ _ | pi _ _ | sigma _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | s1 | susp _ | trunc _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .cons h t =>
      cases exp_b with
      | some E =>
          have hTE := hExpOnly E rfl; subst T_b
          cases E with
          | list A =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hAf2 := eraseCoreTy_ok_f2 hEA
              obtain ⟨A', _, hh', ht', hListEq⟩ := ht_b.inv_cons hSig
              have hhA : HasType S [] Γ h A := .conv hh' hListEq.list_inj
              have htA : HasType S [] Γ t (.list A) := .conv ht' hListEq
              cases eA with
              | none =>
                  obtain ⟨rT, hrT, h2⟩ := except_ok_bind h1
                  obtain ⟨irT, hirT, h3⟩ := except_ok_bind h2
                  injection h3 with hr; subst hr
                  have hST := ihSub ec t (some (.list A)) htA (fun _ h => by cases h; rfl) hrT
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = none from hEAeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hConsTy := ht_b.tsubst .nil hρ.subValid
                  have hRelT := lowerRes_ir_extRelSh hST hirT hρ
                  rw [hST.2.2.1 (.list A) rfl (by simp [Ty.isF2Skeleton, hAf2])] at hRelT
                  refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                    h.tsubst γ, t.tsubst γ, .refl, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                  rw [show (eraseShape A).toIR = none from hEAeq.symm]
                  exact ⟨rfl, hhA.tsubst .nil hρ.subValid⟩
              | some tA =>
                  obtain ⟨rH, hrH, h2⟩ := except_ok_bind h1
                  obtain ⟨irH, hirH, h3⟩ := except_ok_bind h2
                  obtain ⟨rT, hrT, h4⟩ := except_ok_bind h3
                  obtain ⟨irT, hirT, h5⟩ := except_ok_bind h4
                  injection h5 with hr; subst hr
                  have hSH := ihSub ec h (some A) hhA (fun _ h => by cases h; rfl) hrH
                  have hST := ihSub ec t (some (.list A)) htA (fun _ h => by cases h; rfl) hrT
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hConsTy := ht_b.tsubst .nil hρ.subValid
                  have hRelH := lowerRes_ir_extRelSh hSH hirH hρ
                  rw [hSH.2.2.1 A rfl hAf2] at hRelH
                  have hRelT := lowerRes_ir_extRelSh hST hirT hρ
                  rw [hST.2.2.1 (.list A) rfl (by simp [Ty.isF2Skeleton, hAf2])] at hRelT
                  refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                    h.tsubst γ, t.tsubst γ, .refl, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                  rw [show (eraseShape A).toIR = some tA from hEAeq.symm]
                  exact ⟨rfl, hRelH⟩
          | empty | unit | bool | nat | sum _ _ | pi _ _ | sigma _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | s1 | susp _ | trunc _ =>
              simp [lowerTmWith.lowerBody] at hB
      | none =>
          simp only [lowerTmWith.lowerBody] at hB
          obtain ⟨A0, _, hh0, ht0, hListEq0⟩ := ht_b.inv_cons hSig
          cases hrH : lowerNext chain ec h none with
          | ok rH =>
              rw [hrH] at hB; dsimp only at hB
              have hSH := ihSub ec h none hh0 (fun _ h => nomatch h) hrH
              let A := rH.ty
              have hAA0 : TyEq S [] Γ A A0 := hSH.2.1
              have hhA : HasType S [] Γ h A := .conv hh0 hAA0.sym
              have htA : HasType S [] Γ t (.list A) := .conv ht0 (.list hAA0.sym)
              have hTyOut : TyEq S [] Γ (.list A) T_b := (TyEq.list hAA0).trans hListEq0
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hAf2 := eraseCoreTy_ok_f2 hEA
              cases eA with
              | none =>
                  obtain ⟨rT, hrT, h2⟩ := except_ok_bind h1
                  obtain ⟨irT, hirT, h3⟩ := except_ok_bind h2
                  injection h3 with hr; subst hr
                  have hST := ihSub ec t (some (.list A)) htA (fun _ h => by cases h; rfl) hrT
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = none from hEAeq.symm]; rfl,
                    hTyOut, (fun _ h _ => nomatch h), ?_⟩
                  intro γ ρ hρ
                  have hConsTy : HasType S [] .nil ((Tm.cons h t).tsubst γ) (.list (A.tsubst γ)) :=
                    (HasType.cons hhA htA).tsubst .nil hρ.subValid
                  have hRelT := lowerRes_ir_extRelSh hST hirT hρ
                  rw [hST.2.2.1 (.list A) rfl (by exact hAf2)] at hRelT
                  refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                    h.tsubst γ, t.tsubst γ, .refl, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                  rw [show (eraseShape A).toIR = none from hEAeq.symm]
                  exact ⟨rfl, hhA.tsubst .nil hρ.subValid⟩
              | some tA =>
                  obtain ⟨irH, hirH, h2⟩ := except_ok_bind h1
                  obtain ⟨rT, hrT, h3⟩ := except_ok_bind h2
                  obtain ⟨irT, hirT, h4⟩ := except_ok_bind h3
                  injection h4 with hr; subst hr
                  have hST := ihSub ec t (some (.list A)) htA (fun _ h => by cases h; rfl) hrT
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm]; rfl,
                    hTyOut, (fun _ h _ => nomatch h), ?_⟩
                  intro γ ρ hρ
                  have hConsTy : HasType S [] .nil ((Tm.cons h t).tsubst γ) (.list (A.tsubst γ)) :=
                    (HasType.cons hhA htA).tsubst .nil hρ.subValid
                  have hRelH0 := lowerRes_ir_extRelSh hSH hirH hρ
                  have hRelH := ExtRelSh.conv (hAA0.sym.tsubst .nil hρ.subValid) hRelH0
                  have hRelT := lowerRes_ir_extRelSh hST hirT hρ
                  rw [hST.2.2.1 (.list A) rfl (by exact hAf2)] at hRelT
                  refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                    h.tsubst γ, t.tsubst γ, .refl, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                  rw [show (eraseShape A).toIR = some tA from hEAeq.symm]
                  exact ⟨rfl, hRelH⟩
          | error err =>
              rw [hrH] at hB
              cases err with
              | cannotInfer =>
                  obtain ⟨rT, hrT, h1⟩ := except_ok_bind hB
                  have hST := ihSub ec t none ht0 (fun _ h => nomatch h) hrT
                  cases hRty : rT.ty with
                  | empty | unit | bool | nat | sum _ _ | pi _ _ | sigma _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | s1 | susp _ | trunc _ =>
                      rw [hRty] at h1; cases h1
                  | list A =>
                      rw [hRty] at h1
                      have hListEq : TyEq S [] Γ (.list A) (.list A0) := by rw [← hRty]; exact hST.2.1
                      have hAA0 : TyEq S [] Γ A A0 := hListEq.list_inj
                      have hhA : HasType S [] Γ h A := .conv hh0 hAA0.sym
                      have htA : HasType S [] Γ t (.list A) := .conv ht0 hListEq.sym
                      have hTyOut : TyEq S [] Γ (.list A) T_b := hListEq.trans hListEq0
                      obtain ⟨eA, hEA, h2⟩ := except_ok_bind h1
                      have hEAeq := eraseCoreTy_ok_eq hEA
                      have hAf2 := eraseCoreTy_ok_f2 hEA
                      cases eA with
                      | none =>
                          obtain ⟨irT, hirT, h3⟩ := except_ok_bind h2
                          injection h3 with hr; subst hr
                          refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = none from hEAeq.symm]; rfl,
                            hTyOut, (fun _ h _ => nomatch h), ?_⟩
                          intro γ ρ hρ
                          have hConsTy : HasType S [] .nil ((Tm.cons h t).tsubst γ) (.list (A.tsubst γ)) :=
                            (HasType.cons hhA htA).tsubst .nil hρ.subValid
                          have hRelT0 := lowerRes_ir_extRelSh hST hirT hρ
                          rw [hRty] at hRelT0
                          have hRelT := ExtRelSh.conv (hListEq.sym.tsubst .nil hρ.subValid) hRelT0
                          refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                            h.tsubst γ, t.tsubst γ, .refl, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                          rw [show (eraseShape A).toIR = none from hEAeq.symm]
                          exact ⟨rfl, hhA.tsubst .nil hρ.subValid⟩
                      | some tA =>
                          obtain ⟨rH, hrH', h3⟩ := except_ok_bind h2
                          obtain ⟨irH, hirH, h4⟩ := except_ok_bind h3
                          obtain ⟨irT, hirT, h5⟩ := except_ok_bind h4
                          injection h5 with hr; subst hr
                          have hSH := ihSub ec h (some A) hhA (fun _ h => by cases h; rfl) hrH'
                          refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm]; rfl,
                            hTyOut, (fun _ h _ => nomatch h), ?_⟩
                          intro γ ρ hρ
                          have hConsTy : HasType S [] .nil ((Tm.cons h t).tsubst γ) (.list (A.tsubst γ)) :=
                            (HasType.cons hhA htA).tsubst .nil hρ.subValid
                          have hRelH := lowerRes_ir_extRelSh hSH hirH hρ
                          rw [hSH.2.2.1 A rfl hAf2] at hRelH
                          have hRelT0 := lowerRes_ir_extRelSh hST hirT hρ
                          rw [hRty] at hRelT0
                          have hRelT := ExtRelSh.conv (hListEq.sym.tsubst .nil hρ.subValid) hRelT0
                          refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                            h.tsubst γ, t.tsubst γ, .refl, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                          rw [show (eraseShape A).toIR = some tA from hEAeq.symm]
                          exact ⟨rfl, hRelH⟩
              | unknownEntry _ | dependsOnAxiom _ _ | dependsOnOpaque _ _ | liveCubicalOp _
              | unsupportedEmptyType | erasedExportType | nonDataExportType | fuelExhausted _
              | expectedPi | expectedSigma | expectedSum | expectedList | irTypeMismatch =>
                  cases hB
  | .listRec C z c scr =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨A0, hA0wf, hCwf, hZTy, hCTy, hScrTy, hTyEq⟩ := ht_b.inv_listRec hSig
      cases hNormC : extNormTy normFuel S C with
      | none => rw [hNormC] at hB; cases hB
      | some C' =>
          rw [hNormC] at hB; dsimp only at hB
          obtain ⟨hCC', hC'wf⟩ := (extNormTy_red normFuel S hNormC).sound hSig hCwf
          have hTyEq' : TyEq S [] Γ (C'.tsubst1 scr) T_b :=
            (hCC'.sym.tsubst1 ht_b.ctxWf hScrTy).trans hTyEq
          split at hB
          · cases hB
          · next hC =>
              have hECeq := eraseCoreTy_ok_eq hC
              have hEr : eraseTyOpt (C'.tsubst1 scr) = none := by rw [eraseTyOpt_tsubst1]; exact hECeq.symm
              refine finishLower_sound hSig exp_b hExpOnly ⟨hEr.symm, hTyEq', (fun _ h _ => nomatch h), ?_⟩ hB
              intro γ ρ hρ
              have hTerm' : HasType S [] Γ (.listRec C z c scr) (C'.tsubst1 scr) :=
                .conv (.listRec hA0wf hCwf hZTy hCTy hScrTy) (hCC'.tsubst1 ht_b.ctxWf hScrTy)
              exact extRelSh_erased hEr (hTerm'.tsubst .nil hρ.subValid)
          · next T hC =>
              have hECeq := eraseCoreTy_ok_eq hC
              have hC'f2 := eraseCoreTy_ok_f2 hC
              obtain ⟨rScr, hrScr, h1⟩ := except_ok_bind hB
              have hSScr := ihSub ec scr none hScrTy (fun _ h => nomatch h) hrScr
              cases hRty : rScr.ty with
              | empty | unit | bool | nat | sum _ _ | pi _ _ | sigma _ _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | s1 | susp _ | trunc _ =>
                  rw [hRty] at h1; cases h1
              | list A =>
                  rw [hRty] at h1
                  have hListEq : TyEq S [] Γ (.list A) (.list A0) := by rw [← hRty]; exact hSScr.2.1
                  have hAA0 : TyEq S [] Γ A A0 := hListEq.list_inj
                  have hAwf : TyWf S [] Γ A := (hAA0.tyWfs hSig).1
                  have hCC'_A : TyEq S [] (.snoc Γ (.list A)) C C' :=
                    hCC'.ctxConv1 (.list hAwf) hListEq
                  have hCwf_A : TyWf S [] (.snoc Γ (.list A)) C := (hCC'_A.tyWfs hSig).1
                  have hC'wf_A : TyWf S [] (.snoc Γ (.list A)) C' := (hCC'_A.tyWfs hSig).2
                  have hZTy' : HasType S [] Γ z (C'.tsubst1 .nil) :=
                    .conv hZTy (hCC'_A.tsubst1 hAwf.ctxWf (.nil hAwf))
                  have hAs : TyWf S [] (.snoc Γ A) A.tshift := hAwf.tshift hAwf.ctxWf hAwf
                  have hΓ2 : CtxWf S [] (.snoc (.snoc Γ A) (.list A.tshift)) :=
                    .snoc (.snoc hAwf.ctxWf hAwf) (.list hAs)
                  have hCm : TyWf S [] (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive) :=
                    hCwf_A.tren hΓ2 (RenValid.listMotive Γ A)
                  have hC'm : TyWf S [] (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive) :=
                    hC'wf_A.tren hΓ2 (RenValid.listMotive Γ A)
                  have hCtxEq2 : CtxEq S [] (.snoc (.snoc Γ A) (.list A.tshift))
                      (.snoc (.snoc Γ A0) (.list A0.tshift)) :=
                    .snoc (.snoc (.refl hAwf.ctxWf) hAA0) (.list (hAA0.tshift hAwf.ctxWf hAwf))
                  have hCTy_A : HasType S []
                      (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
                      c (C.tsubst TSub.listStep) :=
                    hCTy.ctxConv (.snoc hΓ2 hCm) (.snoc hCtxEq2 (.refl hCm))
                  have hCTy_A' : HasType S []
                      (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive))
                      c (C'.tsubst TSub.listStep) :=
                    .conv (hCTy_A.ctxConv1 hC'm (hCC'_A.sym.tren hΓ2 (RenValid.listMotive Γ A)))
                      (hCC'_A.tsubst (.snoc hΓ2 hC'm) (subValid_listStep hAwf hC'wf_A))
                  dsimp only at h1
                  split at h1
                  · cases h1
                  · next eA hA =>
                      have hEAeq := eraseCoreTy_ok_eq hA
                      obtain ⟨irScr, hirScr, h2⟩ := except_ok_bind h1
                      obtain ⟨rZ, hrZ, h3⟩ := except_ok_bind h2
                      obtain ⟨irZ, hirZ, h4⟩ := except_ok_bind h3
                      obtain ⟨irC, hirC, hFin⟩ := except_ok_bind h4
                      have hSZ := ihSub ec z (some (C'.tsubst1 .nil)) hZTy'
                        (fun _ h => by cases h; rfl) hrZ
                      refine finishLower_sound hSig exp_b hExpOnly
                        ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq', (fun _ h _ => nomatch h), ?_⟩ hFin
                      intro γ ρ hρ
                      have hSub := hρ.subValid
                      let Cγ : Ty 0 1 := C.tsubst (TSub.lift γ)
                      let C'γ : Ty 0 1 := C'.tsubst (TSub.lift γ)
                      let z' : Tm 0 0 := z.tsubst γ
                      let c' : Tm 0 3 := c.tsubst (TSub.lift3 γ)
                      have hA' : TyWf S [] .nil (A.tsubst γ) := hAwf.tsubst .nil hSub
                      have hCγ : TyWf S [] (.snoc .nil (.list (A.tsubst γ))) Cγ :=
                        hCwf_A.tsubst (.snoc .nil (.list hA')) (hSub.lift .nil (.list A) (.list hA'))
                      have hC'γ : TyWf S [] (.snoc .nil (.list (A.tsubst γ))) C'γ :=
                        hC'wf_A.tsubst (.snoc .nil (.list hA')) (hSub.lift .nil (.list A) (.list hA'))
                      have hCC'γ : TyEq S [] (.snoc .nil (.list (A.tsubst γ))) Cγ C'γ :=
                        hCC'_A.tsubst (.snoc .nil (.list hA')) (hSub.lift .nil (.list A) (.list hA'))
                      have hz' : HasType S [] .nil z' (Cγ.tsubst1 .nil) := by
                        have h0 := hZTy.tsubst .nil hSub
                        rw [ty_tsubst_tsubst1] at h0; exact h0
                      have hc' : HasType S []
                          (.snoc (.snoc (.snoc .nil (A.tsubst γ)) (.list (A.tsubst γ).tshift)) (Cγ.tren TRen.listMotive))
                          c' (Cγ.tsubst TSub.listStep) := by
                        have hAs' := hA'.tshift .nil hA'
                        have hΔ2 : CtxWf S [] (.snoc (.snoc .nil (A.tsubst γ)) (.list (A.tsubst γ).tshift)) :=
                          .snoc (.snoc .nil hA') (.list hAs')
                        have hCm' : TyWf S [] (.snoc (.snoc .nil (A.tsubst γ)) (.list (A.tsubst γ).tshift))
                            (Cγ.tren TRen.listMotive) :=
                          hCγ.tren hΔ2 (RenValid.listMotive .nil (A.tsubst γ))
                        have hSub1 := hSub.lift .nil A hA'
                        have hSub2 : SubValid S [] (.snoc (.snoc .nil (A.tsubst γ)) (.list (A.tsubst γ).tshift))
                            (.snoc (.snoc Γ A) (.list A.tshift)) (TSub.lift2 γ) := by
                          have h := hSub1.lift (.snoc .nil hA') (.list A.tshift) (by
                            simpa only [Ty.tsubst, Ty.tshift_tsubst] using TyWf.list hAs')
                          simpa only [Ty.tsubst, Ty.tshift_tsubst, TSub.lift2] using h
                        have hSub3 : SubValid S []
                            (.snoc (.snoc (.snoc .nil (A.tsubst γ)) (.list (A.tsubst γ).tshift)) (Cγ.tren TRen.listMotive))
                            (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
                            (TSub.lift3 γ) := by
                          have hCmSub : (C.tren TRen.listMotive).tsubst (TSub.lift2 γ) = Cγ.tren TRen.listMotive := by
                            simp only [Cγ, Ty.tsubst_tren, Ty.tren_tsubst, TSub.lift2_comp_listMotive]
                          have h := hSub2.lift hΔ2 (C.tren TRen.listMotive) (by rw [hCmSub]; exact hCm')
                          simpa only [hCmSub, TSub.lift3] using h
                        have h0 := hCTy_A.tsubst (.snoc hΔ2 hCm') hSub3
                        have hListStep : (C.tsubst TSub.listStep).tsubst (TSub.lift3 γ) = Cγ.tsubst TSub.listStep := by
                          simp only [Cγ, Ty.tsubst_comp]; congr 1; funext x
                          refine Fin.cases rfl (fun j => ?_) x
                          simp only [TSub.comp, TSub.listStep, TSub.lift3, TSub.lift2, TSub.lift,
                            Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren, Tm.tren_comp]
                          exact (Tm.tsubst_ofRen (TRen.shift ∘ TRen.shift ∘ TRen.shift) (γ j)).symm
                        rw [hListStep] at h0; exact h0
                      have hRelZ : ExtRelSh S (C'γ.tsubst1 .nil) z' (eraseShape C') (some T) (irZ.eval ρ) := by
                        have h0 := lowerRes_ir_extRelSh hSZ hirZ hρ
                        rw [hSZ.2.2.1 (C'.tsubst1 .nil) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                          eraseShape_tsubst1, ty_tsubst_tsubst1] at h0; exact h0
                      have hRelScr0 := lowerRes_ir_extRelSh hSScr hirScr hρ
                      rw [hRty] at hRelScr0
                      have hRelScr := ExtRelSh.conv (hListEq.sym.tsubst .nil hSub) hRelScr0
                      simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst, ty_tsubst_tsubst1, eraseShape_tsubst1]
                      have hInd : ∀ (ys : List (eA.getD .unit).denote) (w : Tm 0 0),
                          HasType S [] .nil w (.list (A.tsubst γ)) →
                          ExtRelList S (A.tsubst γ) (fun h x =>
                            match (eraseShape A).toIR with
                            | none => eA.getD .unit = .unit ∧ HasType S [] .nil h (A.tsubst γ)
                            | some T' => ∃ heq : T' = eA.getD .unit,
                                ExtRelSh S (A.tsubst γ) h (eraseShape A) (some T') (heq ▸ x)) w ys →
                          ExtRelSh S (C'γ.tsubst1 w) (.listRec Cγ z' c' w) (eraseShape C') (some T)
                            (listFoldHost (irZ.eval ρ) (fun h t ih => irC.eval (ih, t, h, ρ)) ys) := by
                        intro ys
                        induction ys with
                        | nil =>
                            intro w hw ⟨hst, hweq⟩
                            have hCeq := (TyEq.tsubst1_cong .nil hCγ hw hweq).sym
                            have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hw hweq).sym
                            have hRecTy : HasType S [] .nil (.listRec Cγ z' c' w) (C'γ.tsubst1 w) :=
                              .conv (.listRec hA' hCγ hz' hc' hw) (hCC'γ.tsubst1 .nil hw)
                            have hRecSt : CSteps S (.listRec Cγ z' c' w) z' :=
                              (CSteps.listRec hst).trans (.single .listRec_nil)
                            have hRecEq : TmEq S [] .nil (.listRec Cγ z' c' w) z' (C'γ.tsubst1 w) :=
                              ((TmEq.listRec_cong hA' hCγ (.refl hCγ) (.refl hz') (.refl hc') hweq).trans
                                ((TmEq.listRec_nil hA' hCγ hz' hc').conv hCeq)).conv (hCC'γ.tsubst1 .nil hw)
                            exact ExtRelSh.expand hSig hRecTy hRecSt hRecEq (ExtRelSh.conv hC'eq hRelZ)
                        | cons y yr ihy =>
                            intro w hw ⟨hdTm, tlTm, hst, hweq, hhdRel, htlRel⟩
                            have hConsTy := (hweq.hasTypes hSig).2
                            obtain ⟨_, _, hhd0, htl0, hLEq⟩ := hConsTy.inv_cons hSig
                            have hhdTy : HasType S [] .nil hdTm (A.tsubst γ) := .conv hhd0 hLEq.list_inj
                            have htlTy : HasType S [] .nil tlTm (.list (A.tsubst γ)) := .conv htl0 hLEq
                            have hIH := ihy tlTm htlTy htlRel
                            let ihVal := listFoldHost (irZ.eval ρ) (fun h t ih => irC.eval (ih, t, h, ρ)) yr
                            let ihTm := Tm.listRec Cγ z' c' tlTm
                            let γ1 : TSub 0 0 (n + 1) := TSub.cons hdTm γ
                            let γ2 : TSub 0 0 (n + 2) := TSub.cons tlTm γ1
                            let γ3 : TSub 0 0 (n + 3) := TSub.cons ihTm γ2
                            have hTlExt : ExtRelSh S (.list (A.tsubst γ)) tlTm (.list (eraseShape A))
                                (some (.list (eA.getD .unit))) yr :=
                              ⟨htlTy, A.tsubst γ, .refl (.list hA'), htlRel⟩
                            have hCeq := (TyEq.tsubst1_cong .nil hCγ hw hweq).sym
                            have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hw hweq).sym
                            have hRecTy : HasType S [] .nil (.listRec Cγ z' c' w) (C'γ.tsubst1 w) :=
                              .conv (.listRec hA' hCγ hz' hc' hw) (hCC'γ.tsubst1 .nil hw)
                            have hRecSt : CSteps S (.listRec Cγ z' c' w) (c'.tsubst3 hdTm tlTm ihTm) :=
                              (CSteps.listRec hst).trans (.single .listRec_cons)
                            have hRecEq : TmEq S [] .nil (.listRec Cγ z' c' w) (c'.tsubst3 hdTm tlTm ihTm)
                                (C'γ.tsubst1 w) :=
                              ((TmEq.listRec_cong hA' hCγ (.refl hCγ) (.refl hz') (.refl hc') hweq).trans
                                ((TmEq.listRec_cons hA' hCγ hz' hc' hhdTy htlTy).conv hCeq)).conv
                                (hCC'γ.tsubst1 .nil hw)
                            rw [listFoldHost_cons]
                            cases eA with
                            | some tA' =>
                                simp only [lowerListBranch, Option.getD_some] at hirC y yr ihy ihVal ⊢
                                obtain ⟨rC, hrC, hExC⟩ := except_ok_bind hirC
                                have hLA : eraseTyOpt (.list A.tshift) = some (.list tA') := by
                                  simp only [eraseTyOpt, eraseShape, EShape.toIR, eraseShape_tshift]
                                  rw [show (eraseShape A).toIR = some tA' from hEAeq.symm]; rfl
                                have hCmIr : eraseTyOpt (C'.tren TRen.listMotive) = some T := by
                                  rw [eraseTyOpt_tren]; exact hECeq.symm
                                let ec1 := ECtx.keep hEAeq.symm ec
                                let ec2 := ECtx.keep hLA ec1
                                let ec3 := ECtx.keep hCmIr ec2
                                have hSC := ihSub ec3 c (some (C'.tsubst TSub.listStep)) hCTy_A'
                                  (fun _ h => by cases h; rfl) hrC
                                rw [show (eraseShape A).toIR = some tA' from hEAeq.symm] at hhdRel
                                obtain ⟨_, hhdExt⟩ := hhdRel
                                have hSub1 : SubExtRel S ec1 γ1 (y, ρ) := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [γ1, TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hhdExt
                                  · rw [tsub_cons_tail]; exact hρ
                                have hSub2 : SubExtRel S ec2 γ2 (yr, y, ρ) := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [γ2, TSub.cons, Fin.cases_zero, tsub_cons_tail,
                                      Ty.tsubst, ty_tshift_tsubst_tail, eraseShape, eraseShape_tshift]
                                    exact hTlExt
                                  · rw [tsub_cons_tail]; exact hSub1
                                have hSub3 : SubExtRel S ec3 γ3 (ihVal, yr, y, ρ) := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [γ3, γ2, γ1, TSub.cons, Fin.cases_zero, tsub_cons_tail,
                                      ty_tren_listMotive_cons2, eraseShape_tren]
                                    exact hIH
                                  · rw [tsub_cons_tail]; exact hSub2
                                have hStepRel := lowerRes_ir_extRelSh hSC hExC hSub3
                                rw [hSC.2.2.1 (C'.tsubst TSub.listStep) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                                  eraseShape_tsubst, tm_tsubst_cons3, ty_tsubst_listStep_cons3] at hStepRel
                                exact ExtRelSh.expand hSig hRecTy hRecSt hRecEq (ExtRelSh.conv hC'eq hStepRel)
                            | none =>
                                simp only [lowerListBranch, Option.getD_none] at hirC y yr ihy ihVal ⊢
                                obtain ⟨rC, hrC, h5⟩ := except_ok_bind hirC
                                obtain ⟨irC0, hExC, h6⟩ := except_ok_bind h5
                                injection h6 with hCeqIr; subst hCeqIr
                                have hLA : eraseTyOpt (.list A.tshift) = some (.list .unit) := by
                                  simp only [eraseTyOpt, eraseShape, EShape.toIR, eraseShape_tshift]
                                  rw [show (eraseShape A).toIR = none from hEAeq.symm]; rfl
                                have hCmIr : eraseTyOpt (C'.tren TRen.listMotive) = some T := by
                                  rw [eraseTyOpt_tren]; exact hECeq.symm
                                let ec1 := ECtx.drop hEAeq.symm ec
                                let ec2 := ECtx.keep hLA ec1
                                let ec3 := ECtx.keep hCmIr ec2
                                have hSC := ihSub ec3 c (some (C'.tsubst TSub.listStep)) hCTy_A'
                                  (fun _ h => by cases h; rfl) hrC
                                have hSub1 : SubExtRel S ec1 γ1 ρ := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [γ1, TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hhdTy
                                  · rw [tsub_cons_tail]; exact hρ
                                have hSub2 : SubExtRel S ec2 γ2 (yr, ρ) := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [γ2, TSub.cons, Fin.cases_zero, tsub_cons_tail,
                                      Ty.tsubst, ty_tshift_tsubst_tail, eraseShape, eraseShape_tshift]
                                    exact hTlExt
                                  · rw [tsub_cons_tail]; exact hSub1
                                have hSub3 : SubExtRel S ec3 γ3 (ihVal, yr, ρ) := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [γ3, γ2, γ1, TSub.cons, Fin.cases_zero, tsub_cons_tail,
                                      ty_tren_listMotive_cons2, eraseShape_tren]
                                    exact hIH
                                  · rw [tsub_cons_tail]; exact hSub2
                                have hStepRel := lowerRes_ir_extRelSh hSC hExC hSub3
                                rw [hSC.2.2.1 (C'.tsubst TSub.listStep) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                                  eraseShape_tsubst, tm_tsubst_cons3, ty_tsubst_listStep_cons3] at hStepRel
                                have hRenEval : (irC0.rename (IRRen.lift (IRRen.lift (fun m => .there m)))).eval
                                    (ihVal, yr, y, ρ) = irC0.eval (ihVal, yr, ρ) := by
                                  refine irC0.eval_rename _ (fun {B} m => ?_)
                                  cases m with
                                  | here => rfl
                                  | there m =>
                                      cases m with
                                      | here => rfl
                                      | there m => rfl
                                change ExtRelSh S (C'γ.tsubst1 w) (.listRec Cγ z' c' w) (eraseShape C') (some T)
                                  ((irC0.rename (IRRen.lift (IRRen.lift (fun m => .there m)))).eval (ihVal, yr, y, ρ))
                                rw [hRenEval]
                                exact ExtRelSh.expand hSig hRecTy hRecSt hRecEq (ExtRelSh.conv hC'eq hStepRel)
                      exact hInd (irScr.eval ρ) (scr.tsubst γ) hRelScr.hasType (ExtRelSh.elim_list hRelScr)
  | .s1Rec C b l x =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S (.s1Rec C b l x) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .s1Rec C b l x
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            have hred := extWhnfTm_red normFuel S hwh
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
  | .suspRec C nTerm sTerm m x =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S (.suspRec C nTerm sTerm m x) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .suspRec C nTerm sTerm m x
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            have hred := extWhnfTm_red normFuel S hwh
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
  | .coeSusp A r r' b =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S (.coeSusp A r r' b) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .coeSusp A r r' b
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            have hred := extWhnfTm_red normFuel S hwh
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
  | .truncRec C f sq x =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S (.truncRec C f sq x) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .truncRec C f sq x
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            have hred := extWhnfTm_red normFuel S hwh
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
  | .coeTrunc A r r' b =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S (.coeTrunc A r r' b) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .coeTrunc A r r' b
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            have hred := extWhnfTm_red normFuel S hwh
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext (hred.sound hSig ht_b).2 hExpOnly hB)
  | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _ _
  | .lift _ | .cList _ | .base | .loop _ | .cS1 _
  | .north | .south | .merid _ _ | .cSusp _
  | .inTrunc _ | .squash _ _ _ | .cTrunc _ =>
      simp [lowerTmWith.lowerBody] at hB

private theorem lowerTm_sound {S : Sig} (hSig : SigWf S) (liftBool : Bool) :
    ∀ (fuel : Nat) {chain : List DeclId} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
      {ec : ECtx n Γ irΓ} {t : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)}
      {res : LowerRes n irΓ},
      HasType S [] Γ t T_true → (∀ E, exp = some E → T_true = E) →
      lowerTm liftBool fuel S chain ec t exp = .ok res →
      LowerSound S ec t T_true exp res
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, _, _, _, _, ec, t, _, exp, _, ht, hExp, h =>
      lowerTmWith_sound hSig liftBool (fuel + 1)
        (fun ht' hExp' h' => lowerTm_sound hSig liftBool fuel ht' hExp' h') ec t exp ht hExp h

/-! ## 8. Top-Level Entry-Point Extraction (`extractToIR`) & `extract_sound` -/

/-- Match an `IRTy` against a first-order observable `DataTy`. -/
def irTyToDataTy : IRTy → Option DataTy
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .pair A B => do
      let dA ← irTyToDataTy A
      let dB ← irTyToDataTy B
      some (.pair dA dB)
  | .sum A B => do
      let dA ← irTyToDataTy A
      let dB ← irTyToDataTy B
      some (.sum dA dB)
  | .list A => do
      let dA ← irTyToDataTy A
      some (.list dA)
  | .arr _ _ => none

theorem irTyToDataTy_toIR : ∀ {T : IRTy} {D : DataTy}, irTyToDataTy T = some D → T = D.toIR
  | .unit, _, h => by cases h; rfl
  | .bool, _, h => by cases h; rfl
  | .nat, _, h => by cases h; rfl
  | .pair A B, _, h => by
      cases hA : irTyToDataTy A with
      | none => simp [irTyToDataTy, hA] at h
      | some dA =>
          cases hB : irTyToDataTy B with
          | none => simp [irTyToDataTy, hA, hB] at h
          | some dB =>
              simp [irTyToDataTy, hA, hB] at h; subst h
              rw [irTyToDataTy_toIR hA, irTyToDataTy_toIR hB]
  | .sum A B, _, h => by
      cases hA : irTyToDataTy A with
      | none => simp [irTyToDataTy, hA] at h
      | some dA =>
          cases hB : irTyToDataTy B with
          | none => simp [irTyToDataTy, hA, hB] at h
          | some dB =>
              simp [irTyToDataTy, hA, hB] at h; subst h
              rw [irTyToDataTy_toIR hA, irTyToDataTy_toIR hB]
  | .list A, _, h => by
      cases hA : irTyToDataTy A with
      | none => simp [irTyToDataTy, hA] at h
      | some dA =>
          simp [irTyToDataTy, hA] at h; subst h
          rw [irTyToDataTy_toIR hA]
  | .arr _ _, _, h => by cases h

/-- Peel curried `DataTy` inputs and final `DataTy` output from an erased `IRTy`. -/
def irTyToExportSig : IRTy → Option ExportSig
  | .arr A B => do
      let dA ← irTyToDataTy A
      let es ← irTyToExportSig B
      some { inputs := dA :: es.inputs, output := es.output }
  | T => do
      let dOut ← irTyToDataTy T
      some { inputs := [], output := dOut }

theorem irTyToExportSig_toIRTy :
    ∀ {T : IRTy} {es : ExportSig}, irTyToExportSig T = some es → T = es.toIRTy
  | .arr A B, _, h => by
      cases hA : irTyToDataTy A with
      | none => simp [irTyToExportSig, hA] at h
      | some dA =>
          cases hB : irTyToExportSig B with
          | none => simp [irTyToExportSig, hA, hB] at h
          | some es' =>
              simp [irTyToExportSig, hA, hB] at h; subst h
              simp only [ExportSig.toIRTy, List.foldr_cons]
              rw [irTyToDataTy_toIR hA, irTyToExportSig_toIRTy hB]
  | .unit, _, h => by simp [irTyToExportSig, irTyToDataTy] at h; subst h; rfl
  | .bool, _, h => by simp [irTyToExportSig, irTyToDataTy] at h; subst h; rfl
  | .nat, _, h => by simp [irTyToExportSig, irTyToDataTy] at h; subst h; rfl
  | .pair A B, _, h => by
      cases hOut : irTyToDataTy (.pair A B) with
      | none => simp [irTyToExportSig, hOut] at h
      | some dOut =>
          simp [irTyToExportSig, hOut] at h; subst h
          exact irTyToDataTy_toIR hOut
  | .sum A B, _, h => by
      cases hOut : irTyToDataTy (.sum A B) with
      | none => simp [irTyToExportSig, hOut] at h
      | some dOut =>
          simp [irTyToExportSig, hOut] at h; subst h
          exact irTyToDataTy_toIR hOut
  | .list A, _, h => by
      cases hOut : irTyToDataTy (.list A) with
      | none => simp [irTyToExportSig, hOut] at h
      | some dOut =>
          simp [irTyToExportSig, hOut] at h; subst h
          exact irTyToDataTy_toIR hOut

/-- Packaged verified extraction output: inferred observable `ExportSig`, decoded
    erasure shape `shape` (computed from the same `extNormTy` + `eraseCoreShape` pass
    used for lowering), and closed `IRExpr`. -/
structure ExtractedProg where
  sig : ExportSig
  shape : EShape
  ir : IRExpr [] sig.toIRTy
  deriving DecidableEq, Repr

/-- True iff the decoded entry erasure shape carries caller-supplied erased proof
    obligations (guaranteed meaningful by `extractToIRWith_noPreconds_sound`). -/
def ExtractedProg.hasErasedInputPreconds (p : ExtractedProg) : Bool :=
  p.shape.hasErasedInput

private theorem lvl_lmap_of_inScope0 (f : Nat → Lvl) :
    ∀ {l : Lvl}, l.inScope 0 = true → l.lmap f = l
  | .zero, _ => rfl
  | .succ l, h => congrArg Lvl.succ (lvl_lmap_of_inScope0 f h)
  | .lmax _ _, h => by
      simp only [Lvl.inScope, Bool.and_eq_true] at h
      simp only [Lvl.lmap, lvl_lmap_of_inScope0 f h.1, lvl_lmap_of_inScope0 f h.2]
  | .lvar _, h => by simp [Lvl.inScope] at h

private theorem list_lmap_of_all_inScope0 (f : Nat → Lvl) :
    ∀ {ls : List Lvl}, ls.all (Lvl.inScope 0) = true → ls.map (Lvl.lmap f) = ls
  | [], _ => rfl
  | _ :: _, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.map_cons, lvl_lmap_of_inScope0 f h.1, list_lmap_of_all_inScope0 f h.2]

mutual
  private theorem ty_lmap_of_lvlScoped0 (f : Nat → Lvl) {d n : Nat} :
      ∀ {A : Ty d n}, A.lvlScoped 0 = true → A.lmap f = A
    | .empty, _ | .unit, _ | .bool, _ | .nat, _ | .s1, _ => rfl
    | .u _, h => congrArg Ty.u (lvl_lmap_of_inScope0 f h)
    | .sum _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1, ty_lmap_of_lvlScoped0 f h.2]
    | .pi _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1, ty_lmap_of_lvlScoped0 f h.2]
    | .sigma _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1, ty_lmap_of_lvlScoped0 f h.2]
    | .pathP _ _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .el _, h => congrArg Ty.el (tm_lmap_of_lvlScoped0 f h)
    | .glue _ _ _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, ty_lmap_of_lvlScoped0 f h.2]
    | .list _, h => congrArg Ty.list (ty_lmap_of_lvlScoped0 f h)
    | .susp _, h => congrArg Ty.susp (ty_lmap_of_lvlScoped0 f h)
    | .trunc _, h => congrArg Ty.trunc (ty_lmap_of_lvlScoped0 f h)

  private theorem tm_lmap_of_lvlScoped0 (f : Nat → Lvl) {d n : Nat} :
      ∀ {t : Tm d n}, t.lvlScoped 0 = true → t.lmap f = t
    | .var _, _ | .tt, _ | .true, _ | .false, _ | .zero, _ | .abort, _
    | .nil, _ | .base, _ | .loop _, _ | .north, _ | .south, _ => rfl
    | .const _ _, h => by simp only [Tm.lmap, list_lmap_of_all_inScope0 f h]
    | .emptyRec _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .boolRec _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .succ _, h => congrArg Tm.succ (tm_lmap_of_lvlScoped0 f h)
    | .natRec _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .inl _, h => congrArg Tm.inl (tm_lmap_of_lvlScoped0 f h)
    | .inr _, h => congrArg Tm.inr (tm_lmap_of_lvlScoped0 f h)
    | .sumRec _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .lam _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .app _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .pair _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .fst _, h => congrArg Tm.fst (tm_lmap_of_lvlScoped0 f h)
    | .snd _, h => congrArg Tm.snd (tm_lmap_of_lvlScoped0 f h)
    | .plam _, h => congrArg Tm.plam (tm_lmap_of_lvlScoped0 f h)
    | .papp _ r, h => congrArg (fun x => Tm.papp x r) (tm_lmap_of_lvlScoped0 f h)
    | .split _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .com _ _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .fhcom _ _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .ann _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, ty_lmap_of_lvlScoped0 f h.2]
    | .cEmpty _, h => congrArg Tm.cEmpty (lvl_lmap_of_inScope0 f h)
    | .cUnit _, h => congrArg Tm.cUnit (lvl_lmap_of_inScope0 f h)
    | .cBool _, h => congrArg Tm.cBool (lvl_lmap_of_inScope0 f h)
    | .cNat _, h => congrArg Tm.cNat (lvl_lmap_of_inScope0 f h)
    | .cU _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, lvl_lmap_of_inScope0 f h.1, lvl_lmap_of_inScope0 f h.2]
    | .cSum _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .cPi _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .cSigma _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .cPathP _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .cGlue _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .lift _, h => congrArg Tm.lift (tm_lmap_of_lvlScoped0 f h)
    | .glueTm _ _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.1.2,
          ty_lmap_of_lvlScoped0 f h.1.1.2, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .unglue _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1.1, ty_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .cons _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .listRec _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .cList _, h => congrArg Tm.cList (tm_lmap_of_lvlScoped0 f h)
    | .s1Rec _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .cS1 _, h => congrArg Tm.cS1 (lvl_lmap_of_inScope0 f h)
    | .merid _ r, h => congrArg (fun x => Tm.merid x r) (tm_lmap_of_lvlScoped0 f h)
    | .suspRec _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.1.2, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .coeSusp _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .cSusp _, h => congrArg Tm.cSusp (tm_lmap_of_lvlScoped0 f h)
    | .inTrunc _, h => congrArg Tm.inTrunc (tm_lmap_of_lvlScoped0 f h)
    | .squash _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .truncRec _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .coeTrunc _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .cTrunc _, h => congrArg Tm.cTrunc (tm_lmap_of_lvlScoped0 f h)
end

/-- Parameterized Stage 1 extractor: checks entry admissibility (`defDecl`, zero reachable
    `axiomDecl` or `opaqueDecl`, monomorphic `levelParams = 0`), normalizes `F3` entry types
    (`El`/static `Glue`), erases `PathP` proofs, verifies observable `ExportSig`, and lowers
    to typed `CoreIR` (with optional `--lift-bool` hoisting when `liftBool = true`). -/
def extractToIRWith (fuel : Nat) (S : Sig) (entry : DeclId) (liftBool : Bool := false) :
    Except ExtractErr ExtractedProg :=
  match S.lookup entry with
  | none => .error (.unknownEntry entry)
  | some ⟨_, .axiomDecl, _⟩ => .error (.dependsOnAxiom [entry] entry)
  | some ⟨_, .opaqueDecl _, _⟩ => .error (.dependsOnOpaque [entry] entry)
  | some ⟨_, .defDecl _, _ + 1⟩ => .error .nonDataExportType
  | some ⟨A, .defDecl body, 0⟩ =>
      match extNormTy fuel S A with
      | none => .error (.fuelExhausted [entry])
      | some A' => do
          let sh ← eraseCoreShape A'
          match sh.toIR with
          | none => .error .erasedExportType
          | some T =>
              match irTyToExportSig T with
              | none => .error .nonDataExportType
              | some es => do
                  let res ← lowerTm liftBool fuel S [entry] .nil body (some A')
                  let ir ← expectIR es.toIRTy res
                  .ok { sig := es, shape := sh, ir := ir }

/-- Top-level Stage 1 extractor (strict mode, `liftBool = false`). -/
def extractToIR (fuel : Nat) (S : Sig) (entry : DeclId) : Except ExtractErr ExtractedProg :=
  extractToIRWith fuel S entry false

/-- Shape-indexed proof-erased extraction soundness (parameterized by `liftBool`). -/
private theorem extractToIRWith_sound_sh {S : Sig} (hSig : SigWf S)
    {fuel : Nat} {entry : DeclId} {liftBool : Bool}
    {A : Ty 0 0} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨A, .defDecl body, 0⟩)
    (hExt : extractToIRWith fuel S entry liftBool = .ok prog) :
    ∃ A', extNormTy fuel S A = some A' ∧
      hasEmpty A' = false ∧
      A'.isF2Skeleton = true ∧
      prog.shape = eraseShape A' ∧
      prog.shape.toIR = some prog.sig.toIRTy ∧
      ExtRelSh S A' (.const entry []) prog.shape (some prog.sig.toIRTy) (prog.ir.eval ()) ∧
      ExtRelSh S A (.const entry []) prog.shape (some prog.sig.toIRTy) (prog.ir.eval ()) := by
  unfold extractToIRWith at hExt
  rw [hEntry] at hExt; dsimp only at hExt
  cases hNormA : extNormTy fuel S A with
  | none => rw [hNormA] at hExt; cases hExt
  | some A' =>
      rw [hNormA] at hExt; dsimp only at hExt
      obtain ⟨sh, hSh, h1⟩ := except_ok_bind hExt
      obtain ⟨hShEq, hF2⟩ := eraseCoreShape_ok_eq hSh
      have hNoE := eraseCoreShape_ok_noEmpty hSh
      cases hToIR : sh.toIR with
      | none => rw [hToIR] at h1; cases h1
      | some T =>
          rw [hToIR] at h1; dsimp only at h1
          cases hES : irTyToExportSig T with
          | none => rw [hES] at h1; cases h1
          | some es =>
              rw [hES] at h1
              obtain ⟨res, hLow, h2⟩ := except_ok_bind h1
              obtain ⟨ir, hEx, h3⟩ := except_ok_bind h2
              injection h3 with hp; subst hp
              have hEqIR : T = es.toIRTy := irTyToExportSig_toIRTy hES
              obtain ⟨hScA, hScB, hBodyTy⟩ := sigWf_lookup_def hSig hEntry
              have hAlnil : A.lsubst [] = A := ty_lmap_of_lvlScoped0 _ hScA
              have hBlnil : body.lsubst [] = body := tm_lmap_of_lvlScoped0 _ hScB
              obtain ⟨hAA', _⟩ := (extNormTy_red fuel S hNormA).sound hSig (hBodyTy.tyWf hSig)
              have hBodyTy' : HasType S [] .nil body A' := .conv hBodyTy hAA'
              have hSound := lowerTm_sound hSig liftBool fuel hBodyTy'
                (fun _ h => by cases h; rfl) hLow
              have hRelBody := lowerRes_ir_extRelSh hSound hEx (γ := TSub.id) (ρ := ()) trivial
              rw [hSound.2.2.1 A' rfl hF2, Ty.tsubst_id, Tm.tsubst_id] at hRelBody
              have hcTy : HasType S [] .nil (.const entry []) A := by
                have h0 : HasType S [] .nil (.const entry []) (A.lsubst []).closedShift :=
                  HasType.const (S := S) (d := 0) (n := 0) (Φ := []) .nil hEntry rfl
                rw [hAlnil, ty_closedShift_zero] at h0; exact h0
              have hcTy' : HasType S [] .nil (.const entry []) A' := .conv hcTy hAA'
              have hdelta : TmEq S [] .nil (.const entry []) body A := by
                have h0 : TmEq S [] .nil (.const entry []) (body.lsubst []).closedShift (A.lsubst []).closedShift :=
                  TmEq.const_delta (S := S) (d := 0) (n := 0) (Φ := []) .nil hEntry rfl
                rw [hBlnil, hAlnil, tm_closedShift_zero, ty_closedShift_zero] at h0; exact h0
              have hdelta' : TmEq S [] .nil (.const entry []) body A' := .conv hdelta hAA'
              have hstep : CStep S (.const entry []) body := by
                rw [← hBlnil]; exact .const_def hEntry rfl
              have hRelA' := ExtRelSh.expand hSig hcTy' (.single hstep) hdelta' hRelBody
              have hRelA := ExtRelSh.conv hAA'.sym hRelA'
              rw [← hShEq] at hRelA' hRelA
              rw [hEqIR] at hToIR
              exact ⟨A', rfl, hNoE, hF2, hShEq, hToIR, hRelA', hRelA⟩

/-- **General Proof-Erased Extraction Soundness (`extractToIRWith`, strictly `[propext, Quot.sound]`):**
    Covers direct `DataTy` functions, proof-carrying certified functions, `F3` `Glue`/`ua`
    transports, and opt-in `--lift-bool` universe-path hoisting. -/
theorem extractToIRWith_sound_erased {S : Sig} (hSig : SigWf S)
    {fuel : Nat} {entry : DeclId} {liftBool : Bool}
    {A : Ty 0 0} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨A, .defDecl body, 0⟩)
    (hExt : extractToIRWith fuel S entry liftBool = .ok prog) :
    ExtRel S A (.const entry []) (some prog.sig.toIRTy) (prog.ir.eval ()) := by
  obtain ⟨_, _, _, _, _, _, _, hRel⟩ := extractToIRWith_sound_sh hSig hEntry hExt
  exact ⟨prog.shape, hRel⟩

/-- **General Proof-Erased Extraction Soundness (strictly `[propext, Quot.sound]`):**
    Covers both direct `DataTy` functions and proof-carrying certified functions such as
    `certAdd : Nat → Nat → Σ (s : Nat), PathP ...` (whose erased return type is `Nat`). -/
theorem extractToIR_sound_erased {S : Sig} (hSig : SigWf S) {fuel : Nat} {entry : DeclId}
    {A : Ty 0 0} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨A, .defDecl body, 0⟩)
    (hExt : extractToIR fuel S entry = .ok prog) :
    ExtRel S A (.const entry []) (some prog.sig.toIRTy) (prog.ir.eval ()) :=
  extractToIRWith_sound_erased hSig hEntry hExt

/-- Relating a source term `f` applied to host-represented arguments `xs_src`
    (optionally projecting through outer erased `Sigma` postcondition pairs via `.fst`/`.snd`,
    never supplying any erased proof argument). -/
inductive ApplyNoPrecond : {ins : List DataTy} → Tm 0 0 → SrcArgs ins → Tm 0 0 → Prop where
  | nil (t : Tm 0 0) : ApplyNoPrecond (ins := []) t .nil t
  | app {D : DataTy} {rest : List DataTy} {f a t_out : Tm 0 0} {ts : SrcArgs rest} :
      ApplyNoPrecond (.app f a) ts t_out →
      ApplyNoPrecond (ins := D :: rest) f (.cons a ts) t_out
  | fst {ins : List DataTy} {f t_out : Tm 0 0} {xs : SrcArgs ins} :
      ApplyNoPrecond (.fst f) xs t_out →
      ApplyNoPrecond f xs t_out
  | snd {ins : List DataTy} {f t_out : Tm 0 0} {xs : SrcArgs ins} :
      ApplyNoPrecond (.snd f) xs t_out →
      ApplyNoPrecond f xs t_out

private theorem dataTy_eq_of_noErased {d n : Nat} :
    ∀ (A : Ty d n) (D : DataTy),
      hasEmpty A = false →
      A.isF2Skeleton = true →
      (eraseShape A).hasErased = false →
      (eraseShape A).toIR = some D.toIR →
      A = D.toTy ∧ eraseShape A = D.toEShape
  | .empty, _, hE, _, _, _ => by cases hE
  | .pathP _ _ _, _, _, _, hEr, _ => by cases hEr
  | .u _, _, _, hF2, _, _ => by cases hF2
  | .el _, _, _, hF2, _, _ => by cases hF2
  | .glue _ _ _ _, _, _, hF2, _, _ => by cases hF2
  | .s1, _, _, hF2, _, _ => by cases hF2
  | .susp _, _, _, hF2, _, _ => by cases hF2
  | .trunc _, _, _, hF2, _, _ => by cases hF2
  | .unit, D, _, _, _, hToIR => by
      cases D <;> simp [eraseShape, EShape.toIR, DataTy.toIR] at hToIR
      exact ⟨rfl, rfl⟩
  | .bool, D, _, _, _, hToIR => by
      cases D <;> simp [eraseShape, EShape.toIR, DataTy.toIR] at hToIR
      exact ⟨rfl, rfl⟩
  | .nat, D, _, _, _, hToIR => by
      cases D <;> simp [eraseShape, EShape.toIR, DataTy.toIR] at hToIR
      exact ⟨rfl, rfl⟩
  | .sum A1 A2, D, hE, hF2, hEr, hToIR => by
      simp only [hasEmpty, Bool.or_eq_false_iff] at hE
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hF2
      simp only [eraseShape, EShape.hasErased, Bool.or_eq_false_iff] at hEr
      have hne1 : eraseShape A1 ≠ .erased := fun h => by rw [h] at hEr; cases hEr.1
      have hne2 : eraseShape A2 ≠ .erased := fun h => by rw [h] at hEr; cases hEr.2
      cases h1 : (eraseShape A1).toIR with
      | none => exact False.elim (hne1 ((eraseShape_toIR_none A1).mp h1))
      | some T1 =>
          cases h2 : (eraseShape A2).toIR with
          | none => exact False.elim (hne2 ((eraseShape_toIR_none A2).mp h2))
          | some T2 =>
              simp only [eraseShape, EShape.toIR, h1, h2, Option.getD_some] at hToIR
              cases D with
              | sum D1 D2 =>
                  simp only [DataTy.toIR, Option.some.injEq, IRTy.sum.injEq] at hToIR
                  obtain ⟨hT1, hT2⟩ := hToIR
                  obtain ⟨hA1, hS1⟩ := dataTy_eq_of_noErased A1 D1 hE.1 hF2.1 hEr.1 (hT1 ▸ h1)
                  obtain ⟨hA2, hS2⟩ := dataTy_eq_of_noErased A2 D2 hE.2 hF2.2 hEr.2 (hT2 ▸ h2)
                  exact ⟨by rw [hA1, hA2]; rfl, by simp [eraseShape, DataTy.toEShape, hS1, hS2]⟩
              | unit | bool | nat | pair _ _ | list _ =>
                  simp [DataTy.toIR] at hToIR
  | .list A1, D, hE, hF2, hEr, hToIR => by
      simp only [hasEmpty] at hE
      simp only [Ty.isF2Skeleton] at hF2
      simp only [eraseShape, EShape.hasErased] at hEr
      have hne1 : eraseShape A1 ≠ .erased := fun h => by rw [h] at hEr; cases hEr
      cases h1 : (eraseShape A1).toIR with
      | none => exact False.elim (hne1 ((eraseShape_toIR_none A1).mp h1))
      | some T1 =>
          simp only [eraseShape, EShape.toIR, h1, Option.getD_some] at hToIR
          cases D with
          | list D1 =>
              simp only [DataTy.toIR, Option.some.injEq, IRTy.list.injEq] at hToIR
              obtain ⟨hA1, hS1⟩ := dataTy_eq_of_noErased A1 D1 hE hF2 hEr (hToIR ▸ h1)
              exact ⟨by rw [hA1]; rfl, by simp [eraseShape, DataTy.toEShape, hS1]⟩
          | unit | bool | nat | pair _ _ | sum _ _ =>
              simp [DataTy.toIR] at hToIR
  | .sigma A1 A2, D, hE, hF2, hEr, hToIR => by
      simp only [hasEmpty, Bool.or_eq_false_iff] at hE
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hF2
      by_cases h1e : eraseShape A1 = .erased
      · by_cases h2e : eraseShape A2 = .erased
        · simp [eraseShape, h1e, h2e, EShape.hasErased] at hEr
        · simp [eraseShape, h1e, h2e, EShape.hasErased] at hEr
      · by_cases h2e : eraseShape A2 = .erased
        · simp [eraseShape, h1e, h2e, EShape.hasErased] at hEr
        · have hSh : eraseShape (.sigma A1 A2) = .sigB (eraseShape A1) (eraseShape A2) := by
            simp [eraseShape, h1e, h2e]
          rw [hSh] at hEr hToIR
          simp only [EShape.hasErased, Bool.or_eq_false_iff] at hEr
          cases h1 : (eraseShape A1).toIR with
          | none => exact False.elim (h1e ((eraseShape_toIR_none A1).mp h1))
          | some T1 =>
              cases h2 : (eraseShape A2).toIR with
              | none => exact False.elim (h2e ((eraseShape_toIR_none A2).mp h2))
              | some T2 =>
                  simp only [EShape.toIR, h1, h2] at hToIR
                  cases D with
                  | pair D1 D2 =>
                      simp only [DataTy.toIR, Option.some.injEq, IRTy.pair.injEq] at hToIR
                      obtain ⟨hT1, hT2⟩ := hToIR
                      obtain ⟨hA1, hS1⟩ := dataTy_eq_of_noErased A1 D1 hE.1 hF2.1 hEr.1 (hT1 ▸ h1)
                      obtain ⟨hA2, hS2⟩ := dataTy_eq_of_noErased A2 D2 hE.2 hF2.2 hEr.2 (hT2 ▸ h2)
                      exact ⟨by rw [hA1, hA2]; rfl, by rw [hSh, hS1, hS2]; rfl⟩
                  | unit | bool | nat | sum _ _ | list _ =>
                      simp [DataTy.toIR] at hToIR
  | .pi A1 A2, D, _, _, hEr, hToIR => by
      by_cases h2e : eraseShape A2 = .erased
      · simp [eraseShape, h2e, EShape.hasErased] at hEr
      · by_cases h1e : eraseShape A1 = .erased
        · simp [eraseShape, h1e, h2e, EShape.hasErased] at hEr
        · have hSh : eraseShape (.pi A1 A2) = .piKeep (eraseShape A1) (eraseShape A2) := by
            simp [eraseShape, h1e, h2e]
          rw [hSh] at hToIR
          cases h1 : (eraseShape A1).toIR with
          | none => exact False.elim (h1e ((eraseShape_toIR_none A1).mp h1))
          | some T1 =>
              cases h2 : (eraseShape A2).toIR with
              | none => exact False.elim (h2e ((eraseShape_toIR_none A2).mp h2))
              | some T2 =>
                  simp only [EShape.toIR, h1, h2] at hToIR
                  cases D <;> simp [DataTy.toIR] at hToIR

private theorem extRelSh_peelSig_arr {S : Sig} (hSig : SigWf S) :
    ∀ (sh : EShape) {D : DataTy} {restIR : IRTy} {A : Ty 0 0} {f : Tm 0 0}
      {fv : (IRTy.arr D.toIR restIR).denote}
      {a : Tm 0 0} {x : HostTy D},
      sh = eraseShape A →
      hasEmpty A = false →
      A.isF2Skeleton = true →
      sh.hasErasedInput = false →
      sh.toIR = some (.arr D.toIR restIR) →
      ExtRelSh S A f sh (some (.arr D.toIR restIR)) fv →
      Rep D a x →
      ∃ (f_step : Tm 0 0) (B_next : Ty 0 0),
        (∀ {rest : List DataTy} {ts : SrcArgs rest} {t_out : Tm 0 0},
          ApplyNoPrecond f_step ts t_out → ApplyNoPrecond (ins := D :: rest) f (.cons a ts) t_out) ∧
        hasEmpty B_next = false ∧
        B_next.isF2Skeleton = true ∧
        (eraseShape B_next).hasErasedInput = false ∧
        (eraseShape B_next).toIR = some restIR ∧
        ExtRelSh S B_next f_step (eraseShape B_next) (some restIR) (fv x)
  | .erased, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by cases hToIR
  | .unit, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by cases hToIR
  | .bool, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by cases hToIR
  | .nat, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by cases hToIR
  | .sum _ _, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by cases hToIR
  | .list _, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by cases hToIR
  | .sigB s1 s2, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by
      simp only [EShape.toIR] at hToIR
      cases h1 : s1.toIR <;> cases h2 : s2.toIR <;> simp [h1, h2] at hToIR
  | .piDrop _, _, _, _, _, _, _, _, _, _, _, hNoPre, _, _, _ => by cases hNoPre
  | .sigL s1, D, restIR, A, f, fv, a, x, hSh, hE, hF2, hNoPre, hToIR, hf, hRep => by
      cases A with
      | sigma A1 A2 =>
          simp only [hasEmpty, Bool.or_eq_false_iff] at hE
          simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hF2
          have hSh1 : s1 = eraseShape A1 := by
            dsimp only [eraseShape] at hSh
            by_cases h1 : eraseShape A1 = .erased <;> by_cases h2 : eraseShape A2 = .erased <;>
              simp [h1, h2] at hSh
            exact hSh
          simp only [EShape.hasErasedInput] at hNoPre
          simp only [EShape.toIR] at hToIR
          have hf1 := ExtRelSh.elim_sigL hSig hf
          obtain ⟨f_step, B_next, hApp, hE', hF2', hNP', hIR', hRel'⟩ :=
            extRelSh_peelSig_arr hSig s1 hSh1 hE.1 hF2.1 hNoPre hToIR hf1 hRep
          exact ⟨f_step, B_next, fun h => ApplyNoPrecond.fst (hApp h), hE', hF2', hNP', hIR', hRel'⟩
      | empty | unit | bool | nat | sum _ _ | list _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | s1 | susp _ | trunc _ =>
          simp [eraseShape] at hSh
      | pi A1 A2 =>
          dsimp only [eraseShape] at hSh
          by_cases h2 : eraseShape A2 = .erased <;> by_cases h1 : eraseShape A1 = .erased <;>
            simp [h1, h2] at hSh
  | .sigR s2, D, restIR, A, f, fv, a, x, hSh, hE, hF2, hNoPre, hToIR, hf, hRep => by
      cases A with
      | sigma A1 A2 =>
          simp only [hasEmpty, Bool.or_eq_false_iff] at hE
          simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hF2
          have hSh2 : s2 = eraseShape A2 := by
            dsimp only [eraseShape] at hSh
            by_cases h1 : eraseShape A1 = .erased <;> by_cases h2 : eraseShape A2 = .erased <;>
              simp [h1, h2] at hSh
            exact hSh
          have hSh2' : s2 = eraseShape (A2.tsubst1 (.fst f)) := by
            rw [eraseShape_tsubst1, hSh2]
          have hE2' : hasEmpty (A2.tsubst1 (.fst f)) = false := by
            rw [Ty.tsubst1, hasEmpty_tsubst]; exact hE.2
          have hF2' : (A2.tsubst1 (.fst f)).isF2Skeleton = true := by
            rw [Ty.tsubst1, isF2Skeleton_tsubst]; exact hF2.2
          simp only [EShape.hasErasedInput] at hNoPre
          simp only [EShape.toIR] at hToIR
          have hf2 := ExtRelSh.elim_sigR hSig hf
          obtain ⟨f_step, B_next, hApp, hE'', hF2'', hNP', hIR', hRel'⟩ :=
            extRelSh_peelSig_arr hSig s2 hSh2' hE2' hF2' hNoPre hToIR hf2 hRep
          exact ⟨f_step, B_next, fun h => ApplyNoPrecond.snd (hApp h), hE'', hF2'', hNP', hIR', hRel'⟩
      | empty | unit | bool | nat | sum _ _ | list _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | s1 | susp _ | trunc _ =>
          simp [eraseShape] at hSh
      | pi A1 A2 =>
          dsimp only [eraseShape] at hSh
          by_cases h2 : eraseShape A2 = .erased <;> by_cases h1 : eraseShape A1 = .erased <;>
            simp [h1, h2] at hSh
  | .piKeep s1 s2, D, restIR, A, f, fv, a, x, hSh, hE, hF2, hNoPre, hToIR, hf, hRep => by
      cases A with
      | pi A1 A2 =>
          simp only [hasEmpty, Bool.or_eq_false_iff] at hE
          simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hF2
          have ⟨hSh1, hSh2⟩ : s1 = eraseShape A1 ∧ s2 = eraseShape A2 := by
            dsimp only [eraseShape] at hSh
            by_cases h2 : eraseShape A2 = .erased <;> by_cases h1 : eraseShape A1 = .erased <;>
              simp [h1, h2] at hSh
            exact hSh
          simp only [EShape.hasErasedInput, Bool.or_eq_false_iff] at hNoPre
          cases h1ir : s1.toIR with
          | none => simp [EShape.toIR, h1ir] at hToIR
          | some T1 =>
              cases h2ir : s2.toIR with
              | none => simp [EShape.toIR, h1ir, h2ir] at hToIR
              | some T2 =>
                  simp only [EShape.toIR, h1ir, h2ir, Option.some.injEq, IRTy.arr.injEq] at hToIR
                  obtain ⟨rfl, rfl⟩ := hToIR
                  obtain ⟨hA1, hD1⟩ := dataTy_eq_of_noErased A1 D hE.1 hF2.1
                    (hSh1 ▸ hNoPre.1) (hSh1 ▸ h1ir)
                  have hS1D : s1 = D.toEShape := by rw [hSh1, hD1]
                  subst hA1; subst hS1D
                  have hApp := ExtRelSh.elim_piKeep hSig hf a x hRep.extRelSh
                  have hSh2' : eraseShape (A2.tsubst1 a) = s2 := by
                    rw [eraseShape_tsubst1, ← hSh2]
                  refine ⟨.app f a, A2.tsubst1 a, fun h => ApplyNoPrecond.app h, ?_, ?_, ?_, ?_, ?_⟩
                  · rw [Ty.tsubst1, hasEmpty_tsubst]; exact hE.2
                  · rw [Ty.tsubst1, isF2Skeleton_tsubst]; exact hF2.2
                  · rw [hSh2']; exact hNoPre.2
                  · rw [hSh2']; exact h2ir
                  · rw [hSh2']; exact hApp
      | empty | unit | bool | nat | sum _ _ | list _ | pathP _ _ _ | u _ | el _ | glue _ _ _ _ | s1 | susp _ | trunc _ =>
          simp [eraseShape] at hSh
      | sigma A1 A2 =>
          dsimp only [eraseShape] at hSh
          by_cases h1 : eraseShape A1 = .erased <;> by_cases h2 : eraseShape A2 = .erased <;>
            simp [h1, h2] at hSh

private theorem extRelSh_applyArgs_noPreconds {S : Sig} (hSig : SigWf S) :
    ∀ (ins : List DataTy) (out : DataTy) {A : Ty 0 0} {f : Tm 0 0}
      {fv : (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR).denote}
      (xs_src : SrcArgs ins) (xs_host : HostArgs ins),
      hasEmpty A = false →
      A.isF2Skeleton = true →
      (eraseShape A).hasErasedInput = false →
      (eraseShape A).toIR = some (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR) →
      ExtRelSh S A f (eraseShape A)
        (some (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR)) fv →
      RepArgs xs_src xs_host →
      ∃ (t_res : Tm 0 0) (B_out : Ty 0 0) (sh_out : EShape),
        ApplyNoPrecond f xs_src t_res ∧
        sh_out.hasErasedInput = false ∧
        sh_out.toIR = some out.toIR ∧
        ExtRelSh S B_out t_res sh_out (some out.toIR) (evalArgs ins out fv xs_host)
  | [], _, A, f, _, .nil, (), _, _, hNP, hIR, hf, _ =>
      ⟨f, A, eraseShape A, .nil f, hNP, hIR, hf⟩
  | D :: rest, out, A, f, fv, .cons a ts, (x, xs), hE, hF2, hNP, hIR, hf, ⟨hRep, hRest⟩ => by
      simp only [List.foldr_cons] at hIR hf
      obtain ⟨f_step, B_next, hWrap, hE', hF2', hNP', hIR', hRel'⟩ :=
        extRelSh_peelSig_arr hSig (eraseShape A) rfl hE hF2 hNP hIR hf hRep
      obtain ⟨t_res, B_out, sh_out, hApp, hNPout, hIRout, hRelOut⟩ :=
        extRelSh_applyArgs_noPreconds hSig rest out ts xs hE' hF2' hNP' hIR' hRel' hRest
      exact ⟨t_res, B_out, sh_out, hWrap hApp, hNPout, hIRout, hRelOut⟩

/-- **Verified Meaning of `hasErasedInputPreconds = false` (strictly `[propext, Quot.sound]`):**
    Whenever `extractToIRWith` succeeds with `prog.hasErasedInputPreconds = false`
    (derived from the exact `extNormTy`-decoded `EShape` used for lowering), **every**
    post-compilation runtime host input tuple `xs_host : HostArgs prog.sig.inputs`
    applies directly to `.const entry` via `ApplyNoPrecond` (with zero caller proof
    obligations, regardless of whether the source type was spelled directly or via `El`/codes
    or carries erased `Sigma` postconditions) and matches `CoreIR` via `ExtRelSh`. -/
theorem extractToIRWith_noPreconds_sound {S : Sig} (hSig : SigWf S)
    {fuel : Nat} {entry : DeclId} {liftBool : Bool}
    {A : Ty 0 0} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨A, .defDecl body, 0⟩)
    (hExt : extractToIRWith fuel S entry liftBool = .ok prog)
    (hNoPre : prog.hasErasedInputPreconds = false) :
    ∀ (xs_host : HostArgs prog.sig.inputs) (xs_src : SrcArgs prog.sig.inputs),
      RepArgs xs_src xs_host →
      ∃ (t_res : Tm 0 0) (B_out : Ty 0 0) (sh_out : EShape),
        ApplyNoPrecond (.const entry []) xs_src t_res ∧
        sh_out.hasErasedInput = false ∧
        sh_out.toIR = some prog.sig.output.toIR ∧
        ExtRelSh S B_out t_res sh_out (some prog.sig.output.toIR)
          (evalArgs prog.sig.inputs prog.sig.output (prog.ir.eval ()) xs_host) := by
  obtain ⟨A', _, hNoE, hF2, hShEq, hToIR, hRelA', _⟩ := extractToIRWith_sound_sh hSig hEntry hExt
  unfold ExtractedProg.hasErasedInputPreconds at hNoPre
  rw [hShEq] at hNoPre hToIR hRelA'
  intro xs_host xs_src hRep
  exact extRelSh_applyArgs_noPreconds hSig prog.sig.inputs prog.sig.output xs_src xs_host
    hNoE hF2 hNoPre hToIR hRelA' hRep

private def ExportSig.toEShapeAux (out : DataTy) : List DataTy → EShape
  | [] => out.toEShape
  | D :: rest => .piKeep D.toEShape (ExportSig.toEShapeAux out rest)

private theorem ExportSig.toEShapeAux_ne_erased (out : DataTy) :
    ∀ (ins : List DataTy), ExportSig.toEShapeAux out ins ≠ .erased
  | [] => out.toEShape_ne_erased
  | _ :: _ => fun h => by cases h

private theorem ExportSig.toEShapeAux_toIR (out : DataTy) :
    ∀ (ins : List DataTy),
      (ExportSig.toEShapeAux out ins).toIR =
        some (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR)
  | [] => out.toEShape_toIR
  | D :: rest => by
      simp only [ExportSig.toEShapeAux, EShape.toIR, D.toEShape_toIR, List.foldr_cons]
      rw [ExportSig.toEShapeAux_toIR out rest]

private theorem isF2Skeleton_dataTy {d n : Nat} :
    ∀ (D : DataTy), (D.toTy (d := d) (n := n)).isF2Skeleton = true
  | .unit | .bool | .nat => rfl
  | .pair A B | .sum A B => by
      simp [DataTy.toTy, Ty.isF2Skeleton, isF2Skeleton_dataTy A, isF2Skeleton_dataTy B]
  | .list A => by
      simp [DataTy.toTy, Ty.isF2Skeleton, isF2Skeleton_dataTy A]

private theorem isF2Skeleton_toCoreTyAux (out : DataTy) :
    ∀ (ins : List DataTy) {d n : Nat},
      (ExportSig.toCoreTyAux (d := d) (n := n) out ins).isF2Skeleton = true
  | [], _, _ => isF2Skeleton_dataTy out
  | D :: rest, _, _ => by
      simp [ExportSig.toCoreTyAux, Ty.isF2Skeleton, isF2Skeleton_dataTy D,
        isF2Skeleton_toCoreTyAux out rest]

private theorem eraseShape_toCoreTyAux (out : DataTy) :
    ∀ (ins : List DataTy) {d n : Nat},
      eraseShape (ExportSig.toCoreTyAux (d := d) (n := n) out ins) =
        ExportSig.toEShapeAux out ins
  | [], _, _ => eraseShape_dataTy out
  | D :: rest, d, n => by
      simp [ExportSig.toCoreTyAux, ExportSig.toEShapeAux, eraseShape,
        eraseShape_dataTy D, eraseShape_toCoreTyAux out rest,
        D.toEShape_ne_erased, ExportSig.toEShapeAux_ne_erased out rest]

private theorem eraseTyOpt_toCoreTyAux (out : DataTy) (ins : List DataTy) {d n : Nat} :
    eraseTyOpt (ExportSig.toCoreTyAux (d := d) (n := n) out ins) =
      some (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR) := by
  simp only [eraseTyOpt, eraseShape_toCoreTyAux, ExportSig.toEShapeAux_toIR]

private theorem extRelSh_applyArgs {S : Sig} (hSig : SigWf S) :
    ∀ (ins : List DataTy) (out : DataTy) {f : Tm 0 0}
      {fv : (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR).denote}
      (xs_src : SrcArgs ins) (xs_host : HostArgs ins),
      ExtRelSh S (ExportSig.toCoreTyAux out ins) f (ExportSig.toEShapeAux out ins)
        (some (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR)) fv →
      RepArgs xs_src xs_host →
      ExtRelSh S out.toTy (applyArgs f xs_src) out.toEShape (some out.toIR) (evalArgs ins out fv xs_host)
  | [], _, _, _, .nil, (), hf, _ => hf
  | D :: rest, out, f, fv, .cons t ts, (h, hs), hf, ⟨hRep, hRest⟩ => by
      have hfAll := ExtRelSh.elim_piKeep hSig hf
      have hApp := hfAll t h hRep.extRelSh
      rw [Ty.tsubst1, ExportSig.toCoreTyAux_tsubst] at hApp
      exact extRelSh_applyArgs hSig rest out ts hs hApp hRest

/-- **Parameterized Headline Extraction Correctness (`extractWith_sound`, strictly `[propext, Quot.sound]`):**
    Holds identically for both strict mode (`liftBool = false`) and `--lift-bool` (`liftBool = true`). -/
theorem extractWith_sound {S : Sig} (hSig : SigWf S) {fuel : Nat} {entry : DeclId} {liftBool : Bool}
    {es : ExportSig} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩)
    (hExt : extractToIRWith fuel S entry liftBool = .ok prog) :
    ∃ (hSigEq : prog.sig = es),
      ∀ (xs_host : HostArgs es.inputs) (xs_src : SrcArgs es.inputs),
        RepArgs xs_src xs_host →
        ∃ (v_src : Tm 0 0),
          BigEval S es.output (applyArgs (.const entry []) xs_src) v_src ∧
          TmEq S [] .nil (applyArgs (.const entry []) xs_src) v_src es.output.toTy ∧
          Rep es.output v_src
            (evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host) := by
  have hF2Core : es.toCoreTy.isF2Skeleton = true := isF2Skeleton_toCoreTyAux es.output es.inputs
  have hNormId : extNormTy fuel S es.toCoreTy = some es.toCoreTy := extNormTy_id_of_f2 fuel S hF2Core
  obtain ⟨A', hNormA', _, _, hShEq, _, _, hErased⟩ := extractToIRWith_sound_sh hSig hEntry hExt
  rw [hNormId] at hNormA'; injection hNormA' with hA'eq; subst hA'eq
  have hSigEq : prog.sig = es := by
    unfold extractToIRWith at hExt
    rw [hEntry] at hExt; dsimp only at hExt
    rw [hNormId] at hExt; dsimp only at hExt
    obtain ⟨sh, hSh, h1⟩ := except_ok_bind hExt
    have hShCore : sh = eraseShape es.toCoreTy := (eraseCoreShape_ok_eq hSh).1
    have hCoreEr : sh.toIR = some es.toIRTy := by
      rw [hShCore]; exact eraseTyOpt_toCoreTyAux es.output es.inputs
    rw [hCoreEr] at h1; dsimp only at h1
    cases hES : irTyToExportSig es.toIRTy with
    | none => rw [hES] at h1; cases h1
    | some es' =>
        rw [hES] at h1
        obtain ⟨_, _, h2⟩ := except_ok_bind h1
        obtain ⟨_, _, h3⟩ := except_ok_bind h2
        injection h3 with hp; subst hp
        have hEqIR : es.toIRTy = es'.toIRTy := irTyToExportSig_toIRTy hES
        have hDataInj : ∀ {d1 d2 : DataTy}, d1.toIR = d2.toIR → d1 = d2 := by
          intro d1
          induction d1 with
          | unit => intro d2 h; cases d2 <;> first | rfl | cases h
          | bool => intro d2 h; cases d2 <;> first | rfl | cases h
          | nat => intro d2 h; cases d2 <;> first | rfl | cases h
          | pair a1 b1 iha ihb =>
              intro d2 h; cases d2 <;> first | cases h | (injection h with h1 h2; rw [iha h1, ihb h2])
          | sum a1 b1 iha ihb =>
              intro d2 h; cases d2 <;> first | cases h | (injection h with h1 h2; rw [iha h1, ihb h2])
          | list a1 iha =>
              intro d2 h; cases d2 <;> first | cases h | (injection h with h1; rw [iha h1])
        have hNotArr : ∀ (d : DataTy) (x y : IRTy), d.toIR ≠ .arr x y := by
          intro d; cases d <;> intro x y h <;> cases h
        have hSigInj : ∀ (l1 l2 : List DataTy) (o1 o2 : DataTy),
            l1.foldr (fun D acc => .arr D.toIR acc) o1.toIR =
              l2.foldr (fun D acc => .arr D.toIR acc) o2.toIR →
            l1 = l2 ∧ o1 = o2 := by
          intro l1
          induction l1 with
          | nil =>
              intro l2 o1 o2 h
              cases l2 with
              | nil => exact ⟨rfl, hDataInj h⟩
              | cons d2 r2 => exact False.elim (hNotArr o1 _ _ h)
          | cons d1 r1 ih =>
              intro l2 o1 o2 h
              cases l2 with
              | nil => exact False.elim (hNotArr o2 _ _ h.symm)
              | cons d2 r2 =>
                  simp only [List.foldr_cons] at h
                  injection h with hd hr
                  obtain ⟨hrl, ho⟩ := ih r2 o1 o2 hr
                  exact ⟨by rw [hDataInj hd, hrl], ho⟩
        obtain ⟨hIn, hOut⟩ := hSigInj es.inputs es'.inputs es.output es'.output hEqIR
        cases es; cases es'; simp only at hIn hOut; subst hIn; subst hOut; rfl
  refine ⟨hSigEq, fun xs_host xs_src hRep => ?_⟩
  cases prog with
  | mk psig psh pir =>
      simp only at hSigEq hShEq hErased ⊢
      subst hSigEq
      rw [hShEq, ExportSig.toCoreTy, eraseShape_toCoreTyAux] at hErased
      have hOutRel := extRelSh_applyArgs hSig psig.inputs psig.output xs_src xs_host hErased hRep
      obtain ⟨hBig, hTmEq, hRepOut⟩ := ExtRelSh.toData hSig psig.output hOutRel
      exact ⟨psig.output.reify (evalArgs psig.inputs psig.output (pir.eval ()) xs_host),
        hBig, hTmEq, hRepOut⟩

/-- **Headline Extraction Correctness Theorem (`extract_sound`, strictly `[propext, Quot.sound]`):**
    For any well-formed signature `S` and checked entry declaration `entry` whose type
    matches an observable `ExportSig` (`es.toCoreTy`), whenever `extractToIR fuel S entry = .ok prog`
    with `prog.sig = es`, then for **all** post-compilation host inputs `xs_host : HostArgs es.inputs`
    and canonical source inputs `xs_src` with `RepArgs xs_src xs_host`, there exists a canonical
    source value `v_src` such that:
    1. Strictly `defDecl`-only operational evaluation terminates:
       `BigEval S es.output (applyArgs (.const entry) xs_src) v_src`.
    2. Judgmental equality holds in `Feijoa.Rules`:
       `TmEq S [] .nil (applyArgs (.const entry) xs_src) v_src es.output.toTy`.
    3. Target `CoreIR` evaluation agrees with `v_src` via
       `Rep es.output v_src (evalArgs ... (prog.ir.eval ()) xs_host)`. -/
theorem extract_sound {S : Sig} (hSig : SigWf S) {fuel : Nat} {entry : DeclId}
    {es : ExportSig} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩)
    (hExt : extractToIR fuel S entry = .ok prog) :
    ∃ (hSigEq : prog.sig = es),
      ∀ (xs_host : HostArgs es.inputs) (xs_src : SrcArgs es.inputs),
        RepArgs xs_src xs_host →
        ∃ (v_src : Tm 0 0),
          BigEval S es.output (applyArgs (.const entry []) xs_src) v_src ∧
          TmEq S [] .nil (applyArgs (.const entry []) xs_src) v_src es.output.toTy ∧
          Rep es.output v_src
            (evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host) :=
  extractWith_sound hSig hEntry hExt

end Feijoa.Extract
