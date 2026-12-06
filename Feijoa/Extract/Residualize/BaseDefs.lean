import Feijoa.Extract.CoreIR.Defs
import Feijoa.Extract.Reduce.Defs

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
  | .empty | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => .erased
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
  | .empty | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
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

theorem eraseShape_eq_erased_of_toIR_none {d n : Nat} {A : Ty d n}
    (h : eraseTyOpt A = none) : eraseShape A = .erased :=
  (eraseShape_toIR_none A).mp h

theorem eraseShape_ne_erased_of_toIR_some {d n : Nat} {A : Ty d n} {T : IRTy}
    (h : eraseTyOpt A = some T) : eraseShape A ≠ .erased := by
  intro heq; have h' := (eraseShape_toIR_none A).mpr heq; rw [eraseTyOpt] at h; rw [h'] at h; cases h

theorem eraseShape_sigma_nn {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)}
    (hA : eraseTyOpt A = none) (hB : eraseTyOpt B = none) :
    eraseShape (.sigma A B) = .erased := by
  simp [eraseShape, eraseShape_eq_erased_of_toIR_none hA, eraseShape_eq_erased_of_toIR_none hB]

theorem eraseShape_sigma_sn {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T1 : IRTy}
    (hA : eraseTyOpt A = some T1) (hB : eraseTyOpt B = none) :
    eraseShape (.sigma A B) = .sigL (eraseShape A) := by
  simp [eraseShape, eraseShape_ne_erased_of_toIR_some hA, eraseShape_eq_erased_of_toIR_none hB]

theorem eraseShape_sigma_ns {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T2 : IRTy}
    (hA : eraseTyOpt A = none) (hB : eraseTyOpt B = some T2) :
    eraseShape (.sigma A B) = .sigR (eraseShape B) := by
  simp [eraseShape, eraseShape_eq_erased_of_toIR_none hA, eraseShape_ne_erased_of_toIR_some hB]

theorem eraseShape_sigma_ss {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T1 T2 : IRTy}
    (hA : eraseTyOpt A = some T1) (hB : eraseTyOpt B = some T2) :
    eraseShape (.sigma A B) = .sigB (eraseShape A) (eraseShape B) := by
  simp [eraseShape, eraseShape_ne_erased_of_toIR_some hA, eraseShape_ne_erased_of_toIR_some hB]

theorem eraseShape_pi_n {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)}
    (hB : eraseTyOpt B = none) :
    eraseShape (.pi A B) = .erased := by
  simp [eraseShape, eraseShape_eq_erased_of_toIR_none hB]

theorem eraseShape_pi_ns {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T2 : IRTy}
    (hA : eraseTyOpt A = none) (hB : eraseTyOpt B = some T2) :
    eraseShape (.pi A B) = .piDrop (eraseShape B) := by
  simp [eraseShape, eraseShape_eq_erased_of_toIR_none hA, eraseShape_ne_erased_of_toIR_some hB]

theorem eraseShape_pi_ss {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T1 T2 : IRTy}
    (hA : eraseTyOpt A = some T1) (hB : eraseTyOpt B = some T2) :
    eraseShape (.pi A B) = .piKeep (eraseShape A) (eraseShape B) := by
  simp [eraseShape, eraseShape_ne_erased_of_toIR_some hA, eraseShape_ne_erased_of_toIR_some hB]

/-- Check whether `Ty.empty` occurs anywhere outside erased `PathP` subterms. -/
def hasEmpty {d n : Nat} : Ty d n → Bool
  | .empty => true
  | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => false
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
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl
  | .sum A B | .pi A B | .sigma A B => by
      simp [Ty.dsubst, Ty.isF2Skeleton, isF2Skeleton_dsubst σ A, isF2Skeleton_dsubst σ B]
  | .list A => by
      simp [Ty.dsubst, Ty.isF2Skeleton, isF2Skeleton_dsubst σ A]

theorem eraseShape_tren {d m n : Nat} (ρ : TRen m n) :
    ∀ (A : Ty d n), eraseShape (A.tren ρ) = eraseShape A
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl
  | .sum A B => by simp [Ty.tren, eraseShape, eraseShape_tren ρ A, eraseShape_tren ρ B]
  | .sigma A B | .pi A B => by
      simp [Ty.tren, eraseShape, eraseShape_tren ρ A, eraseShape_tren (TRen.lift ρ) B]
  | .list A => by
      simp [Ty.tren, eraseShape, eraseShape_tren ρ A]

theorem eraseShape_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (A : Ty d n), eraseShape (A.tsubst γ) = eraseShape A
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl
  | .sum A B => by simp [Ty.tsubst, eraseShape, eraseShape_tsubst γ A, eraseShape_tsubst γ B]
  | .sigma A B | .pi A B => by
      simp [Ty.tsubst, eraseShape, eraseShape_tsubst γ A, eraseShape_tsubst (TSub.lift γ) B]
  | .list A => by
      simp [Ty.tsubst, eraseShape, eraseShape_tsubst γ A]

theorem eraseShape_tshift {d n : Nat} (A : Ty d n) : eraseShape A.tshift = eraseShape A :=
  eraseShape_tren TRen.shift A

theorem eraseTyOpt_tren {d m n : Nat} (ρ : TRen m n) (A : Ty d n) :
    eraseTyOpt (A.tren ρ) = eraseTyOpt A := by
  simp only [eraseTyOpt, eraseShape_tren]

theorem eraseTyOpt_tshift {d n : Nat} (A : Ty d n) : eraseTyOpt A.tshift = eraseTyOpt A :=
  eraseTyOpt_tren TRen.shift A

def DataTy.toEShape : DataTy → EShape
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .sigB A.toEShape B.toEShape
  | .sum A B => .sum A.toEShape B.toEShape
  | .list A => .list A.toEShape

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


end Feijoa.Extract
