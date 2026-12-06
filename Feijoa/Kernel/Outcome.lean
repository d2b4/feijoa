import Feijoa.Syntax.Term
import Feijoa.Rules.CofDec.Defs

/-!
# Kernel Outcomes and Structured Diagnostics (`Feijoa.Kernel.Outcome`)

Defines `CheckOutcome` separating success (`.ok`), logical/typing rejection
(`.error`), and explicit fuel exhaustion (`.outOfFuel`), using a structured
`KernelError` enum (zero `String` inside the core kernel, keeping all kernel
theorems strictly within `[propext, Quot.sound]` per ADR-05).
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

/-- Kernel stage where a caller-supplied fuel budget was exhausted. -/
inductive FuelStage where
  | whnf
  | conv
  | check
  deriving DecidableEq, Repr

/-- Structured kernel rejection reasons (rendered to human/JSON diagnostics in `Feijoa.CLI`). -/
inductive KernelError where
  | unknownConst (c : DeclId)
  | notPi
  | notSigma
  | notPathP
  | notSum
  | notList
  | notSusp
  | notTrunc
  | notId
  | badIdConstant
  | notQuot
  | notPushout
  | notBool
  | notNat
  | notEmpty
  | cannotInfer
  | typeMismatch
  | termMismatch
  | leftBoundaryMismatch
  | rightBoundaryMismatch
  | notInconsistent
  | coverNotEntailed
  | badOverlap
  | badCap
  | notDiscreteType
  | cofMismatch
  | notUniverse
  | invalidUniverseLevel
  | levelMismatch
  | levelArityMismatch
  | unboundLevelVar
  | notGlue
  | badGlueBoundary
  | glueEquivMismatch
  deriving DecidableEq, Repr

/-- Total outcome of any fuel-bounded kernel operation (ADR-04). -/
inductive CheckOutcome (α : Type) where
  | ok (val : α)
  | error (err : KernelError)
  | outOfFuel (stage : FuelStage)
  deriving DecidableEq, Repr

namespace CheckOutcome

def bind {α β : Type} (o : CheckOutcome α) (f : α → CheckOutcome β) : CheckOutcome β :=
  match o with
  | .ok a => f a
  | .error e => .error e
  | .outOfFuel s => .outOfFuel s

def map {α β : Type} (f : α → β) (o : CheckOutcome α) : CheckOutcome β :=
  match o with
  | .ok a => .ok (f a)
  | .error e => .error e
  | .outOfFuel s => .outOfFuel s

theorem bind_ok {α β : Type} {o : CheckOutcome α} {f : α → CheckOutcome β} {b : β}
    (h : o.bind f = .ok b) : ∃ a, o = .ok a ∧ f a = .ok b := by
  cases o with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => cases h
  | outOfFuel s => cases h

theorem map_ok {α β : Type} {f : α → β} {o : CheckOutcome α} {b : β}
    (h : o.map f = .ok b) : ∃ a, o = .ok a ∧ f a = b := by
  cases o with
  | ok a => cases h; exact ⟨a, rfl, rfl⟩
  | error e => cases h
  | outOfFuel s => cases h

end CheckOutcome

/-- Fuel-refinement preorder on `CheckOutcome`: increasing fuel preserves any
    already-decided `.ok` value or `.error` diagnostic, while `.outOfFuel` may
    refine to any outcome. -/
def OutcomeLe {α : Type} (o₁ o₂ : CheckOutcome α) : Prop :=
  match o₁ with
  | .outOfFuel _ => True
  | .ok a => o₂ = .ok a
  | .error e => o₂ = .error e

namespace OutcomeLe

theorem refl {α : Type} (o : CheckOutcome α) : OutcomeLe o o := by
  cases o <;> simp [OutcomeLe]

theorem outOfFuel {α : Type} (s : FuelStage) (o₂ : CheckOutcome α) :
    OutcomeLe (.outOfFuel s) o₂ := trivial

theorem trans {α : Type} {o₁ o₂ o₃ : CheckOutcome α}
    (h₁ : OutcomeLe o₁ o₂) (h₂ : OutcomeLe o₂ o₃) : OutcomeLe o₁ o₃ := by
  cases o₁ with
  | outOfFuel _ => trivial
  | ok a => simp only [OutcomeLe] at h₁; rw [h₁] at h₂; exact h₂
  | error e => simp only [OutcomeLe] at h₁; rw [h₁] at h₂; exact h₂

theorem ok_eq {α : Type} {o₁ o₂ : CheckOutcome α} {a : α}
    (hle : OutcomeLe o₁ o₂) (h : o₁ = .ok a) : o₂ = .ok a := by
  rw [h] at hle; exact hle

theorem error_eq {α : Type} {o₁ o₂ : CheckOutcome α} {e : KernelError}
    (hle : OutcomeLe o₁ o₂) (h : o₁ = .error e) : o₂ = .error e := by
  rw [h] at hle; exact hle

theorem bind {α β : Type} {o₁ o₂ : CheckOutcome α} {f₁ f₂ : α → CheckOutcome β}
    (ho : OutcomeLe o₁ o₂) (hf : ∀ a, OutcomeLe (f₁ a) (f₂ a)) :
    OutcomeLe (o₁.bind f₁) (o₂.bind f₂) := by
  cases o₁ with
  | outOfFuel _ => trivial
  | ok a =>
      simp only [OutcomeLe] at ho
      rw [ho]
      exact hf a
  | error e =>
      simp only [OutcomeLe] at ho
      rw [ho]
      rfl

theorem map {α β : Type} (f : α → β) {o₁ o₂ : CheckOutcome α}
    (ho : OutcomeLe o₁ o₂) : OutcomeLe (o₁.map f) (o₂.map f) := by
  cases o₁ with
  | outOfFuel _ => trivial
  | ok a => simp only [OutcomeLe] at ho; rw [ho]; rfl
  | error e => simp only [OutcomeLe] at ho; rw [ho]; rfl

theorem ite {α : Type} {p : Prop} [h : Decidable p] {a₁ a₂ b₁ b₂ : CheckOutcome α}
    (ha : OutcomeLe a₁ a₂) (hb : OutcomeLe b₁ b₂) :
    OutcomeLe (if p then a₁ else b₁) (if p then a₂ else b₂) := by
  cases h with
  | isTrue hp => simp only [hp, ite_true]; exact ha
  | isFalse hp => simp only [hp, ite_false]; exact hb

end OutcomeLe

end Feijoa.Kernel
