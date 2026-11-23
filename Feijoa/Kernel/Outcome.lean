import Feijoa.Rules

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

end Feijoa.Kernel
