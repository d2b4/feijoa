import Feijoa.Kernel.Outcome

/-!
# Front-End Names, Spans & Structured Errors (`Feijoa.Frontend.Span`)

Core constructive data types shared across `Feijoa.Frontend`:
- `Name := List Char` and `ModName := List Name` (decidable equality strictly
  within `[propext]`, zero UTF-8 `String` `Classical.choice` leakage per ADR-05).
- `Span` (`line`, `col` 1-based source coordinates).
- `FrontErr` (structured front-end errors for lexing, parsing, import loading,
  scope resolution, elaboration, and kernel checking).
- `except_bind_ok` monad inversion helper.

All definitions and proofs stay strictly within `[propext]`.
-/

namespace Feijoa.Frontend

open Feijoa.Kernel

/-- Constructive identifier represented as a character list (avoids Lean 4.36 UTF-8
    `String` `Classical.choice` inside verified front-end theorems). -/
abbrev Name := List Char

/-- Qualified module path, e.g. `Examples.NatAdd` as `[['E',...], ['N',...]]`. -/
abbrev ModName := List Name

/-- 1-based source location. -/
structure Span where
  line : Nat
  col : Nat
  deriving DecidableEq, Repr

/-- Structured front-end error (zero `String` fields inside verified core). -/
inductive FrontErr where
  | lexFuelExhausted (span : Span)
  | unexpectedChar (span : Span) (c : Char)
  | unexpectedDash (span : Span)
  | expectedFatArrow (span : Span)
  | parseFuelExhausted (span : Span)
  | unexpectedEof (span : Span)
  | expectedToken (span : Span)
  | expectedIdent (span : Span)
  | expectedNatLit (span : Span)
  | expectedLevel (span : Span)
  | trailingTokens (span : Span)
  | missingModule (mod : ModName)
  | moduleNameMismatch (expected : ModName) (found : ModName)
  | importCycle (mod : ModName)
  | duplicateDecl (span : Span) (mod : ModName) (name : Name)
  | duplicateLevelParam (span : Span) (name : Name)
  | unknownDimVar (span : Span) (name : Name)
  | unknownLevelVar (span : Span) (name : Name)
  | unknownName (span : Span) (name : Name)
  | unknownQualName (span : Span) (mod : ModName) (name : Name)
  | ambiguousName (span : Span) (name : Name)
  | expectedType (span : Span)
  | expectedTerm (span : Span)
  | kernelError (span : Span) (mod : ModName) (decl : Name) (err : KernelError)
  | kernelOutOfFuel (span : Span) (mod : ModName) (decl : Name) (stage : FuelStage)
  | loadFuelExhausted (mod : ModName)
  deriving DecidableEq, Repr

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-- Structural `Name` equality check (strictly constructive, zero `Classical.choice`). -/
def nameEq (a b : Name) : Bool := decide (a = b)

/-- Structural `ModName` equality check (strictly constructive). -/
def modNameEq (a b : ModName) : Bool := decide (a = b)

theorem nameEq_true_iff {a b : Name} : nameEq a b = true ↔ a = b := by
  simp [nameEq]

theorem modNameEq_true_iff {a b : ModName} : modNameEq a b = true ↔ a = b := by
  simp [modNameEq]

end Feijoa.Frontend
