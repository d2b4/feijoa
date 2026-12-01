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
  /-- Two structure parameters or fields, or two section variables, share a name, or a selected
      section variable shares a name with a declaration's own parameter. -/
  | duplicateParam (span : Span) (name : Name)
  /-- A `section` (named or not) that reaches the end of the file without its `end`. -/
  | unclosedSection (span : Span) (name : Option Name)
  /-- `end closed` after `section opened`, or after an unnamed `section` (`opened = none`). -/
  | sectionNameMismatch (span : Span) (opened : Option Name) (closed : Name)
  /-- `import … as alias` where `alias` already names a different module. -/
  | conflictingImportAlias (span : Span) (alias : ModName)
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

/-- Structural `Name` equality check (strictly constructive, monomorphic unboxed loop). -/
def nameEq : Name → Name → Bool
  | [], [] => true
  | c1 :: s1, c2 :: s2 => if c1 = c2 then nameEq s1 s2 else false
  | _, _ => false

/-- Structural `ModName` equality check (strictly constructive, monomorphic unboxed loop). -/
def modNameEq : ModName → ModName → Bool
  | [], [] => true
  | n1 :: m1, n2 :: m2 => if nameEq n1 n2 then modNameEq m1 m2 else false
  | _, _ => false

theorem nameEq_true_iff : ∀ {a b : Name}, nameEq a b = true ↔ a = b
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | c1 :: s1, c2 :: s2 => by
      unfold nameEq
      by_cases hc : c1 = c2
      · subst hc
        simp only [↓reduceIte, List.cons.injEq, true_and]
        exact nameEq_true_iff
      · simp only [hc, ↓reduceIte, Bool.false_eq_true, List.cons.injEq, false_and]

theorem modNameEq_true_iff : ∀ {a b : ModName}, modNameEq a b = true ↔ a = b
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | n1 :: m1, n2 :: m2 => by
      unfold modNameEq
      cases h : nameEq n1 n2 with
      | true =>
          have hn : n1 = n2 := nameEq_true_iff.mp h
          subst hn
          simp only [↓reduceIte, List.cons.injEq, true_and]
          exact modNameEq_true_iff
      | false =>
          have hn : n1 ≠ n2 := fun heq => by
            subst heq
            have ht : nameEq n1 n1 = true := nameEq_true_iff.mpr rfl
            rw [ht] at h; cases h
          simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq, hn, false_and]

end Feijoa.Frontend
