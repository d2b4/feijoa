import Feijoa.Kernel.Outcome
import Feijoa.Syntax.Tick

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
  /-- An error raised while parsing module `mod`. Both module loaders attach it, after replacing the
      out-of-tokens span `⟨0, 0⟩` with the end of the file (issue #103). -/
  | inModule (mod : ModName) (err : FrontErr)
  deriving DecidableEq, Repr

/-- The position just past the last character of `cs`, counted as the lexers count: a newline
    starts the next line at column 1, any other character advances the column by one. -/
def eofSpan (cs : List Char) : Span :=
  cs.foldl (fun sp c => match c with | '\n' => ⟨sp.line + 1, 1⟩ | _ => ⟨sp.line, sp.col + 1⟩) ⟨1, 1⟩

/-- Replace the span `⟨0, 0⟩`, which the parsers raise when they run out of tokens and which is
    never a real position (positions are 1-based), by `eof` (issue #103). -/
def FrontErr.withEofSpan (eof : Span) : FrontErr → FrontErr
  | .lexFuelExhausted sp => .lexFuelExhausted (fx sp)
  | .unexpectedChar sp c => .unexpectedChar (fx sp) c
  | .unexpectedDash sp => .unexpectedDash (fx sp)
  | .expectedFatArrow sp => .expectedFatArrow (fx sp)
  | .parseFuelExhausted sp => .parseFuelExhausted (fx sp)
  | .unexpectedEof sp => .unexpectedEof (fx sp)
  | .expectedToken sp => .expectedToken (fx sp)
  | .expectedIdent sp => .expectedIdent (fx sp)
  | .expectedNatLit sp => .expectedNatLit (fx sp)
  | .expectedLevel sp => .expectedLevel (fx sp)
  | .trailingTokens sp => .trailingTokens (fx sp)
  | .duplicateDecl sp mod name => .duplicateDecl (fx sp) mod name
  | .duplicateLevelParam sp name => .duplicateLevelParam (fx sp) name
  | .duplicateParam sp name => .duplicateParam (fx sp) name
  | .unclosedSection sp name => .unclosedSection (fx sp) name
  | .sectionNameMismatch sp opened closed => .sectionNameMismatch (fx sp) opened closed
  | .conflictingImportAlias sp alias => .conflictingImportAlias (fx sp) alias
  | .unknownDimVar sp name => .unknownDimVar (fx sp) name
  | .unknownLevelVar sp name => .unknownLevelVar (fx sp) name
  | .unknownName sp name => .unknownName (fx sp) name
  | .unknownQualName sp mod name => .unknownQualName (fx sp) mod name
  | .ambiguousName sp name => .ambiguousName (fx sp) name
  | .expectedType sp => .expectedType (fx sp)
  | .expectedTerm sp => .expectedTerm (fx sp)
  | .kernelError sp mod decl err => .kernelError (fx sp) mod decl err
  | .kernelOutOfFuel sp mod decl stage => .kernelOutOfFuel (fx sp) mod decl stage
  | .inModule mod err => .inModule mod (err.withEofSpan eof)
  | e@(.missingModule _) | e@(.moduleNameMismatch _ _) | e@(.importCycle _) | e@(.loadFuelExhausted _) => e
where
  fx (sp : Span) : Span := if sp.line == 0 then eof else sp

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-- `mapError` changes only the error, so a success passes through unchanged. -/
theorem except_mapError_ok {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => simp [Except.mapError] at h
  | ok b => simp only [Except.mapError, Except.ok.injEq] at h; rw [h]

/-- The single monadic source of `nameEq` (issue #124, ADR-22): one `MonadTick.tick` per list step
    inspected. Specialized at `m := Id` (`nameEq`) to a zero-closure unboxed `UInt32.decEq` loop,
    and run at `m := Cost` (`Feijoa/Cost/Span.lean`) for step bounds. -/
@[specialize] def nameEqM {m : Type → Type} [Monad m] [MonadTick m] : Name → Name → m Bool
  | [], [] => do MonadTick.tick; pure true
  | [], _ :: _ => do MonadTick.tick; pure false
  | _ :: _, [] => do MonadTick.tick; pure false
  | c1 :: s1, c2 :: s2 => do
      MonadTick.tick
      if c1 = c2 then nameEqM s1 s2 else pure false

/-- Structural `Name` equality check (`nameEqM` run in `Id`: strictly constructive, monomorphic unboxed loop). -/
def nameEq (a b : Name) : Bool := Id.run (nameEqM a b)

/-- The single monadic source of `modNameEq` (issue #124, ADR-22): one `MonadTick.tick` per module
    path segment step plus `nameEqM`'s ticks on each compared segment. -/
@[specialize] def modNameEqM {m : Type → Type} [Monad m] [MonadTick m] : ModName → ModName → m Bool
  | [], [] => do MonadTick.tick; pure true
  | [], _ :: _ => do MonadTick.tick; pure false
  | _ :: _, [] => do MonadTick.tick; pure false
  | n1 :: m1, n2 :: m2 => do
      MonadTick.tick
      match ← nameEqM n1 n2 with
      | true => modNameEqM m1 m2
      | false => pure false

/-- Structural `ModName` equality check (`modNameEqM` run in `Id`: strictly constructive, monomorphic unboxed loop). -/
def modNameEq (a b : ModName) : Bool := Id.run (modNameEqM a b)

private theorem nameEq_cons (c1 c2 : Char) (s1 s2 : Name) :
    nameEq (c1 :: s1) (c2 :: s2) = if c1 = c2 then nameEq s1 s2 else false := rfl

private theorem modNameEq_cons (n1 n2 : Name) (m1 m2 : ModName) :
    modNameEq (n1 :: m1) (n2 :: m2) = if nameEq n1 n2 then modNameEq m1 m2 else false := by
  show (match nameEq n1 n2 with | true => modNameEq m1 m2 | false => false) =
    if nameEq n1 n2 then modNameEq m1 m2 else false
  cases nameEq n1 n2 <;> rfl

theorem nameEq_true_iff : ∀ {a b : Name}, nameEq a b = true ↔ a = b
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | c1 :: s1, c2 :: s2 => by
      rw [nameEq_cons]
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
      rw [modNameEq_cons]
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
