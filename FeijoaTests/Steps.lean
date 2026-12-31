import Feijoa.Extract.CoreIR.Steps

/-!
# The step counts of small programs, made by hand (ADR-33)

`IRExpr.runSteps_eq` proves that the result beside a count is right. Nothing can prove that the count is the
one that ADR-33 describes, so each kind of expression is counted here by hand. `tests/steps.py` counts whole
programs.
-/

namespace Feijoa.Extract.StepsTests

open Feijoa.Extract

private abbrev v0 {Γ : List IRTy} {A : IRTy} : IRExpr (A :: Γ) A := .var .here
private abbrev v1 {Γ : List IRTy} {A B : IRTy} : IRExpr (B :: A :: Γ) A := .var (.there .here)
private abbrev v2 {Γ : List IRTy} {A B C : IRTy} : IRExpr (C :: B :: A :: Γ) A := .var (.there (.there .here))
private abbrev v3 {Γ : List IRTy} {A B C D : IRTy} : IRExpr (D :: C :: B :: A :: Γ) A :=
  .var (.there (.there (.there .here)))

/-- The steps and the result of a closed program without arguments. -/
private def closed (D : DataTy) (e : IRExpr [] D.toIR) : Nat × HostTy D := e.runSteps ⟨[], D⟩ ()

/-- The same for a program with one number as its argument. The function costs 1 and its call 1. -/
private def onNat (e : IRExpr [] (.arr .nat .nat)) (n : Nat) : Nat × Nat := e.runSteps ⟨[.nat], .nat⟩ (n, ())

/-! Operations: each costs 1, and so does each literal and each use of a variable. -/

-- succ, sub and two literals; then the call of a function, with its argument
#guard closed .nat (.succ (.natOp .sub (.nLit 7) (.nLit 3))) = (4, 5)
#guard onNat (.lam (.succ v0)) 4 = (2 + 2, 5)
-- pair, two literals, fst; a `let` costs 1 and computes its value once
#guard closed .nat (.fst (.pair (.nLit 3) (.bLit true))) = (4, 3)
#guard closed .nat (.letIn (.succ (.nLit 1)) (.natOp .mul v0 v0)) = (1 + 2 + 3, 4)
#guard closed .bool (.snd (.pair .unitLit (.bLit true))) = (4, true)
#guard closed (.list .nat) (.cons (.nLit 1) (.cons (.nLit 2) .nil)) = (5, [1, 2])

/-! Branches: 1 for the choice, and only the branch taken runs. -/

#guard closed .nat (.ite (.bLit false) (.succ (.succ (.nLit 0))) (.nLit 9)) = (3, 9)
#guard [0, 5].map (onNat (.lam (.natCase (.nLit 9) (.succ (.succ v0)) v0))) = [(2 + 3, 9), (2 + 5, 6)]
#guard closed .nat (.sumCase (.succ v0) v0 (.inl (B := .nat) (.nLit 1))) = (1 + 2 + 2, 2)
#guard closed .nat (.sumCase (.succ v0) v0 (.inr (A := .nat) (.nLit 1))) = (1 + 2 + 1, 1)
#guard closed .nat (.listCase (.nLit 7) v1 (.cons (.nLit 4) .nil)) = (1 + 3 + 1, 4)
#guard closed .nat (.listCase (A := .nat) (.nLit 7) v1 .nil) = (1 + 1 + 1, 7)

/-! Loops: 1 for the loop, 1 for each turn, and what the turn runs. -/

-- The loop, its start and its number of turns cost 3. A turn costs 1 and its product 3.
#guard [0, 3].map (onNat (.lam (.natFold (.nLit 5) (.natOp .add v0 v1) v0))) = [(5, 5), (5 + 3 * 4, 8)]
#guard closed .nat (.listFold (.nLit 5) (.natOp .add v0 v2) (.cons (.nLit 10) (.cons (.nLit 20) .nil))) =
  (1 + 1 + 5 + 2 * 4, 35)
-- A loop whose result is a function costs 3 to build here, and its call 2. A turn costs 1, the call that it
-- makes 2, and the argument of that call 3. The base case costs 1.
#guard [0, 3].map (onNat (.lam (.app (.natFoldFun (.lam v0) (.app v1 (.natOp .add v0 v2)) v0) (.nLit 1)))) =
  [(2 + 3 + 2 + 1, 1), (2 + 3 + 2 + 3 * 6 + 1, 4)]
#guard closed .nat (.app (.listFoldFun (.lam v0) (.app v1 (.natOp .add v0 v3))
    (.cons (.nLit 10) (.cons (.nLit 20) .nil))) (.nLit 1)) = (1 + 1 + 5 + 2 + 2 * 6 + 1, 31)

/-! Loops that can stop: the turns after the stop cost nothing, and the base case costs something only if it is
reached. A step that waits for the recursive result costs 1 more, and what its function runs. -/

-- `match k - 3 with | zero => k | succ _ => ih`. From 6 down to 3 there are three turns, k = 5, 4 and 3. A turn
-- costs 1, the branch 1, `k - 3` 3, the result `inl k` 2 and `inr (inl ())` 3.
private def search : IRExpr [] (.arr .nat .nat) :=
  .lam (.natFoldStop (.nLit 8) (.natCase (.inl v0) (.inr (.inl .unitLit)) (.natOp .sub v0 (.nLit 3))) v0)
#guard onNat search 0 = (2 + 2 + 1, 8)
#guard onNat search 6 = (2 + 2 + 2 * (5 + 3) + (5 + 2), 3)

-- Every step waits, with the function `succ`. A turn costs 1 and `inr (inr succ)` 3. On the way up a step costs
-- 1 and its function 2.
private def wait {Γ : List IRTy} : IRExpr Γ (IRTy.step .nat) := .inr (.inr (.lam (.succ v0)))
#guard [0, 3].map (onNat (.lam (.natFoldStop (.nLit 8) wait v0))) = [(2 + 2 + 1, 8), (2 + 2 + 3 * 4 + 1 + 3 * 3, 11)]
#guard closed .nat (.listFoldStop (.nLit 8) wait (.cons (.nLit 0) .nil)) = (1 + 3 + 4 + 1 + 3, 9)

-- The same three turns when only one step may wait. The step k = 2 waits. At k = 1 the room is gone, so 1 and 0
-- run on the way down, and again on the way up, where each also calls its function.
private def waiting : Nat → Counted (FoldStepC Nat) := fun _ => wait.evalSteps (Γ := []) ()
#guard natFoldStopLoopC (fun c => (c + 1, 8)) waiting 3 3 [] 0 = (3 * 4 + 1 + 3 * 3, 11)
#guard natFoldStopLoopC (fun c => (c + 1, 8)) waiting 3 1 [] 0 = (3 * 4 + 1 + 2 * (4 + 2) + 3, 11)

/-! A power costs 1 for each multiplication: one for each binary digit of the exponent, and another for each
digit that is 1. The other operations cost 1 for numbers of any length. -/

#guard [0, 1, 5, 8].map (fun n => closed .nat (.natOp .pow (.nLit 3) (.nLit n))) =
  [(3 + 0, 1), (3 + 2, 3), (3 + 5, 243), (3 + 5, 6561)]
#guard closed .nat (.natOp .div (.nLit (10 ^ 40)) (.nLit (10 ^ 39))) = (3, 10)

end Feijoa.Extract.StepsTests
