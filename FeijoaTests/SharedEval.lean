import Feijoa.Kernel.Eval.Shared.Eval

/-! # The evaluator that computes each argument once (ADR-36)

`Kernel.Shared.whnfTm` has proofs that its answers are right. These tests are about its time: the first
three programs take two to the power of 300 steps by substitution. -/

namespace FeijoaTests.SharedEval

open Feijoa.Syntax Feijoa.Kernel

-- The guards below compare the annotations of `unglue` and `glueTm` after evaluation (`GlueCmp`).
attribute [local instance] GlueCmp.evaluated

/-- Exclusive or of a term with itself: it looks at `x` twice. -/
def xorSelf {n : Nat} (x : Tm 0 n) : Tm 0 n :=
  .boolRec .bool x (.boolRec .bool x .false .true) x

/-- `n` nested uses of a function that uses its argument twice. -/
def nested : Nat → Tm 0 0
  | 0 => .true
  | n + 1 => .app (.lam .bool (xorSelf (.var 0))) (nested n)

/-- Both parts of a pair, used in the next step. -/
def pairs : Tm 0 0 :=
  let p : Tm 0 2 := .var 0
  .fst (.natRec (.sigma .bool .bool) (.pair .true .false)
    (.pair (.snd p) (.boolRec .bool (.fst p) (.boolRec .bool (.snd p) .false .true) (.snd p))) (.natLit 300))

-- A recursion that uses its recursive result twice.
#guard Shared.whnfTm 2000 true .nil (d := 0) [] .nil
  (.natRec .bool .true (xorSelf (.var 0)) (.natLit 300)) == .ok .false
#guard Shared.whnfTm 2000 true .nil (d := 0) [] .nil (nested 300) == .ok .false
#guard Shared.whnfTm 2000 true .nil (d := 0) [] .nil pairs == .ok .true
-- 20,000 steps do not fit in the first table of 4,096 cells. In the first program each step
-- waits for the next one, and in the second none does.
#guard Shared.whnfTm 100000 true .nil (d := 0) [] .nil
  (.natRec .nat .zero (.natRec .nat .zero .zero (.var 0)) (.natLit 20000)) == .ok .zero
#guard Shared.whnfTm 100000 true .nil (d := 0) [] .nil
  (.app (.natRec (.pi .bool .bool) (.lam .bool (.var 0))
    (.lam .bool (.app (.var 1) (.boolRec .bool (.var 0) .false .true))) (.natLit 20000)) .true) == .ok .true
-- The fuel bounds the depth.
#guard (Shared.whnfTm 100 true .nil (d := 0) [] .nil (nested 300)) matches .outOfFuel _

end FeijoaTests.SharedEval
