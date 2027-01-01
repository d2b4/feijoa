import CountSteps
import Feijoa.Kernel.Eval.LitBase

/-!
# How many steps a recursion over numbers takes (`Feijoa.Cost.Literals`)

A bound on the loop that evaluates a recursion into `Nat` step by step (#635), counted as in
`Feijoa.Cost.Steps`.
-/

namespace Feijoa.Kernel

count_steps arithThen arithIter

theorem arithThen_steps_le {o : Option (Nat × Nat)} {k : Nat → Nat → Option (Nat × Nat)}
    {k_steps : Nat → Nat → Nat} {w : Nat} (h : ∀ r b, k_steps r b ≤ w) :
    arithThen.steps o k k_steps ≤ w + 1 := by
  cases o with
  | none => unfold_steps; exact Nat.le_add_left 1 w
  | some p => unfold_steps; exact Nat.succ_le_succ (h p.1 p.2)

/-- `cnt` steps of a recursion that each take at most `w` take at most `(w + 2) * cnt + 1`. -/
theorem arithIter_steps_le {step : Nat → Nat → Nat → Option (Nat × Nat)}
    {step_steps : Nat → Nat → Nat → Nat} {w : Nat} (h : ∀ i r b, step_steps i r b ≤ w) :
    ∀ cnt i r b : Nat, arithIter.steps step step_steps cnt i r b ≤ (w + 2) * cnt + 1 := by
  intro cnt
  induction cnt with
  | zero => intros; unfold_steps; omega
  | succ k ih =>
    intro i r b
    unfold_steps
    have h1 := h i r b
    have h2 := arithThen_steps_le (o := step i r b) (k := fun r b => arithIter step k (i + 1) r b)
      fun r b => ih (i + 1) r b
    have h3 : (w + 2) * (k + 1) = (w + 2) * k + (w + 2) := Nat.mul_succ _ _
    clear ih h
    omega

end Feijoa.Kernel
