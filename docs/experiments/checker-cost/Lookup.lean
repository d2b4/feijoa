import CountSteps
import Chain -- beside this file

/-! What the slowdown of #655 was (#697), and what would have ruled it out. A program looks every term up before it
works on it. The lookup has a linear bound on its steps, and the terms share their parts. -/

namespace Chain

/-- `k` steps that each build one node, with a lookup before each. The lookup reads the whole term, as a hash does. -/
def lookEach : Nat → T → Nat
  | 0, _ => 0
  | k + 1, t => walk t + lookEach k (double t)

/-- A lookup that stops after `n` nodes. It gives the number of nodes that it had left. -/
def look : T → Nat → Nat
  | .leaf, n => n - 1
  | .node l r, n => if n = 0 then 0 else look r (look l (n - 1))
def lookSome (n : Nat) : Nat → T → Nat
  | 0, _ => 0
  | k + 1, t => look t n + lookSome n k (double t)

count_steps lookEach look lookSome

/-- With the whole term read each time, the program is exponential. -/
theorem lookEach_ge (k : Nat) : ∀ t, 2 ^ k * (t.size + 1) ≤ lookEach.steps k t + t.size + k + 1 := by
  induction k with
  | zero => intro t; simp only [Nat.pow_zero]; omega
  | succ k ih =>
      intro t
      have := ih (double t)
      have h : 2 ^ (k + 1) * (t.size + 1) = 2 ^ k * ((double t).size + 1) := by
        rw [double, T.size, Nat.pow_succ, Nat.mul_assoc]; congr 1; omega
      rw [h]
      unfold_steps
      rw [walk_steps_eq]
      simp only [double, T.size] at *
      omega

theorem look_le (t : T) : ∀ n, look t n ≤ n := by
  induction t with
  | leaf => intro n; simp only [look]; omega
  | node l r hl hr =>
      intro n; simp only [look]; split
      · omega
      · have := hl (n - 1); have := hr (look l (n - 1)); omega

/-- A lookup that stops has a bound that says nothing about the size of the term. -/
theorem look_steps_le (t : T) : ∀ n, look.steps t n + 2 * look t n ≤ 2 * n + 1 := by
  induction t with
  | leaf => intro n; unfold_steps; simp only [look]; omega
  | node l r hl hr =>
      intro n
      unfold_steps
      simp only [look]
      have := hl (n - 1); have := hr (look l (n - 1)); have := look_le l (n - 1)
      split <;> omega

/-- So the program is linear in the number of its steps. -/
theorem lookSome_le (n k : Nat) : ∀ t, lookSome.steps n k t ≤ k * (2 * n + 3) + 1 := by
  induction k with
  | zero => intro t; unfold_steps; omega
  | succ k ih =>
      intro t
      have := ih (double t); have := look_steps_le t n; have := double_le t
      unfold_steps; rw [Nat.succ_mul]; omega

end Chain
#print axioms Chain.lookEach_ge
#print axioms Chain.lookSome_le
