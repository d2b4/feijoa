import CountSteps

/-! Every function here has a linear bound on its steps, and the program made of them is exponential. A bound on
steps says nothing about how large the result is when it is written out, and the next function pays for that. -/

namespace Chain

inductive T where
  | leaf
  | node (l r : T)

def T.size : T → Nat
  | .leaf => 1
  | .node l r => l.size + r.size + 1

/-- One step: it builds one node, and both sides are the same object in memory. -/
def double (t : T) : T := .node t t

def walk : T → Nat
  | .leaf => 1
  | .node l r => walk l + walk r

/-- `k` passes, and then one that reads the result. -/
def passes : Nat → T → T
  | 0, t => t
  | k + 1, t => passes k (double t)
def program (k : Nat) : Nat := walk (passes k .leaf)

count_steps double walk passes program

theorem double_le (t : T) : double.steps t ≤ 1 := by unfold_steps; omega
theorem walk_le (t : T) : walk.steps t ≤ t.size := by
  induction t <;> unfold_steps <;> simp only [T.size] <;> use_bounds [] <;> omega
theorem passes_le (k : Nat) : ∀ t, passes.steps k t ≤ 2 * k + 1 := by
  induction k with
  | zero => intro t; unfold_steps; omega
  | succ k ih => intro t; unfold_steps; use_bounds [ih, double_le]; omega

theorem walk_steps_eq (t : T) : walk.steps t = t.size := by
  induction t with
  | leaf => rfl
  | node l r hl hr => unfold_steps; simp only [T.size]; omega
theorem size_passes (k : Nat) : ∀ t, (passes k t).size + 1 = 2 ^ k * (t.size + 1) := by
  induction k with
  | zero => intro t; simp [passes]
  | succ k ih => intro t; rw [passes, ih, double, T.size, Nat.pow_succ, Nat.mul_assoc]; congr 1; omega

/-- The whole program is exponential in `k`. -/
theorem program_ge (k : Nat) : 2 ^ k ≤ program.steps k := by
  have h := size_passes k .leaf
  simp only [T.size] at h
  unfold program.steps
  rw [walk_steps_eq]
  omega

end Chain
#print axioms Chain.program_ge
