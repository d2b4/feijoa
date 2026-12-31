import Feijoa.Cost.Steps
import Feijoa.Kernel.Eval.Shared.Table

/-!
# How many steps parts of the evaluator take (`Feijoa.Cost.Evaluator`)

The evaluator runs the user's program, so nothing bounds it by the size of its input. These parts of it
do have such a bound (`count_steps`, `tools/CountSteps.lean`):

- `{Ty,Tm}.used_steps_le`: finding the variables that a term reads visits each node once. The evaluator
  does this at most once for each cell and each waiting step;
- `Env.get_steps_le`: looking a variable up walks to its place in the environment;
- `Tree.find_steps_le`, `Tree.insert_steps_le`: the table of definitions is read and written along one
  path from the root.
-/

namespace Feijoa.Syntax

count_steps Tm.used

/-- Finding the variables that a type reads takes at most one step for each node. -/
theorem Ty.used_steps_le {d n : Nat} (A : Ty d n) : ∀ l k : Nat, used.steps l k A ≤ A.size := by
  induction A using Ty.rec (motive_2 := fun {d n} t => ∀ l k : Nat, Tm.used.steps l k t ≤ t.size)
  each_node (intros; unfold_steps; simp only [Ty.size, Tm.size]; use_bounds []; omega)

/-- Finding the variables that a term reads takes at most one step for each node. -/
theorem Tm.used_steps_le {d n : Nat} (l k : Nat) (t : Tm d n) : used.steps l k t ≤ t.size := by
  have h := Ty.used_steps_le (.el t) l k
  revert h; unfold_steps; simp only [Ty.size]; omega

end Feijoa.Syntax

namespace Feijoa.Kernel.Shared

count_steps Env.get Tree.find Tree.insert

theorem Env.get_steps_le {d n k : Nat} (ρ : Env d n k) :
    ∀ (x : Nat) (h : x < k), get.steps ρ x h ≤ x + 1 := by
  induction ρ with
  | nil => intro x h; omega
  | cons _ _ _ => intro x h; cases x <;> (unfold_steps; use_bounds []; omega)

/-- The number of nodes on the longest path from the root. -/
def Tree.height {α : Type} : Tree α → Nat
  | leaf => 0
  | node _ _ l r => max l.height r.height + 1

theorem Tree.find_steps_le {α : Type} (t : Tree α) :
    ∀ key path : Nat, find.steps key path t ≤ t.height + 1 := by
  induction t with
  | leaf => intros; exact Nat.le_refl _
  | node _ _ _ _ _ _ =>
    intros; unfold_steps; simp only [height]; use_bounds []; (repeat' split) <;> omega

theorem Tree.insert_steps_le {α : Type} (key : Nat) (v : α) (t : Tree α) :
    ∀ path : Nat, insert.steps key v path t ≤ t.height + 1 := by
  induction t with
  | leaf => intros; exact Nat.le_refl _
  | node _ _ _ _ _ _ =>
    intros; unfold_steps; simp only [height]; use_bounds []; (repeat' split) <;> omega

end Feijoa.Kernel.Shared
