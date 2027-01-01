import Feijoa.Cost.Steps
import Feijoa.Kernel.Eval.Base
import Feijoa.Kernel.Eval.Shared.Table

/-!
# How many steps parts of the evaluator take (`Feijoa.Cost.Evaluator`)

The evaluator runs the user's program, so nothing bounds it by the size of its input. These parts of it
do have such a bound (`count_steps`, `tools/CountSteps.lean`):

- `{Ty,Tm}.used_steps_le`: finding the variables that a term reads visits each node once. The evaluator
  does this at most once for each cell and each waiting step;
- `Env.get_steps_le`: looking a variable up walks to its place in the environment;
- `Tree.find_steps_le`, `Tree.insert_steps_le`: the table of definitions is read and written along one
  path from the root;
- `cofCases_steps_le`: bringing the disjunctions of a face to the front takes at most the square of its size.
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

namespace Feijoa.Kernel

open Feijoa.Syntax

count_steps mapCases cofCases

/-- The number of disjuncts at the top of a face. -/
def disjuncts {d : Nat} : Cof d → Nat
  | .cor φ1 φ2 => disjuncts φ1 + disjuncts φ2
  | _ => 1

/-- Going through the disjuncts of `φ` takes less than two steps for each. -/
theorem mapCases_steps_le {d k : Nat} {f : Cof d → Cof k} :
    ∀ φ : Cof d, mapCases.steps f (fun _ => 0) φ + 1 ≤ 2 * disjuncts φ
  | .cor φ1 φ2 => by
      have h1 := mapCases_steps_le (f := f) φ1
      have h2 := mapCases_steps_le (f := f) φ2
      unfold_steps; simp only [disjuncts]; omega
  | .ceq _ _ | .cand _ _ | .call _ => by unfold_steps; simp only [disjuncts]; omega

theorem disjuncts_mapCases_call {d : Nat} (φ : Cof (d + 1)) : disjuncts (mapCases .call φ) = disjuncts φ := by
  match φ with
  | .cor φ1 φ2 => simp only [mapCases, disjuncts, disjuncts_mapCases_call φ1, disjuncts_mapCases_call φ2]
  | .ceq _ _ | .cand _ _ | .call _ => rfl

theorem disjuncts_cofCases {d : Nat} : ∀ φ : Cof d, disjuncts (cofCases φ) ≤ φ.size
  | .cor φ1 φ2 => by
      have h1 := disjuncts_cofCases φ1
      have h2 := disjuncts_cofCases φ2
      simp only [cofCases, disjuncts, Cof.size]; omega
  | .call φ => by
      have h := disjuncts_cofCases φ
      simp only [cofCases, disjuncts_mapCases_call, Cof.size]; omega
  | .ceq _ _ | .cand _ _ => by simp only [cofCases, disjuncts, Cof.size]; omega

/-- Bringing the disjunctions of `φ` to the front takes at most the square of its size. -/
theorem cofCases_steps_le {d : Nat} : ∀ φ : Cof d, cofCases.steps φ ≤ φ.size * φ.size
  | .cor φ1 φ2 => by
      have h1 := cofCases_steps_le φ1
      have h2 := cofCases_steps_le φ2
      unfold_steps; simp only [Cof.size, Nat.add_mul, Nat.mul_add]; omega
  | .call φ => by
      have h := cofCases_steps_le φ
      have h1 := mapCases_steps_le (f := .call) (cofCases φ)
      have h2 := disjuncts_cofCases φ
      unfold_steps; simp only [Cof.size, Nat.add_mul, Nat.mul_add]; omega
  | .ceq _ _ | .cand _ _ => by unfold_steps; simp only [Cof.size, Nat.add_mul, Nat.mul_add]; omega

end Feijoa.Kernel
