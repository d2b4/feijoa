import Feijoa.Cost.ETmSteps

/-!
# How many steps searching in the elaborator's terms takes (`Feijoa.Cost.ETmOps`)

The elaborator counts and replaces variables, looks for metavariables, and puts in dimensions, for every binder and
every solution that it finds. So a second pass over a subterm in one of these functions doubles the work with each
level (#97, #98, #603). `Feijoa.Cost.ETmSteps` has the bounds for shifting and for putting in a term.
-/

namespace Feijoa.Frontend.Surface

/-! ## One pass over the term -/

count_steps ETm.countVar ETm.abstractVar ETm.occursMeta ETm.hasAnyMeta

local macro "node" : tactic => `(tactic|
  (intros; unfold_steps; simp only [ETm.size, ETm.sizeList, Bool.cond_eq_ite]; use_bounds []; (repeat' split) <;> omega))

theorem ETm.countVar_steps_le (t : ETm) : ∀ c, countVar.steps t c + 1 ≤ 3 * t.size := by
  induction t using ETm.rec (motive_2 := fun ts => ∀ c, countVarList.steps ts c ≤ 3 * ETm.sizeList ts + 1)
  all_goals node

theorem ETm.abstractVar_steps_le (t : ETm) : ∀ c i, abstractVar.steps t c i + 1 ≤ 3 * t.size := by
  induction t using ETm.rec (motive_2 := fun ts => ∀ c i, abstractVarList.steps ts c i ≤ 3 * ETm.sizeList ts + 1)
  all_goals node

theorem ETm.occursMeta_steps_le (t : ETm) : ∀ i, occursMeta.steps t i + 1 ≤ 3 * t.size := by
  induction t using ETm.rec (motive_2 := fun ts => ∀ i, occursMetaList.steps ts i ≤ 3 * ETm.sizeList ts + 1)
  all_goals node

theorem ETm.hasAnyMeta_steps_le (t : ETm) : hasAnyMeta.steps t + 1 ≤ 3 * t.size := by
  induction t using ETm.rec (motive_2 := fun _ => True)
  all_goals first | trivial | node

theorem ETm.countVarList_steps_le (c : Nat) : ∀ ts, countVarList.steps ts c ≤ 3 * ETm.sizeList ts + 1
  | [] => by unfold_steps; omega
  | t :: ts => by
      have := t.countVar_steps_le c
      have := countVarList_steps_le c ts
      unfold_steps; simp only [sizeList]; omega

theorem ETm.abstractVarList_steps_le (c i : Nat) : ∀ ts, abstractVarList.steps ts c i ≤ 3 * ETm.sizeList ts + 1
  | [] => by unfold_steps; omega
  | t :: ts => by
      have := t.abstractVar_steps_le c i
      have := abstractVarList_steps_le c i ts
      unfold_steps; simp only [sizeList]; omega

theorem ETm.occursMetaList_steps_le (i : Nat) : ∀ ts, occursMetaList.steps ts i ≤ 3 * ETm.sizeList ts + 1
  | [] => by unfold_steps; omega
  | t :: ts => by
      have := t.occursMeta_steps_le i
      have := occursMetaList_steps_le i ts
      unfold_steps; simp only [sizeList, Bool.cond_eq_ite]; (repeat' split) <;> omega

/-! ## Putting in a dimension -/

count_steps EDim.dsubst1 ECof.dsubst1 ETm.dsubst1

theorem EDim.dsubst1_steps (r : EDim) (c : Nat) (v : EDim) : dsubst1.steps r c v = 1 := by cases r <;> rfl

theorem ECof.dsubst1_steps_le (φ : ECof) : ∀ c r, dsubst1.steps φ c r ≤ 3 * φ.size := by
  induction φ <;> (intros; unfold_steps; simp only [size]; use_bounds [EDim.shift_steps, EDim.dsubst1_steps]; omega)

theorem substAll_steps_le (ds : List EDim) (c : Nat) (r : EDim) :
    List.map.steps (fun d : EDim => d.dsubst1 c r) (fun d => EDim.dsubst1.steps d c r) ds ≤ 2 * ds.length + 1 := by
  have := Cost.map_steps_le (f := fun d : EDim => d.dsubst1 c r) ds fun d _ => Nat.le_of_eq (EDim.dsubst1_steps d c r)
  omega

theorem ETm.dsubst1_steps_le (t : ETm) : ∀ c r, dsubst1.steps t c r + 1 ≤ 6 * t.weight := by
  induction t using ETm.rec (motive_2 := fun ts => ∀ c r, dsubst1List.steps ts c r ≤ 6 * ETm.weightList ts + 1)
  all_goals
    (intros; unfold_steps; simp only [ETm.weight, ETm.weightList]
     use_bounds [EDim.shift_steps, EDim.dsubst1_steps, ECof.dsubst1_steps_le, substAll_steps_le]; omega)

theorem ETm.dsubst1List_steps_le (c : Nat) (r : EDim) : ∀ ts, dsubst1List.steps ts c r ≤ 6 * ETm.weightList ts + 1
  | [] => by unfold_steps; omega
  | t :: ts => by
      have := t.dsubst1_steps_le c r
      have := dsubst1List_steps_le c r ts
      unfold_steps; simp only [weightList]; omega

end Feijoa.Frontend.Surface
