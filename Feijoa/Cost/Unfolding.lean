import Feijoa.Cost.ETmOps
import Feijoa.Cost.Lists
import Feijoa.Frontend.Surface.Tactic

/-!
# How many steps the search for a definition to unfold and for a universe takes (`Feijoa.Cost.Unfolding`)

`alignHeads` and `betaSpine` are not here: what an unfolded definition substitutes has no bound from the
sizes of the two terms alone.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Frontend

count_steps firstUnfolded

/-- `firstUnfolded` looks at a term at most `n + 1` times, and unfolds at most `n` times. -/
theorem firstUnfolded_steps_le {α β ε : Type} {step : α → Option α} {step_steps : α → Nat}
    {p : α → Except ε (Option β)} {p_steps : α → Nat} {B : Nat} (hs : ∀ t, step_steps t ≤ B) (hp : ∀ t, p_steps t ≤ B) :
    ∀ n t, firstUnfolded.steps step step_steps p p_steps n t ≤ (2 * B + 1) * (n + 1)
  | 0, t => by have := hp t; unfold_steps; omega
  | n + 1, t => by
      have := hp t
      have := hs t
      have ih := firstUnfolded_steps_le (step := step) (p := p) hs hp n
      unfold_steps; rw [Nat.mul_succ (2 * B + 1) (n + 1)]
      split
      · split
        · next t' _ => have := ih t'; omega
        · omega
      · omega

count_steps modNameEq

/-- The number of characters in the name of a module, and one for each part of it. -/
def modNameSize : ModName → Nat
  | [] => 0
  | n :: m => n.length + 2 + modNameSize m

theorem modNameEq_steps_le : ∀ a b : ModName, modNameEq.steps a b ≤ modNameSize b + 1
  | [], [] | [], _ :: _ | _ :: _, [] => by unfold_steps; omega
  | n1 :: a, n2 :: b => by
      have := modNameEq_steps_le a b
      have := nameEq_steps_le n1 n2
      unfold_steps; simp only [modNameSize]; split <;> omega

count_steps declaredAfter

/-- `declaredAfter` goes through the declarations at most once, and compares three names with the two given
    ones for each. -/
theorem declaredAfter_steps_le (g1 g2 : GlobalInfo) : ∀ gs, declaredAfter.steps g1 g2 gs ≤
    (g1.name.length + modNameSize g1.mod + 2 * (g2.name.length + modNameSize g2.mod) + 7) * gs.length + 1
  | [] => by unfold_steps; omega
  | g :: gs => by
      have := declaredAfter_steps_le g1 g2 gs
      have := nameEq_steps_le g.name g1.name
      have := modNameEq_steps_le g.mod g1.mod
      have := nameEq_steps_le g.name g2.name
      have := modNameEq_steps_le g.mod g2.mod
      have := nameEq_steps_le g1.name g2.name
      have := modNameEq_steps_le g1.mod g2.mod
      unfold_steps; rw [List.length_cons, Nat.mul_succ]
      cases nameEq g.name g1.name <;> cases modNameEq g.mod g1.mod <;> cases nameEq g1.name g2.name <;>
        cases nameEq g.name g2.name <;> cases modNameEq g.mod g2.mod <;>
        simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, cond] <;> omega

def ELvl.size : ELvl → Nat
  | .zero | .lparam _ | .lmeta _ => 1
  | .succ l => l.size + 1
  | .lmax a b => a.size + b.size + 1

count_steps ELvl.join ELvl.withoutMeta universesIn

theorem ELvl.join_steps_le (a b : ELvl) : join.steps a b ≤ 1 := by
  unfold_steps; (repeat' split) <;> omega

theorem ELvl.withoutMeta_steps_le (id : Nat) : ∀ l : ELvl, withoutMeta.steps id l ≤ 2 * l.size
  | .zero | .succ _ | .lparam _ | .lmeta _ => by unfold_steps; simp only [size]; (repeat' split) <;> omega
  | .lmax a b => by
      have := withoutMeta_steps_le id a
      have := withoutMeta_steps_le id b
      have := join_steps_le (a.withoutMeta id) (b.withoutMeta id)
      unfold_steps; simp only [size]; omega

theorem universesIn_steps_le (T : ETm) : universesIn.steps T ≤ 3 * T.size := by
  induction T using ETm.rec (motive_2 := fun _ => True)
  case leaf k => cases k <;> (unfold_steps; simp only [ETm.size]; omega)
  case unOp op _ _ => cases op <;> (unfold_steps; simp only [ETm.size]; omega)
  case binOp op a b _ _ =>
    have := ELvl.join_steps_le (universesIn a) (universesIn b)
    cases op <;> (unfold_steps; simp only [ETm.size]; omega)
  case pi _ _ a b _ _ | sigma _ a b _ _ | quot a _ _ b _ _ | glue _ a _ b _ _ _ =>
    have := ELvl.join_steps_le (universesIn a) (universesIn b)
    unfold_steps; simp only [ETm.size]; omega
  case pushout a b c _ _ _ _ _ _ _ =>
    have := ELvl.join_steps_le (universesIn a) (universesIn b)
    have := ELvl.join_steps_le ((universesIn a).join (universesIn b)) (universesIn c)
    unfold_steps; simp only [ETm.size]; omega
  all_goals first
    | trivial
    | unfold_steps; simp only [ETm.size]; omega

end Feijoa.Frontend.Surface
