import CountSteps
import Feijoa.Cost.Lists
import Feijoa.Frontend.Surface.Validate.Check

/-!
# How many questions the matcher asks (`Feijoa.Cost.Matcher`)

The matcher asks whether a part of core says a part of the text. At most one way is left at each step
(`Numbered.Ask.way`), so its questions form a tree, and the questions of one step are smaller together than the one
before them (`Numbered.Ask.falls`). So the whole comparison takes at most `(W + 5) * (core * (text + 1))` steps, for
accepted and for refused input, where `W` bounds the steps of finding the way for one question, `core` is the size of
core and `text` the size of the text (`Numbered.Ask.follow_steps_le`, issue #685).
-/

namespace Feijoa.Frontend.Surface.Numbered

count_steps follow

/-- The sum of `f` over a list. -/
def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | q :: qs => f q + total f qs

private theorem all_steps_le {α : Type} {p : α → Bool} {p_steps rank : α → Nat} {C : Nat} :
    ∀ (qs : List α), (∀ q ∈ qs, p_steps q + 2 ≤ C * rank q) →
      List.all.steps qs p p_steps ≤ C * total rank qs + 1
  | [], _ => by unfold_steps; omega
  | q :: qs, h => by
      have h1 := h q (List.mem_cons_self ..)
      have h2 := all_steps_le (p := p) qs fun r hr => h r (List.mem_cons_of_mem _ hr)
      unfold_steps
      simp only [total, Nat.mul_add]
      cases p q <;> dsimp only [cond] <;> omega

/-- Following the ways takes at most `(W + 5) * rank q` steps, if the ranks of the questions after `r` add up to less
    than the rank of `r`. `V` holds of the questions that come up, and finding the way for one takes at most `W` steps. -/
theorem follow_steps_le {α : Type} {way : α → Option (List α)} {way_steps rank : α → Nat} {V : α → Prop} {W : Nat}
    (hV : ∀ q, V q → ∀ qs, way q = some qs → (∀ r ∈ qs, V r) ∧ total rank qs < rank q)
    (hW : ∀ q, V q → way_steps q ≤ W) (hr : ∀ q, 0 < rank q) :
    ∀ (fuel : Nat) (q : α), V q → follow.steps way way_steps fuel q + 2 ≤ (W + 5) * rank q
  | 0, q, _ => by
      have := Nat.mul_le_mul_left (W + 5) (hr q)
      unfold_steps
      omega
  | fuel + 1, q, h => by
      have h1 := hW q h
      have h2 := Nat.mul_le_mul_left (W + 5) (hr q)
      unfold_steps
      cases hq : way q with
      | none => dsimp only; omega
      | some qs =>
          have ⟨h3, h4⟩ := hV q h qs hq
          have h5 : List.all.steps qs (fun r => follow way fuel r) (fun r => follow.steps way way_steps fuel r) ≤
              (W + 5) * total rank qs + 1 := all_steps_le qs fun r hr' =>
            follow_steps_le hV hW hr fuel r (h3 r hr')
          have h6 := Nat.mul_le_mul_left (W + 5) h4
          rw [Nat.mul_succ] at h6
          dsimp only
          omega

private theorem total_rank : ∀ qs : List Ask, total Ask.rank qs = rankSum qs
  | [] => rfl
  | q :: qs => congrArg (q.rank + ·) (total_rank qs)

private theorem core_le : ∀ {qs : List Ask} {q}, q ∈ qs → q.core.size ≤ coreSizes qs
  | _ :: _, _, .head _ => Nat.le_add_right ..
  | _ :: _, _, .tail _ h => Nat.le_trans (core_le h) (Nat.le_add_left ..)

/-- **The matcher compares core with the text in a number of steps that grows with the product of their sizes.** `W`
    bounds the steps of finding the one way for a question that is no larger than `q`. -/
theorem Ask.follow_steps_le (G : Globals) (way_steps : Ask → Nat) (W fuel : Nat) (q : Ask)
    (hW : ∀ r : Ask, r.core.size ≤ q.core.size → r.text ≤ q.text → way_steps r ≤ W) :
    follow.steps (Ask.way G) way_steps fuel q ≤ (W + 5) * (q.core.size * (q.text + 1)) := by
  refine Nat.le_trans (Nat.le_add_right _ 2) (Numbered.follow_steps_le (rank := Ask.rank)
    (V := fun r => r.core.size ≤ q.core.size ∧ r.text ≤ q.text) (fun r hr qs h => ?_)
    (fun r hr => hW r hr.1 hr.2) Ask.rank_pos fuel q ⟨Nat.le_refl _, Nat.le_refl _⟩)
  refine ⟨fun s hs => ?_, total_rank qs ▸ Ask.falls h⟩
  rcases way_less h with ⟨h1, h2⟩ | ⟨u, h1, h2, h3⟩
  · exact ⟨Nat.le_trans (core_le hs) (Nat.le_trans (Nat.le_of_lt h1) hr.1), Nat.le_trans (h2 s hs) hr.2⟩
  · subst h1
    cases List.mem_singleton.mp hs
    exact ⟨Nat.le_trans h2 hr.1, Nat.le_trans (Nat.le_of_lt h3) hr.2⟩

end Feijoa.Frontend.Surface.Numbered
