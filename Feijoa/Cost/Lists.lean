import CountSteps

/-!
# How many steps the operations on lists take (`Feijoa.Cost.Lists`)

Bounds for the functions of Lean's library that ours call, for the counts that `count_steps` writes. A bound on
the steps of the function that is passed is a hypothesis.
-/

namespace Feijoa.Cost

-- Counted here once, because two files that both count one function cannot be imported together.
count_steps List.map List.foldr List.any List.all List.find? List.length List.append List.get?Internal
count_steps Option.map Option.isSome Option.isNone Fin.succ

/-- `Option.map` with a function that takes no step of its own, such as a constructor. -/
theorem _root_.Option.map_steps_eq {α β : Type} (f : α → β) (x : Option α) :
    Option.map.steps f (fun _ => 0) x = 1 := by
  cases x <;> rfl

variable {α : Type _} {β : Type _}

theorem map_steps_le {f : α → β} {f_steps : α → Nat} {B : Nat} :
    ∀ (l : List α), (∀ a ∈ l, f_steps a ≤ B) → List.map.steps f f_steps l ≤ l.length * (B + 1) + 1
  | [], _ => by unfold_steps; omega
  | a :: l, h => by
      have h1 := h a (List.mem_cons_self ..)
      have h2 := map_steps_le (f := f) l fun a h' => h a (List.mem_cons_of_mem _ h')
      unfold_steps; rw [List.length_cons, Nat.succ_mul]; omega

theorem any_steps_le {p : α → Bool} {p_steps : α → Nat} {B : Nat} :
    ∀ (l : List α), (∀ a ∈ l, p_steps a ≤ B) → List.any.steps l p p_steps ≤ l.length * (B + 1) + 1
  | [], _ => by unfold_steps; omega
  | a :: l, h => by
      have h1 := h a (List.mem_cons_self ..)
      have h2 := any_steps_le (p := p) l fun a h' => h a (List.mem_cons_of_mem _ h')
      unfold_steps; rw [List.length_cons, Nat.succ_mul]; cases p a <;> dsimp only [cond] <;> omega

theorem all_steps_le {p : α → Bool} {p_steps : α → Nat} {B : Nat} :
    ∀ (l : List α), (∀ a ∈ l, p_steps a ≤ B) → List.all.steps l p p_steps ≤ l.length * (B + 1) + 1
  | [], _ => by unfold_steps; omega
  | a :: l, h => by
      have h1 := h a (List.mem_cons_self ..)
      have h2 := all_steps_le (p := p) l fun a h' => h a (List.mem_cons_of_mem _ h')
      unfold_steps; rw [List.length_cons, Nat.succ_mul]; cases p a <;> dsimp only [cond] <;> omega

theorem find_steps_le {p : α → Bool} {p_steps : α → Nat} {B : Nat} :
    ∀ (l : List α), (∀ a ∈ l, p_steps a ≤ B) → List.find?.steps p p_steps l ≤ l.length * (B + 1) + 1
  | [], _ => by unfold_steps; omega
  | a :: l, h => by
      have h1 := h a (List.mem_cons_self ..)
      have h2 := find_steps_le (p := p) l fun a h' => h a (List.mem_cons_of_mem _ h')
      unfold_steps; rw [List.length_cons, Nat.succ_mul]; cases p a <;> dsimp only [cond] <;> omega

theorem append_steps (l l' : List α) : List.append.steps l l' = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => unfold_steps; rw [List.length_cons]; omega

theorem get_steps_le : ∀ (l : List α) (i : Nat), List.get?Internal.steps l i ≤ l.length + 1
  | [], _ | _ :: _, 0 => by unfold_steps; omega
  | _ :: l, i + 1 => by have := get_steps_le l i; unfold_steps; rw [List.length_cons]; omega

end Feijoa.Cost
