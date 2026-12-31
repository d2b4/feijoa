import CountSteps

/-! # Counts for functions of Lean's library (`Feijoa.Cost.Lists`) -/

-- Counted here once, because two files that both count one function cannot be imported together.
count_steps List.map List.foldr List.length Option.map Option.isSome Option.isNone Fin.succ

/-- `Option.map` with a function that takes no step of its own, such as a constructor. -/
theorem Option.map_steps_eq {α β : Type} (f : α → β) (x : Option α) :
    Option.map.steps f (fun _ => 0) x = 1 := by
  cases x <;> rfl
