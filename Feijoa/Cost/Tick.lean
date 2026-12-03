import Feijoa.Syntax.Tick

/-!
# The counting instance of `MonadTick` (`Feijoa.Cost.Tick`, issue #124)

`Cost α` is a value and the number of ticks spent computing it. A function written once over any
`MonadTick` monad runs in `Id` in production and in `Cost` in proofs, so a count proved about the
`Cost` run is a count of the source that production runs.

This module belongs to the `FeijoaCost` library, which only `Feijoa/Audit.lean` imports, so it never
reaches `Feijoa` or the `feijoa` binary.
-/

namespace Feijoa

/-- A value and the number of ticks spent computing it. -/
structure Cost (α : Type) where
  val : α
  cost : Nat

/-- Sequencing adds the counts. -/
instance : Monad Cost where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost⟩

/-- A tick counts one step. -/
instance : MonadTick Cost := ⟨⟨(), 1⟩⟩

@[simp] theorem Cost.bind_val {α β : Type} (x : Cost α) (f : α → Cost β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] theorem Cost.bind_cost {α β : Type} (x : Cost α) (f : α → Cost β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] theorem Cost.pure_val {α : Type} (a : α) : (pure a : Cost α).val = a := rfl
@[simp] theorem Cost.pure_cost {α : Type} (a : α) : (pure a : Cost α).cost = 0 := rfl
@[simp] theorem Cost.tick_val : (MonadTick.tick : Cost Unit).val = () := rfl
@[simp] theorem Cost.tick_cost : (MonadTick.tick : Cost Unit).cost = 1 := rfl

end Feijoa
