import Feijoa.Syntax.Tick

/-!
# The value of a counted run, for every monad at once (`Feijoa.Syntax.TickValue`, issue #347)

A counted source is written once over any `MonadTick` monad (`Feijoa/Syntax/Tick.lean`).
Production runs it in `Id`; the cost proofs run it in `Feijoa.Cost`. Both need the same fact: the
run returns the value of the plain function. `MonadValue` lets that fact be proved once, about
`MonadValue.value (fM x)`, and read off for each monad:
- in `Id`, `value` is `Id.run`, so the generic theorem is the `_id` theorem;
- in `Cost`, `value` is `Cost.val` (`Feijoa/Cost/TickValue.lean`), so it is the `_val` theorem.

The class asks for `value (pure a) = a` and `value (x >>= f) = value (f (value x))`. A third law,
`value tick = ()`, holds in every monad, since `Unit` has one element (`MonadValue.value_tick`).
-/

namespace Feijoa

/-- A monad whose runs have a value: `pure` returns its argument and `bind` passes the value on. -/
class MonadValue (m : Type → Type) [Monad m] where
  value : {α : Type} → m α → α
  value_pure : ∀ {α : Type} (a : α), value (pure a : m α) = a
  value_bind : ∀ {α β : Type} (x : m α) (f : α → m β), value (x >>= f) = value (f (value x))

attribute [simp] MonadValue.value_pure MonadValue.value_bind

@[simp] theorem MonadValue.value_tick {m : Type → Type} [Monad m] [MonadTick m] [MonadValue m] :
    MonadValue.value (MonadTick.tick : m Unit) = () := rfl

/-- The production instance: the value of an `Id` run is `Id.run`. -/
instance : MonadValue Id where
  value x := Id.run x
  value_pure _ := rfl
  value_bind _ _ := rfl

theorem MonadValue.value_id {α : Type} (x : Id α) : MonadValue.value x = Id.run x := rfl

end Feijoa
