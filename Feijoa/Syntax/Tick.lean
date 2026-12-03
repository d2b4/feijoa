/-!
# Step counting by a monad (`Feijoa.Syntax.Tick`, issue #124)

A function whose cost is proved is written once, over any monad with a `tick`. Production runs it
in `Id`, where `tick` is `pure ()`, and `@[specialize]` compiles that instance to plain code with no
counter. `Feijoa/Cost/Tick.lean` gives the counting instance, used only by proofs.
-/

namespace Feijoa

/-- A monad that can record one step. -/
class MonadTick (m : Type → Type) where
  tick : m Unit

/-- The production instance: a step costs nothing at run time. -/
instance : MonadTick Id := ⟨pure ()⟩

theorem MonadTick.tick_id : (MonadTick.tick : Id Unit) = pure () := rfl

end Feijoa
