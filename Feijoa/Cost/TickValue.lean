import Feijoa.Cost.Tick
import Feijoa.Syntax.TickValue

/-!
# The value of a `Cost` run (`Feijoa.Cost.TickValue`, issue #347)

`MonadValue Cost` reads a counted run's value. A theorem proved once about
`MonadValue.value (fM x)` (`Feijoa/Syntax/TickValue.lean`) is, at this instance, the `_val`
theorem `(fM (m := Cost) x).val = f x`.

This module belongs to the `FeijoaCost` library, which only `Feijoa/Audit.lean` imports.
-/

namespace Feijoa

/-- The counting instance: the value of a `Cost` run is its `val`. -/
instance : MonadValue Cost where
  value x := x.val
  value_pure _ := rfl
  value_bind _ _ := rfl

theorem MonadValue.value_cost {α : Type} (x : Cost α) : MonadValue.value x = x.val := rfl

end Feijoa
