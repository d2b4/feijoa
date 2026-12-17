import Feijoa.Kernel.Eval.Base
import Feijoa.Kernel.Eval.Source
import Feijoa.Kernel.Eval.Run
import Feijoa.Kernel.Eval.Fast
import Feijoa.Kernel.Eval.LitBase
import Feijoa.Kernel.Eval.Sound
import Feijoa.Kernel.Eval.Mono
import Feijoa.Kernel.Eval.Lit

/-!
# Fuel-Bounded Weak-Head Reduction & Subject Reduction (`Feijoa.Kernel.Eval`)

Thin re-export barrel combining:
- `Feijoa.Kernel.Eval.Base`: `tyDown0`, `synthNeutralTy`, and `whnfTy`/`whnfTm`.
- `Feijoa.Kernel.Eval.Source`, `Feijoa.Kernel.Eval.Run`, `Feijoa.Kernel.Eval.Fast`: the counted sources
  `whnfTyM`/`whnfTmM` (issue #327), whose `Id` runs `whnfTyFast`/`whnfTmFast` production calls,
  the proof that those runs equal `whnfTy`/`whnfTm`, and the theorems below restated for them.
- `Feijoa.Kernel.Eval.Sound`: mutual subject reduction `whnfTy_sound` and `whnfTm_sound`.
- `Feijoa.Kernel.Eval.Mono`: Layer `L5` fuel monotonicity `whnfTy_mono` and `whnfTm_mono`.
- `Feijoa.Kernel.Eval.Lit`: the literal evaluator `evalNatLit` with `evalNatLit_sound` and `evalNatLit_mono` (`M10.0n`).
-/
