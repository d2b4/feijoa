import Feijoa.Kernel.Eval.Base
import Feijoa.Kernel.Eval.LitBase
import Feijoa.Kernel.Eval.LitPrim
import Feijoa.Kernel.Eval.LitArith
import Feijoa.Kernel.Eval.Sound
import Feijoa.Kernel.Eval.Mono
import Feijoa.Kernel.Eval.Lit
import Feijoa.Kernel.Eval.LitWay

/-!
# Fuel-Bounded Weak-Head Reduction & Subject Reduction (`Feijoa.Kernel.Eval`)

Thin re-export barrel combining:
- `Feijoa.Kernel.Eval.Base`: `tyDown0`, `synthNeutralTy`, and `whnfTy`/`whnfTm`.
- `Feijoa.Kernel.Eval.Sound`: mutual subject reduction `whnfTy_sound` and `whnfTm_sound`.
- `Feijoa.Kernel.Eval.Mono`: Layer `L5` fuel monotonicity `whnfTy_mono` and `whnfTm_mono`.
- `Feijoa.Kernel.Eval.Lit`: the literal evaluator `evalNatLit` with `evalNatLit_sound` and `evalNatLit_mono` (`M10.0n`).
- `Feijoa.Kernel.Eval.LitWay`: closed forms give every answer that unrolling gives (`evalNatLit_le`).
-/
