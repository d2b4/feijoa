import Feijoa.Kernel.Eval.Base
import Feijoa.Kernel.Eval.LitBase
import Feijoa.Kernel.Eval.LitPrim
import Feijoa.Kernel.Eval.LitArith
import Feijoa.Kernel.Eval.LitNoLoops
import Feijoa.Kernel.Eval.LitUnique
import Feijoa.Kernel.Eval.Sound
import Feijoa.Kernel.Eval.Mono
import Feijoa.Kernel.Eval.Lit
import Feijoa.Kernel.Eval.LitWay
import Feijoa.Kernel.Eval.Shared.EvalSound
import Feijoa.Kernel.Eval.Shared.EvalMono
import Feijoa.Kernel.Eval.Head
import Feijoa.Kernel.Eval.HeadSound
import Feijoa.Kernel.Eval.MoreFuel

/-!
# Fuel-Bounded Weak-Head Reduction & Subject Reduction (`Feijoa.Kernel.Eval`)

Thin re-export barrel combining:
- `Feijoa.Kernel.Eval.Base`: `tyDown0`, `synthNeutralTy`, and `whnfTy`/`whnfTm`.
- `Feijoa.Kernel.Eval.Sound`: mutual subject reduction `whnfTy_sound` and `whnfTm_sound`.
- `Feijoa.Kernel.Eval.Mono`: Layer `L5` fuel monotonicity `whnfTy_mono` and `whnfTm_mono`.
- `Feijoa.Kernel.Eval.Lit`: the literal evaluator `evalNatLit` with `evalNatLit_sound` and `evalNatLit_mono` (`M10.0n`).
- `Feijoa.Kernel.Eval.LitNoLoops`: the closed forms find each number that those of before found (`litCall?_noLoops`).
- `Feijoa.Kernel.Eval.LitUnique`: an arithmetic term has one value (`ArithE.unique`).
- `Feijoa.Kernel.Eval.LitWay`: closed forms give every answer that unrolling and the closed forms of before give
  (`evalNatLit_le`).
- `Feijoa.Kernel.Eval.Shared.Eval`: a second `whnfTy`/`whnfTm`, which computes each argument once (ADR-36).
- `Feijoa.Kernel.Eval.Shared.EvalSound`: it gives the answers of the first one.
- `Feijoa.Kernel.Eval.Shared.EvalMono`: more fuel changes none of its outcomes.
- `Feijoa.Kernel.Eval.Head`: `headTy`/`headTm`, which the rest of the kernel and the extractor call. They run
  the second evaluator, or the first one by `GlueCmp.head`.
- `Feijoa.Kernel.Eval.HeadSound`: soundness and monotonicity of `headTy` and `headTm`.
- `Feijoa.Kernel.Eval.MoreFuel`: runs with more fuel or the other evaluator, for `Conv/Mono.lean` and
  `Complete.lean`.
-/
