import Feijoa.Experiments.PresheafModel
import Feijoa.Experiments.BindersScoped
import Feijoa.Experiments.BindersUnscoped
import Feijoa.Experiments.FileCheck
import Feijoa.Experiments.NatExtract
import Feijoa.Experiments.CubicalCof
import Feijoa.Experiments.CubicalNbE
import Feijoa.Experiments.UAExtractCore
import Feijoa.Experiments.UAExtract
import Feijoa.Experiments.V2ElabCore
import Feijoa.Experiments.V2Elab

/-!
# Feijoa Phase 0 Empirical Trials (`FeijoaExperiments`)

This library is intentionally excluded from `defaultTargets` in `lakefile.toml` so
production builds (`lake build`) remain unaffected by architectural prototypes.
Build all Phase 0 trials with `lake build FeijoaExperiments`.
-/
