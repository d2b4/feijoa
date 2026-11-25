import Feijoa.Kernel.Conv.Core
import Feijoa.Kernel.Conv.SoundTm
import Feijoa.Kernel.Conv.Sound
import Feijoa.Kernel.Conv.Mono

/-!
# Type-Directed Face-Splitting Conversion Checking & Soundness (`Feijoa.Kernel.Conv`)

Thin re-export barrel combining:
- `Feijoa.Kernel.Conv.Core`: callback-factored step functions, fast head reduction, `convTy`/`convTm`/`convNeut`.
- `Feijoa.Kernel.Conv.SoundTm`: type & canonical/direct term conversion soundness helpers.
- `Feijoa.Kernel.Conv.Sound`: neutral comparison soundness and top-level `convTy_sound`/`convTm_sound`.
- `Feijoa.Kernel.Conv.Mono`: syntactic reflexivity, Swan `Id` constancy lemmas, and Layer `L5` fuel monotonicity.
-/
