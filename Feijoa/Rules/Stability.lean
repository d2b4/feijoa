import Feijoa.Rules.Stability.SigFace
import Feijoa.Rules.Stability.DSubst
import Feijoa.Rules.Stability.TRen
import Feijoa.Rules.Stability.TSubst

/-!
# Structural Stability of `Feijoa.Rules` (`Feijoa.Rules.Stability`)

Re-export barrel for modular stability proofs:
- `Stability.SigFace`: signature weakening (`SigPrefix`), `SigWf.lookup_*`, face cut & weakening.
- `Stability.DSubst`: dimension substitution (`dsubst`, `dshift`, `dsubst1`), including diagonals.
- `Stability.TRen`: term renaming (`tren`, `tshift`).
- `Stability.TSubst`: parallel & single term substitution (`tsubst`, `tsubst1`, `tsubst2`).
-/
