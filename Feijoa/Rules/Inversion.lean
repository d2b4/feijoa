import Feijoa.Rules.Inversion.CtxCong
import Feijoa.Rules.Inversion.KanReduct
import Feijoa.Rules.Inversion.GlueReduct
import Feijoa.Rules.Inversion.HitReduct
import Feijoa.Rules.Inversion.QuotReduct
import Feijoa.Rules.Inversion.PushoutReduct
import Feijoa.Rules.Inversion.Presup

/-!
# Context Conversion, Functionality, Presupposition & Inversion (`Feijoa.Rules.Inversion`)

Re-export barrel for modular inversion and presupposition proofs:
- `Inversion.CtxCong`: `CtxWf` presupposition, `CtxEq`/`ctxConv`, `tsubst_cong`, `dsubst_cong`, `of_unifier`.
- `Inversion.KanReduct`: `comPi`/`comSigma`/`comPathP` reduct typing & `F3` equivalence helpers.
- `Inversion.GlueReduct`: `comGlueReduct` (§2.11) & `comUReduct` (§2.12) typing.
- `Inversion.HitReduct`: inductive & HIT (`S¹`, `Susp`, `Trunc`, `Id`) reduct typing & congruence presupposition helpers.
- `Inversion.QuotReduct`: `F6a` Set Quotient (`Quot A R`) reduct typing & congruence presupposition helpers.
- `Inversion.PushoutReduct`: `F6b` Homotopy Pushout (`Pushout A B C f g`) reduct typing & congruence presupposition helpers.
- `Inversion.Presup`: full presupposition (`SigWf S → ...`), type injectivity & term typing inversion.
-/
