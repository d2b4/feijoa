import Feijoa.Frontend.Surface.ElabIR.Types
import Feijoa.Frontend.Surface.ElabIR.Ops
import Feijoa.Frontend.Surface.ElabIR.Zonk
import Feijoa.Frontend.Surface.ElabIR.Emit

/-!
# Surface Factored Elaboration IR Barrel (`Feijoa.Frontend.Surface.ElabIR`)

Thin runtime re-export barrel over `ElabIR.{Types,Ops,Zonk,Emit}`.
Proof-only specifications (`ElabIR.Sound` and `ElabIR.Mono`) live in separate modules imported
by `Feijoa.Frontend.Surface` and `Feijoa.Audit` so `Unify`, `Tactic`, `Elab`, `Lower`, `CLI`, and `LSP`
do not compile them on edit-build loops.
-/
