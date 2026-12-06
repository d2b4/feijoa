import Feijoa.Frontend.V2.ElabIR.Types
import Feijoa.Frontend.V2.ElabIR.Ops
import Feijoa.Frontend.V2.ElabIR.Zonk
import Feijoa.Frontend.V2.ElabIR.Emit

/-!
# `V2` Factored Elaboration IR Barrel (`Feijoa.Frontend.V2.ElabIR`)

Thin runtime re-export barrel over `ElabIR.{Types,Ops,Zonk,Emit}`.
Proof-only specifications (`ElabIR.Sound` and `ElabIR.Mono`) live in separate modules imported
by `Feijoa.Frontend.V2` and `Feijoa.Audit` so `Unify`, `Tactic`, `Elab`, `Lower`, `CLI`, and `LSP`
do not compile them on edit-build loops.
-/
