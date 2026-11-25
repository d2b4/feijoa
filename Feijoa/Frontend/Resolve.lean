import Feijoa.Frontend.Resolve.Graph
import Feijoa.Frontend.Resolve.Elab
import Feijoa.Frontend.Resolve.Check

/-!
# Front-End Import Graph, Resolution, Elaboration & File-Checking Soundness (`Feijoa.Frontend.Resolve`)

Thin re-export barrel combining:
- `Feijoa.Frontend.Resolve.Graph`: topological import-graph loader (`loadModuleGraph_sound`) and lexical global resolution.
- `Feijoa.Frontend.Resolve.Elab`: declarative `ElabDim`/`ElabCof`/`ElabTy`/`ElabTm`/`ElaboratesDecl` relations and verified elaborator.
- `Feijoa.Frontend.Resolve.Check`: transitive assumption ledger, `checkSModules`/`checkCharModules`, and verified prefix resumption.
-/
