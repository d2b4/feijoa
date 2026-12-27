import Feijoa.Frontend.Resolve.Graph
import Feijoa.Frontend.Resolve.Elab
import Feijoa.Frontend.Resolve.Check

/-!
# Name Resolution, Elaboration & Checking of Core Modules (`Feijoa.Frontend.Resolve`)

Thin re-export barrel combining:
- `Feijoa.Frontend.Resolve.Graph`: global symbol table and lexical global resolution.
- `Feijoa.Frontend.Resolve.Elab`: declarative `ElabDim`/`ElabCof`/`ElabTy`/`ElabTm`/`ElaboratesDecl` relations and verified elaborator.
- `Feijoa.Frontend.Resolve.Check`: transitive assumption ledger, `checkCoreModules`, and verified prefix resumption.
-/
