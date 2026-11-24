import Feijoa.Frontend.V2.AST
import Feijoa.Frontend.V2.Validate
import Feijoa.Frontend.V2.Lexer
import Feijoa.Frontend.V2.Parser
import Feijoa.Frontend.V2.PrettyV1
import Feijoa.Frontend.V2.Lower

/-!
# `V2` Certifying Ergonomic Front End (`Feijoa.Frontend.V2`)

Barrel re-exporting Feijoa's Phase 5 (`V2`) front-end modules:
- `AST` — factored `V2` surface AST (`V2Leaf`, `V2UnOp`, `V2BinOp`, `V2Expr`, `V2Tactic`)
- `Validate` — verified statement- and `def`-body-skeleton validator (`checkV2ValidatedModules_sound`)
- `Lexer`, `Parser` — total backwards-compatible `V2` lexer/parser and acyclic module loader
- `PrettyV1` — canonical `V1` `.fj` pretty-printer (`--emit-v1`)
- `Lower` — certifying `V2` checking entry point (`checkV2CharModules_sound`)
-/
