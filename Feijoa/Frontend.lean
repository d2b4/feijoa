import Feijoa.Frontend.Span
import Feijoa.Frontend.Lexer
import Feijoa.Frontend.AST
import Feijoa.Frontend.Grammar
import Feijoa.Frontend.Parser
import Feijoa.Frontend.Resolve
import Feijoa.Frontend.V2

/-!
# Fragment `F1` Directly Verified `V1` Front End (`Feijoa.Frontend`)

Re-exports the constructive `V1` front-end pipeline:
- `Feijoa.Frontend.Span` — names, spans, structured `FrontErr`
- `Feijoa.Frontend.Lexer` — fuel-bounded `List Char` lexer
- `Feijoa.Frontend.AST` — surface `V1` AST
- `Feijoa.Frontend.Grammar` — independent inductive `V1` grammar
- `Feijoa.Frontend.Parser` — verified total parser (`parseModuleTokens_sound`, `parseChars_sound`)
- `Feijoa.Frontend.Resolve` — acyclic import graph loader, scope/name resolver,
  verified elaborator, transitive assumption ledger, and 6-clause
  `checkCharModules_sound` strictly within `[propext, Quot.sound]`.
-/
