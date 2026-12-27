import Feijoa.Frontend.Span
import Feijoa.Frontend.Lexer
import Feijoa.Frontend.AST
import Feijoa.Frontend.Resolve
import Feijoa.Frontend.V2

/-!
# Front End (`Feijoa.Frontend`)

- `Feijoa.Frontend.Span` — names, spans, structured `FrontErr`
- `Feijoa.Frontend.Lexer` — tokens and character classes shared by the surface lexer and the core
  printer
- `Feijoa.Frontend.AST` — the core language's syntax tree (`SModule`, `SExpr`)
- `Feijoa.Frontend.Resolve` — scope/name resolver, verified elaborator into the kernel's terms,
  transitive assumption ledger, and `checkSModules`, within `[propext, Quot.sound]`
- `Feijoa.Frontend.V2` — the surface language: lexer, parser, import-graph loader, elaborator,
  validator, and the core printer

The core language has no text format: the elaborator builds `SModule`s, and `feijoa check --emit-core`
prints them for a reader, but nothing reads them back.
-/
