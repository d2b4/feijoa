import Feijoa.Frontend.Span
import Feijoa.Frontend.Lexer
import Feijoa.Frontend.LexerSound
import Feijoa.Frontend.AST
import Feijoa.Frontend.Resolve
import Feijoa.Frontend.Surface

/-!
# Front End (`Feijoa.Frontend`)

- `Feijoa.Frontend.Span` — names, spans, structured `FrontErr`
- `Feijoa.Frontend.Lexer` — tokens and character classes shared by the surface lexer and the core
  printer
- `Feijoa.Frontend.LexerSound` — a numeral has the value that its digits have one by one
- `Feijoa.Frontend.AST` — the core language's syntax tree (`CoreModule`, `CoreExpr`)
- `Feijoa.Frontend.Resolve` — scope/name resolver, verified elaborator into the kernel's terms,
  transitive assumption ledger, and `checkCoreModules`, within `[propext, Quot.sound]`
- `Feijoa.Frontend.Surface` — the surface language: lexer, parser, import-graph loader, elaborator,
  validator, and the core printer

The core language has no text format: the elaborator builds `CoreModule`s, and `feijoa check --emit-core`
prints them for a reader, but nothing reads them back.
-/
