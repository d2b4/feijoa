import Feijoa.Frontend.Lexer

/-!
# Total `V2` Lexer (`Feijoa.Frontend.V2.Lexer`)

Extends `Feijoa.Frontend.Lexer` with the `12` new `V2` tokens (`let`, `in`, `match`,
`return`, `with`, `end`, `by`, `{`, `}`, `;`, `?`, `<-`) while wrapping every `V1`
token cleanly via `.v1 TokKind`.

Backwards compatibility empirically verified against all 10 `examples/*.fj` files:
- `rec` remains an ordinary identifier (used in `NatAdd`, `NatBase`, `NatPaths`, `BinNat`).
- `Path`, `sym`, `trans`, `cong`, `intro`, `exact`, `refine`, `apply`, `rfl`, `ap`,
  `cases`, `induction`, `rewrite`, `ring` remain ordinary identifiers (parsed contextually).

Total fuel-bounded over `List Char`; strictly within `[propext]`.
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

inductive V2TokKind where
  | v1 (k : TokKind)
  | kwLet | kwIn | kwMatch | kwReturn | kwWith | kwEnd | kwBy
  | kwStructure | kwExtends | kwWhere
  | kwSection | kwUniverse | kwVariable | kwInclude | kwInstance
  | lbrace | rbrace | semicolon | question | lArrow
  deriving DecidableEq, Repr

structure V2Tok where
  kind : V2TokKind
  span : Span
  deriving DecidableEq, Repr

/-- Classify an identifier character list as a `V2` keyword or delegated `V1` token. -/
def v2KeywordOrIdent (cs : Name) : V2TokKind :=
  match cs with
  | ['l', 'e', 't'] => .kwLet
  | ['i', 'n'] => .kwIn
  | ['m', 'a', 't', 'c', 'h'] => .kwMatch
  | ['r', 'e', 't', 'u', 'r', 'n'] => .kwReturn
  | ['w', 'i', 't', 'h'] => .kwWith
  | ['e', 'n', 'd'] => .kwEnd
  | ['b', 'y'] => .kwBy
  | ['s', 't', 'r', 'u', 'c', 't', 'u', 'r', 'e'] => .kwStructure
  | ['e', 'x', 't', 'e', 'n', 'd', 's'] => .kwExtends
  | ['w', 'h', 'e', 'r', 'e'] => .kwWhere
  | ['s', 'e', 'c', 't', 'i', 'o', 'n'] => .kwSection
  | ['u', 'n', 'i', 'v', 'e', 'r', 's', 'e'] => .kwUniverse
  | ['v', 'a', 'r', 'i', 'a', 'b', 'l', 'e'] => .kwVariable
  | ['i', 'n', 'c', 'l', 'u', 'd', 'e'] => .kwInclude
  | ['i', 'n', 's', 't', 'a', 'n', 'c', 'e'] => .kwInstance
  | _ => .v1 (keywordOrIdent cs)

/-- Total fuel-bounded `V2` lexer loop over `List Char`. -/
def lexV2Loop : Nat → Nat → Nat → List Char → List V2Tok → Except FrontErr (List V2Tok)
  | 0, line, col, _ :: _, _ => .error (.lexFuelExhausted ⟨line, col⟩)
  | _, _, _, [], acc => .ok acc.reverse
  | fuel + 1, line, col, c :: cs, acc =>
      match c with
      | '\n' => lexV2Loop fuel (line + 1) 1 cs acc
      | ' ' | '\t' | '\r' => lexV2Loop fuel line (col + 1) cs acc
      | '-' =>
          match cs with
          | '-' :: rest => lexV2Loop fuel line (col + 2) (dropLineComment rest) acc
          | '>' :: rest =>
              lexV2Loop fuel line (col + 2) rest ({ kind := .v1 .arrow, span := ⟨line, col⟩ } :: acc)
          | _ => .error (.unexpectedDash ⟨line, col⟩)
      | '<' =>
          match cs with
          | '-' :: rest =>
              lexV2Loop fuel line (col + 2) rest ({ kind := .lArrow, span := ⟨line, col⟩ } :: acc)
          | _ =>
              lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .lt, span := ⟨line, col⟩ } :: acc)
      | ':' =>
          match cs with
          | '=' :: rest =>
              lexV2Loop fuel line (col + 2) rest ({ kind := .v1 .colonEq, span := ⟨line, col⟩ } :: acc)
          | _ =>
              lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .colon, span := ⟨line, col⟩ } :: acc)
      | '=' =>
          match cs with
          | '>' :: rest =>
              lexV2Loop fuel line (col + 2) rest ({ kind := .v1 .fatArrow, span := ⟨line, col⟩ } :: acc)
          | _ =>
              lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .eqSign, span := ⟨line, col⟩ } :: acc)
      | '\\' =>
          match cs with
          | '/' :: rest =>
              lexV2Loop fuel line (col + 2) rest ({ kind := .v1 .orOp, span := ⟨line, col⟩ } :: acc)
          | _ => .error (.unexpectedChar ⟨line, col⟩ '\\')
      | '/' =>
          match cs with
          | '\\' :: rest =>
              lexV2Loop fuel line (col + 2) rest ({ kind := .v1 .andOp, span := ⟨line, col⟩ } :: acc)
          | _ => .error (.unexpectedChar ⟨line, col⟩ '/')
      | '(' => lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .lparen, span := ⟨line, col⟩ } :: acc)
      | ')' => lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .rparen, span := ⟨line, col⟩ } :: acc)
      | '[' => lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .lbracket, span := ⟨line, col⟩ } :: acc)
      | ']' => lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .rbracket, span := ⟨line, col⟩ } :: acc)
      | '{' => lexV2Loop fuel line (col + 1) cs ({ kind := .lbrace, span := ⟨line, col⟩ } :: acc)
      | '}' => lexV2Loop fuel line (col + 1) cs ({ kind := .rbrace, span := ⟨line, col⟩ } :: acc)
      | ';' => lexV2Loop fuel line (col + 1) cs ({ kind := .semicolon, span := ⟨line, col⟩ } :: acc)
      | '?' => lexV2Loop fuel line (col + 1) cs ({ kind := .question, span := ⟨line, col⟩ } :: acc)
      | '|' => lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .pipe, span := ⟨line, col⟩ } :: acc)
      | '*' => lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .star, span := ⟨line, col⟩ } :: acc)
      | ',' => lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .comma, span := ⟨line, col⟩ } :: acc)
      | '.' =>
          match cs with
          | '{' :: rest =>
              lexV2Loop fuel line (col + 2) rest ({ kind := .v1 .dotLBrace, span := ⟨line, col⟩ } :: acc)
          | _ =>
              lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .dot, span := ⟨line, col⟩ } :: acc)
      | '>' => lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .gt, span := ⟨line, col⟩ } :: acc)
      | '@' => lexV2Loop fuel line (col + 1) cs ({ kind := .v1 .atSign, span := ⟨line, col⟩ } :: acc)
      | _ =>
          match digitVal c with
          | some d =>
              let (n, count, rest) := takeNatChars d 1 cs
              -- A numeral ends at a token boundary (`M10.0n`): `2n` is an error, not `2` then `n`.
              match rest with
              | c' :: _ =>
                  if isIdentCont c' then .error (.unexpectedChar ⟨line, col + count⟩ c')
                  else lexV2Loop fuel line (col + count) rest ({ kind := .v1 (.natLit n), span := ⟨line, col⟩ } :: acc)
              | [] => lexV2Loop fuel line (col + count) rest ({ kind := .v1 (.natLit n), span := ⟨line, col⟩ } :: acc)
          | none =>
              if isIdentStart c then
                let (tail, rest) := takeIdentChars cs
                let tok : V2Tok := { kind := v2KeywordOrIdent (c :: tail), span := ⟨line, col⟩ }
                lexV2Loop fuel line (col + 1 + tail.length) rest (tok :: acc)
              else
                .error (.unexpectedChar ⟨line, col⟩ c)

/-- Total `V2` lexer entry point over a character stream. -/
def lexV2Chars (cs : List Char) : Except FrontErr (List V2Tok) :=
  lexV2Loop (cs.length + 1) 1 1 cs []

end Feijoa.Frontend.V2
