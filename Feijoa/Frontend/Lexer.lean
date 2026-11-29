import Feijoa.Frontend.Span

/-!
# Total `V1` Lexer on `List Char` (`Feijoa.Frontend.Lexer`)

Tokenizes `V1` `.fj` source character streams matching `docs/design/language.md`:
- Module & declaration keywords: `module`, `import`, `def`, `opaque`, `theorem`, `axiom`.
- `F1` type & term keywords: `Empty`, `Unit`, `Bool`, `Nat`, `Sum`, `Pi`, `Sigma`, `PathP`,
  `fun`, `fst`, `snd`, `tt`, `true`, `false`, `zero`, `succ`, `inl`, `inr`,
  `boolRec`, `natRec`, `sumRec`, `emptyRec`.
- Dimension literals `0`, `1`; punctuation `(`, `)`, `:`, `:=`, `->`, `=>`, `*`, `,`, `.`, `<`, `>`, `@`.
- `--` line comments and ASCII whitespace (`' '`, `'\t'`, `'\r'`, `'\n'`).
- Preserves exact 1-based `(line, col)` spans on every token.

All definitions and proofs stay strictly within `[propext]`.
-/

namespace Feijoa.Frontend

/-- Token kinds for Fragments `F1`/`F2`/`F3` (`V1` annotated `.fj` grammar). -/
inductive TokKind where
  | kwModule | kwImport | kwDef | kwOpaque | kwTheorem | kwAxiom
  | kwEmpty | kwUnit | kwBool | kwNat | kwSum | kwPi | kwSigma | kwPathP
  | kwFun | kwFst | kwSnd | kwTt | kwTrue | kwFalse | kwZero | kwSucc
  | kwInl | kwInr | kwBoolRec | kwNatRec | kwSumRec | kwEmptyRec
  | kwForall | kwAbort | kwSplit | kwCom | kwFhcom | kwCoe | kwHcom
  | kwU | kwEl | kwLift
  | kwCEmpty | kwCUnit | kwCBool | kwCNat | kwCU
  | kwCSum | kwCPi | kwCSigma | kwCPathP | kwCGlue
  | kwGlue | kwGlueTm | kwUnglue
  | kwList | kwCList | kwNil | kwCons | kwListRec
  | kwS1 | kwCS1 | kwBase | kwLoop | kwS1Rec
  | kwSusp | kwCSusp | kwNorth | kwSouth | kwMerid | kwSuspRec | kwCoeSusp
  | kwTrunc | kwCTrunc | kwInTrunc | kwSquash | kwTruncRec | kwCoeTrunc
  | kwId | kwCId | kwIdIn | kwIdRec | kwCoeId
  | kwQuot | kwCQuot | kwQuotIn | kwQuotEq | kwQuotTrunc | kwQuotRec | kwCoeQuot
  | ident (name : Name)
  | natLit (n : Nat)
  | lparen | rparen | lbracket | rbracket | rbrace | dotLBrace | pipe
  | colon | colonEq | eqSign | arrow | fatArrow | orOp | andOp | star | comma | dot
  | lt | gt | atSign
  deriving DecidableEq, Repr

/-- A token paired with its starting source location. -/
structure Tok where
  kind : TokKind
  span : Span
  deriving DecidableEq, Repr

def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

def isIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_'

/-- Classify an identifier character list as a `V1` keyword or `.ident`. -/
def keywordOrIdent (cs : Name) : TokKind :=
  match cs with
  | ['m', 'o', 'd', 'u', 'l', 'e'] => .kwModule
  | ['i', 'm', 'p', 'o', 'r', 't'] => .kwImport
  | ['d', 'e', 'f'] => .kwDef
  | ['o', 'p', 'a', 'q', 'u', 'e'] => .kwOpaque
  | ['t', 'h', 'e', 'o', 'r', 'e', 'm'] => .kwTheorem
  | ['a', 'x', 'i', 'o', 'm'] => .kwAxiom
  | ['E', 'm', 'p', 't', 'y'] => .kwEmpty
  | ['U', 'n', 'i', 't'] => .kwUnit
  | ['B', 'o', 'o', 'l'] => .kwBool
  | ['N', 'a', 't'] => .kwNat
  | ['S', 'u', 'm'] => .kwSum
  | ['P', 'i'] => .kwPi
  | ['S', 'i', 'g', 'm', 'a'] => .kwSigma
  | ['P', 'a', 't', 'h', 'P'] => .kwPathP
  | ['f', 'u', 'n'] => .kwFun
  | ['f', 's', 't'] => .kwFst
  | ['s', 'n', 'd'] => .kwSnd
  | ['t', 't'] => .kwTt
  | ['t', 'r', 'u', 'e'] => .kwTrue
  | ['f', 'a', 'l', 's', 'e'] => .kwFalse
  | ['z', 'e', 'r', 'o'] => .kwZero
  | ['s', 'u', 'c', 'c'] => .kwSucc
  | ['i', 'n', 'l'] => .kwInl
  | ['i', 'n', 'r'] => .kwInr
  | ['b', 'o', 'o', 'l', 'R', 'e', 'c'] => .kwBoolRec
  | ['n', 'a', 't', 'R', 'e', 'c'] => .kwNatRec
  | ['s', 'u', 'm', 'R', 'e', 'c'] => .kwSumRec
  | ['e', 'm', 'p', 't', 'y', 'R', 'e', 'c'] => .kwEmptyRec
  | ['f', 'o', 'r', 'a', 'l', 'l'] => .kwForall
  | ['a', 'b', 'o', 'r', 't'] => .kwAbort
  | ['s', 'p', 'l', 'i', 't'] => .kwSplit
  | ['c', 'o', 'm'] => .kwCom
  | ['f', 'h', 'c', 'o', 'm'] => .kwFhcom
  | ['c', 'o', 'e'] => .kwCoe
  | ['h', 'c', 'o', 'm'] => .kwHcom
  | ['U'] => .kwU
  | ['E', 'l'] => .kwEl
  | ['l', 'i', 'f', 't'] => .kwLift
  | ['c', 'E', 'm', 'p', 't', 'y'] => .kwCEmpty
  | ['c', 'U', 'n', 'i', 't'] => .kwCUnit
  | ['c', 'B', 'o', 'o', 'l'] => .kwCBool
  | ['c', 'N', 'a', 't'] => .kwCNat
  | ['c', 'U'] => .kwCU
  | ['c', 'S', 'u', 'm'] => .kwCSum
  | ['c', 'P', 'i'] => .kwCPi
  | ['c', 'S', 'i', 'g', 'm', 'a'] => .kwCSigma
  | ['c', 'P', 'a', 't', 'h', 'P'] => .kwCPathP
  | ['c', 'G', 'l', 'u', 'e'] => .kwCGlue
  | ['G', 'l', 'u', 'e'] => .kwGlue
  | ['g', 'l', 'u', 'e'] => .kwGlueTm
  | ['u', 'n', 'g', 'l', 'u', 'e'] => .kwUnglue
  | ['L', 'i', 's', 't'] => .kwList
  | ['c', 'L', 'i', 's', 't'] => .kwCList
  | ['n', 'i', 'l'] => .kwNil
  | ['c', 'o', 'n', 's'] => .kwCons
  | ['l', 'i', 's', 't', 'R', 'e', 'c'] => .kwListRec
  | ['S', '1'] => .kwS1
  | ['c', 'S', '1'] => .kwCS1
  | ['b', 'a', 's', 'e'] => .kwBase
  | ['l', 'o', 'o', 'p'] => .kwLoop
  | ['s', '1', 'R', 'e', 'c'] => .kwS1Rec
  | ['S', 'u', 's', 'p'] => .kwSusp
  | ['c', 'S', 'u', 's', 'p'] => .kwCSusp
  | ['n', 'o', 'r', 't', 'h'] => .kwNorth
  | ['s', 'o', 'u', 't', 'h'] => .kwSouth
  | ['m', 'e', 'r', 'i', 'd'] => .kwMerid
  | ['s', 'u', 's', 'p', 'R', 'e', 'c'] => .kwSuspRec
  | ['c', 'o', 'e', 'S', 'u', 's', 'p'] => .kwCoeSusp
  | ['T', 'r', 'u', 'n', 'c'] => .kwTrunc
  | ['c', 'T', 'r', 'u', 'n', 'c'] => .kwCTrunc
  | ['i', 'n', 'T', 'r', 'u', 'n', 'c'] => .kwInTrunc
  | ['s', 'q', 'u', 'a', 's', 'h'] => .kwSquash
  | ['t', 'r', 'u', 'n', 'c', 'R', 'e', 'c'] => .kwTruncRec
  | ['c', 'o', 'e', 'T', 'r', 'u', 'n', 'c'] => .kwCoeTrunc
  | ['I', 'd'] => .kwId
  | ['c', 'I', 'd'] => .kwCId
  | ['i', 'd', 'I', 'n'] => .kwIdIn
  | ['i', 'd', 'R', 'e', 'c'] => .kwIdRec
  | ['c', 'o', 'e', 'I', 'd'] => .kwCoeId
  | ['Q', 'u', 'o', 't'] => .kwQuot
  | ['c', 'Q', 'u', 'o', 't'] => .kwCQuot
  | ['q', 'u', 'o', 't', 'I', 'n'] => .kwQuotIn
  | ['q', 'u', 'o', 't', 'E', 'q'] => .kwQuotEq
  | ['q', 'u', 'o', 't', 'T', 'r', 'u', 'n', 'c'] => .kwQuotTrunc
  | ['q', 'u', 'o', 't', 'R', 'e', 'c'] => .kwQuotRec
  | ['c', 'o', 'e', 'Q', 'u', 'o', 't'] => .kwCoeQuot
  | _ => .ident cs

/-- Decimal digit value for ASCII `'0'`..`'9'` (strictly constructive). -/
def digitVal (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | _ => none

/-- Consume maximal decimal digits, returning `(value, digitCount, remainingChars)`. -/
def takeNatChars (acc count : Nat) : List Char → Nat × Nat × List Char
  | [] => (acc, count, [])
  | c :: cs =>
      match digitVal c with
      | some d => takeNatChars (acc * 10 + d) (count + 1) cs
      | none => (acc, count, c :: cs)

/-- Consume maximal identifier continuation characters (`[A-Za-z0-9_]*`). -/
def takeIdentChars : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
      if isIdentCont c then
        let (acc, rest) := takeIdentChars cs
        (c :: acc, rest)
      else ([], c :: cs)

/-- Drop characters until the next newline (keeping `'\n'` so line numbers stay exact). -/
def dropLineComment : List Char → List Char
  | [] => []
  | '\n' :: cs => '\n' :: cs
  | _ :: cs => dropLineComment cs

/-- Total fuel-bounded lexer loop over `List Char`. -/
def lexLoop : Nat → Nat → Nat → List Char → List Tok → Except FrontErr (List Tok)
  | 0, line, col, _ :: _, _ => .error (.lexFuelExhausted ⟨line, col⟩)
  | _, _, _, [], acc => .ok acc.reverse
  | fuel + 1, line, col, c :: cs, acc =>
      match c with
      | '\n' => lexLoop fuel (line + 1) 1 cs acc
      | ' ' | '\t' | '\r' => lexLoop fuel line (col + 1) cs acc
      | '-' =>
          match cs with
          | '-' :: rest => lexLoop fuel line (col + 2) (dropLineComment rest) acc
          | '>' :: rest =>
              lexLoop fuel line (col + 2) rest ({ kind := .arrow, span := ⟨line, col⟩ } :: acc)
          | _ => .error (.unexpectedDash ⟨line, col⟩)
      | ':' =>
          match cs with
          | '=' :: rest =>
              lexLoop fuel line (col + 2) rest ({ kind := .colonEq, span := ⟨line, col⟩ } :: acc)
          | _ =>
              lexLoop fuel line (col + 1) cs ({ kind := .colon, span := ⟨line, col⟩ } :: acc)
      | '=' =>
          match cs with
          | '>' :: rest =>
              lexLoop fuel line (col + 2) rest ({ kind := .fatArrow, span := ⟨line, col⟩ } :: acc)
          | _ =>
              lexLoop fuel line (col + 1) cs ({ kind := .eqSign, span := ⟨line, col⟩ } :: acc)
      | '\\' =>
          match cs with
          | '/' :: rest =>
              lexLoop fuel line (col + 2) rest ({ kind := .orOp, span := ⟨line, col⟩ } :: acc)
          | _ => .error (.unexpectedChar ⟨line, col⟩ '\\')
      | '/' =>
          match cs with
          | '\\' :: rest =>
              lexLoop fuel line (col + 2) rest ({ kind := .andOp, span := ⟨line, col⟩ } :: acc)
          | _ => .error (.unexpectedChar ⟨line, col⟩ '/')
      | '(' => lexLoop fuel line (col + 1) cs ({ kind := .lparen, span := ⟨line, col⟩ } :: acc)
      | ')' => lexLoop fuel line (col + 1) cs ({ kind := .rparen, span := ⟨line, col⟩ } :: acc)
      | '[' => lexLoop fuel line (col + 1) cs ({ kind := .lbracket, span := ⟨line, col⟩ } :: acc)
      | ']' => lexLoop fuel line (col + 1) cs ({ kind := .rbracket, span := ⟨line, col⟩ } :: acc)
      | '}' => lexLoop fuel line (col + 1) cs ({ kind := .rbrace, span := ⟨line, col⟩ } :: acc)
      | '|' => lexLoop fuel line (col + 1) cs ({ kind := .pipe, span := ⟨line, col⟩ } :: acc)
      | '*' => lexLoop fuel line (col + 1) cs ({ kind := .star, span := ⟨line, col⟩ } :: acc)
      | ',' => lexLoop fuel line (col + 1) cs ({ kind := .comma, span := ⟨line, col⟩ } :: acc)
      | '.' =>
          match cs with
          | '{' :: rest =>
              lexLoop fuel line (col + 2) rest ({ kind := .dotLBrace, span := ⟨line, col⟩ } :: acc)
          | _ =>
              lexLoop fuel line (col + 1) cs ({ kind := .dot, span := ⟨line, col⟩ } :: acc)
      | '<' => lexLoop fuel line (col + 1) cs ({ kind := .lt, span := ⟨line, col⟩ } :: acc)
      | '>' => lexLoop fuel line (col + 1) cs ({ kind := .gt, span := ⟨line, col⟩ } :: acc)
      | '@' => lexLoop fuel line (col + 1) cs ({ kind := .atSign, span := ⟨line, col⟩ } :: acc)
      | _ =>
          match digitVal c with
          | some d =>
              let (n, count, rest) := takeNatChars d 1 cs
              -- A numeral ends at a token boundary (`M10.0n`): `2n` is an error, not `2` then `n`.
              match rest with
              | c' :: _ =>
                  if isIdentCont c' then .error (.unexpectedChar ⟨line, col + count⟩ c')
                  else lexLoop fuel line (col + count) rest ({ kind := .natLit n, span := ⟨line, col⟩ } :: acc)
              | [] => lexLoop fuel line (col + count) rest ({ kind := .natLit n, span := ⟨line, col⟩ } :: acc)
          | none =>
              if isIdentStart c then
                let (tail, rest) := takeIdentChars cs
                let tok : Tok := { kind := keywordOrIdent (c :: tail), span := ⟨line, col⟩ }
                lexLoop fuel line (col + 1 + tail.length) rest (tok :: acc)
              else
                .error (.unexpectedChar ⟨line, col⟩ c)

/-- Total lexer entry point over a character stream. -/
def lexChars (cs : List Char) : Except FrontErr (List Tok) :=
  lexLoop (cs.length + 1) 1 1 cs []

end Feijoa.Frontend
