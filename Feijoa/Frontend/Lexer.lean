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
  | kwPushout | kwCPushout | kwInlP | kwInrP | kwGlueP | kwPushoutRec | kwCoePushout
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

/-- Classify an identifier character list as a `V1` keyword or `.ident`.
    Dispatches on the first character (and second character under `'c'`) so Lean's
    kernel reducer (`FeijoaTests/Frontend.lean`) avoids compiling a 93-arm flat `List Char`
    decision tree. -/
def keywordOrIdent (cs : Name) : TokKind :=
  match cs with
  | [] => .ident []
  | c :: rest =>
    match c with
    | 'B' => match rest with
      | ['o', 'o', 'l'] => .kwBool
      | _ => .ident cs
    | 'E' => match rest with
      | ['m', 'p', 't', 'y'] => .kwEmpty
      | ['l'] => .kwEl
      | _ => .ident cs
    | 'G' => match rest with
      | ['l', 'u', 'e'] => .kwGlue
      | _ => .ident cs
    | 'I' => match rest with
      | ['d'] => .kwId
      | _ => .ident cs
    | 'L' => match rest with
      | ['i', 's', 't'] => .kwList
      | _ => .ident cs
    | 'N' => match rest with
      | ['a', 't'] => .kwNat
      | _ => .ident cs
    | 'P' => match rest with
      | ['i'] => .kwPi
      | ['a', 't', 'h', 'P'] => .kwPathP
      | ['u', 's', 'h', 'o', 'u', 't'] => .kwPushout
      | _ => .ident cs
    | 'Q' => match rest with
      | ['u', 'o', 't'] => .kwQuot
      | _ => .ident cs
    | 'S' => match rest with
      | ['u', 'm'] => .kwSum
      | ['i', 'g', 'm', 'a'] => .kwSigma
      | ['1'] => .kwS1
      | ['u', 's', 'p'] => .kwSusp
      | _ => .ident cs
    | 'T' => match rest with
      | ['r', 'u', 'n', 'c'] => .kwTrunc
      | _ => .ident cs
    | 'U' => match rest with
      | [] => .kwU
      | ['n', 'i', 't'] => .kwUnit
      | _ => .ident cs
    | 'a' => match rest with
      | ['x', 'i', 'o', 'm'] => .kwAxiom
      | ['b', 'o', 'r', 't'] => .kwAbort
      | _ => .ident cs
    | 'b' => match rest with
      | ['a', 's', 'e'] => .kwBase
      | ['o', 'o', 'l', 'R', 'e', 'c'] => .kwBoolRec
      | _ => .ident cs
    | 'c' => match rest with
      | [] => .ident cs
      | c2 :: rest2 =>
        match c2 with
        | 'B' => match rest2 with | ['o', 'o', 'l'] => .kwCBool | _ => .ident cs
        | 'E' => match rest2 with | ['m', 'p', 't', 'y'] => .kwCEmpty | _ => .ident cs
        | 'G' => match rest2 with | ['l', 'u', 'e'] => .kwCGlue | _ => .ident cs
        | 'I' => match rest2 with | ['d'] => .kwCId | _ => .ident cs
        | 'L' => match rest2 with | ['i', 's', 't'] => .kwCList | _ => .ident cs
        | 'N' => match rest2 with | ['a', 't'] => .kwCNat | _ => .ident cs
        | 'P' => match rest2 with
          | ['i'] => .kwCPi
          | ['a', 't', 'h', 'P'] => .kwCPathP
          | ['u', 's', 'h', 'o', 'u', 't'] => .kwCPushout
          | _ => .ident cs
        | 'Q' => match rest2 with | ['u', 'o', 't'] => .kwCQuot | _ => .ident cs
        | 'S' => match rest2 with
          | ['u', 'm'] => .kwCSum
          | ['i', 'g', 'm', 'a'] => .kwCSigma
          | ['1'] => .kwCS1
          | ['u', 's', 'p'] => .kwCSusp
          | _ => .ident cs
        | 'T' => match rest2 with | ['r', 'u', 'n', 'c'] => .kwCTrunc | _ => .ident cs
        | 'U' => match rest2 with
          | [] => .kwCU
          | ['n', 'i', 't'] => .kwCUnit
          | _ => .ident cs
        | 'o' => match rest2 with
          | ['m'] => .kwCom
          | ['e'] => .kwCoe
          | ['n', 's'] => .kwCons
          | ['e', 'S', 'u', 's', 'p'] => .kwCoeSusp
          | ['e', 'T', 'r', 'u', 'n', 'c'] => .kwCoeTrunc
          | ['e', 'I', 'd'] => .kwCoeId
          | ['e', 'Q', 'u', 'o', 't'] => .kwCoeQuot
          | ['e', 'P', 'u', 's', 'h', 'o', 'u', 't'] => .kwCoePushout
          | _ => .ident cs
        | _ => .ident cs
    | 'd' => match rest with
      | ['e', 'f'] => .kwDef
      | _ => .ident cs
    | 'e' => match rest with
      | ['m', 'p', 't', 'y', 'R', 'e', 'c'] => .kwEmptyRec
      | _ => .ident cs
    | 'f' => match rest with
      | ['u', 'n'] => .kwFun
      | ['s', 't'] => .kwFst
      | ['a', 'l', 's', 'e'] => .kwFalse
      | ['o', 'r', 'a', 'l', 'l'] => .kwForall
      | ['h', 'c', 'o', 'm'] => .kwFhcom
      | _ => .ident cs
    | 'g' => match rest with
      | ['l', 'u', 'e'] => .kwGlueTm
      | ['l', 'u', 'e', 'P'] => .kwGlueP
      | _ => .ident cs
    | 'h' => match rest with
      | ['c', 'o', 'm'] => .kwHcom
      | _ => .ident cs
    | 'i' => match rest with
      | ['m', 'p', 'o', 'r', 't'] => .kwImport
      | ['n', 'l'] => .kwInl
      | ['n', 'r'] => .kwInr
      | ['n', 'T', 'r', 'u', 'n', 'c'] => .kwInTrunc
      | ['d', 'I', 'n'] => .kwIdIn
      | ['d', 'R', 'e', 'c'] => .kwIdRec
      | ['n', 'l', 'P'] => .kwInlP
      | ['n', 'r', 'P'] => .kwInrP
      | _ => .ident cs
    | 'l' => match rest with
      | ['i', 'f', 't'] => .kwLift
      | ['i', 's', 't', 'R', 'e', 'c'] => .kwListRec
      | ['o', 'o', 'p'] => .kwLoop
      | _ => .ident cs
    | 'm' => match rest with
      | ['o', 'd', 'u', 'l', 'e'] => .kwModule
      | ['e', 'r', 'i', 'd'] => .kwMerid
      | _ => .ident cs
    | 'n' => match rest with
      | ['a', 't', 'R', 'e', 'c'] => .kwNatRec
      | ['i', 'l'] => .kwNil
      | ['o', 'r', 't', 'h'] => .kwNorth
      | _ => .ident cs
    | 'o' => match rest with
      | ['p', 'a', 'q', 'u', 'e'] => .kwOpaque
      | _ => .ident cs
    | 'p' => match rest with
      | ['u', 's', 'h', 'o', 'u', 't', 'R', 'e', 'c'] => .kwPushoutRec
      | _ => .ident cs
    | 'q' => match rest with
      | ['u', 'o', 't', 'I', 'n'] => .kwQuotIn
      | ['u', 'o', 't', 'E', 'q'] => .kwQuotEq
      | ['u', 'o', 't', 'T', 'r', 'u', 'n', 'c'] => .kwQuotTrunc
      | ['u', 'o', 't', 'R', 'e', 'c'] => .kwQuotRec
      | _ => .ident cs
    | 's' => match rest with
      | ['n', 'd'] => .kwSnd
      | ['u', 'c', 'c'] => .kwSucc
      | ['u', 'm', 'R', 'e', 'c'] => .kwSumRec
      | ['p', 'l', 'i', 't'] => .kwSplit
      | ['1', 'R', 'e', 'c'] => .kwS1Rec
      | ['o', 'u', 't', 'h'] => .kwSouth
      | ['u', 's', 'p', 'R', 'e', 'c'] => .kwSuspRec
      | ['q', 'u', 'a', 's', 'h'] => .kwSquash
      | _ => .ident cs
    | 't' => match rest with
      | ['h', 'e', 'o', 'r', 'e', 'm'] => .kwTheorem
      | ['t'] => .kwTt
      | ['r', 'u', 'e'] => .kwTrue
      | ['r', 'u', 'n', 'c', 'R', 'e', 'c'] => .kwTruncRec
      | _ => .ident cs
    | 'u' => match rest with
      | ['n', 'g', 'l', 'u', 'e'] => .kwUnglue
      | _ => .ident cs
    | 'z' => match rest with
      | ['e', 'r', 'o'] => .kwZero
      | _ => .ident cs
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
