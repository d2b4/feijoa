import Feijoa.Frontend.AST

/-!
# Canonical `V1` Pretty-Printer (`Feijoa.Frontend.V2.PrettyV1`)

Renders an elaborated core `SModule` as text for a reader (`feijoa check --emit-core`), and core
expressions for goals and diagnostics. Feijoa does not read this text back.

Internally factors through pure `List Char` and `V1EmitItem` (`TokKind` + ASCII whitespace)
using linear-time difference-list accumulators (`0` `String.toList`, `0` `Classical.choice`,
ADR-05). That the text shows the module it was printed from is tested, not proved:
`FeijoaTests/V2/Recent.lean` reads printed modules back with the test-only reader
`FeijoaTests/CoreText.lean` and compares them up to source positions.
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

/-! ## 1. Pure `List Char` Number Formatting & `PrettyWf` Syntactic Validity -/

/-- Pure `List Char` decimal formatting (avoids `toString`/`String.toList` `Classical.choice`). -/
def ppNatCharsAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | _ + 1, 0, acc => if acc.isEmpty then ['0'] else acc
  | fuel + 1, n, acc =>
      let d := Char.ofNat (48 + n % 10)
      let q := n / 10
      if q == 0 then d :: acc else ppNatCharsAux fuel q (d :: acc)

def ppNatChars (n : Nat) : List Char :=
  ppNatCharsAux (n + 1) n []

/-- `true` iff `n` lexes as a single `TokKind.ident n` token in `V1` (non-empty `[A-Za-z_][A-Za-z0-9_]*`
    and not a `V1` reserved keyword). -/
def validV1Name : Name → Bool
  | [] => false
  | c :: cs =>
      isIdentStart c && cs.all isIdentCont && decide (keywordOrIdent (c :: cs) = .ident (c :: cs))

/-- `true` iff `m` is a non-empty dotted path of valid `V1` identifier segments. -/
def validV1ModName : ModName → Bool
  | [] => false
  | s :: ss => validV1Name s && ss.all validV1Name

def prettySLvlWf : SLvl → Bool
  | .nat _ => true
  | .var x => validV1Name x
  | .succ l => prettySLvlWf l
  | .lmax a b => prettySLvlWf a && prettySLvlWf b

def prettySDimWf : SDim → Bool
  | .zero | .one => true
  | .var x => validV1Name x

def prettySCofWf : SCof → Bool
  | .eq r s => prettySDimWf r && prettySDimWf s
  | .or a b | .and a b => prettySCofWf a && prettySCofWf b
  | .all i a => validV1Name i && prettySCofWf a

def prettySExprWf : SExpr → Bool
  | .empty | .unit | .bool | .nat | .s1 | .tt | .true | .false | .zero | .natLit _
  | .nil | .base | .north | .south | .abort => true
  | .u l | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => prettySLvlWf l
  | .cU l j => prettySLvlWf l && prettySLvlWf j
  | .var x ls => validV1Name x && ls.all prettySLvlWf
  | .qvar m x ls => validV1ModName m && validV1Name x && ls.all prettySLvlWf
  | .el a | .lift a | .list a | .cList a | .succ a | .inl a | .inr a | .fst a | .snd a
  | .susp a | .cSusp a | .trunc a | .cTrunc a | .inTrunc a | .quotIn a | .inlP a | .inrP a =>
      prettySExprWf a
  | .sum a b | .cSum a b | .cons a b | .app a b | .pair a b | .ann a b =>
      prettySExprWf a && prettySExprWf b
  | .loop r => prettySDimWf r
  | .merid a r | .papp a r => prettySExprWf a && prettySDimWf r
  | .squash x y r => prettySExprWf x && prettySExprWf y && prettySDimWf r
  | .pi x a b | .sigma x a b | .cPi x a b | .cSigma x a b | .lam x a b | .emptyRec x a b =>
      validV1Name x && prettySExprWf a && prettySExprWf b
  | .plam i b => validV1Name i && prettySExprWf b
  | .pathP i a a0 a1 | .cPathP i a a0 a1 =>
      validV1Name i && prettySExprWf a && prettySExprWf a0 && prettySExprWf a1
  | .id a a0 a1 | .cId a a0 a1 =>
      prettySExprWf a && prettySExprWf a0 && prettySExprWf a1
  | .idIn φ p => prettySCofWf φ && prettySExprWf p
  | .glue φ T e B | .cGlue φ T e B =>
      prettySCofWf φ && prettySExprWf T && prettySExprWf e && prettySExprWf B
  | .glueTm φ T e t B a =>
      prettySCofWf φ && prettySExprWf T && prettySExprWf e && prettySExprWf t &&
      prettySExprWf B && prettySExprWf a
  | .unglue φ e B g =>
      prettySCofWf φ && prettySExprWf e && prettySExprWf B && prettySExprWf g
  | .split φ t ψ u =>
      prettySCofWf φ && prettySExprWf t && prettySCofWf ψ && prettySExprWf u
  | .com i A r r' φ j t b =>
      validV1Name i && prettySExprWf A && prettySDimWf r && prettySDimWf r' &&
      prettySCofWf φ && validV1Name j && prettySExprWf t && prettySExprWf b
  | .fhcom A r r' φ j t b | .hcom A r r' φ j t b =>
      prettySExprWf A && prettySDimWf r && prettySDimWf r' &&
      prettySCofWf φ && validV1Name j && prettySExprWf t && prettySExprWf b
  | .coe i A r r' b | .coeSusp i A r r' b | .coeTrunc i A r r' b =>
      validV1Name i && prettySExprWf A && prettySDimWf r && prettySDimWf r' && prettySExprWf b
  | .coeId i A a0 a1 r r' b =>
      validV1Name i && prettySExprWf A && prettySExprWf a0 && prettySExprWf a1 &&
      prettySDimWf r && prettySDimWf r' && prettySExprWf b
  | .quot A x y R | .cQuot A x y R =>
      prettySExprWf A && validV1Name x && validV1Name y && prettySExprWf R
  | .quotEq a0 a1 rel r =>
      prettySExprWf a0 && prettySExprWf a1 && prettySExprWf rel && prettySDimWf r
  | .quotTrunc x y p q r s =>
      prettySExprWf x && prettySExprWf y && prettySExprWf p && prettySExprWf q &&
      prettySDimWf r && prettySDimWf s
  | .coeQuot i A x y R r r' b =>
      validV1Name i && prettySExprWf A && validV1Name x && validV1Name y && prettySExprWf R &&
      prettySDimWf r && prettySDimWf r' && prettySExprWf b
  | .pushout A B C f g | .cPushout A B C f g =>
      prettySExprWf A && prettySExprWf B && prettySExprWf C && prettySExprWf f && prettySExprWf g
  | .glueP f g c r =>
      prettySExprWf f && prettySExprWf g && prettySExprWf c && prettySDimWf r
  | .coePushout i A B C f g r r' b =>
      validV1Name i && prettySExprWf A && prettySExprWf B && prettySExprWf C &&
      prettySExprWf f && prettySExprWf g && prettySDimWf r && prettySDimWf r' && prettySExprWf b
  | .boolRec x C t u0 u1 =>
      validV1Name x && prettySExprWf C && prettySExprWf t && prettySExprWf u0 && prettySExprWf u1
  | .natRec x C z k r s t =>
      validV1Name x && prettySExprWf C && prettySExprWf z &&
      validV1Name k && validV1Name r && prettySExprWf s && prettySExprWf t
  | .sumRec x C a u b v t =>
      validV1Name x && prettySExprWf C && validV1Name a && prettySExprWf u &&
      validV1Name b && prettySExprWf v && prettySExprWf t
  | .listRec x C z h t r c xs =>
      validV1Name x && prettySExprWf C && prettySExprWf z &&
      validV1Name h && validV1Name t && validV1Name r && prettySExprWf c && prettySExprWf xs
  | .s1Rec x C b i l sc =>
      validV1Name x && prettySExprWf C && prettySExprWf b &&
      validV1Name i && prettySExprWf l && prettySExprWf sc
  | .suspRec x C nT sT a i m sc =>
      validV1Name x && prettySExprWf C && prettySExprWf nT && prettySExprWf sT &&
      validV1Name a && validV1Name i && prettySExprWf m && prettySExprWf sc
  | .truncRec x C a f sq sc =>
      validV1Name x && prettySExprWf C && validV1Name a && prettySExprWf f &&
      prettySExprWf sq && prettySExprWf sc
  | .idRec y p C A a0 d e =>
      validV1Name y && validV1Name p && prettySExprWf C && prettySExprWf A &&
      prettySExprWf a0 && prettySExprWf d && prettySExprWf e
  | .quotRec x C a f eq tr sc =>
      validV1Name x && prettySExprWf C && validV1Name a && prettySExprWf f &&
      prettySExprWf eq && prettySExprWf tr && prettySExprWf sc
  | .pushoutRec x M a fl b fr c i fg sc =>
      validV1Name x && prettySExprWf M && validV1Name a && prettySExprWf fl &&
      validV1Name b && prettySExprWf fr && validV1Name c && validV1Name i &&
      prettySExprWf fg && prettySExprWf sc

def prettySDeclWf (d : SDecl) : Bool :=
  validV1Name d.name && d.levelParams.all validV1Name && prettySExprWf d.ty &&
  match d.kind, d.body with
  | .axiomDecl, none => true
  | .defDecl, some b | .opaqueDecl, some b | .theoremDecl, some b => prettySExprWf b
  | _, _ => false

/-- Whether `m` can be printed faithfully: every name in it is one identifier token, and every
    declaration has a body exactly when its kind calls for one. `prettySModuleChecked` refuses
    the rest. -/
def PrettyWf (m : SModule) : Bool :=
  validV1ModName m.name &&
  m.imports.all (fun p => validV1ModName p.2) &&
  m.decls.all prettySDeclWf

/-! ## 2. Token-Factored Layout IR (`V1EmitItem`) & Linear `List Char` Rendering -/

/-- Canonical `V1` layout item: either a lexical `TokKind` or pure ASCII whitespace. -/
inductive V1EmitItem where
  | tok (k : TokKind)
  | sp
  | nl
  | nl2
  | nlIndent
  deriving DecidableEq, Repr

def V1EmitItem.tok? : V1EmitItem → Option TokKind
  | .tok k => some k
  | _ => none

/-- Render a `V1` `TokKind` to its exact canonical `List Char` (zero `String.toList`). -/
def tokToChars : TokKind → List Char
  | .kwModule => ['m', 'o', 'd', 'u', 'l', 'e']
  | .kwImport => ['i', 'm', 'p', 'o', 'r', 't']
  | .kwDef => ['d', 'e', 'f']
  | .kwOpaque => ['o', 'p', 'a', 'q', 'u', 'e']
  | .kwTheorem => ['t', 'h', 'e', 'o', 'r', 'e', 'm']
  | .kwAxiom => ['a', 'x', 'i', 'o', 'm']
  | .kwEmpty => ['E', 'm', 'p', 't', 'y']
  | .kwUnit => ['U', 'n', 'i', 't']
  | .kwBool => ['B', 'o', 'o', 'l']
  | .kwNat => ['N', 'a', 't']
  | .kwSum => ['S', 'u', 'm']
  | .kwPi => ['P', 'i']
  | .kwSigma => ['S', 'i', 'g', 'm', 'a']
  | .kwPathP => ['P', 'a', 't', 'h', 'P']
  | .kwFun => ['f', 'u', 'n']
  | .kwFst => ['f', 's', 't']
  | .kwSnd => ['s', 'n', 'd']
  | .kwTt => ['t', 't']
  | .kwTrue => ['t', 'r', 'u', 'e']
  | .kwFalse => ['f', 'a', 'l', 's', 'e']
  | .kwZero => ['z', 'e', 'r', 'o']
  | .kwSucc => ['s', 'u', 'c', 'c']
  | .kwInl => ['i', 'n', 'l']
  | .kwInr => ['i', 'n', 'r']
  | .kwBoolRec => ['b', 'o', 'o', 'l', 'R', 'e', 'c']
  | .kwNatRec => ['n', 'a', 't', 'R', 'e', 'c']
  | .kwSumRec => ['s', 'u', 'm', 'R', 'e', 'c']
  | .kwEmptyRec => ['e', 'm', 'p', 't', 'y', 'R', 'e', 'c']
  | .kwForall => ['f', 'o', 'r', 'a', 'l', 'l']
  | .kwAbort => ['a', 'b', 'o', 'r', 't']
  | .kwSplit => ['s', 'p', 'l', 'i', 't']
  | .kwCom => ['c', 'o', 'm']
  | .kwFhcom => ['f', 'h', 'c', 'o', 'm']
  | .kwCoe => ['c', 'o', 'e']
  | .kwHcom => ['h', 'c', 'o', 'm']
  | .kwU => ['U']
  | .kwEl => ['E', 'l']
  | .kwLift => ['l', 'i', 'f', 't']
  | .kwCEmpty => ['c', 'E', 'm', 'p', 't', 'y']
  | .kwCUnit => ['c', 'U', 'n', 'i', 't']
  | .kwCBool => ['c', 'B', 'o', 'o', 'l']
  | .kwCNat => ['c', 'N', 'a', 't']
  | .kwCU => ['c', 'U']
  | .kwCSum => ['c', 'S', 'u', 'm']
  | .kwCPi => ['c', 'P', 'i']
  | .kwCSigma => ['c', 'S', 'i', 'g', 'm', 'a']
  | .kwCPathP => ['c', 'P', 'a', 't', 'h', 'P']
  | .kwCGlue => ['c', 'G', 'l', 'u', 'e']
  | .kwGlue => ['G', 'l', 'u', 'e']
  | .kwGlueTm => ['g', 'l', 'u', 'e']
  | .kwUnglue => ['u', 'n', 'g', 'l', 'u', 'e']
  | .kwList => ['L', 'i', 's', 't']
  | .kwCList => ['c', 'L', 'i', 's', 't']
  | .kwNil => ['n', 'i', 'l']
  | .kwCons => ['c', 'o', 'n', 's']
  | .kwListRec => ['l', 'i', 's', 't', 'R', 'e', 'c']
  | .kwS1 => ['S', '1']
  | .kwCS1 => ['c', 'S', '1']
  | .kwBase => ['b', 'a', 's', 'e']
  | .kwLoop => ['l', 'o', 'o', 'p']
  | .kwS1Rec => ['s', '1', 'R', 'e', 'c']
  | .kwSusp => ['S', 'u', 's', 'p']
  | .kwCSusp => ['c', 'S', 'u', 's', 'p']
  | .kwNorth => ['n', 'o', 'r', 't', 'h']
  | .kwSouth => ['s', 'o', 'u', 't', 'h']
  | .kwMerid => ['m', 'e', 'r', 'i', 'd']
  | .kwSuspRec => ['s', 'u', 's', 'p', 'R', 'e', 'c']
  | .kwCoeSusp => ['c', 'o', 'e', 'S', 'u', 's', 'p']
  | .kwTrunc => ['T', 'r', 'u', 'n', 'c']
  | .kwCTrunc => ['c', 'T', 'r', 'u', 'n', 'c']
  | .kwInTrunc => ['i', 'n', 'T', 'r', 'u', 'n', 'c']
  | .kwSquash => ['s', 'q', 'u', 'a', 's', 'h']
  | .kwTruncRec => ['t', 'r', 'u', 'n', 'c', 'R', 'e', 'c']
  | .kwCoeTrunc => ['c', 'o', 'e', 'T', 'r', 'u', 'n', 'c']
  | .kwId => ['I', 'd']
  | .kwCId => ['c', 'I', 'd']
  | .kwIdIn => ['i', 'd', 'I', 'n']
  | .kwIdRec => ['i', 'd', 'R', 'e', 'c']
  | .kwCoeId => ['c', 'o', 'e', 'I', 'd']
  | .kwQuot => ['Q', 'u', 'o', 't']
  | .kwCQuot => ['c', 'Q', 'u', 'o', 't']
  | .kwQuotIn => ['q', 'u', 'o', 't', 'I', 'n']
  | .kwQuotEq => ['q', 'u', 'o', 't', 'E', 'q']
  | .kwQuotTrunc => ['q', 'u', 'o', 't', 'T', 'r', 'u', 'n', 'c']
  | .kwQuotRec => ['q', 'u', 'o', 't', 'R', 'e', 'c']
  | .kwCoeQuot => ['c', 'o', 'e', 'Q', 'u', 'o', 't']
  | .kwPushout => ['P', 'u', 's', 'h', 'o', 'u', 't']
  | .kwCPushout => ['c', 'P', 'u', 's', 'h', 'o', 'u', 't']
  | .kwInlP => ['i', 'n', 'l', 'P']
  | .kwInrP => ['i', 'n', 'r', 'P']
  | .kwGlueP => ['g', 'l', 'u', 'e', 'P']
  | .kwPushoutRec => ['p', 'u', 's', 'h', 'o', 'u', 't', 'R', 'e', 'c']
  | .kwCoePushout => ['c', 'o', 'e', 'P', 'u', 's', 'h', 'o', 'u', 't']
  | .ident name => name
  | .natLit n => ppNatChars n
  | .lparen => ['(']
  | .rparen => [')']
  | .lbracket => ['[']
  | .rbracket => [']']
  | .rbrace => ['}']
  | .dotLBrace => ['.', '{']
  | .pipe => ['|']
  | .colon => [':']
  | .colonEq => [':', '=']
  | .eqSign => ['=']
  | .arrow => ['-', '>']
  | .fatArrow => ['=', '>']
  | .orOp => ['\\', '/']
  | .andOp => ['/', '\\']
  | .star => ['*']
  | .comma => [',']
  | .dot => ['.']
  | .lt => ['<']
  | .gt => ['>']
  | .atSign => ['@']

def itemToChars : V1EmitItem → List Char
  | .tok k => tokToChars k
  | .sp => [' ']
  | .nl => ['\n']
  | .nl2 => ['\n', '\n']
  | .nlIndent => ['\n', ' ', ' ']

def renderEmitItemsAux : List V1EmitItem → List Char → List Char
  | [], acc => acc
  | it :: rest, acc => itemToChars it ++ renderEmitItemsAux rest acc

def renderEmitItems (items : List V1EmitItem) : List Char :=
  renderEmitItemsAux items []

/-! ## 3. Difference-List `V1EmitItem` Builders for `SModule` -/

def ppModNameItemsAux : ModName → List V1EmitItem → List V1EmitItem
  | [], acc => acc
  | [x], acc => .tok (.ident x) :: acc
  | x :: xs, acc => .tok (.ident x) :: .tok .dot :: ppModNameItemsAux xs acc

def ppSDimItem : SDim → TokKind
  | .zero => .natLit 0
  | .one => .natLit 1
  | .var x => .ident x

def ppSLvlItemsAux (wrap : Bool) : SLvl → List V1EmitItem → List V1EmitItem
  | .nat n, acc => .tok (.natLit n) :: acc
  | .var x, acc => .tok (.ident x) :: acc
  | .succ l, acc =>
      if wrap then
        .tok .lparen :: .tok .kwSucc :: .sp :: ppSLvlItemsAux true l (.tok .rparen :: acc)
      else
        .tok .kwSucc :: .sp :: ppSLvlItemsAux true l acc
  | .lmax a b, acc =>
      if wrap then
        .tok .lparen :: .tok (.ident ['m', 'a', 'x']) :: .sp ::
          ppSLvlItemsAux true a (.sp :: ppSLvlItemsAux true b (.tok .rparen :: acc))
      else
        .tok (.ident ['m', 'a', 'x']) :: .sp ::
          ppSLvlItemsAux true a (.sp :: ppSLvlItemsAux true b acc)

def ppSLvlListRestItemsAux : List SLvl → List V1EmitItem → List V1EmitItem
  | [], acc => .tok .rbrace :: acc
  | l :: ls, acc => .tok .comma :: .sp :: ppSLvlItemsAux false l (ppSLvlListRestItemsAux ls acc)

def ppSLvlInstItemsAux : List SLvl → List V1EmitItem → List V1EmitItem
  | [], acc => acc
  | l :: ls, acc => .tok .dotLBrace :: ppSLvlItemsAux false l (ppSLvlListRestItemsAux ls acc)

def ppSLvlParamsRestItemsAux : List Name → List V1EmitItem → List V1EmitItem
  | [], acc => .tok .rbrace :: acc
  | p :: ps, acc => .tok .comma :: .sp :: .tok (.ident p) :: ppSLvlParamsRestItemsAux ps acc

def ppSLvlParamsItemsAux : List Name → List V1EmitItem → List V1EmitItem
  | [], acc => acc
  | p :: ps, acc => .tok .dotLBrace :: .tok (.ident p) :: ppSLvlParamsRestItemsAux ps acc

def ppSCofItemsAux : SCof → List V1EmitItem → List V1EmitItem
  | .eq r s, acc =>
      .tok (ppSDimItem r) :: .sp :: .tok .eqSign :: .sp :: .tok (ppSDimItem s) :: acc
  | .or a b, acc =>
      .tok .lparen :: ppSCofItemsAux a (.sp :: .tok .orOp :: .sp :: ppSCofItemsAux b (.tok .rparen :: acc))
  | .and a b, acc =>
      .tok .lparen :: ppSCofItemsAux a (.sp :: .tok .andOp :: .sp :: ppSCofItemsAux b (.tok .rparen :: acc))
  | .all i a, acc =>
      .tok .lparen :: .tok .kwForall :: .sp :: .tok (.ident i) :: .tok .dot :: .sp ::
        ppSCofItemsAux a (.tok .rparen :: acc)

/-- Check whether an `SExpr` prints as a bare `V1` atom without outer parentheses. -/
def isBareV1Atom : SExpr → Bool
  | .empty | .unit | .bool | .nat | .s1 | .tt | .true | .false | .zero | .natLit _
  | .nil | .base | .north | .south | .abort | .var _ _ | .qvar _ _ _ | .pair _ _ | .ann _ _ => true
  | _ => false

/-- Structurally recursive difference-list canonical `V1` expression item builder. -/
def ppSExprItemsAux (wrap : Bool) (e : SExpr) (acc : List V1EmitItem) : List V1EmitItem :=
  let needParen := wrap && !isBareV1Atom e
  let tail := if needParen then .tok .rparen :: acc else acc
  let body : List V1EmitItem :=
    match e with
    | .empty => .tok .kwEmpty :: tail
    | .unit => .tok .kwUnit :: tail
    | .bool => .tok .kwBool :: tail
    | .nat => .tok .kwNat :: tail
    | .s1 => .tok .kwS1 :: tail
    | .u l => .tok .kwU :: .sp :: ppSLvlItemsAux true l tail
    | .el a => .tok .kwEl :: .sp :: ppSExprItemsAux true a tail
    | .lift a => .tok .kwLift :: .sp :: ppSExprItemsAux true a tail
    | .sum A B => .tok .kwSum :: .sp :: ppSExprItemsAux true A (.sp :: ppSExprItemsAux true B tail)
    | .list A => .tok .kwList :: .sp :: ppSExprItemsAux true A tail
    | .pi x A B =>
        .tok .kwPi :: .sp :: .tok .lparen :: .tok (.ident x) :: .sp :: .tok .colon :: .sp ::
          ppSExprItemsAux false A (.tok .rparen :: .sp :: .tok .arrow :: .sp :: ppSExprItemsAux false B tail)
    | .sigma x A B =>
        .tok .kwSigma :: .sp :: .tok .lparen :: .tok (.ident x) :: .sp :: .tok .colon :: .sp ::
          ppSExprItemsAux false A (.tok .rparen :: .sp :: .tok .star :: .sp :: ppSExprItemsAux false B tail)
    | .pathP i A a0 a1 =>
        .tok .kwPathP :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppSExprItemsAux false A (.tok .rparen :: .sp ::
            ppSExprItemsAux true a0 (.sp :: ppSExprItemsAux true a1 tail))
    | .glue φ T e B =>
        .tok .kwGlue :: .sp :: .tok .lbracket ::
          ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp :: .tok .lparen ::
            ppSExprItemsAux false T (.tok .comma :: .sp ::
              ppSExprItemsAux false e (.tok .rparen :: .tok .rbracket :: .sp ::
                ppSExprItemsAux true B tail)))
    | .cEmpty l => .tok .kwCEmpty :: .sp :: ppSLvlItemsAux true l tail
    | .cUnit l => .tok .kwCUnit :: .sp :: ppSLvlItemsAux true l tail
    | .cBool l => .tok .kwCBool :: .sp :: ppSLvlItemsAux true l tail
    | .cNat l => .tok .kwCNat :: .sp :: ppSLvlItemsAux true l tail
    | .cS1 l => .tok .kwCS1 :: .sp :: ppSLvlItemsAux true l tail
    | .cU l j => .tok .kwCU :: .sp :: ppSLvlItemsAux true l (.sp :: ppSLvlItemsAux true j tail)
    | .cSum a b => .tok .kwCSum :: .sp :: ppSExprItemsAux true a (.sp :: ppSExprItemsAux true b tail)
    | .cList a => .tok .kwCList :: .sp :: ppSExprItemsAux true a tail
    | .cPi x a b =>
        .tok .kwCPi :: .sp :: .tok .lparen :: .tok (.ident x) :: .sp :: .tok .colon :: .sp ::
          ppSExprItemsAux false a (.tok .rparen :: .sp :: .tok .arrow :: .sp :: ppSExprItemsAux false b tail)
    | .cSigma x a b =>
        .tok .kwCSigma :: .sp :: .tok .lparen :: .tok (.ident x) :: .sp :: .tok .colon :: .sp ::
          ppSExprItemsAux false a (.tok .rparen :: .sp :: .tok .star :: .sp :: ppSExprItemsAux false b tail)
    | .cPathP i a a0 a1 =>
        .tok .kwCPathP :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppSExprItemsAux false a (.tok .rparen :: .sp ::
            ppSExprItemsAux true a0 (.sp :: ppSExprItemsAux true a1 tail))
    | .cGlue φ t e b =>
        .tok .kwCGlue :: .sp :: .tok .lbracket ::
          ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp :: .tok .lparen ::
            ppSExprItemsAux false t (.tok .comma :: .sp ::
              ppSExprItemsAux false e (.tok .rparen :: .tok .rbracket :: .sp ::
                ppSExprItemsAux true b tail)))
    | .var x ls => .tok (.ident x) :: ppSLvlInstItemsAux ls tail
    | .qvar m x ls => ppModNameItemsAux m (.tok .dot :: .tok (.ident x) :: ppSLvlInstItemsAux ls tail)
    | .tt => .tok .kwTt :: tail
    | .true => .tok .kwTrue :: tail
    | .false => .tok .kwFalse :: tail
    | .zero => .tok .kwZero :: tail
    | .natLit k => .tok (.natLit k) :: tail
    | .nil => .tok .kwNil :: tail
    | .base => .tok .kwBase :: tail
    | .abort => .tok .kwAbort :: tail
    | .succ t => .tok .kwSucc :: .sp :: ppSExprItemsAux true t tail
    | .inl t => .tok .kwInl :: .sp :: ppSExprItemsAux true t tail
    | .inr t => .tok .kwInr :: .sp :: ppSExprItemsAux true t tail
    | .cons h t => .tok .kwCons :: .sp :: ppSExprItemsAux true h (.sp :: ppSExprItemsAux true t tail)
    | .loop r => .tok .kwLoop :: .sp :: .tok (ppSDimItem r) :: tail
    | .lam x A b =>
        .tok .kwFun :: .sp :: .tok .lparen :: .tok (.ident x) :: .sp :: .tok .colon :: .sp ::
          ppSExprItemsAux false A (.tok .rparen :: .sp :: .tok .fatArrow :: .sp :: ppSExprItemsAux false b tail)
    | .app f u => ppSExprItemsAux true f (.sp :: ppSExprItemsAux true u tail)
    | .pair a b =>
        .tok .lparen :: ppSExprItemsAux false a (.tok .comma :: .sp :: ppSExprItemsAux false b (.tok .rparen :: tail))
    | .fst p => .tok .kwFst :: .sp :: ppSExprItemsAux true p tail
    | .snd p => .tok .kwSnd :: .sp :: ppSExprItemsAux true p tail
    | .plam i t => .tok .lt :: .tok (.ident i) :: .tok .gt :: .sp :: ppSExprItemsAux false t tail
    | .papp p r => ppSExprItemsAux true p (.sp :: .tok .atSign :: .sp :: .tok (ppSDimItem r) :: tail)
    | .ann t A =>
        .tok .lparen :: ppSExprItemsAux false t (.sp :: .tok .colon :: .sp :: ppSExprItemsAux false A (.tok .rparen :: tail))
    | .split φ t ψ u =>
        .tok .kwSplit :: .sp :: .tok .lbracket ::
          ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp ::
            ppSExprItemsAux false t (.sp :: .tok .pipe :: .sp ::
              ppSCofItemsAux ψ (.sp :: .tok .arrow :: .sp ::
                ppSExprItemsAux false u (.tok .rbracket :: tail))))
    | .com i A r r' φ j t b =>
        .tok .kwCom :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppSExprItemsAux false A (.tok .rparen :: .sp ::
            .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: .tok .lbracket ::
              ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp :: .tok (.ident j) :: .tok .dot :: .sp ::
                ppSExprItemsAux false t (.tok .rbracket :: .sp :: ppSExprItemsAux true b tail)))
    | .fhcom A r r' φ j t b =>
        .tok .kwFhcom :: .sp :: ppSExprItemsAux true A (.sp ::
          .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: .tok .lbracket ::
            ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp :: .tok (.ident j) :: .tok .dot :: .sp ::
              ppSExprItemsAux false t (.tok .rbracket :: .sp :: ppSExprItemsAux true b tail)))
    | .coe i A r r' b =>
        .tok .kwCoe :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppSExprItemsAux false A (.tok .rparen :: .sp ::
            .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: ppSExprItemsAux true b tail)
    | .hcom A r r' φ j t b =>
        .tok .kwHcom :: .sp :: ppSExprItemsAux true A (.sp ::
          .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: .tok .lbracket ::
            ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp :: .tok (.ident j) :: .tok .dot :: .sp ::
              ppSExprItemsAux false t (.tok .rbracket :: .sp :: ppSExprItemsAux true b tail)))
    | .glueTm φ T e t B a =>
        .tok .kwGlueTm :: .sp :: .tok .lbracket ::
          ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp :: .tok .lparen ::
            ppSExprItemsAux false T (.tok .comma :: .sp ::
              ppSExprItemsAux false e (.tok .comma :: .sp ::
                ppSExprItemsAux false t (.tok .rparen :: .tok .rbracket :: .sp ::
                  ppSExprItemsAux true B (.sp :: ppSExprItemsAux true a tail)))))
    | .unglue φ e B g =>
        .tok .kwUnglue :: .sp :: .tok .lbracket ::
          ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp ::
            ppSExprItemsAux false e (.tok .rbracket :: .sp ::
              ppSExprItemsAux true B (.sp :: ppSExprItemsAux true g tail)))
    | .emptyRec x C t =>
        .tok .kwEmptyRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppSExprItemsAux false C (.tok .rparen :: .sp :: ppSExprItemsAux true t tail)
    | .boolRec x C t u0 u1 =>
        .tok .kwBoolRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppSExprItemsAux false C (.tok .rparen :: .sp ::
            ppSExprItemsAux true t (.sp :: ppSExprItemsAux true u0 (.sp :: ppSExprItemsAux true u1 tail)))
    | .natRec x C z k r s t =>
        .tok .kwNatRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppSExprItemsAux false C (.tok .rparen :: .sp ::
            ppSExprItemsAux true z (.sp :: .tok .lparen :: .tok (.ident k) :: .sp :: .tok (.ident r) :: .tok .dot :: .sp ::
              ppSExprItemsAux false s (.tok .rparen :: .sp :: ppSExprItemsAux true t tail)))
    | .sumRec x C a u b v t =>
        .tok .kwSumRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppSExprItemsAux false C (.tok .rparen :: .sp ::
            .tok .lparen :: .tok (.ident a) :: .tok .dot :: .sp ::
              ppSExprItemsAux false u (.tok .rparen :: .sp ::
                .tok .lparen :: .tok (.ident b) :: .tok .dot :: .sp ::
                  ppSExprItemsAux false v (.tok .rparen :: .sp :: ppSExprItemsAux true t tail)))
    | .listRec x C z h t r c xs =>
        .tok .kwListRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppSExprItemsAux false C (.tok .rparen :: .sp ::
            ppSExprItemsAux true z (.sp :: .tok .lparen ::
              .tok (.ident h) :: .sp :: .tok (.ident t) :: .sp :: .tok (.ident r) :: .tok .dot :: .sp ::
                ppSExprItemsAux false c (.tok .rparen :: .sp :: ppSExprItemsAux true xs tail)))
    | .s1Rec x C b i l sc =>
        .tok .kwS1Rec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppSExprItemsAux false C (.tok .rparen :: .sp ::
            ppSExprItemsAux true b (.sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
              ppSExprItemsAux false l (.tok .rparen :: .sp :: ppSExprItemsAux true sc tail)))
    | .susp A => .tok .kwSusp :: .sp :: ppSExprItemsAux true A tail
    | .cSusp a => .tok .kwCSusp :: .sp :: ppSExprItemsAux true a tail
    | .north => .tok .kwNorth :: tail
    | .south => .tok .kwSouth :: tail
    | .merid a r => .tok .kwMerid :: .sp :: ppSExprItemsAux true a (.sp :: .tok (ppSDimItem r) :: tail)
    | .suspRec x C nT sT a i m sc =>
        .tok .kwSuspRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppSExprItemsAux false C (.tok .rparen :: .sp ::
            ppSExprItemsAux true nT (.sp :: ppSExprItemsAux true sT (.sp ::
              .tok .lparen :: .tok (.ident a) :: .sp :: .tok (.ident i) :: .tok .dot :: .sp ::
                ppSExprItemsAux false m (.tok .rparen :: .sp :: ppSExprItemsAux true sc tail))))
    | .coeSusp i A r r' b =>
        .tok .kwCoeSusp :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppSExprItemsAux false A (.tok .rparen :: .sp ::
            .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: ppSExprItemsAux true b tail)
    | .trunc A => .tok .kwTrunc :: .sp :: ppSExprItemsAux true A tail
    | .cTrunc a => .tok .kwCTrunc :: .sp :: ppSExprItemsAux true a tail
    | .inTrunc a => .tok .kwInTrunc :: .sp :: ppSExprItemsAux true a tail
    | .squash x y r =>
        .tok .kwSquash :: .sp :: ppSExprItemsAux true x (.sp ::
          ppSExprItemsAux true y (.sp :: .tok (ppSDimItem r) :: tail))
    | .truncRec x C a f sq sc =>
        .tok .kwTruncRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppSExprItemsAux false C (.tok .rparen :: .sp ::
            .tok .lparen :: .tok (.ident a) :: .tok .dot :: .sp ::
              ppSExprItemsAux false f (.tok .rparen :: .sp ::
                ppSExprItemsAux true sq (.sp :: ppSExprItemsAux true sc tail)))
    | .coeTrunc i A r r' b =>
        .tok .kwCoeTrunc :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppSExprItemsAux false A (.tok .rparen :: .sp ::
            .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: ppSExprItemsAux true b tail)
    | .id A a0 a1 =>
        .tok .kwId :: .sp :: ppSExprItemsAux true A (.sp ::
          ppSExprItemsAux true a0 (.sp :: ppSExprItemsAux true a1 tail))
    | .cId a a0 a1 =>
        .tok .kwCId :: .sp :: ppSExprItemsAux true a (.sp ::
          ppSExprItemsAux true a0 (.sp :: ppSExprItemsAux true a1 tail))
    | .idIn φ p =>
        .tok .kwIdIn :: .sp :: .tok .lbracket ::
          ppSCofItemsAux φ (.tok .rbracket :: .sp :: ppSExprItemsAux true p tail)
    | .idRec y p C A a0 d e =>
        .tok .kwIdRec :: .sp :: .tok .lparen :: .tok (.ident y) :: .sp :: .tok (.ident p) :: .tok .dot :: .sp ::
          ppSExprItemsAux false C (.tok .rparen :: .sp ::
            ppSExprItemsAux true A (.sp :: ppSExprItemsAux true a0 (.sp ::
              ppSExprItemsAux true d (.sp :: ppSExprItemsAux true e tail))))
    | .coeId i A a0 a1 r r' b =>
        .tok .kwCoeId :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppSExprItemsAux false A (.tok .comma :: .sp ::
            ppSExprItemsAux false a0 (.tok .comma :: .sp ::
              ppSExprItemsAux false a1 (.tok .rparen :: .sp ::
                .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: ppSExprItemsAux true b tail)))
    | .quot A x y R =>
        .tok .kwQuot :: .sp :: ppSExprItemsAux true A (.sp ::
          .tok .lparen :: .tok (.ident x) :: .sp :: .tok (.ident y) :: .tok .dot :: .sp ::
            ppSExprItemsAux false R (.tok .rparen :: tail))
    | .cQuot a x y r =>
        .tok .kwCQuot :: .sp :: ppSExprItemsAux true a (.sp ::
          .tok .lparen :: .tok (.ident x) :: .sp :: .tok (.ident y) :: .tok .dot :: .sp ::
            ppSExprItemsAux false r (.tok .rparen :: tail))
    | .quotIn a => .tok .kwQuotIn :: .sp :: ppSExprItemsAux true a tail
    | .quotEq a0 a1 rel r =>
        .tok .kwQuotEq :: .sp :: ppSExprItemsAux true a0 (.sp ::
          ppSExprItemsAux true a1 (.sp :: ppSExprItemsAux true rel (.sp :: .tok (ppSDimItem r) :: tail)))
    | .quotTrunc x y p q r s =>
        .tok .kwQuotTrunc :: .sp :: ppSExprItemsAux true x (.sp ::
          ppSExprItemsAux true y (.sp :: ppSExprItemsAux true p (.sp ::
            ppSExprItemsAux true q (.sp :: .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem s) :: tail))))
    | .quotRec x C a f eq tr sc =>
        .tok .kwQuotRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppSExprItemsAux false C (.tok .rparen :: .sp ::
            .tok .lparen :: .tok (.ident a) :: .tok .dot :: .sp ::
              ppSExprItemsAux false f (.tok .rparen :: .sp ::
                ppSExprItemsAux true eq (.sp :: ppSExprItemsAux true tr (.sp :: ppSExprItemsAux true sc tail))))
    | .coeQuot i A x y R r r' b =>
        .tok .kwCoeQuot :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppSExprItemsAux false A (.tok .comma :: .sp ::
            .tok .lparen :: .tok (.ident x) :: .sp :: .tok (.ident y) :: .tok .dot :: .sp ::
              ppSExprItemsAux false R (.tok .rparen :: .tok .rparen :: .sp ::
                .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: ppSExprItemsAux true b tail))
    | .pushout A B C f g =>
        .tok .kwPushout :: .sp :: ppSExprItemsAux true A (.sp ::
          ppSExprItemsAux true B (.sp :: ppSExprItemsAux true C (.sp ::
            ppSExprItemsAux true f (.sp :: ppSExprItemsAux true g tail))))
    | .cPushout a b c f g =>
        .tok .kwCPushout :: .sp :: ppSExprItemsAux true a (.sp ::
          ppSExprItemsAux true b (.sp :: ppSExprItemsAux true c (.sp ::
            ppSExprItemsAux true f (.sp :: ppSExprItemsAux true g tail))))
    | .inlP a => .tok .kwInlP :: .sp :: ppSExprItemsAux true a tail
    | .inrP b => .tok .kwInrP :: .sp :: ppSExprItemsAux true b tail
    | .glueP f g c r =>
        .tok .kwGlueP :: .sp :: ppSExprItemsAux true f (.sp ::
          ppSExprItemsAux true g (.sp :: ppSExprItemsAux true c (.sp :: .tok (ppSDimItem r) :: tail)))
    | .pushoutRec x M a fl b fr c i fg sc =>
        .tok .kwPushoutRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppSExprItemsAux false M (.tok .rparen :: .sp ::
            .tok .lparen :: .tok (.ident a) :: .tok .dot :: .sp ::
              ppSExprItemsAux false fl (.tok .rparen :: .sp ::
                .tok .lparen :: .tok (.ident b) :: .tok .dot :: .sp ::
                  ppSExprItemsAux false fr (.tok .rparen :: .sp ::
                    .tok .lparen :: .tok (.ident c) :: .sp :: .tok (.ident i) :: .tok .dot :: .sp ::
                      ppSExprItemsAux false fg (.tok .rparen :: .sp :: ppSExprItemsAux true sc tail))))
    | .coePushout i A B C f g r r' b =>
        .tok .kwCoePushout :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppSExprItemsAux false A (.tok .comma :: .sp ::
            ppSExprItemsAux false B (.tok .comma :: .sp ::
              ppSExprItemsAux false C (.tok .comma :: .sp ::
                ppSExprItemsAux false f (.tok .comma :: .sp ::
                  ppSExprItemsAux false g (.tok .rparen :: .sp ::
                    .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: ppSExprItemsAux true b tail)))))
  if needParen then .tok .lparen :: body else body

def declKindTok : SDeclKind → TokKind
  | .defDecl => .kwDef
  | .opaqueDecl => .kwOpaque
  | .theoremDecl => .kwTheorem
  | .axiomDecl => .kwAxiom

def ppSDeclItemsAux (d : SDecl) (acc : List V1EmitItem) : List V1EmitItem :=
  let bodyTail : List V1EmitItem :=
    match d.body with
    | none => acc
    | some b => .sp :: .tok .colonEq :: .nlIndent :: ppSExprItemsAux false b acc
  .tok (declKindTok d.kind) :: .sp :: .tok (.ident d.name) ::
    ppSLvlParamsItemsAux d.levelParams (.sp :: .tok .colon :: .sp :: ppSExprItemsAux false d.ty bodyTail)

def ppSDeclsItemsAux : List SDecl → List V1EmitItem → List V1EmitItem
  | [], acc => acc
  | [d], acc => ppSDeclItemsAux d acc
  | d :: d2 :: ds, acc => ppSDeclItemsAux d (.nl2 :: ppSDeclsItemsAux (d2 :: ds) acc)

def ppSImportsItemsAux : List (Span × ModName) → List V1EmitItem → List V1EmitItem
  | [], acc => acc
  | (_, imp) :: imps, acc =>
      .tok .kwImport :: .sp :: ppModNameItemsAux imp (.nl :: ppSImportsItemsAux imps acc)

def prettySModuleItems (m : SModule) : List V1EmitItem :=
  let afterImps : List V1EmitItem :=
    ppSDeclsItemsAux m.decls [.nl]
  let impsAndDecls : List V1EmitItem :=
    if m.imports.isEmpty then afterImps
    else ppSImportsItemsAux m.imports (.nl :: afterImps)
  .tok .kwModule :: .sp :: ppModNameItemsAux m.name (.nl2 :: impsAndDecls)

/-- Render an `SModule` directly to `List Char` (zero `String.toList`, strictly constructive). -/
def prettySModuleChars (m : SModule) : List Char :=
  renderEmitItems (prettySModuleItems m)

/-! ## 4. Public `String` Entry Points (Byte-for-Byte Identical to Legacy `PrettyV1`) -/

def ppName (n : Name) : String := String.ofList n

def ppModName (m : ModName) : String :=
  String.ofList (renderEmitItems (ppModNameItemsAux m []))

def ppSDim (r : SDim) : String :=
  String.ofList (tokToChars (ppSDimItem r))

def ppSLvlCore (wrap : Bool) (l : SLvl) : String :=
  String.ofList (renderEmitItems (ppSLvlItemsAux wrap l []))

def ppSLvlAtom (l : SLvl) : String := ppSLvlCore true l
def ppSLvlExpr (l : SLvl) : String := ppSLvlCore false l

def ppSLvlInst (ls : List SLvl) : String :=
  String.ofList (renderEmitItems (ppSLvlInstItemsAux ls []))

def ppSLvlParams (ps : List Name) : String :=
  String.ofList (renderEmitItems (ppSLvlParamsItemsAux ps []))

def ppSCof (φ : SCof) : String :=
  String.ofList (renderEmitItems (ppSCofItemsAux φ []))

def ppSExprCore (wrap : Bool) (e : SExpr) : String :=
  String.ofList (renderEmitItems (ppSExprItemsAux wrap e []))

def prettySExpr (e : SExpr) : String := ppSExprCore false e

def prettySDecl (d : SDecl) : String :=
  String.ofList (renderEmitItems (ppSDeclItemsAux d []))

def prettySModule (m : SModule) : String :=
  String.ofList (prettySModuleChars m)

/-- `prettySModule m`, refused when `PrettyWf m` is false: the text would show a
    reader something other than `m`. -/
def prettySModuleChecked (m : SModule) : Except String String :=
  if PrettyWf m then .ok (prettySModule m)
  else .error s!"module '{ppModName m.name}' cannot be printed faithfully: a name in it is not an identifier, or a declaration's body does not fit its kind"

def prettySModules (mods : List SModule) : String :=
  String.intercalate "\n" (mods.map prettySModule)

end Feijoa.Frontend.V2
