import Feijoa.Frontend.Surface.ElabIR.Emit

/-!
# Canonical Core Pretty-Printer (`Feijoa.Frontend.Surface.PrettyCore`)

Renders an elaborated core `CoreModule` as text for a reader (`feijoa check --emit-core`), and core
expressions for goals and diagnostics. Feijoa does not read this text back.

Core has numbers for variables (ADR-31). `CoreDecl.named` gives them names, and a module is printed only
if the names, read back, give the same core (`prettyCoreModuleChecked_named`).

Internally factors through pure `List Char` and `CoreEmitItem` (`TokKind` + ASCII whitespace)
using linear-time difference-list accumulators (`0` `String.toList`, `0` `Classical.choice`,
ADR-05). That the text shows the module it was printed from is tested, not proved:
`FeijoaTests/Surface/Recent.lean` reads printed modules back with the test-only reader
`FeijoaTests/CoreText.lean` and compares them up to source positions.
-/

namespace Feijoa.Frontend.Surface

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

/-- `true` iff `n` lexes as a single `TokKind.ident n` token in core (non-empty `[A-Za-z_][A-Za-z0-9_]*`
    and not a core reserved keyword). -/
def validCoreName : Name → Bool
  | [] => false
  | c :: cs =>
      isIdentStart c && cs.all isIdentCont && decide (keywordOrIdent (c :: cs) = .ident (c :: cs))

/-- `true` iff `m` is a non-empty dotted path of valid core identifier segments. -/
def validCoreModName : ModName → Bool
  | [] => false
  | s :: ss => validCoreName s && ss.all validCoreName

def prettySLvlWf : SLvl → Bool
  | .nat _ => true
  | .var x => validCoreName x
  | .succ l => prettySLvlWf l
  | .lmax a b => prettySLvlWf a && prettySLvlWf b

def prettySDimWf : SDim → Bool
  | .zero | .one => true
  | .var x => validCoreName x

def prettySCofWf : SCof → Bool
  | .eq r s => prettySDimWf r && prettySDimWf s
  | .or a b | .and a b => prettySCofWf a && prettySCofWf b
  | .all i a => validCoreName i && prettySCofWf a

def prettyCoreExprWf : CoreExpr → Bool
  | .empty | .unit | .bool | .nat | .s1 | .tt | .true | .false | .zero | .natLit _
  | .nil | .base | .abort => true
  | .u l | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => prettySLvlWf l
  | .cU l j => prettySLvlWf l && prettySLvlWf j
  | .var x ls => validCoreName x && ls.all prettySLvlWf
  | .qvar m x ls => validCoreModName m && validCoreName x && ls.all prettySLvlWf
  | .el a | .lift a | .list a | .cList a | .succ a | .inl a | .inr a | .fst a | .snd a
  | .trunc a | .cTrunc a | .inTrunc a | .quotIn a | .inlP a | .inrP a =>
      prettyCoreExprWf a
  | .sum a b | .cSum a b | .cons a b | .app a b | .pair a b | .ann a b =>
      prettyCoreExprWf a && prettyCoreExprWf b
  | .loop r => prettySDimWf r
  | .papp a r => prettyCoreExprWf a && prettySDimWf r
  | .squash x y r => prettyCoreExprWf x && prettyCoreExprWf y && prettySDimWf r
  | .pi x a b | .sigma x a b | .cPi x a b | .cSigma x a b | .lam x a b | .emptyRec x a b =>
      validCoreName x && prettyCoreExprWf a && prettyCoreExprWf b
  | .plam i b => validCoreName i && prettyCoreExprWf b
  | .pathP i a a0 a1 | .cPathP i a a0 a1 =>
      validCoreName i && prettyCoreExprWf a && prettyCoreExprWf a0 && prettyCoreExprWf a1
  | .id a a0 a1 | .cId a a0 a1 =>
      prettyCoreExprWf a && prettyCoreExprWf a0 && prettyCoreExprWf a1
  | .idIn φ p => prettySCofWf φ && prettyCoreExprWf p
  | .glue φ T e B | .cGlue φ T e B =>
      prettySCofWf φ && prettyCoreExprWf T && prettyCoreExprWf e && prettyCoreExprWf B
  | .glueTm φ T e t B a =>
      prettySCofWf φ && prettyCoreExprWf T && prettyCoreExprWf e && prettyCoreExprWf t &&
      prettyCoreExprWf B && prettyCoreExprWf a
  | .unglue φ e B g =>
      prettySCofWf φ && prettyCoreExprWf e && prettyCoreExprWf B && prettyCoreExprWf g
  | .split φ t ψ u =>
      prettySCofWf φ && prettyCoreExprWf t && prettySCofWf ψ && prettyCoreExprWf u
  | .com i A r r' φ j t b =>
      validCoreName i && prettyCoreExprWf A && prettySDimWf r && prettySDimWf r' &&
      prettySCofWf φ && validCoreName j && prettyCoreExprWf t && prettyCoreExprWf b
  | .fhcom A r r' φ j t b | .hcom A r r' φ j t b =>
      prettyCoreExprWf A && prettySDimWf r && prettySDimWf r' &&
      prettySCofWf φ && validCoreName j && prettyCoreExprWf t && prettyCoreExprWf b
  | .coe i A r r' b | .coeTrunc i A r r' b =>
      validCoreName i && prettyCoreExprWf A && prettySDimWf r && prettySDimWf r' && prettyCoreExprWf b
  | .coeId i A a0 a1 r r' b =>
      validCoreName i && prettyCoreExprWf A && prettyCoreExprWf a0 && prettyCoreExprWf a1 &&
      prettySDimWf r && prettySDimWf r' && prettyCoreExprWf b
  | .quot A x y R | .cQuot A x y R =>
      prettyCoreExprWf A && validCoreName x && validCoreName y && prettyCoreExprWf R
  | .quotEq a0 a1 rel r =>
      prettyCoreExprWf a0 && prettyCoreExprWf a1 && prettyCoreExprWf rel && prettySDimWf r
  | .quotTrunc x y p q r s =>
      prettyCoreExprWf x && prettyCoreExprWf y && prettyCoreExprWf p && prettyCoreExprWf q &&
      prettySDimWf r && prettySDimWf s
  | .coeQuot i A x y R r r' b =>
      validCoreName i && prettyCoreExprWf A && validCoreName x && validCoreName y && prettyCoreExprWf R &&
      prettySDimWf r && prettySDimWf r' && prettyCoreExprWf b
  | .pushout A B C f g | .cPushout A B C f g =>
      prettyCoreExprWf A && prettyCoreExprWf B && prettyCoreExprWf C && prettyCoreExprWf f && prettyCoreExprWf g
  | .glueP f g c r =>
      prettyCoreExprWf f && prettyCoreExprWf g && prettyCoreExprWf c && prettySDimWf r
  | .coePushout i A B C f g r r' b =>
      validCoreName i && prettyCoreExprWf A && prettyCoreExprWf B && prettyCoreExprWf C &&
      prettyCoreExprWf f && prettyCoreExprWf g && prettySDimWf r && prettySDimWf r' && prettyCoreExprWf b
  | .boolRec x C t u0 u1 =>
      validCoreName x && prettyCoreExprWf C && prettyCoreExprWf t && prettyCoreExprWf u0 && prettyCoreExprWf u1
  | .natRec x C z k r s t =>
      validCoreName x && prettyCoreExprWf C && prettyCoreExprWf z &&
      validCoreName k && validCoreName r && prettyCoreExprWf s && prettyCoreExprWf t
  | .sumRec x C a u b v t =>
      validCoreName x && prettyCoreExprWf C && validCoreName a && prettyCoreExprWf u &&
      validCoreName b && prettyCoreExprWf v && prettyCoreExprWf t
  | .listRec x C z h t r c xs =>
      validCoreName x && prettyCoreExprWf C && prettyCoreExprWf z &&
      validCoreName h && validCoreName t && validCoreName r && prettyCoreExprWf c && prettyCoreExprWf xs
  | .s1Rec x C b i l sc =>
      validCoreName x && prettyCoreExprWf C && prettyCoreExprWf b &&
      validCoreName i && prettyCoreExprWf l && prettyCoreExprWf sc
  | .truncRec x C a f sq sc =>
      validCoreName x && prettyCoreExprWf C && validCoreName a && prettyCoreExprWf f &&
      prettyCoreExprWf sq && prettyCoreExprWf sc
  | .idRec y p C A a0 d e =>
      validCoreName y && validCoreName p && prettyCoreExprWf C && prettyCoreExprWf A &&
      prettyCoreExprWf a0 && prettyCoreExprWf d && prettyCoreExprWf e
  | .quotRec x C a f eq tr sc =>
      validCoreName x && prettyCoreExprWf C && validCoreName a && prettyCoreExprWf f &&
      prettyCoreExprWf eq && prettyCoreExprWf tr && prettyCoreExprWf sc
  | .pushoutRec x M a fl b fr c i fg sc =>
      validCoreName x && prettyCoreExprWf M && validCoreName a && prettyCoreExprWf fl &&
      validCoreName b && prettyCoreExprWf fr && validCoreName c && validCoreName i &&
      prettyCoreExprWf fg && prettyCoreExprWf sc

/-- A declaration of core with names for its variables, as a reader sees it. -/
structure NamedDecl where
  kind : SDeclKind
  name : Name
  levelParams : List Name
  ty : CoreExpr
  body : Option CoreExpr

/-- A closed term of core with names. -/
def ETm.named (t : ETm) : CoreExpr := t.show (·.toText) [] []

def _root_.Feijoa.Frontend.CoreDecl.named (d : CoreDecl) : NamedDecl :=
  { kind := d.kind, name := d.name, levelParams := d.levelParams, ty := d.ty.named, body := d.body.map (·.named) }

/-- The names in `t.named`, read as core's names were read before it had numbers, give `t` back. Only the
    names of binders may differ. -/
def ETm.namedReadsBack (t : ETm) : Bool := (coreExprToETm [] [] t.named).any (·.same false t)

def prettyNamedDeclWf (d : NamedDecl) : Bool :=
  validCoreName d.name && d.levelParams.all validCoreName && prettyCoreExprWf d.ty &&
  match d.kind, d.body with
  | .axiomDecl, none => true
  | .defDecl, some b | .opaqueDecl, some b | .theoremDecl, some b => prettyCoreExprWf b
  | _, _ => false

/-- Whether `m` can be printed faithfully: every name in it is one identifier token, every declaration
    has a body exactly when its kind calls for one, and the names given to variables read back as the
    same core. `prettyCoreModuleChecked` refuses the rest. -/
def PrettyWf (m : CoreModule) : Bool :=
  validCoreModName m.name &&
  m.imports.all (fun p => validCoreModName p.2) &&
  m.decls.all fun d => prettyNamedDeclWf d.named && d.ty.namedReadsBack && d.body.all (·.namedReadsBack)

/-! ## 2. Token-Factored Layout IR (`CoreEmitItem`) & Linear `List Char` Rendering -/

/-- Canonical core layout item: either a lexical `TokKind` or pure ASCII whitespace. -/
inductive CoreEmitItem where
  | tok (k : TokKind)
  | sp
  | nl
  | nl2
  | nlIndent
  deriving DecidableEq, Repr

/-- Render a core `TokKind` to its exact canonical `List Char` (zero `String.toList`). -/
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

def itemToChars : CoreEmitItem → List Char
  | .tok k => tokToChars k
  | .sp => [' ']
  | .nl => ['\n']
  | .nl2 => ['\n', '\n']
  | .nlIndent => ['\n', ' ', ' ']

def renderEmitItemsAux : List CoreEmitItem → List Char → List Char
  | [], acc => acc
  | it :: rest, acc => itemToChars it ++ renderEmitItemsAux rest acc

def renderEmitItems (items : List CoreEmitItem) : List Char :=
  renderEmitItemsAux items []

/-! ## 3. Difference-List `CoreEmitItem` Builders for `CoreModule` -/

def ppModNameItemsAux : ModName → List CoreEmitItem → List CoreEmitItem
  | [], acc => acc
  | [x], acc => .tok (.ident x) :: acc
  | x :: xs, acc => .tok (.ident x) :: .tok .dot :: ppModNameItemsAux xs acc

def ppSDimItem : SDim → TokKind
  | .zero => .natLit 0
  | .one => .natLit 1
  | .var x => .ident x

def ppSLvlItemsAux (wrap : Bool) : SLvl → List CoreEmitItem → List CoreEmitItem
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

def ppSLvlListRestItemsAux : List SLvl → List CoreEmitItem → List CoreEmitItem
  | [], acc => .tok .rbrace :: acc
  | l :: ls, acc => .tok .comma :: .sp :: ppSLvlItemsAux false l (ppSLvlListRestItemsAux ls acc)

def ppSLvlInstItemsAux : List SLvl → List CoreEmitItem → List CoreEmitItem
  | [], acc => acc
  | l :: ls, acc => .tok .dotLBrace :: ppSLvlItemsAux false l (ppSLvlListRestItemsAux ls acc)

def ppSLvlParamsRestItemsAux : List Name → List CoreEmitItem → List CoreEmitItem
  | [], acc => .tok .rbrace :: acc
  | p :: ps, acc => .tok .comma :: .sp :: .tok (.ident p) :: ppSLvlParamsRestItemsAux ps acc

def ppSLvlParamsItemsAux : List Name → List CoreEmitItem → List CoreEmitItem
  | [], acc => acc
  | p :: ps, acc => .tok .dotLBrace :: .tok (.ident p) :: ppSLvlParamsRestItemsAux ps acc

def ppSCofItemsAux : SCof → List CoreEmitItem → List CoreEmitItem
  | .eq r s, acc =>
      .tok (ppSDimItem r) :: .sp :: .tok .eqSign :: .sp :: .tok (ppSDimItem s) :: acc
  | .or a b, acc =>
      .tok .lparen :: ppSCofItemsAux a (.sp :: .tok .orOp :: .sp :: ppSCofItemsAux b (.tok .rparen :: acc))
  | .and a b, acc =>
      .tok .lparen :: ppSCofItemsAux a (.sp :: .tok .andOp :: .sp :: ppSCofItemsAux b (.tok .rparen :: acc))
  | .all i a, acc =>
      .tok .lparen :: .tok .kwForall :: .sp :: .tok (.ident i) :: .tok .dot :: .sp ::
        ppSCofItemsAux a (.tok .rparen :: acc)

/-- Check whether an `CoreExpr` prints as a bare core atom without outer parentheses. -/
def isBareCoreAtom : CoreExpr → Bool
  | .empty | .unit | .bool | .nat | .s1 | .tt | .true | .false | .zero | .natLit _
  | .nil | .base | .abort | .var _ _ | .qvar _ _ _ | .pair _ _ | .ann _ _ => true
  | _ => false

def isApp : CoreExpr → Bool
  | .app _ _ => true
  | _ => false

/-- What needs no parentheses in the text for a reader, beyond `isBareCoreAtom`: a code that is shown as
    the name of its type. `El` and `lift` are left out there, and what is under them decides. -/
def isReaderAtom : CoreExpr → Bool
  | .el _ | .lift _ | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cS1 _ => true
  | _ => false

/-- What can stand beside `=`, `->` and `*` without parentheses in the text for a reader. -/
def isReaderOperand : CoreExpr → Bool
  | .el a | .lift a => isReaderOperand a
  | .app _ _ | .succ _ | .inl _ | .inr _ | .cons _ _ | .fst _ | .snd _ | .inTrunc _ | .quotIn _
  | .u _ | .cU _ _ | .list _ | .cList _ | .sum _ _ | .cSum _ _ | .trunc _ | .cTrunc _ => true
  | e => isBareCoreAtom e || isReaderAtom e

/-- Whether an end of a path shows what its type is. `nil` and `inl zero` are ends of many paths. -/
def showsType : CoreExpr → Bool
  | .nil => false
  | .inl _ | .inr _ | .inlP _ | .inrP _ | .quotIn _ => false
  | .inTrunc a | .plam _ a | .lam _ _ a => showsType a
  | .cons a b => showsType a || showsType b
  | .pair a b => showsType a && showsType b
  | _ => true

def isUniverse : CoreExpr → Bool
  | .u _ | .cU _ _ => true
  | .el a | .lift a => isUniverse a
  | _ => false

/-- For whom a term is printed: `core` is canonical core. `reader` is the text of messages and goals, with
    the type of the ends in each `a =[A] b` if `ends` is set, and otherwise only where the ends don't
    show it. -/
inductive PpFor where
  | core
  | reader (ends : Bool)

def PpFor.short : PpFor → Bool
  | .core => false
  | .reader _ => true

/-- Whether `a0 = a1` is printed with the type `A` of its ends. For a path between types that type is a
    universe, whose level is worth showing. -/
def PpFor.showsEnds (rd : PpFor) (A a0 a1 : CoreExpr) : Bool :=
  match rd with
  | .reader false => isUniverse A || !(showsType a0 || showsType a1)
  | _ => true

/-- Structurally recursive difference-list core expression item builder. `rd` says for whom:
    canonical core, or the text of a message or a goal (`prettyForReader`). -/
def ppCoreExprItemsAux (rd : PpFor) (wrap : Bool) (e : CoreExpr) (acc : List CoreEmitItem) : List CoreEmitItem :=
  let needParen := wrap && !isBareCoreAtom e && !(rd.short && isReaderAtom e)
  let tail := if needParen then .tok .rparen :: acc else acc
  let body : List CoreEmitItem :=
    match e with
    | .empty => .tok .kwEmpty :: tail
    | .unit => .tok .kwUnit :: tail
    | .bool => .tok .kwBool :: tail
    | .nat => .tok .kwNat :: tail
    | .s1 => .tok .kwS1 :: tail
    | .u l => .tok .kwU :: .sp :: ppSLvlItemsAux true l tail
    | .el a => if rd.short then ppCoreExprItemsAux rd wrap a acc else .tok .kwEl :: .sp :: ppCoreExprItemsAux rd true a tail
    | .lift a => if rd.short then ppCoreExprItemsAux rd wrap a acc else .tok .kwLift :: .sp :: ppCoreExprItemsAux rd true a tail
    | .sum A B => .tok .kwSum :: .sp :: ppCoreExprItemsAux rd true A (.sp :: ppCoreExprItemsAux rd true B tail)
    | .list A => .tok .kwList :: .sp :: ppCoreExprItemsAux rd true A tail
    | .pi x A B =>
        if rd.short && nameEq x wildcardName then
          ppCoreExprItemsAux rd (!isReaderOperand A) A (.sp :: .tok .arrow :: .sp :: ppCoreExprItemsAux rd false B tail)
        else
          .tok .kwPi :: .sp :: .tok .lparen :: .tok (.ident x) :: .sp :: .tok .colon :: .sp ::
            ppCoreExprItemsAux rd false A (.tok .rparen :: .sp :: .tok .arrow :: .sp :: ppCoreExprItemsAux rd false B tail)
    | .sigma x A B =>
        if rd.short && nameEq x wildcardName then
          ppCoreExprItemsAux rd (!isReaderOperand A) A (.sp :: .tok .star :: .sp :: ppCoreExprItemsAux rd (!isReaderOperand B) B tail)
        else
          .tok .kwSigma :: .sp :: .tok .lparen :: .tok (.ident x) :: .sp :: .tok .colon :: .sp ::
            ppCoreExprItemsAux rd false A (.tok .rparen :: .sp :: .tok .star :: .sp :: ppCoreExprItemsAux rd false B tail)
    | .pathP i A a0 a1 =>
        if rd.short && nameEq i wildcardName then
          let rhs := .sp :: ppCoreExprItemsAux rd (!isReaderOperand a1) a1 tail
          ppCoreExprItemsAux rd (!isReaderOperand a0) a0 (.sp :: .tok .eqSign ::
            if rd.showsEnds A a0 a1 then .tok .lbracket :: ppCoreExprItemsAux rd false A (.tok .rbracket :: rhs) else rhs)
        else
          .tok .kwPathP :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
            ppCoreExprItemsAux rd false A (.tok .rparen :: .sp ::
              ppCoreExprItemsAux rd true a0 (.sp :: ppCoreExprItemsAux rd true a1 tail))
    | .glue φ T e B =>
        .tok .kwGlue :: .sp :: .tok .lbracket ::
          ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp :: .tok .lparen ::
            ppCoreExprItemsAux rd false T (.tok .comma :: .sp ::
              ppCoreExprItemsAux rd false e (.tok .rparen :: .tok .rbracket :: .sp ::
                ppCoreExprItemsAux rd true B tail)))
    | .cEmpty l => if rd.short then .tok .kwEmpty :: tail else .tok .kwCEmpty :: .sp :: ppSLvlItemsAux true l tail
    | .cUnit l => if rd.short then .tok .kwUnit :: tail else .tok .kwCUnit :: .sp :: ppSLvlItemsAux true l tail
    | .cBool l => if rd.short then .tok .kwBool :: tail else .tok .kwCBool :: .sp :: ppSLvlItemsAux true l tail
    | .cNat l => if rd.short then .tok .kwNat :: tail else .tok .kwCNat :: .sp :: ppSLvlItemsAux true l tail
    | .cS1 l => if rd.short then .tok .kwS1 :: tail else .tok .kwCS1 :: .sp :: ppSLvlItemsAux true l tail
    | .cU l j => if rd.short then .tok .kwU :: .sp :: ppSLvlItemsAux true j tail else .tok .kwCU :: .sp :: ppSLvlItemsAux true l (.sp :: ppSLvlItemsAux true j tail)
    | .cSum a b => .tok (if rd.short then .kwSum else .kwCSum) :: .sp :: ppCoreExprItemsAux rd true a (.sp :: ppCoreExprItemsAux rd true b tail)
    | .cList a => .tok (if rd.short then .kwList else .kwCList) :: .sp :: ppCoreExprItemsAux rd true a tail
    | .cPi x a b =>
        if rd.short && nameEq x wildcardName then
          ppCoreExprItemsAux rd (!isReaderOperand a) a (.sp :: .tok .arrow :: .sp :: ppCoreExprItemsAux rd false b tail)
        else
          .tok (if rd.short then .kwPi else .kwCPi) :: .sp :: .tok .lparen :: .tok (.ident x) :: .sp :: .tok .colon :: .sp ::
            ppCoreExprItemsAux rd false a (.tok .rparen :: .sp :: .tok .arrow :: .sp :: ppCoreExprItemsAux rd false b tail)
    | .cSigma x a b =>
        if rd.short && nameEq x wildcardName then
          ppCoreExprItemsAux rd (!isReaderOperand a) a (.sp :: .tok .star :: .sp :: ppCoreExprItemsAux rd (!isReaderOperand b) b tail)
        else
          .tok (if rd.short then .kwSigma else .kwCSigma) :: .sp :: .tok .lparen :: .tok (.ident x) :: .sp :: .tok .colon :: .sp ::
            ppCoreExprItemsAux rd false a (.tok .rparen :: .sp :: .tok .star :: .sp :: ppCoreExprItemsAux rd false b tail)
    | .cPathP i a a0 a1 =>
        if rd.short && nameEq i wildcardName then
          let rhs := .sp :: ppCoreExprItemsAux rd (!isReaderOperand a1) a1 tail
          ppCoreExprItemsAux rd (!isReaderOperand a0) a0 (.sp :: .tok .eqSign ::
            if rd.showsEnds a a0 a1 then .tok .lbracket :: ppCoreExprItemsAux rd false a (.tok .rbracket :: rhs) else rhs)
        else
          .tok (if rd.short then .kwPathP else .kwCPathP) :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
            ppCoreExprItemsAux rd false a (.tok .rparen :: .sp ::
              ppCoreExprItemsAux rd true a0 (.sp :: ppCoreExprItemsAux rd true a1 tail))
    | .cGlue φ t e b =>
        .tok (if rd.short then .kwGlue else .kwCGlue) :: .sp :: .tok .lbracket ::
          ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp :: .tok .lparen ::
            ppCoreExprItemsAux rd false t (.tok .comma :: .sp ::
              ppCoreExprItemsAux rd false e (.tok .rparen :: .tok .rbracket :: .sp ::
                ppCoreExprItemsAux rd true b tail)))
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
    | .succ t => .tok .kwSucc :: .sp :: ppCoreExprItemsAux rd true t tail
    | .inl t => .tok .kwInl :: .sp :: ppCoreExprItemsAux rd true t tail
    | .inr t => .tok .kwInr :: .sp :: ppCoreExprItemsAux rd true t tail
    | .cons h t => .tok .kwCons :: .sp :: ppCoreExprItemsAux rd true h (.sp :: ppCoreExprItemsAux rd true t tail)
    | .loop r => .tok .kwLoop :: .sp :: .tok (ppSDimItem r) :: tail
    | .lam x A b =>
        .tok .kwFun :: .sp :: .tok .lparen :: .tok (.ident x) :: .sp :: .tok .colon :: .sp ::
          ppCoreExprItemsAux rd false A (.tok .rparen :: .sp :: .tok .fatArrow :: .sp :: ppCoreExprItemsAux rd false b tail)
    | .app f u => ppCoreExprItemsAux rd (!(rd.short && isApp f)) f (.sp :: ppCoreExprItemsAux rd true u tail)
    | .pair a b =>
        .tok .lparen :: ppCoreExprItemsAux rd false a (.tok .comma :: .sp :: ppCoreExprItemsAux rd false b (.tok .rparen :: tail))
    | .fst p => .tok .kwFst :: .sp :: ppCoreExprItemsAux rd true p tail
    | .snd p => .tok .kwSnd :: .sp :: ppCoreExprItemsAux rd true p tail
    | .plam i t => .tok .lt :: .tok (.ident i) :: .tok .gt :: .sp :: ppCoreExprItemsAux rd false t tail
    | .papp p r => ppCoreExprItemsAux rd true p (.sp :: .tok .atSign :: .sp :: .tok (ppSDimItem r) :: tail)
    | .ann t A =>
        .tok .lparen :: ppCoreExprItemsAux rd false t (.sp :: .tok .colon :: .sp :: ppCoreExprItemsAux rd false A (.tok .rparen :: tail))
    | .split φ t ψ u =>
        .tok .kwSplit :: .sp :: .tok .lbracket ::
          ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp ::
            ppCoreExprItemsAux rd false t (.sp :: .tok .pipe :: .sp ::
              ppSCofItemsAux ψ (.sp :: .tok .arrow :: .sp ::
                ppCoreExprItemsAux rd false u (.tok .rbracket :: tail))))
    | .com i A r r' φ j t b =>
        .tok .kwCom :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false A (.tok .rparen :: .sp ::
            .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: .tok .lbracket ::
              ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp :: .tok (.ident j) :: .tok .dot :: .sp ::
                ppCoreExprItemsAux rd false t (.tok .rbracket :: .sp :: ppCoreExprItemsAux rd true b tail)))
    | .fhcom A r r' φ j t b =>
        .tok .kwFhcom :: .sp :: ppCoreExprItemsAux rd true A (.sp ::
          .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: .tok .lbracket ::
            ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp :: .tok (.ident j) :: .tok .dot :: .sp ::
              ppCoreExprItemsAux rd false t (.tok .rbracket :: .sp :: ppCoreExprItemsAux rd true b tail)))
    | .coe i A r r' b =>
        .tok .kwCoe :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false A (.tok .rparen :: .sp ::
            .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: ppCoreExprItemsAux rd true b tail)
    | .hcom A r r' φ j t b =>
        .tok .kwHcom :: .sp :: ppCoreExprItemsAux rd true A (.sp ::
          .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: .tok .lbracket ::
            ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp :: .tok (.ident j) :: .tok .dot :: .sp ::
              ppCoreExprItemsAux rd false t (.tok .rbracket :: .sp :: ppCoreExprItemsAux rd true b tail)))
    | .glueTm φ T e t B a =>
        .tok .kwGlueTm :: .sp :: .tok .lbracket ::
          ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp :: .tok .lparen ::
            ppCoreExprItemsAux rd false T (.tok .comma :: .sp ::
              ppCoreExprItemsAux rd false e (.tok .comma :: .sp ::
                ppCoreExprItemsAux rd false t (.tok .rparen :: .tok .rbracket :: .sp ::
                  ppCoreExprItemsAux rd true B (.sp :: ppCoreExprItemsAux rd true a tail)))))
    | .unglue φ e B g =>
        .tok .kwUnglue :: .sp :: .tok .lbracket ::
          ppSCofItemsAux φ (.sp :: .tok .arrow :: .sp ::
            ppCoreExprItemsAux rd false e (.tok .rbracket :: .sp ::
              ppCoreExprItemsAux rd true B (.sp :: ppCoreExprItemsAux rd true g tail)))
    | .emptyRec x C t =>
        .tok .kwEmptyRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false C (.tok .rparen :: .sp :: ppCoreExprItemsAux rd true t tail)
    | .boolRec x C t u0 u1 =>
        .tok .kwBoolRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false C (.tok .rparen :: .sp ::
            ppCoreExprItemsAux rd true t (.sp :: ppCoreExprItemsAux rd true u0 (.sp :: ppCoreExprItemsAux rd true u1 tail)))
    | .natRec x C z k r s t =>
        .tok .kwNatRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false C (.tok .rparen :: .sp ::
            ppCoreExprItemsAux rd true z (.sp :: .tok .lparen :: .tok (.ident k) :: .sp :: .tok (.ident r) :: .tok .dot :: .sp ::
              ppCoreExprItemsAux rd false s (.tok .rparen :: .sp :: ppCoreExprItemsAux rd true t tail)))
    | .sumRec x C a u b v t =>
        .tok .kwSumRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false C (.tok .rparen :: .sp ::
            .tok .lparen :: .tok (.ident a) :: .tok .dot :: .sp ::
              ppCoreExprItemsAux rd false u (.tok .rparen :: .sp ::
                .tok .lparen :: .tok (.ident b) :: .tok .dot :: .sp ::
                  ppCoreExprItemsAux rd false v (.tok .rparen :: .sp :: ppCoreExprItemsAux rd true t tail)))
    | .listRec x C z h t r c xs =>
        .tok .kwListRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false C (.tok .rparen :: .sp ::
            ppCoreExprItemsAux rd true z (.sp :: .tok .lparen ::
              .tok (.ident h) :: .sp :: .tok (.ident t) :: .sp :: .tok (.ident r) :: .tok .dot :: .sp ::
                ppCoreExprItemsAux rd false c (.tok .rparen :: .sp :: ppCoreExprItemsAux rd true xs tail)))
    | .s1Rec x C b i l sc =>
        .tok .kwS1Rec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false C (.tok .rparen :: .sp ::
            ppCoreExprItemsAux rd true b (.sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
              ppCoreExprItemsAux rd false l (.tok .rparen :: .sp :: ppCoreExprItemsAux rd true sc tail)))
    | .trunc A => .tok .kwTrunc :: .sp :: ppCoreExprItemsAux rd true A tail
    | .cTrunc a => .tok (if rd.short then .kwTrunc else .kwCTrunc) :: .sp :: ppCoreExprItemsAux rd true a tail
    | .inTrunc a => .tok .kwInTrunc :: .sp :: ppCoreExprItemsAux rd true a tail
    | .squash x y r =>
        .tok .kwSquash :: .sp :: ppCoreExprItemsAux rd true x (.sp ::
          ppCoreExprItemsAux rd true y (.sp :: .tok (ppSDimItem r) :: tail))
    | .truncRec x C a f sq sc =>
        .tok .kwTruncRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false C (.tok .rparen :: .sp ::
            .tok .lparen :: .tok (.ident a) :: .tok .dot :: .sp ::
              ppCoreExprItemsAux rd false f (.tok .rparen :: .sp ::
                ppCoreExprItemsAux rd true sq (.sp :: ppCoreExprItemsAux rd true sc tail)))
    | .coeTrunc i A r r' b =>
        .tok .kwCoeTrunc :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false A (.tok .rparen :: .sp ::
            .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: ppCoreExprItemsAux rd true b tail)
    | .id A a0 a1 =>
        .tok .kwId :: .sp :: ppCoreExprItemsAux rd true A (.sp ::
          ppCoreExprItemsAux rd true a0 (.sp :: ppCoreExprItemsAux rd true a1 tail))
    | .cId a a0 a1 =>
        .tok (if rd.short then .kwId else .kwCId) :: .sp :: ppCoreExprItemsAux rd true a (.sp ::
          ppCoreExprItemsAux rd true a0 (.sp :: ppCoreExprItemsAux rd true a1 tail))
    | .idIn φ p =>
        .tok .kwIdIn :: .sp :: .tok .lbracket ::
          ppSCofItemsAux φ (.tok .rbracket :: .sp :: ppCoreExprItemsAux rd true p tail)
    | .idRec y p C A a0 d e =>
        .tok .kwIdRec :: .sp :: .tok .lparen :: .tok (.ident y) :: .sp :: .tok (.ident p) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false C (.tok .rparen :: .sp ::
            ppCoreExprItemsAux rd true A (.sp :: ppCoreExprItemsAux rd true a0 (.sp ::
              ppCoreExprItemsAux rd true d (.sp :: ppCoreExprItemsAux rd true e tail))))
    | .coeId i A a0 a1 r r' b =>
        .tok .kwCoeId :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false A (.tok .comma :: .sp ::
            ppCoreExprItemsAux rd false a0 (.tok .comma :: .sp ::
              ppCoreExprItemsAux rd false a1 (.tok .rparen :: .sp ::
                .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: ppCoreExprItemsAux rd true b tail)))
    | .quot A x y R =>
        .tok .kwQuot :: .sp :: ppCoreExprItemsAux rd true A (.sp ::
          .tok .lparen :: .tok (.ident x) :: .sp :: .tok (.ident y) :: .tok .dot :: .sp ::
            ppCoreExprItemsAux rd false R (.tok .rparen :: tail))
    | .cQuot a x y r =>
        .tok (if rd.short then .kwQuot else .kwCQuot) :: .sp :: ppCoreExprItemsAux rd true a (.sp ::
          .tok .lparen :: .tok (.ident x) :: .sp :: .tok (.ident y) :: .tok .dot :: .sp ::
            ppCoreExprItemsAux rd false r (.tok .rparen :: tail))
    | .quotIn a => .tok .kwQuotIn :: .sp :: ppCoreExprItemsAux rd true a tail
    | .quotEq a0 a1 rel r =>
        .tok .kwQuotEq :: .sp :: ppCoreExprItemsAux rd true a0 (.sp ::
          ppCoreExprItemsAux rd true a1 (.sp :: ppCoreExprItemsAux rd true rel (.sp :: .tok (ppSDimItem r) :: tail)))
    | .quotTrunc x y p q r s =>
        .tok .kwQuotTrunc :: .sp :: ppCoreExprItemsAux rd true x (.sp ::
          ppCoreExprItemsAux rd true y (.sp :: ppCoreExprItemsAux rd true p (.sp ::
            ppCoreExprItemsAux rd true q (.sp :: .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem s) :: tail))))
    | .quotRec x C a f eq tr sc =>
        .tok .kwQuotRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false C (.tok .rparen :: .sp ::
            .tok .lparen :: .tok (.ident a) :: .tok .dot :: .sp ::
              ppCoreExprItemsAux rd false f (.tok .rparen :: .sp ::
                ppCoreExprItemsAux rd true eq (.sp :: ppCoreExprItemsAux rd true tr (.sp :: ppCoreExprItemsAux rd true sc tail))))
    | .coeQuot i A x y R r r' b =>
        .tok .kwCoeQuot :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false A (.tok .comma :: .sp ::
            .tok .lparen :: .tok (.ident x) :: .sp :: .tok (.ident y) :: .tok .dot :: .sp ::
              ppCoreExprItemsAux rd false R (.tok .rparen :: .tok .rparen :: .sp ::
                .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: ppCoreExprItemsAux rd true b tail))
    | .pushout A B C f g =>
        .tok .kwPushout :: .sp :: ppCoreExprItemsAux rd true A (.sp ::
          ppCoreExprItemsAux rd true B (.sp :: ppCoreExprItemsAux rd true C (.sp ::
            ppCoreExprItemsAux rd true f (.sp :: ppCoreExprItemsAux rd true g tail))))
    | .cPushout a b c f g =>
        .tok (if rd.short then .kwPushout else .kwCPushout) :: .sp :: ppCoreExprItemsAux rd true a (.sp ::
          ppCoreExprItemsAux rd true b (.sp :: ppCoreExprItemsAux rd true c (.sp ::
            ppCoreExprItemsAux rd true f (.sp :: ppCoreExprItemsAux rd true g tail))))
    | .inlP a => .tok .kwInlP :: .sp :: ppCoreExprItemsAux rd true a tail
    | .inrP b => .tok .kwInrP :: .sp :: ppCoreExprItemsAux rd true b tail
    | .glueP f g c r =>
        .tok .kwGlueP :: .sp :: ppCoreExprItemsAux rd true f (.sp ::
          ppCoreExprItemsAux rd true g (.sp :: ppCoreExprItemsAux rd true c (.sp :: .tok (ppSDimItem r) :: tail)))
    | .pushoutRec x M a fl b fr c i fg sc =>
        .tok .kwPushoutRec :: .sp :: .tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false M (.tok .rparen :: .sp ::
            .tok .lparen :: .tok (.ident a) :: .tok .dot :: .sp ::
              ppCoreExprItemsAux rd false fl (.tok .rparen :: .sp ::
                .tok .lparen :: .tok (.ident b) :: .tok .dot :: .sp ::
                  ppCoreExprItemsAux rd false fr (.tok .rparen :: .sp ::
                    .tok .lparen :: .tok (.ident c) :: .sp :: .tok (.ident i) :: .tok .dot :: .sp ::
                      ppCoreExprItemsAux rd false fg (.tok .rparen :: .sp :: ppCoreExprItemsAux rd true sc tail))))
    | .coePushout i A B C f g r r' b =>
        .tok .kwCoePushout :: .sp :: .tok .lparen :: .tok (.ident i) :: .tok .dot :: .sp ::
          ppCoreExprItemsAux rd false A (.tok .comma :: .sp ::
            ppCoreExprItemsAux rd false B (.tok .comma :: .sp ::
              ppCoreExprItemsAux rd false C (.tok .comma :: .sp ::
                ppCoreExprItemsAux rd false f (.tok .comma :: .sp ::
                  ppCoreExprItemsAux rd false g (.tok .rparen :: .sp ::
                    .tok (ppSDimItem r) :: .sp :: .tok (ppSDimItem r') :: .sp :: ppCoreExprItemsAux rd true b tail)))))
  if needParen then .tok .lparen :: body else body

def declKindTok : SDeclKind → TokKind
  | .defDecl => .kwDef
  | .opaqueDecl => .kwOpaque
  | .theoremDecl => .kwTheorem
  | .axiomDecl => .kwAxiom

def ppCoreDeclItemsAux (d : NamedDecl) (acc : List CoreEmitItem) : List CoreEmitItem :=
  let bodyTail : List CoreEmitItem :=
    match d.body with
    | none => acc
    | some b => .sp :: .tok .colonEq :: .nlIndent :: ppCoreExprItemsAux .core false b acc
  .tok (declKindTok d.kind) :: .sp :: .tok (.ident d.name) ::
    ppSLvlParamsItemsAux d.levelParams (.sp :: .tok .colon :: .sp :: ppCoreExprItemsAux .core false d.ty bodyTail)

def ppCoreDeclsItemsAux : List NamedDecl → List CoreEmitItem → List CoreEmitItem
  | [], acc => acc
  | [d], acc => ppCoreDeclItemsAux d acc
  | d :: d2 :: ds, acc => ppCoreDeclItemsAux d (.nl2 :: ppCoreDeclsItemsAux (d2 :: ds) acc)

def ppSImportsItemsAux : List (Span × ModName) → List CoreEmitItem → List CoreEmitItem
  | [], acc => acc
  | (_, imp) :: imps, acc =>
      .tok .kwImport :: .sp :: ppModNameItemsAux imp (.nl :: ppSImportsItemsAux imps acc)

def prettyCoreModuleItems (m : CoreModule) : List CoreEmitItem :=
  let afterImps : List CoreEmitItem :=
    ppCoreDeclsItemsAux (m.decls.map (·.named)) [.nl]
  let impsAndDecls : List CoreEmitItem :=
    if m.imports.isEmpty then afterImps
    else ppSImportsItemsAux m.imports (.nl :: afterImps)
  .tok .kwModule :: .sp :: ppModNameItemsAux m.name (.nl2 :: impsAndDecls)

/-- Render an `CoreModule` directly to `List Char` (zero `String.toList`, strictly constructive). -/
def prettyCoreModuleChars (m : CoreModule) : List Char :=
  renderEmitItems (prettyCoreModuleItems m)

/-! ## 4. Public `String` Entry Points (Byte-for-Byte Identical to Legacy `PrettyCore`) -/

def ppModName (m : ModName) : String :=
  String.ofList (renderEmitItems (ppModNameItemsAux m []))

def ppSCof (φ : SCof) : String :=
  String.ofList (renderEmitItems (ppSCofItemsAux φ []))

def ppCoreExprCore (wrap : Bool) (e : CoreExpr) : String :=
  String.ofList (renderEmitItems (ppCoreExprItemsAux .core wrap e []))

def prettyCoreExpr (e : CoreExpr) : String := ppCoreExprCore false e

/-- `e` as an author would write it, for messages and goals: `add n zero = n` where core has
    `PathP (_. Nat) ((add n) zero) n`. It uses the shorthands `a = b`, `A -> B` and `A * B`, leaves out
    `El` and `lift`, and shows a code as its type. So two different terms can get the same text;
    `prettyPairForReader` is for a message about a difference. With `ends`, each `a = b` is written
    `a =[A] b`; without it, only where the ends don't show what `A` is. -/
def prettyForReader (e : CoreExpr) (ends : Bool := false) : String :=
  String.ofList (renderEmitItems (ppCoreExprItemsAux (.reader ends) false e []))

/-- The items up to the bracket that closes one opened before them. -/
def upToRBracket : Nat → List CoreEmitItem → List CoreEmitItem
  | 0, .tok .rbracket :: _ | _, [] => []
  | d + 1, .tok .rbracket :: is => .tok .rbracket :: upToRBracket d is
  | d, .tok .lbracket :: is => .tok .lbracket :: upToRBracket (d + 1) is
  | d, i :: is => i :: upToRBracket d is

/-- The types of the ends of the paths in a term, from its text with `ends`. A `PathP` shows its type, and
    counts as a path whose type is another one. -/
def endTypes : List CoreEmitItem → List (List Char)
  | [] => []
  | .tok .eqSign :: .tok .lbracket :: is => renderEmitItems (upToRBracket 0 is) :: endTypes is
  | .tok .kwPathP :: is => [] :: endTypes is
  | _ :: is => endTypes is

/-- Two terms that differ, for a reader, with no difference left out. If both have paths and the types of
    their ends are not the same, those types are written, also when something else differs too. If the
    texts are still the same, for example because only the level of a code differs, both are canonical
    core. -/
def prettyPairForReader (a b : CoreExpr) : String × String :=
  let types (e : CoreExpr) := endTypes (ppCoreExprItemsAux (.reader true) false e [])
  let ends := !(types a).isEmpty && !(types b).isEmpty && types a != types b
  let a' := prettyForReader a ends
  let b' := prettyForReader b ends
  if a' == b' then (prettyCoreExpr a, prettyCoreExpr b) else (a', b')

def prettyCoreModule (m : CoreModule) : String :=
  String.ofList (prettyCoreModuleChars m)

/-- `prettyCoreModule m`, refused when `PrettyWf m` is false: the text would show a
    reader something other than `m`. -/
def prettyCoreModuleChecked (m : CoreModule) : Except String String :=
  if PrettyWf m then .ok (prettyCoreModule m)
  else .error s!"module '{ppModName m.name}' cannot be printed faithfully: a name in it is not an identifier, a declaration's body does not fit its kind, or its variables cannot be named"

/-- A module is printed only if each statement and body, with the names that are shown, reads back as the
    core that was checked. -/
theorem prettyCoreModuleChecked_named {m : CoreModule} {s : String} (h : prettyCoreModuleChecked m = .ok s) :
    s = prettyCoreModule m ∧ ∀ d ∈ m.decls, ∀ t, t = d.ty ∨ d.body = some t →
      ∃ u, coreExprToETm [] [] t.named = some u ∧ u.same false t = true := by
  unfold prettyCoreModuleChecked at h
  split at h
  · rename_i hw
    refine ⟨(Except.ok.inj h).symm, fun d hd t ht => ?_⟩
    simp only [PrettyWf, Bool.and_eq_true, List.all_eq_true] at hw
    have hd := hw.2 d hd
    have hr : t.namedReadsBack = true := by
      rcases ht with rfl | ht
      · exact hd.1.2
      · have := hd.2; rw [ht] at this; exact this
    unfold ETm.namedReadsBack at hr
    cases hu : coreExprToETm [] [] t.named with
    | none => rw [hu] at hr; cases hr
    | some u => rw [hu] at hr; exact ⟨u, rfl, hr⟩
  · cases h

end Feijoa.Frontend.Surface
