import Feijoa.Frontend.ObjectFile.Format

/-!
# Core Files (`Feijoa.Frontend.ObjectFile.Core`)

A core file (`.fjo`) holds one module in core, with its proofs and source positions, and digests of
what it was made from. With these digests a check refuses a file that is out of date.
-/

namespace Feijoa.Frontend.ObjectFile

/-- What a core file holds. A digest is the SHA-256 of a file. -/
structure CoreFile where
  module : CoreModule
  /-- The digest of the module's source. -/
  source : ByteArray
  /-- The digest of the module's own interface file. -/
  interface : ByteArray
  /-- Every module that this one imports, directly or not, with the digest of the interface file
      that it was elaborated against. -/
  imports : List (ModName × ByteArray)
  /-- Which `feijoa` elaborated the module: the text that `--program-digest-file` gave, or nothing.
      Only `feijoa lsp` reads it. Under Bazel the program is an input of every step. -/
  program : ByteArray
  /-- The bound on recursion that the module was elaborated with. -/
  fuel : Nat
  deriving DecidableEq

/-! ## Writing -/

def putLvl : SLvl → Put Nat
  | .nat n => node 2 [n]
  | .var x => do node 3 [← putName x]
  | .succ l => do node 4 [← putLvl l]
  | .lmax a b => do node 5 [← putLvl a, ← putLvl b]

def putLvls (ls : List SLvl) : Put Nat := putList 6 putLvl ls

def putDim : SDim → Put Nat
  | .zero => node 7 []
  | .one => node 8 []
  | .var x => do node 9 [← putName x]

def putCof : SCof → Put Nat
  | .eq r s => do node 10 [← putDim r, ← putDim s]
  | .or a b => do node 11 [← putCof a, ← putCof b]
  | .and a b => do node 12 [← putCof a, ← putCof b]
  | .all i a => do node 13 [← putName i, ← putCof a]

def putExpr : CoreExpr → Put Nat
  | .empty => node 14 []
  | .unit => node 15 []
  | .bool => node 16 []
  | .nat => node 17 []
  | .sum A B => do node 18 [← putExpr A, ← putExpr B]
  | .pi x A B => do node 19 [← putName x, ← putExpr A, ← putExpr B]
  | .sigma x A B => do node 20 [← putName x, ← putExpr A, ← putExpr B]
  | .pathP i A a0 a1 => do node 21 [← putName i, ← putExpr A, ← putExpr a0, ← putExpr a1]
  | .var x ls => do node 22 [← putName x, ← putLvls ls]
  | .qvar m x ls => do node 23 [← putModName m, ← putName x, ← putLvls ls]
  | .emptyRec x C t => do node 24 [← putName x, ← putExpr C, ← putExpr t]
  | .tt => node 25 []
  | .true => node 26 []
  | .false => node 27 []
  | .boolRec x C t u0 u1 =>
      do node 28 [← putName x, ← putExpr C, ← putExpr t, ← putExpr u0, ← putExpr u1]
  | .zero => node 29 []
  | .succ t => do node 30 [← putExpr t]
  | .natLit k => node 31 [k]
  | .natRec x C z k r s t =>
      do node 32 [← putName x, ← putExpr C, ← putExpr z, ← putName k, ← putName r, ← putExpr s,
        ← putExpr t]
  | .inl t => do node 33 [← putExpr t]
  | .inr t => do node 34 [← putExpr t]
  | .sumRec x C a u b v t =>
      do node 35 [← putName x, ← putExpr C, ← putName a, ← putExpr u, ← putName b, ← putExpr v,
        ← putExpr t]
  | .lam x A t => do node 36 [← putName x, ← putExpr A, ← putExpr t]
  | .app f u => do node 37 [← putExpr f, ← putExpr u]
  | .pair t u => do node 38 [← putExpr t, ← putExpr u]
  | .fst p => do node 39 [← putExpr p]
  | .snd p => do node 40 [← putExpr p]
  | .plam i t => do node 41 [← putName i, ← putExpr t]
  | .papp p r => do node 42 [← putExpr p, ← putDim r]
  | .abort => node 43 []
  | .split φ t ψ u => do node 44 [← putCof φ, ← putExpr t, ← putCof ψ, ← putExpr u]
  | .com i A r r' φ j t b =>
      do node 45 [← putName i, ← putExpr A, ← putDim r, ← putDim r', ← putCof φ, ← putName j,
        ← putExpr t, ← putExpr b]
  | .fhcom A r r' φ j t b =>
      do node 46 [← putExpr A, ← putDim r, ← putDim r', ← putCof φ, ← putName j, ← putExpr t,
        ← putExpr b]
  | .coe i A r r' b => do node 47 [← putName i, ← putExpr A, ← putDim r, ← putDim r', ← putExpr b]
  | .hcom A r r' φ j t b =>
      do node 48 [← putExpr A, ← putDim r, ← putDim r', ← putCof φ, ← putName j, ← putExpr t,
        ← putExpr b]
  | .ann t A => do node 49 [← putExpr t, ← putExpr A]
  | .u l => do node 50 [← putLvl l]
  | .el a => do node 51 [← putExpr a]
  | .glue φ T e B => do node 52 [← putCof φ, ← putExpr T, ← putExpr e, ← putExpr B]
  | .cEmpty l => do node 53 [← putLvl l]
  | .cUnit l => do node 54 [← putLvl l]
  | .cBool l => do node 55 [← putLvl l]
  | .cNat l => do node 56 [← putLvl l]
  | .cU l j => do node 57 [← putLvl l, ← putLvl j]
  | .cSum a b => do node 58 [← putExpr a, ← putExpr b]
  | .cPi x a b => do node 59 [← putName x, ← putExpr a, ← putExpr b]
  | .cSigma x a b => do node 60 [← putName x, ← putExpr a, ← putExpr b]
  | .cPathP i a a0 a1 => do node 61 [← putName i, ← putExpr a, ← putExpr a0, ← putExpr a1]
  | .cGlue φ t e b => do node 62 [← putCof φ, ← putExpr t, ← putExpr e, ← putExpr b]
  | .lift a => do node 63 [← putExpr a]
  | .glueTm φ T e t B a =>
      do node 64 [← putCof φ, ← putExpr T, ← putExpr e, ← putExpr t, ← putExpr B, ← putExpr a]
  | .unglue φ e B g => do node 65 [← putCof φ, ← putExpr e, ← putExpr B, ← putExpr g]
  | .list A => do node 66 [← putExpr A]
  | .cList a => do node 67 [← putExpr a]
  | .nil => node 68 []
  | .cons h t => do node 69 [← putExpr h, ← putExpr t]
  | .listRec x C z h t r c xs =>
      do node 70 [← putName x, ← putExpr C, ← putExpr z, ← putName h, ← putName t, ← putName r,
        ← putExpr c, ← putExpr xs]
  | .s1 => node 71 []
  | .cS1 l => do node 72 [← putLvl l]
  | .base => node 73 []
  | .loop r => do node 74 [← putDim r]
  | .s1Rec x C b i l scrut =>
      do node 75 [← putName x, ← putExpr C, ← putExpr b, ← putName i, ← putExpr l, ← putExpr scrut]
  | .susp A => do node 76 [← putExpr A]
  | .cSusp a => do node 77 [← putExpr a]
  | .north => node 78 []
  | .south => node 79 []
  | .merid a r => do node 80 [← putExpr a, ← putDim r]
  | .suspRec x C nTerm sTerm a i m scrut =>
      do node 81 [← putName x, ← putExpr C, ← putExpr nTerm, ← putExpr sTerm, ← putName a,
        ← putName i, ← putExpr m, ← putExpr scrut]
  | .coeSusp i A r r' b =>
      do node 82 [← putName i, ← putExpr A, ← putDim r, ← putDim r', ← putExpr b]
  | .trunc A => do node 83 [← putExpr A]
  | .cTrunc a => do node 84 [← putExpr a]
  | .inTrunc a => do node 85 [← putExpr a]
  | .squash x y r => do node 86 [← putExpr x, ← putExpr y, ← putDim r]
  | .truncRec x C a f sq scrut =>
      do node 87 [← putName x, ← putExpr C, ← putName a, ← putExpr f, ← putExpr sq, ← putExpr scrut]
  | .coeTrunc i A r r' b =>
      do node 88 [← putName i, ← putExpr A, ← putDim r, ← putDim r', ← putExpr b]
  | .id A a0 a1 => do node 89 [← putExpr A, ← putExpr a0, ← putExpr a1]
  | .cId a a0 a1 => do node 90 [← putExpr a, ← putExpr a0, ← putExpr a1]
  | .idIn φ p => do node 91 [← putCof φ, ← putExpr p]
  | .idRec y p C A a0 d e =>
      do node 92 [← putName y, ← putName p, ← putExpr C, ← putExpr A, ← putExpr a0, ← putExpr d,
        ← putExpr e]
  | .coeId i A a0 a1 r r' b =>
      do node 93 [← putName i, ← putExpr A, ← putExpr a0, ← putExpr a1, ← putDim r, ← putDim r',
        ← putExpr b]
  | .quot A x y R => do node 94 [← putExpr A, ← putName x, ← putName y, ← putExpr R]
  | .cQuot a x y r => do node 95 [← putExpr a, ← putName x, ← putName y, ← putExpr r]
  | .quotIn a => do node 96 [← putExpr a]
  | .quotEq a0 a1 rel r => do node 97 [← putExpr a0, ← putExpr a1, ← putExpr rel, ← putDim r]
  | .quotTrunc x y p q r s =>
      do node 98 [← putExpr x, ← putExpr y, ← putExpr p, ← putExpr q, ← putDim r, ← putDim s]
  | .quotRec x C a f eq tr scrut =>
      do node 99 [← putName x, ← putExpr C, ← putName a, ← putExpr f, ← putExpr eq, ← putExpr tr,
        ← putExpr scrut]
  | .coeQuot i A x y R r r' b =>
      do node 100 [← putName i, ← putExpr A, ← putName x, ← putName y, ← putExpr R, ← putDim r,
        ← putDim r', ← putExpr b]
  | .pushout A B C f g =>
      do node 101 [← putExpr A, ← putExpr B, ← putExpr C, ← putExpr f, ← putExpr g]
  | .cPushout a b c f g =>
      do node 102 [← putExpr a, ← putExpr b, ← putExpr c, ← putExpr f, ← putExpr g]
  | .inlP a => do node 103 [← putExpr a]
  | .inrP b => do node 104 [← putExpr b]
  | .glueP f g c r => do node 105 [← putExpr f, ← putExpr g, ← putExpr c, ← putDim r]
  | .pushoutRec x M a fl b fr c i fg scrut =>
      do node 106 [← putName x, ← putExpr M, ← putName a, ← putExpr fl, ← putName b, ← putExpr fr,
        ← putName c, ← putName i, ← putExpr fg, ← putExpr scrut]
  | .coePushout i A B C f g r r' b =>
      do node 107 [← putName i, ← putExpr A, ← putExpr B, ← putExpr C, ← putExpr f, ← putExpr g,
        ← putDim r, ← putDim r', ← putExpr b]

def kindCode : SDeclKind → Nat
  | .defDecl => 0
  | .opaqueDecl => 1
  | .theoremDecl => 2
  | .axiomDecl => 3

def emitSpan (sp : Span) : Put Unit := do
  emit sp.line
  emit sp.col

def emitDecl (d : CoreDecl) : Put Unit := do
  emitSpan d.span
  emit (kindCode d.kind)
  emit (← putName d.name)
  emitList d.levelParams fun x => do emit (← putName x)
  emit (← putExpr d.ty)
  emitList d.body.toList fun e => do emit (← putExpr e)

def emitCore (f : CoreFile) : Put Unit := do
  emitBytes f.source
  emitBytes f.interface
  emitList f.imports fun (n, digest) => do
    emit (← putModName n)
    emitBytes digest
  emitBytes f.program
  emit f.fuel
  let m := f.module
  emit (← putModName m.name)
  emitList m.imports fun (sp, n) => do
    emitSpan sp
    emit (← putModName n)
  emitList m.decls emitDecl

/-! ## Reading -/

def getLvl : Get SLvl := do
  let .lvl x ← getValue | failure
  return x

def getLvls : Get (List SLvl) := do
  let .lvls x ← getValue | failure
  return x

def getDim : Get SDim := do
  let .dim x ← getValue | failure
  return x

def getCof : Get SCof := do
  let .cof x ← getValue | failure
  return x

def getExpr : Get CoreExpr := do
  let .expr x ← getValue | failure
  return x

def getCoreNode : Nat → Get Value
  | 0 => return .name ((← getList getNat).map Char.ofNat)
  | 1 => return .modName (← getList getName)
  | 2 => return .lvl (.nat (← getNat))
  | 3 => return .lvl (.var (← getName))
  | 4 => return .lvl (.succ (← getLvl))
  | 5 => return .lvl (.lmax (← getLvl) (← getLvl))
  | 6 => return .lvls (← getList getLvl)
  | 7 => return .dim .zero
  | 8 => return .dim .one
  | 9 => return .dim (.var (← getName))
  | 10 => return .cof (.eq (← getDim) (← getDim))
  | 11 => return .cof (.or (← getCof) (← getCof))
  | 12 => return .cof (.and (← getCof) (← getCof))
  | 13 => return .cof (.all (← getName) (← getCof))
  | 14 => return .expr .empty
  | 15 => return .expr .unit
  | 16 => return .expr .bool
  | 17 => return .expr .nat
  | 18 => return .expr (.sum (← getExpr) (← getExpr))
  | 19 => return .expr (.pi (← getName) (← getExpr) (← getExpr))
  | 20 => return .expr (.sigma (← getName) (← getExpr) (← getExpr))
  | 21 => return .expr (.pathP (← getName) (← getExpr) (← getExpr) (← getExpr))
  | 22 => return .expr (.var (← getName) (← getLvls))
  | 23 => return .expr (.qvar (← getModName) (← getName) (← getLvls))
  | 24 => return .expr (.emptyRec (← getName) (← getExpr) (← getExpr))
  | 25 => return .expr .tt
  | 26 => return .expr .true
  | 27 => return .expr .false
  | 28 => return .expr (.boolRec (← getName) (← getExpr) (← getExpr) (← getExpr) (← getExpr))
  | 29 => return .expr .zero
  | 30 => return .expr (.succ (← getExpr))
  | 31 => return .expr (.natLit (← getNat))
  | 32 => return .expr (.natRec (← getName) (← getExpr) (← getExpr) (← getName) (← getName)
      (← getExpr) (← getExpr))
  | 33 => return .expr (.inl (← getExpr))
  | 34 => return .expr (.inr (← getExpr))
  | 35 => return .expr (.sumRec (← getName) (← getExpr) (← getName) (← getExpr) (← getName)
      (← getExpr) (← getExpr))
  | 36 => return .expr (.lam (← getName) (← getExpr) (← getExpr))
  | 37 => return .expr (.app (← getExpr) (← getExpr))
  | 38 => return .expr (.pair (← getExpr) (← getExpr))
  | 39 => return .expr (.fst (← getExpr))
  | 40 => return .expr (.snd (← getExpr))
  | 41 => return .expr (.plam (← getName) (← getExpr))
  | 42 => return .expr (.papp (← getExpr) (← getDim))
  | 43 => return .expr .abort
  | 44 => return .expr (.split (← getCof) (← getExpr) (← getCof) (← getExpr))
  | 45 => return .expr (.com (← getName) (← getExpr) (← getDim) (← getDim) (← getCof) (← getName)
      (← getExpr) (← getExpr))
  | 46 => return .expr (.fhcom (← getExpr) (← getDim) (← getDim) (← getCof) (← getName)
      (← getExpr) (← getExpr))
  | 47 => return .expr (.coe (← getName) (← getExpr) (← getDim) (← getDim) (← getExpr))
  | 48 => return .expr (.hcom (← getExpr) (← getDim) (← getDim) (← getCof) (← getName)
      (← getExpr) (← getExpr))
  | 49 => return .expr (.ann (← getExpr) (← getExpr))
  | 50 => return .expr (.u (← getLvl))
  | 51 => return .expr (.el (← getExpr))
  | 52 => return .expr (.glue (← getCof) (← getExpr) (← getExpr) (← getExpr))
  | 53 => return .expr (.cEmpty (← getLvl))
  | 54 => return .expr (.cUnit (← getLvl))
  | 55 => return .expr (.cBool (← getLvl))
  | 56 => return .expr (.cNat (← getLvl))
  | 57 => return .expr (.cU (← getLvl) (← getLvl))
  | 58 => return .expr (.cSum (← getExpr) (← getExpr))
  | 59 => return .expr (.cPi (← getName) (← getExpr) (← getExpr))
  | 60 => return .expr (.cSigma (← getName) (← getExpr) (← getExpr))
  | 61 => return .expr (.cPathP (← getName) (← getExpr) (← getExpr) (← getExpr))
  | 62 => return .expr (.cGlue (← getCof) (← getExpr) (← getExpr) (← getExpr))
  | 63 => return .expr (.lift (← getExpr))
  | 64 => return .expr (.glueTm (← getCof) (← getExpr) (← getExpr) (← getExpr) (← getExpr)
      (← getExpr))
  | 65 => return .expr (.unglue (← getCof) (← getExpr) (← getExpr) (← getExpr))
  | 66 => return .expr (.list (← getExpr))
  | 67 => return .expr (.cList (← getExpr))
  | 68 => return .expr .nil
  | 69 => return .expr (.cons (← getExpr) (← getExpr))
  | 70 => return .expr (.listRec (← getName) (← getExpr) (← getExpr) (← getName) (← getName)
      (← getName) (← getExpr) (← getExpr))
  | 71 => return .expr .s1
  | 72 => return .expr (.cS1 (← getLvl))
  | 73 => return .expr .base
  | 74 => return .expr (.loop (← getDim))
  | 75 => return .expr (.s1Rec (← getName) (← getExpr) (← getExpr) (← getName) (← getExpr)
      (← getExpr))
  | 76 => return .expr (.susp (← getExpr))
  | 77 => return .expr (.cSusp (← getExpr))
  | 78 => return .expr .north
  | 79 => return .expr .south
  | 80 => return .expr (.merid (← getExpr) (← getDim))
  | 81 => return .expr (.suspRec (← getName) (← getExpr) (← getExpr) (← getExpr) (← getName)
      (← getName) (← getExpr) (← getExpr))
  | 82 => return .expr (.coeSusp (← getName) (← getExpr) (← getDim) (← getDim) (← getExpr))
  | 83 => return .expr (.trunc (← getExpr))
  | 84 => return .expr (.cTrunc (← getExpr))
  | 85 => return .expr (.inTrunc (← getExpr))
  | 86 => return .expr (.squash (← getExpr) (← getExpr) (← getDim))
  | 87 => return .expr (.truncRec (← getName) (← getExpr) (← getName) (← getExpr) (← getExpr)
      (← getExpr))
  | 88 => return .expr (.coeTrunc (← getName) (← getExpr) (← getDim) (← getDim) (← getExpr))
  | 89 => return .expr (.id (← getExpr) (← getExpr) (← getExpr))
  | 90 => return .expr (.cId (← getExpr) (← getExpr) (← getExpr))
  | 91 => return .expr (.idIn (← getCof) (← getExpr))
  | 92 => return .expr (.idRec (← getName) (← getName) (← getExpr) (← getExpr) (← getExpr)
      (← getExpr) (← getExpr))
  | 93 => return .expr (.coeId (← getName) (← getExpr) (← getExpr) (← getExpr) (← getDim)
      (← getDim) (← getExpr))
  | 94 => return .expr (.quot (← getExpr) (← getName) (← getName) (← getExpr))
  | 95 => return .expr (.cQuot (← getExpr) (← getName) (← getName) (← getExpr))
  | 96 => return .expr (.quotIn (← getExpr))
  | 97 => return .expr (.quotEq (← getExpr) (← getExpr) (← getExpr) (← getDim))
  | 98 => return .expr (.quotTrunc (← getExpr) (← getExpr) (← getExpr) (← getExpr) (← getDim)
      (← getDim))
  | 99 => return .expr (.quotRec (← getName) (← getExpr) (← getName) (← getExpr) (← getExpr)
      (← getExpr) (← getExpr))
  | 100 => return .expr (.coeQuot (← getName) (← getExpr) (← getName) (← getName) (← getExpr)
      (← getDim) (← getDim) (← getExpr))
  | 101 => return .expr (.pushout (← getExpr) (← getExpr) (← getExpr) (← getExpr) (← getExpr))
  | 102 => return .expr (.cPushout (← getExpr) (← getExpr) (← getExpr) (← getExpr) (← getExpr))
  | 103 => return .expr (.inlP (← getExpr))
  | 104 => return .expr (.inrP (← getExpr))
  | 105 => return .expr (.glueP (← getExpr) (← getExpr) (← getExpr) (← getDim))
  | 106 => return .expr (.pushoutRec (← getName) (← getExpr) (← getName) (← getExpr) (← getName)
      (← getExpr) (← getName) (← getName) (← getExpr) (← getExpr))
  | 107 => return .expr (.coePushout (← getName) (← getExpr) (← getExpr) (← getExpr) (← getExpr)
      (← getExpr) (← getDim) (← getDim) (← getExpr))
  | _ => failure

def getKind : Get SDeclKind := do
  match ← getNat with
  | 0 => return .defDecl
  | 1 => return .opaqueDecl
  | 2 => return .theoremDecl
  | 3 => return .axiomDecl
  | _ => failure

def getSpan : Get Span := return { line := ← getNat, col := ← getNat }

def getDecl : Get CoreDecl := return {
  span := ← getSpan
  kind := ← getKind
  name := ← getName
  levelParams := ← getList getName
  ty := ← getExpr
  body := ← getOption getExpr }

def getModule : Get CoreModule := return {
  name := ← getModName
  imports := ← getList (return (← getSpan, ← getModName))
  decls := ← getList getDecl }

def getCore : Get CoreFile := return {
  source := ← getBytes
  interface := ← getBytes
  imports := ← getList (return (← getModName, ← getBytes))
  program := ← getBytes
  fuel := ← getNat
  module := ← getModule }

def decodeCore (b : ByteArray) : Except ReadErr CoreFile :=
  decode .core getCoreNode getCore b

/-- The bytes of a core file. They are read back before they are returned, so that a mistake in this
    file is an error here and never a wrong core file. -/
def encodeCore (f : CoreFile) : Option ByteArray := do
  readsBack decodeCore f (← encode .core (emitCore f))

end Feijoa.Frontend.ObjectFile
