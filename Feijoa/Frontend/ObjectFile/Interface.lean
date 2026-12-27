import Feijoa.Frontend.ObjectFile.Format
import Feijoa.Frontend.Surface.Elab

/-!
# Interface Files (`Feijoa.Frontend.ObjectFile.Interface`)

An interface file (`.fji`) holds what the elaborator needs to know about a module to elaborate one
that imports it: the `GlobalInfo` of each declaration, and the names of the module's own imports.
A `theorem` has no body there, so a changed proof leaves the file as it was, unless the statement
leaves out an argument that the elaborator can infer only from the proof.
-/

namespace Feijoa.Frontend.ObjectFile

open Feijoa.Frontend.Surface

/-- What importers see of a module. -/
structure Interface where
  name : ModName
  /-- The modules it imports itself, in source order. -/
  imports : List ModName
  /-- The entries of its declarations, newest first, as in `ElabBlock`. -/
  globals : List GlobalInfo

/-! ## Writing -/

def putELvl : ELvl → Put Nat
  | .zero => node 2 []
  | .succ l => do node 3 [← putELvl l]
  | .lmax a b => do node 4 [← putELvl a, ← putELvl b]
  | .lparam x => do node 5 [← putName x]
  | .lmeta _ => failure

def putELvls (ls : List ELvl) : Put Nat := putList 6 putELvl ls

def putEDim : EDim → Put Nat
  | .zero => node 7 []
  | .one => node 8 []
  | .var idx => node 9 [idx]

def putECof : ECof → Put Nat
  | .eq r s => do node 10 [← putEDim r, ← putEDim s]
  | .or a b => do node 11 [← putECof a, ← putECof b]
  | .and a b => do node 12 [← putECof a, ← putECof b]
  | .all a => do node 13 [← putECof a]

def putLeaf : ELeaf → Put Nat
  | .empty => node 14 []
  | .unit => node 15 []
  | .bool => node 16 []
  | .nat => node 17 []
  | .s1 => node 18 []
  | .u l => do node 19 [← putELvl l]
  | .cEmpty l => do node 20 [← putELvl l]
  | .cUnit l => do node 21 [← putELvl l]
  | .cBool l => do node 22 [← putELvl l]
  | .cNat l => do node 23 [← putELvl l]
  | .cS1 l => do node 24 [← putELvl l]
  | .cU l j => do node 25 [← putELvl l, ← putELvl j]
  | .tt => node 26 []
  | .true => node 27 []
  | .false => node 28 []
  | .zero => node 29 []
  | .nil => node 30 []
  | .base => node 31 []
  | .north => node 32 []
  | .south => node 33 []
  | .abort => node 34 []
  | .natLit k => node 35 [k]
  | .gvar none x ls => do node 36 [← putName x, ← putELvls ls]
  | .gvar (some m) x ls => do node 37 [← putModName m, ← putName x, ← putELvls ls]

def unOpCode : EUnOp → Nat
  | .el => 0
  | .lift => 1
  | .list => 2
  | .cList => 3
  | .susp => 4
  | .cSusp => 5
  | .trunc => 6
  | .cTrunc => 7
  | .inTrunc => 8
  | .quotIn => 9
  | .inlP => 10
  | .inrP => 11
  | .succ => 12
  | .inl => 13
  | .inr => 14
  | .fst => 15
  | .snd => 16

def binOpCode : EBinOp → Nat
  | .sum => 0
  | .cSum => 1
  | .cons => 2
  | .pair => 3
  | .app => 4
  | .ann => 5

def modeCode : BinderMode → Nat
  | .explicit => 0
  | .implicit => 1
  | .inst => 2

def putTm : ETm → Put Nat
  | .leaf k => do node 38 [← putLeaf k]
  | .unOp op a => do node 39 [unOpCode op, ← putTm a]
  | .binOp op a b => do node 40 [binOpCode op, ← putTm a, ← putTm b]
  | .lvar idx => node 41 [idx]
  | .loop r => do node 42 [← putEDim r]
  | .merid a r => do node 43 [← putTm a, ← putEDim r]
  | .squash x y r => do node 44 [← putTm x, ← putTm y, ← putEDim r]
  | .pi mode x A B => do node 45 [modeCode mode, ← putName x, ← putTm A, ← putTm B]
  | .sigma x A B => do node 46 [← putName x, ← putTm A, ← putTm B]
  | .pathP i A a0 a1 => do node 47 [← putName i, ← putTm A, ← putTm a0, ← putTm a1]
  | .cPi x a b => do node 48 [← putName x, ← putTm a, ← putTm b]
  | .cSigma x a b => do node 49 [← putName x, ← putTm a, ← putTm b]
  | .cPathP i a a0 a1 => do node 50 [← putName i, ← putTm a, ← putTm a0, ← putTm a1]
  | .id A a0 a1 => do node 51 [← putTm A, ← putTm a0, ← putTm a1]
  | .cId a a0 a1 => do node 52 [← putTm a, ← putTm a0, ← putTm a1]
  | .idIn φ p => do node 53 [← putECof φ, ← putTm p]
  | .quot A x y R => do node 54 [← putTm A, ← putName x, ← putName y, ← putTm R]
  | .cQuot a x y r => do node 55 [← putTm a, ← putName x, ← putName y, ← putTm r]
  | .quotEq a0 a1 rel r => do node 56 [← putTm a0, ← putTm a1, ← putTm rel, ← putEDim r]
  | .quotTrunc x y p q r s =>
      do node 57 [← putTm x, ← putTm y, ← putTm p, ← putTm q, ← putEDim r, ← putEDim s]
  | .pushout A B C f g => do node 58 [← putTm A, ← putTm B, ← putTm C, ← putTm f, ← putTm g]
  | .cPushout a b c f g => do node 59 [← putTm a, ← putTm b, ← putTm c, ← putTm f, ← putTm g]
  | .glueP f g c r => do node 60 [← putTm f, ← putTm g, ← putTm c, ← putEDim r]
  | .lam x A body => do node 61 [← putName x, ← putTm A, ← putTm body]
  | .plam i body => do node 62 [← putName i, ← putTm body]
  | .papp p r => do node 63 [← putTm p, ← putEDim r]
  | .split φ t ψ u => do node 64 [← putECof φ, ← putTm t, ← putECof ψ, ← putTm u]
  | .glue φ T e B => do node 65 [← putECof φ, ← putTm T, ← putTm e, ← putTm B]
  | .cGlue φ t e b => do node 66 [← putECof φ, ← putTm t, ← putTm e, ← putTm b]
  | .glueTm φ T e t B a =>
      do node 67 [← putECof φ, ← putTm T, ← putTm e, ← putTm t, ← putTm B, ← putTm a]
  | .unglue φ e B g => do node 68 [← putECof φ, ← putTm e, ← putTm B, ← putTm g]
  | .com i A r r' φ j t b =>
      do node 69 [← putName i, ← putTm A, ← putEDim r, ← putEDim r', ← putECof φ, ← putName j,
        ← putTm t, ← putTm b]
  | .fhcom A r r' φ j t b =>
      do node 70 [← putTm A, ← putEDim r, ← putEDim r', ← putECof φ, ← putName j, ← putTm t,
        ← putTm b]
  | .coe i A r r' b => do node 71 [← putName i, ← putTm A, ← putEDim r, ← putEDim r', ← putTm b]
  | .coeSusp i A r r' b => do node 72 [← putName i, ← putTm A, ← putEDim r, ← putEDim r', ← putTm b]
  | .coeTrunc i A r r' b =>
      do node 73 [← putName i, ← putTm A, ← putEDim r, ← putEDim r', ← putTm b]
  | .coeId i A a0 a1 r r' b =>
      do node 74 [← putName i, ← putTm A, ← putTm a0, ← putTm a1, ← putEDim r, ← putEDim r',
        ← putTm b]
  | .coeQuot i A x y R r r' b =>
      do node 75 [← putName i, ← putTm A, ← putName x, ← putName y, ← putTm R, ← putEDim r,
        ← putEDim r', ← putTm b]
  | .coePushout i A B C f g r r' b =>
      do node 76 [← putName i, ← putTm A, ← putTm B, ← putTm C, ← putTm f, ← putTm g, ← putEDim r,
        ← putEDim r', ← putTm b]
  | .hcom A r r' φ j t b =>
      do node 77 [← putTm A, ← putEDim r, ← putEDim r', ← putECof φ, ← putName j, ← putTm t,
        ← putTm b]
  | .emptyRec x C t => do node 78 [← putName x, ← putTm C, ← putTm t]
  | .boolRec x C t u0 u1 => do node 79 [← putName x, ← putTm C, ← putTm t, ← putTm u0, ← putTm u1]
  | .natRec x C z k r s t =>
      do node 80 [← putName x, ← putTm C, ← putTm z, ← putName k, ← putName r, ← putTm s, ← putTm t]
  | .sumRec x C a u b v t =>
      do node 81 [← putName x, ← putTm C, ← putName a, ← putTm u, ← putName b, ← putTm v, ← putTm t]
  | .listRec x C z h t r c xs =>
      do node 82 [← putName x, ← putTm C, ← putTm z, ← putName h, ← putName t, ← putName r,
        ← putTm c, ← putTm xs]
  | .s1Rec x C b i l sc =>
      do node 83 [← putName x, ← putTm C, ← putTm b, ← putName i, ← putTm l, ← putTm sc]
  | .suspRec x C nT sT a i m sc =>
      do node 84 [← putName x, ← putTm C, ← putTm nT, ← putTm sT, ← putName a, ← putName i,
        ← putTm m, ← putTm sc]
  | .truncRec x C a f sq sc =>
      do node 85 [← putName x, ← putTm C, ← putName a, ← putTm f, ← putTm sq, ← putTm sc]
  | .idRec y p C A a0 d e =>
      do node 86 [← putName y, ← putName p, ← putTm C, ← putTm A, ← putTm a0, ← putTm d, ← putTm e]
  | .quotRec x C a f eq tr sc =>
      do node 87 [← putName x, ← putTm C, ← putName a, ← putTm f, ← putTm eq, ← putTm tr,
        ← putTm sc]
  | .pushoutRec x M a fl b fr c i fg sc =>
      do node 88 [← putName x, ← putTm M, ← putName a, ← putTm fl, ← putName b, ← putTm fr,
        ← putName c, ← putName i, ← putTm fg, ← putTm sc]
  | .emeta _ _ _ => failure

def emitName (x : Name) : Put Unit := do emit (← putName x)

def emitModName (m : ModName) : Put Unit := do emit (← putModName m)

def emitStructMeta (s : SurfaceStructMeta) : Put Unit := do
  emit s.paramCount
  emitList s.parents fun p => do
    emitName p.fieldName
    emitList p.parentMod?.toList emitModName
    emitName p.parentName
  emitList s.ownFields emitName

def emitGlobal (g : GlobalInfo) : Put Unit := do
  emitModName g.mod
  emitName g.name
  emitList g.levelParams emitName
  emit (← putTm g.ty)
  emitList g.modes fun m => emit (modeCode m)
  emitList g.body?.toList fun t => do emit (← putTm t)
  emitList g.structMeta?.toList emitStructMeta
  emit g.isInstance.toNat

def emitInterface (i : Interface) : Put Unit := do
  emitModName i.name
  emitList i.imports emitModName
  emitList i.globals emitGlobal

/-! ## Reading -/

def getELvl : Get ELvl := do
  let .elvl x ← getValue | failure
  return x

def getELvls : Get (List ELvl) := do
  let .elvls x ← getValue | failure
  return x

def getEDim : Get EDim := do
  let .edim x ← getValue | failure
  return x

def getECof : Get ECof := do
  let .ecof x ← getValue | failure
  return x

def getLeaf : Get ELeaf := do
  let .leaf x ← getValue | failure
  return x

def getTm : Get ETm := do
  let .tm x ← getValue | failure
  return x

def getUnOp : Get EUnOp := do
  match ← getNat with
  | 0 => return .el
  | 1 => return .lift
  | 2 => return .list
  | 3 => return .cList
  | 4 => return .susp
  | 5 => return .cSusp
  | 6 => return .trunc
  | 7 => return .cTrunc
  | 8 => return .inTrunc
  | 9 => return .quotIn
  | 10 => return .inlP
  | 11 => return .inrP
  | 12 => return .succ
  | 13 => return .inl
  | 14 => return .inr
  | 15 => return .fst
  | 16 => return .snd
  | _ => failure

def getBinOp : Get EBinOp := do
  match ← getNat with
  | 0 => return .sum
  | 1 => return .cSum
  | 2 => return .cons
  | 3 => return .pair
  | 4 => return .app
  | 5 => return .ann
  | _ => failure

def getMode : Get BinderMode := do
  match ← getNat with
  | 0 => return .explicit
  | 1 => return .implicit
  | 2 => return .inst
  | _ => failure

def getInterfaceNode : Nat → Get Value
  | 0 => return .name ((← getList getNat).map Char.ofNat)
  | 1 => return .modName (← getList getName)
  | 2 => return .elvl .zero
  | 3 => return .elvl (.succ (← getELvl))
  | 4 => return .elvl (.lmax (← getELvl) (← getELvl))
  | 5 => return .elvl (.lparam (← getName))
  | 6 => return .elvls (← getList getELvl)
  | 7 => return .edim .zero
  | 8 => return .edim .one
  | 9 => return .edim (.var (← getNat))
  | 10 => return .ecof (.eq (← getEDim) (← getEDim))
  | 11 => return .ecof (.or (← getECof) (← getECof))
  | 12 => return .ecof (.and (← getECof) (← getECof))
  | 13 => return .ecof (.all (← getECof))
  | 14 => return .leaf .empty
  | 15 => return .leaf .unit
  | 16 => return .leaf .bool
  | 17 => return .leaf .nat
  | 18 => return .leaf .s1
  | 19 => return .leaf (.u (← getELvl))
  | 20 => return .leaf (.cEmpty (← getELvl))
  | 21 => return .leaf (.cUnit (← getELvl))
  | 22 => return .leaf (.cBool (← getELvl))
  | 23 => return .leaf (.cNat (← getELvl))
  | 24 => return .leaf (.cS1 (← getELvl))
  | 25 => return .leaf (.cU (← getELvl) (← getELvl))
  | 26 => return .leaf .tt
  | 27 => return .leaf .true
  | 28 => return .leaf .false
  | 29 => return .leaf .zero
  | 30 => return .leaf .nil
  | 31 => return .leaf .base
  | 32 => return .leaf .north
  | 33 => return .leaf .south
  | 34 => return .leaf .abort
  | 35 => return .leaf (.natLit (← getNat))
  | 36 => return .leaf (.gvar none (← getName) (← getELvls))
  | 37 => return .leaf (.gvar (some (← getModName)) (← getName) (← getELvls))
  | 38 => return .tm (.leaf (← getLeaf))
  | 39 => return .tm (.unOp (← getUnOp) (← getTm))
  | 40 => return .tm (.binOp (← getBinOp) (← getTm) (← getTm))
  | 41 => return .tm (.lvar (← getNat))
  | 42 => return .tm (.loop (← getEDim))
  | 43 => return .tm (.merid (← getTm) (← getEDim))
  | 44 => return .tm (.squash (← getTm) (← getTm) (← getEDim))
  | 45 => return .tm (.pi (← getMode) (← getName) (← getTm) (← getTm))
  | 46 => return .tm (.sigma (← getName) (← getTm) (← getTm))
  | 47 => return .tm (.pathP (← getName) (← getTm) (← getTm) (← getTm))
  | 48 => return .tm (.cPi (← getName) (← getTm) (← getTm))
  | 49 => return .tm (.cSigma (← getName) (← getTm) (← getTm))
  | 50 => return .tm (.cPathP (← getName) (← getTm) (← getTm) (← getTm))
  | 51 => return .tm (.id (← getTm) (← getTm) (← getTm))
  | 52 => return .tm (.cId (← getTm) (← getTm) (← getTm))
  | 53 => return .tm (.idIn (← getECof) (← getTm))
  | 54 => return .tm (.quot (← getTm) (← getName) (← getName) (← getTm))
  | 55 => return .tm (.cQuot (← getTm) (← getName) (← getName) (← getTm))
  | 56 => return .tm (.quotEq (← getTm) (← getTm) (← getTm) (← getEDim))
  | 57 => return .tm (.quotTrunc (← getTm) (← getTm) (← getTm) (← getTm) (← getEDim) (← getEDim))
  | 58 => return .tm (.pushout (← getTm) (← getTm) (← getTm) (← getTm) (← getTm))
  | 59 => return .tm (.cPushout (← getTm) (← getTm) (← getTm) (← getTm) (← getTm))
  | 60 => return .tm (.glueP (← getTm) (← getTm) (← getTm) (← getEDim))
  | 61 => return .tm (.lam (← getName) (← getTm) (← getTm))
  | 62 => return .tm (.plam (← getName) (← getTm))
  | 63 => return .tm (.papp (← getTm) (← getEDim))
  | 64 => return .tm (.split (← getECof) (← getTm) (← getECof) (← getTm))
  | 65 => return .tm (.glue (← getECof) (← getTm) (← getTm) (← getTm))
  | 66 => return .tm (.cGlue (← getECof) (← getTm) (← getTm) (← getTm))
  | 67 => return .tm (.glueTm (← getECof) (← getTm) (← getTm) (← getTm) (← getTm) (← getTm))
  | 68 => return .tm (.unglue (← getECof) (← getTm) (← getTm) (← getTm))
  | 69 => return .tm (.com (← getName) (← getTm) (← getEDim) (← getEDim) (← getECof) (← getName)
      (← getTm) (← getTm))
  | 70 => return .tm (.fhcom (← getTm) (← getEDim) (← getEDim) (← getECof) (← getName) (← getTm)
      (← getTm))
  | 71 => return .tm (.coe (← getName) (← getTm) (← getEDim) (← getEDim) (← getTm))
  | 72 => return .tm (.coeSusp (← getName) (← getTm) (← getEDim) (← getEDim) (← getTm))
  | 73 => return .tm (.coeTrunc (← getName) (← getTm) (← getEDim) (← getEDim) (← getTm))
  | 74 => return .tm (.coeId (← getName) (← getTm) (← getTm) (← getTm) (← getEDim) (← getEDim)
      (← getTm))
  | 75 => return .tm (.coeQuot (← getName) (← getTm) (← getName) (← getName) (← getTm)
      (← getEDim) (← getEDim) (← getTm))
  | 76 => return .tm (.coePushout (← getName) (← getTm) (← getTm) (← getTm) (← getTm) (← getTm)
      (← getEDim) (← getEDim) (← getTm))
  | 77 => return .tm (.hcom (← getTm) (← getEDim) (← getEDim) (← getECof) (← getName) (← getTm)
      (← getTm))
  | 78 => return .tm (.emptyRec (← getName) (← getTm) (← getTm))
  | 79 => return .tm (.boolRec (← getName) (← getTm) (← getTm) (← getTm) (← getTm))
  | 80 => return .tm (.natRec (← getName) (← getTm) (← getTm) (← getName) (← getName) (← getTm)
      (← getTm))
  | 81 => return .tm (.sumRec (← getName) (← getTm) (← getName) (← getTm) (← getName) (← getTm)
      (← getTm))
  | 82 => return .tm (.listRec (← getName) (← getTm) (← getTm) (← getName) (← getName)
      (← getName) (← getTm) (← getTm))
  | 83 => return .tm (.s1Rec (← getName) (← getTm) (← getTm) (← getName) (← getTm) (← getTm))
  | 84 => return .tm (.suspRec (← getName) (← getTm) (← getTm) (← getTm) (← getName) (← getName)
      (← getTm) (← getTm))
  | 85 => return .tm (.truncRec (← getName) (← getTm) (← getName) (← getTm) (← getTm) (← getTm))
  | 86 => return .tm (.idRec (← getName) (← getName) (← getTm) (← getTm) (← getTm) (← getTm)
      (← getTm))
  | 87 => return .tm (.quotRec (← getName) (← getTm) (← getName) (← getTm) (← getTm) (← getTm)
      (← getTm))
  | 88 => return .tm (.pushoutRec (← getName) (← getTm) (← getName) (← getTm) (← getName)
      (← getTm) (← getName) (← getName) (← getTm) (← getTm))
  | _ => failure

def getStructMeta : Get SurfaceStructMeta := return {
  paramCount := ← getNat
  parents := ← getList (return {
    fieldName := ← getName
    parentMod? := ← getOption getModName
    parentName := ← getName })
  ownFields := ← getList getName }

def getBool : Get Bool := do
  match ← getNat with
  | 0 => return false
  | 1 => return true
  | _ => failure

def getGlobal : Get GlobalInfo := return {
  mod := ← getModName
  name := ← getName
  levelParams := ← getList getName
  ty := ← getTm
  modes := ← getList getMode
  body? := ← getOption getTm
  structMeta? := ← getOption getStructMeta
  isInstance := ← getBool }

def getInterface : Get Interface := return {
  name := ← getModName
  imports := ← getList getModName
  globals := ← getList getGlobal }

def decodeInterface (b : ByteArray) : Except ReadErr Interface :=
  decode .interface getInterfaceNode getInterface b

def sameGlobal (a b : GlobalInfo) : Bool :=
  a.mod == b.mod && a.name == b.name && a.levelParams == b.levelParams && a.ty == b.ty &&
    a.modes == b.modes && a.body? == b.body? && a.structMeta? == b.structMeta? &&
    a.isInstance == b.isInstance

def Interface.same (a b : Interface) : Bool :=
  a.name == b.name && a.imports == b.imports && a.globals.length == b.globals.length &&
    (a.globals.zip b.globals).all fun (x, y) => sameGlobal x y

/-- The interface file of a module, or `none` if an entry has an unsolved hole. Like `encodeCore`,
    it reads the file back and compares. The comparison is a test and no theorem covers it, because
    the elaborator is not trusted. -/
def encodeInterface (i : Interface) : Option ByteArray := do
  let b ← encode .interface (emitInterface i)
  match decodeInterface b with
  | .ok i' => if i'.same i then some b else none
  | .error _ => none

end Feijoa.Frontend.ObjectFile
