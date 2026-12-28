import Feijoa.Frontend.ObjectFile.Core
import Feijoa.Frontend.ObjectFile.Interface
import Feijoa.Frontend.Resolve.Link.Interface

/-!
# Checked Interfaces and Check Records (`Feijoa.Frontend.ObjectFile.Checked`)

A checked interface (`.fjk`) holds what the matcher and the kernel need to know about a module to
check one that imports it. A check record (`.fjr`) says which checked interfaces a check read, and
which one it wrote. `feijoa check-module` writes both. `docs/design/object-files.md` explains the design.

A term of the kernel's syntax belongs to a scope, `d` dimension variables and `n` term variables.
Each node says its scope first, so the reader can tell that a term fits where it is used.
-/

namespace Feijoa.Frontend.ObjectFile

open Feijoa.Syntax
open Feijoa.Frontend.Surface

/-- What a checked interface holds. -/
structure CheckedFile where
  /-- For name lookup and the kernel. -/
  checked : CheckedInterface
  /-- The modules that this one imports directly, in source order. -/
  imports : List ModName
  /-- For the matcher: the entries of the module's declarations, the last one first. -/
  entries : SurfaceMetaEnv
  deriving DecidableEq

/-- The matcher's part of a checked interface. -/
def CheckedFile.matcher (f : CheckedFile) : MatchInterface where
  name := f.checked.name
  imports := f.imports
  entries := f.entries

/-- What a check record holds, for the join to compare with the other modules' records and checked
    interfaces. A digest is the SHA-256 of a file. -/
structure CheckRecord where
  name : ModName
  /-- The bound on recursion that the check ran with (`--fuel`). -/
  fuel : Nat
  /-- The digest of the interface file that was written with the module's core file, and those of the
      interface files that the core was elaborated against. The core file records them. The check of
      one module cannot compare them, because it reads no other core file. -/
  interface : ByteArray
  imports : List (ModName × ByteArray)
  /-- The digest of the checked interface that the check wrote. -/
  written : ByteArray
  /-- The modules whose checked interfaces the check read, in that order, with their digests. -/
  read : List (ModName × ByteArray)
  deriving DecidableEq

/-! ## Writing -/

def putKLvl : Lvl → Put Nat
  | .zero => node 2 []
  | .succ l => do node 3 [← putKLvl l]
  | .lmax a b => do node 4 [← putKLvl a, ← putKLvl b]
  | .lvar i => node 5 [i]

def putKLvls (ls : List Lvl) : Put Nat := putList 6 putKLvl ls

def putKDim {d : Nat} : Dim d → Put Nat
  | .zero => node 7 [d]
  | .one => node 8 [d]
  | .var i => node 9 [d, i.val]

def putKCof : {d : Nat} → Cof d → Put Nat
  | d, .ceq r s => do node 10 [d, ← putKDim r, ← putKDim s]
  | d, .cor a b => do node 11 [d, ← putKCof a, ← putKCof b]
  | d, .cand a b => do node 12 [d, ← putKCof a, ← putKCof b]
  | d, .call a => do node 13 [d, ← putKCof a]

def codeTyUnOp : TyUnOp → Nat
  | .list => 0
  | .susp => 1
  | .trunc => 2

def codeBinderKind : BinderKind → Nat
  | .pi => 0
  | .sigma => 1

def codeTmUnOp : TmUnOp → Nat
  | .succ => 0
  | .inl => 1
  | .inr => 2
  | .fst => 3
  | .snd => 4
  | .lift => 5
  | .cList => 6
  | .cSusp => 7
  | .inTrunc => 8
  | .cTrunc => 9
  | .quotIn => 10
  | .inlP => 11
  | .inrP => 12

def codeTmBinOp : TmBinOp → Nat
  | .app => 0
  | .pair => 1
  | .cSum => 2
  | .cons => 3

def codeTmDim1Op : TmDim1Op → Nat
  | .papp => 0
  | .merid => 1

def codeTmTriDim1Op : TmTriDim1Op → Nat
  | .quotEq => 0
  | .glueP => 1

def tyLeafFields : TyLeaf → Put (List Nat)
  | .empty => return [0]
  | .unit => return [1]
  | .bool => return [2]
  | .nat => return [3]
  | .s1 => return [4]
  | .u l => return [5, ← putKLvl l]

def tmLeafFields : TmLeaf → Put (List Nat)
  | .tt => return [0]
  | .true => return [1]
  | .false => return [2]
  | .zero => return [3]
  | .abort => return [4]
  | .nil => return [5]
  | .base => return [6]
  | .north => return [7]
  | .south => return [8]
  | .natLit k => return [9, k]
  | .cEmpty l => return [10, ← putKLvl l]
  | .cUnit l => return [11, ← putKLvl l]
  | .cBool l => return [12, ← putKLvl l]
  | .cNat l => return [13, ← putKLvl l]
  | .cS1 l => return [14, ← putKLvl l]
  | .cU l j => return [15, ← putKLvl l, ← putKLvl j]

mutual
def putKTy : {d n : Nat} → Ty d n → Put Nat
  | d, n, .leaf k => do node 14 (d :: n :: (← tyLeafFields k))
  | d, n, .unOp op A => do node 15 [d, n, codeTyUnOp op, ← putKTy A]
  | d, n, .sum A B => do node 16 [d, n, ← putKTy A, ← putKTy B]
  | d, n, .binder op A B => do node 17 [d, n, codeBinderKind op, ← putKTy A, ← putKTy B]
  | d, n, .pathP A a0 a1 => do node 18 [d, n, ← putKTy A, ← putKTm a0, ← putKTm a1]
  | d, n, .el a => do node 19 [d, n, ← putKTm a]
  | d, n, .glue φ T e B => do node 20 [d, n, ← putKCof φ, ← putKTy T, ← putKTm e, ← putKTy B]
  | d, n, .id A a0 a1 => do node 21 [d, n, ← putKTy A, ← putKTm a0, ← putKTm a1]
  | d, n, .quot A R => do node 22 [d, n, ← putKTy A, ← putKTy R]
  | d, n, .pushout A B C f g => do node 23 [d, n, ← putKTy A, ← putKTy B, ← putKTy C, ← putKTm f,
        ← putKTm g]

def putKTm : {d n : Nat} → Tm d n → Put Nat
  | d, n, .var x => do node 24 [d, n, x.val]
  | d, n, .const c ls => do node 25 [d, n, c, ← putKLvls ls]
  | d, n, .leaf k => do node 26 (d :: n :: (← tmLeafFields k))
  | d, n, .unOp op t => do node 27 [d, n, codeTmUnOp op, ← putKTm t]
  | d, n, .binOp op a b => do node 28 [d, n, codeTmBinOp op, ← putKTm a, ← putKTm b]
  | d, n, .cBinder op a b => do node 29 [d, n, codeBinderKind op, ← putKTm a, ← putKTm b]
  | d, n, .dim1 op t r => do node 30 [d, n, codeTmDim1Op op, ← putKTm t, ← putKDim r]
  | d, n, .triDim1 op a b c r => do node 31 [d, n, codeTmTriDim1Op op, ← putKTm a, ← putKTm b,
        ← putKTm c, ← putKDim r]
  | d, n, .coeHit A r r' b => do node 32 [d, n, ← putKTy A, ← putKDim r, ← putKDim r', ← putKTm b]
  | d, n, .emptyRec C t => do node 33 [d, n, ← putKTy C, ← putKTm t]
  | d, n, .boolRec C t u0 u1 => do node 34 [d, n, ← putKTy C, ← putKTm t, ← putKTm u0, ← putKTm u1]
  | d, n, .natRec C z s t => do node 35 [d, n, ← putKTy C, ← putKTm z, ← putKTm s, ← putKTm t]
  | d, n, .sumRec C u v t => do node 36 [d, n, ← putKTy C, ← putKTm u, ← putKTm v, ← putKTm t]
  | d, n, .lam A t => do node 37 [d, n, ← putKTy A, ← putKTm t]
  | d, n, .plam t => do node 38 [d, n, ← putKTm t]
  | d, n, .split φ t ψ u => do node 39 [d, n, ← putKCof φ, ← putKTm t, ← putKCof ψ, ← putKTm u]
  | d, n, .com A r r' φ t b => do node 40 [d, n, ← putKTy A, ← putKDim r, ← putKDim r',
        ← putKCof φ, ← putKTm t, ← putKTm b]
  | d, n, .fhcom A r r' φ t b => do node 41 [d, n, ← putKTy A, ← putKDim r, ← putKDim r',
        ← putKCof φ, ← putKTm t, ← putKTm b]
  | d, n, .ann t A => do node 42 [d, n, ← putKTm t, ← putKTy A]
  | d, n, .cPathP a a0 a1 => do node 43 [d, n, ← putKTm a, ← putKTm a0, ← putKTm a1]
  | d, n, .cGlue φ t e b => do node 44 [d, n, ← putKCof φ, ← putKTm t, ← putKTm e, ← putKTm b]
  | d, n, .glueTm φ T e B t a => do node 45 [d, n, ← putKCof φ, ← putKTy T, ← putKTm e, ← putKTy B,
        ← putKTm t, ← putKTm a]
  | d, n, .unglue φ e B g => do node 46 [d, n, ← putKCof φ, ← putKTm e, ← putKTy B, ← putKTm g]
  | d, n, .listRec C z c xs => do node 47 [d, n, ← putKTy C, ← putKTm z, ← putKTm c, ← putKTm xs]
  | d, n, .loop r => do node 48 [d, n, ← putKDim r]
  | d, n, .s1Rec C b l x => do node 49 [d, n, ← putKTy C, ← putKTm b, ← putKTm l, ← putKTm x]
  | d, n, .suspRec C nTerm sTerm m x => do node 50 [d, n, ← putKTy C, ← putKTm nTerm,
        ← putKTm sTerm, ← putKTm m, ← putKTm x]
  | d, n, .squash x y r => do node 51 [d, n, ← putKTm x, ← putKTm y, ← putKDim r]
  | d, n, .truncRec C f sq x => do node 52 [d, n, ← putKTy C, ← putKTm f, ← putKTm sq, ← putKTm x]
  | d, n, .idIn φ p => do node 53 [d, n, ← putKCof φ, ← putKTm p]
  | d, n, .idRec A a0 C dTerm e => do node 54 [d, n, ← putKTy A, ← putKTm a0, ← putKTy C,
        ← putKTm dTerm, ← putKTm e]
  | d, n, .cId a a0 a1 => do node 55 [d, n, ← putKTm a, ← putKTm a0, ← putKTm a1]
  | d, n, .quotTrunc x y p q r s => do node 56 [d, n, ← putKTm x, ← putKTm y, ← putKTm p,
        ← putKTm q, ← putKDim r, ← putKDim s]
  | d, n, .quotRec C f eq tr x => do node 57 [d, n, ← putKTy C, ← putKTm f, ← putKTm eq,
        ← putKTm tr, ← putKTm x]
  | d, n, .cQuot a r => do node 58 [d, n, ← putKTm a, ← putKTm r]
  | d, n, .pushoutRec M fl fr fg x => do node 59 [d, n, ← putKTy M, ← putKTm fl, ← putKTm fr,
        ← putKTm fg, ← putKTm x]
  | d, n, .cPushout a b c f g => do node 60 [d, n, ← putKTm a, ← putKTm b, ← putKTm c, ← putKTm f,
        ← putKTm g]
end

def emitIfaceDecl (d : IfaceDecl) : Put Unit := do
  emitName d.name
  emit (kindCode d.kind)
  emit d.core.levelParams
  emit (← putKTy d.core.ty)
  match d.core.kind with
  | .axiomDecl => emit 0
  | .defDecl b => do emit 1; emit (← putKTm b)
  | .opaqueDecl b => do emit 2; emit (← putKTm b)
  emitList d.axioms emit

def emitEntry (e : SurfaceMetaEntry) : Put Unit := do
  emitModName e.mod
  emitName e.name
  emitList e.modes fun m => emit (modeCode m)
  emit e.levelArity
  emitList e.structMeta?.toList emitStructMeta
  emit e.isInstance.toNat

def emitChecked (f : CheckedFile) : Put Unit := do
  emitModName f.checked.name
  emitList f.imports emitModName
  emitList f.checked.refs fun (m, x) => do
    emitModName m
    emitName x
  emitList f.checked.decls emitIfaceDecl
  emitList f.entries emitEntry

def emitDigests (l : List (ModName × ByteArray)) : Put Unit :=
  emitList l fun (m, digest) => do
    emitModName m
    emitBytes digest

def emitRecord (r : CheckRecord) : Put Unit := do
  emitModName r.name
  emit r.fuel
  emitBytes r.interface
  emitDigests r.imports
  emitBytes r.written
  emitDigests r.read

/-! ## Reading -/

def getKLvl : Get Lvl := do
  let .klvl l ← getValue | failure
  return l

def getKLvls : Get (List Lvl) := do
  let .klvls ls ← getValue | failure
  return ls

def getKDim (d : Nat) : Get (Dim d) := do
  let .kdim d' r ← getValue | failure
  if h : d' = d then return h ▸ r else failure

def getKCof (d : Nat) : Get (Cof d) := do
  let .kcof d' φ ← getValue | failure
  if h : d' = d then return h ▸ φ else failure

def getKTy (d n : Nat) : Get (Ty d n) := do
  let .kty d' n' A ← getValue | failure
  if h : d' = d ∧ n' = n then return h.1 ▸ h.2 ▸ A else failure

def getKTm (d n : Nat) : Get (Tm d n) := do
  let .ktm d' n' t ← getValue | failure
  if h : d' = d ∧ n' = n then return h.1 ▸ h.2 ▸ t else failure

def getFin (n : Nat) : Get (Fin n) := do
  let i ← getNat
  if h : i < n then return ⟨i, h⟩ else failure

def getTyUnOp : Get TyUnOp := do
  match ← getNat with
  | 0 => return .list
  | 1 => return .susp
  | 2 => return .trunc
  | _ => failure

def getBinderKind : Get BinderKind := do
  match ← getNat with
  | 0 => return .pi
  | 1 => return .sigma
  | _ => failure

def getTmUnOp : Get TmUnOp := do
  match ← getNat with
  | 0 => return .succ
  | 1 => return .inl
  | 2 => return .inr
  | 3 => return .fst
  | 4 => return .snd
  | 5 => return .lift
  | 6 => return .cList
  | 7 => return .cSusp
  | 8 => return .inTrunc
  | 9 => return .cTrunc
  | 10 => return .quotIn
  | 11 => return .inlP
  | 12 => return .inrP
  | _ => failure

def getTmBinOp : Get TmBinOp := do
  match ← getNat with
  | 0 => return .app
  | 1 => return .pair
  | 2 => return .cSum
  | 3 => return .cons
  | _ => failure

def getTmDim1Op : Get TmDim1Op := do
  match ← getNat with
  | 0 => return .papp
  | 1 => return .merid
  | _ => failure

def getTmTriDim1Op : Get TmTriDim1Op := do
  match ← getNat with
  | 0 => return .quotEq
  | 1 => return .glueP
  | _ => failure

def getTyLeaf : Get TyLeaf := do
  match ← getNat with
  | 0 => return .empty
  | 1 => return .unit
  | 2 => return .bool
  | 3 => return .nat
  | 4 => return .s1
  | 5 => return .u (← getKLvl)
  | _ => failure

def getTmLeaf : Get TmLeaf := do
  match ← getNat with
  | 0 => return .tt
  | 1 => return .true
  | 2 => return .false
  | 3 => return .zero
  | 4 => return .abort
  | 5 => return .nil
  | 6 => return .base
  | 7 => return .north
  | 8 => return .south
  | 9 => return .natLit (← getNat)
  | 10 => return .cEmpty (← getKLvl)
  | 11 => return .cUnit (← getKLvl)
  | 12 => return .cBool (← getKLvl)
  | 13 => return .cNat (← getKLvl)
  | 14 => return .cS1 (← getKLvl)
  | 15 => return .cU (← getKLvl) (← getKLvl)
  | _ => failure

def getCheckedNode : Nat → Get Value
  | 0 => return .name ((← getList getNat).map Char.ofNat)
  | 1 => return .modName (← getList getName)
  | 2 => return .klvl .zero
  | 3 => return .klvl (.succ (← getKLvl))
  | 4 => return .klvl (.lmax (← getKLvl) (← getKLvl))
  | 5 => return .klvl (.lvar (← getNat))
  | 6 => return .klvls (← getList getKLvl)
  | 7 => return .kdim (← getNat) .zero
  | 8 => return .kdim (← getNat) .one
  | 9 => do
      let d ← getNat
      return .kdim d (.var (← getFin d))
  | 10 => do
      let d ← getNat
      return .kcof d (.ceq (← getKDim d) (← getKDim d))
  | 11 => do
      let d ← getNat
      return .kcof d (.cor (← getKCof d) (← getKCof d))
  | 12 => do
      let d ← getNat
      return .kcof d (.cand (← getKCof d) (← getKCof d))
  | 13 => do
      let d ← getNat
      return .kcof d (.call (← getKCof (d + 1)))
  | 14 => do
      let d ← getNat; let n ← getNat
      return .kty d n (.leaf (← getTyLeaf))
  | 15 => do
      let d ← getNat; let n ← getNat
      return .kty d n (.unOp (← getTyUnOp) (← getKTy d n))
  | 16 => do
      let d ← getNat; let n ← getNat
      return .kty d n (.sum (← getKTy d n) (← getKTy d n))
  | 17 => do
      let d ← getNat; let n ← getNat
      return .kty d n (.binder (← getBinderKind) (← getKTy d n) (← getKTy d (n + 1)))
  | 18 => do
      let d ← getNat; let n ← getNat
      return .kty d n (.pathP (← getKTy (d + 1) n) (← getKTm d n) (← getKTm d n))
  | 19 => do
      let d ← getNat; let n ← getNat
      return .kty d n (.el (← getKTm d n))
  | 20 => do
      let d ← getNat; let n ← getNat
      return .kty d n (.glue (← getKCof d) (← getKTy d n) (← getKTm d n) (← getKTy d n))
  | 21 => do
      let d ← getNat; let n ← getNat
      return .kty d n (.id (← getKTy d n) (← getKTm d n) (← getKTm d n))
  | 22 => do
      let d ← getNat; let n ← getNat
      return .kty d n (.quot (← getKTy d n) (← getKTy d (n + 2)))
  | 23 => do
      let d ← getNat; let n ← getNat
      return .kty d n (.pushout (← getKTy d n) (← getKTy d n) (← getKTy d n) (← getKTm d n)
        (← getKTm d n))
  | 24 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.var (← getFin n))
  | 25 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.const (← getNat) (← getKLvls))
  | 26 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.leaf (← getTmLeaf))
  | 27 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.unOp (← getTmUnOp) (← getKTm d n))
  | 28 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.binOp (← getTmBinOp) (← getKTm d n) (← getKTm d n))
  | 29 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.cBinder (← getBinderKind) (← getKTm d n) (← getKTm d (n + 1)))
  | 30 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.dim1 (← getTmDim1Op) (← getKTm d n) (← getKDim d))
  | 31 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.triDim1 (← getTmTriDim1Op) (← getKTm d n) (← getKTm d n) (← getKTm d n)
        (← getKDim d))
  | 32 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.coeHit (← getKTy (d + 1) n) (← getKDim d) (← getKDim d) (← getKTm d n))
  | 33 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.emptyRec (← getKTy d (n + 1)) (← getKTm d n))
  | 34 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.boolRec (← getKTy d (n + 1)) (← getKTm d n) (← getKTm d n) (← getKTm d n))
  | 35 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.natRec (← getKTy d (n + 1)) (← getKTm d n) (← getKTm d (n + 2))
        (← getKTm d n))
  | 36 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.sumRec (← getKTy d (n + 1)) (← getKTm d (n + 1)) (← getKTm d (n + 1))
        (← getKTm d n))
  | 37 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.lam (← getKTy d n) (← getKTm d (n + 1)))
  | 38 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.plam (← getKTm (d + 1) n))
  | 39 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.split (← getKCof d) (← getKTm d n) (← getKCof d) (← getKTm d n))
  | 40 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.com (← getKTy (d + 1) n) (← getKDim d) (← getKDim d) (← getKCof d)
        (← getKTm (d + 1) n) (← getKTm d n))
  | 41 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.fhcom (← getKTy d n) (← getKDim d) (← getKDim d) (← getKCof d)
        (← getKTm (d + 1) n) (← getKTm d n))
  | 42 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.ann (← getKTm d n) (← getKTy d n))
  | 43 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.cPathP (← getKTm (d + 1) n) (← getKTm d n) (← getKTm d n))
  | 44 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.cGlue (← getKCof d) (← getKTm d n) (← getKTm d n) (← getKTm d n))
  | 45 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.glueTm (← getKCof d) (← getKTy d n) (← getKTm d n) (← getKTy d n)
        (← getKTm d n) (← getKTm d n))
  | 46 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.unglue (← getKCof d) (← getKTm d n) (← getKTy d n) (← getKTm d n))
  | 47 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.listRec (← getKTy d (n + 1)) (← getKTm d n) (← getKTm d (n + 3))
        (← getKTm d n))
  | 48 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.loop (← getKDim d))
  | 49 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.s1Rec (← getKTy d (n + 1)) (← getKTm d n) (← getKTm (d + 1) n)
        (← getKTm d n))
  | 50 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.suspRec (← getKTy d (n + 1)) (← getKTm d n) (← getKTm d n)
        (← getKTm (d + 1) (n + 1)) (← getKTm d n))
  | 51 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.squash (← getKTm d n) (← getKTm d n) (← getKDim d))
  | 52 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.truncRec (← getKTy d (n + 1)) (← getKTm d (n + 1)) (← getKTm d n)
        (← getKTm d n))
  | 53 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.idIn (← getKCof d) (← getKTm d n))
  | 54 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.idRec (← getKTy d n) (← getKTm d n) (← getKTy d (n + 2)) (← getKTm d n)
        (← getKTm d n))
  | 55 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.cId (← getKTm d n) (← getKTm d n) (← getKTm d n))
  | 56 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.quotTrunc (← getKTm d n) (← getKTm d n) (← getKTm d n) (← getKTm d n)
        (← getKDim d) (← getKDim d))
  | 57 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.quotRec (← getKTy d (n + 1)) (← getKTm d (n + 1)) (← getKTm d n)
        (← getKTm d n) (← getKTm d n))
  | 58 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.cQuot (← getKTm d n) (← getKTm d (n + 2)))
  | 59 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.pushoutRec (← getKTy d (n + 1)) (← getKTm d (n + 1)) (← getKTm d (n + 1))
        (← getKTm (d + 1) (n + 1)) (← getKTm d n))
  | 60 => do
      let d ← getNat; let n ← getNat
      return .ktm d n (.cPushout (← getKTm d n) (← getKTm d n) (← getKTm d n) (← getKTm d n)
        (← getKTm d n))
  | _ => failure

def getDeclKind : Get DeclKind := do
  match ← getNat with
  | 0 => return .axiomDecl
  | 1 => return .defDecl (← getKTm 0 0)
  | 2 => return .opaqueDecl (← getKTm 0 0)
  | _ => failure

def getIfaceDecl : Get IfaceDecl := do
  let name ← getName
  let kind ← getKind
  let levelParams ← getNat
  let ty ← getKTy 0 0
  let body ← getDeclKind
  return { name, kind, core := { ty, kind := body, levelParams }, axioms := ← getList getNat }

def getEntry : Get SurfaceMetaEntry := return {
  mod := ← getModName
  name := ← getName
  modes := ← getList getMode
  levelArity := ← getNat
  structMeta? := ← getOption getStructMeta
  isInstance := ← getBool }

def getChecked : Get CheckedFile := do
  let name ← getModName
  let imports ← getList getModName
  let refs ← getList (return (← getModName, ← getName))
  let decls ← getList getIfaceDecl
  return { checked := { name, refs, decls }, imports, entries := ← getList getEntry }

def getDigests : Get (List (ModName × ByteArray)) := getList (return (← getModName, ← getBytes))

def getRecord : Get CheckRecord := return {
  name := ← getModName
  fuel := ← getNat
  interface := ← getBytes
  imports := ← getDigests
  written := ← getBytes
  read := ← getDigests }

def decodeChecked (b : ByteArray) : Except ReadErr CheckedFile :=
  decode .checked getCheckedNode getChecked b

def decodeRecord (b : ByteArray) : Except ReadErr CheckRecord :=
  decode .record getCheckedNode getRecord b

/-- The bytes of a checked interface. As with a core file, they are read back before they are
    returned. -/
def encodeChecked (f : CheckedFile) : Option ByteArray := do
  readsBack decodeChecked f (← encode .checked (emitChecked f))

/-- The bytes of a check record, read back in the same way. -/
def encodeRecord (r : CheckRecord) : Option ByteArray := do
  readsBack decodeRecord r (← encode .record (emitRecord r))

/-! ## What is written reads back -/

/-- **A checked interface reads back as it was written.** -/
theorem decodeChecked_encodeChecked {f : CheckedFile} {b : ByteArray}
    (h : encodeChecked f = some b) : decodeChecked b = .ok f := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  exact readsBack_ok h

/-- **A check record reads back as it was written.** -/
theorem decodeRecord_encodeRecord {r : CheckRecord} {b : ByteArray}
    (h : encodeRecord r = some b) : decodeRecord b = .ok r := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  exact readsBack_ok h

end Feijoa.Frontend.ObjectFile
