import Feijoa.Frontend.Resolve.Graph
import Feijoa.Syntax.Subst

namespace Feijoa.Frontend

open Feijoa.Syntax Feijoa.Frontend.Surface

/-- The kernel dimension for a core dimension under `d` dimension binders. -/
def elabDim (d : Nat) (sp : Span) : EDim → Except FrontErr (Dim d)
  | .zero => .ok .zero
  | .one => .ok .one
  | .var i => if h : i < d then .ok (.var ⟨i, h⟩) else .error (.unboundVar sp)

/-- The kernel cofibration for a core one. -/
def elabCof (d : Nat) (sp : Span) : ECof → Except FrontErr (Cof d)
  | .eq sr ss => do
      let r ← elabDim d sp sr
      let s ← elabDim d sp ss
      .ok (.ceq r s)
  | .or sa sb => do
      let a ← elabCof d sp sa
      let b ← elabCof d sp sb
      .ok (.cor a b)
  | .and sa sb => do
      let a ← elabCof d sp sa
      let b ← elabCof d sp sb
      .ok (.cand a b)
  | .all sa => do
      let a ← elabCof (d + 1) sp sa
      .ok (.call a)

/-- The kernel level for a core one, whose parameters are the declaration's, `lctx`. -/
def elabLvl (lctx : List Name) (sp : Span) : ELvl → Except FrontErr Lvl
  | .zero => .ok .zero
  | .lparam x =>
      match lookupLocal lctx x with
      | some i => .ok (.lvar i.val)
      | none => .error (.unknownLevelVar sp x)
  | .succ sl => do
      let l ← elabLvl lctx sp sl
      .ok (.succ l)
  | .lmax sa sb => do
      let a ← elabLvl lctx sp sa
      let b ← elabLvl lctx sp sb
      .ok (.lmax a b)
  | .lmeta _ => .error (.expectedLevel sp)

/-- Elaborate a list of core universe levels against `lctx`. -/
def elabLvls (lctx : List Name) (sp : Span) : List ELvl → Except FrontErr (List Lvl)
  | [] => .ok []
  | sl :: rest => do
      let l ← elabLvl lctx sp sl
      let ls ← elabLvls lctx sp rest
      .ok (l :: ls)


def hasName (x : Name) : List Name → Bool
  | [] => false
  | y :: ys => if x = y then true else hasName x ys

/-- Check that declaration level parameters are pairwise distinct. -/
def checkDistinctNames (sp : Span) : List Name → Except FrontErr Unit
  | [] => .ok ()
  | x :: xs =>
      if hasName x xs then .error (.duplicateLevelParam sp x)
      else checkDistinctNames sp xs

mutual
  /-- Structurally recursive core type elaborator. -/
  def elabTy (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) (sp : Span) (d n : Nat) :
      ETm → Except FrontErr (Ty d n)
    | .leaf .empty => .ok .empty
    | .leaf .unit => .ok .unit
    | .leaf .bool => .ok .bool
    | .leaf .nat => .ok .nat
    | .binOp .sum sA sB => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        let B ← elabTy syms curMod impMods lctx sp d n sB
        .ok (.sum A B)
    | .pi _ _ sA sB => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        let B ← elabTy syms curMod impMods lctx sp d (n + 1) sB
        .ok (.pi A B)
    | .sigma _ sA sB => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        let B ← elabTy syms curMod impMods lctx sp d (n + 1) sB
        .ok (.sigma A B)
    | .pathP _ sA sa0 sa1 => do
        let A ← elabTy syms curMod impMods lctx sp (d + 1) n sA
        let a0 ← elabTm syms curMod impMods lctx sp d n sa0
        let a1 ← elabTm syms curMod impMods lctx sp d n sa1
        .ok (.pathP A a0 a1)
    | .leaf (.u sl) => do
        let l ← elabLvl lctx sp sl
        .ok (.u l)
    | .unOp .el sa => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        .ok (.el a)
    | .glue sφ sT se sB => do
        let φ ← elabCof d sp sφ
        let T ← elabTy syms curMod impMods lctx sp d n sT
        let e ← elabTm syms curMod impMods lctx sp d n se
        let B ← elabTy syms curMod impMods lctx sp d n sB
        .ok (.glue φ T e B)
    | .unOp .list sA => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        .ok (.list A)
    | .leaf .s1 => .ok .s1
    | .unOp .susp sA => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        .ok (.susp A)
    | .unOp .trunc sA => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        .ok (.trunc A)
    | .id sA sa0 sa1 => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        let a0 ← elabTm syms curMod impMods lctx sp d n sa0
        let a1 ← elabTm syms curMod impMods lctx sp d n sa1
        .ok (.id A a0 a1)
    | .quot sA _ _ sR => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        let R ← elabTy syms curMod impMods lctx sp d (n + 1 + 1) sR
        .ok (.quot A R)
    | .pushout sA sB sC sf sg => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        let B ← elabTy syms curMod impMods lctx sp d n sB
        let C ← elabTy syms curMod impMods lctx sp d n sC
        let f ← elabTm syms curMod impMods lctx sp d n sf
        let g ← elabTm syms curMod impMods lctx sp d n sg
        .ok (.pushout A B C f g)
    | _ => .error (.expectedType sp)

  /-- Structurally recursive core term elaborator. -/
  def elabTm (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) (sp : Span) (d n : Nat) :
      ETm → Except FrontErr (Tm d n)
    | .lvar i => if h : i < n then .ok (.var ⟨i, h⟩) else .error (.unboundVar sp)
    | .leaf (.gvar none x sls) => do
        let c ← resolveGlobal syms curMod impMods sp x
        let ls ← elabLvls lctx sp sls
        .ok (.const c ls)
    | .leaf (.gvar (some mod) x sls) => do
        let c ← resolveQualGlobal syms curMod impMods sp mod x
        let ls ← elabLvls lctx sp sls
        .ok (.const c ls)
    | .emptyRec _ sC st => do
        let C ← elabTy syms curMod impMods lctx sp d (n + 1) sC
        let t ← elabTm syms curMod impMods lctx sp d n st
        .ok (.emptyRec C t)
    | .leaf .tt => .ok .tt
    | .leaf .true => .ok .true
    | .leaf .false => .ok .false
    | .boolRec _ sC st su0 su1 => do
        let C ← elabTy syms curMod impMods lctx sp d (n + 1) sC
        let t ← elabTm syms curMod impMods lctx sp d n st
        let u0 ← elabTm syms curMod impMods lctx sp d n su0
        let u1 ← elabTm syms curMod impMods lctx sp d n su1
        .ok (.boolRec C t u0 u1)
    | .leaf .zero => .ok .zero
    | .leaf (.natLit k) => .ok (.natLit k)
    | .unOp .succ st => do
        let t ← elabTm syms curMod impMods lctx sp d n st
        .ok (.succ t)
    | .natRec _ sC sz _ _ ss st => do
        let C ← elabTy syms curMod impMods lctx sp d (n + 1) sC
        let z ← elabTm syms curMod impMods lctx sp d n sz
        let s ← elabTm syms curMod impMods lctx sp d (n + 1 + 1) ss
        let t ← elabTm syms curMod impMods lctx sp d n st
        .ok (.natRec C z s t)
    | .unOp .inl st => do
        let t ← elabTm syms curMod impMods lctx sp d n st
        .ok (.inl t)
    | .unOp .inr st => do
        let t ← elabTm syms curMod impMods lctx sp d n st
        .ok (.inr t)
    | .sumRec _ sC _ su _ sv st => do
        let C ← elabTy syms curMod impMods lctx sp d (n + 1) sC
        let u ← elabTm syms curMod impMods lctx sp d (n + 1) su
        let v ← elabTm syms curMod impMods lctx sp d (n + 1) sv
        let t ← elabTm syms curMod impMods lctx sp d n st
        .ok (.sumRec C u v t)
    | .lam _ sA st => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        let t ← elabTm syms curMod impMods lctx sp d (n + 1) st
        .ok (.lam A t)
    | .binOp .app sf su => do
        let f ← elabTm syms curMod impMods lctx sp d n sf
        let u ← elabTm syms curMod impMods lctx sp d n su
        .ok (.app f u)
    | .binOp .pair st su => do
        let t ← elabTm syms curMod impMods lctx sp d n st
        let u ← elabTm syms curMod impMods lctx sp d n su
        .ok (.pair t u)
    | .unOp .fst sp' => do
        let p ← elabTm syms curMod impMods lctx sp d n sp'
        .ok (.fst p)
    | .unOp .snd sp' => do
        let p ← elabTm syms curMod impMods lctx sp d n sp'
        .ok (.snd p)
    | .plam _ st => do
        let t ← elabTm syms curMod impMods lctx sp (d + 1) n st
        .ok (.plam t)
    | .papp sp' sr => do
        let p ← elabTm syms curMod impMods lctx sp d n sp'
        let r ← elabDim d sp sr
        .ok (.papp p r)
    | .leaf .abort => .ok .abort
    | .split sφ st sψ su => do
        let φ ← elabCof d sp sφ
        let t ← elabTm syms curMod impMods lctx sp d n st
        let ψ ← elabCof d sp sψ
        let u ← elabTm syms curMod impMods lctx sp d n su
        .ok (.split φ t ψ u)
    | .com _ sA sr sr' sφ _ st sb => do
        let A ← elabTy syms curMod impMods lctx sp (d + 1) n sA
        let r ← elabDim d sp sr
        let r' ← elabDim d sp sr'
        let φ ← elabCof d sp sφ
        let t ← elabTm syms curMod impMods lctx sp (d + 1) n st
        let b ← elabTm syms curMod impMods lctx sp d n sb
        .ok (.com A r r' φ t b)
    | .fhcom sA sr sr' sφ _ st sb => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        let r ← elabDim d sp sr
        let r' ← elabDim d sp sr'
        let φ ← elabCof d sp sφ
        let t ← elabTm syms curMod impMods lctx sp (d + 1) n st
        let b ← elabTm syms curMod impMods lctx sp d n sb
        .ok (.fhcom A r r' φ t b)
    | .coe _ sA sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (d + 1) n sA
        let r ← elabDim d sp sr
        let r' ← elabDim d sp sr'
        let b ← elabTm syms curMod impMods lctx sp d n sb
        .ok (Tm.coe A r r' b)
    | .hcom sA sr sr' sφ _ st sb => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        let r ← elabDim d sp sr
        let r' ← elabDim d sp sr'
        let φ ← elabCof d sp sφ
        let t ← elabTm syms curMod impMods lctx sp (d + 1) n st
        let b ← elabTm syms curMod impMods lctx sp d n sb
        .ok (Tm.hcom A r r' φ t b)
    | .binOp .ann st sA => do
        let t ← elabTm syms curMod impMods lctx sp d n st
        let A ← elabTy syms curMod impMods lctx sp d n sA
        .ok (.ann t A)
    | .leaf (.cEmpty sl) => do
        let l ← elabLvl lctx sp sl
        .ok (.cEmpty l)
    | .leaf (.cUnit sl) => do
        let l ← elabLvl lctx sp sl
        .ok (.cUnit l)
    | .leaf (.cBool sl) => do
        let l ← elabLvl lctx sp sl
        .ok (.cBool l)
    | .leaf (.cNat sl) => do
        let l ← elabLvl lctx sp sl
        .ok (.cNat l)
    | .leaf (.cU sl sj) => do
        let l ← elabLvl lctx sp sl
        let j ← elabLvl lctx sp sj
        .ok (.cU l j)
    | .binOp .cSum sa sb => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        let b ← elabTm syms curMod impMods lctx sp d n sb
        .ok (.cSum a b)
    | .cPi _ sa sb => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        let b ← elabTm syms curMod impMods lctx sp d (n + 1) sb
        .ok (.cPi a b)
    | .cSigma _ sa sb => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        let b ← elabTm syms curMod impMods lctx sp d (n + 1) sb
        .ok (.cSigma a b)
    | .cPathP _ sa sa0 sa1 => do
        let a ← elabTm syms curMod impMods lctx sp (d + 1) n sa
        let a0 ← elabTm syms curMod impMods lctx sp d n sa0
        let a1 ← elabTm syms curMod impMods lctx sp d n sa1
        .ok (.cPathP a a0 a1)
    | .cGlue sφ st se sb => do
        let φ ← elabCof d sp sφ
        let t ← elabTm syms curMod impMods lctx sp d n st
        let e ← elabTm syms curMod impMods lctx sp d n se
        let b ← elabTm syms curMod impMods lctx sp d n sb
        .ok (.cGlue φ t e b)
    | .unOp .lift sa => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        .ok (.lift a)
    | .glueTm sφ sT se st sB sa => do
        let φ ← elabCof d sp sφ
        let T ← elabTy syms curMod impMods lctx sp d n sT
        let e ← elabTm syms curMod impMods lctx sp d n se
        let t ← elabTm syms curMod impMods lctx sp d n st
        let B ← elabTy syms curMod impMods lctx sp d n sB
        let a ← elabTm syms curMod impMods lctx sp d n sa
        .ok (.glueTm φ T e B t a)
    | .unglue sφ se sB sg => do
        let φ ← elabCof d sp sφ
        let e ← elabTm syms curMod impMods lctx sp d n se
        let B ← elabTy syms curMod impMods lctx sp d n sB
        let g ← elabTm syms curMod impMods lctx sp d n sg
        .ok (.unglue φ e B g)
    | .leaf .nil => .ok .nil
    | .binOp .cons sh st => do
        let h ← elabTm syms curMod impMods lctx sp d n sh
        let t ← elabTm syms curMod impMods lctx sp d n st
        .ok (.cons h t)
    | .listRec _ sC sz _ _ _ sc sxs => do
        let C ← elabTy syms curMod impMods lctx sp d (n + 1) sC
        let z ← elabTm syms curMod impMods lctx sp d n sz
        let c ← elabTm syms curMod impMods lctx sp d (n + 1 + 1 + 1) sc
        let xs ← elabTm syms curMod impMods lctx sp d n sxs
        .ok (.listRec C z c xs)
    | .unOp .cList sa => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        .ok (.cList a)
    | .leaf (.cS1 sl) => do
        let l ← elabLvl lctx sp sl
        .ok (.cS1 l)
    | .leaf .base => .ok .base
    | .loop sr => do
        let r ← elabDim d sp sr
        .ok (.loop r)
    | .s1Rec _ sC sb _ sl sx => do
        let C ← elabTy syms curMod impMods lctx sp d (n + 1) sC
        let b ← elabTm syms curMod impMods lctx sp d n sb
        let l ← elabTm syms curMod impMods lctx sp (d + 1) n sl
        let x' ← elabTm syms curMod impMods lctx sp d n sx
        .ok (.s1Rec C b l x')
    | .unOp .cSusp sa => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        .ok (.cSusp a)
    | .leaf .north => .ok .north
    | .leaf .south => .ok .south
    | .merid sa sr => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        let r ← elabDim d sp sr
        .ok (.merid a r)
    | .suspRec _ sC sn ss _ _ sm sx => do
        let C ← elabTy syms curMod impMods lctx sp d (n + 1) sC
        let nT ← elabTm syms curMod impMods lctx sp d n sn
        let sT ← elabTm syms curMod impMods lctx sp d n ss
        let m ← elabTm syms curMod impMods lctx sp (d + 1) (n + 1) sm
        let x' ← elabTm syms curMod impMods lctx sp d n sx
        .ok (.suspRec C nT sT m x')
    | .coeSusp _ sA sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (d + 1) n sA
        let r ← elabDim d sp sr
        let r' ← elabDim d sp sr'
        let b ← elabTm syms curMod impMods lctx sp d n sb
        .ok (.coeSusp A r r' b)
    | .unOp .cTrunc sa => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        .ok (.cTrunc a)
    | .unOp .inTrunc sa => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        .ok (.inTrunc a)
    | .squash sx sy sr => do
        let x ← elabTm syms curMod impMods lctx sp d n sx
        let y ← elabTm syms curMod impMods lctx sp d n sy
        let r ← elabDim d sp sr
        .ok (.squash x y r)
    | .truncRec _ sC _ sf ssq sx => do
        let C ← elabTy syms curMod impMods lctx sp d (n + 1) sC
        let f ← elabTm syms curMod impMods lctx sp d (n + 1) sf
        let sq ← elabTm syms curMod impMods lctx sp d n ssq
        let x' ← elabTm syms curMod impMods lctx sp d n sx
        .ok (.truncRec C f sq x')
    | .coeTrunc _ sA sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (d + 1) n sA
        let r ← elabDim d sp sr
        let r' ← elabDim d sp sr'
        let b ← elabTm syms curMod impMods lctx sp d n sb
        .ok (.coeTrunc A r r' b)
    | .cId sa sa0 sa1 => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        let a0 ← elabTm syms curMod impMods lctx sp d n sa0
        let a1 ← elabTm syms curMod impMods lctx sp d n sa1
        .ok (.cId a a0 a1)
    | .idIn sφ sp' => do
        let φ ← elabCof d sp sφ
        let p ← elabTm syms curMod impMods lctx sp d n sp'
        .ok (.idIn φ p)
    | .idRec _ _ sC sA sa0 sd se => do
        let A ← elabTy syms curMod impMods lctx sp d n sA
        let a0 ← elabTm syms curMod impMods lctx sp d n sa0
        let C ← elabTy syms curMod impMods lctx sp d (n + 1 + 1) sC
        let dTerm ← elabTm syms curMod impMods lctx sp d n sd
        let e ← elabTm syms curMod impMods lctx sp d n se
        .ok (.idRec A a0 C dTerm e)
    | .coeId _ sA sa0 sa1 sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (d + 1) n sA
        let a0 ← elabTm syms curMod impMods lctx sp (d + 1) n sa0
        let a1 ← elabTm syms curMod impMods lctx sp (d + 1) n sa1
        let r ← elabDim d sp sr
        let r' ← elabDim d sp sr'
        let b ← elabTm syms curMod impMods lctx sp d n sb
        .ok (.coeId A a0 a1 r r' b)
    | .cQuot sa _ _ sr => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        let r ← elabTm syms curMod impMods lctx sp d (n + 1 + 1) sr
        .ok (.cQuot a r)
    | .unOp .quotIn sa => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        .ok (.quotIn a)
    | .quotEq sa0 sa1 srel sr => do
        let a0 ← elabTm syms curMod impMods lctx sp d n sa0
        let a1 ← elabTm syms curMod impMods lctx sp d n sa1
        let rel ← elabTm syms curMod impMods lctx sp d n srel
        let r ← elabDim d sp sr
        .ok (.quotEq a0 a1 rel r)
    | .quotTrunc sx sy sp' sq sr ss => do
        let x ← elabTm syms curMod impMods lctx sp d n sx
        let y ← elabTm syms curMod impMods lctx sp d n sy
        let p ← elabTm syms curMod impMods lctx sp d n sp'
        let q ← elabTm syms curMod impMods lctx sp d n sq
        let r ← elabDim d sp sr
        let s ← elabDim d sp ss
        .ok (.quotTrunc x y p q r s)
    | .quotRec _ sC _ sf seq str sx => do
        let C ← elabTy syms curMod impMods lctx sp d (n + 1) sC
        let f ← elabTm syms curMod impMods lctx sp d (n + 1) sf
        let eq ← elabTm syms curMod impMods lctx sp d n seq
        let tr ← elabTm syms curMod impMods lctx sp d n str
        let x' ← elabTm syms curMod impMods lctx sp d n sx
        .ok (.quotRec C f eq tr x')
    | .coeQuot _ sA _ _ sR sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (d + 1) n sA
        let R ← elabTy syms curMod impMods lctx sp (d + 1) (n + 1 + 1) sR
        let r ← elabDim d sp sr
        let r' ← elabDim d sp sr'
        let b ← elabTm syms curMod impMods lctx sp d n sb
        .ok (.coeQuot A R r r' b)
    | .cPushout sa sb sc sf sg => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        let b ← elabTm syms curMod impMods lctx sp d n sb
        let c ← elabTm syms curMod impMods lctx sp d n sc
        let f ← elabTm syms curMod impMods lctx sp d n sf
        let g ← elabTm syms curMod impMods lctx sp d n sg
        .ok (.cPushout a b c f g)
    | .unOp .inlP sa => do
        let a ← elabTm syms curMod impMods lctx sp d n sa
        .ok (.inlP a)
    | .unOp .inrP sb => do
        let b ← elabTm syms curMod impMods lctx sp d n sb
        .ok (.inrP b)
    | .glueP sf sg sc sr => do
        let f ← elabTm syms curMod impMods lctx sp d n sf
        let g ← elabTm syms curMod impMods lctx sp d n sg
        let c ← elabTm syms curMod impMods lctx sp d n sc
        let r ← elabDim d sp sr
        .ok (.glueP f g c r)
    | .pushoutRec _ sM _ sfl _ sfr _ _ sfg sx => do
        let M ← elabTy syms curMod impMods lctx sp d (n + 1) sM
        let fl ← elabTm syms curMod impMods lctx sp d (n + 1) sfl
        let fr ← elabTm syms curMod impMods lctx sp d (n + 1) sfr
        let fg ← elabTm syms curMod impMods lctx sp (d + 1) (n + 1) sfg
        let x' ← elabTm syms curMod impMods lctx sp d n sx
        .ok (.pushoutRec M fl fr fg x')
    | .coePushout _ sA sB sC sf sg sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (d + 1) n sA
        let B ← elabTy syms curMod impMods lctx sp (d + 1) n sB
        let C ← elabTy syms curMod impMods lctx sp (d + 1) n sC
        let f ← elabTm syms curMod impMods lctx sp (d + 1) n sf
        let g ← elabTm syms curMod impMods lctx sp (d + 1) n sg
        let r ← elabDim d sp sr
        let r' ← elabDim d sp sr'
        let b ← elabTm syms curMod impMods lctx sp d n sb
        .ok (.coePushout A B C f g r r' b)
    | _ => .error (.expectedTerm sp)
end
/-- The kernel declaration for a core one. -/
def elabDecl (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (sd : CoreDecl) : Except FrontErr Decl := do
  checkDistinctNames sd.span sd.levelParams
  let lctx := sd.levelParams
  let ty ← elabTy syms curMod impMods lctx sd.span 0 0 sd.ty
  match sd.kind, sd.body with
  | .defDecl, some sb => do
      let body ← elabTm syms curMod impMods lctx sd.span 0 0 sb
      .ok ⟨ty, .defDecl body, lctx.length⟩
  | .opaqueDecl, some sb => do
      let body ← elabTm syms curMod impMods lctx sd.span 0 0 sb
      .ok ⟨ty, .opaqueDecl body, lctx.length⟩
  | .theoremDecl, some sb => do
      let body ← elabTm syms curMod impMods lctx sd.span 0 0 sb
      .ok ⟨ty, .opaqueDecl body, lctx.length⟩
  | .axiomDecl, none =>
      .ok ⟨ty, .axiomDecl, lctx.length⟩
  | _, _ => .error (.expectedTerm sd.span)


end Feijoa.Frontend
