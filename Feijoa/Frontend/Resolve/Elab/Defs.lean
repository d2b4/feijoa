import Feijoa.Frontend.Resolve.Graph
import Feijoa.Syntax.Subst

namespace Feijoa.Frontend

open Feijoa.Syntax

/-- Elaborate a named core dimension expression into `Dim dctx.length`. -/
def elabDim (dctx : List Name) (sp : Span) : SDim → Except FrontErr (Dim dctx.length)
  | .zero => .ok .zero
  | .one => .ok .one
  | .var x =>
      match lookupLocal dctx x with
      | some i => .ok (.var i)
      | none => .error (.unknownDimVar sp x)

/-- Elaborate a named core cofibration formula into `Cof dctx.length`. -/
def elabCof (dctx : List Name) (sp : Span) : SCof → Except FrontErr (Cof dctx.length)
  | .eq sr ss => do
      let r ← elabDim dctx sp sr
      let s ← elabDim dctx sp ss
      .ok (.ceq r s)
  | .or sa sb => do
      let a ← elabCof dctx sp sa
      let b ← elabCof dctx sp sb
      .ok (.cor a b)
  | .and sa sb => do
      let a ← elabCof dctx sp sa
      let b ← elabCof dctx sp sb
      .ok (.cand a b)
  | .all i sa => do
      let a ← elabCof (i :: dctx) sp sa
      .ok (.call a)

/-- Elaborate a named core universe level expression against declaration level parameters `lctx`. -/
def elabLvl (lctx : List Name) (sp : Span) : SLvl → Except FrontErr Lvl
  | .nat n => .ok (.ofNat n)
  | .var x =>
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

/-- Elaborate a list of named core universe levels against `lctx`. -/
def elabLvls (lctx : List Name) (sp : Span) : List SLvl → Except FrontErr (List Lvl)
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
      (lctx : List Name) (sp : Span) (dctx tctx : List Name) :
      CoreExpr → Except FrontErr (Ty dctx.length tctx.length)
    | .empty => .ok .empty
    | .unit => .ok .unit
    | .bool => .ok .bool
    | .nat => .ok .nat
    | .sum sA sB => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        .ok (.sum A B)
    | .pi x sA sB => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let B ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sB
        .ok (.pi A B)
    | .sigma x sA sB => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let B ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sB
        .ok (.sigma A B)
    | .pathP i sA sa0 sa1 => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        .ok (.pathP A a0 a1)
    | .u sl => do
        let l ← elabLvl lctx sp sl
        .ok (.u l)
    | .el sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.el a)
    | .glue sφ sT se sB => do
        let φ ← elabCof dctx sp sφ
        let T ← elabTy syms curMod impMods lctx sp dctx tctx sT
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        .ok (.glue φ T e B)
    | .list sA => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        .ok (.list A)
    | .s1 => .ok .s1
    | .susp sA => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        .ok (.susp A)
    | .trunc sA => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        .ok (.trunc A)
    | .id sA sa0 sa1 => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        .ok (.id A a0 a1)
    | .quot sA x y sR => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let R ← elabTy syms curMod impMods lctx sp dctx (y :: x :: tctx) sR
        .ok (.quot A R)
    | .pushout sA sB sC sf sg => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        let C ← elabTy syms curMod impMods lctx sp dctx tctx sC
        let f ← elabTm syms curMod impMods lctx sp dctx tctx sf
        let g ← elabTm syms curMod impMods lctx sp dctx tctx sg
        .ok (.pushout A B C f g)
    | _ => .error (.expectedType sp)

  /-- Structurally recursive core term elaborator. -/
  def elabTm (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) (sp : Span) (dctx tctx : List Name) :
      CoreExpr → Except FrontErr (Tm dctx.length tctx.length)
    | .var x sls =>
        match lookupLocal tctx x with
        | some idx =>
            match sls with
            | [] => .ok (.var idx)
            | _ :: _ => .error (.expectedTerm sp)
        | none => do
            let c ← resolveGlobal syms curMod impMods sp x
            let ls ← elabLvls lctx sp sls
            .ok (.const c ls)
    | .qvar mod x sls => do
        let c ← resolveQualGlobal syms curMod impMods sp mod x
        let ls ← elabLvls lctx sp sls
        .ok (.const c ls)
    | .emptyRec x sC st => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.emptyRec C t)
    | .tt => .ok .tt
    | .true => .ok .true
    | .false => .ok .false
    | .boolRec x sC st su0 su1 => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let u0 ← elabTm syms curMod impMods lctx sp dctx tctx su0
        let u1 ← elabTm syms curMod impMods lctx sp dctx tctx su1
        .ok (.boolRec C t u0 u1)
    | .zero => .ok .zero
    | .natLit k => .ok (.natLit k)
    | .succ st => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.succ t)
    | .natRec x sC sz k r ss st => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let z ← elabTm syms curMod impMods lctx sp dctx tctx sz
        let s ← elabTm syms curMod impMods lctx sp dctx (r :: k :: tctx) ss
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.natRec C z s t)
    | .inl st => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.inl t)
    | .inr st => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.inr t)
    | .sumRec x sC a su b sv st => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let u ← elabTm syms curMod impMods lctx sp dctx (a :: tctx) su
        let v ← elabTm syms curMod impMods lctx sp dctx (b :: tctx) sv
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.sumRec C u v t)
    | .lam x sA st => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let t ← elabTm syms curMod impMods lctx sp dctx (x :: tctx) st
        .ok (.lam A t)
    | .app sf su => do
        let f ← elabTm syms curMod impMods lctx sp dctx tctx sf
        let u ← elabTm syms curMod impMods lctx sp dctx tctx su
        .ok (.app f u)
    | .pair st su => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let u ← elabTm syms curMod impMods lctx sp dctx tctx su
        .ok (.pair t u)
    | .fst sp' => do
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        .ok (.fst p)
    | .snd sp' => do
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        .ok (.snd p)
    | .plam i st => do
        let t ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx st
        .ok (.plam t)
    | .papp sp' sr => do
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        let r ← elabDim dctx sp sr
        .ok (.papp p r)
    | .abort => .ok .abort
    | .split sφ st sψ su => do
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let ψ ← elabCof dctx sp sψ
        let u ← elabTm syms curMod impMods lctx sp dctx tctx su
        .ok (.split φ t ψ u)
    | .com i sA sr sr' sφ j st sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp (j :: dctx) tctx st
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.com A r r' φ t b)
    | .fhcom sA sr sr' sφ j st sb => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp (j :: dctx) tctx st
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.fhcom A r r' φ t b)
    | .coe i sA sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (Tm.coe A r r' b)
    | .hcom sA sr sr' sφ j st sb => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp (j :: dctx) tctx st
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (Tm.hcom A r r' φ t b)
    | .ann st sA => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        .ok (.ann t A)
    | .cEmpty sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cEmpty l)
    | .cUnit sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cUnit l)
    | .cBool sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cBool l)
    | .cNat sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cNat l)
    | .cU sl sj => do
        let l ← elabLvl lctx sp sl
        let j ← elabLvl lctx sp sj
        .ok (.cU l j)
    | .cSum sa sb => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.cSum a b)
    | .cPi x sa sb => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let b ← elabTm syms curMod impMods lctx sp dctx (x :: tctx) sb
        .ok (.cPi a b)
    | .cSigma x sa sb => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let b ← elabTm syms curMod impMods lctx sp dctx (x :: tctx) sb
        .ok (.cSigma a b)
    | .cPathP i sa sa0 sa1 => do
        let a ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sa
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        .ok (.cPathP a a0 a1)
    | .cGlue sφ st se sb => do
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.cGlue φ t e b)
    | .lift sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.lift a)
    | .glueTm sφ sT se st sB sa => do
        let φ ← elabCof dctx sp sφ
        let T ← elabTy syms curMod impMods lctx sp dctx tctx sT
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.glueTm φ T e B t a)
    | .unglue sφ se sB sg => do
        let φ ← elabCof dctx sp sφ
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        let g ← elabTm syms curMod impMods lctx sp dctx tctx sg
        .ok (.unglue φ e B g)
    | .nil => .ok .nil
    | .cons sh st => do
        let h ← elabTm syms curMod impMods lctx sp dctx tctx sh
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.cons h t)
    | .listRec x sC sz h t r sc sxs => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let z ← elabTm syms curMod impMods lctx sp dctx tctx sz
        let c ← elabTm syms curMod impMods lctx sp dctx (r :: t :: h :: tctx) sc
        let xs ← elabTm syms curMod impMods lctx sp dctx tctx sxs
        .ok (.listRec C z c xs)
    | .cList sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.cList a)
    | .cS1 sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cS1 l)
    | .base => .ok .base
    | .loop sr => do
        let r ← elabDim dctx sp sr
        .ok (.loop r)
    | .s1Rec x sC sb i sl sx => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        let l ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sl
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.s1Rec C b l x')
    | .cSusp sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.cSusp a)
    | .north => .ok .north
    | .south => .ok .south
    | .merid sa sr => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let r ← elabDim dctx sp sr
        .ok (.merid a r)
    | .suspRec x sC sn ss a i sm sx => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let nT ← elabTm syms curMod impMods lctx sp dctx tctx sn
        let sT ← elabTm syms curMod impMods lctx sp dctx tctx ss
        let m ← elabTm syms curMod impMods lctx sp (i :: dctx) (a :: tctx) sm
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.suspRec C nT sT m x')
    | .coeSusp i sA sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coeSusp A r r' b)
    | .cTrunc sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.cTrunc a)
    | .inTrunc sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.inTrunc a)
    | .squash sx sy sr => do
        let x ← elabTm syms curMod impMods lctx sp dctx tctx sx
        let y ← elabTm syms curMod impMods lctx sp dctx tctx sy
        let r ← elabDim dctx sp sr
        .ok (.squash x y r)
    | .truncRec x sC a sf ssq sx => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let f ← elabTm syms curMod impMods lctx sp dctx (a :: tctx) sf
        let sq ← elabTm syms curMod impMods lctx sp dctx tctx ssq
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.truncRec C f sq x')
    | .coeTrunc i sA sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coeTrunc A r r' b)
    | .cId sa sa0 sa1 => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        .ok (.cId a a0 a1)
    | .idIn sφ sp' => do
        let φ ← elabCof dctx sp sφ
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        .ok (.idIn φ p)
    | .idRec y p sC sA sa0 sd se => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let C ← elabTy syms curMod impMods lctx sp dctx (p :: y :: tctx) sC
        let dTerm ← elabTm syms curMod impMods lctx sp dctx tctx sd
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        .ok (.idRec A a0 C dTerm e)
    | .coeId i sA sa0 sa1 sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let a0 ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sa1
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coeId A a0 a1 r r' b)
    | .cQuot sa x y sr => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let r ← elabTm syms curMod impMods lctx sp dctx (y :: x :: tctx) sr
        .ok (.cQuot a r)
    | .quotIn sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.quotIn a)
    | .quotEq sa0 sa1 srel sr => do
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        let rel ← elabTm syms curMod impMods lctx sp dctx tctx srel
        let r ← elabDim dctx sp sr
        .ok (.quotEq a0 a1 rel r)
    | .quotTrunc sx sy sp' sq sr ss => do
        let x ← elabTm syms curMod impMods lctx sp dctx tctx sx
        let y ← elabTm syms curMod impMods lctx sp dctx tctx sy
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        let q ← elabTm syms curMod impMods lctx sp dctx tctx sq
        let r ← elabDim dctx sp sr
        let s ← elabDim dctx sp ss
        .ok (.quotTrunc x y p q r s)
    | .quotRec x sC a sf seq str sx => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let f ← elabTm syms curMod impMods lctx sp dctx (a :: tctx) sf
        let eq ← elabTm syms curMod impMods lctx sp dctx tctx seq
        let tr ← elabTm syms curMod impMods lctx sp dctx tctx str
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.quotRec C f eq tr x')
    | .coeQuot i sA x y sR sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let R ← elabTy syms curMod impMods lctx sp (i :: dctx) (y :: x :: tctx) sR
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coeQuot A R r r' b)
    | .cPushout sa sb sc sf sg => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        let c ← elabTm syms curMod impMods lctx sp dctx tctx sc
        let f ← elabTm syms curMod impMods lctx sp dctx tctx sf
        let g ← elabTm syms curMod impMods lctx sp dctx tctx sg
        .ok (.cPushout a b c f g)
    | .inlP sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.inlP a)
    | .inrP sb => do
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.inrP b)
    | .glueP sf sg sc sr => do
        let f ← elabTm syms curMod impMods lctx sp dctx tctx sf
        let g ← elabTm syms curMod impMods lctx sp dctx tctx sg
        let c ← elabTm syms curMod impMods lctx sp dctx tctx sc
        let r ← elabDim dctx sp sr
        .ok (.glueP f g c r)
    | .pushoutRec x sM a sfl b sfr c i sfg sx => do
        let M ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sM
        let fl ← elabTm syms curMod impMods lctx sp dctx (a :: tctx) sfl
        let fr ← elabTm syms curMod impMods lctx sp dctx (b :: tctx) sfr
        let fg ← elabTm syms curMod impMods lctx sp (i :: dctx) (c :: tctx) sfg
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.pushoutRec M fl fr fg x')
    | .coePushout i sA sB sC sf sg sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let B ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sB
        let C ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sC
        let f ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sf
        let g ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sg
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coePushout A B C f g r r' b)
    | _ => .error (.expectedTerm sp)
end
/-- Elaborate a named core declaration into a kernel `Decl`. -/
def elabDecl (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (sd : CoreDecl) : Except FrontErr Decl := do
  checkDistinctNames sd.span sd.levelParams
  let lctx := sd.levelParams
  let ty ← elabTy syms curMod impMods lctx sd.span [] [] sd.ty
  match sd.kind, sd.body with
  | .defDecl, some sb => do
      let body ← elabTm syms curMod impMods lctx sd.span [] [] sb
      .ok ⟨ty, .defDecl body, lctx.length⟩
  | .opaqueDecl, some sb => do
      let body ← elabTm syms curMod impMods lctx sd.span [] [] sb
      .ok ⟨ty, .opaqueDecl body, lctx.length⟩
  | .theoremDecl, some sb => do
      let body ← elabTm syms curMod impMods lctx sd.span [] [] sb
      .ok ⟨ty, .opaqueDecl body, lctx.length⟩
  | .axiomDecl, none =>
      .ok ⟨ty, .axiomDecl, lctx.length⟩
  | _, _ => .error (.expectedTerm sd.span)


end Feijoa.Frontend
