import Feijoa.Syntax.Subst
import Feijoa.Syntax.Tick

namespace Feijoa.Syntax

/-! ## 2. Combined Zero-Closure Single-Pass Shift (`shiftDT`) -/

def Dim.dshiftAt {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') : Dim d → Dim d'
  | .zero => .zero
  | .one => .one
  | .var i =>
      if h : i.val < dcut then .var ⟨i.val, by omega⟩
      else .var ⟨i.val + ddelta, by omega⟩


/-- The single source of `Cof.dshiftAt` (issue #124): one `MonadTick.tick` per `Cof` node; see
    `Ty.shiftDTM`. -/
@[specialize] def Cof.dshiftAtM {m : Type → Type} [Monad m] [MonadTick m] {d d' : Nat}
    (dcut ddelta : Nat) (hd : d + ddelta ≤ d') : Cof d → m (Cof d')
  | .ceq r s => do MonadTick.tick; pure (.ceq (r.dshiftAt dcut ddelta hd) (s.dshiftAt dcut ddelta hd))
  | .cor a b => do
      MonadTick.tick
      let w0 ← a.dshiftAtM dcut ddelta hd
      let w1 ← b.dshiftAtM dcut ddelta hd
      pure (.cor w0 w1)
  | .cand a b => do
      MonadTick.tick
      let w0 ← a.dshiftAtM dcut ddelta hd
      let w1 ← b.dshiftAtM dcut ddelta hd
      pure (.cand w0 w1)
  | .call a => do
      MonadTick.tick
      let w0 ← a.dshiftAtM (dcut + 1) ddelta (by omega)
      pure (.call w0)

/-- Shift a cofibration's dimension variables at or above `dcut` by `ddelta`: `Cof.dshiftAtM` run
    in `Id`. -/
def Cof.dshiftAt {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (φ : Cof d) : Cof d' :=
  Id.run (φ.dshiftAtM dcut ddelta hd)


mutual
  /-- The single source of `Ty.shiftDT` (issue #124): one `MonadTick.tick` per `Ty` or `Tm`
      node, plus `Cof.dshiftAtM`'s ticks for each cofibration. `Ty.shiftDT` runs it in `Id`,
      where `tick` does nothing and specialization removes the monad; `Feijoa/Cost/Steps.lean`
      runs it in `Cost` and counts the ticks. -/
  @[specialize] def Ty.shiftDTM {m : Type → Type} [Monad m] [MonadTick m] {d d' n n' : Nat}
      (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') : Ty d n → m (Ty d' n')
    | .empty => do MonadTick.tick; pure .empty
    | .unit => do MonadTick.tick; pure .unit
    | .bool => do MonadTick.tick; pure .bool
    | .nat => do MonadTick.tick; pure .nat
    | .sum A B => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← B.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.sum w0 w1)
    | .pi A B => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← B.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        pure (.pi w0 w1)
    | .sigma A B => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← B.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        pure (.sigma w0 w1)
    | .pathP A a0 a1 => do
        MonadTick.tick
        let w0 ← A.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w1 ← a0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← a1.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.pathP w0 w1 w2)
    | .u l => do MonadTick.tick; pure (.u l)
    | .el a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.el w0)
    | .glue φ T e B => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← T.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← e.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← B.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.glue c0 w0 w1 w2)
    | .list A => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.list w0)
    | .s1 => do MonadTick.tick; pure .s1
    | .susp A => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.susp w0)
    | .trunc A => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.trunc w0)
    | .id A a0 a1 => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← a0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← a1.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.id w0 w1 w2)
    | .quot A R => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← R.shiftDTM dcut ddelta hd (tcut + 2) tdelta (by omega)
        pure (.quot w0 w1)
    | .pushout A B C f g => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← B.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← C.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← f.shiftDTM dcut ddelta hd tcut tdelta hn
        let w4 ← g.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.pushout w0 w1 w2 w3 w4)

  /-- The single source of `Tm.shiftDT` (issue #124); see `Ty.shiftDTM`. -/
  @[specialize] def Tm.shiftDTM {m : Type → Type} [Monad m] [MonadTick m] {d d' n n' : Nat}
      (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') : Tm d n → m (Tm d' n')
    | .var x => do
        MonadTick.tick
        pure (
          if h : x.val < tcut then .var ⟨x.val, by omega⟩ else .var ⟨x.val + tdelta, by omega⟩)
    | .const c ls => do MonadTick.tick; pure (.const c ls)
    | .emptyRec C t => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.emptyRec w0 w1)
    | .tt => do MonadTick.tick; pure .tt
    | .true => do MonadTick.tick; pure .true
    | .false => do MonadTick.tick; pure .false
    | .boolRec C t u0 u1 => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← u0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← u1.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.boolRec w0 w1 w2 w3)
    | .zero => do MonadTick.tick; pure .zero
    | .natLit k => do MonadTick.tick; pure (.natLit k)
    | .succ t => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.succ w0)
    | .natRec C z s t => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← z.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← s.shiftDTM dcut ddelta hd (tcut + 2) tdelta (by omega)
        let w3 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.natRec w0 w1 w2 w3)
    | .inl t => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.inl w0)
    | .inr t => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.inr w0)
    | .sumRec C u v t => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← u.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w2 ← v.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w3 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.sumRec w0 w1 w2 w3)
    | .lam A t => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← t.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        pure (.lam w0 w1)
    | .app f u => do
        MonadTick.tick
        let w0 ← f.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← u.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.app w0 w1)
    | .pair t u => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← u.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.pair w0 w1)
    | .fst t => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.fst w0)
    | .snd t => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.snd w0)
    | .plam t => do
        MonadTick.tick
        let w0 ← t.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        pure (.plam w0)
    | .papp p r => do
        MonadTick.tick
        let w0 ← p.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.papp w0 (r.dshiftAt dcut ddelta hd))
    | .abort => do MonadTick.tick; pure .abort
    | .split φ t ψ u => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let c1 ← ψ.dshiftAtM dcut ddelta hd
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← u.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.split c0 w0 c1 w1)
    | .com A r r' φ t b => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← A.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w1 ← t.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w2 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.com w0 (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) c0 w1 w2)
    | .fhcom A r r' φ t b => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← t.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w2 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.fhcom w0 (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) c0 w1 w2)
    | .ann t A => do
        MonadTick.tick
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.ann w0 w1)
    | .cEmpty l => do MonadTick.tick; pure (.cEmpty l)
    | .cUnit l => do MonadTick.tick; pure (.cUnit l)
    | .cBool l => do MonadTick.tick; pure (.cBool l)
    | .cNat l => do MonadTick.tick; pure (.cNat l)
    | .cU l j => do MonadTick.tick; pure (.cU l j)
    | .cSum a b => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cSum w0 w1)
    | .cPi a b => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← b.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        pure (.cPi w0 w1)
    | .cSigma a b => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← b.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        pure (.cSigma w0 w1)
    | .cPathP a a0 a1 => do
        MonadTick.tick
        let w0 ← a.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w1 ← a0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← a1.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cPathP w0 w1 w2)
    | .cGlue φ t e b => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← e.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cGlue c0 w0 w1 w2)
    | .lift a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.lift w0)
    | .glueTm φ T e B t a => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← T.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← e.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← B.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        let w4 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.glueTm c0 w0 w1 w2 w3 w4)
    | .unglue φ e B g => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← e.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← B.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← g.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.unglue c0 w0 w1 w2)
    | .nil => do MonadTick.tick; pure .nil
    | .cons h t => do
        MonadTick.tick
        let w0 ← h.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← t.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cons w0 w1)
    | .listRec C z c xs => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← z.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← c.shiftDTM dcut ddelta hd (tcut + 3) tdelta (by omega)
        let w3 ← xs.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.listRec w0 w1 w2 w3)
    | .cList a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cList w0)
    | .base => do MonadTick.tick; pure .base
    | .loop r => do MonadTick.tick; pure (.loop (r.dshiftAt dcut ddelta hd))
    | .s1Rec C b l x => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← l.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w3 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.s1Rec w0 w1 w2 w3)
    | .cS1 l => do MonadTick.tick; pure (.cS1 l)
    | .north => do MonadTick.tick; pure .north
    | .south => do MonadTick.tick; pure .south
    | .merid a r => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.merid w0 (r.dshiftAt dcut ddelta hd))
    | .suspRec C nTerm sTerm m x => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← nTerm.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← sTerm.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← m.shiftDTM (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega)
        let w4 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.suspRec w0 w1 w2 w3 w4)
    | .coeHit A r r' b => do
        MonadTick.tick
        let w0 ← A.shiftDTM (dcut + 1) ddelta (by omega) tcut tdelta hn
        let w1 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.coeHit w0 (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) w1)
    | .cSusp a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cSusp w0)
    | .inTrunc a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.inTrunc w0)
    | .squash x y r => do
        MonadTick.tick
        let w0 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← y.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.squash w0 w1 (r.dshiftAt dcut ddelta hd))
    | .truncRec C f sq x => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← f.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w2 ← sq.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.truncRec w0 w1 w2 w3)
    | .cTrunc a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cTrunc w0)
    | .idIn φ p => do
        MonadTick.tick
        let c0 ← φ.dshiftAtM dcut ddelta hd
        let w0 ← p.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.idIn c0 w0)
    | .idRec A a0 C dTerm e => do
        MonadTick.tick
        let w0 ← A.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← a0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← C.shiftDTM dcut ddelta hd (tcut + 2) tdelta (by omega)
        let w3 ← dTerm.shiftDTM dcut ddelta hd tcut tdelta hn
        let w4 ← e.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.idRec w0 w1 w2 w3 w4)
    | .cId a a0 a1 => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← a0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← a1.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cId w0 w1 w2)
    | .quotIn a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.quotIn w0)
    | .quotEq a0 a1 rel r => do
        MonadTick.tick
        let w0 ← a0.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← a1.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← rel.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.quotEq w0 w1 w2 (r.dshiftAt dcut ddelta hd))
    | .quotTrunc x y p q r s => do
        MonadTick.tick
        let w0 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← y.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← p.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← q.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.quotTrunc w0 w1 w2 w3 (r.dshiftAt dcut ddelta hd) (s.dshiftAt dcut ddelta hd))
    | .quotRec C f eq tr x => do
        MonadTick.tick
        let w0 ← C.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← f.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w2 ← eq.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← tr.shiftDTM dcut ddelta hd tcut tdelta hn
        let w4 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.quotRec w0 w1 w2 w3 w4)
    | .cQuot a r => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← r.shiftDTM dcut ddelta hd (tcut + 2) tdelta (by omega)
        pure (.cQuot w0 w1)
    | .inlP a => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.inlP w0)
    | .inrP b => do
        MonadTick.tick
        let w0 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.inrP w0)
    | .glueP f g c r => do
        MonadTick.tick
        let w0 ← f.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← g.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← c.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.glueP w0 w1 w2 (r.dshiftAt dcut ddelta hd))
    | .pushoutRec M fl fr fg x => do
        MonadTick.tick
        let w0 ← M.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w1 ← fl.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w2 ← fr.shiftDTM dcut ddelta hd (tcut + 1) tdelta (by omega)
        let w3 ← fg.shiftDTM (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega)
        let w4 ← x.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.pushoutRec w0 w1 w2 w3 w4)
    | .cPushout a b c f g => do
        MonadTick.tick
        let w0 ← a.shiftDTM dcut ddelta hd tcut tdelta hn
        let w1 ← b.shiftDTM dcut ddelta hd tcut tdelta hn
        let w2 ← c.shiftDTM dcut ddelta hd tcut tdelta hn
        let w3 ← f.shiftDTM dcut ddelta hd tcut tdelta hn
        let w4 ← g.shiftDTM dcut ddelta hd tcut tdelta hn
        pure (.cPushout w0 w1 w2 w3 w4)
end

/-- Shift a type's dimension variables at or above `dcut` by `ddelta` and its term variables at or
    above `tcut` by `tdelta`, in one pass: `Ty.shiftDTM` run in `Id`. -/
def Ty.shiftDT {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') (A : Ty d n) : Ty d' n' :=
  Id.run (A.shiftDTM dcut ddelta hd tcut tdelta hn)

/-- `Ty.shiftDT` for terms: `Tm.shiftDTM` run in `Id`. -/
def Tm.shiftDT {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') (t : Tm d n) : Tm d' n' :=
  Id.run (t.shiftDTM dcut ddelta hd tcut tdelta hn)


/-! ### Specializations of `shiftDT` (`tshiftFast`, `dshiftFast`, `closedShiftFast`, `listMotiveFast`, `Ctx.lookupFast`) -/

def Ty.tshiftFast {d n : Nat} (A : Ty d n) : Ty d (n + 1) :=
  A.shiftDT 0 0 (Nat.le_refl _) 0 1 (Nat.le_refl _)

def Tm.tshiftFast {d n : Nat} (t : Tm d n) : Tm d (n + 1) :=
  t.shiftDT 0 0 (Nat.le_refl _) 0 1 (Nat.le_refl _)

def Ty.dshiftFast {d n : Nat} (A : Ty d n) : Ty (d + 1) n :=
  A.shiftDT 0 1 (Nat.le_refl _) 0 0 (Nat.le_refl _)

def Tm.dshiftFast {d n : Nat} (t : Tm d n) : Tm (d + 1) n :=
  t.shiftDT 0 1 (Nat.le_refl _) 0 0 (Nat.le_refl _)

def Ty.closedShiftFast {d n : Nat} (A : Ty 0 0) : Ty d n :=
  match d, n with
  | 0, 0 => A
  | d, n => A.shiftDT 0 0 (Nat.zero_le d) 0 0 (Nat.zero_le n)

def Tm.closedShiftFast {d n : Nat} (t : Tm 0 0) : Tm d n :=
  match d, n with
  | 0, 0 => t
  | d, n => t.shiftDT 0 0 (Nat.zero_le d) 0 0 (Nat.zero_le n)

def Ty.listMotiveFast {d n : Nat} (A : Ty d (n + 1)) : Ty d (n + 2) :=
  A.shiftDT 0 0 (Nat.le_refl _) 1 1 (Nat.le_refl _)

def Ctx.lookupFastAux {d n : Nat} :
    ∀ {m : Nat} (shift : Nat), m + shift = n → Ctx d m → (k : Nat) → k < m → Ty d n
  | _ + 1, shift, hm, .snoc _ A, 0, _ =>
      A.shiftDT 0 0 (Nat.le_refl _) 0 (shift + 1) (by omega)
  | _ + 1, shift, hm, .snoc Γ _, k + 1, hk =>
      Γ.lookupFastAux (shift + 1) (by omega) k (Nat.lt_of_succ_lt_succ hk)

def Ctx.lookupFast {d n : Nat} (Γ : Ctx d n) (x : Fin n) : Ty d n :=
  Γ.lookupFastAux 0 (Nat.add_zero n) x.val x.isLt

def Ctx.dshiftFast {d : Nat} : ∀ {n : Nat}, Ctx d n → Ctx (d + 1) n
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => .snoc Γ.dshiftFast A.dshiftFast


/-- Defunctionalized representation of every parallel term substitution used by the kernel. -/
inductive FastTSub : Nat → Nat → Nat → Type where
  | single {d n : Nat} (u : Tm d n) : FastTSub d n (n + 1)
  | pair2 {d n : Nat} (u1 u0 : Tm d n) : FastTSub d n (n + 2)
  | pair3 {d n : Nat} (u2 u1 u0 : Tm d n) : FastTSub d n (n + 3)
  | replace0 {d n : Nat} (u : Tm d (n + 1)) : FastTSub d (n + 1) (n + 1)
  | natStep {d n : Nat} : FastTSub d (n + 2) (n + 1)
  | listStep {d n : Nat} : FastTSub d (n + 3) (n + 1)
  | inlSub {d n : Nat} : FastTSub d (n + 1) (n + 1)
  | inrSub {d n : Nat} : FastTSub d (n + 1) (n + 1)
  | suspMerid {d n : Nat} : FastTSub (d + 1) (n + 1) (n + 1)
  | inTruncSub {d n : Nat} : FastTSub d (n + 1) (n + 1)
  | quotInSub {d n : Nat} : FastTSub d (n + 1) (n + 1)
  /-- `0 ↦ u`, `x + 1 ↦ x + 1 + k`: the eliminator-premise substitutions `TSub.truncSquash`,
      `TSub.quotEqSub`, `TSub.quotSetP`/`quotSetQ`, `TSub.quotTruncSub` and the renamings
      `TRen.quotEqL`/`quotEqR`/`quotSetX`/`quotSetY` (issue #125). -/
  | head {d n : Nat} (k : Nat) (u : Tm d (n + k + 1)) : FastTSub d (n + k + 1) (n + 1)
  | spine {d m k : Nat} (args : Array (Tm d m)) (hlen : args.size = k) : FastTSub d m (m + k)


/-- The single source of `shiftTerm` (issue #124): `Tm.shiftDTM`'s ticks, or none for the identity
    at `(0, 0)`. -/
@[specialize] def shiftTermM {m : Type → Type} [Monad m] [MonadTick m] {d0 m0 d : Nat} (dd td : Nat)
    (hd : d0 + dd = d) (u : Tm d0 m0) : m (Tm d (m0 + td)) :=
  match dd with
  | 0 =>
      match td with
      | 0 => pure (hd ▸ u)
      | td + 1 => u.shiftDTM 0 0 (by omega) 0 (td + 1) (Nat.le_refl _)
  | dd + 1 => u.shiftDTM 0 (dd + 1) (by omega) 0 td (Nat.le_refl _)

/-- Shift a substituted term under `dd` dimension and `td` term binders: `shiftTermM` run in `Id`. -/
def shiftTerm {d0 m0 d : Nat} (dd td : Nat) (hd : d0 + dd = d) (u : Tm d0 m0) : Tm d (m0 + td) :=
  Id.run (shiftTermM dd td hd u)


/-- The single source of `FastTSub.applyVar` (issue #124): the ticks of the `shiftTermM` call that
    moves a substituted term under the binders, and none for a variable. -/
@[specialize] def FastTSub.applyVarM {m : Type → Type} [Monad m] [MonadTick m] {d0 m0 n0 d n : Nat}
    (s : FastTSub d0 m0 n0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : n0 + td = n) (x : Fin n) : m (Tm d (m0 + td)) :=
  if hlt : x.val < td then
    pure (.var ⟨x.val, by omega⟩)
  else
    match s with
    | .single u =>
        if h0 : x.val = td then shiftTermM dd td hd u
        else pure (.var ⟨x.val - 1, by omega⟩)
    | .pair2 u1 u0 =>
        if h0 : x.val = td then shiftTermM dd td hd u0
        else if h1 : x.val = td + 1 then shiftTermM dd td hd u1
        else pure (.var ⟨x.val - 2, by omega⟩)
    | .pair3 u2 u1 u0 =>
        if h0 : x.val = td then shiftTermM dd td hd u0
        else if h1 : x.val = td + 1 then shiftTermM dd td hd u1
        else if h2 : x.val = td + 2 then shiftTermM dd td hd u2
        else pure (.var ⟨x.val - 3, by omega⟩)
    | .replace0 u =>
        if h0 : x.val = td then shiftTermM dd td hd u
        else pure (.var ⟨x.val, by omega⟩)
    | .natStep =>
        if h0 : x.val = td then pure (.succ (.var ⟨td + 1, by omega⟩))
        else pure (.var ⟨x.val + 1, by omega⟩)
    | .listStep =>
        if h0 : x.val = td then pure (.cons (.var ⟨td + 2, by omega⟩) (.var ⟨td + 1, by omega⟩))
        else pure (.var ⟨x.val + 2, by omega⟩)
    | .inlSub =>
        if h0 : x.val = td then pure (.inl (.var ⟨td, by omega⟩))
        else pure (.var ⟨x.val, by omega⟩)
    | .inrSub =>
        if h0 : x.val = td then pure (.inr (.var ⟨td, by omega⟩))
        else pure (.var ⟨x.val, by omega⟩)
    | .suspMerid =>
        if h0 : x.val = td then pure (.merid (.var ⟨td, by omega⟩) (.var ⟨dd, by omega⟩))
        else pure (.var ⟨x.val, by omega⟩)
    | .inTruncSub =>
        if h0 : x.val = td then pure (.inTrunc (.var ⟨td, by omega⟩))
        else pure (.var ⟨x.val, by omega⟩)
    | .quotInSub =>
        if h0 : x.val = td then pure (.quotIn (.var ⟨td, by omega⟩))
        else pure (.var ⟨x.val, by omega⟩)
    | .head k u =>
        if h0 : x.val = td then shiftTermM dd td hd u
        else pure (.var ⟨x.val + k, by omega⟩)
    | .spine args hlen =>
        let k := args.size
        if hsp : x.val < td + k then
          shiftTermM dd td hd (args[td + k - 1 - x.val]'(by omega))
        else pure (.var ⟨x.val - k, by omega⟩)

/-- Apply a `FastTSub` to a variable under `dd` dimension and `td` term binders:
    `FastTSub.applyVarM` run in `Id`. -/
def FastTSub.applyVar {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : n0 + td = n) (x : Fin n) : Tm d (m0 + td) :=
  Id.run (s.applyVarM dd td hd hn x)


theorem eq_addk {a b : Nat} (k : Nat) (h : a = b) : a + k = b + k := congrArg (· + k) h

mutual
  /-- The single source of `Ty.tsubstFastAt` (issue #124): one `MonadTick.tick` per `Ty` or `Tm`
      node, plus `FastTSub.applyVarM`'s ticks at each variable. `Ty.tsubstFastAt` runs it in `Id`;
      `Feijoa/Cost/Subst.lean` runs it in `Cost` and bounds the ticks. -/
  @[specialize] def Ty.tsubstFastAtM {m : Type → Type} [Monad m] [MonadTick m] {d0 m0 n0 d n : Nat}
      (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      Ty d n → m (Ty d (m0 + td))
    | .empty => do MonadTick.tick; pure .empty
    | .unit => do MonadTick.tick; pure .unit
    | .bool => do MonadTick.tick; pure .bool
    | .nat => do MonadTick.tick; pure .nat
    | .sum A B => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s dd td hd hn
        let w1 ← B.tsubstFastAtM s dd td hd hn
        pure (.sum w0 w1)
    | .pi A B => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s dd td hd hn
        let w1 ← B.tsubstFastAtM s dd (td + 1) hd (by omega)
        pure (.pi w0 w1)
    | .sigma A B => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s dd td hd hn
        let w1 ← B.tsubstFastAtM s dd (td + 1) hd (by omega)
        pure (.sigma w0 w1)
    | .pathP A a0 a1 => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s (dd + 1) td (by omega) hn
        let w1 ← a0.tsubstFastAtM s dd td hd hn
        let w2 ← a1.tsubstFastAtM s dd td hd hn
        pure (.pathP w0 w1 w2)
    | .u l => do MonadTick.tick; pure (.u l)
    | .el a => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        pure (.el w0)
    | .glue φ T e B => do
        MonadTick.tick
        let w0 ← T.tsubstFastAtM s dd td hd hn
        let w1 ← e.tsubstFastAtM s dd td hd hn
        let w2 ← B.tsubstFastAtM s dd td hd hn
        pure (.glue φ w0 w1 w2)
    | .list A => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s dd td hd hn
        pure (.list w0)
    | .s1 => do MonadTick.tick; pure .s1
    | .susp A => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s dd td hd hn
        pure (.susp w0)
    | .trunc A => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s dd td hd hn
        pure (.trunc w0)
    | .id A a0 a1 => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s dd td hd hn
        let w1 ← a0.tsubstFastAtM s dd td hd hn
        let w2 ← a1.tsubstFastAtM s dd td hd hn
        pure (.id w0 w1 w2)
    | .quot A R => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s dd td hd hn
        let w1 ← R.tsubstFastAtM s dd (td + 2) hd (by omega)
        pure (.quot w0 w1)
    | .pushout A B C f g => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s dd td hd hn
        let w1 ← B.tsubstFastAtM s dd td hd hn
        let w2 ← C.tsubstFastAtM s dd td hd hn
        let w3 ← f.tsubstFastAtM s dd td hd hn
        let w4 ← g.tsubstFastAtM s dd td hd hn
        pure (.pushout w0 w1 w2 w3 w4)

  /-- The single source of `Tm.tsubstFastAt` (issue #124); see `Ty.tsubstFastAtM`. -/
  @[specialize] def Tm.tsubstFastAtM {m : Type → Type} [Monad m] [MonadTick m] {d0 m0 n0 d n : Nat}
      (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      Tm d n → m (Tm d (m0 + td))
    | .var x => do MonadTick.tick; s.applyVarM dd td hd hn x
    | .const c ls => do MonadTick.tick; pure (.const c ls)
    | .emptyRec C t => do
        MonadTick.tick
        let w0 ← C.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w1 ← t.tsubstFastAtM s dd td hd hn
        pure (.emptyRec w0 w1)
    | .tt => do MonadTick.tick; pure .tt
    | .true => do MonadTick.tick; pure .true
    | .false => do MonadTick.tick; pure .false
    | .boolRec C t u0 u1 => do
        MonadTick.tick
        let w0 ← C.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w1 ← t.tsubstFastAtM s dd td hd hn
        let w2 ← u0.tsubstFastAtM s dd td hd hn
        let w3 ← u1.tsubstFastAtM s dd td hd hn
        pure (.boolRec w0 w1 w2 w3)
    | .zero => do MonadTick.tick; pure .zero
    | .natLit k => do MonadTick.tick; pure (.natLit k)
    | .succ t => do
        MonadTick.tick
        let w0 ← t.tsubstFastAtM s dd td hd hn
        pure (.succ w0)
    | .natRec C z sTerm t => do
        MonadTick.tick
        let w0 ← C.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w1 ← z.tsubstFastAtM s dd td hd hn
        let w2 ← sTerm.tsubstFastAtM s dd (td + 2) hd (by omega)
        let w3 ← t.tsubstFastAtM s dd td hd hn
        pure (.natRec w0 w1 w2 w3)
    | .inl t => do
        MonadTick.tick
        let w0 ← t.tsubstFastAtM s dd td hd hn
        pure (.inl w0)
    | .inr t => do
        MonadTick.tick
        let w0 ← t.tsubstFastAtM s dd td hd hn
        pure (.inr w0)
    | .sumRec C u v t => do
        MonadTick.tick
        let w0 ← C.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w1 ← u.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w2 ← v.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w3 ← t.tsubstFastAtM s dd td hd hn
        pure (.sumRec w0 w1 w2 w3)
    | .lam A t => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s dd td hd hn
        let w1 ← t.tsubstFastAtM s dd (td + 1) hd (by omega)
        pure (.lam w0 w1)
    | .app f u => do
        MonadTick.tick
        let w0 ← f.tsubstFastAtM s dd td hd hn
        let w1 ← u.tsubstFastAtM s dd td hd hn
        pure (.app w0 w1)
    | .pair t u => do
        MonadTick.tick
        let w0 ← t.tsubstFastAtM s dd td hd hn
        let w1 ← u.tsubstFastAtM s dd td hd hn
        pure (.pair w0 w1)
    | .fst t => do
        MonadTick.tick
        let w0 ← t.tsubstFastAtM s dd td hd hn
        pure (.fst w0)
    | .snd t => do
        MonadTick.tick
        let w0 ← t.tsubstFastAtM s dd td hd hn
        pure (.snd w0)
    | .plam t => do
        MonadTick.tick
        let w0 ← t.tsubstFastAtM s (dd + 1) td (by omega) hn
        pure (.plam w0)
    | .papp p r => do
        MonadTick.tick
        let w0 ← p.tsubstFastAtM s dd td hd hn
        pure (.papp w0 r)
    | .abort => do MonadTick.tick; pure .abort
    | .split φ t ψ u => do
        MonadTick.tick
        let w0 ← t.tsubstFastAtM s dd td hd hn
        let w1 ← u.tsubstFastAtM s dd td hd hn
        pure (.split φ w0 ψ w1)
    | .com A r r' φ t b => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s (dd + 1) td (by omega) hn
        let w1 ← t.tsubstFastAtM s (dd + 1) td (by omega) hn
        let w2 ← b.tsubstFastAtM s dd td hd hn
        pure (.com w0 r r' φ w1 w2)
    | .fhcom A r r' φ t b => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s dd td hd hn
        let w1 ← t.tsubstFastAtM s (dd + 1) td (by omega) hn
        let w2 ← b.tsubstFastAtM s dd td hd hn
        pure (.fhcom w0 r r' φ w1 w2)
    | .ann t A => do
        MonadTick.tick
        let w0 ← t.tsubstFastAtM s dd td hd hn
        let w1 ← A.tsubstFastAtM s dd td hd hn
        pure (.ann w0 w1)
    | .cEmpty l => do MonadTick.tick; pure (.cEmpty l)
    | .cUnit l => do MonadTick.tick; pure (.cUnit l)
    | .cBool l => do MonadTick.tick; pure (.cBool l)
    | .cNat l => do MonadTick.tick; pure (.cNat l)
    | .cU l j => do MonadTick.tick; pure (.cU l j)
    | .cSum a b => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        let w1 ← b.tsubstFastAtM s dd td hd hn
        pure (.cSum w0 w1)
    | .cPi a b => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        let w1 ← b.tsubstFastAtM s dd (td + 1) hd (by omega)
        pure (.cPi w0 w1)
    | .cSigma a b => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        let w1 ← b.tsubstFastAtM s dd (td + 1) hd (by omega)
        pure (.cSigma w0 w1)
    | .cPathP a a0 a1 => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s (dd + 1) td (by omega) hn
        let w1 ← a0.tsubstFastAtM s dd td hd hn
        let w2 ← a1.tsubstFastAtM s dd td hd hn
        pure (.cPathP w0 w1 w2)
    | .cGlue φ t e b => do
        MonadTick.tick
        let w0 ← t.tsubstFastAtM s dd td hd hn
        let w1 ← e.tsubstFastAtM s dd td hd hn
        let w2 ← b.tsubstFastAtM s dd td hd hn
        pure (.cGlue φ w0 w1 w2)
    | .lift a => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        pure (.lift w0)
    | .glueTm φ T e B t a => do
        MonadTick.tick
        let w0 ← T.tsubstFastAtM s dd td hd hn
        let w1 ← e.tsubstFastAtM s dd td hd hn
        let w2 ← B.tsubstFastAtM s dd td hd hn
        let w3 ← t.tsubstFastAtM s dd td hd hn
        let w4 ← a.tsubstFastAtM s dd td hd hn
        pure (.glueTm φ w0 w1 w2 w3 w4)
    | .unglue φ e B g => do
        MonadTick.tick
        let w0 ← e.tsubstFastAtM s dd td hd hn
        let w1 ← B.tsubstFastAtM s dd td hd hn
        let w2 ← g.tsubstFastAtM s dd td hd hn
        pure (.unglue φ w0 w1 w2)
    | .nil => do MonadTick.tick; pure .nil
    | .cons h t => do
        MonadTick.tick
        let w0 ← h.tsubstFastAtM s dd td hd hn
        let w1 ← t.tsubstFastAtM s dd td hd hn
        pure (.cons w0 w1)
    | .listRec C z c xs => do
        MonadTick.tick
        let w0 ← C.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w1 ← z.tsubstFastAtM s dd td hd hn
        let w2 ← c.tsubstFastAtM s dd (td + 3) hd (by omega)
        let w3 ← xs.tsubstFastAtM s dd td hd hn
        pure (.listRec w0 w1 w2 w3)
    | .cList a => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        pure (.cList w0)
    | .base => do MonadTick.tick; pure .base
    | .loop r => do MonadTick.tick; pure (.loop r)
    | .s1Rec C b l x => do
        MonadTick.tick
        let w0 ← C.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w1 ← b.tsubstFastAtM s dd td hd hn
        let w2 ← l.tsubstFastAtM s (dd + 1) td (by omega) hn
        let w3 ← x.tsubstFastAtM s dd td hd hn
        pure (.s1Rec w0 w1 w2 w3)
    | .cS1 l => do MonadTick.tick; pure (.cS1 l)
    | .north => do MonadTick.tick; pure .north
    | .south => do MonadTick.tick; pure .south
    | .merid a r => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        pure (.merid w0 r)
    | .suspRec C nTerm sTerm m x => do
        MonadTick.tick
        let w0 ← C.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w1 ← nTerm.tsubstFastAtM s dd td hd hn
        let w2 ← sTerm.tsubstFastAtM s dd td hd hn
        let w3 ← m.tsubstFastAtM s (dd + 1) (td + 1) (by omega) (by omega)
        let w4 ← x.tsubstFastAtM s dd td hd hn
        pure (.suspRec w0 w1 w2 w3 w4)
    | .coeHit A r r' b => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s (dd + 1) td (by omega) hn
        let w1 ← b.tsubstFastAtM s dd td hd hn
        pure (.coeHit w0 r r' w1)
    | .cSusp a => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        pure (.cSusp w0)
    | .inTrunc a => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        pure (.inTrunc w0)
    | .squash x y r => do
        MonadTick.tick
        let w0 ← x.tsubstFastAtM s dd td hd hn
        let w1 ← y.tsubstFastAtM s dd td hd hn
        pure (.squash w0 w1 r)
    | .truncRec C f sq x => do
        MonadTick.tick
        let w0 ← C.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w1 ← f.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w2 ← sq.tsubstFastAtM s dd td hd hn
        let w3 ← x.tsubstFastAtM s dd td hd hn
        pure (.truncRec w0 w1 w2 w3)
    | .cTrunc a => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        pure (.cTrunc w0)
    | .idIn φ p => do
        MonadTick.tick
        let w0 ← p.tsubstFastAtM s dd td hd hn
        pure (.idIn φ w0)
    | .idRec A a0 C dTerm e => do
        MonadTick.tick
        let w0 ← A.tsubstFastAtM s dd td hd hn
        let w1 ← a0.tsubstFastAtM s dd td hd hn
        let w2 ← C.tsubstFastAtM s dd (td + 2) hd (by omega)
        let w3 ← dTerm.tsubstFastAtM s dd td hd hn
        let w4 ← e.tsubstFastAtM s dd td hd hn
        pure (.idRec w0 w1 w2 w3 w4)
    | .cId a a0 a1 => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        let w1 ← a0.tsubstFastAtM s dd td hd hn
        let w2 ← a1.tsubstFastAtM s dd td hd hn
        pure (.cId w0 w1 w2)
    | .quotIn a => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        pure (.quotIn w0)
    | .quotEq a0 a1 rel r => do
        MonadTick.tick
        let w0 ← a0.tsubstFastAtM s dd td hd hn
        let w1 ← a1.tsubstFastAtM s dd td hd hn
        let w2 ← rel.tsubstFastAtM s dd td hd hn
        pure (.quotEq w0 w1 w2 r)
    | .quotTrunc x y p q r s' => do
        MonadTick.tick
        let w0 ← x.tsubstFastAtM s dd td hd hn
        let w1 ← y.tsubstFastAtM s dd td hd hn
        let w2 ← p.tsubstFastAtM s dd td hd hn
        let w3 ← q.tsubstFastAtM s dd td hd hn
        pure (.quotTrunc w0 w1 w2 w3 r s')
    | .quotRec C f eq tr x => do
        MonadTick.tick
        let w0 ← C.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w1 ← f.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w2 ← eq.tsubstFastAtM s dd td hd hn
        let w3 ← tr.tsubstFastAtM s dd td hd hn
        let w4 ← x.tsubstFastAtM s dd td hd hn
        pure (.quotRec w0 w1 w2 w3 w4)
    | .cQuot a r => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        let w1 ← r.tsubstFastAtM s dd (td + 2) hd (by omega)
        pure (.cQuot w0 w1)
    | .inlP a => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        pure (.inlP w0)
    | .inrP b => do
        MonadTick.tick
        let w0 ← b.tsubstFastAtM s dd td hd hn
        pure (.inrP w0)
    | .glueP f g c r => do
        MonadTick.tick
        let w0 ← f.tsubstFastAtM s dd td hd hn
        let w1 ← g.tsubstFastAtM s dd td hd hn
        let w2 ← c.tsubstFastAtM s dd td hd hn
        pure (.glueP w0 w1 w2 r)
    | .pushoutRec M fl fr fg x => do
        MonadTick.tick
        let w0 ← M.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w1 ← fl.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w2 ← fr.tsubstFastAtM s dd (td + 1) hd (by omega)
        let w3 ← fg.tsubstFastAtM s (dd + 1) (td + 1) (by omega) (by omega)
        let w4 ← x.tsubstFastAtM s dd td hd hn
        pure (.pushoutRec w0 w1 w2 w3 w4)
    | .cPushout a b c f g => do
        MonadTick.tick
        let w0 ← a.tsubstFastAtM s dd td hd hn
        let w1 ← b.tsubstFastAtM s dd td hd hn
        let w2 ← c.tsubstFastAtM s dd td hd hn
        let w3 ← f.tsubstFastAtM s dd td hd hn
        let w4 ← g.tsubstFastAtM s dd td hd hn
        pure (.cPushout w0 w1 w2 w3 w4)
end

/-- Parallel term substitution under `dd` dimension and `td` term binders: `Ty.tsubstFastAtM` run in
    `Id`. -/
def Ty.tsubstFastAt {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0)
    (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) (A : Ty d n) : Ty d (m0 + td) :=
  Id.run (A.tsubstFastAtM s dd td hd hn)

/-- `Ty.tsubstFastAt` for terms: `Tm.tsubstFastAtM` run in `Id`. -/
def Tm.tsubstFastAt {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0)
    (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) (t : Tm d n) : Tm d (m0 + td) :=
  Id.run (t.tsubstFastAtM s dd td hd hn)


def Ty.tsubstFast {d m n : Nat} (s : FastTSub d m n) (A : Ty d n) : Ty d m :=
  A.tsubstFastAt s 0 0 rfl rfl

/-- Zero-closure parallel term substitution on terms. -/
def Tm.tsubstFast {d m n : Nat} (s : FastTSub d m n) (t : Tm d n) : Tm d m :=
  t.tsubstFastAt s 0 0 rfl rfl


abbrev Ty.tsubst1Fast {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) : Ty d n :=
  A.tsubstFast (.single u)

abbrev Tm.tsubst1Fast {d n : Nat} (t : Tm d (n + 1)) (u : Tm d n) : Tm d n :=
  t.tsubstFast (.single u)

abbrev Ty.tsubst2Fast {d n : Nat} (A : Ty d (n + 2)) (u1 u0 : Tm d n) : Ty d n :=
  A.tsubstFast (.pair2 u1 u0)

abbrev Tm.tsubst2Fast {d n : Nat} (t : Tm d (n + 2)) (u1 u0 : Tm d n) : Tm d n :=
  t.tsubstFast (.pair2 u1 u0)

abbrev Tm.tsubst3Fast {d n : Nat} (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) : Tm d n :=
  t.tsubstFast (.pair3 u2 u1 u0)


def peelApps {d n : Nat} : Tm d n → List (Tm d n) → Tm d n × List (Tm d n)
  | .app f u, acc => peelApps f (u :: acc)
  | head, acc => (head, acc)

/-- Re-apply a list of arguments to a head term. -/
def mkApps {d n : Nat} : Tm d n → List (Tm d n) → Tm d n
  | head, [] => head
  | head, u :: us => mkApps (.app head u) us


/-- Peel leading `.lam` binders against `args`, accumulating consumed arguments in `acc`
    and performing a single parallel `FastTSub.spine` substitution once done.
    Returns `none` iff 0 lambdas were peeled (`k = 0`). -/
def betaSpineStep {d n : Nat} :
    {k : Nat} → Tm d (n + k) → (acc : Array (Tm d n)) → acc.size = k →
    List (Tm d n) → Option (Tm d n × List (Tm d n))
  | k, body, acc, hlen, [] =>
      match k with
      | 0 => none
      | _ + 1 => some (body.tsubstFast (.spine acc hlen), [])
  | k, body, acc, hlen, u :: us =>
      match body with
      | .lam _ b => betaSpineStep (k := k + 1) b (acc.push u) (by simp [hlen]) us
      | _ =>
          match k with
          | 0 => none
          | _ + 1 => some (body.tsubstFast (.spine acc hlen), u :: us)

/-! ## 4. Zero-Closure Dimension Substitution (`FastDSub`, `dsubstFast`) -/

/-- Defunctionalized dimension substitution: single substitution, the reducts' `DSub.wk1` and
    `DSub.swap01` (issue #125), or a general `DSub` unifier. -/
inductive FastDSub : Nat → Nat → Type where
  | single {d : Nat} (r : Dim d) : FastDSub d (d + 1)
  | wk1 {d : Nat} : FastDSub (d + 2) (d + 1)
  | swap01 {d : Nat} : FastDSub (d + 2) (d + 2)
  | fn {k d : Nat} (σ : DSub k d) : FastDSub k d


def shiftDim {k0 : Nat} (dd : Nat) (r : Dim k0) : Dim (k0 + dd) :=
  match dd with
  | 0 => r
  | dd + 1 => r.dshiftAt 0 (dd + 1) (Nat.le_refl _)


def FastDSub.applyDim {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat)
    (hd : d0 + dd = d) (i : Fin d) : Dim (k0 + dd) :=
  if hlt : i.val < dd then
    .var ⟨i.val, by omega⟩
  else
    match s with
    | .single r =>
        if h0 : i.val = dd then shiftDim dd r
        else .var ⟨i.val - 1, by omega⟩
    | .wk1 =>
        if h0 : i.val = dd then .var ⟨dd, by omega⟩
        else .var ⟨i.val + 1, by omega⟩
    | .swap01 =>
        if h0 : i.val = dd then .var ⟨dd + 1, by omega⟩
        else if h1 : i.val = dd + 1 then .var ⟨dd, by omega⟩
        else .var ⟨i.val, by omega⟩
    | .fn σ =>
        shiftDim dd (σ ⟨i.val - dd, by omega⟩)


def Dim.dsubstFastAt {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Dim d → Dim (k0 + dd)
  | .zero => .zero
  | .one => .one
  | .var i => s.applyDim dd hd i


/-- The single source of `Cof.dsubstFastAt` (issue #124): one `MonadTick.tick` per `Cof` node. -/
@[specialize] def Cof.dsubstFastAtM {m : Type → Type} [Monad m] [MonadTick m] {k0 d0 d : Nat}
    (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) : Cof d → m (Cof (k0 + dd))
  | .ceq r u => do MonadTick.tick; pure (.ceq (r.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd))
  | .cor a b => do
      MonadTick.tick
      let w0 ← a.dsubstFastAtM s dd hd
      let w1 ← b.dsubstFastAtM s dd hd
      pure (.cor w0 w1)
  | .cand a b => do
      MonadTick.tick
      let w0 ← a.dsubstFastAtM s dd hd
      let w1 ← b.dsubstFastAtM s dd hd
      pure (.cand w0 w1)
  | .call a => do
      MonadTick.tick
      let w0 ← a.dsubstFastAtM s (dd + 1) (by omega)
      pure (.call w0)

/-- Dimension substitution on a cofibration under `dd` binders: `Cof.dsubstFastAtM` run in `Id`. -/
def Cof.dsubstFastAt {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
    (φ : Cof d) : Cof (k0 + dd) :=
  Id.run (φ.dsubstFastAtM s dd hd)


mutual
  /-- The single source of `Ty.dsubstFastAt` (issue #124): one `MonadTick.tick` per `Ty` or `Tm`
      node, plus `Cof.dsubstFastAtM`'s ticks for each cofibration. `Dim.dsubstFastAt` is not
      counted: it is flat, and its only call through a closure is the `σ` of `FastDSub.fn`.
      `Ty.dsubstFastAt` runs it in `Id`; `Feijoa/Cost/Subst.lean` runs it in `Cost`. -/
  @[specialize] def Ty.dsubstFastAtM {m : Type → Type} [Monad m] [MonadTick m] {k0 d0 d n : Nat}
      (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) : Ty d n → m (Ty (k0 + dd) n)
    | .empty => do MonadTick.tick; pure .empty
    | .unit => do MonadTick.tick; pure .unit
    | .bool => do MonadTick.tick; pure .bool
    | .nat => do MonadTick.tick; pure .nat
    | .sum A B => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s dd hd
        let w1 ← B.dsubstFastAtM s dd hd
        pure (.sum w0 w1)
    | .pi A B => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s dd hd
        let w1 ← B.dsubstFastAtM s dd hd
        pure (.pi w0 w1)
    | .sigma A B => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s dd hd
        let w1 ← B.dsubstFastAtM s dd hd
        pure (.sigma w0 w1)
    | .pathP A a0 a1 => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s (dd + 1) (by omega)
        let w1 ← a0.dsubstFastAtM s dd hd
        let w2 ← a1.dsubstFastAtM s dd hd
        pure (.pathP w0 w1 w2)
    | .u l => do MonadTick.tick; pure (.u l)
    | .el a => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        pure (.el w0)
    | .glue φ T e B => do
        MonadTick.tick
        let w0 ← φ.dsubstFastAtM s dd hd
        let w1 ← T.dsubstFastAtM s dd hd
        let w2 ← e.dsubstFastAtM s dd hd
        let w3 ← B.dsubstFastAtM s dd hd
        pure (.glue w0 w1 w2 w3)
    | .list A => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s dd hd
        pure (.list w0)
    | .s1 => do MonadTick.tick; pure .s1
    | .susp A => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s dd hd
        pure (.susp w0)
    | .trunc A => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s dd hd
        pure (.trunc w0)
    | .id A a0 a1 => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s dd hd
        let w1 ← a0.dsubstFastAtM s dd hd
        let w2 ← a1.dsubstFastAtM s dd hd
        pure (.id w0 w1 w2)
    | .quot A R => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s dd hd
        let w1 ← R.dsubstFastAtM s dd hd
        pure (.quot w0 w1)
    | .pushout A B C f g => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s dd hd
        let w1 ← B.dsubstFastAtM s dd hd
        let w2 ← C.dsubstFastAtM s dd hd
        let w3 ← f.dsubstFastAtM s dd hd
        let w4 ← g.dsubstFastAtM s dd hd
        pure (.pushout w0 w1 w2 w3 w4)

  /-- The single source of `Tm.dsubstFastAt` (issue #124); see `Ty.dsubstFastAtM`. -/
  @[specialize] def Tm.dsubstFastAtM {m : Type → Type} [Monad m] [MonadTick m] {k0 d0 d n : Nat}
      (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) : Tm d n → m (Tm (k0 + dd) n)
    | .var x => do MonadTick.tick; pure (.var x)
    | .const c ls => do MonadTick.tick; pure (.const c ls)
    | .emptyRec C t => do
        MonadTick.tick
        let w0 ← C.dsubstFastAtM s dd hd
        let w1 ← t.dsubstFastAtM s dd hd
        pure (.emptyRec w0 w1)
    | .tt => do MonadTick.tick; pure .tt
    | .true => do MonadTick.tick; pure .true
    | .false => do MonadTick.tick; pure .false
    | .boolRec C t u0 u1 => do
        MonadTick.tick
        let w0 ← C.dsubstFastAtM s dd hd
        let w1 ← t.dsubstFastAtM s dd hd
        let w2 ← u0.dsubstFastAtM s dd hd
        let w3 ← u1.dsubstFastAtM s dd hd
        pure (.boolRec w0 w1 w2 w3)
    | .zero => do MonadTick.tick; pure .zero
    | .natLit k => do MonadTick.tick; pure (.natLit k)
    | .succ t => do
        MonadTick.tick
        let w0 ← t.dsubstFastAtM s dd hd
        pure (.succ w0)
    | .natRec C z sTerm t => do
        MonadTick.tick
        let w0 ← C.dsubstFastAtM s dd hd
        let w1 ← z.dsubstFastAtM s dd hd
        let w2 ← sTerm.dsubstFastAtM s dd hd
        let w3 ← t.dsubstFastAtM s dd hd
        pure (.natRec w0 w1 w2 w3)
    | .inl t => do
        MonadTick.tick
        let w0 ← t.dsubstFastAtM s dd hd
        pure (.inl w0)
    | .inr t => do
        MonadTick.tick
        let w0 ← t.dsubstFastAtM s dd hd
        pure (.inr w0)
    | .sumRec C u v t => do
        MonadTick.tick
        let w0 ← C.dsubstFastAtM s dd hd
        let w1 ← u.dsubstFastAtM s dd hd
        let w2 ← v.dsubstFastAtM s dd hd
        let w3 ← t.dsubstFastAtM s dd hd
        pure (.sumRec w0 w1 w2 w3)
    | .lam A t => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s dd hd
        let w1 ← t.dsubstFastAtM s dd hd
        pure (.lam w0 w1)
    | .app f u => do
        MonadTick.tick
        let w0 ← f.dsubstFastAtM s dd hd
        let w1 ← u.dsubstFastAtM s dd hd
        pure (.app w0 w1)
    | .pair t u => do
        MonadTick.tick
        let w0 ← t.dsubstFastAtM s dd hd
        let w1 ← u.dsubstFastAtM s dd hd
        pure (.pair w0 w1)
    | .fst t => do
        MonadTick.tick
        let w0 ← t.dsubstFastAtM s dd hd
        pure (.fst w0)
    | .snd t => do
        MonadTick.tick
        let w0 ← t.dsubstFastAtM s dd hd
        pure (.snd w0)
    | .plam t => do
        MonadTick.tick
        let w0 ← t.dsubstFastAtM s (dd + 1) (by omega)
        pure (.plam w0)
    | .papp p r => do
        MonadTick.tick
        let w0 ← p.dsubstFastAtM s dd hd
        pure (.papp w0 (r.dsubstFastAt s dd hd))
    | .abort => do MonadTick.tick; pure .abort
    | .split φ t ψ u => do
        MonadTick.tick
        let w0 ← φ.dsubstFastAtM s dd hd
        let w1 ← t.dsubstFastAtM s dd hd
        let w2 ← ψ.dsubstFastAtM s dd hd
        let w3 ← u.dsubstFastAtM s dd hd
        pure (.split w0 w1 w2 w3)
    | .com A r r' φ t b => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s (dd + 1) (by omega)
        let w1 ← φ.dsubstFastAtM s dd hd
        let w2 ← t.dsubstFastAtM s (dd + 1) (by omega)
        let w3 ← b.dsubstFastAtM s dd hd
        pure (.com w0 (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd) w1 w2 w3)
    | .fhcom A r r' φ t b => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s dd hd
        let w1 ← φ.dsubstFastAtM s dd hd
        let w2 ← t.dsubstFastAtM s (dd + 1) (by omega)
        let w3 ← b.dsubstFastAtM s dd hd
        pure (.fhcom w0 (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd) w1 w2 w3)
    | .ann t A => do
        MonadTick.tick
        let w0 ← t.dsubstFastAtM s dd hd
        let w1 ← A.dsubstFastAtM s dd hd
        pure (.ann w0 w1)
    | .cEmpty l => do MonadTick.tick; pure (.cEmpty l)
    | .cUnit l => do MonadTick.tick; pure (.cUnit l)
    | .cBool l => do MonadTick.tick; pure (.cBool l)
    | .cNat l => do MonadTick.tick; pure (.cNat l)
    | .cU l j => do MonadTick.tick; pure (.cU l j)
    | .cSum a b => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        let w1 ← b.dsubstFastAtM s dd hd
        pure (.cSum w0 w1)
    | .cPi a b => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        let w1 ← b.dsubstFastAtM s dd hd
        pure (.cPi w0 w1)
    | .cSigma a b => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        let w1 ← b.dsubstFastAtM s dd hd
        pure (.cSigma w0 w1)
    | .cPathP a a0 a1 => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s (dd + 1) (by omega)
        let w1 ← a0.dsubstFastAtM s dd hd
        let w2 ← a1.dsubstFastAtM s dd hd
        pure (.cPathP w0 w1 w2)
    | .cGlue φ t e b => do
        MonadTick.tick
        let w0 ← φ.dsubstFastAtM s dd hd
        let w1 ← t.dsubstFastAtM s dd hd
        let w2 ← e.dsubstFastAtM s dd hd
        let w3 ← b.dsubstFastAtM s dd hd
        pure (.cGlue w0 w1 w2 w3)
    | .lift a => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        pure (.lift w0)
    | .glueTm φ T e B t a => do
        MonadTick.tick
        let w0 ← φ.dsubstFastAtM s dd hd
        let w1 ← T.dsubstFastAtM s dd hd
        let w2 ← e.dsubstFastAtM s dd hd
        let w3 ← B.dsubstFastAtM s dd hd
        let w4 ← t.dsubstFastAtM s dd hd
        let w5 ← a.dsubstFastAtM s dd hd
        pure (.glueTm w0 w1 w2 w3 w4 w5)
    | .unglue φ e B g => do
        MonadTick.tick
        let w0 ← φ.dsubstFastAtM s dd hd
        let w1 ← e.dsubstFastAtM s dd hd
        let w2 ← B.dsubstFastAtM s dd hd
        let w3 ← g.dsubstFastAtM s dd hd
        pure (.unglue w0 w1 w2 w3)
    | .nil => do MonadTick.tick; pure .nil
    | .cons h t => do
        MonadTick.tick
        let w0 ← h.dsubstFastAtM s dd hd
        let w1 ← t.dsubstFastAtM s dd hd
        pure (.cons w0 w1)
    | .listRec C z c xs => do
        MonadTick.tick
        let w0 ← C.dsubstFastAtM s dd hd
        let w1 ← z.dsubstFastAtM s dd hd
        let w2 ← c.dsubstFastAtM s dd hd
        let w3 ← xs.dsubstFastAtM s dd hd
        pure (.listRec w0 w1 w2 w3)
    | .cList a => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        pure (.cList w0)
    | .base => do MonadTick.tick; pure .base
    | .loop r => do MonadTick.tick; pure (.loop (r.dsubstFastAt s dd hd))
    | .s1Rec C b l x => do
        MonadTick.tick
        let w0 ← C.dsubstFastAtM s dd hd
        let w1 ← b.dsubstFastAtM s dd hd
        let w2 ← l.dsubstFastAtM s (dd + 1) (by omega)
        let w3 ← x.dsubstFastAtM s dd hd
        pure (.s1Rec w0 w1 w2 w3)
    | .cS1 l => do MonadTick.tick; pure (.cS1 l)
    | .north => do MonadTick.tick; pure .north
    | .south => do MonadTick.tick; pure .south
    | .merid a r => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        pure (.merid w0 (r.dsubstFastAt s dd hd))
    | .suspRec C nTerm sTerm m x => do
        MonadTick.tick
        let w0 ← C.dsubstFastAtM s dd hd
        let w1 ← nTerm.dsubstFastAtM s dd hd
        let w2 ← sTerm.dsubstFastAtM s dd hd
        let w3 ← m.dsubstFastAtM s (dd + 1) (by omega)
        let w4 ← x.dsubstFastAtM s dd hd
        pure (.suspRec w0 w1 w2 w3 w4)
    | .coeHit A r r' b => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s (dd + 1) (by omega)
        let w1 ← b.dsubstFastAtM s dd hd
        pure (.coeHit w0 (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd) w1)
    | .cSusp a => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        pure (.cSusp w0)
    | .inTrunc a => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        pure (.inTrunc w0)
    | .squash x y r => do
        MonadTick.tick
        let w0 ← x.dsubstFastAtM s dd hd
        let w1 ← y.dsubstFastAtM s dd hd
        pure (.squash w0 w1 (r.dsubstFastAt s dd hd))
    | .truncRec C f sq x => do
        MonadTick.tick
        let w0 ← C.dsubstFastAtM s dd hd
        let w1 ← f.dsubstFastAtM s dd hd
        let w2 ← sq.dsubstFastAtM s dd hd
        let w3 ← x.dsubstFastAtM s dd hd
        pure (.truncRec w0 w1 w2 w3)
    | .cTrunc a => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        pure (.cTrunc w0)
    | .idIn φ p => do
        MonadTick.tick
        let w0 ← φ.dsubstFastAtM s dd hd
        let w1 ← p.dsubstFastAtM s dd hd
        pure (.idIn w0 w1)
    | .idRec A a0 C dTerm e => do
        MonadTick.tick
        let w0 ← A.dsubstFastAtM s dd hd
        let w1 ← a0.dsubstFastAtM s dd hd
        let w2 ← C.dsubstFastAtM s dd hd
        let w3 ← dTerm.dsubstFastAtM s dd hd
        let w4 ← e.dsubstFastAtM s dd hd
        pure (.idRec w0 w1 w2 w3 w4)
    | .cId a a0 a1 => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        let w1 ← a0.dsubstFastAtM s dd hd
        let w2 ← a1.dsubstFastAtM s dd hd
        pure (.cId w0 w1 w2)
    | .quotIn a => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        pure (.quotIn w0)
    | .quotEq a0 a1 rel r => do
        MonadTick.tick
        let w0 ← a0.dsubstFastAtM s dd hd
        let w1 ← a1.dsubstFastAtM s dd hd
        let w2 ← rel.dsubstFastAtM s dd hd
        pure (.quotEq w0 w1 w2 (r.dsubstFastAt s dd hd))
    | .quotTrunc x y p q r s' => do
        MonadTick.tick
        let w0 ← x.dsubstFastAtM s dd hd
        let w1 ← y.dsubstFastAtM s dd hd
        let w2 ← p.dsubstFastAtM s dd hd
        let w3 ← q.dsubstFastAtM s dd hd
        pure (.quotTrunc w0 w1 w2 w3 (r.dsubstFastAt s dd hd) (s'.dsubstFastAt s dd hd))
    | .quotRec C f eq tr x => do
        MonadTick.tick
        let w0 ← C.dsubstFastAtM s dd hd
        let w1 ← f.dsubstFastAtM s dd hd
        let w2 ← eq.dsubstFastAtM s dd hd
        let w3 ← tr.dsubstFastAtM s dd hd
        let w4 ← x.dsubstFastAtM s dd hd
        pure (.quotRec w0 w1 w2 w3 w4)
    | .cQuot a r => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        let w1 ← r.dsubstFastAtM s dd hd
        pure (.cQuot w0 w1)
    | .inlP a => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        pure (.inlP w0)
    | .inrP b => do
        MonadTick.tick
        let w0 ← b.dsubstFastAtM s dd hd
        pure (.inrP w0)
    | .glueP f g c r => do
        MonadTick.tick
        let w0 ← f.dsubstFastAtM s dd hd
        let w1 ← g.dsubstFastAtM s dd hd
        let w2 ← c.dsubstFastAtM s dd hd
        pure (.glueP w0 w1 w2 (r.dsubstFastAt s dd hd))
    | .pushoutRec M fl fr fg x => do
        MonadTick.tick
        let w0 ← M.dsubstFastAtM s dd hd
        let w1 ← fl.dsubstFastAtM s dd hd
        let w2 ← fr.dsubstFastAtM s dd hd
        let w3 ← fg.dsubstFastAtM s (dd + 1) (by omega)
        let w4 ← x.dsubstFastAtM s dd hd
        pure (.pushoutRec w0 w1 w2 w3 w4)
    | .cPushout a b c f g => do
        MonadTick.tick
        let w0 ← a.dsubstFastAtM s dd hd
        let w1 ← b.dsubstFastAtM s dd hd
        let w2 ← c.dsubstFastAtM s dd hd
        let w3 ← f.dsubstFastAtM s dd hd
        let w4 ← g.dsubstFastAtM s dd hd
        pure (.cPushout w0 w1 w2 w3 w4)
end

/-- Dimension substitution under `dd` binders: `Ty.dsubstFastAtM` run in `Id`. -/
def Ty.dsubstFastAt {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
    (A : Ty d n) : Ty (k0 + dd) n :=
  Id.run (A.dsubstFastAtM s dd hd)

/-- `Ty.dsubstFastAt` for terms: `Tm.dsubstFastAtM` run in `Id`. -/
def Tm.dsubstFastAt {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
    (t : Tm d n) : Tm (k0 + dd) n :=
  Id.run (t.dsubstFastAtM s dd hd)


def Ty.dsubstFast {k d n : Nat} (s : FastDSub k d) (A : Ty d n) : Ty k n :=
  A.dsubstFastAt s 0 rfl

def Tm.dsubstFast {k d n : Nat} (s : FastDSub k d) (t : Tm d n) : Tm k n :=
  t.dsubstFastAt s 0 rfl

def Ctx.dsubstFast {k d : Nat} (s : FastDSub k d) : ∀ {n : Nat}, Ctx d n → Ctx k n
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => .snoc (Γ.dsubstFast s) (A.dsubstFast s)

abbrev Ty.dsubst1Fast {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) : Ty d n :=
  A.dsubstFast (.single r)

abbrev Tm.dsubst1Fast {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) : Tm d n :=
  t.dsubstFast (.single r)

/-! ## 5. Zero-Closure Shorthands for the HIT & Cubical Reducts (issues #124/#125) -/

/-- Shift a dimension under one fresh dimension binder without a `DSub` closure. -/
abbrev Dim.dshiftFast {d : Nat} (r : Dim d) : Dim (d + 1) :=
  r.dshiftAt 0 1 (Nat.le_refl _)

/-- Shift a cofibration under one fresh dimension binder without `DSub.lift`. -/
abbrev Cof.dshiftFast {d : Nat} (a : Cof d) : Cof (d + 1) :=
  a.dshiftAt 0 1 (Nat.le_refl _)

/-- Substitute `r` for dimension `0` in a cofibration without `DSub.single`/`DSub.lift`. -/
abbrev Cof.dsubst1Fast {d : Nat} (a : Cof (d + 1)) (r : Dim d) : Cof d :=
  a.dsubstFastAt (.single r) 0 rfl

/-- Shift every cofibration of a face context under one fresh dimension binder. -/
def FaceCtx.dshiftFast {d : Nat} : FaceCtx d → FaceCtx (d + 1)
  | [] => []
  | a :: Φ => a.dshiftFast :: FaceCtx.dshiftFast Φ

/-- `A.dsubst DSub.wk1` (insert an unused dimension at index `1`). -/
abbrev Ty.dwk1Fast {d n : Nat} (A : Ty (d + 1) n) : Ty (d + 2) n := A.dsubstFast .wk1
abbrev Tm.dwk1Fast {d n : Nat} (t : Tm (d + 1) n) : Tm (d + 2) n := t.dsubstFast .wk1

/-- `A.dsubst DSub.swap01` (swap the two innermost dimensions). -/
abbrev Ty.dswap01Fast {d n : Nat} (A : Ty (d + 2) n) : Ty (d + 2) n := A.dsubstFast .swap01

/-- Constant-time `Bool` equality on dimensions: endpoints by constructor, variables by index.
    Unlike `decide (r = s)` through the derived `DecidableEq` instance, it builds no boxed
    `Decidable` (`Dim.beq_eq_decide` relates the two). -/
def Dim.beq {d : Nat} : Dim d → Dim d → Bool
  | .zero, .zero => true
  | .one, .one => true
  | .var i, .var j => if i.val = j.val then true else false
  | _, _ => false

theorem Dim.beq_eq_decide {d : Nat} (r s : Dim d) : Dim.beq r s = decide (r = s) := by
  cases r <;> cases s <;> simp only [Dim.beq, reduceCtorEq, decide_false, decide_true,
    Dim.var.injEq, Fin.ext_iff]
  split <;> simp_all

end Feijoa.Syntax
