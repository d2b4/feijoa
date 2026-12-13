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


def shiftTerm {d0 m0 d : Nat} (dd td : Nat) (hd : d0 + dd = d) (u : Tm d0 m0) : Tm d (m0 + td) :=
  match dd with
  | 0 =>
      match td with
      | 0 => hd ▸ u
      | td + 1 => u.shiftDT 0 0 (by omega) 0 (td + 1) (Nat.le_refl _)
  | dd + 1 => u.shiftDT 0 (dd + 1) (by omega) 0 td (Nat.le_refl _)


def FastTSub.applyVar {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : n0 + td = n) (x : Fin n) : Tm d (m0 + td) :=
  if hlt : x.val < td then
    .var ⟨x.val, by omega⟩
  else
    match s with
    | .single u =>
        if h0 : x.val = td then shiftTerm dd td hd u
        else .var ⟨x.val - 1, by omega⟩
    | .pair2 u1 u0 =>
        if h0 : x.val = td then shiftTerm dd td hd u0
        else if h1 : x.val = td + 1 then shiftTerm dd td hd u1
        else .var ⟨x.val - 2, by omega⟩
    | .pair3 u2 u1 u0 =>
        if h0 : x.val = td then shiftTerm dd td hd u0
        else if h1 : x.val = td + 1 then shiftTerm dd td hd u1
        else if h2 : x.val = td + 2 then shiftTerm dd td hd u2
        else .var ⟨x.val - 3, by omega⟩
    | .replace0 u =>
        if h0 : x.val = td then shiftTerm dd td hd u
        else .var ⟨x.val, by omega⟩
    | .natStep =>
        if h0 : x.val = td then .succ (.var ⟨td + 1, by omega⟩)
        else .var ⟨x.val + 1, by omega⟩
    | .listStep =>
        if h0 : x.val = td then .cons (.var ⟨td + 2, by omega⟩) (.var ⟨td + 1, by omega⟩)
        else .var ⟨x.val + 2, by omega⟩
    | .inlSub =>
        if h0 : x.val = td then .inl (.var ⟨td, by omega⟩)
        else .var ⟨x.val, by omega⟩
    | .inrSub =>
        if h0 : x.val = td then .inr (.var ⟨td, by omega⟩)
        else .var ⟨x.val, by omega⟩
    | .suspMerid =>
        if h0 : x.val = td then .merid (.var ⟨td, by omega⟩) (.var ⟨dd, by omega⟩)
        else .var ⟨x.val, by omega⟩
    | .inTruncSub =>
        if h0 : x.val = td then .inTrunc (.var ⟨td, by omega⟩)
        else .var ⟨x.val, by omega⟩
    | .quotInSub =>
        if h0 : x.val = td then .quotIn (.var ⟨td, by omega⟩)
        else .var ⟨x.val, by omega⟩
    | .head k u =>
        if h0 : x.val = td then shiftTerm dd td hd u
        else .var ⟨x.val + k, by omega⟩
    | .spine args hlen =>
        let k := args.size
        if hsp : x.val < td + k then
          shiftTerm dd td hd (args[td + k - 1 - x.val]'(by omega))
        else .var ⟨x.val - k, by omega⟩


theorem eq_addk {a b : Nat} (k : Nat) (h : a = b) : a + k = b + k := congrArg (· + k) h

mutual
  def Ty.tsubstFastAt {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0)
      (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      Ty d n → Ty d (m0 + td)
    | .empty => .empty
    | .unit => .unit
    | .bool => .bool
    | .nat => .nat
    | .sum A B => .sum (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn)
    | .pi A B => .pi (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
    | .sigma A B => .sigma (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
    | .pathP A a0 a1 =>
        .pathP (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn)
          (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn)
    | .u l => .u l
    | .el a => .el (a.tsubstFastAt s dd td hd hn)
    | .glue φ T e B =>
        .glue φ (T.tsubstFastAt s dd td hd hn) (e.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn)
    | .list A => .list (A.tsubstFastAt s dd td hd hn)
    | .s1 => .s1
    | .susp A => .susp (A.tsubstFastAt s dd td hd hn)
    | .trunc A => .trunc (A.tsubstFastAt s dd td hd hn)
    | .id A a0 a1 =>
        .id (A.tsubstFastAt s dd td hd hn) (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn)
    | .quot A R =>
        .quot (A.tsubstFastAt s dd td hd hn) (R.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn))
    | .pushout A B C f g =>
        .pushout (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn)
          (C.tsubstFastAt s dd td hd hn) (f.tsubstFastAt s dd td hd hn) (g.tsubstFastAt s dd td hd hn)

  def Tm.tsubstFastAt {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0)
      (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      Tm d n → Tm d (m0 + td)
    | .var x => s.applyVar dd td hd hn x
    | .const c ls => .const c ls
    | .emptyRec C t => .emptyRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 =>
        .boolRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn)
          (u0.tsubstFastAt s dd td hd hn) (u1.tsubstFastAt s dd td hd hn)
    | .zero => .zero
    | .natLit k => .natLit k
    | .succ t => .succ (t.tsubstFastAt s dd td hd hn)
    | .natRec C z sTerm t =>
        .natRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (z.tsubstFastAt s dd td hd hn)
          (sTerm.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) (t.tsubstFastAt s dd td hd hn)
    | .inl t => .inl (t.tsubstFastAt s dd td hd hn)
    | .inr t => .inr (t.tsubstFastAt s dd td hd hn)
    | .sumRec C u v t =>
        .sumRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (u.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
          (v.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn)
    | .lam A t => .lam (A.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
    | .app f u => .app (f.tsubstFastAt s dd td hd hn) (u.tsubstFastAt s dd td hd hn)
    | .pair t u => .pair (t.tsubstFastAt s dd td hd hn) (u.tsubstFastAt s dd td hd hn)
    | .fst t => .fst (t.tsubstFastAt s dd td hd hn)
    | .snd t => .snd (t.tsubstFastAt s dd td hd hn)
    | .plam t => .plam (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn)
    | .papp p r => .papp (p.tsubstFastAt s dd td hd hn) r
    | .abort => .abort
    | .split φ t ψ u => .split φ (t.tsubstFastAt s dd td hd hn) ψ (u.tsubstFastAt s dd td hd hn)
    | .com A r r' φ t b =>
        .com (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) r r' φ
          (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (b.tsubstFastAt s dd td hd hn)
    | .fhcom A r r' φ t b =>
        .fhcom (A.tsubstFastAt s dd td hd hn) r r' φ
          (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (b.tsubstFastAt s dd td hd hn)
    | .ann t A => .ann (t.tsubstFastAt s dd td hd hn) (A.tsubstFastAt s dd td hd hn)
    | .cEmpty l => .cEmpty l
    | .cUnit l => .cUnit l
    | .cBool l => .cBool l
    | .cNat l => .cNat l
    | .cU l j => .cU l j
    | .cSum a b => .cSum (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd td hd hn)
    | .cPi a b => .cPi (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
    | .cSigma a b => .cSigma (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
    | .cPathP a a0 a1 =>
        .cPathP (a.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn)
          (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn)
    | .cGlue φ t e b =>
        .cGlue φ (t.tsubstFastAt s dd td hd hn) (e.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd td hd hn)
    | .lift a => .lift (a.tsubstFastAt s dd td hd hn)
    | .glueTm φ T e B t a =>
        .glueTm φ (T.tsubstFastAt s dd td hd hn) (e.tsubstFastAt s dd td hd hn)
          (B.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd td hd hn) (a.tsubstFastAt s dd td hd hn)
    | .unglue φ e B g =>
        .unglue φ (e.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd td hd hn) (g.tsubstFastAt s dd td hd hn)
    | .nil => .nil
    | .cons h t => .cons (h.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd td hd hn)
    | .listRec C z c xs =>
        .listRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (z.tsubstFastAt s dd td hd hn)
          (c.tsubstFastAt s dd (td + 3) hd (eq_addk 3 hn)) (xs.tsubstFastAt s dd td hd hn)
    | .cList a => .cList (a.tsubstFastAt s dd td hd hn)
    | .base => .base
    | .loop r => .loop r
    | .s1Rec C b l x =>
        .s1Rec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (b.tsubstFastAt s dd td hd hn)
          (l.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (x.tsubstFastAt s dd td hd hn)
    | .cS1 l => .cS1 l
    | .north => .north
    | .south => .south
    | .merid a r => .merid (a.tsubstFastAt s dd td hd hn) r
    | .suspRec C nTerm sTerm m x =>
        .suspRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (nTerm.tsubstFastAt s dd td hd hn)
          (sTerm.tsubstFastAt s dd td hd hn) (m.tsubstFastAt s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn))
          (x.tsubstFastAt s dd td hd hn)
    | .coeHit A r r' b =>
        .coeHit (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) r r' (b.tsubstFastAt s dd td hd hn)
    | .cSusp a => .cSusp (a.tsubstFastAt s dd td hd hn)
    | .inTrunc a => .inTrunc (a.tsubstFastAt s dd td hd hn)
    | .squash x y r => .squash (x.tsubstFastAt s dd td hd hn) (y.tsubstFastAt s dd td hd hn) r
    | .truncRec C f sq x =>
        .truncRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (f.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
          (sq.tsubstFastAt s dd td hd hn) (x.tsubstFastAt s dd td hd hn)
    | .cTrunc a => .cTrunc (a.tsubstFastAt s dd td hd hn)
    | .idIn φ p => .idIn φ (p.tsubstFastAt s dd td hd hn)
    | .idRec A a0 C dTerm e =>
        .idRec (A.tsubstFastAt s dd td hd hn) (a0.tsubstFastAt s dd td hd hn)
          (C.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) (dTerm.tsubstFastAt s dd td hd hn)
          (e.tsubstFastAt s dd td hd hn)
    | .cId a a0 a1 => .cId (a.tsubstFastAt s dd td hd hn) (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn)
    | .quotIn a => .quotIn (a.tsubstFastAt s dd td hd hn)
    | .quotEq a0 a1 rel r =>
        .quotEq (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn) (rel.tsubstFastAt s dd td hd hn) r
    | .quotTrunc x y p q r s' =>
        .quotTrunc (x.tsubstFastAt s dd td hd hn) (y.tsubstFastAt s dd td hd hn)
          (p.tsubstFastAt s dd td hd hn) (q.tsubstFastAt s dd td hd hn) r s'
    | .quotRec C f eq tr x =>
        .quotRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (f.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
          (eq.tsubstFastAt s dd td hd hn) (tr.tsubstFastAt s dd td hd hn) (x.tsubstFastAt s dd td hd hn)
    | .cQuot a r =>
        .cQuot (a.tsubstFastAt s dd td hd hn) (r.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn))
    | .inlP a => .inlP (a.tsubstFastAt s dd td hd hn)
    | .inrP b => .inrP (b.tsubstFastAt s dd td hd hn)
    | .glueP f g c r =>
        .glueP (f.tsubstFastAt s dd td hd hn) (g.tsubstFastAt s dd td hd hn) (c.tsubstFastAt s dd td hd hn) r
    | .pushoutRec M fl fr fg x =>
        .pushoutRec (M.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
          (fl.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
          (fr.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn))
          (fg.tsubstFastAt s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn))
          (x.tsubstFastAt s dd td hd hn)
    | .cPushout a b c f g =>
        .cPushout (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd td hd hn)
          (c.tsubstFastAt s dd td hd hn) (f.tsubstFastAt s dd td hd hn) (g.tsubstFastAt s dd td hd hn)
end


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
  | dd => r.dshiftAt 0 dd (Nat.le_refl _)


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


def Cof.dsubstFastAt {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    Cof d → Cof (k0 + dd)
  | .ceq r u => .ceq (r.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
  | .cor a b => .cor (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
  | .cand a b => .cand (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
  | .call a => .call (a.dsubstFastAt s (dd + 1) (eq_addk 1 hd))


mutual
  def Ty.dsubstFastAt {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
      Ty d n → Ty (k0 + dd) n
    | .empty => .empty
    | .unit => .unit
    | .bool => .bool
    | .nat => .nat
    | .sum A B => .sum (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd)
    | .pi A B => .pi (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd)
    | .sigma A B => .sigma (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd)
    | .pathP A a0 a1 =>
        .pathP (A.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd)
    | .u l => .u l
    | .el a => .el (a.dsubstFastAt s dd hd)
    | .glue φ T e B =>
        .glue (φ.dsubstFastAt s dd hd) (T.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd)
    | .list A => .list (A.dsubstFastAt s dd hd)
    | .s1 => .s1
    | .susp A => .susp (A.dsubstFastAt s dd hd)
    | .trunc A => .trunc (A.dsubstFastAt s dd hd)
    | .id A a0 a1 => .id (A.dsubstFastAt s dd hd) (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd)
    | .quot A R => .quot (A.dsubstFastAt s dd hd) (R.dsubstFastAt s dd hd)
    | .pushout A B C f g =>
        .pushout (A.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd) (C.dsubstFastAt s dd hd)
          (f.dsubstFastAt s dd hd) (g.dsubstFastAt s dd hd)

  def Tm.dsubstFastAt {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
      Tm d n → Tm (k0 + dd) n
    | .var x => .var x
    | .const c ls => .const c ls
    | .emptyRec C t => .emptyRec (C.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 =>
        .boolRec (C.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
          (u0.dsubstFastAt s dd hd) (u1.dsubstFastAt s dd hd)
    | .zero => .zero
    | .natLit k => .natLit k
    | .succ t => .succ (t.dsubstFastAt s dd hd)
    | .natRec C z sTerm t =>
        .natRec (C.dsubstFastAt s dd hd) (z.dsubstFastAt s dd hd)
          (sTerm.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .inl t => .inl (t.dsubstFastAt s dd hd)
    | .inr t => .inr (t.dsubstFastAt s dd hd)
    | .sumRec C u v t =>
        .sumRec (C.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
          (v.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .lam A t => .lam (A.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .app f u => .app (f.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
    | .pair t u => .pair (t.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
    | .fst t => .fst (t.dsubstFastAt s dd hd)
    | .snd t => .snd (t.dsubstFastAt s dd hd)
    | .plam t => .plam (t.dsubstFastAt s (dd + 1) (eq_addk 1 hd))
    | .papp p r => .papp (p.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .abort => .abort
    | .split φ t ψ u =>
        .split (φ.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
          (ψ.dsubstFastAt s dd hd) (u.dsubstFastAt s dd hd)
    | .com A r r' φ t b =>
        .com (A.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd)
          (φ.dsubstFastAt s dd hd) (t.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (b.dsubstFastAt s dd hd)
    | .fhcom A r r' φ t b =>
        .fhcom (A.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd)
          (φ.dsubstFastAt s dd hd) (t.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (b.dsubstFastAt s dd hd)
    | .ann t A => .ann (t.dsubstFastAt s dd hd) (A.dsubstFastAt s dd hd)
    | .cEmpty l => .cEmpty l
    | .cUnit l => .cUnit l
    | .cBool l => .cBool l
    | .cNat l => .cNat l
    | .cU l j => .cU l j
    | .cSum a b => .cSum (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
    | .cPi a b => .cPi (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
    | .cSigma a b => .cSigma (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
    | .cPathP a a0 a1 =>
        .cPathP (a.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd)
    | .cGlue φ t e b =>
        .cGlue (φ.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
          (e.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
    | .lift a => .lift (a.dsubstFastAt s dd hd)
    | .glueTm φ T e B t a =>
        .glueTm (φ.dsubstFastAt s dd hd) (T.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd)
          (B.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd) (a.dsubstFastAt s dd hd)
    | .unglue φ e B g =>
        .unglue (φ.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd) (B.dsubstFastAt s dd hd) (g.dsubstFastAt s dd hd)
    | .nil => .nil
    | .cons h t => .cons (h.dsubstFastAt s dd hd) (t.dsubstFastAt s dd hd)
    | .listRec C z c xs =>
        .listRec (C.dsubstFastAt s dd hd) (z.dsubstFastAt s dd hd)
          (c.dsubstFastAt s dd hd) (xs.dsubstFastAt s dd hd)
    | .cList a => .cList (a.dsubstFastAt s dd hd)
    | .base => .base
    | .loop r => .loop (r.dsubstFastAt s dd hd)
    | .s1Rec C b l x =>
        .s1Rec (C.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
          (l.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (x.dsubstFastAt s dd hd)
    | .cS1 l => .cS1 l
    | .north => .north
    | .south => .south
    | .merid a r => .merid (a.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .suspRec C nTerm sTerm m x =>
        .suspRec (C.dsubstFastAt s dd hd) (nTerm.dsubstFastAt s dd hd)
          (sTerm.dsubstFastAt s dd hd) (m.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (x.dsubstFastAt s dd hd)
    | .coeHit A r r' b =>
        .coeHit (A.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (r.dsubstFastAt s dd hd)
          (r'.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd)
    | .cSusp a => .cSusp (a.dsubstFastAt s dd hd)
    | .inTrunc a => .inTrunc (a.dsubstFastAt s dd hd)
    | .squash x y r => .squash (x.dsubstFastAt s dd hd) (y.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .truncRec C f sq x =>
        .truncRec (C.dsubstFastAt s dd hd) (f.dsubstFastAt s dd hd)
          (sq.dsubstFastAt s dd hd) (x.dsubstFastAt s dd hd)
    | .cTrunc a => .cTrunc (a.dsubstFastAt s dd hd)
    | .idIn φ p => .idIn (φ.dsubstFastAt s dd hd) (p.dsubstFastAt s dd hd)
    | .idRec A a0 C dTerm e =>
        .idRec (A.dsubstFastAt s dd hd) (a0.dsubstFastAt s dd hd) (C.dsubstFastAt s dd hd)
          (dTerm.dsubstFastAt s dd hd) (e.dsubstFastAt s dd hd)
    | .cId a a0 a1 => .cId (a.dsubstFastAt s dd hd) (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd)
    | .quotIn a => .quotIn (a.dsubstFastAt s dd hd)
    | .quotEq a0 a1 rel r =>
        .quotEq (a0.dsubstFastAt s dd hd) (a1.dsubstFastAt s dd hd) (rel.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .quotTrunc x y p q r s' =>
        .quotTrunc (x.dsubstFastAt s dd hd) (y.dsubstFastAt s dd hd)
          (p.dsubstFastAt s dd hd) (q.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd) (s'.dsubstFastAt s dd hd)
    | .quotRec C f eq tr x =>
        .quotRec (C.dsubstFastAt s dd hd) (f.dsubstFastAt s dd hd)
          (eq.dsubstFastAt s dd hd) (tr.dsubstFastAt s dd hd) (x.dsubstFastAt s dd hd)
    | .cQuot a r => .cQuot (a.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .inlP a => .inlP (a.dsubstFastAt s dd hd)
    | .inrP b => .inrP (b.dsubstFastAt s dd hd)
    | .glueP f g c r =>
        .glueP (f.dsubstFastAt s dd hd) (g.dsubstFastAt s dd hd) (c.dsubstFastAt s dd hd) (r.dsubstFastAt s dd hd)
    | .pushoutRec M fl fr fg x =>
        .pushoutRec (M.dsubstFastAt s dd hd) (fl.dsubstFastAt s dd hd) (fr.dsubstFastAt s dd hd)
          (fg.dsubstFastAt s (dd + 1) (eq_addk 1 hd)) (x.dsubstFastAt s dd hd)
    | .cPushout a b c f g =>
        .cPushout (a.dsubstFastAt s dd hd) (b.dsubstFastAt s dd hd) (c.dsubstFastAt s dd hd)
          (f.dsubstFastAt s dd hd) (g.dsubstFastAt s dd hd)
end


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

end Feijoa.Syntax
