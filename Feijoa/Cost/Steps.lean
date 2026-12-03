import Feijoa.Cost.Tick
import Feijoa.Cost.Measure

/-!
# Step counts proved on the production source (`Feijoa.Cost.Steps`, issue #124)

`Ty.shiftDT` and `Tm.shiftDT` are `Ty.shiftDTM` and `Tm.shiftDTM` run in `Id`. Run in `Cost`, the
same source counts its ticks, one per `Ty` or `Tm` node it visits:
- `Ty.shiftDTM_cost`, `Tm.shiftDTM_cost`: the count is exactly the input's `size`, for every cut
  and offset, so the shift is linear in the number of type and term nodes;
- `Ty.shiftDTM_val`, `Tm.shiftDTM_val`: the counted run computes the production result.

The count covers the `Ty` and `Tm` nodes. The calls to `Dim.dshiftAt` and `Cof.dshiftAt` are not
counted, as `size` counts neither: `Dim.dshiftAt` takes constant time, and `Cof.dshiftAt` is linear
in the cofibration.

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it, so it never
reaches `Feijoa` or the `feijoa` binary.
-/

namespace Feijoa.Syntax

set_option maxHeartbeats 400000 in
mutual
  theorem Ty.shiftDTM_cost {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
      (A : Ty d n) → (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost = A.size
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by
        simp only [Ty.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Ty.size, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .pi A B => by
        simp only [Ty.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Ty.size, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega)]
        omega
    | .sigma A B => by
        simp only [Ty.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Ty.size, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega)]
        omega
    | .pathP A a0 a1 => by
        simp only [Ty.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Ty.size, A.shiftDTM_cost (dcut + 1) ddelta (by omega) tcut tdelta hn,
          a0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .u l => rfl
    | .el a => by
        simp only [Ty.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Ty.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .glue φ T e B => by
        simp only [Ty.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Ty.size, T.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .list A => by
        simp only [Ty.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Ty.size, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .s1 => rfl
    | .susp A => by
        simp only [Ty.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Ty.size, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .trunc A => by
        simp only [Ty.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Ty.size, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .id A a0 a1 => by
        simp only [Ty.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Ty.size, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .quot A R => by
        simp only [Ty.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Ty.size, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          R.shiftDTM_cost dcut ddelta hd (tcut + 2) tdelta (by omega)]
        omega
    | .pushout A B C f g => by
        simp only [Ty.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Ty.size, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          C.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          f.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega

  theorem Tm.shiftDTM_cost {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
      (t : Tm d n) → (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost = t.size
    | .var x => rfl
    | .const c ls => rfl
    | .emptyRec C t => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, C.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, C.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          u0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          u1.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .zero => rfl
    | .natLit k => rfl
    | .succ t => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, t.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .natRec C z s t => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, C.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          z.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          s.shiftDTM_cost dcut ddelta hd (tcut + 2) tdelta (by omega),
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .inl t => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, t.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .inr t => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, t.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .sumRec C u v t => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, C.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          u.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          v.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .lam A t => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega)]
        omega
    | .app f u => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, f.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          u.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .pair t u => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, t.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          u.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .fst t => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, t.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .snd t => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, t.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .plam t => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, t.shiftDTM_cost (dcut + 1) ddelta (by omega) tcut tdelta hn]
        omega
    | .papp p r => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, p.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .abort => rfl
    | .split φ t ψ u => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, t.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          u.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .com A r r' φ t b => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, A.shiftDTM_cost (dcut + 1) ddelta (by omega) tcut tdelta hn,
          t.shiftDTM_cost (dcut + 1) ddelta (by omega) tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .fhcom A r r' φ t b => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_cost (dcut + 1) ddelta (by omega) tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .ann t A => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, t.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          A.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .cEmpty l => rfl
    | .cUnit l => rfl
    | .cBool l => rfl
    | .cNat l => rfl
    | .cU l j => rfl
    | .cSum a b => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .cPi a b => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega)]
        omega
    | .cSigma a b => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega)]
        omega
    | .cPathP a a0 a1 => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost (dcut + 1) ddelta (by omega) tcut tdelta hn,
          a0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .cGlue φ t e b => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, t.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .lift a => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .glueTm φ T e B t a => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, T.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .unglue φ e B g => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, e.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .nil => rfl
    | .cons h t => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, h.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .listRec C z c xs => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, C.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          z.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          c.shiftDTM_cost dcut ddelta hd (tcut + 3) tdelta (by omega),
          xs.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .cList a => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .base => rfl
    | .loop r => rfl
    | .s1Rec C b l x => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, C.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          l.shiftDTM_cost (dcut + 1) ddelta (by omega) tcut tdelta hn,
          x.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .cS1 l => rfl
    | .north => rfl
    | .south => rfl
    | .merid a r => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, C.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          nTerm.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          sTerm.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          m.shiftDTM_cost (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega),
          x.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .coeHit A r r' b => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, A.shiftDTM_cost (dcut + 1) ddelta (by omega) tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .cSusp a => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .inTrunc a => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .squash x y r => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, x.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          y.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .truncRec C f sq x => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, C.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          f.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          sq.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          x.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .cTrunc a => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .idIn φ p => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, p.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .idRec A a0 C dTerm e => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          C.shiftDTM_cost dcut ddelta hd (tcut + 2) tdelta (by omega),
          dTerm.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .cId a a0 a1 => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .quotIn a => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .quotEq a0 a1 rel r => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          rel.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .quotTrunc x y p q r s => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, x.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          y.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          p.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          q.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .quotRec C f eq tr x => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, C.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          f.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          eq.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          tr.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          x.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .cQuot a r => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          r.shiftDTM_cost dcut ddelta hd (tcut + 2) tdelta (by omega)]
        omega
    | .inlP a => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .inrP b => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, b.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .glueP f g c r => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, f.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          c.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, M.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          fl.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          fr.shiftDTM_cost dcut ddelta hd (tcut + 1) tdelta (by omega),
          fg.shiftDTM_cost (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega),
          x.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
    | .cPushout a b c f g => by
        simp only [Tm.shiftDTM, Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.tick_cost,
          Tm.size, a.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          c.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          f.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_cost dcut ddelta hd tcut tdelta hn]
        omega
end

set_option maxHeartbeats 400000 in
mutual
  theorem Ty.shiftDTM_val {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
      (A : Ty d n) →
        (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val =
          A.shiftDT dcut ddelta hd tcut tdelta hn
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by
        simp only [Ty.shiftDT_sum, Ty.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .pi A B => by
        simp only [Ty.shiftDT_pi, Ty.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega)]
    | .sigma A B => by
        simp only [Ty.shiftDT_sigma, Ty.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega)]
    | .pathP A a0 a1 => by
        simp only [Ty.shiftDT_pathP, Ty.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val (dcut + 1) ddelta (by omega) tcut tdelta hn,
          a0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .u l => rfl
    | .el a => by
        simp only [Ty.shiftDT_el, Ty.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .glue φ T e B => by
        simp only [Ty.shiftDT_glue, Ty.shiftDTM, Cost.bind_val, Cost.pure_val,
          T.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .list A => by
        simp only [Ty.shiftDT_list, Ty.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .s1 => rfl
    | .susp A => by
        simp only [Ty.shiftDT_susp, Ty.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .trunc A => by
        simp only [Ty.shiftDT_trunc, Ty.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .id A a0 a1 => by
        simp only [Ty.shiftDT_id, Ty.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .quot A R => by
        simp only [Ty.shiftDT_quot, Ty.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          R.shiftDTM_val dcut ddelta hd (tcut + 2) tdelta (by omega)]
    | .pushout A B C f g => by
        simp only [Ty.shiftDT_pushout, Ty.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          C.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          f.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_val dcut ddelta hd tcut tdelta hn]

  theorem Tm.shiftDTM_val {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
      (t : Tm d n) →
        (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val =
          t.shiftDT dcut ddelta hd tcut tdelta hn
    | .var x => rfl
    | .const c ls => rfl
    | .emptyRec C t => by
        simp only [Tm.shiftDT_emptyRec, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          C.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.shiftDT_boolRec, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          C.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          u0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          u1.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .zero => rfl
    | .natLit k => rfl
    | .succ t => by
        simp only [Tm.shiftDT_succ, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .natRec C z s t => by
        simp only [Tm.shiftDT_natRec, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          C.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          z.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          s.shiftDTM_val dcut ddelta hd (tcut + 2) tdelta (by omega),
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .inl t => by
        simp only [Tm.shiftDT_inl, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .inr t => by
        simp only [Tm.shiftDT_inr, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .sumRec C u v t => by
        simp only [Tm.shiftDT_sumRec, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          C.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          u.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          v.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .lam A t => by
        simp only [Tm.shiftDT_lam, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega)]
    | .app f u => by
        simp only [Tm.shiftDT_app, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          f.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          u.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .pair t u => by
        simp only [Tm.shiftDT_pair, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          u.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .fst t => by
        simp only [Tm.shiftDT_fst, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .snd t => by
        simp only [Tm.shiftDT_snd, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .plam t => by
        simp only [Tm.shiftDT_plam, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          t.shiftDTM_val (dcut + 1) ddelta (by omega) tcut tdelta hn]
    | .papp p r => by
        simp only [Tm.shiftDT_papp, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          p.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .abort => rfl
    | .split φ t ψ u => by
        simp only [Tm.shiftDT_split, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          u.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .com A r r' φ t b => by
        simp only [Tm.shiftDT_com, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val (dcut + 1) ddelta (by omega) tcut tdelta hn,
          t.shiftDTM_val (dcut + 1) ddelta (by omega) tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .fhcom A r r' φ t b => by
        simp only [Tm.shiftDT_fhcom, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_val (dcut + 1) ddelta (by omega) tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .ann t A => by
        simp only [Tm.shiftDT_ann, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cEmpty l => rfl
    | .cUnit l => rfl
    | .cBool l => rfl
    | .cNat l => rfl
    | .cU l j => rfl
    | .cSum a b => by
        simp only [Tm.shiftDT_cSum, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cPi a b => by
        simp only [Tm.shiftDT_cPi, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega)]
    | .cSigma a b => by
        simp only [Tm.shiftDT_cSigma, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega)]
    | .cPathP a a0 a1 => by
        simp only [Tm.shiftDT_cPathP, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val (dcut + 1) ddelta (by omega) tcut tdelta hn,
          a0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cGlue φ t e b => by
        simp only [Tm.shiftDT_cGlue, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .lift a => by
        simp only [Tm.shiftDT_lift, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .glueTm φ T e B t a => by
        simp only [Tm.shiftDT_glueTm, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          T.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .unglue φ e B g => by
        simp only [Tm.shiftDT_unglue, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          e.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .nil => rfl
    | .cons h t => by
        simp only [Tm.shiftDT_cons, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          h.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .listRec C z c xs => by
        simp only [Tm.shiftDT_listRec, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          C.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          z.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          c.shiftDTM_val dcut ddelta hd (tcut + 3) tdelta (by omega),
          xs.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cList a => by
        simp only [Tm.shiftDT_cList, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .base => rfl
    | .loop r => rfl
    | .s1Rec C b l x => by
        simp only [Tm.shiftDT_s1Rec, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          C.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          l.shiftDTM_val (dcut + 1) ddelta (by omega) tcut tdelta hn,
          x.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cS1 l => rfl
    | .north => rfl
    | .south => rfl
    | .merid a r => by
        simp only [Tm.shiftDT_merid, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.shiftDT_suspRec, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          C.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          nTerm.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          sTerm.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          m.shiftDTM_val (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega),
          x.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .coeHit A r r' b => by
        simp only [Tm.shiftDT_coeHit, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val (dcut + 1) ddelta (by omega) tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cSusp a => by
        simp only [Tm.shiftDT_cSusp, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .inTrunc a => by
        simp only [Tm.shiftDT_inTrunc, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .squash x y r => by
        simp only [Tm.shiftDT_squash, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          x.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          y.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .truncRec C f sq x => by
        simp only [Tm.shiftDT_truncRec, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          C.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          f.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          sq.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          x.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cTrunc a => by
        simp only [Tm.shiftDT_cTrunc, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .idIn φ p => by
        simp only [Tm.shiftDT_idIn, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          p.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.shiftDT_idRec, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          C.shiftDTM_val dcut ddelta hd (tcut + 2) tdelta (by omega),
          dTerm.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cId a a0 a1 => by
        simp only [Tm.shiftDT_cId, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .quotIn a => by
        simp only [Tm.shiftDT_quotIn, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .quotEq a0 a1 rel r => by
        simp only [Tm.shiftDT_quotEq, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          rel.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .quotTrunc x y p q r s => by
        simp only [Tm.shiftDT_quotTrunc, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          x.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          y.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          p.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          q.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .quotRec C f eq tr x => by
        simp only [Tm.shiftDT_quotRec, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          C.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          f.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          eq.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          tr.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          x.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cQuot a r => by
        simp only [Tm.shiftDT_cQuot, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          r.shiftDTM_val dcut ddelta hd (tcut + 2) tdelta (by omega)]
    | .inlP a => by
        simp only [Tm.shiftDT_inlP, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .inrP b => by
        simp only [Tm.shiftDT_inrP, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .glueP f g c r => by
        simp only [Tm.shiftDT_glueP, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          f.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          c.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.shiftDT_pushoutRec, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          M.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          fl.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          fr.shiftDTM_val dcut ddelta hd (tcut + 1) tdelta (by omega),
          fg.shiftDTM_val (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega),
          x.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cPushout a b c f g => by
        simp only [Tm.shiftDT_cPushout, Tm.shiftDTM, Cost.bind_val, Cost.pure_val,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          c.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          f.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_val dcut ddelta hd tcut tdelta hn]
end

end Feijoa.Syntax
