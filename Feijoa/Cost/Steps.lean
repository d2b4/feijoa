import Feijoa.Cost.Tick
import Feijoa.Cost.Measure

/-!
# Step counts proved on the production source (`Feijoa.Cost.Steps`, issue #124)

`Ty.shiftDT`, `Tm.shiftDT` and `Cof.dshiftAt` are `Ty.shiftDTM`, `Tm.shiftDTM` and `Cof.dshiftAtM`
run in `Id`. Run in `Cost`, the same source counts its ticks, one per `Ty`, `Tm` or `Cof` node it
visits:
- `Cof.dshiftAtM_cost`: a cofibration's shift takes exactly its `size` steps;
- `Ty.shiftDTM_cost`, `Tm.shiftDTM_cost`: a type's or term's shift takes exactly its `size` plus
  its `cofSize` steps, for every cut and offset;
- `Cof.dshiftAtM_val`, `Ty.shiftDTM_val`, `Tm.shiftDTM_val`: each counted run computes the
  production result.

The only calls the count leaves out are to `Dim.dshiftAt`, which takes constant time by inspection
(no theorem or gate checks it), so the shift's time is linear in `size + cofSize`.

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it, so it never
reaches `Feijoa` or the `feijoa` binary.
-/

namespace Feijoa.Syntax

theorem Cof.dshiftAtM_cost {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') :
    (φ : Cof d) → (φ.dshiftAtM (m := Cost) dcut ddelta hd).cost = φ.size
  | .ceq _ _ => rfl
  | .cor a b => by
      simp only [Cof.dshiftAtM, Cost.bind_cost, Cost.pure_cost, Cost.tick_cost, Cof.size,
        a.dshiftAtM_cost dcut ddelta hd, b.dshiftAtM_cost dcut ddelta hd]
      omega
  | .cand a b => by
      simp only [Cof.dshiftAtM, Cost.bind_cost, Cost.pure_cost, Cost.tick_cost, Cof.size,
        a.dshiftAtM_cost dcut ddelta hd, b.dshiftAtM_cost dcut ddelta hd]
      omega
  | .call a => by
      simp only [Cof.dshiftAtM, Cost.bind_cost, Cost.pure_cost, Cost.tick_cost, Cof.size,
        a.dshiftAtM_cost (d' := d' + 1) (dcut + 1) ddelta (by omega)]
      omega

theorem Cof.dshiftAtM_val {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') :
    (φ : Cof d) → (φ.dshiftAtM (m := Cost) dcut ddelta hd).val = φ.dshiftAt dcut ddelta hd
  | .ceq _ _ => rfl
  | .cor a b => by
      rw [Cof.dshiftAt_cor, ← a.dshiftAtM_val dcut ddelta hd, ← b.dshiftAtM_val dcut ddelta hd]
      rfl
  | .cand a b => by
      rw [Cof.dshiftAt_cand, ← a.dshiftAtM_val dcut ddelta hd, ← b.dshiftAtM_val dcut ddelta hd]
      rfl
  | .call a => by
      rw [Cof.dshiftAt_call, ← a.dshiftAtM_val (d' := d' + 1) (dcut + 1) ddelta (by omega)]
      rfl

set_option maxHeartbeats 400000 in
mutual
  theorem Ty.shiftDTM_cost {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
      (A : Ty d n) →
        (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost = A.size + A.cofSize
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.sum A B)).cost =
            1 + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((B.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Ty.size, Ty.cofSize]
        omega
    | .pi A B => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.pi A B)).cost =
            1 + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((B.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + 0)) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega), Ty.size,
          Ty.cofSize]
        omega
    | .sigma A B => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.sigma A B)).cost =
            1 + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((B.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + 0)) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega), Ty.size,
          Ty.cofSize]
        omega
    | .pathP A a0 a1 => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.pathP A a0 a1)).cost =
            1 + ((A.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).cost + ((a0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((a1.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0))) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          a0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Ty.size, Ty.cofSize]
        omega
    | .u l => rfl
    | .el a => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.el a)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Ty.size, Ty.cofSize]
        omega
    | .glue φ T e B => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.glue φ T e B)).cost =
            1 + ((φ.dshiftAtM (m := Cost) dcut ddelta hd).cost + ((T.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((e.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((B.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [φ.dshiftAtM_cost dcut ddelta hd, T.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Ty.size, Ty.cofSize]
        omega
    | .list A => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.list A)).cost =
            1 + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Ty.size, Ty.cofSize]
        omega
    | .s1 => rfl
    | .susp A => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.susp A)).cost =
            1 + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Ty.size, Ty.cofSize]
        omega
    | .trunc A => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.trunc A)).cost =
            1 + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Ty.size, Ty.cofSize]
        omega
    | .id A a0 a1 => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.id A a0 a1)).cost =
            1 + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((a0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((a1.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0))) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Ty.size, Ty.cofSize]
        omega
    | .quot A R => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.quot A R)).cost =
            1 + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((R.shiftDTM (m := Cost) (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega)).cost + 0)) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          R.shiftDTM_cost (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega), Ty.size,
          Ty.cofSize]
        omega
    | .pushout A B C f g => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.pushout A B C f g)).cost =
            1 + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((B.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((C.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((f.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((g.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0))))) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          C.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          f.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Ty.size, Ty.cofSize]
        omega

  theorem Tm.shiftDTM_cost {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
      (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
      (t : Tm d n) →
        (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost = t.size + t.cofSize
    | .var x => rfl
    | .const c ls => rfl
    | .emptyRec C t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.emptyRec C t)).cost =
            1 + ((C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)) := rfl
        rw [hunf]
        simp only [C.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.boolRec C t u0 u1)).cost =
            1 + ((C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((u0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((u1.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [C.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          u0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          u1.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .zero => rfl
    | .natLit k => rfl
    | .succ t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.succ t)).cost =
            1 + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [t.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .natRec C z s t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.natRec C z s t)).cost =
            1 + ((C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((z.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((s.shiftDTM (m := Cost) (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega)).cost + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [C.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          z.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          s.shiftDTM_cost (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega),
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .inl t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.inl t)).cost =
            1 + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [t.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .inr t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.inr t)).cost =
            1 + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [t.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .sumRec C u v t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.sumRec C u v t)).cost =
            1 + ((C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((u.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((v.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [C.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          u.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          v.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .lam A t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.lam A t)).cost =
            1 + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((t.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + 0)) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega), Tm.size,
          Tm.cofSize]
        omega
    | .app f u => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.app f u)).cost =
            1 + ((f.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((u.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)) := rfl
        rw [hunf]
        simp only [f.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          u.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .pair t u => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.pair t u)).cost =
            1 + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((u.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)) := rfl
        rw [hunf]
        simp only [t.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          u.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .fst t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.fst t)).cost =
            1 + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [t.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .snd t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.snd t)).cost =
            1 + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [t.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .plam t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.plam t)).cost =
            1 + ((t.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [t.shiftDTM_cost (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          Tm.size, Tm.cofSize]
        omega
    | .papp p r => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.papp p r)).cost =
            1 + ((p.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [p.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .abort => rfl
    | .split φ t ψ u => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.split φ t ψ u)).cost =
            1 + ((φ.dshiftAtM (m := Cost) dcut ddelta hd).cost + ((ψ.dshiftAtM (m := Cost) dcut ddelta hd).cost + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((u.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [φ.dshiftAtM_cost dcut ddelta hd, ψ.dshiftAtM_cost dcut ddelta hd,
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          u.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .com A r r' φ t b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.com A r r' φ t b)).cost =
            1 + ((φ.dshiftAtM (m := Cost) dcut ddelta hd).cost + ((A.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).cost + ((t.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).cost + ((b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [φ.dshiftAtM_cost dcut ddelta hd,
          A.shiftDTM_cost (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          t.shiftDTM_cost (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .fhcom A r r' φ t b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.fhcom A r r' φ t b)).cost =
            1 + ((φ.dshiftAtM (m := Cost) dcut ddelta hd).cost + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((t.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).cost + ((b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [φ.dshiftAtM_cost dcut ddelta hd, A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_cost (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .ann t A => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.ann t A)).cost =
            1 + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)) := rfl
        rw [hunf]
        simp only [t.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          A.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .cEmpty l => rfl
    | .cUnit l => rfl
    | .cBool l => rfl
    | .cNat l => rfl
    | .cU l j => rfl
    | .cSum a b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cSum a b)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .cPi a b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cPi a b)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((b.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + 0)) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega), Tm.size,
          Tm.cofSize]
        omega
    | .cSigma a b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cSigma a b)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((b.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + 0)) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega), Tm.size,
          Tm.cofSize]
        omega
    | .cPathP a a0 a1 => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cPathP a a0 a1)).cost =
            1 + ((a.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).cost + ((a0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((a1.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0))) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          a0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .cGlue φ t e b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cGlue φ t e b)).cost =
            1 + ((φ.dshiftAtM (m := Cost) dcut ddelta hd).cost + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((e.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [φ.dshiftAtM_cost dcut ddelta hd, t.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .lift a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.lift a)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .glueTm φ T e B t a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.glueTm φ T e B t a)).cost =
            1 + ((φ.dshiftAtM (m := Cost) dcut ddelta hd).cost + ((T.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((e.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((B.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))))) := rfl
        rw [hunf]
        simp only [φ.dshiftAtM_cost dcut ddelta hd, T.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .unglue φ e B g => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.unglue φ e B g)).cost =
            1 + ((φ.dshiftAtM (m := Cost) dcut ddelta hd).cost + ((e.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((B.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((g.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [φ.dshiftAtM_cost dcut ddelta hd, e.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .nil => rfl
    | .cons h t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cons h t)).cost =
            1 + ((h.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)) := rfl
        rw [hunf]
        simp only [h.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .listRec C z c xs => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.listRec C z c xs)).cost =
            1 + ((C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((z.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((c.shiftDTM (m := Cost) (n' := n' + 3) dcut ddelta hd (tcut + 3) tdelta (by omega)).cost + ((xs.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [C.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          z.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          c.shiftDTM_cost (n' := n' + 3) dcut ddelta hd (tcut + 3) tdelta (by omega),
          xs.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .cList a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cList a)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .base => rfl
    | .loop r => rfl
    | .s1Rec C b l x => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.s1Rec C b l x)).cost =
            1 + ((C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((l.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).cost + ((x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [C.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          l.shiftDTM_cost (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          x.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .cS1 l => rfl
    | .north => rfl
    | .south => rfl
    | .merid a r => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.merid a r)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .suspRec C nTerm sTerm m x => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.suspRec C nTerm sTerm m x)).cost =
            1 + ((C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((nTerm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((sTerm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((m.shiftDTM (m := Cost) (d' := d' + 1) (n' := n' + 1) (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega)).cost + ((x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0))))) := rfl
        rw [hunf]
        simp only [C.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          nTerm.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          sTerm.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          m.shiftDTM_cost (d' := d' + 1) (n' := n' + 1) (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega),
          x.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .coeHit A r r' b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.coeHit A r r' b)).cost =
            1 + ((A.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).cost + ((b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .cSusp a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cSusp a)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .inTrunc a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.inTrunc a)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .squash x y r => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.squash x y r)).cost =
            1 + ((x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((y.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)) := rfl
        rw [hunf]
        simp only [x.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          y.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .truncRec C f sq x => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.truncRec C f sq x)).cost =
            1 + ((C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((f.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((sq.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [C.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          f.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          sq.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          x.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .cTrunc a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cTrunc a)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .idIn φ p => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.idIn φ p)).cost =
            1 + ((φ.dshiftAtM (m := Cost) dcut ddelta hd).cost + ((p.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)) := rfl
        rw [hunf]
        simp only [φ.dshiftAtM_cost dcut ddelta hd, p.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          Tm.size, Tm.cofSize]
        omega
    | .idRec A a0 C dTerm e => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.idRec A a0 C dTerm e)).cost =
            1 + ((A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((a0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((C.shiftDTM (m := Cost) (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega)).cost + ((dTerm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((e.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0))))) := rfl
        rw [hunf]
        simp only [A.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          C.shiftDTM_cost (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega),
          dTerm.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .cId a a0 a1 => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cId a a0 a1)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((a0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((a1.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0))) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .quotIn a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.quotIn a)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .quotEq a0 a1 rel r => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.quotEq a0 a1 rel r)).cost =
            1 + ((a0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((a1.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((rel.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0))) := rfl
        rw [hunf]
        simp only [a0.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          rel.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .quotTrunc x y p q r s => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.quotTrunc x y p q r s)).cost =
            1 + ((x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((y.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((p.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((q.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0)))) := rfl
        rw [hunf]
        simp only [x.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          y.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          p.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          q.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .quotRec C f eq tr x => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.quotRec C f eq tr x)).cost =
            1 + ((C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((f.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((eq.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((tr.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0))))) := rfl
        rw [hunf]
        simp only [C.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          f.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          eq.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          tr.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          x.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .cQuot a r => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cQuot a r)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((r.shiftDTM (m := Cost) (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega)).cost + 0)) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          r.shiftDTM_cost (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega), Tm.size,
          Tm.cofSize]
        omega
    | .inlP a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.inlP a)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .inrP b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.inrP b)).cost =
            1 + ((b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0) := rfl
        rw [hunf]
        simp only [b.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .glueP f g c r => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.glueP f g c r)).cost =
            1 + ((f.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((g.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((c.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0))) := rfl
        rw [hunf]
        simp only [f.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          c.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .pushoutRec M fl fr fg x => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.pushoutRec M fl fr fg x)).cost =
            1 + ((M.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((fl.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((fr.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).cost + ((fg.shiftDTM (m := Cost) (d' := d' + 1) (n' := n' + 1) (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega)).cost + ((x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0))))) := rfl
        rw [hunf]
        simp only [M.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          fl.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          fr.shiftDTM_cost (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          fg.shiftDTM_cost (d' := d' + 1) (n' := n' + 1) (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega),
          x.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
        omega
    | .cPushout a b c f g => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cPushout a b c f g)).cost =
            1 + ((a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((c.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((f.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + ((g.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).cost + 0))))) := rfl
        rw [hunf]
        simp only [a.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          c.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          f.shiftDTM_cost dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_cost dcut ddelta hd tcut tdelta hn, Tm.size, Tm.cofSize]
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
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.sum A B)).val =
            .sum (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (B.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Ty.shiftDT_sum]
        rw [A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .pi A B => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.pi A B)).val =
            .pi (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (B.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val := rfl
        rw [hunf, Ty.shiftDT_pi]
        rw [A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)]
    | .sigma A B => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.sigma A B)).val =
            .sigma (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (B.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val := rfl
        rw [hunf, Ty.shiftDT_sigma]
        rw [A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)]
    | .pathP A a0 a1 => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.pathP A a0 a1)).val =
            .pathP (A.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).val (a0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (a1.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Ty.shiftDT_pathP]
        rw [A.shiftDTM_val (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          a0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .u l => rfl
    | .el a => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.el a)).val =
            .el (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Ty.shiftDT_el]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .glue φ T e B => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.glue φ T e B)).val =
            .glue (φ.dshiftAtM (m := Cost) dcut ddelta hd).val (T.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (e.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (B.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Ty.shiftDT_glue]
        rw [φ.dshiftAtM_val dcut ddelta hd, T.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .list A => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.list A)).val =
            .list (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Ty.shiftDT_list]
        rw [A.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .s1 => rfl
    | .susp A => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.susp A)).val =
            .susp (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Ty.shiftDT_susp]
        rw [A.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .trunc A => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.trunc A)).val =
            .trunc (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Ty.shiftDT_trunc]
        rw [A.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .id A a0 a1 => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.id A a0 a1)).val =
            .id (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (a0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (a1.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Ty.shiftDT_id]
        rw [A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .quot A R => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.quot A R)).val =
            .quot (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (R.shiftDTM (m := Cost) (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega)).val := rfl
        rw [hunf, Ty.shiftDT_quot]
        rw [A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          R.shiftDTM_val (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega)]
    | .pushout A B C f g => by
        have hunf : (Ty.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.pushout A B C f g)).val =
            .pushout (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (B.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (C.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (f.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (g.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Ty.shiftDT_pushout]
        rw [A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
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
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.emptyRec C t)).val =
            .emptyRec (C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_emptyRec]
        rw [C.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.boolRec C t u0 u1)).val =
            .boolRec (C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (u0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (u1.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_boolRec]
        rw [C.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          u0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          u1.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .zero => rfl
    | .natLit k => rfl
    | .succ t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.succ t)).val =
            .succ (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_succ]
        rw [t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .natRec C z s t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.natRec C z s t)).val =
            .natRec (C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (z.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (s.shiftDTM (m := Cost) (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega)).val (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_natRec]
        rw [C.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          z.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          s.shiftDTM_val (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega),
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .inl t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.inl t)).val =
            .inl (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_inl]
        rw [t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .inr t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.inr t)).val =
            .inr (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_inr]
        rw [t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .sumRec C u v t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.sumRec C u v t)).val =
            .sumRec (C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (u.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (v.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_sumRec]
        rw [C.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          u.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          v.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .lam A t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.lam A t)).val =
            .lam (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (t.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val := rfl
        rw [hunf, Tm.shiftDT_lam]
        rw [A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)]
    | .app f u => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.app f u)).val =
            .app (f.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (u.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_app]
        rw [f.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          u.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .pair t u => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.pair t u)).val =
            .pair (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (u.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_pair]
        rw [t.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          u.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .fst t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.fst t)).val =
            .fst (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_fst]
        rw [t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .snd t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.snd t)).val =
            .snd (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_snd]
        rw [t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .plam t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.plam t)).val =
            .plam (t.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_plam]
        rw [t.shiftDTM_val (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn]
    | .papp p r => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.papp p r)).val =
            .papp (p.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (r.dshiftAt dcut ddelta hd) := rfl
        rw [hunf, Tm.shiftDT_papp]
        rw [p.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .abort => rfl
    | .split φ t ψ u => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.split φ t ψ u)).val =
            .split (φ.dshiftAtM (m := Cost) dcut ddelta hd).val (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (ψ.dshiftAtM (m := Cost) dcut ddelta hd).val (u.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_split]
        rw [φ.dshiftAtM_val dcut ddelta hd, ψ.dshiftAtM_val dcut ddelta hd,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          u.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .com A r r' φ t b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.com A r r' φ t b)).val =
            .com (A.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).val (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) (φ.dshiftAtM (m := Cost) dcut ddelta hd).val (t.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).val (b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_com]
        rw [φ.dshiftAtM_val dcut ddelta hd,
          A.shiftDTM_val (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          t.shiftDTM_val (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .fhcom A r r' φ t b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.fhcom A r r' φ t b)).val =
            .fhcom (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) (φ.dshiftAtM (m := Cost) dcut ddelta hd).val (t.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).val (b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_fhcom]
        rw [φ.dshiftAtM_val dcut ddelta hd, A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_val (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .ann t A => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.ann t A)).val =
            .ann (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_ann]
        rw [t.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          A.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cEmpty l => rfl
    | .cUnit l => rfl
    | .cBool l => rfl
    | .cNat l => rfl
    | .cU l j => rfl
    | .cSum a b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cSum a b)).val =
            .cSum (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_cSum]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cPi a b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cPi a b)).val =
            .cPi (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (b.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val := rfl
        rw [hunf, Tm.shiftDT_cPi]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)]
    | .cSigma a b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cSigma a b)).val =
            .cSigma (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (b.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val := rfl
        rw [hunf, Tm.shiftDT_cSigma]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)]
    | .cPathP a a0 a1 => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cPathP a a0 a1)).val =
            .cPathP (a.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).val (a0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (a1.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_cPathP]
        rw [a.shiftDTM_val (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          a0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cGlue φ t e b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cGlue φ t e b)).val =
            .cGlue (φ.dshiftAtM (m := Cost) dcut ddelta hd).val (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (e.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_cGlue]
        rw [φ.dshiftAtM_val dcut ddelta hd, t.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .lift a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.lift a)).val =
            .lift (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_lift]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .glueTm φ T e B t a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.glueTm φ T e B t a)).val =
            .glueTm (φ.dshiftAtM (m := Cost) dcut ddelta hd).val (T.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (e.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (B.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_glueTm]
        rw [φ.dshiftAtM_val dcut ddelta hd, T.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .unglue φ e B g => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.unglue φ e B g)).val =
            .unglue (φ.dshiftAtM (m := Cost) dcut ddelta hd).val (e.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (B.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (g.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_unglue]
        rw [φ.dshiftAtM_val dcut ddelta hd, e.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          B.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .nil => rfl
    | .cons h t => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cons h t)).val =
            .cons (h.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (t.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_cons]
        rw [h.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          t.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .listRec C z c xs => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.listRec C z c xs)).val =
            .listRec (C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (z.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (c.shiftDTM (m := Cost) (n' := n' + 3) dcut ddelta hd (tcut + 3) tdelta (by omega)).val (xs.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_listRec]
        rw [C.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          z.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          c.shiftDTM_val (n' := n' + 3) dcut ddelta hd (tcut + 3) tdelta (by omega),
          xs.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cList a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cList a)).val =
            .cList (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_cList]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .base => rfl
    | .loop r => rfl
    | .s1Rec C b l x => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.s1Rec C b l x)).val =
            .s1Rec (C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (l.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).val (x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_s1Rec]
        rw [C.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          l.shiftDTM_val (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          x.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cS1 l => rfl
    | .north => rfl
    | .south => rfl
    | .merid a r => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.merid a r)).val =
            .merid (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (r.dshiftAt dcut ddelta hd) := rfl
        rw [hunf, Tm.shiftDT_merid]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .suspRec C nTerm sTerm m x => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.suspRec C nTerm sTerm m x)).val =
            .suspRec (C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (nTerm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (sTerm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (m.shiftDTM (m := Cost) (d' := d' + 1) (n' := n' + 1) (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega)).val (x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_suspRec]
        rw [C.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          nTerm.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          sTerm.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          m.shiftDTM_val (d' := d' + 1) (n' := n' + 1) (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega),
          x.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .coeHit A r r' b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.coeHit A r r' b)).val =
            .coeHit (A.shiftDTM (m := Cost) (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn).val (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) (b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_coeHit]
        rw [A.shiftDTM_val (d' := d' + 1) (dcut + 1) ddelta (by omega) tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cSusp a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cSusp a)).val =
            .cSusp (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_cSusp]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .inTrunc a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.inTrunc a)).val =
            .inTrunc (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_inTrunc]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .squash x y r => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.squash x y r)).val =
            .squash (x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (y.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (r.dshiftAt dcut ddelta hd) := rfl
        rw [hunf, Tm.shiftDT_squash]
        rw [x.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          y.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .truncRec C f sq x => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.truncRec C f sq x)).val =
            .truncRec (C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (f.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (sq.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_truncRec]
        rw [C.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          f.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          sq.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          x.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cTrunc a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cTrunc a)).val =
            .cTrunc (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_cTrunc]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .idIn φ p => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.idIn φ p)).val =
            .idIn (φ.dshiftAtM (m := Cost) dcut ddelta hd).val (p.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_idIn]
        rw [φ.dshiftAtM_val dcut ddelta hd, p.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .idRec A a0 C dTerm e => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.idRec A a0 C dTerm e)).val =
            .idRec (A.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (a0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (C.shiftDTM (m := Cost) (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega)).val (dTerm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (e.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_idRec]
        rw [A.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          C.shiftDTM_val (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega),
          dTerm.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          e.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cId a a0 a1 => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cId a a0 a1)).val =
            .cId (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (a0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (a1.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_cId]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .quotIn a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.quotIn a)).val =
            .quotIn (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_quotIn]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .quotEq a0 a1 rel r => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.quotEq a0 a1 rel r)).val =
            .quotEq (a0.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (a1.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (rel.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (r.dshiftAt dcut ddelta hd) := rfl
        rw [hunf, Tm.shiftDT_quotEq]
        rw [a0.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          a1.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          rel.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .quotTrunc x y p q r s => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.quotTrunc x y p q r s)).val =
            .quotTrunc (x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (y.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (p.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (q.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (r.dshiftAt dcut ddelta hd) (s.dshiftAt dcut ddelta hd) := rfl
        rw [hunf, Tm.shiftDT_quotTrunc]
        rw [x.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          y.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          p.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          q.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .quotRec C f eq tr x => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.quotRec C f eq tr x)).val =
            .quotRec (C.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (f.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (eq.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (tr.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_quotRec]
        rw [C.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          f.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          eq.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          tr.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          x.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cQuot a r => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cQuot a r)).val =
            .cQuot (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (r.shiftDTM (m := Cost) (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega)).val := rfl
        rw [hunf, Tm.shiftDT_cQuot]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          r.shiftDTM_val (n' := n' + 2) dcut ddelta hd (tcut + 2) tdelta (by omega)]
    | .inlP a => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.inlP a)).val =
            .inlP (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_inlP]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .inrP b => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.inrP b)).val =
            .inrP (b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_inrP]
        rw [b.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .glueP f g c r => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.glueP f g c r)).val =
            .glueP (f.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (g.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (c.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (r.dshiftAt dcut ddelta hd) := rfl
        rw [hunf, Tm.shiftDT_glueP]
        rw [f.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          c.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .pushoutRec M fl fr fg x => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.pushoutRec M fl fr fg x)).val =
            .pushoutRec (M.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (fl.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (fr.shiftDTM (m := Cost) (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega)).val (fg.shiftDTM (m := Cost) (d' := d' + 1) (n' := n' + 1) (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega)).val (x.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_pushoutRec]
        rw [M.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          fl.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          fr.shiftDTM_val (n' := n' + 1) dcut ddelta hd (tcut + 1) tdelta (by omega),
          fg.shiftDTM_val (d' := d' + 1) (n' := n' + 1) (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega),
          x.shiftDTM_val dcut ddelta hd tcut tdelta hn]
    | .cPushout a b c f g => by
        have hunf : (Tm.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn (.cPushout a b c f g)).val =
            .cPushout (a.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (b.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (c.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (f.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val (g.shiftDTM (m := Cost) dcut ddelta hd tcut tdelta hn).val := rfl
        rw [hunf, Tm.shiftDT_cPushout]
        rw [a.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          b.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          c.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          f.shiftDTM_val dcut ddelta hd tcut tdelta hn,
          g.shiftDTM_val dcut ddelta hd tcut tdelta hn]
end

end Feijoa.Syntax
