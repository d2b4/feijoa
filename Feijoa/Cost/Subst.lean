import Feijoa.Cost.Steps
import Feijoa.Syntax.FastSubst.Counted

/-!
# Step counts proved on the substitution sources (`Feijoa.Cost.Subst`, issue #124)

`Cof.dsubstFastAt`, `Ty.dsubstFastAt`, `Tm.dsubstFastAt`, `shiftTerm`, `FastTSub.applyVar`,
`Ty.tsubstFastAt` and `Tm.tsubstFastAt` are the `Id` runs of their `MonadTick` sources. Run in
`Cost`, the same sources count their ticks:
- `Cof.dsubstFastAtM_cost`: a cofibration's dimension substitution takes exactly its `size` steps;
- `Ty.dsubstFastAtM_cost`, `Tm.dsubstFastAtM_cost`: a type's or term's dimension substitution takes
  exactly its `size` plus its `cofSize` steps, under any number of binders;
- `shiftTermM_cost_le`, `FastTSub.applyVarM_cost_le`: moving a substituted term under the binders
  takes at most its `size + cofSize` steps (none at `(0, 0)`), so substituting one variable takes at
  most `FastTSub.weight`, the sum of `size + cofSize` over the terms the substitution carries;
- `Ty.tsubstFastAtM_cost_le`, `Tm.tsubstFastAtM_cost_le`: a term substitution takes at most
  `size * (weight + 1)` steps (one per node, plus a variable's shift);
- the `_val` theorems: each counted run computes the production result;
- §3, the shorthands of `Feijoa.Syntax.FastSubst.Counted` (`{Ty,Tm}.{tshiftFastM,dshiftFastM,
  dsubstFastM,tsubstFastM}`, `Cof.{dshiftFastM,dsubst1FastM}`): the same counts and values with no
  binder.

The calls the counts leave out are `Dim.dsubstFastAt` (through `FastDSub.applyDim`, including the
one call through the closure `σ` of `FastDSub.fn`, whose own cost the count does not see) and
`Dim.dshiftAt`, flat helpers that take constant time apart from that call.

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it, so it never
reaches `Feijoa` or the `feijoa` binary.
-/

namespace Feijoa.Syntax

/-! ## 1. Dimension substitution -/

theorem Cof.dsubstFastAtM_cost {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    (φ : Cof d) → (φ.dsubstFastAtM (m := Cost) s dd hd).cost = φ.size
  | .ceq _ _ => rfl
  | .cor a b => by
      have hunf : (Cof.dsubstFastAtM (m := Cost) s dd hd (.cor a b)).cost =
          1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + ((b.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
      rw [hunf, a.dsubstFastAtM_cost s dd hd, b.dsubstFastAtM_cost s dd hd, Cof.size]
      omega
  | .cand a b => by
      have hunf : (Cof.dsubstFastAtM (m := Cost) s dd hd (.cand a b)).cost =
          1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + ((b.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
      rw [hunf, a.dsubstFastAtM_cost s dd hd, b.dsubstFastAtM_cost s dd hd, Cof.size]
      omega
  | .call a => by
      have hunf : (Cof.dsubstFastAtM (m := Cost) s dd hd (.call a)).cost =
          1 + ((a.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).cost + 0) := rfl
      rw [hunf, a.dsubstFastAtM_cost s (dd + 1) (eq_addk 1 hd), Cof.size]
      omega

theorem Cof.dsubstFastAtM_val {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
    (φ : Cof d) → (φ.dsubstFastAtM (m := Cost) s dd hd).val = φ.dsubstFastAt s dd hd
  | .ceq _ _ => rfl
  | .cor a b => by
      have hunf : (Cof.dsubstFastAtM (m := Cost) s dd hd (.cor a b)).val =
          .cor (a.dsubstFastAtM (m := Cost) s dd hd).val (b.dsubstFastAtM (m := Cost) s dd hd).val := rfl
      rw [hunf, a.dsubstFastAtM_val s dd hd, b.dsubstFastAtM_val s dd hd]; rfl
  | .cand a b => by
      have hunf : (Cof.dsubstFastAtM (m := Cost) s dd hd (.cand a b)).val =
          .cand (a.dsubstFastAtM (m := Cost) s dd hd).val (b.dsubstFastAtM (m := Cost) s dd hd).val := rfl
      rw [hunf, a.dsubstFastAtM_val s dd hd, b.dsubstFastAtM_val s dd hd]; rfl
  | .call a => by
      have hunf : (Cof.dsubstFastAtM (m := Cost) s dd hd (.call a)).val =
          .call (a.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).val := rfl
      rw [hunf, a.dsubstFastAtM_val s (dd + 1) (eq_addk 1 hd)]; rfl

set_option maxHeartbeats 800000 in
mutual
  theorem Ty.dsubstFastAtM_cost {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
      (A : Ty d n) → (A.dsubstFastAtM (m := Cost) s dd hd).cost = A.size + A.cofSize
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.sum A B)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + ((B.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s dd hd, B.dsubstFastAtM_cost s dd hd, Ty.size, Ty.cofSize]
        omega
    | .pi A B => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.pi A B)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + ((B.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s dd hd, B.dsubstFastAtM_cost s dd hd, Ty.size, Ty.cofSize]
        omega
    | .sigma A B => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.sigma A B)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + ((B.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s dd hd, B.dsubstFastAtM_cost s dd hd, Ty.size, Ty.cofSize]
        omega
    | .pathP A a0 a1 => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.pathP A a0 a1)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).cost + ((a0.dsubstFastAtM (m := Cost) s dd hd).cost + ((a1.dsubstFastAtM (m := Cost) s dd hd).cost + 0))) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s (dd + 1) (eq_addk 1 hd), a0.dsubstFastAtM_cost s dd hd, a1.dsubstFastAtM_cost s dd hd, Ty.size, Ty.cofSize]
        omega
    | .u l => rfl
    | .el a => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.el a)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, Ty.size, Ty.cofSize]
        omega
    | .glue φ T e B => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.glue φ T e B)).cost =
            1 + ((φ.dsubstFastAtM (m := Cost) s dd hd).cost + ((T.dsubstFastAtM (m := Cost) s dd hd).cost + ((e.dsubstFastAtM (m := Cost) s dd hd).cost + ((B.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [φ.dsubstFastAtM_cost s dd hd, T.dsubstFastAtM_cost s dd hd, e.dsubstFastAtM_cost s dd hd, B.dsubstFastAtM_cost s dd hd, Ty.size, Ty.cofSize]
        omega
    | .list A => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.list A)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s dd hd, Ty.size, Ty.cofSize]
        omega
    | .s1 => rfl
    | .susp A => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.susp A)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s dd hd, Ty.size, Ty.cofSize]
        omega
    | .trunc A => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.trunc A)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s dd hd, Ty.size, Ty.cofSize]
        omega
    | .id A a0 a1 => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.id A a0 a1)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + ((a0.dsubstFastAtM (m := Cost) s dd hd).cost + ((a1.dsubstFastAtM (m := Cost) s dd hd).cost + 0))) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s dd hd, a0.dsubstFastAtM_cost s dd hd, a1.dsubstFastAtM_cost s dd hd, Ty.size, Ty.cofSize]
        omega
    | .quot A R => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.quot A R)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + ((R.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s dd hd, R.dsubstFastAtM_cost s dd hd, Ty.size, Ty.cofSize]
        omega
    | .pushout A B C f g => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.pushout A B C f g)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + ((B.dsubstFastAtM (m := Cost) s dd hd).cost + ((C.dsubstFastAtM (m := Cost) s dd hd).cost + ((f.dsubstFastAtM (m := Cost) s dd hd).cost + ((g.dsubstFastAtM (m := Cost) s dd hd).cost + 0))))) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s dd hd, B.dsubstFastAtM_cost s dd hd, C.dsubstFastAtM_cost s dd hd, f.dsubstFastAtM_cost s dd hd, g.dsubstFastAtM_cost s dd hd, Ty.size, Ty.cofSize]
        omega

  theorem Tm.dsubstFastAtM_cost {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
      (t : Tm d n) → (t.dsubstFastAtM (m := Cost) s dd hd).cost = t.size + t.cofSize
    | .var x => rfl
    | .const c ls => rfl
    | .emptyRec C t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.emptyRec C t)).cost =
            1 + ((C.dsubstFastAtM (m := Cost) s dd hd).cost + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [C.dsubstFastAtM_cost s dd hd, t.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.boolRec C t u0 u1)).cost =
            1 + ((C.dsubstFastAtM (m := Cost) s dd hd).cost + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + ((u0.dsubstFastAtM (m := Cost) s dd hd).cost + ((u1.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [C.dsubstFastAtM_cost s dd hd, t.dsubstFastAtM_cost s dd hd, u0.dsubstFastAtM_cost s dd hd, u1.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .zero => rfl
    | .natLit k => rfl
    | .succ t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.succ t)).cost =
            1 + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [t.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .natRec C z sTerm t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.natRec C z sTerm t)).cost =
            1 + ((C.dsubstFastAtM (m := Cost) s dd hd).cost + ((z.dsubstFastAtM (m := Cost) s dd hd).cost + ((sTerm.dsubstFastAtM (m := Cost) s dd hd).cost + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [C.dsubstFastAtM_cost s dd hd, z.dsubstFastAtM_cost s dd hd, sTerm.dsubstFastAtM_cost s dd hd, t.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .inl t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.inl t)).cost =
            1 + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [t.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .inr t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.inr t)).cost =
            1 + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [t.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .sumRec C u v t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.sumRec C u v t)).cost =
            1 + ((C.dsubstFastAtM (m := Cost) s dd hd).cost + ((u.dsubstFastAtM (m := Cost) s dd hd).cost + ((v.dsubstFastAtM (m := Cost) s dd hd).cost + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [C.dsubstFastAtM_cost s dd hd, u.dsubstFastAtM_cost s dd hd, v.dsubstFastAtM_cost s dd hd, t.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .lam A t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.lam A t)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s dd hd, t.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .app f u => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.app f u)).cost =
            1 + ((f.dsubstFastAtM (m := Cost) s dd hd).cost + ((u.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [f.dsubstFastAtM_cost s dd hd, u.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .pair t u => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.pair t u)).cost =
            1 + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + ((u.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [t.dsubstFastAtM_cost s dd hd, u.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .fst t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.fst t)).cost =
            1 + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [t.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .snd t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.snd t)).cost =
            1 + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [t.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .plam t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.plam t)).cost =
            1 + ((t.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).cost + 0) := rfl
        rw [hunf]
        simp only [t.dsubstFastAtM_cost s (dd + 1) (eq_addk 1 hd), Tm.size, Tm.cofSize]
        omega
    | .papp p r => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.papp p r)).cost =
            1 + ((p.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [p.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .abort => rfl
    | .split φ t ψ u => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.split φ t ψ u)).cost =
            1 + ((φ.dsubstFastAtM (m := Cost) s dd hd).cost + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + ((ψ.dsubstFastAtM (m := Cost) s dd hd).cost + ((u.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [φ.dsubstFastAtM_cost s dd hd, t.dsubstFastAtM_cost s dd hd, ψ.dsubstFastAtM_cost s dd hd, u.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .com A r r' φ t b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.com A r r' φ t b)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).cost + ((φ.dsubstFastAtM (m := Cost) s dd hd).cost + ((t.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).cost + ((b.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s (dd + 1) (eq_addk 1 hd), φ.dsubstFastAtM_cost s dd hd, t.dsubstFastAtM_cost s (dd + 1) (eq_addk 1 hd), b.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .fhcom A r r' φ t b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.fhcom A r r' φ t b)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + ((φ.dsubstFastAtM (m := Cost) s dd hd).cost + ((t.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).cost + ((b.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s dd hd, φ.dsubstFastAtM_cost s dd hd, t.dsubstFastAtM_cost s (dd + 1) (eq_addk 1 hd), b.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .ann t A => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.ann t A)).cost =
            1 + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [t.dsubstFastAtM_cost s dd hd, A.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .cEmpty l => rfl
    | .cUnit l => rfl
    | .cBool l => rfl
    | .cNat l => rfl
    | .cU l j => rfl
    | .cSum a b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cSum a b)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + ((b.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, b.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .cPi a b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cPi a b)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + ((b.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, b.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .cSigma a b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cSigma a b)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + ((b.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, b.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .cPathP a a0 a1 => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cPathP a a0 a1)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).cost + ((a0.dsubstFastAtM (m := Cost) s dd hd).cost + ((a1.dsubstFastAtM (m := Cost) s dd hd).cost + 0))) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s (dd + 1) (eq_addk 1 hd), a0.dsubstFastAtM_cost s dd hd, a1.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .cGlue φ t e b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cGlue φ t e b)).cost =
            1 + ((φ.dsubstFastAtM (m := Cost) s dd hd).cost + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + ((e.dsubstFastAtM (m := Cost) s dd hd).cost + ((b.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [φ.dsubstFastAtM_cost s dd hd, t.dsubstFastAtM_cost s dd hd, e.dsubstFastAtM_cost s dd hd, b.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .lift a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.lift a)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .glueTm φ T e B t a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.glueTm φ T e B t a)).cost =
            1 + ((φ.dsubstFastAtM (m := Cost) s dd hd).cost + ((T.dsubstFastAtM (m := Cost) s dd hd).cost + ((e.dsubstFastAtM (m := Cost) s dd hd).cost + ((B.dsubstFastAtM (m := Cost) s dd hd).cost + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))))) := rfl
        rw [hunf]
        simp only [φ.dsubstFastAtM_cost s dd hd, T.dsubstFastAtM_cost s dd hd, e.dsubstFastAtM_cost s dd hd, B.dsubstFastAtM_cost s dd hd, t.dsubstFastAtM_cost s dd hd, a.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .unglue φ e B g => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.unglue φ e B g)).cost =
            1 + ((φ.dsubstFastAtM (m := Cost) s dd hd).cost + ((e.dsubstFastAtM (m := Cost) s dd hd).cost + ((B.dsubstFastAtM (m := Cost) s dd hd).cost + ((g.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [φ.dsubstFastAtM_cost s dd hd, e.dsubstFastAtM_cost s dd hd, B.dsubstFastAtM_cost s dd hd, g.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .nil => rfl
    | .cons h t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cons h t)).cost =
            1 + ((h.dsubstFastAtM (m := Cost) s dd hd).cost + ((t.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [h.dsubstFastAtM_cost s dd hd, t.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .listRec C z c xs => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.listRec C z c xs)).cost =
            1 + ((C.dsubstFastAtM (m := Cost) s dd hd).cost + ((z.dsubstFastAtM (m := Cost) s dd hd).cost + ((c.dsubstFastAtM (m := Cost) s dd hd).cost + ((xs.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [C.dsubstFastAtM_cost s dd hd, z.dsubstFastAtM_cost s dd hd, c.dsubstFastAtM_cost s dd hd, xs.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .cList a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cList a)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .base => rfl
    | .loop r => rfl
    | .s1Rec C b l x => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.s1Rec C b l x)).cost =
            1 + ((C.dsubstFastAtM (m := Cost) s dd hd).cost + ((b.dsubstFastAtM (m := Cost) s dd hd).cost + ((l.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).cost + ((x.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [C.dsubstFastAtM_cost s dd hd, b.dsubstFastAtM_cost s dd hd, l.dsubstFastAtM_cost s (dd + 1) (eq_addk 1 hd), x.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .cS1 l => rfl
    | .north => rfl
    | .south => rfl
    | .merid a r => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.merid a r)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .suspRec C nTerm sTerm m x => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.suspRec C nTerm sTerm m x)).cost =
            1 + ((C.dsubstFastAtM (m := Cost) s dd hd).cost + ((nTerm.dsubstFastAtM (m := Cost) s dd hd).cost + ((sTerm.dsubstFastAtM (m := Cost) s dd hd).cost + ((m.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).cost + ((x.dsubstFastAtM (m := Cost) s dd hd).cost + 0))))) := rfl
        rw [hunf]
        simp only [C.dsubstFastAtM_cost s dd hd, nTerm.dsubstFastAtM_cost s dd hd, sTerm.dsubstFastAtM_cost s dd hd, m.dsubstFastAtM_cost s (dd + 1) (eq_addk 1 hd), x.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .coeHit A r r' b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.coeHit A r r' b)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).cost + ((b.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s (dd + 1) (eq_addk 1 hd), b.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .cSusp a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cSusp a)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .inTrunc a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.inTrunc a)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .squash x y r => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.squash x y r)).cost =
            1 + ((x.dsubstFastAtM (m := Cost) s dd hd).cost + ((y.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [x.dsubstFastAtM_cost s dd hd, y.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .truncRec C f sq x => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.truncRec C f sq x)).cost =
            1 + ((C.dsubstFastAtM (m := Cost) s dd hd).cost + ((f.dsubstFastAtM (m := Cost) s dd hd).cost + ((sq.dsubstFastAtM (m := Cost) s dd hd).cost + ((x.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [C.dsubstFastAtM_cost s dd hd, f.dsubstFastAtM_cost s dd hd, sq.dsubstFastAtM_cost s dd hd, x.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .cTrunc a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cTrunc a)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .idIn φ p => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.idIn φ p)).cost =
            1 + ((φ.dsubstFastAtM (m := Cost) s dd hd).cost + ((p.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [φ.dsubstFastAtM_cost s dd hd, p.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .idRec A a0 C dTerm e => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.idRec A a0 C dTerm e)).cost =
            1 + ((A.dsubstFastAtM (m := Cost) s dd hd).cost + ((a0.dsubstFastAtM (m := Cost) s dd hd).cost + ((C.dsubstFastAtM (m := Cost) s dd hd).cost + ((dTerm.dsubstFastAtM (m := Cost) s dd hd).cost + ((e.dsubstFastAtM (m := Cost) s dd hd).cost + 0))))) := rfl
        rw [hunf]
        simp only [A.dsubstFastAtM_cost s dd hd, a0.dsubstFastAtM_cost s dd hd, C.dsubstFastAtM_cost s dd hd, dTerm.dsubstFastAtM_cost s dd hd, e.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .cId a a0 a1 => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cId a a0 a1)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + ((a0.dsubstFastAtM (m := Cost) s dd hd).cost + ((a1.dsubstFastAtM (m := Cost) s dd hd).cost + 0))) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, a0.dsubstFastAtM_cost s dd hd, a1.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .quotIn a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.quotIn a)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .quotEq a0 a1 rel r => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.quotEq a0 a1 rel r)).cost =
            1 + ((a0.dsubstFastAtM (m := Cost) s dd hd).cost + ((a1.dsubstFastAtM (m := Cost) s dd hd).cost + ((rel.dsubstFastAtM (m := Cost) s dd hd).cost + 0))) := rfl
        rw [hunf]
        simp only [a0.dsubstFastAtM_cost s dd hd, a1.dsubstFastAtM_cost s dd hd, rel.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .quotTrunc x y p q r s' => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.quotTrunc x y p q r s')).cost =
            1 + ((x.dsubstFastAtM (m := Cost) s dd hd).cost + ((y.dsubstFastAtM (m := Cost) s dd hd).cost + ((p.dsubstFastAtM (m := Cost) s dd hd).cost + ((q.dsubstFastAtM (m := Cost) s dd hd).cost + 0)))) := rfl
        rw [hunf]
        simp only [x.dsubstFastAtM_cost s dd hd, y.dsubstFastAtM_cost s dd hd, p.dsubstFastAtM_cost s dd hd, q.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .quotRec C f eq tr x => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.quotRec C f eq tr x)).cost =
            1 + ((C.dsubstFastAtM (m := Cost) s dd hd).cost + ((f.dsubstFastAtM (m := Cost) s dd hd).cost + ((eq.dsubstFastAtM (m := Cost) s dd hd).cost + ((tr.dsubstFastAtM (m := Cost) s dd hd).cost + ((x.dsubstFastAtM (m := Cost) s dd hd).cost + 0))))) := rfl
        rw [hunf]
        simp only [C.dsubstFastAtM_cost s dd hd, f.dsubstFastAtM_cost s dd hd, eq.dsubstFastAtM_cost s dd hd, tr.dsubstFastAtM_cost s dd hd, x.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .cQuot a r => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cQuot a r)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + ((r.dsubstFastAtM (m := Cost) s dd hd).cost + 0)) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, r.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .inlP a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.inlP a)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .inrP b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.inrP b)).cost =
            1 + ((b.dsubstFastAtM (m := Cost) s dd hd).cost + 0) := rfl
        rw [hunf]
        simp only [b.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .glueP f g c r => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.glueP f g c r)).cost =
            1 + ((f.dsubstFastAtM (m := Cost) s dd hd).cost + ((g.dsubstFastAtM (m := Cost) s dd hd).cost + ((c.dsubstFastAtM (m := Cost) s dd hd).cost + 0))) := rfl
        rw [hunf]
        simp only [f.dsubstFastAtM_cost s dd hd, g.dsubstFastAtM_cost s dd hd, c.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .pushoutRec M fl fr fg x => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.pushoutRec M fl fr fg x)).cost =
            1 + ((M.dsubstFastAtM (m := Cost) s dd hd).cost + ((fl.dsubstFastAtM (m := Cost) s dd hd).cost + ((fr.dsubstFastAtM (m := Cost) s dd hd).cost + ((fg.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).cost + ((x.dsubstFastAtM (m := Cost) s dd hd).cost + 0))))) := rfl
        rw [hunf]
        simp only [M.dsubstFastAtM_cost s dd hd, fl.dsubstFastAtM_cost s dd hd, fr.dsubstFastAtM_cost s dd hd, fg.dsubstFastAtM_cost s (dd + 1) (eq_addk 1 hd), x.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
    | .cPushout a b c f g => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cPushout a b c f g)).cost =
            1 + ((a.dsubstFastAtM (m := Cost) s dd hd).cost + ((b.dsubstFastAtM (m := Cost) s dd hd).cost + ((c.dsubstFastAtM (m := Cost) s dd hd).cost + ((f.dsubstFastAtM (m := Cost) s dd hd).cost + ((g.dsubstFastAtM (m := Cost) s dd hd).cost + 0))))) := rfl
        rw [hunf]
        simp only [a.dsubstFastAtM_cost s dd hd, b.dsubstFastAtM_cost s dd hd, c.dsubstFastAtM_cost s dd hd, f.dsubstFastAtM_cost s dd hd, g.dsubstFastAtM_cost s dd hd, Tm.size, Tm.cofSize]
        omega
end

set_option maxHeartbeats 800000 in
mutual
  theorem Ty.dsubstFastAtM_val {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
      (A : Ty d n) → (A.dsubstFastAtM (m := Cost) s dd hd).val = A.dsubstFastAt s dd hd
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.sum A B)).val =
            .sum (A.dsubstFastAtM (m := Cost) s dd hd).val (B.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Ty.dsubstFastAt_sum, A.dsubstFastAtM_val s dd hd, B.dsubstFastAtM_val s dd hd]
    | .pi A B => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.pi A B)).val =
            .pi (A.dsubstFastAtM (m := Cost) s dd hd).val (B.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Ty.dsubstFastAt_pi, A.dsubstFastAtM_val s dd hd, B.dsubstFastAtM_val s dd hd]
    | .sigma A B => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.sigma A B)).val =
            .sigma (A.dsubstFastAtM (m := Cost) s dd hd).val (B.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Ty.dsubstFastAt_sigma, A.dsubstFastAtM_val s dd hd, B.dsubstFastAtM_val s dd hd]
    | .pathP A a0 a1 => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.pathP A a0 a1)).val =
            .pathP (A.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).val (a0.dsubstFastAtM (m := Cost) s dd hd).val (a1.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Ty.dsubstFastAt_pathP, A.dsubstFastAtM_val s (dd + 1) (eq_addk 1 hd), a0.dsubstFastAtM_val s dd hd, a1.dsubstFastAtM_val s dd hd]
    | .u l => rfl
    | .el a => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.el a)).val =
            .el (a.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Ty.dsubstFastAt_el, a.dsubstFastAtM_val s dd hd]
    | .glue φ T e B => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.glue φ T e B)).val =
            .glue (φ.dsubstFastAtM (m := Cost) s dd hd).val (T.dsubstFastAtM (m := Cost) s dd hd).val (e.dsubstFastAtM (m := Cost) s dd hd).val (B.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Ty.dsubstFastAt_glue, φ.dsubstFastAtM_val s dd hd, T.dsubstFastAtM_val s dd hd, e.dsubstFastAtM_val s dd hd, B.dsubstFastAtM_val s dd hd]
    | .list A => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.list A)).val =
            .list (A.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Ty.dsubstFastAt_list, A.dsubstFastAtM_val s dd hd]
    | .s1 => rfl
    | .susp A => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.susp A)).val =
            .susp (A.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Ty.dsubstFastAt_susp, A.dsubstFastAtM_val s dd hd]
    | .trunc A => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.trunc A)).val =
            .trunc (A.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Ty.dsubstFastAt_trunc, A.dsubstFastAtM_val s dd hd]
    | .id A a0 a1 => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.id A a0 a1)).val =
            .id (A.dsubstFastAtM (m := Cost) s dd hd).val (a0.dsubstFastAtM (m := Cost) s dd hd).val (a1.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Ty.dsubstFastAt_id, A.dsubstFastAtM_val s dd hd, a0.dsubstFastAtM_val s dd hd, a1.dsubstFastAtM_val s dd hd]
    | .quot A R => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.quot A R)).val =
            .quot (A.dsubstFastAtM (m := Cost) s dd hd).val (R.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Ty.dsubstFastAt_quot, A.dsubstFastAtM_val s dd hd, R.dsubstFastAtM_val s dd hd]
    | .pushout A B C f g => by
        have hunf : (Ty.dsubstFastAtM (m := Cost) s dd hd (.pushout A B C f g)).val =
            .pushout (A.dsubstFastAtM (m := Cost) s dd hd).val (B.dsubstFastAtM (m := Cost) s dd hd).val (C.dsubstFastAtM (m := Cost) s dd hd).val (f.dsubstFastAtM (m := Cost) s dd hd).val (g.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Ty.dsubstFastAt_pushout, A.dsubstFastAtM_val s dd hd, B.dsubstFastAtM_val s dd hd, C.dsubstFastAtM_val s dd hd, f.dsubstFastAtM_val s dd hd, g.dsubstFastAtM_val s dd hd]

  theorem Tm.dsubstFastAtM_val {k0 d0 d n : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) :
      (t : Tm d n) → (t.dsubstFastAtM (m := Cost) s dd hd).val = t.dsubstFastAt s dd hd
    | .var x => rfl
    | .const c ls => rfl
    | .emptyRec C t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.emptyRec C t)).val =
            .emptyRec (C.dsubstFastAtM (m := Cost) s dd hd).val (t.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_emptyRec, C.dsubstFastAtM_val s dd hd, t.dsubstFastAtM_val s dd hd]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.boolRec C t u0 u1)).val =
            .boolRec (C.dsubstFastAtM (m := Cost) s dd hd).val (t.dsubstFastAtM (m := Cost) s dd hd).val (u0.dsubstFastAtM (m := Cost) s dd hd).val (u1.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_boolRec, C.dsubstFastAtM_val s dd hd, t.dsubstFastAtM_val s dd hd, u0.dsubstFastAtM_val s dd hd, u1.dsubstFastAtM_val s dd hd]
    | .zero => rfl
    | .natLit k => rfl
    | .succ t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.succ t)).val =
            .succ (t.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_succ, t.dsubstFastAtM_val s dd hd]
    | .natRec C z sTerm t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.natRec C z sTerm t)).val =
            .natRec (C.dsubstFastAtM (m := Cost) s dd hd).val (z.dsubstFastAtM (m := Cost) s dd hd).val (sTerm.dsubstFastAtM (m := Cost) s dd hd).val (t.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_natRec, C.dsubstFastAtM_val s dd hd, z.dsubstFastAtM_val s dd hd, sTerm.dsubstFastAtM_val s dd hd, t.dsubstFastAtM_val s dd hd]
    | .inl t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.inl t)).val =
            .inl (t.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_inl, t.dsubstFastAtM_val s dd hd]
    | .inr t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.inr t)).val =
            .inr (t.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_inr, t.dsubstFastAtM_val s dd hd]
    | .sumRec C u v t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.sumRec C u v t)).val =
            .sumRec (C.dsubstFastAtM (m := Cost) s dd hd).val (u.dsubstFastAtM (m := Cost) s dd hd).val (v.dsubstFastAtM (m := Cost) s dd hd).val (t.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_sumRec, C.dsubstFastAtM_val s dd hd, u.dsubstFastAtM_val s dd hd, v.dsubstFastAtM_val s dd hd, t.dsubstFastAtM_val s dd hd]
    | .lam A t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.lam A t)).val =
            .lam (A.dsubstFastAtM (m := Cost) s dd hd).val (t.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_lam, A.dsubstFastAtM_val s dd hd, t.dsubstFastAtM_val s dd hd]
    | .app f u => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.app f u)).val =
            .app (f.dsubstFastAtM (m := Cost) s dd hd).val (u.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_app, f.dsubstFastAtM_val s dd hd, u.dsubstFastAtM_val s dd hd]
    | .pair t u => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.pair t u)).val =
            .pair (t.dsubstFastAtM (m := Cost) s dd hd).val (u.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_pair, t.dsubstFastAtM_val s dd hd, u.dsubstFastAtM_val s dd hd]
    | .fst t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.fst t)).val =
            .fst (t.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_fst, t.dsubstFastAtM_val s dd hd]
    | .snd t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.snd t)).val =
            .snd (t.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_snd, t.dsubstFastAtM_val s dd hd]
    | .plam t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.plam t)).val =
            .plam (t.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).val := rfl
        rw [hunf, Tm.dsubstFastAt_plam, t.dsubstFastAtM_val s (dd + 1) (eq_addk 1 hd)]
    | .papp p r => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.papp p r)).val =
            .papp (p.dsubstFastAtM (m := Cost) s dd hd).val (r.dsubstFastAt s dd hd) := rfl
        rw [hunf, Tm.dsubstFastAt_papp, p.dsubstFastAtM_val s dd hd]
    | .abort => rfl
    | .split φ t ψ u => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.split φ t ψ u)).val =
            .split (φ.dsubstFastAtM (m := Cost) s dd hd).val (t.dsubstFastAtM (m := Cost) s dd hd).val (ψ.dsubstFastAtM (m := Cost) s dd hd).val (u.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_split, φ.dsubstFastAtM_val s dd hd, t.dsubstFastAtM_val s dd hd, ψ.dsubstFastAtM_val s dd hd, u.dsubstFastAtM_val s dd hd]
    | .com A r r' φ t b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.com A r r' φ t b)).val =
            .com (A.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).val (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd) (φ.dsubstFastAtM (m := Cost) s dd hd).val (t.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).val (b.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_com, A.dsubstFastAtM_val s (dd + 1) (eq_addk 1 hd), φ.dsubstFastAtM_val s dd hd, t.dsubstFastAtM_val s (dd + 1) (eq_addk 1 hd), b.dsubstFastAtM_val s dd hd]
    | .fhcom A r r' φ t b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.fhcom A r r' φ t b)).val =
            .fhcom (A.dsubstFastAtM (m := Cost) s dd hd).val (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd) (φ.dsubstFastAtM (m := Cost) s dd hd).val (t.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).val (b.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_fhcom, A.dsubstFastAtM_val s dd hd, φ.dsubstFastAtM_val s dd hd, t.dsubstFastAtM_val s (dd + 1) (eq_addk 1 hd), b.dsubstFastAtM_val s dd hd]
    | .ann t A => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.ann t A)).val =
            .ann (t.dsubstFastAtM (m := Cost) s dd hd).val (A.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_ann, t.dsubstFastAtM_val s dd hd, A.dsubstFastAtM_val s dd hd]
    | .cEmpty l => rfl
    | .cUnit l => rfl
    | .cBool l => rfl
    | .cNat l => rfl
    | .cU l j => rfl
    | .cSum a b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cSum a b)).val =
            .cSum (a.dsubstFastAtM (m := Cost) s dd hd).val (b.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_cSum, a.dsubstFastAtM_val s dd hd, b.dsubstFastAtM_val s dd hd]
    | .cPi a b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cPi a b)).val =
            .cPi (a.dsubstFastAtM (m := Cost) s dd hd).val (b.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_cPi, a.dsubstFastAtM_val s dd hd, b.dsubstFastAtM_val s dd hd]
    | .cSigma a b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cSigma a b)).val =
            .cSigma (a.dsubstFastAtM (m := Cost) s dd hd).val (b.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_cSigma, a.dsubstFastAtM_val s dd hd, b.dsubstFastAtM_val s dd hd]
    | .cPathP a a0 a1 => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cPathP a a0 a1)).val =
            .cPathP (a.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).val (a0.dsubstFastAtM (m := Cost) s dd hd).val (a1.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_cPathP, a.dsubstFastAtM_val s (dd + 1) (eq_addk 1 hd), a0.dsubstFastAtM_val s dd hd, a1.dsubstFastAtM_val s dd hd]
    | .cGlue φ t e b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cGlue φ t e b)).val =
            .cGlue (φ.dsubstFastAtM (m := Cost) s dd hd).val (t.dsubstFastAtM (m := Cost) s dd hd).val (e.dsubstFastAtM (m := Cost) s dd hd).val (b.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_cGlue, φ.dsubstFastAtM_val s dd hd, t.dsubstFastAtM_val s dd hd, e.dsubstFastAtM_val s dd hd, b.dsubstFastAtM_val s dd hd]
    | .lift a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.lift a)).val =
            .lift (a.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_lift, a.dsubstFastAtM_val s dd hd]
    | .glueTm φ T e B t a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.glueTm φ T e B t a)).val =
            .glueTm (φ.dsubstFastAtM (m := Cost) s dd hd).val (T.dsubstFastAtM (m := Cost) s dd hd).val (e.dsubstFastAtM (m := Cost) s dd hd).val (B.dsubstFastAtM (m := Cost) s dd hd).val (t.dsubstFastAtM (m := Cost) s dd hd).val (a.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_glueTm, φ.dsubstFastAtM_val s dd hd, T.dsubstFastAtM_val s dd hd, e.dsubstFastAtM_val s dd hd, B.dsubstFastAtM_val s dd hd, t.dsubstFastAtM_val s dd hd, a.dsubstFastAtM_val s dd hd]
    | .unglue φ e B g => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.unglue φ e B g)).val =
            .unglue (φ.dsubstFastAtM (m := Cost) s dd hd).val (e.dsubstFastAtM (m := Cost) s dd hd).val (B.dsubstFastAtM (m := Cost) s dd hd).val (g.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_unglue, φ.dsubstFastAtM_val s dd hd, e.dsubstFastAtM_val s dd hd, B.dsubstFastAtM_val s dd hd, g.dsubstFastAtM_val s dd hd]
    | .nil => rfl
    | .cons h t => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cons h t)).val =
            .cons (h.dsubstFastAtM (m := Cost) s dd hd).val (t.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_cons, h.dsubstFastAtM_val s dd hd, t.dsubstFastAtM_val s dd hd]
    | .listRec C z c xs => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.listRec C z c xs)).val =
            .listRec (C.dsubstFastAtM (m := Cost) s dd hd).val (z.dsubstFastAtM (m := Cost) s dd hd).val (c.dsubstFastAtM (m := Cost) s dd hd).val (xs.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_listRec, C.dsubstFastAtM_val s dd hd, z.dsubstFastAtM_val s dd hd, c.dsubstFastAtM_val s dd hd, xs.dsubstFastAtM_val s dd hd]
    | .cList a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cList a)).val =
            .cList (a.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_cList, a.dsubstFastAtM_val s dd hd]
    | .base => rfl
    | .loop r => rfl
    | .s1Rec C b l x => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.s1Rec C b l x)).val =
            .s1Rec (C.dsubstFastAtM (m := Cost) s dd hd).val (b.dsubstFastAtM (m := Cost) s dd hd).val (l.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).val (x.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_s1Rec, C.dsubstFastAtM_val s dd hd, b.dsubstFastAtM_val s dd hd, l.dsubstFastAtM_val s (dd + 1) (eq_addk 1 hd), x.dsubstFastAtM_val s dd hd]
    | .cS1 l => rfl
    | .north => rfl
    | .south => rfl
    | .merid a r => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.merid a r)).val =
            .merid (a.dsubstFastAtM (m := Cost) s dd hd).val (r.dsubstFastAt s dd hd) := rfl
        rw [hunf, Tm.dsubstFastAt_merid, a.dsubstFastAtM_val s dd hd]
    | .suspRec C nTerm sTerm m x => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.suspRec C nTerm sTerm m x)).val =
            .suspRec (C.dsubstFastAtM (m := Cost) s dd hd).val (nTerm.dsubstFastAtM (m := Cost) s dd hd).val (sTerm.dsubstFastAtM (m := Cost) s dd hd).val (m.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).val (x.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_suspRec, C.dsubstFastAtM_val s dd hd, nTerm.dsubstFastAtM_val s dd hd, sTerm.dsubstFastAtM_val s dd hd, m.dsubstFastAtM_val s (dd + 1) (eq_addk 1 hd), x.dsubstFastAtM_val s dd hd]
    | .coeHit A r r' b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.coeHit A r r' b)).val =
            .coeHit (A.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).val (r.dsubstFastAt s dd hd) (r'.dsubstFastAt s dd hd) (b.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_coeHit, A.dsubstFastAtM_val s (dd + 1) (eq_addk 1 hd), b.dsubstFastAtM_val s dd hd]
    | .cSusp a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cSusp a)).val =
            .cSusp (a.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_cSusp, a.dsubstFastAtM_val s dd hd]
    | .inTrunc a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.inTrunc a)).val =
            .inTrunc (a.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_inTrunc, a.dsubstFastAtM_val s dd hd]
    | .squash x y r => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.squash x y r)).val =
            .squash (x.dsubstFastAtM (m := Cost) s dd hd).val (y.dsubstFastAtM (m := Cost) s dd hd).val (r.dsubstFastAt s dd hd) := rfl
        rw [hunf, Tm.dsubstFastAt_squash, x.dsubstFastAtM_val s dd hd, y.dsubstFastAtM_val s dd hd]
    | .truncRec C f sq x => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.truncRec C f sq x)).val =
            .truncRec (C.dsubstFastAtM (m := Cost) s dd hd).val (f.dsubstFastAtM (m := Cost) s dd hd).val (sq.dsubstFastAtM (m := Cost) s dd hd).val (x.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_truncRec, C.dsubstFastAtM_val s dd hd, f.dsubstFastAtM_val s dd hd, sq.dsubstFastAtM_val s dd hd, x.dsubstFastAtM_val s dd hd]
    | .cTrunc a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cTrunc a)).val =
            .cTrunc (a.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_cTrunc, a.dsubstFastAtM_val s dd hd]
    | .idIn φ p => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.idIn φ p)).val =
            .idIn (φ.dsubstFastAtM (m := Cost) s dd hd).val (p.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_idIn, φ.dsubstFastAtM_val s dd hd, p.dsubstFastAtM_val s dd hd]
    | .idRec A a0 C dTerm e => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.idRec A a0 C dTerm e)).val =
            .idRec (A.dsubstFastAtM (m := Cost) s dd hd).val (a0.dsubstFastAtM (m := Cost) s dd hd).val (C.dsubstFastAtM (m := Cost) s dd hd).val (dTerm.dsubstFastAtM (m := Cost) s dd hd).val (e.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_idRec, A.dsubstFastAtM_val s dd hd, a0.dsubstFastAtM_val s dd hd, C.dsubstFastAtM_val s dd hd, dTerm.dsubstFastAtM_val s dd hd, e.dsubstFastAtM_val s dd hd]
    | .cId a a0 a1 => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cId a a0 a1)).val =
            .cId (a.dsubstFastAtM (m := Cost) s dd hd).val (a0.dsubstFastAtM (m := Cost) s dd hd).val (a1.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_cId, a.dsubstFastAtM_val s dd hd, a0.dsubstFastAtM_val s dd hd, a1.dsubstFastAtM_val s dd hd]
    | .quotIn a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.quotIn a)).val =
            .quotIn (a.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_quotIn, a.dsubstFastAtM_val s dd hd]
    | .quotEq a0 a1 rel r => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.quotEq a0 a1 rel r)).val =
            .quotEq (a0.dsubstFastAtM (m := Cost) s dd hd).val (a1.dsubstFastAtM (m := Cost) s dd hd).val (rel.dsubstFastAtM (m := Cost) s dd hd).val (r.dsubstFastAt s dd hd) := rfl
        rw [hunf, Tm.dsubstFastAt_quotEq, a0.dsubstFastAtM_val s dd hd, a1.dsubstFastAtM_val s dd hd, rel.dsubstFastAtM_val s dd hd]
    | .quotTrunc x y p q r s' => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.quotTrunc x y p q r s')).val =
            .quotTrunc (x.dsubstFastAtM (m := Cost) s dd hd).val (y.dsubstFastAtM (m := Cost) s dd hd).val (p.dsubstFastAtM (m := Cost) s dd hd).val (q.dsubstFastAtM (m := Cost) s dd hd).val (r.dsubstFastAt s dd hd) (s'.dsubstFastAt s dd hd) := rfl
        rw [hunf, Tm.dsubstFastAt_quotTrunc, x.dsubstFastAtM_val s dd hd, y.dsubstFastAtM_val s dd hd, p.dsubstFastAtM_val s dd hd, q.dsubstFastAtM_val s dd hd]
    | .quotRec C f eq tr x => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.quotRec C f eq tr x)).val =
            .quotRec (C.dsubstFastAtM (m := Cost) s dd hd).val (f.dsubstFastAtM (m := Cost) s dd hd).val (eq.dsubstFastAtM (m := Cost) s dd hd).val (tr.dsubstFastAtM (m := Cost) s dd hd).val (x.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_quotRec, C.dsubstFastAtM_val s dd hd, f.dsubstFastAtM_val s dd hd, eq.dsubstFastAtM_val s dd hd, tr.dsubstFastAtM_val s dd hd, x.dsubstFastAtM_val s dd hd]
    | .cQuot a r => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cQuot a r)).val =
            .cQuot (a.dsubstFastAtM (m := Cost) s dd hd).val (r.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_cQuot, a.dsubstFastAtM_val s dd hd, r.dsubstFastAtM_val s dd hd]
    | .inlP a => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.inlP a)).val =
            .inlP (a.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_inlP, a.dsubstFastAtM_val s dd hd]
    | .inrP b => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.inrP b)).val =
            .inrP (b.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_inrP, b.dsubstFastAtM_val s dd hd]
    | .glueP f g c r => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.glueP f g c r)).val =
            .glueP (f.dsubstFastAtM (m := Cost) s dd hd).val (g.dsubstFastAtM (m := Cost) s dd hd).val (c.dsubstFastAtM (m := Cost) s dd hd).val (r.dsubstFastAt s dd hd) := rfl
        rw [hunf, Tm.dsubstFastAt_glueP, f.dsubstFastAtM_val s dd hd, g.dsubstFastAtM_val s dd hd, c.dsubstFastAtM_val s dd hd]
    | .pushoutRec M fl fr fg x => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.pushoutRec M fl fr fg x)).val =
            .pushoutRec (M.dsubstFastAtM (m := Cost) s dd hd).val (fl.dsubstFastAtM (m := Cost) s dd hd).val (fr.dsubstFastAtM (m := Cost) s dd hd).val (fg.dsubstFastAtM (m := Cost) s (dd + 1) (eq_addk 1 hd)).val (x.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_pushoutRec, M.dsubstFastAtM_val s dd hd, fl.dsubstFastAtM_val s dd hd, fr.dsubstFastAtM_val s dd hd, fg.dsubstFastAtM_val s (dd + 1) (eq_addk 1 hd), x.dsubstFastAtM_val s dd hd]
    | .cPushout a b c f g => by
        have hunf : (Tm.dsubstFastAtM (m := Cost) s dd hd (.cPushout a b c f g)).val =
            .cPushout (a.dsubstFastAtM (m := Cost) s dd hd).val (b.dsubstFastAtM (m := Cost) s dd hd).val (c.dsubstFastAtM (m := Cost) s dd hd).val (f.dsubstFastAtM (m := Cost) s dd hd).val (g.dsubstFastAtM (m := Cost) s dd hd).val := rfl
        rw [hunf, Tm.dsubstFastAt_cPushout, a.dsubstFastAtM_val s dd hd, b.dsubstFastAtM_val s dd hd, c.dsubstFastAtM_val s dd hd, f.dsubstFastAtM_val s dd hd, g.dsubstFastAtM_val s dd hd]
end

/-! ## 2. Term substitution -/

/-- The sum of `size + cofSize` over the terms a `FastTSub` carries: a bound on the steps that
    substituting one variable takes. -/
def FastTSub.weight {d0 m0 n0 : Nat} : FastTSub d0 m0 n0 → Nat
  | .single u => u.size + u.cofSize
  | .pair2 u1 u0 => (u1.size + u1.cofSize) + (u0.size + u0.cofSize)
  | .pair3 u2 u1 u0 => (u2.size + u2.cofSize) + (u1.size + u1.cofSize) + (u0.size + u0.cofSize)
  | .replace0 u => u.size + u.cofSize
  | .natStep => 0
  | .listStep => 0
  | .inlSub => 0
  | .inrSub => 0
  | .suspMerid => 0
  | .inTruncSub => 0
  | .quotInSub => 0
  | .head _ u => u.size + u.cofSize
  | .spine args _ => (args.toList.map fun u => u.size + u.cofSize).sum

private theorem weight_le_sum_of_mem {d m : Nat} :
    (l : List (Tm d m)) → (u : Tm d m) → u ∈ l →
      u.size + u.cofSize ≤ (l.map fun u => u.size + u.cofSize).sum
  | [], _, h => nomatch h
  | v :: l, u, h => by
      simp only [List.map_cons, List.sum_cons]
      cases h with
      | head => omega
      | tail _ h' => have := weight_le_sum_of_mem l u h'; omega

theorem shiftTermM_cost_le {d0 m0 d : Nat} (dd td : Nat) (hd : d0 + dd = d) (u : Tm d0 m0) :
    (shiftTermM (m := Cost) dd td hd u).cost ≤ u.size + u.cofSize := by
  match dd, td, hd with
  | 0, 0, hd => exact Nat.zero_le _
  | 0, td + 1, hd => exact Nat.le_of_eq (Tm.shiftDTM_cost _ _ _ _ _ _ u)
  | dd + 1, td, hd => exact Nat.le_of_eq (Tm.shiftDTM_cost _ _ _ _ _ _ u)

theorem shiftTermM_val {d0 m0 d : Nat} (dd td : Nat) (hd : d0 + dd = d) (u : Tm d0 m0) :
    (shiftTermM (m := Cost) dd td hd u).val = shiftTerm dd td hd u := by
  match dd, td, hd with
  | 0, 0, hd => rfl
  | 0, td + 1, hd => exact Tm.shiftDTM_val _ _ _ _ _ _ u
  | dd + 1, td, hd => exact Tm.shiftDTM_val _ _ _ _ _ _ u

theorem FastTSub.applyVarM_cost_le {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : n0 + td = n) (x : Fin n) :
    (s.applyVarM (m := Cost) dd td hd hn x).cost ≤ s.weight := by
  unfold FastTSub.applyVarM
  split
  · exact Nat.zero_le _
  · cases s <;> simp only [FastTSub.weight] <;> repeat' split
    all_goals first
      | exact Nat.zero_le _
      | (refine Nat.le_trans (shiftTermM_cost_le _ _ _ _) ?_; omega)
      | (refine Nat.le_trans (shiftTermM_cost_le _ _ _ _) ?_
         exact weight_le_sum_of_mem _ _ (Array.getElem_mem_toList _))

theorem FastTSub.applyVarM_val {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : n0 + td = n) (x : Fin n) :
    (s.applyVarM (m := Cost) dd td hd hn x).val = s.applyVar dd td hd hn x := by
  unfold FastTSub.applyVar FastTSub.applyVarM
  split
  · rfl
  · cases s <;> dsimp only <;> repeat' split
    all_goals first
      | rfl
      | exact shiftTermM_val _ _ _ _

set_option maxHeartbeats 800000 in
mutual
  theorem Ty.tsubstFastAtM_cost_le {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0)
      (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      (A : Ty d n) → (A.tsubstFastAtM (m := Cost) s dd td hd hn).cost ≤ A.size * (s.weight + 1)
    | .empty => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.empty : Ty _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Ty.size]; omega
    | .unit => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.unit : Ty _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Ty.size]; omega
    | .bool => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.bool : Ty _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Ty.size]; omega
    | .nat => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.nat : Ty _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Ty.size]; omega
    | .sum A B => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.sum A B)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((B.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := B.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Ty.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .pi A B => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.pi A B)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((B.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + 0)) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := B.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        simp only [Ty.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .sigma A B => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.sigma A B)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((B.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + 0)) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := B.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        simp only [Ty.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .pathP A a0 a1 => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.pathP A a0 a1)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).cost + ((a0.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((a1.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s (dd + 1) td (eq_addk 1 hd) hn
        have h1 := a0.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := a1.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Ty.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .u l => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.u l : Ty _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Ty.size]; omega
    | .el a => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.el a)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Ty.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .glue φ T e B => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.glue φ T e B)).cost =
            1 + ((T.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((e.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((B.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))) := rfl
        rw [hunf]
        have h0 := T.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := e.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := B.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Ty.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .list A => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.list A)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Ty.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .s1 => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.s1 : Ty _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Ty.size]; omega
    | .susp A => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.susp A)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Ty.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .trunc A => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.trunc A)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Ty.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .id A a0 a1 => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.id A a0 a1)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((a0.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((a1.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := a0.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := a1.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Ty.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .quot A R => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.quot A R)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((R.tsubstFastAtM (m := Cost) s dd (td + 2) hd (eq_addk 2 hn)).cost + 0)) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := R.tsubstFastAtM_cost_le s dd (td + 2) hd (eq_addk 2 hn)
        simp only [Ty.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .pushout A B C f g => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.pushout A B C f g)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((B.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((C.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((f.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((g.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))))) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := B.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := C.tsubstFastAtM_cost_le s dd td hd hn
        have h3 := f.tsubstFastAtM_cost_le s dd td hd hn
        have h4 := g.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Ty.size, Nat.add_mul, Nat.one_mul] at *
        omega

  theorem Tm.tsubstFastAtM_cost_le {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0)
      (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      (t : Tm d n) → (t.tsubstFastAtM (m := Cost) s dd td hd hn).cost ≤ t.size * (s.weight + 1)
    | .var x => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.var x)).cost =
            1 + (s.applyVarM (m := Cost) dd td hd hn x).cost := rfl
        rw [hunf]
        have hx := FastTSub.applyVarM_cost_le s dd td hd hn x
        simp only [Tm.size]
        omega
    | .const c ls => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.const c ls : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .emptyRec C t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.emptyRec C t)).cost =
            1 + ((C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)) := rfl
        rw [hunf]
        have h0 := C.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h1 := t.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .tt => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.tt : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .true => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.true : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .false => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.false : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .boolRec C t u0 u1 => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.boolRec C t u0 u1)).cost =
            1 + ((C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((u0.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((u1.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)))) := rfl
        rw [hunf]
        have h0 := C.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h1 := t.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := u0.tsubstFastAtM_cost_le s dd td hd hn
        have h3 := u1.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .zero => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.zero : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .natLit k => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.natLit k : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .succ t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.succ t)).cost =
            1 + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := t.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .natRec C z sTerm t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.natRec C z sTerm t)).cost =
            1 + ((C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((z.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((sTerm.tsubstFastAtM (m := Cost) s dd (td + 2) hd (eq_addk 2 hn)).cost + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)))) := rfl
        rw [hunf]
        have h0 := C.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h1 := z.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := sTerm.tsubstFastAtM_cost_le s dd (td + 2) hd (eq_addk 2 hn)
        have h3 := t.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .inl t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.inl t)).cost =
            1 + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := t.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .inr t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.inr t)).cost =
            1 + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := t.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .sumRec C u v t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.sumRec C u v t)).cost =
            1 + ((C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((u.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((v.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)))) := rfl
        rw [hunf]
        have h0 := C.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h1 := u.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h2 := v.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h3 := t.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .lam A t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.lam A t)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((t.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + 0)) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := t.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .app f u => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.app f u)).cost =
            1 + ((f.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((u.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)) := rfl
        rw [hunf]
        have h0 := f.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := u.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .pair t u => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.pair t u)).cost =
            1 + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((u.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)) := rfl
        rw [hunf]
        have h0 := t.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := u.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .fst t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.fst t)).cost =
            1 + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := t.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .snd t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.snd t)).cost =
            1 + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := t.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .plam t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.plam t)).cost =
            1 + ((t.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).cost + 0) := rfl
        rw [hunf]
        have h0 := t.tsubstFastAtM_cost_le s (dd + 1) td (eq_addk 1 hd) hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .papp p r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.papp p r)).cost =
            1 + ((p.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := p.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .abort => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.abort : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .split φ t ψ u => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.split φ t ψ u)).cost =
            1 + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((u.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)) := rfl
        rw [hunf]
        have h0 := t.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := u.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .com A r r' φ t b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.com A r r' φ t b)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).cost + ((t.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).cost + ((b.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s (dd + 1) td (eq_addk 1 hd) hn
        have h1 := t.tsubstFastAtM_cost_le s (dd + 1) td (eq_addk 1 hd) hn
        have h2 := b.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .fhcom A r r' φ t b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.fhcom A r r' φ t b)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((t.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).cost + ((b.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := t.tsubstFastAtM_cost_le s (dd + 1) td (eq_addk 1 hd) hn
        have h2 := b.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .ann t A => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.ann t A)).cost =
            1 + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)) := rfl
        rw [hunf]
        have h0 := t.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := A.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .cEmpty l => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cEmpty l : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .cUnit l => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cUnit l : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .cBool l => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cBool l : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .cNat l => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cNat l : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .cU l j => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cU l j : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .cSum a b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cSum a b)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((b.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := b.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .cPi a b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cPi a b)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((b.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + 0)) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := b.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .cSigma a b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cSigma a b)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((b.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + 0)) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := b.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .cPathP a a0 a1 => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cPathP a a0 a1)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).cost + ((a0.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((a1.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s (dd + 1) td (eq_addk 1 hd) hn
        have h1 := a0.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := a1.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .cGlue φ t e b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cGlue φ t e b)).cost =
            1 + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((e.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((b.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))) := rfl
        rw [hunf]
        have h0 := t.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := e.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := b.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .lift a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.lift a)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .glueTm φ T e B t a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.glueTm φ T e B t a)).cost =
            1 + ((T.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((e.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((B.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))))) := rfl
        rw [hunf]
        have h0 := T.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := e.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := B.tsubstFastAtM_cost_le s dd td hd hn
        have h3 := t.tsubstFastAtM_cost_le s dd td hd hn
        have h4 := a.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .unglue φ e B g => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.unglue φ e B g)).cost =
            1 + ((e.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((B.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((g.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))) := rfl
        rw [hunf]
        have h0 := e.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := B.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := g.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .nil => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.nil : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .cons h t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cons h t)).cost =
            1 + ((h.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((t.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)) := rfl
        rw [hunf]
        have h0 := h.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := t.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .listRec C z c xs => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.listRec C z c xs)).cost =
            1 + ((C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((z.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((c.tsubstFastAtM (m := Cost) s dd (td + 3) hd (eq_addk 3 hn)).cost + ((xs.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)))) := rfl
        rw [hunf]
        have h0 := C.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h1 := z.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := c.tsubstFastAtM_cost_le s dd (td + 3) hd (eq_addk 3 hn)
        have h3 := xs.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .cList a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cList a)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .base => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.base : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .loop r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.loop r : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .s1Rec C b l x => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.s1Rec C b l x)).cost =
            1 + ((C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((b.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((l.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).cost + ((x.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)))) := rfl
        rw [hunf]
        have h0 := C.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h1 := b.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := l.tsubstFastAtM_cost_le s (dd + 1) td (eq_addk 1 hd) hn
        have h3 := x.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .cS1 l => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cS1 l : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .north => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.north : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .south => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.south : Tm _ _)).cost = 1 := rfl
        rw [hunf]; simp only [Tm.size]; omega
    | .merid a r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.merid a r)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .suspRec C nTerm sTerm m x => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.suspRec C nTerm sTerm m x)).cost =
            1 + ((C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((nTerm.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((sTerm.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((m.tsubstFastAtM (m := Cost) s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)).cost + ((x.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))))) := rfl
        rw [hunf]
        have h0 := C.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h1 := nTerm.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := sTerm.tsubstFastAtM_cost_le s dd td hd hn
        have h3 := m.tsubstFastAtM_cost_le s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)
        have h4 := x.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .coeHit A r r' b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.coeHit A r r' b)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).cost + ((b.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s (dd + 1) td (eq_addk 1 hd) hn
        have h1 := b.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .cSusp a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cSusp a)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .inTrunc a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.inTrunc a)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .squash x y r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.squash x y r)).cost =
            1 + ((x.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((y.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)) := rfl
        rw [hunf]
        have h0 := x.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := y.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .truncRec C f sq x => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.truncRec C f sq x)).cost =
            1 + ((C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((f.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((sq.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((x.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)))) := rfl
        rw [hunf]
        have h0 := C.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h1 := f.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h2 := sq.tsubstFastAtM_cost_le s dd td hd hn
        have h3 := x.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .cTrunc a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cTrunc a)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .idIn φ p => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.idIn φ p)).cost =
            1 + ((p.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := p.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .idRec A a0 C dTerm e => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.idRec A a0 C dTerm e)).cost =
            1 + ((A.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((a0.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((C.tsubstFastAtM (m := Cost) s dd (td + 2) hd (eq_addk 2 hn)).cost + ((dTerm.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((e.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))))) := rfl
        rw [hunf]
        have h0 := A.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := a0.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := C.tsubstFastAtM_cost_le s dd (td + 2) hd (eq_addk 2 hn)
        have h3 := dTerm.tsubstFastAtM_cost_le s dd td hd hn
        have h4 := e.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .cId a a0 a1 => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cId a a0 a1)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((a0.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((a1.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := a0.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := a1.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .quotIn a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.quotIn a)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .quotEq a0 a1 rel r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.quotEq a0 a1 rel r)).cost =
            1 + ((a0.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((a1.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((rel.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))) := rfl
        rw [hunf]
        have h0 := a0.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := a1.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := rel.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .quotTrunc x y p q r s' => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.quotTrunc x y p q r s')).cost =
            1 + ((x.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((y.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((p.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((q.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0)))) := rfl
        rw [hunf]
        have h0 := x.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := y.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := p.tsubstFastAtM_cost_le s dd td hd hn
        have h3 := q.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .quotRec C f eq tr x => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.quotRec C f eq tr x)).cost =
            1 + ((C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((f.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((eq.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((tr.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((x.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))))) := rfl
        rw [hunf]
        have h0 := C.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h1 := f.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h2 := eq.tsubstFastAtM_cost_le s dd td hd hn
        have h3 := tr.tsubstFastAtM_cost_le s dd td hd hn
        have h4 := x.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .cQuot a r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cQuot a r)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((r.tsubstFastAtM (m := Cost) s dd (td + 2) hd (eq_addk 2 hn)).cost + 0)) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := r.tsubstFastAtM_cost_le s dd (td + 2) hd (eq_addk 2 hn)
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .inlP a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.inlP a)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .inrP b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.inrP b)).cost =
            1 + ((b.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0) := rfl
        rw [hunf]
        have h0 := b.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .glueP f g c r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.glueP f g c r)).cost =
            1 + ((f.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((g.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((c.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))) := rfl
        rw [hunf]
        have h0 := f.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := g.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := c.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .pushoutRec M fl fr fg x => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.pushoutRec M fl fr fg x)).cost =
            1 + ((M.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((fl.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((fr.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).cost + ((fg.tsubstFastAtM (m := Cost) s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)).cost + ((x.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))))) := rfl
        rw [hunf]
        have h0 := M.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h1 := fl.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h2 := fr.tsubstFastAtM_cost_le s dd (td + 1) hd (eq_addk 1 hn)
        have h3 := fg.tsubstFastAtM_cost_le s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)
        have h4 := x.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
    | .cPushout a b c f g => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cPushout a b c f g)).cost =
            1 + ((a.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((b.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((c.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((f.tsubstFastAtM (m := Cost) s dd td hd hn).cost + ((g.tsubstFastAtM (m := Cost) s dd td hd hn).cost + 0))))) := rfl
        rw [hunf]
        have h0 := a.tsubstFastAtM_cost_le s dd td hd hn
        have h1 := b.tsubstFastAtM_cost_le s dd td hd hn
        have h2 := c.tsubstFastAtM_cost_le s dd td hd hn
        have h3 := f.tsubstFastAtM_cost_le s dd td hd hn
        have h4 := g.tsubstFastAtM_cost_le s dd td hd hn
        simp only [Tm.size, Nat.add_mul, Nat.one_mul] at *
        omega
end

set_option maxHeartbeats 800000 in
mutual
  theorem Ty.tsubstFastAtM_val {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0)
      (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      (A : Ty d n) → (A.tsubstFastAtM (m := Cost) s dd td hd hn).val = A.tsubstFastAt s dd td hd hn
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.sum A B)).val =
            .sum (A.tsubstFastAtM (m := Cost) s dd td hd hn).val (B.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Ty.tsubstFastAt_sum, A.tsubstFastAtM_val s dd td hd hn, B.tsubstFastAtM_val s dd td hd hn]
    | .pi A B => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.pi A B)).val =
            .pi (A.tsubstFastAtM (m := Cost) s dd td hd hn).val (B.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val := rfl
        rw [hunf, Ty.tsubstFastAt_pi, A.tsubstFastAtM_val s dd td hd hn, B.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn)]
    | .sigma A B => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.sigma A B)).val =
            .sigma (A.tsubstFastAtM (m := Cost) s dd td hd hn).val (B.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val := rfl
        rw [hunf, Ty.tsubstFastAt_sigma, A.tsubstFastAtM_val s dd td hd hn, B.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn)]
    | .pathP A a0 a1 => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.pathP A a0 a1)).val =
            .pathP (A.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).val (a0.tsubstFastAtM (m := Cost) s dd td hd hn).val (a1.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Ty.tsubstFastAt_pathP, A.tsubstFastAtM_val s (dd + 1) td (eq_addk 1 hd) hn, a0.tsubstFastAtM_val s dd td hd hn, a1.tsubstFastAtM_val s dd td hd hn]
    | .u l => rfl
    | .el a => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.el a)).val =
            .el (a.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Ty.tsubstFastAt_el, a.tsubstFastAtM_val s dd td hd hn]
    | .glue φ T e B => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.glue φ T e B)).val =
            .glue φ (T.tsubstFastAtM (m := Cost) s dd td hd hn).val (e.tsubstFastAtM (m := Cost) s dd td hd hn).val (B.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Ty.tsubstFastAt_glue, T.tsubstFastAtM_val s dd td hd hn, e.tsubstFastAtM_val s dd td hd hn, B.tsubstFastAtM_val s dd td hd hn]
    | .list A => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.list A)).val =
            .list (A.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Ty.tsubstFastAt_list, A.tsubstFastAtM_val s dd td hd hn]
    | .s1 => rfl
    | .susp A => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.susp A)).val =
            .susp (A.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Ty.tsubstFastAt_susp, A.tsubstFastAtM_val s dd td hd hn]
    | .trunc A => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.trunc A)).val =
            .trunc (A.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Ty.tsubstFastAt_trunc, A.tsubstFastAtM_val s dd td hd hn]
    | .id A a0 a1 => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.id A a0 a1)).val =
            .id (A.tsubstFastAtM (m := Cost) s dd td hd hn).val (a0.tsubstFastAtM (m := Cost) s dd td hd hn).val (a1.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Ty.tsubstFastAt_id, A.tsubstFastAtM_val s dd td hd hn, a0.tsubstFastAtM_val s dd td hd hn, a1.tsubstFastAtM_val s dd td hd hn]
    | .quot A R => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.quot A R)).val =
            .quot (A.tsubstFastAtM (m := Cost) s dd td hd hn).val (R.tsubstFastAtM (m := Cost) s dd (td + 2) hd (eq_addk 2 hn)).val := rfl
        rw [hunf, Ty.tsubstFastAt_quot, A.tsubstFastAtM_val s dd td hd hn, R.tsubstFastAtM_val s dd (td + 2) hd (eq_addk 2 hn)]
    | .pushout A B C f g => by
        have hunf : (Ty.tsubstFastAtM (m := Cost) s dd td hd hn (.pushout A B C f g)).val =
            .pushout (A.tsubstFastAtM (m := Cost) s dd td hd hn).val (B.tsubstFastAtM (m := Cost) s dd td hd hn).val (C.tsubstFastAtM (m := Cost) s dd td hd hn).val (f.tsubstFastAtM (m := Cost) s dd td hd hn).val (g.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Ty.tsubstFastAt_pushout, A.tsubstFastAtM_val s dd td hd hn, B.tsubstFastAtM_val s dd td hd hn, C.tsubstFastAtM_val s dd td hd hn, f.tsubstFastAtM_val s dd td hd hn, g.tsubstFastAtM_val s dd td hd hn]

  theorem Tm.tsubstFastAtM_val {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0)
      (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) :
      (t : Tm d n) → (t.tsubstFastAtM (m := Cost) s dd td hd hn).val = t.tsubstFastAt s dd td hd hn
    | .var x => FastTSub.applyVarM_val s dd td hd hn x
    | .const c ls => rfl
    | .emptyRec C t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.emptyRec C t)).val =
            .emptyRec (C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (t.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_emptyRec, C.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), t.tsubstFastAtM_val s dd td hd hn]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.boolRec C t u0 u1)).val =
            .boolRec (C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (t.tsubstFastAtM (m := Cost) s dd td hd hn).val (u0.tsubstFastAtM (m := Cost) s dd td hd hn).val (u1.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_boolRec, C.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), t.tsubstFastAtM_val s dd td hd hn, u0.tsubstFastAtM_val s dd td hd hn, u1.tsubstFastAtM_val s dd td hd hn]
    | .zero => rfl
    | .natLit k => rfl
    | .succ t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.succ t)).val =
            .succ (t.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_succ, t.tsubstFastAtM_val s dd td hd hn]
    | .natRec C z sTerm t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.natRec C z sTerm t)).val =
            .natRec (C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (z.tsubstFastAtM (m := Cost) s dd td hd hn).val (sTerm.tsubstFastAtM (m := Cost) s dd (td + 2) hd (eq_addk 2 hn)).val (t.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_natRec, C.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), z.tsubstFastAtM_val s dd td hd hn, sTerm.tsubstFastAtM_val s dd (td + 2) hd (eq_addk 2 hn), t.tsubstFastAtM_val s dd td hd hn]
    | .inl t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.inl t)).val =
            .inl (t.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_inl, t.tsubstFastAtM_val s dd td hd hn]
    | .inr t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.inr t)).val =
            .inr (t.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_inr, t.tsubstFastAtM_val s dd td hd hn]
    | .sumRec C u v t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.sumRec C u v t)).val =
            .sumRec (C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (u.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (v.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (t.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_sumRec, C.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), u.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), v.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), t.tsubstFastAtM_val s dd td hd hn]
    | .lam A t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.lam A t)).val =
            .lam (A.tsubstFastAtM (m := Cost) s dd td hd hn).val (t.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val := rfl
        rw [hunf, Tm.tsubstFastAt_lam, A.tsubstFastAtM_val s dd td hd hn, t.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn)]
    | .app f u => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.app f u)).val =
            .app (f.tsubstFastAtM (m := Cost) s dd td hd hn).val (u.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_app, f.tsubstFastAtM_val s dd td hd hn, u.tsubstFastAtM_val s dd td hd hn]
    | .pair t u => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.pair t u)).val =
            .pair (t.tsubstFastAtM (m := Cost) s dd td hd hn).val (u.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_pair, t.tsubstFastAtM_val s dd td hd hn, u.tsubstFastAtM_val s dd td hd hn]
    | .fst t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.fst t)).val =
            .fst (t.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_fst, t.tsubstFastAtM_val s dd td hd hn]
    | .snd t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.snd t)).val =
            .snd (t.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_snd, t.tsubstFastAtM_val s dd td hd hn]
    | .plam t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.plam t)).val =
            .plam (t.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_plam, t.tsubstFastAtM_val s (dd + 1) td (eq_addk 1 hd) hn]
    | .papp p r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.papp p r)).val =
            .papp (p.tsubstFastAtM (m := Cost) s dd td hd hn).val r := rfl
        rw [hunf, Tm.tsubstFastAt_papp, p.tsubstFastAtM_val s dd td hd hn]
    | .abort => rfl
    | .split φ t ψ u => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.split φ t ψ u)).val =
            .split φ (t.tsubstFastAtM (m := Cost) s dd td hd hn).val ψ (u.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_split, t.tsubstFastAtM_val s dd td hd hn, u.tsubstFastAtM_val s dd td hd hn]
    | .com A r r' φ t b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.com A r r' φ t b)).val =
            .com (A.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).val r r' φ (t.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).val (b.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_com, A.tsubstFastAtM_val s (dd + 1) td (eq_addk 1 hd) hn, t.tsubstFastAtM_val s (dd + 1) td (eq_addk 1 hd) hn, b.tsubstFastAtM_val s dd td hd hn]
    | .fhcom A r r' φ t b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.fhcom A r r' φ t b)).val =
            .fhcom (A.tsubstFastAtM (m := Cost) s dd td hd hn).val r r' φ (t.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).val (b.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_fhcom, A.tsubstFastAtM_val s dd td hd hn, t.tsubstFastAtM_val s (dd + 1) td (eq_addk 1 hd) hn, b.tsubstFastAtM_val s dd td hd hn]
    | .ann t A => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.ann t A)).val =
            .ann (t.tsubstFastAtM (m := Cost) s dd td hd hn).val (A.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_ann, t.tsubstFastAtM_val s dd td hd hn, A.tsubstFastAtM_val s dd td hd hn]
    | .cEmpty l => rfl
    | .cUnit l => rfl
    | .cBool l => rfl
    | .cNat l => rfl
    | .cU l j => rfl
    | .cSum a b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cSum a b)).val =
            .cSum (a.tsubstFastAtM (m := Cost) s dd td hd hn).val (b.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_cSum, a.tsubstFastAtM_val s dd td hd hn, b.tsubstFastAtM_val s dd td hd hn]
    | .cPi a b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cPi a b)).val =
            .cPi (a.tsubstFastAtM (m := Cost) s dd td hd hn).val (b.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val := rfl
        rw [hunf, Tm.tsubstFastAt_cPi, a.tsubstFastAtM_val s dd td hd hn, b.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn)]
    | .cSigma a b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cSigma a b)).val =
            .cSigma (a.tsubstFastAtM (m := Cost) s dd td hd hn).val (b.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val := rfl
        rw [hunf, Tm.tsubstFastAt_cSigma, a.tsubstFastAtM_val s dd td hd hn, b.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn)]
    | .cPathP a a0 a1 => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cPathP a a0 a1)).val =
            .cPathP (a.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).val (a0.tsubstFastAtM (m := Cost) s dd td hd hn).val (a1.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_cPathP, a.tsubstFastAtM_val s (dd + 1) td (eq_addk 1 hd) hn, a0.tsubstFastAtM_val s dd td hd hn, a1.tsubstFastAtM_val s dd td hd hn]
    | .cGlue φ t e b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cGlue φ t e b)).val =
            .cGlue φ (t.tsubstFastAtM (m := Cost) s dd td hd hn).val (e.tsubstFastAtM (m := Cost) s dd td hd hn).val (b.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_cGlue, t.tsubstFastAtM_val s dd td hd hn, e.tsubstFastAtM_val s dd td hd hn, b.tsubstFastAtM_val s dd td hd hn]
    | .lift a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.lift a)).val =
            .lift (a.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_lift, a.tsubstFastAtM_val s dd td hd hn]
    | .glueTm φ T e B t a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.glueTm φ T e B t a)).val =
            .glueTm φ (T.tsubstFastAtM (m := Cost) s dd td hd hn).val (e.tsubstFastAtM (m := Cost) s dd td hd hn).val (B.tsubstFastAtM (m := Cost) s dd td hd hn).val (t.tsubstFastAtM (m := Cost) s dd td hd hn).val (a.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_glueTm, T.tsubstFastAtM_val s dd td hd hn, e.tsubstFastAtM_val s dd td hd hn, B.tsubstFastAtM_val s dd td hd hn, t.tsubstFastAtM_val s dd td hd hn, a.tsubstFastAtM_val s dd td hd hn]
    | .unglue φ e B g => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.unglue φ e B g)).val =
            .unglue φ (e.tsubstFastAtM (m := Cost) s dd td hd hn).val (B.tsubstFastAtM (m := Cost) s dd td hd hn).val (g.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_unglue, e.tsubstFastAtM_val s dd td hd hn, B.tsubstFastAtM_val s dd td hd hn, g.tsubstFastAtM_val s dd td hd hn]
    | .nil => rfl
    | .cons h t => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cons h t)).val =
            .cons (h.tsubstFastAtM (m := Cost) s dd td hd hn).val (t.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_cons, h.tsubstFastAtM_val s dd td hd hn, t.tsubstFastAtM_val s dd td hd hn]
    | .listRec C z c xs => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.listRec C z c xs)).val =
            .listRec (C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (z.tsubstFastAtM (m := Cost) s dd td hd hn).val (c.tsubstFastAtM (m := Cost) s dd (td + 3) hd (eq_addk 3 hn)).val (xs.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_listRec, C.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), z.tsubstFastAtM_val s dd td hd hn, c.tsubstFastAtM_val s dd (td + 3) hd (eq_addk 3 hn), xs.tsubstFastAtM_val s dd td hd hn]
    | .cList a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cList a)).val =
            .cList (a.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_cList, a.tsubstFastAtM_val s dd td hd hn]
    | .base => rfl
    | .loop r => rfl
    | .s1Rec C b l x => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.s1Rec C b l x)).val =
            .s1Rec (C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (b.tsubstFastAtM (m := Cost) s dd td hd hn).val (l.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).val (x.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_s1Rec, C.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), b.tsubstFastAtM_val s dd td hd hn, l.tsubstFastAtM_val s (dd + 1) td (eq_addk 1 hd) hn, x.tsubstFastAtM_val s dd td hd hn]
    | .cS1 l => rfl
    | .north => rfl
    | .south => rfl
    | .merid a r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.merid a r)).val =
            .merid (a.tsubstFastAtM (m := Cost) s dd td hd hn).val r := rfl
        rw [hunf, Tm.tsubstFastAt_merid, a.tsubstFastAtM_val s dd td hd hn]
    | .suspRec C nTerm sTerm m x => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.suspRec C nTerm sTerm m x)).val =
            .suspRec (C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (nTerm.tsubstFastAtM (m := Cost) s dd td hd hn).val (sTerm.tsubstFastAtM (m := Cost) s dd td hd hn).val (m.tsubstFastAtM (m := Cost) s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)).val (x.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_suspRec, C.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), nTerm.tsubstFastAtM_val s dd td hd hn, sTerm.tsubstFastAtM_val s dd td hd hn, m.tsubstFastAtM_val s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn), x.tsubstFastAtM_val s dd td hd hn]
    | .coeHit A r r' b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.coeHit A r r' b)).val =
            .coeHit (A.tsubstFastAtM (m := Cost) s (dd + 1) td (eq_addk 1 hd) hn).val r r' (b.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_coeHit, A.tsubstFastAtM_val s (dd + 1) td (eq_addk 1 hd) hn, b.tsubstFastAtM_val s dd td hd hn]
    | .cSusp a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cSusp a)).val =
            .cSusp (a.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_cSusp, a.tsubstFastAtM_val s dd td hd hn]
    | .inTrunc a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.inTrunc a)).val =
            .inTrunc (a.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_inTrunc, a.tsubstFastAtM_val s dd td hd hn]
    | .squash x y r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.squash x y r)).val =
            .squash (x.tsubstFastAtM (m := Cost) s dd td hd hn).val (y.tsubstFastAtM (m := Cost) s dd td hd hn).val r := rfl
        rw [hunf, Tm.tsubstFastAt_squash, x.tsubstFastAtM_val s dd td hd hn, y.tsubstFastAtM_val s dd td hd hn]
    | .truncRec C f sq x => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.truncRec C f sq x)).val =
            .truncRec (C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (f.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (sq.tsubstFastAtM (m := Cost) s dd td hd hn).val (x.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_truncRec, C.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), f.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), sq.tsubstFastAtM_val s dd td hd hn, x.tsubstFastAtM_val s dd td hd hn]
    | .cTrunc a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cTrunc a)).val =
            .cTrunc (a.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_cTrunc, a.tsubstFastAtM_val s dd td hd hn]
    | .idIn φ p => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.idIn φ p)).val =
            .idIn φ (p.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_idIn, p.tsubstFastAtM_val s dd td hd hn]
    | .idRec A a0 C dTerm e => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.idRec A a0 C dTerm e)).val =
            .idRec (A.tsubstFastAtM (m := Cost) s dd td hd hn).val (a0.tsubstFastAtM (m := Cost) s dd td hd hn).val (C.tsubstFastAtM (m := Cost) s dd (td + 2) hd (eq_addk 2 hn)).val (dTerm.tsubstFastAtM (m := Cost) s dd td hd hn).val (e.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_idRec, A.tsubstFastAtM_val s dd td hd hn, a0.tsubstFastAtM_val s dd td hd hn, C.tsubstFastAtM_val s dd (td + 2) hd (eq_addk 2 hn), dTerm.tsubstFastAtM_val s dd td hd hn, e.tsubstFastAtM_val s dd td hd hn]
    | .cId a a0 a1 => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cId a a0 a1)).val =
            .cId (a.tsubstFastAtM (m := Cost) s dd td hd hn).val (a0.tsubstFastAtM (m := Cost) s dd td hd hn).val (a1.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_cId, a.tsubstFastAtM_val s dd td hd hn, a0.tsubstFastAtM_val s dd td hd hn, a1.tsubstFastAtM_val s dd td hd hn]
    | .quotIn a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.quotIn a)).val =
            .quotIn (a.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_quotIn, a.tsubstFastAtM_val s dd td hd hn]
    | .quotEq a0 a1 rel r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.quotEq a0 a1 rel r)).val =
            .quotEq (a0.tsubstFastAtM (m := Cost) s dd td hd hn).val (a1.tsubstFastAtM (m := Cost) s dd td hd hn).val (rel.tsubstFastAtM (m := Cost) s dd td hd hn).val r := rfl
        rw [hunf, Tm.tsubstFastAt_quotEq, a0.tsubstFastAtM_val s dd td hd hn, a1.tsubstFastAtM_val s dd td hd hn, rel.tsubstFastAtM_val s dd td hd hn]
    | .quotTrunc x y p q r s' => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.quotTrunc x y p q r s')).val =
            .quotTrunc (x.tsubstFastAtM (m := Cost) s dd td hd hn).val (y.tsubstFastAtM (m := Cost) s dd td hd hn).val (p.tsubstFastAtM (m := Cost) s dd td hd hn).val (q.tsubstFastAtM (m := Cost) s dd td hd hn).val r s' := rfl
        rw [hunf, Tm.tsubstFastAt_quotTrunc, x.tsubstFastAtM_val s dd td hd hn, y.tsubstFastAtM_val s dd td hd hn, p.tsubstFastAtM_val s dd td hd hn, q.tsubstFastAtM_val s dd td hd hn]
    | .quotRec C f eq tr x => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.quotRec C f eq tr x)).val =
            .quotRec (C.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (f.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (eq.tsubstFastAtM (m := Cost) s dd td hd hn).val (tr.tsubstFastAtM (m := Cost) s dd td hd hn).val (x.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_quotRec, C.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), f.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), eq.tsubstFastAtM_val s dd td hd hn, tr.tsubstFastAtM_val s dd td hd hn, x.tsubstFastAtM_val s dd td hd hn]
    | .cQuot a r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cQuot a r)).val =
            .cQuot (a.tsubstFastAtM (m := Cost) s dd td hd hn).val (r.tsubstFastAtM (m := Cost) s dd (td + 2) hd (eq_addk 2 hn)).val := rfl
        rw [hunf, Tm.tsubstFastAt_cQuot, a.tsubstFastAtM_val s dd td hd hn, r.tsubstFastAtM_val s dd (td + 2) hd (eq_addk 2 hn)]
    | .inlP a => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.inlP a)).val =
            .inlP (a.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_inlP, a.tsubstFastAtM_val s dd td hd hn]
    | .inrP b => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.inrP b)).val =
            .inrP (b.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_inrP, b.tsubstFastAtM_val s dd td hd hn]
    | .glueP f g c r => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.glueP f g c r)).val =
            .glueP (f.tsubstFastAtM (m := Cost) s dd td hd hn).val (g.tsubstFastAtM (m := Cost) s dd td hd hn).val (c.tsubstFastAtM (m := Cost) s dd td hd hn).val r := rfl
        rw [hunf, Tm.tsubstFastAt_glueP, f.tsubstFastAtM_val s dd td hd hn, g.tsubstFastAtM_val s dd td hd hn, c.tsubstFastAtM_val s dd td hd hn]
    | .pushoutRec M fl fr fg x => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.pushoutRec M fl fr fg x)).val =
            .pushoutRec (M.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (fl.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (fr.tsubstFastAtM (m := Cost) s dd (td + 1) hd (eq_addk 1 hn)).val (fg.tsubstFastAtM (m := Cost) s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)).val (x.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_pushoutRec, M.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), fl.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), fr.tsubstFastAtM_val s dd (td + 1) hd (eq_addk 1 hn), fg.tsubstFastAtM_val s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn), x.tsubstFastAtM_val s dd td hd hn]
    | .cPushout a b c f g => by
        have hunf : (Tm.tsubstFastAtM (m := Cost) s dd td hd hn (.cPushout a b c f g)).val =
            .cPushout (a.tsubstFastAtM (m := Cost) s dd td hd hn).val (b.tsubstFastAtM (m := Cost) s dd td hd hn).val (c.tsubstFastAtM (m := Cost) s dd td hd hn).val (f.tsubstFastAtM (m := Cost) s dd td hd hn).val (g.tsubstFastAtM (m := Cost) s dd td hd hn).val := rfl
        rw [hunf, Tm.tsubstFastAt_cPushout, a.tsubstFastAtM_val s dd td hd hn, b.tsubstFastAtM_val s dd td hd hn, c.tsubstFastAtM_val s dd td hd hn, f.tsubstFastAtM_val s dd td hd hn, g.tsubstFastAtM_val s dd td hd hn]
end

/-! ## 3. The no-binder shorthands (`Feijoa.Syntax.FastSubst.Counted`)

A shift takes exactly `size + cofSize` steps, a dimension substitution the same, and a term
substitution at most `size * (weight + 1)`; each returns production's shorthand. -/

theorem Ty.tshiftFastM_cost {d n : Nat} (A : Ty d n) :
    (A.tshiftFastM (m := Cost)).cost = A.size + A.cofSize := Ty.shiftDTM_cost _ _ _ _ _ _ A

theorem Tm.tshiftFastM_cost {d n : Nat} (t : Tm d n) :
    (t.tshiftFastM (m := Cost)).cost = t.size + t.cofSize := Tm.shiftDTM_cost _ _ _ _ _ _ t

theorem Ty.tshiftFastM_val {d n : Nat} (A : Ty d n) :
    (A.tshiftFastM (m := Cost)).val = A.tshiftFast := Ty.shiftDTM_val _ _ _ _ _ _ A

theorem Tm.tshiftFastM_val {d n : Nat} (t : Tm d n) :
    (t.tshiftFastM (m := Cost)).val = t.tshiftFast := Tm.shiftDTM_val _ _ _ _ _ _ t

theorem Ty.dshiftFastM_cost {d n : Nat} (A : Ty d n) :
    (A.dshiftFastM (m := Cost)).cost = A.size + A.cofSize := Ty.shiftDTM_cost _ _ _ _ _ _ A

theorem Tm.dshiftFastM_cost {d n : Nat} (t : Tm d n) :
    (t.dshiftFastM (m := Cost)).cost = t.size + t.cofSize := Tm.shiftDTM_cost _ _ _ _ _ _ t

theorem Ty.dshiftFastM_val {d n : Nat} (A : Ty d n) :
    (A.dshiftFastM (m := Cost)).val = A.dshiftFast := Ty.shiftDTM_val _ _ _ _ _ _ A

theorem Tm.dshiftFastM_val {d n : Nat} (t : Tm d n) :
    (t.dshiftFastM (m := Cost)).val = t.dshiftFast := Tm.shiftDTM_val _ _ _ _ _ _ t

theorem Ty.dsubstFastM_cost {k d n : Nat} (s : FastDSub k d) (A : Ty d n) :
    (A.dsubstFastM (m := Cost) s).cost = A.size + A.cofSize := Ty.dsubstFastAtM_cost s 0 rfl A

theorem Tm.dsubstFastM_cost {k d n : Nat} (s : FastDSub k d) (t : Tm d n) :
    (t.dsubstFastM (m := Cost) s).cost = t.size + t.cofSize := Tm.dsubstFastAtM_cost s 0 rfl t

theorem Ty.dsubstFastM_val {k d n : Nat} (s : FastDSub k d) (A : Ty d n) :
    (A.dsubstFastM (m := Cost) s).val = A.dsubstFast s := Ty.dsubstFastAtM_val s 0 rfl A

theorem Tm.dsubstFastM_val {k d n : Nat} (s : FastDSub k d) (t : Tm d n) :
    (t.dsubstFastM (m := Cost) s).val = t.dsubstFast s := Tm.dsubstFastAtM_val s 0 rfl t

theorem Ty.tsubstFastM_cost_le {d k n : Nat} (s : FastTSub d k n) (A : Ty d n) :
    (A.tsubstFastM (m := Cost) s).cost ≤ A.size * (s.weight + 1) :=
  Ty.tsubstFastAtM_cost_le s 0 0 rfl rfl A

theorem Tm.tsubstFastM_cost_le {d k n : Nat} (s : FastTSub d k n) (t : Tm d n) :
    (t.tsubstFastM (m := Cost) s).cost ≤ t.size * (s.weight + 1) :=
  Tm.tsubstFastAtM_cost_le s 0 0 rfl rfl t

theorem Ty.tsubstFastM_val {d k n : Nat} (s : FastTSub d k n) (A : Ty d n) :
    (A.tsubstFastM (m := Cost) s).val = A.tsubstFast s := Ty.tsubstFastAtM_val s 0 0 rfl rfl A

theorem Tm.tsubstFastM_val {d k n : Nat} (s : FastTSub d k n) (t : Tm d n) :
    (t.tsubstFastM (m := Cost) s).val = t.tsubstFast s := Tm.tsubstFastAtM_val s 0 0 rfl rfl t

theorem Cof.dshiftFastM_cost {d : Nat} (a : Cof d) : (a.dshiftFastM (m := Cost)).cost = a.size :=
  Cof.dshiftAtM_cost _ _ _ a

theorem Cof.dshiftFastM_val {d : Nat} (a : Cof d) : (a.dshiftFastM (m := Cost)).val = a.dshiftFast :=
  Cof.dshiftAtM_val _ _ _ a

theorem Cof.dsubst1FastM_cost {d : Nat} (a : Cof (d + 1)) (r : Dim d) :
    (a.dsubst1FastM (m := Cost) r).cost = a.size :=
  Cof.dsubstFastAtM_cost _ _ _ a

theorem Cof.dsubst1FastM_val {d : Nat} (a : Cof (d + 1)) (r : Dim d) :
    (a.dsubst1FastM (m := Cost) r).val = a.dsubst1Fast r :=
  Cof.dsubstFastAtM_val _ _ _ a

end Feijoa.Syntax
