import Feijoa.Cost.Subst
import Feijoa.Extract.Reduce.Defs

/-!
# Step counts proved on the extraction reducer's sources (`Feijoa.Cost.ExtractReduce`, issue #124)

`extCofSatIdBool`, the extraction reducer's cofibration evaluator under the identity assignment, is
the `Id` run of its `MonadTick` source `extCofSatIdBoolM`. Run in `Cost`, the same source counts
its ticks:
- `extCofSatIdBoolM_cost_le`: it takes at most one step per `Cof` node (fewer when `∨` or `∧`
  short-circuits);
- `extCofSatIdBoolM_val`: the counted run returns production's verdict.

The only call the count leaves out is the flat `Dim.beq`, which compares two dimensions in
constant time.

The second part proves the counts of the counted sources for the other helpers `extWhnfTm` calls
(`closedShiftFast`, `Sig.lookup`, `peelApps`, `mkApps`, `betaSpineStep` and the one-substitution
term wrappers). Level instantiation and the `unglue` equality check are counted in
`Feijoa/Cost/TermEq.lean`, and `extWhnfTm`/`extNormTy` themselves in
`Feijoa/Cost/ExtractWhnf.lean` (issue #124, row 2).

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it, so it never
reaches `Feijoa` or the `feijoa` binary.
-/

namespace Feijoa.Extract

open Feijoa.Syntax

theorem extCofSatIdBoolM_cost_le {d : Nat} :
    (φ : Cof d) → (extCofSatIdBoolM (m := Cost) φ).cost ≤ φ.size
  | .ceq _ _ => by simp [extCofSatIdBoolM, Cof.size]
  | .cor a b => by
      have ha := extCofSatIdBoolM_cost_le a
      have hb := extCofSatIdBoolM_cost_le b
      simp only [extCofSatIdBoolM, Cost.bind_cost, Cost.tick_cost, Cof.size]
      split <;> (try simp only [Cost.pure_cost]) <;> omega
  | .cand a b => by
      have ha := extCofSatIdBoolM_cost_le a
      have hb := extCofSatIdBoolM_cost_le b
      simp only [extCofSatIdBoolM, Cost.bind_cost, Cost.tick_cost, Cof.size]
      split <;> (try simp only [Cost.pure_cost]) <;> omega
  | .call a => by
      have ha := extCofSatIdBoolM_cost_le a
      simp only [extCofSatIdBoolM, Cost.bind_cost, Cost.tick_cost, Cof.size]
      omega

theorem extCofSatIdBoolM_val {d : Nat} :
    (φ : Cof d) → (extCofSatIdBoolM (m := Cost) φ).val = extCofSatIdBool φ
  | .ceq _ _ => rfl
  | .cor a b => by
      have ha := extCofSatIdBoolM_val a
      have hb := extCofSatIdBoolM_val b
      rw [extCofSatIdBool_cor]
      simp only [extCofSatIdBoolM, Cost.bind_val]
      rw [ha]; cases extCofSatIdBool a <;> simp [hb]
  | .cand a b => by
      have ha := extCofSatIdBoolM_val a
      have hb := extCofSatIdBoolM_val b
      rw [extCofSatIdBool_cand]
      simp only [extCofSatIdBoolM, Cost.bind_val]
      rw [ha]; cases extCofSatIdBool a <;> simp [hb]
  | .call a => by
      have ha := extCofSatIdBoolM_val a
      rw [extCofSatIdBool_call]
      simp only [extCofSatIdBoolM, Cost.bind_val]
      exact ha

end Feijoa.Extract

/-! ### The reducer's other helpers (issue #124, row 2)

The counted sources of `Feijoa/Syntax/FastSubst/Counted.lean` for the remaining helpers
`extWhnfTm` calls. Below, `w u` stands for `u.size + u.cofSize`:
- `Tm.closedShiftFastM`: at most one `shiftDTM` pass, `w t` steps (none at `d = n = 0`);
- `Sig.lookupM`: one step;
- `peelAppsM`: one step per application node peeled, plus one;
- `mkAppsM`: one step per argument, plus one;
- `betaSpineStepM`: one step per argument it looks at, plus one, plus one `FastTSub.spine`
  substitution into a subterm of `body`, so at most `us.length + 1 + body.size * (W + 1)` where
  `W` sums `w` over the accumulated and remaining arguments;
- `Tm.tsubst{1,2,3}FastM` and `Tm.dsubst1FastM`: the counts of `Tm.tsubstFastM` and
  `Tm.dsubstFastM` at their substitutions. -/

namespace Feijoa.Syntax

theorem Tm.closedShiftFastM_cost_le {d n : Nat} (t : Tm 0 0) :
    (t.closedShiftFastM (m := Cost) (d := d) (n := n)).cost ≤ t.size + t.cofSize := by
  cases d <;> cases n <;> simp [Tm.closedShiftFastM, Tm.shiftDTM_cost]

theorem Tm.closedShiftFastM_val {d n : Nat} (t : Tm 0 0) :
    (t.closedShiftFastM (m := Cost) (d := d) (n := n)).val = t.closedShiftFast := by
  rw [← Tm.closedShiftFastM_id]
  cases d <;> cases n <;> simp [Tm.closedShiftFastM, Tm.shiftDTM_val] <;> rfl

theorem Sig.lookupM_cost (S : Sig) (c : DeclId) : (S.lookupM (m := Cost) c).cost = 1 := by
  simp only [Sig.lookupM, Cost.bind_cost, Cost.tick_cost]
  split <;> rfl

theorem Sig.lookupM_val (S : Sig) (c : DeclId) : (S.lookupM (m := Cost) c).val = S.lookup c := by
  rw [← Sig.lookupM_id]
  simp only [Sig.lookupM, Cost.bind_val]
  split <;> rfl

theorem peelAppsM_cost {d n : Nat} : (t : Tm d n) → (acc : List (Tm d n)) →
    (peelAppsM (m := Cost) t acc).cost + acc.length = (peelApps t acc).2.length + 1
  | .app f u, acc => by
      have := peelAppsM_cost f (u :: acc)
      simp only [peelAppsM, peelApps, Cost.bind_cost, Cost.tick_cost, List.length_cons] at this ⊢
      omega
  | .var _, _ | .const _ _, _ | .leaf _, _ | .unOp _ _, _ | .binOp .pair _ _, _
  | .binOp .cSum _ _, _ | .binOp .cons _ _, _ | .cBinder _ _ _, _ | .dim1 _ _ _, _
  | .triDim1 _ _ _ _ _, _ | .coeHit _ _ _ _, _ | .emptyRec _ _, _ | .boolRec _ _ _ _, _
  | .natRec _ _ _ _, _ | .sumRec _ _ _ _, _ | .lam _ _, _ | .plam _, _ | .split _ _ _ _, _
  | .com _ _ _ _ _ _, _ | .fhcom _ _ _ _ _ _, _ | .ann _ _, _ | .cPathP _ _ _, _
  | .cGlue _ _ _ _, _ | .glueTm _ _ _ _ _ _, _ | .unglue _ _ _ _, _ | .listRec _ _ _ _, _
  | .loop _, _ | .s1Rec _ _ _ _, _ | .suspRec _ _ _ _ _, _ | .squash _ _ _, _
  | .truncRec _ _ _ _, _ | .idIn _ _, _ | .idRec _ _ _ _ _, _ | .cId _ _ _, _
  | .quotTrunc _ _ _ _ _ _, _ | .quotRec _ _ _ _ _, _ | .cQuot _ _, _
  | .pushoutRec _ _ _ _ _, _ | .cPushout _ _ _ _ _, _ => by
      simp only [peelAppsM, peelApps, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]; omega

theorem peelAppsM_val {d n : Nat} : (t : Tm d n) → (acc : List (Tm d n)) →
    (peelAppsM (m := Cost) t acc).val = peelApps t acc
  | .app f u, acc => by
      simp only [peelAppsM, peelApps, Cost.bind_val]; exact peelAppsM_val f (u :: acc)
  | .var _, _ | .const _ _, _ | .leaf _, _ | .unOp _ _, _ | .binOp .pair _ _, _
  | .binOp .cSum _ _, _ | .binOp .cons _ _, _ | .cBinder _ _ _, _ | .dim1 _ _ _, _
  | .triDim1 _ _ _ _ _, _ | .coeHit _ _ _ _, _ | .emptyRec _ _, _ | .boolRec _ _ _ _, _
  | .natRec _ _ _ _, _ | .sumRec _ _ _ _, _ | .lam _ _, _ | .plam _, _ | .split _ _ _ _, _
  | .com _ _ _ _ _ _, _ | .fhcom _ _ _ _ _ _, _ | .ann _ _, _ | .cPathP _ _ _, _
  | .cGlue _ _ _ _, _ | .glueTm _ _ _ _ _ _, _ | .unglue _ _ _ _, _ | .listRec _ _ _ _, _
  | .loop _, _ | .s1Rec _ _ _ _, _ | .suspRec _ _ _ _ _, _ | .squash _ _ _, _
  | .truncRec _ _ _ _, _ | .idIn _ _, _ | .idRec _ _ _ _ _, _ | .cId _ _ _, _
  | .quotTrunc _ _ _ _ _ _, _ | .quotRec _ _ _ _ _, _ | .cQuot _ _, _
  | .pushoutRec _ _ _ _ _, _ | .cPushout _ _ _ _ _, _ => rfl

theorem mkAppsM_cost {d n : Nat} : (head : Tm d n) → (us : List (Tm d n)) →
    (mkAppsM (m := Cost) head us).cost = us.length + 1
  | _, [] => rfl
  | head, u :: us => by
      have := mkAppsM_cost (.app head u) us
      simp only [mkAppsM, Cost.bind_cost, Cost.tick_cost, List.length_cons] at this ⊢
      omega

theorem mkAppsM_val {d n : Nat} : (head : Tm d n) → (us : List (Tm d n)) →
    (mkAppsM (m := Cost) head us).val = mkApps head us
  | _, [] => rfl
  | head, u :: us => by
      simp only [mkAppsM, mkApps, Cost.bind_val]
      exact mkAppsM_val (.app head u) us

theorem betaSpineStepM_cost_le {d n : Nat} : {k : Nat} → (body : Tm d (n + k)) →
    (acc : Array (Tm d n)) → (hlen : acc.size = k) → (us : List (Tm d n)) →
    (betaSpineStepM (m := Cost) body acc hlen us).cost ≤
      us.length + 1 + body.size * ((acc.toList.map fun u => u.size + u.cofSize).sum +
        (us.map fun u => u.size + u.cofSize).sum + 1)
  | k, body, acc, hlen, [] => by
      cases k with
      | zero => simp [betaSpineStepM]
      | succ k =>
          have h := Tm.tsubstFastM_cost_le (.spine acc hlen) body
          simp only [betaSpineStepM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost,
            FastTSub.weight] at h ⊢
          simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.add_zero]
          omega
  | k, body, acc, hlen, u :: us => by
      simp only [betaSpineStepM, Cost.bind_cost, Cost.tick_cost]
      split
      · rename_i A b
        have ih := betaSpineStepM_cost_le (n := n) (k := k + 1) b (acc.push u) (by simp [hlen]) us
        simp only [Array.toList_push, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil] at ih
        have hb : b.size ≤ (Tm.lam A b).size := by simp only [Tm.size]; omega
        have := Nat.mul_le_mul_right ((acc.toList.map fun u => u.size + u.cofSize).sum +
          ((u.size + u.cofSize) + (us.map fun u => u.size + u.cofSize).sum) + 1) hb
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        simp only [Nat.add_zero, Nat.add_assoc] at ih this ⊢
        omega
      · cases k with
        | zero => simp only [Cost.pure_cost, List.length_cons]; omega
        | succ k =>
            have h := Tm.tsubstFastM_cost_le (.spine acc hlen) body
            simp only [FastTSub.weight] at h
            have := Nat.mul_le_mul_left body.size (show
              (acc.toList.map fun u => u.size + u.cofSize).sum + 1 ≤
                (acc.toList.map fun u => u.size + u.cofSize).sum +
                  ((u :: us).map fun u => u.size + u.cofSize).sum + 1 by omega)
            simp only [Cost.bind_cost, Cost.pure_cost, List.length_cons]
            omega

theorem betaSpineStepM_val {d n : Nat} : {k : Nat} → (body : Tm d (n + k)) →
    (acc : Array (Tm d n)) → (hlen : acc.size = k) → (us : List (Tm d n)) →
    (betaSpineStepM (m := Cost) body acc hlen us).val = betaSpineStep body acc hlen us
  | k, body, acc, hlen, [] => by
      cases k with
      | zero => rfl
      | succ k =>
          simp only [betaSpineStepM, betaSpineStep, Cost.bind_val, Cost.pure_val, Tm.tsubstFastM_val]
  | k, body, acc, hlen, u :: us => by
      rw [← betaSpineStepM_id]
      simp only [betaSpineStepM, Cost.bind_val]
      split
      · exact (betaSpineStepM_val (n := n) (k := k + 1) _ _ _ us).trans
          (betaSpineStepM_id (n := n) (k := k + 1) _ _ _ us).symm
      · cases k with
        | zero => rfl
        | succ k => simp only [Cost.bind_val, Cost.pure_val, Tm.tsubstFastM_val]; rfl

theorem Tm.tsubst1FastM_cost_le {d n : Nat} (t : Tm d (n + 1)) (u : Tm d n) :
    (t.tsubst1FastM (m := Cost) u).cost ≤ t.size * (u.size + u.cofSize + 1) :=
  Tm.tsubstFastM_cost_le (.single u) t

theorem Tm.tsubst1FastM_val {d n : Nat} (t : Tm d (n + 1)) (u : Tm d n) :
    (t.tsubst1FastM (m := Cost) u).val = t.tsubst1Fast u :=
  Tm.tsubstFastM_val (.single u) t

theorem Tm.tsubst2FastM_cost_le {d n : Nat} (t : Tm d (n + 2)) (u1 u0 : Tm d n) :
    (t.tsubst2FastM (m := Cost) u1 u0).cost ≤
      t.size * ((u1.size + u1.cofSize) + (u0.size + u0.cofSize) + 1) :=
  Tm.tsubstFastM_cost_le (.pair2 u1 u0) t

theorem Tm.tsubst2FastM_val {d n : Nat} (t : Tm d (n + 2)) (u1 u0 : Tm d n) :
    (t.tsubst2FastM (m := Cost) u1 u0).val = t.tsubst2Fast u1 u0 :=
  Tm.tsubstFastM_val (.pair2 u1 u0) t

theorem Tm.tsubst3FastM_cost_le {d n : Nat} (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) :
    (t.tsubst3FastM (m := Cost) u2 u1 u0).cost ≤
      t.size * ((u2.size + u2.cofSize) + (u1.size + u1.cofSize) + (u0.size + u0.cofSize) + 1) :=
  Tm.tsubstFastM_cost_le (.pair3 u2 u1 u0) t

theorem Tm.tsubst3FastM_val {d n : Nat} (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) :
    (t.tsubst3FastM (m := Cost) u2 u1 u0).val = t.tsubst3Fast u2 u1 u0 :=
  Tm.tsubstFastM_val (.pair3 u2 u1 u0) t

theorem Tm.dsubst1FastM_cost {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) :
    (t.dsubst1FastM (m := Cost) r).cost = t.size + t.cofSize :=
  Tm.dsubstFastM_cost (.single r) t

theorem Tm.dsubst1FastM_val {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) :
    (t.dsubst1FastM (m := Cost) r).val = t.dsubst1Fast r :=
  Tm.dsubstFastM_val (.single r) t

end Feijoa.Syntax
