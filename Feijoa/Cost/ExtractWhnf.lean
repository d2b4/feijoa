import Feijoa.Cost.ExtractReduce
import Feijoa.Cost.Reducts
import Feijoa.Cost.TermEq
import Feijoa.Extract.Reduce.Run

/-!
# The extraction reducer's own counted sources (`Feijoa.Cost.ExtractWhnf`, issue #124 row 2)

Production runs `extWhnfTmM` and `extNormTyM` in `Id` (`extWhnfTmFast`, `extNormTyFast`). Run in
`Cost`, the same sources count every step: one per reducer call, and the counts of the helpers
they call (`Sig.lookupM`, `Lvl.listLenEqM`, `Tm.lsubstM`, `Tm.closedShiftFastM`, the substitution
and reduct sources, `extCofSatIdBoolM`, `{Cof,Ty,Tm}.beqM`, `Ty.isF2SkeletonM`):
- `extWhnfTyM_val`, `extWhnfTmM_val`, `extNormTyAuxM_val`, `extNormTyM_val`: the counted run
  returns the value of the definitions the soundness proofs reason about, so its `.cost` is the
  step count of the computation production performs;
- `Lvl.listLenEqM_cost`: the `ls.length = u` check takes `min ls.length u + 1` steps;
- `Ty.isF2SkeletonM_cost_le`: the `F2`-skeleton test takes at most one step per type node.

The reducer's own count has no closed form here: `extWhnfTm` unfolds definitions and runs
eliminators, so its work depends on the signature as well as on the fuel and the term.

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it.
-/

namespace Feijoa.Syntax

theorem Lvl.listLenEqM_val : (ls : List Lvl) → (k : Nat) →
    (Lvl.listLenEqM (m := Cost) ls k).val = decide (ls.length = k)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => by
      simp only [Lvl.listLenEqM, Cost.bind_val, List.length_cons, Nat.add_right_cancel_iff]
      exact Lvl.listLenEqM_val rest k

theorem Lvl.listLenEqM_cost : (ls : List Lvl) → (k : Nat) →
    (Lvl.listLenEqM (m := Cost) ls k).cost = min ls.length k + 1
  | [], 0 => rfl
  | [], _ + 1 => by simp [Lvl.listLenEqM]
  | _ :: _, 0 => by simp [Lvl.listLenEqM]
  | _ :: rest, k + 1 => by
      simp only [Lvl.listLenEqM, Cost.bind_cost, Cost.tick_cost, List.length_cons,
        Lvl.listLenEqM_cost rest k]
      omega

theorem Ty.isF2SkeletonM_val {d n : Nat} : (A : Ty d n) →
    (A.isF2SkeletonM (m := Cost)).val = A.isF2Skeleton
  | .leaf k => by cases k <;> rfl
  | .unOp op A => by
      cases op
      · exact Ty.isF2SkeletonM_val A
      all_goals rfl
  | .sum A B => by
      simp only [Ty.isF2SkeletonM, Ty.isF2Skeleton, Cost.bind_val]
      rw [Ty.isF2SkeletonM_val A]
      cases A.isF2Skeleton
      · rfl
      · exact Ty.isF2SkeletonM_val B
  | .binder _ A B => by
      simp only [Ty.isF2SkeletonM, Ty.isF2Skeleton, Cost.bind_val]
      rw [Ty.isF2SkeletonM_val A]
      cases A.isF2Skeleton
      · rfl
      · exact Ty.isF2SkeletonM_val B
  | .pathP _ _ _ | .el _ | .glue _ _ _ _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

theorem Ty.isF2SkeletonM_cost_le {d n : Nat} : (A : Ty d n) →
    (A.isF2SkeletonM (m := Cost)).cost ≤ A.size
  | .leaf k => by cases k <;> simp [Ty.isF2SkeletonM, Ty.size]
  | .unOp op A => by
      have := Ty.isF2SkeletonM_cost_le A
      cases op <;> simp [Ty.isF2SkeletonM, Ty.size] <;> omega
  | .sum A B => by
      have ha := Ty.isF2SkeletonM_cost_le A
      have hb := Ty.isF2SkeletonM_cost_le B
      simp only [Ty.isF2SkeletonM, Cost.bind_cost, Cost.tick_cost, Ty.size]
      split <;> (try simp only [Cost.pure_cost]) <;> omega
  | .binder _ A B => by
      have ha := Ty.isF2SkeletonM_cost_le A
      have hb := Ty.isF2SkeletonM_cost_le B
      simp only [Ty.isF2SkeletonM, Cost.bind_cost, Cost.tick_cost, Ty.size]
      split <;> (try simp only [Cost.pure_cost]) <;> omega
  | .pathP _ _ _ | .el _ | .glue _ _ _ _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => by
      simp [Ty.isF2SkeletonM, Ty.size]

end Feijoa.Syntax

namespace Feijoa.Extract

open Feijoa.Syntax

/-- One step of the value proof: unfold the source and the definition at one constructor, and
    rewrite the recursive calls and the counted helpers by their `_val` theorems. -/
local macro "cost_val_step" ihTy:ident ihTm:ident : tactic => `(tactic| (
  simp only [extWhnfTmM, extWhnfTm, Cost.bind_val, Cost.tick_val, $ihTm:ident, $ihTy:ident,
    Option.bind, extCofSatIdBoolM_val, Sig.lookupM_val, Lvl.listLenEqM_val, Tm.lsubstM_val,
    Tm.lsubstFast_eq, Tm.closedShiftFastM_val, peelAppsM_val, mkAppsM_val, betaSpineStepM_val,
    Tm.beqM_val, Ty.beqM_val, Cof.beqM_val, Tm.beqFast_eq, Ty.beqFast_eq, Cof.beqFast_eq,
    Tm.dsubst1FastM_val, Tm.tsubst1FastM_val, Tm.tsubst2FastM_val, Tm.tsubst3FastM_val,
    s1RecFhcomReductFastM_val, suspRecFhcomReductFastM_val, coeSuspFhcomReductFastM_val,
    truncRecFhcomReductFastM_val, coeTruncFhcomReductFastM_val, idRecIdInReductFastM_val,
    idRecFhcomReductFastM_val, coeIdIdInReductFastM_val, coeIdFhcomReductFastM_val,
    quotRecTruncReductFastM_val, quotRecFhcomReductFastM_val, coeQuotEqReductFastM_val,
    coeQuotTruncReductFastM_val, coeQuotFhcomReductFastM_val, pushoutRecFhcomReductFastM_val,
    coePushoutGlueReductFastM_val, coePushoutFhcomReductFastM_val, comUReductFastM_val,
    comGlueReductFastM_val, comPiReductFastM_val, comSigmaReductFastM_val,
    comSuspReductFastM_val, comTruncReductFastM_val, comIdReductFastM_val,
    comQuotReductFastM_val, comPushoutReductFastM_val]
  repeat' (first
    | rfl
    | (simp only [Cost.pure_val, $ihTy:ident, $ihTm:ident]; done)
    | split
    | simp_all [extCofSatIdBoolM_val, Tm.beqM_val, Ty.beqM_val, Cof.beqM_val, Tm.beqFast_eq,
        Ty.beqFast_eq, Cof.beqFast_eq, Lvl.listLenEqM_val, Tm.lsubstM_val,
        Tm.lsubstFast_eq, Tm.closedShiftFastM_val, Sig.lookupM_val, peelAppsM_val, mkAppsM_val,
        betaSpineStepM_val, Tm.dsubst1FastM_val, Tm.tsubst1FastM_val, Tm.tsubst2FastM_val,
        Tm.tsubst3FastM_val, s1RecFhcomReductFastM_val, suspRecFhcomReductFastM_val,
        coeSuspFhcomReductFastM_val, truncRecFhcomReductFastM_val, coeTruncFhcomReductFastM_val,
        idRecIdInReductFastM_val, idRecFhcomReductFastM_val, coeIdIdInReductFastM_val,
        coeIdFhcomReductFastM_val, quotRecTruncReductFastM_val, quotRecFhcomReductFastM_val,
        coeQuotEqReductFastM_val, coeQuotTruncReductFastM_val, coeQuotFhcomReductFastM_val,
        pushoutRecFhcomReductFastM_val, coePushoutGlueReductFastM_val,
        coePushoutFhcomReductFastM_val, comUReductFastM_val, comGlueReductFastM_val,
        comPiReductFastM_val, comSigmaReductFastM_val, comSuspReductFastM_val,
        comTruncReductFastM_val, comIdReductFastM_val, comQuotReductFastM_val,
        comPushoutReductFastM_val])))

set_option maxHeartbeats 1600000 in
/-- The `Cost` run of the counted reducer returns `extWhnfTy`/`extWhnfTm` at every fuel. -/
theorem extWhnfM_val : (fuel : Nat) →
    (∀ (S : Sig) {d n : Nat} (A : Ty d n),
      (extWhnfTyM (m := Cost) fuel S A).val = extWhnfTy fuel S A) ∧
    (∀ (S : Sig) {d n : Nat} (t : Tm d n),
      (extWhnfTmM (m := Cost) fuel S t).val = extWhnfTm fuel S t)
  | 0 => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | fuel + 1 => by
      obtain ⟨ihTy, ihTm⟩ := extWhnfM_val fuel
      refine ⟨fun S d n A => ?_, fun S d n t => ?_⟩
      · cases A <;> simp only [extWhnfTyM, extWhnfTy, Cost.bind_val, ihTm,
          Option.bind, extCofSatIdBoolM_val] <;>
        repeat' (first | rfl | (simp only [Cost.pure_val, ihTy]; done) | split | simp_all)
      · cases t <;> (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
          (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›)
        case coeHit => cases ‹Ty (d + 1) n› <;> (try cases ‹TyUnOp›) <;> cost_val_step ihTy ihTm
        all_goals cost_val_step ihTy ihTm

theorem extWhnfTyM_val (fuel : Nat) (S : Sig) {d n : Nat} (A : Ty d n) :
    (extWhnfTyM (m := Cost) fuel S A).val = extWhnfTy fuel S A := (extWhnfM_val fuel).1 S A

theorem extWhnfTmM_val (fuel : Nat) (S : Sig) {d n : Nat} (t : Tm d n) :
    (extWhnfTmM (m := Cost) fuel S t).val = extWhnfTm fuel S t := (extWhnfM_val fuel).2 S t

theorem extNormTyAuxM_val : (fuel : Nat) → (S : Sig) → {d n : Nat} → (A : Ty d n) →
    (extNormTyAuxM (m := Cost) fuel S A).val = extNormTyAux fuel S A
  | 0, _, _, _, _ => rfl
  | fuel + 1, S, _, _, A => by
      have ih : ∀ {d n : Nat} (B : Ty d n),
          (extNormTyAuxM (m := Cost) fuel S B).val = extNormTyAux fuel S B :=
        fun B => extNormTyAuxM_val fuel S B
      simp only [extNormTyAuxM, extNormTyAux, Cost.bind_val, Ty.isF2SkeletonM_val, Option.bind]
      repeat' (first | rfl | split | simp_all [extWhnfTyM_val])

theorem extNormTyM_val (fuel : Nat) (S : Sig) {d n : Nat} (A : Ty d n) :
    (extNormTyM (m := Cost) fuel S A).val = extNormTy fuel S A := by
  simp only [extNormTyM, extNormTy, Cost.bind_val, Ty.isF2SkeletonM_val]
  cases A.isF2Skeleton
  · exact extNormTyAuxM_val fuel S A
  · rfl

end Feijoa.Extract
