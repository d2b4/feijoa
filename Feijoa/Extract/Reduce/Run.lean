import Feijoa.Extract.Reduce.Defs

/-!
# The reducer's `Id` run equals its definitions (`Feijoa.Extract.Reduce.Run`, issue #124 row 2)

Production runs the counted sources `extWhnfTmM` and `extNormTyM` in `Id` (`extWhnfTmFast`,
`extNormTyFast`). The proofs in `Reduce/Sound.lean`, `Bridge/ExtractSim.lean` and
`Residualize/` reason about the definitions `extWhnfTy`/`extWhnfTm`/`extNormTyAux`/`extNormTy`.
This module shows, by induction on fuel, that the two agree at every fuel and input
(`extWhnfTmFast_eq`, `extNormTyFast_eq`), so every theorem about the definitions holds of what
production runs. Each step rewrites the counted helpers by their own `_id` theorems.
-/

namespace Feijoa.Syntax

theorem Lvl.listLenEqM_id : (ls : List Lvl) → (k : Nat) →
    Id.run (Lvl.listLenEqM ls k) = decide (ls.length = k)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => by
      simp only [Lvl.listLenEqM, List.length_cons, Nat.add_right_cancel_iff]
      exact Lvl.listLenEqM_id rest k

theorem Ty.isF2SkeletonM_id {d n : Nat} : (A : Ty d n) → Id.run A.isF2SkeletonM = A.isF2Skeleton
  | .leaf k => by cases k <;> rfl
  | .unOp op A => by
      cases op
      · exact Ty.isF2SkeletonM_id A
      all_goals rfl
  | .sum A B => by
      simp only [Ty.isF2SkeletonM, Ty.isF2Skeleton, Id.run_bind]
      rw [Ty.isF2SkeletonM_id A]
      cases A.isF2Skeleton
      · rfl
      · exact Ty.isF2SkeletonM_id B
  | .binder _ A B => by
      simp only [Ty.isF2SkeletonM, Ty.isF2Skeleton, Id.run_bind]
      rw [Ty.isF2SkeletonM_id A]
      cases A.isF2Skeleton
      · rfl
      · exact Ty.isF2SkeletonM_id B
  | .pathP _ _ _ | .el _ | .glue _ _ _ _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

end Feijoa.Syntax

namespace Feijoa.Extract

open Feijoa.Syntax

/-- One step of the bridge: unfold the source and the definition at one constructor, and rewrite
    the recursive calls and the counted helpers by their `_id` theorems. -/
local macro "run_bridge_step" ihTy:ident ihTm:ident : tactic => `(tactic| (
  simp only [extWhnfTmM, extWhnfTm, Id.run_bind, $ihTm:ident, $ihTy:ident, Option.bind,
    extCofSatIdBool, Sig.lookupM_id, Lvl.listLenEqM_id, Tm.lsubstFast,
    Tm.closedShiftFastM_id, peelAppsM_id, mkAppsM_id, betaSpineStepM_id,
    Tm.beqFast, Ty.beqFast, Cof.beqFast,
    Tm.dsubst1FastM_id, Tm.tsubst1FastM_id, Tm.tsubst2FastM_id, Tm.tsubst3FastM_id,
    s1RecFhcomReductFast, suspRecFhcomReductFast, coeSuspFhcomReductFast,
    truncRecFhcomReductFast, coeTruncFhcomReductFast, idRecIdInReductFast,
    idRecFhcomReductFast, coeIdIdInReductFast, coeIdFhcomReductFast,
    quotRecTruncReductFast, quotRecFhcomReductFast, coeQuotEqReductFast,
    coeQuotTruncReductFast, coeQuotFhcomReductFast, pushoutRecFhcomReductFast,
    coePushoutGlueReductFast, coePushoutFhcomReductFast, comUReductFast, comGlueReductFast,
    comPiReductFast, comSigmaReductFast, comSuspReductFast, comTruncReductFast,
    comIdReductFast, comQuotReductFast, comPushoutReductFast]
  repeat' (first
    | rfl
    | (simp only [Id.run_pure, $ihTy:ident, $ihTm:ident]; done)
    | split
    | simp_all [Lvl.listLenEqM_id, Tm.closedShiftFastM_id, Sig.lookupM_id, peelAppsM_id,
        mkAppsM_id, betaSpineStepM_id])))

set_option maxHeartbeats 1600000 in
/-- The `Id` run of the counted reducer equals `extWhnfTy`/`extWhnfTm` at every fuel. -/
theorem extWhnfM_id : (fuel : Nat) →
    (∀ (S : Sig) {d n : Nat} (A : Ty d n), Id.run (extWhnfTyM fuel S A) = extWhnfTy fuel S A) ∧
    (∀ (S : Sig) {d n : Nat} (t : Tm d n), Id.run (extWhnfTmM fuel S t) = extWhnfTm fuel S t)
  | 0 => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | fuel + 1 => by
      obtain ⟨ihTy, ihTm⟩ := extWhnfM_id fuel
      refine ⟨fun S d n A => ?_, fun S d n t => ?_⟩
      · cases A <;> simp only [extWhnfTyM, extWhnfTy, Id.run_bind, ihTm, Option.bind,
          extCofSatIdBool] <;>
        repeat' (first | rfl | (simp only [Id.run_pure, ihTy]; done) | split | simp_all)
      · cases t <;> (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
          (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›)
        case coeHit => cases ‹Ty (d + 1) n› <;> (try cases ‹TyUnOp›) <;> run_bridge_step ihTy ihTm
        all_goals run_bridge_step ihTy ihTm

theorem extWhnfTyM_id (fuel : Nat) (S : Sig) {d n : Nat} (A : Ty d n) :
    Id.run (extWhnfTyM fuel S A) = extWhnfTy fuel S A := (extWhnfM_id fuel).1 S A

theorem extWhnfTmM_id (fuel : Nat) (S : Sig) {d n : Nat} (t : Tm d n) :
    Id.run (extWhnfTmM fuel S t) = extWhnfTm fuel S t := (extWhnfM_id fuel).2 S t

/-- The `Id` run of `extNormTyAuxM` equals `extNormTyAux` at every fuel. -/
theorem extNormTyAuxM_id : (fuel : Nat) → (S : Sig) → {d n : Nat} → (A : Ty d n) →
    Id.run (extNormTyAuxM fuel S A) = extNormTyAux fuel S A
  | 0, _, _, _, _ => rfl
  | fuel + 1, S, _, _, A => by
      have ih : ∀ {d n : Nat} (B : Ty d n),
          Id.run (extNormTyAuxM fuel S B) = extNormTyAux fuel S B :=
        fun B => extNormTyAuxM_id fuel S B
      simp only [extNormTyAuxM, extNormTyAux, Id.run_bind, Ty.isF2SkeletonM_id, Option.bind]
      repeat' (first | rfl | split | simp_all [extWhnfTyM_id])

theorem extNormTyM_id (fuel : Nat) (S : Sig) {d n : Nat} (A : Ty d n) :
    Id.run (extNormTyM fuel S A) = extNormTy fuel S A := by
  simp only [extNormTyM, extNormTy, Id.run_bind, Ty.isF2SkeletonM_id]
  cases A.isF2Skeleton
  · exact extNormTyAuxM_id fuel S A
  · rfl

/-- What production runs is `extWhnfTm`. -/
theorem extWhnfTmFast_eq (fuel : Nat) (S : Sig) {d n : Nat} (t : Tm d n) :
    extWhnfTmFast fuel S t = extWhnfTm fuel S t := extWhnfTmM_id fuel S t

/-- What production runs is `extNormTy`. -/
theorem extNormTyFast_eq (fuel : Nat) (S : Sig) {d n : Nat} (A : Ty d n) :
    extNormTyFast fuel S A = extNormTy fuel S A := extNormTyM_id fuel S A

end Feijoa.Extract
