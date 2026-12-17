import Feijoa.Kernel.Eval.Source

/-!
# The kernel reducer's `Id` run equals its definitions (`Feijoa.Kernel.Eval.Run`, issue #327)

Production runs the counted sources `whnfTyM`/`whnfTmM` in `Id` (`whnfTyFast`, `whnfTmFast`). The
proofs in `Eval/Sound.lean`, `Eval/Mono.lean` and the bridges reason about the definitions
`whnfTy`/`whnfTm` of `Eval/Base.lean`. This module shows, by induction on fuel, that the two agree
at every fuel and input (`whnfTyFast_eq`, `whnfTmFast_eq`), so every theorem about the definitions
holds of what production runs. Each step rewrites the counted helpers by their own `_id`
theorems.
-/

namespace Feijoa.Syntax

theorem FaceCtx.dshiftFastM_id {d : Nat} : (Φ : FaceCtx d) →
    Id.run (FaceCtx.dshiftFastM Φ) = FaceCtx.dshiftFast Φ
  | [] => rfl
  | a :: Φ => by
      simp only [FaceCtx.dshiftFastM, FaceCtx.dshiftFast, Id.run_bind, Cof.dshiftFastM_id,
        FaceCtx.dshiftFastM_id Φ]
      rfl

theorem Ctx.dshiftFastM_id {d : Nat} : {n : Nat} → (Γ : Ctx d n) →
    Id.run (Ctx.dshiftFastM Γ) = Ctx.dshiftFast Γ
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
      simp only [Ctx.dshiftFastM, Ctx.dshiftFast, Id.run_bind, Ctx.dshiftFastM_id Γ,
        Ty.dshiftFastM_id]
      rfl

theorem Ctx.lookupFastAuxM_id {d n : Nat} : ∀ {j : Nat} (shift : Nat) (hm : j + shift = n)
    (Γ : Ctx d j) (k : Nat) (hk : k < j),
    Id.run (Ctx.lookupFastAuxM shift hm Γ k hk) = Γ.lookupFastAux shift hm k hk
  | _ + 1, _, _, .snoc _ _, 0, _ => rfl
  | _ + 1, shift, hm, .snoc Γ _, k + 1, hk => by
      simp only [Ctx.lookupFastAuxM, Ctx.lookupFastAux, Id.run_bind]
      exact Ctx.lookupFastAuxM_id (shift + 1) _ Γ k _

theorem Ctx.lookupFastM_id {d n : Nat} (Γ : Ctx d n) (x : Fin n) :
    Id.run (Γ.lookupFastM x) = Γ.lookupFast x :=
  Ctx.lookupFastAuxM_id 0 _ Γ x.val x.isLt

theorem Ty.closedShiftFastM_id {d n : Nat} (A : Ty 0 0) :
    Id.run (A.closedShiftFastM (d := d) (n := n)) = A.closedShiftFast := by
  cases d <;> cases n <;> rfl

theorem Ty.tsubst1FastM_id {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) :
    Id.run (A.tsubst1FastM u) = A.tsubst1Fast u := rfl
theorem Ty.tsubst2FastM_id {d n : Nat} (A : Ty d (n + 2)) (u1 u0 : Tm d n) :
    Id.run (A.tsubst2FastM u1 u0) = A.tsubst2Fast u1 u0 := rfl
theorem Ty.dsubst1FastM_id {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) :
    Id.run (A.dsubst1FastM r) = A.dsubst1Fast r := rfl

end Feijoa.Syntax

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

theorem CheckOutcome.bindM_id {α β : Type} (x : Id (CheckOutcome α))
    (f : α → Id (CheckOutcome β)) :
    Id.run (CheckOutcome.bindM x f) = (Id.run x).bind (fun a => Id.run (f a)) := by
  cases x <;> rfl

theorem lvlListLenEqM_id : (ls : List Lvl) → (k : Nat) →
    Id.run (lvlListLenEqM ls k) = decide (ls.length = k)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => by
      simp only [lvlListLenEqM, List.length_cons, Nat.add_right_cancel_iff]
      exact lvlListLenEqM_id rest k

theorem tyDown0M_id {d n : Nat} (A : Ty (d + 1) n) : Id.run (tyDown0M A) = tyDown0 A := by
  simp only [tyDown0M, tyDown0, Id.run_bind, Ty.dsubst1FastM_id, Ty.dshiftFastM_id]
  rw [Ty.beqM_id]
  by_cases h : (A.dsubst1Fast .zero).dshiftFast = A <;> simp [h]

theorem decodeIfF3TyM_id {d n : Nat} {wM : Ty d n → Id (CheckOutcome (Ty d n))}
    {w : Ty d n → CheckOutcome (Ty d n)} (hw : ∀ A, Id.run (wM A) = w A) (A : Ty d n) :
    Id.run (decodeIfF3TyM wM A) = decodeIfF3Ty w A := by
  cases A <;> (try cases ‹TyLeaf›) <;> (try cases ‹TyUnOp›) <;> (try cases ‹BinderKind›) <;>
    simp only [decodeIfF3TyM, decodeIfF3Ty, Id.run_bind, hw] <;> rfl

theorem synthNeutralTyWithM_id {d n : Nat} (t : Tm d n) :
    ∀ {wM : Ty d n → Id (CheckOutcome (Ty d n))} {w : Ty d n → CheckOutcome (Ty d n)},
      (∀ A, Id.run (wM A) = w A) → ∀ (S : Sig) (Γ : Ctx d n),
      Id.run (synthNeutralTyWithM wM S Γ t) = synthNeutralTyWith w S Γ t := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | (intro wM w hw S Γ
       (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
         (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [synthNeutralTyWithM, synthNeutralTyWith, Id.run_bind, CheckOutcome.bindM,
         CheckOutcome.bind, Ctx.lookupFastM_id, Sig.lookupM_id, Ty.tsubst1FastM_id,
         Ty.dsubst1FastM_id,
         Option.bind] <;>
       repeat' (first | rfl | split | simp_all [decodeIfF3TyM_id hw, lvlListLenEqM_id,
         Ty.lsubstM_id, Ty.closedShiftFastM_id]))


/-- One step of the bridge: unfold the source and the definition at one constructor, and rewrite
    the recursive calls and the counted helpers by their `_id` theorems. -/
local macro "run_bridge_step" ihTy:ident ihTm:ident ihT:ident hsyn:ident hdec:ident : tactic => `(tactic| (
  simp only [whnfTmM, whnfTm, Id.run_bind, CheckOutcome.bindM, CheckOutcome.bind,
    $ihTm:ident, $ihT:ident, $ihTy:ident, $hsyn:ident, $hdec:ident, entailsDec,
    Sig.lookupM_id, lvlListLenEqM_id, Tm.lsubstM_id, Tm.closedShiftFastM_id,
    peelAppsM_id, mkAppsM_id, betaSpineStepM_id,
    Cof.beqM_id, Ty.beqM_id, Tm.beqM_id, tyDown0M_id,
    Cof.dshiftFastM_id, Ty.dshiftFastM_id, FaceCtx.dshiftFastM_id, Ctx.dshiftFastM_id,
    Tm.dsubst1FastM_id, Tm.tsubst1FastM_id, Tm.tsubst2FastM_id, Tm.tsubst3FastM_id,
    comPathPReductFastM_id,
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
    | (simp only [Id.run_pure, $ihTy:ident, $ihTm:ident, $ihT:ident]; done)
    | split
    | (exfalso; solve_by_elim (maxDepth := 16))
    | (subst_vars; simp_all [lvlListLenEqM_id, Tm.closedShiftFastM_id, Sig.lookupM_id, peelAppsM_id,
        mkAppsM_id, betaSpineStepM_id, Cof.beqM_id, Ty.beqM_id, Tm.beqM_id, tyDown0M_id,
        Tm.lsubstM_id, CheckOutcome.bind])
    | simp_all [lvlListLenEqM_id, Tm.closedShiftFastM_id, Sig.lookupM_id, peelAppsM_id,
        mkAppsM_id, betaSpineStepM_id, Cof.beqM_id, Ty.beqM_id, Tm.beqM_id, tyDown0M_id,
        Tm.lsubstM_id, CheckOutcome.bind])))

/-- `run_bridge_step` for `com` and `fhcom`, whose nested branches are deep: a `match` branch of the
    source is a `do` block that only `split` exposes under `Id.run`, so the rewrites run again on
    every goal before the next `split`. -/
local macro "run_bridge_step_kan" ihTy:ident ihTm:ident ihT:ident hsyn:ident hdec:ident : tactic => `(tactic| (
  simp only [whnfTmM, whnfTm, Id.run_bind, CheckOutcome.bindM, CheckOutcome.bind,
    $ihTm:ident, $ihT:ident, $ihTy:ident, $hsyn:ident, $hdec:ident, entailsDec,
    Sig.lookupM_id, lvlListLenEqM_id, Tm.lsubstM_id, Tm.closedShiftFastM_id,
    peelAppsM_id, mkAppsM_id, betaSpineStepM_id,
    Cof.beqM_id, Ty.beqM_id, Tm.beqM_id, tyDown0M_id,
    Cof.dshiftFastM_id, Ty.dshiftFastM_id, FaceCtx.dshiftFastM_id, Ctx.dshiftFastM_id,
    Tm.dsubst1FastM_id, Tm.tsubst1FastM_id, Tm.tsubst2FastM_id, Tm.tsubst3FastM_id,
    comPathPReductFastM_id,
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
    | (simp only [Id.run_pure, $ihTy:ident, $ihTm:ident, $ihT:ident]; done)
    | simp only [Id.run_pure, Id.run_bind, CheckOutcome.bindM, CheckOutcome.bind,
    $ihTm:ident, $ihT:ident, $ihTy:ident, $hsyn:ident, $hdec:ident, entailsDec,
    Sig.lookupM_id, lvlListLenEqM_id, Tm.lsubstM_id, Tm.closedShiftFastM_id,
    peelAppsM_id, mkAppsM_id, betaSpineStepM_id,
    Cof.beqM_id, Ty.beqM_id, Tm.beqM_id, tyDown0M_id,
    Cof.dshiftFastM_id, Ty.dshiftFastM_id, FaceCtx.dshiftFastM_id, Ctx.dshiftFastM_id,
    Tm.dsubst1FastM_id, Tm.tsubst1FastM_id, Tm.tsubst2FastM_id, Tm.tsubst3FastM_id,
    comPathPReductFastM_id,
    s1RecFhcomReductFast, suspRecFhcomReductFast, coeSuspFhcomReductFast,
    truncRecFhcomReductFast, coeTruncFhcomReductFast, idRecIdInReductFast,
    idRecFhcomReductFast, coeIdIdInReductFast, coeIdFhcomReductFast,
    quotRecTruncReductFast, quotRecFhcomReductFast, coeQuotEqReductFast,
    coeQuotTruncReductFast, coeQuotFhcomReductFast, pushoutRecFhcomReductFast,
    coePushoutGlueReductFast, coePushoutFhcomReductFast, comUReductFast, comGlueReductFast,
    comPiReductFast, comSigmaReductFast, comSuspReductFast, comTruncReductFast,
    comIdReductFast, comQuotReductFast, comPushoutReductFast]
    | split
    | simp_all [Id.run_bind, CheckOutcome.bindM, CheckOutcome.bind,
    $ihTm:ident, $ihT:ident, $ihTy:ident, $hsyn:ident, $hdec:ident, entailsDec,
    Sig.lookupM_id, lvlListLenEqM_id, Tm.lsubstM_id, Tm.closedShiftFastM_id,
    peelAppsM_id, mkAppsM_id, betaSpineStepM_id,
    Cof.beqM_id, Ty.beqM_id, Tm.beqM_id, tyDown0M_id,
    Cof.dshiftFastM_id, Ty.dshiftFastM_id, FaceCtx.dshiftFastM_id, Ctx.dshiftFastM_id,
    Tm.dsubst1FastM_id, Tm.tsubst1FastM_id, Tm.tsubst2FastM_id, Tm.tsubst3FastM_id,
    comPathPReductFastM_id,
    s1RecFhcomReductFast, suspRecFhcomReductFast, coeSuspFhcomReductFast,
    truncRecFhcomReductFast, coeTruncFhcomReductFast, idRecIdInReductFast,
    idRecFhcomReductFast, coeIdIdInReductFast, coeIdFhcomReductFast,
    quotRecTruncReductFast, quotRecFhcomReductFast, coeQuotEqReductFast,
    coeQuotTruncReductFast, coeQuotFhcomReductFast, pushoutRecFhcomReductFast,
    coePushoutGlueReductFast, coePushoutFhcomReductFast, comUReductFast, comGlueReductFast,
    comPiReductFast, comSigmaReductFast, comSuspReductFast, comTruncReductFast,
    comIdReductFast, comQuotReductFast, comPushoutReductFast])))

/-! The bridge's step at fuel `fuel + 1`, given the claim at `fuel`. The `com` and `fhcom` cases
are separate theorems, which Lean elaborates in parallel with the rest. -/

set_option maxHeartbeats 4000000 in
private theorem whnfTmM_step_com (fuel : Nat)
    (ihTy : ∀ (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      Id.run (whnfTyM fuel S Φ Γ A) = whnfTy fuel S Φ Γ A)
    (ihTm : ∀ (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      Id.run (whnfTmM fuel u S Φ Γ t) = whnfTm fuel u S Φ Γ t)
    (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    Id.run (whnfTmM (fuel + 1) u S Φ Γ (.com A r r' φ t b)) =
      whnfTm (fuel + 1) u S Φ Γ (.com A r r' φ t b) := by
  have hsyn : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      Id.run (synthNeutralTyWithM (whnfTyM fuel S Φ Γ) S Γ t) =
        synthNeutralTyWith (whnfTy fuel S Φ Γ) S Γ t :=
    fun Φ Γ t => synthNeutralTyWithM_id t (ihTy S Φ Γ) S Γ
  have hdec : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      Id.run (decodeIfF3TyM (whnfTyM fuel S Φ Γ) A) = decodeIfF3Ty (whnfTy fuel S Φ Γ) A :=
    fun Φ Γ A => decodeIfF3TyM_id (ihTy S Φ Γ) A
  have ihU := ihTm u
  have ihT := ihTm true
  clear ihTm
  run_bridge_step_kan ihTy ihU ihT hsyn hdec

set_option maxHeartbeats 4000000 in
private theorem whnfTmM_step_fhcom (fuel : Nat)
    (ihTy : ∀ (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      Id.run (whnfTyM fuel S Φ Γ A) = whnfTy fuel S Φ Γ A)
    (ihTm : ∀ (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      Id.run (whnfTmM fuel u S Φ Γ t) = whnfTm fuel u S Φ Γ t)
    (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    Id.run (whnfTmM (fuel + 1) u S Φ Γ (.fhcom A r r' φ t b)) =
      whnfTm (fuel + 1) u S Φ Γ (.fhcom A r r' φ t b) := by
  have hsyn : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      Id.run (synthNeutralTyWithM (whnfTyM fuel S Φ Γ) S Γ t) =
        synthNeutralTyWith (whnfTy fuel S Φ Γ) S Γ t :=
    fun Φ Γ t => synthNeutralTyWithM_id t (ihTy S Φ Γ) S Γ
  have hdec : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      Id.run (decodeIfF3TyM (whnfTyM fuel S Φ Γ) A) = decodeIfF3Ty (whnfTy fuel S Φ Γ) A :=
    fun Φ Γ A => decodeIfF3TyM_id (ihTy S Φ Γ) A
  have ihU := ihTm u
  have ihT := ihTm true
  clear ihTm
  run_bridge_step_kan ihTy ihU ihT hsyn hdec

set_option maxHeartbeats 4000000 in
private theorem whnfTmM_step (fuel : Nat)
    (ihTy : ∀ (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      Id.run (whnfTyM fuel S Φ Γ A) = whnfTy fuel S Φ Γ A)
    (ihTm : ∀ (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      Id.run (whnfTmM fuel u S Φ Γ t) = whnfTm fuel u S Φ Γ t)
    (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    Id.run (whnfTmM (fuel + 1) u S Φ Γ t) = whnfTm (fuel + 1) u S Φ Γ t := by
  have hsyn : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      Id.run (synthNeutralTyWithM (whnfTyM fuel S Φ Γ) S Γ t) =
        synthNeutralTyWith (whnfTy fuel S Φ Γ) S Γ t :=
    fun Φ Γ t => synthNeutralTyWithM_id t (ihTy S Φ Γ) S Γ
  have hdec : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      Id.run (decodeIfF3TyM (whnfTyM fuel S Φ Γ) A) = decodeIfF3Ty (whnfTy fuel S Φ Γ) A :=
    fun Φ Γ A => decodeIfF3TyM_id (ihTy S Φ Γ) A
  have ihU := ihTm u
  have ihT := ihTm true
  cases t <;> (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
    (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›)
  case com => exact whnfTmM_step_com fuel ihTy (fun u => ihTm u) u S Φ Γ _ _ _ _ _ _
  case fhcom => exact whnfTmM_step_fhcom fuel ihTy (fun u => ihTm u) u S Φ Γ _ _ _ _ _ _
  case coeHit => cases ‹Ty (d + 1) n› <;> (try cases ‹TyUnOp›) <;> run_bridge_step ihTy ihU ihT hsyn hdec
  all_goals run_bridge_step ihTy ihU ihT hsyn hdec

private theorem whnfTyM_step (fuel : Nat)
    (ihTy : ∀ (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      Id.run (whnfTyM fuel S Φ Γ A) = whnfTy fuel S Φ Γ A)
    (ihTm : ∀ (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      Id.run (whnfTmM fuel u S Φ Γ t) = whnfTm fuel u S Φ Γ t)
    (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    Id.run (whnfTyM (fuel + 1) S Φ Γ A) = whnfTy (fuel + 1) S Φ Γ A := by
  cases A <;> (try cases ‹TyLeaf›) <;> (try cases ‹TyUnOp›) <;> (try cases ‹BinderKind›)
  case el a =>
    simp only [whnfTyM, whnfTy, Id.run_bind, CheckOutcome.bindM, CheckOutcome.bind, ihTm]
    cases whnfTm fuel true S Φ Γ a with
    | ok a' =>
        cases a' <;> (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;>
          (try cases ‹TmBinOp›) <;> (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;>
          (try cases ‹TmTriDim1Op›) <;> first | rfl | exact ihTy S Φ Γ _
    | error _ => rfl
    | outOfFuel _ => rfl
  case glue φ T e B =>
    simp only [whnfTyM, whnfTy, Id.run_bind, entailsDec]
    split
    · next h => simp only [h, ↓reduceIte]; exact ihTy S Φ Γ T
    · next h => simp only [h, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
  all_goals rfl

/-- The `Id` run of the counted kernel reducer equals `whnfTy`/`whnfTm` at every fuel. -/
theorem whnfM_id : (fuel : Nat) →
    (∀ (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      Id.run (whnfTyM fuel S Φ Γ A) = whnfTy fuel S Φ Γ A) ∧
    (∀ (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      Id.run (whnfTmM fuel u S Φ Γ t) = whnfTm fuel u S Φ Γ t)
  | 0 => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  | fuel + 1 =>
      let ih := whnfM_id fuel
      ⟨fun S _ _ Φ Γ A => whnfTyM_step fuel ih.1 ih.2 S Φ Γ A,
       fun u S _ _ Φ Γ t => whnfTmM_step fuel ih.1 ih.2 u S Φ Γ t⟩

theorem whnfTyM_id (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    Id.run (whnfTyM fuel S Φ Γ A) = whnfTy fuel S Φ Γ A := (whnfM_id fuel).1 S Φ Γ A

theorem whnfTmM_id (fuel : Nat) (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) : Id.run (whnfTmM fuel u S Φ Γ t) = whnfTm fuel u S Φ Γ t :=
  (whnfM_id fuel).2 u S Φ Γ t

/-- What production runs is `whnfTy`. -/
theorem whnfTyFast_eq (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) : whnfTyFast fuel S Φ Γ A = whnfTy fuel S Φ Γ A := whnfTyM_id fuel S Φ Γ A

/-- What production runs is `whnfTm`. -/
theorem whnfTmFast_eq (fuel : Nat) (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d)
    (Γ : Ctx d n) (t : Tm d n) : whnfTmFast fuel u S Φ Γ t = whnfTm fuel u S Φ Γ t :=
  whnfTmM_id fuel u S Φ Γ t

end Feijoa.Kernel
