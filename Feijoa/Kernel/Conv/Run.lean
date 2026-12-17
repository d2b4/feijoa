import Feijoa.Kernel.Conv.HelpersRun
import Feijoa.Kernel.Conv.Source

/-!
# Conversion's `Id` run equals its definitions (`Feijoa.Kernel.Conv.Run`, issue #340)

Production runs the counted sources `convTyWithM`/`convTmWithM`/`convNeutWithM` in `Id` (`convTy`,
`convTm`, `convNeut`). The proofs in `Conv/{Sound,SoundTm,Mono,CodeComplete}.lean` reason about
the definitions `convTyWith`/`convTmWith`/`convNeutWith` of `Conv/Core.lean`. This module shows
that each step source runs to its step definition given callbacks that run to theirs, and, by
induction on fuel, that the runs equal the definitions at every fuel and input (`convWithM_id`,
`convTy_eq`, `convTm_eq`, `convNeut_eq`), so every theorem about the definitions holds of what
production runs. The helpers' `_id` theorems are in `Conv/HelpersRun.lean`.
-/

set_option linter.unusedSimpArgs false

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-- Split a term into its constructors, down to the operator enums. -/
local macro "cases_tm " t:term : tactic => `(tactic| (cases $t:term <;> (try cases ‹TmLeaf›) <;>
  (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;> (try cases ‹BinderKind›) <;>
  (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›)))

theorem convAndM_id (a : Id (CheckOutcome Bool)) (b : Unit → Id (CheckOutcome Bool)) :
    Id.run (convAndM a b) = convAnd (Id.run a) (fun u => Id.run (b u)) := by
  simp only [convAndM, convAnd, CheckOutcome.bindM_id]
  refine CheckOutcome.bind_congr_fun _ fun ok => ?_
  cases ok <;> rfl

theorem convBranchesM_id {α : Type} (f : α → Id (CheckOutcome Bool)) : (l : List α) →
    Id.run (convBranchesM l f) = convBranches l (fun x => Id.run (f x))
  | [] => rfl
  | x :: xs => by
      simp only [convBranchesM, convBranches, Id.run_bind, convAndM_id, convBranchesM_id f xs]

theorem convNeutResM_id {d n : Nat} (checks : Id (CheckOutcome Bool)) (T : Unit → Id (Ty d n)) :
    Id.run (convNeutResM checks T) =
      (Id.run checks).bind fun ok => if ok then .ok (some (Id.run (T ()))) else .ok none := by
  simp only [convNeutResM, CheckOutcome.bindM_id]
  refine CheckOutcome.bind_congr_fun _ fun ok => ?_
  cases ok <;> rfl

theorem convNeutMotiveM_id {d n : Nat} (checks : Id (CheckOutcome Bool)) (C : Ty d (n + 1))
    (t : Tm d n) :
    Id.run (convNeutMotiveM checks C t) =
      (Id.run checks).bind fun ok => if ok then .ok (some (C.tsubst1Fast t)) else .ok none := by
  simp only [convNeutMotiveM, convNeutResM_id, Ty.tsubst1FastM_id]

/-- Rewrite a step source's `Id` run by the `_id` theorems of its helpers and callbacks. -/
local macro "conv_run_simp" : tactic => `(tactic| simp only [Id.run_bind, Id.run_pure, CheckOutcome.bindM_id, whnfTyM_run, whnfTmM_run,
    Ty.beqM_id, Tm.beqM_id, Cof.beqM_id, convAndM_id, convBranchesM_id, faceSubstsM_run,
    Ctx.dsubstFastM_id, Ty.dsubstFastM_id, Tm.dsubstFastM_id, stripLazyHeadM_id, sameFastHeadM_id,
    unfoldConstHeadOnceM_id, entailsDecM_run, cofEqDecM_run, Lvl.eqDecM_id, Lvl.listEqDecM_id,
    lvlListLenEqM_id, Sig.lookupM_id, Ty.lsubstM_id, Ty.closedShiftFastM_id, Ctx.lookupFastM_id,
    Ty.tshiftFastM_id, Tm.tshiftFastM_id, Ty.dshiftFastM_id, Tm.dshiftFastM_id,
    FaceCtx.dshiftFastM_id, Ctx.dshiftFastM_id, Cof.dshiftFastM_id, Ty.tsubst1FastM_id,
    Ty.tsubst2FastM_id, Ty.dsubst1FastM_id, Tm.dsubst1FastM_id, Ty.tsubstFastM_id,
    Ty.listMotiveFastM_id, Tm.reflIdFastM_id, truncSqTyFastM_id, quotEqTyFastM_id,
    quotSetTyFastM_id, equivTyFastM_run, inferCodeLvlM_id, andM_id, boolAnd_eq,
    convNeutResM_id, convNeutMotiveM_id, evalNatLitM_id, hasLitArgM_id])

/-- Close a step bridge: rewrite, then split the matches of the source and the definition.
    `extra` names the callback theorems of the step. -/
local macro "conv_run_close" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| repeat' (first
  | with_reducible rfl
  | (conv_run_simp; done)
  | split
  | (exfalso; solve_by_elim (maxDepth := 8))
  | (refine CheckOutcome.bind_congr_fun _ fun _ => ?_)
  | simp_all [Id.run_bind, Id.run_pure, CheckOutcome.bindM_id, whnfTyM_run, whnfTmM_run,
    Ty.beqM_id, Tm.beqM_id, Cof.beqM_id, convAndM_id, convBranchesM_id, faceSubstsM_run,
    Ctx.dsubstFastM_id, Ty.dsubstFastM_id, Tm.dsubstFastM_id, stripLazyHeadM_id, sameFastHeadM_id,
    unfoldConstHeadOnceM_id, entailsDecM_run, cofEqDecM_run, Lvl.eqDecM_id, Lvl.listEqDecM_id,
    lvlListLenEqM_id, Sig.lookupM_id, Ty.lsubstM_id, Ty.closedShiftFastM_id, Ctx.lookupFastM_id,
    Ty.tshiftFastM_id, Tm.tshiftFastM_id, Ty.dshiftFastM_id, Tm.dshiftFastM_id,
    FaceCtx.dshiftFastM_id, Ctx.dshiftFastM_id, Cof.dshiftFastM_id, Ty.tsubst1FastM_id,
    Ty.tsubst2FastM_id, Ty.dsubst1FastM_id, Tm.dsubst1FastM_id, Ty.tsubstFastM_id,
    Ty.listMotiveFastM_id, Tm.reflIdFastM_id, truncSqTyFastM_id, quotEqTyFastM_id,
    quotSetTyFastM_id, equivTyFastM_run, inferCodeLvlM_id, andM_id, boolAnd_eq,
    convNeutResM_id, convNeutMotiveM_id, evalNatLitM_id, hasLitArgM_id, Fin.val_inj, $extra,*]))

theorem convNeutBoolM_id {cneutM : ConvNeutFnM Id} {cneut : ConvNeutFn}
    (hcneut : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutM Φ Γ t u) = cneut Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    Id.run (convNeutBoolM cneutM Φ Γ t u) = convNeutBool cneut Φ Γ t u := by
  simp only [convNeutBoolM, convNeutBool, CheckOutcome.bindM_id, hcneut]
  refine CheckOutcome.bind_congr_fun _ fun o => ?_
  cases o <;> rfl

theorem convTyDirectCoreM_id (fuel : Nat) (S : Sig)
    {ctyM : ConvTyFnM Id} {cty : ConvTyFn} {ctmM : ConvTmFnM Id} {ctm : ConvTmFn}
    {cneutM : ConvNeutFnM Id} {cneut : ConvNeutFn}
    (hcty : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n),
      Id.run (ctyM Φ Γ A B) = cty Φ Γ A B)
    (hctm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmM Φ Γ t u A) = ctm Φ Γ t u A)
    (hcneut : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutM Φ Γ t u) = cneut Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    Id.run (convTyDirectCoreM fuel S ctyM ctmM cneutM Φ Γ A B) =
      convTyDirectCore fuel S cty ctm cneut Φ Γ A B := by
  simp only [convTyDirectCoreM, convTyDirectCore, CheckOutcome.bindM_id, whnfTyM_run]
  refine CheckOutcome.bind_congr_fun _ fun A' => ?_
  refine CheckOutcome.bind_congr_fun _ fun B' => ?_
  simp only [Id.run_bind, Ty.beqM_id]
  by_cases h : A' = B'
  · simp [h]
  · simp only [h, decide_false, ↓reduceIte]
    cases A' <;> cases B' <;> (try cases ‹TyLeaf›) <;> (try cases ‹TyLeaf›) <;>
      (try cases ‹TyUnOp›) <;> (try cases ‹TyUnOp›) <;>
      (try cases ‹BinderKind›) <;> (try cases ‹BinderKind›) <;>
      simp only [hcty, hctm, convNeutBoolM_id hcneut, Id.run_bind, Id.run_pure, CheckOutcome.bindM_id, whnfTyM_run, whnfTmM_run,
    Ty.beqM_id, Tm.beqM_id, Cof.beqM_id, convAndM_id, convBranchesM_id, faceSubstsM_run,
    Ctx.dsubstFastM_id, Ty.dsubstFastM_id, Tm.dsubstFastM_id, stripLazyHeadM_id, sameFastHeadM_id,
    unfoldConstHeadOnceM_id, entailsDecM_run, cofEqDecM_run, Lvl.eqDecM_id, Lvl.listEqDecM_id,
    lvlListLenEqM_id, Sig.lookupM_id, Ty.lsubstM_id, Ty.closedShiftFastM_id, Ctx.lookupFastM_id,
    Ty.tshiftFastM_id, Tm.tshiftFastM_id, Ty.dshiftFastM_id, Tm.dshiftFastM_id,
    FaceCtx.dshiftFastM_id, Ctx.dshiftFastM_id, Cof.dshiftFastM_id, Ty.tsubst1FastM_id,
    Ty.tsubst2FastM_id, Ty.dsubst1FastM_id, Tm.dsubst1FastM_id, Ty.tsubstFastM_id,
    Ty.listMotiveFastM_id, Tm.reflIdFastM_id, truncSqTyFastM_id, quotEqTyFastM_id,
    quotSetTyFastM_id, equivTyFastM_run, inferCodeLvlM_id, andM_id, boolAnd_eq,
    convNeutResM_id, convNeutMotiveM_id, evalNatLitM_id, hasLitArgM_id] <;>
      conv_run_close [hcty, hctm, convNeutBoolM_id hcneut]

theorem convTyDirectM_id (tryFast : Bool) (fuel : Nat) (S : Sig)
    {ctyM ctyNFM : ConvTyFnM Id} {cty ctyNF : ConvTyFn}
    {ctmM ctmNFM : ConvTmFnM Id} {ctm ctmNF : ConvTmFn}
    {cneutM cneutNFM : ConvNeutFnM Id} {cneut cneutNF : ConvNeutFn}
    (h1 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n),
      Id.run (ctyM Φ Γ A B) = cty Φ Γ A B)
    (h2 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n),
      Id.run (ctyNFM Φ Γ A B) = ctyNF Φ Γ A B)
    (h3 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmM Φ Γ t u A) = ctm Φ Γ t u A)
    (h4 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmNFM Φ Γ t u A) = ctmNF Φ Γ t u A)
    (h5 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutM Φ Γ t u) = cneut Φ Γ t u)
    (h6 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutNFM Φ Γ t u) = cneutNF Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    Id.run (convTyDirectM tryFast fuel S ctyM ctyNFM ctmM ctmNFM cneutM cneutNFM Φ Γ A B) =
      convTyDirect tryFast fuel S cty ctyNF ctm ctmNF cneut cneutNF Φ Γ A B := by
  have hcore := convTyDirectCoreM_id fuel S h1 h3 h5 Φ Γ
  cases A <;> cases B <;> (try exact hcore _ _)
  case el.el a1 a2 =>
    simp only [convTyDirectM, convTyDirect, Id.run_bind, stripLazyHeadM_id, Tm.beqM_id]
    by_cases h : stripLazyHead Φ a1 = stripLazyHead Φ a2
    · simp [h]
    · simp only [h, decide_false, ↓reduceIte]
      cases tryFast
      · simp [hcore]
      · simp only [Bool.true_and, Id.run_bind, sameFastHeadM_id]
        cases sameFastHead (stripLazyHead Φ a1) (stripLazyHead Φ a2)
        · simp [hcore]
        · simp only [↓reduceIte, CheckOutcome.bindM_id, convNeutBoolM_id h5]
          refine CheckOutcome.bind_congr_fun _ fun ok => ?_
          cases ok <;> simp [convTyDirectCoreM_id fuel S h2 h4 h6]

theorem convTyStepM_id (tryFast : Bool) (fuel : Nat) (S : Sig)
    {ctyM ctyNFM : ConvTyFnM Id} {cty ctyNF : ConvTyFn}
    {ctmM ctmNFM : ConvTmFnM Id} {ctm ctmNF : ConvTmFn}
    {cneutM cneutNFM : ConvNeutFnM Id} {cneut cneutNF : ConvNeutFn}
    (h1 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n),
      Id.run (ctyM Φ Γ A B) = cty Φ Γ A B)
    (h2 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n),
      Id.run (ctyNFM Φ Γ A B) = ctyNF Φ Γ A B)
    (h3 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmM Φ Γ t u A) = ctm Φ Γ t u A)
    (h4 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmNFM Φ Γ t u A) = ctmNF Φ Γ t u A)
    (h5 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutM Φ Γ t u) = cneut Φ Γ t u)
    (h6 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutNFM Φ Γ t u) = cneutNF Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    Id.run (convTyStepM tryFast fuel S ctyM ctyNFM ctmM ctmNFM cneutM cneutNFM Φ Γ A B) =
      convTyStep tryFast fuel S cty ctyNF ctm ctmNF cneut cneutNF Φ Γ A B := by
  simp only [convTyStepM, convTyStep, Id.run_bind, Ty.beqM_id]
  by_cases h : A = B
  · simp [h]
  · simp only [h, decide_false, ↓reduceIte]
    cases Φ with
    | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact convTyDirectM_id tryFast fuel S h1 h2 h3 h4 h5 h6 _ Γ A B
    | cons φ Φ' =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, faceSubstsM_run,
          convBranchesM_id, Id.run_bind, Ctx.dsubstFastM_id, Ty.dsubstFastM_id, h1]

theorem convNeutCoeHitStepM_id
    {ctyM : ConvTyFnM Id} {cty : ConvTyFn} {ctmM : ConvTmFnM Id} {ctm : ConvTmFn}
    (hcty : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n),
      Id.run (ctyM Φ Γ A B) = cty Φ Γ A B)
    (hctm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmM Φ Γ t u A) = ctm Φ Γ t u A)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (H1 H2 : Ty (d + 1) n)
    (r1 r1' : Dim d) (b1 : Tm d n) (r2 r2' : Dim d) (b2 : Tm d n) :
    Id.run (convNeutCoeHitStepM ctyM ctmM Φ Γ H1 H2 r1 r1' b1 r2 r2' b2) =
      convNeutCoeHitStep cty ctm Φ Γ H1 H2 r1 r1' b1 r2 r2' b2 := by
  simp only [convNeutCoeHitStepM, convNeutCoeHitStep, Id.run_bind, entailsDecM_run]
  conv_run_close [hcty, hctm]

set_option maxHeartbeats 1000000 in
theorem convNeutStepM_id (fuel : Nat) (S : Sig)
    {ctyM : ConvTyFnM Id} {cty : ConvTyFn} {ctmM : ConvTmFnM Id} {ctm : ConvTmFn}
    {cneutM : ConvNeutFnM Id} {cneut : ConvNeutFn}
    (hcty : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n),
      Id.run (ctyM Φ Γ A B) = cty Φ Γ A B)
    (hctm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmM Φ Γ t u A) = ctm Φ Γ t u A)
    (hcneut : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutM Φ Γ t u) = cneut Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    Id.run (convNeutStepM fuel S ctyM ctmM cneutM Φ Γ t u) =
      convNeutStep fuel S cty ctm cneut Φ Γ t u := by
  cases_tm t <;> simp only [convNeutStepM, convNeutStep] <;>
    conv_run_close [hcty, hctm, hcneut, convNeutCoeHitStepM_id hcty hctm]

set_option maxHeartbeats 1000000 in
/-- `convTmCanonCoreM_id` at a universe, where the cases are many: split on the left term first. -/
private theorem convTmCanonCoreM_id_u (fuel : Nat) (S : Sig)
    {ctmM : ConvTmFnM Id} {ctm : ConvTmFn} {cneutM : ConvNeutFnM Id} {cneut : ConvNeutFn}
    (hctm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmM Φ Γ t u A) = ctm Φ Γ t u A)
    (hcneut : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutM Φ Γ t u) = cneut Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (l : Lvl) (t u : Tm d n) :
    Id.run (convTmCanonCoreM fuel S ctmM cneutM Φ Γ t u (.u l)) =
      convTmCanonCore fuel S ctm cneut Φ Γ t u (.u l) := by
  cases_tm t <;> simp only [convTmCanonCoreM, convTmCanonCore, convCode2M] <;>
    conv_run_close [hctm, hcneut, convNeutBoolM_id hcneut]

set_option maxHeartbeats 1000000 in
theorem convTmCanonCoreM_id (fuel : Nat) (S : Sig)
    {ctmM : ConvTmFnM Id} {ctm : ConvTmFn} {cneutM : ConvNeutFnM Id} {cneut : ConvNeutFn}
    (hctm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmM Φ Γ t u A) = ctm Φ Γ t u A)
    (hcneut : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutM Φ Γ t u) = cneut Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    Id.run (convTmCanonCoreM fuel S ctmM cneutM Φ Γ t u A) =
      convTmCanonCore fuel S ctm cneut Φ Γ t u A := by
  cases A <;> (try cases ‹TyLeaf›) <;> (try cases ‹TyUnOp›) <;> (try cases ‹BinderKind›)
  all_goals first
    | exact convTmCanonCoreM_id_u fuel S hctm hcneut Φ Γ _ t u
    | (simp only [convTmCanonCoreM, convTmCanonCore] <;>
        conv_run_close [hctm, hcneut, convNeutBoolM_id hcneut])

theorem convTmCanonM_id (fuel : Nat) (S : Sig)
    {ctmM : ConvTmFnM Id} {ctm : ConvTmFn} {cneutM : ConvNeutFnM Id} {cneut : ConvNeutFn}
    (hctm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmM Φ Γ t u A) = ctm Φ Γ t u A)
    (hcneut : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutM Φ Γ t u) = cneut Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    Id.run (convTmCanonM fuel S ctmM cneutM Φ Γ t u A) =
      convTmCanon fuel S ctm cneut Φ Γ t u A := by
  simp only [convTmCanonM, convTmCanon, Id.run_bind, Tm.beqM_id]
  by_cases h : t = u
  · simp [h]
  · simp only [h, decide_false, ↓reduceIte]
    conv_run_close [hctm, convTmCanonCoreM_id fuel S hctm hcneut]

theorem convTmLazyM_id (fuel : Nat) (S : Sig)
    {ctmM : ConvTmFnM Id} {ctm : ConvTmFn} {cneutM : ConvNeutFnM Id} {cneut : ConvNeutFn}
    (hctm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmM Φ Γ t u A) = ctm Φ Γ t u A)
    (hcneut : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutM Φ Γ t u) = cneut Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    Id.run (convTmLazyM fuel S ctmM cneutM Φ Γ t u A) =
      convTmLazy fuel S ctm cneut Φ Γ t u A := by
  simp only [convTmLazyM, convTmLazy, CheckOutcome.bindM_id, whnfTmM_run]
  refine CheckOutcome.bind_congr_fun _ fun t1 => ?_
  refine CheckOutcome.bind_congr_fun _ fun u1 => ?_
  simp only [Id.run_bind, Tm.beqM_id]
  by_cases h : t1 = u1
  · simp [h]
  · simp only [h, decide_false, ↓reduceIte, CheckOutcome.bindM_id, whnfTmM_run,
      convTmCanonM_id fuel S hctm hcneut]

theorem nat_beq_eq_ite (a b : Nat) : Nat.beq a b = if a = b then true else false := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, ↓reduceIte]
    exact Bool.eq_false_iff.mpr fun hb => h (Nat.beq_eq.mp hb)

theorem convNatLitM_id (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (k : Unit → Id (CheckOutcome Bool)) :
    Id.run (convNatLitM fuel S Φ Γ t u k) = convNatLit fuel S Φ Γ t u (fun x => Id.run (k x)) := by
  have hev : Id.run (convNatLitEvalM fuel S Φ Γ t u k) =
      (evalNatLit fuel S Φ Γ t).bind fun
        | some a =>
            (evalNatLit fuel S Φ Γ u).bind fun
              | some b => .ok (Nat.beq a b)
              | none => Id.run (k ())
        | none => Id.run (k ()) := by
    simp only [convNatLitEvalM, CheckOutcome.bindM_id, evalNatLitM_id]
    refine CheckOutcome.bind_congr_fun _ fun oa => ?_
    rcases oa with _ | a
    · rfl
    · simp only [CheckOutcome.bindM_id, evalNatLitM_id]
      refine CheckOutcome.bind_congr_fun _ fun ob => ?_
      rcases ob with _ | b
      · rfl
      · simp only [nat_beq_eq_ite]; rfl
  simp only [convNatLitM, convNatLit, Id.run_bind, hasLitArgM_id]
  cases hasLitArg t
  · simp only [Bool.false_or, Id.run_bind, hasLitArgM_id]
    cases hasLitArg u <;> first | rfl | (simp only [hev, Bool.false_eq_true, ↓reduceIte]; rfl)
  · simp only [Bool.true_or, ↓reduceIte, hev]; rfl

theorem convTmDirectCoreM_id (fuel : Nat) (S : Sig)
    {ctmM : ConvTmFnM Id} {ctm : ConvTmFn} {cneutM : ConvNeutFnM Id} {cneut : ConvNeutFn}
    (hctm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmM Φ Γ t u A) = ctm Φ Γ t u A)
    (hcneut : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutM Φ Γ t u) = cneut Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    Id.run (convTmDirectCoreM fuel S ctmM cneutM Φ Γ t u A) =
      convTmDirectCore fuel S ctm cneut Φ Γ t u A := by
  simp only [convTmDirectCoreM, convTmDirectCore, CheckOutcome.bindM_id, whnfTyM_run]
  refine CheckOutcome.bind_congr_fun _ fun A' => ?_
  cases A' <;> (try cases ‹TyLeaf›) <;> (try cases ‹TyUnOp›) <;> (try cases ‹BinderKind›) <;>
    simp only [convNatLitM_id, convTmLazyM_id fuel S hctm hcneut, convAndM_id, Id.run_bind,
      Id.run_pure, hctm, Tm.tshiftFastM_id, Tm.dshiftFastM_id, Ty.tsubst1FastM_id,
      FaceCtx.dshiftFastM_id, Ctx.dshiftFastM_id]

theorem convTmDirectM_id (tryFast : Bool) (fuel : Nat) (S : Sig)
    {ctmM ctmNFM : ConvTmFnM Id} {ctm ctmNF : ConvTmFn}
    {cneutM cneutNFM : ConvNeutFnM Id} {cneut cneutNF : ConvNeutFn}
    (h3 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmM Φ Γ t u A) = ctm Φ Γ t u A)
    (h4 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmNFM Φ Γ t u A) = ctmNF Φ Γ t u A)
    (h5 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutM Φ Γ t u) = cneut Φ Γ t u)
    (h6 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutNFM Φ Γ t u) = cneutNF Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    Id.run (convTmDirectM tryFast fuel S ctmM ctmNFM cneutM cneutNFM Φ Γ t u A) =
      convTmDirect tryFast fuel S ctm ctmNF cneut cneutNF Φ Γ t u A := by
  have hunf : ∀ t0 u0 : Tm d n, Id.run (convTmUnfoldM fuel S ctmM cneutM Φ Γ t0 u0 A) =
      match unfoldConstHeadOnce S t0, unfoldConstHeadOnce S u0 with
      | some (c1, t1), some (c2, u1) =>
          if c1 > c2 then ctm Φ Γ t1 u0 A
          else if c2 > c1 then ctm Φ Γ t0 u1 A
          else convTmDirectCore fuel S ctm cneut Φ Γ t0 u0 A
      | _, _ => convTmDirectCore fuel S ctm cneut Φ Γ t0 u0 A := by
    intro t0 u0
    simp only [convTmUnfoldM, Id.run_bind, unfoldConstHeadOnceM_id]
    rcases unfoldConstHeadOnce S t0 with _ | ⟨c1, t1⟩ <;>
      rcases unfoldConstHeadOnce S u0 with _ | ⟨c2, u1⟩ <;>
      simp only [convTmDirectCoreM_id fuel S h3 h5, h3] <;>
      (try split) <;> (try split) <;> simp_all [convTmDirectCoreM_id fuel S h3 h5]
  simp only [convTmDirectM, convTmDirect, Id.run_bind, stripLazyHeadM_id, Tm.beqM_id]
  by_cases h : stripLazyHead Φ t = stripLazyHead Φ u
  · simp [h]
  · simp only [h, decide_false, ↓reduceIte]
    cases tryFast
    · simp only [hunf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [Bool.true_and, Id.run_bind, sameFastHeadM_id]
      cases sameFastHead (stripLazyHead Φ t) (stripLazyHead Φ u)
      · simp only [hunf, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [↓reduceIte, CheckOutcome.bindM_id, convNeutBoolM_id h5]
        refine CheckOutcome.bind_congr_fun _ fun ok => ?_
        cases ok <;> simp [convTmDirectCoreM_id fuel S h4 h6]

theorem convTmStepM_id (tryFast : Bool) (fuel : Nat) (S : Sig)
    {ctmM ctmNFM : ConvTmFnM Id} {ctm ctmNF : ConvTmFn}
    {cneutM cneutNFM : ConvNeutFnM Id} {cneut cneutNF : ConvNeutFn}
    (h3 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmM Φ Γ t u A) = ctm Φ Γ t u A)
    (h4 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n),
      Id.run (ctmNFM Φ Γ t u A) = ctmNF Φ Γ t u A)
    (h5 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutM Φ Γ t u) = cneut Φ Γ t u)
    (h6 : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (cneutNFM Φ Γ t u) = cneutNF Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    Id.run (convTmStepM tryFast fuel S ctmM ctmNFM cneutM cneutNFM Φ Γ t u A) =
      convTmStep tryFast fuel S ctm ctmNF cneut cneutNF Φ Γ t u A := by
  simp only [convTmStepM, convTmStep, Id.run_bind, Tm.beqM_id]
  by_cases h : t = u
  · simp [h]
  · simp only [h, decide_false, ↓reduceIte]
    cases Φ with
    | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        exact convTmDirectM_id tryFast fuel S h3 h4 h5 h6 _ Γ t u A
    | cons φ Φ' =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, faceSubstsM_run,
          convBranchesM_id, Id.run_bind, Ctx.dsubstFastM_id, Ty.dsubstFastM_id, Tm.dsubstFastM_id, h3]

/-- The `Id` run of the counted conversion equals `convTyWith`/`convTmWith`/`convNeutWith` at every
    fuel. -/
theorem convWithM_id : (fuel : Nat) →
    (∀ (tf : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n),
      Id.run (convTyWithM tf fuel S Φ Γ A B) = convTyWith tf fuel S Φ Γ A B) ∧
    (∀ (tf : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n)
      (A : Ty d n), Id.run (convTmWithM tf fuel S Φ Γ t u A) = convTmWith tf fuel S Φ Γ t u A) ∧
    (∀ (tf : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n),
      Id.run (convNeutWithM tf fuel S Φ Γ t u) = convNeutWith tf fuel S Φ Γ t u)
  | 0 => ⟨fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  | fuel + 1 =>
      let ih := convWithM_id fuel
      ⟨fun tf S _ _ Φ Γ A B => by
          simp only [convTyWithM, convTyWith, Id.run_bind]
          exact convTyStepM_id tf fuel S (ih.1 tf S) (ih.1 false S) (ih.2.1 tf S) (ih.2.1 false S)
            (ih.2.2 tf S) (ih.2.2 false S) Φ Γ A B,
       fun tf S _ _ Φ Γ t u A => by
          simp only [convTmWithM, convTmWith, Id.run_bind]
          exact convTmStepM_id tf fuel S (ih.2.1 tf S) (ih.2.1 false S) (ih.2.2 tf S)
            (ih.2.2 false S) Φ Γ t u A,
       fun tf S _ _ Φ Γ t u => by
          simp only [convNeutWithM, convNeutWith, Id.run_bind]
          exact convNeutStepM_id fuel S (ih.1 tf S) (ih.2.1 tf S) (ih.2.2 tf S) Φ Γ t u⟩

/-- What production runs for type conversion is `convTyWith true`. -/
theorem convTy_eq (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    convTy fuel S Φ Γ A B = convTyWith true fuel S Φ Γ A B :=
  (convWithM_id fuel).1 true S Φ Γ A B

/-- What production runs for term conversion is `convTmWith true`. -/
theorem convTm_eq (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (A : Ty d n) : convTm fuel S Φ Γ t u A = convTmWith true fuel S Φ Γ t u A :=
  (convWithM_id fuel).2.1 true S Φ Γ t u A

/-- What production runs for neutral comparison is `convNeutWith true`. -/
theorem convNeut_eq (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) : convNeut fuel S Φ Γ t u = convNeutWith true fuel S Φ Γ t u :=
  (convWithM_id fuel).2.2 true S Φ Γ t u

end Feijoa.Kernel
