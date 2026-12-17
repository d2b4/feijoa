import Feijoa.Kernel.Conv.Helpers
import Feijoa.Kernel.Conv.Core
import Feijoa.Kernel.Eval.Run
import Feijoa.Rules.CofDec.Sound

/-!
# Conversion's helpers run to their definitions (`Feijoa.Kernel.Conv.HelpersRun`, issue #340)

Each helper source of `Conv/Helpers.lean` run in `Id` equals the definition the proofs reason about
(the `_id` theorems below), so `Conv/Run.lean` can rewrite the step sources by them.
-/

set_option linter.unusedSimpArgs false

namespace Feijoa.Syntax

open Feijoa.Rules

theorem Lvl.natMax_eq (a b : Nat) : Lvl.natMax a b = max a b := by
  simp only [Lvl.natMax, Nat.max_def]

theorem Lvl.varsSuccM_id : (vs : List (Nat × Nat)) →
    Id.run (Lvl.varsSuccM vs) = vs.map fun ik => (ik.1, ik.2 + 1)
  | [] => rfl
  | ik :: rest => by
      simp only [Lvl.varsSuccM, Id.run_bind, Lvl.varsSuccM_id rest, List.map_cons]; rfl

theorem Lvl.nfM_id : (l : Lvl) → Id.run (Lvl.nfM l) = l.nf
  | .zero => rfl
  | .succ l => by
      simp only [Lvl.nfM, Lvl.nf, Id.run_bind, Lvl.nfM_id l, Lvl.varsSuccM_id]; rfl
  | .lmax a b => by
      simp only [Lvl.nfM, Lvl.nf, Id.run_bind, Lvl.nfM_id a, Lvl.nfM_id b, listAppendM_id,
        Lvl.natMax_eq]; rfl
  | .lvar _ => rfl

theorem Lvl.floorVarsM_id : (vs : List (Nat × Nat)) → Id.run (Lvl.floorVarsM vs) = Lvl.floorVars vs
  | [] => rfl
  | (_, k) :: rest => by
      simp only [Lvl.floorVarsM, Lvl.floorVars, Id.run_bind, Lvl.floorVarsM_id rest,
        Lvl.natMax_eq]; rfl

theorem Lvl.varLe_eq (ik jm : Nat × Nat) :
    Lvl.varLe ik jm = (Nat.beq ik.1 jm.1 && Nat.ble ik.2 jm.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Lvl.varLe, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
  by_cases h1 : ik.1 = jm.1 <;> by_cases h2 : ik.2 ≤ jm.2 <;> simp [h1, h2]

/-- `leDec`'s variable check as a function of its two variable lists. -/
theorem Lvl.leDec_vars_eq (xs ys : List (Nat × Nat)) :
    (xs.all fun ik => ys.any fun jm => Lvl.varLe ik jm) =
      (xs.all fun ik => ys.any fun jm => Nat.beq ik.1 jm.1 && Nat.ble ik.2 jm.2) := by
  congr 1; funext ik; congr 1; funext jm; exact Lvl.varLe_eq ik jm

theorem Lvl.leDecM_id (a b : Lvl) : Id.run (Lvl.leDecM a b) = Lvl.leDec a b := by
  simp only [Lvl.leDecM, Lvl.leDec, Id.run_bind, Lvl.nfM_id, Lvl.floorVarsM_id, Lvl.natMax_eq]
  split
  · next h =>
      rw [listAllM_id, Nat.ble_eq_true_of_le h, Bool.true_and]
      simp only [listAnyM_id, Id.run_pure]
      exact Lvl.leDec_vars_eq _ _
  · next h =>
      cases hb : Nat.ble a.nf.1 (max b.nf.1 (Lvl.floorVars b.nf.2))
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem Lvl.eqDecM_id (a b : Lvl) : Id.run (Lvl.eqDecM a b) = Lvl.eqDec a b := by
  simp only [Lvl.eqDecM, Lvl.eqDec, Id.run_bind, Lvl.leDecM_id]
  cases Lvl.leDec a b <;> simp [Lvl.leDecM_id]

theorem Lvl.listEqDecM_id : (us vs : List Lvl) → Id.run (Lvl.listEqDecM us vs) = Lvl.listEqDec us vs
  | [], [] => rfl
  | a :: as, b :: bs => by
      simp only [Lvl.listEqDecM, Lvl.listEqDec, Id.run_bind, Lvl.eqDecM_id]
      cases Lvl.eqDec a b <;> simp [Lvl.listEqDecM_id as bs]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

theorem Ctx.dsubstFastM_id {k d : Nat} (s : FastDSub k d) : {n : Nat} → (Γ : Ctx d n) →
    Id.run (Ctx.dsubstFastM s Γ) = Γ.dsubstFast s
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
      simp only [Ctx.dsubstFastM, Ctx.dsubstFast, Id.run_bind, Ctx.dsubstFastM_id s Γ,
        Ty.dsubstFastM_id]; rfl

theorem Ty.listMotiveFastM_id {d n : Nat} (A : Ty d (n + 1)) :
    Id.run A.listMotiveFastM = A.listMotiveFast := rfl

theorem Tm.reflIdFastM_id {d n : Nat} (a : Tm d n) : Id.run a.reflIdFastM = a.reflIdFast := rfl

theorem truncSqTyFastM_id {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) :
    Id.run (truncSqTyFastM A C) = truncSqTyFast A C := by
  simp only [truncSqTyFastM, truncSqTyFast, Id.run_bind, Id.run_pure, Ty.tshiftFastM_id,
    Ty.dshiftFastM_id, Ty.tsubstFastM_id]
  rfl

theorem quotEqTyFastM_id {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1))
    (f : Tm d (n + 1)) : Id.run (quotEqTyFastM A R C f) = quotEqTyFast A R C f := by
  simp only [quotEqTyFastM, quotEqTyFast, Id.run_bind, Id.run_pure, Ty.tshiftFastM_id,
    Ty.dshiftFastM_id, Ty.tsubstFastM_id, Tm.tsubstFastM_id]

theorem quotSetTyFastM_id {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) :
    Id.run (quotSetTyFastM A R C) = quotSetTyFast A R C := by
  simp only [quotSetTyFastM, quotSetTyFast, Id.run_bind, Id.run_pure, Ty.tshiftFastM_id,
    Ty.dshiftFastM_id, Ty.tsubstFastM_id]
  rfl

end Feijoa.Syntax

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-- Split a term into its constructors, down to the operator enums. -/
local macro "cases_tm " t:term : tactic => `(tactic| (cases $t:term <;> (try cases ‹TmLeaf›) <;>
  (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;> (try cases ‹BinderKind›) <;>
  (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›)))

theorem whnfTyM_run (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    Id.run (whnfTyM fuel S Φ Γ A) = whnfTyFast fuel S Φ Γ A := rfl

theorem whnfTmM_run (fuel : Nat) (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) : Id.run (whnfTmM fuel u S Φ Γ t) = whnfTmFast fuel u S Φ Γ t := rfl

theorem entailsDecM_run (d : Nat) (Φ : FaceCtx d) (a : Cof d) :
    Id.run (entailsDecM d Φ a) = entailsDec d Φ a := rfl

theorem cofEqDecM_run (d : Nat) (Φ : FaceCtx d) (a b : Cof d) :
    Id.run (cofEqDecM d Φ a b) = cofEqDec d Φ a b := rfl

theorem faceSubstsM_run (d : Nat) (Φ : FaceCtx d) : Id.run (faceSubstsM d Φ) = faceSubsts d Φ := rfl

theorem equivTyFastM_run {d n : Nat} (A B : Ty d n) : Id.run (equivTyFastM A B) = equivTyFast A B :=
  rfl

theorem CheckOutcome.bind_congr_fun {α β : Type} (o : CheckOutcome α) {f g : α → CheckOutcome β}
    (h : ∀ a, f a = g a) : o.bind f = o.bind g := by
  rw [funext h]

theorem andM_id (a : Id Bool) (b : Unit → Id Bool) :
    Id.run (andM a b) = (Id.run a && Id.run (b ())) := by
  show (match Id.run a with | true => Id.run (b ()) | false => false) = _
  cases Id.run a <;> rfl

theorem boolAnd_eq (a b : Bool) : boolAnd a b = (a && b) := by cases a <;> rfl

theorem hasLitArgM_id {d n : Nat} (t : Tm d n) : Id.run (hasLitArgM t) = hasLitArg t := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | ((try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [hasLitArgM, hasLitArg, Id.run_bind] <;>
       simp_all <;> (try rfl) <;> split <;> simp_all)

theorem peelSuccM_id {d n : Nat} (t : Tm d n) :
    ∀ j, Id.run (peelSuccM j t) = peelSucc j t := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | (intro j
       (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [peelSuccM, peelSucc, Id.run_bind] <;> simp_all)

theorem litAddF_eq (j : Nat) (o : LitResult) : litAddF j o = litAdd j o := by
  rcases o with (_ | ⟨_, _⟩) | _ | _ <;> rfl

theorem litFstF_eq (o : LitResult) : litFstF o = o.map (Option.map Prod.fst) := by
  rcases o with (_ | ⟨_, _⟩) | _ | _ <;> rfl

theorem litIterM_id {d n : Nat} {evM : Nat → Tm d n → Id LitResult} {ev : Nat → Tm d n → LitResult}
    (hev : ∀ b t, Id.run (evM b t) = ev b t) (s : Tm d (n + 2)) :
    ∀ k i r b, Id.run (litIterM evM s k i r b) = litIter ev s k i r b
  | 0, _, _, _ => rfl
  | _ + 1, _, _, 0 => rfl
  | k + 1, i, r, b + 1 => by
      simp only [litIterM, litIter, Id.run_bind, Tm.tsubst2FastM_id, hev]
      rcases ev b (s.tsubst2Fast (.natLit i) (.natLit r)) with (_ | ⟨_, _⟩) | _ | _
      · rfl
      · exact litIterM_id hev s k (i + 1) _ _
      · rfl
      · rfl

theorem litRecIterM_id {d n : Nat} {evM : Nat → Tm d n → Id LitResult}
    {ev : Nat → Tm d n → LitResult} (hev : ∀ b t, Id.run (evM b t) = ev b t) (z : Tm d n)
    (s : Tm d (n + 2)) (cnt b : Nat) :
    Id.run (litRecIterM evM z s cnt b) = litRecIter ev z s cnt b := by
  simp only [litRecIterM, litRecIter, Id.run_bind, CheckOutcome.bindM_id, hev]
  rcases ev b z with (_ | ⟨_, _⟩) | _ | _ <;> simp [CheckOutcome.bind, litIterM_id hev]

theorem litRecM_id {d n : Nat} {evM : Nat → Tm d n → Id LitResult}
    {ev : Nat → Tm d n → LitResult} (hev : ∀ b t, Id.run (evM b t) = ev b t) (z : Tm d n)
    (s : Tm d (n + 2)) (cnt b : Nat) :
    Id.run (litRecM evM z s cnt b) = litRec ev z s cnt b := by
  simp only [litRecM, litRec, Id.run_bind, peelSuccM_id, Tm.beqM_id]
  by_cases h : (peelSucc 0 s).2 = .var 0
  · simp [h, hev, litAddF_eq]
  · simp only [h, decide_false, ↓reduceIte]
    cases cnt with
    | zero => simp [hev]
    | succ k =>
        simp only [Id.run_bind, Tm.tsubst2FastM_id, Tm.beqM_id]
        by_cases h2 : s.tsubst2Fast (.natLit k) (.natRec .nat z s (.natLit k)) =
            s.tsubst2Fast (.natLit k) (.natLit 0)
        · simp [h2, hev]
        · simp [h2, litRecIterM_id hev]

theorem litHeadM_id (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    {evM : Nat → Tm d n → Id LitResult} {ev : Nat → Tm d n → LitResult}
    (hev : ∀ b t, Id.run (evM b t) = ev b t) (b : Nat) (t : Tm d n) :
    Id.run (litHeadM fuel S Φ Γ evM b t) = litHead fuel S Φ Γ ev b t := by
  cases_tm t
  all_goals (try cases ‹Ty _ (_ + 1)›) <;> (try cases ‹TyLeaf›)
  all_goals simp only [litHeadM, litHead, Id.run_bind, CheckOutcome.bindM_id, hev, Sig.lookupM_id,
    Tm.tsubst1FastM_id, Id.run_pure, whnfTmM_run, litAddF_eq, litRecM_id hev, lvlListLenEqM_id,
    Tm.lsubstM_id, Tm.closedShiftFastM_id]
  all_goals first
    | with_reducible rfl
    | (congr 1; funext a; split <;> first
        | rfl
        | simp only [Id.run_bind, Id.run_pure, hev, Tm.tsubst1FastM_id, litRecM_id hev]
        | (split <;> first | rfl | simp_all))
    | (split <;> first
        | rfl
        | (simp only [Id.run_bind, lvlListLenEqM_id, Tm.lsubstM_id, Tm.closedShiftFastM_id, hev]
           split <;> simp_all [Tm.lsubstM_id, Tm.closedShiftFastM_id])
        | (split <;> first | rfl | simp_all))

theorem litStepM_id (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    {evM : Nat → Tm d n → Id LitResult} {ev : Nat → Tm d n → LitResult}
    (hev : ∀ b t, Id.run (evM b t) = ev b t) (b : Nat) (t : Tm d n) :
    Id.run (litStepM fuel S Φ Γ evM b t) = litStep fuel S Φ Γ ev b t := by
  simp only [litStepM, litStep, Id.run_bind, peelSuccM_id]
  cases h : (peelSucc 0 t).1 with
  | zero => simp [litHeadM_id fuel S Φ Γ hev]
  | succ j => simp [litHeadM_id fuel S Φ Γ hev, litAddF_eq]

theorem litAllM_id (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) :
    ∀ fuel b t, Id.run (litAllM S Φ Γ fuel b t) = litAll S Φ Γ fuel b t
  | 0, _, _ => rfl
  | fuel + 1, b, t => by
      simp only [litAllM, litAll, Id.run_bind]
      exact litStepM_id fuel S Φ Γ (fun b t => litAllM_id S Φ Γ fuel b t) b t

theorem evalNatLitM_id (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) : Id.run (evalNatLitM fuel S Φ Γ t) = evalNatLit fuel S Φ Γ t := by
  simp only [evalNatLitM, evalNatLit, Id.run_bind, Id.run_pure, litAllM_id, litFstF_eq]

theorem applyBetaSpineM_id {d n : Nat} (head : Tm d n) (args : List (Tm d n)) :
    Id.run (applyBetaSpineM head args) = applyBetaSpine head args := by
  simp only [applyBetaSpineM, applyBetaSpine, Id.run_bind]
  have e : (#[] : Array (Tm d n)) = ⟨[]⟩ := rfl
  simp only [betaSpineStepM_id, e]
  split <;> simp_all [mkAppsM_id]

theorem stripLazyM_id {d n : Nat} (t : Tm d n) : ∀ (Φ : FaceCtx d),
    (∀ args, Id.run (stripLazyAppM Φ t args) = stripLazyApp Φ t args) ∧
    Id.run (stripLazyHeadM Φ t) = stripLazyHead Φ t := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | (intro Φ
       (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       refine ⟨fun args => ?_, ?_⟩ <;>
       simp only [stripLazyAppM, stripLazyApp, stripLazyHeadM, stripLazyHead, Id.run_bind,
         Id.run_pure, entailsDecM_run, applyBetaSpineM_id, mkAppsM_id, Tm.dsubst1FastM_id] <;>
       repeat' (first | rfl | split | simp_all [applyBetaSpineM_id, Tm.dsubst1FastM_id, mkAppsM_id]))

theorem stripLazyHeadM_id {d n : Nat} (Φ : FaceCtx d) (t : Tm d n) :
    Id.run (stripLazyHeadM Φ t) = stripLazyHead Φ t := (stripLazyM_id t Φ).2

theorem unfoldConstHeadOnceM_id (S : Sig) {d n : Nat} (t : Tm d n) :
    Id.run (unfoldConstHeadOnceM S t) = unfoldConstHeadOnce S t := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | ((try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [unfoldConstHeadOnceM, unfoldConstHeadOnce, Id.run_bind, Id.run_pure,
         Sig.lookupM_id] <;>
       (try simp only [*]) <;>
       repeat' (first | rfl | split | simp_all [lvlListLenEqM_id, Tm.lsubstM_id,
         Tm.closedShiftFastM_id]))

theorem sameFastHeadM_id {d n : Nat} (t u : Tm d n) :
    Id.run (sameFastHeadM t u) = sameFastHead t u := rfl

theorem lvlSuccF_eq (o : CheckOutcome (Option Lvl)) : lvlSuccF o = o.map (Option.map .succ) := by
  rcases o with (_ | _) | _ | _ <;> rfl

theorem synthNeutralTyWithM_run (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) :
    Id.run (synthNeutralTyWithM (whnfTyM fuel S Φ Γ) S Γ t) =
      synthNeutralTyWith (whnfTyFast fuel S Φ Γ) S Γ t :=
  synthNeutralTyWithM_id t (fun _ => rfl) S Γ

theorem inferCodeLvlExactStepM_id (fuel : Nat) (S : Sig)
    {recM : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Id (CheckOutcome (Option Lvl))}
    {rec : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)}
    (hrec : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      Id.run (recM Φ Γ t) = rec Φ Γ t)
    {d n : Nat} (t : Tm d n) : ∀ (Φ : FaceCtx d) (Γ : Ctx d n),
    Id.run (inferCodeLvlExactStepM fuel S recM Φ Γ t) = inferCodeLvlExactStep fuel S rec Φ Γ t := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | (intro Φ Γ
       (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [inferCodeLvlExactStepM, inferCodeLvlExactStep, Id.run_bind, Id.run_pure,
         CheckOutcome.bindM_id, whnfTyM_run, synthNeutralTyWithM_run, hrec,
         FaceCtx.dshiftFastM_id, Ctx.dshiftFastM_id, lvlSuccF_eq] <;>
       (try simp only [*]) <;>
       repeat' (first | with_reducible rfl | split | (refine CheckOutcome.bind_congr_fun _ fun _ => ?_) |
         simp_all [CheckOutcome.bindM_id, whnfTyM_run, synthNeutralTyWithM_run]))

theorem inferCodeLvlExactM_id : ∀ (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d)
    (Γ : Ctx d n) (t : Tm d n),
    Id.run (inferCodeLvlExactM fuel S Φ Γ t) = inferCodeLvlExact fuel S Φ Γ t
  | 0, S, _, _, Φ, Γ, t => by
      simp only [inferCodeLvlExactM, inferCodeLvlExact, Id.run_bind]
      exact inferCodeLvlExactStepM_id 0 S (fun _ _ _ => rfl) t Φ Γ
  | fuel + 1, S, _, _, Φ, Γ, t => by
      simp only [inferCodeLvlExactM, inferCodeLvlExact, Id.run_bind]
      refine inferCodeLvlExactStepM_id (fuel + 1) S ?_ t Φ Γ
      intro d n Φ' Γ' t'
      simp only [CheckOutcome.bindM_id, whnfTmM_run]
      congr 1; funext t''
      simp only [Id.run_bind, Tm.beqM_id]
      by_cases h : t'' = t' <;> simp [h, inferCodeLvlExactM_id fuel]

theorem inferCodeLvlM_id (fuel : Nat) (S : Sig) {d n : Nat} (t : Tm d n) :
    ∀ (Φ : FaceCtx d) (Γ : Ctx d n),
    Id.run (inferCodeLvlM fuel S Φ Γ t) = inferCodeLvl fuel S Φ Γ t := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | (intro Φ Γ
       (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [inferCodeLvlM, inferCodeLvl, Id.run_bind, Id.run_pure,
         CheckOutcome.bindM_id, inferCodeLvlExactM_id, Ty.tshiftFastM_id,
         FaceCtx.dshiftFastM_id, Ctx.dshiftFastM_id, lvlSuccF_eq] <;>
       (try simp only [*]) <;>
       repeat' (first | with_reducible rfl | split | (refine CheckOutcome.bind_congr_fun _ fun _ => ?_) |
         simp_all [Lvl.eqDecM_id, CheckOutcome.bindM_id, inferCodeLvlExactM_id]))

end Feijoa.Kernel
