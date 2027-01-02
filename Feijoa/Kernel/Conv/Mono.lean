import Feijoa.Kernel.Conv.Trim
import Feijoa.Kernel.Eval.MoreFuel

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules


/-! ## Fuel Monotonicity & Fast Syntactic Reflexivity -/

-- The ways of evaluating on the two sides.
variable {w₁ w₂ : GlueCmp}

/-- Predicate characterizing terms whose head is unaffected by `stripLazyHead`. -/
def noLazyHead {d n : Nat} : Tm d n → Bool
  | .ann _ _ | .com _ _ _ _ _ _ | .fhcom _ _ _ _ _ _ | .app _ _ | .fst _ | .snd _ | .papp _ _ => false
  | _ => true

private theorem noLazyHead_dsubst {d' d n : Nat} (θ : DSub d' d) :
    ∀ {t : Tm d n}, noLazyHead t = true → noLazyHead (t.dsubst θ) = true
  | .ann _ _, h | .com _ _ _ _ _ _, h | .fhcom _ _ _ _ _ _, h => by cases h
  | .unOp op _, h => by cases op <;> first | rfl | cases h
  | .binOp op _ _, h => by cases op <;> first | rfl | cases h
  | .dim1 op _ _, h => by cases op <;> first | rfl | cases h
  | .leaf _, _ | .var _, _ | .const _ _, _ | .emptyRec _ _, _ | .boolRec _ _ _ _, _
  | .natRec _ _ _ _, _ | .sumRec _ _ _ _, _ | .lam _ _, _ | .plam _, _
  | .split _ _ _ _, _ | .cBinder _ _ _, _ | .triDim1 _ _ _ _ _, _ | .coeHit _ _ _ _, _
  | .cPathP _ _ _, _ | .cGlue _ _ _ _, _ | .glueTm _ _ _ _ _ _, _ | .unglue _ _ _ _, _
  | .listRec _ _ _ _, _ | .loop _, _ | .s1Rec _ _ _ _, _ | .squash _ _ _, _ | .truncRec _ _ _ _, _ | .idIn _ _, _ | .idRec _ _ _ _ _, _
  | .cId _ _ _, _ | .quotTrunc _ _ _ _ _ _, _
  | .quotRec _ _ _ _ _, _ | .cQuot _ _, _
  | .pushoutRec _ _ _ _ _, _ | .cPushout _ _ _ _ _, _ => rfl

private theorem stripLazyHead_eq_self {d n : Nat} (Φ : FaceCtx d) :
    ∀ {t : Tm d n}, noLazyHead t = true → stripLazyHead Φ t = t
  | .ann _ _, h | .com _ _ _ _ _ _, h | .fhcom _ _ _ _ _ _, h => by cases h
  | .unOp op _, h => by cases op <;> first | rfl | cases h
  | .binOp op _ _, h => by cases op <;> first | rfl | cases h
  | .dim1 op _ _, h => by cases op <;> first | rfl | cases h
  | .leaf _, _ | .var _, _ | .const _ _, _ | .emptyRec _ _, _ | .boolRec _ _ _ _, _
  | .natRec _ _ _ _, _ | .sumRec _ _ _ _, _ | .lam _ _, _ | .plam _, _
  | .split _ _ _ _, _ | .cBinder _ _ _, _ | .triDim1 _ _ _ _ _, _ | .coeHit _ _ _ _, _
  | .cPathP _ _ _, _ | .cGlue _ _ _ _, _ | .glueTm _ _ _ _ _ _, _ | .unglue _ _ _ _, _
  | .listRec _ _ _ _, _ | .loop _, _ | .s1Rec _ _ _ _, _ | .squash _ _ _, _ | .truncRec _ _ _ _, _ | .idIn _ _, _ | .idRec _ _ _ _ _, _
  | .cId _ _ _, _ | .quotTrunc _ _ _ _ _ _, _
  | .quotRec _ _ _ _ _, _ | .cQuot _ _, _
  | .pushoutRec _ _ _ _ _, _ | .cPushout _ _ _ _ _, _ => rfl

private theorem convBranches_ok_true {α : Type} {f : α → CheckOutcome Bool}
    (hf : ∀ x, f x = .ok true) : ∀ xs : List α, convBranches xs f = .ok true
  | [] => rfl
  | x :: xs => by
      simp only [convBranches, hf x]
      exact convBranches_ok_true hf xs

private theorem convTmWith_cbot (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (A : Ty d n) : convTmWith true (fuel + 1) S (.cbot :: Φ) Γ t u A = .ok true := by
  simp only [convTmWith, convTmStep, Steps.done_outcome]
  split
  · rfl
  · simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem dsubst_const_path_app {d' d n : Nat} (a0 : Tm d n) (θ : DSub d' (d + 1)) :
    ((a0.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift θ)).dsubst1 (θ 0) =
      a0.dshift.dsubst θ := by
  simp only [Tm.dshift, Tm.dsubst1, Tm.dsubst_comp]
  congr 1; funext j
  simp only [DSub.comp, DSub.shift, DSub.lift, DSub.single, Dim.subst, Fin.cases_succ]
  cases θ j.succ <;> rfl

theorem convTmWith_papp_plam_const (S : Sig) {d n : Nat} (Φ : FaceCtx (d + 1)) (Γ : Ctx (d + 1) n)
    {a0 : Tm d n} (hn : noLazyHead a0 = true) (A : Ty (d + 1) n) :
    convTmWith true 2 S Φ Γ (.papp (Tm.plam a0.dshift).dshift (.var 0)) a0.dshift A = .ok true := by
  have hdirect : ∀ {d' : Nat} (Γ' : Ctx d' n) (θ : DSub d' (d + 1)) (A' : Ty d' n),
      convTmDirect true 0 S (convTmWith true 0 S) (convTmWith false 0 S) (convNeutWith true 0 S) (convNeutWith false 0 S) [] Γ'
        ((Tm.papp (Tm.plam a0.dshift).dshift (.var 0)).dsubst θ)
        (a0.dshift.dsubst θ) A' = .ok true := by
    intro d' Γ' θ A'
    have h1 : stripLazyHead [] ((Tm.papp (Tm.plam a0.dshift).dshift (.var 0)).dsubst θ) =
        a0.dshift.dsubst θ := by
      change (((a0.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift θ)).dsubst1Fast (θ 0)) = _
      unfold_fast
      exact dsubst_const_path_app a0 θ
    have h2 : stripLazyHead [] (a0.dshift.dsubst θ) = a0.dshift.dsubst θ :=
      stripLazyHead_eq_self [] (noLazyHead_dsubst θ (noLazyHead_dsubst DSub.shift hn))
    simp only [convTmDirect, h1, h2, ite_true, Steps.bind_outcome, Steps.done_outcome]
  simp only [convTmWith, convTmStep, Steps.done_outcome]
  split
  · rfl
  · split
    · next hemp =>
        cases Φ with
        | nil =>
            have h1 : stripLazyHead [] (.papp (Tm.plam a0.dshift).dshift (.var 0)) = a0.dshift := by
              change ((a0.dshift.dsubst (DSub.lift DSub.shift)).dsubst1Fast (.var 0)) = _
              unfold_fast
              have h := dsubst_const_path_app a0 DSub.id
              simp only [DSub.lift_id, Tm.dsubst_id] at h
              exact h
            have h2 : stripLazyHead [] a0.dshift = a0.dshift :=
              stripLazyHead_eq_self [] (noLazyHead_dsubst DSub.shift hn)
            simp only [convTmDirect, h1, h2, ite_true, Steps.bind_outcome, Steps.done_outcome]
        | cons _ _ => cases hemp
    · refine convBranches_ok_true (fun θ => ?_) _
      unfold_fast
      split
      · rfl
      · simp only [List.isEmpty_nil, ↓reduceIte]
        exact hdirect (Γ.dsubst θ) θ (A.dsubst θ)

private theorem inferCodeLvlExactStep_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {rec₁ : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)}
    {rec₂ : Nat → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)}
    (hrec : ∀ {d n} Φ Γ (t : Tm d n), OutcomeEv (rec₁ Φ Γ t) fun F => rec₂ F Φ Γ t) :
    ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      OutcomeEv (inferCodeLvlExactStep (cmp := w₁) f₁ S rec₁ Φ Γ t) fun F => inferCodeLvlExactStep (cmp := w₂) (f₂ F) S (rec₂ F) Φ Γ t
  | _, _, _, _, .cEmpty _ | _, _, _, _, .cUnit _ | _, _, _, _, .cBool _
  | _, _, _, _, .cNat _ | _, _, _, _, .cU _ _ | _, _, _, _, .cS1 _
  | _, _, _, _, .cPi _ _ | _, _, _, _, .cSigma _ _ | _, _, _, _, .cQuot _ _ => .refl _
  | _, _, Φ, Γ, .cSum a b =>
      (inferCodeLvlExactStep_ev hle S hrec Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvlExactStep_ev hle S hrec Φ Γ b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPathP a _ _ => inferCodeLvlExactStep_ev hle S hrec Φ.dshiftFast Γ.dshiftFast a
  | _, _, Φ, Γ, .cGlue _ _ _ b => inferCodeLvlExactStep_ev hle S hrec Φ Γ b
  | _, _, Φ, Γ, .lift a => (inferCodeLvlExactStep_ev hle S hrec Φ Γ a).map _
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cTrunc a
  | _, _, Φ, Γ, .cId a _ _ =>
      inferCodeLvlExactStep_ev hle S hrec Φ Γ a
  | _, _, Φ, Γ, .cPushout a b c _ _ =>
      (inferCodeLvlExactStep_ev hle S hrec Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvlExactStep_ev hle S hrec Φ Γ b).bind fun
            | none => .refl _
            | some _ => (inferCodeLvlExactStep_ev hle S hrec Φ Γ c).bind fun _ => .refl _
  | _, _, Φ, Γ, .app f u => by
      have hfallback :
          OutcomeEv ((synthNeutralTyWith (headTy (cmp := w₁) f₁ S Φ Γ) S Γ (.app f u)).bind fun
              | some T => (headTy (cmp := w₁) f₁ S Φ Γ T).bind fun
                  | .u l => .ok (some l)
                  | _ => rec₁ Φ Γ (.app f u)
              | none => rec₁ Φ Γ (.app f u))
            fun F => (synthNeutralTyWith (headTy (cmp := w₂) (f₂ F) S Φ Γ) S Γ (.app f u)).bind fun
              | some T => (headTy (cmp := w₂) (f₂ F) S Φ Γ T).bind fun
                  | .u l => .ok (some l)
                  | _ => rec₂ F Φ Γ (.app f u)
              | none => rec₂ F Φ Γ (.app f u) :=
        (synthNeutralTyWith_ev (fun A => hle.headTy S Φ Γ A) S Γ _).bind fun
          | none => hrec Φ Γ _
          | some T => (hle.headTy S Φ Γ T).bind fun T' => by
              split
              · exact .refl _
              · exact hrec Φ Γ _
      simp only [inferCodeLvlExactStep]
      split
      · exact (hle.headTy S Φ Γ _).bind fun A' => by
          split
          · exact .refl _
          · exact hrec Φ Γ _
      · exact hfallback
  | _, _, Φ, Γ, .var _ | _, _, Φ, Γ, .const _ _ | _, _, Φ, Γ, .emptyRec _ _
  | _, _, Φ, Γ, .tt | _, _, Φ, Γ, .true | _, _, Φ, Γ, .false | _, _, Φ, Γ, .boolRec _ _ _ _
  | _, _, Φ, Γ, .zero | _, _, Φ, Γ, .natLit _ | _, _, Φ, Γ, .succ _ | _, _, Φ, Γ, .natRec _ _ _ _
  | _, _, Φ, Γ, .inl _ | _, _, Φ, Γ, .inr _ | _, _, Φ, Γ, .sumRec _ _ _ _
  | _, _, Φ, Γ, .lam _ _ | _, _, Φ, Γ, .pair _ _
  | _, _, Φ, Γ, .fst _ | _, _, Φ, Γ, .snd _ | _, _, Φ, Γ, .plam _ | _, _, Φ, Γ, .papp _ _
  | _, _, Φ, Γ, .abort | _, _, Φ, Γ, .split _ _ _ _ | _, _, Φ, Γ, .com _ _ _ _ _ _
  | _, _, Φ, Γ, .fhcom _ _ _ _ _ _ | _, _, Φ, Γ, .ann _ _ | _, _, Φ, Γ, .glueTm _ _ _ _ _ _
  | _, _, Φ, Γ, .unglue _ _ _ _ | _, _, Φ, Γ, .nil | _, _, Φ, Γ, .cons _ _
  | _, _, Φ, Γ, .listRec _ _ _ _ | _, _, Φ, Γ, .base | _, _, Φ, Γ, .loop _
  | _, _, Φ, Γ, .s1Rec _ _ _ _ | _, _, Φ, Γ, .coeHit _ _ _ _
  | _, _, Φ, Γ, .inTrunc _ | _, _, Φ, Γ, .squash _ _ _ | _, _, Φ, Γ, .truncRec _ _ _ _
  | _, _, Φ, Γ, .idIn _ _ | _, _, Φ, Γ, .idRec _ _ _ _ _
  | _, _, Φ, Γ, .quotIn _ | _, _, Φ, Γ, .quotEq _ _ _ _ | _, _, Φ, Γ, .quotTrunc _ _ _ _ _ _
  | _, _, Φ, Γ, .quotRec _ _ _ _ _
  | _, _, Φ, Γ, .inlP _ | _, _, Φ, Γ, .inrP _ | _, _, Φ, Γ, .glueP _ _ _ _
  | _, _, Φ, Γ, .pushoutRec _ _ _ _ _ =>
      (synthNeutralTyWith_ev (fun A => hle.headTy S Φ Γ A) S Γ _).bind fun
        | none => hrec Φ Γ _
        | some T => (hle.headTy S Φ Γ T).bind fun T' => by
            split
            · exact .refl _
            · exact hrec Φ Γ _

/-- What `inferCodeLvlExact` does with a term that has no level of its own. -/
private def inferCodeLvlExactRec [cmp : GlueCmp] (f : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) : CheckOutcome (Option Lvl) :=
  match f with
  | 0 => .outOfFuel .conv
  | f + 1 => (headTm (f + 1) true S Φ Γ t).bind fun t' =>
      if t' = t then .ok none else inferCodeLvlExact f S Φ Γ t'

private theorem inferCodeLvlExact_eq [GlueCmp] (f : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) : inferCodeLvlExact f S Φ Γ t =
      inferCodeLvlExactStep f S (fun Φ Γ t => inferCodeLvlExactRec f S Φ Γ t) Φ Γ t := by
  cases f <;> rfl

private theorem inferCodeLvlExact_ev (S : Sig) :
    ∀ {f₁ : Nat} {f₂ : Nat → Nat}, MoreFuel w₁ w₂ f₁ f₂ →
      ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
        OutcomeEv (inferCodeLvlExact (cmp := w₁) f₁ S Φ Γ t)
          fun F => inferCodeLvlExact (cmp := w₂) (f₂ F) S Φ Γ t
  | 0, f₂, hle, _, _, Φ, Γ, t => by
      simp only [inferCodeLvlExact_eq]
      exact inferCodeLvlExactStep_ev hle S
        (rec₂ := fun F {_ _} => inferCodeLvlExactRec (cmp := w₂) (f₂ F) S) (fun _ _ _ => .outOfFuel _ _) Φ Γ t
  | f₁ + 1, f₂, hle, _, _, Φ, Γ, t => by
      refine hle.succ (g := fun _ f => inferCodeLvlExact (cmp := w₂) f S Φ Γ t) ?_
      refine inferCodeLvlExactStep_ev hle.succ' S (fun Φ' Γ' t' => ?_) Φ Γ t
      refine (hle.succ'.headTm true S Φ' Γ' t').bind fun t'' => ?_
      exact .ite (.refl _) (inferCodeLvlExact_ev S hle.exists_succ.1 Φ' Γ' t'')

mutual
private theorem inferCodeLvl_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig) :
    ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      OutcomeEv (inferCodeLvl (cmp := w₁) f₁ S Φ Γ t) fun F => inferCodeLvl (cmp := w₂) (f₂ F) S Φ Γ t
  | _, _, _, _, .cEmpty _ | _, _, _, _, .cUnit _ | _, _, _, _, .cBool _
  | _, _, _, _, .cNat _ | _, _, _, _, .cU _ _ | _, _, _, _, .cS1 _ => .refl _
  | _, _, Φ, Γ, .cSum a b =>
      (inferCodeLvl_ev hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_ev hle S Φ Γ b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPi a b =>
      (inferCodeLvl_ev hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_ev hle S Φ (.snoc Γ (.el a)) b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cSigma a b =>
      (inferCodeLvl_ev hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_ev hle S Φ (.snoc Γ (.el a)) b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPathP a _ _ => inferCodeLvl_ev hle S Φ.dshiftFast Γ.dshiftFast a
  | _, _, Φ, Γ, .cGlue φ t _ b =>
      (inferCodeLvl_ev hle S (φ :: Φ) Γ t).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_ev hle S Φ Γ b).bind fun _ => .refl _
  | _, _, Φ, Γ, .lift a => (inferCodeLvl_ev hle S Φ Γ a).map _
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cTrunc a
  | _, _, Φ, Γ, .cId a _ _ =>
      inferCodeLvl_ev hle S Φ Γ a
  | _, _, Φ, Γ, .cQuot a r =>
      (inferCodeLvl_ev hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_ev hle S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshiftFast) r).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPushout a b c _ _ =>
      (inferCodeLvl_ev hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_ev hle S Φ Γ b).bind fun
            | none => .refl _
            | some _ => (inferCodeLvl_ev hle S Φ Γ c).bind fun _ => .refl _
  | _, _, Φ, Γ, .app f _ =>
      (inferCodeLvlExact_ev S hle Φ Γ _).bind fun
        | some _ => .refl _
        | none => by
            simp only [hle.glue]
            cases w₂.glue with
            | asWritten | evaluated => exact .refl _
            | bodyLevels | everyFace => exact inferBodyLvl_ev hle S 0 Φ Γ f
  | _, _, Φ, Γ, .var _ | _, _, Φ, Γ, .const _ _ | _, _, Φ, Γ, .emptyRec _ _
  | _, _, Φ, Γ, .tt | _, _, Φ, Γ, .true | _, _, Φ, Γ, .false | _, _, Φ, Γ, .boolRec _ _ _ _
  | _, _, Φ, Γ, .zero | _, _, Φ, Γ, .natLit _ | _, _, Φ, Γ, .succ _ | _, _, Φ, Γ, .natRec _ _ _ _
  | _, _, Φ, Γ, .inl _ | _, _, Φ, Γ, .inr _ | _, _, Φ, Γ, .sumRec _ _ _ _
  | _, _, Φ, Γ, .lam _ _ | _, _, Φ, Γ, .pair _ _
  | _, _, Φ, Γ, .fst _ | _, _, Φ, Γ, .snd _ | _, _, Φ, Γ, .plam _ | _, _, Φ, Γ, .papp _ _
  | _, _, Φ, Γ, .abort | _, _, Φ, Γ, .split _ _ _ _ | _, _, Φ, Γ, .com _ _ _ _ _ _
  | _, _, Φ, Γ, .fhcom _ _ _ _ _ _ | _, _, Φ, Γ, .ann _ _ | _, _, Φ, Γ, .glueTm _ _ _ _ _ _
  | _, _, Φ, Γ, .unglue _ _ _ _ | _, _, Φ, Γ, .nil | _, _, Φ, Γ, .cons _ _
  | _, _, Φ, Γ, .listRec _ _ _ _ | _, _, Φ, Γ, .base | _, _, Φ, Γ, .loop _
  | _, _, Φ, Γ, .s1Rec _ _ _ _ | _, _, Φ, Γ, .coeHit _ _ _ _
  | _, _, Φ, Γ, .inTrunc _ | _, _, Φ, Γ, .squash _ _ _ | _, _, Φ, Γ, .truncRec _ _ _ _
  | _, _, Φ, Γ, .idIn _ _ | _, _, Φ, Γ, .idRec _ _ _ _ _
  | _, _, Φ, Γ, .quotIn _ | _, _, Φ, Γ, .quotEq _ _ _ _ | _, _, Φ, Γ, .quotTrunc _ _ _ _ _ _
  | _, _, Φ, Γ, .quotRec _ _ _ _ _
  | _, _, Φ, Γ, .inlP _ | _, _, Φ, Γ, .inrP _ | _, _, Φ, Γ, .glueP _ _ _ _
  | _, _, Φ, Γ, .pushoutRec _ _ _ _ _ =>
      inferCodeLvlExact_ev S hle Φ Γ _
termination_by _ _ _ _ t => sizeOf t

private theorem inferBodyLvl_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    (k : Nat) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
      OutcomeEv (inferBodyLvl (cmp := w₁) f₁ S k Φ Γ t) fun F => inferBodyLvl (cmp := w₂) (f₂ F) S k Φ Γ t := by
  cases t with
  | binOp op f u =>
      cases op with
      | app => simp only [inferBodyLvl]; exact inferBodyLvl_ev hle S (k + 1) Φ Γ f
      | _ => simp only [inferBodyLvl]; exact .refl _
  | lam A b =>
      cases k with
      | succ k => simp only [inferBodyLvl]; exact inferBodyLvl_ev hle S k Φ (.snoc Γ A) b
      | zero => simp only [inferBodyLvl]; exact inferCodeLvl_ev hle S Φ (.snoc Γ A) b
  | _ => simp only [inferBodyLvl]; exact .refl _
termination_by sizeOf t
end

/-- A relation between a comparison that runs in `M` and one that runs in `N` with more and more fuel, which the
    operations of `Steps` keep. The steps of the comparison then keep it too (`Calls.Lift.next`). -/
structure Lifts {M N : Type → Type} [Steps M] [Steps N] (R : {α : Type} → M α → (Nat → N α) → Prop) : Prop where
  give {α : Type} {o : CheckOutcome α} {y : Nat → CheckOutcome α} : OutcomeEv o y → R (Steps.give o) fun F => Steps.give (y F)
  bind {α β : Type} {x : M α} {y : Nat → N α} {f : α → M β} {g : Nat → α → N β} :
    R x y → (∀ a, R (f a) fun F => g F a) → R (Steps.bind x f) fun F => Steps.bind (y F) (g F)

theorem Lifts.outcomeEv : Lifts (M := CheckOutcome) (N := CheckOutcome) OutcomeEv := ⟨id, OutcomeEv.bind⟩

section Lifting
variable {M N : Type → Type} [Steps M] [Steps N] {R : {α : Type} → M α → (Nat → N α) → Prop}

namespace Lifts
variable (L : Lifts (M := M) (N := N) R)
include L

private theorem refl {α : Type} (a : α) : R (Steps.done a) fun _ => Steps.done a := L.give (.refl _)

private theorem after {α β : Type} {o : CheckOutcome α} {y : Nat → CheckOutcome α} {f : α → M β}
    {g : Nat → α → N β} (ho : OutcomeEv o y) (hf : ∀ a, R (f a) fun F => g F a) :
    R (Steps.after o f) fun F => Steps.after (y F) (g F) := L.bind (L.give ho) hf

omit L [Steps M] [Steps N] in
private theorem ite {α : Type} {p : Prop} [h : Decidable p] {a b : M α} {a' b' : Nat → N α}
    (ha : R a a') (hb : R b b') : R (if p then a else b) fun F => if p then a' F else b' F := by
  cases h with
  | isTrue hp => simp only [hp, ite_true]; exact ha
  | isFalse hp => simp only [hp, ite_false]; exact hb

private theorem and {a₁ b₁ : M Bool} {a₂ b₂ : Nat → N Bool} (ha : R a₁ a₂) (hb : R b₁ b₂) :
    R (convAnd a₁ fun _ => b₁) fun F => convAnd (a₂ F) fun _ => b₂ F := by
  refine L.bind ha fun ok => ?_
  cases ok
  · exact L.refl _
  · exact hb

private theorem branches {α : Type} {f₁ : α → M Bool} {f₂ : Nat → α → N Bool}
    (hf : ∀ x, R (f₁ x) fun F => f₂ F x) :
    ∀ xs : List α, R (convBranches xs f₁) fun F => convBranches xs (f₂ F)
  | [] => L.refl _
  | x :: xs => L.and (hf x) (branches hf xs)

private theorem neutBool {c₁ : ConvNeutFn M} {c₂ : Nat → ConvNeutFn N}
    (hc : ∀ {d n} Φ Γ (t u : Tm d n), R (c₁ Φ Γ t u) fun F => c₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    R (convNeutBool c₁ Φ Γ t u) fun F => convNeutBool (c₂ F) Φ Γ t u := by
  refine L.bind (hc Φ Γ t u) fun res => ?_
  cases res <;> exact L.refl _

end Lifts
end Lifting

section
variable {M N : Type → Type} [Steps M] [Steps N] {R : {α : Type} → M α → (Nat → N α) → Prop}

/-- Both sides give the same, after the same cases. -/
local macro "same" : tactic => `(tactic|
  repeat' first | exact Lifts.refl (by assumption) _ | refine Lifts.ite ?_ ?_ | split)

private theorem convTmCanonCore_u_ev {f₁ : Nat} {f₂ : Nat → Nat} (L : Lifts (M := M) (N := N) R) (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {ctm₁ : ConvTmFn M} {ctm₂ : Nat → ConvTmFn N} {cneut₁ : ConvNeutFn M} {cneut₂ : Nat → ConvNeutFn N}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), R (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), R (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (l : Lvl) :
    R (convTmCanonCore (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u (.u l))
      fun F => convTmCanonCore (cmp := w₂) (f₂ F) S (ctm₂ F) (cneut₂ F) Φ Γ t u (.u l) := by
  have hnb : ∀ {t' u' : Tm d n},
      R (convNeutBool cneut₁ Φ Γ t' u') fun F => convNeutBool (cneut₂ F) Φ Γ t' u' :=
    fun {_ _} => L.neutBool hNeut Φ Γ _ _
  dsimp only [convTmCanonCore]
  split
  · split <;> first | exact hnb | same
  · split <;> first | exact hnb | same
  · split <;> first | exact hnb | same
  · split <;> first | exact hnb | same
  · split <;> first | exact hnb | same
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine L.after (inferCodeLvl_ev hle S Φ Γ a1) fun
            | none => hnb
            | some k1 => L.after (inferCodeLvl_ev hle S Φ Γ a2) fun
                | none => hnb
                | some k1' => L.after (inferCodeLvl_ev hle S Φ Γ b1) fun
                    | none => hnb
                    | some k2 => L.after (inferCodeLvl_ev hle S Φ Γ b2) fun
                        | none => hnb
                        | some k2' =>
                            Lifts.ite (L.and (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ Γ b1 b2 (.u k2))) (L.refl _)
      · exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine L.after (inferCodeLvl_ev hle S Φ Γ a1) fun
            | none => hnb
            | some k1 => L.after (inferCodeLvl_ev hle S Φ Γ a2) fun
                | none => hnb
                | some k1' => L.after (inferCodeLvl_ev hle S Φ (.snoc Γ (.el a1)) b1) fun
                    | none => hnb
                    | some k2 => L.after (inferCodeLvl_ev hle S Φ (.snoc Γ (.el a2)) b2) fun
                        | none => hnb
                        | some k2' =>
                            Lifts.ite (L.and (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2))) (L.refl _)
      · exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine L.after (inferCodeLvl_ev hle S Φ Γ a1) fun
            | none => hnb
            | some k1 => L.after (inferCodeLvl_ev hle S Φ Γ a2) fun
                | none => hnb
                | some k1' => L.after (inferCodeLvl_ev hle S Φ (.snoc Γ (.el a1)) b1) fun
                    | none => hnb
                    | some k2 => L.after (inferCodeLvl_ev hle S Φ (.snoc Γ (.el a2)) b2) fun
                        | none => hnb
                        | some k2' =>
                            Lifts.ite (L.and (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2))) (L.refl _)
      · exact hnb
  · next a1 u0 v0 =>
      split
      · next a2 u1 v1 =>
          exact L.and (hTm Φ.dshiftFast Γ.dshiftFast a1 a2 (.u l))
            (L.and (hTm Φ Γ u0 u1 (.el (a1.dsubst1Fast .zero)))
              (hTm Φ Γ v0 v1 (.el (a1.dsubst1Fast .one))))
      · exact hnb
  · next φ1 t1 e1 b1 =>
      split
      · next φ2 t2 e2 b2 =>
          exact Lifts.ite
            (L.and (hTm (φ1 :: Φ) Γ t1 t2 (.u l))
              (L.and (hTm Φ Γ b1 b2 (.u l))
                (hTm (φ1 :: Φ) Γ e1 e2 (equivTyFast (.el t1) (.el b1)))))
            (L.refl _)
      · exact hnb
  · next a1 =>
      split
      · next a2 => exact hTm Φ Γ a1 a2 (.u l)
      · exact hnb
  · split <;> first | exact hnb | same
  · next a1 =>
      split
      · next a2 => exact hTm Φ Γ a1 a2 (.u l)
      · exact hnb
  · next a1 u0 v0 =>
      split
      · next a2 u1 v1 =>
          exact L.and (hTm Φ Γ a1 a2 (.u l))
            (L.and (hTm Φ Γ u0 u1 (.el a1)) (hTm Φ Γ v0 v1 (.el a1)))
      · exact hnb
  · next a1 r1 =>
      split
      · next a2 r2 =>
          refine L.after (inferCodeLvl_ev hle S Φ Γ a1) fun
            | none => hnb
            | some k1 => L.after (inferCodeLvl_ev hle S Φ Γ a2) fun
                | none => hnb
                | some k1' => L.after (inferCodeLvl_ev hle S Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshiftFast) r1) fun
                    | none => hnb
                    | some k2 => L.after (inferCodeLvl_ev hle S Φ (.snoc (.snoc Γ (.el a2)) (Ty.el a2).tshiftFast) r2) fun
                        | none => hnb
                        | some k2' =>
                            Lifts.ite (L.and (hTm Φ Γ a1 a2 (.u k1))
                              (hTm Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshiftFast) r1 r2 (.u k2))) (L.refl _)
      · exact hnb
  · next a1 b1 c1 f1 g1 =>
      split
      · next a2 b2 c2 f2 g2 =>
          refine L.after (inferCodeLvl_ev hle S Φ Γ a1) fun
            | none => hnb
            | some k1 => L.after (inferCodeLvl_ev hle S Φ Γ a2) fun
                | none => hnb
                | some k1' => L.after (inferCodeLvl_ev hle S Φ Γ b1) fun
                    | none => hnb
                    | some k2 => L.after (inferCodeLvl_ev hle S Φ Γ b2) fun
                        | none => hnb
                        | some k2' => L.after (inferCodeLvl_ev hle S Φ Γ c1) fun
                            | none => hnb
                            | some k3 => L.after (inferCodeLvl_ev hle S Φ Γ c2) fun
                                | none => hnb
                                | some k3' =>
                                    Lifts.ite (L.and (hTm Φ Γ a1 a2 (.u k1))
                                      (L.and (hTm Φ Γ b1 b2 (.u k2))
                                        (L.and (hTm Φ Γ c1 c2 (.u k3))
                                          (L.and (hTm Φ Γ f1 f2 (.pi (.el c1) (Ty.el a1).tshiftFast))
                                            (hTm Φ Γ g1 g2 (.pi (.el c1) (Ty.el b1).tshiftFast)))))) (L.refl _)
      · exact hnb
  · next a1 =>
      split
      · next a2 =>
          cases l with
          | succ k => exact hTm Φ Γ a1 a2 (.u k)
          | zero | lmax _ _ | lvar _ =>
              refine L.after (inferCodeLvl_ev hle S Φ Γ a1) fun
                | none => hnb
                | some k1 => L.after (inferCodeLvl_ev hle S Φ Γ a2) fun
                    | none => hnb
                    | some k2 => Lifts.ite (hTm Φ Γ a1 a2 (.u k1)) (L.refl _)
      · exact hnb
  · exact hnb

private theorem convTmCanonCore_ev {f₁ : Nat} {f₂ : Nat → Nat} (L : Lifts (M := M) (N := N) R) (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {ctm₁ : ConvTmFn M} {ctm₂ : Nat → ConvTmFn N} {cneut₁ : ConvNeutFn M} {cneut₂ : Nat → ConvNeutFn N}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), R (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), R (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    R (convTmCanonCore (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u A) fun F => convTmCanonCore (cmp := w₂) (f₂ F) S (ctm₂ F) (cneut₂ F) Φ Γ t u A := by
  have hnb : ∀ {t' u' : Tm d n},
      R (convNeutBool cneut₁ Φ Γ t' u') fun F => convNeutBool (cneut₂ F) Φ Γ t' u' :=
    fun {_ _} => L.neutBool hNeut Φ Γ _ _
  dsimp only [convTmCanonCore]
  split
  · -- bool
    split
    · split <;> first | exact hnb | same
    · split <;> first | exact hnb | same
    · exact hnb
  · -- nat
    split
    · split <;> first | exact hnb | same
    · split
      · exact hTm Φ Γ _ _ .nat
      · exact hnb
    · exact hnb
  · -- sum
    next A1 A2 =>
    split
    · split
      · exact hTm Φ Γ _ _ A1
      · exact hnb
    · split
      · exact hTm Φ Γ _ _ A2
      · exact hnb
    · exact hnb
  · -- list
    next A1 =>
    split
    · split <;> first | exact hnb | same
    · split
      · exact L.and (hTm Φ Γ _ _ A1) (hTm Φ Γ _ _ (.list A1))
      · exact hnb
    · exact hnb
  · -- s1
    split
    · split <;> first | exact hnb | same
    · split <;> first | exact hnb | same
    · exact hnb
  · -- trunc
    next A1 =>
    split
    · split
      · exact hTm Φ Γ _ _ A1
      · exact hnb
    · split
      · exact Lifts.ite (L.and (hTm Φ Γ _ _ (.trunc A1)) (hTm Φ Γ _ _ (.trunc A1))) (L.refl _)
      · exact hnb
    · exact hnb
  · -- id
    next A1 a0 a1 =>
    split
    · split
      · exact Lifts.ite (hTm Φ Γ _ _ (.pathP A1.dshiftFast a0 a1)) (L.refl _)
      · exact hnb
    · exact hnb
  · -- quot
    next A1 R1 =>
    split
    · split
      · exact hTm Φ Γ _ _ A1
      · exact hnb
    · split
      · exact Lifts.ite (L.and (hTm Φ Γ _ _ A1)
          (L.and (hTm Φ Γ _ _ A1) (hTm Φ Γ _ _ (R1.tsubst2Fast _ _)))) (L.refl _)
      · exact hnb
    · split
      · exact Lifts.ite (L.and (hTm Φ Γ _ _ (.quot A1 R1))
          (L.and (hTm Φ Γ _ _ (.quot A1 R1))
            (L.and (hTm Φ Γ _ _ (.pathP (Ty.quot A1 R1).dshiftFast _ _))
              (hTm Φ Γ _ _ (.pathP (Ty.quot A1 R1).dshiftFast _ _))))) (L.refl _)
      · exact hnb
    · exact hnb
  · -- pushout
    next A1 B1 C1 _ _ =>
    split
    · split
      · exact hTm Φ Γ _ _ A1
      · exact hnb
    · split
      · exact hTm Φ Γ _ _ B1
      · exact hnb
    · split
      · exact Lifts.ite (hTm Φ Γ _ _ C1) (L.refl _)
      · exact hnb
    · exact hnb
  · -- u
    next l => exact convTmCanonCore_u_ev L hle S hTm hNeut Φ Γ t u l
  · exact hnb

private theorem convTmCanon_ev {f₁ : Nat} {f₂ : Nat → Nat} (L : Lifts (M := M) (N := N) R) (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {ctm₁ : ConvTmFn M} {ctm₂ : Nat → ConvTmFn N} {cneut₁ : ConvNeutFn M} {cneut₂ : Nat → ConvNeutFn N}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), R (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), R (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    R (convTmCanon (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u A) fun F => convTmCanon (cmp := w₂) (f₂ F) S (ctm₂ F) (cneut₂ F) Φ Γ t u A := by
  simp only [convTmCanon]
  refine Lifts.ite (L.refl _) ?_
  split
  · exact L.and (hTm (_ :: Φ) Γ _ u A) (hTm (_ :: Φ) Γ _ u A)
  · split
    · exact L.and (hTm (_ :: Φ) Γ t _ A) (hTm (_ :: Φ) Γ t _ A)
    · exact convTmCanonCore_ev L hle S hTm hNeut Φ Γ t u A

private theorem convTyDirectCore_ev {f₁ : Nat} {f₂ : Nat → Nat} (L : Lifts (M := M) (N := N) R) (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {cty₁ : ConvTyFn M} {cty₂ : Nat → ConvTyFn N} {ctm₁ : ConvTmFn M} {ctm₂ : Nat → ConvTmFn N} {cneut₁ : ConvNeutFn M} {cneut₂ : Nat → ConvNeutFn N}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), R (cty₁ Φ Γ A B) fun F => cty₂ F Φ Γ A B)
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), R (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), R (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    R (convTyDirectCore (cmp := w₁) f₁ S cty₁ ctm₁ cneut₁ Φ Γ A B)
      fun F => convTyDirectCore (cmp := w₂) (f₂ F) S (cty₂ F) (ctm₂ F) (cneut₂ F) Φ Γ A B := by
  simp only [convTyDirectCore]
  refine L.after (hle.headTy S Φ Γ A) fun A' => ?_
  refine L.after (hle.headTy S Φ Γ B) fun B' => ?_
  refine Lifts.ite (L.refl _) ?_
  split
  · exact L.and (hTy Φ Γ _ _) (hTy Φ Γ _ _)
  · exact hTy Φ Γ _ _
  · exact hTy Φ Γ _ _
  · exact L.and (hTy Φ Γ _ _) (L.and (hTm Φ Γ _ _ _) (hTm Φ Γ _ _ _))
  · exact L.and (hTy Φ Γ _ _) (hTy Φ (.snoc (.snoc Γ _) _) _ _)
  · exact L.and (hTy Φ Γ _ _) (L.and (hTy Φ Γ _ _)
      (L.and (hTy Φ Γ _ _) (L.and (hTm Φ Γ _ _ _) (hTm Φ Γ _ _ _))))
  · exact L.and (hTy Φ Γ _ _) (hTy Φ (.snoc Γ _) _ _)
  · exact L.and (hTy Φ Γ _ _) (hTy Φ (.snoc Γ _) _ _)
  · exact L.and (hTy Φ.dshiftFast Γ.dshiftFast _ _)
      (L.and (hTm Φ Γ _ _ _) (hTm Φ Γ _ _ _))
  · same
  · exact Lifts.ite (L.and (hTy (_ :: Φ) Γ _ _) (L.and (hTy Φ Γ _ _) (hTm (_ :: Φ) Γ _ _ _))) (L.refl _)
  · split
    · exact L.and (hTy (_ :: Φ) Γ _ _) (hTy (_ :: Φ) Γ _ _)
    · split
      · exact L.and (hTy (_ :: Φ) Γ _ _) (hTy (_ :: Φ) Γ _ _)
      · exact L.neutBool hNeut Φ Γ _ _
  · same

private theorem convTyDirect_ev (tryFast : Bool) {f₁ : Nat} {f₂ : Nat → Nat} (L : Lifts (M := M) (N := N) R) (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {cty₁ ctyNF₁ : ConvTyFn M} {cty₂ ctyNF₂ : Nat → ConvTyFn N} {ctm₁ ctmNF₁ : ConvTmFn M} {ctm₂ ctmNF₂ : Nat → ConvTmFn N}
    {cneut₁ cneutNF₁ : ConvNeutFn M} {cneut₂ cneutNF₂ : Nat → ConvNeutFn N}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), R (cty₁ Φ Γ A B) fun F => cty₂ F Φ Γ A B)
    (hTyNF : ∀ {d n} Φ Γ (A B : Ty d n), R (ctyNF₁ Φ Γ A B) fun F => ctyNF₂ F Φ Γ A B)
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), R (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hTmNF : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), R (ctmNF₁ Φ Γ t u A) fun F => ctmNF₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), R (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    (hNeutNF : ∀ {d n} Φ Γ (t u : Tm d n), R (cneutNF₁ Φ Γ t u) fun F => cneutNF₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    R (convTyDirect (cmp := w₁) tryFast f₁ S cty₁ ctyNF₁ ctm₁ ctmNF₁ cneut₁ cneutNF₁ Φ Γ A B)
      fun F => convTyDirect (cmp := w₂) tryFast (f₂ F) S (cty₂ F) (ctyNF₂ F) (ctm₂ F) (ctmNF₂ F) (cneut₂ F) (cneutNF₂ F) Φ Γ A B := by
  have hCore := convTyDirectCore_ev (w₁ := w₁) (w₂ := w₂) L hle S hTy hTm hNeut Φ Γ A B
  have hCoreNF := convTyDirectCore_ev (w₁ := w₁) (w₂ := w₂) L hle S hTyNF hTmNF hNeutNF Φ Γ A B
  dsimp only [convTyDirect]
  split
  · refine Lifts.ite (L.refl _) (Lifts.ite ?_ hCore)
    refine L.bind (L.neutBool hNeut Φ Γ _ _) fun okFast => ?_
    exact Lifts.ite (L.refl _) hCoreNF
  · exact hCore

private theorem convNeutCoeHitStep_ev (L : Lifts (M := M) (N := N) R)
    {cty₁ : ConvTyFn M} {cty₂ : Nat → ConvTyFn N} {ctm₁ : ConvTmFn M} {ctm₂ : Nat → ConvTmFn N}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), R (cty₁ Φ Γ A B) fun F => cty₂ F Φ Γ A B)
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), R (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (H1 H2 : Ty (d + 1) n)
    (r1 r1' : Dim d) (b1 : Tm d n) (r2 r2' : Dim d) (b2 : Tm d n) :
    R (convNeutCoeHitStep cty₁ ctm₁ Φ Γ H1 H2 r1 r1' b1 r2 r2' b2)
      fun F => convNeutCoeHitStep (cty₂ F) (ctm₂ F) Φ Γ H1 H2 r1 r1' b1 r2 r2' b2 := by
  dsimp only [convNeutCoeHitStep]
  refine Lifts.ite ?_ (L.refl _)
  split
  · exact L.bind (L.and (hTy Φ.dshiftFast Γ.dshiftFast _ _) (hTm Φ Γ _ _ _)) fun _ => by same
  · exact L.bind (L.and (hTy Φ.dshiftFast Γ.dshiftFast _ _)
      (L.and (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
        (L.and (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
          (hTm Φ Γ _ _ _)))) fun _ => by same
  · exact L.bind (L.and (hTy Φ.dshiftFast Γ.dshiftFast _ _)
      (L.and (hTy Φ.dshiftFast (.snoc (.snoc Γ.dshiftFast _) _) _ _)
        (hTm Φ Γ _ _ _))) fun _ => by same
  · exact L.bind (L.and (hTy Φ.dshiftFast Γ.dshiftFast _ _)
      (L.and (hTy Φ.dshiftFast Γ.dshiftFast _ _)
        (L.and (hTy Φ.dshiftFast Γ.dshiftFast _ _)
          (L.and (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
            (L.and (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
              (hTm Φ Γ _ _ _)))))) fun _ => by same
  · same

private theorem convNeutStep_ev {f₁ : Nat} {f₂ : Nat → Nat} (L : Lifts (M := M) (N := N) R) (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {cty₁ : ConvTyFn M} {cty₂ : Nat → ConvTyFn N} {ctm₁ : ConvTmFn M} {ctm₂ : Nat → ConvTmFn N} {cneut₁ : ConvNeutFn M} {cneut₂ : Nat → ConvNeutFn N}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), R (cty₁ Φ Γ A B) fun F => cty₂ F Φ Γ A B)
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), R (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), R (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    R (convNeutStep (cmp := w₁) f₁ S cty₁ ctm₁ cneut₁ Φ Γ t u)
      fun F => convNeutStep (cmp := w₂) (f₂ F) S (cty₂ F) (ctm₂ F) (cneut₂ F) Φ Γ t u := by
  dsimp only [convNeutStep]
  split
  · -- var
    split <;> same
  · -- const
    split <;> same
  · -- app
    split
    · refine L.bind (hNeut Φ Γ _ _) fun o => ?_
      cases o with
      | none => same
      | some Tf =>
          refine L.after (hle.headTy S Φ Γ Tf) fun Tf' => ?_
          split
          · exact L.bind (hTm Φ Γ _ _ _) fun _ => by same
          · same
    · same
  · -- fst
    split
    · refine L.bind (hNeut Φ Γ _ _) fun o => ?_
      cases o with
      | none => same
      | some Tp => exact L.after (hle.headTy S Φ Γ Tp) fun _ => by same
    · same
  · -- snd
    split
    · refine L.bind (hNeut Φ Γ _ _) fun o => ?_
      cases o with
      | none => same
      | some Tp => exact L.after (hle.headTy S Φ Γ Tp) fun _ => by same
    · same
  · -- papp
    split
    · refine Lifts.ite ?_ (L.refl _)
      refine L.bind (hNeut Φ Γ _ _) fun o => ?_
      cases o with
      | none => same
      | some Tp => exact L.after (hle.headTy S Φ Γ Tp) fun _ => by same
    · same
  · -- emptyRec
    split
    · exact L.bind (L.and (hTy Φ (.snoc Γ .empty) _ _) (hTm Φ Γ _ _ .empty)) fun _ => by same
    · same
  · -- boolRec
    split
    · exact L.bind (L.and (hTy Φ (.snoc Γ .bool) _ _)
        (L.and (hTm Φ Γ _ _ .bool)
          (L.and (hTm Φ Γ _ _ _) (hTm Φ Γ _ _ _)))) fun _ => by same
    · same
  · -- natRec
    split
    · exact L.bind (L.and (hTy Φ (.snoc Γ .nat) _ _)
        (L.and (hTm Φ Γ _ _ _)
          (L.and (hTm Φ (.snoc (.snoc Γ .nat) _) _ _ _)
            (hTm Φ Γ _ _ .nat)))) fun _ => by same
    · same
  · -- sumRec
    split
    · refine L.bind (hNeut Φ Γ _ _) fun o => ?_
      cases o with
      | none => same
      | some Ts =>
          refine L.after (hle.headTy S Φ Γ Ts) fun Ts' => ?_
          split
          · exact L.bind (L.and (hTy Φ (.snoc Γ _) _ _)
              (L.and (hTm Φ (.snoc Γ _) _ _ _)
                (hTm Φ (.snoc Γ _) _ _ _))) fun _ => by same
          · same
    · same
  · -- listRec
    split
    · refine L.bind (hNeut Φ Γ _ _) fun o => ?_
      cases o with
      | none => same
      | some Ts =>
          refine L.after (hle.headTy S Φ Γ Ts) fun Ts' => ?_
          split
          · exact L.bind (L.and (hTy Φ (.snoc Γ _) _ _)
              (L.and (hTm Φ Γ _ _ _)
                (hTm Φ (.snoc (.snoc (.snoc Γ _) _) _) _ _ _))) fun _ => by same
          · same
    · same
  · -- s1Rec
    split
    · exact L.bind (L.and (hTy Φ (.snoc Γ .s1) _ _)
        (L.and (hTm Φ Γ _ _ _)
          (L.and (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
            (hTm Φ Γ _ _ .s1)))) fun _ => by same
    · same
  · -- truncRec
    split
    · refine L.bind (hNeut Φ Γ _ _) fun o => ?_
      cases o with
      | none => same
      | some Ts =>
          refine L.after (hle.headTy S Φ Γ Ts) fun Ts' => ?_
          split
          · exact L.bind (L.and (hTy Φ (.snoc Γ _) _ _)
              (L.and (hTm Φ (.snoc Γ _) _ _ _)
                (hTm Φ Γ _ _ _))) fun _ => by same
          · same
    · same
  · -- idRec
    split
    · refine L.bind (hNeut Φ Γ _ _) fun o => ?_
      cases o with
      | none => same
      | some Te =>
          refine L.after (hle.headTy S Φ Γ Te) fun Te' => ?_
          split
          · exact L.bind (L.and (hTy Φ Γ _ _)
              (L.and (hTm Φ Γ _ _ _)
                (L.and (hTy Φ (.snoc (.snoc Γ _) _) _ _)
                  (hTm Φ Γ _ _ _)))) fun _ => by same
          · same
    · same
  · -- quotRec
    split
    · refine L.bind (hNeut Φ Γ _ _) fun o => ?_
      cases o with
      | none => same
      | some Tx =>
          refine L.after (hle.headTy S Φ Γ Tx) fun Tx' => ?_
          split
          · exact L.bind (L.and (hTy Φ (.snoc Γ _) _ _)
              (L.and (hTm Φ (.snoc Γ _) _ _ _)
                (L.and (hTm Φ Γ _ _ _)
                  (hTm Φ Γ _ _ _)))) fun _ => by same
          · same
    · same
  · -- pushoutRec
    split
    · refine L.bind (hNeut Φ Γ _ _) fun o => ?_
      cases o with
      | none => same
      | some Tx =>
          refine L.after (hle.headTy S Φ Γ Tx) fun Tx' => ?_
          split
          · exact L.bind (L.and (hTy Φ (.snoc Γ _) _ _)
              (L.and (hTm Φ (.snoc Γ _) _ _ _)
                (L.and (hTm Φ (.snoc Γ _) _ _ _)
                  (hTm Φ.dshiftFast (.snoc Γ.dshiftFast _) _ _ _)))) fun _ => by same
          · same
    · same
  · -- coeHit
    split
    · exact convNeutCoeHitStep_ev L hTy hTm Φ Γ _ _ _ _ _ _ _ _
    · same
  · -- com
    split
    · exact Lifts.ite (L.bind (L.and (hTy Φ.dshiftFast Γ.dshiftFast _ _)
        (L.and (hTm (_ :: Φ.dshiftFast) Γ.dshiftFast _ _ _)
          (hTm Φ Γ _ _ _))) fun _ => by same) (L.refl _)
    · same
  · -- fhcom
    split
    · exact Lifts.ite (L.bind (L.and (hTy Φ Γ _ _)
        (L.and (hTm (_ :: Φ.dshiftFast) Γ.dshiftFast _ _ _)
          (hTm Φ Γ _ _ _))) fun _ => by same) (L.refl _)
    · same
  · -- unglue
    split
    · rw [hle.glue]
      cases w₂.glue with
      | asWritten => exact Lifts.ite (L.bind (hNeut Φ Γ _ _) fun _ => by same) (L.refl _)
      | evaluated | bodyLevels | everyFace =>
        refine L.bind (L.and
          (L.give (sameEquivWith_ev (fun Φ t => hle.headTm true S Φ Γ t) Φ _ _ _ _))
          (Lifts.ite (L.refl _) (hTy Φ Γ _ _))) fun _ => ?_
        exact Lifts.ite (L.bind (hNeut Φ Γ _ _) fun _ => by same) (L.refl _)
    · same
  · -- non-neutral
    same

private theorem convTmLazy_ev {f₁ : Nat} {f₂ : Nat → Nat} (L : Lifts (M := M) (N := N) R) (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {ctm₁ : ConvTmFn M} {ctm₂ : Nat → ConvTmFn N} {cneut₁ : ConvNeutFn M} {cneut₂ : Nat → ConvNeutFn N}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), R (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), R (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    R (convTmLazy (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u A) fun F => convTmLazy (cmp := w₂) (f₂ F) S (ctm₂ F) (cneut₂ F) Φ Γ t u A := by
  simp only [convTmLazy]
  refine L.after (hle.headTm false S Φ Γ t) fun t1 => ?_
  refine L.after (hle.headTm false S Φ Γ u) fun u1 => ?_
  refine Lifts.ite (L.refl _) ?_
  refine L.after (hle.headTm true S Φ Γ t1) fun t2 => ?_
  refine L.after (hle.headTm true S Φ Γ u1) fun u2 => ?_
  exact convTmCanon_ev L hle S hTm hNeut Φ Γ t2 u2 _

/-- The literal hook is fuel-monotone: `evalNatLit` is (`evalNatLit_le`), so is the lazy path,
    and the guard is syntactic (`M10.0n`). -/
private theorem convNatLit_ev {f₁ : Nat} {f₂ : Nat → Nat} (L : Lifts (M := M) (N := N) R) (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) {k₁ : Unit → M Bool}
    {k₂ : Nat → Unit → N Bool}
    (hk : R (k₁ ()) fun F => k₂ F ()) :
    R (convNatLit (cmp := w₁) f₁ S Φ Γ t u k₁) fun F => convNatLit (cmp := w₂) (f₂ F) S Φ Γ t u (k₂ F) := by
  simp only [convNatLit]
  refine Lifts.ite ?_ hk
  refine L.after (hle.evalNatLit S Φ Γ t) fun
    | some _ => ?_
    | none => hk
  refine L.after (hle.evalNatLit S Φ Γ u) fun
    | some _ => L.refl _
    | none => hk

private theorem convTmDirectCore_ev {f₁ : Nat} {f₂ : Nat → Nat} (L : Lifts (M := M) (N := N) R) (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {ctm₁ : ConvTmFn M} {ctm₂ : Nat → ConvTmFn N} {cneut₁ : ConvNeutFn M} {cneut₂ : Nat → ConvNeutFn N}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), R (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), R (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    R (convTmDirectCore (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u A)
      fun F => convTmDirectCore (cmp := w₂) (f₂ F) S (ctm₂ F) (cneut₂ F) Φ Γ t u A := by
  simp only [convTmDirectCore]
  refine L.after (hle.headTy S Φ Γ A) fun A' => ?_
  split
  · same
  · exact hTm Φ (.snoc Γ _) (.app t.tshiftFast (.var 0)) (.app u.tshiftFast (.var 0)) _
  · exact L.and (hTm Φ Γ (.fst t) (.fst u) _) (hTm Φ Γ (.snd t) (.snd u) _)
  · exact hTm Φ.dshiftFast Γ.dshiftFast (.papp t.dshiftFast (.var 0)) (.papp u.dshiftFast (.var 0)) _
  · exact L.and (hTm (_ :: Φ) Γ t u _) (hTm Φ Γ (.unglue _ _ _ t) (.unglue _ _ _ u) _)
  · exact convNatLit_ev L hle S Φ Γ t u (convTmLazy_ev L hle S hTm hNeut Φ Γ t u _)
  all_goals exact convTmLazy_ev L hle S hTm hNeut Φ Γ t u _

/-- The comparisons that a step calls. The `Bool` is the `tryFast` of `convTmWith`. -/
structure Calls (M : Type → Type) where
  ty : Bool → ConvTyFn M
  tm : Bool → ConvTmFn M
  neut : Bool → ConvNeutFn M

namespace Calls

/-- One step, which calls `c`. -/
def next [cmp : GlueCmp] (fuel : Nat) (S : Sig) (c : Calls M) : Calls M where
  ty fast _ _ Φ Γ A B :=
    convTyStep fast fuel S (c.ty fast) (c.ty false) (c.tm fast) (c.tm false) (c.neut fast) (c.neut false) Φ Γ A B
  tm fast _ _ Φ Γ t u A :=
    convTmStep fast fuel S (c.tm fast) (c.tm false) (c.neut fast) (c.neut false) Φ Γ t u A
  neut fast _ _ Φ Γ t u := convNeutStep fuel S (c.ty fast) (c.tm fast) (c.neut fast) Φ Γ t u

/-- The comparison without a table. -/
def direct [cmp : GlueCmp] (fuel : Nat) (S : Sig) : Calls CheckOutcome where
  ty fast _ _ Φ Γ A B := convTyWith fast fuel S Φ Γ A B
  tm fast _ _ Φ Γ t u A := convTmWith fast fuel S Φ Γ t u A
  neut fast _ _ Φ Γ t u := convNeutWith fast fuel S Φ Γ t u

/-- The comparison with a table. -/
def stored [cmp : GlueCmp] (fuel : Nat) (S : Sig) : Calls Stored where
  ty fast _ _ Φ Γ A B := convTyStored fast fuel S Φ Γ A B
  tm fast _ _ Φ Γ t u A := convTmStored fast fuel S Φ Γ t u A
  neut fast _ _ Φ Γ t u := convNeutStored fast fuel S Φ Γ t u

/-- `c₁` and `c₂` are related by `R` at each question. -/
structure Lift (R : {α : Type} → M α → (Nat → N α) → Prop) (c₁ : Calls M) (c₂ : Nat → Calls N) : Prop where
  ty : ∀ fast {d n} Φ Γ (A B : Ty d n), R (c₁.ty fast Φ Γ A B) fun F => (c₂ F).ty fast Φ Γ A B
  tm : ∀ fast {d n} Φ Γ (t u : Tm d n) (A : Ty d n),
    R (c₁.tm fast Φ Γ t u A) fun F => (c₂ F).tm fast Φ Γ t u A
  neut : ∀ fast {d n} Φ Γ (t u : Tm d n), R (c₁.neut fast Φ Γ t u) fun F => (c₂ F).neut fast Φ Γ t u

end Calls

/-- One step keeps this. -/
theorem Calls.Lift.next {f₁ : Nat} {f₂ : Nat → Nat} (L : Lifts (M := M) (N := N) R) (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig) {c₁ : Calls M}
    {c₂ : Nat → Calls N} (h : Calls.Lift R c₁ c₂) :
    Calls.Lift R (c₁.next (cmp := w₁) f₁ S) fun F => (c₂ F).next (cmp := w₂) (f₂ F) S where
  ty fast d n Φ Γ A B := by
    dsimp only [Calls.next, convTyStep]
    refine Lifts.ite (L.refl _) (Lifts.ite (convTyDirect_ev fast L hle S (h.ty fast) (h.ty false) (h.tm fast) (h.tm false)
      (h.neut fast) (h.neut false) Φ Γ A B) ?_)
    exact L.branches (fun θ =>
      h.ty fast [] (Γ.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ)) (B.dsubstFast (.fn θ))) _
  tm fast d n Φ Γ t u A := by
    have hCore := fun fast (t u : Tm d n) => convTmDirectCore_ev L hle S (h.tm fast) (h.neut fast) Φ Γ t u A
    dsimp only [Calls.next, convTmStep]
    refine Lifts.ite (L.refl _) (Lifts.ite ?_ ?_)
    · simp only [convTmDirect]
      refine Lifts.ite (L.refl _) (Lifts.ite ?_ ?_)
      · refine L.bind (L.neutBool (h.neut fast) Φ Γ _ _) fun okFast => ?_
        exact Lifts.ite (L.refl _) (hCore false _ _)
      · cases unfoldConstHeadOnce S (stripLazyHead Φ t) with
        | none => exact hCore fast _ _
        | some p1 =>
            cases unfoldConstHeadOnce S (stripLazyHead Φ u) with
            | none => exact hCore fast _ _
            | some p2 =>
                exact Lifts.ite (h.tm fast Φ Γ p1.2 _ A) (Lifts.ite (h.tm fast Φ Γ _ p2.2 A) (hCore fast _ _))
    · exact L.branches (fun θ =>
        h.tm fast [] (Γ.dsubstFast (.fn θ)) (t.dsubstFast (.fn θ)) (u.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ))) _
  neut fast d n Φ Γ t u := convNeutStep_ev L hle S (h.ty fast) (h.tm fast) (h.neut fast) Φ Γ t u

end

private theorem direct_ev (S : Sig) : ∀ {f₁ : Nat} {f₂ : Nat → Nat}, MoreFuel w₁ w₂ f₁ f₂ →
    Calls.Lift OutcomeEv (.direct (cmp := w₁) f₁ S) fun F => .direct (cmp := w₂) (f₂ F) S
  | 0, _, _ => ⟨fun _ {_ _} _ _ _ _ => .outOfFuel _ _, fun _ {_ _} _ _ _ _ _ => .outOfFuel _ _,
      fun _ {_ _} _ _ _ _ => .outOfFuel _ _⟩
  | f₁ + 1, f₂, hle => by
      have hle' := hle.exists_succ.1
      have h := (direct_ev S hle').next .outcomeEv hle' S
      exact {
        ty := fun fast _ _ Φ Γ A B => hle.succ (g := fun _ f => convTyWith (cmp := w₂) fast f S Φ Γ A B) (h.ty fast Φ Γ A B)
        tm := fun fast _ _ Φ Γ t u A => hle.succ (g := fun _ f => convTmWith (cmp := w₂) fast f S Φ Γ t u A) (h.tm fast Φ Γ t u A)
        neut := fun fast _ _ Φ Γ t u => hle.succ (g := fun _ f => convNeutWith (cmp := w₂) fast f S Φ Γ t u) (h.neut fast Φ Γ t u) }

/-! ## The table changes no answer -/

/-- Each question in the table has an answer with `P`. -/
def Answers.All (P : (q : Question) → CheckOutcome q.Answer → Prop) : Answers → Prop
  | .none => True
  | .node _ q a even odd => P q a ∧ even.All P ∧ odd.All P

private theorem Answers.find?_all {P : (q : Question) → CheckOutcome q.Answer → Prop} {h : Nat} {q : Question}
    {a : CheckOutcome q.Answer} : ∀ {T : Answers} {k : Nat}, T.All P → T.find? h q k = some a → P q a
  | .none, _, _, e => by cases e
  | .node h' q' a' even odd, k, ⟨h1, h2, h3⟩, e => by
      unfold find? at e
      split at e
      · split at e
        · rename_i hq; subst hq; cases e; exact h1
        · split at e
          · exact find?_all h2 e
          · exact find?_all h3 e
      · split at e
        · exact find?_all h2 e
        · exact find?_all h3 e

private theorem Answers.add_all {P : (q : Question) → CheckOutcome q.Answer → Prop} {h : Nat} {q : Question}
    {a : CheckOutcome q.Answer} (hP : P q a) :
    ∀ {T T' : Answers} {k : Nat}, T.All P → T.add h q a k = some T' → T'.All P
  | .none, _, _, _, e => by cases e; exact ⟨hP, trivial, trivial⟩
  | .node h' q' a' even odd, T', k, ⟨h1, h2, h3⟩, e => by
      unfold add at e
      split at e
      · cases e
      · split at e
        · obtain ⟨T, e1, rfl⟩ := Option.map_eq_some_iff.mp e
          exact ⟨h1, add_all hP h2 e1, h3⟩
        · obtain ⟨T, e1, rfl⟩ := Option.map_eq_some_iff.mp e
          exact ⟨h1, h2, add_all hP h3 e1⟩

/-- What `a` decides, the comparison without a table decides in the same way with enough fuel. -/
private def Agrees [GlueCmp] (S : Sig) (q : Question) (a : CheckOutcome q.Answer) : Prop :=
  OutcomeEv a fun F => q.direct F S

/-- `a` is an answer to `q`, the one that the comparison without a table gives. -/
private def Answered [GlueCmp] (S : Sig) (q : Question) (a : CheckOutcome q.Answer) : Prop :=
  (∀ s, a ≠ .outOfFuel s) ∧ Agrees S q a

/-- No question has two answers. -/
private theorem Agrees.eq [GlueCmp] {S : Sig} {q : Question} {a b : CheckOutcome q.Answer} (ha : Agrees S q a)
    (na : ∀ s, a ≠ .outOfFuel s) (hb : Answered S q b) : a = b := by
  have ⟨F, ha⟩ := ha
  have ⟨nb, G, hb⟩ := hb
  have ha := ha (F + G) (Nat.le_add_right F G)
  have hb := hb (F + G) (Nat.le_add_left G F)
  cases a with
  | outOfFuel s => exact absurd rfl (na s)
  | _ =>
      cases b with
      | outOfFuel s => exact absurd rfl (nb s)
      | _ => dsimp only [OutcomeLe] at ha hb; exact ha.symm.trans hb

/-- With a table of answers that agree, `x` decides nothing else than `y`, and leaves a table like this. -/
private def StoredEv [GlueCmp] (S : Sig) {α : Type} (x : Stored α) (y : Nat → CheckOutcome α) : Prop :=
  ∀ T : Table, T.answers.All (Answered S) → OutcomeEv (x T).1 y ∧ (x T).2.answers.All (Answered S)

private theorem _root_.Feijoa.Kernel.OutcomeEv.bind_ok {α β : Type} {a : α} {y : Nat → CheckOutcome α}
    {b : CheckOutcome β} {g : Nat → α → CheckOutcome β} (hy : OutcomeEv (.ok a) y)
    (hb : OutcomeEv b fun F => g F a) : OutcomeEv b fun F => (y F).bind (g F) := by
  have ⟨F, hy⟩ := hy
  have ⟨G, hb⟩ := hb
  refine ⟨F + G, fun F' h => ?_⟩
  show OutcomeLe b ((y F').bind (g F'))
  rw [(hy F' (Nat.le_trans (Nat.le_add_right F G) h)).ok_eq rfl]
  exact hb F' (Nat.le_trans (Nat.le_add_left G F) h)

private theorem _root_.Feijoa.Kernel.OutcomeEv.bind_error {α β : Type} {e : KernelError} {y : Nat → CheckOutcome α}
    {g : Nat → α → CheckOutcome β} (hy : OutcomeEv (.error e) y) : OutcomeEv (.error e) fun F => (y F).bind (g F) := by
  have ⟨F, hy⟩ := hy
  refine ⟨F, fun F' h => ?_⟩
  show OutcomeLe _ ((y F').bind (g F'))
  rw [(hy F' h).error_eq rfl]
  exact .refl _

private theorem storedEv_lifts [GlueCmp] (S : Sig) : Lifts (M := Stored) (N := CheckOutcome) (StoredEv S) where
  give h T hT := ⟨h, hT⟩
  bind {α β x y f g} hx hf T hT := by
    have ⟨h1, h2⟩ := hx T hT
    show OutcomeEv (Steps.bind x f T).1 _ ∧ (Steps.bind x f T).2.answers.All _
    dsimp only [Steps.bind]
    split <;> rename_i e <;> rw [e] at h1 h2
    · rename_i a T'
      have ⟨h3, h4⟩ := hf a T' h2
      exact ⟨h1.bind_ok h3, h4⟩
    · exact ⟨h1.bind_error, h2⟩
    · exact ⟨.outOfFuel _ _, h2⟩

private theorem direct_ev' {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig) (q : Question) :
    OutcomeEv (q.direct (cmp := w₁) f₁ S) fun F => q.direct (cmp := w₂) (f₂ F) S := by
  have h := direct_ev S hle
  cases q with
  | ty fast Φ Γ A B => exact h.ty fast Φ Γ A B
  | tm fast Φ Γ t u A => exact h.tm fast Φ Γ t u A
  | neut fast Φ Γ t u => exact h.neut fast Φ Γ t u

/-- The two ways of evaluating agree on the answers, with enough fuel. -/
private theorem Agrees.other {S : Sig} {q : Question} {a : CheckOutcome q.Answer} (hw : GlueCmp.SameButHead w₁ w₂)
    (h : @Agrees w₁ S q a) : @Agrees w₂ S q a := by
  have ⟨F, h⟩ := h
  have ⟨G, h'⟩ := direct_ev' (.of_same hw F) S q
  exact ⟨G, fun F' hF => (h F (Nat.le_refl F)).trans (h' F' hF)⟩

private theorem cast_ev {α β : Type} (h : β = α) {x : Nat → CheckOutcome β} {y : Nat → CheckOutcome α}
    (e : ∀ F, y F = h ▸ x F) (a : CheckOutcome β) : OutcomeEv a x ↔ OutcomeEv (h ▸ a) y := by
  subst h; rw [show y = x from funext e]

private theorem cast_ne {α β : Type} (h : β = α) (a : CheckOutcome β) :
    (∀ s, a ≠ .outOfFuel s) ↔ ∀ s, h ▸ a ≠ (.outOfFuel s : CheckOutcome α) := by subst h; exact .rfl

/-- A question and the one without the variables that it doesn't read have the same answers. -/
private theorem answered_trim [cmp : GlueCmp] {S : Sig} {k : Nat} {q q' : Question} (e : q.trim k = some q')
    (a : CheckOutcome q'.Answer) : Answered S q' a ↔ Answered S q (q.trim_answer e ▸ a) := by
  let w : GlueCmp := { cmp with head := .terms }
  have h1 : GlueCmp.SameButHead cmp w := ⟨rfl, rfl⟩
  have h2 : GlueCmp.SameButHead w cmp := ⟨rfl, rfl⟩
  have h := cast_ev (q.trim_answer e) (fun F => Question.trim_direct (cmp := w) rfl F S e) a
  exact and_congr (cast_ne _ a) ⟨fun ha => Agrees.other h2 (h.mp (Agrees.other h1 ha)),
    fun ha => Agrees.other h2 (h.mpr (Agrees.other h1 ha))⟩

private theorem cast_cast {α β : Type} (h : β = α) (a : CheckOutcome α) : h ▸ (h.symm ▸ a : CheckOutcome β) = a := by
  subst h; rfl

private theorem keep_all [GlueCmp] {S : Sig} {q : Question} {a : CheckOutcome q.Answer} (ha : Answered S q a) {T : Table}
    (hT : T.answers.All (Answered S)) :
    (Stored.keep q a T).1 = a ∧ (Stored.keep q a T).2.answers.All (Answered S) := by
  unfold Stored.keep
  split
  · exact ⟨rfl, hT⟩
  · split
    · exact ⟨rfl, hT⟩
    · rename_i q' e
      dsimp only
      split
      · rename_i e'
        exact ⟨rfl, Answers.add_all ((answered_trim e _).mpr (by rw [cast_cast]; exact ha)) hT e'⟩
      · exact ⟨rfl, hT⟩

private theorem find_all [GlueCmp] {S : Sig} {q : Question} {a : CheckOutcome q.Answer} {T : Table}
    (hT : T.answers.All (Answered S)) (e : Stored.find q T = some a) : Answered S q a := by
  unfold Stored.find at e
  split at e
  · cases e
  split at e
  · cases e
  rename_i e'
  dsimp only at e
  split at e <;> cases e
  rename_i e
  exact (answered_trim e' _).mp (Answers.find?_all hT e)

private theorem StoredEv.visit [GlueCmp] {S : Sig} {q : Question} {x : Stored q.Answer}
    (hx : StoredEv S x fun F => q.direct F S) : StoredEv S (Stored.visit q x) fun F => q.direct F S := by
  intro T hT
  unfold Stored.visit
  split
  · rename_i a e; exact ⟨(find_all hT e).2, hT⟩
  · have h := hx T.next hT
    split
    · rename_i e; rw [e] at h; exact ⟨.outOfFuel _ _, h.2⟩
    · rename_i hne e; rw [e] at h
      have h' := keep_all ⟨hne, h.1⟩ h.2
      exact ⟨h'.1.symm ▸ h.1, h'.2⟩

private theorem stored_ev [cmp : GlueCmp] (S : Sig) : ∀ fuel, Calls.Lift (StoredEv S) (.stored fuel S) fun F => .direct F S
  | 0 => ⟨fun _ {_ _} _ _ _ _ _ h => ⟨.outOfFuel _ _, h⟩, fun _ {_ _} _ _ _ _ _ _ h => ⟨.outOfFuel _ _, h⟩,
      fun _ {_ _} _ _ _ _ _ h => ⟨.outOfFuel _ _, h⟩⟩
  | fuel + 1 => by
      have h := (stored_ev S fuel).next (storedEv_lifts S) (f₂ := id) (.inl ⟨.refl cmp, fuel, fun _ h => h⟩) S
      exact {
        ty := fun fast _ _ Φ Γ A B => .visit (q := .ty fast Φ Γ A B) fun T hT => (h.ty fast Φ Γ A B T hT).imp .pred id
        tm := fun fast _ _ Φ Γ t u A => .visit (q := .tm fast Φ Γ t u A) fun T hT => (h.tm fast Φ Γ t u A T hT).imp .pred id
        neut := fun fast _ _ Φ Γ t u => .visit (q := .neut fast Φ Γ t u) fun T hT => (h.neut fast Φ Γ t u T hT).imp .pred id }

private theorem direct_agrees [cmp : GlueCmp] (S : Sig) (fuel : Nat) (q : Question) : Agrees S q (q.direct fuel S) :=
  direct_ev' (f₂ := id) (.inl ⟨.refl cmp, fuel, fun _ h => h⟩) S q

private theorem stored_agrees [GlueCmp] (S : Sig) (fuel : Nat) (q : Question) :
    Agrees S q (q.stored fuel S Stored.start).1 := by
  have h := stored_ev S fuel
  cases q with
  | ty fast Φ Γ A B => exact (h.ty fast Φ Γ A B Stored.start trivial).1
  | tm fast Φ Γ t u A => exact (h.tm fast Φ Γ t u A Stored.start trivial).1
  | neut fast Φ Γ t u => exact (h.neut fast Φ Γ t u Stored.start trivial).1

/-- What `x` decides, `y` decides in the same way with every table whose answers are right. -/
private def Kept [GlueCmp] (S : Sig) {α : Type} (x : CheckOutcome α) (y : Nat → Stored α) : Prop :=
  (∀ s, x ≠ .outOfFuel s) → ∃ F, ∀ F', F ≤ F' → ∀ T : Table, T.answers.All (Answered S) →
    (y F' T).1 = x ∧ (y F' T).2.answers.All (Answered S)

private theorem kept_lifts [GlueCmp] (S : Sig) : Lifts (M := CheckOutcome) (N := Stored) (Kept S) where
  give {α o y} h hne := by
    have ⟨F, h⟩ := h
    refine ⟨F, fun F' hF T hT => ⟨?_, hT⟩⟩
    have h := h F' hF
    cases o with
    | outOfFuel s => exact absurd rfl (hne s)
    | ok a => exact h.ok_eq rfl
    | error e => exact h.error_eq rfl
  bind {α β x y f g} hx hf hne := by
    cases x with
    | outOfFuel s => exact absurd rfl (hne s)
    | error e =>
        have ⟨F, hx⟩ := hx (fun _ h => by cases h)
        refine ⟨F, fun F' hF T hT => ?_⟩
        have ⟨h1, h2⟩ := hx F' hF T hT
        dsimp only [Steps.bind]
        split <;> rename_i e' <;> rw [e'] at h1 h2 <;> cases h1
        exact ⟨rfl, h2⟩
    | ok a =>
        have ⟨F, hx⟩ := hx (fun _ h => by cases h)
        have ⟨G, hf⟩ := hf a hne
        refine ⟨F + G, fun F' h T hT => ?_⟩
        have ⟨h1, h2⟩ := hx F' (Nat.le_trans (Nat.le_add_right F G) h) T hT
        dsimp only [Steps.bind]
        split <;> rename_i e' <;> rw [e'] at h1 h2 <;> cases h1
        exact hf F' (Nat.le_trans (Nat.le_add_left G F) h) _ h2

private theorem Kept.visit [GlueCmp] {S : Sig} {q : Question} {o : CheckOutcome q.Answer} {x : Stored q.Answer}
    (ho : Agrees S q o) (hx : Kept S o fun _ => x) : Kept S o fun _ => Stored.visit q x := by
  intro hne
  have ⟨F, h⟩ := hx hne
  refine ⟨0, fun _ _ T hT => ?_⟩
  dsimp only [Stored.visit]
  split
  · rename_i a e; exact ⟨(ho.eq hne (find_all hT e)).symm, hT⟩
  · have ⟨h1, h2⟩ := h F (Nat.le_refl F) T.next hT
    dsimp only at h1 h2
    split
    · rename_i s _ e; rw [e] at h1; exact absurd h1.symm (hne s)
    · rename_i e; rw [e] at h1 h2; dsimp only at h1; subst h1
      exact keep_all ⟨hne, ho⟩ h2

/-- The table loses nothing. -/
private theorem direct_kept [cmp : GlueCmp] (S : Sig) : ∀ fuel, Calls.Lift (Kept S) (.direct fuel S) fun _ => .stored fuel S
  | 0 => ⟨fun _ {_ _} _ _ _ _ h => absurd rfl (h _), fun _ {_ _} _ _ _ _ _ h => absurd rfl (h _),
      fun _ {_ _} _ _ _ _ h => absurd rfl (h _)⟩
  | fuel + 1 => by
      have h := (direct_kept S fuel).next (kept_lifts S) (.of_le (c₁ := cmp) (c₂ := cmp) (Nat.le_refl fuel)) S
      exact {
        ty := fun fast _ _ Φ Γ A B => .visit (q := .ty fast Φ Γ A B) (direct_agrees S (fuel + 1) _) (h.ty fast Φ Γ A B)
        tm := fun fast _ _ Φ Γ t u A => .visit (q := .tm fast Φ Γ t u A) (direct_agrees S (fuel + 1) _) (h.tm fast Φ Γ t u A)
        neut := fun fast _ _ Φ Γ t u => .visit (q := .neut fast Φ Γ t u) (direct_agrees S (fuel + 1) _) (h.neut fast Φ Γ t u) }

/-- What `x` decides, `y` decides in the same way and with the same table. -/
private def Same {α : Type} (x : Stored α) (y : Nat → Stored α) : Prop :=
  ∀ T : Table, (∀ s, (x T).1 ≠ .outOfFuel s) → ∃ F, ∀ F', F ≤ F' → y F' T = x T

private theorem same_lifts : Lifts (M := Stored) (N := Stored) Same where
  give {α o y} h T hne := by
    have ⟨F, h⟩ := h
    refine ⟨F, fun F' hF => ?_⟩
    have h := h F' hF
    show (y F', T) = (o, T)
    cases o with
    | outOfFuel s => exact absurd rfl (hne s)
    | ok a => rw [h.ok_eq rfl]
    | error e => rw [h.error_eq rfl]
  bind {α β x y f g} hx hf T hne := by
    dsimp only [Steps.bind] at hne ⊢
    cases e : x T with
    | mk o T' =>
        rw [e] at hne
        cases o with
        | outOfFuel s => exact absurd rfl (hne s)
        | error e' =>
            have ⟨F, hx⟩ := hx T (by rw [e]; exact fun _ h => by cases h)
            exact ⟨F, fun F' hF => by rw [hx F' hF, e]⟩
        | ok a =>
            have ⟨F, hx⟩ := hx T (by rw [e]; exact fun _ h => by cases h)
            have ⟨G, hf⟩ := hf a T' hne
            exact ⟨F + G, fun F' h => by
              rw [hx F' (Nat.le_trans (Nat.le_add_right F G) h), e]
              exact hf F' (Nat.le_trans (Nat.le_add_left G F) h)⟩

private theorem Same.visit {q : Question} {x y : Stored q.Answer} (h : Same x fun _ => y) :
    Same (Stored.visit q x) fun _ => Stored.visit q y := by
  intro T hne
  refine ⟨0, fun _ _ => ?_⟩
  dsimp only [Stored.visit] at hne ⊢
  cases e : Stored.find q T with
  | some a => rfl
  | none =>
      rw [e] at hne
      have ⟨F, h⟩ := h T.next (fun s e => by
        dsimp only at hne
        split at hne
        · exact hne _ rfl
        · rename_i hs e'; rw [e'] at e; exact hs s e)
      have h := h F (Nat.le_refl F)
      dsimp only at h ⊢
      rw [h]

/-- More fuel changes no answer, and a later way of computing numbers does not either. -/
private theorem stored_same [GlueCmp.Le w₁ w₂] (S : Sig) :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ → Calls.Lift Same (.stored (cmp := w₁) f₁ S) fun _ => .stored (cmp := w₂) f₂ S
  | 0, _, _ => ⟨fun _ {_ _} _ _ _ _ _ h => absurd rfl (h _), fun _ {_ _} _ _ _ _ _ _ h => absurd rfl (h _),
      fun _ {_ _} _ _ _ _ _ h => absurd rfl (h _)⟩
  | f₁ + 1, f₂ + 1, hle => by
      have h := (stored_same S (Nat.le_of_succ_le_succ hle)).next same_lifts (.of_le (c₁ := w₁) (c₂ := w₂) (Nat.le_of_succ_le_succ hle)) S
      exact {
        ty := fun fast _ _ Φ Γ A B => .visit (q := .ty fast Φ Γ A B) (h.ty fast Φ Γ A B)
        tm := fun fast _ _ Φ Γ t u A => .visit (q := .tm fast Φ Γ t u A) (h.tm fast Φ Γ t u A)
        neut := fun fast _ _ Φ Γ t u => .visit (q := .neut fast Φ Γ t u) (h.neut fast Φ Γ t u) }

private theorem direct_le_stored [cmp : GlueCmp] (fuel : Nat) (S : Sig) (q : Question) :
    OutcomeLe (q.direct fuel S) (q.stored fuel S Stored.start).1 := by
  have h : Kept S (q.direct fuel S) fun _ => q.stored fuel S := by
    have h := direct_kept S fuel
    cases q with
    | ty fast Φ Γ A B => exact h.ty fast Φ Γ A B
    | tm fast Φ Γ t u A => exact h.tm fast Φ Γ t u A
    | neut fast Φ Γ t u => exact h.neut fast Φ Γ t u
  generalize q.direct fuel S = o at h ⊢
  cases o with
  | outOfFuel _ => trivial
  | _ => have ⟨F, h⟩ := h (fun _ h => by cases h); exact (h F (Nat.le_refl F) Stored.start trivial).1

private theorem stored_le [GlueCmp.Le w₁ w₂] {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) (q : Question) :
    OutcomeLe (q.stored (cmp := w₁) f₁ S Stored.start).1 (q.stored (cmp := w₂) f₂ S Stored.start).1 := by
  have h : Same (q.stored (cmp := w₁) f₁ S) fun _ => q.stored (cmp := w₂) f₂ S := by
    have h := stored_same (w₁ := w₁) (w₂ := w₂) S hle
    cases q with
    | ty fast Φ Γ A B => exact h.ty fast Φ Γ A B
    | tm fast Φ Γ t u A => exact h.tm fast Φ Γ t u A
    | neut fast Φ Γ t u => exact h.neut fast Φ Γ t u
  have h := h Stored.start
  generalize q.stored (cmp := w₁) f₁ S Stored.start = r at h ⊢
  obtain ⟨o, T⟩ := r
  cases o with
  | outOfFuel _ => trivial
  | _ => have ⟨F, h⟩ := h (fun _ h => by cases h); exact congrArg Prod.fst (h F (Nat.le_refl F))

private theorem direct_le_answer [cmp : GlueCmp] (fuel : Nat) (S : Sig) (q : Question) :
    OutcomeLe (q.direct fuel S) (answer fuel S q) := by
  unfold answer
  split
  · exact direct_le_stored fuel S q
  · exact .refl _

private theorem answer_agrees [cmp : GlueCmp] (fuel : Nat) (S : Sig) (q : Question) : Agrees S q (answer fuel S q) := by
  unfold answer
  split
  · exact stored_agrees S fuel q
  · exact direct_agrees S fuel q

private theorem stores_iff {w : GlueCmp} : w.stores = true ↔ w.lit ≠ .unrolled ∧ w.head = .shared := by
  obtain ⟨g, l, s⟩ := w
  cases l <;> cases s <;> simp [GlueCmp.stores]

private theorem answer_le [hw : GlueCmp.Le w₁ w₂] {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) (q : Question) :
    OutcomeLe (answer (cmp := w₁) f₁ S q) (answer (cmp := w₂) f₂ S q) := by
  have hd := (direct_ev' (.of_le hle) S q (w₁ := w₁) (w₂ := w₂)).le
  cases h : w₁.stores with
  | false =>
      have e : answer (cmp := w₁) f₁ S q = q.direct (cmp := w₁) f₁ S := by unfold answer; rw [h]
      rw [e]
      exact hd.trans (direct_le_answer (cmp := w₂) f₂ S q)
  | true =>
      have ⟨l₁, h₁⟩ := stores_iff.mp h
      have h₂ : w₂.stores = true := by
        refine stores_iff.mpr ⟨fun l₂ => ?_, hw.head h₁⟩
        have hl := hw.lit
        rw [l₂] at hl
        cases l : w₁.lit <;> first | exact l₁ l | (rw [l] at hl; exact absurd hl (by decide))
      unfold answer
      rw [h, h₂]
      exact stored_le hle S q

private theorem answer_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig) (q : Question) :
    OutcomeEv (answer (cmp := w₁) f₁ S q) fun F => answer (cmp := w₂) (f₂ F) S q := by
  rcases hle with ⟨hw, F, h⟩ | ⟨hw, h⟩
  · exact ⟨F, fun F' hF => answer_le (h F' hF) S q⟩
  · have ⟨F, ha⟩ := answer_agrees (cmp := w₁) f₁ S q
    have ⟨G, hd⟩ := direct_ev' (f₁ := F) (.inr ⟨hw, h⟩) S q
    exact ⟨G, fun F' hF => ((ha F (Nat.le_refl F)).trans (hd F' hF)).trans (direct_le_answer (cmp := w₂) _ S q)⟩

/-- **The table loses nothing:** what the comparison without a table decides, `convTy` decides in the same way with the
    same fuel. -/
theorem convTyWith_le_convTy [GlueCmp] (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTyWith true fuel S Φ Γ A B) (convTy fuel S Φ Γ A B) :=
  direct_le_answer fuel S (.ty true Φ Γ A B)

/-- `convTyWith_le_convTy` for terms. -/
theorem convTmWith_le_convTm [GlueCmp] (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n)
    (A : Ty d n) : OutcomeLe (convTmWith true fuel S Φ Γ t u A) (convTm fuel S Φ Γ t u A) :=
  direct_le_answer fuel S (.tm true Φ Γ t u A)

/-- **The table adds nothing:** what `convTy` decides, the comparison without a table decides in the same way with
    enough fuel. -/
theorem convTy_ev_convTyWith [GlueCmp] (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeEv (convTy fuel S Φ Γ A B) fun F => convTyWith true F S Φ Γ A B :=
  answer_agrees fuel S (.ty true Φ Γ A B)

/-- `convTy_ev_convTyWith` for terms. -/
theorem convTm_ev_convTmWith [GlueCmp] (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n)
    (A : Ty d n) : OutcomeEv (convTm fuel S Φ Γ t u A) fun F => convTmWith true F S Φ Γ t u A :=
  answer_agrees fuel S (.tm true Φ Γ t u A)

theorem convTyWith_refl [GlueCmp] (fast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) : convTyWith fast (fuel + 1) S Φ Γ A A = .ok true := by
  simp [convTyWith, convTyStep, Steps.done_outcome]

theorem convTmWith_refl [GlueCmp] (fast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) (A : Ty d n) : convTmWith fast (fuel + 1) S Φ Γ t t A = .ok true := by
  simp [convTmWith, convTmStep, Steps.done_outcome]

theorem convTyWith_mono_ok [GlueCmp] {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {fast : Bool} {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {b : Bool}
    (h : convTyWith fast f₁ S Φ Γ A B = .ok b) : convTyWith fast f₂ S Φ Γ A B = .ok b :=
  ((direct_ev S (.of_le hle)).ty fast Φ Γ A B).le.ok_eq h

theorem convTmWith_mono_ok [GlueCmp] {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {fast : Bool} {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} {b : Bool}
    (h : convTmWith fast f₁ S Φ Γ t u A = .ok b) : convTmWith fast f₂ S Φ Γ t u A = .ok b :=
  ((direct_ev S (.of_le hle)).tm fast Φ Γ t u A).le.ok_eq h

theorem convTy_refl [GlueCmp] (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) : convTy (fuel + 1) S Φ Γ A A = .ok true :=
  (convTyWith_le_convTy _ S Φ Γ A A).ok_eq (convTyWith_refl _ _ S Φ Γ A)

theorem convTm_refl [GlueCmp] (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) (A : Ty d n) : convTm (fuel + 1) S Φ Γ t t A = .ok true :=
  (convTmWith_le_convTm _ S Φ Γ t t A).ok_eq (convTmWith_refl _ _ S Φ Γ t A)

theorem convTm_cbot [GlueCmp] (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (A : Ty d n) : convTm (fuel + 1) S (.cbot :: Φ) Γ t u A = .ok true :=
  (convTmWith_le_convTm _ S _ Γ t u A).ok_eq (convTmWith_cbot fuel S Φ Γ t u A)

theorem convTy_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeEv (convTy (cmp := w₁) f₁ S Φ Γ A B) fun F => convTy (cmp := w₂) (f₂ F) S Φ Γ A B :=
  answer_ev hle S (.ty true Φ Γ A B)

theorem convTm_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeEv (convTm (cmp := w₁) f₁ S Φ Γ t u A) fun F => convTm (cmp := w₂) (f₂ F) S Φ Γ t u A :=
  answer_ev hle S (.tm true Φ Γ t u A)

section
variable [GlueCmp.Le w₁ w₂]

theorem convTy_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTy (cmp := w₁) f₁ S Φ Γ A B) (convTy (cmp := w₂) f₂ S Φ Γ A B) :=
  answer_le hle S (.ty true Φ Γ A B)

/-- **Nothing is lost:** more fuel does not change an answer of the comparison, and neither does the
    way of computing with numbers or of sharing. What is accepted by unrolling every operation
    (`LitWay.unrolled`), or with the closed forms of before (`LitWay.noLoops`), is accepted with closed forms, with
    the same fuel. -/
theorem convTm_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTm (cmp := w₁) f₁ S Φ Γ t u A) (convTm (cmp := w₂) f₂ S Φ Γ t u A) :=
  answer_le hle S (.tm true Φ Γ t u A)

/-- `convTy_le` for the definitions alone and the closed forms. -/
theorem convTy_closed (g : GlueWay) (w : HeadWay) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTy (cmp := ⟨g, .unrolled, w⟩) f₁ S Φ Γ A B)
      (convTy (cmp := ⟨g, .closed, w⟩) f₂ S Φ Γ A B) :=
  convTy_le hle S Φ Γ A B

/-- `convTm_le` for the definitions alone and the closed forms. -/
theorem convTm_closed (g : GlueWay) (w : HeadWay) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTm (cmp := ⟨g, .unrolled, w⟩) f₁ S Φ Γ t u A)
      (convTm (cmp := ⟨g, .closed, w⟩) f₂ S Φ Γ t u A) :=
  convTm_le hle S Φ Γ t u A

/-- `convTy_le` for the closed forms of before and those of now. -/
theorem convTy_noLoops (g : GlueWay) (w : HeadWay) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTy (cmp := ⟨g, .noLoops, w⟩) f₁ S Φ Γ A B)
      (convTy (cmp := ⟨g, .closed, w⟩) f₂ S Φ Γ A B) :=
  convTy_le hle S Φ Γ A B

/-- `convTm_le` for the closed forms of before and those of now. -/
theorem convTm_noLoops (g : GlueWay) (w : HeadWay) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTm (cmp := ⟨g, .noLoops, w⟩) f₁ S Φ Γ t u A)
      (convTm (cmp := ⟨g, .closed, w⟩) f₂ S Φ Γ t u A) :=
  convTm_le hle S Φ Γ t u A

theorem convNeut_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convNeut (cmp := w₁) f₁ S Φ Γ t u) (convNeut (cmp := w₂) f₂ S Φ Γ t u) :=
  ((direct_ev S (.of_le hle)).neut true Φ Γ t u).le

end

variable [cmp : GlueCmp]

theorem convTy_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTy f₁ S Φ Γ A B) (convTy f₂ S Φ Γ A B) :=
  convTy_le hle S Φ Γ A B

theorem convTm_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTm f₁ S Φ Γ t u A) (convTm f₂ S Φ Γ t u A) :=
  convTm_le hle S Φ Γ t u A

theorem convNeut_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convNeut f₁ S Φ Γ t u) (convNeut f₂ S Φ Γ t u) :=
  convNeut_le hle S Φ Γ t u

theorem convTy_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {b : Bool}
    (h : convTy f₁ S Φ Γ A B = .ok b) : convTy f₂ S Φ Γ A B = .ok b :=
  (convTy_mono hle S Φ Γ A B).ok_eq h

theorem convTm_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} {b : Bool}
    (h : convTm f₁ S Φ Γ t u A = .ok b) : convTm f₂ S Φ Γ t u A = .ok b :=
  (convTm_mono hle S Φ Γ t u A).ok_eq h

theorem convNeut_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {res : Option (Ty d n)}
    (h : convNeut f₁ S Φ Γ t u = .ok res) : convNeut f₂ S Φ Γ t u = .ok res :=
  (convNeut_mono hle S Φ Γ t u).ok_eq h

end Feijoa.Kernel
