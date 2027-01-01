import Feijoa.Kernel.Conv.Core
import Feijoa.Kernel.Eval.MoreFuel

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules


/-! ## Fuel Monotonicity & Fast Syntactic Reflexivity -/

theorem convTy_refl [GlueCmp] (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) : convTy (fuel + 1) S Φ Γ A A = .ok true := by
  simp [convTy, convTyWith, convTyStep]

theorem convTm_refl [GlueCmp] (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) (A : Ty d n) : convTm (fuel + 1) S Φ Γ t t A = .ok true := by
  simp [convTm, convTmWith, convTmStep]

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

theorem convTm_cbot (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (A : Ty d n) : convTm (fuel + 1) S (.cbot :: Φ) Γ t u A = .ok true := by
  simp only [convTm, convTmWith, convTmStep]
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

theorem convTm_papp_plam_const (S : Sig) {d n : Nat} (Φ : FaceCtx (d + 1)) (Γ : Ctx (d + 1) n)
    {a0 : Tm d n} (hn : noLazyHead a0 = true) (A : Ty (d + 1) n) :
    convTm 2 S Φ Γ (.papp (Tm.plam a0.dshift).dshift (.var 0)) a0.dshift A = .ok true := by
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
    simp only [convTmDirect, h1, h2, ite_true]
  simp only [convTm, convTmWith, convTmStep]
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
            simp only [convTmDirect, h1, h2, ite_true]
        | cons _ _ => cases hemp
    · refine convBranches_ok_true (fun θ => ?_) _
      unfold_fast
      split
      · rfl
      · simp only [List.isEmpty_nil, ↓reduceIte]
        exact hdirect (Γ.dsubst θ) θ (A.dsubst θ)

private theorem convAnd_ev {a₁ b₁ : CheckOutcome Bool} {a₂ b₂ : Nat → CheckOutcome Bool}
    (ha : OutcomeEv a₁ a₂) (hb : OutcomeEv b₁ b₂) :
    OutcomeEv (convAnd a₁ fun _ => b₁) fun F => convAnd (a₂ F) fun _ => b₂ F := by
  refine ha.bind fun ok => ?_
  cases ok
  · exact .refl _
  · exact hb

private theorem convBranches_ev {α : Type} {f₁ : α → CheckOutcome Bool} {f₂ : Nat → α → CheckOutcome Bool}
    (hf : ∀ x, OutcomeEv (f₁ x) fun F => f₂ F x) :
    ∀ xs : List α, OutcomeEv (convBranches xs f₁) fun F => convBranches xs (f₂ F)
  | [] => .refl _
  | x :: xs => convAnd_ev (hf x) (convBranches_ev hf xs)

private theorem convNeutBool_ev {c₁ : ConvNeutFn} {c₂ : Nat → ConvNeutFn}
    (hc : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeEv (c₁ Φ Γ t u) fun F => c₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeEv (convNeutBool c₁ Φ Γ t u) fun F => convNeutBool (c₂ F) Φ Γ t u := by
  refine (hc Φ Γ t u).bind fun res => ?_
  cases res <;> exact .refl _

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

private theorem convTmCanonCore_u_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {ctm₁ : ConvTmFn} {ctm₂ : Nat → ConvTmFn} {cneut₁ : ConvNeutFn} {cneut₂ : Nat → ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeEv (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeEv (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (l : Lvl) :
    OutcomeEv (convTmCanonCore (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u (.u l))
      fun F => convTmCanonCore (cmp := w₂) (f₂ F) S (ctm₂ F) (cneut₂ F) Φ Γ t u (.u l) := by
  have hnb : ∀ {t' u' : Tm d n},
      OutcomeEv (convNeutBool cneut₁ Φ Γ t' u') fun F => convNeutBool (cneut₂ F) Φ Γ t' u' :=
    fun {_ _} => convNeutBool_ev hNeut Φ Γ _ _
  dsimp only [convTmCanonCore]
  split
  · split <;> first | exact .refl _ | exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine (inferCodeLvl_ev hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_ev hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_ev hle S Φ Γ b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_ev hle S Φ Γ b2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_ev (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ Γ b1 b2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine (inferCodeLvl_ev hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_ev hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_ev hle S Φ (.snoc Γ (.el a1)) b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_ev hle S Φ (.snoc Γ (.el a2)) b2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_ev (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine (inferCodeLvl_ev hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_ev hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_ev hle S Φ (.snoc Γ (.el a1)) b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_ev hle S Φ (.snoc Γ (.el a2)) b2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_ev (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 u0 v0 =>
      split
      · next a2 u1 v1 =>
          exact convAnd_ev (hTm Φ.dshiftFast Γ.dshiftFast a1 a2 (.u l))
            (convAnd_ev (hTm Φ Γ u0 u1 (.el (a1.dsubst1Fast .zero)))
              (hTm Φ Γ v0 v1 (.el (a1.dsubst1Fast .one))))
      · exact hnb
  · next φ1 t1 e1 b1 =>
      split
      · next φ2 t2 e2 b2 =>
          exact .ite
            (convAnd_ev (hTm (φ1 :: Φ) Γ t1 t2 (.u l))
              (convAnd_ev (hTm Φ Γ b1 b2 (.u l))
                (hTm (φ1 :: Φ) Γ e1 e2 (equivTyFast (.el t1) (.el b1)))))
            (.refl _)
      · exact hnb
  · next a1 =>
      split
      · next a2 => exact hTm Φ Γ a1 a2 (.u l)
      · exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · next a1 =>
      split
      · next a2 => exact hTm Φ Γ a1 a2 (.u l)
      · exact hnb
  · next a1 u0 v0 =>
      split
      · next a2 u1 v1 =>
          exact convAnd_ev (hTm Φ Γ a1 a2 (.u l))
            (convAnd_ev (hTm Φ Γ u0 u1 (.el a1)) (hTm Φ Γ v0 v1 (.el a1)))
      · exact hnb
  · next a1 r1 =>
      split
      · next a2 r2 =>
          refine (inferCodeLvl_ev hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_ev hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_ev hle S Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshiftFast) r1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_ev hle S Φ (.snoc (.snoc Γ (.el a2)) (Ty.el a2).tshiftFast) r2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_ev (hTm Φ Γ a1 a2 (.u k1))
                              (hTm Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshiftFast) r1 r2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 b1 c1 f1 g1 =>
      split
      · next a2 b2 c2 f2 g2 =>
          refine (inferCodeLvl_ev hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_ev hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_ev hle S Φ Γ b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_ev hle S Φ Γ b2).bind fun
                        | none => hnb
                        | some k2' => (inferCodeLvl_ev hle S Φ Γ c1).bind fun
                            | none => hnb
                            | some k3 => (inferCodeLvl_ev hle S Φ Γ c2).bind fun
                                | none => hnb
                                | some k3' =>
                                    .ite (convAnd_ev (hTm Φ Γ a1 a2 (.u k1))
                                      (convAnd_ev (hTm Φ Γ b1 b2 (.u k2))
                                        (convAnd_ev (hTm Φ Γ c1 c2 (.u k3))
                                          (convAnd_ev (hTm Φ Γ f1 f2 (.pi (.el c1) (Ty.el a1).tshiftFast))
                                            (hTm Φ Γ g1 g2 (.pi (.el c1) (Ty.el b1).tshiftFast)))))) (.refl _)
      · exact hnb
  · next a1 =>
      split
      · next a2 =>
          cases l with
          | succ k => exact hTm Φ Γ a1 a2 (.u k)
          | zero | lmax _ _ | lvar _ =>
              refine (inferCodeLvl_ev hle S Φ Γ a1).bind fun
                | none => hnb
                | some k1 => (inferCodeLvl_ev hle S Φ Γ a2).bind fun
                    | none => hnb
                    | some k2 => .ite (hTm Φ Γ a1 a2 (.u k1)) (.refl _)
      · exact hnb
  · exact hnb

private theorem convTmCanonCore_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {ctm₁ : ConvTmFn} {ctm₂ : Nat → ConvTmFn} {cneut₁ : ConvNeutFn} {cneut₂ : Nat → ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeEv (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeEv (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeEv (convTmCanonCore (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u A) fun F => convTmCanonCore (cmp := w₂) (f₂ F) S (ctm₂ F) (cneut₂ F) Φ Γ t u A := by
  have hnb : ∀ {t' u' : Tm d n},
      OutcomeEv (convNeutBool cneut₁ Φ Γ t' u') fun F => convNeutBool (cneut₂ F) Φ Γ t' u' :=
    fun {_ _} => convNeutBool_ev hNeut Φ Γ _ _
  dsimp only [convTmCanonCore]
  split
  · -- bool
    split
    · split <;> first | exact .refl _ | exact hnb
    · split <;> first | exact .refl _ | exact hnb
    · exact hnb
  · -- nat
    split
    · split <;> first | exact .refl _ | exact hnb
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
    · split <;> first | exact .refl _ | exact hnb
    · split
      · exact convAnd_ev (hTm Φ Γ _ _ A1) (hTm Φ Γ _ _ (.list A1))
      · exact hnb
    · exact hnb
  · -- s1
    split
    · split <;> first | exact .refl _ | exact hnb
    · split <;> first | exact .refl _ | exact hnb
    · exact hnb
  · -- trunc
    next A1 =>
    split
    · split
      · exact hTm Φ Γ _ _ A1
      · exact hnb
    · split
      · exact .ite (convAnd_ev (hTm Φ Γ _ _ (.trunc A1)) (hTm Φ Γ _ _ (.trunc A1))) (.refl _)
      · exact hnb
    · exact hnb
  · -- id
    next A1 a0 a1 =>
    split
    · split
      · exact .ite (hTm Φ Γ _ _ (.pathP A1.dshiftFast a0 a1)) (.refl _)
      · exact hnb
    · exact hnb
  · -- quot
    next A1 R1 =>
    split
    · split
      · exact hTm Φ Γ _ _ A1
      · exact hnb
    · split
      · exact .ite (convAnd_ev (hTm Φ Γ _ _ A1)
          (convAnd_ev (hTm Φ Γ _ _ A1) (hTm Φ Γ _ _ (R1.tsubst2Fast _ _)))) (.refl _)
      · exact hnb
    · split
      · exact .ite (convAnd_ev (hTm Φ Γ _ _ (.quot A1 R1))
          (convAnd_ev (hTm Φ Γ _ _ (.quot A1 R1))
            (convAnd_ev (hTm Φ Γ _ _ (.pathP (Ty.quot A1 R1).dshiftFast _ _))
              (hTm Φ Γ _ _ (.pathP (Ty.quot A1 R1).dshiftFast _ _))))) (.refl _)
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
      · exact .ite (hTm Φ Γ _ _ C1) (.refl _)
      · exact hnb
    · exact hnb
  · -- u
    next l => exact convTmCanonCore_u_ev hle S hTm hNeut Φ Γ t u l
  · exact hnb

private theorem convTmCanon_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {ctm₁ : ConvTmFn} {ctm₂ : Nat → ConvTmFn} {cneut₁ : ConvNeutFn} {cneut₂ : Nat → ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeEv (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeEv (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeEv (convTmCanon (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u A) fun F => convTmCanon (cmp := w₂) (f₂ F) S (ctm₂ F) (cneut₂ F) Φ Γ t u A := by
  simp only [convTmCanon]
  refine .ite (.refl _) ?_
  split
  · exact convAnd_ev (hTm (_ :: Φ) Γ _ u A) (hTm (_ :: Φ) Γ _ u A)
  · split
    · exact convAnd_ev (hTm (_ :: Φ) Γ t _ A) (hTm (_ :: Φ) Γ t _ A)
    · exact convTmCanonCore_ev hle S hTm hNeut Φ Γ t u A

private theorem convTyDirectCore_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {cty₁ : ConvTyFn} {cty₂ : Nat → ConvTyFn} {ctm₁ : ConvTmFn} {ctm₂ : Nat → ConvTmFn} {cneut₁ : ConvNeutFn} {cneut₂ : Nat → ConvNeutFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeEv (cty₁ Φ Γ A B) fun F => cty₂ F Φ Γ A B)
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeEv (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeEv (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeEv (convTyDirectCore (cmp := w₁) f₁ S cty₁ ctm₁ cneut₁ Φ Γ A B)
      fun F => convTyDirectCore (cmp := w₂) (f₂ F) S (cty₂ F) (ctm₂ F) (cneut₂ F) Φ Γ A B := by
  simp only [convTyDirectCore]
  refine (hle.headTy S Φ Γ A).bind fun A' => ?_
  refine (hle.headTy S Φ Γ B).bind fun B' => ?_
  refine .ite (.refl _) ?_
  split
  · exact convAnd_ev (hTy Φ Γ _ _) (hTy Φ Γ _ _)
  · exact hTy Φ Γ _ _
  · exact hTy Φ Γ _ _
  · exact convAnd_ev (hTy Φ Γ _ _) (convAnd_ev (hTm Φ Γ _ _ _) (hTm Φ Γ _ _ _))
  · exact convAnd_ev (hTy Φ Γ _ _) (hTy Φ (.snoc (.snoc Γ _) _) _ _)
  · exact convAnd_ev (hTy Φ Γ _ _) (convAnd_ev (hTy Φ Γ _ _)
      (convAnd_ev (hTy Φ Γ _ _) (convAnd_ev (hTm Φ Γ _ _ _) (hTm Φ Γ _ _ _))))
  · exact convAnd_ev (hTy Φ Γ _ _) (hTy Φ (.snoc Γ _) _ _)
  · exact convAnd_ev (hTy Φ Γ _ _) (hTy Φ (.snoc Γ _) _ _)
  · exact convAnd_ev (hTy Φ.dshiftFast Γ.dshiftFast _ _)
      (convAnd_ev (hTm Φ Γ _ _ _) (hTm Φ Γ _ _ _))
  · exact .refl _
  · exact .ite (convAnd_ev (hTy (_ :: Φ) Γ _ _) (convAnd_ev (hTy Φ Γ _ _) (hTm (_ :: Φ) Γ _ _ _))) (.refl _)
  · split
    · exact convAnd_ev (hTy (_ :: Φ) Γ _ _) (hTy (_ :: Φ) Γ _ _)
    · split
      · exact convAnd_ev (hTy (_ :: Φ) Γ _ _) (hTy (_ :: Φ) Γ _ _)
      · exact convNeutBool_ev hNeut Φ Γ _ _
  · exact .refl _

private theorem convTyDirect_ev (tryFast : Bool) {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {cty₁ ctyNF₁ : ConvTyFn} {cty₂ ctyNF₂ : Nat → ConvTyFn} {ctm₁ ctmNF₁ : ConvTmFn} {ctm₂ ctmNF₂ : Nat → ConvTmFn}
    {cneut₁ cneutNF₁ : ConvNeutFn} {cneut₂ cneutNF₂ : Nat → ConvNeutFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeEv (cty₁ Φ Γ A B) fun F => cty₂ F Φ Γ A B)
    (hTyNF : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeEv (ctyNF₁ Φ Γ A B) fun F => ctyNF₂ F Φ Γ A B)
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeEv (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hTmNF : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeEv (ctmNF₁ Φ Γ t u A) fun F => ctmNF₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeEv (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    (hNeutNF : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeEv (cneutNF₁ Φ Γ t u) fun F => cneutNF₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeEv (convTyDirect (cmp := w₁) tryFast f₁ S cty₁ ctyNF₁ ctm₁ ctmNF₁ cneut₁ cneutNF₁ Φ Γ A B)
      fun F => convTyDirect (cmp := w₂) tryFast (f₂ F) S (cty₂ F) (ctyNF₂ F) (ctm₂ F) (ctmNF₂ F) (cneut₂ F) (cneutNF₂ F) Φ Γ A B := by
  have hCore := convTyDirectCore_ev (w₁ := w₁) (w₂ := w₂) hle S hTy hTm hNeut Φ Γ A B
  have hCoreNF := convTyDirectCore_ev (w₁ := w₁) (w₂ := w₂) hle S hTyNF hTmNF hNeutNF Φ Γ A B
  dsimp only [convTyDirect]
  split
  · refine .ite (.refl _) (.ite ?_ hCore)
    refine (convNeutBool_ev hNeut Φ Γ _ _).bind fun okFast => ?_
    exact .ite (.refl _) hCoreNF
  · exact hCore

private theorem convNeutCoeHitStep_ev
    {cty₁ : ConvTyFn} {cty₂ : Nat → ConvTyFn} {ctm₁ : ConvTmFn} {ctm₂ : Nat → ConvTmFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeEv (cty₁ Φ Γ A B) fun F => cty₂ F Φ Γ A B)
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeEv (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (H1 H2 : Ty (d + 1) n)
    (r1 r1' : Dim d) (b1 : Tm d n) (r2 r2' : Dim d) (b2 : Tm d n) :
    OutcomeEv (convNeutCoeHitStep cty₁ ctm₁ Φ Γ H1 H2 r1 r1' b1 r2 r2' b2)
      fun F => convNeutCoeHitStep (cty₂ F) (ctm₂ F) Φ Γ H1 H2 r1 r1' b1 r2 r2' b2 := by
  dsimp only [convNeutCoeHitStep]
  refine .ite ?_ (.refl _)
  split
  · exact (convAnd_ev (hTy Φ.dshiftFast Γ.dshiftFast _ _) (hTm Φ Γ _ _ _)).bind fun _ => .refl _
  · exact (convAnd_ev (hTy Φ.dshiftFast Γ.dshiftFast _ _)
      (convAnd_ev (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
        (convAnd_ev (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
          (hTm Φ Γ _ _ _)))).bind fun _ => .refl _
  · exact (convAnd_ev (hTy Φ.dshiftFast Γ.dshiftFast _ _)
      (convAnd_ev (hTy Φ.dshiftFast (.snoc (.snoc Γ.dshiftFast _) _) _ _)
        (hTm Φ Γ _ _ _))).bind fun _ => .refl _
  · exact (convAnd_ev (hTy Φ.dshiftFast Γ.dshiftFast _ _)
      (convAnd_ev (hTy Φ.dshiftFast Γ.dshiftFast _ _)
        (convAnd_ev (hTy Φ.dshiftFast Γ.dshiftFast _ _)
          (convAnd_ev (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
            (convAnd_ev (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
              (hTm Φ Γ _ _ _)))))).bind fun _ => .refl _
  · exact .refl _

private theorem convNeutStep_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {cty₁ : ConvTyFn} {cty₂ : Nat → ConvTyFn} {ctm₁ : ConvTmFn} {ctm₂ : Nat → ConvTmFn} {cneut₁ : ConvNeutFn} {cneut₂ : Nat → ConvNeutFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeEv (cty₁ Φ Γ A B) fun F => cty₂ F Φ Γ A B)
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeEv (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeEv (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeEv (convNeutStep (cmp := w₁) f₁ S cty₁ ctm₁ cneut₁ Φ Γ t u)
      fun F => convNeutStep (cmp := w₂) (f₂ F) S (cty₂ F) (ctm₂ F) (cneut₂ F) Φ Γ t u := by
  dsimp only [convNeutStep]
  split
  · -- var
    split <;> exact .refl _
  · -- const
    split <;> exact .refl _
  · -- app
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Tf =>
          refine (hle.headTy S Φ Γ Tf).bind fun Tf' => ?_
          split
          · exact (hTm Φ Γ _ _ _).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- fst
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Tp => exact (hle.headTy S Φ Γ Tp).bind fun _ => .refl _
    · exact .refl _
  · -- snd
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Tp => exact (hle.headTy S Φ Γ Tp).bind fun _ => .refl _
    · exact .refl _
  · -- papp
    split
    · refine .ite ?_ (.refl _)
      refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Tp => exact (hle.headTy S Φ Γ Tp).bind fun _ => .refl _
    · exact .refl _
  · -- emptyRec
    split
    · exact (convAnd_ev (hTy Φ (.snoc Γ .empty) _ _) (hTm Φ Γ _ _ .empty)).bind fun _ => .refl _
    · exact .refl _
  · -- boolRec
    split
    · exact (convAnd_ev (hTy Φ (.snoc Γ .bool) _ _)
        (convAnd_ev (hTm Φ Γ _ _ .bool)
          (convAnd_ev (hTm Φ Γ _ _ _) (hTm Φ Γ _ _ _)))).bind fun _ => .refl _
    · exact .refl _
  · -- natRec
    split
    · exact (convAnd_ev (hTy Φ (.snoc Γ .nat) _ _)
        (convAnd_ev (hTm Φ Γ _ _ _)
          (convAnd_ev (hTm Φ (.snoc (.snoc Γ .nat) _) _ _ _)
            (hTm Φ Γ _ _ .nat)))).bind fun _ => .refl _
    · exact .refl _
  · -- sumRec
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Ts =>
          refine (hle.headTy S Φ Γ Ts).bind fun Ts' => ?_
          split
          · exact (convAnd_ev (hTy Φ (.snoc Γ _) _ _)
              (convAnd_ev (hTm Φ (.snoc Γ _) _ _ _)
                (hTm Φ (.snoc Γ _) _ _ _))).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- listRec
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Ts =>
          refine (hle.headTy S Φ Γ Ts).bind fun Ts' => ?_
          split
          · exact (convAnd_ev (hTy Φ (.snoc Γ _) _ _)
              (convAnd_ev (hTm Φ Γ _ _ _)
                (hTm Φ (.snoc (.snoc (.snoc Γ _) _) _) _ _ _))).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- s1Rec
    split
    · exact (convAnd_ev (hTy Φ (.snoc Γ .s1) _ _)
        (convAnd_ev (hTm Φ Γ _ _ _)
          (convAnd_ev (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
            (hTm Φ Γ _ _ .s1)))).bind fun _ => .refl _
    · exact .refl _
  · -- truncRec
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Ts =>
          refine (hle.headTy S Φ Γ Ts).bind fun Ts' => ?_
          split
          · exact (convAnd_ev (hTy Φ (.snoc Γ _) _ _)
              (convAnd_ev (hTm Φ (.snoc Γ _) _ _ _)
                (hTm Φ Γ _ _ _))).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- idRec
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Te =>
          refine (hle.headTy S Φ Γ Te).bind fun Te' => ?_
          split
          · exact (convAnd_ev (hTy Φ Γ _ _)
              (convAnd_ev (hTm Φ Γ _ _ _)
                (convAnd_ev (hTy Φ (.snoc (.snoc Γ _) _) _ _)
                  (hTm Φ Γ _ _ _)))).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- quotRec
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Tx =>
          refine (hle.headTy S Φ Γ Tx).bind fun Tx' => ?_
          split
          · exact (convAnd_ev (hTy Φ (.snoc Γ _) _ _)
              (convAnd_ev (hTm Φ (.snoc Γ _) _ _ _)
                (convAnd_ev (hTm Φ Γ _ _ _)
                  (hTm Φ Γ _ _ _)))).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- pushoutRec
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Tx =>
          refine (hle.headTy S Φ Γ Tx).bind fun Tx' => ?_
          split
          · exact (convAnd_ev (hTy Φ (.snoc Γ _) _ _)
              (convAnd_ev (hTm Φ (.snoc Γ _) _ _ _)
                (convAnd_ev (hTm Φ (.snoc Γ _) _ _ _)
                  (hTm Φ.dshiftFast (.snoc Γ.dshiftFast _) _ _ _)))).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- coeHit
    split
    · exact convNeutCoeHitStep_ev hTy hTm Φ Γ _ _ _ _ _ _ _ _
    · exact .refl _
  · -- com
    split
    · exact .ite ((convAnd_ev (hTy Φ.dshiftFast Γ.dshiftFast _ _)
        (convAnd_ev (hTm (_ :: Φ.dshiftFast) Γ.dshiftFast _ _ _)
          (hTm Φ Γ _ _ _))).bind fun _ => .refl _) (.refl _)
    · exact .refl _
  · -- fhcom
    split
    · exact .ite ((convAnd_ev (hTy Φ Γ _ _)
        (convAnd_ev (hTm (_ :: Φ.dshiftFast) Γ.dshiftFast _ _ _)
          (hTm Φ Γ _ _ _))).bind fun _ => .refl _) (.refl _)
    · exact .refl _
  · -- unglue
    split
    · rw [hle.glue]
      cases w₂.glue with
      | asWritten => exact .ite ((hNeut Φ Γ _ _).bind fun _ => .refl _) (.refl _)
      | evaluated | bodyLevels | everyFace =>
        refine (convAnd_ev
          (sameEquivWith_ev (fun Φ t => hle.headTm true S Φ Γ t) Φ _ _ _ _)
          (.ite (.refl _) (hTy Φ Γ _ _))).bind fun _ => ?_
        exact .ite ((hNeut Φ Γ _ _).bind fun _ => .refl _) (.refl _)
    · exact .refl _
  · -- non-neutral
    exact .refl _

private theorem convTmLazy_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig)
    {ctm₁ : ConvTmFn} {ctm₂ : Nat → ConvTmFn} {cneut₁ : ConvNeutFn} {cneut₂ : Nat → ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeEv (ctm₁ Φ Γ t u A) fun F => ctm₂ F Φ Γ t u A)
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeEv (cneut₁ Φ Γ t u) fun F => cneut₂ F Φ Γ t u)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeEv (convTmLazy (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u A) fun F => convTmLazy (cmp := w₂) (f₂ F) S (ctm₂ F) (cneut₂ F) Φ Γ t u A := by
  simp only [convTmLazy]
  refine (hle.headTm false S Φ Γ t).bind fun t1 => ?_
  refine (hle.headTm false S Φ Γ u).bind fun u1 => ?_
  refine .ite (.refl _) ?_
  refine (hle.headTm true S Φ Γ t1).bind fun t2 => ?_
  refine (hle.headTm true S Φ Γ u1).bind fun u2 => ?_
  exact convTmCanon_ev hle S hTm hNeut Φ Γ t2 u2 _

/-- The literal hook is fuel-monotone: `evalNatLit` is (`evalNatLit_le`), so is the lazy path,
    and the guard is syntactic (`M10.0n`). -/
private theorem convNatLit_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) {k₁ : Unit → CheckOutcome Bool}
    {k₂ : Nat → Unit → CheckOutcome Bool}
    (hk : OutcomeEv (k₁ ()) fun F => k₂ F ()) :
    OutcomeEv (convNatLit (cmp := w₁) f₁ S Φ Γ t u k₁) fun F => convNatLit (cmp := w₂) (f₂ F) S Φ Γ t u (k₂ F) := by
  simp only [convNatLit]
  refine .ite ?_ hk
  refine (hle.evalNatLit S Φ Γ t).bind fun
    | some _ => ?_
    | none => hk
  refine (hle.evalNatLit S Φ Γ u).bind fun
    | some _ => .refl _
    | none => hk

private theorem convAll_ev (S : Sig) :
    ∀ {f₁ : Nat} {f₂ : Nat → Nat}, MoreFuel w₁ w₂ f₁ f₂ →
      (∀ (tryFast : Bool) {d n} Φ Γ (A B : Ty d n),
        OutcomeEv (convTyWith (cmp := w₁) tryFast f₁ S Φ Γ A B) fun F => convTyWith (cmp := w₂) tryFast (f₂ F) S Φ Γ A B) ∧
      (∀ (tryFast : Bool) {d n} Φ Γ (t u : Tm d n) (A : Ty d n),
        OutcomeEv (convTmWith (cmp := w₁) tryFast f₁ S Φ Γ t u A) fun F => convTmWith (cmp := w₂) tryFast (f₂ F) S Φ Γ t u A) ∧
      (∀ (tryFast : Bool) {d n} Φ Γ (t u : Tm d n),
        OutcomeEv (convNeutWith (cmp := w₁) tryFast f₁ S Φ Γ t u) fun F => convNeutWith (cmp := w₂) tryFast (f₂ F) S Φ Γ t u)
  | 0, _, _ =>
      ⟨fun _ {_ _} _ _ _ _ => .outOfFuel _ _,
       fun _ {_ _} _ _ _ _ _ => .outOfFuel _ _,
       fun _ {_ _} _ _ _ _ => .outOfFuel _ _⟩
  | f₁ + 1, f₂, hle => by
      have hle' := hle.exists_succ.1
      have ⟨ihTy, ihTm, ihNeut⟩ := convAll_ev S hle'
      refine ⟨?_, ?_, ?_⟩
      · intro tryFast d n Φ Γ A B
        refine hle.succ (g := fun _ f => convTyWith (cmp := w₂) tryFast f S Φ Γ A B) ?_
        simp only [convTyWith, convTyStep]
        refine .ite (.refl _) (.ite (convTyDirect_ev tryFast hle' S (ihTy tryFast) (ihTy false) (ihTm tryFast) (ihTm false) (ihNeut tryFast) (ihNeut false) Φ Γ A B) ?_)
        refine convBranches_ev (fun θ => ?_) _
        exact ihTy tryFast [] (Γ.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ)) (B.dsubstFast (.fn θ))
      · intro tryFast d n Φ Γ t u A
        refine hle.succ (g := fun _ f => convTmWith (cmp := w₂) tryFast f S Φ Γ t u A) ?_
        simp only [convTmWith, convTmStep]
        refine .ite (.refl _) (.ite ?_ ?_)
        · have hCore : ∀ (tf : Bool) (t0 u0 : Tm d n),
              OutcomeEv (convTmDirectCore (cmp := w₁) f₁ S (convTmWith (cmp := w₁) tf f₁ S) (convNeutWith (cmp := w₁) tf f₁ S) Φ Γ t0 u0 A)
                fun F => convTmDirectCore (cmp := w₂) (f₂ F - 1) S (convTmWith (cmp := w₂) tf (f₂ F - 1) S) (convNeutWith (cmp := w₂) tf (f₂ F - 1) S) Φ Γ t0 u0 A := by
            intro tf t0 u0
            simp only [convTmDirectCore]
            refine (hle'.headTy S Φ Γ A).bind fun A' => ?_
            split
            · exact .refl _
            · exact ihTm tf Φ (.snoc Γ _) (.app t0.tshiftFast (.var 0)) (.app u0.tshiftFast (.var 0)) _
            · exact convAnd_ev (ihTm tf Φ Γ (.fst t0) (.fst u0) _)
                (ihTm tf Φ Γ (.snd t0) (.snd u0) _)
            · exact ihTm tf Φ.dshiftFast Γ.dshiftFast (.papp t0.dshiftFast (.var 0)) (.papp u0.dshiftFast (.var 0)) _
            · exact convAnd_ev (ihTm tf (_ :: Φ) Γ t0 u0 _)
                (ihTm tf Φ Γ (.unglue _ _ _ t0) (.unglue _ _ _ u0) _)
            · exact convNatLit_ev hle' S Φ Γ t0 u0
                (convTmLazy_ev hle' S (ihTm tf) (ihNeut tf) Φ Γ t0 u0 _)
            all_goals exact convTmLazy_ev hle' S (ihTm tf) (ihNeut tf) Φ Γ t0 u0 _
          simp only [convTmDirect]
          refine .ite (.refl _) (.ite ?_ ?_)
          · refine (convNeutBool_ev (ihNeut tryFast) Φ Γ _ _).bind fun okFast => ?_
            exact .ite (.refl _) (hCore false _ _)
          · cases unfoldConstHeadOnce S (stripLazyHead Φ t) with
            | none => exact hCore tryFast _ _
            | some p1 =>
                cases unfoldConstHeadOnce S (stripLazyHead Φ u) with
                | none => exact hCore tryFast _ _
                | some p2 =>
                    exact .ite (ihTm tryFast Φ Γ p1.2 _ A) (.ite (ihTm tryFast Φ Γ _ p2.2 A) (hCore tryFast _ _))
        · refine convBranches_ev (fun θ => ?_) _
          exact ihTm tryFast [] (Γ.dsubstFast (.fn θ)) (t.dsubstFast (.fn θ)) (u.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ))
      · intro tryFast d n Φ Γ t u
        refine hle.succ (g := fun _ f => convNeutWith (cmp := w₂) tryFast f S Φ Γ t u) ?_
        simp only [convNeutWith]
        exact convNeutStep_ev hle' S (ihTy tryFast) (ihTm tryFast) (ihNeut tryFast) Φ Γ t u

theorem convTy_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeEv (convTy (cmp := w₁) f₁ S Φ Γ A B) fun F => convTy (cmp := w₂) (f₂ F) S Φ Γ A B :=
  (convAll_ev S hle).1 true Φ Γ A B

theorem convTm_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : MoreFuel w₁ w₂ f₁ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeEv (convTm (cmp := w₁) f₁ S Φ Γ t u A) fun F => convTm (cmp := w₂) (f₂ F) S Φ Γ t u A :=
  (convAll_ev S hle).2.1 true Φ Γ t u A

section
variable [GlueCmp.Le w₁ w₂]

theorem convTy_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTy (cmp := w₁) f₁ S Φ Γ A B) (convTy (cmp := w₂) f₂ S Φ Γ A B) :=
  (convTy_ev (.of_le hle) S Φ Γ A B).le

/-- **Nothing is lost:** more fuel does not change an answer of the comparison, and neither does the
    way of computing with numbers or of sharing. What is accepted by unrolling every operation
    (`LitWay.unrolled`) is accepted with closed forms, with the same fuel. -/
theorem convTm_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTm (cmp := w₁) f₁ S Φ Γ t u A) (convTm (cmp := w₂) f₂ S Φ Γ t u A) :=
  (convTm_ev (.of_le hle) S Φ Γ t u A).le

/-- `convTy_le` for the two ways of computing with numbers. -/
theorem convTy_closed (g : GlueWay) (w : HeadWay) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTy (cmp := ⟨g, .unrolled, w⟩) f₁ S Φ Γ A B)
      (convTy (cmp := ⟨g, .closed, w⟩) f₂ S Φ Γ A B) :=
  convTy_le hle S Φ Γ A B

/-- `convTm_le` for the two ways of computing with numbers. -/
theorem convTm_closed (g : GlueWay) (w : HeadWay) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTm (cmp := ⟨g, .unrolled, w⟩) f₁ S Φ Γ t u A)
      (convTm (cmp := ⟨g, .closed, w⟩) f₂ S Φ Γ t u A) :=
  convTm_le hle S Φ Γ t u A

theorem convNeut_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convNeut (cmp := w₁) f₁ S Φ Γ t u) (convNeut (cmp := w₂) f₂ S Φ Γ t u) :=
  ((convAll_ev S (.of_le hle)).2.2 true Φ Γ t u).le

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
