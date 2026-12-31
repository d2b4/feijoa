import Feijoa.Kernel.Eval.Base

namespace Feijoa.Kernel

open Feijoa.Syntax

/-! ## 4. Fuel Monotonicity (`whnfTy_mono`, `whnfTm_mono`) -/

private theorem decodeIfF3Ty_ev {d n : Nat} {w₁ : Ty d n → CheckOutcome (Ty d n)}
    {w₂ : Nat → Ty d n → CheckOutcome (Ty d n)}
    (hw : ∀ A, OutcomeEv (w₁ A) fun F => w₂ F A) (A : Ty d n) :
    OutcomeEv (decodeIfF3Ty w₁ A) fun F => decodeIfF3Ty (w₂ F) A := by
  cases A with
  | el a => exact hw (.el a)
  | glue φ T e B => exact hw (.glue φ T e B)
  | _ => exact .refl _

theorem synthNeutralTyWith_ev {d n : Nat} {w₁ : Ty d n → CheckOutcome (Ty d n)}
    {w₂ : Nat → Ty d n → CheckOutcome (Ty d n)}
    (hw : ∀ A, OutcomeEv (w₁ A) fun F => w₂ F A) (S : Sig) (Γ : Ctx d n) :
    ∀ (t : Tm d n), OutcomeEv (synthNeutralTyWith w₁ S Γ t) fun F => synthNeutralTyWith (w₂ F) S Γ t
  | .app f _ =>
      (synthNeutralTyWith_ev hw S Γ f).bind fun
        | none => .refl _
        | some Tf => (decodeIfF3Ty_ev hw Tf).bind fun _ => .refl _
  | .fst p =>
      (synthNeutralTyWith_ev hw S Γ p).bind fun
        | none => .refl _
        | some Tp => (decodeIfF3Ty_ev hw Tp).bind fun _ => .refl _
  | .snd p =>
      (synthNeutralTyWith_ev hw S Γ p).bind fun
        | none => .refl _
        | some Tp => (decodeIfF3Ty_ev hw Tp).bind fun _ => .refl _
  | .papp p _ =>
      (synthNeutralTyWith_ev hw S Γ p).bind fun
        | none => .refl _
        | some Tp => (decodeIfF3Ty_ev hw Tp).bind fun _ => .refl _
  | .idRec _ _ _ _ e =>
      (synthNeutralTyWith_ev hw S Γ e).bind fun
        | none => .refl _
        | some Te => (decodeIfF3Ty_ev hw Te).bind fun _ => .refl _
  | .var _ | .const _ _ | .emptyRec _ _ | .boolRec _ _ _ _ | .natRec _ _ _ _
  | .sumRec _ _ _ _ | .listRec _ _ _ _ | .s1Rec _ _ _ _ | .truncRec _ _ _ _ | .coeTrunc _ _ _ _ | .coeId _ _ _ _ _ _
  | .quotRec _ _ _ _ _ | .coeQuot _ _ _ _ _
  | .pushoutRec _ _ _ _ _ | .coePushout _ _ _ _ _ _ _ _ | .coeHit _ _ _ _
  | .com _ _ _ _ _ _ | .fhcom _ _ _ _ _ _ | .ann _ _
  | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cS1 _ | .cU _ _
  | .glueTm _ _ _ _ _ _ | .unglue _ _ _ _
  | .tt | .true | .false | .zero | .natLit _ | .succ _ | .inl _ | .inr _
  | .lam _ _ | .pair _ _ | .plam _ | .abort | .split _ _ _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _ _ | .lift _
  | .nil | .cons _ _ | .cList _ | .base | .loop _
  | .inTrunc _ | .squash _ _ _ | .cTrunc _ | .idIn _ _ | .cId _ _ _
  | .quotIn _ | .quotEq _ _ _ _ | .quotTrunc _ _ _ _ _ _ | .cQuot _ _
  | .inlP _ | .inrP _ | .glueP _ _ _ _ | .cPushout _ _ _ _ _ => .refl _

theorem whnfFacesWith_ev {d n : Nat} {w₁ : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    {w₂ : Nat → FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    (hw : ∀ Φ t, OutcomeEv (w₁ Φ t) fun F => w₂ F Φ t) (k : DataKind) (Φ₀ Φ : FaceCtx d)
    (u u' : Tm d n) :
    ∀ (φ : Cof d), OutcomeEv (whnfFacesWith w₁ k Φ₀ Φ u u' φ) fun F => whnfFacesWith (w₂ F) k Φ₀ Φ u u' φ
  | .cor φ1 φ2 =>
      .ite (whnfFacesWith_ev hw k Φ₀ Φ u u' φ2) <| .ite (whnfFacesWith_ev hw k Φ₀ Φ u u' φ1) <|
        (whnfFacesWith_ev hw k Φ₀ Φ u u' φ1).bind fun
          | none => .refl _
          | some _ => (whnfFacesWith_ev hw k Φ₀ Φ u u' φ2).bind fun _ => .refl _
  | .ceq _ _ | .cand _ _ | .call _ => .ite ((hw _ _).bind fun _ => .refl _) (.refl _)

/-- `whnfSideWith` is monotone in its normalizer. -/
theorem whnfSideWith_ev {d n : Nat} {w₁ : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    {w₂ : Nat → FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    (hw : ∀ Φ t, OutcomeEv (w₁ Φ t) fun F => w₂ F Φ t) (k : DataKind) (Φ : FaceCtx d) (u : Tm d n)
    (φ : Cof d) : OutcomeEv (whnfSideWith w₁ k Φ u φ) fun F => whnfSideWith (w₂ F) k Φ u φ :=
  (hw _ _).bind fun _ => by
    split
    · exact .ite (.refl _) ((whnfFacesWith_ev hw k _ Φ u _ _).bind fun _ => .refl _)
    · exact .refl _

theorem normTyWith_ev
    {wTy₁ : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTy₂ : Nat → {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTm₁ : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    {wTm₂ : Nat → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    (hTy : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) A, OutcomeEv (wTy₁ Φ Γ A) fun F => wTy₂ F Φ Γ A)
    (hTm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) t, OutcomeEv (wTm₁ Φ Γ t) fun F => wTm₂ F Φ Γ t) :
    ∀ {f₁ : Nat} {f₂ : Nat → Nat}, (∃ F, ∀ F', F ≤ F' → f₁ ≤ f₂ F') →
      ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      OutcomeEv (normTyWith wTy₁ wTm₁ f₁ Φ Γ A) fun F => normTyWith (wTy₂ F) (wTm₂ F) (f₂ F) Φ Γ A
  | 0, _, _, _, _, _, _, _ => .outOfFuel _ _
  | f₁ + 1, f₂, hle, _, _, Φ, Γ, A => by
      obtain ⟨F₀, hle⟩ := hle
      have ih := @normTyWith_ev _ _ _ _ hTy hTm f₁ (fun F => f₂ F - 1)
        ⟨F₀, fun F' h => Nat.le_sub_one_of_lt (hle F' h)⟩
      suffices h : OutcomeEv (normTyWith wTy₁ wTm₁ (f₁ + 1) Φ Γ A)
          fun F => normTyWith (wTy₂ F) (wTm₂ F) (f₂ F - 1 + 1) Φ Γ A by
        obtain ⟨F, h⟩ := h
        refine ⟨F₀ + F, fun F' h' => ?_⟩
        have := h F' (Nat.le_trans (Nat.le_add_left F F₀) h')
        have e : f₂ F' - 1 + 1 = f₂ F' := Nat.sub_add_cancel (Nat.le_trans
          (Nat.succ_le_succ (Nat.zero_le f₁)) (hle F' (Nat.le_trans (Nat.le_add_right F₀ F) h')))
        show OutcomeLe _ (normTyWith (wTy₂ F') (wTm₂ F') (f₂ F') Φ Γ A)
        rw [← e]
        exact this
      simp only [normTyWith]
      refine (hTy Φ Γ A).bind fun A' => ?_
      split
      · exact (ih _ _ _).bind fun _ => .refl _
      · exact (ih _ _ _).bind fun _ => (ih _ _ _).bind fun _ => .refl _
      · exact (ih _ _ _).bind fun _ => (ih _ _ _).bind fun _ => .refl _
      · exact (ih _ _ _).bind fun _ => (hTm _ _ _).bind fun _ => (hTm _ _ _).bind fun _ => .refl _
      · exact (ih _ _ _).bind fun _ => (hTm _ _ _).bind fun _ => (hTm _ _ _).bind fun _ => .refl _
      · exact (ih _ _ _).bind fun _ => (hTm _ _ _).bind fun _ => (ih _ _ _).bind fun _ => .refl _
      · exact (ih _ _ _).bind fun _ => (ih _ _ _).bind fun _ => .refl _
      · exact (ih _ _ _).bind fun _ => (ih _ _ _).bind fun _ => (ih _ _ _).bind fun _ =>
          (hTm _ _ _).bind fun _ => (hTm _ _ _).bind fun _ => .refl _
      · exact .refl _
      · exact .refl _

theorem sameOnFace_ev {d n : Nat} {w₁ : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    {w₂ : Nat → FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    (hw : ∀ Φ t, OutcomeEv (w₁ Φ t) fun F => w₂ F Φ t) (Φ : FaceCtx d) (e e' : Tm d n) :
    ∀ (φ : Cof d), OutcomeEv (sameOnFace w₁ Φ e e' φ) fun F => sameOnFace (w₂ F) Φ e e' φ
  | .cor φ1 φ2 =>
      (sameOnFace_ev hw Φ e e' φ1).bind fun _ => .ite (sameOnFace_ev hw Φ e e' φ2) (.refl _)
  | .ceq _ _ | .cand _ _ | .call _ =>
      .ite (.refl _) ((hw _ _).bind fun _ => (hw _ _).bind fun _ => .refl _)

theorem sameEquivWith_ev {d n : Nat} {w₁ : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    {w₂ : Nat → FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    (hw : ∀ Φ t, OutcomeEv (w₁ Φ t) fun F => w₂ F Φ t) (Φ : FaceCtx d) (φ : Cof d) (e : Tm d n)
    (φ' : Cof d) (e' : Tm d n) :
    OutcomeEv (sameEquivWith w₁ Φ φ e φ' e') fun F => sameEquivWith (w₂ F) Φ φ e φ' e' :=
  .ite (.ite (.refl _) (sameOnFace_ev hw Φ e e' φ)) (.refl _)

theorem sameGlueWith_ev
    {wTy₁ : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTy₂ : Nat → {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTm₁ : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    {wTm₂ : Nat → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    (hTy : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) A, OutcomeEv (wTy₁ Φ Γ A) fun F => wTy₂ F Φ Γ A)
    (hTm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) t, OutcomeEv (wTm₁ Φ Γ t) fun F => wTm₂ F Φ Γ t)
    {f₁ : Nat} {f₂ : Nat → Nat} (hle : ∃ F, ∀ F', F ≤ F' → f₁ ≤ f₂ F') {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (φ : Cof d) (e : Tm d n) (B : Ty d n) (φ' : Cof d) (e' : Tm d n) (B' : Ty d n) :
    OutcomeEv (sameGlueWith wTy₁ wTm₁ f₁ Φ Γ φ e B φ' e' B')
      fun F => sameGlueWith (wTy₂ F) (wTm₂ F) (f₂ F) Φ Γ φ e B φ' e' B' :=
  .ite (.refl _) <| (sameEquivWith_ev (fun Φ t => hTm Φ Γ t) Φ φ e φ' e').bind fun _ =>
    .ite (.ite (.refl _) ((normTyWith_ev hTy hTm hle Φ Γ B).bind fun _ =>
      (normTyWith_ev hTy hTm hle Φ Γ B').bind fun _ => .refl _)) (.refl _)

theorem ifSameGlue_ev {c₁ c₂ : GlueCmp} [hc : GlueCmp.SameGlue c₁ c₂] {α : Type}
    {wTy₁ : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTy₂ : Nat → {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTm₁ : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    {wTm₂ : Nat → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    (hTy : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) A, OutcomeEv (wTy₁ Φ Γ A) fun F => wTy₂ F Φ Γ A)
    (hTm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) t, OutcomeEv (wTm₁ Φ Γ t) fun F => wTm₂ F Φ Γ t)
    {f₁ : Nat} {f₂ : Nat → Nat} (hle : ∃ F, ∀ F', F ≤ F' → f₁ ≤ f₂ F') {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (φ : Cof d) (e : Tm d n) (B : Ty d n) (φ' : Cof d) (e' : Tm d n) (B' : Ty d n)
    {yes₁ no₁ : Unit → CheckOutcome α} {yes₂ no₂ : Nat → Unit → CheckOutcome α}
    (hYes : OutcomeEv (yes₁ ()) fun F => yes₂ F ()) (hNo : OutcomeEv (no₁ ()) fun F => no₂ F ()) :
    OutcomeEv (ifSameGlue (cmp := c₁) wTy₁ wTm₁ f₁ Φ Γ φ e B φ' e' B' yes₁ no₁)
      fun F => ifSameGlue (cmp := c₂) (wTy₂ F) (wTm₂ F) (f₂ F) Φ Γ φ e B φ' e' B' (yes₂ F) (no₂ F) := by
  unfold ifSameGlue
  rw [hc.glue]
  cases c₂.glue with
  | asWritten => exact .ite hYes hNo
  | evaluated | bodyLevels =>
      exact (sameGlueWith_ev hTy hTm hle Φ Γ φ e B φ' e' B').bind fun _ => .ite hYes hNo

/-! ### One step

`stepTy_ev` and `stepTm_ev` say that the rules only pass on what the evaluators given to them decide.
They serve this file, where both evaluators are the same one with less and with more fuel, and the
second evaluator of ADR-36. -/

section Step

variable {c₁ c₂ : GlueCmp} [GlueCmp.SameGlue c₁ c₂]
  {wTy₁ : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
  {wTy₂ : Nat → {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
  {wTm₁ : Bool → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
  {wTm₂ : Nat → Bool → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}

theorem stepTy_ev
    (ihTy : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      OutcomeEv (wTy₁ Φ Γ A) fun F => wTy₂ F Φ Γ A)
    (ihTm : ∀ (u : Bool) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      OutcomeEv (wTm₁ u Φ Γ t) fun F => wTm₂ F u Φ Γ t)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    OutcomeEv (stepTy wTy₁ wTm₁ Φ Γ A) fun F => stepTy (wTy₂ F) (wTm₂ F) Φ Γ A := by
    match A with
    | .el a =>
        simp only [stepTy]
        refine (ihTm true Φ Γ a).bind fun a' => ?_
        split <;> first | exact ihTy Φ Γ _ | exact .refl _
    | .glue φ T e B =>
        simp only [stepTy]
        exact .ite (ihTy Φ Γ T) (.refl _)
    | .leaf k => cases k <;> exact .refl _
    | .unOp op _ => cases op <;> exact .refl _
    | .binder op _ _ => cases op <;> exact .refl _
    | .sum _ _ | .pathP _ _ _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => exact .refl _

theorem elimTm_ev
    (ihTy : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      OutcomeEv (wTy₁ Φ Γ A) fun F => wTy₂ F Φ Γ A)
    (ihTm : ∀ (u : Bool) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      OutcomeEv (wTm₁ u Φ Γ t) fun F => wTm₂ F u Φ Γ t)
    (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t x' : Tm d n) :
    OutcomeEv (elimTm wTy₁ wTm₁ u S Φ Γ t x') fun F => elimTm (wTy₂ F) (wTm₂ F) u S Φ Γ t x' := by
    match t with
    | .fst _ =>
        simp only [elimTm]
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .snd _ =>
        simp only [elimTm]
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .papp _ r =>
        simp only [elimTm]
        have hfb : ∀ q : Tm d n,
            OutcomeEv
              (if entailsDec d Φ (.ceq r .zero) then
                (synthNeutralTyWith (wTy₁ Φ Γ) S Γ q).bind fun
                  | some Tp =>
                      (decodeIfF3Ty (wTy₁ Φ Γ) Tp).bind fun
                        | .pathP _ a0 _ => wTm₁ u Φ Γ a0
                        | _ => .ok (.papp q r)
                  | none => .ok (.papp q r)
               else if entailsDec d Φ (.ceq r .one) then
                (synthNeutralTyWith (wTy₁ Φ Γ) S Γ q).bind fun
                  | some Tp =>
                      (decodeIfF3Ty (wTy₁ Φ Γ) Tp).bind fun
                        | .pathP _ _ a1 => wTm₁ u Φ Γ a1
                        | _ => .ok (.papp q r)
                  | none => .ok (.papp q r)
               else .ok (.papp q r))
              (fun F => if entailsDec d Φ (.ceq r .zero) then
                (synthNeutralTyWith (wTy₂ F Φ Γ) S Γ q).bind fun
                  | some Tp =>
                      (decodeIfF3Ty (wTy₂ F Φ Γ) Tp).bind fun
                        | .pathP _ a0 _ => wTm₂ F u Φ Γ a0
                        | _ => .ok (.papp q r)
                  | none => .ok (.papp q r)
               else if entailsDec d Φ (.ceq r .one) then
                (synthNeutralTyWith (wTy₂ F Φ Γ) S Γ q).bind fun
                  | some Tp =>
                      (decodeIfF3Ty (wTy₂ F Φ Γ) Tp).bind fun
                        | .pathP _ _ a1 => wTm₂ F u Φ Γ a1
                        | _ => .ok (.papp q r)
                  | none => .ok (.papp q r)
               else .ok (.papp q r)) := by
          intro q
          refine .ite ?_ (.ite ?_ (.refl _))
          · refine (synthNeutralTyWith_ev (ihTy Φ Γ) S Γ q).bind fun o => ?_
            cases o with
            | none => exact .refl _
            | some Tp =>
                refine (decodeIfF3Ty_ev (ihTy Φ Γ) Tp).bind fun Tp' => ?_
                split <;> first | exact ihTm u Φ Γ _ | exact .refl _
          · refine (synthNeutralTyWith_ev (ihTy Φ Γ) S Γ q).bind fun o => ?_
            cases o with
            | none => exact .refl _
            | some Tp =>
                refine (decodeIfF3Ty_ev (ihTy Φ Γ) Tp).bind fun Tp' => ?_
                split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        split
        · exact ihTm u Φ Γ _
        · exact hfb _
    | .boolRec C _ u0 u1 =>
        simp only [elimTm]
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .natRec C z step _ =>
        simp only [elimTm]
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .sumRec C u0 v0 _ =>
        simp only [elimTm]
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .listRec C z c _ =>
        simp only [elimTm]
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .truncRec C f sq _ =>
        simp only [elimTm]
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .quotRec C f eq tr _ =>
        simp only [elimTm]
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .pushoutRec M fl fr fg _ =>
        simp only [elimTm]
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .var _ | .const .. | .leaf _ | .unOp .succ _ | .unOp .inl _ | .unOp .inr _ | .unOp .lift _
    | .unOp .cList _ | .unOp .inTrunc _ | .unOp .cTrunc _ | .unOp .quotIn _ | .unOp .inlP _
    | .unOp .inrP _ | .binOp .. | .cBinder .. | .triDim1 .. | .coeHit .. | .emptyRec .. | .lam ..
    | .plam .. | .split .. | .com .. | .fhcom .. | .ann .. | .cPathP .. | .cGlue .. | .glueTm ..
    | .unglue .. | .loop _ | .s1Rec .. | .squash .. | .idIn .. | .idRec .. | .cId .. | .quotTrunc ..
    | .cQuot .. | .cPushout .. => exact .refl _

theorem stepTm_ev {f₁ : Nat} {f₂ : Nat → Nat} (hle : ∃ F, ∀ F', F ≤ F' → f₁ ≤ f₂ F')
    (ihTy : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      OutcomeEv (wTy₁ Φ Γ A) fun F => wTy₂ F Φ Γ A)
    (ihTm : ∀ (u : Bool) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      OutcomeEv (wTm₁ u Φ Γ t) fun F => wTm₂ F u Φ Γ t)
    (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeEv (stepTm (cmp := c₁) f₁ wTy₁ wTm₁ u S Φ Γ t)
      fun F => stepTm (cmp := c₂) (f₂ F) (wTy₂ F) (wTm₂ F) u S Φ Γ t := by
    match t with
    | .const c ls =>
        simp only [stepTm]
        refine .ite ?_ (.refl _)
        cases S.lookup c with
        | none => exact .refl _
        | some dcl =>
            cases dcl with
            | mk ty kind up =>
                cases kind with
                | defDecl body => exact .ite (ihTm true Φ Γ _) (.refl _)
                | opaqueDecl _ => exact .refl _
                | axiomDecl => exact .refl _
    | .ann e _ =>
        simp only [stepTm]; exact ihTm u Φ Γ e
    | .app f arg =>
        simp only [stepTm]
        refine (ihTm true Φ Γ (peelApps f [arg]).1).bind fun head' => ?_
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .fst p => exact (ihTm true Φ Γ p).bind (elimTm_ev ihTy ihTm u S Φ Γ _)
    | .snd p => exact (ihTm true Φ Γ p).bind (elimTm_ev ihTy ihTm u S Φ Γ _)
    | .papp p r => exact (ihTm true Φ Γ p).bind (elimTm_ev ihTy ihTm u S Φ Γ _)
    | .emptyRec C s =>
        simp only [stepTm]
        exact (ihTm true Φ Γ s).bind fun _ => .refl _
    | .boolRec C s u0 u1 => exact (ihTm true Φ Γ s).bind (elimTm_ev ihTy ihTm u S Φ Γ _)
    | .natRec C z step s => exact (ihTm true Φ Γ s).bind (elimTm_ev ihTy ihTm u S Φ Γ _)
    | .sumRec C u0 v0 s => exact (ihTm true Φ Γ s).bind (elimTm_ev ihTy ihTm u S Φ Γ _)
    | .listRec C z c xs => exact (ihTm true Φ Γ xs).bind (elimTm_ev ihTy ihTm u S Φ Γ _)
    | .loop r =>
        simp only [stepTm]; exact .refl _
    | .s1Rec C b l x =>
        simp only [stepTm]
        refine (ihTm true Φ Γ x).bind fun x' => ?_
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .squash x y r =>
        simp only [stepTm]
        exact .ite (ihTm u Φ Γ x) (.ite (ihTm u Φ Γ y) (.refl _))
    | .truncRec C f sq x => exact (ihTm true Φ Γ x).bind (elimTm_ev ihTy ihTm u S Φ Γ _)
    | .coeTrunc A r r' b =>
        simp only [stepTm]
        refine .ite (ihTm u Φ Γ b) ?_
        refine (ihTm true Φ Γ b).bind fun b' => ?_
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .idRec A a0 C dTerm e =>
        simp only [stepTm]
        refine (ihTm true Φ Γ e).bind fun e' => ?_
        split
        · exact .ite (ihTm u Φ Γ dTerm) (ihTm u Φ Γ _)
        · exact ihTm u Φ Γ _
        · exact .refl _
    | .coeId A a0 a1 r r' b =>
        simp only [stepTm]
        refine .ite (ihTm u Φ Γ b) ?_
        refine (ihTm true Φ Γ b).bind fun b' => ?_
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .quotEq _ _ _ _ =>
        simp only [stepTm]; exact .refl _
    | .quotTrunc x y p q r s =>
        simp only [stepTm]
        exact .ite (ihTm u Φ Γ (.papp p s))
          (.ite (ihTm u Φ Γ (.papp q s)) (.ite (ihTm u Φ Γ x) (.ite (ihTm u Φ Γ y) (.refl _))))
    | .quotRec C f eq tr x => exact (ihTm true Φ Γ x).bind (elimTm_ev ihTy ihTm u S Φ Γ _)
    | .coeQuot A R r r' b =>
        simp only [stepTm]
        refine .ite (ihTm u Φ Γ b) ?_
        refine (ihTm true Φ Γ b).bind fun b' => ?_
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .glueP _ _ _ _ =>
        simp only [stepTm]; exact .refl _
    | .pushoutRec M fl fr fg x => exact (ihTm true Φ Γ x).bind (elimTm_ev ihTy ihTm u S Φ Γ _)
    | .coePushout A B C f g r r' b =>
        simp only [stepTm]
        refine .ite (ihTm u Φ Γ b) ?_
        refine (ihTm true Φ Γ b).bind fun b' => ?_
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .coeHit (.leaf _) _ _ _ | .coeHit (.unOp .list _) _ _ _ | .coeHit (.sum _ _) _ _ _
    | .coeHit (.binder _ _ _) _ _ _ | .coeHit (.pathP _ _ _) _ _ _ | .coeHit (.el _) _ _ _
    | .coeHit (.glue _ _ _ _) _ _ _ =>
        simp only [stepTm]; exact .refl _
    | .split φ t1 ψ t2 =>
        simp only [stepTm]
        exact .ite (ihTm u Φ Γ t1) (.ite (ihTm u Φ Γ t2) (.refl _))
    | .com A r r' φ t1 b =>
        simp only [stepTm]
        refine .ite (ihTm u Φ Γ b) (.ite (ihTm u Φ Γ (t1.dsubst1Fast r')) ?_)
        refine (ihTy Φ.dshiftFast Γ.dshiftFast A).bind fun A' => ?_
        match A' with
        | .unit | .el _ => exact .refl _
        | .empty | .bool | .nat | .s1 | .trunc _ | .id _ _ _ | .quot _ _
        | .pushout _ _ _ _ _
        | .pi _ _ | .sigma _ _ | .pathP _ _ _ | .u _ | .glue _ _ _ _ => exact ihTm u Φ Γ _
        | .sum A0 B0 =>
            have hfb : ∀ v c, OutcomeEv
                (match tyDown0 (.sum A0 B0) with
                 | some (.sum A1 B1) => wTm₁ u Φ Γ (.fhcom (.sum A1 B1) r r' φ v c)
                 | _ => .ok (.com (.sum A0 B0) r r' φ v c))
                (fun F => match tyDown0 (.sum A0 B0) with
                 | some (.sum A1 B1) => wTm₂ F u Φ Γ (.fhcom (.sum A1 B1) r r' φ v c)
                 | _ => .ok (.com (.sum A0 B0) r r' φ v c)) := by
              intro v c
              split <;> first | exact ihTm u Φ Γ _ | exact .refl _
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            split
            · refine .ite (ihTm u Φ Γ _) ?_
              refine (whnfSideWith_ev (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
              split <;> first | exact ihTm u Φ Γ _ | exact hfb _ _
            · refine .ite (ihTm u Φ Γ _) ?_
              refine (whnfSideWith_ev (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
              split <;> first | exact ihTm u Φ Γ _ | exact hfb _ _
            · exact hfb _ _
        | .list A0 =>
            have hfb : ∀ v c, OutcomeEv
                (match tyDown0 (.list A0) with
                 | some (.list A1) => wTm₁ u Φ Γ (.fhcom (.list A1) r r' φ v c)
                 | _ => .ok (.com (.list A0) r r' φ v c))
                (fun F => match tyDown0 (.list A0) with
                 | some (.list A1) => wTm₂ F u Φ Γ (.fhcom (.list A1) r r' φ v c)
                 | _ => .ok (.com (.list A0) r r' φ v c)) := by
              intro v c
              split <;> first | exact ihTm u Φ Γ _ | exact .refl _
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            split
            · refine .ite (.refl _) ?_
              refine (whnfSideWith_ev (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
              split <;> first | exact .refl _ | exact hfb _ _
            · refine .ite (ihTm u Φ Γ _) ?_
              refine (whnfSideWith_ev (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
              split <;> first | exact ihTm u Φ Γ _ | exact hfb _ _
            · exact hfb _ _
    | .fhcom A r r' φ t1 b =>
        simp only [stepTm]
        refine .ite (ihTm u Φ Γ b) (.ite (ihTm u Φ Γ (t1.dsubst1Fast r')) ?_)
        split
        · refine (ihTm true Φ Γ b).bind fun b' => ?_
          split
          · refine .ite (.refl _) ?_
            exact (whnfSideWith_ev (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun _ => .refl _
          · refine .ite (.refl _) ?_
            exact (whnfSideWith_ev (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun _ => .refl _
          · exact .refl _
        · refine (ihTm true Φ Γ b).bind fun b' => ?_
          refine .ite (.refl _) ?_
          split
          · refine .ite (.refl _) ?_
            exact (whnfSideWith_ev (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun _ => .refl _
          · refine .ite (ihTm u Φ Γ _) ?_
            refine (whnfSideWith_ev (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
          · exact .refl _
        · refine (ihTm true Φ Γ b).bind fun b' => ?_
          split
          · refine .ite (ihTm u Φ Γ _) ?_
            refine (whnfSideWith_ev (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
          · refine .ite (ihTm u Φ Γ _) ?_
            refine (whnfSideWith_ev (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
          · exact .refl _
        · refine (ihTm true Φ Γ b).bind fun b' => ?_
          split
          · refine .ite (.refl _) ?_
            exact (whnfSideWith_ev (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun _ => .refl _
          · refine .ite (ihTm u Φ Γ _) ?_
            refine (whnfSideWith_ev (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
          · exact .refl _
        · exact .refl _
    | .cGlue φ t1 e b =>
        simp only [stepTm]
        exact .ite (ihTm u Φ Γ t1) (.refl _)
    | .glueTm φ U e B t1 a =>
        simp only [stepTm]
        exact .ite (ihTm u Φ Γ t1) (.refl _)
    | .unglue φ e B g =>
        simp only [stepTm]
        refine .ite (ihTm u Φ Γ _) ?_
        refine (ihTm true Φ Γ g).bind fun g' => ?_
        split
        · exact ifSameGlue_ev (fun Φ Γ A => ihTy Φ Γ A) (fun Φ Γ t => ihTm true Φ Γ t)
            hle Φ Γ _ _ _ _ _ _ (ihTm u Φ Γ _) (.refl _)
        · exact .refl _
    | .lift a =>
        simp only [stepTm]
        refine (ihTm true Φ Γ a).bind fun a' => ?_
        split <;> first | exact ihTm u Φ Γ _ | exact .refl _
    | .leaf k => cases k <;> exact .refl _
    | .cBinder op _ _ => cases op <;> exact .refl _
    | .var _
    | .succ _ | .inl _ | .inr _ | .cList _ | .inTrunc _ | .cTrunc _ | .quotIn _
    | .inlP _ | .inrP _
    | .pair _ _ | .cSum _ _ | .cons _ _
    | .lam _ _ | .plam _ | .cPathP _ _ _ | .idIn _ _ | .cId _ _ _ | .cQuot _ _
    | .cPushout _ _ _ _ _ => exact .refl _

end Step

/-- More fuel does not change an answer of the normalizers, and neither does a way of comparing that
    accepts at least as much. -/
theorem whnf_le {c₁ c₂ : GlueCmp} [GlueCmp.SameGlue c₁ c₂] (S : Sig) :
    ∀ (f₁ : Nat) {f₂ : Nat}, f₁ ≤ f₂ →
      (∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
        OutcomeLe (whnfTy (cmp := c₁) f₁ S Φ Γ A) (whnfTy (cmp := c₂) f₂ S Φ Γ A)) ∧
      (∀ (u : Bool) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
        OutcomeLe (whnfTm (cmp := c₁) f₁ u S Φ Γ t) (whnfTm (cmp := c₂) f₂ u S Φ Γ t))
  | 0, _, _ => ⟨fun {_ _} _ _ _ => trivial, fun _ {_ _} _ _ _ => trivial⟩
  | f₁ + 1, 0, hle => absurd hle (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hle => by
      have hle := Nat.le_of_succ_le_succ hle
      have ⟨ihTy, ihTm⟩ := whnf_le (c₁ := c₁) (c₂ := c₂) S f₁ hle
      constructor
      · intro d n Φ Γ A
        simp only [whnfTy]
        exact (stepTy_ev (fun Φ Γ A => (ihTy Φ Γ A).ev) (fun u {_ _} Φ Γ t => (ihTm u Φ Γ t).ev) Φ Γ A).le
      · intro u d n Φ Γ t
        simp only [whnfTm]
        exact (stepTm_ev ⟨0, fun _ _ => hle⟩ (fun Φ Γ A => (ihTy Φ Γ A).ev)
          (fun u {_ _} Φ Γ t => (ihTm u Φ Γ t).ev) u S Φ Γ t).le

theorem synthNeutralTyWith_mono {d n : Nat} {w₁ w₂ : Ty d n → CheckOutcome (Ty d n)}
    (hw : ∀ A, OutcomeLe (w₁ A) (w₂ A)) (S : Sig) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (synthNeutralTyWith w₁ S Γ t) (synthNeutralTyWith w₂ S Γ t) :=
  (synthNeutralTyWith_ev (fun A => (hw A).ev) S Γ t).le

theorem sameEquivWith_mono {d n : Nat} {w₁ w₂ : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    (hw : ∀ Φ t, OutcomeLe (w₁ Φ t) (w₂ Φ t)) (Φ : FaceCtx d) (φ : Cof d) (e : Tm d n)
    (φ' : Cof d) (e' : Tm d n) :
    OutcomeLe (sameEquivWith w₁ Φ φ e φ' e') (sameEquivWith w₂ Φ φ e φ' e') :=
  (sameEquivWith_ev (fun Φ t => (hw Φ t).ev) Φ φ e φ' e').le

theorem whnfTy_le {c₁ c₂ : GlueCmp} [GlueCmp.SameGlue c₁ c₂] {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    OutcomeLe (whnfTy (cmp := c₁) f₁ S Φ Γ A) (whnfTy (cmp := c₂) f₂ S Φ Γ A) :=
  (whnf_le S f₁ hle).1 Φ Γ A

theorem whnfTm_le {c₁ c₂ : GlueCmp} [GlueCmp.SameGlue c₁ c₂] {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (u : Bool)
    (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (whnfTm (cmp := c₁) f₁ u S Φ Γ t) (whnfTm (cmp := c₂) f₂ u S Φ Γ t) :=
  (whnf_le S f₁ hle).2 u Φ Γ t

variable [cmp : GlueCmp]

theorem whnfTy_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    OutcomeLe (whnfTy f₁ S Φ Γ A) (whnfTy f₂ S Φ Γ A) :=
  (whnf_le S f₁ hle).1 Φ Γ A

theorem whnfTm_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (u : Bool) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (whnfTm f₁ u S Φ Γ t) (whnfTm f₂ u S Φ Γ t) :=
  (whnf_le S f₁ hle).2 u Φ Γ t

theorem whnfTy_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n}
    (h : whnfTy f₁ S Φ Γ A = .ok A') : whnfTy f₂ S Φ Γ A = .ok A' :=
  (whnfTy_mono hle S Φ Γ A).ok_eq h

theorem whnfTm_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {u : Bool} {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t t' : Tm d n}
    (h : whnfTm f₁ u S Φ Γ t = .ok t') : whnfTm f₂ u S Φ Γ t = .ok t' :=
  (whnfTm_mono hle u S Φ Γ t).ok_eq h

end Feijoa.Kernel
