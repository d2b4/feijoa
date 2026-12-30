import Feijoa.Kernel.Eval.Base

namespace Feijoa.Kernel

open Feijoa.Syntax

/-! ## 4. Fuel Monotonicity (`whnfTy_mono`, `whnfTm_mono`) -/

private theorem decodeIfF3Ty_mono {d n : Nat} {w₁ w₂ : Ty d n → CheckOutcome (Ty d n)}
    (hw : ∀ A, OutcomeLe (w₁ A) (w₂ A)) (A : Ty d n) :
    OutcomeLe (decodeIfF3Ty w₁ A) (decodeIfF3Ty w₂ A) := by
  cases A with
  | el a => exact hw (.el a)
  | glue φ T e B => exact hw (.glue φ T e B)
  | _ => exact .refl _

theorem synthNeutralTyWith_mono {d n : Nat} {w₁ w₂ : Ty d n → CheckOutcome (Ty d n)}
    (hw : ∀ A, OutcomeLe (w₁ A) (w₂ A)) (S : Sig) (Γ : Ctx d n) :
    ∀ (t : Tm d n), OutcomeLe (synthNeutralTyWith w₁ S Γ t) (synthNeutralTyWith w₂ S Γ t)
  | .app f _ =>
      (synthNeutralTyWith_mono hw S Γ f).bind fun
        | none => .refl _
        | some Tf => (decodeIfF3Ty_mono hw Tf).bind fun _ => .refl _
  | .fst p =>
      (synthNeutralTyWith_mono hw S Γ p).bind fun
        | none => .refl _
        | some Tp => (decodeIfF3Ty_mono hw Tp).bind fun _ => .refl _
  | .snd p =>
      (synthNeutralTyWith_mono hw S Γ p).bind fun
        | none => .refl _
        | some Tp => (decodeIfF3Ty_mono hw Tp).bind fun _ => .refl _
  | .papp p _ =>
      (synthNeutralTyWith_mono hw S Γ p).bind fun
        | none => .refl _
        | some Tp => (decodeIfF3Ty_mono hw Tp).bind fun _ => .refl _
  | .idRec _ _ _ _ e =>
      (synthNeutralTyWith_mono hw S Γ e).bind fun
        | none => .refl _
        | some Te => (decodeIfF3Ty_mono hw Te).bind fun _ => .refl _
  | .var _ | .const _ _ | .emptyRec _ _ | .boolRec _ _ _ _ | .natRec _ _ _ _
  | .sumRec _ _ _ _ | .listRec _ _ _ _ | .s1Rec _ _ _ _ | .suspRec _ _ _ _ _ | .coeSusp _ _ _ _
  | .truncRec _ _ _ _ | .coeTrunc _ _ _ _ | .coeId _ _ _ _ _ _
  | .quotRec _ _ _ _ _ | .coeQuot _ _ _ _ _
  | .pushoutRec _ _ _ _ _ | .coePushout _ _ _ _ _ _ _ _ | .coeHit _ _ _ _
  | .com _ _ _ _ _ _ | .fhcom _ _ _ _ _ _ | .ann _ _
  | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cS1 _ | .cU _ _
  | .glueTm _ _ _ _ _ _ | .unglue _ _ _ _
  | .tt | .true | .false | .zero | .natLit _ | .succ _ | .inl _ | .inr _
  | .lam _ _ | .pair _ _ | .plam _ | .abort | .split _ _ _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _ _ | .lift _
  | .nil | .cons _ _ | .cList _ | .base | .loop _
  | .north | .south | .merid _ _ | .cSusp _
  | .inTrunc _ | .squash _ _ _ | .cTrunc _ | .idIn _ _ | .cId _ _ _
  | .quotIn _ | .quotEq _ _ _ _ | .quotTrunc _ _ _ _ _ _ | .cQuot _ _
  | .inlP _ | .inrP _ | .glueP _ _ _ _ | .cPushout _ _ _ _ _ => .refl _

theorem whnfFacesWith_mono {d n : Nat} {w₁ w₂ : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    (hw : ∀ Φ t, OutcomeLe (w₁ Φ t) (w₂ Φ t)) (k : DataKind) (Φ₀ Φ : FaceCtx d)
    (u u' : Tm d n) :
    ∀ (φ : Cof d), OutcomeLe (whnfFacesWith w₁ k Φ₀ Φ u u' φ) (whnfFacesWith w₂ k Φ₀ Φ u u' φ)
  | .cor φ1 φ2 =>
      .ite (whnfFacesWith_mono hw k Φ₀ Φ u u' φ2) <| .ite (whnfFacesWith_mono hw k Φ₀ Φ u u' φ1) <|
        (whnfFacesWith_mono hw k Φ₀ Φ u u' φ1).bind fun
          | none => .refl _
          | some _ => (whnfFacesWith_mono hw k Φ₀ Φ u u' φ2).bind fun _ => .refl _
  | .ceq _ _ | .cand _ _ | .call _ => .ite ((hw _ _).bind fun _ => .refl _) (.refl _)

/-- `whnfSideWith` is monotone in its normalizer. -/
theorem whnfSideWith_mono {d n : Nat} {w₁ w₂ : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    (hw : ∀ Φ t, OutcomeLe (w₁ Φ t) (w₂ Φ t)) (k : DataKind) (Φ : FaceCtx d) (u : Tm d n)
    (φ : Cof d) : OutcomeLe (whnfSideWith w₁ k Φ u φ) (whnfSideWith w₂ k Φ u φ) :=
  (hw _ _).bind fun _ => by
    split
    · exact .ite (.refl _) ((whnfFacesWith_mono hw k _ Φ u _ _).bind fun _ => .refl _)
    · exact .refl _

theorem normTyWith_mono
    {wTy₁ wTy₂ : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTm₁ wTm₂ : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    (hTy : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) A, OutcomeLe (wTy₁ Φ Γ A) (wTy₂ Φ Γ A))
    (hTm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) t, OutcomeLe (wTm₁ Φ Γ t) (wTm₂ Φ Γ t)) :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ → ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      OutcomeLe (normTyWith wTy₁ wTm₁ f₁ Φ Γ A) (normTyWith wTy₂ wTm₂ f₂ Φ Γ A)
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, 0, hle, _, _, _, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hle, _, _, Φ, Γ, A => by
      have ih := @normTyWith_mono _ _ _ _ hTy hTm f₁ f₂ (Nat.le_of_succ_le_succ hle)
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

theorem sameOnFace_mono {d n : Nat} {w₁ w₂ : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    (hw : ∀ Φ t, OutcomeLe (w₁ Φ t) (w₂ Φ t)) (Φ : FaceCtx d) (e e' : Tm d n) :
    ∀ (φ : Cof d), OutcomeLe (sameOnFace w₁ Φ e e' φ) (sameOnFace w₂ Φ e e' φ)
  | .cor φ1 φ2 =>
      (sameOnFace_mono hw Φ e e' φ1).bind fun _ => .ite (sameOnFace_mono hw Φ e e' φ2) (.refl _)
  | .ceq _ _ | .cand _ _ | .call _ =>
      .ite (.refl _) ((hw _ _).bind fun _ => (hw _ _).bind fun _ => .refl _)

theorem sameEquivWith_mono {d n : Nat} {w₁ w₂ : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    (hw : ∀ Φ t, OutcomeLe (w₁ Φ t) (w₂ Φ t)) (Φ : FaceCtx d) (φ : Cof d) (e : Tm d n)
    (φ' : Cof d) (e' : Tm d n) :
    OutcomeLe (sameEquivWith w₁ Φ φ e φ' e') (sameEquivWith w₂ Φ φ e φ' e') :=
  .ite (.ite (.refl _) (sameOnFace_mono hw Φ e e' φ)) (.refl _)

theorem sameGlueWith_mono
    {wTy₁ wTy₂ : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTm₁ wTm₂ : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    (hTy : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) A, OutcomeLe (wTy₁ Φ Γ A) (wTy₂ Φ Γ A))
    (hTm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) t, OutcomeLe (wTm₁ Φ Γ t) (wTm₂ Φ Γ t))
    {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (φ : Cof d) (e : Tm d n) (B : Ty d n) (φ' : Cof d) (e' : Tm d n) (B' : Ty d n) :
    OutcomeLe (sameGlueWith wTy₁ wTm₁ f₁ Φ Γ φ e B φ' e' B')
      (sameGlueWith wTy₂ wTm₂ f₂ Φ Γ φ e B φ' e' B') :=
  .ite (.refl _) <| (sameEquivWith_mono (fun Φ t => hTm Φ Γ t) Φ φ e φ' e').bind fun _ =>
    .ite (.ite (.refl _) ((normTyWith_mono hTy hTm hle Φ Γ B).bind fun _ =>
      (normTyWith_mono hTy hTm hle Φ Γ B').bind fun _ => .refl _)) (.refl _)

theorem ifSameGlue_mono {c₁ c₂ : GlueCmp} [hc : GlueCmp.SameGlue c₁ c₂] {α : Type}
    {wTy₁ wTy₂ : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTm₁ wTm₂ : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    (hTy : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) A, OutcomeLe (wTy₁ Φ Γ A) (wTy₂ Φ Γ A))
    (hTm : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) t, OutcomeLe (wTm₁ Φ Γ t) (wTm₂ Φ Γ t))
    {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (φ : Cof d) (e : Tm d n) (B : Ty d n) (φ' : Cof d) (e' : Tm d n) (B' : Ty d n)
    {yes₁ no₁ yes₂ no₂ : Unit → CheckOutcome α}
    (hYes : OutcomeLe (yes₁ ()) (yes₂ ())) (hNo : OutcomeLe (no₁ ()) (no₂ ())) :
    OutcomeLe (ifSameGlue (cmp := c₁) wTy₁ wTm₁ f₁ Φ Γ φ e B φ' e' B' yes₁ no₁)
      (ifSameGlue (cmp := c₂) wTy₂ wTm₂ f₂ Φ Γ φ e B φ' e' B' yes₂ no₂) := by
  unfold ifSameGlue
  rw [hc.glue]
  cases c₂.glue with
  | asWritten => exact .ite hYes hNo
  | evaluated =>
      exact (sameGlueWith_mono hTy hTm hle Φ Γ φ e B φ' e' B').bind fun _ => .ite hYes hNo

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
      have ⟨ihTy, ihTm⟩ := whnf_le (c₁ := c₁) (c₂ := c₂) S f₁ (Nat.le_of_succ_le_succ hle)
      refine ⟨?_, ?_⟩
      · intro d n Φ Γ A
        match A with
        | .el a =>
            simp only [whnfTy]
            refine (ihTm true Φ Γ a).bind fun a' => ?_
            split <;> first | exact ihTy Φ Γ _ | exact .refl _
        | .glue φ T e B =>
            simp only [whnfTy]
            exact .ite (ihTy Φ Γ T) (.refl _)
        | .leaf k => cases k <;> exact .refl _
        | .unOp op _ => cases op <;> exact .refl _
        | .binder op _ _ => cases op <;> exact .refl _
        | .sum _ _ | .pathP _ _ _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => exact .refl _
      · intro u d n Φ Γ t
        match t with
        | .const c ls =>
            simp only [whnfTm]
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
            simp only [whnfTm]; exact ihTm u Φ Γ e
        | .app f arg =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ (peelApps f [arg]).1).bind fun head' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .fst p =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ p).bind fun p' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .snd p =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ p).bind fun p' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .papp p r =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ p).bind fun p' => ?_
            have hfb : ∀ q : Tm d n,
                OutcomeLe
                  (if entailsDec d Φ (.ceq r .zero) then
                    (synthNeutralTyWith (whnfTy (cmp := c₁) f₁ S Φ Γ) S Γ q).bind fun
                      | some Tp =>
                          (decodeIfF3Ty (whnfTy (cmp := c₁) f₁ S Φ Γ) Tp).bind fun
                            | .pathP _ a0 _ => whnfTm (cmp := c₁) f₁ u S Φ Γ a0
                            | _ => .ok (.papp q r)
                      | none => .ok (.papp q r)
                   else if entailsDec d Φ (.ceq r .one) then
                    (synthNeutralTyWith (whnfTy (cmp := c₁) f₁ S Φ Γ) S Γ q).bind fun
                      | some Tp =>
                          (decodeIfF3Ty (whnfTy (cmp := c₁) f₁ S Φ Γ) Tp).bind fun
                            | .pathP _ _ a1 => whnfTm (cmp := c₁) f₁ u S Φ Γ a1
                            | _ => .ok (.papp q r)
                      | none => .ok (.papp q r)
                   else .ok (.papp q r))
                  (if entailsDec d Φ (.ceq r .zero) then
                    (synthNeutralTyWith (whnfTy (cmp := c₂) f₂ S Φ Γ) S Γ q).bind fun
                      | some Tp =>
                          (decodeIfF3Ty (whnfTy (cmp := c₂) f₂ S Φ Γ) Tp).bind fun
                            | .pathP _ a0 _ => whnfTm (cmp := c₂) f₂ u S Φ Γ a0
                            | _ => .ok (.papp q r)
                      | none => .ok (.papp q r)
                   else if entailsDec d Φ (.ceq r .one) then
                    (synthNeutralTyWith (whnfTy (cmp := c₂) f₂ S Φ Γ) S Γ q).bind fun
                      | some Tp =>
                          (decodeIfF3Ty (whnfTy (cmp := c₂) f₂ S Φ Γ) Tp).bind fun
                            | .pathP _ _ a1 => whnfTm (cmp := c₂) f₂ u S Φ Γ a1
                            | _ => .ok (.papp q r)
                      | none => .ok (.papp q r)
                   else .ok (.papp q r)) := by
              intro q
              refine .ite ?_ (.ite ?_ (.refl _))
              · refine (synthNeutralTyWith_mono (ihTy Φ Γ) S Γ q).bind fun o => ?_
                cases o with
                | none => exact .refl _
                | some Tp =>
                    refine (decodeIfF3Ty_mono (ihTy Φ Γ) Tp).bind fun Tp' => ?_
                    split <;> first | exact ihTm u Φ Γ _ | exact .refl _
              · refine (synthNeutralTyWith_mono (ihTy Φ Γ) S Γ q).bind fun o => ?_
                cases o with
                | none => exact .refl _
                | some Tp =>
                    refine (decodeIfF3Ty_mono (ihTy Φ Γ) Tp).bind fun Tp' => ?_
                    split <;> first | exact ihTm u Φ Γ _ | exact .refl _
            split
            · exact ihTm u Φ Γ _
            · exact hfb _
        | .emptyRec C s =>
            simp only [whnfTm]
            exact (ihTm true Φ Γ s).bind fun _ => .refl _
        | .boolRec C s u0 u1 =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ s).bind fun s' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .natRec C z step s =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ s).bind fun s' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .sumRec C u0 v0 s =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ s).bind fun s' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .listRec C z c xs =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ xs).bind fun xs' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .loop r =>
            simp only [whnfTm]; exact .refl _
        | .s1Rec C b l x =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ x).bind fun x' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .merid a r =>
            simp only [whnfTm]; exact .refl _
        | .suspRec C nTerm sTerm m x =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ x).bind fun x' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .coeSusp A r r' b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) ?_
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .squash x y r =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ x) (.ite (ihTm u Φ Γ y) (.refl _))
        | .truncRec C f sq x =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ x).bind fun x' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .coeTrunc A r r' b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) ?_
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .idRec A a0 C dTerm e =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ e).bind fun e' => ?_
            split
            · exact .ite (ihTm u Φ Γ dTerm) (ihTm u Φ Γ _)
            · exact ihTm u Φ Γ _
            · exact .refl _
        | .coeId A a0 a1 r r' b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) ?_
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .quotEq _ _ _ _ =>
            simp only [whnfTm]; exact .refl _
        | .quotTrunc x y p q r s =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ (.papp p s))
              (.ite (ihTm u Φ Γ (.papp q s)) (.ite (ihTm u Φ Γ x) (.ite (ihTm u Φ Γ y) (.refl _))))
        | .quotRec C f eq tr x =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ x).bind fun x' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .coeQuot A R r r' b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) ?_
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .glueP _ _ _ _ =>
            simp only [whnfTm]; exact .refl _
        | .pushoutRec M fl fr fg x =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ x).bind fun x' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .coePushout A B C f g r r' b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) ?_
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .coeHit (.leaf _) _ _ _ | .coeHit (.unOp .list _) _ _ _ | .coeHit (.sum _ _) _ _ _
        | .coeHit (.binder _ _ _) _ _ _ | .coeHit (.pathP _ _ _) _ _ _ | .coeHit (.el _) _ _ _
        | .coeHit (.glue _ _ _ _) _ _ _ =>
            simp only [whnfTm]; exact .refl _
        | .split φ t1 ψ t2 =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ t1) (.ite (ihTm u Φ Γ t2) (.refl _))
        | .com A r r' φ t1 b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) (.ite (ihTm u Φ Γ (t1.dsubst1Fast r')) ?_)
            refine (ihTy Φ.dshiftFast Γ.dshiftFast A).bind fun A' => ?_
            match A' with
            | .unit | .el _ => exact .refl _
            | .empty | .bool | .nat | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _
            | .pushout _ _ _ _ _
            | .pi _ _ | .sigma _ _ | .pathP _ _ _ | .u _ | .glue _ _ _ _ => exact ihTm u Φ Γ _
            | .sum A0 B0 =>
                have hfb : OutcomeLe
                    (match tyDown0 (.sum A0 B0) with
                     | some (.sum A1 B1) => whnfTm (cmp := c₁) f₁ u S Φ Γ (.fhcom (.sum A1 B1) r r' φ t1 b)
                     | _ => .ok (.com (.sum A0 B0) r r' φ t1 b))
                    (match tyDown0 (.sum A0 B0) with
                     | some (.sum A1 B1) => whnfTm (cmp := c₂) f₂ u S Φ Γ (.fhcom (.sum A1 B1) r r' φ t1 b)
                     | _ => .ok (.com (.sum A0 B0) r r' φ t1 b)) := by
                  split <;> first | exact ihTm u Φ Γ _ | exact .refl _
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                split
                · refine .ite (ihTm u Φ Γ _) ?_
                  refine (whnfSideWith_mono (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
                  split <;> first | exact ihTm u Φ Γ _ | exact hfb
                · refine .ite (ihTm u Φ Γ _) ?_
                  refine (whnfSideWith_mono (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
                  split <;> first | exact ihTm u Φ Γ _ | exact hfb
                · exact hfb
            | .list A0 =>
                have hfb : OutcomeLe
                    (match tyDown0 (.list A0) with
                     | some (.list A1) => whnfTm (cmp := c₁) f₁ u S Φ Γ (.fhcom (.list A1) r r' φ t1 b)
                     | _ => .ok (.com (.list A0) r r' φ t1 b))
                    (match tyDown0 (.list A0) with
                     | some (.list A1) => whnfTm (cmp := c₂) f₂ u S Φ Γ (.fhcom (.list A1) r r' φ t1 b)
                     | _ => .ok (.com (.list A0) r r' φ t1 b)) := by
                  split <;> first | exact ihTm u Φ Γ _ | exact .refl _
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                split
                · refine .ite (.refl _) ?_
                  refine (whnfSideWith_mono (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
                  split <;> first | exact .refl _ | exact hfb
                · refine .ite (ihTm u Φ Γ _) ?_
                  refine (whnfSideWith_mono (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
                  split <;> first | exact ihTm u Φ Γ _ | exact hfb
                · exact hfb
        | .fhcom A r r' φ t1 b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) (.ite (ihTm u Φ Γ (t1.dsubst1Fast r')) ?_)
            split
            · refine (ihTm true Φ Γ b).bind fun b' => ?_
              split
              · refine .ite (.refl _) ?_
                exact (whnfSideWith_mono (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun _ => .refl _
              · refine .ite (.refl _) ?_
                exact (whnfSideWith_mono (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun _ => .refl _
              · exact .refl _
            · refine (ihTm true Φ Γ b).bind fun b' => ?_
              refine .ite (.refl _) ?_
              split
              · refine .ite (.refl _) ?_
                exact (whnfSideWith_mono (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun _ => .refl _
              · refine .ite (ihTm u Φ Γ _) ?_
                refine (whnfSideWith_mono (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
                split <;> first | exact ihTm u Φ Γ _ | exact .refl _
              · exact .refl _
            · refine (ihTm true Φ Γ b).bind fun b' => ?_
              split
              · refine .ite (ihTm u Φ Γ _) ?_
                refine (whnfSideWith_mono (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
                split <;> first | exact ihTm u Φ Γ _ | exact .refl _
              · refine .ite (ihTm u Φ Γ _) ?_
                refine (whnfSideWith_mono (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
                split <;> first | exact ihTm u Φ Γ _ | exact .refl _
              · exact .refl _
            · refine (ihTm true Φ Γ b).bind fun b' => ?_
              split
              · refine .ite (.refl _) ?_
                exact (whnfSideWith_mono (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun _ => .refl _
              · refine .ite (ihTm u Φ Γ _) ?_
                refine (whnfSideWith_mono (fun Φ t => ihTm true Φ Γ.dshiftFast t) _ _ t1 _).bind fun u' => ?_
                split <;> first | exact ihTm u Φ Γ _ | exact .refl _
              · exact .refl _
            · exact .refl _
        | .cGlue φ t1 e b =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ t1) (.refl _)
        | .glueTm φ U e B t1 a =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ t1) (.refl _)
        | .unglue φ e B g =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ _) ?_
            refine (ihTm true Φ Γ g).bind fun g' => ?_
            split
            · exact ifSameGlue_mono (fun Φ Γ A => ihTy Φ Γ A) (fun Φ Γ t => ihTm true Φ Γ t)
                (Nat.le_of_succ_le_succ hle) Φ Γ _ _ _ _ _ _ (ihTm u Φ Γ _) (.refl _)
            · exact .refl _
        | .lift a =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ a).bind fun a' => ?_
            split <;> first | exact ihTm u Φ Γ _ | exact .refl _
        | .leaf k => cases k <;> exact .refl _
        | .cBinder op _ _ => cases op <;> exact .refl _
        | .var _
        | .succ _ | .inl _ | .inr _ | .cList _ | .cSusp _ | .inTrunc _ | .cTrunc _ | .quotIn _
        | .inlP _ | .inrP _
        | .pair _ _ | .cSum _ _ | .cons _ _
        | .lam _ _ | .plam _ | .cPathP _ _ _ | .idIn _ _ | .cId _ _ _ | .cQuot _ _
        | .cPushout _ _ _ _ _ => exact .refl _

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
