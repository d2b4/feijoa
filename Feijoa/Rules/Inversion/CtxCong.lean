module

public import Feijoa.Rules.Stability

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## 1. Context Well-Formedness Presupposition -/

private theorem CtxWf.of_dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    (h : CtxWf S Φ.dshift Γ.dshift) : CtxWf S Φ Γ := by
  have h1 := h.dsubst (DSub.single .zero)
  have hΦ : ∀ (Φ : FaceCtx d), FaceCtx.dsubst (DSub.single .zero) (FaceCtx.dshift Φ) = Φ := fun Ψ => by
    induction Ψ with
    | nil => rfl
    | cons φ Ψ ih =>
        change (φ.dshift.dsubst1 .zero) :: (FaceCtx.dsubst (DSub.single .zero) (FaceCtx.dshift Ψ)) = φ :: Ψ
        rw [Cof.dsubst1_dshift, ih]
  rw [hΦ Φ] at h1
  simpa only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] using h1

set_option maxHeartbeats 2400000 in
mutual
  theorem TyWf.ctxWf {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A → CtxWf S Φ Γ
    | _, _, _, _, _, .empty hΓ => hΓ
    | _, _, _, _, _, .unit hΓ => hΓ
    | _, _, _, _, _, .bool hΓ => hΓ
    | _, _, _, _, _, .nat hΓ => hΓ
    | _, _, _, _, _, .sum hA _ => hA.ctxWf
    | _, _, _, _, _, .pi hA _ => hA.ctxWf
    | _, _, _, _, _, .sigma hA _ => hA.ctxWf
    | _, _, _, _, _, .pathP _ ha0 _ => ha0.ctxWf
    | _, _, _, _, _, .u _ hΓ => hΓ
    | _, _, _, _, _, .el ha => ha.ctxWf
    | _, _, _, _, _, .glue _ hB _ => hB.ctxWf
    | _, _, _, _, _, .list hA => hA.ctxWf
    | _, _, _, _, _, .s1 hΓ => hΓ
    | _, _, _, _, _, .susp hA => hA.ctxWf
    | _, _, _, _, _, .trunc hA => hA.ctxWf
    | _, _, _, _, _, .id hA _ _ => hA.ctxWf
    | _, _, _, _, _, .quot hA _ => hA.ctxWf
    | _, _, _, _, _, .pushout hA _ _ _ _ => hA.ctxWf

  theorem HasType.ctxWf {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → CtxWf S Φ Γ
    | _, _, _, _, _, _, .var hΓ _ => hΓ
    | _, _, _, _, _, _, .const hΓ _ _ => hΓ
    | _, _, _, _, _, _, .emptyRec _ ht => ht.ctxWf
    | _, _, _, _, _, _, .tt hΓ => hΓ
    | _, _, _, _, _, _, .true hΓ => hΓ
    | _, _, _, _, _, _, .false hΓ => hΓ
    | _, _, _, _, _, _, .boolRec _ ht _ _ => ht.ctxWf
    | _, _, _, _, _, _, .zero hΓ => hΓ
    | _, _, _, _, _, _, .natLit _ hΓ => hΓ
    | _, _, _, _, _, _, .succ ht => ht.ctxWf
    | _, _, _, _, _, _, .natRec _ _ _ ht => ht.ctxWf
    | _, _, _, _, _, _, .inl hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, .inr hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, .sumRec hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .lam hA _ => hA.ctxWf
    | _, _, _, _, _, _, .app hf _ => hf.ctxWf
    | _, _, _, _, _, _, .pair hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .fst hp => hp.ctxWf
    | _, _, _, _, _, _, .snd hp => hp.ctxWf
    | _, _, _, _, _, _, .plam _ _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, .papp hp _ => hp.ctxWf
    | _, _, _, _, _, _, .abort _ hA => hA.ctxWf
    | _, _, _, _, _, _, .split _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .com _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, .fhcom _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .ann hA _ => hA.ctxWf
    | _, _, _, _, _, _, .cEmpty _ hΓ => hΓ
    | _, _, _, _, _, _, .cUnit _ hΓ => hΓ
    | _, _, _, _, _, _, .cBool _ hΓ => hΓ
    | _, _, _, _, _, _, .cNat _ hΓ => hΓ
    | _, _, _, _, _, _, .cU _ hΓ => hΓ
    | _, _, _, _, _, _, .cSum ha _ => ha.ctxWf
    | _, _, _, _, _, _, .cPi ha _ => ha.ctxWf
    | _, _, _, _, _, _, .cSigma ha _ => ha.ctxWf
    | _, _, _, _, _, _, .cPathP _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, .cGlue _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, .lift ha => ha.ctxWf
    | _, _, _, _, _, _, .glueTm _ hB _ _ _ _ => hB.ctxWf
    | _, _, _, _, _, _, .unglue _ hB _ _ => hB.ctxWf
    | _, _, _, _, _, _, .nil hA => hA.ctxWf
    | _, _, _, _, _, _, .cons hh _ => hh.ctxWf
    | _, _, _, _, _, _, .listRec hA _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .cList ha => ha.ctxWf
    | _, _, _, _, _, _, .base hΓ => hΓ
    | _, _, _, _, _, _, .loop _ hΓ => hΓ
    | _, _, _, _, _, _, .s1Rec _ _ _ _ _ hx => hx.ctxWf
    | _, _, _, _, _, _, .cS1 _ hΓ => hΓ
    | _, _, _, _, _, _, .north hA => hA.ctxWf
    | _, _, _, _, _, _, .south hA => hA.ctxWf
    | _, _, _, _, _, _, .merid _ ha => ha.ctxWf
    | _, _, _, _, _, _, .suspRec hA _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .coeSusp _ hb => hb.ctxWf
    | _, _, _, _, _, _, .cSusp ha => ha.ctxWf
    | _, _, _, _, _, _, .inTrunc ha => ha.ctxWf
    | _, _, _, _, _, _, .squash _ hx _ => hx.ctxWf
    | _, _, _, _, _, _, .truncRec hA _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .coeTrunc _ hb => hb.ctxWf
    | _, _, _, _, _, _, .cTrunc ha => ha.ctxWf
    | _, _, _, _, _, _, .idIn hA _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .idRec hA _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .coeId _ _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, .cId ha _ _ => ha.ctxWf
    | _, _, _, _, _, _, .quotIn hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, .quotEq _ hA _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .quotTrunc _ _ hx _ _ _ => hx.ctxWf
    | _, _, _, _, _, _, .quotRec hA _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .coeQuot _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, .cQuot ha _ => ha.ctxWf
    | _, _, _, _, _, _, .inlP hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .inrP hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .glueP _ hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .pushoutRec hA _ _ _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .coePushout _ _ _ _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, .cPushout ha _ _ _ _ => ha.ctxWf
    | _, _, _, _, _, _, .conv ht _ => ht.ctxWf

  theorem TyEq.ctxWf {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEq S Φ Γ A B → CtxWf S Φ Γ
    | _, _, _, _, _, _, .refl hA => hA.ctxWf
    | _, _, _, _, _, _, .sym h' => h'.ctxWf
    | _, _, _, _, _, _, .trans h1 _ => h1.ctxWf
    | _, _, _, _, _, _, .absurd _ hA _ => hA.ctxWf
    | _, _, _, _, _, _, .split _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .sum hA _ => hA.ctxWf
    | _, _, _, _, _, _, .pi hAwf _ _ => hAwf.ctxWf
    | _, _, _, _, _, _, .sigma hAwf _ _ => hAwf.ctxWf
    | _, _, _, _, _, _, .pathP _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, .u_cong hΓ _ => hΓ
    | _, _, _, _, _, _, .el_cong ha => ha.ctxWf
    | _, _, _, _, _, _, .el_cEmpty _ hΓ => hΓ
    | _, _, _, _, _, _, .el_cUnit _ hΓ => hΓ
    | _, _, _, _, _, _, .el_cBool _ hΓ => hΓ
    | _, _, _, _, _, _, .el_cNat _ hΓ => hΓ
    | _, _, _, _, _, _, .el_cU _ hΓ => hΓ
    | _, _, _, _, _, _, .el_cSum ha _ => ha.ctxWf
    | _, _, _, _, _, _, .el_cPi ha _ => ha.ctxWf
    | _, _, _, _, _, _, .el_cSigma ha _ => ha.ctxWf
    | _, _, _, _, _, _, .el_cPathP _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, .el_cGlue _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, .el_lift ha => ha.ctxWf
    | _, _, _, _, _, _, .glue_face _ _ hB _ => hB.ctxWf
    | _, _, _, _, _, _, .glue_cong _ _ hB _ => hB.ctxWf
    | _, _, _, _, _, _, .sum_inj_l h => h.ctxWf
    | _, _, _, _, _, _, .sum_inj_r h => h.ctxWf
    | _, _, _, _, _, _, .pi_inj_dom h => h.ctxWf
    | _, _, _, _, _, _, .pi_inj_cod h _ => h.ctxWf
    | _, _, _, _, _, _, .sigma_inj_dom h => h.ctxWf
    | _, _, _, _, _, _, .sigma_inj_cod h _ => h.ctxWf
    | _, _, _, _, _, _, .pathP_inj_ty _ h => h.ctxWf
    | _, _, _, _, _, _, .u_pred_inj h => h.ctxWf
    | _, _, _, _, _, _, .u_succ_cong h => h.ctxWf
    | _, _, _, _, _, _, .u_lmax_cong h1 _ => h1.ctxWf
    | _, _, _, _, _, _, .list hA => hA.ctxWf
    | _, _, _, _, _, _, .el_cList ha => ha.ctxWf
    | _, _, _, _, _, _, .list_inj h => h.ctxWf
    | _, _, _, _, _, _, .el_cS1 _ hΓ => hΓ
    | _, _, _, _, _, _, .susp hA => hA.ctxWf
    | _, _, _, _, _, _, .el_cSusp ha => ha.ctxWf
    | _, _, _, _, _, _, .susp_inj h => h.ctxWf
    | _, _, _, _, _, _, .trunc hA => hA.ctxWf
    | _, _, _, _, _, _, .el_cTrunc ha => ha.ctxWf
    | _, _, _, _, _, _, .trunc_inj h => h.ctxWf
    | _, _, _, _, _, _, .id hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, .el_cId ha _ _ => ha.ctxWf
    | _, _, _, _, _, _, .id_inj_ty h => h.ctxWf
    | _, _, _, _, _, _, .quot hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, .el_cQuot ha _ => ha.ctxWf
    | _, _, _, _, _, _, .quot_inj_A h => h.ctxWf
    | _, _, _, _, _, _, .quot_inj_R h _ _ => h.ctxWf
    | _, _, _, _, _, _, .pushout hA _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .el_cPushout ha _ _ _ _ => ha.ctxWf
    | _, _, _, _, _, _, .pushout_inj_A h => h.ctxWf
    | _, _, _, _, _, _, .pushout_inj_B h => h.ctxWf
    | _, _, _, _, _, _, .pushout_inj_C h => h.ctxWf

  theorem TmEq.ctxWf {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
        TmEq S Φ Γ t u A → CtxWf S Φ Γ
    | _, _, _, _, _, _, _, .refl ht => ht.ctxWf
    | _, _, _, _, _, _, _, .sym h' => h'.ctxWf
    | _, _, _, _, _, _, _, .trans h1 _ => h1.ctxWf
    | _, _, _, _, _, _, _, .conv h' _ => h'.ctxWf
    | _, _, _, _, _, _, _, .absurd _ ht _ => ht.ctxWf
    | _, _, _, _, _, _, _, .split _ ht _ _ _ => ht.ctxWf
    | _, _, _, _, _, _, _, .const_delta hΓ _ _ => hΓ
    | _, _, _, _, _, _, _, .const_cong hΓ _ _ _ => hΓ
    | _, _, _, _, _, _, _, .ann_beta hA _ => hA.ctxWf
    | _, _, _, _, _, _, _, .unit_eta ht _ => ht.ctxWf
    | _, _, _, _, _, _, _, .boolRec_true _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, _, .boolRec_false _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, _, .natLit_zero hΓ => hΓ
    | _, _, _, _, _, _, _, .natLit_succ _ hΓ => hΓ
    | _, _, _, _, _, _, _, .natRec_zero _ hz _ => hz.ctxWf
    | _, _, _, _, _, _, _, .natRec_succ _ hz _ _ => hz.ctxWf
    | _, _, _, _, _, _, _, .sumRec_inl hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .sumRec_inr hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .pi_beta hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .pi_eta hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .sigma_fst_beta hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .sigma_snd_beta hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .sigma_eta hp _ _ _ => hp.ctxWf
    | _, _, _, _, _, _, _, .papp_plam _ _ _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, _, .papp_zero hp => hp.ctxWf
    | _, _, _, _, _, _, _, .papp_one hp => hp.ctxWf
    | _, _, _, _, _, _, _, .pathP_eta hp _ _ => hp.ctxWf
    | _, _, _, _, _, _, _, .split_l _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .split_r _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .com_refl _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_face _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_fhcom _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .com_pi _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_sigma _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_pathP _ _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_sum_inl _ _ _ _ _ hb _ _ _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_sum_inr _ _ _ _ _ hb _ _ _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_glue _ _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_u hΓ _ _ _ => hΓ
    | _, _, _, _, _, _, _, .lift_cEmpty _ hΓ => hΓ
    | _, _, _, _, _, _, _, .lift_cUnit _ hΓ => hΓ
    | _, _, _, _, _, _, _, .lift_cBool _ hΓ => hΓ
    | _, _, _, _, _, _, _, .lift_cNat _ hΓ => hΓ
    | _, _, _, _, _, _, _, .lift_cU _ hΓ => hΓ
    | _, _, _, _, _, _, _, .lift_cSum ha _ => ha.ctxWf
    | _, _, _, _, _, _, _, .lift_cPi ha _ => ha.ctxWf
    | _, _, _, _, _, _, _, .lift_cSigma ha _ => ha.ctxWf
    | _, _, _, _, _, _, _, .lift_cPathP _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, _, .lift_cGlue _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .cGlue_face _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .glueTm_face _ _ hB _ _ _ _ => hB.ctxWf
    | _, _, _, _, _, _, _, .unglue_face _ _ hB _ _ => hB.ctxWf
    | _, _, _, _, _, _, _, .unglue_beta _ hB _ _ _ _ => hB.ctxWf
    | _, _, _, _, _, _, _, .glue_eta _ hB _ _ _ _ _ => hB.ctxWf
    | _, _, _, _, _, _, _, .fhcom_refl _ _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .fhcom_face _ _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .fhcom_true _ hb _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .fhcom_false _ hb _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .fhcom_zero _ hb _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .fhcom_succ _ _ _ hb _ _ _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .fhcom_inl hA _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .fhcom_inr hA _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .emptyRec_cong _ ht => ht.ctxWf
    | _, _, _, _, _, _, _, .boolRec_cong _ ht _ _ => ht.ctxWf
    | _, _, _, _, _, _, _, .succ_cong ht => ht.ctxWf
    | _, _, _, _, _, _, _, .natRec_cong _ _ hz _ _ => hz.ctxWf
    | _, _, _, _, _, _, _, .inl_cong hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .inr_cong hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .sumRec_cong hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .lam_cong hAwf _ _ => hAwf.ctxWf
    | _, _, _, _, _, _, _, .app_cong hf _ => hf.ctxWf
    | _, _, _, _, _, _, _, .pair_cong hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .fst_cong hp => hp.ctxWf
    | _, _, _, _, _, _, _, .snd_cong hp => hp.ctxWf
    | _, _, _, _, _, _, _, .plam_cong _ _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, _, .papp_cong hp _ => hp.ctxWf
    | _, _, _, _, _, _, _, .split_cong _ hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .com_cong _ _ _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .fhcom_cong _ _ hA _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .ann_cong hA _ => hA.ctxWf
    | _, _, _, _, _, _, _, .cEmpty_cong hΓ _ => hΓ
    | _, _, _, _, _, _, _, .cUnit_cong hΓ _ => hΓ
    | _, _, _, _, _, _, _, .cBool_cong hΓ _ => hΓ
    | _, _, _, _, _, _, _, .cNat_cong hΓ _ => hΓ
    | _, _, _, _, _, _, _, .cU_cong hΓ _ _ _ => hΓ
    | _, _, _, _, _, _, _, .cSum_cong ha _ => ha.ctxWf
    | _, _, _, _, _, _, _, .cPi_cong hawf _ _ => hawf.ctxWf
    | _, _, _, _, _, _, _, .cSigma_cong hawf _ _ => hawf.ctxWf
    | _, _, _, _, _, _, _, .cPathP_cong _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, _, .cGlue_cong _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .lift_cong ha => ha.ctxWf
    | _, _, _, _, _, _, _, .glueTm_cong _ _ hB _ _ _ _ => hB.ctxWf
    | _, _, _, _, _, _, _, .unglue_cong _ _ hB _ _ => hB.ctxWf
    | _, _, _, _, _, _, _, .listRec_nil hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .listRec_cons hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .com_list_nil _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_list_cons _ _ _ _ _ hb _ _ _ _ _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .fhcom_nil hA _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .fhcom_cons hA _ _ _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .lift_cList ha => ha.ctxWf
    | _, _, _, _, _, _, _, .cons_cong hh _ => hh.ctxWf
    | _, _, _, _, _, _, _, .listRec_cong hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .cList_cong ha => ha.ctxWf
    | _, _, _, _, _, _, _, .loop_zero hΓ => hΓ
    | _, _, _, _, _, _, _, .loop_one hΓ => hΓ
    | _, _, _, _, _, _, _, .loop_cong hΓ _ => hΓ
    | _, _, _, _, _, _, _, .s1Rec_base _ hb _ _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .s1Rec_loop _ _ hb _ _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .s1Rec_fhcom _ hb _ _ _ _ _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .lift_cS1 _ hΓ => hΓ
    | _, _, _, _, _, _, _, .cS1_cong hΓ _ => hΓ
    | _, _, _, _, _, _, _, .s1Rec_cong _ _ hb _ _ _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .merid_zero ha => ha.ctxWf
    | _, _, _, _, _, _, _, .merid_one ha => ha.ctxWf
    | _, _, _, _, _, _, _, .merid_cong ha _ => ha.ctxWf
    | _, _, _, _, _, _, _, .suspRec_north hA _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .suspRec_south hA _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .suspRec_merid _ hA _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .suspRec_fhcom hA _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .suspRec_cong hA _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .coeSusp_refl _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, _, .coeSusp_north hA => CtxWf.of_dshift hA.ctxWf
    | _, _, _, _, _, _, _, .coeSusp_south hA => CtxWf.of_dshift hA.ctxWf
    | _, _, _, _, _, _, _, .coeSusp_merid _ ha => ha.ctxWf
    | _, _, _, _, _, _, _, .coeSusp_fhcom _ _ hc _ => hc.ctxWf
    | _, _, _, _, _, _, _, .coeSusp_cong _ _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, _, .com_susp _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .lift_cSusp ha => ha.ctxWf
    | _, _, _, _, _, _, _, .cSusp_cong ha => ha.ctxWf
    | _, _, _, _, _, _, _, .inTrunc_cong ha => ha.ctxWf
    | _, _, _, _, _, _, _, .squash_zero hx _ => hx.ctxWf
    | _, _, _, _, _, _, _, .squash_one hx _ => hx.ctxWf
    | _, _, _, _, _, _, _, .squash_cong hx _ _ => hx.ctxWf
    | _, _, _, _, _, _, _, .truncRec_inTrunc hA _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .truncRec_squash _ hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .truncRec_fhcom hA _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .truncRec_cong hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .coeTrunc_refl _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc _ ha => ha.ctxWf
    | _, _, _, _, _, _, _, .coeTrunc_squash _ hx _ => hx.ctxWf
    | _, _, _, _, _, _, _, .coeTrunc_fhcom _ _ hc _ => hc.ctxWf
    | _, _, _, _, _, _, _, .coeTrunc_cong _ _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, _, .com_trunc _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .lift_cTrunc ha => ha.ctxWf
    | _, _, _, _, _, _, _, .cTrunc_cong ha => ha.ctxWf
    | _, _, _, _, _, _, _, .id_inj_left h => h.ctxWf
    | _, _, _, _, _, _, _, .id_inj_right h => h.ctxWf
    | _, _, _, _, _, _, _, .idIn_cong hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .idRec_idIn hA _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .idRec_fhcom hA _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .idRec_cong hA _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .coeId_refl _ _ _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, _, .coeId_idIn _ _ _ hp _ => hp.ctxWf
    | _, _, _, _, _, _, _, .coeId_fhcom _ _ _ _ hc _ => hc.ctxWf
    | _, _, _, _, _, _, _, .coeId_cong _ _ _ _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, _, .com_id _ _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .lift_cId ha _ _ => ha.ctxWf
    | _, _, _, _, _, _, _, .cId_cong ha _ _ => ha.ctxWf
    | _, _, _, _, _, _, _, .quotIn_cong hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .quotEq_zero hA _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .quotEq_one hA _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .quotEq_cong hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .quotTrunc_r0 _ hx _ _ _ => hx.ctxWf
    | _, _, _, _, _, _, _, .quotTrunc_r1 _ hx _ _ _ => hx.ctxWf
    | _, _, _, _, _, _, _, .quotTrunc_s0 _ hx _ _ _ => hx.ctxWf
    | _, _, _, _, _, _, _, .quotTrunc_s1 _ hx _ _ _ => hx.ctxWf
    | _, _, _, _, _, _, _, .quotTrunc_cong hx _ _ _ _ _ => hx.ctxWf
    | _, _, _, _, _, _, _, .quotRec_quotIn hA _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .quotRec_quotEq _ hA _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .quotRec_quotTrunc _ _ hA _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .quotRec_fhcom hA _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .quotRec_cong hA _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .coeQuot_refl _ _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, _, .coeQuot_quotIn _ _ ha => ha.ctxWf
    | _, _, _, _, _, _, _, .coeQuot_quotEq _ _ ha0 _ _ => ha0.ctxWf
    | _, _, _, _, _, _, _, .coeQuot_quotTrunc _ _ hx _ _ _ => hx.ctxWf
    | _, _, _, _, _, _, _, .coeQuot_fhcom _ _ _ hc _ => hc.ctxWf
    | _, _, _, _, _, _, _, .coeQuot_cong _ _ _ _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, _, .com_quot _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .lift_cQuot ha _ => ha.ctxWf
    | _, _, _, _, _, _, _, .cQuot_cong ha _ _ => ha.ctxWf
    | _, _, _, _, _, _, _, .pushout_inj_f h => h.ctxWf
    | _, _, _, _, _, _, _, .pushout_inj_g h => h.ctxWf
    | _, _, _, _, _, _, _, .inlP_cong hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .inrP_cong hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .glueP_zero hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .glueP_one hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .glueP_cong hA _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .pushoutRec_inlP hA _ _ _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .pushoutRec_inrP hA _ _ _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .pushoutRec_glueP _ hA _ _ _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .pushoutRec_fhcom hA _ _ _ _ _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .pushoutRec_cong hA _ _ _ _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .coePushout_refl _ _ _ _ _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, _, .coePushout_inlP _ _ _ _ _ ha => ha.ctxWf
    | _, _, _, _, _, _, _, .coePushout_inrP _ _ _ _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, _, .coePushout_glueP _ _ _ _ _ hc => hc.ctxWf
    | _, _, _, _, _, _, _, .coePushout_fhcom _ _ _ _ _ _ hc _ => hc.ctxWf
    | _, _, _, _, _, _, _, .coePushout_cong _ _ _ _ _ _ _ hb => hb.ctxWf
    | _, _, _, _, _, _, _, .com_pushout _ _ _ _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .lift_cPushout ha _ _ _ _ => ha.ctxWf
    | _, _, _, _, _, _, _, .cPushout_cong ha _ _ _ _ => ha.ctxWf
end

theorem CtxWf.inv_snoc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
    CtxWf S Φ (.snoc Γ A) → CtxWf S Φ Γ ∧ TyWf S Φ Γ A
  | .snoc hΓ hA => ⟨hΓ, hA⟩

theorem CtxWf.lookup_tyWf {S : Sig} {d : Nat} {Φ : FaceCtx d} :
    ∀ {n : Nat} {Γ : Ctx d n}, CtxWf S Φ Γ → (x : Fin n) → TyWf S Φ Γ (Γ.lookup x)
  | _ + 1, .snoc _ _, .snoc hΓ hA, ⟨0, _⟩ => TyWf.tshift hΓ hA hA
  | _ + 1, .snoc _ _, .snoc hΓ hA, ⟨k + 1, hk⟩ =>
      TyWf.tshift hΓ hA (hΓ.lookup_tyWf ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-! ## 2. One-Step & General Telescope Context Conversion (`ctxConv1`, `CtxEq`, `ctxConv`) -/

theorem SubValid.ctxConv1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n}
    (hΓ : CtxWf S Φ Γ) (hA' : TyWf S Φ Γ A') (hEq : TyEq S Φ Γ A' A) :
    SubValid S Φ (.snoc Γ A') (.snoc Γ A) TSub.id := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ A') (.var 0) (A.tshift.tsubst TSub.id)
    rw [Ty.tsubst_id]
    have hv : HasType S Φ (.snoc Γ A') (.var 0) A'.tshift := .var (.snoc hΓ hA') 0
    exact .conv hv (hEq.tshift hΓ hA')
  · change HasType S Φ (.snoc Γ A') (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.id)
    rw [Ty.tsubst_id]
    exact .var (.snoc hΓ hA') j.succ

theorem TyWf.ctxConv1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {B : Ty d (n + 1)}
    (hB : TyWf S Φ (.snoc Γ A) B) (hA' : TyWf S Φ Γ A') (hEq : TyEq S Φ Γ A' A) :
    TyWf S Φ (.snoc Γ A') B := by
  have h := hB.tsubst (.snoc hA'.ctxWf hA') (SubValid.ctxConv1 hA'.ctxWf hA' hEq)
  rw [Ty.tsubst_id] at h
  exact h

theorem HasType.ctxConv1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {t : Tm d (n + 1)} {B : Ty d (n + 1)}
    (ht : HasType S Φ (.snoc Γ A) t B) (hA' : TyWf S Φ Γ A') (hEq : TyEq S Φ Γ A' A) :
    HasType S Φ (.snoc Γ A') t B := by
  have h := ht.tsubst (.snoc hA'.ctxWf hA') (SubValid.ctxConv1 hA'.ctxWf hA' hEq)
  rw [Tm.tsubst_id, Ty.tsubst_id] at h
  exact h

theorem TyEq.ctxConv1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {B B' : Ty d (n + 1)}
    (hB : TyEq S Φ (.snoc Γ A) B B') (hA' : TyWf S Φ Γ A') (hEq : TyEq S Φ Γ A' A) :
    TyEq S Φ (.snoc Γ A') B B' := by
  have h := hB.tsubst (.snoc hA'.ctxWf hA') (SubValid.ctxConv1 hA'.ctxWf hA' hEq)
  rw [Ty.tsubst_id, Ty.tsubst_id] at h
  exact h

theorem TmEq.ctxConv1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {t u : Tm d (n + 1)} {B : Ty d (n + 1)}
    (h : TmEq S Φ (.snoc Γ A) t u B) (hA' : TyWf S Φ Γ A') (hEq : TyEq S Φ Γ A' A) :
    TmEq S Φ (.snoc Γ A') t u B := by
  have h' := h.tsubst (.snoc hA'.ctxWf hA') (SubValid.ctxConv1 hA'.ctxWf hA' hEq)
  rw [Tm.tsubst_id, Tm.tsubst_id, Ty.tsubst_id] at h'
  exact h'

/-- Pointwise judgmental equality of local telescopes `S ∣ Ψ ∣ Φ ⊢ Δ ≡ Γ`. -/
inductive CtxEq (S : Sig) {d : Nat} (Φ : FaceCtx d) : {n : Nat} → Ctx d n → Ctx d n → Prop where
  | nil : CtxEq S Φ .nil .nil
  | snoc {n : Nat} {Δ Γ : Ctx d n} {A B : Ty d n} :
      CtxEq S Φ Δ Γ → TyEq S Φ Δ A B → CtxEq S Φ (.snoc Δ A) (.snoc Γ B)

theorem CtxEq.refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    CtxWf S Φ Γ → CtxEq S Φ Γ Γ
  | .nil => .nil
  | .snoc hΓ hA => .snoc (CtxEq.refl hΓ) (.refl hA)

theorem CtxEq.faceCut {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} (hΨ : FaceEntails Ψ Φ)
    {Δ Γ : Ctx d n} : CtxEq S Φ Δ Γ → CtxEq S Ψ Δ Γ
  | .nil => .nil
  | .snoc h hAB => .snoc (h.faceCut hΨ) (hAB.faceCut hΨ)

theorem CtxEq.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Δ Γ : Ctx d n} :
    CtxEq S Φ Δ Γ → CtxEq S Φ.dshift Δ.dshift Γ.dshift
  | .nil => .nil
  | .snoc h hAB => .snoc h.dshift hAB.dshift

theorem SubValid.of_ctxEq {S : Sig} {d : Nat} {Φ : FaceCtx d} :
    ∀ {n : Nat} {Δ Γ : Ctx d n}, CtxWf S Φ Δ → CtxEq S Φ Δ Γ → SubValid S Φ Δ Γ TSub.id
  | 0, .nil, .nil, _, .nil => fun x => Fin.elim0 x
  | _ + 1, .snoc _ _, .snoc _ _, .snoc hΔ hA', .snoc hΔΓ hAB => by
      intro x
      refine Fin.cases ?_ (fun j => ?_) x
      · change HasType S Φ (.snoc _ _) (.var 0) (Ty.tshift _ |>.tsubst TSub.id)
        rw [Ty.tsubst_id]
        exact .conv (.var (.snoc hΔ hA') 0) (hAB.tshift hΔ hA')
      · change HasType S Φ (.snoc _ _) (.var j.succ) ((Ctx.lookup _ j).tshift.tsubst TSub.id)
        rw [Ty.tsubst_id]
        have hj := SubValid.of_ctxEq hΔ hΔΓ j
        rw [Ty.tsubst_id] at hj
        exact hj.tshift hΔ hA'

theorem TyWf.ctxConv {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Δ Γ : Ctx d n} {A : Ty d n}
    (h : TyWf S Φ Γ A) (hΔ : CtxWf S Φ Δ) (hEq : CtxEq S Φ Δ Γ) : TyWf S Φ Δ A := by
  have h' := h.tsubst hΔ (SubValid.of_ctxEq hΔ hEq)
  rw [Ty.tsubst_id] at h'
  exact h'

theorem HasType.ctxConv {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Δ Γ : Ctx d n}
    {t : Tm d n} {A : Ty d n}
    (h : HasType S Φ Γ t A) (hΔ : CtxWf S Φ Δ) (hEq : CtxEq S Φ Δ Γ) : HasType S Φ Δ t A := by
  have h' := h.tsubst hΔ (SubValid.of_ctxEq hΔ hEq)
  rw [Tm.tsubst_id, Ty.tsubst_id] at h'
  exact h'

theorem TyEq.ctxConv {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Δ Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S Φ Γ A B) (hΔ : CtxWf S Φ Δ) (hEq : CtxEq S Φ Δ Γ) : TyEq S Φ Δ A B := by
  have h' := h.tsubst hΔ (SubValid.of_ctxEq hΔ hEq)
  rw [Ty.tsubst_id, Ty.tsubst_id] at h'
  exact h'

theorem TmEq.ctxConv {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Δ Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n}
    (h : TmEq S Φ Γ t u A) (hΔ : CtxWf S Φ Δ) (hEq : CtxEq S Φ Δ Γ) : TmEq S Φ Δ t u A := by
  have h' := h.tsubst hΔ (SubValid.of_ctxEq hΔ hEq)
  rw [Tm.tsubst_id, Tm.tsubst_id, Ty.tsubst_id] at h'
  exact h'

theorem CtxEq.sym {S : Sig} {d : Nat} {Φ : FaceCtx d} :
    ∀ {n : Nat} {Δ Γ : Ctx d n}, CtxEq S Φ Δ Γ → CtxWf S Φ Γ → CtxEq S Φ Γ Δ
  | 0, .nil, .nil, .nil, _ => .nil
  | _ + 1, .snoc _ _, .snoc _ _, .snoc hΔΓ hAB, .snoc hΓ _ =>
      let hΓΔ := hΔΓ.sym hΓ
      .snoc hΓΔ (hAB.ctxConv hΓ hΓΔ).sym

/-! ## 3a. Parallel & Single Term Substitution Functionality (`tsubst_cong`) -/

/-- Pointwise judgmental equality of two parallel term substitutions `γ, γ' : Δ → Γ`. -/
def SubEq (S : Sig) {d m n : Nat} (Φ : FaceCtx d) (Δ : Ctx d m) (Γ : Ctx d n)
    (γ γ' : TSub d m n) : Prop :=
  ∀ x : Fin n, TmEq S Φ Δ (γ x) (γ' x) ((Γ.lookup x).tsubst γ)

theorem SubEq.faceCut {S : Sig} {d m n : Nat} {Φ Ψ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ γ' : TSub d m n}
    (hEq : SubEq S Φ Δ Γ γ γ') (hΨ : FaceEntails Ψ Φ) : SubEq S Ψ Δ Γ γ γ' :=
  fun x => (hEq x).faceCut hΨ

theorem SubEq.faceCons {S : Sig} {d m n : Nat} {Φ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ γ' : TSub d m n} (φ : Cof d)
    (hEq : SubEq S Φ Δ Γ γ γ') : SubEq S (φ :: Φ) Δ Γ γ γ' :=
  hEq.faceCut (FaceEntails.tail Φ φ)

theorem SubEq.lift {S : Sig} {d m n : Nat} {Φ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ γ' : TSub d m n}
    (hΔ : CtxWf S Φ Δ) (hEq : SubEq S Φ Δ Γ γ γ') (A : Ty d n) (hAγ : TyWf S Φ Δ (A.tsubst γ)) :
    SubEq S Φ (.snoc Δ (A.tsubst γ)) (.snoc Γ A) (TSub.lift γ) (TSub.lift γ') := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [Ctx.lookup_zero, TSub.lift, Fin.cases_zero, ← Ty.tshift_tsubst]
    exact TmEq.refl (.var (.snoc hΔ hAγ) 0)
  · simp only [Ctx.lookup_succ, TSub.lift, Fin.cases_succ, ← Ty.tshift_tsubst]
    exact (hEq j).tshift hΔ hAγ

theorem SubEq.lift2_same {S : Sig} {d m n : Nat} {Φ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ γ' : TSub d m n}
    (hΔ : CtxWf S Φ Δ) (hEq : SubEq S Φ Δ Γ γ γ') (A : Ty d n) (hAγ : TyWf S Φ Δ (A.tsubst γ)) :
    SubEq S Φ (.snoc (.snoc Δ (A.tsubst γ)) (A.tsubst γ).tshift) (.snoc (.snoc Γ A) A.tshift)
      (TSub.lift2 γ) (TSub.lift2 γ') := by
  have h1 := hEq.lift hΔ A hAγ
  have hAγs : TyWf S Φ (.snoc Δ (A.tsubst γ)) (A.tsubst γ).tshift := hAγ.tshift hΔ hAγ
  have h2 := h1.lift (.snoc hΔ hAγ) A.tshift (by rw [← Ty.tshift_tsubst]; exact hAγs)
  simpa only [TSub.lift2, ← Ty.tshift_tsubst] using h2

theorem SubEq.dshift {S : Sig} {d m n : Nat} {Φ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ γ' : TSub d m n}
    (hEq : SubEq S Φ Δ Γ γ γ') :
    SubEq S Φ.dshift Δ.dshift Γ.dshift (TSub.dshift γ) (TSub.dshift γ') := by
  intro x
  simp only [Ctx.dshift, Ctx.lookup_dsubst, TSub.dshift, ← Ty.tsubst_dsubst_comm]
  exact (hEq x).dsubst DSub.shift

theorem SubEq.single {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {u u' : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hu : TmEq S Φ Γ u u' A) :
    SubEq S Φ Γ (.snoc Γ A) (TSub.single u) (TSub.single u') := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change TmEq S Φ Γ u u' (A.tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact hu
  · change TmEq S Φ Γ (.var j) (.var j) ((Γ.lookup j).tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact .refl (.var hΓ j)

mutual
  theorem TyWf.tsubst_cong {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A →
        ∀ {m : Nat} {Δ : Ctx d m} {γ γ' : TSub d m n},
          CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → SubEq S Φ Δ Γ γ γ' →
          TyEq S Φ Δ (A.tsubst γ) (A.tsubst γ')
    | _, _, _, _, _, .empty _, _, _, _, _ => fun hΔ _ _ => .refl (.empty hΔ)
    | _, _, _, _, _, .unit _, _, _, _, _ => fun hΔ _ _ => .refl (.unit hΔ)
    | _, _, _, _, _, .bool _, _, _, _, _ => fun hΔ _ _ => .refl (.bool hΔ)
    | _, _, _, _, _, .nat _, _, _, _, _ => fun hΔ _ _ => .refl (.nat hΔ)
    | _, _, _, _, _, .sum hA hB, _, _, _, _ => fun hΔ hγ hEq =>
        .sum (hA.tsubst_cong hΔ hγ hEq) (hB.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, .pi hA hB, _, _, _, _ => fun hΔ hγ hEq =>
        let hAγ := hA.tsubst hΔ hγ
        .pi hAγ (hA.tsubst_cong hΔ hγ hEq)
          (hB.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ _ hAγ) (hEq.lift hΔ _ hAγ))
    | _, _, _, _, _, .sigma hA hB, _, _, _, _ => fun hΔ hγ hEq =>
        let hAγ := hA.tsubst hΔ hγ
        .sigma hAγ (hA.tsubst_cong hΔ hγ hEq)
          (hB.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ _ hAγ) (hEq.lift hΔ _ hAγ))
    | _, _, _, _, _, .pathP hA h0 h1, _, _, _, _ => fun hΔ hγ hEq => by
        have hAeq := hA.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift
        have h0eq := h0.tsubst_cong hΔ hγ hEq; rw [Ty.dsubst1_tsubst] at h0eq
        have h1eq := h1.tsubst_cong hΔ hγ hEq; rw [Ty.dsubst1_tsubst] at h1eq
        exact .pathP hAeq h0eq h1eq
    | _, _, _, _, _, .u l _, _, _, _, _ => fun hΔ _ _ => .refl (.u l hΔ)
    | _, _, _, _, _, .el ha, _, _, _, _ => fun hΔ hγ hEq => .el_cong (ha.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, .glue hT hB he, _, _, _, _ => fun hΔ hγ hEq => by
        have heq := he.tsubst_cong (hΔ.faceCons _) (hγ.faceCons _) (hEq.faceCons _)
        rw [equivTy_tsubst] at heq
        exact .glue_cong (CofEq.refl _ _)
          (hT.tsubst_cong (hΔ.faceCons _) (hγ.faceCons _) (hEq.faceCons _))
          (hB.tsubst_cong hΔ hγ hEq) heq
    | _, _, _, _, _, .list hA, _, _, _, _ => fun hΔ hγ hEq =>
        .list (hA.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, .s1 _, _, _, _, _ => fun hΔ _ _ => .refl (.s1 hΔ)
    | _, _, _, _, _, .susp hA, _, _, _, _ => fun hΔ hγ hEq =>
        .susp (hA.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, .trunc hA, _, _, _, _ => fun hΔ hγ hEq =>
        .trunc (hA.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, .id hA h0 h1, _, _, _, _ => fun hΔ hγ hEq =>
        .id (hA.tsubst_cong hΔ hγ hEq) (h0.tsubst_cong hΔ hγ hEq) (h1.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, .quot (A := A0) hA hR, _, _, _, _ => fun hΔ hγ hEq =>
        let hAγ := hA.tsubst hΔ hγ
        .quot hAγ (hA.tsubst_cong hΔ hγ hEq)
          (hR.tsubst_cong (.snoc (.snoc hΔ hAγ) (hAγ.tshift hΔ hAγ))
            (hγ.lift2_same hΔ A0 hAγ) (hEq.lift2_same hΔ A0 hAγ))
    | _, _, _, _, _, .pushout hA hB hC hf hg, _, _, _, _ => fun hΔ hγ hEq => by
        have hfeq := hf.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hfeq
        have hgeq := hg.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hgeq
        exact .pushout (hA.tsubst_cong hΔ hγ hEq) (hB.tsubst_cong hΔ hγ hEq) (hC.tsubst_cong hΔ hγ hEq) hfeq hgeq

  theorem HasType.tsubst_cong {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A →
        ∀ {m : Nat} {Δ : Ctx d m} {γ γ' : TSub d m n},
          CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → SubEq S Φ Δ Γ γ γ' →
          TmEq S Φ Δ (t.tsubst γ) (t.tsubst γ') (A.tsubst γ)
    | _, _, _, _, _, _, .var _ x, _, _, _, _ => fun _ _ hEq => hEq x
    | _, _, _, _, _, _, .const _ hc hlen, _, _, _, _ => fun hΔ _ _ => by
        rw [Ty.closedShift_tsubst]; exact .refl (.const hΔ hc hlen)
    | _, _, _, _, _, _, .emptyRec hC ht, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        exact .emptyRec_cong
          (hC.tsubst_cong (.snoc hΔ (.empty hΔ)) (hγ.lift hΔ .empty (.empty hΔ)) (hEq.lift hΔ .empty (.empty hΔ)))
          (ht.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .tt _, _, _, _, _ => fun hΔ _ _ => .refl (.tt hΔ)
    | _, _, _, _, _, _, .true _, _, _, _, _ => fun hΔ _ _ => .refl (.true hΔ)
    | _, _, _, _, _, _, .false _, _, _, _, _ => fun hΔ _ _ => .refl (.false hΔ)
    | _, _, _, _, _, _, .boolRec hC ht h0 h1, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        have h0eq := h0.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at h0eq
        have h1eq := h1.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at h1eq
        exact .boolRec_cong
          (hC.tsubst_cong (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ)) (hEq.lift hΔ .bool (.bool hΔ)))
          (ht.tsubst_cong hΔ hγ hEq) h0eq h1eq
    | _, _, _, _, _, _, .zero _, _, _, _, _ => fun hΔ _ _ => .refl (.zero hΔ)
    | _, _, _, _, _, _, .natLit k _, _, _, _, _ => fun hΔ _ _ => .refl (.natLit k hΔ)
    | _, _, _, _, _, _, .succ ht, _, _, _, _ => fun hΔ hγ hEq => .succ_cong (ht.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .natRec hC hz hs ht, _, _, γ, γ' => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        have hCγ := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hCeq := hC.tsubst_cong (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ)) (hEq.lift hΔ .nat (.nat hΔ))
        have hzeq := hz.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at hzeq
        have hseq := hs.tsubst_cong (.snoc (.snoc hΔ (.nat hΔ)) hCγ)
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hCγ)
          ((hEq.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hCγ)
        change TmEq S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Tm.tsubst (TSub.lift2 γ') _) (Ty.tsubst (TSub.lift2 γ) _) at hseq
        rw [Ty.natStep_tsubst] at hseq
        exact .natRec_cong hCγ hCeq hzeq hseq (ht.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .inl hA hB ht, _, _, _, _ => fun hΔ hγ hEq =>
        .inl_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (ht.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .inr hA hB hu, _, _, _, _ => fun hΔ hγ hEq =>
        .inr_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hu.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .sumRec (A := A0) (B := B0) hA hB hC hu hv ht, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        have hAγ := hA.tsubst hΔ hγ
        have hBγ := hB.tsubst hΔ hγ
        have hCeq := hC.tsubst_cong (.snoc hΔ (.sum hAγ hBγ))
          (hγ.lift hΔ (.sum A0 B0) (.sum hAγ hBγ)) (hEq.lift hΔ (.sum A0 B0) (.sum hAγ hBγ))
        have hueq := hu.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ A0 hAγ) (hEq.lift hΔ A0 hAγ)
        rw [Ty.inlSub_tsubst] at hueq
        have hveq := hv.tsubst_cong (.snoc hΔ hBγ) (hγ.lift hΔ B0 hBγ) (hEq.lift hΔ B0 hBγ)
        rw [Ty.inrSub_tsubst] at hveq
        exact .sumRec_cong hAγ hBγ hCeq hueq hveq (ht.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .lam hA ht, _, _, _, _ => fun hΔ hγ hEq =>
        let hAγ := hA.tsubst hΔ hγ
        .lam_cong hAγ (hA.tsubst_cong hΔ hγ hEq)
          (ht.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ _ hAγ) (hEq.lift hΔ _ hAγ))
    | _, _, _, _, _, _, .app hf hu, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        exact .app_cong (hf.tsubst_cong hΔ hγ hEq) (hu.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .pair hA hB ht hu, _, _, _, _ => fun hΔ hγ hEq => by
        have hAγ := hA.tsubst hΔ hγ
        have hBγ := hB.tsubst (.snoc hΔ hAγ) (hγ.lift hΔ _ hAγ)
        have hueq := hu.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at hueq
        exact .pair_cong hAγ hBγ (ht.tsubst_cong hΔ hγ hEq) hueq
    | _, _, _, _, _, _, .fst hp, _, _, _, _ => fun hΔ hγ hEq => .fst_cong (hp.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .snd hp, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        exact .snd_cong (hp.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .plam hA ht h0 h1, _, _, _, _ => fun hΔ hγ hEq => by
        have hAγ := hA.tsubst hΔ.dshift hγ.dshift
        have hteq := ht.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift
        have h0γ := h0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h0γ
        have h1γ := h1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h1γ
        exact .plam_cong hAγ hteq h0γ h1γ
    | _, _, _, _, _, _, .papp hp r, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.dsubst1_tsubst]
        exact .papp_cong (hp.tsubst_cong hΔ hγ hEq) (.refl r)
    | _, _, _, _, _, _, .abort hbot hA, _, _, _, _ => fun hΔ hγ _ =>
        .refl (.abort hbot (hA.tsubst hΔ hγ))
    | _, _, _, _, _, _, .split hcov hA ht hu hov, _, _, _, _ => fun hΔ hγ hEq =>
        .split_cong hcov (hA.tsubst hΔ hγ) (CofEq.refl _ _) (CofEq.refl _ _)
          (ht.tsubst_cong (hΔ.faceCons _) (hγ.faceCons _) (hEq.faceCons _))
          (hu.tsubst_cong (hΔ.faceCons _) (hγ.faceCons _) (hEq.faceCons _))
          (hov.tsubst ((hΔ.faceCons _).faceCons _) ((hγ.faceCons _).faceCons _))
    | _, _, _, _, _, _, .com hA ht hb hcap, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.dsubst1_tsubst]
        have hAeq := hA.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift
        have hteq := ht.tsubst_cong (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _) (hEq.dshift.faceCons _)
        have hbeq := hb.tsubst_cong hΔ hγ hEq; rw [Ty.dsubst1_tsubst] at hbeq
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .com_cong hAeq (.refl _) (.refl _) (CofEq.refl _ _) hteq hbeq hcap'
    | _, _, _, _, _, _, .fhcom (A := A0) hd hA ht hb hcap, _, _, γ, γ' => fun hΔ hγ hEq => by
        have hd1 : (A0.tsubst γ).hasFhcom = true := by rw [Ty.hasFhcom_tsubst]; exact hd
        have hd2 : (A0.tsubst γ').hasFhcom = true := by rw [Ty.hasFhcom_tsubst]; exact hd
        have hteq := ht.tsubst_cong (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _) (hEq.dshift.faceCons _)
        rw [← Ty.dshift_tsubst] at hteq
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap'
        exact .fhcom_cong hd1 hd2 (hA.tsubst_cong hΔ hγ hEq) (.refl _) (.refl _) (CofEq.refl _ _)
          hteq (hb.tsubst_cong hΔ hγ hEq) hcap'
    | _, _, _, _, _, _, .ann hA ht, _, _, _, _ => fun hΔ hγ hEq =>
        .ann_cong (hA.tsubst_cong hΔ hγ hEq) (ht.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .cEmpty l _, _, _, _, _ => fun hΔ _ _ => .refl (.cEmpty l hΔ)
    | _, _, _, _, _, _, .cUnit l _, _, _, _, _ => fun hΔ _ _ => .refl (.cUnit l hΔ)
    | _, _, _, _, _, _, .cBool l _, _, _, _, _ => fun hΔ _ _ => .refl (.cBool l hΔ)
    | _, _, _, _, _, _, .cNat l _, _, _, _, _ => fun hΔ _ _ => .refl (.cNat l hΔ)
    | _, _, _, _, _, _, .cU hjl _, _, _, _, _ => fun hΔ _ _ => .refl (.cU hjl hΔ)
    | _, _, _, _, _, _, .cSum ha hb, _, _, _, _ => fun hΔ hγ hEq =>
        .cSum_cong (ha.tsubst_cong hΔ hγ hEq) (hb.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .cPi (a := a0) ha hb, _, _, _, _ => fun hΔ hγ hEq =>
        let haγ := ha.tsubst hΔ hγ
        .cPi_cong haγ (ha.tsubst_cong hΔ hγ hEq)
          (hb.tsubst_cong (.snoc hΔ (.el haγ)) (hγ.lift hΔ (.el a0) (.el haγ)) (hEq.lift hΔ (.el a0) (.el haγ)))
    | _, _, _, _, _, _, .cSigma (a := a0) ha hb, _, _, _, _ => fun hΔ hγ hEq =>
        let haγ := ha.tsubst hΔ hγ
        .cSigma_cong haγ (ha.tsubst_cong hΔ hγ hEq)
          (hb.tsubst_cong (.snoc hΔ (.el haγ)) (hγ.lift hΔ (.el a0) (.el haγ)) (hEq.lift hΔ (.el a0) (.el haγ)))
    | _, _, _, _, _, _, .cPathP ha h0 h1, _, _, _, _ => fun hΔ hγ hEq => by
        have haeq := ha.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift
        have h0eq := h0.tsubst_cong hΔ hγ hEq
        change TmEq S _ _ _ _ (.el (Tm.tsubst _ _)) at h0eq; rw [Tm.dsubst1_tsubst] at h0eq
        have h1eq := h1.tsubst_cong hΔ hγ hEq
        change TmEq S _ _ _ _ (.el (Tm.tsubst _ _)) at h1eq; rw [Tm.dsubst1_tsubst] at h1eq
        exact .cPathP_cong haeq h0eq h1eq
    | _, _, _, _, _, _, .cGlue ht hb he, _, _, _, _ => fun hΔ hγ hEq => by
        have heq := he.tsubst_cong (hΔ.faceCons _) (hγ.faceCons _) (hEq.faceCons _)
        rw [equivTy_tsubst] at heq
        exact .cGlue_cong (CofEq.refl _ _)
          (ht.tsubst_cong (hΔ.faceCons _) (hγ.faceCons _) (hEq.faceCons _))
          (hb.tsubst_cong hΔ hγ hEq) heq
    | _, _, _, _, _, _, .lift ha, _, _, _, _ => fun hΔ hγ hEq =>
        .lift_cong (ha.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd, _, _, _, _ => fun hΔ hγ hEq => by
        have heq := he.tsubst_cong (hΔ.faceCons _) (hγ.faceCons _) (hEq.faceCons _)
        rw [equivTy_tsubst] at heq
        exact .glueTm_cong (CofEq.refl _ _)
          (hT.tsubst_cong (hΔ.faceCons _) (hγ.faceCons _) (hEq.faceCons _))
          (hB.tsubst_cong hΔ hγ hEq) heq
          (ht.tsubst_cong (hΔ.faceCons _) (hγ.faceCons _) (hEq.faceCons _))
          (ha.tsubst_cong hΔ hγ hEq)
          (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, .unglue hT hB he hg, _, _, _, _ => fun hΔ hγ hEq => by
        have heq := he.tsubst_cong (hΔ.faceCons _) (hγ.faceCons _) (hEq.faceCons _)
        rw [equivTy_tsubst] at heq
        exact .unglue_cong (CofEq.refl _ _)
          (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hB.tsubst_cong hΔ hγ hEq) heq
          (hg.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .nil hA, _, _, _, _ => fun hΔ hγ _ => .refl (.nil (hA.tsubst hΔ hγ))
    | _, _, _, _, _, _, .cons hh ht, _, _, _, _ => fun hΔ hγ hEq =>
        .cons_cong (hh.tsubst_cong hΔ hγ hEq) (ht.tsubst_cong hΔ hγ hEq)
    | _, _, Φ, Γ, _, _, .listRec (A := A0) (C := C0) hA hC hz hc hxs, _, Δ, γ, γ' => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        have hAγ := hA.tsubst hΔ hγ
        have hAγs := hAγ.tshift hΔ hAγ
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) :=
          .snoc (.snoc hΔ hAγ) (.list hAγs)
        have hCγ := hC.tsubst (.snoc hΔ (.list hAγ)) (hγ.lift hΔ (.list A0) (.list hAγ))
        have hCeq := hC.tsubst_cong (.snoc hΔ (.list hAγ)) (hγ.lift hΔ (.list A0) (.list hAγ)) (hEq.lift hΔ (.list A0) (.list hAγ))
        have hCm : TyWf S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive) :=
          hCγ.tren hΔ2 (RenValid.listMotive Δ (A0.tsubst γ))
        have hzeq := hz.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at hzeq
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hAγ).lift (.snoc hΔ hAγ) (.list A0.tshift) (by
            simpa only [Ty.tsubst, Ty.tshift_tsubst] using TyWf.list hAγs)
          simpa only [TSub.lift2, Ty.tsubst, Ty.tshift_tsubst] using h
        have hEq2 : SubEq S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TSub.lift2 γ) (TSub.lift2 γ') := by
          have h := (hEq.lift hΔ A0 hAγ).lift (.snoc hΔ hAγ) (.list A0.tshift) (by
            simpa only [Ty.tsubst, Ty.tshift_tsubst] using TyWf.list hAγs)
          simpa only [TSub.lift2, Ty.tsubst, Ty.tshift_tsubst] using h
        have hγ3 : SubValid S Φ (.snoc (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TSub.lift3 γ) := by
          have h := hγ2.lift hΔ2 (C0.tren TRen.listMotive) (by
            simpa only [Ty.listMotive_tsubst] using hCm)
          simpa only [TSub.lift3, Ty.listMotive_tsubst] using h
        have hEq3 : SubEq S Φ (.snoc (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TSub.lift3 γ) (TSub.lift3 γ') := by
          have h := hEq2.lift hΔ2 (C0.tren TRen.listMotive) (by
            simpa only [Ty.listMotive_tsubst] using hCm)
          simpa only [TSub.lift3, Ty.listMotive_tsubst] using h
        have hceq := hc.tsubst_cong (.snoc hΔ2 hCm) hγ3 hEq3
        rw [Ty.listStep_tsubst] at hceq
        exact .listRec_cong hAγ hCγ hCeq hzeq hceq (hxs.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .cList ha, _, _, _, _ => fun hΔ hγ hEq => .cList_cong (ha.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .base _, _, _, _, _ => fun hΔ _ _ => .refl (.base hΔ)
    | _, _, _, _, _, _, .loop r _, _, _, _, _ => fun hΔ _ _ => .refl (.loop r hΔ)
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx, _, _, γ, _ => fun hΔ hγ hEq => by
        have hL : TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
          funext x; refine Fin.cases rfl (fun j => ?_) x
          simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]
        rw [Ty.tsubst1_tsubst]
        have hCγ := hC.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hCeq := hC.tsubst_cong (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ)) (hEq.lift hΔ .s1 (.s1 hΔ))
        have hbeq := hb.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at hbeq
        have hleq := hl.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift
        rw [Ty.tsubst1_tsubst, ← hL, ← Ty.dshift_tsubst] at hleq
        have hl0γ := hl0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl0γ
        have hl1γ := hl1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl1γ
        exact .s1Rec_cong hCγ hCeq hbeq hleq hl0γ hl1γ (hx.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .cS1 l _, _, _, _, _ => fun hΔ _ _ => .refl (.cS1 l hΔ)
    | _, _, _, _, _, _, .north hA, _, _, _, _ => fun hΔ hγ _ => .refl (.north (hA.tsubst hΔ hγ))
    | _, _, _, _, _, _, .south hA, _, _, _, _ => fun hΔ hγ _ => .refl (.south (hA.tsubst hΔ hγ))
    | _, _, _, _, _, _, .merid r ha, _, _, _, _ => fun hΔ hγ hEq =>
        .merid_cong (ha.tsubst_cong hΔ hγ hEq) (.refl r)
    | _, _, Φ, Γ, _, _, .suspRec (A := A0) hA hC hn hs hm hm0 hm1 hx, _, Δ, γ, γ' => fun hΔ hγ hEq => by
        have hL : TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
          funext x; refine Fin.cases rfl (fun j => ?_) x
          simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]
        rw [Ty.tsubst1_tsubst]
        have hAγ := hA.tsubst hΔ hγ
        have hCγ := hC.tsubst (.snoc hΔ (.susp hAγ)) (hγ.lift hΔ (.susp A0) (.susp hAγ))
        have hCeq := hC.tsubst_cong (.snoc hΔ (.susp hAγ)) (hγ.lift hΔ (.susp A0) (.susp hAγ)) (hEq.lift hΔ (.susp A0) (.susp hAγ))
        have hneq := hn.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at hneq
        have hseq := hs.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at hseq
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hAγ.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hEqA : SubEq S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) (TSub.lift (TSub.dshift γ')) := by
          have h := hEq.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hAγ.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hmeq := hm.tsubst_cong (.snoc hΔ.dshift hAγ.dshift) hγA hEqA
        rw [Ty.suspMerid_tsubst] at hmeq
        have hm0γ := hm0.tsubst (.snoc hΔ hAγ) (hγ.lift hΔ A0 hAγ)
        rw [Tm.dsubst1_tsubst, hL, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0γ
        have hm1γ := hm1.tsubst (.snoc hΔ hAγ) (hγ.lift hΔ A0 hAγ)
        rw [Tm.dsubst1_tsubst, hL, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1γ
        exact .suspRec_cong hAγ hCγ hCeq hneq hseq hmeq hm0γ hm1γ (hx.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .coeSusp hA hb, _, _, _, _ => fun hΔ hγ hEq => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hbeq := hb.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hbeq
        exact .coeSusp_cong (hA.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift) (.refl _) (.refl _) hbeq
    | _, _, _, _, _, _, .cSusp ha, _, _, _, _ => fun hΔ hγ hEq => .cSusp_cong (ha.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .inTrunc ha, _, _, _, _ => fun hΔ hγ hEq =>
        .inTrunc_cong (ha.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .squash r hx hy, _, _, _, _ => fun hΔ hγ hEq =>
        .squash_cong (hx.tsubst_cong hΔ hγ hEq) (hy.tsubst_cong hΔ hγ hEq) (.refl r)
    | _, _, Φ, Γ, _, _, .truncRec (A := A0) hA hC hf hsq hx, _, Δ, γ, γ' => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        have hAγ := hA.tsubst hΔ hγ
        have hCγ := hC.tsubst (.snoc hΔ (.trunc hAγ)) (hγ.lift hΔ (.trunc A0) (.trunc hAγ))
        have hCeq := hC.tsubst_cong (.snoc hΔ (.trunc hAγ)) (hγ.lift hΔ (.trunc A0) (.trunc hAγ)) (hEq.lift hΔ (.trunc A0) (.trunc hAγ))
        have hfeq := hf.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ A0 hAγ) (hEq.lift hΔ A0 hAγ)
        rw [Ty.inTruncSub_tsubst] at hfeq
        have hsqeq := hsq.tsubst_cong hΔ hγ hEq; rw [truncSqTy_tsubst] at hsqeq
        exact .truncRec_cong hAγ hCγ hCeq hfeq hsqeq (hx.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .coeTrunc hA hb, _, _, _, _ => fun hΔ hγ hEq => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hbeq := hb.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hbeq
        exact .coeTrunc_cong (hA.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift) (.refl _) (.refl _) hbeq
    | _, _, _, _, _, _, .cTrunc ha, _, _, _, _ => fun hΔ hγ hEq => .cTrunc_cong (ha.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .idIn hA h0 h1 hp hc, _, _, _, _ => fun hΔ hγ hEq => by
        have hpeq := hp.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hpeq
        have hc' := hc.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        simp only [Tm.tsubst, ← Tm.dshift_tsubst, ← Ty.dshift_tsubst] at hc'
        exact .idIn_cong (hA.tsubst hΔ hγ) (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ)
          (CofEq.refl _ _) hpeq hc'
    | _, _, Φ, Γ, _, _, .idRec (A := A0) (a0 := a00) hA h0 hC hd he, _, Δ, γ, γ' => fun hΔ hγ hEq => by
        rw [Ty.tsubst2_tsubst]
        have hAγ := hA.tsubst hΔ hγ
        have hAeq := hA.tsubst_cong hΔ hγ hEq
        have h0γ := h0.tsubst hΔ hγ
        have h0eq := h0.tsubst_cong hΔ hγ hEq
        have hIdTy : TyWf S Φ (.snoc Δ (A0.tsubst γ)) (.id (A0.tsubst γ).tshift (a00.tsubst γ).tshift (.var 0)) :=
          .id (hAγ.tshift hΔ hAγ) (h0γ.tshift hΔ hAγ) (.var (.snoc hΔ hAγ) 0)
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.id (A0.tsubst γ).tshift (a00.tsubst γ).tshift (.var 0)))
            (.snoc (.snoc Γ A0) (.id A0.tshift a00.tshift (.var 0))) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hAγ).lift (.snoc hΔ hAγ) (.id A0.tshift a00.tshift (.var 0)) (by
            simpa only [Ty.tsubst, Ty.tshift_tsubst, Tm.tshift_tsubst, Tm.tsubst, TSub.lift, Fin.cases_zero] using hIdTy)
          simpa only [TSub.lift2, Ty.tsubst, Ty.tshift_tsubst, Tm.tshift_tsubst, Tm.tsubst, TSub.lift, Fin.cases_zero] using h
        have hEq2 : SubEq S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.id (A0.tsubst γ).tshift (a00.tsubst γ).tshift (.var 0)))
            (.snoc (.snoc Γ A0) (.id A0.tshift a00.tshift (.var 0))) (TSub.lift2 γ) (TSub.lift2 γ') := by
          have h := (hEq.lift hΔ A0 hAγ).lift (.snoc hΔ hAγ) (.id A0.tshift a00.tshift (.var 0)) (by
            simpa only [Ty.tsubst, Ty.tshift_tsubst, Tm.tshift_tsubst, Tm.tsubst, TSub.lift, Fin.cases_zero] using hIdTy)
          simpa only [TSub.lift2, Ty.tsubst, Ty.tshift_tsubst, Tm.tshift_tsubst, Tm.tsubst, TSub.lift, Fin.cases_zero] using h
        have hCγ := hC.tsubst (.snoc (.snoc hΔ hAγ) hIdTy) hγ2
        have hCeq := hC.tsubst_cong (.snoc (.snoc hΔ hAγ) hIdTy) hγ2 hEq2
        have hdeq := hd.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst2_tsubst, Tm.reflId_tsubst] at hdeq
        exact .idRec_cong hAγ hAeq h0γ h0eq hCγ hCeq hdeq (he.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .coeId hA h0 h1 hb, _, _, _, _ => fun hΔ hγ hEq => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hbeq := hb.tsubst_cong hΔ hγ hEq
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hbeq
        exact .coeId_cong (hA.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift)
          (h0.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift)
          (h1.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift) (.refl _) (.refl _) hbeq
    | _, _, _, _, _, _, .cId ha h0 h1, _, _, _, _ => fun hΔ hγ hEq =>
        .cId_cong (ha.tsubst_cong hΔ hγ hEq) (h0.tsubst_cong hΔ hγ hEq) (h1.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .quotIn (A := A0) hA hR ha, _, _, _, _ => fun hΔ hγ hEq =>
        let hAγ := hA.tsubst hΔ hγ
        .quotIn_cong hAγ (hR.tsubst (.snoc (.snoc hΔ hAγ) (hAγ.tshift hΔ hAγ)) (hγ.lift2_same hΔ A0 hAγ))
          (ha.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .quotEq (A := A0) r hA hR ha0 ha1 hrel, _, _, _, _ => fun hΔ hγ hEq => by
        have hAγ := hA.tsubst hΔ hγ
        have hRγ := hR.tsubst (.snoc (.snoc hΔ hAγ) (hAγ.tshift hΔ hAγ)) (hγ.lift2_same hΔ A0 hAγ)
        have hrel_eq := hrel.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst2_tsubst] at hrel_eq
        exact .quotEq_cong hAγ hRγ (ha0.tsubst_cong hΔ hγ hEq) (ha1.tsubst_cong hΔ hγ hEq) hrel_eq (.refl r)
    | _, _, _, _, _, _, .quotTrunc r s hx hy hp hq, _, _, _, _ => fun hΔ hγ hEq => by
        have hpeq := hp.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hpeq
        have hqeq := hq.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hqeq
        exact .quotTrunc_cong (hx.tsubst_cong hΔ hγ hEq) (hy.tsubst_cong hΔ hγ hEq) hpeq hqeq (.refl r) (.refl s)
    | _, _, Φ, Γ, _, _, .quotRec (A := A0) (R := R0) hA hR hC hf heq htr hx, _, Δ, γ, _ => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        have hAγ := hA.tsubst hΔ hγ
        have hRγ := hR.tsubst (.snoc (.snoc hΔ hAγ) (hAγ.tshift hΔ hAγ)) (hγ.lift2_same hΔ A0 hAγ)
        have hCγ := hC.tsubst (.snoc hΔ (.quot hAγ hRγ)) (hγ.lift hΔ (.quot A0 R0) (.quot hAγ hRγ))
        have hCeq := hC.tsubst_cong (.snoc hΔ (.quot hAγ hRγ)) (hγ.lift hΔ (.quot A0 R0) (.quot hAγ hRγ))
          (hEq.lift hΔ (.quot A0 R0) (.quot hAγ hRγ))
        have hfeq := hf.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ A0 hAγ) (hEq.lift hΔ A0 hAγ)
        rw [Ty.quotInSub_tsubst] at hfeq
        have heq_eq := heq.tsubst_cong hΔ hγ hEq; rw [quotEqTy_tsubst] at heq_eq
        have htr_eq := htr.tsubst_cong hΔ hγ hEq; rw [quotSetTy_tsubst] at htr_eq
        exact .quotRec_cong hAγ hRγ hCγ hCeq hfeq heq_eq htr_eq (hx.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .coeQuot (A := A0) hA hR hb, _, _, _, _ => fun hΔ hγ hEq => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2]
        have hAγ := hA.tsubst hΔ.dshift hγ.dshift
        have hAeq := hA.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift
        have hReq := hR.tsubst_cong (.snoc (.snoc hΔ.dshift hAγ) (hAγ.tshift hΔ.dshift hAγ))
          (hγ.dshift.lift2_same hΔ.dshift A0 hAγ) (hEq.dshift.lift2_same hΔ.dshift A0 hAγ)
        have hbeq := hb.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hbeq
        exact .coeQuot_cong hAγ hAeq hReq (.refl _) (.refl _) hbeq
    | _, _, _, _, _, _, .cQuot (a := a0) ha hr, _, _, _, _ => fun hΔ hγ hEq =>
        let haγ := ha.tsubst hΔ hγ
        .cQuot_cong haγ (ha.tsubst_cong hΔ hγ hEq)
          (hr.tsubst_cong (.snoc (.snoc hΔ (.el haγ)) ((TyWf.el haγ).tshift hΔ (.el haγ)))
            (hγ.lift2_same hΔ (.el a0) (.el haγ)) (hEq.lift2_same hΔ (.el a0) (.el haγ)))
    | _, _, _, _, _, _, .inlP hA hB hC hf hg ha, _, _, _, _ => fun hΔ hγ hEq => by
        have hfγ := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hfγ
        have hgγ := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hgγ
        exact .inlP_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hfγ hgγ (ha.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .inrP hA hB hC hf hg hb, _, _, _, _ => fun hΔ hγ hEq => by
        have hfγ := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hfγ
        have hgγ := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hgγ
        exact .inrP_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hfγ hgγ (hb.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .glueP r hA hB hC hf hg hc, _, _, _, _ => fun hΔ hγ hEq => by
        have hfeq := hf.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hfeq
        have hgeq := hg.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hgeq
        exact .glueP_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hfeq hgeq (hc.tsubst_cong hΔ hγ hEq) (.refl r)
    | _, _, Φ, Γ, _, _, .pushoutRec (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hx, _, Δ, γ, γ' => fun hΔ hγ hEq => by
        have hL : TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
          funext x; refine Fin.cases rfl (fun j => ?_) x
          simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]
        rw [Ty.tsubst1_tsubst]
        have hAγ := hA.tsubst hΔ hγ
        have hBγ := hB.tsubst hΔ hγ
        have hCγ := hC.tsubst hΔ hγ
        have hfγ := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hfγ
        have hgγ := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hgγ
        have hMγ := hM.tsubst (.snoc hΔ (.pushout hAγ hBγ hCγ hfγ hgγ))
          (hγ.lift hΔ (.pushout A0 B0 C0 f0 g0) (.pushout hAγ hBγ hCγ hfγ hgγ))
        have hMeq := hM.tsubst_cong (.snoc hΔ (.pushout hAγ hBγ hCγ hfγ hgγ))
          (hγ.lift hΔ (.pushout A0 B0 C0 f0 g0) (.pushout hAγ hBγ hCγ hfγ hgγ))
          (hEq.lift hΔ (.pushout A0 B0 C0 f0 g0) (.pushout hAγ hBγ hCγ hfγ hgγ))
        have hfleq := hfl.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ A0 hAγ) (hEq.lift hΔ A0 hAγ)
        rw [Ty.tsubst_comp, ← TSub.inlPSub_lift, ← Ty.tsubst_comp] at hfleq
        have hfreq := hfr.tsubst_cong (.snoc hΔ hBγ) (hγ.lift hΔ B0 hBγ) (hEq.lift hΔ B0 hBγ)
        rw [Ty.tsubst_comp, ← TSub.inrPSub_lift, ← Ty.tsubst_comp] at hfreq
        have hγC : SubValid S Φ.dshift (.snoc Δ.dshift (C0.tsubst γ).dshift)
            (.snoc Γ.dshift C0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift C0.dshift (by rw [← Ty.dshift_tsubst]; exact hCγ.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hEqC : SubEq S Φ.dshift (.snoc Δ.dshift (C0.tsubst γ).dshift)
            (.snoc Γ.dshift C0.dshift) (TSub.lift (TSub.dshift γ)) (TSub.lift (TSub.dshift γ')) := by
          have h := hEq.dshift.lift hΔ.dshift C0.dshift (by rw [← Ty.dshift_tsubst]; exact hCγ.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hfgeq := hfg.tsubst_cong (.snoc hΔ.dshift hCγ.dshift) hγC hEqC
        rw [Ty.tsubst_comp, ← TSub.gluePSub_lift, ← Ty.tsubst_comp, ← hL, ← Ty.dshift_tsubst, hL] at hfgeq
        have hfg0γ := hfg0.tsubst (.snoc hΔ hCγ) (hγ.lift hΔ C0 hCγ)
        have hty0 : ∀ M0 : Ty _ _, (Ty.tsubst (TSub.appVarSub f0) (Ty.tsubst TSub.inlPSub M0)).tsubst (TSub.lift γ) =
            Ty.tsubst (TSub.appVarSub (f0.tsubst γ)) (Ty.tsubst TSub.inlPSub (Ty.tsubst (TSub.lift γ) M0)) := fun M0 => by
          rw [Ty.tsubst_comp, ← TSub.appVarSub_lift, ← Ty.tsubst_comp]
          congr 1; rw [Ty.tsubst_comp, ← TSub.inlPSub_lift, ← Ty.tsubst_comp]
        rw [Tm.dsubst1_tsubst, hL, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp, hty0] at hfg0γ
        have hfg1γ := hfg1.tsubst (.snoc hΔ hCγ) (hγ.lift hΔ C0 hCγ)
        have hty1 : ∀ M0 : Ty _ _, (Ty.tsubst (TSub.appVarSub g0) (Ty.tsubst TSub.inrPSub M0)).tsubst (TSub.lift γ) =
            Ty.tsubst (TSub.appVarSub (g0.tsubst γ)) (Ty.tsubst TSub.inrPSub (Ty.tsubst (TSub.lift γ) M0)) := fun M0 => by
          rw [Ty.tsubst_comp, ← TSub.appVarSub_lift, ← Ty.tsubst_comp]
          congr 1; rw [Ty.tsubst_comp, ← TSub.inrPSub_lift, ← Ty.tsubst_comp]
        rw [Tm.dsubst1_tsubst, hL, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp, hty1] at hfg1γ
        exact .pushoutRec_cong hAγ hBγ hCγ hfγ hgγ hMγ hMeq hfleq hfreq hfgeq hfg0γ hfg1γ
          (hx.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb, _, _, _, _ => fun hΔ hγ hEq => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hfeq := hf.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hfeq
        have hgeq := hg.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hgeq
        have hbeq := hb.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hbeq
        exact .coePushout_cong (hA.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift)
          (hB.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift)
          (hC.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift) hfeq hgeq (.refl _) (.refl _) hbeq
    | _, _, _, _, _, _, .cPushout ha hb hc hf hg, _, _, _, _ => fun hΔ hγ hEq => by
        have hfeq := hf.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hfeq
        have hgeq := hg.tsubst_cong hΔ hγ hEq; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hgeq
        exact .cPushout_cong (ha.tsubst_cong hΔ hγ hEq) (hb.tsubst_cong hΔ hγ hEq) (hc.tsubst_cong hΔ hγ hEq) hfeq hgeq
    | _, _, _, _, _, _, .conv ht hAB, _, _, _, _ => fun hΔ hγ hEq =>
        .conv (ht.tsubst_cong hΔ hγ hEq) (hAB.tsubst hΔ hγ)
end

theorem TyEq.tsubst1_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t t' : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hB : TyWf S Φ (.snoc Γ A) B)
    (ht : HasType S Φ Γ t A) (htt' : TmEq S Φ Γ t t' A) :
    TyEq S Φ Γ (B.tsubst1 t) (B.tsubst1 t') :=
  hB.tsubst_cong hΓ (SubValid.single hΓ ht) (SubEq.single hΓ htt')

theorem TmEq.tsubst1_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {f : Tm d (n + 1)} {t t' : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hf : HasType S Φ (.snoc Γ A) f B)
    (ht : HasType S Φ Γ t A) (htt' : TmEq S Φ Γ t t' A) :
    TmEq S Φ Γ (f.tsubst1 t) (f.tsubst1 t') (B.tsubst1 t) :=
  hf.tsubst_cong hΓ (SubValid.single hΓ ht) (SubEq.single hΓ htt')

theorem SubEq.pair2 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {u1 u1' u0 u0' : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hu1 : TmEq S Φ Γ u1 u1' A) (hu0 : TmEq S Φ Γ u0 u0' (B.tsubst1 u1)) :
    SubEq S Φ Γ (.snoc (.snoc Γ A) B) (TSub.pair2 u1 u0) (TSub.pair2 u1' u0') := by
  intro x
  refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun j => ?_) y) x
  · change TmEq S Φ Γ u0 u0' (B.tshift.tsubst (TSub.pair2 u1 u0))
    rw [Ty.tshift, Ty.tsubst_tren]
    have h : (fun z : Fin (n + 1) => TSub.pair2 u1 u0 (TRen.shift z)) = TSub.single u1 := by
      funext z; refine Fin.cases rfl (fun _ => rfl) z
    rw [h]; exact hu0
  · change TmEq S Φ Γ u1 u1' (A.tshift.tshift.tsubst (TSub.pair2 u1 u0))
    rw [Ty.tshift, Ty.tshift, Ty.tsubst_tren, Ty.tsubst_tren]
    have h : (fun z : Fin n => TSub.pair2 u1 u0 (TRen.shift (TRen.shift z))) = TSub.id := rfl
    rw [h, Ty.tsubst_id]; exact hu1
  · change TmEq S Φ Γ (.var j) (.var j) ((Γ.lookup j).tshift.tshift.tsubst (TSub.pair2 u1 u0))
    rw [Ty.tshift, Ty.tshift, Ty.tsubst_tren, Ty.tsubst_tren]
    have h : (fun z : Fin n => TSub.pair2 u1 u0 (TRen.shift (TRen.shift z))) = TSub.id := rfl
    rw [h, Ty.tsubst_id]; exact .refl (.var hΓ j)

theorem TyEq.tsubst2_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {C : Ty d (n + 2)} {u1 u1' u0 u0' : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hC : TyWf S Φ (.snoc (.snoc Γ A) B) C)
    (h1 : HasType S Φ Γ u1 A) (h0 : HasType S Φ Γ u0 (B.tsubst1 u1))
    (heq1 : TmEq S Φ Γ u1 u1' A) (heq0 : TmEq S Φ Γ u0 u0' (B.tsubst1 u1)) :
    TyEq S Φ Γ (C.tsubst2 u1 u0) (C.tsubst2 u1' u0') :=
  hC.tsubst_cong hΓ (SubValid.pair2 hΓ h1 h0) (SubEq.pair2 hΓ heq1 heq0)

/-! ## 3b. Dimension Substitution Functionality (`dsubst_cong`) & Unifier Admissibility -/

/-- Pointwise cofibration equality of two dimension substitutions `σ₁, σ₂ : Ψ_k → Ψ_d`. -/
def DSubEq {k d : Nat} (Ψ : FaceCtx k) (σ₁ σ₂ : DSub k d) : Prop :=
  ∀ i : Fin d, CofEntails Ψ (.ceq (σ₁ i) (σ₂ i))

theorem DSubEq.refl {k d : Nat} (Ψ : FaceCtx k) (σ : DSub k d) : DSubEq Ψ σ σ :=
  fun i => .refl (σ i)

theorem DSubEq.symm {k d : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d} (h : DSubEq Ψ σ₁ σ₂) :
    DSubEq Ψ σ₂ σ₁ :=
  fun i => (h i).symm

theorem DSubEq.faceCut {k d : Nat} {Φ Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d}
    (h : DSubEq Φ σ₁ σ₂) (hΨ : FaceEntails Ψ Φ) : DSubEq Ψ σ₁ σ₂ :=
  fun i => (h i).cut_all hΨ

theorem DSubEq.faceCons {k d : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d} (φ : Cof k)
    (h : DSubEq Ψ σ₁ σ₂) : DSubEq (φ :: Ψ) σ₁ σ₂ :=
  h.faceCut (FaceEntails.tail Ψ φ)

theorem DSubEq.lift {k d : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d} (h : DSubEq Ψ σ₁ σ₂) :
    DSubEq Ψ.dshift (DSub.lift σ₁) (DSub.lift σ₂) := fun i =>
  Fin.cases (.refl (.var 0)) (fun j => (h j).dshift) i

theorem DSubEq.single {d : Nat} {Φ : FaceCtx d} {r₁ r₂ : Dim d} (h : CofEntails Φ (.ceq r₁ r₂)) :
    DSubEq Φ (DSub.single r₁) (DSub.single r₂) := fun i =>
  Fin.cases h (fun j => .refl (.var j)) i

theorem Dim.subst_cong {k d : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d}
    (h : DSubEq Ψ σ₁ σ₂) : (r : Dim d) → CofEntails Ψ (.ceq (r.subst σ₁) (r.subst σ₂))
  | .zero => .refl .zero
  | .one => .refl .one
  | .var i => h i

theorem Cof.dsubst_cong {k d : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d}
    (h : DSubEq Ψ σ₁ σ₂) : (φ : Cof d) → CofEq Ψ (φ.dsubst σ₁) (φ.dsubst σ₂)
  | .ceq r s => by
      have hr := Dim.subst_cong h r
      have hs := Dim.subst_cong h s
      constructor
      · have h1 := hr.weaken (Ψ := Cof.ceq (Dim.subst σ₁ r) (Dim.subst σ₁ s) :: Ψ)
          (fun _ hx => List.mem_cons_of_mem _ hx)
        have h2 := hs.weaken (Ψ := Cof.ceq (Dim.subst σ₁ r) (Dim.subst σ₁ s) :: Ψ)
          (fun _ hx => List.mem_cons_of_mem _ hx)
        exact h1.symm.trans ((CofEntails.head _ _).trans h2)
      · have h1 := hr.weaken (Ψ := Cof.ceq (Dim.subst σ₂ r) (Dim.subst σ₂ s) :: Ψ)
          (fun _ hx => List.mem_cons_of_mem _ hx)
        have h2 := hs.weaken (Ψ := Cof.ceq (Dim.subst σ₂ r) (Dim.subst σ₂ s) :: Ψ)
          (fun _ hx => List.mem_cons_of_mem _ hx)
        exact h1.trans ((CofEntails.head _ _).trans h2.symm)
  | .cor a b => by
      have ha := Cof.dsubst_cong h a
      have hb := Cof.dsubst_cong h b
      constructor
      · exact .or_elim
          (.or_l (ha.1.weaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)))
          (.or_r (hb.1.weaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)))
          (.head _ _)
      · exact .or_elim
          (.or_l (ha.2.weaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)))
          (.or_r (hb.2.weaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)))
          (.head _ _)
  | .cand a b => by
      have ha := Cof.dsubst_cong h a
      have hb := Cof.dsubst_cong h b
      constructor
      · refine .and_elim (.head _ _) (.and_intro ?_ ?_)
        · exact ha.1.weaken fun _ hx => by
            cases hx with
            | head => exact .tail _ (.head _)
            | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
        · exact hb.1.weaken fun _ hx => by
            cases hx with
            | head => exact .head _
            | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
      · refine .and_elim (.head _ _) (.and_intro ?_ ?_)
        · exact ha.2.weaken fun _ hx => by
            cases hx with
            | head => exact .tail _ (.head _)
            | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
        · exact hb.2.weaken fun _ hx => by
            cases hx with
            | head => exact .head _
            | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
  | .call a => by
      have ha := Cof.dsubst_cong h.lift a
      constructor
      · exact CofEntails.all_mono (.head _ _)
          (ha.1.weaken fun _ hx => by
            cases hx with
            | head => exact .head _
            | tail _ ht => exact .tail _ (.tail _ ht))
      · exact CofEntails.all_mono (.head _ _)
          (ha.2.weaken fun _ hx => by
            cases hx with
            | head => exact .head _
            | tail _ ht => exact .tail _ (.tail _ ht))

theorem FaceEntails.dsubst_cong_lift {k d : Nat} {Φ : FaceCtx d} {Ψ : FaceCtx k} {σ : DSub k d}
    (hΨ : FaceEntails Ψ (Φ.dsubst σ)) : FaceEntails Ψ.dshift (Φ.dshift.dsubst (DSub.lift σ)) := by
  rw [FaceCtx.dshift_dsubst]
  exact hΨ.lift

theorem FaceEntails.dsubst_cong_lift_cons {k d : Nat} {Φ : FaceCtx d} {Ψ : FaceCtx k}
    {σ : DSub k d} {φ : Cof d} (hΨ : FaceEntails Ψ (Φ.dsubst σ)) :
    FaceEntails ((φ.dsubst σ).dshift :: Ψ.dshift)
      (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) := by
  change FaceEntails _ ((φ.dshift.dsubst (DSub.lift σ)) :: (Φ.dshift.dsubst (DSub.lift σ)))
  rw [Cof.dsubst_dshift, FaceCtx.dshift_dsubst]
  exact hΨ.lift.cons

mutual
  theorem CtxWf.dsubst_cong {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWf S Φ Γ →
        ∀ {k : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d},
          FaceEntails Ψ (Φ.dsubst σ₁) → DSubEq Ψ σ₁ σ₂ →
          CtxEq S Ψ (Γ.dsubst σ₁) (Γ.dsubst σ₂)
    | _, _, _, _, .nil, _, _, _, _ => fun _ _ => .nil
    | _, _, _, _, .snoc hΓ hA, _, _, _, _ => fun hΨ hσ =>
        .snoc (hΓ.dsubst_cong hΨ hσ) (hA.dsubst_cong hΨ hσ)

  theorem TyWf.dsubst_cong {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A →
        ∀ {k : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d},
          FaceEntails Ψ (Φ.dsubst σ₁) → DSubEq Ψ σ₁ σ₂ →
          TyEq S Ψ (Γ.dsubst σ₁) (A.dsubst σ₁) (A.dsubst σ₂)
    | _, _, _, _, _, .empty hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.empty ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, .unit hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.unit ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, .bool hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.bool ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, .nat hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.nat ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, .sum hA hB, _, _, _, _ => fun hΨ hσ =>
        .sum (hA.dsubst_cong hΨ hσ) (hB.dsubst_cong hΨ hσ)
    | _, _, _, _, _, .pi hA hB, _, _, σ₁, _ => fun hΨ hσ =>
        .pi ((hA.dsubst σ₁).faceCut hΨ) (hA.dsubst_cong hΨ hσ) (hB.dsubst_cong hΨ hσ)
    | _, _, _, _, _, .sigma hA hB, _, _, σ₁, _ => fun hΨ hσ =>
        .sigma ((hA.dsubst σ₁).faceCut hΨ) (hA.dsubst_cong hΨ hσ) (hB.dsubst_cong hΨ hσ)
    | _, _, _, Γ, _, .pathP hA h0 h1, _, _, σ₁, _ => fun hΨ hσ => by
        have hAeq := hA.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        rw [hctx] at hAeq
        have h0eq := h0.dsubst_cong hΨ hσ; rw [Ty.dsubst1_dsubst] at h0eq
        have h1eq := h1.dsubst_cong hΨ hσ; rw [Ty.dsubst1_dsubst] at h1eq
        exact .pathP hAeq h0eq h1eq
    | _, _, _, _, _, .u l hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.u l ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, .el ha, _, _, _, _ => fun hΨ hσ => .el_cong (ha.dsubst_cong hΨ hσ)
    | _, _, _, _, _, .glue hT hB he, _, _, _, _ => fun hΨ hσ => by
        have heq := he.dsubst_cong hΨ.cons (hσ.faceCons _)
        rw [equivTy_dsubst] at heq
        exact .glue_cong (Cof.dsubst_cong hσ _)
          (hT.dsubst_cong hΨ.cons (hσ.faceCons _)) (hB.dsubst_cong hΨ hσ) heq
    | _, _, _, _, _, .list hA, _, _, _, _ => fun hΨ hσ => .list (hA.dsubst_cong hΨ hσ)
    | _, _, _, _, _, .s1 hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.s1 ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, .susp hA, _, _, _, _ => fun hΨ hσ => .susp (hA.dsubst_cong hΨ hσ)
    | _, _, _, _, _, .trunc hA, _, _, _, _ => fun hΨ hσ => .trunc (hA.dsubst_cong hΨ hσ)
    | _, _, _, _, _, .id hA h0 h1, _, _, _, _ => fun hΨ hσ =>
        .id (hA.dsubst_cong hΨ hσ) (h0.dsubst_cong hΨ hσ) (h1.dsubst_cong hΨ hσ)
    | _, _, _, _, _, .quot hA hR, _, _, σ₁, _ => fun hΨ hσ => by
        have hReq := hR.dsubst_cong hΨ hσ
        simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hReq
        exact .quot ((hA.dsubst σ₁).faceCut hΨ) (hA.dsubst_cong hΨ hσ) hReq
    | _, _, _, _, _, .pushout hA hB hC hf hg, _, _, _, _ => fun hΨ hσ => by
        have hfeq := hf.dsubst_cong hΨ hσ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hfeq
        have hgeq := hg.dsubst_cong hΨ hσ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hgeq
        exact .pushout (hA.dsubst_cong hΨ hσ) (hB.dsubst_cong hΨ hσ) (hC.dsubst_cong hΨ hσ) hfeq hgeq

  theorem HasType.dsubst_cong {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A →
        ∀ {k : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d},
          FaceEntails Ψ (Φ.dsubst σ₁) → DSubEq Ψ σ₁ σ₂ →
          TmEq S Ψ (Γ.dsubst σ₁) (t.dsubst σ₁) (t.dsubst σ₂) (A.dsubst σ₁)
    | _, _, _, _, _, _, .var hΓ x, _, _, σ₁, _ => fun hΨ _ => by
        rw [← Ctx.lookup_dsubst]
        exact .refl (.var ((hΓ.dsubst σ₁).faceCut hΨ) x)
    | _, _, _, _, _, _, .const hΓ hc hlen, _, _, σ₁, _ => fun hΨ _ => by
        rw [Ty.closedShift_dsubst]
        exact .refl (.const ((hΓ.dsubst σ₁).faceCut hΨ) hc hlen)
    | _, _, _, _, _, _, .emptyRec hC ht, _, _, _, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        exact .emptyRec_cong (hC.dsubst_cong hΨ hσ) (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .tt hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.tt ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .true hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.true ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .false hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.false ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .boolRec hC ht h0 h1, _, _, _, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        have h0eq := h0.dsubst_cong hΨ hσ; rw [Ty.tsubst1_dsubst] at h0eq
        have h1eq := h1.dsubst_cong hΨ hσ; rw [Ty.tsubst1_dsubst] at h1eq
        exact .boolRec_cong (hC.dsubst_cong hΨ hσ) (ht.dsubst_cong hΨ hσ) h0eq h1eq
    | _, _, _, _, _, _, .zero hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.zero ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .natLit k hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.natLit k ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .succ ht, _, _, _, _ => fun hΨ hσ => .succ_cong (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .natRec hC hz hs ht, _, _, σ₁, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        have hzeq := hz.dsubst_cong hΨ hσ; rw [Ty.tsubst1_dsubst] at hzeq
        have hseq := hs.dsubst_cong hΨ hσ; rw [Ty.natStep_dsubst] at hseq
        exact .natRec_cong ((hC.dsubst σ₁).faceCut hΨ) (hC.dsubst_cong hΨ hσ) hzeq hseq (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .inl hA hB ht, _, _, σ₁, _ => fun hΨ hσ =>
        .inl_cong ((hA.dsubst σ₁).faceCut hΨ) ((hB.dsubst σ₁).faceCut hΨ) (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .inr hA hB hu, _, _, σ₁, _ => fun hΨ hσ =>
        .inr_cong ((hA.dsubst σ₁).faceCut hΨ) ((hB.dsubst σ₁).faceCut hΨ) (hu.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht, _, _, σ₁, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        have hueq := hu.dsubst_cong hΨ hσ; rw [Ty.inlSub_dsubst] at hueq
        have hveq := hv.dsubst_cong hΨ hσ; rw [Ty.inrSub_dsubst] at hveq
        exact .sumRec_cong ((hA.dsubst σ₁).faceCut hΨ) ((hB.dsubst σ₁).faceCut hΨ)
          (hC.dsubst_cong hΨ hσ) hueq hveq (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .lam hA ht, _, _, σ₁, _ => fun hΨ hσ =>
        .lam_cong ((hA.dsubst σ₁).faceCut hΨ) (hA.dsubst_cong hΨ hσ) (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .app hf hu, _, _, _, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        exact .app_cong (hf.dsubst_cong hΨ hσ) (hu.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .pair hA hB ht hu, _, _, σ₁, _ => fun hΨ hσ => by
        have hueq := hu.dsubst_cong hΨ hσ; rw [Ty.tsubst1_dsubst] at hueq
        exact .pair_cong ((hA.dsubst σ₁).faceCut hΨ) ((hB.dsubst σ₁).faceCut hΨ)
          (ht.dsubst_cong hΨ hσ) hueq
    | _, _, _, _, _, _, .fst hp, _, _, _, _ => fun hΨ hσ => .fst_cong (hp.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .snd hp, _, _, _, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        exact .snd_cong (hp.dsubst_cong hΨ hσ)
    | _, _, _, Γ, _, _, .plam hA ht h0 h1, _, _, σ₁, _ => fun hΨ hσ => by
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        have hA' := (hA.dsubst (DSub.lift σ₁)).faceCut (FaceEntails.dsubst_cong_lift hΨ)
        rw [hctx] at hA'
        have hteq := ht.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        rw [hctx] at hteq
        have h0' := (h0.dsubst σ₁).faceCut hΨ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h0'
        have h1' := (h1.dsubst σ₁).faceCut hΨ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h1'
        exact .plam_cong hA' hteq h0' h1'
    | _, _, _, _, _, _, .papp hp r, _, _, _, _ => fun hΨ hσ => by
        rw [Ty.dsubst1_dsubst]
        exact .papp_cong (hp.dsubst_cong hΨ hσ) (Dim.subst_cong hσ r)
    | _, _, _, _, _, _, .abort hbot hA, _, _, σ₁, _ => fun hΨ _ =>
        .refl (.abort ((hbot.dsubst σ₁).cut_all hΨ) ((hA.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .split hcov hA ht hu hov, _, _, σ₁, _ => fun hΨ hσ =>
        .split_cong ((hcov.dsubst σ₁).cut_all hΨ) ((hA.dsubst σ₁).faceCut hΨ)
          (Cof.dsubst_cong hσ _) (Cof.dsubst_cong hσ _)
          (ht.dsubst_cong hΨ.cons (hσ.faceCons _))
          (hu.dsubst_cong hΨ.cons (hσ.faceCons _))
          ((hov.dsubst σ₁).faceCut hΨ.cons.cons)
    | _, _, _, Γ, _, _, .com hA ht hb hcap, _, _, σ₁, _ => fun hΨ hσ => by
        rw [Ty.dsubst1_dsubst]
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        have hAeq := hA.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        rw [hctx] at hAeq
        have hteq := ht.dsubst_cong (FaceEntails.dsubst_cong_lift_cons hΨ) (hσ.lift.faceCons _)
        rw [hctx] at hteq
        have hbeq := hb.dsubst_cong hΨ hσ; rw [Ty.dsubst1_dsubst] at hbeq
        have hcap' := (hcap.dsubst σ₁).faceCut hΨ.cons
        rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_cong hAeq (Dim.subst_cong hσ _) (Dim.subst_cong hσ _) (Cof.dsubst_cong hσ _)
          hteq hbeq hcap'
    | _, _, _, Γ, _, _, .fhcom (A := A0) hd hA ht hb hcap, _, _, σ₁, σ₂ => fun hΨ hσ => by
        have hd1 : (A0.dsubst σ₁).hasFhcom = true := by rw [Ty.hasFhcom_dsubst]; exact hd
        have hd2 : (A0.dsubst σ₂).hasFhcom = true := by rw [Ty.hasFhcom_dsubst]; exact hd
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        have hteq := ht.dsubst_cong (FaceEntails.dsubst_cong_lift_cons hΨ) (hσ.lift.faceCons _)
        rw [hctx, ← Ty.dshift_dsubst] at hteq
        have hcap' := (hcap.dsubst σ₁).faceCut hΨ.cons; rw [Tm.dsubst1_dsubst] at hcap'
        exact .fhcom_cong hd1 hd2 (hA.dsubst_cong hΨ hσ)
          (Dim.subst_cong hσ _) (Dim.subst_cong hσ _) (Cof.dsubst_cong hσ _)
          hteq (hb.dsubst_cong hΨ hσ) hcap'
    | _, _, _, _, _, _, .ann hA ht, _, _, _, _ => fun hΨ hσ =>
        .ann_cong (hA.dsubst_cong hΨ hσ) (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .cEmpty l hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.cEmpty l ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .cUnit l hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.cUnit l ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .cBool l hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.cBool l ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .cNat l hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.cNat l ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .cU hjl hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.cU hjl ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .cSum ha hb, _, _, _, _ => fun hΨ hσ =>
        .cSum_cong (ha.dsubst_cong hΨ hσ) (hb.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .cPi ha hb, _, _, σ₁, _ => fun hΨ hσ =>
        .cPi_cong ((ha.dsubst σ₁).faceCut hΨ) (ha.dsubst_cong hΨ hσ) (hb.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .cSigma ha hb, _, _, σ₁, _ => fun hΨ hσ =>
        .cSigma_cong ((ha.dsubst σ₁).faceCut hΨ) (ha.dsubst_cong hΨ hσ) (hb.dsubst_cong hΨ hσ)
    | _, _, _, Γ, _, _, .cPathP ha h0 h1, _, _, σ₁, _ => fun hΨ hσ => by
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        have haeq := ha.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        rw [hctx] at haeq
        have h0eq := h0.dsubst_cong hΨ hσ
        change TmEq S _ _ _ _ (.el (Tm.dsubst σ₁ _)) at h0eq; rw [Tm.dsubst1_dsubst] at h0eq
        have h1eq := h1.dsubst_cong hΨ hσ
        change TmEq S _ _ _ _ (.el (Tm.dsubst σ₁ _)) at h1eq; rw [Tm.dsubst1_dsubst] at h1eq
        exact .cPathP_cong haeq h0eq h1eq
    | _, _, _, _, _, _, .cGlue ht hb he, _, _, _, _ => fun hΨ hσ => by
        have heq := he.dsubst_cong hΨ.cons (hσ.faceCons _)
        rw [equivTy_dsubst] at heq
        exact .cGlue_cong (Cof.dsubst_cong hσ _)
          (ht.dsubst_cong hΨ.cons (hσ.faceCons _)) (hb.dsubst_cong hΨ hσ) heq
    | _, _, _, _, _, _, .lift ha, _, _, _, _ => fun hΨ hσ =>
        .lift_cong (ha.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd, _, _, σ₁, _ => fun hΨ hσ => by
        have heq := he.dsubst_cong hΨ.cons (hσ.faceCons _)
        rw [equivTy_dsubst] at heq
        exact .glueTm_cong (Cof.dsubst_cong hσ _)
          (hT.dsubst_cong hΨ.cons (hσ.faceCons _)) (hB.dsubst_cong hΨ hσ) heq
          (ht.dsubst_cong hΨ.cons (hσ.faceCons _)) (ha.dsubst_cong hΨ hσ)
          ((hbd.dsubst σ₁).faceCut hΨ.cons)
    | _, _, _, _, _, _, .unglue hT hB he hg, _, _, σ₁, _ => fun hΨ hσ => by
        have heq := he.dsubst_cong hΨ.cons (hσ.faceCons _)
        rw [equivTy_dsubst] at heq
        exact .unglue_cong (Cof.dsubst_cong hσ _)
          ((hT.dsubst σ₁).faceCut hΨ.cons) (hB.dsubst_cong hΨ hσ) heq
          (hg.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .nil hA, _, _, σ₁, _ => fun hΨ _ => .refl (.nil ((hA.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .cons hh ht, _, _, _, _ => fun hΨ hσ =>
        .cons_cong (hh.dsubst_cong hΨ hσ) (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .listRec hA hC hz hc hxs, _, _, σ₁, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        have hzeq := hz.dsubst_cong hΨ hσ; rw [Ty.tsubst1_dsubst] at hzeq
        have hceq := hc.dsubst_cong hΨ hσ
        simp only [Ctx.dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm, Ty.listStep_dsubst] at hceq
        exact .listRec_cong ((hA.dsubst σ₁).faceCut hΨ) ((hC.dsubst σ₁).faceCut hΨ)
          (hC.dsubst_cong hΨ hσ) hzeq hceq (hxs.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .cList ha, _, _, _, _ => fun hΨ hσ => .cList_cong (ha.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .base hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.base ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .loop r hΓ, _, _, σ₁, _ => fun hΨ hσ =>
        .loop_cong ((hΓ.dsubst σ₁).faceCut hΨ) (Dim.subst_cong hσ r)
    | _, _, _, Γ, _, _, .s1Rec hC hb hl hl0 hl1 hx, _, _, σ₁, _ => fun hΨ hσ => by
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        rw [Ty.tsubst1_dsubst]
        have hC1 := (hC.dsubst σ₁).faceCut hΨ
        have hCeq := hC.dsubst_cong hΨ hσ
        have hbeq := hb.dsubst_cong hΨ hσ; rw [Ty.tsubst1_dsubst] at hbeq
        have hleq := hl.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        rw [hctx, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst] at hleq
        have hl0_d := (hl0.dsubst σ₁).faceCut hΨ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl0_d
        have hl1_d := (hl1.dsubst σ₁).faceCut hΨ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl1_d
        exact .s1Rec_cong hC1 hCeq hbeq hleq hl0_d hl1_d (hx.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .cS1 l hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.cS1 l ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .north hA, _, _, σ₁, _ => fun hΨ _ => .refl (.north ((hA.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .south hA, _, _, σ₁, _ => fun hΨ _ => .refl (.south ((hA.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .merid r ha, _, _, _, _ => fun hΨ hσ =>
        .merid_cong (ha.dsubst_cong hΨ hσ) (Dim.subst_cong hσ r)
    | _, _, _, Γ, _, _, .suspRec hA hC hn hs hm hm0 hm1 hx, _, _, σ₁, _ => fun hΨ hσ => by
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        rw [Ty.tsubst1_dsubst]
        have hA1 := (hA.dsubst σ₁).faceCut hΨ
        have hC1 := (hC.dsubst σ₁).faceCut hΨ
        have hCeq := hC.dsubst_cong hΨ hσ
        have hneq := hn.dsubst_cong hΨ hσ; rw [Ty.tsubst1_dsubst] at hneq
        have hseq := hs.dsubst_cong hΨ hσ; rw [Ty.tsubst1_dsubst] at hseq
        have hmeq := hm.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        rw [Ctx.dsubst, hctx, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hmeq
        have hm0_d := (hm0.dsubst σ₁).faceCut hΨ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0_d
        have hm1_d := (hm1.dsubst σ₁).faceCut hΨ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1_d
        exact .suspRec_cong hA1 hC1 hCeq hneq hseq hmeq hm0_d hm1_d (hx.dsubst_cong hΨ hσ)
    | _, _, _, Γ, _, _, .coeSusp hA hb, _, _, σ₁, _ => fun hΨ hσ => by
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hAeq := hA.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        rw [hctx] at hAeq
        have hbeq := hb.dsubst_cong hΨ hσ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hbeq
        exact .coeSusp_cong hAeq (Dim.subst_cong hσ _) (Dim.subst_cong hσ _) hbeq
    | _, _, _, _, _, _, .cSusp ha, _, _, _, _ => fun hΨ hσ => .cSusp_cong (ha.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .inTrunc ha, _, _, _, _ => fun hΨ hσ => .inTrunc_cong (ha.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .squash r hx hy, _, _, _, _ => fun hΨ hσ =>
        .squash_cong (hx.dsubst_cong hΨ hσ) (hy.dsubst_cong hΨ hσ) (Dim.subst_cong hσ r)
    | _, _, _, _, _, _, .truncRec hA hC hf hsq hx, _, _, σ₁, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        have hA1 := (hA.dsubst σ₁).faceCut hΨ
        have hC1 := (hC.dsubst σ₁).faceCut hΨ
        have hCeq := hC.dsubst_cong hΨ hσ
        have hfeq := hf.dsubst_cong hΨ hσ; rw [Ty.inTruncSub_dsubst] at hfeq
        have hsqeq := hsq.dsubst_cong hΨ hσ; rw [truncSqTy_dsubst] at hsqeq
        exact .truncRec_cong hA1 hC1 hCeq hfeq hsqeq (hx.dsubst_cong hΨ hσ)
    | _, _, _, Γ, _, _, .coeTrunc hA hb, _, _, σ₁, _ => fun hΨ hσ => by
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hAeq := hA.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        rw [hctx] at hAeq
        have hbeq := hb.dsubst_cong hΨ hσ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hbeq
        exact .coeTrunc_cong hAeq (Dim.subst_cong hσ _) (Dim.subst_cong hσ _) hbeq
    | _, _, _, _, _, _, .cTrunc ha, _, _, _, _ => fun hΨ hσ => .cTrunc_cong (ha.dsubst_cong hΨ hσ)
    | _, _, _, Γ, _, _, .idIn hA h0 h1 hp hc, _, _, σ₁, _ => fun hΨ hσ => by
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        have hpeq := hp.dsubst_cong hΨ hσ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hpeq
        have hc' := (hc.dsubst (DSub.lift σ₁)).faceCut (FaceEntails.dsubst_cong_lift_cons hΨ)
        rw [hctx] at hc'
        simp only [Tm.dsubst, Dim.subst, DSub.lift, Fin.cases_zero, ← Tm.dshift_dsubst, ← Ty.dshift_dsubst] at hc'
        exact .idIn_cong ((hA.dsubst σ₁).faceCut hΨ) ((h0.dsubst σ₁).faceCut hΨ) ((h1.dsubst σ₁).faceCut hΨ)
          (Cof.dsubst_cong hσ _) hpeq hc'
    | _, _, _, _, _, _, .idRec hA h0 hC hd he, _, _, σ₁, _ => fun hΨ hσ => by
        rw [Ty.tsubst2_dsubst]
        have hC1 := (hC.dsubst σ₁).faceCut hΨ
        simp only [Ctx.dsubst, Ty.dsubst, Ty.tshift, Tm.tshift, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm, Tm.dsubst] at hC1
        have hCeq := hC.dsubst_cong hΨ hσ
        simp only [Ctx.dsubst, Ty.dsubst, Ty.tshift, Tm.tshift, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm, Tm.dsubst] at hCeq
        have hdeq := hd.dsubst_cong hΨ hσ; rw [Ty.tsubst2_dsubst, Tm.reflId_dsubst] at hdeq
        exact .idRec_cong ((hA.dsubst σ₁).faceCut hΨ) (hA.dsubst_cong hΨ hσ)
          ((h0.dsubst σ₁).faceCut hΨ) (h0.dsubst_cong hΨ hσ) hC1 hCeq hdeq (he.dsubst_cong hΨ hσ)
    | _, _, _, Γ, _, _, .coeId hA h0 h1 hb, _, _, σ₁, _ => fun hΨ hσ => by
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hAeq := hA.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift; rw [hctx] at hAeq
        have h0eq := h0.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift; rw [hctx] at h0eq
        have h1eq := h1.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift; rw [hctx] at h1eq
        have hbeq := hb.dsubst_cong hΨ hσ; simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst] at hbeq
        exact .coeId_cong hAeq h0eq h1eq (Dim.subst_cong hσ _) (Dim.subst_cong hσ _) hbeq
    | _, _, _, _, _, _, .cId ha h0 h1, _, _, _, _ => fun hΨ hσ =>
        .cId_cong (ha.dsubst_cong hΨ hσ) (h0.dsubst_cong hΨ hσ) (h1.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .quotIn hA hR ha, _, _, σ₁, _ => fun hΨ hσ => by
        have hR1 := (hR.dsubst σ₁).faceCut hΨ
        simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR1
        exact .quotIn_cong ((hA.dsubst σ₁).faceCut hΨ) hR1 (ha.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .quotEq r hA hR ha0 ha1 hrel, _, _, σ₁, _ => fun hΨ hσ => by
        have hR1 := (hR.dsubst σ₁).faceCut hΨ
        simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR1
        have hrel_eq := hrel.dsubst_cong hΨ hσ; rw [Ty.tsubst2_dsubst] at hrel_eq
        exact .quotEq_cong ((hA.dsubst σ₁).faceCut hΨ) hR1
          (ha0.dsubst_cong hΨ hσ) (ha1.dsubst_cong hΨ hσ) hrel_eq (Dim.subst_cong hσ r)
    | _, _, _, _, _, _, .quotTrunc r s hx hy hp hq, _, _, _, _ => fun hΨ hσ => by
        have hpeq := hp.dsubst_cong hΨ hσ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hpeq
        have hqeq := hq.dsubst_cong hΨ hσ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hqeq
        exact .quotTrunc_cong (hx.dsubst_cong hΨ hσ) (hy.dsubst_cong hΨ hσ) hpeq hqeq
          (Dim.subst_cong hσ r) (Dim.subst_cong hσ s)
    | _, _, _, _, _, _, .quotRec hA hR hC hf heq htr hx, _, _, σ₁, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        have hA1 := (hA.dsubst σ₁).faceCut hΨ
        have hR1 := (hR.dsubst σ₁).faceCut hΨ
        simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR1
        have hC1 := (hC.dsubst σ₁).faceCut hΨ
        have hCeq := hC.dsubst_cong hΨ hσ
        have hfeq := hf.dsubst_cong hΨ hσ; rw [Ty.quotInSub_dsubst] at hfeq
        have heq_eq := heq.dsubst_cong hΨ hσ; rw [quotEqTy_dsubst] at heq_eq
        have htr_eq := htr.dsubst_cong hΨ hσ; rw [quotSetTy_dsubst] at htr_eq
        exact .quotRec_cong hA1 hR1 hC1 hCeq hfeq heq_eq htr_eq (hx.dsubst_cong hΨ hσ)
    | _, _, _, Γ, _, _, .coeQuot hA hR hb, _, _, σ₁, _ => fun hΨ hσ => by
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA1 := (hA.dsubst (DSub.lift σ₁)).faceCut (FaceEntails.dsubst_cong_lift hΨ)
        rw [hctx] at hA1
        have hAeq := hA.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        rw [hctx] at hAeq
        have hReq := hR.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        simp only [Ctx.dsubst, hctx, Ty.tshift, Ty.dsubst_tren_comm] at hReq
        have hbeq := hb.dsubst_cong hΨ hσ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hbeq
        exact .coeQuot_cong hA1 hAeq hReq (Dim.subst_cong hσ _) (Dim.subst_cong hσ _) hbeq
    | _, _, _, _, _, _, .cQuot ha hr, _, _, σ₁, _ => fun hΨ hσ => by
        have hreq := hr.dsubst_cong hΨ hσ
        simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst] at hreq
        exact .cQuot_cong ((ha.dsubst σ₁).faceCut hΨ) (ha.dsubst_cong hΨ hσ) hreq
    | _, _, _, _, _, _, .inlP hA hB hC hf hg ha, _, _, σ₁, _ => fun hΨ hσ => by
        have hf1 := (hf.dsubst σ₁).faceCut hΨ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf1
        have hg1 := (hg.dsubst σ₁).faceCut hΨ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg1
        exact .inlP_cong ((hA.dsubst σ₁).faceCut hΨ) ((hB.dsubst σ₁).faceCut hΨ)
          ((hC.dsubst σ₁).faceCut hΨ) hf1 hg1 (ha.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .inrP hA hB hC hf hg hb, _, _, σ₁, _ => fun hΨ hσ => by
        have hf1 := (hf.dsubst σ₁).faceCut hΨ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf1
        have hg1 := (hg.dsubst σ₁).faceCut hΨ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg1
        exact .inrP_cong ((hA.dsubst σ₁).faceCut hΨ) ((hB.dsubst σ₁).faceCut hΨ)
          ((hC.dsubst σ₁).faceCut hΨ) hf1 hg1 (hb.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .glueP r hA hB hC hf hg hc, _, _, σ₁, _ => fun hΨ hσ => by
        have hfeq := hf.dsubst_cong hΨ hσ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hfeq
        have hgeq := hg.dsubst_cong hΨ hσ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hgeq
        exact .glueP_cong ((hA.dsubst σ₁).faceCut hΨ) ((hB.dsubst σ₁).faceCut hΨ)
          ((hC.dsubst σ₁).faceCut hΨ) hfeq hgeq (hc.dsubst_cong hΨ hσ) (Dim.subst_cong hσ r)
    | _, _, _, Γ, _, _, .pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hx, _, _, σ₁, _ => fun hΨ hσ => by
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        rw [Ty.tsubst1_dsubst]
        have hA1 := (hA.dsubst σ₁).faceCut hΨ
        have hB1 := (hB.dsubst σ₁).faceCut hΨ
        have hC1 := (hC.dsubst σ₁).faceCut hΨ
        have hf1 := (hf.dsubst σ₁).faceCut hΨ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf1
        have hg1 := (hg.dsubst σ₁).faceCut hΨ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg1
        have hM1 := (hM.dsubst σ₁).faceCut hΨ
        have hMeq := hM.dsubst_cong hΨ hσ
        have hfleq := hfl.dsubst_cong hΨ hσ; rw [Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfleq
        have hfreq := hfr.dsubst_cong hΨ hσ; rw [Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfreq
        have hfgeq := hfg.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        rw [Ctx.dsubst, hctx, ← Ty.dshift_dsubst, Ty.tsubst_dsubst_comm,
          TSub.gluePSub_dsubst_lift, ← Ty.dshift_dsubst] at hfgeq
        have hfg0_1 := (hfg0.dsubst σ₁).faceCut hΨ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfg0_1
        have hfg1_1 := (hfg1.dsubst σ₁).faceCut hΨ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfg1_1
        exact .pushoutRec_cong hA1 hB1 hC1 hf1 hg1 hM1 hMeq hfleq hfreq hfgeq hfg0_1 hfg1_1
          (hx.dsubst_cong hΨ hσ)
    | _, _, _, Γ, _, _, .coePushout hA hB hC hf hg hb, _, _, σ₁, _ => fun hΨ hσ => by
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hAeq := hA.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift; rw [hctx] at hAeq
        have hBeq := hB.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift; rw [hctx] at hBeq
        have hCeq := hC.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift; rw [hctx] at hCeq
        have hfeq := hf.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        simp only [hctx, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hfeq
        have hgeq := hg.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        simp only [hctx, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hgeq
        have hbeq := hb.dsubst_cong hΨ hσ; simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst] at hbeq
        exact .coePushout_cong hAeq hBeq hCeq hfeq hgeq (Dim.subst_cong hσ _) (Dim.subst_cong hσ _) hbeq
    | _, _, _, _, _, _, .cPushout ha hb hc hf hg, _, _, _, _ => fun hΨ hσ => by
        have hfeq := hf.dsubst_cong hΨ hσ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hfeq
        have hgeq := hg.dsubst_cong hΨ hσ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hgeq
        exact .cPushout_cong (ha.dsubst_cong hΨ hσ) (hb.dsubst_cong hΨ hσ) (hc.dsubst_cong hΨ hσ) hfeq hgeq
    | _, _, _, _, _, _, .conv ht hAB, _, _, σ₁, _ => fun hΨ hσ =>
        .conv (ht.dsubst_cong hΨ hσ) ((hAB.dsubst σ₁).faceCut hΨ)
end

theorem faceCtx_dshift_eq {d : Nat} (Φ : FaceCtx d) :
    Φ.dshift = FaceCtx.dsubst DSub.shift Φ := by
  induction Φ with
  | nil => rfl
  | cons φ Φ ih => exact congrArg (φ.dshift :: ·) ih

theorem TyWf.dsubst1_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r₁ r₂ : Dim d}
    (hA : TyWf S Φ.dshift Γ.dshift A) (hr : CofEntails Φ (.ceq r₁ r₂)) :
    TyEq S Φ Γ (A.dsubst1 r₁) (A.dsubst1 r₂) := by
  have hΦ : FaceEntails Φ (Φ.dshift.dsubst (DSub.single r₁)) := by
    rw [faceCtx_dsubst1_dshift]; exact FaceEntails.refl Φ
  have h := hA.dsubst_cong hΦ (DSubEq.single hr)
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  exact h

theorem HasType.dsubst1_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm (d + 1) n} {A : Ty (d + 1) n} {r₁ r₂ : Dim d}
    (ht : HasType S Φ.dshift Γ.dshift t A) (hr : CofEntails Φ (.ceq r₁ r₂)) :
    TmEq S Φ Γ (t.dsubst1 r₁) (t.dsubst1 r₂) (A.dsubst1 r₁) := by
  have hΦ : FaceEntails Φ (Φ.dshift.dsubst (DSub.single r₁)) := by
    rw [faceCtx_dsubst1_dshift]; exact FaceEntails.refl Φ
  have h := ht.dsubst_cong hΦ (DSubEq.single hr)
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  exact h

theorem HasType.dsubst1_face_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t : Tm (d + 1) n} {A : Ty (d + 1) n} {r₁ r₂ : Dim d}
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A) (hr : CofEntails (φ :: Φ) (.ceq r₁ r₂)) :
    TmEq S (φ :: Φ) Γ (t.dsubst1 r₁) (t.dsubst1 r₂) (A.dsubst1 r₁) := by
  have hΦ : FaceEntails (φ :: Φ) (FaceCtx.dsubst (DSub.single r₁) (φ.dshift :: Φ.dshift)) := by
    have heq : FaceCtx.dsubst (DSub.single r₁) (φ.dshift :: Φ.dshift) = φ :: Φ := by
      change (φ.dshift.dsubst1 r₁) :: (Φ.dshift.dsubst (DSub.single r₁)) = φ :: Φ
      rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift]
    rw [heq]; exact FaceEntails.refl _
  have h := ht.dsubst_cong hΦ (DSubEq.single hr)
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  exact h

/-- Admissibility of unifying a face context via a substitution `θ` entailed by `Φ` (`TyEq`). -/
theorem TyEq.of_unifier {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (θ : DSub d d) (hθ : DSubEq Φ DSub.id θ)
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (hEq : TyEq S Φ (Γ.dsubst θ) (A.dsubst θ) (B.dsubst θ)) :
    TyEq S Φ Γ A B := by
  have hΦid : FaceEntails Φ (Φ.dsubst DSub.id) := by rw [FaceCtx.dsubst_id]; exact FaceEntails.refl Φ
  have hΓθ : CtxEq S Φ Γ (Γ.dsubst θ) := by
    have h := hA.ctxWf.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id] at h; exact h
  have hAθ : TyEq S Φ Γ A (A.dsubst θ) := by
    have h := hA.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id, Ty.dsubst_id] at h; exact h
  have hBθ : TyEq S Φ Γ B (B.dsubst θ) := by
    have h := hB.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id, Ty.dsubst_id] at h; exact h
  exact .trans hAθ (.trans (hEq.ctxConv hA.ctxWf hΓθ) hBθ.sym)

/-- Admissibility of unifying a face context via a substitution `θ` entailed by `Φ` (`TmEq`). -/
theorem TmEq.of_unifier {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (θ : DSub d d) (hθ : DSubEq Φ DSub.id θ)
    (hA : TyWf S Φ Γ A) (ht : HasType S Φ Γ t A) (hu : HasType S Φ Γ u A)
    (hEq : TmEq S Φ (Γ.dsubst θ) (t.dsubst θ) (u.dsubst θ) (A.dsubst θ)) :
    TmEq S Φ Γ t u A := by
  have hΦid : FaceEntails Φ (Φ.dsubst DSub.id) := by rw [FaceCtx.dsubst_id]; exact FaceEntails.refl Φ
  have hΓθ : CtxEq S Φ Γ (Γ.dsubst θ) := by
    have h := hA.ctxWf.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id] at h; exact h
  have hAθ : TyEq S Φ Γ A (A.dsubst θ) := by
    have h := hA.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id, Ty.dsubst_id] at h; exact h
  have htθ : TmEq S Φ Γ t (t.dsubst θ) A := by
    have h := ht.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id, Tm.dsubst_id, Ty.dsubst_id] at h; exact h
  have huθ : TmEq S Φ Γ u (u.dsubst θ) A := by
    have h := hu.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id, Tm.dsubst_id, Ty.dsubst_id] at h; exact h
  exact .trans htθ (.trans (.conv (hEq.ctxConv hA.ctxWf hΓθ) hAθ.sym) huθ.sym)

end Feijoa.Rules
