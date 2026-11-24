import Feijoa.Rules.Stability

/-!
# Fragment `F2`/`F3` Context Conversion, Functionality, Presupposition, and Inversion (`Feijoa.Rules.Inversion`)

Derives the core metatheoretic lemmas of Fragments `F2`–`F3` directly from
`Feijoa.Rules.Judgments` and `Feijoa.Rules.Stability` (zero extra axioms,
strictly `[propext, Quot.sound]`):
1. Context well-formedness presupposition (`ctxWf`).
2. One-step & general telescope context conversion (`ctxConv1`, `CtxEq`, `ctxConv`).
3. Parallel term substitution functionality (`tsubst_cong`) and dimension substitution
   functionality (`dsubst_cong`) yielding unifier admissibility (`TyEq.of_unifier`,
   `TmEq.of_unifier`).
4. Full presupposition (`SigWf S → HasType → TyWf`, `TyEq → TyWf ∧ TyWf`,
   `TmEq → HasType ∧ HasType`) including typing of `comPiReduct`, `comSigmaReduct`,
   `comPathPReduct`, `*_fhcom`, `idEquiv`, `comGlueReduct`, and `comUReduct`.
5. Type-former injectivity (`TyEq.sum_inj`, `TyEq.pi_inj`, `TyEq.sigma_inj`,
   `TyEq.pathP_inj`, `TyEq.u_pred_inj`).
6. Term typing inversion (`HasType.inv_*`) and constructor injectivity (`succ_inj`,
   `inl_inj`, `inr_inj`) used by `Feijoa.Kernel`.
-/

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

set_option maxHeartbeats 800000 in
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

  theorem HasType.ctxWf {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → CtxWf S Φ Γ
    | _, _, _, _, _, _, .var hΓ _ => hΓ
    | _, _, _, _, _, _, .const hΓ _ => hΓ
    | _, _, _, _, _, _, .emptyRec _ ht => ht.ctxWf
    | _, _, _, _, _, _, .tt hΓ => hΓ
    | _, _, _, _, _, _, .true hΓ => hΓ
    | _, _, _, _, _, _, .false hΓ => hΓ
    | _, _, _, _, _, _, .boolRec _ ht _ _ => ht.ctxWf
    | _, _, _, _, _, _, .zero hΓ => hΓ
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

  theorem TmEq.ctxWf {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
        TmEq S Φ Γ t u A → CtxWf S Φ Γ
    | _, _, _, _, _, _, _, .refl ht => ht.ctxWf
    | _, _, _, _, _, _, _, .sym h' => h'.ctxWf
    | _, _, _, _, _, _, _, .trans h1 _ => h1.ctxWf
    | _, _, _, _, _, _, _, .conv h' _ => h'.ctxWf
    | _, _, _, _, _, _, _, .absurd _ ht _ => ht.ctxWf
    | _, _, _, _, _, _, _, .split _ ht _ _ _ => ht.ctxWf
    | _, _, _, _, _, _, _, .const_delta hΓ _ => hΓ
    | _, _, _, _, _, _, _, .ann_beta hA _ => hA.ctxWf
    | _, _, _, _, _, _, _, .unit_eta ht _ => ht.ctxWf
    | _, _, _, _, _, _, _, .boolRec_true _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, _, .boolRec_false _ h0 _ => h0.ctxWf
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

  theorem HasType.tsubst_cong {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A →
        ∀ {m : Nat} {Δ : Ctx d m} {γ γ' : TSub d m n},
          CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → SubEq S Φ Δ Γ γ γ' →
          TmEq S Φ Δ (t.tsubst γ) (t.tsubst γ') (A.tsubst γ)
    | _, _, _, _, _, _, .var _ x, _, _, _, _ => fun _ _ hEq => hEq x
    | _, _, _, _, _, _, .const _ hc, _, _, _, _ => fun hΔ _ _ => by
        rw [Ty.closedShift_tsubst]; exact .refl (.const hΔ hc)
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

  theorem HasType.dsubst_cong {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A →
        ∀ {k : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d},
          FaceEntails Ψ (Φ.dsubst σ₁) → DSubEq Ψ σ₁ σ₂ →
          TmEq S Ψ (Γ.dsubst σ₁) (t.dsubst σ₁) (t.dsubst σ₂) (A.dsubst σ₁)
    | _, _, _, _, _, _, .var hΓ x, _, _, σ₁, _ => fun hΨ _ => by
        rw [← Ctx.lookup_dsubst]
        exact .refl (.var ((hΓ.dsubst σ₁).faceCut hΨ) x)
    | _, _, _, _, _, _, .const hΓ hc, _, _, σ₁, _ => fun hΨ _ => by
        rw [Ty.closedShift_dsubst]
        exact .refl (.const ((hΓ.dsubst σ₁).faceCut hΨ) hc)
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
    | _, _, _, _, _, _, .conv ht hAB, _, _, σ₁, _ => fun hΨ hσ =>
        .conv (ht.dsubst_cong hΨ hσ) ((hAB.dsubst σ₁).faceCut hΨ)
end

private theorem faceCtx_dshift_eq {d : Nat} (Φ : FaceCtx d) :
    Φ.dshift = FaceCtx.dsubst DSub.shift Φ := by
  induction Φ with
  | nil => rfl
  | cons φ Φ ih => exact congrArg (φ.dshift :: ·) ih

private theorem faceCtx_dsubst1_dshift {d : Nat} (Φ : FaceCtx d) (r : Dim d) :
    Φ.dshift.dsubst (DSub.single r) = Φ := by
  rw [faceCtx_dshift_eq, FaceCtx.dsubst_comp, DSub.single_shift, FaceCtx.dsubst_id]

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

/-! ## 4. Typing of Kan Reducts (`fhcomFill`, `*_fhcom`, `comPi`, `comSigma`, `comPathP`) & Full Presupposition -/

private theorem dsub_wk1_shift {d : Nat} :
    DSub.comp DSub.wk1 (DSub.shift (d := d)) = DSub.comp DSub.shift DSub.shift := by
  funext i; rfl

private theorem faceCtx_wk1_dshift {d : Nat} (Φ : FaceCtx d) :
    Φ.dshift.dsubst DSub.wk1 = Φ.dshift.dshift := by
  rw [faceCtx_dshift_eq, faceCtx_dshift_eq,
    FaceCtx.dsubst_comp, FaceCtx.dsubst_comp, dsub_wk1_shift]

private theorem ty_tsubst1_dsubst1 {d n : Nat} (A : Ty (d + 1) (n + 1)) (u : Tm (d + 1) n) (r : Dim d) :
    (A.tsubst1 u).dsubst1 r = (A.dsubst1 r).tsubst1 (u.dsubst1 r) :=
  Ty.tsubst1_dsubst (DSub.single r) A u

private theorem ty_tshift_dsubst1 {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) :
    A.tshift.dsubst1 r = (A.dsubst1 r).tshift :=
  Ty.dsubst_tren_comm (DSub.single r) TRen.shift A

private theorem ty_replace0_dsubst1 {d n : Nat} (B : Ty (d + 1) (n + 1)) (u : Tm (d + 1) (n + 1)) (r : Dim d) :
    (B.tsubst (TSub.replace0 u)).dsubst1 r = (B.dsubst1 r).tsubst (TSub.replace0 (u.dsubst1 r)) := by
  rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, TSub.replace0_dsubst]

private theorem faceCtx_wk1_dshift_cons {d : Nat} (φ : Cof d) (Φ : FaceCtx d) :
    FaceCtx.dsubst DSub.wk1 (φ.dshift :: Φ.dshift) = φ.dshift.dshift :: Φ.dshift.dshift := by
  change (φ.dshift.dsubst DSub.wk1) :: (Φ.dshift.dsubst DSub.wk1) = _
  rw [faceCtx_wk1_dshift]
  congr 1
  simp only [Cof.dshift, Cof.dsubst_comp, dsub_wk1_shift]

private theorem ctx_wk1_dshift {d n : Nat} (Γ : Ctx d n) :
    Γ.dshift.dsubst DSub.wk1 = Γ.dshift.dshift := by
  simp only [Ctx.dshift, Ctx.dsubst_comp, dsub_wk1_shift]

private theorem ty_wk1_dshift {d n : Nat} (A : Ty d n) :
    A.dshift.dsubst DSub.wk1 = A.dshift.dshift := by
  simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]

private theorem tm_single_dshift_wk1 {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) :
    (t.dsubst DSub.wk1).dsubst1 r.dshift = (t.dsubst1 r).dshift := by
  simp only [Tm.dsubst1, Tm.dshift, Tm.dsubst_comp, DSub.single_dshift_wk1]

private theorem tm_single_var0_wk1 {d n : Nat} (t : Tm (d + 1) n) :
    (t.dsubst DSub.wk1).dsubst1 (.var 0) = t := by
  simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.single_var0_wk1, Tm.dsubst_id]

private theorem ty_single_dshift_wk1 {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) :
    (A.dsubst DSub.wk1).dsubst1 r.dshift = (A.dsubst1 r).dshift := by
  simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_dshift_wk1]

private theorem ty_single_var0_wk1 {d n : Nat} (A : Ty (d + 1) n) :
    (A.dsubst DSub.wk1).dsubst1 (.var 0) = A := by
  simp only [Ty.dsubst1, Ty.dsubst_comp, DSub.single_var0_wk1, Ty.dsubst_id]

private theorem TyWf.dsubst1_snoc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)} (hB : TyWf S Φ.dshift (.snoc Γ.dshift A) B)
    (r : Dim d) : TyWf S Φ (.snoc Γ (A.dsubst1 r)) (B.dsubst1 r) := by
  have h := hB.dsubst (DSub.single r)
  rw [faceCtx_dsubst1_dshift] at h
  simp only [Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  exact h

private theorem comPiReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hB : TyWf S Φ.dshift (.snoc Γ.dshift A) B)
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.pi A B))
    (hb : HasType S Φ Γ b (.pi (A.dsubst1 r) (B.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.pi (A.dsubst1 r) (B.dsubst1 r))) :
    HasType S Φ Γ (comPiReduct A B r r' φ t b) (.pi (A.dsubst1 r') (B.dsubst1 r')) := by
  have hΓ := hb.ctxWf
  have hAr' : TyWf S Φ Γ (A.dsubst1 r') := hA.dsubst1 r'
  let Γ' : Ctx d (n + 1) := .snoc Γ (A.dsubst1 r')
  have hΓ' : CtxWf S Φ Γ' := .snoc hΓ hAr'
  -- Build `back` in `Φ.dshift ∣ Γ'.dshift`
  let back : Tm (d + 1) (n + 1) := Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)
  let backAtR : Tm d (n + 1) := Tm.coe A.tshift r' r (.var 0)
  have hAwk1 : TyWf S Φ.dshift.dshift Γ'.dshift.dshift (A.tshift.dsubst DSub.wk1) := by
    have h1 := hA.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h1
    have h2 := TyWf.tshift hΓ.dshift.dshift hAr'.dshift.dshift h1
    rw [Ty.tshift, ← Ty.dsubst_tren_comm] at h2
    exact h2
  have hv0 : HasType S Φ.dshift Γ'.dshift (.var 0)
      ((A.tshift.dsubst DSub.wk1).dsubst1 r'.dshift) := by
    rw [ty_single_dshift_wk1, ty_tshift_dsubst1]
    have hv := HasType.var hΓ'.dshift 0
    simp only [Γ', Ctx.dshift, Ctx.dsubst, Ctx.lookup_zero, Ty.tshift, ← Ty.dsubst_tren_comm] at hv ⊢
    exact hv
  have hbotTube : HasType S ((Cof.cbot).dshift :: Φ.dshift.dshift)
      Γ'.dshift.dshift .abort (A.tshift.dsubst DSub.wk1) :=
    .abort (.head _ _) (hAwk1.faceCons _)
  have hbotCompat : TmEq S (Cof.cbot :: Φ.dshift) Γ'.dshift
      (Tm.abort.dsubst1 r'.dshift) (.var 0) ((A.tshift.dsubst DSub.wk1).dsubst1 r'.dshift) :=
    .absurd (.head _ _) (.abort (.head _ _) (hAwk1.dsubst1 r'.dshift |>.faceCons _)) (hv0.faceCons _)
  have hback : HasType S Φ.dshift Γ'.dshift back A.tshift := by
    have h := HasType.com (r' := .var 0) hAwk1 hbotTube hv0 hbotCompat
    rw [ty_single_var0_wk1] at h
    exact h
  have hback_dsubst1 : ∀ s : Dim d, back.dsubst1 s = Tm.coe A.tshift r' s (.var 0) := fun s => by
    simp only [back, Tm.coe, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Dim.subst_zero, Dim.subst_one,
      Dim.subst_var, Dim.dsubst1_dshift, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id]
    rfl
  have hsub : SubValid S Φ.dshift Γ'.dshift (.snoc Γ.dshift A) (TSub.replace0 back) := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ.dshift _ back (A.tshift.tsubst (TSub.replace0 back))
      have hrep : A.tshift.tsubst (TSub.replace0 back) = A.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift A
      rw [hrep]; exact hback
    · change HasType S Φ.dshift _ (.var j.succ) ((Γ.dshift.lookup j).tshift.tsubst (TSub.replace0 back))
      have hrep : (Γ.dshift.lookup j).tshift.tsubst (TSub.replace0 back) = (Γ.dshift.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]
      exact .var hΓ'.dshift j.succ
  have hB' : TyWf S Φ.dshift Γ'.dshift (B.tsubst (TSub.replace0 back)) :=
    hB.tsubst hΓ'.dshift hsub
  have hB'_app : ∀ {k : Nat} {A0 : Ty k n} {B0 : Ty k (n + 1)} (u : Tm k (n + 1)),
      (B0.tren (TRen.lift TRen.shift)).tsubst1 u = B0.tsubst (TSub.replace0 u) := fun u => by
    rw [Ty.tsubst1, Ty.tsubst_tren]
    congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  have hTube : HasType S (φ.dshift :: Φ.dshift) Γ'.dshift
      (.app t.tshift back) (B.tsubst (TSub.replace0 back)) := by
    have ht' := HasType.tshift (hΓ.dshift.faceCons _) (hAr'.dshift.faceCons _) ht
    have happ := HasType.app ht' (hback.faceCons _)
    rw [hB'_app (A0 := A) (B0 := B) back] at happ
    exact happ
  have hbackAtR : HasType S Φ Γ' backAtR (A.dsubst1 r).tshift := by
    have h := hback.dsubst1 r
    rw [hback_dsubst1 r, ty_tshift_dsubst1] at h
    exact h
  have hCap : HasType S Φ Γ' (.app b.tshift backAtR)
      ((B.tsubst (TSub.replace0 back)).dsubst1 r) := by
    have hb' := HasType.tshift hΓ hAr' hb
    have happ := HasType.app hb' hbackAtR
    rw [hB'_app (A0 := A.dsubst1 r) (B0 := B.dsubst1 r) backAtR] at happ
    rw [ty_replace0_dsubst1, hback_dsubst1 r]
    exact happ
  have hCompat : TmEq S (φ :: Φ) Γ'
      ((Tm.app t.tshift back).dsubst1 r) (.app b.tshift backAtR)
      ((B.tsubst (TSub.replace0 back)).dsubst1 r) := by
    have hcap' := TmEq.tshift (hΓ.faceCons _) (hAr'.faceCons _) hcap
    have happ := TmEq.app_cong hcap' (.refl (hbackAtR.faceCons _))
    rw [hB'_app (A0 := A.dsubst1 r) (B0 := B.dsubst1 r) backAtR] at happ
    rw [ty_replace0_dsubst1, hback_dsubst1 r]
    have hlhs : (Tm.app t.tshift back).dsubst1 r = .app (t.dsubst1 r).tshift backAtR := by
      simp only [Tm.dsubst1, Tm.dsubst, Tm.tshift, ← Tm.dsubst_tren_comm]
      congr 1; exact hback_dsubst1 r
    rw [hlhs]
    exact happ
  have hCom := HasType.com (r' := r') hB' hTube hCap hCompat
  -- Convert `(B.tsubst (TSub.replace0 back)).dsubst1 r'` to `B.dsubst1 r'` via `back[r'] ≡ var 0`
  have hbackRefl : TmEq S Φ Γ' (back.dsubst1 r') (.var 0) (A.dsubst1 r').tshift := by
    rw [hback_dsubst1 r']
    have hAsh : TyWf S Φ.dshift Γ'.dshift A.tshift :=
      TyWf.tshift hΓ.dshift hAr'.dshift hA
    have hv0' : HasType S Φ Γ' (.var 0) (A.tshift.dsubst1 r') := by
      rw [ty_tshift_dsubst1]; exact .var hΓ' 0
    have hbotT : HasType S ((Cof.cbot).dshift :: Φ.dshift) Γ'.dshift .abort A.tshift :=
      .abort (.head _ _) (hAsh.faceCons _)
    have hbotC : TmEq S (Cof.cbot :: Φ) Γ' (Tm.abort.dsubst1 r') (.var 0) (A.tshift.dsubst1 r') :=
      .absurd (.head _ _) (.abort (.head _ _) ((hAsh.dsubst1 r').faceCons _)) (hv0'.faceCons _)
    have h := TmEq.com_refl (.refl r') hAsh hbotT hv0' hbotC
    rw [ty_tshift_dsubst1] at h
    exact h
  have hSubValidBack : SubValid S Φ Γ' Γ' (TSub.replace0 (back.dsubst1 r')) := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (back.dsubst1 r') ((A.dsubst1 r').tshift.tsubst (TSub.replace0 (back.dsubst1 r')))
      have hrep : (A.dsubst1 r').tshift.tsubst (TSub.replace0 (back.dsubst1 r')) = (A.dsubst1 r').tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]
      have h := hback.dsubst1 r'; rw [ty_tshift_dsubst1] at h; exact h
    · change HasType S Φ _ (.var j.succ) ((Γ.lookup j).tshift.tsubst (TSub.replace0 (back.dsubst1 r')))
      have hrep : (Γ.lookup j).tshift.tsubst (TSub.replace0 (back.dsubst1 r')) = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]; exact .var hΓ' j.succ
  have hSubEqBack : SubEq S Φ Γ' Γ' (TSub.replace0 (back.dsubst1 r')) TSub.id := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change TmEq S Φ _ (back.dsubst1 r') (.var 0) ((A.dsubst1 r').tshift.tsubst (TSub.replace0 (back.dsubst1 r')))
      have hrep : (A.dsubst1 r').tshift.tsubst (TSub.replace0 (back.dsubst1 r')) = (A.dsubst1 r').tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]; exact hbackRefl
    · change TmEq S Φ _ (.var j.succ) (.var j.succ) ((Γ.lookup j).tshift.tsubst (TSub.replace0 (back.dsubst1 r')))
      have hrep : (Γ.lookup j).tshift.tsubst (TSub.replace0 (back.dsubst1 r')) = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]; exact .refl (.var hΓ' j.succ)
  have hB'eq : TyEq S Φ Γ' ((B.tsubst (TSub.replace0 back)).dsubst1 r') (B.dsubst1 r') := by
    have hBr' : TyWf S Φ Γ' (B.dsubst1 r') := hB.dsubst1_snoc r'
    have h := hBr'.tsubst_cong hΓ' hSubValidBack hSubEqBack
    rw [Ty.tsubst_id] at h
    rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, TSub.replace0_dsubst]
    exact h
  exact .lam hAr' (.conv hCom hB'eq)

private theorem comSigmaReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hB : TyWf S Φ.dshift (.snoc Γ.dshift A) B)
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.sigma A B))
    (hb : HasType S Φ Γ b (.sigma (A.dsubst1 r) (B.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.sigma (A.dsubst1 r) (B.dsubst1 r))) :
    HasType S Φ Γ (comSigmaReduct A B r r' φ t b) (.sigma (A.dsubst1 r') (B.dsubst1 r')) := by
  have hΓ := hb.ctxWf
  let fstFill : Tm (d + 1) n :=
    .com (A.dsubst DSub.wk1) r.dshift (.var 0) φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst b.dshift)
  have hAwk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have htwk1 : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift (.fst (t.dsubst DSub.wk1))
      (A.dsubst DSub.wk1) := by
    have h := (HasType.fst ht).dsubst DSub.wk1
    rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift] at h; exact h
  have hbfst : HasType S Φ.dshift Γ.dshift (.fst b.dshift) ((A.dsubst DSub.wk1).dsubst1 r.dshift) := by
    rw [ty_single_dshift_wk1]; exact (HasType.fst hb).dshift
  have hcapfst : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift ((Tm.fst (t.dsubst DSub.wk1)).dsubst1 r.dshift)
      (.fst b.dshift) ((A.dsubst DSub.wk1).dsubst1 r.dshift) := by
    rw [ty_single_dshift_wk1]
    have h := (TmEq.fst_cong hcap).dshift
    simp only [Tm.dsubst1, Tm.dsubst, ← tm_single_dshift_wk1] at h ⊢
    exact h
  have hfstFill : HasType S Φ.dshift Γ.dshift fstFill A := by
    have h := HasType.com (r' := .var 0) hAwk1 htwk1 hbfst hcapfst
    rw [ty_single_var0_wk1] at h; exact h
  have hfstFill_dsubst1 : ∀ s : Dim d, fstFill.dsubst1 s = .com A r s φ (.fst t) (.fst b) := fun s => by
    simp only [fstFill, Tm.dsubst1, Tm.dsubst, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
      DSub.lift_single_wk1, DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id,
      Dim.dsubst1_dshift, Cof.dsubst1_dshift, Dim.subst_var, DSub.single]
    rfl
  have hp1 : HasType S Φ Γ (.com A r r' φ (.fst t) (.fst b)) (A.dsubst1 r') :=
    .com hA (.fst ht) (.fst hb) (.fst_cong hcap)
  have hBfill : TyWf S Φ.dshift Γ.dshift (B.tsubst1 fstFill) :=
    hB.tsubst1 hΓ.dshift hfstFill
  have hfstFace : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift fstFill (.fst t) A := by
    have h := TmEq.com_face (r' := .var 0) (.head Φ.dshift φ.dshift) (hAwk1.faceCut (FaceEntails.tail _ _).lift)
      (htwk1.faceCut (FaceEntails.tail _ _).lift.cons) (hbfst.faceCons _)
      (hcapfst.faceCut (FaceEntails.tail _ _).cons)
    rw [ty_single_var0_wk1] at h
    simp only [Tm.dsubst1, Tm.dsubst, tm_single_var0_wk1] at h
    exact h
  have hTubeTy : TyEq S (φ.dshift :: Φ.dshift) Γ.dshift (B.tsubst1 (.fst t)) (B.tsubst1 fstFill) :=
    TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hB.faceCons _) (.fst ht) hfstFace.sym
  have hTube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.snd t) (B.tsubst1 fstFill) :=
    .conv (.snd ht) hTubeTy
  have hfstRefl : TmEq S Φ Γ (fstFill.dsubst1 r) (.fst b) (A.dsubst1 r) := by
    rw [hfstFill_dsubst1 r]
    exact .com_refl (.refl r) hA (.fst ht) (.fst hb) (.fst_cong hcap)
  have hBr : TyWf S Φ (.snoc Γ (A.dsubst1 r)) (B.dsubst1 r) := hB.dsubst1_snoc r
  have hBr' : TyWf S Φ (.snoc Γ (A.dsubst1 r')) (B.dsubst1 r') := hB.dsubst1_snoc r'
  have hCapTy : TyEq S Φ Γ ((B.dsubst1 r).tsubst1 (.fst b)) ((B.tsubst1 fstFill).dsubst1 r) := by
    rw [ty_tsubst1_dsubst1]
    exact TyEq.tsubst1_cong hΓ hBr (.fst hb) hfstRefl.sym
  have hCap : HasType S Φ Γ (.snd b) ((B.tsubst1 fstFill).dsubst1 r) :=
    .conv (.snd hb) hCapTy
  have hCompat : TmEq S (φ :: Φ) Γ ((Tm.snd t).dsubst1 r) (.snd b) ((B.tsubst1 fstFill).dsubst1 r) := by
    have heq : TmEq S (φ :: Φ) Γ (.snd (t.dsubst1 r)) (.snd b) ((B.dsubst1 r).tsubst1 (.fst (t.dsubst1 r))) :=
      .snd_cong hcap
    have hty1 : TyEq S (φ :: Φ) Γ ((B.dsubst1 r).tsubst1 (.fst (t.dsubst1 r))) ((B.dsubst1 r).tsubst1 (.fst b)) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hBr.faceCons _) (.fst (ht.dsubst1_face r)) (.fst_cong hcap)
    exact .conv heq (.trans hty1 (hCapTy.faceCons _))
  have hp2 : HasType S Φ Γ (.com (B.tsubst1 fstFill) r r' φ (.snd t) (.snd b))
      ((B.dsubst1 r').tsubst1 (.com A r r' φ (.fst t) (.fst b))) := by
    have h := HasType.com (r' := r') hBfill hTube hCap hCompat
    rw [ty_tsubst1_dsubst1, hfstFill_dsubst1 r'] at h
    exact h
  exact .pair (hA.dsubst1 r') hBr' hp1 hp2

private theorem dsub_swap01_shift2 {d : Nat} :
    DSub.comp DSub.swap01 (DSub.comp DSub.shift (DSub.shift (d := d))) =
    DSub.comp DSub.shift DSub.shift := by
  funext i; rfl

private theorem dsub_single_var1_lift_wk1 {d : Nat} :
    DSub.comp (DSub.single (.var 1)) (DSub.lift (DSub.wk1 (d := d))) = DSub.swap01 := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun _ => rfl) j

private theorem dsub_single_rshift_swap01 {d : Nat} (r : Dim d) :
    DSub.comp (DSub.single r.dshift) DSub.swap01 =
    DSub.comp (DSub.single (.var 0)) (DSub.comp (DSub.lift DSub.shift) (DSub.lift (DSub.single r))) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases ?_ (fun _ => rfl) j
  change r.dshift = ((r.dshift).subst (DSub.lift DSub.shift)).subst (DSub.single (.var 0))
  rw [Dim.subst_comp, Dim.subst_comp]
  have hc : DSub.comp (DSub.comp (DSub.single (.var 0)) (DSub.lift DSub.shift)) (DSub.shift (d := d)) = DSub.shift := by
    funext k; rfl
  rw [hc]

private theorem comPathPReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift.dshift Γ.dshift.dshift A)
    (ha0 : HasType S Φ.dshift Γ.dshift a0 (A.dsubst1 .zero))
    (ha1 : HasType S Φ.dshift Γ.dshift a1 (A.dsubst1 .one))
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.pathP A a0 a1))
    (hb : HasType S Φ Γ b ((Ty.pathP A a0 a1).dsubst1 r))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b ((Ty.pathP A a0 a1).dsubst1 r)) :
    HasType S Φ Γ (comPathPReduct A a0 a1 r r' φ t b) ((Ty.pathP A a0 a1).dsubst1 r') := by
  have hΦsw : Φ.dshift.dshift.dsubst DSub.swap01 = Φ.dshift.dshift := by
    rw [faceCtx_dshift_eq, faceCtx_dshift_eq, FaceCtx.dsubst_comp, FaceCtx.dsubst_comp, FaceCtx.dsubst_comp]
    congr 1
  have hΓsw : Γ.dshift.dshift.dsubst DSub.swap01 = Γ.dshift.dshift := by
    simp only [Ctx.dshift, Ctx.dsubst_comp, dsub_swap01_shift2]
  have hAsw : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.swap01) := by
    have h := hA.dsubst DSub.swap01; rw [hΦsw, hΓsw] at h; exact h
  -- Helper face abbreviations in scopes d + 1 and d + 2
  let ξ0 : Cof (d + 1) := .ceq (.var 0) .zero
  let ξ1 : Cof (d + 1) := .ceq (.var 0) .one
  let ξ01 : Cof (d + 1) := .cor ξ0 ξ1
  let ψ0 : Cof (d + 2) := ξ0.dshift
  let ψ1 : Cof (d + 2) := ξ1.dshift
  let ψ01 : Cof (d + 2) := ξ01.dshift
  let φ_ext : Cof (d + 1) := .cor φ.dshift ξ01
  -- Under `ψ0`, `(A.dsubst1 .zero).dsubst wk1 ≡ A.dsubst swap01`
  have hA0eq : TyEq S (ψ0 :: Φ.dshift.dshift) Γ.dshift.dshift
      ((A.dsubst1 .zero).dsubst DSub.wk1) (A.dsubst DSub.swap01) := by
    rw [Ty.dsubst1, Ty.dsubst_comp]
    have hΦ : FaceEntails (ψ0 :: Φ.dshift.dshift) (Φ.dshift.dshift.dsubst (DSub.comp DSub.wk1 (DSub.single .zero))) := by
      have heq : Φ.dshift.dshift.dsubst (DSub.comp DSub.wk1 (DSub.single .zero)) = Φ.dshift.dshift := by
        rw [faceCtx_dshift_eq, faceCtx_dshift_eq, FaceCtx.dsubst_comp, FaceCtx.dsubst_comp, FaceCtx.dsubst_comp]
        congr 1
      rw [heq]; exact FaceEntails.tail _ _
    have hσ : DSubEq (ψ0 :: Φ.dshift.dshift) (DSub.comp DSub.wk1 (DSub.single .zero)) DSub.swap01 := fun i =>
      Fin.cases (.symm (.head _ _)) (fun j => Fin.cases (.refl _) (fun _ => .refl _) j) i
    have h := hA.dsubst_cong hΦ hσ
    have hctx : Γ.dshift.dshift.dsubst (DSub.comp DSub.wk1 (DSub.single .zero)) = Γ.dshift.dshift := by
      have hc : DSub.comp (DSub.comp DSub.wk1 (DSub.single .zero)) (DSub.comp DSub.shift (DSub.shift (d := d))) =
          DSub.comp DSub.shift DSub.shift := by funext i; rfl
      simp only [Ctx.dshift, Ctx.dsubst_comp, hc]
    rw [hctx] at h; exact h
  have hA1eq : TyEq S (ψ1 :: Φ.dshift.dshift) Γ.dshift.dshift
      ((A.dsubst1 .one).dsubst DSub.wk1) (A.dsubst DSub.swap01) := by
    rw [Ty.dsubst1, Ty.dsubst_comp]
    have hΦ : FaceEntails (ψ1 :: Φ.dshift.dshift) (Φ.dshift.dshift.dsubst (DSub.comp DSub.wk1 (DSub.single .one))) := by
      have heq : Φ.dshift.dshift.dsubst (DSub.comp DSub.wk1 (DSub.single .one)) = Φ.dshift.dshift := by
        rw [faceCtx_dshift_eq, faceCtx_dshift_eq, FaceCtx.dsubst_comp, FaceCtx.dsubst_comp, FaceCtx.dsubst_comp]
        congr 1
      rw [heq]; exact FaceEntails.tail _ _
    have hσ : DSubEq (ψ1 :: Φ.dshift.dshift) (DSub.comp DSub.wk1 (DSub.single .one)) DSub.swap01 := fun i =>
      Fin.cases (.symm (.head _ _)) (fun j => Fin.cases (.refl _) (fun _ => .refl _) j) i
    have h := hA.dsubst_cong hΦ hσ
    have hctx : Γ.dshift.dshift.dsubst (DSub.comp DSub.wk1 (DSub.single .one)) = Γ.dshift.dshift := by
      have hc : DSub.comp (DSub.comp DSub.wk1 (DSub.single .one)) (DSub.comp DSub.shift (DSub.shift (d := d))) =
          DSub.comp DSub.shift DSub.shift := by funext i; rfl
      simp only [Ctx.dshift, Ctx.dsubst_comp, hc]
    rw [hctx] at h; exact h
  have ha0wk : HasType S (ψ0 :: Φ.dshift.dshift) Γ.dshift.dshift (a0.dsubst DSub.wk1) (A.dsubst DSub.swap01) := by
    have h := ha0.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h
    exact .conv (h.faceCons _) hA0eq
  have ha1wk : HasType S (ψ1 :: Φ.dshift.dshift) Γ.dshift.dshift (a1.dsubst DSub.wk1) (A.dsubst DSub.swap01) := by
    have h := ha1.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h
    exact .conv (h.faceCons _) hA1eq
  have hov01 : TmEq S (ψ0 :: ψ1 :: Φ.dshift.dshift) Γ.dshift.dshift
      (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) (A.dsubst DSub.swap01) := by
    have hbot : CofEntails (ψ0 :: ψ1 :: Φ.dshift.dshift) .cbot :=
      CofEntails.trans (.symm (.head _ _)) (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    exact .absurd hbot (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (ha1wk.faceCons _)
  let inner : Tm (d + 2) n := .split ψ0 (a0.dsubst DSub.wk1) ψ1 (a1.dsubst DSub.wk1)
  have hInner : HasType S (ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift inner (A.dsubst DSub.swap01) :=
    .split (.head _ _) (hAsw.faceCons _)
      (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hov01.faceWeaken fun _ h => by
        cases h with
        | head => exact .head _
        | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
  have htWk : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (t.dsubst DSub.wk1) ((Ty.pathP A a0 a1).dsubst DSub.wk1) := by
    have h := ht.dsubst DSub.wk1; rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift] at h; exact h
  have htPapp : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (.papp (t.dsubst DSub.wk1) (.var 1)) (A.dsubst DSub.swap01) := by
    have h := HasType.papp htWk (.var 1)
    rw [Ty.dsubst1, Ty.dsubst_comp, dsub_single_var1_lift_wk1] at h
    exact h
  have hovOuter : TmEq S (φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
      (.papp (t.dsubst DSub.wk1) (.var 1)) inner (A.dsubst DSub.swap01) := by
    have h1 := htPapp.faceWeaken (Ψ := φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) (fun _ h => by
      cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
    have h2 := hInner.faceCons φ.dshift.dshift
    refine .split (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) h1 h2 ?_ ?_
    · -- Under `ψ0`
      have hInner0 : TmEq S (ψ0 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
          inner (a0.dsubst DSub.wk1) (A.dsubst DSub.swap01) :=
        .split_l (.head _ _) (hAsw.faceWeaken fun _ h => .tail _ (.tail _ (.tail _ h)))
          (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ (.tail _ ht))))
          (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ (.tail _ ht))))
          (hov01.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ ht)))))
      have htWk' := htWk.faceWeaken (Ψ := ψ0 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) (fun _ h => by
        cases h with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
      have hp0 : TmEq S (ψ0 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
          (.papp (t.dsubst DSub.wk1) (.var 1)) (.papp (t.dsubst DSub.wk1) .zero)
          ((A.dsubst (DSub.lift DSub.wk1)).dsubst1 (.var 1)) :=
        TmEq.papp_cong (.refl htWk') (.head _ _)
      have hz := TmEq.papp_zero htWk'
      have hty_eq : (A.dsubst (DSub.lift DSub.wk1)).dsubst1 (.var 1) = A.dsubst DSub.swap01 := by
        rw [Ty.dsubst1, Ty.dsubst_comp, dsub_single_var1_lift_wk1]
      have hty_z : (A.dsubst (DSub.lift DSub.wk1)).dsubst1 .zero = (A.dsubst1 .zero).dsubst DSub.wk1 := by
        rw [Ty.dsubst1_dsubst]; rfl
      rw [hty_eq] at hp0
      rw [hty_z] at hz
      have hA0eq' := hA0eq.faceWeaken (Ψ := ψ0 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) (fun _ h => by
        cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
      have hpz : TmEq S (ψ0 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
          (.papp (t.dsubst DSub.wk1) (.var 1)) (a0.dsubst DSub.wk1) (A.dsubst DSub.swap01) :=
        .trans hp0 (.conv hz hA0eq')
      exact .trans hpz hInner0.sym
    · -- Under `ψ1`
      have hInner1 : TmEq S (ψ1 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
          inner (a1.dsubst DSub.wk1) (A.dsubst DSub.swap01) :=
        .split_r (.head _ _) (hAsw.faceWeaken fun _ h => .tail _ (.tail _ (.tail _ h)))
          (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ (.tail _ ht))))
          (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ (.tail _ ht))))
          (hov01.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ ht)))))
      have htWk' := htWk.faceWeaken (Ψ := ψ1 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) (fun _ h => by
        cases h with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
      have hp1 : TmEq S (ψ1 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
          (.papp (t.dsubst DSub.wk1) (.var 1)) (.papp (t.dsubst DSub.wk1) .one)
          ((A.dsubst (DSub.lift DSub.wk1)).dsubst1 (.var 1)) :=
        TmEq.papp_cong (.refl htWk') (.head _ _)
      have ho := TmEq.papp_one htWk'
      have hty_eq : (A.dsubst (DSub.lift DSub.wk1)).dsubst1 (.var 1) = A.dsubst DSub.swap01 := by
        rw [Ty.dsubst1, Ty.dsubst_comp, dsub_single_var1_lift_wk1]
      have hty_o : (A.dsubst (DSub.lift DSub.wk1)).dsubst1 .one = (A.dsubst1 .one).dsubst DSub.wk1 := by
        rw [Ty.dsubst1_dsubst]; rfl
      rw [hty_eq] at hp1
      rw [hty_o] at ho
      have hA1eq' := hA1eq.faceWeaken (Ψ := ψ1 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) (fun _ h => by
        cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
      have hpo : TmEq S (ψ1 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
          (.papp (t.dsubst DSub.wk1) (.var 1)) (a1.dsubst DSub.wk1) (A.dsubst DSub.swap01) :=
        .trans hp1 (.conv ho hA1eq')
      exact .trans hpo hInner1.sym
  let tube : Tm (d + 2) n := .split φ.dshift.dshift (.papp (t.dsubst DSub.wk1) (.var 1)) ψ01 inner
  have hTube : HasType S (φ_ext.dshift :: Φ.dshift.dshift) Γ.dshift.dshift tube (A.dsubst DSub.swap01) :=
    .split (.head _ _) (hAsw.faceCons _)
      (htPapp.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hInner.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hovOuter.faceWeaken fun _ h => by
        cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
  -- Cap typing
  have hCapTyEq : ((A.dsubst (DSub.lift (DSub.single r))).dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) =
      (A.dsubst DSub.swap01).dsubst1 r.dshift := by
    simp only [Ty.dsubst1, Ty.dsubst_comp, dsub_single_rshift_swap01]
  have hCap : HasType S Φ.dshift Γ.dshift (.papp b.dshift (.var 0)) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
    have hb' := hb.dshift
    have hp := HasType.papp hb' (.var 0)
    rw [hCapTyEq] at hp
    exact hp
  -- Cap compatibility under `φ_ext :: Φ.dshift`
  have hTubeAtR : HasType S (φ_ext :: Φ.dshift) Γ.dshift (tube.dsubst1 r.dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) :=
    hTube.dsubst1_face r.dshift
  have hCompat : TmEq S (φ_ext :: Φ.dshift) Γ.dshift (tube.dsubst1 r.dshift) (.papp b.dshift (.var 0))
      ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
    have hT0 := hTubeAtR
    have hC0 := hCap.faceCons φ_ext
    refine .split (.head _ _) hT0 hC0 ?_ ?_
    · -- Under `φ.dshift`
      have hTubeL : TmEq S (φ.dshift :: φ_ext :: Φ.dshift) Γ.dshift (tube.dsubst1 r.dshift)
          (.papp (t.dsubst1 r).dshift (.var 0)) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
        have h := (TmEq.split_l (.head Φ.dshift.dshift φ.dshift.dshift) (hAsw.faceCons _)
          (htPapp.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
          (hInner.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
          (hovOuter.faceWeaken fun _ h => by
            cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r.dshift
        have hrhs : (Tm.papp (t.dsubst DSub.wk1) (.var 1)).dsubst1 r.dshift = .papp (t.dsubst1 r).dshift (.var 0) := by
          simp only [Tm.dsubst1, Tm.dsubst, Dim.subst_var]
          congr 1; exact tm_single_dshift_wk1 t r
        rw [hrhs] at h
        exact h.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)
      have hcap' := (TmEq.papp_cong hcap.dshift (.refl (.var 0))).faceWeaken
        (Ψ := φ.dshift :: φ_ext :: Φ.dshift) (fun _ hx => by
          cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      rw [hCapTyEq] at hcap'
      exact .trans hTubeL hcap'
    · -- Under `var 0 = 0 ∨ var 0 = 1`
      have hTubeR : TmEq S (ξ01 :: φ_ext :: Φ.dshift) Γ.dshift (tube.dsubst1 r.dshift)
          (inner.dsubst1 r.dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
        have h := (TmEq.split_r (.head Φ.dshift.dshift ξ01.dshift) (hAsw.faceCons _)
          (htPapp.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
          (hInner.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
          (hovOuter.faceWeaken fun _ h => by
            cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r.dshift
        exact h.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)
      refine .split (.head _ _) (hT0.faceCons _) (hC0.faceCons _) ?_ ?_
      · -- Under `var 0 = 0`
        have hIn0 : TmEq S (ξ0 :: ξ01 :: φ_ext :: Φ.dshift) Γ.dshift (inner.dsubst1 r.dshift)
            ((a0.dsubst1 r).dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
          have h := (TmEq.split_l (.head Φ.dshift.dshift ξ0.dshift) (hAsw.faceCons _)
            (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
            (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
            (hov01.faceWeaken fun _ h => by
              cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r.dshift
          rw [tm_single_dshift_wk1] at h
          exact h.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
        have hb' := hb.dshift.faceWeaken (Ψ := ξ0 :: ξ01 :: φ_ext :: Φ.dshift) (fun _ hx => .tail _ (.tail _ (.tail _ hx)))
        have hp0 := TmEq.papp_cong (.refl hb') (.head _ _)
        have hz := TmEq.papp_zero hb'
        have hty0 : ((A.dsubst (DSub.lift (DSub.single r))).dsubst (DSub.lift DSub.shift)).dsubst1 .zero =
            ((A.dsubst1 .zero).dsubst1 r).dshift := by
          simp only [Ty.dsubst1, Ty.dsubst_comp, Ty.dshift]
          congr 1; funext i; refine Fin.cases rfl (fun j => ?_) i
          refine Fin.cases ?_ (fun _ => rfl) j
          change (r.dshift.subst (DSub.lift DSub.shift)).subst (DSub.single .zero) = r.dshift
          rw [Dim.subst_comp, Dim.subst_comp]; congr 1
        rw [hCapTyEq] at hp0
        have hA0r : TyEq S (ξ0 :: ξ01 :: φ_ext :: Φ.dshift) Γ.dshift
            (((A.dsubst1 .zero).dsubst1 r).dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
          have h := hA0eq.dsubst (DSub.single r.dshift)
          have hΦ1 : FaceCtx.dsubst (DSub.single r.dshift) (ψ0 :: Φ.dshift.dshift) = ξ0 :: Φ.dshift := by
            change (ξ0.dshift.dsubst1 r.dshift) :: (Φ.dshift.dshift.dsubst (DSub.single r.dshift)) = _
            rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift]
          have hΓ1 : Γ.dshift.dshift.dsubst (DSub.single r.dshift) = Γ.dshift := by
            simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
          rw [hΦ1, hΓ1] at h
          change TyEq S (ξ0 :: Φ.dshift) Γ.dshift (((A.dsubst1 .zero).dsubst DSub.wk1).dsubst1 r.dshift)
            ((A.dsubst DSub.swap01).dsubst1 r.dshift) at h
          rw [ty_single_dshift_wk1] at h
          exact h.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
        rw [hty0] at hz
        have hbz : TmEq S (ξ0 :: ξ01 :: φ_ext :: Φ.dshift) Γ.dshift
            (.papp b.dshift (.var 0)) ((a0.dsubst1 r).dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) :=
          .trans hp0 (.conv hz hA0r)
        exact .trans (hTubeR.faceCons _) (.trans hIn0 hbz.sym)
      · -- Under `var 0 = 1`
        have hIn1 : TmEq S (ξ1 :: ξ01 :: φ_ext :: Φ.dshift) Γ.dshift (inner.dsubst1 r.dshift)
            ((a1.dsubst1 r).dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
          have h := (TmEq.split_r (.head Φ.dshift.dshift ξ1.dshift) (hAsw.faceCons _)
            (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
            (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
            (hov01.faceWeaken fun _ h => by
              cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r.dshift
          rw [tm_single_dshift_wk1] at h
          exact h.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
        have hb' := hb.dshift.faceWeaken (Ψ := ξ1 :: ξ01 :: φ_ext :: Φ.dshift) (fun _ hx => .tail _ (.tail _ (.tail _ hx)))
        have hp1 := TmEq.papp_cong (.refl hb') (.head _ _)
        have ho := TmEq.papp_one hb'
        have hty1 : ((A.dsubst (DSub.lift (DSub.single r))).dsubst (DSub.lift DSub.shift)).dsubst1 .one =
            ((A.dsubst1 .one).dsubst1 r).dshift := by
          simp only [Ty.dsubst1, Ty.dsubst_comp, Ty.dshift]
          congr 1; funext i; refine Fin.cases rfl (fun j => ?_) i
          refine Fin.cases ?_ (fun _ => rfl) j
          change (r.dshift.subst (DSub.lift DSub.shift)).subst (DSub.single .one) = r.dshift
          rw [Dim.subst_comp, Dim.subst_comp]; congr 1
        rw [hCapTyEq] at hp1
        have hA1r : TyEq S (ξ1 :: ξ01 :: φ_ext :: Φ.dshift) Γ.dshift
            (((A.dsubst1 .one).dsubst1 r).dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
          have h := hA1eq.dsubst (DSub.single r.dshift)
          have hΦ1 : FaceCtx.dsubst (DSub.single r.dshift) (ψ1 :: Φ.dshift.dshift) = ξ1 :: Φ.dshift := by
            change (ξ1.dshift.dsubst1 r.dshift) :: (Φ.dshift.dshift.dsubst (DSub.single r.dshift)) = _
            rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift]
          have hΓ1 : Γ.dshift.dshift.dsubst (DSub.single r.dshift) = Γ.dshift := by
            simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
          rw [hΦ1, hΓ1] at h
          change TyEq S (ξ1 :: Φ.dshift) Γ.dshift (((A.dsubst1 .one).dsubst DSub.wk1).dsubst1 r.dshift)
            ((A.dsubst DSub.swap01).dsubst1 r.dshift) at h
          rw [ty_single_dshift_wk1] at h
          exact h.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
        rw [hty1] at ho
        have hbo : TmEq S (ξ1 :: ξ01 :: φ_ext :: Φ.dshift) Γ.dshift
            (.papp b.dshift (.var 0)) ((a1.dsubst1 r).dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) :=
          .trans hp1 (.conv ho hA1r)
        exact .trans (hTubeR.faceCons _) (.trans hIn1 hbo.sym)
  -- Assemble the `com` body inside `plam`
  have hBody : HasType S Φ.dshift Γ.dshift
      (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0)))
      ((A.dsubst DSub.swap01).dsubst1 r'.dshift) :=
    .com hAsw hTube hCap hCompat
  have hBodyTy : (A.dsubst DSub.swap01).dsubst1 r'.dshift = A.dsubst (DSub.lift (DSub.single r')) := by
    rw [Ty.dsubst1, Ty.dsubst_comp]
    congr 1; funext i; refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun _ => rfl) j
  have hA_r' : TyWf S Φ.dshift Γ.dshift (A.dsubst (DSub.lift (DSub.single r'))) := by
    rw [← hBodyTy]; exact hAsw.dsubst1 r'.dshift
  rw [hBodyTy] at hBody
  -- Endpoints of `plam` at `0` and `1`: prove under `ξ0`/`ξ1 :: Φ.dshift`, then instantiate `0`/`1`
  have hFaceCut0 : ∀ (ξ : Cof (d + 1)) (r0 : Dim d),
      CofEntails Φ (ξ.dsubst1 r0) → FaceEntails Φ (FaceCtx.dsubst (DSub.single r0) (ξ :: Φ.dshift)) := by
    intro ξ r0 hξ
    have heq : FaceCtx.dsubst (DSub.single r0) (ξ :: Φ.dshift) = (ξ.dsubst1 r0) :: Φ := by
      change (ξ.dsubst1 r0) :: (Φ.dshift.dsubst (DSub.single r0)) = _
      rw [faceCtx_dsubst1_dshift]
    rw [heq]
    intro χ hmem
    cases hmem with
    | head => exact hξ
    | tail _ hm => exact .hyp hm
  have hEnd0 : TmEq S Φ Γ
      ((Tm.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0))).dsubst1 .zero)
      (a0.dsubst1 r') ((A.dsubst (DSub.lift (DSub.single r'))).dsubst1 .zero) := by
    have hCom0 : TmEq S (ξ0 :: Φ.dshift) Γ.dshift
        (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0)))
        (tube.dsubst1 r'.dshift) ((A.dsubst DSub.swap01).dsubst1 r'.dshift) :=
      .com_face (.or_r (.or_l (.head Φ.dshift ξ0)))
        (hAsw.faceCut (FaceEntails.tail _ _).lift)
        (hTube.faceCut (FaceEntails.tail _ _).lift.cons)
        (hCap.faceCons ξ0)
        (hCompat.faceCut (FaceEntails.tail _ _).cons)
    have hTubeR0 : TmEq S (ξ0 :: Φ.dshift) Γ.dshift (tube.dsubst1 r'.dshift) (inner.dsubst1 r'.dshift)
        ((A.dsubst DSub.swap01).dsubst1 r'.dshift) :=
      (TmEq.split_r (.or_l (.head Φ.dshift.dshift ξ0.dshift)) (hAsw.faceCons _)
        (htPapp.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hInner.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hovOuter.faceWeaken fun _ h => by
          cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r'.dshift
    have hIn0 : TmEq S (ξ0 :: Φ.dshift) Γ.dshift (inner.dsubst1 r'.dshift) ((a0.dsubst1 r').dshift)
        ((A.dsubst DSub.swap01).dsubst1 r'.dshift) := by
      have h := (TmEq.split_l (.head Φ.dshift.dshift ξ0.dshift) (hAsw.faceCons _)
        (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hov01.faceWeaken fun _ h => by
          cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r'.dshift
      rw [tm_single_dshift_wk1] at h
      exact h
    have hAll : TmEq S (ξ0 :: Φ.dshift) Γ.dshift
        (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0)))
        ((a0.dsubst1 r').dshift) (A.dsubst (DSub.lift (DSub.single r'))) := by
      rw [← hBodyTy]
      exact .trans hCom0 (.trans hTubeR0 hIn0)
    have hInst := (hAll.dsubst (DSub.single .zero)).faceCut (hFaceCut0 ξ0 .zero (.refl .zero))
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Tm.dsubst1_dshift] at hInst
    exact hInst
  have hEnd1 : TmEq S Φ Γ
      ((Tm.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0))).dsubst1 .one)
      (a1.dsubst1 r') ((A.dsubst (DSub.lift (DSub.single r'))).dsubst1 .one) := by
    have hCom1 : TmEq S (ξ1 :: Φ.dshift) Γ.dshift
        (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0)))
        (tube.dsubst1 r'.dshift) ((A.dsubst DSub.swap01).dsubst1 r'.dshift) :=
      .com_face (.or_r (.or_r (.head Φ.dshift ξ1)))
        (hAsw.faceCut (FaceEntails.tail _ _).lift)
        (hTube.faceCut (FaceEntails.tail _ _).lift.cons)
        (hCap.faceCons ξ1)
        (hCompat.faceCut (FaceEntails.tail _ _).cons)
    have hTubeR1 : TmEq S (ξ1 :: Φ.dshift) Γ.dshift (tube.dsubst1 r'.dshift) (inner.dsubst1 r'.dshift)
        ((A.dsubst DSub.swap01).dsubst1 r'.dshift) :=
      (TmEq.split_r (.or_r (.head Φ.dshift.dshift ξ1.dshift)) (hAsw.faceCons _)
        (htPapp.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hInner.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hovOuter.faceWeaken fun _ h => by
          cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r'.dshift
    have hIn1 : TmEq S (ξ1 :: Φ.dshift) Γ.dshift (inner.dsubst1 r'.dshift) ((a1.dsubst1 r').dshift)
        ((A.dsubst DSub.swap01).dsubst1 r'.dshift) := by
      have h := (TmEq.split_r (.head Φ.dshift.dshift ξ1.dshift) (hAsw.faceCons _)
        (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hov01.faceWeaken fun _ h => by
          cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r'.dshift
      rw [tm_single_dshift_wk1] at h
      exact h
    have hAll : TmEq S (ξ1 :: Φ.dshift) Γ.dshift
        (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0)))
        ((a1.dsubst1 r').dshift) (A.dsubst (DSub.lift (DSub.single r'))) := by
      rw [← hBodyTy]
      exact .trans hCom1 (.trans hTubeR1 hIn1)
    have hInst := (hAll.dsubst (DSub.single .one)).faceCut (hFaceCut0 ξ1 .one (.refl .one))
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Tm.dsubst1_dshift] at hInst
    exact hInst
  exact .plam hA_r' hBody hEnd0 hEnd1

/-! ## 4b. Full Presupposition (`SigWf S → ...`) -/


private theorem CofEq.dshift {d : Nat} {Φ : FaceCtx d} {φ ψ : Cof d}
    (h : CofEq Φ φ ψ) : CofEq Φ.dshift φ.dshift ψ.dshift := by
  rw [faceCtx_dshift_eq]; exact h.dsubst DSub.shift

private theorem faceEntails_of_entails {d : Nat} {Φ : FaceCtx d} {φ : Cof d}
    (h : CofEntails Φ φ) : FaceEntails Φ (φ :: Φ) := by
  intro χ hm
  cases hm with
  | head => exact h
  | tail _ h' => exact .hyp h'

private theorem faceEntails_cons_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ₁ φ₂ : Cof d}
    (h : CofEq Φ φ₁ φ₂) : FaceEntails (φ₂ :: Φ) (φ₁ :: Φ) := by
  intro χ hm
  cases hm with
  | head => exact h.2
  | tail _ h' => exact .hyp (List.mem_cons_of_mem _ h')

private theorem faceEntails_cons2_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ₁ φ₂ ψ₁ ψ₂ : Cof d}
    (hφ : CofEq Φ φ₁ φ₂) (hψ : CofEq Φ ψ₁ ψ₂) : FaceEntails (φ₂ :: ψ₂ :: Φ) (φ₁ :: ψ₁ :: Φ) := by
  intro χ hm
  cases hm with
  | head =>
      exact hφ.2.weaken fun _ hx => by
        cases hx with
        | head => exact .head _
        | tail _ ht => exact .tail _ (.tail _ ht)
  | tail _ hm2 =>
      cases hm2 with
      | head => exact hψ.2.weaken fun _ hx => .tail _ hx
      | tail _ ht => exact .hyp (.tail _ (.tail _ ht))

private theorem cofEntails_or_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ₁ φ₂ ψ₁ ψ₂ : Cof d}
    (hcov : CofEntails Φ (.cor φ₁ ψ₁)) (hφ : CofEq Φ φ₁ φ₂) (hψ : CofEq Φ ψ₁ ψ₂) :
    CofEntails Φ (.cor φ₂ ψ₂) :=
  .or_elim (.or_l hφ.1) (.or_r hψ.1) hcov

private theorem TyWf.inv_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.pi A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .pi hA hB => ⟨hA, hB⟩

private theorem TyWf.inv_sigma {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.sigma A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .sigma hA hB => ⟨hA, hB⟩

private theorem TyWf.inv_sum {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} :
    TyWf S Φ Γ (.sum A B) → TyWf S Φ Γ A ∧ TyWf S Φ Γ B
  | .sum hA hB => ⟨hA, hB⟩

private theorem TyWf.inv_pathP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
    TyWf S Φ Γ (.pathP A a0 a1) →
      TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ Γ a0 (A.dsubst1 .zero) ∧ HasType S Φ Γ a1 (A.dsubst1 .one)
  | .pathP hA h0 h1 => ⟨hA, h0, h1⟩

theorem TyWf.inv_el {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} :
    TyWf S Φ Γ (.el a) → ∃ l, HasType S Φ Γ a (.u l)
  | .el ha => ⟨_, ha⟩

theorem TyWf.inv_glue {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {T B : Ty d n} {e : Tm d n} :
    TyWf S Φ Γ (.glue φ T e B) →
      TyWf S (φ :: Φ) Γ T ∧ TyWf S Φ Γ B ∧ HasType S (φ :: Φ) Γ e (equivTy T B)
  | .glue hT hB he => ⟨hT, hB, he⟩

theorem TyWf.inv_list {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
    TyWf S Φ Γ (.list A) → TyWf S Φ Γ A
  | .list hA => hA

theorem TyWf.inv_susp {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
    TyWf S Φ Γ (.susp A) → TyWf S Φ Γ A
  | .susp hA => hA

theorem TyWf.inv_trunc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
    TyWf S Φ Γ (.trunc A) → TyWf S Φ Γ A
  | .trunc hA => hA

/-! ### `F3` Helper Typing: `hfiber`, `isContr`, `isEquivTy`, `equivTy`, `idEquiv`, `comGlueReduct`, `comUReduct` -/

private theorem ty_tshift_tren_lift_shift {d n : Nat} (A : Ty d n) :
    A.tshift.tren (TRen.lift TRen.shift) = A.tshift.tshift := by
  rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tren_comp]; rfl

private theorem tm_tshift_tren_lift_shift {d n : Nat} (t : Tm d n) :
    t.tshift.tren (TRen.lift TRen.shift) = t.tshift.tshift := by
  rw [Tm.tshift, Tm.tshift, Tm.tren_comp, Tm.tren_comp]; rfl

private theorem ty_tshift_tsubst1 {d n : Nat} (A : Ty d n) (u : Tm d n) :
    A.tshift.tsubst1 u = A := by
  rw [Ty.tshift, Ty.tsubst1, Ty.tsubst_tren]; exact Ty.tsubst_id A

private theorem tm_tshift_tsubst1 {d n : Nat} (t u : Tm d n) :
    t.tshift.tsubst1 u = t := by
  rw [Tm.tshift, Tm.tsubst1, Tm.tsubst_tren]; exact Tm.tsubst_id t

private theorem ty_tshift_lift_tsubst1_var0 {d n : Nat} (B : Ty d (n + 1)) :
    (B.tren (TRen.lift TRen.shift)).tsubst1 (.var 0) = B := by
  rw [Ty.tsubst1, Ty.tsubst_tren]
  have h : (fun x : Fin (n + 1) => TSub.single (d := d) (Tm.var 0) (TRen.lift TRen.shift x)) = TSub.id := by
    funext x; refine Fin.cases rfl (fun _ => rfl) x
  rw [h, Ty.tsubst_id]

private theorem ty_dshift_lift_dsubst1_var0 {d n : Nat} (A : Ty (d + 1) n) :
    (A.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = A := by
  rw [Ty.dsubst1, Ty.dsubst_comp]
  have h : DSub.comp (DSub.single (d := d + 1) (.var 0)) (DSub.lift DSub.shift) = DSub.id := by
    funext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [h, Ty.dsubst_id]

private theorem ty_tshift_tsubst_single {d n : Nat} (A : Ty d n) (u : Tm d n) :
    A.tshift.tsubst (TSub.single u) = A := ty_tshift_tsubst1 A u

private theorem tm_tshift_tsubst_single {d n : Nat} (t u : Tm d n) :
    t.tshift.tsubst (TSub.single u) = t := tm_tshift_tsubst1 t u

private theorem ty_dshift_tshift {d n : Nat} (A : Ty d n) :
    A.dshift.tshift = A.tshift.dshift :=
  (Ty.dsubst_tren_comm DSub.shift TRen.shift A).symm

private theorem tm_dshift_tshift {d n : Nat} (t : Tm d n) :
    t.dshift.tshift = t.tshift.dshift :=
  (Tm.dsubst_tren_comm DSub.shift TRen.shift t).symm

private theorem tsub_dshift_single {d n : Nat} (u : Tm d n) :
    TSub.dshift (TSub.single u) = TSub.single u.dshift := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

private theorem tsub_dshift_lift_single {d n : Nat} (u : Tm d n) :
    TSub.dshift (TSub.lift (TSub.single u)) = TSub.lift (TSub.single u.dshift) := by
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases ?_ (fun _ => rfl) y
  exact (tm_dshift_tshift u).symm

theorem hfiber_tyWf {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {f b : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (hf : HasType S Φ Γ f (.pi A B.tshift)) (hb : HasType S Φ Γ b B) :
    TyWf S Φ Γ (hfiber A B f b) := by
  have hΓ := hA.ctxWf
  have hf1 : HasType S Φ (.snoc Γ A) f.tshift (.pi A.tshift (B.tshift.tren (TRen.lift TRen.shift))) :=
    hf.tshift hΓ hA
  have happ : HasType S Φ (.snoc Γ A) (.app f.tshift (.var 0)) B.tshift := by
    have h := HasType.app hf1 (.var (.snoc hΓ hA) 0)
    rw [ty_tshift_tren_lift_shift, ty_tshift_tsubst1] at h
    exact h
  have hBdt : TyWf S Φ.dshift (Ctx.snoc Γ A).dshift B.dshift.tshift := by
    rw [ty_dshift_tshift]; exact (TyWf.tshift hΓ hA hB).dshift
  have hBdt_eq : ∀ r : Dim d, B.dshift.tshift.dsubst1 r = B.tshift := fun r => by
    rw [ty_dshift_tshift, Ty.dsubst1_dshift]
  exact .sigma hA (.pathP hBdt (by rw [hBdt_eq]; exact happ) (by rw [hBdt_eq]; exact hb.tshift hΓ hA))

theorem isContr_tyWf {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (hA : TyWf S Φ Γ A) : TyWf S Φ Γ (isContr A) := by
  have hΓ := hA.ctxWf
  have hΓ1 : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  have hA1 : TyWf S Φ (.snoc Γ A) A.tshift := TyWf.tshift hΓ hA hA
  have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A) A.tshift) := .snoc hΓ1 hA1
  have hA2 : TyWf S Φ (.snoc (.snoc Γ A) A.tshift) A.tshift.tshift := TyWf.tshift hΓ1 hA1 hA1
  have hAdtt : TyWf S Φ.dshift (Ctx.snoc (.snoc Γ A) A.tshift).dshift A.dshift.tshift.tshift := by
    rw [ty_dshift_tshift, ty_dshift_tshift]; exact hA2.dshift
  have hAdtt_eq : ∀ r : Dim d, A.dshift.tshift.tshift.dsubst1 r = A.tshift.tshift := fun r => by
    rw [ty_dshift_tshift, ty_dshift_tshift, Ty.dsubst1_dshift]
  exact .sigma hA (.pi hA1 (.pathP hAdtt (by rw [hAdtt_eq]; exact .var hΓ2 1) (by rw [hAdtt_eq]; exact .var hΓ2 0)))

theorem isEquivTy_tyWf {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {f : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) (hf : HasType S Φ Γ f (.pi A B.tshift)) :
    TyWf S Φ Γ (isEquivTy A B f) := by
  have hΓ := hA.ctxWf
  have hf1 : HasType S Φ (.snoc Γ B) f.tshift (.pi A.tshift B.tshift.tshift) := by
    have h := hf.tshift hΓ hB
    change HasType S Φ (.snoc Γ B) f.tshift (.pi A.tshift (B.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h
    exact h
  exact .pi hB (isContr_tyWf (hfiber_tyWf (TyWf.tshift hΓ hB hA) (TyWf.tshift hΓ hB hB) hf1 (.var (.snoc hΓ hB) 0)))

theorem equivTy_tyWf {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) : TyWf S Φ Γ (equivTy A B) := by
  have hΓ := hA.ctxWf
  have hFun : TyWf S Φ Γ (.pi A B.tshift) := .pi hA (TyWf.tshift hΓ hA hB)
  have hv : HasType S Φ (.snoc Γ (.pi A B.tshift)) (.var 0) (.pi A.tshift B.tshift.tshift) := by
    have h := HasType.var (.snoc hΓ hFun) 0
    change HasType S Φ _ (.var 0) (.pi A.tshift (B.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h
    exact h
  exact .sigma hFun (isEquivTy_tyWf (TyWf.tshift hΓ hFun hA) (TyWf.tshift hΓ hFun hB) hv)

theorem hfiber_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 B1 B2 : Ty d n} {f1 f2 b1 b2 : Tm d n}
    (hA1 : TyWf S Φ Γ A1) (hA : TyEq S Φ Γ A1 A2) (hB : TyEq S Φ Γ B1 B2)
    (hf : TmEq S Φ Γ f1 f2 (.pi A1 B1.tshift)) (hb : TmEq S Φ Γ b1 b2 B1) :
    TyEq S Φ Γ (hfiber A1 B1 f1 b1) (hfiber A2 B2 f2 b2) := by
  have hΓ := hA1.ctxWf
  have hf1 := hf.tshift hΓ hA1
  have happ : TmEq S Φ (.snoc Γ A1) (.app f1.tshift (.var 0)) (.app f2.tshift (.var 0)) B1.tshift := by
    have h := TmEq.app_cong hf1 (.refl (.var (.snoc hΓ hA1) 0))
    rw [ty_tshift_tren_lift_shift, ty_tshift_tsubst1] at h
    exact h
  have hBdt : TyEq S Φ.dshift (Ctx.snoc Γ A1).dshift B1.dshift.tshift B2.dshift.tshift := by
    rw [ty_dshift_tshift, ty_dshift_tshift]; exact (hB.tshift hΓ hA1).dshift
  have hBdt_eq : ∀ r : Dim d, B1.dshift.tshift.dsubst1 r = B1.tshift := fun r => by
    rw [ty_dshift_tshift, Ty.dsubst1_dshift]
  exact .sigma hA1 hA (.pathP hBdt (by rw [hBdt_eq]; exact happ) (by rw [hBdt_eq]; exact hb.tshift hΓ hA1))

theorem isContr_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A1 A2 : Ty d n}
    (hA1 : TyWf S Φ Γ A1) (hA : TyEq S Φ Γ A1 A2) :
    TyEq S Φ Γ (isContr A1) (isContr A2) := by
  have hΓ := hA1.ctxWf
  have hΓ1 := CtxWf.snoc hΓ hA1
  have hA1' := TyWf.tshift hΓ hA1 hA1
  have hΓ2 := CtxWf.snoc hΓ1 hA1'
  have hAdtt : TyEq S Φ.dshift (Ctx.snoc (.snoc Γ A1) A1.tshift).dshift A1.dshift.tshift.tshift A2.dshift.tshift.tshift := by
    rw [ty_dshift_tshift, ty_dshift_tshift, ty_dshift_tshift, ty_dshift_tshift]
    exact ((hA.tshift hΓ hA1).tshift hΓ1 hA1').dshift
  have hAdtt_eq : ∀ r : Dim d, A1.dshift.tshift.tshift.dsubst1 r = A1.tshift.tshift := fun r => by
    rw [ty_dshift_tshift, ty_dshift_tshift, Ty.dsubst1_dshift]
  exact .sigma hA1 hA (.pi hA1' (hA.tshift hΓ hA1)
    (.pathP hAdtt (by rw [hAdtt_eq]; exact .refl (.var hΓ2 1)) (by rw [hAdtt_eq]; exact .refl (.var hΓ2 0))))

theorem isEquivTy_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 B1 B2 : Ty d n} {f1 f2 : Tm d n}
    (hA1 : TyWf S Φ Γ A1) (hB1 : TyWf S Φ Γ B1)
    (hA : TyEq S Φ Γ A1 A2) (hB : TyEq S Φ Γ B1 B2)
    (hf1 : HasType S Φ Γ f1 (.pi A1 B1.tshift))
    (hf : TmEq S Φ Γ f1 f2 (.pi A1 B1.tshift)) :
    TyEq S Φ Γ (isEquivTy A1 B1 f1) (isEquivTy A2 B2 f2) := by
  have hΓ := hA1.ctxWf
  have hfs1 : HasType S Φ (.snoc Γ B1) f1.tshift (.pi A1.tshift B1.tshift.tshift) := by
    have h := hf1.tshift hΓ hB1
    change HasType S Φ _ _ (.pi A1.tshift (B1.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h; exact h
  have hfeq : TmEq S Φ (.snoc Γ B1) f1.tshift f2.tshift (.pi A1.tshift B1.tshift.tshift) := by
    have h := hf.tshift hΓ hB1
    change TmEq S Φ _ _ _ (.pi A1.tshift (B1.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h; exact h
  have hfib1 := hfiber_tyWf (TyWf.tshift hΓ hB1 hA1) (TyWf.tshift hΓ hB1 hB1) hfs1 (.var (.snoc hΓ hB1) 0)
  have hfibEq := hfiber_cong (TyWf.tshift hΓ hB1 hA1) (hA.tshift hΓ hB1) (hB.tshift hΓ hB1) hfeq (.refl (.var (.snoc hΓ hB1) 0))
  exact .pi hB1 hB (isContr_cong hfib1 hfibEq)

theorem equivTy_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 B1 B2 : Ty d n}
    (hA1 : TyWf S Φ Γ A1) (hB1 : TyWf S Φ Γ B1)
    (hA : TyEq S Φ Γ A1 A2) (hB : TyEq S Φ Γ B1 B2) :
    TyEq S Φ Γ (equivTy A1 B1) (equivTy A2 B2) := by
  have hΓ := hA1.ctxWf
  have hFun : TyWf S Φ Γ (.pi A1 B1.tshift) := .pi hA1 (TyWf.tshift hΓ hA1 hB1)
  have hv : HasType S Φ (.snoc Γ (.pi A1 B1.tshift)) (.var 0) (.pi A1.tshift B1.tshift.tshift) := by
    have h := HasType.var (.snoc hΓ hFun) 0
    change HasType S Φ _ _ (.pi A1.tshift (B1.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h; exact h
  exact .sigma hFun (.pi hA1 hA (hB.tshift hΓ hA1))
    (isEquivTy_cong (TyWf.tshift hΓ hFun hA1) (TyWf.tshift hΓ hFun hB1)
      (hA.tshift hΓ hFun) (hB.tshift hΓ hFun) hv (.refl hv))

-- Projection helpers for `equivTy`, `isEquivTy`, `isContr`, `hfiber`
private theorem equivTy_snd {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {e : Tm d n} (he : HasType S Φ Γ e (equivTy A B)) :
    HasType S Φ Γ (.snd e) (isEquivTy A B (.fst e)) := by
  have h := HasType.snd he
  rw [Ty.tsubst1, isEquivTy_tsubst, ty_tshift_tsubst_single, ty_tshift_tsubst_single] at h
  exact h

private theorem isEquivTy_app {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {f c b : Tm d n}
    (hc : HasType S Φ Γ c (isEquivTy A B f)) (hb : HasType S Φ Γ b B) :
    HasType S Φ Γ (.app c b) (isContr (hfiber A B f b)) := by
  have h := HasType.app hc hb
  rw [Ty.tsubst1, isContr_tsubst, hfiber_tsubst, ty_tshift_tsubst_single,
    ty_tshift_tsubst_single, tm_tshift_tsubst_single] at h
  exact h

private theorem ty_tshift_lift_tsubst1 {d n : Nat} (A : Ty d n) (u : Tm d n) :
    A.tshift.tshift.tsubst (TSub.lift (TSub.single u)) = A.tshift := by
  rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tsubst_tren]
  have hsub : (fun x : Fin n => TSub.lift (TSub.single u) (TRen.comp TRen.shift TRen.shift x)) = TSub.ofRen TRen.shift := by
    funext x; rfl
  rw [hsub, Ty.tsubst_ofRen]

private theorem hfiber_cod_tsubst1 {d n : Nat} (B : Ty d n) (f b t : Tm d n) :
    (Ty.pathP B.dshift.tshift (.app f.tshift (.var 0)) b.tshift).tsubst1 t =
    .pathP B.dshift (.app f t) b := by
  simp only [Ty.tsubst1, Ty.tsubst, Tm.tsubst, tsub_dshift_single]
  congr 1
  · exact ty_tshift_tsubst1 B.dshift t.dshift
  · congr 1; exact tm_tshift_tsubst1 f t
  · exact tm_tshift_tsubst1 b t

private theorem isContr_app_snd {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {c x : Tm d n}
    (hc : HasType S Φ Γ c (isContr A)) (hx : HasType S Φ Γ x A) :
    HasType S Φ Γ (.app (.snd c) x) (.pathP A.dshift (.fst c) x) := by
  have hs := HasType.snd hc
  have h1 : (Ty.pi A.tshift (.pathP A.dshift.tshift.tshift (.var 1) (.var 0))).tsubst1 (.fst c) =
      .pi A (.pathP A.dshift.tshift (Tm.fst c).tshift (.var 0)) := by
    simp only [Ty.tsubst1, Ty.tsubst, Tm.tsubst, tsub_dshift_lift_single]
    congr 1
    · exact ty_tshift_tsubst1 A (.fst c)
    · congr 1
      exact ty_tshift_lift_tsubst1 A.dshift (Tm.fst c).dshift
  rw [h1] at hs
  have ha := HasType.app hs hx
  have h2 : (Ty.pathP A.dshift.tshift (Tm.fst c).tshift (.var 0)).tsubst1 x =
      .pathP A.dshift (.fst c) x := by
    simp only [Ty.tsubst1, Ty.tsubst, Tm.tsubst, tsub_dshift_single]
    congr 1
    · exact ty_tshift_tsubst1 A.dshift x.dshift
    · exact tm_tshift_tsubst1 (.fst c) x
  rw [h2] at ha
  exact ha

private theorem hfiber_snd {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {f b h : Tm d n}
    (hh : HasType S Φ Γ h (hfiber A B f b)) :
    HasType S Φ Γ (.snd h) (.pathP B.dshift (.app f (.fst h)) b) := by
  have hs := HasType.snd hh
  have h1 : (Ty.pathP B.dshift.tshift (.app f.tshift (.var 0)) b.tshift).tsubst1 (.fst h) =
      .pathP B.dshift (.app f (.fst h)) b := by
    simp only [Ty.tsubst1, Ty.tsubst, Tm.tsubst, tsub_dshift_single]
    congr 1
    · exact ty_tshift_tsubst1 B.dshift (Tm.fst h).dshift
    · congr 1; exact tm_tshift_tsubst1 f (.fst h)
    · exact tm_tshift_tsubst1 b (.fst h)
  rw [h1] at hs
  exact hs

private theorem idEquiv_core {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hA : TyWf S Φ Γ A) (hAB : TyEq S Φ Γ A B) :
    HasType S Φ Γ (idEquiv A) (equivTy A A) ∧
    TmEq S Φ Γ (idEquiv A) (idEquiv B) (equivTy A A) ∧
    TmEq S Φ Γ (.fst (idEquiv A)) (.lam A (.var 0)) (.pi A A.tshift) := by
  have hΓ := hA.ctxWf
  let idFn : Tm d n := .lam A (.var 0)
  let idFnB : Tm d n := .lam B (.var 0)
  have hidFn : HasType S Φ Γ idFn (.pi A A.tshift) := .lam hA (.var (.snoc hΓ hA) 0)
  have hidFnEq : TmEq S Φ Γ idFn idFnB (.pi A A.tshift) := .lam_cong hA hAB (.refl (.var (.snoc hΓ hA) 0))
  have hFun : TyWf S Φ Γ (.pi A A.tshift) := .pi hA (TyWf.tshift hΓ hA hA)
  -- Work in Γ1 = Γ, y : A
  have hΓ1 : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  have hA1 : TyWf S Φ (.snoc Γ A) A.tshift := TyWf.tshift hΓ hA hA
  have hAB1 : TyEq S Φ (.snoc Γ A) A.tshift B.tshift := hAB.tshift hΓ hA
  have hy1 : HasType S Φ (.snoc Γ A) (.var 0) A.tshift := .var hΓ1 0
  have hidFn1 : HasType S Φ (.snoc Γ A) idFn.tshift (.pi A.tshift A.tshift.tshift) := by
    have h := hidFn.tshift hΓ hA
    change HasType S Φ _ _ (.pi A.tshift (A.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h; exact h
  have hidFnEq1 : TmEq S Φ (.snoc Γ A) idFn.tshift idFnB.tshift (.pi A.tshift A.tshift.tshift) := by
    have h := hidFnEq.tshift hΓ hA
    change TmEq S Φ _ _ _ (.pi A.tshift (A.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h; exact h
  let fib : Ty d (n + 1) := hfiber A.tshift A.tshift idFn.tshift (.var 0)
  let fibB : Ty d (n + 1) := hfiber B.tshift B.tshift idFnB.tshift (.var 0)
  have hFib : TyWf S Φ (.snoc Γ A) fib := hfiber_tyWf hA1 hA1 hidFn1 hy1
  have hFibEq : TyEq S Φ (.snoc Γ A) fib fibB := hfiber_cong hA1 hAB1 hAB1 hidFnEq1 (.refl hy1)
  -- Center: (y, <_> y) : fib
  have hCenterPathTy : (Ty.pathP A.tshift.dshift.tshift (.app idFn.tshift.tshift (.var 0)) (.var 1)).tsubst1 (.var 0) =
      .pathP A.tshift.dshift (.app idFn.tshift (.var 0)) (.var 0) := by
    simp only [Ty.tsubst1, Ty.tsubst, Tm.tsubst, tsub_dshift_single]
    congr 1
    · exact ty_tshift_tsubst1 A.tshift.dshift (Tm.var 0).dshift
    · congr 1; exact tm_tshift_tsubst1 idFn.tshift (.var 0)
  have hidBeta1 : TmEq S Φ (.snoc Γ A) (.app idFn.tshift (.var 0)) (.var 0) A.tshift := by
    have h := TmEq.pi_beta hA1 (.var (.snoc hΓ1 hA1) 0) hy1
    change TmEq S Φ _ _ _ (A.tshift.tshift.tsubst1 (.var 0)) at h
    rw [ty_tshift_tsubst1] at h; exact h
  have hCenterPath : HasType S Φ (.snoc Γ A) (.plam (Tm.var 0).dshift)
      ((Ty.pathP A.tshift.dshift.tshift (.app idFn.tshift.tshift (.var 0)) (.var 1)).tsubst1 (.var 0)) := by
    rw [hCenterPathTy]
    exact .plam hA1.dshift hy1.dshift
      (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact hidBeta1.sym)
      (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl hy1)
  have hFibCod : TyWf S Φ (.snoc (.snoc Γ A) A.tshift)
      (.pathP A.tshift.dshift.tshift (.app idFn.tshift.tshift (.var 0)) (.var 1)) := hFib.inv_sigma.2
  have hCenter : HasType S Φ (.snoc Γ A) (.pair (.var 0) (.plam (Tm.var 0).dshift)) fib :=
    .pair hA1 hFibCod hy1 hCenterPath
  -- Work in Γ2 = Γ, y : A, fp : fib
  let Γ2 : Ctx d (n + 2) := .snoc (.snoc Γ A) fib
  have hΓ2 : CtxWf S Φ Γ2 := .snoc hΓ1 hFib
  let A2 : Ty d (n + 2) := A.tshift.tshift
  let B2 : Ty d (n + 2) := B.tshift.tshift
  have hA2 : TyWf S Φ Γ2 A2 := TyWf.tshift hΓ1 hFib hA1
  have hAB2 : TyEq S Φ Γ2 A2 B2 := hAB1.tshift hΓ1 hFib
  have hy2 : HasType S Φ Γ2 (.var 1) A2 := .var hΓ2 1
  have hfp2 : HasType S Φ Γ2 (.var 0) fib.tshift := .var hΓ2 0
  have hfp2' : HasType S Φ Γ2 (.var 0) (hfiber A2 A2 idFn.tshift.tshift (.var 1)) := by
    have heq : fib.tshift = hfiber A2 A2 idFn.tshift.tshift (.var 1) := by
      rw [Ty.tshift, hfiber_tren]; rfl
    rw [heq] at hfp2; exact hfp2
  have hfpFst : HasType S Φ Γ2 (.fst (.var 0)) A2 := .fst hfp2'
  have hfpSnd : HasType S Φ Γ2 (.snd (.var 0))
      (.pathP A2.dshift (.app idFn.tshift.tshift (.fst (.var 0))) (.var 1)) := hfiber_snd hfp2'
  have hfpSnd1 : TmEq S Φ Γ2 (.papp (.snd (.var 0)) .one) (.var 1) A2 := by
    have h := TmEq.papp_one hfpSnd; rw [Ty.dsubst1_dshift] at h; exact h
  have hfpSnd0 : TmEq S Φ Γ2 (.papp (.snd (.var 0)) .zero) (.fst (.var 0)) A2 := by
    have h0 := TmEq.papp_zero hfpSnd; rw [Ty.dsubst1_dshift] at h0
    have hbeta : TmEq S Φ Γ2 (.app idFn.tshift.tshift (.fst (.var 0))) (.fst (.var 0)) A2 := by
      have h := TmEq.pi_beta hA2 (.var (.snoc hΓ2 hA2) 0) hfpFst
      change TmEq S Φ _ _ _ (A2.tshift.tsubst1 _) at h
      rw [ty_tshift_tsubst1] at h; exact h
    exact h0.trans hbeta
  -- Setup `φi`, `tubeX`, `xLine`, `tubeQ`, `qSq`
  let φi : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tubeX : Tm (d + 2) (n + 2) :=
    .split (.ceq (.var 1) .zero) (Tm.var 1).dshift.dshift
           (.ceq (.var 1) .one) (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0))
  let xLine : Tm (d + 1) (n + 2) :=
    Tm.hcom A2.dshift .one .zero φi tubeX (Tm.var 1).dshift
  let xLineB : Tm (d + 1) (n + 2) :=
    Tm.hcom B2.dshift .one .zero φi tubeX (Tm.var 1).dshift
  let tubeQ : Tm (d + 3) (n + 2) :=
    .split (.ceq (.var 2) .zero) (Tm.var 1).dshift.dshift.dshift
           (.ceq (.var 2) .one) (.papp (Tm.snd (.var 0)).dshift.dshift.dshift (.var 0))
  let qSq : Tm (d + 2) (n + 2) :=
    Tm.hcom A2.dshift.dshift .one (.var 0) φi.dshift tubeQ (Tm.var 1).dshift.dshift
  let qSqB : Tm (d + 2) (n + 2) :=
    Tm.hcom B2.dshift.dshift .one (.var 0) φi.dshift tubeQ (Tm.var 1).dshift.dshift
  have hpappX : HasType S Φ.dshift.dshift Γ2.dshift.dshift
      (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0)) A2.dshift.dshift := by
    have h := HasType.papp hfpSnd.dshift.dshift (.var 0)
    change HasType S _ _ _ (((A2.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0)) at h
    have hty' : ((A2.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = A2.dshift.dshift := by
      simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp]; rfl
    rw [hty'] at h; exact h
  have hbot01 : ∀ {m : Nat} (Ψ : FaceCtx m) (r : Dim m),
      CofEntails (.ceq r .zero :: .ceq r .one :: Ψ) .cbot := fun Ψ r =>
    CofEntails.trans (CofEntails.symm (.head _ _)) (.hyp (.tail _ (.head _)))
  have hTubeX : HasType S (φi.dshift :: Φ.dshift.dshift) Γ2.dshift.dshift
      tubeX A2.dshift.dshift :=
    .split (.head _ _) (hA2.dshift.dshift.faceCons _)
      (hy2.dshift.dshift.faceCons _ |>.faceCons _)
      (hpappX.faceCons _ |>.faceCons _)
      (.absurd (hbot01 _ _) (hy2.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
        (hpappX.faceCons _ |>.faceCons _ |>.faceCons _))
  have hCapX : TmEq S (φi :: Φ.dshift) Γ2.dshift
      (tubeX.dsubst1 .one) (Tm.var 1).dshift A2.dshift := by
    refine .split (.head _ _) (by have h := hTubeX.dsubst1_face .one; rw [Ty.dsubst1_dshift] at h; exact h)
      (hy2.dshift.faceCons _) ?_ ?_
    · have h1 : TmEq S ((Cof.ceq (.var 0) .zero).dshift :: Φ.dshift.dshift) Γ2.dshift.dshift
          tubeX (Tm.var 1).dshift.dshift A2.dshift.dshift :=
        TmEq.split_l (.head Φ.dshift.dshift (.ceq (.var 1) .zero)) (hA2.dshift.dshift.faceCons _)
          (hy2.dshift.dshift.faceCons _ |>.faceCons _)
          (hpappX.faceCons _ |>.faceCons _)
          (.absurd (hbot01 _ (.var 1)) (hy2.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
            (hpappX.faceCons _ |>.faceCons _ |>.faceCons _))
      have h1' := h1.dsubst1_face .one
      rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h1'
      exact h1'.faceCut (fun _ hx => by cases hx with | head => exact .head _ _ | tail _ ht => exact .hyp (.tail _ (.tail _ ht)))
    · have h1 : TmEq S ((Cof.ceq (.var 0) .one).dshift :: Φ.dshift.dshift) Γ2.dshift.dshift
          tubeX (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0)) A2.dshift.dshift :=
        TmEq.split_r (.head Φ.dshift.dshift (.ceq (.var 1) .one)) (hA2.dshift.dshift.faceCons _)
          (hy2.dshift.dshift.faceCons _ |>.faceCons _)
          (hpappX.faceCons _ |>.faceCons _)
          (.absurd (hbot01 _ (.var 1)) (hy2.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
            (hpappX.faceCons _ |>.faceCons _ |>.faceCons _))
      have h1' := h1.dsubst1_face .one
      rw [Ty.dsubst1_dshift] at h1'
      have hp1 : ((Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift (.var 0)).dsubst1 .one) =
          (Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)) .one).dshift := by
        simp only [Tm.dsubst1, Tm.dsubst, Tm.dshift]; rfl
      rw [hp1] at h1'
      exact (h1'.faceCut (fun _ hx => by cases hx with | head => exact .head _ _ | tail _ ht => exact .hyp (.tail _ (.tail _ ht)))).trans
        (hfpSnd1.dshift.faceCons _ |>.faceCons _)
  have hxLine : HasType S Φ.dshift Γ2.dshift xLine A2.dshift := by
    have h := HasType.com (r := .one) (r' := .zero) hA2.dshift.dshift hTubeX
      (by rw [Ty.dsubst1_dshift]; exact hy2.dshift)
      (by rw [Ty.dsubst1_dshift]; exact hCapX)
    rw [Ty.dsubst1_dshift] at h; exact h
  have hxLineEq : TmEq S Φ.dshift Γ2.dshift xLine xLineB A2.dshift := by
    have h := TmEq.com_cong hAB2.dshift.dshift (.refl .one) (.refl .zero) (CofEq.refl _ φi)
      (.refl hTubeX) (by rw [Ty.dsubst1_dshift]; exact .refl hy2.dshift)
      (by rw [Ty.dsubst1_dshift]; exact hCapX)
    rw [Ty.dsubst1_dshift] at h; exact h
  have hTubeQ : HasType S (φi.dshift.dshift :: Φ.dshift.dshift.dshift) Γ2.dshift.dshift.dshift
      tubeQ A2.dshift.dshift.dshift := by
    have h := hTubeX.dsubst DSub.wk1
    have hΦ : FaceCtx.dsubst DSub.wk1 (φi.dshift :: Φ.dshift.dshift) = φi.dshift.dshift :: Φ.dshift.dshift.dshift := by
      change (φi.dshift.dsubst DSub.wk1) :: (FaceCtx.dsubst DSub.wk1 Φ.dshift.dshift) = _
      rw [faceCtx_wk1_dshift]; rfl
    have hΓeq : Γ2.dshift.dshift.dsubst DSub.wk1 = Γ2.dshift.dshift.dshift := by
      simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
    have hAeq : A2.dshift.dshift.dsubst DSub.wk1 = A2.dshift.dshift.dshift := by
      simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
    have htEq : tubeX.dsubst DSub.wk1 = tubeQ := by
      simp only [tubeX, tubeQ, Tm.dsubst, Cof.dsubst, Dim.subst, Tm.dshift]; rfl
    rw [hΦ, hΓeq, hAeq, htEq] at h; exact h
  have hCapQ : TmEq S (φi.dshift :: Φ.dshift.dshift) Γ2.dshift.dshift
      (tubeQ.dsubst1 .one) (Tm.var 1).dshift.dshift A2.dshift.dshift := by
    have h := hCapX.dshift
    have htEq : (tubeX.dsubst1 .one).dshift = tubeQ.dsubst1 .one := by
      simp only [tubeX, tubeQ, Tm.dsubst1, Tm.dshift, Tm.dsubst, Cof.dsubst]; rfl
    rw [htEq] at h; exact h
  have hqSq : HasType S Φ.dshift.dshift Γ2.dshift.dshift qSq A2.dshift.dshift := by
    have h := HasType.com (r := .one) (r' := .var 0) hA2.dshift.dshift.dshift hTubeQ
      (by rw [Ty.dsubst1_dshift]; exact hy2.dshift.dshift)
      (by rw [Ty.dsubst1_dshift]; exact hCapQ)
    rw [Ty.dsubst1_dshift] at h; exact h
  have hqSqEq : TmEq S Φ.dshift.dshift Γ2.dshift.dshift qSq qSqB A2.dshift.dshift := by
    have h := TmEq.com_cong hAB2.dshift.dshift.dshift (.refl .one) (.refl (.var 0)) (CofEq.refl _ φi.dshift)
      (.refl hTubeQ) (by rw [Ty.dsubst1_dshift]; exact .refl hy2.dshift.dshift)
      (by rw [Ty.dsubst1_dshift]; exact hCapQ)
    rw [Ty.dsubst1_dshift] at h; exact h
  have hqSq0_eq : qSq.dsubst1 .zero = xLine := by
    change Tm.com (A2.dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)))
      .one .zero (φi.dshift.dsubst1 .zero)
      (tubeQ.dsubst (DSub.lift (DSub.single .zero)))
      ((Tm.var 1).dshift.dshift.dsubst1 .zero) = xLine
    rw [Cof.dsubst1_dshift, Tm.dsubst1_dshift]
    have hA' : A2.dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = A2.dshift.dshift := by
      simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
    have ht' : tubeQ.dsubst (DSub.lift (DSub.single .zero)) = tubeX := by
      simp only [tubeQ, tubeX, Tm.dsubst, Cof.dsubst, Dim.subst, Tm.dshift]
      congr 1 <;> (try rfl) <;> (try (congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j))
    rw [hA', ht']; rfl
  have hqSq1_eq : qSq.dsubst1 .one = Tm.hcom A2.dshift .one .one φi tubeX (Tm.var 1).dshift := by
    change Tm.com (A2.dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .one)))
      .one .one (φi.dshift.dsubst1 .one)
      (tubeQ.dsubst (DSub.lift (DSub.single .one)))
      ((Tm.var 1).dshift.dshift.dsubst1 .one) = _
    rw [Cof.dsubst1_dshift, Tm.dsubst1_dshift]
    have hA' : A2.dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = A2.dshift.dshift := by
      simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
    have ht' : tubeQ.dsubst (DSub.lift (DSub.single .one)) = tubeX := by
      simp only [tubeQ, tubeX, Tm.dsubst, Cof.dsubst, Dim.subst, Tm.dshift]
      congr 1 <;> (try rfl) <;> (try (congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j))
    rw [hA', ht']; rfl
  have hqEnd0 : TmEq S Φ.dshift Γ2.dshift (qSq.dsubst1 .zero)
      (.app idFn.tshift.tshift.dshift xLine) (A2.dshift.dshift.dsubst1 .zero) := by
    rw [hqSq0_eq, Ty.dsubst1_dshift]
    have hbeta : TmEq S Φ.dshift Γ2.dshift
        (.app idFn.tshift.tshift.dshift xLine) xLine A2.dshift := by
      have h := TmEq.pi_beta hA2.dshift (.var (.snoc hΓ2.dshift hA2.dshift) 0) hxLine
      change TmEq S _ _ _ _ (A2.dshift.tshift.tsubst1 xLine) at h
      rw [ty_tshift_tsubst1] at h; exact h
    exact hbeta.sym
  have hqEnd1 : TmEq S Φ.dshift Γ2.dshift (qSq.dsubst1 .one)
      (Tm.var 1).dshift (A2.dshift.dshift.dsubst1 .one) := by
    rw [hqSq1_eq, Ty.dsubst1_dshift]
    have h := TmEq.com_refl (.refl .one) hA2.dshift.dshift hTubeX
      (by rw [Ty.dsubst1_dshift]; exact hy2.dshift)
      (by rw [Ty.dsubst1_dshift]; exact hCapX)
    rw [Ty.dsubst1_dshift] at h; exact h
  have hPlamQ : HasType S Φ.dshift Γ2.dshift (.plam qSq)
      (.pathP A2.dshift.dshift (.app idFn.tshift.tshift.dshift xLine) (Tm.var 1).dshift) :=
    .plam hA2.dshift.dshift hqSq hqEnd0 hqEnd1
  have hPlamQEq : TmEq S Φ.dshift Γ2.dshift (.plam qSq) (.plam qSqB)
      (.pathP A2.dshift.dshift (.app idFn.tshift.tshift.dshift xLine) (Tm.var 1).dshift) :=
    .plam_cong hA2.dshift.dshift hqSqEq hqEnd0 hqEnd1
  have hFibDshiftEq : fib.tshift.dshift = hfiber A2.dshift A2.dshift idFn.tshift.tshift.dshift (Tm.var 1).dshift := by
    rw [Ty.tshift, hfiber_tren, Ty.dshift, hfiber_dsubst]; rfl
  have hFibDshiftCod : TyWf S Φ.dshift (.snoc Γ2.dshift A2.dshift)
      (.pathP A2.dshift.dshift.tshift (.app idFn.tshift.tshift.dshift.tshift (.var 0)) (Tm.var 1).dshift.tshift) := by
    have h := (TyWf.tshift hΓ1 hFib hFib).dshift
    rw [hFibDshiftEq] at h; exact h.inv_sigma.2
  have hFibDshiftSub : (Ty.pathP A2.dshift.dshift.tshift (.app idFn.tshift.tshift.dshift.tshift (.var 0)) (Tm.var 1).dshift.tshift).tsubst1 xLine =
      .pathP A2.dshift.dshift (.app idFn.tshift.tshift.dshift xLine) (Tm.var 1).dshift :=
    hfiber_cod_tsubst1 A2.dshift idFn.tshift.tshift.dshift (Tm.var 1).dshift xLine
  have hBodyFib : HasType S Φ.dshift Γ2.dshift (.pair xLine (.plam qSq)) fib.tshift.dshift := by
    rw [hFibDshiftEq]
    exact .pair hA2.dshift hFibDshiftCod hxLine (by rw [hFibDshiftSub]; exact hPlamQ)
  have hBodyFibEq : TmEq S Φ.dshift Γ2.dshift
      (.pair xLine (.plam qSq)) (.pair xLineB (.plam qSqB)) fib.tshift.dshift := by
    rw [hFibDshiftEq]
    exact .pair_cong hA2.dshift hFibDshiftCod hxLineEq (by rw [hFibDshiftSub]; exact hPlamQEq)
  -- Outer `plam` endpoints at `i = 0` and `i = 1`
  have hFaceCut0 : ∀ (ξ : Cof (d + 1)) (r0 : Dim d),
      CofEntails Φ (ξ.dsubst1 r0) → FaceEntails Φ (FaceCtx.dsubst (DSub.single r0) (ξ :: Φ.dshift)) := by
    intro ξ r0 hξ
    have heq : FaceCtx.dsubst (DSub.single r0) (ξ :: Φ.dshift) = (ξ.dsubst1 r0) :: Φ := by
      change (ξ.dsubst1 r0) :: (Φ.dshift.dsubst (DSub.single r0)) = _
      rw [faceCtx_dsubst1_dshift]
    rw [heq]; intro χ hm; cases hm with | head => exact hξ | tail _ h' => exact .hyp h'
  have hxLine0 : TmEq S Φ Γ2 (xLine.dsubst1 .zero) (.var 1) A2 := by
    have hFace : TmEq S (.ceq (.var 0) .zero :: Φ.dshift) Γ2.dshift
        xLine (tubeX.dsubst1 .zero) A2.dshift := by
      have h := TmEq.com_face (r := .one) (r' := .zero) (.or_l (.head Φ.dshift (.ceq (.var 0) .zero)))
        (hA2.dshift.dshift.faceCut (FaceEntails.tail _ _).lift)
        (hTubeX.faceCut (FaceEntails.tail _ _).lift.cons)
        (by rw [Ty.dsubst1_dshift]; exact hy2.dshift.faceCons _)
        (by rw [Ty.dsubst1_dshift]; exact hCapX.faceCut (FaceEntails.tail _ _).cons)
      rw [Ty.dsubst1_dshift] at h; exact h
    have hSpl : TmEq S (.ceq (.var 0) .zero :: Φ.dshift) Γ2.dshift
        (tubeX.dsubst1 .zero) (Tm.var 1).dshift A2.dshift := by
      have h0 : TmEq S ((Cof.ceq (.var 0) .zero).dshift :: Φ.dshift.dshift) Γ2.dshift.dshift
          tubeX (Tm.var 1).dshift.dshift A2.dshift.dshift :=
        TmEq.split_l (.head Φ.dshift.dshift (.ceq (.var 1) .zero)) (hA2.dshift.dshift.faceCons _)
          (hy2.dshift.dshift.faceCons _ |>.faceCons _)
          (hpappX.faceCons _ |>.faceCons _)
          (.absurd (hbot01 _ (.var 1)) (hy2.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
            (hpappX.faceCons _ |>.faceCons _ |>.faceCons _))
      have h := h0.dsubst1_face .zero
      rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h
      exact h
    have hAll := (hFace.trans hSpl).dsubst (DSub.single .zero)
    have hCut := hAll.faceCut (hFaceCut0 (.ceq (.var 0) .zero) .zero (.refl .zero))
    have hΓs : Γ2.dshift.dsubst (DSub.single .zero) = Γ2 := by
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
    rw [hΓs] at hCut
    change TmEq S Φ Γ2 (xLine.dsubst1 .zero) ((Tm.var 1).dshift.dsubst1 .zero) (A2.dshift.dsubst1 .zero) at hCut
    rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at hCut
    exact hCut
  have hxLine1 : TmEq S Φ Γ2 (xLine.dsubst1 .one) (.fst (.var 0)) A2 := by
    have hFace : TmEq S (.ceq (.var 0) .one :: Φ.dshift) Γ2.dshift
        xLine (tubeX.dsubst1 .zero) A2.dshift := by
      have h := TmEq.com_face (r := .one) (r' := .zero) (.or_r (.head Φ.dshift (.ceq (.var 0) .one)))
        (hA2.dshift.dshift.faceCut (FaceEntails.tail _ _).lift)
        (hTubeX.faceCut (FaceEntails.tail _ _).lift.cons)
        (by rw [Ty.dsubst1_dshift]; exact hy2.dshift.faceCons _)
        (by rw [Ty.dsubst1_dshift]; exact hCapX.faceCut (FaceEntails.tail _ _).cons)
      rw [Ty.dsubst1_dshift] at h; exact h
    have hSpl : TmEq S (.ceq (.var 0) .one :: Φ.dshift) Γ2.dshift
        (tubeX.dsubst1 .zero) (Tm.papp (Tm.snd (.var 0)) .zero).dshift A2.dshift := by
      have h0 : TmEq S ((Cof.ceq (.var 0) .one).dshift :: Φ.dshift.dshift) Γ2.dshift.dshift
          tubeX (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0)) A2.dshift.dshift :=
        TmEq.split_r (.head Φ.dshift.dshift (.ceq (.var 1) .one)) (hA2.dshift.dshift.faceCons _)
          (hy2.dshift.dshift.faceCons _ |>.faceCons _)
          (hpappX.faceCons _ |>.faceCons _)
          (.absurd (hbot01 _ (.var 1)) (hy2.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
            (hpappX.faceCons _ |>.faceCons _ |>.faceCons _))
      have h := h0.dsubst1_face .zero
      rw [Ty.dsubst1_dshift] at h
      have hp0 : ((Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift (.var 0)).dsubst1 .zero) =
          (Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)) .zero).dshift := by
        simp only [Tm.dsubst1, Tm.dsubst, Tm.dshift]; rfl
      rw [hp0] at h
      exact h
    have hAll := (hFace.trans hSpl).dsubst (DSub.single .one)
    have hCut := hAll.faceCut (hFaceCut0 (.ceq (.var 0) .one) .one (.refl .one))
    have hΓs : Γ2.dshift.dsubst (DSub.single .one) = Γ2 := by
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
    rw [hΓs] at hCut
    change TmEq S Φ Γ2 (xLine.dsubst1 .one) ((Tm.papp (Tm.snd (.var 0)) .zero).dshift.dsubst1 .one) (A2.dshift.dsubst1 .one) at hCut
    rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at hCut
    exact hCut.trans hfpSnd0
  have hpappQ : HasType S Φ.dshift.dshift.dshift Γ2.dshift.dshift.dshift
      (.papp (Tm.snd (.var 0)).dshift.dshift.dshift (.var 0)) A2.dshift.dshift.dshift := by
    have h := hpappX.dsubst DSub.wk1
    have h1 : Γ2.dshift.dshift.dsubst DSub.wk1 = Γ2.dshift.dshift.dshift := by
      simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
    have h2 : A2.dshift.dshift.dsubst DSub.wk1 = A2.dshift.dshift.dshift := by
      simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
    have h3 : (Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift (.var 0)).dsubst DSub.wk1 =
        .papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift.dshift (.var 0) := by
      simp only [Tm.dsubst, Dim.subst, Tm.dshift]; rfl
    have h4 : FaceCtx.dsubst DSub.wk1 Φ.dshift.dshift = Φ.dshift.dshift.dshift :=
      faceCtx_wk1_dshift Φ.dshift
    rw [h1, h2, h3, h4] at h; exact h
  have hqAt0 : TmEq S Φ.dshift Γ2.dshift
      (qSq.dsubst (DSub.lift (DSub.single .zero))) (Tm.var 1).dshift A2.dshift := by
    have hFace : TmEq S (.ceq (.var 1) .zero :: Φ.dshift.dshift) Γ2.dshift.dshift
        qSq (tubeQ.dsubst1 (.var 0)) A2.dshift.dshift := by
      have h := TmEq.com_face (r := .one) (r' := .var 0) (.or_l (.head Φ.dshift.dshift (.ceq (.var 1) .zero)))
        (hA2.dshift.dshift.dshift.faceCut (FaceEntails.tail _ _).lift)
        (hTubeQ.faceCut (FaceEntails.tail _ _).lift.cons)
        (by rw [Ty.dsubst1_dshift]; exact hy2.dshift.dshift.faceCons _)
        (by rw [Ty.dsubst1_dshift]; exact hCapQ.faceCut (FaceEntails.tail _ _).cons)
      rw [Ty.dsubst1_dshift] at h; exact h
    have hSpl : TmEq S (.ceq (.var 1) .zero :: Φ.dshift.dshift) Γ2.dshift.dshift
        (tubeQ.dsubst1 (.var 0)) (Tm.var 1).dshift.dshift A2.dshift.dshift := by
      have h0 : TmEq S ((Cof.ceq (.var 1) .zero).dshift :: Φ.dshift.dshift.dshift) Γ2.dshift.dshift.dshift
          tubeQ (Tm.var 1).dshift.dshift.dshift A2.dshift.dshift.dshift :=
        TmEq.split_l (.head Φ.dshift.dshift.dshift (.ceq (.var 2) .zero)) (hA2.dshift.dshift.dshift.faceCons _)
          (hy2.dshift.dshift.dshift.faceCons _ |>.faceCons _)
          (hpappQ.faceCons _ |>.faceCons _)
          (.absurd (hbot01 _ (.var 2)) (hy2.dshift.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
            (hpappQ.faceCons _ |>.faceCons _ |>.faceCons _))
      have h := h0.dsubst1_face (.var 0)
      rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h
      exact h
    have hSub := (hFace.trans hSpl).dsubst (DSub.lift (DSub.single .zero))
    have hCut : FaceEntails Φ.dshift (FaceCtx.dsubst (DSub.lift (DSub.single .zero)) (.ceq (.var 1) .zero :: Φ.dshift.dshift)) := by
      have heq : FaceCtx.dsubst (DSub.lift (DSub.single .zero)) (.ceq (.var 1) .zero :: Φ.dshift.dshift) =
          .ceq .zero .zero :: Φ.dshift := by
        change (Cof.dsubst (DSub.lift (DSub.single .zero)) (.ceq (.var 1) .zero)) ::
          (Φ.dshift.dshift.dsubst (DSub.lift (DSub.single .zero))) = _
        congr 1; rw [FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift]
      rw [heq]; intro χ hm; cases hm with | head => exact .refl .zero | tail _ h' => exact .hyp h'
    have hRes := hSub.faceCut hCut
    have hΓr : Γ2.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = Γ2.dshift := by
      simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
    have hAr : A2.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = A2.dshift := by
      simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
    have hyr : (Tm.var (d := d) (n := n + 2) 1).dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) =
        (Tm.var (d := d) (n := n + 2) 1).dshift := by
      simp only [Tm.dshift, Tm.dsubst_comp]; congr 1
    rw [hΓr, hAr, hyr] at hRes; exact hRes
  have hqAt1 : TmEq S Φ.dshift Γ2.dshift
      (qSq.dsubst (DSub.lift (DSub.single .one))) (.papp (Tm.snd (.var 0)).dshift (.var 0)) A2.dshift := by
    have hFace : TmEq S (.ceq (.var 1) .one :: Φ.dshift.dshift) Γ2.dshift.dshift
        qSq (tubeQ.dsubst1 (.var 0)) A2.dshift.dshift := by
      have h := TmEq.com_face (r := .one) (r' := .var 0) (.or_r (.head Φ.dshift.dshift (.ceq (.var 1) .one)))
        (hA2.dshift.dshift.dshift.faceCut (FaceEntails.tail _ _).lift)
        (hTubeQ.faceCut (FaceEntails.tail _ _).lift.cons)
        (by rw [Ty.dsubst1_dshift]; exact hy2.dshift.dshift.faceCons _)
        (by rw [Ty.dsubst1_dshift]; exact hCapQ.faceCut (FaceEntails.tail _ _).cons)
      rw [Ty.dsubst1_dshift] at h; exact h
    have hSpl : TmEq S (.ceq (.var 1) .one :: Φ.dshift.dshift) Γ2.dshift.dshift
        (tubeQ.dsubst1 (.var 0)) (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0)) A2.dshift.dshift := by
      have h0 : TmEq S ((Cof.ceq (.var 1) .one).dshift :: Φ.dshift.dshift.dshift) Γ2.dshift.dshift.dshift
          tubeQ (.papp (Tm.snd (.var 0)).dshift.dshift.dshift (.var 0)) A2.dshift.dshift.dshift :=
        TmEq.split_r (.head Φ.dshift.dshift.dshift (.ceq (.var 2) .one)) (hA2.dshift.dshift.dshift.faceCons _)
          (hy2.dshift.dshift.dshift.faceCons _ |>.faceCons _)
          (hpappQ.faceCons _ |>.faceCons _)
          (.absurd (hbot01 _ (.var 2)) (hy2.dshift.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
            (hpappQ.faceCons _ |>.faceCons _ |>.faceCons _))
      have h := h0.dsubst1_face (.var 0)
      rw [Ty.dsubst1_dshift] at h
      have hp : (Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift.dshift (.var 0)).dsubst1 (.var 0) =
          .papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift (.var 0) := by
        simp only [Tm.dsubst1, Tm.dsubst, Dim.subst, Tm.dshift]; rfl
      rw [hp] at h
      exact h
    have hSub := (hFace.trans hSpl).dsubst (DSub.lift (DSub.single .one))
    have hCut : FaceEntails Φ.dshift (FaceCtx.dsubst (DSub.lift (DSub.single .one)) (.ceq (.var 1) .one :: Φ.dshift.dshift)) := by
      have heq : FaceCtx.dsubst (DSub.lift (DSub.single .one)) (.ceq (.var 1) .one :: Φ.dshift.dshift) =
          .ceq .one .one :: Φ.dshift := by
        change (Cof.dsubst (DSub.lift (DSub.single .one)) (.ceq (.var 1) .one)) ::
          (Φ.dshift.dshift.dsubst (DSub.lift (DSub.single .one))) = _
        congr 1; rw [FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift]
      rw [heq]; intro χ hm; cases hm with | head => exact .refl .one | tail _ h' => exact .hyp h'
    have hRes := hSub.faceCut hCut
    have hΓr : Γ2.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = Γ2.dshift := by
      simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
    have hAr : A2.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = A2.dshift := by
      simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
    have hpr : (Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift (.var 0)).dsubst (DSub.lift (DSub.single .one)) =
        .papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift (.var 0) := by
      simp only [Tm.dsubst, Dim.subst, Tm.dshift]; rfl
    rw [hΓr, hAr, hpr] at hRes; exact hRes
  have hBody0 : HasType S Φ Γ2 ((Tm.pair xLine (.plam qSq)).dsubst1 .zero) fib.tshift := by
    have h := hBodyFib.dsubst1 .zero; rw [Ty.dsubst1_dshift] at h; exact h
  have hBody1 : HasType S Φ Γ2 ((Tm.pair xLine (.plam qSq)).dsubst1 .one) fib.tshift := by
    have h := hBodyFib.dsubst1 .one; rw [Ty.dsubst1_dshift] at h; exact h
  have hCenter2 : HasType S Φ Γ2 (.pair (.var 1) (.plam (Tm.var 1).dshift)) fib.tshift := by
    have h := hCenter.tshift hΓ1 hFib
    rw [Tm.tshift] at h; exact h
  have hFib2Eq : fib.tshift = hfiber A2 A2 idFn.tshift.tshift (.var 1) := by
    rw [Ty.tshift, hfiber_tren]; rfl
  have hBody0' : HasType S Φ Γ2 ((Tm.pair xLine (.plam qSq)).dsubst1 .zero) (hfiber A2 A2 idFn.tshift.tshift (.var 1)) := by
    rw [← hFib2Eq]; exact hBody0
  have hCenter2' : HasType S Φ Γ2 (.pair (.var 1) (.plam (Tm.var 1).dshift)) (hfiber A2 A2 idFn.tshift.tshift (.var 1)) := by
    rw [← hFib2Eq]; exact hCenter2
  have hFib2Cod : TyWf S Φ (.snoc Γ2 A2)
      (.pathP A2.dshift.tshift (.app idFn.tshift.tshift.tshift (.var 0)) (Tm.var 1).tshift) := by
    have h : TyWf S Φ Γ2 (hfiber A2 A2 idFn.tshift.tshift (.var 1)) := by
      rw [← hFib2Eq]; exact TyWf.tshift hΓ1 hFib hFib
    exact h.inv_sigma.2
  have hEnd0 : TmEq S Φ Γ2
      ((Tm.pair xLine (.plam qSq)).dsubst1 .zero)
      (.pair (.var 1) (.plam (Tm.var 1).dshift)) (fib.tshift.dshift.dsubst1 .zero) := by
    rw [Ty.dsubst1_dshift, hFib2Eq]
    have hPlam0 := hPlamQ.dsubst1 .zero
    have hP0Ty : (Ty.pathP A2.dshift.dshift (.app idFn.tshift.tshift.dshift xLine) (Tm.var 1).dshift).dsubst1 .zero =
        .pathP A2.dshift (.app idFn.tshift.tshift (xLine.dsubst1 .zero)) (.var 1) := by
      simp only [Ty.dsubst1, Ty.dsubst, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
        DSub.single_shift, Tm.dsubst_id]
      congr 1
    rw [hP0Ty] at hPlam0
    have hCenterP2 : HasType S Φ Γ2 (.plam (Tm.var 1).dshift)
        (.pathP A2.dshift (.app idFn.tshift.tshift (.var 1)) (.var 1)) := by
      have h := hCenterPath.tshift hΓ1 hFib
      rw [hCenterPathTy] at h
      simp only [Ty.tshift, Tm.tshift, Ty.tren, Tm.tren] at h
      have h1 : A.tshift.dshift.tren TRen.shift = A2.dshift := by
        rw [← Ty.tshift, ty_dshift_tshift]
      have h2 : (Tm.var (d := d) (n := n + 1) 0).dshift.tren TRen.shift = (Tm.var 1).dshift := by
        rw [← Tm.tshift, tm_dshift_tshift]; rfl
      rw [h1, h2] at h; exact h
    have hFstEq : TmEq S Φ Γ2
        (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .zero))
        (.fst (.pair (.var 1) (.plam (Tm.var 1).dshift))) A2 := by
      have hf1 := TmEq.sigma_fst_beta hA2 hFib2Cod (by have h := hxLine.dsubst1 .zero; rw [Ty.dsubst1_dshift] at h; exact h)
        (by rw [hfiber_cod_tsubst1]; exact hPlam0)
      have hf2 := TmEq.sigma_fst_beta hA2 hFib2Cod hy2
        (by rw [hfiber_cod_tsubst1]; exact hCenterP2)
      exact hf1.trans (hxLine0.trans hf2.sym)
    refine .sigma_eta hBody0' hCenter2' hFstEq ?_
    have hSnd1 : HasType S Φ Γ2 (.snd ((Tm.pair xLine (.plam qSq)).dsubst1 .zero))
        (.pathP A2.dshift (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .zero))) (.var 1)) :=
      hfiber_snd hBody0'
    have hSnd2 : HasType S Φ Γ2 (.snd (.pair (.var 1) (.plam (Tm.var 1).dshift)))
        (.pathP A2.dshift (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .zero))) (.var 1)) := by
      have h := hfiber_snd hCenter2'
      have hAppEq : TmEq S Φ Γ2
          (.app idFn.tshift.tshift (.fst (.pair (.var 1) (.plam (Tm.var 1).dshift))))
          (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .zero))) A2 := by
        have hfn : HasType S Φ Γ2 idFn.tshift.tshift (.pi A2 A2.tshift) := by
          have hf := hidFn1.tshift hΓ1 hFib
          change HasType S _ _ _ (.pi A2 (A.tshift.tshift.tren (TRen.lift TRen.shift))) at hf
          rw [ty_tshift_tren_lift_shift] at hf; exact hf
        have ha := TmEq.app_cong (.refl hfn) hFstEq.sym
        rw [ty_tshift_tsubst1] at ha; exact ha
      have hTy : TyEq S Φ Γ2
          (.pathP A2.dshift (.app idFn.tshift.tshift (.fst (.pair (.var 1) (.plam (Tm.var 1).dshift)))) (.var 1))
          (.pathP A2.dshift (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .zero))) (.var 1)) :=
        .pathP (.refl hA2.dshift)
          (by rw [Ty.dsubst1_dshift]; exact hAppEq)
          (by rw [Ty.dsubst1_dshift]; exact .refl hy2)
      exact .conv h hTy
    rw [hfiber_cod_tsubst1]
    refine .pathP_eta hSnd1 hSnd2 ?_
    have hSndB1 := TmEq.sigma_snd_beta hA2 hFib2Cod
      (by have h := hxLine.dsubst1 .zero; rw [Ty.dsubst1_dshift] at h; exact h)
      (by rw [hfiber_cod_tsubst1]; exact hPlam0)
    have hP1 : TmEq S Φ.dshift Γ2.dshift
        (.papp (Tm.snd ((Tm.pair xLine (.plam qSq)).dsubst1 .zero)).dshift (.var 0))
        (qSq.dsubst (DSub.lift (DSub.single .zero))) A2.dshift := by
      rw [hfiber_cod_tsubst1] at hSndB1
      have h1 := TmEq.papp_cong hSndB1.dshift (.refl (.var 0))
      rw [ty_dshift_lift_dsubst1_var0] at h1
      have hPlam0' : HasType S Φ.dshift Γ2.dshift (qSq.dsubst (DSub.lift (DSub.single .zero))) A2.dshift := by
        have h := hqSq.dsubst (DSub.lift (DSub.single .zero))
        have h1 : FaceCtx.dsubst (DSub.lift (DSub.single .zero)) Φ.dshift.dshift = Φ.dshift := by
          rw [FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift]
        have h2 : Γ2.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = Γ2.dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
        have h3 : A2.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = A2.dshift := by
          simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
        rw [h1, h2, h3] at h; exact h
      have hPlam0_e0 : TmEq S Φ Γ2
          ((qSq.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .zero)
          (.app idFn.tshift.tshift (xLine.dsubst1 .zero)) (A2.dshift.dsubst1 .zero) := by
        have h := hqEnd0.dsubst1 .zero
        have h1 : (qSq.dsubst1 .zero).dsubst1 .zero = (qSq.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .zero := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]; congr 1
          funext j; refine Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
        rw [h1, Ty.dsubst1_dshift] at h
        have h2 : (Tm.app idFn.tshift.tshift.dshift xLine).dsubst1 .zero = .app idFn.tshift.tshift (xLine.dsubst1 .zero) := by
          simp only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dshift]
        rw [h2] at h; exact h
      have hPlam0_e1 : TmEq S Φ Γ2
          ((qSq.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .one)
          (.var 1) (A2.dshift.dsubst1 .one) := by
        have h := hqEnd1.dsubst1 .zero
        have h1 : (qSq.dsubst1 .one).dsubst1 .zero = (qSq.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .one := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]; congr 1
          funext j; refine Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
        rw [h1, Ty.dsubst1_dshift, Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h
        rw [Ty.dsubst1_dshift]; exact h
      have hPlam0_wk : HasType S Φ.dshift.dshift Γ2.dshift.dshift
          ((qSq.dsubst (DSub.lift (DSub.single .zero))).dsubst DSub.wk1) A2.dshift.dshift := by
        have h := hPlam0'.dsubst DSub.wk1
        have hΓw : Γ2.dshift.dsubst DSub.wk1 = Γ2.dshift.dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, dsub_wk1_shift]
        have hAw : A2.dshift.dsubst DSub.wk1 = A2.dshift.dshift := by
          simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
        rw [faceCtx_wk1_dshift, hΓw, hAw] at h; exact h
      have hBetaP := TmEq.papp_plam (.var 0) hA2.dshift.dshift hPlam0_wk
        (by
          have h := hPlam0_e0.dshift
          change TmEq S _ _ (Tm.dsubst DSub.shift _) _ (Ty.dsubst DSub.shift _) at h
          rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h
          change TmEq S _ _ _ _ ((A2.dshift.dsubst DSub.wk1).dsubst1 .zero) at h
          have hAeq : (A2.dshift.dsubst DSub.wk1).dsubst1 .zero = A2.dshift.dshift.dsubst1 .zero := by
            simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
          rw [hAeq] at h; exact h)
        (by
          have h := hPlam0_e1.dshift
          change TmEq S _ _ (Tm.dsubst DSub.shift _) _ (Ty.dsubst DSub.shift _) at h
          rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h
          change TmEq S _ _ _ _ ((A2.dshift.dsubst DSub.wk1).dsubst1 .one) at h
          have hAeq : (A2.dshift.dsubst DSub.wk1).dsubst1 .one = A2.dshift.dshift.dsubst1 .one := by
            simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
          rw [hAeq] at h; exact h)
      have hEq1 : ((qSq.dsubst (DSub.lift (DSub.single .zero))).dsubst DSub.wk1).dsubst1 (.var 0) =
          qSq.dsubst (DSub.lift (DSub.single .zero)) := by
        rw [Tm.dsubst1, Tm.dsubst_comp]
        have hi : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
          funext j; refine Fin.cases rfl (fun _ => rfl) j
        rw [hi, Tm.dsubst_id]
      rw [hEq1, Ty.dsubst1_dshift] at hBetaP
      exact h1.trans hBetaP
    have hSndB2 := TmEq.sigma_snd_beta hA2 hFib2Cod hy2
      (by rw [hfiber_cod_tsubst1]; exact hCenterP2)
    have hP2 : TmEq S Φ.dshift Γ2.dshift
        (.papp (Tm.snd (.pair (.var 1) (.plam (Tm.var 1).dshift))).dshift (.var 0))
        (Tm.var 1).dshift A2.dshift := by
      rw [hfiber_cod_tsubst1] at hSndB2
      have h1 := TmEq.papp_cong hSndB2.dshift (.refl (.var 0))
      rw [ty_dshift_lift_dsubst1_var0] at h1
      have hidBeta2 : TmEq S Φ Γ2 (.app idFn.tshift.tshift (.var 1)) (.var 1) A2 := by
        have h := TmEq.pi_beta hA2 (.var (.snoc hΓ2 hA2) 0) hy2
        change TmEq S Φ _ _ _ (A2.tshift.tsubst1 _) at h
        rw [ty_tshift_tsubst1] at h; exact h
      have hBetaP := TmEq.papp_plam (.var 0) hA2.dshift.dshift hy2.dshift.dshift
        (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact hidBeta2.dshift.sym)
        (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl hy2.dshift)
      rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift] at hBetaP
      have hplam : (Tm.plam (Tm.var (d := d) (n := n + 2) 1).dshift).dshift =
          .plam (Tm.var (d := d) (n := n + 2) 1).dshift.dshift := by
        change Tm.plam ((Tm.var (d := d) (n := n + 2) 1).dshift.dsubst (DSub.lift DSub.shift)) = _
        simp only [Tm.dshift, Tm.dsubst_comp]; congr 1
      rw [hplam] at h1
      exact h1.trans hBetaP
    exact hP1.trans (hqAt0.trans hP2.sym)
  have hBody1' : HasType S Φ Γ2 ((Tm.pair xLine (.plam qSq)).dsubst1 .one) (hfiber A2 A2 idFn.tshift.tshift (.var 1)) := by
    rw [← hFib2Eq]; exact hBody1
  have hEnd1 : TmEq S Φ Γ2
      ((Tm.pair xLine (.plam qSq)).dsubst1 .one)
      (.var 0) (fib.tshift.dshift.dsubst1 .one) := by
    rw [Ty.dsubst1_dshift, hFib2Eq]
    have hPlam1 := hPlamQ.dsubst1 .one
    have hP1Ty : (Ty.pathP A2.dshift.dshift (.app idFn.tshift.tshift.dshift xLine) (Tm.var 1).dshift).dsubst1 .one =
        .pathP A2.dshift (.app idFn.tshift.tshift (xLine.dsubst1 .one)) (.var 1) := by
      simp only [Ty.dsubst1, Ty.dsubst, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
        DSub.single_shift, Tm.dsubst_id]
      congr 1
    rw [hP1Ty] at hPlam1
    have hFstEq : TmEq S Φ Γ2
        (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .one)) (.fst (.var 0)) A2 := by
      have hf1 := TmEq.sigma_fst_beta hA2 hFib2Cod
        (by have h := hxLine.dsubst1 .one; rw [Ty.dsubst1_dshift] at h; exact h)
        (by rw [hfiber_cod_tsubst1]; exact hPlam1)
      exact hf1.trans hxLine1
    refine .sigma_eta hBody1' hfp2' hFstEq ?_
    have hSnd1 : HasType S Φ Γ2 (.snd ((Tm.pair xLine (.plam qSq)).dsubst1 .one))
        (.pathP A2.dshift (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .one))) (.var 1)) :=
      hfiber_snd hBody1'
    have hSnd2 : HasType S Φ Γ2 (.snd (.var 0))
        (.pathP A2.dshift (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .one))) (.var 1)) := by
      have hAppEq : TmEq S Φ Γ2
          (.app idFn.tshift.tshift (.fst (.var 0)))
          (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .one))) A2 := by
        have hfn : HasType S Φ Γ2 idFn.tshift.tshift (.pi A2 A2.tshift) := by
          have hf := hidFn1.tshift hΓ1 hFib
          change HasType S _ _ _ (.pi A2 (A.tshift.tshift.tren (TRen.lift TRen.shift))) at hf
          rw [ty_tshift_tren_lift_shift] at hf; exact hf
        have ha := TmEq.app_cong (.refl hfn) hFstEq.sym
        rw [ty_tshift_tsubst1] at ha; exact ha
      have hTy : TyEq S Φ Γ2
          (.pathP A2.dshift (.app idFn.tshift.tshift (.fst (.var 0))) (.var 1))
          (.pathP A2.dshift (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .one))) (.var 1)) :=
        .pathP (.refl hA2.dshift)
          (by rw [Ty.dsubst1_dshift]; exact hAppEq)
          (by rw [Ty.dsubst1_dshift]; exact .refl hy2)
      exact .conv hfpSnd hTy
    rw [hfiber_cod_tsubst1]
    refine .pathP_eta hSnd1 hSnd2 ?_
    have hSndB1 := TmEq.sigma_snd_beta hA2 hFib2Cod
      (by have h := hxLine.dsubst1 .one; rw [Ty.dsubst1_dshift] at h; exact h)
      (by rw [hfiber_cod_tsubst1]; exact hPlam1)
    have hP1 : TmEq S Φ.dshift Γ2.dshift
        (.papp (Tm.snd ((Tm.pair xLine (.plam qSq)).dsubst1 .one)).dshift (.var 0))
        (qSq.dsubst (DSub.lift (DSub.single .one))) A2.dshift := by
      rw [hfiber_cod_tsubst1] at hSndB1
      have h1 := TmEq.papp_cong hSndB1.dshift (.refl (.var 0))
      rw [ty_dshift_lift_dsubst1_var0] at h1
      have hPlam1' : HasType S Φ.dshift Γ2.dshift (qSq.dsubst (DSub.lift (DSub.single .one))) A2.dshift := by
        have h := hqSq.dsubst (DSub.lift (DSub.single .one))
        have h1 : FaceCtx.dsubst (DSub.lift (DSub.single .one)) Φ.dshift.dshift = Φ.dshift := by
          rw [FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift]
        have h2 : Γ2.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = Γ2.dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
        have h3 : A2.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = A2.dshift := by
          simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
        rw [h1, h2, h3] at h; exact h
      have hPlam1_e0 : TmEq S Φ Γ2
          ((qSq.dsubst (DSub.lift (DSub.single .one))).dsubst1 .zero)
          (.app idFn.tshift.tshift (xLine.dsubst1 .one)) (A2.dshift.dsubst1 .zero) := by
        have h := hqEnd0.dsubst1 .one
        have h1 : (qSq.dsubst1 .zero).dsubst1 .one = (qSq.dsubst (DSub.lift (DSub.single .one))).dsubst1 .zero := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]; congr 1
          funext j; refine Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
        rw [h1, Ty.dsubst1_dshift, Ty.dsubst1_dshift] at h
        have h2 : (Tm.app idFn.tshift.tshift.dshift xLine).dsubst1 .one = .app idFn.tshift.tshift (xLine.dsubst1 .one) := by
          simp only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dshift]
        rw [h2] at h; rw [Ty.dsubst1_dshift]; exact h
      have hPlam1_e1 : TmEq S Φ Γ2
          ((qSq.dsubst (DSub.lift (DSub.single .one))).dsubst1 .one)
          (.var 1) (A2.dshift.dsubst1 .one) := by
        have h := hqEnd1.dsubst1 .one
        have h1 : (qSq.dsubst1 .one).dsubst1 .one = (qSq.dsubst (DSub.lift (DSub.single .one))).dsubst1 .one := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]; congr 1
          funext j; refine Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
        rw [h1, Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h; exact h
      have hPlam1_wk : HasType S Φ.dshift.dshift Γ2.dshift.dshift
          ((qSq.dsubst (DSub.lift (DSub.single .one))).dsubst DSub.wk1) A2.dshift.dshift := by
        have h := hPlam1'.dsubst DSub.wk1
        have hΓw : Γ2.dshift.dsubst DSub.wk1 = Γ2.dshift.dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, dsub_wk1_shift]
        have hAw : A2.dshift.dsubst DSub.wk1 = A2.dshift.dshift := by
          simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
        rw [faceCtx_wk1_dshift, hΓw, hAw] at h; exact h
      have hBetaP := TmEq.papp_plam (.var 0) hA2.dshift.dshift hPlam1_wk
        (by
          have h := hPlam1_e0.dshift
          change TmEq S _ _ (Tm.dsubst DSub.shift _) _ (Ty.dsubst DSub.shift _) at h
          rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h
          change TmEq S _ _ _ _ ((A2.dshift.dsubst DSub.wk1).dsubst1 .zero) at h
          have hAeq : (A2.dshift.dsubst DSub.wk1).dsubst1 .zero = A2.dshift.dshift.dsubst1 .zero := by
            simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
          rw [hAeq] at h; exact h)
        (by
          have h := hPlam1_e1.dshift
          change TmEq S _ _ (Tm.dsubst DSub.shift _) _ (Ty.dsubst DSub.shift _) at h
          rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h
          change TmEq S _ _ _ _ ((A2.dshift.dsubst DSub.wk1).dsubst1 .one) at h
          have hAeq : (A2.dshift.dsubst DSub.wk1).dsubst1 .one = A2.dshift.dshift.dsubst1 .one := by
            simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
          rw [hAeq] at h; exact h)
      have hEq1 : ((qSq.dsubst (DSub.lift (DSub.single .one))).dsubst DSub.wk1).dsubst1 (.var 0) =
          qSq.dsubst (DSub.lift (DSub.single .one)) := by
        rw [Tm.dsubst1, Tm.dsubst_comp]
        have hi : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
          funext j; refine Fin.cases rfl (fun _ => rfl) j
        rw [hi, Tm.dsubst_id]
      rw [hEq1, Ty.dsubst1_dshift] at hBetaP
      exact h1.trans hBetaP
    exact hP1.trans hqAt1
  -- Assemble `isContr` pair and `equivTy` pair (both typing and congruence!)
  have hContrCod : TyWf S Φ Γ2
      (.pi fib.tshift (.pathP fib.dshift.tshift.tshift (.var 1) (.var 0))) := (isContr_tyWf hFib).inv_sigma.2
  have hContrSub : (Ty.pi fib.tshift (.pathP fib.dshift.tshift.tshift (.var 1) (.var 0))).tsubst1
      (.pair (.var 0) (.plam (Tm.var 0).dshift)) =
      .pi fib (.pathP fib.tshift.dshift (.pair (.var 1) (.plam (Tm.var 1).dshift)) (.var 0)) := by
    simp only [Ty.tsubst1, Ty.tsubst, Tm.tsubst, tsub_dshift_lift_single]
    congr 1
    · exact ty_tshift_tsubst1 fib _
    · congr 1
      rw [ty_tshift_lift_tsubst1, ty_dshift_tshift]
  have hContr : HasType S Φ (.snoc Γ A)
      (.pair (.pair (.var 0) (.plam (Tm.var 0).dshift)) (.lam fib (.plam (.pair xLine (.plam qSq)))))
      (isContr fib) :=
    .pair hFib hContrCod hCenter (by rw [hContrSub]; exact .lam hFib (.plam (TyWf.tshift hΓ1 hFib hFib).dshift hBodyFib hEnd0 hEnd1))
  have hContrEq : TmEq S Φ (.snoc Γ A)
      (.pair (.pair (.var 0) (.plam (Tm.var 0).dshift)) (.lam fib (.plam (.pair xLine (.plam qSq)))))
      (.pair (.pair (.var 0) (.plam (Tm.var 0).dshift)) (.lam fibB (.plam (.pair xLineB (.plam qSqB)))))
      (isContr fib) :=
    .pair_cong hFib hContrCod (.refl hCenter)
      (by rw [hContrSub]; exact .lam_cong hFib hFibEq (.plam_cong (TyWf.tshift hΓ1 hFib hFib).dshift hBodyFibEq hEnd0 hEnd1))
  have hEquivCod : TyWf S Φ (.snoc Γ (.pi A A.tshift)) (isEquivTy A.tshift A.tshift (.var 0)) :=
    (equivTy_tyWf hA hA).inv_sigma.2
  have hEqSub : (isEquivTy A.tshift A.tshift (.var 0)).tsubst1 idFn = isEquivTy A A idFn := by
    rw [Ty.tsubst1, isEquivTy_tsubst, ty_tshift_tsubst_single]; rfl
  refine ⟨.pair hFun hEquivCod hidFn (by rw [hEqSub]; exact .lam hA hContr),
          .pair_cong hFun hEquivCod hidFnEq (by rw [hEqSub]; exact .lam_cong hA hAB hContrEq),
          TmEq.sigma_fst_beta hFun hEquivCod hidFn (by rw [hEqSub]; exact .lam hA hContr)⟩

theorem idEquiv_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (hA : TyWf S Φ Γ A) : HasType S Φ Γ (idEquiv A) (equivTy A A) :=
  (idEquiv_core hA (.refl hA)).1

theorem idEquiv_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hA : TyWf S Φ Γ A) (hAB : TyEq S Φ Γ A B) :
    TmEq S Φ Γ (idEquiv A) (idEquiv B) (equivTy A A) :=
  (idEquiv_core hA hAB).2.1

theorem idEquiv_fst_beta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (hA : TyWf S Φ Γ A) : TmEq S Φ Γ (.fst (idEquiv A)) (.lam A (.var 0)) (.pi A A.tshift) :=
  (idEquiv_core hA (.refl hA)).2.2

/-! ### `comGlueReduct` (§2.11) and `comUReduct` (§2.12) Typing -/

private theorem glueToFiber_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {α : Cof d} {T B : Ty d n} {f g : Tm d n}
    (hT : TyWf S (α :: Φ) Γ T) (hB : TyWf S Φ Γ B)
    (hf : HasType S (α :: Φ) Γ f (equivTy T B)) (hg : HasType S Φ Γ g (.glue α T f B)) :
    HasType S (α :: Φ) Γ (glueToFiber α f B g) (hfiber T B (.fst f) (.unglue α f B g)) := by
  have hΦα : CofEntails (α :: Φ) α := .head Φ α
  have hT' := hT.faceCons α
  have hB' := hB.faceCons α
  have hf' := hf.faceCons α
  have hg' := hg.faceCons α
  have hGlueFace : TyEq S (α :: Φ) Γ (.glue α T f B) T := .glue_face hΦα hT' hB' hf'
  have hgT : HasType S (α :: Φ) Γ g T := .conv hg' hGlueFace
  have hung : HasType S (α :: Φ) Γ (.unglue α f B g) B := .unglue hT' hB' hf' hg'
  have hungFace : TmEq S (α :: Φ) Γ (.unglue α f B g) (.app (.fst f) g) B :=
    .unglue_face hΦα hT' hB' hf' hg'
  have hPath : HasType S (α :: Φ) Γ (.plam (Tm.unglue α f B g).dshift)
      (.pathP B.dshift (.app (.fst f) g) (.unglue α f B g)) :=
    .plam hB'.dshift hung.dshift
      (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact hungFace)
      (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl hung)
  have hFib : TyWf S (α :: Φ) Γ (hfiber T B (.fst f) (.unglue α f B g)) :=
    hfiber_tyWf hT hB' (.fst hf) hung
  exact .pair hT hFib.inv_sigma.2 hgT (by rw [hfiber_cod_tsubst1]; exact hPath)

private theorem contrExtend_hasType_and_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {c x : Tm d n} {β : Cof d}
    (hA : TyWf S Φ Γ A) (hc : HasType S Φ Γ c (isContr A)) (hx : HasType S (β :: Φ) Γ x A) :
    HasType S Φ Γ (contrExtend A c β x) A ∧
    TmEq S (β :: Φ) Γ (contrExtend A c β x) x A := by
  have hApp : HasType S (β :: Φ) Γ (.app (.snd c) x) (.pathP A.dshift (.fst c) x) :=
    isContr_app_snd (hc.faceCons β) hx
  have hTube : HasType S (β.dshift :: Φ.dshift) Γ.dshift
      (.papp (.app (Tm.snd c).dshift x.dshift) (.var 0)) A.dshift := by
    have h := HasType.papp hApp.dshift (.var 0)
    rw [ty_dshift_lift_dsubst1_var0] at h; exact h
  have hCap : TmEq S (β :: Φ) Γ
      ((Tm.papp (.app (Tm.snd c).dshift x.dshift) (.var 0)).dsubst1 .zero)
      (.fst c) (A.dshift.dsubst1 .zero) := by
    have h := TmEq.papp_zero hApp
    have heq : (Tm.papp (.app (Tm.snd c).dshift x.dshift) (.var 0)).dsubst1 .zero =
        .papp (.app (.snd c) x) .zero := by
      change Tm.papp (.app ((Tm.snd c).dshift.dsubst1 .zero) (x.dshift.dsubst1 .zero)) .zero = _
      rw [Tm.dsubst1_dshift, Tm.dsubst1_dshift]
    rw [heq]; exact h
  have hTy : HasType S Φ Γ (contrExtend A c β x) A := by
    have h := HasType.com (r := .zero) (r' := .one) hA.dshift hTube
      (by rw [Ty.dsubst1_dshift]; exact .fst hc) hCap
    rw [Ty.dsubst1_dshift] at h; exact h
  have hFace : TmEq S (β :: Φ) Γ (contrExtend A c β x) x A := by
    have h1 := TmEq.com_face (r' := .one) (.head Φ β)
      (hA.dshift.faceCut (FaceEntails.tail _ _).lift)
      (hTube.faceCut (FaceEntails.tail _ _).lift.cons)
      (by rw [Ty.dsubst1_dshift]; exact (HasType.fst hc).faceCons β)
      (hCap.faceCut (FaceEntails.tail _ _).cons)
    rw [Ty.dsubst1_dshift] at h1
    have heq : (Tm.papp (.app (Tm.snd c).dshift x.dshift) (.var 0)).dsubst1 .one =
        .papp (.app (.snd c) x) .one := by
      change Tm.papp (.app ((Tm.snd c).dshift.dsubst1 .one) (x.dshift.dsubst1 .one)) .one = _
      rw [Tm.dsubst1_dshift, Tm.dsubst1_dshift]
    rw [heq] at h1
    have h2 := TmEq.papp_one hApp
    rw [Ty.dsubst1_dshift] at h2
    exact h1.trans h2
  exact ⟨hTy, hFace⟩

private theorem wglue_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {α β : Cof d} {T B : Ty d n} {f h b g : Tm d n}
    (hT : TyWf S (α :: Φ) Γ T) (hB : TyWf S Φ Γ B)
    (hf : HasType S (α :: Φ) Γ f (equivTy T B))
    (hb : HasType S Φ Γ b B)
    (hh : HasType S (α :: Φ) Γ h (hfiber T B (.fst f) b))
    (hg : HasType S (β :: Φ) Γ g (.glue α T f B))
    (hh_eq : TmEq S (α :: β :: Φ) Γ h (glueToFiber α f B g) (hfiber T B (.fst f) b))
    (hb_eq : TmEq S (β :: Φ) Γ b (.unglue α f B g) B) :
    HasType S Φ Γ (wglue α T f B h b β g) (.glue α T f B) := by
  have hFstH : HasType S (α :: Φ) Γ (.fst h) T := .fst hh
  have hSndH : HasType S (α :: Φ) Γ (.snd h) (.pathP B.dshift (.app (.fst f) (.fst h)) b) :=
    hfiber_snd hh
  have hung : HasType S (β :: Φ) Γ (.unglue α f B g) B :=
    .unglue (hT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hB.faceCons β)
      (hf.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      hg
  have hPappH : HasType S (α.dshift :: Φ.dshift) Γ.dshift (.papp (Tm.snd h).dshift (.var 0)) B.dshift := by
    have hp := HasType.papp hSndH.dshift (.var 0)
    rw [ty_dshift_lift_dsubst1_var0] at hp; exact hp
  -- Overlap on `α.dshift :: β.dshift :: Φ.dshift`: `papp (snd h) i ≡ (unglue α f B g).dshift`
  have hOvBase : TmEq S (α.dshift :: β.dshift :: Φ.dshift) Γ.dshift
      (.papp (Tm.snd h).dshift (.var 0)) (Tm.unglue α f B g).dshift B.dshift := by
    have hFibAB := hfiber_tyWf (hT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hB.faceCons β |>.faceCons α)
      (.fst (hf.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)))
      (hb.faceCons β |>.faceCons α)
    have hSndEq : TmEq S (α :: β :: Φ) Γ (.snd h) (.snd (glueToFiber α f B g))
        (.pathP B.dshift (.app (.fst f) (.fst h)) b) := by
      have hs := TmEq.snd_cong hh_eq
      rw [hfiber_cod_tsubst1] at hs; exact hs
    have hSndBeta : TmEq S (α :: β :: Φ) Γ (.snd (glueToFiber α f B g))
        (.plam (Tm.unglue α f B g).dshift)
        (.pathP B.dshift (.app (.fst f) g) (.unglue α f B g)) := by
      have hΦα : CofEntails (α :: β :: Φ) α := .head _ _
      have hT_ab := hT.faceWeaken (Ψ := α :: β :: Φ) fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)
      have hB_ab := (hB.faceCons β).faceCons α
      have hf_ab := hf.faceWeaken (Ψ := α :: β :: Φ) fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)
      have hg_ab := hg.faceCons α
      have hT_ab' := hT_ab.faceCons α; have hf_ab' := hf_ab.faceCons α
      have hgT : HasType S (α :: β :: Φ) Γ g T := .conv hg_ab (.glue_face hΦα hT_ab' hB_ab hf_ab')
      have hung_ab : HasType S (α :: β :: Φ) Γ (.unglue α f B g) B := hung.faceCons α
      have hungFace : TmEq S (α :: β :: Φ) Γ (.unglue α f B g) (.app (.fst f) g) B :=
        .unglue_face hΦα hT_ab' hB_ab hf_ab' hg_ab
      have hPath : HasType S (α :: β :: Φ) Γ (.plam (Tm.unglue α f B g).dshift)
          (.pathP B.dshift (.app (.fst f) g) (.unglue α f B g)) :=
        .plam hB_ab.dshift hung_ab.dshift
          (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact hungFace)
          (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl hung_ab)
      have hFibU := hfiber_tyWf hT_ab hB_ab (.fst hf_ab) hung_ab
      have hs := TmEq.sigma_snd_beta hT_ab hFibU.inv_sigma.2 hgT (by rw [hfiber_cod_tsubst1]; exact hPath)
      rw [hfiber_cod_tsubst1] at hs; exact hs
    have hP1 : TmEq S (α.dshift :: β.dshift :: Φ.dshift) Γ.dshift
        (.papp (Tm.snd h).dshift (.var 0)) (.papp (Tm.snd (glueToFiber α f B g)).dshift (.var 0)) B.dshift := by
      have hp := TmEq.papp_cong hSndEq.dshift (.refl (.var 0))
      rw [ty_dshift_lift_dsubst1_var0] at hp; exact hp
    have hP2 : TmEq S (α.dshift :: β.dshift :: Φ.dshift) Γ.dshift
        (.papp (Tm.snd (glueToFiber α f B g)).dshift (.var 0))
        (.papp (Tm.plam (Tm.unglue α f B g).dshift).dshift (.var 0)) B.dshift := by
      have hp := TmEq.papp_cong hSndBeta.dshift (.refl (.var 0))
      rw [ty_dshift_lift_dsubst1_var0] at hp; exact hp
    have hP3 : TmEq S (α.dshift :: β.dshift :: Φ.dshift) Γ.dshift
        (.papp (Tm.plam (Tm.unglue α f B g).dshift).dshift (.var 0))
        (Tm.unglue α f B g).dshift B.dshift := by
      have hΦα : CofEntails (α :: β :: Φ) α := .head _ _
      have hT_ab := hT.faceWeaken (Ψ := α :: β :: Φ) fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)
      have hB_ab := (hB.faceCons β).faceCons α
      have hf_ab := hf.faceWeaken (Ψ := α :: β :: Φ) fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)
      have hung_ab : HasType S (α :: β :: Φ) Γ (.unglue α f B g) B := hung.faceCons α
      have hungFace : TmEq S (α :: β :: Φ) Γ (.unglue α f B g) (.app (.fst f) g) B :=
        .unglue_face hΦα (hT_ab.faceCons α) hB_ab (hf_ab.faceCons α) (hg.faceCons α)
      have hp := TmEq.papp_plam (.var 0) hB_ab.dshift.dshift hung_ab.dshift.dshift
        (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact hungFace.dshift)
        (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl hung_ab.dshift)
      have h2 : (Tm.unglue α f B g).dshift.dshift = (Tm.unglue α f B g).dshift.dsubst (DSub.lift DSub.shift) := by
        simp only [Tm.dshift, Tm.dsubst_comp]; congr 1
      rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift] at hp
      have hplam : (Tm.plam (Tm.unglue α f B g).dshift).dshift = .plam (Tm.unglue α f B g).dshift.dshift := by
        change Tm.plam ((Tm.unglue α f B g).dshift.dsubst (DSub.lift DSub.shift)) = _
        rw [← h2]
      rw [hplam]; exact hp
    exact hP1.trans (hP2.trans hP3)
  let tube : Tm (d + 1) n :=
    .split α.dshift (.papp (Tm.snd h).dshift (.var 0)) β.dshift (Tm.unglue α f B g).dshift
  have hTube : HasType S ((Cof.cor α β).dshift :: Φ.dshift) Γ.dshift tube B.dshift :=
    .split (.head _ _) (hB.dshift.faceCons _)
      (hPappH.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hung.dshift.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hOvBase.faceWeaken fun _ hm => by
        cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
  have hCap : TmEq S (.cor α β :: Φ) Γ (tube.dsubst1 .one) b (B.dshift.dsubst1 .one) := by
    rw [Ty.dsubst1_dshift]
    refine .split (.head Φ (.cor α β))
      (by have ht := hTube.dsubst1_face .one; rw [Ty.dsubst1_dshift] at ht; exact ht)
      (hb.faceCons _) ?_ ?_
    · have hs := (TmEq.split_l (.head _ _) (hB.dshift.faceCons _)
        (hPappH.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hung.dshift.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hOvBase.faceWeaken fun _ hm => by
          cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face .one
      rw [Ty.dsubst1_dshift] at hs
      have hp1 : (Tm.papp (Tm.snd h).dshift (.var 0)).dsubst1 .one = .papp (.snd h) .one := by
        change Tm.papp ((Tm.snd h).dshift.dsubst1 .one) .one = _
        rw [Tm.dsubst1_dshift]
      rw [hp1] at hs
      have hOne := TmEq.papp_one hSndH; rw [Ty.dsubst1_dshift] at hOne
      exact (hs.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)).trans
        (hOne.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
    · have hs := (TmEq.split_r (.head _ _) (hB.dshift.faceCons _)
        (hPappH.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hung.dshift.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hOvBase.faceWeaken fun _ hm => by
          cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face .one
      rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at hs
      exact (hs.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)).trans
        (hb_eq.sym.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
  have hBase : HasType S Φ Γ (.com B.dshift .one .zero (.cor α β) tube b) B := by
    have h := HasType.com (r := .one) (r' := .zero) hB.dshift hTube
      (by rw [Ty.dsubst1_dshift]; exact hb) hCap
    rw [Ty.dsubst1_dshift] at h; exact h
  have hBdry : TmEq S (α :: Φ) Γ (.app (.fst f) (.fst h))
      (.com B.dshift .one .zero (.cor α β) tube b) B := by
    have hCom := TmEq.com_face (r' := .zero) (.or_l (.head Φ α))
      (hB.dshift.faceCut (FaceEntails.tail _ _).lift)
      (hTube.faceCut (FaceEntails.tail _ _).lift.cons)
      (by rw [Ty.dsubst1_dshift]; exact hb.faceCons α)
      (hCap.faceCut (FaceEntails.tail _ _).cons)
    rw [Ty.dsubst1_dshift] at hCom
    have hSpl := (TmEq.split_l (.head _ _) (hB.dshift.faceCons _)
      (hPappH.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hung.dshift.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hOvBase.faceWeaken fun _ hm => by
        cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face .zero
    rw [Ty.dsubst1_dshift] at hSpl
    have hp0 : (Tm.papp (Tm.snd h).dshift (.var 0)).dsubst1 .zero = .papp (.snd h) .zero := by
      change Tm.papp ((Tm.snd h).dshift.dsubst1 .zero) .zero = _
      rw [Tm.dsubst1_dshift]
    rw [hp0] at hSpl
    have hZero := TmEq.papp_zero hSndH; rw [Ty.dsubst1_dshift] at hZero
    exact (hCom.trans ((hSpl.faceCut (fun _ hm => by cases hm with | head => exact .head _ _ | tail _ ht => exact .hyp (.tail _ ht))).trans hZero)).sym
  exact .glueTm hT hB hf hFstH hBase hBdry

private theorem icomGlue_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {f : Tm (d + 1) n}
    {r r' : Dim d} {c : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hT : TyWf S (α :: Φ.dshift) Γ.dshift T)
    (hB : TyWf S Φ.dshift Γ.dshift B)
    (hf : HasType S (α :: Φ.dshift) Γ.dshift f (equivTy T B))
    (ht : HasType S (c.dshift :: Φ.dshift) Γ.dshift t (.glue α T f B))
    (hb : HasType S Φ Γ b ((Ty.glue α T f B).dsubst1 r))
    (hcap : TmEq S (c :: Φ) Γ (t.dsubst1 r) b ((Ty.glue α T f B).dsubst1 r)) :
    HasType S Φ Γ (icomGlue α T f B r r' c t b) ((Ty.glue α T f B).dsubst1 r') := by
  let α' := α.dsubst1 r'
  let T' := T.dsubst1 r'
  let f' := f.dsubst1 r'
  let B' := B.dsubst1 r'
  let αr := α.dsubst1 r
  let Tr := T.dsubst1 r
  let fr := f.dsubst1 r
  let Br := B.dsubst1 r
  have hSubFace : ∀ (r0 : Dim d), FaceCtx.dsubst (DSub.single r0) (α :: Φ.dshift) = (α.dsubst1 r0) :: Φ := fun r0 => by
    change (α.dsubst1 r0) :: (Φ.dshift.dsubst (DSub.single r0)) = _
    rw [faceCtx_dsubst1_dshift]
  have hSubCtx : ∀ (r0 : Dim d), Γ.dshift.dsubst (DSub.single r0) = Γ := fun r0 => by
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
  have hT_at : ∀ r0 : Dim d, TyWf S (α.dsubst1 r0 :: Φ) Γ (T.dsubst1 r0) := fun r0 => by
    have h := hT.dsubst (DSub.single r0); rw [hSubFace, hSubCtx] at h; exact h
  have hf_at : ∀ r0 : Dim d, HasType S (α.dsubst1 r0 :: Φ) Γ (f.dsubst1 r0) (equivTy (T.dsubst1 r0) (B.dsubst1 r0)) := fun r0 => by
    have h := hf.dsubst (DSub.single r0); rw [hSubFace, hSubCtx, equivTy_dsubst] at h; exact h
  have hT' : TyWf S (α' :: Φ) Γ T' := hT_at r'
  have hB' : TyWf S Φ Γ B' := hB.dsubst1 r'
  have hf' : HasType S (α' :: Φ) Γ f' (equivTy T' B') := hf_at r'
  have hTr : TyWf S (αr :: Φ) Γ Tr := hT_at r
  have hBr : TyWf S Φ Γ Br := hB.dsubst1 r
  have hfr : HasType S (αr :: Φ) Γ fr (equivTy Tr Br) := hf_at r
  -- `b' : B'`
  have hungT : HasType S (c.dshift :: Φ.dshift) Γ.dshift (.unglue α f B t) B :=
    .unglue
      (hT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hB.faceCons c.dshift)
      (hf.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      ht
  have hungB : HasType S Φ Γ (.unglue αr fr Br b) Br := .unglue hTr hBr hfr hb
  have hungCap : TmEq S (c :: Φ) Γ ((Tm.unglue α f B t).dsubst1 r) (.unglue αr fr Br b) Br := by
    change TmEq S (c :: Φ) Γ (.unglue αr fr Br (t.dsubst1 r)) (.unglue αr fr Br b) Br
    exact .unglue_cong (CofEq.refl _ _)
      (hTr.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (.refl (hBr.faceCons c))
      (.refl (hfr.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
      hcap
  let b' := Tm.com B r r' c (.unglue α f B t) (.unglue αr fr Br b)
  have hb' : HasType S Φ Γ b' B' := .com hB hungT hungB hungCap
  -- `g : Glue α' T' f' B'` under `δ := c ∨ (r = r')`
  let δ : Cof d := .cor c (.ceq r r')
  let g : Tm d n := .split c (t.dsubst1 r') (.ceq r r') b
  have hGlue_rr' : TyEq S (.ceq r r' :: Φ) Γ (.glue αr Tr fr Br) (.glue α' T' f' B') :=
    ((TyWf.glue hT hB hf).faceCut (FaceEntails.tail Φ (.ceq r r')).lift).dsubst1_cong (.head Φ (.ceq r r'))
  have htr' : HasType S (c :: Φ) Γ (t.dsubst1 r') (.glue α' T' f' B') := ht.dsubst1_face r'
  have hbr' : HasType S (.ceq r r' :: Φ) Γ b (.glue α' T' f' B') := .conv (hb.faceCons _) hGlue_rr'
  have hGov : TmEq S (c :: .ceq r r' :: Φ) Γ (t.dsubst1 r') b (.glue α' T' f' B') := by
    have htr_r' : TmEq S (c :: .ceq r r' :: Φ) Γ (t.dsubst1 r) (t.dsubst1 r') (.glue αr Tr fr Br) :=
      (ht.faceCut (FaceEntails.tail Φ (.ceq r r')).lift.cons).dsubst1_face_cong (.hyp (.tail _ (.head _)))
    have htr_r'_conv : TmEq S (c :: .ceq r r' :: Φ) Γ (t.dsubst1 r) (t.dsubst1 r') (.glue α' T' f' B') :=
      .conv htr_r' (hGlue_rr'.faceWeaken fun _ hm => by cases hm with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ h))
    have hcap_conv : TmEq S (c :: .ceq r r' :: Φ) Γ (t.dsubst1 r) b (.glue α' T' f' B') :=
      .conv (hcap.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
        (hGlue_rr'.faceWeaken fun _ hm => by cases hm with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ h))
    exact htr_r'_conv.sym.trans hcap_conv
  have hg : HasType S (δ :: Φ) Γ g (.glue α' T' f' B') :=
    .split (.head Φ δ) (.glue (hT'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hB'.faceCons δ) (hf'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
      (htr'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hbr'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hGov.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
  -- `hb_eq : TmEq (δ :: Φ) Γ b' (.unglue α' f' B' g) B'`
  have hT'_δ := hT'.faceWeaken (Ψ := α' :: δ :: Φ) fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)
  have hf'_δ := hf'.faceWeaken (Ψ := α' :: δ :: Φ) fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)
  have hungG : HasType S (δ :: Φ) Γ (.unglue α' f' B' g) B' := .unglue hT'_δ (hB'.faceCons δ) hf'_δ hg
  have hb_eq : TmEq S (δ :: Φ) Γ b' (.unglue α' f' B' g) B' := by
    refine .split (.head Φ δ) (hb'.faceCons δ) hungG ?_ ?_
    · have h1 : TmEq S (c :: δ :: Φ) Γ b' (.unglue α' f' B' (t.dsubst1 r')) B' :=
        TmEq.com_face (.head _ c)
          (hB.faceCut (FaceEntails.tail _ _).lift |>.faceCut (FaceEntails.tail _ _).lift)
          (hungT.faceCut (FaceEntails.tail _ _).lift.cons |>.faceCut (FaceEntails.tail _ _).lift.cons)
          (hungB.faceCons δ |>.faceCons c)
          (hungCap.faceCut (FaceEntails.tail _ _).cons |>.faceCut (FaceEntails.tail _ _).cons)
      have h2 : TmEq S (c :: δ :: Φ) Γ g (t.dsubst1 r') (.glue α' T' f' B') :=
        TmEq.split_l (.head _ c)
          (.glue (hT'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
            (hB'.faceCons δ |>.faceCons c)
            (hf'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
          (htr'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
          (hbr'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
          (hGov.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ (.tail _ h))))
      have h3 : TmEq S (c :: δ :: Φ) Γ (.unglue α' f' B' g) (.unglue α' f' B' (t.dsubst1 r')) B' :=
        .unglue_cong (CofEq.refl _ _)
          (hT'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
          (.refl (hB'.faceCons δ |>.faceCons c))
          (.refl (hf'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
          h2
      exact h1.trans h3.sym
    · have h1 : TmEq S (.ceq r r' :: δ :: Φ) Γ b' (.unglue αr fr Br b) B' :=
        TmEq.com_refl (.head _ _)
          (hB.faceCut (FaceEntails.tail _ _).lift |>.faceCut (FaceEntails.tail _ _).lift)
          (hungT.faceCut (FaceEntails.tail _ _).lift.cons |>.faceCut (FaceEntails.tail _ _).lift.cons)
          (hungB.faceCons δ |>.faceCons _)
          (hungCap.faceCut (FaceEntails.tail _ _).cons |>.faceCut (FaceEntails.tail _ _).cons)
      have h2 : TmEq S (.ceq r r' :: δ :: Φ) Γ g b (.glue α' T' f' B') :=
        TmEq.split_r (.head _ _)
          (.glue (hT'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
            (hB'.faceCons δ |>.faceCons _)
            (hf'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
          (htr'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
          (hbr'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
          (hGov.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ (.tail _ h))))
      have hα_eq : CofEq (.ceq r r' :: δ :: Φ) αr α' := Cof.dsubst_cong (DSubEq.single (.head _ _)) α
      have hB_eq : TyEq S (.ceq r r' :: δ :: Φ) Γ Br B' :=
        ((hB.faceCut (FaceEntails.tail Φ δ).lift).faceCut (FaceEntails.tail (δ :: Φ) (.ceq r r')).lift).dsubst1_cong (.head _ _)
      have hf_eq : TmEq S (αr :: .ceq r r' :: δ :: Φ) Γ fr f' (equivTy Tr Br) := by
        have h := hf.dsubst_cong (Ψ := αr :: .ceq r r' :: δ :: Φ) (σ₁ := DSub.single r) (σ₂ := DSub.single r')
          (by rw [hSubFace]; intro χ hm; cases hm with | head => exact .head _ _ | tail _ h' => exact .hyp (.tail _ (.tail _ (.tail _ h'))))
          (DSubEq.single (.hyp (.tail _ (.head _))))
        rw [hSubCtx, equivTy_dsubst] at h; exact h
      have hUngEq : TmEq S (.ceq r r' :: δ :: Φ) Γ (.unglue αr fr Br b) (.unglue α' f' B' b) Br :=
        .unglue_cong hα_eq
          (hTr.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
          hB_eq hf_eq (.refl (hb.faceCons δ |>.faceCons _))
      have hUngG : TmEq S (.ceq r r' :: δ :: Φ) Γ (.unglue α' f' B' g) (.unglue α' f' B' b) B' :=
        .unglue_cong (CofEq.refl _ _)
          (hT'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
          (.refl (hB'.faceCons δ |>.faceCons _))
          (.refl (hf'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
          h2
      exact h1.trans ((TmEq.conv hUngEq hB_eq).trans hUngG.sym)
  -- `contrExtend` under `α' :: Φ`
  let Afib := hfiber T' B' (.fst f') b'
  have hAfib : TyWf S (α' :: Φ) Γ Afib := hfiber_tyWf hT' (hB'.faceCons α') (.fst hf') (hb'.faceCons α')
  have hContr : HasType S (α' :: Φ) Γ (.app (.snd f') b') (isContr Afib) :=
    isEquivTy_app (equivTy_snd hf') (hb'.faceCons α')
  have hG2F : HasType S (δ :: α' :: Φ) Γ (glueToFiber α' f' B' g) Afib := by
    have h1 := glueToFiber_hasType hT'_δ (hB'.faceCons δ) hf'_δ hg
    have hFibEq : TyEq S (α' :: δ :: Φ) Γ (hfiber T' B' (.fst f') (.unglue α' f' B' g)) Afib :=
      hfiber_cong hT'_δ (.refl hT'_δ) (.refl (hB'.faceCons δ |>.faceCons α'))
        (.refl (.fst hf'_δ)) (hb_eq.sym.faceCons α')
    exact (HasType.conv h1 hFibEq).faceWeaken fun _ hm => by
      cases hm with | head => exact .tail _ (.head _) | tail _ h2 => cases h2 with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)
  have ⟨hH, hH_face⟩ := contrExtend_hasType_and_face hAfib hContr hG2F
  have hH_eq : TmEq S (α' :: δ :: Φ) Γ (contrExtend Afib (.app (.snd f') b') δ (glueToFiber α' f' B' g))
      (glueToFiber α' f' B' g) Afib :=
    hH_face.faceWeaken fun _ hm => by
      cases hm with | head => exact .tail _ (.head _) | tail _ h2 => cases h2 with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)
  exact wglue_hasType hT' hB' hf' hb' hH hg hH_eq hb_eq

theorem comGlueReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {f : Tm (d + 1) n}
    {r r' : Dim d} {c : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hT : TyWf S (α :: Φ.dshift) Γ.dshift T)
    (hB : TyWf S Φ.dshift Γ.dshift B)
    (hf : HasType S (α :: Φ.dshift) Γ.dshift f (equivTy T B))
    (ht : HasType S (c.dshift :: Φ.dshift) Γ.dshift t (.glue α T f B))
    (hb : HasType S Φ Γ b ((Ty.glue α T f B).dsubst1 r))
    (hcap : TmEq S (c :: Φ) Γ (t.dsubst1 r) b ((Ty.glue α T f B).dsubst1 r)) :
    HasType S Φ Γ (comGlueReduct α T f B r r' c t b) ((Ty.glue α T f B).dsubst1 r') := by
  have hSubFace : ∀ (r0 : Dim d), FaceCtx.dsubst (DSub.single r0) (α :: Φ.dshift) = (α.dsubst1 r0) :: Φ := fun r0 => by
    change (α.dsubst1 r0) :: (Φ.dshift.dsubst (DSub.single r0)) = _
    rw [faceCtx_dsubst1_dshift]
  have hSubCtx : ∀ (r0 : Dim d), Γ.dshift.dsubst (DSub.single r0) = Γ := fun r0 => by
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
  have hWk1_ctx : Γ.dshift.dsubst DSub.wk1 = Γ.dshift.dshift := by
    simp only [Ctx.dshift, Ctx.dsubst_comp, dsub_wk1_shift]
  have hWk1_face : FaceCtx.dsubst DSub.wk1 Φ.dshift = Φ.dshift.dshift :=
    faceCtx_wk1_dshift Φ
  have hCall_dshift : (Cof.call α).dshift = .call (α.dsubst DSub.wk1) := rfl
  -- Entailment of `α` under `(Cof.call α).dshift :: Φ.dshift`
  have hCall_ent_α : CofEntails ((Cof.call α).dshift :: Φ.dshift) α := by
    have h := CofEntails.all_elim (.var 0) (.head Φ.dshift (Cof.call α).dshift)
    have heq : (α.dsubst DSub.wk1).dsubst1 (.var 0) = α := by
      rw [Cof.dsubst1, Cof.dsubst_comp]
      have hi : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hi, Cof.dsubst_id]
    change CofEntails ((Cof.call α).dshift :: Φ.dshift) ((α.dsubst DSub.wk1).dsubst1 (.var 0)) at h
    rw [heq] at h; exact h
  have hCall_ent_αwk : CofEntails ((Cof.call α).dshift.dshift :: Φ.dshift.dshift) (α.dsubst DSub.wk1) := by
    have h := CofEntails.all_elim (.var 0) (.head Φ.dshift.dshift (Cof.call α).dshift.dshift)
    have h2 : ((α.dsubst DSub.wk1).dsubst DSub.wk1).dsubst1 (.var 0) = α.dsubst DSub.wk1 := by
      rw [Cof.dsubst1, Cof.dsubst_comp]
      have hi : DSub.comp (DSub.single (d := d + 2) (.var 0)) DSub.wk1 = DSub.id := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hi, Cof.dsubst_id]
    change CofEntails ((Cof.call α).dshift.dshift :: Φ.dshift.dshift) (((α.dsubst DSub.wk1).dsubst DSub.wk1).dsubst1 (.var 0)) at h
    rw [h2] at h; exact h
  have hCall_ent_αr : CofEntails (Cof.call α :: Φ) (α.dsubst1 r) :=
    .all_elim r (.head Φ (.call α))
  -- Build `fillT` under `(Cof.call α).dshift :: Φ.dshift`
  have hTwk : TyWf S ((Cof.call α).dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift (T.dsubst DSub.wk1) := by
    have h := hT.dsubst DSub.wk1
    change TyWf S ((α.dsubst DSub.wk1) :: (Φ.dshift.dsubst DSub.wk1)) _ _ at h
    rw [hWk1_face, hWk1_ctx] at h
    exact h.faceCut (fun _ hm => by cases hm with | head => exact hCall_ent_αwk | tail _ h' => exact .hyp (.tail _ h'))
  have hBwk : TyWf S ((Cof.call α).dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift (B.dsubst DSub.wk1) := by
    have h := hB.dsubst DSub.wk1; rw [hWk1_face, hWk1_ctx] at h; exact h.faceCons _
  have hfwk : HasType S ((Cof.call α).dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (f.dsubst DSub.wk1) (equivTy (T.dsubst DSub.wk1) (B.dsubst DSub.wk1)) := by
    have h := hf.dsubst DSub.wk1
    change HasType S ((α.dsubst DSub.wk1) :: (Φ.dshift.dsubst DSub.wk1)) _ _ _ at h
    rw [hWk1_face, hWk1_ctx, equivTy_dsubst] at h
    exact h.faceCut (fun _ hm => by cases hm with | head => exact hCall_ent_αwk | tail _ h' => exact .hyp (.tail _ h'))
  have hGlueFaceWk : TyEq S ((Cof.call α).dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (.glue (α.dsubst DSub.wk1) (T.dsubst DSub.wk1) (f.dsubst DSub.wk1) (B.dsubst DSub.wk1))
      (T.dsubst DSub.wk1) :=
    .glue_face hCall_ent_αwk (hTwk.faceCons _) hBwk (hfwk.faceCons _)
  have htwk : HasType S (c.dshift.dshift :: (Cof.call α).dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (t.dsubst DSub.wk1) (T.dsubst DSub.wk1) := by
    have h := ht.dsubst DSub.wk1
    change HasType S ((c.dshift.dsubst DSub.wk1) :: (Φ.dshift.dsubst DSub.wk1)) _ _ _ at h
    have hcEq : c.dshift.dsubst DSub.wk1 = c.dshift.dshift := by
      simp only [Cof.dshift, Cof.dsubst_comp]; congr 1
    rw [hcEq, hWk1_face, hWk1_ctx] at h
    exact .conv (h.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
      (hGlueFaceWk.faceCons _)
  have hTr : TyWf S (α.dsubst1 r :: Φ) Γ (T.dsubst1 r) := by
    have h := hT.dsubst (DSub.single r); rw [hSubFace, hSubCtx] at h; exact h
  have hBr : TyWf S Φ Γ (B.dsubst1 r) := hB.dsubst1 r
  have hfr : HasType S (α.dsubst1 r :: Φ) Γ (f.dsubst1 r) (equivTy (T.dsubst1 r) (B.dsubst1 r)) := by
    have h := hf.dsubst (DSub.single r); rw [hSubFace, hSubCtx, equivTy_dsubst] at h; exact h
  have hGlueFaceR : TyEq S (Cof.call α :: Φ) Γ ((Ty.glue α T f B).dsubst1 r) (T.dsubst1 r) :=
    .glue_face hCall_ent_αr
      (hTr.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hBr.faceCons _)
      (hfr.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
  have hbT : HasType S (Cof.call α :: Φ) Γ b (T.dsubst1 r) := .conv (hb.faceCons _) hGlueFaceR
  have hT_rsh : (T.dsubst DSub.wk1).dsubst1 r.dshift = (T.dsubst1 r).dshift := by
    rw [Ty.dsubst1, Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, Ty.dsubst_comp]
    congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i
  have hT_var0 : (T.dsubst DSub.wk1).dsubst1 (.var 0) = T := by
    rw [Ty.dsubst1, Ty.dsubst_comp]
    have hi : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hi, Ty.dsubst_id]
  have ht_rsh : (t.dsubst DSub.wk1).dsubst1 r.dshift = (t.dsubst1 r).dshift := by
    rw [Tm.dsubst1, Tm.dsubst1, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_comp]
    congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i
  have hCapFill : TmEq S (c.dshift :: (Cof.call α).dshift :: Φ.dshift) Γ.dshift
      ((t.dsubst DSub.wk1).dsubst1 r.dshift) b.dshift ((T.dsubst DSub.wk1).dsubst1 r.dshift) := by
    rw [hT_rsh, ht_rsh]
    have hc1 := hcap.faceWeaken (Ψ := c :: Cof.call α :: Φ) fun _ hm => by
      cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)
    exact (TmEq.conv hc1 (hGlueFaceR.faceCons c)).dshift
  let fillT : Tm (d + 1) n :=
    .com (T.dsubst DSub.wk1) r.dshift (.var 0) c.dshift (t.dsubst DSub.wk1) b.dshift
  have hFillT_T : HasType S ((Cof.call α).dshift :: Φ.dshift) Γ.dshift fillT T := by
    have h := HasType.com (r := r.dshift) (r' := .var 0) hTwk htwk (by rw [hT_rsh]; exact hbT.dshift) hCapFill
    rw [hT_var0] at h; exact h
  have hGlueFaceI : TyEq S ((Cof.call α).dshift :: Φ.dshift) Γ.dshift (.glue α T f B) T :=
    .glue_face hCall_ent_α
      (hT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hB.faceCons _)
      (hf.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
  have hFillT : HasType S ((Cof.call α).dshift :: Φ.dshift) Γ.dshift fillT (.glue α T f B) :=
    .conv hFillT_T hGlueFaceI.sym
  -- Overlap `c.dshift :: (Cof.call α).dshift :: Φ.dshift`: `t ≡ fillT : Glue α T f B`
  have hOv : TmEq S (c.dshift :: (Cof.call α).dshift :: Φ.dshift) Γ.dshift t fillT (.glue α T f B) := by
    have hFace := TmEq.com_face (r' := .var 0) (.head _ c.dshift)
      (hTwk.faceCut (FaceEntails.tail _ _).lift)
      (htwk.faceCut (FaceEntails.tail _ _).lift.cons)
      (by rw [hT_rsh]; exact hbT.dshift.faceCons _)
      (hCapFill.faceCut (FaceEntails.tail _ _).cons)
    have ht_v0 : (t.dsubst DSub.wk1).dsubst1 (.var 0) = t := by
      rw [Tm.dsubst1, Tm.dsubst_comp]
      have hi : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hi, Tm.dsubst_id]
    rw [hT_var0, ht_v0] at hFace
    exact .conv hFace.sym (hGlueFaceI.sym.faceCons _)
  let tExt : Tm (d + 1) n := .split c.dshift t (Cof.call α).dshift fillT
  have hGlueWf : TyWf S Φ.dshift Γ.dshift (.glue α T f B) := .glue hT hB hf
  have htExt : HasType S ((Cof.cor c (.call α)).dshift :: Φ.dshift) Γ.dshift tExt (.glue α T f B) :=
    .split (.head _ _) (hGlueWf.faceCons _)
      (ht.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hFillT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hOv.faceWeaken fun _ hm => by
        cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
  -- Cap compatibility at `r` under `(c ∨ ∀i. α) :: Φ`
  have hCapExt : TmEq S (.cor c (.call α) :: Φ) Γ (tExt.dsubst1 r) b ((Ty.glue α T f B).dsubst1 r) := by
    refine .split (.head Φ (.cor c (.call α))) (htExt.dsubst1_face r) (hb.faceCons _) ?_ ?_
    · have hs := (TmEq.split_l (.head _ c.dshift) (hGlueWf.faceCons _)
        (ht.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
        (hFillT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
        (hOv.faceWeaken fun _ hm => by
          cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ h)))).dsubst1_face r
      exact (hs.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)).trans
        (hcap.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
    · have hs := (TmEq.split_r (.head _ (Cof.call α).dshift) (hGlueWf.faceCons _)
        (ht.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
        (hFillT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
        (hOv.faceWeaken fun _ hm => by
          cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ h)))).dsubst1_face r
      have hRefl : TmEq S (Cof.call α :: Φ) Γ (fillT.dsubst1 r) b (T.dsubst1 r) := by
        have hT_r : TyWf S ((Cof.call α).dshift :: Φ.dshift) Γ.dshift T :=
          hT.faceCut (fun _ hm => by cases hm with | head => exact hCall_ent_α | tail _ h => exact .hyp (.tail _ h))
        have ht_r : HasType S (c.dshift :: (Cof.call α).dshift :: Φ.dshift) Γ.dshift t T :=
          .conv (ht.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
            (hGlueFaceI.faceCons _)
        have hcap_r : TmEq S (c :: Cof.call α :: Φ) Γ (t.dsubst1 r) b (T.dsubst1 r) :=
          .conv (hcap.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
            (hGlueFaceR.faceCons c)
        have hEqFill : fillT.dsubst1 r = .com T r r c t b := by
          change Tm.com ((T.dsubst DSub.wk1).dsubst (DSub.lift (DSub.single r)))
            (r.dshift.dsubst1 r) ((Dim.var 0).dsubst1 r) (c.dshift.dsubst1 r)
            ((t.dsubst DSub.wk1).dsubst (DSub.lift (DSub.single r))) (b.dshift.dsubst1 r) = _
          rw [Dim.dsubst1_dshift, Cof.dsubst1_dshift, Tm.dsubst1_dshift,
              Ty.dsubst_comp, Tm.dsubst_comp]
          have h1 : DSub.comp (DSub.lift (DSub.single r)) DSub.wk1 = DSub.id := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [h1, Ty.dsubst_id, Tm.dsubst_id]; rfl
        rw [hEqFill]
        exact TmEq.com_refl (.refl r) hT_r ht_r hbT hcap_r
      exact (hs.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)).trans
        ((TmEq.conv hRefl hGlueFaceR.sym).faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
  exact icomGlue_hasType hT hB hf htExt hb hCapExt

theorem comUReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
    {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΓ : CtxWf S Φ Γ)
    (ht : HasType S (α.dshift :: Φ.dshift) Γ.dshift t (.u l))
    (hb : HasType S Φ Γ b (.u l))
    (hcap : TmEq S (α :: Φ) Γ (t.dsubst1 r) b (.u l)) :
    HasType S Φ Γ (comUReduct r r' α t b) (.u l) := by
  let A_line : Ty (d + 1) n := .el t
  let A_r' : Ty d n := .el (t.dsubst1 r')
  let f_j : Tm (d + 1) n :=
    .lam A_r'.dshift (Tm.coe (A_line.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))
  let f_r : Tm d n := .lam A_r' (Tm.coe A_line.tshift r' r (.var 0))
  let E_line : Ty (d + 1) n := isEquivTy A_r'.dshift A_line f_j
  let e_α : Tm d n := .pair f_r (Tm.coe E_line r' r (.snd (idEquiv A_r')))
  have hA_line : TyWf S (α.dshift :: Φ.dshift) Γ.dshift A_line := .el ht
  have ht_r' : HasType S (α :: Φ) Γ (t.dsubst1 r') (.u l) := ht.dsubst1_face r'
  have hA_r' : TyWf S (α :: Φ) Γ A_r' := .el ht_r'
  have hB_el : TyWf S Φ Γ (.el b) := .el hb
  have hAr_eq_B : TyEq S (α :: Φ) Γ (.el (t.dsubst1 r)) (.el b) := .el_cong hcap
  -- Type `f_j : A_r'.dshift → A_line.tshift` under `α.dshift :: Φ.dshift`
  have hΓα := hA_r'.ctxWf
  have hΓα1 : CtxWf S (α :: Φ) (.snoc Γ A_r') := .snoc hΓα hA_r'
  have hA_line_sh : TyWf S (α.dshift :: Φ.dshift) (.snoc Γ.dshift A_r'.dshift) A_line.tshift :=
    TyWf.tshift hΓα.dshift hA_r'.dshift hA_line
  have hA_wk : TyWf S (α.dshift.dshift :: Φ.dshift.dshift) (Ctx.snoc Γ.dshift A_r'.dshift).dshift
      (A_line.tshift.dsubst DSub.wk1) := by
    have h := hA_line_sh.dsubst DSub.wk1
    have h1 : FaceCtx.dsubst DSub.wk1 (α.dshift :: Φ.dshift) = α.dshift.dshift :: Φ.dshift.dshift := by
      change (α.dshift.dsubst DSub.wk1) :: (FaceCtx.dsubst DSub.wk1 Φ.dshift) = _
      rw [faceCtx_wk1_dshift]; simp only [Cof.dshift, Cof.dsubst_comp, dsub_wk1_shift]
    have h2 : (Ctx.snoc Γ.dshift A_r'.dshift).dsubst DSub.wk1 = (Ctx.snoc Γ.dshift A_r'.dshift).dshift := by
      simp only [Ctx.dshift, Ctx.dsubst, Ctx.dsubst_comp, Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
    rw [h1, h2] at h; exact h
  have hA_wk_r' : (A_line.tshift.dsubst DSub.wk1).dsubst1 r'.dshift = A_r'.dshift.tshift := by
    rw [Ty.dsubst1, Ty.dsubst_comp]
    have hi : DSub.comp (DSub.single r'.dshift) DSub.wk1 = DSub.comp DSub.shift (DSub.single r') := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hi, ← Ty.dsubst_comp]
    change (A_line.tshift.dsubst1 r').dshift = _
    rw [Ty.tshift, ← Ty.dsubst1_tren, ty_dshift_tshift]; rfl
  have hA_wk_v0 : (A_line.tshift.dsubst DSub.wk1).dsubst1 (.var 0) = A_line.tshift := by
    rw [Ty.dsubst1, Ty.dsubst_comp]
    have hi : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hi, Ty.dsubst_id]
  have hcoe_j : HasType S (α.dshift :: Φ.dshift) (.snoc Γ.dshift A_r'.dshift)
      (Tm.coe (A_line.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)) A_line.tshift := by
    have hBase_j : HasType S (α.dshift :: Φ.dshift) (.snoc Γ.dshift A_r'.dshift)
        (.var 0) ((A_line.tshift.dsubst DSub.wk1).dsubst1 r'.dshift) := by
      rw [hA_wk_r']; exact HasType.var (.snoc hΓα.dshift hA_r'.dshift) 0
    have hCap_j : TmEq S (.cbot :: α.dshift :: Φ.dshift) (.snoc Γ.dshift A_r'.dshift)
        (Tm.abort.dsubst1 r'.dshift) (.var 0) ((A_line.tshift.dsubst DSub.wk1).dsubst1 r'.dshift) :=
      .absurd (.head _ _)
        (.abort (.head _ _) (by rw [hA_wk_r']; exact (TyWf.tshift hΓα.dshift hA_r'.dshift hA_r'.dshift).faceCons _))
        (hBase_j.faceCons _)
    have h := HasType.com (r := r'.dshift) (r' := .var 0) (φ := .cbot) hA_wk
      (.abort (.head _ _) (hA_wk.faceCons _)) hBase_j hCap_j
    rw [hA_wk_v0] at h; exact h
  have hf_j : HasType S (α.dshift :: Φ.dshift) Γ.dshift f_j (.pi A_r'.dshift A_line.tshift) :=
    .lam hA_r'.dshift hcoe_j
  have hE_line : TyWf S (α.dshift :: Φ.dshift) Γ.dshift E_line :=
    isEquivTy_tyWf hA_r'.dshift hA_line hf_j
  -- Instantiate `f_j` at `r` (`f_r`) and at `r'` (agrees with `fst (idEquiv A_r')`)
  have hf_j_at : ∀ r0 : Dim d, f_j.dsubst1 r0 = .lam A_r' (Tm.coe A_line.tshift r' r0 (.var 0)) := fun r0 => by
    change Tm.lam (A_r'.dshift.dsubst1 r0)
      (Tm.com ((A_line.tshift.dsubst DSub.wk1).dsubst (DSub.lift (DSub.single r0)))
        (r'.dshift.dsubst1 r0) ((Dim.var 0).dsubst1 r0) (Cof.cbot.dsubst1 r0)
        Tm.abort (.var 0)) = _
    rw [Ty.dsubst1_dshift, Dim.dsubst1_dshift, Ty.dsubst_comp]
    have hi : DSub.comp (DSub.lift (DSub.single r0)) DSub.wk1 = DSub.id := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hi, Ty.dsubst_id]; rfl
  have hA_line_sh_at : ∀ r0 : Dim d, A_line.tshift.dsubst1 r0 = (Ty.el (t.dsubst1 r0)).tshift := fun r0 => by
    rw [Ty.tshift, ← Ty.dsubst1_tren]; rfl
  have hf_r_ty : HasType S (α :: Φ) Γ f_r (.pi A_r' (Ty.el (t.dsubst1 r)).tshift) := by
    have h := hf_j.dsubst1_face r
    rw [hf_j_at r] at h
    have hty : (Ty.pi A_r'.dshift A_line.tshift).dsubst1 r = .pi A_r' (Ty.el (t.dsubst1 r)).tshift := by
      change Ty.pi (A_r'.dshift.dsubst1 r) (A_line.tshift.dsubst1 r) = _
      rw [Ty.dsubst1_dshift, hA_line_sh_at r]
    rw [hty] at h; exact h
  have hf_r_B : HasType S (α :: Φ) Γ f_r (.pi A_r' (Ty.el b).tshift) :=
    .conv hf_r_ty (.pi hA_r' (.refl hA_r') (hAr_eq_B.tshift hΓα hA_r'))
  have hf_r'_eq : TmEq S (α :: Φ) Γ (f_j.dsubst1 r') (.fst (idEquiv A_r')) (.pi A_r' A_r'.tshift) := by
    rw [hf_j_at r']
    have hRefl : TmEq S (α :: Φ) (.snoc Γ A_r') (Tm.coe A_line.tshift r' r' (.var 0)) (.var 0) A_r'.tshift := by
      have hBase_r' : HasType S (α :: Φ) (.snoc Γ A_r') (.var 0) (A_line.tshift.dsubst1 r') := by
        rw [hA_line_sh_at r']; exact HasType.var hΓα1 0
      have hCap_r' : TmEq S (.cbot :: α :: Φ) (.snoc Γ A_r')
          (Tm.abort.dsubst1 r') (.var 0) (A_line.tshift.dsubst1 r') :=
        .absurd (.head _ _)
          (.abort (.head _ _) (by rw [hA_line_sh_at r']; exact (TyWf.tshift hΓα hA_r' hA_r').faceCons _))
          (hBase_r'.faceCons _)
      have h := TmEq.com_refl (.refl r') hA_line_sh
        (.abort (.head _ _) (hA_line_sh.faceCons _)) hBase_r' hCap_r'
      rw [hA_line_sh_at r'] at h; exact h
    have hLam : TmEq S (α :: Φ) Γ (.lam A_r' (Tm.coe A_line.tshift r' r' (.var 0))) (.lam A_r' (.var 0)) (.pi A_r' A_r'.tshift) :=
      .lam_cong hA_r' (.refl hA_r') hRefl
    exact hLam.trans (idEquiv_fst_beta hA_r').sym
  -- Transport `snd (idEquiv A_r')` along `E_line` from `r'` to `r`
  have hE_r' : TyEq S (α :: Φ) Γ (isEquivTy A_r' A_r' (.fst (idEquiv A_r'))) (E_line.dsubst1 r') := by
    have heq : E_line.dsubst1 r' = isEquivTy A_r' A_r' (f_j.dsubst1 r') := by
      simp only [E_line, isEquivTy_dsubst, Ty.dsubst1_dshift]; rfl
    rw [heq]
    have hfj_r' : HasType S (α :: Φ) Γ (f_j.dsubst1 r') (.pi A_r' A_r'.tshift) := by
      have h := hf_j.dsubst1_face r'
      change HasType S _ _ _ (.pi (A_r'.dshift.dsubst1 r') (A_line.tshift.dsubst1 r')) at h
      rw [Ty.dsubst1_dshift, hA_line_sh_at r'] at h; exact h
    exact (isEquivTy_cong hA_r' hA_r' (.refl hA_r') (.refl hA_r') hfj_r' hf_r'_eq).sym
  have hSndId_r' : HasType S (α :: Φ) Γ (.snd (idEquiv A_r')) (E_line.dsubst1 r') :=
    .conv (equivTy_snd (idEquiv_hasType hA_r')) hE_r'
  have hE_r'_wf : TyWf S (α :: Φ) Γ (E_line.dsubst1 r') := by
    have h := hE_line.dsubst (DSub.single r')
    change TyWf S ((α.dshift.dsubst1 r') :: (Φ.dshift.dsubst (DSub.single r'))) (Γ.dshift.dsubst (DSub.single r')) _ at h
    rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift] at h
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
    exact h
  have hCoeE : HasType S (α :: Φ) Γ (Tm.coe E_line r' r (.snd (idEquiv A_r'))) (E_line.dsubst1 r) :=
    .com hE_line (.abort (.head _ _) (hE_line.faceCons _)) hSndId_r'
      (.absurd (.head _ _) (.abort (.head _ _) (hE_r'_wf.faceCons _)) (hSndId_r'.faceCons _))
  have hE_r_eq : TyEq S (α :: Φ) Γ (E_line.dsubst1 r) (isEquivTy A_r' (.el b) f_r) := by
    have heq : E_line.dsubst1 r = isEquivTy A_r' (.el (t.dsubst1 r)) f_r := by
      rw [Ty.dsubst1, isEquivTy_dsubst]
      change isEquivTy (A_r'.dshift.dsubst1 r) (A_line.dsubst1 r) (f_j.dsubst1 r) = _
      rw [Ty.dsubst1_dshift, hf_j_at r]; rfl
    rw [heq]
    exact isEquivTy_cong hA_r' (.el (ht.dsubst1_face r)) (.refl hA_r') hAr_eq_B hf_r_ty (.refl hf_r_ty)
  have he_α : HasType S (α :: Φ) Γ e_α (equivTy A_r' (.el b)) := by
    have hEqWf := equivTy_tyWf hA_r' (hB_el.faceCons α)
    refine .pair hEqWf.inv_sigma.1 hEqWf.inv_sigma.2 hf_r_B ?_
    rw [Ty.tsubst1, isEquivTy_tsubst, ty_tshift_tsubst_single, ty_tshift_tsubst_single]
    exact .conv hCoeE hE_r_eq
  -- Assemble `split α (t[r']) (r = r') b : U l`
  let φ_u : Cof d := .cor α (.ceq r r')
  let t_split : Tm d n := .split α (t.dsubst1 r') (.ceq r r') b
  have ht_ov : TmEq S (α :: .ceq r r' :: Φ) Γ (t.dsubst1 r') b (.u l) := by
    have h1 : TmEq S (α :: .ceq r r' :: Φ) Γ (t.dsubst1 r) (t.dsubst1 r') (.u l) :=
      (ht.faceCut (FaceEntails.tail Φ (.ceq r r')).lift.cons).dsubst1_face_cong (.hyp (.tail _ (.head _)))
    exact h1.sym.trans (hcap.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
  have ht_split : HasType S (φ_u :: Φ) Γ t_split (.u l) :=
    .split (.head Φ φ_u) (.u l (hΓ.faceCons _))
      (ht_r'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hb.faceCons _ |>.faceCons _)
      (ht_ov.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
  -- Assemble `split α e_α (r = r') (idEquiv (El b)) : equivTy (El t_split) (El b)`
  have ht_split_l : TmEq S (α :: φ_u :: Φ) Γ t_split (t.dsubst1 r') (.u l) :=
    TmEq.split_l (.head _ α) (.u l (hΓ.faceCons _ |>.faceCons _))
      (ht_r'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
      (hb.faceCons _ |>.faceCons _ |>.faceCons _)
      (ht_ov.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ (.tail _ h))))
  have ht_split_r : TmEq S (.ceq r r' :: φ_u :: Φ) Γ t_split b (.u l) :=
    TmEq.split_r (.head _ _) (.u l (hΓ.faceCons _ |>.faceCons _))
      (ht_r'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
      (hb.faceCons _ |>.faceCons _ |>.faceCons _)
      (ht_ov.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ (.tail _ h))))
  have he_α' : HasType S (α :: φ_u :: Φ) Γ e_α (equivTy (.el t_split) (.el b)) :=
    .conv (he_α.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (equivTy_cong (hA_r'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
        (hB_el.faceCons _ |>.faceCons _) (.el_cong ht_split_l.sym) (.refl (hB_el.faceCons _ |>.faceCons _)))
  have hidB' : HasType S (.ceq r r' :: φ_u :: Φ) Γ (idEquiv (.el b)) (equivTy (.el t_split) (.el b)) :=
    .conv ((idEquiv_hasType hB_el).faceCons _ |>.faceCons _)
      (equivTy_cong (hB_el.faceCons _ |>.faceCons _) (hB_el.faceCons _ |>.faceCons _)
        (.el_cong ht_split_r.sym) (.refl (hB_el.faceCons _ |>.faceCons _)))
  -- Overlap `α :: (r = r') :: φ_u :: Φ`: `e_α ≡ idEquiv (.el b)`
  have he_ov : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ e_α (idEquiv (.el b)) (equivTy (.el t_split) (.el b)) := by
    have hW : FaceEntails (α :: .ceq r r' :: φ_u :: Φ) (α :: Φ) := fun _ hm => by
      cases hm with | head => exact .head _ _ | tail _ h => exact .hyp (.tail _ (.tail _ (.tail _ h)))
    have hW2 : FaceEntails (α :: .ceq r r' :: φ_u :: Φ) (α :: .ceq r r' :: Φ) := fun _ hm => by
      cases hm with | head => exact .head _ _ | tail _ h2 => cases h2 with | head => exact .hyp (.tail _ (.head _)) | tail _ h => exact .hyp (.tail _ (.tail _ (.tail _ h)))
    have hrr' : CofEntails (α :: .ceq r r' :: φ_u :: Φ) (.ceq r' r) :=
      CofEntails.symm (.hyp (.tail _ (.head _)))
    have hA_r'_ov : TyWf S (α :: .ceq r r' :: φ_u :: Φ) Γ A_r' := hA_r'.faceCut hW
    have hB_ov : TyWf S (α :: .ceq r r' :: φ_u :: Φ) Γ (.el b) := hB_el.faceCons _ |>.faceCons _ |>.faceCons _
    have hAr'_eq_B : TyEq S (α :: .ceq r r' :: φ_u :: Φ) Γ A_r' (.el b) := .el_cong (ht_ov.faceCut hW2)
    -- `f_r ≡ fst (idEquiv A_r')` under `r' = r` via `com_refl`!
    have hfr_eq_id : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ f_r (.fst (idEquiv A_r')) (.pi A_r' A_r'.tshift) := by
      have h1 : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (f_j.dsubst1 r') (f_j.dsubst1 r) (.pi A_r' A_r'.tshift) := by
        have hf_j_w := hf_j.faceCut hW.lift
        have h' := hf_j_w.dsubst1_cong hrr'
        have hty : (Ty.pi A_r'.dshift A_line.tshift).dsubst1 r' = .pi A_r' A_r'.tshift := by
          change Ty.pi (A_r'.dshift.dsubst1 r') (A_line.tshift.dsubst1 r') = _
          rw [Ty.dsubst1_dshift, hA_line_sh_at r']
        rw [hty] at h'; exact h'
      rw [hf_j_at r] at h1
      exact h1.sym.trans (hf_r'_eq.faceCut hW)
    -- `coe E_line r' r (snd (idEquiv A_r')) ≡ snd (idEquiv A_r')` via `com_refl`!
    have hCoe_eq_id : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ
        (Tm.coe E_line r' r (.snd (idEquiv A_r'))) (.snd (idEquiv A_r')) (E_line.dsubst1 r) := by
      have hE_w := hE_line.faceCut hW.lift
      have hSnd_w := hSndId_r'.faceCut hW
      exact TmEq.com_refl hrr' hE_w (.abort (.head _ _) (hE_w.faceCons _)) hSnd_w
        (.absurd (.head _ _) (.abort (.head _ _) ((hE_w.dsubst1 r').faceCons _)) (hSnd_w.faceCons _))
    -- Combine `e_α ≡ idEquiv A_r' : equivTy A_r' A_r'` via `sigma_eta`!
    have hEqTy_r' : TyEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (equivTy A_r' (.el b)) (equivTy A_r' A_r') :=
      equivTy_cong hA_r'_ov hB_ov (.refl hA_r'_ov) hAr'_eq_B.sym
    have he_α_Ar' : HasType S (α :: .ceq r r' :: φ_u :: Φ) Γ e_α (equivTy A_r' A_r') :=
      .conv (he_α.faceCut hW) hEqTy_r'
    have hid_Ar' : HasType S (α :: .ceq r r' :: φ_u :: Φ) Γ (idEquiv A_r') (equivTy A_r' A_r') :=
      idEquiv_hasType hA_r'_ov
    have hFun_ov := (equivTy_tyWf hA_r'_ov hA_r'_ov).inv_sigma
    have hfr_Ar' : HasType S (α :: .ceq r r' :: φ_u :: Φ) Γ f_r (.pi A_r' A_r'.tshift) :=
      .conv (hf_r_B.faceCut hW) (.pi hA_r'_ov (.refl hA_r'_ov) (hAr'_eq_B.sym.tshift hA_r'_ov.ctxWf hA_r'_ov))
    have hCoe_Ar' : HasType S (α :: .ceq r r' :: φ_u :: Φ) Γ (Tm.coe E_line r' r (.snd (idEquiv A_r')))
        ((isEquivTy A_r'.tshift A_r'.tshift (.var 0)).tsubst1 f_r) := by
      rw [Ty.tsubst1, isEquivTy_tsubst, ty_tshift_tsubst_single]
      exact .conv (hCoeE.faceCut hW) ((hE_r_eq.faceCut hW).trans
        (isEquivTy_cong hA_r'_ov hB_ov (.refl hA_r'_ov) hAr'_eq_B.sym (hf_r_B.faceCut hW) (.refl (hf_r_B.faceCut hW))))
    have hFstEq : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (.fst e_α) (.fst (idEquiv A_r')) (.pi A_r' A_r'.tshift) :=
      (TmEq.sigma_fst_beta hFun_ov.1 hFun_ov.2 hfr_Ar' hCoe_Ar').trans hfr_eq_id
    have hSndBeta := TmEq.sigma_snd_beta hFun_ov.1 hFun_ov.2 hfr_Ar' hCoe_Ar'
    have hSndTyEq : TyEq S (α :: .ceq r r' :: φ_u :: Φ) Γ
        ((isEquivTy A_r'.tshift A_r'.tshift (.var 0)).tsubst1 f_r)
        ((isEquivTy A_r'.tshift A_r'.tshift (.var 0)).tsubst1 (.fst e_α)) :=
      TyEq.tsubst1_cong hA_r'_ov.ctxWf hFun_ov.2 hfr_Ar'
        (TmEq.sigma_fst_beta hFun_ov.1 hFun_ov.2 hfr_Ar' hCoe_Ar').sym
    have hE_r_to_f : TyEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (E_line.dsubst1 r)
        ((isEquivTy A_r'.tshift A_r'.tshift (.var 0)).tsubst1 f_r) := by
      rw [Ty.tsubst1, isEquivTy_tsubst, ty_tshift_tsubst_single]
      exact (hE_r_eq.faceCut hW).trans
        (isEquivTy_cong hA_r'_ov hB_ov (.refl hA_r'_ov) hAr'_eq_B.sym (hf_r_B.faceCut hW) (.refl (hf_r_B.faceCut hW)))
    have hSndEq : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (.snd e_α) (.snd (idEquiv A_r'))
        ((isEquivTy A_r'.tshift A_r'.tshift (.var 0)).tsubst1 (.fst e_α)) :=
      .conv (hSndBeta.trans (.conv hCoe_eq_id hE_r_to_f)) hSndTyEq
    have he_eq_idAr' : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ e_α (idEquiv A_r') (equivTy A_r' A_r') :=
      .sigma_eta he_α_Ar' hid_Ar' hFstEq hSndEq
    have hid_eq : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (idEquiv A_r') (idEquiv (.el b)) (equivTy A_r' A_r') :=
      idEquiv_cong hA_r'_ov hAr'_eq_B
    have hFinalTy : TyEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (equivTy A_r' A_r') (equivTy (.el t_split) (.el b)) :=
      equivTy_cong hA_r'_ov hA_r'_ov
        (.el_cong (ht_split_l.sym.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
        hAr'_eq_B
    exact .conv (he_eq_idAr'.trans hid_eq) hFinalTy
  have he_split : HasType S (φ_u :: Φ) Γ (.split α e_α (.ceq r r') (idEquiv (.el b)))
      (equivTy (.el t_split) (.el b)) :=
    .split (.head Φ φ_u) (equivTy_tyWf (.el ht_split) (hB_el.faceCons _)) he_α' hidB' he_ov
  exact .cGlue ht_split hb he_split

private theorem natRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {z z' : Tm d n} {s s' : Tm d (n + 2)} {t t' : Tm d n}
    (hC1 : TyWf S Φ (.snoc Γ .nat) C) (hC2 : TyWf S Φ (.snoc Γ .nat) C')
    (hCeq : TyEq S Φ (.snoc Γ .nat) C C')
    (hz1 : HasType S Φ Γ z (C.tsubst1 .zero)) (hz2 : HasType S Φ Γ z' (C.tsubst1 .zero))
    (hs1 : HasType S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep))
    (hs2 : HasType S Φ (.snoc (.snoc Γ .nat) C) s' (C.tsubst TSub.natStep))
    (ht1 : HasType S Φ Γ t .nat) (ht2 : HasType S Φ Γ t' .nat)
    (hteq : TmEq S Φ Γ t t' .nat) :
    HasType S Φ Γ (.natRec C z s t) (C.tsubst1 t) ∧
    HasType S Φ Γ (.natRec C' z' s' t') (C.tsubst1 t) ∧
    TyWf S Φ Γ (C.tsubst1 t) := by
  have hΓ := ht1.ctxWf
  have hz2' : HasType S Φ Γ z' (C'.tsubst1 .zero) :=
    .conv hz2 (hCeq.tsubst hΓ (SubValid.single hΓ (.zero hΓ)))
  have hsub : SubValid S Φ (.snoc (.snoc Γ .nat) C') (.snoc Γ .nat) TSub.natStep := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (.succ (.var 1)) .nat
      exact .succ (.var (.snoc (.snoc hΓ (.nat hΓ)) hC2) 1)
    · change HasType S Φ _ (.var j.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.natStep)
      have hrep : (Γ.lookup j).tshift.tsubst TSub.natStep = (Γ.lookup j).tshift.tshift := by
        rw [Ty.tshift, Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
        exact Ty.tsubst_ofRen (TRen.comp TRen.shift TRen.shift) _
      rw [hrep]
      exact .var (.snoc (.snoc hΓ (.nat hΓ)) hC2) j.succ.succ
  have hs2' : HasType S Φ (.snoc (.snoc Γ .nat) C') s' (C'.tsubst TSub.natStep) :=
    .conv (hs2.ctxConv1 hC2 hCeq.sym) (hCeq.tsubst (.snoc (.snoc hΓ (.nat hΓ)) hC2) hsub)
  have hTy : TyEq S Φ Γ (C'.tsubst1 t') (C.tsubst1 t) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ ht2)) (TyEq.tsubst1_cong hΓ hC1 ht2 hteq.sym)
  exact ⟨.natRec hC1 hz1 hs1 ht1, .conv (.natRec hC2 hz2' hs2' ht2) hTy, hC1.tsubst1 hΓ ht1⟩

private theorem sumRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {C C' : Ty d (n + 1)} {u u' v v' : Tm d (n + 1)} {t t' : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (hC1 : TyWf S Φ (.snoc Γ (.sum A B)) C) (hC2 : TyWf S Φ (.snoc Γ (.sum A B)) C')
    (hCeq : TyEq S Φ (.snoc Γ (.sum A B)) C C')
    (hu1 : HasType S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub))
    (hu2 : HasType S Φ (.snoc Γ A) u' (C.tsubst TSub.inlSub))
    (hv1 : HasType S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub))
    (hv2 : HasType S Φ (.snoc Γ B) v' (C.tsubst TSub.inrSub))
    (ht1 : HasType S Φ Γ t (.sum A B)) (ht2 : HasType S Φ Γ t' (.sum A B))
    (hteq : TmEq S Φ Γ t t' (.sum A B)) :
    HasType S Φ Γ (.sumRec C u v t) (C.tsubst1 t) ∧
    HasType S Φ Γ (.sumRec C' u' v' t') (C.tsubst1 t) ∧
    TyWf S Φ Γ (C.tsubst1 t) := by
  have hΓ := hA.ctxWf
  have hsubL : SubValid S Φ (.snoc Γ A) (.snoc Γ (.sum A B)) TSub.inlSub := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (.inl (.var 0)) ((Ty.sum A B).tshift.tsubst TSub.inlSub)
      have hrep : (Ty.sum A B).tshift.tsubst TSub.inlSub = .sum A.tshift B.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.sum A B)
      rw [hrep]
      exact .inl (TyWf.tshift hΓ hA hA) (TyWf.tshift hΓ hA hB) (.var (.snoc hΓ hA) 0)
    · change HasType S Φ _ (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inlSub)
      have hrep : (Γ.lookup j).tshift.tsubst TSub.inlSub = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]
      exact .var (.snoc hΓ hA) j.succ
  have hsubR : SubValid S Φ (.snoc Γ B) (.snoc Γ (.sum A B)) TSub.inrSub := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (.inr (.var 0)) ((Ty.sum A B).tshift.tsubst TSub.inrSub)
      have hrep : (Ty.sum A B).tshift.tsubst TSub.inrSub = .sum A.tshift B.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.sum A B)
      rw [hrep]
      exact .inr (TyWf.tshift hΓ hB hA) (TyWf.tshift hΓ hB hB) (.var (.snoc hΓ hB) 0)
    · change HasType S Φ _ (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inrSub)
      have hrep : (Γ.lookup j).tshift.tsubst TSub.inrSub = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]
      exact .var (.snoc hΓ hB) j.succ
  have hu2' : HasType S Φ (.snoc Γ A) u' (C'.tsubst TSub.inlSub) :=
    .conv hu2 (hCeq.tsubst (.snoc hΓ hA) hsubL)
  have hv2' : HasType S Φ (.snoc Γ B) v' (C'.tsubst TSub.inrSub) :=
    .conv hv2 (hCeq.tsubst (.snoc hΓ hB) hsubR)
  have hTy : TyEq S Φ Γ (C'.tsubst1 t') (C.tsubst1 t) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ ht2)) (TyEq.tsubst1_cong hΓ hC1 ht2 hteq.sym)
  exact ⟨.sumRec hA hB hC1 hu1 hv1 ht1, .conv (.sumRec hA hB hC2 hu2' hv2' ht2) hTy, hC1.tsubst1 hΓ ht1⟩

private theorem listRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C C' : Ty d (n + 1)} {z z' : Tm d n} {c c' : Tm d (n + 3)} {xs xs' : Tm d n}
    (hA : TyWf S Φ Γ A)
    (hC1 : TyWf S Φ (.snoc Γ (.list A)) C) (hC2 : TyWf S Φ (.snoc Γ (.list A)) C')
    (hCeq : TyEq S Φ (.snoc Γ (.list A)) C C')
    (hz1 : HasType S Φ Γ z (C.tsubst1 .nil)) (hz2 : HasType S Φ Γ z' (C.tsubst1 .nil))
    (hc1 : HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive)) c (C.tsubst TSub.listStep))
    (hc2 : HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive)) c' (C.tsubst TSub.listStep))
    (hxs1 : HasType S Φ Γ xs (.list A)) (hxs2 : HasType S Φ Γ xs' (.list A))
    (hxseq : TmEq S Φ Γ xs xs' (.list A)) :
    HasType S Φ Γ (.listRec C z c xs) (C.tsubst1 xs) ∧
    HasType S Φ Γ (.listRec C' z' c' xs') (C.tsubst1 xs) ∧
    TyWf S Φ Γ (C.tsubst1 xs) := by
  have hΓ := hA.ctxWf
  have hAs := hA.tshift hΓ hA
  have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) := .snoc (.snoc hΓ hA) (.list hAs)
  have hC2m : TyWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive) :=
    hC2.tren hΓ2 (RenValid.listMotive Γ A)
  have hCeqm : TyEq S Φ (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive) (C'.tren TRen.listMotive) :=
    hCeq.tren hΓ2 (RenValid.listMotive Γ A)
  have hz2' : HasType S Φ Γ z' (C'.tsubst1 .nil) :=
    .conv hz2 (hCeq.tsubst hΓ (SubValid.single hΓ (.nil hA)))
  have hsub : SubValid S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive))
      (.snoc Γ (.list A)) TSub.listStep := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (.cons (.var 2) (.var 1)) ((Ty.list A).tshift.tsubst TSub.listStep)
      have hrep : (Ty.list A).tshift.tsubst TSub.listStep = .list A.tshift.tshift.tshift := by
        simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
        exact Ty.tsubst_ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) (.list A)
      rw [hrep]
      have h2 : HasType S Φ _ (.var 2) A.tshift.tshift.tshift := .var (.snoc hΓ2 hC2m) 2
      have h1 : HasType S Φ _ (.var 1) (.list A.tshift.tshift.tshift) := .var (.snoc hΓ2 hC2m) 1
      exact .cons h2 h1
    · change HasType S Φ _ (.var j.succ.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.listStep)
      have hrep : (Γ.lookup j).tshift.tsubst TSub.listStep = (Γ.lookup j).tshift.tshift.tshift := by
        simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
        exact Ty.tsubst_ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) _
      rw [hrep]
      exact .var (.snoc hΓ2 hC2m) j.succ.succ.succ
  have hc2' : HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive)) c' (C'.tsubst TSub.listStep) :=
    .conv (hc2.ctxConv1 hC2m hCeqm.sym) (hCeq.tsubst (.snoc hΓ2 hC2m) hsub)
  have hTy : TyEq S Φ Γ (C'.tsubst1 xs') (C.tsubst1 xs) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ hxs2)) (TyEq.tsubst1_cong hΓ hC1 hxs2 hxseq.sym)
  exact ⟨.listRec hA hC1 hz1 hc1 hxs1, .conv (.listRec hA hC2 hz2' hc2' hxs2) hTy, hC1.tsubst1 hΓ hxs1⟩

private theorem s1RecFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hC : TyWf S Φ (.snoc Γ .s1) C)
    (hb : HasType S Φ Γ b (C.tsubst1 .base))
    (hl : HasType S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))))
    (hl0 : TmEq S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base))
    (hl1 : TmEq S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base))
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .s1)
    (ha : HasType S Φ Γ a .s1)
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) a .s1) :
    HasType S Φ Γ (s1RecFhcomReduct C b l r r' φ t a) (C.tsubst1 (.fhcom .s1 r r' φ t a)) := by
  have hΓ := ha.ctxWf
  let fill : Tm (d + 1) n := fhcomFill .s1 r φ t a
  let C_line : Ty (d + 1) n := C.dshift.tsubst1 fill
  let tube : Tm (d + 1) n := .s1Rec C.dshift b.dshift (l.dsubst DSub.wk1) t
  let cap : Tm d n := .s1Rec C b l a
  have ht_wk1 : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift (t.dsubst DSub.wk1) .s1 := by
    have h := ht.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift] at h; exact h
  have ha_ds : HasType S Φ.dshift Γ.dshift a.dshift .s1 := ha.dshift
  have hcap_wk1 : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift ((t.dsubst DSub.wk1).dsubst1 r.dshift) a.dshift .s1 := by
    rw [tm_single_dshift_wk1]; exact hcap.dshift
  have hfill : HasType S Φ.dshift Γ.dshift fill .s1 :=
    .fhcom rfl (.s1 hΓ.dshift) ht_wk1 ha_ds hcap_wk1
  have hC_ds : TyWf S Φ.dshift (.snoc Γ.dshift .s1) C.dshift := hC.dshift
  have hC_line : TyWf S Φ.dshift Γ.dshift C_line := hC_ds.tsubst1 hΓ.dshift hfill
  have hfill_dsubst1 : ∀ s : Dim d, fill.dsubst1 s = .fhcom .s1 r s φ t a := fun s => by
    simp only [fill, fhcomFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst, Dim.subst_var,
      Dim.dsubst1_dshift, Cof.dsubst1_dshift, Tm.dsubst_comp, DSub.lift_single_wk1,
      DSub.single_shift, Tm.dsubst_id]
    rfl
  have hC_line_dsubst1 : ∀ s : Dim d, C_line.dsubst1 s = C.tsubst1 (.fhcom .s1 r s φ t a) := fun s => by
    simp only [C_line, ty_tsubst1_dsubst1, Ty.dsubst1_dshift, hfill_dsubst1]
  have hfill_face : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift fill t .s1 := by
    have hcut : FaceEntails (φ.dshift.dshift :: FaceCtx.dshift (φ.dshift :: Φ.dshift)) (φ.dshift.dshift :: Φ.dshift.dshift) :=
      (FaceEntails.tail Φ.dshift φ.dshift).lift.cons
    have h := TmEq.fhcom_face (r' := .var 0) rfl (.head Φ.dshift φ.dshift) (.s1 (hΓ.dshift.faceCons _))
      (ht_wk1.faceCut hcut) (ha_ds.faceCons _) (hcap_wk1.faceCons _)
    rw [tm_single_var0_wk1] at h; exact h
  have hfill_refl : TmEq S Φ Γ (.fhcom .s1 r r φ t a) a .s1 :=
    .fhcom_refl rfl (.refl r) (.s1 hΓ) ht ha hcap
  have hb_ds : HasType S Φ.dshift Γ.dshift b.dshift (C.dshift.tsubst1 .base) := by
    have h := hb.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h; exact h
  have hl_wk1 : HasType S Φ.dshift.dshift Γ.dshift.dshift (l.dsubst DSub.wk1)
      (C.dshift.dshift.tsubst1 (.loop (.var 0))) := by
    have h := hl.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift, ctx_wk1_dshift, Ty.tsubst1_dsubst, ty_wk1_dshift] at h; exact h
  have hl0_ds : TmEq S Φ.dshift Γ.dshift ((l.dsubst DSub.wk1).dsubst1 .zero) b.dshift (C.dshift.tsubst1 .base) := by
    have h := hl0.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h
    have heq : (l.dsubst DSub.wk1).dsubst1 .zero = (l.dsubst1 .zero).dshift := tm_single_dshift_wk1 l .zero
    rw [heq]; exact h
  have hl1_ds : TmEq S Φ.dshift Γ.dshift ((l.dsubst DSub.wk1).dsubst1 .one) b.dshift (C.dshift.tsubst1 .base) := by
    have h := hl1.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h
    have heq : (l.dsubst DSub.wk1).dsubst1 .one = (l.dsubst1 .one).dshift := tm_single_dshift_wk1 l .one
    rw [heq]; exact h
  have htube0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube (C.dshift.tsubst1 t) :=
    .s1Rec (hC_ds.faceCons _) (hb_ds.faceCons _) (hl_wk1.faceCut (FaceEntails.tail Φ.dshift φ.dshift).lift)
      (hl0_ds.faceCons _) (hl1_ds.faceCons _) ht
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube C_line :=
    .conv htube0 (TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hC_ds.faceCons _) ht hfill_face.sym)
  have hcap_s1 : HasType S Φ Γ cap (C_line.dsubst1 r) := by
    rw [hC_line_dsubst1 r]
    exact .conv (.s1Rec hC hb hl hl0 hl1 ha) (TyEq.tsubst1_cong hΓ hC ha hfill_refl.sym)
  have htube_r : tube.dsubst1 r = .s1Rec C b l (t.dsubst1 r) := by
    simp only [tube, Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp,
      Tm.dsubst_comp, DSub.single_shift, DSub.lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id]
  have hcompat : TmEq S (φ :: Φ) Γ (tube.dsubst1 r) cap (C_line.dsubst1 r) := by
    rw [htube_r, hC_line_dsubst1 r]
    have h1 : TmEq S (φ :: Φ) Γ (.s1Rec C b l (t.dsubst1 r)) (.s1Rec C b l a) (C.tsubst1 (t.dsubst1 r)) :=
      .s1Rec_cong (hC.faceCons _) (.refl (hC.faceCons _)) (.refl (hb.faceCons _))
        (.refl (hl.faceCut (FaceEntails.tail Φ φ).lift)) (hl0.faceCons _) (hl1.faceCons _) hcap
    have htr : HasType S (φ :: Φ) Γ (t.dsubst1 r) .s1 := by
      have h := ht.dsubst (DSub.single r)
      change HasType S ((φ.dshift.dsubst1 r) :: (Φ.dshift.dsubst (DSub.single r))) _ _ _ at h
      rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift] at h
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
      exact h
    have hty1 : TyEq S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 a) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) htr hcap
    have hty2 : TyEq S (φ :: Φ) Γ (C.tsubst1 a) (C.tsubst1 (.fhcom .s1 r r φ t a)) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) (ha.faceCons _) (hfill_refl.sym.faceCons _)
    exact .conv h1 (.trans hty1 hty2)
  have hres := HasType.com (r' := r') hC_line htube hcap_s1 hcompat
  rw [hC_line_dsubst1 r'] at hres
  exact hres

private theorem s1Rec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {b b' : Tm d n} {l l' : Tm (d + 1) n} {x x' : Tm d n}
    (hC1 : TyWf S Φ (.snoc Γ .s1) C) (hC2 : TyWf S Φ (.snoc Γ .s1) C')
    (hCeq : TyEq S Φ (.snoc Γ .s1) C C')
    (hb1 : HasType S Φ Γ b (C.tsubst1 .base)) (hb2 : HasType S Φ Γ b' (C.tsubst1 .base))
    (hbeq : TmEq S Φ Γ b b' (C.tsubst1 .base))
    (hl1_ty : HasType S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))))
    (hl2_ty : HasType S Φ.dshift Γ.dshift l' (C.dshift.tsubst1 (.loop (.var 0))))
    (hleq : TmEq S Φ.dshift Γ.dshift l l' (C.dshift.tsubst1 (.loop (.var 0))))
    (hl0 : TmEq S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base))
    (hl1 : TmEq S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base))
    (hx1 : HasType S Φ Γ x .s1) (hx2 : HasType S Φ Γ x' .s1)
    (hxeq : TmEq S Φ Γ x x' .s1) :
    HasType S Φ Γ (.s1Rec C b l x) (C.tsubst1 x) ∧
    HasType S Φ Γ (.s1Rec C' b' l' x') (C.tsubst1 x) ∧
    TyWf S Φ Γ (C.tsubst1 x) := by
  have hΓ := hb1.ctxWf
  have hCbase : TyEq S Φ Γ (C.tsubst1 .base) (C'.tsubst1 .base) :=
    hCeq.tsubst hΓ (SubValid.single hΓ (.base hΓ))
  have hCloop : TyEq S Φ.dshift Γ.dshift (C.dshift.tsubst1 (.loop (.var 0)))
      (C'.dshift.tsubst1 (.loop (.var 0))) :=
    hCeq.dshift.tsubst hΓ.dshift (SubValid.single hΓ.dshift (.loop (.var 0) hΓ.dshift))
  have hb2' : HasType S Φ Γ b' (C'.tsubst1 .base) := .conv hb2 hCbase
  have hl2' : HasType S Φ.dshift Γ.dshift l' (C'.dshift.tsubst1 (.loop (.var 0))) := .conv hl2_ty hCloop
  have hl_at_0 : TmEq S Φ Γ (l.dsubst1 .zero) (l'.dsubst1 .zero) (C.tsubst1 .base) := by
    have h := hleq.dsubst1 .zero; rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift] at h
    exact .conv h (TyEq.tsubst1_cong hΓ hC1 (.loop .zero hΓ) (.loop_zero hΓ))
  have hl_at_1 : TmEq S Φ Γ (l.dsubst1 .one) (l'.dsubst1 .one) (C.tsubst1 .base) := by
    have h := hleq.dsubst1 .one; rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift] at h
    exact .conv h (TyEq.tsubst1_cong hΓ hC1 (.loop .one hΓ) (.loop_one hΓ))
  have hl0' : TmEq S Φ Γ (l'.dsubst1 .zero) b' (C'.tsubst1 .base) :=
    .conv (.trans (.trans hl_at_0.sym hl0) hbeq) hCbase
  have hl1' : TmEq S Φ Γ (l'.dsubst1 .one) b' (C'.tsubst1 .base) :=
    .conv (.trans (.trans hl_at_1.sym hl1) hbeq) hCbase
  have hTy : TyEq S Φ Γ (C'.tsubst1 x') (C.tsubst1 x) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ hx2)) (TyEq.tsubst1_cong hΓ hC1 hx2 hxeq.sym)
  exact ⟨.s1Rec hC1 hb1 hl1_ty hl0 hl1 hx1, .conv (.s1Rec hC2 hb2' hl2' hl0' hl1' hx2) hTy, hC1.tsubst1 hΓ hx1⟩

private theorem ty_wk1_dsubst1_var0 {d n : Nat} (A : Ty (d + 1) n) :
    (A.dsubst DSub.wk1).dsubst1 (.var 0) = A := by
  rw [Ty.dsubst1, Ty.dsubst_comp]
  have h : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
    funext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [h, Ty.dsubst_id]

private theorem ty_wk1_dsubst1_dshift {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) :
    (A.dsubst DSub.wk1).dsubst1 r.dshift = (A.dsubst1 r).dshift := by
  rw [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, Ty.dsubst_comp]
  congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i

private theorem suspRecFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)} {nTerm sTerm : Tm d n} {m : Tm (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hA : TyWf S Φ Γ A)
    (hC : TyWf S Φ (.snoc Γ (.susp A)) C)
    (hn : HasType S Φ Γ nTerm (C.tsubst1 .north))
    (hs : HasType S Φ Γ sTerm (C.tsubst1 .south))
    (hm : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid))
    (hm0 : TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift)
    (hm1 : TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift)
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.susp A.dshift))
    (ha : HasType S Φ Γ a (.susp A))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) a (.susp A)) :
    HasType S Φ Γ (suspRecFhcomReduct A C nTerm sTerm m r r' φ t a)
      (C.tsubst1 (.fhcom (.susp A) r r' φ t a)) := by
  have hΓ := hA.ctxWf
  let fill := fhcomFill (.susp A) r φ t a
  let C_line := C.dshift.tsubst1 fill
  let tube := Tm.suspRec C.dshift nTerm.dshift sTerm.dshift (m.dsubst DSub.wk1) t
  let cap := Tm.suspRec C nTerm sTerm m a
  have ht_wk1 : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (t.dsubst DSub.wk1) (.susp A.dshift.dshift) := by
    have h := ht.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift, Ty.dsubst, ty_wk1_dshift] at h; exact h
  have ha_ds : HasType S Φ.dshift Γ.dshift a.dshift (.susp A.dshift) := ha.dshift
  have hcap_wk1 : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift
      ((t.dsubst DSub.wk1).dsubst1 r.dshift) a.dshift (.susp A.dshift) := by
    rw [tm_single_dshift_wk1]; exact hcap.dshift
  have hfill : HasType S Φ.dshift Γ.dshift fill (.susp A.dshift) :=
    .fhcom rfl (.susp hA.dshift) ht_wk1 ha_ds hcap_wk1
  have hC_ds : TyWf S Φ.dshift (.snoc Γ.dshift (.susp A.dshift)) C.dshift := hC.dshift
  have hC_line : TyWf S Φ.dshift Γ.dshift C_line := hC_ds.tsubst1 hΓ.dshift hfill
  have hC_line_dsubst1 : ∀ s : Dim d, C_line.dsubst1 s = C.tsubst1 (.fhcom (.susp A) r s φ t a) := by
    intro s; simp only [C_line, fill, ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1]
  have hfill_face : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift fill t (.susp A.dshift) := by
    have hcut : FaceEntails (φ.dshift.dshift :: FaceCtx.dshift (φ.dshift :: Φ.dshift)) (φ.dshift.dshift :: Φ.dshift.dshift) :=
      (FaceEntails.tail Φ.dshift φ.dshift).lift.cons
    have h := TmEq.fhcom_face (A := .susp A.dshift) (r' := .var 0) rfl (.head Φ.dshift φ.dshift)
      (.susp (hA.dshift.faceCons _)) (ht_wk1.faceCut hcut) (ha_ds.faceCons _) (hcap_wk1.faceCons _)
    rw [tm_single_var0_wk1] at h; exact h
  have hfill_refl : TmEq S Φ Γ (.fhcom (.susp A) r r φ t a) a (.susp A) :=
    .fhcom_refl rfl (.refl r) (.susp hA) ht ha hcap
  have hn_ds : HasType S Φ.dshift Γ.dshift nTerm.dshift (C.dshift.tsubst1 .north) := by
    have h := hn.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h; exact h
  have hs_ds : HasType S Φ.dshift Γ.dshift sTerm.dshift (C.dshift.tsubst1 .south) := by
    have h := hs.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h; exact h
  have hm_wk1 : HasType S Φ.dshift.dshift (.snoc Γ.dshift.dshift A.dshift.dshift)
      (m.dsubst DSub.wk1) (C.dshift.dshift.tsubst TSub.suspMerid) := by
    have h := hm.dsubst DSub.wk1
    change HasType S (Φ.dshift.dsubst DSub.wk1) ((Ctx.snoc Γ.dshift A.dshift).dsubst DSub.wk1)
      (m.dsubst DSub.wk1) ((C.dshift.tsubst TSub.suspMerid).dsubst DSub.wk1) at h
    have hsm : TSub.dsubst DSub.wk1 (TSub.suspMerid (d := d) (n := n)) = TSub.suspMerid :=
      TSub.suspMerid_dsubst_lift DSub.shift
    rw [faceCtx_wk1_dshift, Ctx.dsubst, ctx_wk1_dshift, ty_wk1_dshift, Ty.tsubst_dsubst_comm,
      hsm, ty_wk1_dshift] at h
    exact h
  have hm0_ds : TmEq S Φ.dshift (.snoc Γ.dshift A.dshift) ((m.dsubst DSub.wk1).dsubst1 .zero)
      nTerm.dshift.tshift (C.dshift.tsubst1 .north).tshift := by
    have h := hm0.dshift
    change TmEq S Φ.dshift ((Ctx.snoc Γ A).dshift) (Tm.dsubst DSub.shift (m.dsubst1 .zero))
      (nTerm.tshift.dsubst DSub.shift) ((C.tsubst1 .north).tshift.dsubst DSub.shift) at h
    rw [Ctx.dshift, Ctx.dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift,
      Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at h
    have heq : (m.dsubst DSub.wk1).dsubst1 .zero = (m.dsubst1 .zero).dshift := tm_single_dshift_wk1 m .zero
    rw [heq]; exact h
  have hm1_ds : TmEq S Φ.dshift (.snoc Γ.dshift A.dshift) ((m.dsubst DSub.wk1).dsubst1 .one)
      sTerm.dshift.tshift (C.dshift.tsubst1 .south).tshift := by
    have h := hm1.dshift
    change TmEq S Φ.dshift ((Ctx.snoc Γ A).dshift) (Tm.dsubst DSub.shift (m.dsubst1 .one))
      (sTerm.tshift.dsubst DSub.shift) ((C.tsubst1 .south).tshift.dsubst DSub.shift) at h
    rw [Ctx.dshift, Ctx.dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift,
      Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at h
    have heq : (m.dsubst DSub.wk1).dsubst1 .one = (m.dsubst1 .one).dshift := tm_single_dshift_wk1 m .one
    rw [heq]; exact h
  have htube0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube (C.dshift.tsubst1 t) :=
    .suspRec (hA.dshift.faceCons _) (hC_ds.faceCons _) (hn_ds.faceCons _) (hs_ds.faceCons _)
      (hm_wk1.faceCut (FaceEntails.tail Φ.dshift φ.dshift).lift)
      (hm0_ds.faceCons _) (hm1_ds.faceCons _) ht
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube C_line :=
    .conv htube0 (TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hC_ds.faceCons _) ht hfill_face.sym)
  have hcap_susp : HasType S Φ Γ cap (C_line.dsubst1 r) := by
    rw [hC_line_dsubst1 r]
    exact .conv (.suspRec hA hC hn hs hm hm0 hm1 ha) (TyEq.tsubst1_cong hΓ hC ha hfill_refl.sym)
  have htube_r : tube.dsubst1 r = .suspRec C nTerm sTerm m (t.dsubst1 r) := by
    simp only [tube, Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp,
      Tm.dsubst_comp, DSub.single_shift, DSub.lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id]
  have hcompat : TmEq S (φ :: Φ) Γ (tube.dsubst1 r) cap (C_line.dsubst1 r) := by
    rw [htube_r, hC_line_dsubst1 r]
    have h1 : TmEq S (φ :: Φ) Γ (.suspRec C nTerm sTerm m (t.dsubst1 r))
        (.suspRec C nTerm sTerm m a) (C.tsubst1 (t.dsubst1 r)) :=
      .suspRec_cong (hA.faceCons _) (hC.faceCons _) (.refl (hC.faceCons _)) (.refl (hn.faceCons _))
        (.refl (hs.faceCons _)) (.refl (hm.faceCut (FaceEntails.tail Φ φ).lift))
        (hm0.faceCons _) (hm1.faceCons _) hcap
    have htr : HasType S (φ :: Φ) Γ (t.dsubst1 r) (.susp A) := by
      have h := ht.dsubst (DSub.single r)
      change HasType S ((φ.dshift.dsubst1 r) :: (Φ.dshift.dsubst (DSub.single r))) _ _ _ at h
      rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift] at h
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst,
        Ty.dsubst1_dshift] at h
      exact h
    have hty1 : TyEq S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 a) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) htr hcap
    have hty2 : TyEq S (φ :: Φ) Γ (C.tsubst1 a) (C.tsubst1 (.fhcom (.susp A) r r φ t a)) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) (ha.faceCons _) (hfill_refl.sym.faceCons _)
    exact .conv h1 (.trans hty1 hty2)
  have hres := HasType.com (r' := r') hC_line htube hcap_susp hcompat
  rw [hC_line_dsubst1 r'] at hres
  exact hres

private theorem suspRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C C' : Ty d (n + 1)} {nTerm nTerm' sTerm sTerm' : Tm d n}
    {m m' : Tm (d + 1) (n + 1)} {x x' : Tm d n}
    (hA : TyWf S Φ Γ A)
    (hC1 : TyWf S Φ (.snoc Γ (.susp A)) C) (hC2 : TyWf S Φ (.snoc Γ (.susp A)) C')
    (hCeq : TyEq S Φ (.snoc Γ (.susp A)) C C')
    (hn1 : HasType S Φ Γ nTerm (C.tsubst1 .north)) (hn2 : HasType S Φ Γ nTerm' (C.tsubst1 .north))
    (hneq : TmEq S Φ Γ nTerm nTerm' (C.tsubst1 .north))
    (hs1 : HasType S Φ Γ sTerm (C.tsubst1 .south)) (hs2 : HasType S Φ Γ sTerm' (C.tsubst1 .south))
    (hseq : TmEq S Φ Γ sTerm sTerm' (C.tsubst1 .south))
    (hm1_ty : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid))
    (hm2_ty : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m' (C.dshift.tsubst TSub.suspMerid))
    (hmeq : TmEq S Φ.dshift (.snoc Γ.dshift A.dshift) m m' (C.dshift.tsubst TSub.suspMerid))
    (hm0 : TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift)
    (hm1 : TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift)
    (hx1 : HasType S Φ Γ x (.susp A)) (hx2 : HasType S Φ Γ x' (.susp A))
    (hxeq : TmEq S Φ Γ x x' (.susp A)) :
    HasType S Φ Γ (.suspRec C nTerm sTerm m x) (C.tsubst1 x) ∧
    HasType S Φ Γ (.suspRec C' nTerm' sTerm' m' x') (C.tsubst1 x) ∧
    TyWf S Φ Γ (C.tsubst1 x) := by
  have hΓ := hA.ctxWf
  have hΓA : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  have hCn : TyEq S Φ Γ (C.tsubst1 .north) (C'.tsubst1 .north) :=
    hCeq.tsubst hΓ (SubValid.single hΓ (.north hA))
  have hCs : TyEq S Φ Γ (C.tsubst1 .south) (C'.tsubst1 .south) :=
    hCeq.tsubst hΓ (SubValid.single hΓ (.south hA))
  have hSubMerid : SubValid S Φ.dshift (.snoc Γ.dshift A.dshift)
      (.snoc Γ.dshift (.susp A.dshift)) TSub.suspMerid := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change HasType S Φ.dshift (.snoc Γ.dshift A.dshift) (.merid (.var 0) (.var 0))
        ((Ty.susp A.dshift).tshift.tsubst TSub.suspMerid)
      have hty : (Ty.susp A.dshift).tshift.tsubst TSub.suspMerid = .susp A.dshift.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.suspMerid (d := d) (n := n) (TRen.shift z)) = TSub.ofRen TRen.shift := rfl
        rw [h, Ty.tsubst_ofRen]; rfl
      rw [hty]
      exact .merid (.var 0) (.var (.snoc hΓ.dshift hA.dshift) 0)
    · change HasType S Φ.dshift (.snoc Γ.dshift A.dshift) (.var j.succ)
        ((Γ.dshift.lookup j).tshift.tsubst TSub.suspMerid)
      have hty : (Γ.dshift.lookup j).tshift.tsubst TSub.suspMerid = (Γ.dshift.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.suspMerid (d := d) (n := n) (TRen.shift z)) = TSub.ofRen TRen.shift := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      exact .var (.snoc hΓ.dshift hA.dshift) j.succ
  have hCm : TyEq S Φ.dshift (.snoc Γ.dshift A.dshift)
      (C.dshift.tsubst TSub.suspMerid) (C'.dshift.tsubst TSub.suspMerid) :=
    hCeq.dshift.tsubst (.snoc hΓ.dshift hA.dshift) hSubMerid
  have hn2' : HasType S Φ Γ nTerm' (C'.tsubst1 .north) := .conv hn2 hCn
  have hs2' : HasType S Φ Γ sTerm' (C'.tsubst1 .south) := .conv hs2 hCs
  have hm2' : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m' (C'.dshift.tsubst TSub.suspMerid) := .conv hm2_ty hCm
  have hSubEq0 : SubEq S Φ (.snoc Γ A) (.snoc Γ (.susp A))
      (TSub.replace0 (.merid (.var 0) .zero)) (TSub.replace0 .north) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S Φ (.snoc Γ A) (.merid (.var 0) .zero) .north ((Ty.susp A).tshift.tsubst _)
      have hty : (Ty.susp A).tshift.tsubst (TSub.replace0 (.merid (.var 0) .zero)) = .susp A.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.susp A)
      rw [hty]; exact .merid_zero (.var hΓA 0)
    · change TmEq S Φ (.snoc Γ A) (.var j.succ) (.var j.succ) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.replace0 (.merid (.var 0) .zero)) = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
      rw [hty]; exact .refl (.var hΓA j.succ)
  have hSubVal0 : SubValid S Φ (.snoc Γ A) (.snoc Γ (.susp A)) (TSub.replace0 (.merid (.var 0) .zero)) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change HasType S Φ (.snoc Γ A) (.merid (.var 0) .zero) ((Ty.susp A).tshift.tsubst _)
      have hty : (Ty.susp A).tshift.tsubst (TSub.replace0 (.merid (.var 0) .zero)) = .susp A.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.susp A)
      rw [hty]; exact .merid .zero (.var hΓA 0)
    · change HasType S Φ (.snoc Γ A) (.var j.succ) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.replace0 (.merid (.var 0) .zero)) = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
      rw [hty]; exact .var hΓA j.succ
  have hSubEq1 : SubEq S Φ (.snoc Γ A) (.snoc Γ (.susp A))
      (TSub.replace0 (.merid (.var 0) .one)) (TSub.replace0 .south) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S Φ (.snoc Γ A) (.merid (.var 0) .one) .south ((Ty.susp A).tshift.tsubst _)
      have hty : (Ty.susp A).tshift.tsubst (TSub.replace0 (.merid (.var 0) .one)) = .susp A.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.susp A)
      rw [hty]; exact .merid_one (.var hΓA 0)
    · change TmEq S Φ (.snoc Γ A) (.var j.succ) (.var j.succ) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.replace0 (.merid (.var 0) .one)) = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
      rw [hty]; exact .refl (.var hΓA j.succ)
  have hSubVal1 : SubValid S Φ (.snoc Γ A) (.snoc Γ (.susp A)) (TSub.replace0 (.merid (.var 0) .one)) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change HasType S Φ (.snoc Γ A) (.merid (.var 0) .one) ((Ty.susp A).tshift.tsubst _)
      have hty : (Ty.susp A).tshift.tsubst (TSub.replace0 (.merid (.var 0) .one)) = .susp A.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.susp A)
      rw [hty]; exact .merid .one (.var hΓA 0)
    · change HasType S Φ (.snoc Γ A) (.var j.succ) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.replace0 (.merid (.var 0) .one)) = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
      rw [hty]; exact .var hΓA j.succ
  have hm_at_0 : TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) (m'.dsubst1 .zero) (C.tsubst1 .north).tshift := by
    have h := hmeq.dsubst (DSub.single .zero)
    rw [faceCtx_dsubst1_dshift, Ctx.dsubst] at h
    simp only [Ctx.dshift, Ctx.dsubst_comp, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst_id] at h
    change TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) (m'.dsubst1 .zero) ((C.dshift.tsubst TSub.suspMerid).dsubst1 .zero) at h
    rw [Ty.suspMerid_dsubst1_eq] at h
    have hty : TyEq S Φ (.snoc Γ A) (C.tsubst (TSub.replace0 (.merid (.var 0) .zero))) (C.tsubst1 .north).tshift := by
      rw [Ty.tshift_tsubst1_closed_tm]; exact hC1.tsubst_cong hΓA hSubVal0 hSubEq0
    exact .conv h hty
  have hm_at_1 : TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) (m'.dsubst1 .one) (C.tsubst1 .south).tshift := by
    have h := hmeq.dsubst (DSub.single .one)
    rw [faceCtx_dsubst1_dshift, Ctx.dsubst] at h
    simp only [Ctx.dshift, Ctx.dsubst_comp, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst_id] at h
    change TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) (m'.dsubst1 .one) ((C.dshift.tsubst TSub.suspMerid).dsubst1 .one) at h
    rw [Ty.suspMerid_dsubst1_eq] at h
    have hty : TyEq S Φ (.snoc Γ A) (C.tsubst (TSub.replace0 (.merid (.var 0) .one))) (C.tsubst1 .south).tshift := by
      rw [Ty.tshift_tsubst1_closed_tm]; exact hC1.tsubst_cong hΓA hSubVal1 hSubEq1
    exact .conv h hty
  have hm0' : TmEq S Φ (.snoc Γ A) (m'.dsubst1 .zero) nTerm'.tshift (C'.tsubst1 .north).tshift :=
    .conv (.trans (.trans hm_at_0.sym hm0) (hneq.tshift hΓ hA)) (hCn.tshift hΓ hA)
  have hm1' : TmEq S Φ (.snoc Γ A) (m'.dsubst1 .one) sTerm'.tshift (C'.tsubst1 .south).tshift :=
    .conv (.trans (.trans hm_at_1.sym hm1) (hseq.tshift hΓ hA)) (hCs.tshift hΓ hA)
  have hTy : TyEq S Φ Γ (C'.tsubst1 x') (C.tsubst1 x) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ hx2)) (TyEq.tsubst1_cong hΓ hC1 hx2 hxeq.sym)
  exact ⟨.suspRec hA hC1 hn1 hs1 hm1_ty hm0 hm1 hx1,
    .conv (.suspRec hA hC2 hn2' hs2' hm2' hm0' hm1' hx2) hTy, hC1.tsubst1 hΓ hx1⟩

private theorem comSuspReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.susp A))
    (hb : HasType S Φ Γ b (.susp (A.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.susp (A.dsubst1 r))) :
    HasType S Φ Γ (comSuspReduct A r r' φ u b) (.susp (A.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift
      (.coeSusp (A.dsubst DSub.wk1) (.var 0) r'.dshift u) (.susp (A.dsubst1 r').dshift) := by
    have h := HasType.coeSusp (r := .var 0) (r' := r'.dshift)
      (hA_wk1.faceCut (FaceEntails.tail Φ.dshift φ.dshift).lift)
      (by rw [ty_wk1_dsubst1_var0]; exact hu)
    rw [ty_wk1_dsubst1_dshift] at h; exact h
  have hcap_coe : TmEq S (φ :: Φ) Γ
      ((Tm.coeSusp (A.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r)
      (.coeSusp A r r' b) (.susp (A.dsubst1 r')) := by
    have heq : (Tm.coeSusp (A.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r =
        .coeSusp A r r' (u.dsubst1 r) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
        Dim.dsubst1_dshift, Dim.subst_var]
      rfl
    rw [heq]
    exact .coeSusp_cong (.refl (hA.faceCut (FaceEntails.tail Φ φ).lift)) (.refl r) (.refl r') hcap
  exact .fhcom rfl (.susp (hA.dsubst1 r')) htube (.coeSusp hA hb) hcap_coe

private theorem coeSuspFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hv : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v (.susp (A.dsubst1 r).dshift))
    (hc : HasType S Φ Γ c (.susp (A.dsubst1 r)))
    (hcap : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.susp (A.dsubst1 r))) :
    HasType S Φ Γ (coeSuspFhcomReduct A r r' s s' ψ v c) (.susp (A.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have htube : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift
      (.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift v) (.susp (A.dsubst1 r').dshift) := by
    have h := HasType.coeSusp (r := r.dshift) (r' := r'.dshift)
      (hA_wk1.faceCut (FaceEntails.tail Φ.dshift ψ.dshift).lift)
      (by rw [ty_wk1_dsubst1_dshift]; exact hv)
    rw [ty_wk1_dsubst1_dshift] at h; exact h
  have hcap_coe : TmEq S (ψ :: Φ) Γ
      ((Tm.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s)
      (.coeSusp A r r' c) (.susp (A.dsubst1 r')) := by
    have heq : (Tm.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s =
        .coeSusp A r r' (v.dsubst1 s) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
        Dim.dsubst1_dshift]
    rw [heq]
    exact .coeSusp_cong (.refl (hA.faceCut (FaceEntails.tail Φ ψ).lift)) (.refl r) (.refl r') hcap
  exact .fhcom rfl (.susp (hA.dsubst1 r')) htube (.coeSusp hA hc) hcap_coe

private theorem coeSusp_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A₁ A₂ : Ty (d + 1) n} {r₁ r₂ r₁' r₂' : Dim d} {b₁ b₂ : Tm d n}
    (hA : TyEq S Φ.dshift Γ.dshift A₁ A₂)
    (hA1 : TyWf S Φ.dshift Γ.dshift A₁) (hA2 : TyWf S Φ.dshift Γ.dshift A₂)
    (hr : CofEntails Φ (.ceq r₁ r₂)) (hr' : CofEntails Φ (.ceq r₁' r₂'))
    (hb1 : HasType S Φ Γ b₁ (.susp (A₁.dsubst1 r₁)))
    (hb2 : HasType S Φ Γ b₂ (.susp (A₁.dsubst1 r₁))) :
    HasType S Φ Γ (.coeSusp A₁ r₁ r₁' b₁) (.susp (A₁.dsubst1 r₁')) ∧
    HasType S Φ Γ (.coeSusp A₂ r₂ r₂' b₂) (.susp (A₁.dsubst1 r₁')) ∧
    TyWf S Φ Γ (.susp (A₁.dsubst1 r₁')) := by
  have hA12r : TyEq S Φ Γ (A₁.dsubst1 r₁) (A₂.dsubst1 r₂) :=
    .trans (hA1.dsubst1_cong hr) (hA.dsubst1 r₂)
  have hA12r' : TyEq S Φ Γ (A₁.dsubst1 r₁') (A₂.dsubst1 r₂') :=
    .trans (hA1.dsubst1_cong hr') (hA.dsubst1 r₂')
  exact ⟨.coeSusp hA1 hb1, .conv (.coeSusp hA2 (.conv hb2 (.susp hA12r))) (.susp hA12r'.sym),
    .susp (hA1.dsubst1 r₁')⟩

theorem truncSqTy_tyEq {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {C C' : Ty d (n + 1)}
    (hA : TyWf S Φ Γ A) (hAeq : TyEq S Φ Γ A A')
    (hC1 : TyWf S Φ (.snoc Γ (.trunc A)) C)
    (hCeq : TyEq S Φ (.snoc Γ (.trunc A)) C C') :
    TyEq S Φ Γ (truncSqTy A C) (truncSqTy A' C') := by
  have hΓ := hA.ctxWf
  have hΓ1 : CtxWf S Φ (.snoc Γ (.trunc A)) := .snoc hΓ (.trunc hA)
  have hA1 : TyWf S Φ (.snoc Γ (.trunc A)) A.tshift := TyWf.tshift hΓ (.trunc hA) hA
  have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) := .snoc hΓ1 (.trunc hA1)
  have hC1_2 : TyWf S Φ (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) C.tshift :=
    TyWf.tshift hΓ1 (.trunc hA1) hC1
  have hCeq_2 : TyEq S Φ (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) C.tshift C'.tshift :=
    TyEq.tshift hΓ1 (.trunc hA1) hCeq
  have hΓ3 : CtxWf S Φ (.snoc (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) C.tshift) :=
    .snoc hΓ2 hC1_2
  have hRenY : RenValid (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) (.snoc Γ (.trunc A))
      (TRen.lift TRen.shift) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · simp only [TRen.lift, Fin.cases_zero, Ctx.lookup_zero, Ty.tshift, Ty.tren, Ty.tren_comp]; rfl
    · simp only [TRen.lift, TRen.shift, Fin.cases_succ, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl
  have hCy2 : TyWf S Φ (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) (C.tren (TRen.lift TRen.shift)) :=
    hC1.tren hΓ2 hRenY
  have hCy2_eq : TyEq S Φ (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift))
      (C.tren (TRen.lift TRen.shift)) (C'.tren (TRen.lift TRen.shift)) :=
    hCeq.tren hΓ2 hRenY
  have hCy3 : TyWf S Φ (.snoc (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) C.tshift)
      (C.tren (TRen.lift TRen.shift)).tshift := TyWf.tshift hΓ2 hC1_2 hCy2
  have hCy3_eq : TyEq S Φ (.snoc (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) C.tshift)
      (C.tren (TRen.lift TRen.shift)).tshift (C'.tren (TRen.lift TRen.shift)).tshift :=
    TyEq.tshift hΓ2 hC1_2 hCy2_eq
  let Γ4 : Ctx d (n + 4) :=
    .snoc (.snoc (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) C.tshift)
      (C.tren (TRen.lift TRen.shift)).tshift
  have hΓ4 : CtxWf S Φ Γ4 := .snoc hΓ3 hCy3
  let ρ4 : TRen (n + 4) n := TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift))
  have hfin3 : (3 : Fin (n + 4)) = (0 : Fin (n + 1)).succ.succ.succ :=
    Fin.ext (by show 3 % (n + 4) = 3; exact Nat.mod_eq_of_lt (by omega))
  have hfin2 : (2 : Fin (n + 4)) = (0 : Fin (n + 2)).succ.succ :=
    Fin.ext (by show 2 % (n + 4) = 2; exact Nat.mod_eq_of_lt (by omega))
  have hfin1 : (1 : Fin (n + 4)) = (0 : Fin (n + 3)).succ :=
    Fin.ext (by show 1 % (n + 4) = 1; exact Nat.mod_eq_of_lt (by omega))
  have hSubSq : SubValid S Φ.dshift Γ4.dshift (.snoc Γ.dshift (.trunc A.dshift)) TSub.truncSquash := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change HasType S _ _ (.squash (.var 3) (.var 2) (.var 0))
        ((Ty.trunc A.dshift).tshift.tsubst TSub.truncSquash)
      have hty : (Ty.trunc A.dshift).tshift.tsubst TSub.truncSquash = (Ty.trunc A.dshift).tren ρ4 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.truncSquash (d := d) (n := n) (TRen.shift z)) = TSub.ofRen ρ4 := rfl
        rw [h, Ty.tsubst_ofRen]
      have hx3 : HasType S Φ.dshift Γ4.dshift (.var 3) ((Ty.trunc A.dshift).tren ρ4) := by
        have hv := HasType.var hΓ4.dshift 3
        rw [hfin3] at hv ⊢
        simpa only [Γ4, ρ4, Ctx.dshift, Ctx.dsubst, Ctx.lookup_succ, Ctx.lookup_zero,
          Ty.tshift, Ty.dsubst, Ty.dsubst_tren_comm, Ty.tren_comp] using hv
      have hy2 : HasType S Φ.dshift Γ4.dshift (.var 2) ((Ty.trunc A.dshift).tren ρ4) := by
        have hv := HasType.var hΓ4.dshift 2
        rw [hfin2] at hv ⊢
        simpa only [Γ4, ρ4, Ctx.dshift, Ctx.dsubst, Ctx.lookup_succ, Ctx.lookup_zero,
          Ty.tshift, Ty.dsubst, Ty.dsubst_tren_comm, Ty.tren, Ty.tren_comp] using hv
      rw [hty]
      simpa only [Ty.tren] using HasType.squash (.var 0) hx3 hy2
    · change HasType S _ _ (.var j.succ.succ.succ.succ) ((Γ.dshift.lookup j).tshift.tsubst TSub.truncSquash)
      have hty : (Γ.dshift.lookup j).tshift.tsubst TSub.truncSquash = (Γ.dshift.lookup j).tren ρ4 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.truncSquash (d := d) (n := n) (TRen.shift z)) = TSub.ofRen ρ4 := rfl
        rw [h, Ty.tsubst_ofRen]
      have hv := HasType.var hΓ4.dshift j.succ.succ.succ.succ
      rw [hty]
      simpa only [Γ4, ρ4, Ctx.dshift, Ctx.dsubst, Ctx.lookup_succ,
        Ty.tshift, Ty.dsubst_tren_comm, Ty.tren_comp] using hv
  have hBodyEq : TyEq S Φ.dshift Γ4.dshift
      (C.dshift.tsubst TSub.truncSquash) (C'.dshift.tsubst TSub.truncSquash) :=
    hCeq.dshift.tsubst hΓ4.dshift hSubSq
  have hSub0 : SubValid S Φ Γ4 (.snoc Γ (.trunc A)) (TSub.dsubst (DSub.single .zero) TSub.truncSquash) := by
    intro idx
    have h := (hSubSq idx).dsubst (DSub.single .zero)
    rw [faceCtx_dsubst1_dshift, Ty.tsubst_dsubst_comm] at h
    have hL : ((Γ.dshift.snoc A.dshift.trunc).lookup idx).dsubst (DSub.single .zero) = (Γ.snoc A.trunc).lookup idx := by
      have h1 := Ctx.lookup_dsubst (DSub.single .zero) (Γ.dshift.snoc A.dshift.trunc) idx
      rw [← h1, Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
      simp only [Ty.dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
    rw [hL] at h
    simpa only [TSub.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] using h
  have hSub1 : SubValid S Φ Γ4 (.snoc Γ (.trunc A)) (TSub.dsubst (DSub.single .one) TSub.truncSquash) := by
    intro idx
    have h := (hSubSq idx).dsubst (DSub.single .one)
    rw [faceCtx_dsubst1_dshift, Ty.tsubst_dsubst_comm] at h
    have hL : ((Γ.dshift.snoc A.dshift.trunc).lookup idx).dsubst (DSub.single .one) = (Γ.snoc A.trunc).lookup idx := by
      have h1 := Ctx.lookup_dsubst (DSub.single .one) (Γ.dshift.snoc A.dshift.trunc) idx
      rw [← h1, Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
      simp only [Ty.dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
    rw [hL] at h
    simpa only [TSub.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] using h
  have hEq0 : SubEq S Φ Γ4 (.snoc Γ (.trunc A))
      (TSub.dsubst (DSub.single .zero) TSub.truncSquash)
      (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift))) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S _ _ (.squash (.var 3) (.var 2) .zero) (.var 3) ((Ty.trunc A).tshift.tsubst _)
      have hty : (Ty.trunc A).tshift.tsubst (TSub.dsubst (DSub.single .zero) TSub.truncSquash) = (Ty.trunc A).tren ρ4 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .zero) (TSub.truncSquash (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ4 := rfl
        rw [h, Ty.tsubst_ofRen]
      have hx3 : HasType S Φ Γ4 (.var 3) ((Ty.trunc A).tren ρ4) := by
        have hv := HasType.var hΓ4 3
        rw [hfin3] at hv ⊢
        simpa only [Γ4, ρ4, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren, Ty.tren_comp] using hv
      have hy2 : HasType S Φ Γ4 (.var 2) ((Ty.trunc A).tren ρ4) := by
        have hv := HasType.var hΓ4 2
        rw [hfin2] at hv ⊢
        simpa only [Γ4, ρ4, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren, Ty.tren_comp] using hv
      rw [hty]; simpa only [Ty.tren] using TmEq.squash_zero hx3 hy2
    · change TmEq S _ _ (.var j.succ.succ.succ.succ) (.var j.succ.succ.succ.succ) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .zero) TSub.truncSquash) = (Γ.lookup j).tren ρ4 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .zero) (TSub.truncSquash (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ4 := rfl
        rw [h, Ty.tsubst_ofRen]
      have hv := HasType.var hΓ4 j.succ.succ.succ.succ
      rw [hty]
      exact .refl (by simpa only [Γ4, ρ4, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp] using hv)
  have hEq1 : SubEq S Φ Γ4 (.snoc Γ (.trunc A))
      (TSub.dsubst (DSub.single .one) TSub.truncSquash)
      (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.lift TRen.shift)))) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S _ _ (.squash (.var 3) (.var 2) .one) (.var 2) ((Ty.trunc A).tshift.tsubst _)
      have hty : (Ty.trunc A).tshift.tsubst (TSub.dsubst (DSub.single .one) TSub.truncSquash) = (Ty.trunc A).tren ρ4 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .one) (TSub.truncSquash (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ4 := rfl
        rw [h, Ty.tsubst_ofRen]
      have hx3 : HasType S Φ Γ4 (.var 3) ((Ty.trunc A).tren ρ4) := by
        have hv := HasType.var hΓ4 3
        rw [hfin3] at hv ⊢
        simpa only [Γ4, ρ4, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren, Ty.tren_comp] using hv
      have hy2 : HasType S Φ Γ4 (.var 2) ((Ty.trunc A).tren ρ4) := by
        have hv := HasType.var hΓ4 2
        rw [hfin2] at hv ⊢
        simpa only [Γ4, ρ4, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren, Ty.tren_comp] using hv
      rw [hty]; simpa only [Ty.tren] using TmEq.squash_one hx3 hy2
    · change TmEq S _ _ (.var j.succ.succ.succ.succ) (.var j.succ.succ.succ.succ) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .one) TSub.truncSquash) = (Γ.lookup j).tren ρ4 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .one) (TSub.truncSquash (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ4 := rfl
        rw [h, Ty.tsubst_ofRen]
      have hv := HasType.var hΓ4 j.succ.succ.succ.succ
      rw [hty]
      exact .refl (by simpa only [Γ4, ρ4, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp] using hv)
  have hu0 : HasType S Φ Γ4 (.var 1) ((C.dshift.tsubst TSub.truncSquash).dsubst1 .zero) := by
    have hv : HasType S Φ Γ4 (.var 1) (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift)))) := by
      rw [Ty.tsubst_ofRen]
      have h := HasType.var hΓ4 1
      rw [hfin1] at h ⊢
      simpa only [Γ4, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp] using h
    have hty : TyEq S Φ Γ4 ((C.dshift.tsubst TSub.truncSquash).dsubst1 .zero)
        (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift)))) := by
      rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      exact hC1.tsubst_cong hΓ4 hSub0 hEq0
    exact .conv hv hty.sym
  have hv1 : HasType S Φ Γ4 (.var 0) ((C.dshift.tsubst TSub.truncSquash).dsubst1 .one) := by
    have hv : HasType S Φ Γ4 (.var 0) (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.lift TRen.shift))))) := by
      rw [Ty.tsubst_ofRen]
      have h := HasType.var hΓ4 0
      simpa only [Γ4, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp] using h
    have hty : TyEq S Φ Γ4 ((C.dshift.tsubst TSub.truncSquash).dsubst1 .one)
        (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.lift TRen.shift))))) := by
      rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      exact hC1.tsubst_cong hΓ4 hSub1 hEq1
    exact .conv hv hty.sym
  exact .pi (.trunc hA) (.trunc hAeq)
    (.pi (.trunc hA1) (.trunc (TyEq.tshift hΓ (.trunc hA) hAeq))
      (.pi hC1_2 hCeq_2
        (.pi hCy3 hCy3_eq
          (.pathP hBodyEq (.refl hu0) (.refl hv1)))))

private theorem truncRecSquashReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)} {sq x y u v : Tm d n} (r : Dim d)
    (hsq : HasType S Φ Γ sq (truncSqTy A C))
    (hx : HasType S Φ Γ x (.trunc A)) (hy : HasType S Φ Γ y (.trunc A))
    (hu : HasType S Φ Γ u (C.tsubst1 x)) (hv : HasType S Φ Γ v (C.tsubst1 y)) :
    HasType S Φ Γ (.papp (.app (.app (.app (.app sq x) y) u) v) r) (C.tsubst1 (.squash x y r)) := by
  let P3 : Ty d (n + 4) := .pathP (C.dshift.tsubst TSub.truncSquash) (.var 1) (.var 0)
  let P2 : Ty d (n + 3) := .pi (C.tren (TRen.lift TRen.shift)).tshift P3
  let P1 : Ty d (n + 2) := .pi C.tshift P2
  have h1 : HasType S Φ Γ (.app sq x) (.pi (.trunc A) (P1.tsubst (TSub.lift (TSub.single x)))) := by
    have h0 : HasType S Φ Γ (.app sq x) ((Ty.pi (.trunc A.tshift) P1).tsubst1 x) := HasType.app hsq hx
    have hA_eq : A.tshift.tsubst1 x = A := by
      rw [Ty.tsubst1, Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_id A
    simpa only [Ty.tsubst1, Ty.tsubst, hA_eq] using h0
  have hP2 : TSub.comp (TSub.single y) (TSub.lift (TSub.single x)) = TSub.pair2 x y := by
    funext z; refine Fin.cases rfl (fun w => ?_) z
    refine Fin.cases ?_ (fun _ => rfl) w
    change (x.tshift).tsubst (TSub.single y) = x
    rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id x
  have h2 : HasType S Φ Γ (.app (.app sq x) y) (.pi (C.tsubst1 x) (P2.tsubst (TSub.lift (TSub.pair2 x y)))) := by
    have h0 := HasType.app h1 hy
    rw [Ty.tsubst1, Ty.tsubst_comp, hP2] at h0
    have hCx : C.tshift.tsubst (TSub.pair2 x y) = C.tsubst1 x := by
      rw [Ty.tshift, Ty.tsubst_tren, Ty.tsubst1]; rfl
    simpa only [P1, Ty.tsubst, hCx] using h0
  have hP3 : TSub.comp (TSub.single u) (TSub.lift (TSub.pair2 x y)) = TSub.pair3 x y u := by
    funext z; refine Fin.cases rfl (fun w => ?_) z
    refine Fin.cases ?_ (fun w2 => ?_) w
    · change (y.tshift).tsubst (TSub.single u) = y
      rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id y
    · refine Fin.cases ?_ (fun _ => rfl) w2
      change (x.tshift).tsubst (TSub.single u) = x
      rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id x
  have h3 : HasType S Φ Γ (.app (.app (.app sq x) y) u)
      (.pi (C.tsubst1 y) (P3.tsubst (TSub.lift (TSub.pair3 x y u)))) := by
    have h0 := HasType.app h2 hu
    rw [Ty.tsubst1, Ty.tsubst_comp, hP3] at h0
    have hCy : ((C.tren (TRen.lift TRen.shift)).tshift).tsubst (TSub.pair3 x y u) = C.tsubst1 y := by
      rw [Ty.tshift, Ty.tsubst_tren, Ty.tsubst_tren, Ty.tsubst1]
      congr 1; funext z; refine Fin.cases rfl (fun _ => rfl) z
    simpa only [P2, Ty.tsubst, hCy] using h0
  have h4 := HasType.app h3 hv
  rw [Ty.tsubst1, Ty.tsubst_comp] at h4
  simp only [P3, Ty.tsubst, Ty.tsubst_comp] at h4
  have h5 := HasType.papp h4 r
  have hBody5 : ((C.dshift.tsubst (TSub.comp (TSub.dshift (TSub.comp (TSub.single v) (TSub.lift (TSub.pair3 x y u))))
      TSub.truncSquash)).dsubst1 r) = C.tsubst1 (.squash x y r) := by
    rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id, Ty.tsubst1]
    congr 1; funext z
    refine Fin.cases ?_ (fun k => ?_) z
    · change Tm.dsubst (DSub.single r)
        (Tm.tsubst (TSub.dshift (TSub.comp (TSub.single v) (TSub.lift (TSub.pair3 x y u))))
          (.squash (.var 3) (.var 2) (.var 0))) = .squash x y r
      simp only [Tm.tsubst, TSub.dshift, TSub.dsubst, TSub.comp, Tm.dsubst, Dim.subst]
      have h3v : ((TSub.pair3 x y u).lift 3).tsubst (TSub.single v) = x := by
        change x.tshift.tsubst (TSub.single v) = x
        rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id x
      have h2v : ((TSub.pair3 x y u).lift 2).tsubst (TSub.single v) = y := by
        change y.tshift.tsubst (TSub.single v) = y
        rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id y
      have h3d : (Tm.tsubst (TSub.single v) ((TSub.pair3 x y u).lift 3)).dshift.dsubst (DSub.single r) = x := by
        rw [h3v, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
      have h2d : (Tm.tsubst (TSub.single v) ((TSub.pair3 x y u).lift 2)).dshift.dsubst (DSub.single r) = y := by
        rw [h2v, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
      rw [h3d, h2d]; rfl
    · rfl
  rw [hBody5] at h5
  exact h5

private theorem truncRecFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq : Tm d n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hA : TyWf S Φ Γ A)
    (hC : TyWf S Φ (.snoc Γ (.trunc A)) C)
    (hf : HasType S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub))
    (hsq : HasType S Φ Γ sq (truncSqTy A C))
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.trunc A.dshift))
    (ha : HasType S Φ Γ a (.trunc A))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) a (.trunc A)) :
    HasType S Φ Γ (truncRecFhcomReduct A C f sq r r' φ t a)
      (C.tsubst1 (.fhcom (.trunc A) r r' φ t a)) := by
  have hΓ := hA.ctxWf
  let fill := fhcomFill (.trunc A) r φ t a
  let C_line := C.dshift.tsubst1 fill
  let tube := Tm.truncRec C.dshift f.dshift sq.dshift t
  let cap := Tm.truncRec C f sq a
  have ht_wk1 : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (t.dsubst DSub.wk1) (.trunc A.dshift.dshift) := by
    have h := ht.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift, Ty.dsubst, ty_wk1_dshift] at h; exact h
  have ha_ds : HasType S Φ.dshift Γ.dshift a.dshift (.trunc A.dshift) := ha.dshift
  have hcap_wk1 : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift
      ((t.dsubst DSub.wk1).dsubst1 r.dshift) a.dshift (.trunc A.dshift) := by
    rw [tm_single_dshift_wk1]; exact hcap.dshift
  have hfill : HasType S Φ.dshift Γ.dshift fill (.trunc A.dshift) :=
    .fhcom rfl (.trunc hA.dshift) ht_wk1 ha_ds hcap_wk1
  have hC_ds : TyWf S Φ.dshift (.snoc Γ.dshift (.trunc A.dshift)) C.dshift := hC.dshift
  have hC_line : TyWf S Φ.dshift Γ.dshift C_line := hC_ds.tsubst1 hΓ.dshift hfill
  have hC_line_dsubst1 : ∀ s : Dim d, C_line.dsubst1 s = C.tsubst1 (.fhcom (.trunc A) r s φ t a) := by
    intro s; simp only [C_line, fill, ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1]
  have hfill_face : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift fill t (.trunc A.dshift) := by
    have hcut : FaceEntails (φ.dshift.dshift :: FaceCtx.dshift (φ.dshift :: Φ.dshift)) (φ.dshift.dshift :: Φ.dshift.dshift) :=
      (FaceEntails.tail Φ.dshift φ.dshift).lift.cons
    have h := TmEq.fhcom_face (A := .trunc A.dshift) (r' := .var 0) rfl (.head Φ.dshift φ.dshift)
      (.trunc (hA.dshift.faceCons _)) (ht_wk1.faceCut hcut) (ha_ds.faceCons _) (hcap_wk1.faceCons _)
    rw [tm_single_var0_wk1] at h; exact h
  have hfill_refl : TmEq S Φ Γ (.fhcom (.trunc A) r r φ t a) a (.trunc A) :=
    .fhcom_refl rfl (.refl r) (.trunc hA) ht ha hcap
  have hf_ds : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) f.dshift (C.dshift.tsubst TSub.inTruncSub) := by
    have h := hf.dshift; rw [Ty.dshift, Ty.inTruncSub_dsubst] at h; exact h
  have hsq_ds : HasType S Φ.dshift Γ.dshift sq.dshift (truncSqTy A.dshift C.dshift) := by
    have h := hsq.dshift; rw [Ty.dshift, truncSqTy_dsubst] at h; exact h
  have htube0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube (C.dshift.tsubst1 t) :=
    .truncRec (hA.dshift.faceCons _) (hC_ds.faceCons _) (hf_ds.faceCons _) (hsq_ds.faceCons _) ht
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube C_line :=
    .conv htube0 (TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hC_ds.faceCons _) ht hfill_face.sym)
  have hcap_trunc : HasType S Φ Γ cap (C_line.dsubst1 r) := by
    rw [hC_line_dsubst1 r]
    exact .conv (.truncRec hA hC hf hsq ha) (TyEq.tsubst1_cong hΓ hC ha hfill_refl.sym)
  have htube_r : tube.dsubst1 r = .truncRec C f sq (t.dsubst1 r) := by
    simp only [tube, Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp,
      Tm.dsubst_comp, DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id]
  have hcompat : TmEq S (φ :: Φ) Γ (tube.dsubst1 r) cap (C_line.dsubst1 r) := by
    rw [htube_r, hC_line_dsubst1 r]
    have h1 : TmEq S (φ :: Φ) Γ (.truncRec C f sq (t.dsubst1 r))
        (.truncRec C f sq a) (C.tsubst1 (t.dsubst1 r)) :=
      .truncRec_cong (hA.faceCons _) (hC.faceCons _) (.refl (hC.faceCons _))
        (.refl (hf.faceCons _)) (.refl (hsq.faceCons _)) hcap
    have htr : HasType S (φ :: Φ) Γ (t.dsubst1 r) (.trunc A) := by
      have h := ht.dsubst (DSub.single r)
      change HasType S ((φ.dshift.dsubst1 r) :: (Φ.dshift.dsubst (DSub.single r))) _ _ _ at h
      rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift] at h
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst,
        Ty.dsubst1_dshift] at h
      exact h
    have hty1 : TyEq S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 a) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) htr hcap
    have hty2 : TyEq S (φ :: Φ) Γ (C.tsubst1 a) (C.tsubst1 (.fhcom (.trunc A) r r φ t a)) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) (ha.faceCons _) (hfill_refl.sym.faceCons _)
    exact .conv h1 (.trans hty1 hty2)
  have hres := HasType.com (r' := r') hC_line htube hcap_trunc hcompat
  rw [hC_line_dsubst1 r'] at hres
  exact hres

private theorem truncRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C C' : Ty d (n + 1)} {f f' : Tm d (n + 1)} {sq sq' x x' : Tm d n}
    (hA : TyWf S Φ Γ A)
    (hC1 : TyWf S Φ (.snoc Γ (.trunc A)) C) (hC2 : TyWf S Φ (.snoc Γ (.trunc A)) C')
    (hCeq : TyEq S Φ (.snoc Γ (.trunc A)) C C')
    (hf1 : HasType S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub))
    (hf2 : HasType S Φ (.snoc Γ A) f' (C.tsubst TSub.inTruncSub))
    (hsq1 : HasType S Φ Γ sq (truncSqTy A C))
    (hsq2 : HasType S Φ Γ sq' (truncSqTy A C))
    (hx1 : HasType S Φ Γ x (.trunc A)) (hx2 : HasType S Φ Γ x' (.trunc A))
    (hxeq : TmEq S Φ Γ x x' (.trunc A)) :
    HasType S Φ Γ (.truncRec C f sq x) (C.tsubst1 x) ∧
    HasType S Φ Γ (.truncRec C' f' sq' x') (C.tsubst1 x) ∧
    TyWf S Φ Γ (C.tsubst1 x) := by
  have hΓ := hA.ctxWf
  have hΓA : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  have hSubIn : SubValid S Φ (.snoc Γ A) (.snoc Γ (.trunc A)) TSub.inTruncSub := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change HasType S Φ (.snoc Γ A) (.inTrunc (.var 0)) ((Ty.trunc A).tshift.tsubst TSub.inTruncSub)
      have hty : (Ty.trunc A).tshift.tsubst TSub.inTruncSub = .trunc A.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.trunc A)
      rw [hty]; exact .inTrunc (.var hΓA 0)
    · change HasType S Φ (.snoc Γ A) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inTruncSub)
      have hty : (Γ.lookup j).tshift.tsubst TSub.inTruncSub = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
      rw [hty]; exact .var hΓA j.succ
  have hCf : TyEq S Φ (.snoc Γ A) (C.tsubst TSub.inTruncSub) (C'.tsubst TSub.inTruncSub) :=
    hCeq.tsubst hΓA hSubIn
  have hSqEq : TyEq S Φ Γ (truncSqTy A C) (truncSqTy A C') := truncSqTy_tyEq hA (.refl hA) hC1 hCeq
  have hTy : TyEq S Φ Γ (C'.tsubst1 x') (C.tsubst1 x) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ hx2)) (TyEq.tsubst1_cong hΓ hC1 hx2 hxeq.sym)
  exact ⟨.truncRec hA hC1 hf1 hsq1 hx1,
    .conv (.truncRec hA hC2 (.conv hf2 hCf) (.conv hsq2 hSqEq) hx2) hTy,
    hC1.tsubst1 hΓ hx1⟩

private theorem comTruncReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.trunc A))
    (hb : HasType S Φ Γ b (.trunc (A.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.trunc (A.dsubst1 r))) :
    HasType S Φ Γ (comTruncReduct A r r' φ u b) (.trunc (A.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift
      (.coeTrunc (A.dsubst DSub.wk1) (.var 0) r'.dshift u) (.trunc (A.dsubst1 r').dshift) := by
    have h := HasType.coeTrunc (r := .var 0) (r' := r'.dshift)
      (hA_wk1.faceCut (FaceEntails.tail Φ.dshift φ.dshift).lift)
      (by rw [ty_wk1_dsubst1_var0]; exact hu)
    rw [ty_wk1_dsubst1_dshift] at h; exact h
  have hcap_coe : TmEq S (φ :: Φ) Γ
      ((Tm.coeTrunc (A.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r)
      (.coeTrunc A r r' b) (.trunc (A.dsubst1 r')) := by
    have heq : (Tm.coeTrunc (A.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r =
        .coeTrunc A r r' (u.dsubst1 r) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
        Dim.dsubst1_dshift, Dim.subst_var]
      rfl
    rw [heq]
    exact .coeTrunc_cong (.refl (hA.faceCut (FaceEntails.tail Φ φ).lift)) (.refl r) (.refl r') hcap
  exact .fhcom rfl (.trunc (hA.dsubst1 r')) htube (.coeTrunc hA hb) hcap_coe

private theorem coeTruncFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hv : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v (.trunc (A.dsubst1 r).dshift))
    (hc : HasType S Φ Γ c (.trunc (A.dsubst1 r)))
    (hcap : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.trunc (A.dsubst1 r))) :
    HasType S Φ Γ (coeTruncFhcomReduct A r r' s s' ψ v c) (.trunc (A.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have htube : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift
      (.coeTrunc (A.dsubst DSub.wk1) r.dshift r'.dshift v) (.trunc (A.dsubst1 r').dshift) := by
    have h := HasType.coeTrunc (r := r.dshift) (r' := r'.dshift)
      (hA_wk1.faceCut (FaceEntails.tail Φ.dshift ψ.dshift).lift)
      (by rw [ty_wk1_dsubst1_dshift]; exact hv)
    rw [ty_wk1_dsubst1_dshift] at h; exact h
  have hcap_coe : TmEq S (ψ :: Φ) Γ
      ((Tm.coeTrunc (A.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s)
      (.coeTrunc A r r' c) (.trunc (A.dsubst1 r')) := by
    have heq : (Tm.coeTrunc (A.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s =
        .coeTrunc A r r' (v.dsubst1 s) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
        Dim.dsubst1_dshift]
    rw [heq]
    exact .coeTrunc_cong (.refl (hA.faceCut (FaceEntails.tail Φ ψ).lift)) (.refl r) (.refl r') hcap
  exact .fhcom rfl (.trunc (hA.dsubst1 r')) htube (.coeTrunc hA hc) hcap_coe

private theorem coeTrunc_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A₁ A₂ : Ty (d + 1) n} {r₁ r₂ r₁' r₂' : Dim d} {b₁ b₂ : Tm d n}
    (hA : TyEq S Φ.dshift Γ.dshift A₁ A₂)
    (hA1 : TyWf S Φ.dshift Γ.dshift A₁) (hA2 : TyWf S Φ.dshift Γ.dshift A₂)
    (hr : CofEntails Φ (.ceq r₁ r₂)) (hr' : CofEntails Φ (.ceq r₁' r₂'))
    (hb1 : HasType S Φ Γ b₁ (.trunc (A₁.dsubst1 r₁)))
    (hb2 : HasType S Φ Γ b₂ (.trunc (A₁.dsubst1 r₁))) :
    HasType S Φ Γ (.coeTrunc A₁ r₁ r₁' b₁) (.trunc (A₁.dsubst1 r₁')) ∧
    HasType S Φ Γ (.coeTrunc A₂ r₂ r₂' b₂) (.trunc (A₁.dsubst1 r₁')) ∧
    TyWf S Φ Γ (.trunc (A₁.dsubst1 r₁')) := by
  have hA12r : TyEq S Φ Γ (A₁.dsubst1 r₁) (A₂.dsubst1 r₂) :=
    .trans (hA1.dsubst1_cong hr) (hA.dsubst1 r₂)
  have hA12r' : TyEq S Φ Γ (A₁.dsubst1 r₁') (A₂.dsubst1 r₂') :=
    .trans (hA1.dsubst1_cong hr') (hA.dsubst1 r₂')
  exact ⟨.coeTrunc hA1 hb1, .conv (.coeTrunc hA2 (.conv hb2 (.trunc hA12r))) (.trunc hA12r'.sym),
    .trunc (hA1.dsubst1 r₁')⟩

private theorem split_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ₁ φ₂ ψ₁ ψ₂ : Cof d} {t₁ t₂ u₁ u₂ : Tm d n} {A : Ty d n}
    (hcov : CofEntails Φ (.cor φ₁ ψ₁)) (hA : TyWf S Φ Γ A)
    (hφ : CofEq Φ φ₁ φ₂) (hψ : CofEq Φ ψ₁ ψ₂)
    (ht : TmEq S (φ₁ :: Φ) Γ t₁ t₂ A) (ht1 : HasType S (φ₁ :: Φ) Γ t₁ A) (ht2 : HasType S (φ₁ :: Φ) Γ t₂ A)
    (hu : TmEq S (ψ₁ :: Φ) Γ u₁ u₂ A) (hu1 : HasType S (ψ₁ :: Φ) Γ u₁ A) (hu2 : HasType S (ψ₁ :: Φ) Γ u₂ A)
    (hov : TmEq S (φ₁ :: ψ₁ :: Φ) Γ t₁ u₁ A) :
    HasType S Φ Γ (.split φ₁ t₁ ψ₁ u₁) A ∧ HasType S Φ Γ (.split φ₂ t₂ ψ₂ u₂) A ∧ TyWf S Φ Γ A := by
  have hcov2 := cofEntails_or_of_cofEq hcov hφ hψ
  have ht2' : HasType S (φ₂ :: Φ) Γ t₂ A := ht2.faceCut (faceEntails_cons_of_cofEq hφ)
  have hu2' : HasType S (ψ₂ :: Φ) Γ u₂ A := hu2.faceCut (faceEntails_cons_of_cofEq hψ)
  have hov2' : TmEq S (φ₁ :: ψ₁ :: Φ) Γ t₂ u₂ A := by
    have ht' := ht.faceWeaken (Ψ := φ₁ :: ψ₁ :: Φ) (fun _ hm => by
      cases hm with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
    have hu' := hu.faceCons φ₁
    exact .trans ht'.sym (.trans hov hu')
  have hov2 : TmEq S (φ₂ :: ψ₂ :: Φ) Γ t₂ u₂ A := hov2'.faceCut (faceEntails_cons2_of_cofEq hφ hψ)
  exact ⟨.split hcov hA ht1 hu1 hov, .split hcov2 hA ht2' hu2' hov2, hA⟩

private theorem com_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A₁ A₂ : Ty (d + 1) n} {r₁ r₂ r₁' r₂' : Dim d} {φ₁ φ₂ : Cof d}
    {t₁ t₂ : Tm (d + 1) n} {b₁ b₂ : Tm d n}
    (hA : TyEq S Φ.dshift Γ.dshift A₁ A₂)
    (hA1 : TyWf S Φ.dshift Γ.dshift A₁) (hA2 : TyWf S Φ.dshift Γ.dshift A₂)
    (hr : CofEntails Φ (.ceq r₁ r₂)) (hr' : CofEntails Φ (.ceq r₁' r₂')) (hφ : CofEq Φ φ₁ φ₂)
    (ht : TmEq S (φ₁.dshift :: Φ.dshift) Γ.dshift t₁ t₂ A₁)
    (ht1 : HasType S (φ₁.dshift :: Φ.dshift) Γ.dshift t₁ A₁)
    (ht2 : HasType S (φ₁.dshift :: Φ.dshift) Γ.dshift t₂ A₁)
    (hb : TmEq S Φ Γ b₁ b₂ (A₁.dsubst1 r₁))
    (hb1 : HasType S Φ Γ b₁ (A₁.dsubst1 r₁)) (hb2 : HasType S Φ Γ b₂ (A₁.dsubst1 r₁))
    (hcap : TmEq S (φ₁ :: Φ) Γ (t₁.dsubst1 r₁) b₁ (A₁.dsubst1 r₁)) :
    HasType S Φ Γ (.com A₁ r₁ r₁' φ₁ t₁ b₁) (A₁.dsubst1 r₁') ∧
    HasType S Φ Γ (.com A₂ r₂ r₂' φ₂ t₂ b₂) (A₁.dsubst1 r₁') ∧
    TyWf S Φ Γ (A₁.dsubst1 r₁') := by
  have ht2' : HasType S (φ₂.dshift :: Φ.dshift) Γ.dshift t₂ A₂ :=
    (HasType.conv ht2 (hA.faceCons _)).faceCut (faceEntails_cons_of_cofEq hφ.dshift)
  have hA12r : TyEq S Φ Γ (A₁.dsubst1 r₁) (A₂.dsubst1 r₂) :=
    .trans (hA1.dsubst1_cong hr) (hA.dsubst1 r₂)
  have hA12r' : TyEq S Φ Γ (A₁.dsubst1 r₁') (A₂.dsubst1 r₂') :=
    .trans (hA1.dsubst1_cong hr') (hA.dsubst1 r₂')
  have hb2' : HasType S Φ Γ b₂ (A₂.dsubst1 r₂) := .conv hb2 hA12r
  have hcap2' : TmEq S (φ₁ :: Φ) Γ (t₂.dsubst1 r₂) b₂ (A₁.dsubst1 r₁) := by
    have htr : TmEq S (φ₁ :: Φ) Γ (t₂.dsubst1 r₁) (t₂.dsubst1 r₂) (A₁.dsubst1 r₁) :=
      ht2.dsubst1_face_cong (hr.weaken fun _ hm => .tail _ hm)
    exact .trans htr.sym (.trans (ht.dsubst1_face r₁).sym (.trans hcap (hb.faceCons _)))
  have hcap2 : TmEq S (φ₂ :: Φ) Γ (t₂.dsubst1 r₂) b₂ (A₂.dsubst1 r₂) :=
    (TmEq.conv hcap2' (hA12r.faceCons _)).faceCut (faceEntails_cons_of_cofEq hφ)
  exact ⟨.com hA1 ht1 hb1 hcap, .conv (.com hA2 ht2' hb2' hcap2) hA12r'.sym, hA1.dsubst1 r₁'⟩

private theorem fhcom_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A₁ A₂ : Ty d n} {r₁ r₂ r₁' r₂' : Dim d} {φ₁ φ₂ : Cof d}
    {t₁ t₂ : Tm (d + 1) n} {b₁ b₂ : Tm d n}
    (hd1 : A₁.hasFhcom = true) (hd2 : A₂.hasFhcom = true)
    (hA : TyEq S Φ Γ A₁ A₂) (hA1 : TyWf S Φ Γ A₁) (hA2 : TyWf S Φ Γ A₂)
    (hr : CofEntails Φ (.ceq r₁ r₂)) (hφ : CofEq Φ φ₁ φ₂)
    (ht : TmEq S (φ₁.dshift :: Φ.dshift) Γ.dshift t₁ t₂ A₁.dshift)
    (ht1 : HasType S (φ₁.dshift :: Φ.dshift) Γ.dshift t₁ A₁.dshift)
    (ht2 : HasType S (φ₁.dshift :: Φ.dshift) Γ.dshift t₂ A₁.dshift)
    (hb : TmEq S Φ Γ b₁ b₂ A₁) (hb1 : HasType S Φ Γ b₁ A₁) (hb2 : HasType S Φ Γ b₂ A₁)
    (hcap : TmEq S (φ₁ :: Φ) Γ (t₁.dsubst1 r₁) b₁ A₁) :
    HasType S Φ Γ (.fhcom A₁ r₁ r₁' φ₁ t₁ b₁) A₁ ∧
    HasType S Φ Γ (.fhcom A₂ r₂ r₂' φ₂ t₂ b₂) A₁ ∧
    TyWf S Φ Γ A₁ := by
  have ht2' : HasType S (φ₂.dshift :: Φ.dshift) Γ.dshift t₂ A₂.dshift :=
    (HasType.conv ht2 (hA.dshift.faceCons _)).faceCut (faceEntails_cons_of_cofEq hφ.dshift)
  have hb2' : HasType S Φ Γ b₂ A₂ := .conv hb2 hA
  have hcap2' : TmEq S (φ₁ :: Φ) Γ (t₂.dsubst1 r₂) b₂ A₁ := by
    have htr := ht2.dsubst1_face_cong (hr.weaken fun _ hm => .tail _ hm)
    rw [Ty.dsubst1_dshift] at htr
    have ht12 := ht.dsubst1_face r₁
    rw [Ty.dsubst1_dshift] at ht12
    exact .trans htr.sym (.trans ht12.sym (.trans hcap (hb.faceCons _)))
  have hcap2 : TmEq S (φ₂ :: Φ) Γ (t₂.dsubst1 r₂) b₂ A₂ :=
    (TmEq.conv hcap2' (hA.faceCons _)).faceCut (faceEntails_cons_of_cofEq hφ)
  exact ⟨.fhcom hd1 hA1 ht1 hb1 hcap, .conv (.fhcom hd2 hA2 ht2' hb2' hcap2) hA.sym, hA1⟩

private theorem glue_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ₁ φ₂ : Cof d} {T₁ T₂ B₁ B₂ : Ty d n} {e₁ e₂ : Tm d n}
    (hφ : CofEq Φ φ₁ φ₂) (hT : TyEq S (φ₁ :: Φ) Γ T₁ T₂) (hB : TyEq S Φ Γ B₁ B₂)
    (hT1 : TyWf S (φ₁ :: Φ) Γ T₁) (hT2 : TyWf S (φ₁ :: Φ) Γ T₂)
    (hB1 : TyWf S Φ Γ B₁) (hB2 : TyWf S Φ Γ B₂)
    (he1 : HasType S (φ₁ :: Φ) Γ e₁ (equivTy T₁ B₁))
    (he2 : HasType S (φ₁ :: Φ) Γ e₂ (equivTy T₁ B₁)) :
    TyWf S Φ Γ (.glue φ₁ T₁ e₁ B₁) ∧ TyWf S Φ Γ (.glue φ₂ T₂ e₂ B₂) := by
  have hcut := faceEntails_cons_of_cofEq hφ
  have hT2' := hT2.faceCut hcut
  have he2' : HasType S (φ₂ :: Φ) Γ e₂ (equivTy T₂ B₂) :=
    (HasType.conv he2 (equivTy_cong hT1 (hB1.faceCons _) hT (hB.faceCons _))).faceCut hcut
  exact ⟨.glue hT1 hB1 he1, .glue hT2' hB2 he2'⟩

private theorem glueTm_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ₁ φ₂ : Cof d} {T₁ T₂ B₁ B₂ : Ty d n} {e₁ e₂ t₁ t₂ a₁ a₂ : Tm d n}
    (hφ : CofEq Φ φ₁ φ₂) (hT : TyEq S (φ₁ :: Φ) Γ T₁ T₂) (hB : TyEq S Φ Γ B₁ B₂)
    (he : TmEq S (φ₁ :: Φ) Γ e₁ e₂ (equivTy T₁ B₁))
    (ht : TmEq S (φ₁ :: Φ) Γ t₁ t₂ T₁) (ha : TmEq S Φ Γ a₁ a₂ B₁)
    (hbd : TmEq S (φ₁ :: Φ) Γ (.app (.fst e₁) t₁) a₁ B₁)
    (hT1 : TyWf S (φ₁ :: Φ) Γ T₁) (hT2 : TyWf S (φ₁ :: Φ) Γ T₂)
    (hB1 : TyWf S Φ Γ B₁) (hB2 : TyWf S Φ Γ B₂)
    (he1 : HasType S (φ₁ :: Φ) Γ e₁ (equivTy T₁ B₁)) (he2 : HasType S (φ₁ :: Φ) Γ e₂ (equivTy T₁ B₁))
    (ht1 : HasType S (φ₁ :: Φ) Γ t₁ T₁) (ht2 : HasType S (φ₁ :: Φ) Γ t₂ T₁)
    (ha1 : HasType S Φ Γ a₁ B₁) (ha2 : HasType S Φ Γ a₂ B₁) :
    HasType S Φ Γ (.glueTm φ₁ T₁ e₁ B₁ t₁ a₁) (.glue φ₁ T₁ e₁ B₁) ∧
    HasType S Φ Γ (.glueTm φ₂ T₂ e₂ B₂ t₂ a₂) (.glue φ₁ T₁ e₁ B₁) ∧
    TyWf S Φ Γ (.glue φ₁ T₁ e₁ B₁) := by
  have hcut := faceEntails_cons_of_cofEq hφ
  have hT2' := hT2.faceCut hcut
  have he2' : HasType S (φ₂ :: Φ) Γ e₂ (equivTy T₂ B₂) :=
    (HasType.conv he2 (equivTy_cong hT1 (hB1.faceCons _) hT (hB.faceCons _))).faceCut hcut
  have ht2' : HasType S (φ₂ :: Φ) Γ t₂ T₂ := (HasType.conv ht2 hT).faceCut hcut
  have ha2' : HasType S Φ Γ a₂ B₂ := .conv ha2 hB
  have hbd2 : TmEq S (φ₂ :: Φ) Γ (.app (.fst e₂) t₂) a₂ B₂ := by
    have h1 : TmEq S (φ₁ :: Φ) Γ (.app (.fst e₁) t₁) (.app (.fst e₂) t₂) B₁ := by
      have h := TmEq.app_cong (.fst_cong he) ht
      rw [ty_tshift_tsubst1] at h; exact h
    exact (TmEq.conv (h1.sym.trans (hbd.trans (ha.faceCons _))) (hB.faceCons _)).faceCut hcut
  have hGlueEq : TyEq S Φ Γ (.glue φ₁ T₁ e₁ B₁) (.glue φ₂ T₂ e₂ B₂) :=
    .glue_cong hφ hT hB he
  exact ⟨.glueTm hT1 hB1 he1 ht1 ha1 hbd,
    .conv (.glueTm hT2' hB2 he2' ht2' ha2' hbd2) hGlueEq.sym,
    .glue hT1 hB1 he1⟩

set_option maxHeartbeats 1400000 in
mutual
  theorem HasType.tyWf {S : Sig} (hSig : SigWf S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → TyWf S Φ Γ A
    | _, _, _, _, _, _, .var hΓ x => hΓ.lookup_tyWf x
    | _, _, _, _, _, _, .const hΓ hc => ((hSig.lookup_tyWf hc).closedShift hΓ)
    | _, _, _, _, _, _, .emptyRec hC ht => hC.tsubst1 ht.ctxWf ht
    | _, _, _, _, _, _, .tt hΓ => .unit hΓ
    | _, _, _, _, _, _, .true hΓ => .bool hΓ
    | _, _, _, _, _, _, .false hΓ => .bool hΓ
    | _, _, _, _, _, _, .boolRec hC ht _ _ => hC.tsubst1 ht.ctxWf ht
    | _, _, _, _, _, _, .zero hΓ => .nat hΓ
    | _, _, _, _, _, _, .succ ht => .nat ht.ctxWf
    | _, _, _, _, _, _, .natRec hC _ _ ht => hC.tsubst1 ht.ctxWf ht
    | _, _, _, _, _, _, .inl hA hB _ => .sum hA hB
    | _, _, _, _, _, _, .inr hA hB _ => .sum hA hB
    | _, _, _, _, _, _, .sumRec _ _ hC _ _ ht => hC.tsubst1 ht.ctxWf ht
    | _, _, _, _, _, _, .lam hA ht => .pi hA (ht.tyWf hSig)
    | _, _, _, _, _, _, .app hf hu => ((hf.tyWf hSig).inv_pi).2.tsubst1 hu.ctxWf hu
    | _, _, _, _, _, _, .pair hA hB _ _ => .sigma hA hB
    | _, _, _, _, _, _, .fst hp => ((hp.tyWf hSig).inv_sigma).1
    | _, _, _, _, _, _, .snd hp => ((hp.tyWf hSig).inv_sigma).2.tsubst1 hp.ctxWf (.fst hp)
    | _, _, _, _, _, _, .plam hA _ h0 h1 => .pathP hA (h0.presup hSig).2.1 (h1.presup hSig).2.1
    | _, _, _, _, _, _, .papp hp r => ((hp.tyWf hSig).inv_pathP).1.dsubst1 r
    | _, _, _, _, _, _, .abort _ hA => hA
    | _, _, _, _, _, _, .split _ hA _ _ _ => hA
    | _, _, _, _, _, _, .com hA _ _ _ => hA.dsubst1 _
    | _, _, _, _, _, _, .fhcom _ hA _ _ _ => hA
    | _, _, _, _, _, _, .ann hA _ => hA
    | _, _, _, _, _, _, .cEmpty l hΓ => .u l hΓ
    | _, _, _, _, _, _, .cUnit l hΓ => .u l hΓ
    | _, _, _, _, _, _, .cBool l hΓ => .u l hΓ
    | _, _, _, _, _, _, .cNat l hΓ => .u l hΓ
    | _, _, _, _, _, _, .cU _ hΓ => .u _ hΓ
    | _, _, _, _, _, _, .cSum ha _ => .u _ ha.ctxWf
    | _, _, _, _, _, _, .cPi ha _ => .u _ ha.ctxWf
    | _, _, _, _, _, _, .cSigma ha _ => .u _ ha.ctxWf
    | _, _, _, _, _, _, .cPathP _ h0 _ => .u _ h0.ctxWf
    | _, _, _, _, _, _, .cGlue _ hb _ => .u _ hb.ctxWf
    | _, _, _, _, _, _, .lift ha => .u _ ha.ctxWf
    | _, _, _, _, _, _, .glueTm hT hB he _ _ _ => .glue hT hB he
    | _, _, _, _, _, _, .unglue _ hB _ _ => hB
    | _, _, _, _, _, _, .nil hA => .list hA
    | _, _, _, _, _, _, .cons hh _ => .list (hh.tyWf hSig)
    | _, _, _, _, _, _, .listRec _ hC _ _ hxs => hC.tsubst1 hxs.ctxWf hxs
    | _, _, _, _, _, _, .cList ha => .u _ ha.ctxWf
    | _, _, _, _, _, _, .base hΓ => .s1 hΓ
    | _, _, _, _, _, _, .loop _ hΓ => .s1 hΓ
    | _, _, _, _, _, _, .s1Rec hC _ _ _ _ hx => hC.tsubst1 hx.ctxWf hx
    | _, _, _, _, _, _, .cS1 l hΓ => .u l hΓ
    | _, _, _, _, _, _, .north hA => .susp hA
    | _, _, _, _, _, _, .south hA => .susp hA
    | _, _, _, _, _, _, .merid _ ha => .susp (ha.tyWf hSig)
    | _, _, _, _, _, _, .suspRec _ hC _ _ _ _ _ hx => hC.tsubst1 hx.ctxWf hx
    | _, _, _, _, _, _, .coeSusp hA _ => .susp (hA.dsubst1 _)
    | _, _, _, _, _, _, .cSusp ha => .u _ ha.ctxWf
    | _, _, _, _, _, _, .inTrunc ha => .trunc (ha.tyWf hSig)
    | _, _, _, _, _, _, .squash _ hx _ => hx.tyWf hSig
    | _, _, _, _, _, _, .truncRec _ hC _ _ hx => hC.tsubst1 hx.ctxWf hx
    | _, _, _, _, _, _, .coeTrunc hA _ => .trunc (hA.dsubst1 _)
    | _, _, _, _, _, _, .cTrunc ha => .u _ ha.ctxWf
    | _, _, _, _, _, _, .conv _ hAB => (hAB.tyWfs hSig).2

  theorem TyEq.tyWfs {S : Sig} (hSig : SigWf S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n},
        TyEq S Φ Γ A B → TyWf S Φ Γ A ∧ TyWf S Φ Γ B
    | _, _, _, _, _, _, .refl hA => ⟨hA, hA⟩
    | _, _, _, _, _, _, .sym h' => ⟨(h'.tyWfs hSig).2, (h'.tyWfs hSig).1⟩
    | _, _, _, _, _, _, .trans h1 h2 => ⟨(h1.tyWfs hSig).1, (h2.tyWfs hSig).2⟩
    | _, _, _, _, _, _, .absurd _ hA hB => ⟨hA, hB⟩
    | _, _, _, _, _, _, .split _ hA hB _ _ => ⟨hA, hB⟩
    | _, _, _, _, _, _, .sum hA hB =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        ⟨.sum hA1 hB1, .sum hA2 hB2⟩
    | _, _, _, _, _, _, .pi _ hA hB =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        ⟨.pi hA1 hB1, .pi hA2 (hB2.ctxConv1 hA2 hA.sym)⟩
    | _, _, _, _, _, _, .sigma _ hA hB =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        ⟨.sigma hA1 hB1, .sigma hA2 (hB2.ctxConv1 hA2 hA.sym)⟩
    | _, _, _, _, _, _, .pathP hA h0 h1 =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨ha0, ha0', _⟩ := h0.presup hSig
        let ⟨ha1, ha1', _⟩ := h1.presup hSig
        ⟨.pathP hA1 ha0 ha1,
          .pathP hA2 (.conv ha0' (hA.dsubst1 .zero)) (.conv ha1' (hA.dsubst1 .one))⟩
    | _, _, _, _, _, _, .el_cong ha =>
        let ⟨ha1, ha2, _⟩ := ha.presup hSig
        ⟨.el ha1, .el ha2⟩
    | _, _, _, _, _, _, .el_cEmpty l hΓ => ⟨.el (.cEmpty l hΓ), .empty hΓ⟩
    | _, _, _, _, _, _, .el_cUnit l hΓ => ⟨.el (.cUnit l hΓ), .unit hΓ⟩
    | _, _, _, _, _, _, .el_cBool l hΓ => ⟨.el (.cBool l hΓ), .bool hΓ⟩
    | _, _, _, _, _, _, .el_cNat l hΓ => ⟨.el (.cNat l hΓ), .nat hΓ⟩
    | _, _, _, _, _, _, .el_cU hjl hΓ => ⟨.el (.cU hjl hΓ), .u _ hΓ⟩
    | _, _, _, _, _, _, .el_cSum ha hb => ⟨.el (.cSum ha hb), .sum (.el ha) (.el hb)⟩
    | _, _, _, _, _, _, .el_cPi ha hb => ⟨.el (.cPi ha hb), .pi (.el ha) (.el hb)⟩
    | _, _, _, _, _, _, .el_cSigma ha hb => ⟨.el (.cSigma ha hb), .sigma (.el ha) (.el hb)⟩
    | _, _, _, _, _, _, .el_cPathP ha h0 h1 => ⟨.el (.cPathP ha h0 h1), .pathP (.el ha) h0 h1⟩
    | _, _, _, _, _, _, .el_cGlue ht hb he => ⟨.el (.cGlue ht hb he), .glue (.el ht) (.el hb) he⟩
    | _, _, _, _, _, _, .el_lift ha => ⟨.el (.lift ha), .el ha⟩
    | _, _, _, _, _, _, .glue_face hφ hT hB he =>
        ⟨.glue hT hB he, hT.faceCut (faceEntails_of_entails hφ)⟩
    | _, _, _, _, _, _, .glue_cong hφ hT hB he =>
        let ⟨hT1, hT2⟩ := hT.tyWfs hSig
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        let ⟨he1, he2, _⟩ := he.presup hSig
        glue_cong_presup hφ hT hB hT1 hT2 hB1 hB2 he1 he2
    | _, _, _, _, _, _, .sum_inj_l h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_sum.1, h2.inv_sum.1⟩
    | _, _, _, _, _, _, .sum_inj_r h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_sum.2, h2.inv_sum.2⟩
    | _, _, _, _, _, _, .pi_inj_dom h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_pi.1, h2.inv_pi.1⟩
    | _, _, _, _, _, _, .pi_inj_cod h ha =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_pi.2.tsubst1 ha.ctxWf ha, h2.inv_pi.2.tsubst1 ha.ctxWf (.conv ha (.pi_inj_dom h))⟩
    | _, _, _, _, _, _, .sigma_inj_dom h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_sigma.1, h2.inv_sigma.1⟩
    | _, _, _, _, _, _, .sigma_inj_cod h ha =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_sigma.2.tsubst1 ha.ctxWf ha, h2.inv_sigma.2.tsubst1 ha.ctxWf (.conv ha (.sigma_inj_dom h))⟩
    | _, _, _, _, _, _, .pathP_inj_ty r h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_pathP.1.dsubst1 r, h2.inv_pathP.1.dsubst1 r⟩
    | _, _, _, _, _, _, .u_pred_inj h => ⟨.u _ h.ctxWf, .u _ h.ctxWf⟩
    | _, _, _, _, _, _, .u_succ_cong h => ⟨.u _ h.ctxWf, .u _ h.ctxWf⟩
    | _, _, _, _, _, _, .list hA =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        ⟨.list hA1, .list hA2⟩
    | _, _, _, _, _, _, .el_cList ha => ⟨.el (.cList ha), .list (.el ha)⟩
    | _, _, _, _, _, _, .list_inj h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_list, h2.inv_list⟩
    | _, _, _, _, _, _, .el_cS1 l hΓ => ⟨.el (.cS1 l hΓ), .s1 hΓ⟩
    | _, _, _, _, _, _, .susp hA =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        ⟨.susp hA1, .susp hA2⟩
    | _, _, _, _, _, _, .el_cSusp ha => ⟨.el (.cSusp ha), .susp (.el ha)⟩
    | _, _, _, _, _, _, .susp_inj h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_susp, h2.inv_susp⟩
    | _, _, _, _, _, _, .trunc hA =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        ⟨.trunc hA1, .trunc hA2⟩
    | _, _, _, _, _, _, .el_cTrunc ha => ⟨.el (.cTrunc ha), .trunc (.el ha)⟩
    | _, _, _, _, _, _, .trunc_inj h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_trunc, h2.inv_trunc⟩

  theorem TmEq.presup {S : Sig} (hSig : SigWf S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
        TmEq S Φ Γ t u A → HasType S Φ Γ t A ∧ HasType S Φ Γ u A ∧ TyWf S Φ Γ A
    | _, _, _, _, _, _, _, .refl ht => ⟨ht, ht, ht.tyWf hSig⟩
    | _, _, _, _, _, _, _, .sym h' =>
        let ⟨h1, h2, hA⟩ := h'.presup hSig
        ⟨h2, h1, hA⟩
    | _, _, _, _, _, _, _, .trans h1 h2 =>
        let ⟨ht, _, hA⟩ := h1.presup hSig
        let ⟨_, hv, _⟩ := h2.presup hSig
        ⟨ht, hv, hA⟩
    | _, _, _, _, _, _, _, .conv h' hAB =>
        let ⟨h1, h2, _⟩ := h'.presup hSig
        ⟨.conv h1 hAB, .conv h2 hAB, (hAB.tyWfs hSig).2⟩
    | _, _, _, _, _, _, _, .absurd _ ht hu => ⟨ht, hu, ht.tyWf hSig⟩
    | _, _, _, _, _, _, _, .split _ ht hu _ _ => ⟨ht, hu, ht.tyWf hSig⟩
    | _, _, _, _, _, _, _, .const_delta hΓ hc =>
        ⟨.const hΓ hc, (hSig.lookup_def_hasType hc).closedShift hΓ,
          (hSig.lookup_tyWf hc).closedShift hΓ⟩
    | _, _, _, _, _, _, _, .ann_beta hA ht => ⟨.ann hA ht, ht, hA⟩
    | _, _, _, _, _, _, _, .unit_eta ht hu => ⟨ht, hu, .unit ht.ctxWf⟩
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1 =>
        let hΓ := h0.ctxWf
        ⟨.boolRec hC (.true hΓ) h0 h1, h0, hC.tsubst1 hΓ (.true hΓ)⟩
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1 =>
        let hΓ := h0.ctxWf
        ⟨.boolRec hC (.false hΓ) h0 h1, h1, hC.tsubst1 hΓ (.false hΓ)⟩
    | _, _, _, _, _, _, _, .natRec_zero hC hz hs =>
        let hΓ := hz.ctxWf
        ⟨.natRec hC hz hs (.zero hΓ), hz, hC.tsubst1 hΓ (.zero hΓ)⟩
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht =>
        let hΓ := ht.ctxWf
        let hrec := HasType.natRec hC hz hs ht
        let hstep := hs.tsubst2 hΓ ht hrec
        ⟨.natRec hC hz hs (.succ ht),
          by simp only [Ty.tsubst1, Ty.tsubst2, Ty.tsubst_comp, TSub.pair2_natStep] at hstep ⊢; exact hstep,
          hC.tsubst1 hΓ (.succ ht)⟩
    | _, _, _, _, _, _, _, .sumRec_inl hA hB hC hu hv ha =>
        let hΓ := hA.ctxWf
        let hstep := hu.tsubst1 hΓ ha
        ⟨.sumRec hA hB hC hu hv (.inl hA hB ha),
          by simp only [Ty.tsubst1, Ty.tsubst_comp, TSub.single_inlSub] at hstep ⊢; exact hstep,
          hC.tsubst1 hΓ (.inl hA hB ha)⟩
    | _, _, _, _, _, _, _, .sumRec_inr hA hB hC hu hv hb =>
        let hΓ := hA.ctxWf
        let hstep := hv.tsubst1 hΓ hb
        ⟨.sumRec hA hB hC hu hv (.inr hA hB hb),
          by simp only [Ty.tsubst1, Ty.tsubst_comp, TSub.single_inrSub] at hstep ⊢; exact hstep,
          hC.tsubst1 hΓ (.inr hA hB hb)⟩
    | _, _, _, _, _, _, _, .pi_beta hA ht hu =>
        ⟨.app (.lam hA ht) hu, ht.tsubst1 hu.ctxWf hu, (ht.tyWf hSig).tsubst1 hu.ctxWf hu⟩
    | _, _, _, _, _, _, _, .pi_eta _ hf hg _ => ⟨hf, hg, hf.tyWf hSig⟩
    | _, _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu => ⟨.fst (.pair hA hB ht hu), ht, hA⟩
    | _, _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu =>
        let hΓ := hA.ctxWf
        let hp := HasType.pair hA hB ht hu
        let hTy := TyEq.tsubst1_cong hΓ hB (.fst hp) (.sigma_fst_beta hA hB ht hu)
        ⟨.conv (.snd hp) hTy, hu, hB.tsubst1 hΓ ht⟩
    | _, _, _, _, _, _, _, .sigma_eta hp hq _ _ => ⟨hp, hq, hp.tyWf hSig⟩
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 h1 =>
        ⟨.papp (.plam hA ht h0 h1) r, ht.dsubst1 r, hA.dsubst1 r⟩
    | _, _, _, _, _, _, _, .papp_zero hp =>
        let ⟨hA, ha0, _⟩ := (hp.tyWf hSig).inv_pathP
        ⟨.papp hp .zero, ha0, hA.dsubst1 .zero⟩
    | _, _, _, _, _, _, _, .papp_one hp =>
        let ⟨hA, _, ha1⟩ := (hp.tyWf hSig).inv_pathP
        ⟨.papp hp .one, ha1, hA.dsubst1 .one⟩
    | _, _, _, _, _, _, _, .pathP_eta hp hq _ => ⟨hp, hq, hp.tyWf hSig⟩
    | _, _, _, _, _, _, _, .split_l hφ hA ht hu hov =>
        ⟨.split (.or_l hφ) hA ht hu hov, ht.faceCut (faceEntails_of_entails hφ), hA⟩
    | _, _, _, _, _, _, _, .split_r hψ hA ht hu hov =>
        ⟨.split (.or_r hψ) hA ht hu hov, hu.faceCut (faceEntails_of_entails hψ), hA⟩
    | _, _, _, _, _, _, _, .com_refl hrr' hA ht hb hcap =>
        ⟨.com hA ht hb hcap, .conv hb (hA.dsubst1_cong hrr'), hA.dsubst1 _⟩
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hcap =>
        ⟨.com hA ht hb hcap, (ht.dsubst1_face _).faceCut (faceEntails_of_entails hφ), hA.dsubst1 _⟩
    | _, _, _, _, _, _, _, .com_fhcom (r := r) (r' := r') hd hA ht hb hcap =>
        let h1 : HasType S _ _ (.com _ r r' _ _ _) _ := by
          have h := HasType.com (r := r) (r' := r') hA.dshift ht (by rw [Ty.dsubst1_dshift]; exact hb)
            (by rw [Ty.dsubst1_dshift]; exact hcap)
          rw [Ty.dsubst1_dshift] at h; exact h
        ⟨h1, .fhcom (Ty.hasFhcom_of_isDiscreteHead hd) hA ht hb hcap, hA⟩
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hcap =>
        ⟨.com (.pi hA hB) ht hb hcap, comPiReduct_hasType hA hB ht hb hcap,
          .pi (hA.dsubst1 _) (hB.dsubst1_snoc _)⟩
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hcap =>
        ⟨.com (.sigma hA hB) ht hb hcap, comSigmaReduct_hasType hA hB ht hb hcap,
          .sigma (hA.dsubst1 _) (hB.dsubst1_snoc _)⟩
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hcap =>
        ⟨.com (.pathP hA ha0 ha1) ht hb hcap, comPathPReduct_hasType hA ha0 ha1 ht hb hcap,
          (TyWf.pathP hA ha0 ha1).dsubst1 _⟩
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 _ hb hb0 _ hcap hcap0 =>
        ⟨.com (.sum hA hB) ht hb hcap, .inl (hA.dsubst1 _) (hB.dsubst1 _) (.com hA ht0 hb0 hcap0),
          .sum (hA.dsubst1 _) (hB.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 _ hb hb0 _ hcap hcap0 =>
        ⟨.com (.sum hA hB) ht hb hcap, .inr (hA.dsubst1 _) (hB.dsubst1 _) (.com hB ht0 hb0 hcap0),
          .sum (hA.dsubst1 _) (hB.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .fhcom_refl hd _ hA ht hb hcap =>
        ⟨.fhcom hd hA ht hb hcap, hb, hA⟩
    | _, _, _, _, _, _, _, .fhcom_face hd hφ hA ht hb hcap =>
        let htr := (ht.dsubst1_face _).faceCut (faceEntails_of_entails hφ)
        ⟨.fhcom hd hA ht hb hcap, by rw [Ty.dsubst1_dshift] at htr; exact htr, hA⟩
    | _, _, _, _, _, _, _, .fhcom_true ht hb hteq hbeq =>
        let hΓ := hb.ctxWf
        let hcap := (hteq.dsubst1_face _).trans (hbeq.faceCons _).sym
        ⟨.fhcom rfl (.bool hΓ) ht hb hcap, .true hΓ, .bool hΓ⟩
    | _, _, _, _, _, _, _, .fhcom_false ht hb hteq hbeq =>
        let hΓ := hb.ctxWf
        let hcap := (hteq.dsubst1_face _).trans (hbeq.faceCons _).sym
        ⟨.fhcom rfl (.bool hΓ) ht hb hcap, .false hΓ, .bool hΓ⟩
    | _, _, _, _, _, _, _, .fhcom_zero ht hb hteq hbeq =>
        let hΓ := hb.ctxWf
        let hcap := (hteq.dsubst1_face _).trans (hbeq.faceCons _).sym
        ⟨.fhcom rfl (.nat hΓ) ht hb hcap, .zero hΓ, .nat hΓ⟩
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 _ hb hb0 _ hcap hcap0 =>
        let hΓ := hb.ctxWf
        ⟨.fhcom rfl (.nat hΓ) ht hb hcap, .succ (.fhcom rfl (.nat hΓ) ht0 hb0 hcap0), .nat hΓ⟩
    | _, _, _, _, _, _, _, .fhcom_inl (r := r) (r' := r') hA hB ht ht0 _ hb hb0 _ hcap hcap0 =>
        let hcom : HasType S _ _ (.com _ r r' _ _ _) _ := by
          have h := HasType.com (r := r) (r' := r') hA.dshift ht0 (by rw [Ty.dsubst1_dshift]; exact hb0)
            (by rw [Ty.dsubst1_dshift]; exact hcap0)
          rw [Ty.dsubst1_dshift] at h; exact h
        ⟨.fhcom rfl (.sum hA hB) ht hb hcap, .inl hA hB hcom, .sum hA hB⟩
    | _, _, _, _, _, _, _, .fhcom_inr (r := r) (r' := r') hA hB ht ht0 _ hb hb0 _ hcap hcap0 =>
        let hcom : HasType S _ _ (.com _ r r' _ _ _) _ := by
          have h := HasType.com (r := r) (r' := r') hB.dshift ht0 (by rw [Ty.dsubst1_dshift]; exact hb0)
            (by rw [Ty.dsubst1_dshift]; exact hcap0)
          rw [Ty.dsubst1_dshift] at h; exact h
        ⟨.fhcom rfl (.sum hA hB) ht hb hcap, .inr hA hB hcom, .sum hA hB⟩
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht =>
        let ⟨hC1, hC2⟩ := hC.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let hΓ := ht1.ctxWf
        let hTy := (hC.sym.tsubst hΓ (SubValid.single hΓ ht2)).trans
          (TyEq.tsubst1_cong hΓ hC1 ht2 ht.sym)
        ⟨.emptyRec hC1 ht1, .conv (.emptyRec hC2 ht2) hTy, hC1.tsubst1 hΓ ht1⟩
    | _, _, _, _, _, _, _, .boolRec_cong hC ht h0 h1 =>
        let ⟨hC1, hC2⟩ := hC.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hu0, hu0', _⟩ := h0.presup hSig
        let ⟨hu1, hu1', _⟩ := h1.presup hSig
        let hΓ := ht1.ctxWf
        let hu0'' := HasType.conv hu0' (hC.tsubst hΓ (SubValid.single hΓ (.true hΓ)))
        let hu1'' := HasType.conv hu1' (hC.tsubst hΓ (SubValid.single hΓ (.false hΓ)))
        let hTy := (hC.sym.tsubst hΓ (SubValid.single hΓ ht2)).trans
          (TyEq.tsubst1_cong hΓ hC1 ht2 ht.sym)
        ⟨.boolRec hC1 ht1 hu0 hu1, .conv (.boolRec hC2 ht2 hu0'' hu1'') hTy, hC1.tsubst1 hΓ ht1⟩
    | _, _, _, _, _, _, _, .succ_cong ht =>
        let ⟨ht1, ht2, hA⟩ := ht.presup hSig
        ⟨.succ ht1, .succ ht2, hA⟩
    | _, _, _, _, _, _, _, .natRec_cong hC1 hC hz hs ht =>
        let ⟨_, hC2⟩ := hC.tyWfs hSig
        let ⟨hz1, hz2, _⟩ := hz.presup hSig
        let ⟨hs1, hs2, _⟩ := hs.presup hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        natRec_cong_presup hC1 hC2 hC hz1 hz2 hs1 hs2 ht1 ht2 ht
    | _, _, _, _, _, _, _, .inl_cong hA hB ht =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        ⟨.inl hA hB ht1, .inl hA hB ht2, .sum hA hB⟩
    | _, _, _, _, _, _, _, .inr_cong hA hB hu =>
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        ⟨.inr hA hB hu1, .inr hA hB hu2, .sum hA hB⟩
    | _, _, _, _, _, _, _, .sumRec_cong hA hB hC hu hv ht =>
        let ⟨hC1, hC2⟩ := hC.tyWfs hSig
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        let ⟨hv1, hv2, _⟩ := hv.presup hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        sumRec_cong_presup hA hB hC1 hC2 hC hu1 hu2 hv1 hv2 ht1 ht2 ht
    | _, _, _, _, _, _, _, .lam_cong hA1 hA ht =>
        let ⟨_, hA2⟩ := hA.tyWfs hSig
        let ⟨ht1, ht2, hB⟩ := ht.presup hSig
        let h2 : HasType S _ _ (.lam _ _) (.pi _ _) :=
          .conv (.lam hA2 (ht2.ctxConv1 hA2 hA.sym)) (.pi hA2 hA.sym (.refl (hB.ctxConv1 hA2 hA.sym)))
        ⟨.lam hA1 ht1, h2, .pi hA1 hB⟩
    | _, _, _, _, _, _, _, .app_cong hf hu =>
        let ⟨hf1, hf2, hPi⟩ := hf.presup hSig
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        let ⟨_, hB⟩ := hPi.inv_pi
        let hΓ := hu1.ctxWf
        let hTy := TyEq.tsubst1_cong hΓ hB hu2 hu.sym
        ⟨.app hf1 hu1, .conv (.app hf2 hu2) hTy, hB.tsubst1 hΓ hu1⟩
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        let hTy := TyEq.tsubst1_cong hA.ctxWf hB ht1 ht
        ⟨.pair hA hB ht1 hu1, .pair hA hB ht2 (.conv hu2 hTy), .sigma hA hB⟩
    | _, _, _, _, _, _, _, .fst_cong hp =>
        let ⟨hp1, hp2, hSigTy⟩ := hp.presup hSig
        ⟨.fst hp1, .fst hp2, hSigTy.inv_sigma.1⟩
    | _, _, _, _, _, _, _, .snd_cong hp =>
        let ⟨hp1, hp2, hSigTy⟩ := hp.presup hSig
        let ⟨_, hB⟩ := hSigTy.inv_sigma
        let hΓ := hp1.ctxWf
        let hTy := TyEq.tsubst1_cong hΓ hB (.fst hp2) (.fst_cong hp.sym)
        ⟨.snd hp1, .conv (.snd hp2) hTy, hB.tsubst1 hΓ (.fst hp1)⟩
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1 =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨_, ha0, _⟩ := h0.presup hSig
        let ⟨_, ha1, _⟩ := h1.presup hSig
        let h0' := (ht.dsubst1 .zero).sym.trans h0
        let h1' := (ht.dsubst1 .one).sym.trans h1
        ⟨.plam hA ht1 h0 h1, .plam hA ht2 h0' h1', .pathP hA ha0 ha1⟩
    | _, _, _, _, _, _, _, .papp_cong hp hr =>
        let ⟨hp1, hp2, hPath⟩ := hp.presup hSig
        let ⟨hA, _, _⟩ := hPath.inv_pathP
        ⟨.papp hp1 _, .conv (.papp hp2 _) (hA.dsubst1_cong hr).sym, hA.dsubst1 _⟩
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        split_cong_presup hcov hA hφ hψ ht ht1 ht2 hu hu1 hu2 hov
    | _, _, _, _, _, _, _, .com_cong hA hr hr' hφ ht hb hcap =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        com_cong_presup hA hA1 hA2 hr hr' hφ ht ht1 ht2 hb hb1 hb2 hcap
    | _, _, _, _, _, _, _, .fhcom_cong hd1 hd2 hA hr _ hφ ht hb hcap =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        fhcom_cong_presup hd1 hd2 hA hA1 hA2 hr hφ ht ht1 ht2 hb hb1 hb2 hcap
    | _, _, _, _, _, _, _, .ann_cong hA ht =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        ⟨.ann hA1 ht1, .conv (.ann hA2 (.conv ht2 hA)) hA.sym, hA1⟩
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hcap =>
        ⟨.com (.glue hT hB he) ht hb hcap,
          comGlueReduct_hasType hT hB he ht hb hcap,
          (TyWf.glue hT hB he).dsubst1 _⟩
    | _, _, _, _, _, _, _, .com_u hΓ ht hb hcap =>
        ⟨.com (.u _ hΓ.dshift) ht hb hcap, comUReduct_hasType hΓ ht hb hcap, .u _ hΓ⟩
    | _, _, _, _, _, _, _, .lift_cEmpty l hΓ => ⟨.lift (.cEmpty l hΓ), .cEmpty (l + 1) hΓ, .u (l + 1) hΓ⟩
    | _, _, _, _, _, _, _, .lift_cUnit l hΓ => ⟨.lift (.cUnit l hΓ), .cUnit (l + 1) hΓ, .u (l + 1) hΓ⟩
    | _, _, _, _, _, _, _, .lift_cBool l hΓ => ⟨.lift (.cBool l hΓ), .cBool (l + 1) hΓ, .u (l + 1) hΓ⟩
    | _, _, _, _, _, _, _, .lift_cNat l hΓ => ⟨.lift (.cNat l hΓ), .cNat (l + 1) hΓ, .u (l + 1) hΓ⟩
    | _, _, _, _, _, _, _, .lift_cU hjl hΓ =>
        ⟨.lift (.cU hjl hΓ), .cU (Nat.lt_succ_of_lt hjl) hΓ, .u _ hΓ⟩
    | _, _, _, _, _, _, _, .lift_cSum ha hb =>
        ⟨.lift (.cSum ha hb), .cSum (.lift ha) (.lift hb), .u _ ha.ctxWf⟩
    | _, _, _, _, _, _, _, .lift_cPi ha hb =>
        let hb' := hb.ctxConv1 (.el (.lift ha)) (.el_lift ha)
        ⟨.lift (.cPi ha hb), .cPi (.lift ha) (.lift hb'), .u _ ha.ctxWf⟩
    | _, _, _, _, _, _, _, .lift_cSigma ha hb =>
        let hb' := hb.ctxConv1 (.el (.lift ha)) (.el_lift ha)
        ⟨.lift (.cSigma ha hb), .cSigma (.lift ha) (.lift hb'), .u _ ha.ctxWf⟩
    | _, _, _, _, _, _, _, .lift_cPathP ha h0 h1 =>
        let h0' := HasType.conv h0 (TyEq.el_lift (ha.dsubst1 .zero)).sym
        let h1' := HasType.conv h1 (TyEq.el_lift (ha.dsubst1 .one)).sym
        ⟨.lift (.cPathP ha h0 h1), .cPathP (.lift ha) h0' h1', .u _ h0.ctxWf⟩
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he =>
        let he' := HasType.conv he
          (equivTy_cong (.el ht) ((TyWf.el hb).faceCons _)
            (TyEq.el_lift ht).sym ((TyEq.el_lift hb).sym.faceCons _))
        ⟨.lift (.cGlue ht hb he), .cGlue (.lift ht) (.lift hb) he', .u _ hb.ctxWf⟩
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb he =>
        ⟨.cGlue ht hb he, ht.faceCut (faceEntails_of_entails hφ), .u _ hb.ctxWf⟩
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht ha hbd =>
        let hGlueFace := TyEq.glue_face hφ hT hB he
        ⟨.glueTm hT hB he ht ha hbd, .conv (ht.faceCut (faceEntails_of_entails hφ)) hGlueFace.sym,
          .glue hT hB he⟩
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg =>
        let he' := he.faceCut (faceEntails_of_entails hφ)
        let hgT := HasType.conv hg (.glue_face hφ hT hB he)
        let happ : HasType S _ _ (.app (.fst _) _) _ := by
          have h := HasType.app (.fst he') hgT; rw [ty_tshift_tsubst1] at h; exact h
        ⟨.unglue hT hB he hg, happ, hB⟩
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hbd =>
        ⟨.unglue hT hB he (.glueTm hT hB he ht ha hbd), ha, hB⟩
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 _ _ =>
        ⟨hg1, hg2, .glue hT hB he⟩
    | _, _, _, _, _, _, _, .cSum_cong ha hb =>
        let ⟨ha1, ha2, hU⟩ := ha.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        ⟨.cSum ha1 hb1, .cSum ha2 hb2, hU⟩
    | _, _, _, _, _, _, _, .cPi_cong ha1 ha hb =>
        let ⟨_, ha2, hU⟩ := ha.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        ⟨.cPi ha1 hb1, .cPi ha2 (hb2.ctxConv1 (.el ha2) (TyEq.el_cong ha).sym), hU⟩
    | _, _, _, _, _, _, _, .cSigma_cong ha1 ha hb =>
        let ⟨_, ha2, hU⟩ := ha.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        ⟨.cSigma ha1 hb1, .cSigma ha2 (hb2.ctxConv1 (.el ha2) (TyEq.el_cong ha).sym), hU⟩
    | _, _, _, _, _, _, _, .cPathP_cong ha h0 h1 =>
        let ⟨ha1, ha2, _⟩ := ha.presup hSig
        let ⟨h01, h02, _⟩ := h0.presup hSig
        let ⟨h11, h12, _⟩ := h1.presup hSig
        ⟨.cPathP ha1 h01 h11,
          .cPathP ha2 (.conv h02 (.el_cong (ha.dsubst1 .zero))) (.conv h12 (.el_cong (ha.dsubst1 .one))),
          .u _ h01.ctxWf⟩
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hb1, hb2, hU⟩ := hb.presup hSig
        let ⟨he1, he2, _⟩ := he.presup hSig
        let hcut := faceEntails_cons_of_cofEq hφ
        let he2' : HasType S _ _ _ (equivTy (.el _) (.el _)) :=
          (HasType.conv he2 (equivTy_cong (.el ht1) ((TyWf.el hb1).faceCons _)
            (TyEq.el_cong ht) ((TyEq.el_cong hb).faceCons _))).faceCut hcut
        ⟨.cGlue ht1 hb1 he1, .cGlue (ht2.faceCut hcut) hb2 he2', hU⟩
    | _, _, _, _, _, _, _, .lift_cong ha =>
        let ⟨ha1, ha2, _⟩ := ha.presup hSig
        ⟨.lift ha1, .lift ha2, .u _ ha1.ctxWf⟩
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hbd =>
        let ⟨hT1, hT2⟩ := hT.tyWfs hSig
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        let ⟨he1, he2, _⟩ := he.presup hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨ha1, ha2, _⟩ := ha.presup hSig
        glueTm_cong_presup hφ hT hB he ht ha hbd hT1 hT2 hB1 hB2 he1 he2 ht1 ht2 ha1 ha2
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg =>
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        let ⟨he1, he2, _⟩ := he.presup hSig
        let ⟨hg1, hg2, _⟩ := hg.presup hSig
        let hcut := faceEntails_cons_of_cofEq hφ
        let he2' : HasType S _ _ _ (equivTy _ _) :=
          (HasType.conv he2 (equivTy_cong hT (hB1.faceCons _) (.refl hT) (hB.faceCons _))).faceCut hcut
        let hg2' : HasType S _ _ _ (.glue _ _ _ _) :=
          .conv hg2 (.glue_cong hφ (.refl hT) hB he)
        ⟨.unglue hT hB1 he1 hg1, .conv (.unglue (hT.faceCut hcut) hB2 he2' hg2') hB.sym, hB1⟩
    | _, _, _, _, _, _, _, .listRec_nil hA hC hz hc =>
        let hΓ := hA.ctxWf
        ⟨.listRec hA hC hz hc (.nil hA), hz, hC.tsubst1 hΓ (.nil hA)⟩
    | _, _, _, _, _, _, _, .listRec_cons hA hC hz hc hh ht =>
        let hΓ := hA.ctxWf
        let hrec := HasType.listRec hA hC hz hc ht
        let hrec' : HasType S _ _ _ ((Ty.tren TRen.listMotive _).tsubst2 _ _) := by
          rw [Ty.listMotive_tsubst2]; exact hrec
        let hstep := hc.tsubst3 hΓ hh (by simp only [Ty.tsubst1, Ty.tsubst]; rw [← Ty.tsubst1, Ty.tsubst1_tshift]; exact ht) hrec'
        ⟨.listRec hA hC hz hc (.cons hh ht),
          by simp only [Ty.tsubst1, Ty.tsubst3, Ty.tsubst_comp, TSub.pair3_listStep] at hstep ⊢; exact hstep,
          hC.tsubst1 hΓ (.cons hh ht)⟩
    | _, _, _, _, _, _, _, .com_list_nil hA ht hteq hb hbeq =>
        let hcap := (hteq.dsubst1_face _).trans (hbeq.faceCons _).sym
        ⟨.com (.list hA) ht hb hcap, .nil (hA.dsubst1 _), .list (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .com_list_cons hA ht hth htt _ hb hbh hbt _ hcap hcaph hcapt =>
        ⟨.com (.list hA) ht hb hcap,
          .cons (.com hA hth hbh hcaph) (.com (.list hA) htt hbt hcapt),
          .list (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .fhcom_nil (r := r) hA ht hteq hb hbeq =>
        let hcap : TmEq S _ _ _ _ (.list _) := by
          have h := hteq.dsubst1_face r; rw [Ty.dsubst1_dshift] at h
          exact h.trans (hbeq.faceCons _).sym
        ⟨.fhcom rfl (.list hA) ht hb hcap, .nil hA, .list hA⟩
    | _, _, _, _, _, _, _, .fhcom_cons (r := r) (r' := r') hA ht hth htt _ hb hbh hbt _ hcap hcaph hcapt =>
        let hcomH : HasType S _ _ (.com _ r r' _ _ _) _ := by
          have h := HasType.com (r := r) (r' := r') hA.dshift hth (by rw [Ty.dsubst1_dshift]; exact hbh)
            (by rw [Ty.dsubst1_dshift]; exact hcaph)
          rw [Ty.dsubst1_dshift] at h; exact h
        ⟨.fhcom rfl (.list hA) ht hb hcap,
          .cons hcomH (.fhcom rfl (.list hA) htt hbt hcapt),
          .list hA⟩
    | _, _, _, _, _, _, _, .lift_cList ha =>
        ⟨.lift (.cList ha), .cList (.lift ha), .u _ ha.ctxWf⟩
    | _, _, _, _, _, _, _, .cons_cong hh ht =>
        let ⟨hh1, hh2, hA⟩ := hh.presup hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        ⟨.cons hh1 ht1, .cons hh2 ht2, .list hA⟩
    | _, _, _, _, _, _, _, .listRec_cong hA hC1 hC hz hc hxs =>
        let ⟨_, hC2⟩ := hC.tyWfs hSig
        let ⟨hz1, hz2, _⟩ := hz.presup hSig
        let ⟨hc1, hc2, _⟩ := hc.presup hSig
        let ⟨hxs1, hxs2, _⟩ := hxs.presup hSig
        listRec_cong_presup hA hC1 hC2 hC hz1 hz2 hc1 hc2 hxs1 hxs2 hxs
    | _, _, _, _, _, _, _, .cList_cong ha =>
        let ⟨ha1, ha2, hU⟩ := ha.presup hSig
        ⟨.cList ha1, .cList ha2, hU⟩
    | _, _, _, _, _, _, _, .loop_zero hΓ => ⟨.loop .zero hΓ, .base hΓ, .s1 hΓ⟩
    | _, _, _, _, _, _, _, .loop_one hΓ => ⟨.loop .one hΓ, .base hΓ, .s1 hΓ⟩
    | _, _, _, _, _, _, _, .loop_cong hΓ _ => ⟨.loop _ hΓ, .loop _ hΓ, .s1 hΓ⟩
    | _, _, _, _, _, _, _, .s1Rec_base hC hb hl hl0 hl1 =>
        let hΓ := hb.ctxWf
        ⟨.s1Rec hC hb hl hl0 hl1 (.base hΓ), hb, hC.tsubst1 hΓ (.base hΓ)⟩
    | _, _, _, _, _, _, _, .s1Rec_loop (C := C) r hC hb hl hl0 hl1 =>
        let hΓ := hb.ctxWf
        let hlr : HasType S _ _ _ (C.tsubst1 (.loop r)) := by
          have h := hl.dsubst1 r; rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift] at h; exact h
        ⟨.s1Rec hC hb hl hl0 hl1 (.loop r hΓ), hlr, hC.tsubst1 hΓ (.loop r hΓ)⟩
    | _, _, _, _, _, _, _, .s1Rec_fhcom hC hb hl hl0 hl1 ht ha hcap =>
        let hΓ := ha.ctxWf
        let hfh := HasType.fhcom rfl (.s1 hΓ) ht ha hcap
        ⟨.s1Rec hC hb hl hl0 hl1 hfh,
          s1RecFhcomReduct_hasType hC hb hl hl0 hl1 ht ha hcap,
          hC.tsubst1 hΓ hfh⟩
    | _, _, _, _, _, _, _, .lift_cS1 l hΓ => ⟨.lift (.cS1 l hΓ), .cS1 (l + 1) hΓ, .u (l + 1) hΓ⟩
    | _, _, _, _, _, _, _, .s1Rec_cong hC1 hC hb hl hl0 hl1 hx =>
        let ⟨_, hC2⟩ := hC.tyWfs hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        let ⟨hl1_ty, hl2_ty, _⟩ := hl.presup hSig
        let ⟨hx1, hx2, _⟩ := hx.presup hSig
        s1Rec_cong_presup hC1 hC2 hC hb1 hb2 hb hl1_ty hl2_ty hl hl0 hl1 hx1 hx2 hx
    | _, _, _, _, _, _, _, .merid_zero ha =>
        let hA := ha.tyWf hSig
        ⟨.merid .zero ha, .north hA, .susp hA⟩
    | _, _, _, _, _, _, _, .merid_one ha =>
        let hA := ha.tyWf hSig
        ⟨.merid .one ha, .south hA, .susp hA⟩
    | _, _, _, _, _, _, _, .merid_cong ha _ =>
        let ⟨ha1, ha2, hA⟩ := ha.presup hSig
        ⟨.merid _ ha1, .merid _ ha2, .susp hA⟩
    | _, _, _, _, _, _, _, .suspRec_north hA hC hn hs hm hm0 hm1 =>
        let hΓ := hA.ctxWf
        ⟨.suspRec hA hC hn hs hm hm0 hm1 (.north hA), hn, hC.tsubst1 hΓ (.north hA)⟩
    | _, _, _, _, _, _, _, .suspRec_south hA hC hn hs hm hm0 hm1 =>
        let hΓ := hA.ctxWf
        ⟨.suspRec hA hC hn hs hm hm0 hm1 (.south hA), hs, hC.tsubst1 hΓ (.south hA)⟩
    | _, _, _, _, _, _, _, .suspRec_merid (C := C) r hA hC hn hs hm hm0 hm1 ha =>
        let hΓ := hA.ctxWf
        let hmr : HasType S _ _ _ (C.tsubst1 (.merid _ r)) := by
          have h1 := hm.dsubst (DSub.single r)
          rw [faceCtx_dsubst1_dshift, Ctx.dsubst] at h1
          simp only [Ctx.dshift, Ctx.dsubst_comp, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst_id] at h1
          have h2 := h1.tsubst1 hΓ ha
          change HasType S _ _ _ (((C.dshift.tsubst TSub.suspMerid).dsubst1 r).tsubst1 _) at h2
          rw [Ty.suspMerid_dsubst1_tsubst1] at h2; exact h2
        ⟨.suspRec hA hC hn hs hm hm0 hm1 (.merid r ha), hmr, hC.tsubst1 hΓ (.merid r ha)⟩
    | _, _, _, _, _, _, _, .suspRec_fhcom hA hC hn hs hm hm0 hm1 ht ha hcap =>
        let hΓ := hA.ctxWf
        let hfh := HasType.fhcom rfl (.susp hA) ht ha hcap
        ⟨.suspRec hA hC hn hs hm hm0 hm1 hfh,
          suspRecFhcomReduct_hasType hA hC hn hs hm hm0 hm1 ht ha hcap,
          hC.tsubst1 hΓ hfh⟩
    | _, _, _, _, _, _, _, .suspRec_cong hA hC1 hC hn hs hm hm0 hm1 hx =>
        let ⟨_, hC2⟩ := hC.tyWfs hSig
        let ⟨hn1, hn2, _⟩ := hn.presup hSig
        let ⟨hs1, hs2, _⟩ := hs.presup hSig
        let ⟨hm1_ty, hm2_ty, _⟩ := hm.presup hSig
        let ⟨hx1, hx2, _⟩ := hx.presup hSig
        suspRec_cong_presup hA hC1 hC2 hC hn1 hn2 hn hs1 hs2 hs hm1_ty hm2_ty hm hm0 hm1 hx1 hx2 hx
    | _, _, _, _, _, _, _, .coeSusp_refl hrr' hA hb =>
        ⟨.coeSusp hA hb, .conv hb (.susp (hA.dsubst1_cong hrr')), .susp (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .coeSusp_north hA =>
        ⟨.coeSusp hA (.north (hA.dsubst1 _)), .north (hA.dsubst1 _), .susp (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .coeSusp_south hA =>
        ⟨.coeSusp hA (.south (hA.dsubst1 _)), .south (hA.dsubst1 _), .susp (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .coeSusp_merid hA ha =>
        let hΓ := ha.ctxWf
        let hcoe : HasType S _ _ (Tm.coe _ _ _ _) _ :=
          .com hA (.abort (.head _ _) (hA.faceCons _)) ha (.absurd (.head _ _) (.abort (.head _ _) ((hA.dsubst1 _).faceCons _)) (ha.faceCons _))
        ⟨.coeSusp hA (.merid _ ha), .merid _ hcoe, .susp (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .coeSusp_fhcom hA hv hc hcap =>
        ⟨.coeSusp hA (.fhcom rfl (.susp (hA.dsubst1 _)) hv hc hcap),
          coeSuspFhcomReduct_hasType hA hv hc hcap, .susp (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .coeSusp_cong hA hr hr' hb =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        coeSusp_cong_presup hA hA1 hA2 hr hr' hb1 hb2
    | _, _, _, _, _, _, _, .com_susp hA hu hb hcap =>
        ⟨.com (.susp hA) hu hb hcap, comSuspReduct_hasType hA hu hb hcap, .susp (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .lift_cSusp ha =>
        ⟨.lift (.cSusp ha), .cSusp (.lift ha), .u _ ha.ctxWf⟩
    | _, _, _, _, _, _, _, .cSusp_cong ha =>
        let ⟨ha1, ha2, hU⟩ := ha.presup hSig
        ⟨.cSusp ha1, .cSusp ha2, hU⟩
    | _, _, _, _, _, _, _, .inTrunc_cong ha =>
        let ⟨ha1, ha2, hA⟩ := ha.presup hSig
        ⟨.inTrunc ha1, .inTrunc ha2, .trunc hA⟩
    | _, _, _, _, _, _, _, .squash_zero hx hy =>
        ⟨.squash .zero hx hy, hx, hx.tyWf hSig⟩
    | _, _, _, _, _, _, _, .squash_one hx hy =>
        ⟨.squash .one hx hy, hy, hx.tyWf hSig⟩
    | _, _, _, _, _, _, _, .squash_cong hx hy _ =>
        let ⟨hx1, hx2, hT⟩ := hx.presup hSig
        let ⟨hy1, hy2, _⟩ := hy.presup hSig
        ⟨.squash _ hx1 hy1, .squash _ hx2 hy2, hT⟩
    | _, _, _, _, _, _, _, .truncRec_inTrunc (C := C) hA hC hf hsq ha =>
        let hΓ := hA.ctxWf
        let hfa : HasType S _ _ _ (C.tsubst1 (.inTrunc _)) := by
          have h := hf.tsubst1 hΓ ha
          rw [Ty.inTruncSub_tsubst1] at h; exact h
        ⟨.truncRec hA hC hf hsq (.inTrunc ha), hfa, hC.tsubst1 hΓ (.inTrunc ha)⟩
    | _, _, _, _, _, _, _, .truncRec_squash r hA hC hf hsq hx hy =>
        let hΓ := hA.ctxWf
        ⟨.truncRec hA hC hf hsq (.squash r hx hy),
          truncRecSquashReduct_hasType r hsq hx hy (.truncRec hA hC hf hsq hx) (.truncRec hA hC hf hsq hy),
          hC.tsubst1 hΓ (.squash r hx hy)⟩
    | _, _, _, _, _, _, _, .truncRec_fhcom hA hC hf hsq ht ha hcap =>
        let hΓ := hA.ctxWf
        let hfh := HasType.fhcom rfl (.trunc hA) ht ha hcap
        ⟨.truncRec hA hC hf hsq hfh,
          truncRecFhcomReduct_hasType hA hC hf hsq ht ha hcap,
          hC.tsubst1 hΓ hfh⟩
    | _, _, _, _, _, _, _, .truncRec_cong hA hC1 hC hf hsq hx =>
        let ⟨_, hC2⟩ := hC.tyWfs hSig
        let ⟨hf1, hf2, _⟩ := hf.presup hSig
        let ⟨hsq1, hsq2, _⟩ := hsq.presup hSig
        let ⟨hx1, hx2, _⟩ := hx.presup hSig
        truncRec_cong_presup hA hC1 hC2 hC hf1 hf2 hsq1 hsq2 hx1 hx2 hx
    | _, _, _, _, _, _, _, .coeTrunc_refl hrr' hA hb =>
        ⟨.coeTrunc hA hb, .conv hb (.trunc (hA.dsubst1_cong hrr')), .trunc (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc hA ha =>
        let hcoe : HasType S _ _ (Tm.coe _ _ _ _) _ :=
          .com hA (.abort (.head _ _) (hA.faceCons _)) ha (.absurd (.head _ _) (.abort (.head _ _) ((hA.dsubst1 _).faceCons _)) (ha.faceCons _))
        ⟨.coeTrunc hA (.inTrunc ha), .inTrunc hcoe, .trunc (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .coeTrunc_squash hA hx hy =>
        ⟨.coeTrunc hA (.squash _ hx hy),
          .squash _ (.coeTrunc hA hx) (.coeTrunc hA hy), .trunc (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .coeTrunc_fhcom hA hv hc hcap =>
        ⟨.coeTrunc hA (.fhcom rfl (.trunc (hA.dsubst1 _)) hv hc hcap),
          coeTruncFhcomReduct_hasType hA hv hc hcap, .trunc (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .coeTrunc_cong hA hr hr' hb =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        coeTrunc_cong_presup hA hA1 hA2 hr hr' hb1 hb2
    | _, _, _, _, _, _, _, .com_trunc hA hu hb hcap =>
        ⟨.com (.trunc hA) hu hb hcap, comTruncReduct_hasType hA hu hb hcap, .trunc (hA.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .lift_cTrunc ha =>
        ⟨.lift (.cTrunc ha), .cTrunc (.lift ha), .u _ ha.ctxWf⟩
    | _, _, _, _, _, _, _, .cTrunc_cong ha =>
        let ⟨ha1, ha2, hU⟩ := ha.presup hSig
        ⟨.cTrunc ha1, .cTrunc ha2, hU⟩
end

theorem TmEq.hasTypes {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (h : TmEq S Φ Γ t u A) :
    HasType S Φ Γ t A ∧ HasType S Φ Γ u A :=
  let ⟨h1, h2, _⟩ := h.presup hSig; ⟨h1, h2⟩

/-! ## 5. Type Constructor Injectivity (`sum_inj`, `pi_inj`, `sigma_inj`, `pathP_inj`, `u_pred_inj`) -/

theorem TyEq.sum_inj {S : Sig} (_hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 B1 A2 B2 : Ty d n} (h : TyEq S Φ Γ (.sum A1 B1) (.sum A2 B2)) :
    TyEq S Φ Γ A1 A2 ∧ TyEq S Φ Γ B1 B2 :=
  ⟨.sum_inj_l h, .sum_inj_r h⟩

theorem TyEq.pi_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} (h : TyEq S Φ Γ (.pi A1 B1) (.pi A2 B2)) :
    TyEq S Φ Γ A1 A2 ∧ TyEq S Φ (.snoc Γ A1) B1 B2 := by
  have hA1 : TyWf S Φ Γ A1 := (h.tyWfs hSig).1.inv_pi.1
  have hΓ := hA1.ctxWf
  have hSh := h.tshift hΓ hA1
  have hInst := TyEq.pi_inj_cod hSh (.var (.snoc hΓ hA1) 0)
  rw [ty_tshift_lift_tsubst1_var0, ty_tshift_lift_tsubst1_var0] at hInst
  exact ⟨.pi_inj_dom h, hInst⟩

theorem TyEq.sigma_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} (h : TyEq S Φ Γ (.sigma A1 B1) (.sigma A2 B2)) :
    TyEq S Φ Γ A1 A2 ∧ TyEq S Φ (.snoc Γ A1) B1 B2 := by
  have hA1 : TyWf S Φ Γ A1 := (h.tyWfs hSig).1.inv_sigma.1
  have hΓ := hA1.ctxWf
  have hSh := h.tshift hΓ hA1
  have hInst := TyEq.sigma_inj_cod hSh (.var (.snoc hΓ hA1) 0)
  rw [ty_tshift_lift_tsubst1_var0, ty_tshift_lift_tsubst1_var0] at hInst
  exact ⟨.sigma_inj_dom h, hInst⟩

theorem TyEq.pathP_inj {S : Sig} (_hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty (d + 1) n} {a0 a1 b0 b1 : Tm d n}
    (h : TyEq S Φ Γ (.pathP A1 a0 a1) (.pathP A2 b0 b1)) :
    TyEq S Φ.dshift Γ.dshift A1 A2 := by
  have hInst := TyEq.pathP_inj_ty (.var 0) h.dshift
  rw [ty_dshift_lift_dsubst1_var0, ty_dshift_lift_dsubst1_var0] at hInst
  exact hInst

/-! ## 6. Term Typing Inversion & Derived Rules (`com_unit`, `succ_inj`, `inl_inj`, `inr_inj`) -/

private def HasTypeHead (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) : Tm d n → Ty d n → Prop
  | .var x, T => TyEq S Φ Γ (Γ.lookup x) T
  | .const c, T => ∃ decl, S.lookup c = some decl ∧ TyEq S Φ Γ decl.ty.closedShift T
  | .emptyRec C t, T =>
      TyWf S Φ (.snoc Γ .empty) C ∧ HasType S Φ Γ t .empty ∧ TyEq S Φ Γ (C.tsubst1 t) T
  | .tt, T => TyEq S Φ Γ .unit T
  | .true, T => TyEq S Φ Γ .bool T
  | .false, T => TyEq S Φ Γ .bool T
  | .boolRec C t u0 u1, T =>
      TyWf S Φ (.snoc Γ .bool) C ∧ HasType S Φ Γ t .bool ∧
      HasType S Φ Γ u0 (C.tsubst1 .true) ∧ HasType S Φ Γ u1 (C.tsubst1 .false) ∧
      TyEq S Φ Γ (C.tsubst1 t) T
  | .zero, T => TyEq S Φ Γ .nat T
  | .succ t, T => HasType S Φ Γ t .nat ∧ TyEq S Φ Γ .nat T
  | .natRec C z s t, T =>
      TyWf S Φ (.snoc Γ .nat) C ∧ HasType S Φ Γ z (C.tsubst1 .zero) ∧
      HasType S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) ∧
      HasType S Φ Γ t .nat ∧ TyEq S Φ Γ (C.tsubst1 t) T
  | .inl t, T =>
      ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ HasType S Φ Γ t A ∧ TyEq S Φ Γ (.sum A B) T
  | .inr u, T =>
      ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ HasType S Φ Γ u B ∧ TyEq S Φ Γ (.sum A B) T
  | .sumRec C u v t, T =>
      ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ (.snoc Γ (.sum A B)) C ∧
        HasType S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) ∧
        HasType S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) ∧
        HasType S Φ Γ t (.sum A B) ∧ TyEq S Φ Γ (C.tsubst1 t) T
  | .lam A t, T =>
      ∃ B, TyWf S Φ Γ A ∧ HasType S Φ (.snoc Γ A) t B ∧ TyEq S Φ Γ (.pi A B) T
  | .app f u, T =>
      ∃ A B, HasType S Φ Γ f (.pi A B) ∧ HasType S Φ Γ u A ∧ TyEq S Φ Γ (B.tsubst1 u) T
  | .pair t u, T =>
      ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B ∧
        HasType S Φ Γ t A ∧ HasType S Φ Γ u (B.tsubst1 t) ∧ TyEq S Φ Γ (.sigma A B) T
  | .fst p, T => ∃ A B, HasType S Φ Γ p (.sigma A B) ∧ TyEq S Φ Γ A T
  | .snd p, T => ∃ A B, HasType S Φ Γ p (.sigma A B) ∧ TyEq S Φ Γ (B.tsubst1 (.fst p)) T
  | .plam t, T =>
      ∃ A a0 a1, TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ.dshift Γ.dshift t A ∧
        TmEq S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) ∧
        TmEq S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) ∧
        TyEq S Φ Γ (.pathP A a0 a1) T
  | .papp p r, T =>
      ∃ A a0 a1, HasType S Φ Γ p (.pathP A a0 a1) ∧ TyEq S Φ Γ (A.dsubst1 r) T
  | .abort, T => CofEntails Φ .cbot ∧ TyWf S Φ Γ T
  | .split φ t ψ u, T =>
      CofEntails Φ (.cor φ ψ) ∧ TyWf S Φ Γ T ∧
      HasType S (φ :: Φ) Γ t T ∧ HasType S (ψ :: Φ) Γ u T ∧
      TmEq S (φ :: ψ :: Φ) Γ t u T
  | .com A r r' φ t b, T =>
      TyWf S Φ.dshift Γ.dshift A ∧
      HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A ∧
      HasType S Φ Γ b (A.dsubst1 r) ∧
      TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r) ∧
      TyEq S Φ Γ (A.dsubst1 r') T
  | .fhcom A r _ φ t b, T =>
      A.hasFhcom = true ∧ TyWf S Φ Γ A ∧
      HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift ∧
      HasType S Φ Γ b A ∧
      TmEq S (φ :: Φ) Γ (t.dsubst1 r) b A ∧
      TyEq S Φ Γ A T
  | .ann t A, T => TyWf S Φ Γ A ∧ HasType S Φ Γ t A ∧ TyEq S Φ Γ A T
  | .cEmpty l, T => TyEq S Φ Γ (.u l) T
  | .cUnit l, T => TyEq S Φ Γ (.u l) T
  | .cBool l, T => TyEq S Φ Γ (.u l) T
  | .cNat l, T => TyEq S Φ Γ (.u l) T
  | .cU l j, T => j < l ∧ TyEq S Φ Γ (.u l) T
  | .cSum a b, T => ∃ l, HasType S Φ Γ a (.u l) ∧ HasType S Φ Γ b (.u l) ∧ TyEq S Φ Γ (.u l) T
  | .cPi a b, T => ∃ l, HasType S Φ Γ a (.u l) ∧ HasType S Φ (.snoc Γ (.el a)) b (.u l) ∧ TyEq S Φ Γ (.u l) T
  | .cSigma a b, T => ∃ l, HasType S Φ Γ a (.u l) ∧ HasType S Φ (.snoc Γ (.el a)) b (.u l) ∧ TyEq S Φ Γ (.u l) T
  | .cPathP a a0 a1, T =>
      ∃ l, HasType S Φ.dshift Γ.dshift a (.u l) ∧
        HasType S Φ Γ a0 (.el (a.dsubst1 .zero)) ∧
        HasType S Φ Γ a1 (.el (a.dsubst1 .one)) ∧
        TyEq S Φ Γ (.u l) T
  | .cGlue φ t e b, T =>
      ∃ l, HasType S (φ :: Φ) Γ t (.u l) ∧ HasType S Φ Γ b (.u l) ∧
        HasType S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) ∧ TyEq S Φ Γ (.u l) T
  | .lift a, T => ∃ l, HasType S Φ Γ a (.u l) ∧ TyEq S Φ Γ (.u (l + 1)) T
  | .glueTm φ U e B t a, T =>
      TyWf S (φ :: Φ) Γ U ∧ TyWf S Φ Γ B ∧ HasType S (φ :: Φ) Γ e (equivTy U B) ∧
      HasType S (φ :: Φ) Γ t U ∧ HasType S Φ Γ a B ∧
      TmEq S (φ :: Φ) Γ (.app (.fst e) t) a B ∧ TyEq S Φ Γ (.glue φ U e B) T
  | .unglue φ e B g, T =>
      ∃ U, TyWf S (φ :: Φ) Γ U ∧ TyWf S Φ Γ B ∧ HasType S (φ :: Φ) Γ e (equivTy U B) ∧
        HasType S Φ Γ g (.glue φ U e B) ∧ TyEq S Φ Γ B T
  | .nil, T => ∃ A, TyWf S Φ Γ A ∧ TyEq S Φ Γ (.list A) T
  | .cons h t, T =>
      ∃ A, TyWf S Φ Γ A ∧ HasType S Φ Γ h A ∧ HasType S Φ Γ t (.list A) ∧ TyEq S Φ Γ (.list A) T
  | .listRec C z c xs, T =>
      ∃ A, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ (.list A)) C ∧
        HasType S Φ Γ z (C.tsubst1 .nil) ∧
        HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive)) c (C.tsubst TSub.listStep) ∧
        HasType S Φ Γ xs (.list A) ∧ TyEq S Φ Γ (C.tsubst1 xs) T
  | .cList a, T => ∃ l, HasType S Φ Γ a (.u l) ∧ TyEq S Φ Γ (.u l) T
  | .base, T => TyEq S Φ Γ .s1 T
  | .loop _, T => TyEq S Φ Γ .s1 T
  | .s1Rec C b l x, T =>
      TyWf S Φ (.snoc Γ .s1) C ∧ HasType S Φ Γ b (C.tsubst1 .base) ∧
      HasType S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))) ∧
      TmEq S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base) ∧
      TmEq S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base) ∧
      HasType S Φ Γ x .s1 ∧ TyEq S Φ Γ (C.tsubst1 x) T
  | .cS1 l, T => TyEq S Φ Γ (.u l) T
  | .north, T => ∃ A, TyWf S Φ Γ A ∧ TyEq S Φ Γ (.susp A) T
  | .south, T => ∃ A, TyWf S Φ Γ A ∧ TyEq S Φ Γ (.susp A) T
  | .merid a _, T => ∃ A, TyWf S Φ Γ A ∧ HasType S Φ Γ a A ∧ TyEq S Φ Γ (.susp A) T
  | .suspRec C nTerm sTerm m x, T =>
      ∃ A, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ (.susp A)) C ∧
        HasType S Φ Γ nTerm (C.tsubst1 .north) ∧
        HasType S Φ Γ sTerm (C.tsubst1 .south) ∧
        HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid) ∧
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift ∧
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift ∧
        HasType S Φ Γ x (.susp A) ∧ TyEq S Φ Γ (C.tsubst1 x) T
  | .coeSusp A r r' b, T =>
      TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ Γ b (.susp (A.dsubst1 r)) ∧
      TyEq S Φ Γ (.susp (A.dsubst1 r')) T
  | .cSusp a, T => ∃ l, HasType S Φ Γ a (.u l) ∧ TyEq S Φ Γ (.u l) T
  | .inTrunc a, T => ∃ A, TyWf S Φ Γ A ∧ HasType S Φ Γ a A ∧ TyEq S Φ Γ (.trunc A) T
  | .squash x y _, T =>
      ∃ A, TyWf S Φ Γ A ∧ HasType S Φ Γ x (.trunc A) ∧ HasType S Φ Γ y (.trunc A) ∧
      TyEq S Φ Γ (.trunc A) T
  | .truncRec C f sq x, T =>
      ∃ A, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ (.trunc A)) C ∧
        HasType S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub) ∧
        HasType S Φ Γ sq (truncSqTy A C) ∧
        HasType S Φ Γ x (.trunc A) ∧ TyEq S Φ Γ (C.tsubst1 x) T
  | .coeTrunc A r r' b, T =>
      TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ Γ b (.trunc (A.dsubst1 r)) ∧
      TyEq S Φ Γ (.trunc (A.dsubst1 r')) T
  | .cTrunc a, T => ∃ l, HasType S Φ Γ a (.u l) ∧ TyEq S Φ Γ (.u l) T

private theorem hasTypeHead_conv {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {T1 T2 : Ty d n} (h : HasTypeHead S Φ Γ t T1) (hT : TyEq S Φ Γ T1 T2) :
    HasTypeHead S Φ Γ t T2 := by
  cases t with
  | var _ => exact .trans h hT
  | const _ => let ⟨decl, hl, heq⟩ := h; exact ⟨decl, hl, .trans heq hT⟩
  | emptyRec _ _ => exact ⟨h.1, h.2.1, .trans h.2.2 hT⟩
  | tt => exact .trans h hT
  | true => exact .trans h hT
  | false => exact .trans h hT
  | boolRec _ _ _ _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .trans h.2.2.2.2 hT⟩
  | zero => exact .trans h hT
  | succ _ => exact ⟨h.1, .trans h.2 hT⟩
  | natRec _ _ _ _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .trans h.2.2.2.2 hT⟩
  | inl _ => let ⟨A, B, hA, hB, ht, heq⟩ := h; exact ⟨A, B, hA, hB, ht, .trans heq hT⟩
  | inr _ => let ⟨A, B, hA, hB, hu, heq⟩ := h; exact ⟨A, B, hA, hB, hu, .trans heq hT⟩
  | sumRec _ _ _ _ =>
      let ⟨A, B, hA, hB, hC, hu, hv, ht, heq⟩ := h
      exact ⟨A, B, hA, hB, hC, hu, hv, ht, .trans heq hT⟩
  | lam _ _ => let ⟨B, hA, ht, heq⟩ := h; exact ⟨B, hA, ht, .trans heq hT⟩
  | app _ _ => let ⟨A, B, hf, hu, heq⟩ := h; exact ⟨A, B, hf, hu, .trans heq hT⟩
  | pair _ _ => let ⟨A, B, hA, hB, ht, hu, heq⟩ := h; exact ⟨A, B, hA, hB, ht, hu, .trans heq hT⟩
  | fst _ => let ⟨A, B, hp, heq⟩ := h; exact ⟨A, B, hp, .trans heq hT⟩
  | snd _ => let ⟨A, B, hp, heq⟩ := h; exact ⟨A, B, hp, .trans heq hT⟩
  | plam _ =>
      let ⟨A, a0, a1, hA, ht, h0, h1, heq⟩ := h
      exact ⟨A, a0, a1, hA, ht, h0, h1, .trans heq hT⟩
  | papp _ _ => let ⟨A, a0, a1, hp, heq⟩ := h; exact ⟨A, a0, a1, hp, .trans heq hT⟩
  | abort => exact ⟨h.1, (hT.tyWfs hSig).2⟩
  | split _ _ _ _ =>
      exact ⟨h.1, (hT.tyWfs hSig).2, .conv h.2.2.1 (hT.faceCons _),
        .conv h.2.2.2.1 (hT.faceCons _), .conv h.2.2.2.2 ((hT.faceCons _).faceCons _)⟩
  | com _ _ _ _ _ _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .trans h.2.2.2.2 hT⟩
  | fhcom _ _ _ _ _ _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, .trans h.2.2.2.2.2 hT⟩
  | ann _ _ => exact ⟨h.1, h.2.1, .trans h.2.2 hT⟩
  | cEmpty _ => exact .trans h hT
  | cUnit _ => exact .trans h hT
  | cBool _ => exact .trans h hT
  | cNat _ => exact .trans h hT
  | cU _ _ => exact ⟨h.1, .trans h.2 hT⟩
  | cSum _ _ => let ⟨l, ha, hb, heq⟩ := h; exact ⟨l, ha, hb, .trans heq hT⟩
  | cPi _ _ => let ⟨l, ha, hb, heq⟩ := h; exact ⟨l, ha, hb, .trans heq hT⟩
  | cSigma _ _ => let ⟨l, ha, hb, heq⟩ := h; exact ⟨l, ha, hb, .trans heq hT⟩
  | cPathP _ _ _ => let ⟨l, ha, h0, h1, heq⟩ := h; exact ⟨l, ha, h0, h1, .trans heq hT⟩
  | cGlue _ _ _ _ => let ⟨l, ht, hb, he, heq⟩ := h; exact ⟨l, ht, hb, he, .trans heq hT⟩
  | lift _ => let ⟨l, ha, heq⟩ := h; exact ⟨l, ha, .trans heq hT⟩
  | glueTm _ _ _ _ _ _ =>
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, .trans h.2.2.2.2.2.2 hT⟩
  | unglue _ _ _ _ =>
      let ⟨U, hU, hB, he, hg, heq⟩ := h; exact ⟨U, hU, hB, he, hg, .trans heq hT⟩
  | nil => let ⟨A, hA, heq⟩ := h; exact ⟨A, hA, .trans heq hT⟩
  | cons _ _ => let ⟨A, hA, hh, ht, heq⟩ := h; exact ⟨A, hA, hh, ht, .trans heq hT⟩
  | listRec _ _ _ _ =>
      let ⟨A, hA, hC, hz, hc, hxs, heq⟩ := h; exact ⟨A, hA, hC, hz, hc, hxs, .trans heq hT⟩
  | cList _ => let ⟨l, ha, heq⟩ := h; exact ⟨l, ha, .trans heq hT⟩
  | base => exact .trans h hT
  | loop _ => exact .trans h hT
  | s1Rec _ _ _ _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, .trans h.2.2.2.2.2.2 hT⟩
  | cS1 _ => exact .trans h hT
  | north => let ⟨A, hA, heq⟩ := h; exact ⟨A, hA, .trans heq hT⟩
  | south => let ⟨A, hA, heq⟩ := h; exact ⟨A, hA, .trans heq hT⟩
  | merid _ _ => let ⟨A, hA, ha, heq⟩ := h; exact ⟨A, hA, ha, .trans heq hT⟩
  | suspRec _ _ _ _ _ =>
      let ⟨A, hA, hC, hn, hs, hm, hm0, hm1, hx, heq⟩ := h
      exact ⟨A, hA, hC, hn, hs, hm, hm0, hm1, hx, .trans heq hT⟩
  | coeSusp _ _ _ _ => exact ⟨h.1, h.2.1, .trans h.2.2 hT⟩
  | cSusp _ => let ⟨l, ha, heq⟩ := h; exact ⟨l, ha, .trans heq hT⟩
  | inTrunc _ => let ⟨A, hA, ha, heq⟩ := h; exact ⟨A, hA, ha, .trans heq hT⟩
  | squash _ _ _ => let ⟨A, hA, hx, hy, heq⟩ := h; exact ⟨A, hA, hx, hy, .trans heq hT⟩
  | truncRec _ _ _ _ =>
      let ⟨A, hA, hC, hf, hsq, hx, heq⟩ := h
      exact ⟨A, hA, hC, hf, hsq, hx, .trans heq hT⟩
  | coeTrunc _ _ _ _ => exact ⟨h.1, h.2.1, .trans h.2.2 hT⟩
  | cTrunc _ => let ⟨l, ha, heq⟩ := h; exact ⟨l, ha, .trans heq hT⟩

private theorem HasType.toHead {S : Sig} (hSig : SigWf S) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {T : Ty d n},
      HasType S Φ Γ t T → HasTypeHead S Φ Γ t T
  | _, _, _, _, _, _, .var hΓ x => .refl (hΓ.lookup_tyWf x)
  | _, _, _, _, _, _, .const hΓ hc => ⟨_, hc, .refl ((hSig.lookup_tyWf hc).closedShift hΓ)⟩
  | _, _, _, _, _, _, .emptyRec hC ht => ⟨hC, ht, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | _, _, _, _, _, _, .tt hΓ => .refl (.unit hΓ)
  | _, _, _, _, _, _, .true hΓ => .refl (.bool hΓ)
  | _, _, _, _, _, _, .false hΓ => .refl (.bool hΓ)
  | _, _, _, _, _, _, .boolRec hC ht h0 h1 => ⟨hC, ht, h0, h1, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | _, _, _, _, _, _, .zero hΓ => .refl (.nat hΓ)
  | _, _, _, _, _, _, .succ ht => ⟨ht, .refl (.nat ht.ctxWf)⟩
  | _, _, _, _, _, _, .natRec hC hz hs ht => ⟨hC, hz, hs, ht, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | _, _, _, _, _, _, .inl hA hB ht => ⟨_, _, hA, hB, ht, .refl (.sum hA hB)⟩
  | _, _, _, _, _, _, .inr hA hB hu => ⟨_, _, hA, hB, hu, .refl (.sum hA hB)⟩
  | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht =>
      ⟨_, _, hA, hB, hC, hu, hv, ht, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | _, _, _, _, _, _, .lam hA ht => ⟨_, hA, ht, .refl (.pi hA (ht.tyWf hSig))⟩
  | _, _, _, _, _, _, .app hf hu =>
      ⟨_, _, hf, hu, .refl (((hf.tyWf hSig).inv_pi).2.tsubst1 hu.ctxWf hu)⟩
  | _, _, _, _, _, _, .pair hA hB ht hu => ⟨_, _, hA, hB, ht, hu, .refl (.sigma hA hB)⟩
  | _, _, _, _, _, _, .fst hp => ⟨_, _, hp, .refl ((hp.tyWf hSig).inv_sigma).1⟩
  | _, _, _, _, _, _, .snd hp =>
      ⟨_, _, hp, .refl (((hp.tyWf hSig).inv_sigma).2.tsubst1 hp.ctxWf (.fst hp))⟩
  | _, _, _, _, _, _, .plam hA ht h0 h1 =>
      ⟨_, _, _, hA, ht, h0, h1, .refl (.pathP hA (h0.presup hSig).2.1 (h1.presup hSig).2.1)⟩
  | _, _, _, _, _, _, .papp hp r =>
      ⟨_, _, _, hp, .refl (((hp.tyWf hSig).inv_pathP).1.dsubst1 r)⟩
  | _, _, _, _, _, _, .abort hbot hA => ⟨hbot, hA⟩
  | _, _, _, _, _, _, .split hcov hA ht hu hov => ⟨hcov, hA, ht, hu, hov⟩
  | _, _, _, _, _, _, .com hA ht hb hcap => ⟨hA, ht, hb, hcap, .refl (hA.dsubst1 _)⟩
  | _, _, _, _, _, _, .fhcom hd hA ht hb hcap => ⟨hd, hA, ht, hb, hcap, .refl hA⟩
  | _, _, _, _, _, _, .ann hA ht => ⟨hA, ht, .refl hA⟩
  | _, _, _, _, _, _, .cEmpty l hΓ => .refl (.u l hΓ)
  | _, _, _, _, _, _, .cUnit l hΓ => .refl (.u l hΓ)
  | _, _, _, _, _, _, .cBool l hΓ => .refl (.u l hΓ)
  | _, _, _, _, _, _, .cNat l hΓ => .refl (.u l hΓ)
  | _, _, _, _, _, _, .cU hjl hΓ => ⟨hjl, .refl (.u _ hΓ)⟩
  | _, _, _, _, _, _, .cSum ha hb => ⟨_, ha, hb, .refl (.u _ ha.ctxWf)⟩
  | _, _, _, _, _, _, .cPi ha hb => ⟨_, ha, hb, .refl (.u _ ha.ctxWf)⟩
  | _, _, _, _, _, _, .cSigma ha hb => ⟨_, ha, hb, .refl (.u _ ha.ctxWf)⟩
  | _, _, _, _, _, _, .cPathP ha h0 h1 => ⟨_, ha, h0, h1, .refl (.u _ h0.ctxWf)⟩
  | _, _, _, _, _, _, .cGlue ht hb he => ⟨_, ht, hb, he, .refl (.u _ hb.ctxWf)⟩
  | _, _, _, _, _, _, .lift ha => ⟨_, ha, .refl (.u _ ha.ctxWf)⟩
  | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd =>
      ⟨hT, hB, he, ht, ha, hbd, .refl (.glue hT hB he)⟩
  | _, _, _, _, _, _, .unglue hT hB he hg => ⟨_, hT, hB, he, hg, .refl hB⟩
  | _, _, _, _, _, _, .nil hA => ⟨_, hA, .refl (.list hA)⟩
  | _, _, _, _, _, _, .cons hh ht => ⟨_, hh.tyWf hSig, hh, ht, .refl (.list (hh.tyWf hSig))⟩
  | _, _, _, _, _, _, .listRec hA hC hz hc hxs =>
      ⟨_, hA, hC, hz, hc, hxs, .refl (hC.tsubst1 hxs.ctxWf hxs)⟩
  | _, _, _, _, _, _, .cList ha => ⟨_, ha, .refl (.u _ ha.ctxWf)⟩
  | _, _, _, _, _, _, .base hΓ => .refl (.s1 hΓ)
  | _, _, _, _, _, _, .loop _ hΓ => .refl (.s1 hΓ)
  | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx =>
      ⟨hC, hb, hl, hl0, hl1, hx, .refl (hC.tsubst1 hx.ctxWf hx)⟩
  | _, _, _, _, _, _, .cS1 l hΓ => .refl (.u l hΓ)
  | _, _, _, _, _, _, .north hA => ⟨_, hA, .refl (.susp hA)⟩
  | _, _, _, _, _, _, .south hA => ⟨_, hA, .refl (.susp hA)⟩
  | _, _, _, _, _, _, .merid _ ha => ⟨_, ha.tyWf hSig, ha, .refl (.susp (ha.tyWf hSig))⟩
  | _, _, _, _, _, _, .suspRec hA hC hn hs hm hm0 hm1 hx =>
      ⟨_, hA, hC, hn, hs, hm, hm0, hm1, hx, .refl (hC.tsubst1 hx.ctxWf hx)⟩
  | _, _, _, _, _, _, .coeSusp hA hb => ⟨hA, hb, .refl (.susp (hA.dsubst1 _))⟩
  | _, _, _, _, _, _, .cSusp ha => ⟨_, ha, .refl (.u _ ha.ctxWf)⟩
  | _, _, _, _, _, _, .inTrunc ha => ⟨_, ha.tyWf hSig, ha, .refl (.trunc (ha.tyWf hSig))⟩
  | _, _, _, _, _, _, .squash _ hx hy =>
      ⟨_, (hx.tyWf hSig).inv_trunc, hx, hy, .refl (hx.tyWf hSig)⟩
  | _, _, _, _, _, _, .truncRec hA hC hf hsq hx =>
      ⟨_, hA, hC, hf, hsq, hx, .refl (hC.tsubst1 hx.ctxWf hx)⟩
  | _, _, _, _, _, _, .coeTrunc hA hb => ⟨hA, hb, .refl (.trunc (hA.dsubst1 _))⟩
  | _, _, _, _, _, _, .cTrunc ha => ⟨_, ha, .refl (.u _ ha.ctxWf)⟩
  | _, _, _, _, _, _, .conv ht hAB => hasTypeHead_conv hSig (ht.toHead hSig) hAB

theorem HasType.inv_var {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {x : Fin n} {T : Ty d n} (h : HasType S Φ Γ (.var x) T) : TyEq S Φ Γ (Γ.lookup x) T :=
  h.toHead hSig

theorem HasType.inv_const {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {c : DeclId} {T : Ty d n} (h : HasType S Φ Γ (.const c) T) :
    ∃ decl, S.lookup c = some decl ∧ TyEq S Φ Γ decl.ty.closedShift T :=
  h.toHead hSig

theorem HasType.inv_ann {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {A T : Ty d n} (h : HasType S Φ Γ (.ann t A) T) :
    TyWf S Φ Γ A ∧ HasType S Φ Γ t A ∧ TyEq S Φ Γ A T :=
  h.toHead hSig

theorem HasType.inv_lam {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {t : Tm d (n + 1)} {T : Ty d n} (h : HasType S Φ Γ (.lam A t) T) :
    ∃ B, TyWf S Φ Γ A ∧ HasType S Φ (.snoc Γ A) t B ∧ TyEq S Φ Γ (.pi A B) T :=
  h.toHead hSig

theorem HasType.inv_app {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {f u : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.app f u) T) :
    ∃ A B, HasType S Φ Γ f (.pi A B) ∧ HasType S Φ Γ u A ∧ TyEq S Φ Γ (B.tsubst1 u) T :=
  h.toHead hSig

theorem HasType.inv_pair {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.pair t u) T) :
    ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B ∧
      HasType S Φ Γ t A ∧ HasType S Φ Γ u (B.tsubst1 t) ∧ TyEq S Φ Γ (.sigma A B) T :=
  h.toHead hSig

theorem HasType.inv_fst {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {p : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.fst p) T) :
    ∃ A B, HasType S Φ Γ p (.sigma A B) ∧ TyEq S Φ Γ A T :=
  h.toHead hSig

theorem HasType.inv_snd {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {p : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.snd p) T) :
    ∃ A B, HasType S Φ Γ p (.sigma A B) ∧ TyEq S Φ Γ (B.tsubst1 (.fst p)) T :=
  h.toHead hSig

theorem HasType.inv_inl {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.inl t) T) :
    ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ HasType S Φ Γ t A ∧ TyEq S Φ Γ (.sum A B) T :=
  h.toHead hSig

theorem HasType.inv_inr {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {u : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.inr u) T) :
    ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ HasType S Φ Γ u B ∧ TyEq S Φ Γ (.sum A B) T :=
  h.toHead hSig

theorem HasType.inv_plam {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm (d + 1) n} {T : Ty d n} (h : HasType S Φ Γ (.plam t) T) :
    ∃ A a0 a1, TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ.dshift Γ.dshift t A ∧
      TmEq S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) ∧
      TmEq S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) ∧
      TyEq S Φ Γ (.pathP A a0 a1) T :=
  h.toHead hSig

theorem HasType.inv_papp {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {p : Tm d n} {r : Dim d} {T : Ty d n} (h : HasType S Φ Γ (.papp p r) T) :
    ∃ A a0 a1, HasType S Φ Γ p (.pathP A a0 a1) ∧ TyEq S Φ Γ (A.dsubst1 r) T :=
  h.toHead hSig

theorem HasType.inv_emptyRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {t : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.emptyRec C t) T) :
    TyWf S Φ (.snoc Γ .empty) C ∧ HasType S Φ Γ t .empty ∧ TyEq S Φ Γ (C.tsubst1 t) T :=
  h.toHead hSig

theorem HasType.inv_boolRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {t u0 u1 : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.boolRec C t u0 u1) T) :
    TyWf S Φ (.snoc Γ .bool) C ∧ HasType S Φ Γ t .bool ∧
    HasType S Φ Γ u0 (C.tsubst1 .true) ∧ HasType S Φ Γ u1 (C.tsubst1 .false) ∧
    TyEq S Φ Γ (C.tsubst1 t) T :=
  h.toHead hSig

theorem HasType.inv_natRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)} {t : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.natRec C z s t) T) :
    TyWf S Φ (.snoc Γ .nat) C ∧ HasType S Φ Γ z (C.tsubst1 .zero) ∧
    HasType S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) ∧
    HasType S Φ Γ t .nat ∧ TyEq S Φ Γ (C.tsubst1 t) T :=
  h.toHead hSig

theorem HasType.inv_sumRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {u v : Tm d (n + 1)} {t : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.sumRec C u v t) T) :
    ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ (.snoc Γ (.sum A B)) C ∧
      HasType S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) ∧
      HasType S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) ∧
      HasType S Φ Γ t (.sum A B) ∧ TyEq S Φ Γ (C.tsubst1 t) T :=
  h.toHead hSig

theorem HasType.inv_succ {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.succ t) T) :
    HasType S Φ Γ t .nat ∧ TyEq S Φ Γ .nat T :=
  h.toHead hSig

theorem HasType.inv_abort {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {T : Ty d n} (h : HasType S Φ Γ .abort T) :
    CofEntails Φ .cbot ∧ TyWf S Φ Γ T :=
  h.toHead hSig

theorem HasType.inv_split {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ ψ : Cof d} {t u : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.split φ t ψ u) T) :
    CofEntails Φ (.cor φ ψ) ∧ TyWf S Φ Γ T ∧
    HasType S (φ :: Φ) Γ t T ∧ HasType S (ψ :: Φ) Γ u T ∧
    TmEq S (φ :: ψ :: Φ) Γ t u T :=
  h.toHead hSig

theorem HasType.inv_com {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.com A r r' φ t b) T) :
    TyWf S Φ.dshift Γ.dshift A ∧
    HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A ∧
    HasType S Φ Γ b (A.dsubst1 r) ∧
    TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r) ∧
    TyEq S Φ Γ (A.dsubst1 r') T :=
  h.toHead hSig

theorem HasType.inv_fhcom {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.fhcom A r r' φ t b) T) :
    A.hasFhcom = Bool.true ∧ TyWf S Φ Γ A ∧
    HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift ∧
    HasType S Φ Γ b A ∧
    TmEq S (φ :: Φ) Γ (t.dsubst1 r) b A ∧
    TyEq S Φ Γ A T :=
  h.toHead hSig

theorem HasType.inv_cEmpty {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {l : Nat} {T : Ty d n} (h : HasType S Φ Γ (.cEmpty l) T) : TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cUnit {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {l : Nat} {T : Ty d n} (h : HasType S Φ Γ (.cUnit l) T) : TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cBool {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {l : Nat} {T : Ty d n} (h : HasType S Φ Γ (.cBool l) T) : TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cNat {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {l : Nat} {T : Ty d n} (h : HasType S Φ Γ (.cNat l) T) : TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cU {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {l j : Nat} {T : Ty d n} (h : HasType S Φ Γ (.cU l j) T) : j < l ∧ TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cSum {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a b : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.cSum a b) T) :
    ∃ l, HasType S Φ Γ a (.u l) ∧ HasType S Φ Γ b (.u l) ∧ TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cPi {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {b : Tm d (n + 1)} {T : Ty d n} (h : HasType S Φ Γ (.cPi a b) T) :
    ∃ l, HasType S Φ Γ a (.u l) ∧ HasType S Φ (.snoc Γ (.el a)) b (.u l) ∧ TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cSigma {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {b : Tm d (n + 1)} {T : Ty d n} (h : HasType S Φ Γ (.cSigma a b) T) :
    ∃ l, HasType S Φ Γ a (.u l) ∧ HasType S Φ (.snoc Γ (.el a)) b (.u l) ∧ TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cPathP {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm (d + 1) n} {a0 a1 : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.cPathP a a0 a1) T) :
    ∃ l, HasType S Φ.dshift Γ.dshift a (.u l) ∧
      HasType S Φ Γ a0 (.el (a.dsubst1 .zero)) ∧
      HasType S Φ Γ a1 (.el (a.dsubst1 .one)) ∧
      TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cGlue {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t e b : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.cGlue φ t e b) T) :
    ∃ l, HasType S (φ :: Φ) Γ t (.u l) ∧ HasType S Φ Γ b (.u l) ∧
      HasType S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) ∧ TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_lift {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.lift a) T) :
    ∃ l, HasType S Φ Γ a (.u l) ∧ TyEq S Φ Γ (.u (l + 1)) T :=
  h.toHead hSig

theorem HasType.inv_glueTm {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {U B : Ty d n} {e t a : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.glueTm φ U e B t a) T) :
    TyWf S (φ :: Φ) Γ U ∧ TyWf S Φ Γ B ∧ HasType S (φ :: Φ) Γ e (equivTy U B) ∧
    HasType S (φ :: Φ) Γ t U ∧ HasType S Φ Γ a B ∧
    TmEq S (φ :: Φ) Γ (.app (.fst e) t) a B ∧ TyEq S Φ Γ (.glue φ U e B) T :=
  h.toHead hSig

theorem HasType.inv_unglue {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {e g : Tm d n} {B T : Ty d n} (h : HasType S Φ Γ (.unglue φ e B g) T) :
    ∃ U, TyWf S (φ :: Φ) Γ U ∧ TyWf S Φ Γ B ∧ HasType S (φ :: Φ) Γ e (equivTy U B) ∧
      HasType S Φ Γ g (.glue φ U e B) ∧ TyEq S Φ Γ B T :=
  h.toHead hSig

theorem HasType.inv_nil {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {T : Ty d n} (h : HasType S Φ Γ .nil T) :
    ∃ A, TyWf S Φ Γ A ∧ TyEq S Φ Γ (.list A) T :=
  h.toHead hSig

theorem HasType.inv_cons {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {hd tl : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.cons hd tl) T) :
    ∃ A, TyWf S Φ Γ A ∧ HasType S Φ Γ hd A ∧ HasType S Φ Γ tl (.list A) ∧ TyEq S Φ Γ (.list A) T :=
  h.toHead hSig

theorem HasType.inv_listRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {z : Tm d n} {c : Tm d (n + 3)} {xs : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.listRec C z c xs) T) :
    ∃ A, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ (.list A)) C ∧
      HasType S Φ Γ z (C.tsubst1 .nil) ∧
      HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive)) c (C.tsubst TSub.listStep) ∧
      HasType S Φ Γ xs (.list A) ∧ TyEq S Φ Γ (C.tsubst1 xs) T :=
  h.toHead hSig

theorem HasType.inv_cList {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.cList a) T) :
    ∃ l, HasType S Φ Γ a (.u l) ∧ TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_base {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {T : Ty d n} (h : HasType S Φ Γ .base T) : TyEq S Φ Γ .s1 T :=
  h.toHead hSig

theorem HasType.inv_loop {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {r : Dim d} {T : Ty d n} (h : HasType S Φ Γ (.loop r) T) : TyEq S Φ Γ .s1 T :=
  h.toHead hSig

theorem HasType.inv_s1Rec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n} {x : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.s1Rec C b l x) T) :
    TyWf S Φ (.snoc Γ .s1) C ∧ HasType S Φ Γ b (C.tsubst1 .base) ∧
    HasType S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))) ∧
    TmEq S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base) ∧
    TmEq S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base) ∧
    HasType S Φ Γ x .s1 ∧ TyEq S Φ Γ (C.tsubst1 x) T :=
  h.toHead hSig

theorem HasType.inv_cS1 {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {l : Nat} {T : Ty d n} (h : HasType S Φ Γ (.cS1 l) T) : TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_north {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {T : Ty d n} (h : HasType S Φ Γ .north T) :
    ∃ A, TyWf S Φ Γ A ∧ TyEq S Φ Γ (.susp A) T :=
  h.toHead hSig

theorem HasType.inv_south {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {T : Ty d n} (h : HasType S Φ Γ .south T) :
    ∃ A, TyWf S Φ Γ A ∧ TyEq S Φ Γ (.susp A) T :=
  h.toHead hSig

theorem HasType.inv_merid {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {r : Dim d} {T : Ty d n} (h : HasType S Φ Γ (.merid a r) T) :
    ∃ A, TyWf S Φ Γ A ∧ HasType S Φ Γ a A ∧ TyEq S Φ Γ (.susp A) T :=
  h.toHead hSig

theorem HasType.inv_suspRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {nTerm sTerm : Tm d n} {m : Tm (d + 1) (n + 1)} {x : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.suspRec C nTerm sTerm m x) T) :
    ∃ A, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ (.susp A)) C ∧
      HasType S Φ Γ nTerm (C.tsubst1 .north) ∧
      HasType S Φ Γ sTerm (C.tsubst1 .south) ∧
      HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid) ∧
      TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift ∧
      TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift ∧
      HasType S Φ Γ x (.susp A) ∧ TyEq S Φ Γ (C.tsubst1 x) T :=
  h.toHead hSig

theorem HasType.inv_coeSusp {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {b : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.coeSusp A r r' b) T) :
    TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ Γ b (.susp (A.dsubst1 r)) ∧
    TyEq S Φ Γ (.susp (A.dsubst1 r')) T :=
  h.toHead hSig

theorem HasType.inv_cSusp {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.cSusp a) T) :
    ∃ l, HasType S Φ Γ a (.u l) ∧ TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_inTrunc {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.inTrunc a) T) :
    ∃ A, TyWf S Φ Γ A ∧ HasType S Φ Γ a A ∧ TyEq S Φ Γ (.trunc A) T :=
  h.toHead hSig

theorem HasType.inv_squash {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {x y : Tm d n} {r : Dim d} {T : Ty d n} (h : HasType S Φ Γ (.squash x y r) T) :
    ∃ A, TyWf S Φ Γ A ∧ HasType S Φ Γ x (.trunc A) ∧ HasType S Φ Γ y (.trunc A) ∧
    TyEq S Φ Γ (.trunc A) T :=
  h.toHead hSig

theorem HasType.inv_truncRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq x : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.truncRec C f sq x) T) :
    ∃ A, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ (.trunc A)) C ∧
      HasType S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub) ∧
      HasType S Φ Γ sq (truncSqTy A C) ∧
      HasType S Φ Γ x (.trunc A) ∧ TyEq S Φ Γ (C.tsubst1 x) T :=
  h.toHead hSig

theorem HasType.inv_coeTrunc {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {b : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.coeTrunc A r r' b) T) :
    TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ Γ b (.trunc (A.dsubst1 r)) ∧
    TyEq S Φ Γ (.trunc (A.dsubst1 r')) T :=
  h.toHead hSig

theorem HasType.inv_cTrunc {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.cTrunc a) T) :
    ∃ l, HasType S Φ Γ a (.u l) ∧ TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

/-! ### Derived Kan & Constructor Injectivity Rules -/

/-- `com` at `Unit` reduces to `tt` by `unit_eta`. -/
theorem TmEq.com_unit {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .unit)
    (hb : HasType S Φ Γ b .unit)
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b .unit) :
    TmEq S Φ Γ (.com .unit r r' φ t b) .tt .unit :=
  .unit_eta (.com (.unit hb.ctxWf.dshift) ht hb hcap) (.tt hb.ctxWf)

/-- Constructor injectivity for `Nat.succ` (derived via `natRec` predecessor). -/
theorem TmEq.succ_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} (h : TmEq S Φ Γ (.succ t) (.succ u) .nat) :
    TmEq S Φ Γ t u .nat := by
  let ⟨ht', hu', _⟩ := h.presup hSig
  let ⟨ht, _⟩ := ht'.inv_succ hSig
  let ⟨hu, _⟩ := hu'.inv_succ hSig
  have hΓ := ht.ctxWf
  have hC : TyWf S Φ (.snoc Γ .nat) .nat := .nat (.snoc hΓ (.nat hΓ))
  have hz : HasType S Φ Γ .zero (Ty.nat.tsubst1 .zero) := .zero hΓ
  have hs : HasType S Φ (.snoc (.snoc Γ .nat) .nat) (.var 1) (Ty.nat.tsubst TSub.natStep) :=
    .var (.snoc (.snoc hΓ (.nat hΓ)) hC) 1
  have h1 : TmEq S Φ Γ (.natRec .nat .zero (.var 1) (.succ t)) t .nat :=
    .natRec_succ hC hz hs ht
  have h2 : TmEq S Φ Γ (.natRec .nat .zero (.var 1) (.succ u)) u .nat :=
    .natRec_succ hC hz hs hu
  have hcong : TmEq S Φ Γ (.natRec .nat .zero (.var 1) (.succ t)) (.natRec .nat .zero (.var 1) (.succ u)) .nat :=
    .natRec_cong hC (.refl hC) (.refl hz) (.refl hs) h
  exact .trans h1.sym (.trans hcong h2)

/-- Constructor injectivity for `Sum.inl` (derived via `sumRec` projection). -/
theorem TmEq.inl_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {t u : Tm d n} (h : TmEq S Φ Γ (.inl t) (.inl u) (.sum A B)) :
    TmEq S Φ Γ t u A := by
  let ⟨ht', hu', hAB⟩ := h.presup hSig
  let ⟨hA, hB⟩ := hAB.inv_sum
  let ⟨_, _, _, _, ht0, hEq1⟩ := ht'.inv_inl hSig
  let ⟨_, _, _, _, hu0, hEq2⟩ := hu'.inv_inl hSig
  have ht : HasType S Φ Γ t A := .conv ht0 (hEq1.sum_inj hSig).1
  have hu : HasType S Φ Γ u A := .conv hu0 (hEq2.sum_inj hSig).1
  have hΓ := hA.ctxWf
  have hC : TyWf S Φ (.snoc Γ (.sum A B)) A.tshift := TyWf.tshift hΓ (.sum hA hB) hA
  have hInlTy : A.tshift.tsubst TSub.inlSub = A.tshift := by
    rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift A
  have hInrTy : A.tshift.tsubst TSub.inrSub = A.tshift := by
    rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift A
  have hSubTy : ∀ w : Tm d n, A.tshift.tsubst1 w = A := fun w => by
    rw [Ty.tshift, Ty.tsubst1, Ty.tsubst_tren]; exact Ty.tsubst_id A
  have hvL : HasType S Φ (.snoc Γ A) (.var 0) (A.tshift.tsubst TSub.inlSub) := by
    rw [hInlTy]; exact .var (.snoc hΓ hA) 0
  have hvR : HasType S Φ (.snoc Γ B) t.tshift (A.tshift.tsubst TSub.inrSub) := by
    rw [hInrTy]; exact ht.tshift hΓ hB
  have h1 : TmEq S Φ Γ (.sumRec A.tshift (.var 0) t.tshift (.inl t)) t A := by
    have hr := TmEq.sumRec_inl hA hB hC hvL hvR ht
    rw [hSubTy] at hr; exact hr
  have h2 : TmEq S Φ Γ (.sumRec A.tshift (.var 0) t.tshift (.inl u)) u A := by
    have hr := TmEq.sumRec_inl hA hB hC hvL hvR hu
    rw [hSubTy] at hr; exact hr
  have hcong : TmEq S Φ Γ (.sumRec A.tshift (.var 0) t.tshift (.inl t))
      (.sumRec A.tshift (.var 0) t.tshift (.inl u)) A := by
    have hr := TmEq.sumRec_cong hA hB (.refl hC) (.refl hvL) (.refl hvR) h
    rw [hSubTy] at hr; exact hr
  exact .trans h1.sym (.trans hcong h2)

/-- Constructor injectivity for `Sum.inr` (derived via `sumRec` projection). -/
theorem TmEq.inr_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {t u : Tm d n} (h : TmEq S Φ Γ (.inr t) (.inr u) (.sum A B)) :
    TmEq S Φ Γ t u B := by
  let ⟨ht', hu', hAB⟩ := h.presup hSig
  let ⟨hA, hB⟩ := hAB.inv_sum
  let ⟨_, _, _, _, ht0, hEq1⟩ := ht'.inv_inr hSig
  let ⟨_, _, _, _, hu0, hEq2⟩ := hu'.inv_inr hSig
  have ht : HasType S Φ Γ t B := .conv ht0 (hEq1.sum_inj hSig).2
  have hu : HasType S Φ Γ u B := .conv hu0 (hEq2.sum_inj hSig).2
  have hΓ := hA.ctxWf
  have hC : TyWf S Φ (.snoc Γ (.sum A B)) B.tshift := TyWf.tshift hΓ (.sum hA hB) hB
  have hInlTy : B.tshift.tsubst TSub.inlSub = B.tshift := by
    rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift B
  have hInrTy : B.tshift.tsubst TSub.inrSub = B.tshift := by
    rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift B
  have hSubTy : ∀ w : Tm d n, B.tshift.tsubst1 w = B := fun w => by
    rw [Ty.tshift, Ty.tsubst1, Ty.tsubst_tren]; exact Ty.tsubst_id B
  have hvL : HasType S Φ (.snoc Γ A) t.tshift (B.tshift.tsubst TSub.inlSub) := by
    rw [hInlTy]; exact ht.tshift hΓ hA
  have hvR : HasType S Φ (.snoc Γ B) (.var 0) (B.tshift.tsubst TSub.inrSub) := by
    rw [hInrTy]; exact .var (.snoc hΓ hB) 0
  have h1 : TmEq S Φ Γ (.sumRec B.tshift t.tshift (.var 0) (.inr t)) t B := by
    have hr := TmEq.sumRec_inr hA hB hC hvL hvR ht
    rw [hSubTy] at hr; exact hr
  have h2 : TmEq S Φ Γ (.sumRec B.tshift t.tshift (.var 0) (.inr u)) u B := by
    have hr := TmEq.sumRec_inr hA hB hC hvL hvR hu
    rw [hSubTy] at hr; exact hr
  have hcong : TmEq S Φ Γ (.sumRec B.tshift t.tshift (.var 0) (.inr t))
      (.sumRec B.tshift t.tshift (.var 0) (.inr u)) B := by
    have hr := TmEq.sumRec_cong hA hB (.refl hC) (.refl hvL) (.refl hvR) h
    rw [hSubTy] at hr; exact hr
  exact .trans h1.sym (.trans hcong h2)

/-- Constructor injectivity for `List.cons` head (derived via `listRec` projection). -/
theorem TmEq.cons_inj_head {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {h1 t1 h2 t2 : Tm d n}
    (h : TmEq S Φ Γ (.cons h1 t1) (.cons h2 t2) (.list A)) :
    TmEq S Φ Γ h1 h2 A := by
  let ⟨hc1, hc2, hList⟩ := h.presup hSig
  have hA := hList.inv_list
  let ⟨_, _, hh1_raw, ht1_raw, hEq1⟩ := hc1.inv_cons hSig
  let ⟨_, _, hh2_raw, ht2_raw, hEq2⟩ := hc2.inv_cons hSig
  have hh1 : HasType S Φ Γ h1 A := .conv hh1_raw hEq1.list_inj
  have ht1 : HasType S Φ Γ t1 (.list A) := .conv ht1_raw hEq1
  have hh2 : HasType S Φ Γ h2 A := .conv hh2_raw hEq2.list_inj
  have ht2 : HasType S Φ Γ t2 (.list A) := .conv ht2_raw hEq2
  have hΓ := hA.ctxWf
  have hC : TyWf S Φ (.snoc Γ (.list A)) A.tshift := TyWf.tshift hΓ (.list hA) hA
  have hAs := hA.tshift hΓ hA
  have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) := .snoc (.snoc hΓ hA) (.list hAs)
  have hCm : TyWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) (A.tshift.tren TRen.listMotive) :=
    hC.tren hΓ2 (RenValid.listMotive Γ A)
  have hSubTy : ∀ w : Tm d n, A.tshift.tsubst1 w = A := fun w => by
    rw [Ty.tshift, Ty.tsubst1, Ty.tsubst_tren]; exact Ty.tsubst_id A
  have hStepTy : A.tshift.tsubst TSub.listStep = A.tshift.tshift.tshift := by
    simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
    exact Ty.tsubst_ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) A
  have hz : HasType S Φ Γ h1 (A.tshift.tsubst1 .nil) := by rw [hSubTy]; exact hh1
  have hc : HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (A.tshift.tren TRen.listMotive))
      (.var 2) (A.tshift.tsubst TSub.listStep) := by
    rw [hStepTy]; exact .var (.snoc hΓ2 hCm) 2
  have heq1 : TmEq S Φ Γ (.listRec A.tshift h1 (.var 2) (.cons h1 t1)) h1 A := by
    have hr := TmEq.listRec_cons hA hC hz hc hh1 ht1
    rw [hSubTy] at hr; exact hr
  have heq2 : TmEq S Φ Γ (.listRec A.tshift h1 (.var 2) (.cons h2 t2)) h2 A := by
    have hr := TmEq.listRec_cons hA hC hz hc hh2 ht2
    rw [hSubTy] at hr; exact hr
  have hcong : TmEq S Φ Γ (.listRec A.tshift h1 (.var 2) (.cons h1 t1))
      (.listRec A.tshift h1 (.var 2) (.cons h2 t2)) A := by
    have hr := TmEq.listRec_cong hA hC (.refl hC) (.refl hz) (.refl hc) h
    rw [hSubTy] at hr; exact hr
  exact .trans heq1.sym (.trans hcong heq2)

/-- Constructor injectivity for `List.cons` tail (derived via `listRec` projection). -/
theorem TmEq.cons_inj_tail {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {h1 t1 h2 t2 : Tm d n}
    (h : TmEq S Φ Γ (.cons h1 t1) (.cons h2 t2) (.list A)) :
    TmEq S Φ Γ t1 t2 (.list A) := by
  let ⟨hc1, hc2, hList⟩ := h.presup hSig
  have hA := hList.inv_list
  let ⟨_, _, hh1_raw, ht1_raw, hEq1⟩ := hc1.inv_cons hSig
  let ⟨_, _, hh2_raw, ht2_raw, hEq2⟩ := hc2.inv_cons hSig
  have hh1 : HasType S Φ Γ h1 A := .conv hh1_raw hEq1.list_inj
  have ht1 : HasType S Φ Γ t1 (.list A) := .conv ht1_raw hEq1
  have hh2 : HasType S Φ Γ h2 A := .conv hh2_raw hEq2.list_inj
  have ht2 : HasType S Φ Γ t2 (.list A) := .conv ht2_raw hEq2
  have hΓ := hA.ctxWf
  have hC : TyWf S Φ (.snoc Γ (.list A)) (Ty.list A).tshift := TyWf.tshift hΓ (.list hA) (.list hA)
  have hAs := hA.tshift hΓ hA
  have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) := .snoc (.snoc hΓ hA) (.list hAs)
  have hCm : TyWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) ((Ty.list A).tshift.tren TRen.listMotive) :=
    hC.tren hΓ2 (RenValid.listMotive Γ A)
  have hSubTy : ∀ w : Tm d n, (Ty.list A).tshift.tsubst1 w = .list A := fun w => by
    rw [Ty.tshift, Ty.tsubst1, Ty.tsubst_tren]; exact Ty.tsubst_id (.list A)
  have hStepTy : (Ty.list A).tshift.tsubst TSub.listStep = (Ty.list A).tshift.tshift.tshift := by
    simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
    exact Ty.tsubst_ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) (.list A)
  have hz : HasType S Φ Γ .nil ((Ty.list A).tshift.tsubst1 .nil) := by rw [hSubTy]; exact .nil hA
  have hc : HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) ((Ty.list A).tshift.tren TRen.listMotive))
      (.var 1) ((Ty.list A).tshift.tsubst TSub.listStep) := by
    rw [hStepTy]; exact .var (.snoc hΓ2 hCm) 1
  have heq1 : TmEq S Φ Γ (.listRec (Ty.list A).tshift .nil (.var 1) (.cons h1 t1)) t1 (.list A) := by
    have hr := TmEq.listRec_cons hA hC hz hc hh1 ht1
    rw [hSubTy] at hr; exact hr
  have heq2 : TmEq S Φ Γ (.listRec (Ty.list A).tshift .nil (.var 1) (.cons h2 t2)) t2 (.list A) := by
    have hr := TmEq.listRec_cons hA hC hz hc hh2 ht2
    rw [hSubTy] at hr; exact hr
  have hcong : TmEq S Φ Γ (.listRec (Ty.list A).tshift .nil (.var 1) (.cons h1 t1))
      (.listRec (Ty.list A).tshift .nil (.var 1) (.cons h2 t2)) (.list A) := by
    have hr := TmEq.listRec_cong hA hC (.refl hC) (.refl hz) (.refl hc) h
    rw [hSubTy] at hr; exact hr
  exact .trans heq1.sym (.trans hcong heq2)


end Feijoa.Rules
