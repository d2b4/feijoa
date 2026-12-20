module

public import Feijoa.Rules.Inversion.GlueReduct
public import Feijoa.Rules.Inversion.HitReduct
public import Feijoa.Rules.Inversion.QuotReduct
public import Feijoa.Rules.Inversion.PushoutReduct

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

set_option maxHeartbeats 3600000 in
mutual
  theorem HasType.tyWf {S : Sig} (hSig : SigWf S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → TyWf S Φ Γ A
    | _, _, _, _, _, _, .var hΓ x => hΓ.lookup_tyWf x
    | _, _, _, _, _, _, .const (ls := ls) hΓ hc _ => ((hSig.lookup_tyWf hc).lsubst ls).closedShift hΓ
    | _, _, _, _, _, _, .emptyRec hC ht => hC.tsubst1 ht.ctxWf ht
    | _, _, _, _, _, _, .tt hΓ => .unit hΓ
    | _, _, _, _, _, _, .true hΓ => .bool hΓ
    | _, _, _, _, _, _, .false hΓ => .bool hΓ
    | _, _, _, _, _, _, .boolRec hC ht _ _ => hC.tsubst1 ht.ctxWf ht
    | _, _, _, _, _, _, .zero hΓ => .nat hΓ
    | _, _, _, _, _, _, .natLit _ hΓ => .nat hΓ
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
    | _, _, _, _, _, _, .idIn hA h0 h1 _ _ => .id hA h0 h1
    | _, _, _, _, _, _, .idRec hA _ hC _ he =>
        let ⟨_, _, h1⟩ := (he.tyWf hSig).inv_id
        hC.tsubst2 hA.ctxWf h1 (by rw [ty_id_motive_tsubst1]; exact he)
    | _, _, _, _, _, _, .coeId hA h0 h1 _ => .id (hA.dsubst1 _) (h0.dsubst1 _) (h1.dsubst1 _)
    | _, _, _, _, _, _, .cId ha _ _ => .u _ ha.ctxWf
    | _, _, _, _, _, _, .quotIn hA hR _ => .quot hA hR
    | _, _, _, _, _, _, .quotEq _ hA hR _ _ _ => .quot hA hR
    | _, _, _, _, _, _, .quotTrunc _ _ hx _ _ _ => hx.tyWf hSig
    | _, _, _, _, _, _, .quotRec _ _ hC _ _ _ hx => hC.tsubst1 hx.ctxWf hx
    | _, _, _, _, _, _, .coeQuot hA hR _ => .quot (hA.dsubst1 _) (hR.dsubst1_snoc2 _)
    | _, _, _, _, _, _, .cQuot ha _ => .u _ ha.ctxWf
    | _, _, _, _, _, _, .inlP hA hB hC hf hg _ => .pushout hA hB hC hf hg
    | _, _, _, _, _, _, .inrP hA hB hC hf hg _ => .pushout hA hB hC hf hg
    | _, _, _, _, _, _, .glueP _ hA hB hC hf hg _ => .pushout hA hB hC hf hg
    | _, _, _, _, _, _, .pushoutRec _ _ _ _ _ hM _ _ _ _ _ hx => hM.tsubst1 hx.ctxWf hx
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg _ =>
        .pushout (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
          (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg)
    | _, _, _, _, _, _, .cPushout ha _ _ _ _ => .u _ ha.ctxWf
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
    | _, _, _, _, _, _, .u_cong hΓ _ => ⟨.u _ hΓ, .u _ hΓ⟩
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
    | _, _, _, _, _, _, .u_lmax_cong h1 _ => ⟨.u _ h1.ctxWf, .u _ h1.ctxWf⟩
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
    | _, _, _, _, _, _, .id hA h0 h1 =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨ha0, ha0', _⟩ := h0.presup hSig
        let ⟨ha1, ha1', _⟩ := h1.presup hSig
        ⟨.id hA1 ha0 ha1, .id hA2 (.conv ha0' hA) (.conv ha1' hA)⟩
    | _, _, _, _, _, _, .el_cId ha h0 h1 => ⟨.el (.cId ha h0 h1), .id (.el ha) h0 h1⟩
    | _, _, _, _, _, _, .id_inj_ty h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_id.1, h2.inv_id.1⟩
    | _, _, _, _, _, _, .quot _ hA hR =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hR1, hR2⟩ := hR.tyWfs hSig
        let hΓ := hA1.ctxWf
        ⟨.quot hA1 hR1, .quot hA2 (hR2.ctxConv (.snoc (.snoc hΓ hA2) (hA2.tshift hΓ hA2))
          (ctxEq_snoc2_same hΓ hA2 hA.sym))⟩
    | _, _, _, _, _, _, .el_cQuot ha hr => ⟨.el (.cQuot ha hr), .quot (.el ha) (.el hr)⟩
    | _, _, _, _, _, _, .quot_inj_A h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_quot.1, h2.inv_quot.1⟩
    | _, _, _, _, _, _, .quot_inj_R h ha0 ha1 =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        let hΓ := ha0.ctxWf
        let hA12 := TyEq.quot_inj_A h
        ⟨h1.inv_quot.2.tsubst2 hΓ ha0 (by rw [ty_tshift_tsubst1]; exact ha1),
          h2.inv_quot.2.tsubst2 hΓ (.conv ha0 hA12) (by rw [ty_tshift_tsubst1]; exact .conv ha1 hA12)⟩
    | _, _, _, _, _, _, .pushout hA hB hC hf hg =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        let ⟨hC1, hC2⟩ := hC.tyWfs hSig
        let ⟨hf1, hf2, _⟩ := hf.presup hSig
        let ⟨hg1, hg2, _⟩ := hg.presup hSig
        let hΓ := hA1.ctxWf
        let hpiA := TyEq.pi hC1 hC (hA.tshift hΓ hC1)
        let hpiB := TyEq.pi hC1 hC (hB.tshift hΓ hC1)
        ⟨.pushout hA1 hB1 hC1 hf1 hg1, .pushout hA2 hB2 hC2 (.conv hf2 hpiA) (.conv hg2 hpiB)⟩
    | _, _, _, _, _, _, .el_cPushout ha hb hc hf hg =>
        ⟨.el (.cPushout ha hb hc hf hg), .pushout (.el ha) (.el hb) (.el hc) hf hg⟩
    | _, _, _, _, _, _, .pushout_inj_A h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_pushout.1, h2.inv_pushout.1⟩
    | _, _, _, _, _, _, .pushout_inj_B h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_pushout.2.1, h2.inv_pushout.2.1⟩
    | _, _, _, _, _, _, .pushout_inj_C h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        ⟨h1.inv_pushout.2.2.1, h2.inv_pushout.2.2.1⟩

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
    | _, _, _, _, _, _, _, .const_delta (ls := ls) hΓ hc hlen =>
        ⟨.const hΓ hc hlen, ((hSig.lookup_def_hasType hc).lsubst ls).closedShift hΓ,
          ((hSig.lookup_tyWf hc).lsubst ls).closedShift hΓ⟩
    | _, _, _, _, _, _, _, .const_cong (ls1 := ls1) (ls2 := ls2) hΓ hc hlen hEq =>
        let hlen2 : ls2.length = _ := hEq.length_eq.symm.trans hlen
        let hTy := hSig.lookup_tyWf hc
        let hConv := (hTy.lsubst_cong hEq.symm).closedShift hΓ
        ⟨.const hΓ hc hlen, .conv (.const hΓ hc hlen2) hConv, (hTy.lsubst ls1).closedShift hΓ⟩
    | _, _, _, _, _, _, _, .ann_beta hA ht => ⟨.ann hA ht, ht, hA⟩
    | _, _, _, _, _, _, _, .unit_eta ht hu => ⟨ht, hu, .unit ht.ctxWf⟩
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1 =>
        let hΓ := h0.ctxWf
        ⟨.boolRec hC (.true hΓ) h0 h1, h0, hC.tsubst1 hΓ (.true hΓ)⟩
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1 =>
        let hΓ := h0.ctxWf
        ⟨.boolRec hC (.false hΓ) h0 h1, h1, hC.tsubst1 hΓ (.false hΓ)⟩
    | _, _, _, _, _, _, _, .natLit_zero hΓ => ⟨.natLit 0 hΓ, .zero hΓ, .nat hΓ⟩
    | _, _, _, _, _, _, _, .natLit_succ k hΓ => ⟨.natLit (k + 1) hΓ, .succ (.natLit k hΓ), .nat hΓ⟩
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
    | _, _, _, _, _, _, _, .lift_cEmpty l hΓ => ⟨.lift (.cEmpty l hΓ), .cEmpty (.succ l) hΓ, .u (.succ l) hΓ⟩
    | _, _, _, _, _, _, _, .lift_cUnit l hΓ => ⟨.lift (.cUnit l hΓ), .cUnit (.succ l) hΓ, .u (.succ l) hΓ⟩
    | _, _, _, _, _, _, _, .lift_cBool l hΓ => ⟨.lift (.cBool l hΓ), .cBool (.succ l) hΓ, .u (.succ l) hΓ⟩
    | _, _, _, _, _, _, _, .lift_cNat l hΓ => ⟨.lift (.cNat l hΓ), .cNat (.succ l) hΓ, .u (.succ l) hΓ⟩
    | _, _, _, _, _, _, _, .lift_cU hjl hΓ =>
        ⟨.lift (.cU hjl hΓ), .cU hjl.succ_right hΓ, .u _ hΓ⟩
    | _, _, _, _, _, _, _, .lift_cSum ha hb =>
        ⟨.lift (.cSum ha hb),
          .conv (.cSum (.lift ha) (.lift hb)) (.u_cong ha.ctxWf (Lvl.Eqv.succ_lmax _ _).symm),
          .u _ ha.ctxWf⟩
    | _, _, _, _, _, _, _, .lift_cPi ha hb =>
        let hb' := hb.ctxConv1 (.el (.lift ha)) (.el_lift ha)
        ⟨.lift (.cPi ha hb),
          .conv (.cPi (.lift ha) (.lift hb')) (.u_cong ha.ctxWf (Lvl.Eqv.succ_lmax _ _).symm),
          .u _ ha.ctxWf⟩
    | _, _, _, _, _, _, _, .lift_cSigma ha hb =>
        let hb' := hb.ctxConv1 (.el (.lift ha)) (.el_lift ha)
        ⟨.lift (.cSigma ha hb),
          .conv (.cSigma (.lift ha) (.lift hb')) (.u_cong ha.ctxWf (Lvl.Eqv.succ_lmax _ _).symm),
          .u _ ha.ctxWf⟩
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
    | _, _, _, _, _, _, _, .cEmpty_cong hΓ hEq =>
        ⟨.cEmpty _ hΓ, .conv (.cEmpty _ hΓ) (.u_cong hΓ hEq.symm), .u _ hΓ⟩
    | _, _, _, _, _, _, _, .cUnit_cong hΓ hEq =>
        ⟨.cUnit _ hΓ, .conv (.cUnit _ hΓ) (.u_cong hΓ hEq.symm), .u _ hΓ⟩
    | _, _, _, _, _, _, _, .cBool_cong hΓ hEq =>
        ⟨.cBool _ hΓ, .conv (.cBool _ hΓ) (.u_cong hΓ hEq.symm), .u _ hΓ⟩
    | _, _, _, _, _, _, _, .cNat_cong hΓ hEq =>
        ⟨.cNat _ hΓ, .conv (.cNat _ hΓ) (.u_cong hΓ hEq.symm), .u _ hΓ⟩
    | _, _, _, _, _, _, _, .cU_cong hΓ hlt hl hj =>
        ⟨.cU hlt hΓ, .conv (.cU (hlt.of_eqv hj hl) hΓ) (.u_cong hΓ hl.symm), .u _ hΓ⟩
    | _, _, _, _, _, _, _, .cSum_cong ha hb =>
        let ⟨ha1, ha2, _⟩ := ha.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        ⟨.cSum ha1 hb1, .cSum ha2 hb2, .u _ ha1.ctxWf⟩
    | _, _, _, _, _, _, _, .cPi_cong ha1 ha hb =>
        let ⟨_, ha2, _⟩ := ha.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        ⟨.cPi ha1 hb1, .cPi ha2 (hb2.ctxConv1 (.el ha2) (TyEq.el_cong ha).sym), .u _ ha1.ctxWf⟩
    | _, _, _, _, _, _, _, .cSigma_cong ha1 ha hb =>
        let ⟨_, ha2, _⟩ := ha.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        ⟨.cSigma ha1 hb1, .cSigma ha2 (hb2.ctxConv1 (.el ha2) (TyEq.el_cong ha).sym), .u _ ha1.ctxWf⟩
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
    | _, _, _, _, _, _, _, .lift_cS1 l hΓ => ⟨.lift (.cS1 l hΓ), .cS1 (.succ l) hΓ, .u (.succ l) hΓ⟩
    | _, _, _, _, _, _, _, .cS1_cong hΓ hEq =>
        ⟨.cS1 _ hΓ, .conv (.cS1 _ hΓ) (.u_cong hΓ hEq.symm), .u _ hΓ⟩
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
    | _, _, _, _, _, _, _, .id_inj_left h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        let ⟨hA1, ha0, _⟩ := h1.inv_id
        let ⟨_, hb0, _⟩ := h2.inv_id
        ⟨ha0, .conv hb0 (TyEq.id_inj_ty h).sym, hA1⟩
    | _, _, _, _, _, _, _, .id_inj_right h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        let ⟨hA1, _, ha1⟩ := h1.inv_id
        let ⟨_, _, hb1⟩ := h2.inv_id
        ⟨ha1, .conv hb1 (TyEq.id_inj_ty h).sym, hA1⟩
    | _, _, _, _, _, _, _, .idIn_cong hA h0 h1 hφ hp hc =>
        let ⟨hp1, hp2, _⟩ := hp.presup hSig
        idIn_cong_presup hA h0 h1 hφ hp hp1 hp2 hc
    | _, _, _, _, _, _, _, .idRec_idIn hA h0 h1 hC hd hp hc =>
        let hΓ := hA.ctxWf
        let hid := HasType.idIn hA h0 h1 hp hc
        ⟨.idRec hA h0 hC hd hid,
          idRecIdInReduct_hasType hA h0 h1 hC hd hp hc,
          hC.tsubst2 hΓ h1 (by rw [ty_id_motive_tsubst1]; exact hid)⟩
    | _, _, _, _, _, _, _, .idRec_fhcom hA h0 h1 hC hd ht ha hcap =>
        let hΓ := hA.ctxWf
        let hfh := HasType.fhcom rfl (.id hA h0 h1) ht ha hcap
        ⟨.idRec hA h0 hC hd hfh,
          idRecFhcomReduct_hasType hA h0 h1 hC hd ht ha hcap,
          hC.tsubst2 hΓ h1 (by rw [ty_id_motive_tsubst1]; exact hfh)⟩
    | _, _, _, _, _, _, _, .idRec_cong hA1 hAeq h01 h0eq hC1 hCeq hd he =>
        let ⟨_, hA2⟩ := hAeq.tyWfs hSig
        let ⟨_, h02, _⟩ := h0eq.presup hSig
        let ⟨_, hC2⟩ := hCeq.tyWfs hSig
        let ⟨hd1, hd2, _⟩ := hd.presup hSig
        let ⟨he1, he2, hId⟩ := he.presup hSig
        let ⟨_, _, h1⟩ := hId.inv_id
        idRec_cong_presup hA1 hA2 hAeq h01 h02 h0eq h1 hC1 hC2 hCeq hd1 hd2 he1 he2 he
    | _, _, _, _, _, _, _, .coeId_refl hrr' hA h0 h1 hb =>
        let hAeq := hA.dsubst1_cong hrr'
        let h0eq := h0.dsubst1_cong hrr'
        let h1eq := h1.dsubst1_cong hrr'
        ⟨.coeId hA h0 h1 hb, .conv hb (.id hAeq h0eq h1eq), .id (hA.dsubst1 _) (h0.dsubst1 _) (h1.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .coeId_idIn hA h0 h1 hp hc =>
        ⟨.coeId hA h0 h1 (.idIn (hA.dsubst1 _) (h0.dsubst1 _) (h1.dsubst1 _) hp hc),
          coeIdIdInReduct_hasType hA h0 h1 hp hc,
          .id (hA.dsubst1 _) (h0.dsubst1 _) (h1.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .coeId_fhcom hA h0 h1 hv hc hcap =>
        ⟨.coeId hA h0 h1 (.fhcom rfl (.id (hA.dsubst1 _) (h0.dsubst1 _) (h1.dsubst1 _)) hv hc hcap),
          coeIdFhcomReduct_hasType hA h0 h1 hv hc hcap,
          .id (hA.dsubst1 _) (h0.dsubst1 _) (h1.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .coeId_cong hA h0 h1 hr hr' hb =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨h01, h02, _⟩ := h0.presup hSig
        let ⟨h11, h12, _⟩ := h1.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        coeId_cong_presup hA hA1 hA2 h0 h01 h02 h1 h11 h12 hr hr' hb1 hb2
    | _, _, _, _, _, _, _, .com_id hA h0 h1 hu hb hcap =>
        ⟨.com (.id hA h0 h1) hu hb hcap,
          comIdReduct_hasType hA h0 h1 hu hb hcap,
          .id (hA.dsubst1 _) (h0.dsubst1 _) (h1.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .lift_cId ha h0 h1 =>
        let h0' := HasType.conv h0 (TyEq.el_lift ha).sym
        let h1' := HasType.conv h1 (TyEq.el_lift ha).sym
        ⟨.lift (.cId ha h0 h1), .cId (.lift ha) h0' h1', .u _ ha.ctxWf⟩
    | _, _, _, _, _, _, _, .cId_cong ha h0 h1 =>
        let ⟨ha1, ha2, hU⟩ := ha.presup hSig
        let ⟨h01, h02, _⟩ := h0.presup hSig
        let ⟨h11, h12, _⟩ := h1.presup hSig
        ⟨.cId ha1 h01 h11, .cId ha2 (.conv h02 (.el_cong ha)) (.conv h12 (.el_cong ha)), hU⟩
    | _, _, _, _, _, _, _, .quotIn_cong hA hR ha =>
        let ⟨ha1, ha2, _⟩ := ha.presup hSig
        ⟨.quotIn hA hR ha1, .quotIn hA hR ha2, .quot hA hR⟩
    | _, _, _, _, _, _, _, .quotEq_zero hA hR ha0 ha1 hrel =>
        ⟨.quotEq .zero hA hR ha0 ha1 hrel, .quotIn hA hR ha0, .quot hA hR⟩
    | _, _, _, _, _, _, _, .quotEq_one hA hR ha0 ha1 hrel =>
        ⟨.quotEq .one hA hR ha0 ha1 hrel, .quotIn hA hR ha1, .quot hA hR⟩
    | _, _, _, _, _, _, _, .quotEq_cong hA hR h0eq h1eq hrel _ =>
        let ⟨h01, h02, _⟩ := h0eq.presup hSig
        let ⟨h11, h12, _⟩ := h1eq.presup hSig
        let ⟨hr1, hr2, _⟩ := hrel.presup hSig
        quotEq_cong_presup hA hR h01 h02 h0eq h11 h12 h1eq hr1 hr2
    | _, _, _, _, _, _, _, .quotTrunc_r0 s hx hy hp hq =>
        let hQ := hx.tyWf hSig
        let hp_app : HasType S _ _ (.papp _ s) _ := by
          have h := HasType.papp hp s; rw [Ty.dsubst1_dshift] at h; exact h
        ⟨.quotTrunc .zero s hx hy hp hq, hp_app, hQ⟩
    | _, _, _, _, _, _, _, .quotTrunc_r1 s hx hy hp hq =>
        let hQ := hx.tyWf hSig
        let hq_app : HasType S _ _ (.papp _ s) _ := by
          have h := HasType.papp hq s; rw [Ty.dsubst1_dshift] at h; exact h
        ⟨.quotTrunc .one s hx hy hp hq, hq_app, hQ⟩
    | _, _, _, _, _, _, _, .quotTrunc_s0 r hx hy hp hq =>
        ⟨.quotTrunc r .zero hx hy hp hq, hx, hx.tyWf hSig⟩
    | _, _, _, _, _, _, _, .quotTrunc_s1 r hx hy hp hq =>
        ⟨.quotTrunc r .one hx hy hp hq, hy, hx.tyWf hSig⟩
    | _, _, _, _, _, _, _, .quotTrunc_cong hxeq hyeq hpeq hqeq _ _ =>
        let ⟨hx1, hx2, hQ⟩ := hxeq.presup hSig
        let ⟨hy1, hy2, _⟩ := hyeq.presup hSig
        let ⟨hp1, hp2, _⟩ := hpeq.presup hSig
        let ⟨hq1, hq2, _⟩ := hqeq.presup hSig
        quotTrunc_cong_presup hQ hx1 hx2 hxeq hy1 hy2 hyeq hp1 hp2 hq1 hq2
    | _, _, _, _, _, _, _, .quotRec_quotIn (C := C) hA hR hC hf heq htr ha =>
        let hΓ := hA.ctxWf
        let hfa : HasType S _ _ _ (C.tsubst1 (.quotIn _)) := by
          have h := hf.tsubst1 hΓ ha
          rw [Ty.quotInSub_tsubst1] at h; exact h
        ⟨.quotRec hA hR hC hf heq htr (.quotIn hA hR ha), hfa, hC.tsubst1 hΓ (.quotIn hA hR ha)⟩
    | _, _, _, _, _, _, _, .quotRec_quotEq r hA hR hC hf heq htr ha0 ha1 hrel =>
        let hΓ := hA.ctxWf
        ⟨.quotRec hA hR hC hf heq htr (.quotEq r hA hR ha0 ha1 hrel),
          quotRecEqReduct_hasType r heq ha0 ha1 hrel,
          hC.tsubst1 hΓ (.quotEq r hA hR ha0 ha1 hrel)⟩
    | _, _, _, _, _, _, _, .quotRec_quotTrunc r s hA hR hC hf heq htr hx hy hp hq =>
        let hΓ := hA.ctxWf
        ⟨.quotRec hA hR hC hf heq htr (.quotTrunc r s hx hy hp hq),
          quotRecTruncReduct_hasType r s hA hR hC hf heq htr hx hy hp hq,
          hC.tsubst1 hΓ (.quotTrunc r s hx hy hp hq)⟩
    | _, _, _, _, _, _, _, .quotRec_fhcom hA hR hC hf heq htr ht ha hcap =>
        let hΓ := hA.ctxWf
        let hfh := HasType.fhcom rfl (.quot hA hR) ht ha hcap
        ⟨.quotRec hA hR hC hf heq htr hfh,
          quotRecFhcomReduct_hasType hA hR hC hf heq htr ht ha hcap,
          hC.tsubst1 hΓ hfh⟩
    | _, _, _, _, _, _, _, .quotRec_cong hA hR hC1 hCeq hfeq heq htr hxeq =>
        let ⟨_, hC2⟩ := hCeq.tyWfs hSig
        let ⟨hf1, hf2, _⟩ := hfeq.presup hSig
        let ⟨heq1, heq2, _⟩ := heq.presup hSig
        let ⟨htr1, htr2, _⟩ := htr.presup hSig
        let ⟨hx1, hx2, _⟩ := hxeq.presup hSig
        quotRec_cong_presup hA hR hC1 hC2 hCeq hf1 hf2 hfeq heq1 heq2 htr1 htr2 hx1 hx2 hxeq
    | _, _, _, _, _, _, _, .coeQuot_refl hrr' hA hR hb =>
        let hQeq := TyEq.quot (hA.dsubst1 _) (hA.dsubst1_cong hrr') (hR.dsubst1_cong_snoc2 hrr')
        ⟨.coeQuot hA hR hb, .conv hb hQeq, .quot (hA.dsubst1 _) (hR.dsubst1_snoc2 _)⟩
    | _, _, _, _, _, _, _, .coeQuot_quotIn hA hR ha =>
        let hcoe : HasType S _ _ (Tm.coe _ _ _ _) _ :=
          .com hA (.abort (.head _ _) (hA.faceCons _)) ha
            (.absurd (.head _ _) (.abort (.head _ _) ((hA.dsubst1 _).faceCons _)) (ha.faceCons _))
        ⟨.coeQuot hA hR (.quotIn (hA.dsubst1 _) (hR.dsubst1_snoc2 _) ha),
          .quotIn (hA.dsubst1 _) (hR.dsubst1_snoc2 _) hcoe,
          .quot (hA.dsubst1 _) (hR.dsubst1_snoc2 _)⟩
    | _, _, _, _, _, _, _, .coeQuot_quotEq hA hR ha0 ha1 hrel =>
        ⟨.coeQuot hA hR (.quotEq _ (hA.dsubst1 _) (hR.dsubst1_snoc2 _) ha0 ha1 hrel),
          coeQuotEqReduct_hasType hA hR ha0 ha1 hrel,
          .quot (hA.dsubst1 _) (hR.dsubst1_snoc2 _)⟩
    | _, _, _, _, _, _, _, .coeQuot_quotTrunc hA hR hx hy hp hq =>
        ⟨.coeQuot hA hR (.quotTrunc _ _ hx hy hp hq),
          coeQuotTruncReduct_hasType hA hR hx hy hp hq,
          .quot (hA.dsubst1 _) (hR.dsubst1_snoc2 _)⟩
    | _, _, _, _, _, _, _, .coeQuot_fhcom hA hR hv hc hcap =>
        ⟨.coeQuot hA hR (.fhcom rfl (.quot (hA.dsubst1 _) (hR.dsubst1_snoc2 _)) hv hc hcap),
          coeQuotFhcomReduct_hasType hA hR hv hc hcap,
          .quot (hA.dsubst1 _) (hR.dsubst1_snoc2 _)⟩
    | _, _, _, _, _, _, _, .coeQuot_cong hA1 hAeq hReq hr hr' hb =>
        let ⟨_, hA2⟩ := hAeq.tyWfs hSig
        let ⟨hR1, hR2⟩ := hReq.tyWfs hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        coeQuot_cong_presup hA1 hA2 hAeq hR1 hR2 hReq hr hr' hb1 hb2
    | _, _, _, _, _, _, _, .com_quot hA hR hu hb hcap =>
        ⟨.com (.quot hA hR) hu hb hcap, comQuotReduct_hasType hA hR hu hb hcap,
          .quot (hA.dsubst1 _) (hR.dsubst1_snoc2 _)⟩
    | _, _, _, _, _, _, _, .lift_cQuot ha hr =>
        let hΓ := ha.ctxWf
        let hr' := hr.ctxConv (.snoc (.snoc hΓ (.el (.lift ha))) ((TyWf.el (.lift ha)).tshift hΓ (.el (.lift ha))))
          (ctxEq_snoc2_same hΓ (.el (.lift ha)) (.el_lift ha))
        ⟨.lift (.cQuot ha hr),
          .conv (.cQuot (.lift ha) (.lift hr')) (.u_cong hΓ (Lvl.Eqv.succ_lmax _ _).symm),
          .u _ hΓ⟩
    | _, _, _, _, _, _, _, .cQuot_cong ha1 ha hr =>
        let ⟨_, ha2, _⟩ := ha.presup hSig
        let ⟨hr1, hr2, _⟩ := hr.presup hSig
        let hΓ := ha1.ctxWf
        let hr2' := hr2.ctxConv (.snoc (.snoc hΓ (.el ha2)) ((TyWf.el ha2).tshift hΓ (.el ha2)))
          (ctxEq_snoc2_same hΓ (.el ha2) (TyEq.el_cong ha).sym)
        ⟨.cQuot ha1 hr1, .cQuot ha2 hr2', .u _ hΓ⟩
    | _, _, _, _, _, _, _, .pushout_inj_f h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        let ⟨hA1, _, hC1, hf1, _⟩ := h1.inv_pushout
        let ⟨_, _, _, hf2, _⟩ := h2.inv_pushout
        let hΓ := hA1.ctxWf
        let hpi := TyEq.pi hC1 (.pushout_inj_C h) ((TyEq.pushout_inj_A h).tshift hΓ hC1)
        ⟨hf1, .conv hf2 hpi.sym, .pi hC1 (hC1.tshift hΓ hA1)⟩
    | _, _, _, _, _, _, _, .pushout_inj_g h =>
        let ⟨h1, h2⟩ := h.tyWfs hSig
        let ⟨_, hB1, hC1, _, hg1⟩ := h1.inv_pushout
        let ⟨_, _, _, _, hg2⟩ := h2.inv_pushout
        let hΓ := hB1.ctxWf
        let hpi := TyEq.pi hC1 (.pushout_inj_C h) ((TyEq.pushout_inj_B h).tshift hΓ hC1)
        ⟨hg1, .conv hg2 hpi.sym, .pi hC1 (hC1.tshift hΓ hB1)⟩
    | _, _, _, _, _, _, _, .inlP_cong hA hB hC hf hg ha =>
        let ⟨ha1, ha2, _⟩ := ha.presup hSig
        ⟨.inlP hA hB hC hf hg ha1, .inlP hA hB hC hf hg ha2, .pushout hA hB hC hf hg⟩
    | _, _, _, _, _, _, _, .inrP_cong hA hB hC hf hg hb =>
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        ⟨.inrP hA hB hC hf hg hb1, .inrP hA hB hC hf hg hb2, .pushout hA hB hC hf hg⟩
    | _, _, _, _, _, _, _, .glueP_zero hA hB hC hf hg hc =>
        let hfc : HasType S _ _ (.app _ _) _ := by
          have h := HasType.app hf hc; rw [ty_tshift_tsubst1] at h; exact h
        ⟨.glueP .zero hA hB hC hf hg hc, .inlP hA hB hC hf hg hfc, .pushout hA hB hC hf hg⟩
    | _, _, _, _, _, _, _, .glueP_one hA hB hC hf hg hc =>
        let hgc : HasType S _ _ (.app _ _) _ := by
          have h := HasType.app hg hc; rw [ty_tshift_tsubst1] at h; exact h
        ⟨.glueP .one hA hB hC hf hg hc, .inrP hA hB hC hf hg hgc, .pushout hA hB hC hf hg⟩
    | _, _, _, _, _, _, _, .glueP_cong hA hB hC hfeq hgeq hceq _ =>
        let ⟨hf1, hf2, _⟩ := hfeq.presup hSig
        let ⟨hg1, hg2, _⟩ := hgeq.presup hSig
        let ⟨hc1, hc2, _⟩ := hceq.presup hSig
        glueP_cong_presup hA hB hC hf1 hf2 hfeq hg1 hg2 hgeq hc1 hc2
    | _, _, _, _, _, _, _, .pushoutRec_inlP (M := M) hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ha =>
        let hΓ := hA.ctxWf
        let hfla : HasType S _ _ _ (M.tsubst1 (.inlP _)) := by
          have h := hfl.tsubst1 hΓ ha
          rw [ty_tsubst_inlPSub_tsubst1] at h; exact h
        ⟨.pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 (.inlP hA hB hC hf hg ha),
          hfla, hM.tsubst1 hΓ (.inlP hA hB hC hf hg ha)⟩
    | _, _, _, _, _, _, _, .pushoutRec_inrP (M := M) hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hb =>
        let hΓ := hA.ctxWf
        let hfrb : HasType S _ _ _ (M.tsubst1 (.inrP _)) := by
          have h := hfr.tsubst1 hΓ hb
          rw [ty_tsubst_inrPSub_tsubst1] at h; exact h
        ⟨.pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 (.inrP hA hB hC hf hg hb),
          hfrb, hM.tsubst1 hΓ (.inrP hA hB hC hf hg hb)⟩
    | _, _, _, _, _, _, _, .pushoutRec_glueP (M := M) r hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hc =>
        let hΓ := hA.ctxWf
        let hfgc : HasType S _ _ _ (M.tsubst1 (.glueP _ _ _ r)) := by
          have h := (hfg.dsubst1 r).tsubst1 hΓ hc
          rw [ty_tsubst_gluePSub_dsubst1_tsubst1] at h; exact h
        ⟨.pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 (.glueP r hA hB hC hf hg hc),
          hfgc, hM.tsubst1 hΓ (.glueP r hA hB hC hf hg hc)⟩
    | _, _, _, _, _, _, _, .pushoutRec_fhcom hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ht ha hcap =>
        let hΓ := hA.ctxWf
        let hfh := HasType.fhcom rfl (.pushout hA hB hC hf hg) ht ha hcap
        ⟨.pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hfh,
          pushoutRecFhcomReduct_hasType hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ht ha hcap,
          hM.tsubst1 hΓ hfh⟩
    | _, _, _, _, _, _, _, .pushoutRec_cong hA hB hC hf hg hM1 hMeq hfleq hfreq hfgeq hfg0 hfg1 hxeq =>
        let ⟨_, hM2⟩ := hMeq.tyWfs hSig
        let ⟨hfl1, hfl2, _⟩ := hfleq.presup hSig
        let ⟨hfr1, hfr2, _⟩ := hfreq.presup hSig
        let ⟨hfg1_t, hfg2_t, _⟩ := hfgeq.presup hSig
        let ⟨hx1, hx2, _⟩ := hxeq.presup hSig
        pushoutRec_cong_presup hA hB hC hf hg hM1 hM2 hMeq hfl1 hfl2 hfleq hfr1 hfr2 hfreq
          hfg1_t hfg2_t hfgeq hfg0 hfg1 hx1 hx2 hxeq
    | _, _, _, _, _, _, _, .coePushout_refl hrr' hA hB hC hf hg hb =>
        let hPeq := TyEq.pushout (hA.dsubst1_cong hrr') (hB.dsubst1_cong hrr') (hC.dsubst1_cong hrr')
          (hasType_pi_dsubst1_cong hf hrr') (hasType_pi_dsubst1_cong hg hrr')
        ⟨.coePushout hA hB hC hf hg hb, .conv hb hPeq,
          .pushout (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
            (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg)⟩
    | _, _, _, _, _, _, _, .coePushout_inlP hA hB hC hf hg ha =>
        let hcoe := HasType.com hA (.abort (.head _ _) (hA.faceCons _)) ha
          (.absurd (.head _ _) (.abort (.head _ _) ((hA.dsubst1 _).faceCons _)) (ha.faceCons _))
        ⟨.coePushout hA hB hC hf hg (.inlP (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
            (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg) ha),
          .inlP (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
            (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg) hcoe,
          .pushout (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
            (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg)⟩
    | _, _, _, _, _, _, _, .coePushout_inrP hA hB hC hf hg hb =>
        let hcoe := HasType.com hB (.abort (.head _ _) (hB.faceCons _)) hb
          (.absurd (.head _ _) (.abort (.head _ _) ((hB.dsubst1 _).faceCons _)) (hb.faceCons _))
        ⟨.coePushout hA hB hC hf hg (.inrP (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
            (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg) hb),
          .inrP (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
            (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg) hcoe,
          .pushout (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
            (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg)⟩
    | _, _, _, _, _, _, _, .coePushout_glueP hA hB hC hf hg hc =>
        ⟨.coePushout hA hB hC hf hg (.glueP _ (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
            (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg) hc),
          coePushoutGlueReduct_hasType hA hB hC hf hg hc,
          .pushout (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
            (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg)⟩
    | _, _, _, _, _, _, _, .coePushout_fhcom hA hB hC hf hg hv hc hcap =>
        ⟨.coePushout hA hB hC hf hg (.fhcom rfl (.pushout (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
            (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg)) hv hc hcap),
          coePushoutFhcomReduct_hasType hA hB hC hf hg hv hc hcap,
          .pushout (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
            (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg)⟩
    | _, _, _, _, _, _, _, .coePushout_cong hAeq hBeq hCeq hfeq hgeq hr hr' hb =>
        let ⟨hA1, hA2⟩ := hAeq.tyWfs hSig
        let ⟨hB1, hB2⟩ := hBeq.tyWfs hSig
        let ⟨hC1, hC2⟩ := hCeq.tyWfs hSig
        let ⟨hf1, hf2, _⟩ := hfeq.presup hSig
        let ⟨hg1, hg2, _⟩ := hgeq.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        coePushout_cong_presup hA1 hA2 hAeq hB1 hB2 hBeq hC1 hC2 hCeq hf1 hf2 hfeq hg1 hg2 hgeq hr hr' hb1 hb2
    | _, _, _, _, _, _, _, .com_pushout hA hB hC hf hg hu hb hcap =>
        ⟨.com (.pushout hA hB hC hf hg) hu hb hcap,
          comPushoutReduct_hasType hA hB hC hf hg hu hb hcap,
          .pushout (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
            (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg)⟩
    | _, _, _, _, _, _, _, .lift_cPushout ha hb hc hf hg =>
        let hΓ := ha.ctxWf
        let hpiA := TyEq.pi (.el hc) (TyEq.el_lift hc).sym ((TyEq.el_lift ha).sym.tshift hΓ (.el hc))
        let hpiB := TyEq.pi (.el hc) (TyEq.el_lift hc).sym ((TyEq.el_lift hb).sym.tshift hΓ (.el hc))
        let hLvl := (Lvl.Eqv.trans (Lvl.Eqv.succ_lmax _ _)
          (Lvl.Eqv.lmax_cong (.refl _) (Lvl.Eqv.succ_lmax _ _))).symm
        ⟨.lift (.cPushout ha hb hc hf hg),
          .conv (.cPushout (.lift ha) (.lift hb) (.lift hc) (.conv hf hpiA) (.conv hg hpiB))
            (.u_cong hΓ hLvl),
          .u _ hΓ⟩
    | _, _, _, _, _, _, _, .cPushout_cong ha hb hc hf hg =>
        let ⟨ha1, ha2, _⟩ := ha.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        let ⟨hc1, hc2, _⟩ := hc.presup hSig
        let ⟨hf1, hf2, _⟩ := hf.presup hSig
        let ⟨hg1, hg2, _⟩ := hg.presup hSig
        let hΓ := ha1.ctxWf
        let hpiA := TyEq.pi (.el hc1) (.el_cong hc) ((TyEq.el_cong ha).tshift hΓ (.el hc1))
        let hpiB := TyEq.pi (.el hc1) (.el_cong hc) ((TyEq.el_cong hb).tshift hΓ (.el hc1))
        ⟨.cPushout ha1 hb1 hc1 hf1 hg1,
          .cPushout ha2 hb2 hc2 (.conv hf2 hpiA) (.conv hg2 hpiB),
          .u _ hΓ⟩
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

theorem TyEq.quot_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {R1 R2 : Ty d (n + 2)} (h : TyEq S Φ Γ (.quot A1 R1) (.quot A2 R2)) :
    TyEq S Φ Γ A1 A2 ∧ TyEq S Φ (.snoc (.snoc Γ A1) A1.tshift) R1 R2 := by
  have hA1 : TyWf S Φ Γ A1 := (h.tyWfs hSig).1.inv_quot.1
  have hΓ := hA1.ctxWf
  have hA1s : TyWf S Φ (.snoc Γ A1) A1.tshift := hA1.tshift hΓ hA1
  let Γ2 : Ctx d (n + 2) := .snoc (.snoc Γ A1) A1.tshift
  have hΓ2 : CtxWf S Φ Γ2 := .snoc (.snoc hΓ hA1) hA1s
  have hSh : TyEq S Φ Γ2 (.quot (A1.tren TRen.shift2) (R1.tren (TRen.lift2 TRen.shift2)))
      (.quot (A2.tren TRen.shift2) (R2.tren (TRen.lift2 TRen.shift2))) :=
    h.tren hΓ2 (fun j => by
      change (Γ.lookup j).tren TRen.shift2 = Γ2.lookup j.succ.succ
      simp only [Γ2, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl)
  have hv1 : HasType S Φ Γ2 (.var 1) (A1.tren TRen.shift2) := by
    have hlk : Γ2.lookup 1 = A1.tren TRen.shift2 := by
      have hf1 : (1 : Fin (n + 2)) = Fin.succ 0 := rfl
      rw [hf1]; simp only [Γ2, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl
    rw [← hlk]; exact HasType.var hΓ2 1
  have hv0 : HasType S Φ Γ2 (.var 0) (A1.tren TRen.shift2) := by
    have hlk : Γ2.lookup 0 = A1.tren TRen.shift2 := by
      simp only [Γ2, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl
    rw [← hlk]; exact HasType.var hΓ2 0
  have hInst := TyEq.quot_inj_R hSh hv1 hv0
  have hcancel : ∀ (R : Ty d (n + 2)), (R.tren (TRen.lift2 TRen.shift2)).tsubst2 (.var 1) (.var 0) = R := fun R => by
    rw [Ty.tsubst2, Ty.tsubst_tren]
    have heq : (fun z : Fin (n + 2) => TSub.pair2 (d := d) (.var 1) (.var 0) (TRen.lift2 TRen.shift2 z)) = TSub.id := by
      funext z; refine Fin.cases rfl (fun z1 => Fin.cases rfl (fun _ => rfl) z1) z
    rw [heq, Ty.tsubst_id]
  rw [hcancel R1, hcancel R2] at hInst
  exact ⟨.quot_inj_A h, hInst⟩

/-! ## 6. Term Typing Inversion & Derived Rules (`com_unit`, `succ_inj`, `inl_inj`, `inr_inj`) -/

private def HasTypeHead (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) : Tm d n → Ty d n → Prop
  | .var x, T => TyEq S Φ Γ (Γ.lookup x) T
  | .const c ls, T => ∃ decl, S.lookup c = some decl ∧ ls.length = decl.levelParams ∧ TyEq S Φ Γ (decl.ty.lsubst ls).closedShift T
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
  | .natLit _, T => TyEq S Φ Γ .nat T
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
  | .cU l j, T => Lvl.Lt j l ∧ TyEq S Φ Γ (.u l) T
  | .cSum a b, T => ∃ l1 l2, HasType S Φ Γ a (.u l1) ∧ HasType S Φ Γ b (.u l2) ∧ TyEq S Φ Γ (.u (.lmax l1 l2)) T
  | .cPi a b, T => ∃ l1 l2, HasType S Φ Γ a (.u l1) ∧ HasType S Φ (.snoc Γ (.el a)) b (.u l2) ∧ TyEq S Φ Γ (.u (.lmax l1 l2)) T
  | .cSigma a b, T => ∃ l1 l2, HasType S Φ Γ a (.u l1) ∧ HasType S Φ (.snoc Γ (.el a)) b (.u l2) ∧ TyEq S Φ Γ (.u (.lmax l1 l2)) T
  | .cPathP a a0 a1, T =>
      ∃ l, HasType S Φ.dshift Γ.dshift a (.u l) ∧
        HasType S Φ Γ a0 (.el (a.dsubst1 .zero)) ∧
        HasType S Φ Γ a1 (.el (a.dsubst1 .one)) ∧
        TyEq S Φ Γ (.u l) T
  | .cGlue φ t e b, T =>
      ∃ l, HasType S (φ :: Φ) Γ t (.u l) ∧ HasType S Φ Γ b (.u l) ∧
        HasType S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) ∧ TyEq S Φ Γ (.u l) T
  | .lift a, T => ∃ l, HasType S Φ Γ a (.u l) ∧ TyEq S Φ Γ (.u (.succ l)) T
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
  | .idIn φ p, T =>
      ∃ A a0 a1, TyWf S Φ Γ A ∧ HasType S Φ Γ a0 A ∧ HasType S Φ Γ a1 A ∧
        HasType S Φ Γ p (.pathP A.dshift a0 a1) ∧
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) a0.dshift A.dshift ∧
        TyEq S Φ Γ (.id A a0 a1) T
  | .idRec A a0 C dTerm e, T =>
      ∃ a1, TyWf S Φ Γ A ∧ HasType S Φ Γ a0 A ∧
        TyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C ∧
        HasType S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)) ∧
        HasType S Φ Γ e (.id A a0 a1) ∧
        TyEq S Φ Γ (C.tsubst2 a1 e) T
  | .coeId A a0 a1 r r' b, T =>
      TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ.dshift Γ.dshift a0 A ∧
      HasType S Φ.dshift Γ.dshift a1 A ∧
      HasType S Φ Γ b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) ∧
      TyEq S Φ Γ (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) T
  | .cId a a0 a1, T =>
      ∃ l, HasType S Φ Γ a (.u l) ∧ HasType S Φ Γ a0 (.el a) ∧ HasType S Φ Γ a1 (.el a) ∧
        TyEq S Φ Γ (.u l) T
  | .quotIn a, T =>
      ∃ A R, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R ∧
        HasType S Φ Γ a A ∧ TyEq S Φ Γ (.quot A R) T
  | .quotEq a0 a1 rel _, T =>
      ∃ A R, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R ∧
        HasType S Φ Γ a0 A ∧ HasType S Φ Γ a1 A ∧ HasType S Φ Γ rel (R.tsubst2 a0 a1) ∧
        TyEq S Φ Γ (.quot A R) T
  | .quotTrunc x y p q _ _, T =>
      ∃ A R, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R ∧
        HasType S Φ Γ x (.quot A R) ∧ HasType S Φ Γ y (.quot A R) ∧
        HasType S Φ Γ p (.pathP (Ty.quot A R).dshift x y) ∧
        HasType S Φ Γ q (.pathP (Ty.quot A R).dshift x y) ∧
        TyEq S Φ Γ (.quot A R) T
  | .quotRec C f eq tr x, T =>
      ∃ A R, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R ∧
        TyWf S Φ (.snoc Γ (.quot A R)) C ∧
        HasType S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub) ∧
        HasType S Φ Γ eq (quotEqTy A R C f) ∧
        HasType S Φ Γ tr (quotSetTy A R C) ∧
        HasType S Φ Γ x (.quot A R) ∧ TyEq S Φ Γ (C.tsubst1 x) T
  | .coeQuot A R r r' b, T =>
      TyWf S Φ.dshift Γ.dshift A ∧
      TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R ∧
      HasType S Φ Γ b (.quot (A.dsubst1 r) (R.dsubst1 r)) ∧
      TyEq S Φ Γ (.quot (A.dsubst1 r') (R.dsubst1 r')) T
  | .cQuot a r, T =>
      ∃ l1 l2, HasType S Φ Γ a (.u l1) ∧
        HasType S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) r (.u l2) ∧
        TyEq S Φ Γ (.u (.lmax l1 l2)) T
  | .inlP a, T =>
      ∃ A B C f g, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ Γ C ∧
        HasType S Φ Γ f (.pi C A.tshift) ∧ HasType S Φ Γ g (.pi C B.tshift) ∧
        HasType S Φ Γ a A ∧ TyEq S Φ Γ (.pushout A B C f g) T
  | .inrP b, T =>
      ∃ A B C f g, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ Γ C ∧
        HasType S Φ Γ f (.pi C A.tshift) ∧ HasType S Φ Γ g (.pi C B.tshift) ∧
        HasType S Φ Γ b B ∧ TyEq S Φ Γ (.pushout A B C f g) T
  | .glueP f g c _, T =>
      ∃ A B C, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ Γ C ∧
        HasType S Φ Γ f (.pi C A.tshift) ∧ HasType S Φ Γ g (.pi C B.tshift) ∧
        HasType S Φ Γ c C ∧ TyEq S Φ Γ (.pushout A B C f g) T
  | .pushoutRec M fl fr fg x, T =>
      ∃ A B C f g, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ Γ C ∧
        HasType S Φ Γ f (.pi C A.tshift) ∧ HasType S Φ Γ g (.pi C B.tshift) ∧
        TyWf S Φ (.snoc Γ (.pushout A B C f g)) M ∧
        HasType S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub) ∧
        HasType S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub) ∧
        HasType S Φ.dshift (.snoc Γ.dshift C.dshift) fg (M.dshift.tsubst (TSub.gluePSub f g)) ∧
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
          ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) ∧
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
          ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) ∧
        HasType S Φ Γ x (.pushout A B C f g) ∧ TyEq S Φ Γ (M.tsubst1 x) T
  | .coePushout A B C f g r r' b, T =>
      TyWf S Φ.dshift Γ.dshift A ∧
      TyWf S Φ.dshift Γ.dshift B ∧
      TyWf S Φ.dshift Γ.dshift C ∧
      HasType S Φ.dshift Γ.dshift f (.pi C A.tshift) ∧
      HasType S Φ.dshift Γ.dshift g (.pi C B.tshift) ∧
      HasType S Φ Γ b (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) ∧
      TyEq S Φ Γ (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) T
  | .coeHit _ _ _ _, _ => False
  | .cPushout a b c f g, T =>
      ∃ l1 l2 l3, HasType S Φ Γ a (.u l1) ∧ HasType S Φ Γ b (.u l2) ∧ HasType S Φ Γ c (.u l3) ∧
        HasType S Φ Γ f (.pi (.el c) (Ty.el a).tshift) ∧
        HasType S Φ Γ g (.pi (.el c) (Ty.el b).tshift) ∧
        TyEq S Φ Γ (.u (.lmax l1 (.lmax l2 l3))) T

private theorem hasTypeHead_conv {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {T1 T2 : Ty d n} : ∀ {t : Tm d n}, HasTypeHead S Φ Γ t T1 → TyEq S Φ Γ T1 T2 →
    HasTypeHead S Φ Γ t T2
  | .var _, h, hT => .trans h hT
  | .const _ _, h, hT => let ⟨decl, hl, hlen, heq⟩ := h; ⟨decl, hl, hlen, .trans heq hT⟩
  | .emptyRec _ _, h, hT => ⟨h.1, h.2.1, .trans h.2.2 hT⟩
  | .tt, h, hT => .trans h hT
  | .true, h, hT => .trans h hT
  | .false, h, hT => .trans h hT
  | .boolRec _ _ _ _, h, hT => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .trans h.2.2.2.2 hT⟩
  | .zero, h, hT => .trans h hT
  | .natLit _, h, hT => .trans h hT
  | .succ _, h, hT => ⟨h.1, .trans h.2 hT⟩
  | .natRec _ _ _ _, h, hT => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .trans h.2.2.2.2 hT⟩
  | .inl _, h, hT => let ⟨A, B, hA, hB, ht, heq⟩ := h; ⟨A, B, hA, hB, ht, .trans heq hT⟩
  | .inr _, h, hT => let ⟨A, B, hA, hB, hu, heq⟩ := h; ⟨A, B, hA, hB, hu, .trans heq hT⟩
  | .sumRec _ _ _ _, h, hT =>
      let ⟨A, B, hA, hB, hC, hu, hv, ht, heq⟩ := h
      ⟨A, B, hA, hB, hC, hu, hv, ht, .trans heq hT⟩
  | .lam _ _, h, hT => let ⟨B, hA, ht, heq⟩ := h; ⟨B, hA, ht, .trans heq hT⟩
  | .app _ _, h, hT => let ⟨A, B, hf, hu, heq⟩ := h; ⟨A, B, hf, hu, .trans heq hT⟩
  | .pair _ _, h, hT => let ⟨A, B, hA, hB, ht, hu, heq⟩ := h; ⟨A, B, hA, hB, ht, hu, .trans heq hT⟩
  | .fst _, h, hT => let ⟨A, B, hp, heq⟩ := h; ⟨A, B, hp, .trans heq hT⟩
  | .snd _, h, hT => let ⟨A, B, hp, heq⟩ := h; ⟨A, B, hp, .trans heq hT⟩
  | .plam _, h, hT =>
      let ⟨A, a0, a1, hA, ht, h0, h1, heq⟩ := h
      ⟨A, a0, a1, hA, ht, h0, h1, .trans heq hT⟩
  | .papp _ _, h, hT => let ⟨A, a0, a1, hp, heq⟩ := h; ⟨A, a0, a1, hp, .trans heq hT⟩
  | .abort, h, hT => ⟨h.1, (hT.tyWfs hSig).2⟩
  | .split _ _ _ _, h, hT =>
      ⟨h.1, (hT.tyWfs hSig).2, .conv h.2.2.1 (hT.faceCons _),
        .conv h.2.2.2.1 (hT.faceCons _), .conv h.2.2.2.2 ((hT.faceCons _).faceCons _)⟩
  | .com _ _ _ _ _ _, h, hT => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .trans h.2.2.2.2 hT⟩
  | .fhcom _ _ _ _ _ _, h, hT => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, .trans h.2.2.2.2.2 hT⟩
  | .ann _ _, h, hT => ⟨h.1, h.2.1, .trans h.2.2 hT⟩
  | .cEmpty _, h, hT => .trans h hT
  | .cUnit _, h, hT => .trans h hT
  | .cBool _, h, hT => .trans h hT
  | .cNat _, h, hT => .trans h hT
  | .cU _ _, h, hT => ⟨h.1, .trans h.2 hT⟩
  | .cSum _ _, h, hT => let ⟨l1, l2, ha, hb, heq⟩ := h; ⟨l1, l2, ha, hb, .trans heq hT⟩
  | .cPi _ _, h, hT => let ⟨l1, l2, ha, hb, heq⟩ := h; ⟨l1, l2, ha, hb, .trans heq hT⟩
  | .cSigma _ _, h, hT => let ⟨l1, l2, ha, hb, heq⟩ := h; ⟨l1, l2, ha, hb, .trans heq hT⟩
  | .cPathP _ _ _, h, hT => let ⟨l, ha, h0, h1, heq⟩ := h; ⟨l, ha, h0, h1, .trans heq hT⟩
  | .cGlue _ _ _ _, h, hT => let ⟨l, ht, hb, he, heq⟩ := h; ⟨l, ht, hb, he, .trans heq hT⟩
  | .lift _, h, hT => let ⟨l, ha, heq⟩ := h; ⟨l, ha, .trans heq hT⟩
  | .glueTm _ _ _ _ _ _, h, hT =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, .trans h.2.2.2.2.2.2 hT⟩
  | .unglue _ _ _ _, h, hT =>
      let ⟨U, hU, hB, he, hg, heq⟩ := h; ⟨U, hU, hB, he, hg, .trans heq hT⟩
  | .nil, h, hT => let ⟨A, hA, heq⟩ := h; ⟨A, hA, .trans heq hT⟩
  | .cons _ _, h, hT => let ⟨A, hA, hh, ht, heq⟩ := h; ⟨A, hA, hh, ht, .trans heq hT⟩
  | .listRec _ _ _ _, h, hT =>
      let ⟨A, hA, hC, hz, hc, hxs, heq⟩ := h; ⟨A, hA, hC, hz, hc, hxs, .trans heq hT⟩
  | .cList _, h, hT => let ⟨l, ha, heq⟩ := h; ⟨l, ha, .trans heq hT⟩
  | .base, h, hT => .trans h hT
  | .loop _, h, hT => .trans h hT
  | .s1Rec _ _ _ _, h, hT => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, .trans h.2.2.2.2.2.2 hT⟩
  | .cS1 _, h, hT => .trans h hT
  | .north, h, hT => let ⟨A, hA, heq⟩ := h; ⟨A, hA, .trans heq hT⟩
  | .south, h, hT => let ⟨A, hA, heq⟩ := h; ⟨A, hA, .trans heq hT⟩
  | .merid _ _, h, hT => let ⟨A, hA, ha, heq⟩ := h; ⟨A, hA, ha, .trans heq hT⟩
  | .suspRec _ _ _ _ _, h, hT =>
      let ⟨A, hA, hC, hn, hs, hm, hm0, hm1, hx, heq⟩ := h
      ⟨A, hA, hC, hn, hs, hm, hm0, hm1, hx, .trans heq hT⟩
  | .cSusp _, h, hT => let ⟨l, ha, heq⟩ := h; ⟨l, ha, .trans heq hT⟩
  | .inTrunc _, h, hT => let ⟨A, hA, ha, heq⟩ := h; ⟨A, hA, ha, .trans heq hT⟩
  | .squash _ _ _, h, hT => let ⟨A, hA, hx, hy, heq⟩ := h; ⟨A, hA, hx, hy, .trans heq hT⟩
  | .truncRec _ _ _ _, h, hT =>
      let ⟨A, hA, hC, hf, hsq, hx, heq⟩ := h
      ⟨A, hA, hC, hf, hsq, hx, .trans heq hT⟩
  | .cTrunc _, h, hT => let ⟨l, ha, heq⟩ := h; ⟨l, ha, .trans heq hT⟩
  | .idIn _ _, h, hT =>
      let ⟨A, a0, a1, hA, h0, h1, hp, hc, heq⟩ := h
      ⟨A, a0, a1, hA, h0, h1, hp, hc, .trans heq hT⟩
  | .idRec _ _ _ _ _, h, hT =>
      let ⟨a1, hA, h0, hC, hd, he, heq⟩ := h
      ⟨a1, hA, h0, hC, hd, he, .trans heq hT⟩
  | .cId _ _ _, h, hT => let ⟨l, ha, h0, h1, heq⟩ := h; ⟨l, ha, h0, h1, .trans heq hT⟩
  | .quotIn _, h, hT => let ⟨A, R, hA, hR, ha, heq⟩ := h; ⟨A, R, hA, hR, ha, .trans heq hT⟩
  | .quotEq _ _ _ _, h, hT =>
      let ⟨A, R, hA, hR, ha0, ha1, hrel, heq⟩ := h
      ⟨A, R, hA, hR, ha0, ha1, hrel, .trans heq hT⟩
  | .quotTrunc _ _ _ _ _ _, h, hT =>
      let ⟨A, R, hA, hR, hx, hy, hp, hq, heq⟩ := h
      ⟨A, R, hA, hR, hx, hy, hp, hq, .trans heq hT⟩
  | .quotRec _ _ _ _ _, h, hT =>
      let ⟨A, R, hA, hR, hC, hf, heq, htr, hx, hty⟩ := h
      ⟨A, R, hA, hR, hC, hf, heq, htr, hx, .trans hty hT⟩
  | .cQuot _ _, h, hT => let ⟨l1, l2, ha, hr, heq⟩ := h; ⟨l1, l2, ha, hr, .trans heq hT⟩
  | .inlP _, h, hT =>
      let ⟨A, B, C, f, g, hA, hB, hC, hf, hg, ha, heq⟩ := h
      ⟨A, B, C, f, g, hA, hB, hC, hf, hg, ha, .trans heq hT⟩
  | .inrP _, h, hT =>
      let ⟨A, B, C, f, g, hA, hB, hC, hf, hg, hb, heq⟩ := h
      ⟨A, B, C, f, g, hA, hB, hC, hf, hg, hb, .trans heq hT⟩
  | .glueP _ _ _ _, h, hT =>
      let ⟨A, B, C, hA, hB, hC, hf, hg, hc, heq⟩ := h
      ⟨A, B, C, hA, hB, hC, hf, hg, hc, .trans heq hT⟩
  | .pushoutRec _ _ _ _ _, h, hT =>
      let ⟨A, B, C, f, g, hA, hB, hC, hf, hg, hM, hfl, hfr, hfg, hfg0, hfg1, hx, heq⟩ := h
      ⟨A, B, C, f, g, hA, hB, hC, hf, hg, hM, hfl, hfr, hfg, hfg0, hfg1, hx, .trans heq hT⟩
  | .coeHit A _ _ _, h, hT => match A, h with
      | .unOp .susp _, h => ⟨h.1, h.2.1, .trans h.2.2 hT⟩
      | .unOp .trunc _, h => ⟨h.1, h.2.1, .trans h.2.2 hT⟩
      | .unOp .list _, h => False.elim h
      | .id _ _ _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .trans h.2.2.2.2 hT⟩
      | .quot _ _, h => ⟨h.1, h.2.1, h.2.2.1, .trans h.2.2.2 hT⟩
      | .pushout _ _ _ _ _, h =>
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, .trans h.2.2.2.2.2.2 hT⟩
      | .leaf _, h | .sum _ _, h | .binder _ _ _, h | .pathP _ _ _, h | .el _, h | .glue _ _ _ _, h =>
          False.elim h
  | .cPushout _ _ _ _ _, h, hT =>
      let ⟨l1, l2, l3, ha, hb, hc, hf, hg, heq⟩ := h
      ⟨l1, l2, l3, ha, hb, hc, hf, hg, .trans heq hT⟩

private theorem HasType.toHead {S : Sig} (hSig : SigWf S) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {T : Ty d n},
      HasType S Φ Γ t T → HasTypeHead S Φ Γ t T
  | _, _, _, _, _, _, .var hΓ x => .refl (hΓ.lookup_tyWf x)
  | _, _, _, _, _, _, .const (ls := ls) hΓ hc hlen => ⟨_, hc, hlen, .refl (((hSig.lookup_tyWf hc).lsubst ls).closedShift hΓ)⟩
  | _, _, _, _, _, _, .emptyRec hC ht => ⟨hC, ht, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | _, _, _, _, _, _, .tt hΓ => .refl (.unit hΓ)
  | _, _, _, _, _, _, .true hΓ => .refl (.bool hΓ)
  | _, _, _, _, _, _, .false hΓ => .refl (.bool hΓ)
  | _, _, _, _, _, _, .boolRec hC ht h0 h1 => ⟨hC, ht, h0, h1, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | _, _, _, _, _, _, .zero hΓ => .refl (.nat hΓ)
  | _, _, _, _, _, _, .natLit _ hΓ => .refl (.nat hΓ)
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
  | _, _, _, _, _, _, .cSum ha hb => ⟨_, _, ha, hb, .refl (.u _ ha.ctxWf)⟩
  | _, _, _, _, _, _, .cPi ha hb => ⟨_, _, ha, hb, .refl (.u _ ha.ctxWf)⟩
  | _, _, _, _, _, _, .cSigma ha hb => ⟨_, _, ha, hb, .refl (.u _ ha.ctxWf)⟩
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
  | _, _, _, _, _, _, .idIn hA h0 h1 hp hc => ⟨_, _, _, hA, h0, h1, hp, hc, .refl (.id hA h0 h1)⟩
  | _, _, _, _, _, _, .idRec hA h0 hC hd he =>
      let ⟨_, _, h1⟩ := (he.tyWf hSig).inv_id
      ⟨_, hA, h0, hC, hd, he, .refl (hC.tsubst2 hA.ctxWf h1 (by rw [ty_id_motive_tsubst1]; exact he))⟩
  | _, _, _, _, _, _, .coeId hA h0 h1 hb =>
      ⟨hA, h0, h1, hb, .refl (.id (hA.dsubst1 _) (h0.dsubst1 _) (h1.dsubst1 _))⟩
  | _, _, _, _, _, _, .cId ha h0 h1 => ⟨_, ha, h0, h1, .refl (.u _ ha.ctxWf)⟩
  | _, _, _, _, _, _, .quotIn hA hR ha => ⟨_, _, hA, hR, ha, .refl (.quot hA hR)⟩
  | _, _, _, _, _, _, .quotEq _ hA hR ha0 ha1 hrel => ⟨_, _, hA, hR, ha0, ha1, hrel, .refl (.quot hA hR)⟩
  | _, _, _, _, _, _, .quotTrunc _ _ hx hy hp hq =>
      let ⟨hA, hR⟩ := (hx.tyWf hSig).inv_quot
      ⟨_, _, hA, hR, hx, hy, hp, hq, .refl (.quot hA hR)⟩
  | _, _, _, _, _, _, .quotRec hA hR hC hf heq htr hx =>
      ⟨_, _, hA, hR, hC, hf, heq, htr, hx, .refl (hC.tsubst1 hx.ctxWf hx)⟩
  | _, _, _, _, _, _, .coeQuot hA hR hb =>
      ⟨hA, hR, hb, .refl (.quot (hA.dsubst1 _) (hR.dsubst1_snoc2 _))⟩
  | _, _, _, _, _, _, .cQuot ha hr => ⟨_, _, ha, hr, .refl (.u _ ha.ctxWf)⟩
  | _, _, _, _, _, _, .inlP hA hB hC hf hg ha => ⟨_, _, _, _, _, hA, hB, hC, hf, hg, ha, .refl (.pushout hA hB hC hf hg)⟩
  | _, _, _, _, _, _, .inrP hA hB hC hf hg hb => ⟨_, _, _, _, _, hA, hB, hC, hf, hg, hb, .refl (.pushout hA hB hC hf hg)⟩
  | _, _, _, _, _, _, .glueP _ hA hB hC hf hg hc => ⟨_, _, _, hA, hB, hC, hf, hg, hc, .refl (.pushout hA hB hC hf hg)⟩
  | _, _, _, _, _, _, .pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hx =>
      ⟨_, _, _, _, _, hA, hB, hC, hf, hg, hM, hfl, hfr, hfg, hfg0, hfg1, hx, .refl (hM.tsubst1 hx.ctxWf hx)⟩
  | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb =>
      ⟨hA, hB, hC, hf, hg, hb, .refl (.pushout (hA.dsubst1 _) (hB.dsubst1 _) (hC.dsubst1 _)
        (hasType_pi_dsubst1 _ hf) (hasType_pi_dsubst1 _ hg))⟩
  | _, _, _, _, _, _, .cPushout ha hb hc hf hg => ⟨_, _, _, ha, hb, hc, hf, hg, .refl (.u _ ha.ctxWf)⟩
  | _, _, _, _, _, _, .conv ht hAB => hasTypeHead_conv hSig (ht.toHead hSig) hAB

theorem HasType.inv_var {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {x : Fin n} {T : Ty d n} (h : HasType S Φ Γ (.var x) T) : TyEq S Φ Γ (Γ.lookup x) T :=
  h.toHead hSig

theorem HasType.inv_const {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {c : DeclId} {ls : List Lvl} {T : Ty d n} (h : HasType S Φ Γ (.const c ls) T) :
    ∃ decl, S.lookup c = some decl ∧ ls.length = decl.levelParams ∧ TyEq S Φ Γ (decl.ty.lsubst ls).closedShift T :=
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

theorem HasType.inv_natLit {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {k : Nat} {T : Ty d n} (h : HasType S Φ Γ (.natLit k) T) : TyEq S Φ Γ .nat T :=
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
    {l : Lvl} {T : Ty d n} (h : HasType S Φ Γ (.cEmpty l) T) : TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cUnit {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {l : Lvl} {T : Ty d n} (h : HasType S Φ Γ (.cUnit l) T) : TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cBool {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {l : Lvl} {T : Ty d n} (h : HasType S Φ Γ (.cBool l) T) : TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cNat {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {l : Lvl} {T : Ty d n} (h : HasType S Φ Γ (.cNat l) T) : TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cU {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {l j : Lvl} {T : Ty d n} (h : HasType S Φ Γ (.cU l j) T) : Lvl.Lt j l ∧ TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_cSum {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a b : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.cSum a b) T) :
    ∃ l1 l2, HasType S Φ Γ a (.u l1) ∧ HasType S Φ Γ b (.u l2) ∧ TyEq S Φ Γ (.u (.lmax l1 l2)) T :=
  h.toHead hSig

theorem HasType.inv_cPi {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {b : Tm d (n + 1)} {T : Ty d n} (h : HasType S Φ Γ (.cPi a b) T) :
    ∃ l1 l2, HasType S Φ Γ a (.u l1) ∧ HasType S Φ (.snoc Γ (.el a)) b (.u l2) ∧ TyEq S Φ Γ (.u (.lmax l1 l2)) T :=
  h.toHead hSig

theorem HasType.inv_cSigma {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {b : Tm d (n + 1)} {T : Ty d n} (h : HasType S Φ Γ (.cSigma a b) T) :
    ∃ l1 l2, HasType S Φ Γ a (.u l1) ∧ HasType S Φ (.snoc Γ (.el a)) b (.u l2) ∧ TyEq S Φ Γ (.u (.lmax l1 l2)) T :=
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
    ∃ l, HasType S Φ Γ a (.u l) ∧ TyEq S Φ Γ (.u (.succ l)) T :=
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
    {l : Lvl} {T : Ty d n} (h : HasType S Φ Γ (.cS1 l) T) : TyEq S Φ Γ (.u l) T :=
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

theorem HasType.inv_idIn {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {p : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.idIn φ p) T) :
    ∃ A a0 a1, TyWf S Φ Γ A ∧ HasType S Φ Γ a0 A ∧ HasType S Φ Γ a1 A ∧
      HasType S Φ Γ p (.pathP A.dshift a0 a1) ∧
      TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) a0.dshift A.dshift ∧
      TyEq S Φ Γ (.id A a0 a1) T :=
  h.toHead hSig

theorem HasType.inv_idRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {a0 : Tm d n} {C : Ty d (n + 2)} {dTerm e : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.idRec A a0 C dTerm e) T) :
    ∃ a1, TyWf S Φ Γ A ∧ HasType S Φ Γ a0 A ∧
      TyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C ∧
      HasType S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)) ∧
      HasType S Φ Γ e (.id A a0 a1) ∧
      TyEq S Φ Γ (C.tsubst2 a1 e) T :=
  h.toHead hSig

theorem HasType.inv_coeId {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.coeId A a0 a1 r r' b) T) :
    TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ.dshift Γ.dshift a0 A ∧
    HasType S Φ.dshift Γ.dshift a1 A ∧
    HasType S Φ Γ b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) ∧
    TyEq S Φ Γ (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) T :=
  h.toHead hSig

theorem HasType.inv_cId {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a0 a1 : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.cId a a0 a1) T) :
    ∃ l, HasType S Φ Γ a (.u l) ∧ HasType S Φ Γ a0 (.el a) ∧ HasType S Φ Γ a1 (.el a) ∧
      TyEq S Φ Γ (.u l) T :=
  h.toHead hSig

theorem HasType.inv_quotIn {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.quotIn a) T) :
    ∃ A R, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R ∧
      HasType S Φ Γ a A ∧ TyEq S Φ Γ (.quot A R) T :=
  h.toHead hSig

theorem HasType.inv_quotEq {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a0 a1 rel : Tm d n} {r : Dim d} {T : Ty d n} (h : HasType S Φ Γ (.quotEq a0 a1 rel r) T) :
    ∃ A R, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R ∧
      HasType S Φ Γ a0 A ∧ HasType S Φ Γ a1 A ∧ HasType S Φ Γ rel (R.tsubst2 a0 a1) ∧
      TyEq S Φ Γ (.quot A R) T :=
  h.toHead hSig

theorem HasType.inv_quotTrunc {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {x y p q : Tm d n} {r s : Dim d} {T : Ty d n} (h : HasType S Φ Γ (.quotTrunc x y p q r s) T) :
    ∃ A R, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R ∧
      HasType S Φ Γ x (.quot A R) ∧ HasType S Φ Γ y (.quot A R) ∧
      HasType S Φ Γ p (.pathP (Ty.quot A R).dshift x y) ∧
      HasType S Φ Γ q (.pathP (Ty.quot A R).dshift x y) ∧
      TyEq S Φ Γ (.quot A R) T :=
  h.toHead hSig

theorem HasType.inv_quotRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr x : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.quotRec C f eq tr x) T) :
    ∃ A R, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R ∧
      TyWf S Φ (.snoc Γ (.quot A R)) C ∧
      HasType S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub) ∧
      HasType S Φ Γ eq (quotEqTy A R C f) ∧
      HasType S Φ Γ tr (quotSetTy A R C) ∧
      HasType S Φ Γ x (.quot A R) ∧ TyEq S Φ Γ (C.tsubst1 x) T :=
  h.toHead hSig

theorem HasType.inv_coeQuot {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' : Dim d} {b : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.coeQuot A R r r' b) T) :
    TyWf S Φ.dshift Γ.dshift A ∧
    TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R ∧
    HasType S Φ Γ b (.quot (A.dsubst1 r) (R.dsubst1 r)) ∧
    TyEq S Φ Γ (.quot (A.dsubst1 r') (R.dsubst1 r')) T :=
  h.toHead hSig

theorem HasType.inv_cQuot {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {r : Tm d (n + 2)} {T : Ty d n} (h : HasType S Φ Γ (.cQuot a r) T) :
    ∃ l1 l2, HasType S Φ Γ a (.u l1) ∧
      HasType S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) r (.u l2) ∧
      TyEq S Φ Γ (.u (.lmax l1 l2)) T :=
  h.toHead hSig

theorem HasType.inv_inlP {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.inlP a) T) :
    ∃ A B C f g, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ Γ C ∧
      HasType S Φ Γ f (.pi C A.tshift) ∧ HasType S Φ Γ g (.pi C B.tshift) ∧
      HasType S Φ Γ a A ∧ TyEq S Φ Γ (.pushout A B C f g) T :=
  h.toHead hSig

theorem HasType.inv_inrP {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {b : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.inrP b) T) :
    ∃ A B C f g, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ Γ C ∧
      HasType S Φ Γ f (.pi C A.tshift) ∧ HasType S Φ Γ g (.pi C B.tshift) ∧
      HasType S Φ Γ b B ∧ TyEq S Φ Γ (.pushout A B C f g) T :=
  h.toHead hSig

theorem HasType.inv_glueP {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {f g c : Tm d n} {r : Dim d} {T : Ty d n} (h : HasType S Φ Γ (.glueP f g c r) T) :
    ∃ A B C, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ Γ C ∧
      HasType S Φ Γ f (.pi C A.tshift) ∧ HasType S Φ Γ g (.pi C B.tshift) ∧
      HasType S Φ Γ c C ∧ TyEq S Φ Γ (.pushout A B C f g) T :=
  h.toHead hSig

theorem HasType.inv_pushoutRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)} {x : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.pushoutRec M fl fr fg x) T) :
    ∃ A B C f g, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ Γ C ∧
      HasType S Φ Γ f (.pi C A.tshift) ∧ HasType S Φ Γ g (.pi C B.tshift) ∧
      TyWf S Φ (.snoc Γ (.pushout A B C f g)) M ∧
      HasType S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub) ∧
      HasType S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub) ∧
      HasType S Φ.dshift (.snoc Γ.dshift C.dshift) fg (M.dshift.tsubst (TSub.gluePSub f g)) ∧
      TmEq S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
        ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) ∧
      TmEq S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
        ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) ∧
      HasType S Φ Γ x (.pushout A B C f g) ∧ TyEq S Φ Γ (M.tsubst1 x) T :=
  h.toHead hSig

theorem HasType.inv_coePushout {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.coePushout A B C f g r r' b) T) :
    TyWf S Φ.dshift Γ.dshift A ∧
    TyWf S Φ.dshift Γ.dshift B ∧
    TyWf S Φ.dshift Γ.dshift C ∧
    HasType S Φ.dshift Γ.dshift f (.pi C A.tshift) ∧
    HasType S Φ.dshift Γ.dshift g (.pi C B.tshift) ∧
    HasType S Φ Γ b (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) ∧
    TyEq S Φ Γ (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) T :=
  h.toHead hSig

theorem HasType.inv_cPushout {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a b c f g : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.cPushout a b c f g) T) :
    ∃ l1 l2 l3, HasType S Φ Γ a (.u l1) ∧ HasType S Φ Γ b (.u l2) ∧ HasType S Φ Γ c (.u l3) ∧
      HasType S Φ Γ f (.pi (.el c) (Ty.el a).tshift) ∧
      HasType S Φ Γ g (.pi (.el c) (Ty.el b).tshift) ∧
      TyEq S Φ Γ (.u (.lmax l1 (.lmax l2 l3))) T :=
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

/-- Strict judgmental `J` computation when the cofibration face `φ` is entailed (in particular `reflId` with `φ = ⊤`),
    for EVERY motive `C` (regular or non-regular). -/
theorem TmEq.idRec_idIn_face {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {a0 a1 : Tm d n} {C : Ty d (n + 2)} {dTerm p : Tm d n} {φ : Cof d}
    (hφ : CofEntails Φ φ)
    (hA : TyWf S Φ Γ A) (h0 : HasType S Φ Γ a0 A) (h1 : HasType S Φ Γ a1 A)
    (hC : TyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C)
    (hd : HasType S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)))
    (hp : HasType S Φ Γ p (.pathP A.dshift a0 a1))
    (hc : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) a0.dshift A.dshift) :
    TmEq S Φ Γ (.idRec A a0 C dTerm (.idIn φ p)) dTerm (C.tsubst2 a1 (.idIn φ p)) := by
  have h1eq := TmEq.idRec_idIn hA h0 h1 hC hd hp hc
  have hred := idRecIdInReduct_hasType hA h0 h1 hC hd hp hc
  let ⟨hC_line, htube, hcap, hcompat, hTyEq⟩ := hred.inv_com hSig
  have hface : TmEq S Φ Γ (idRecIdInReduct A a0 C dTerm φ p) (dTerm.dshift.dsubst1 .one)
      (C.tsubst2 a1 (.idIn φ p)) :=
    .conv (.com_face hφ hC_line htube hcap hcompat) hTyEq
  rw [Tm.dsubst1_dshift] at hface
  exact h1eq.trans hface

end Feijoa.Rules
