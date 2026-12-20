module

public import Feijoa.Rules.Judgments

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## Helper Lemmas on Cofibration Equivalence & Face Contexts -/

theorem CofEq.refl {d : Nat} (Φ : FaceCtx d) (φ : Cof d) : CofEq Φ φ φ :=
  ⟨.head Φ φ, .head Φ φ⟩

theorem CofEq.symm {d : Nat} {Φ : FaceCtx d} {φ ψ : Cof d} (h : CofEq Φ φ ψ) : CofEq Φ ψ φ :=
  ⟨h.2, h.1⟩

theorem CofEq.cut_all {d : Nat} {Φ Ψ : FaceCtx d} {φ ψ : Cof d}
    (h : CofEq Φ φ ψ) (hΨ : FaceEntails Ψ Φ) : CofEq Ψ φ ψ :=
  ⟨h.1.cut_all hΨ.cons, h.2.cut_all hΨ.cons⟩

theorem CofEq.dsubst {k d : Nat} {Φ : FaceCtx d} {φ ψ : Cof d}
    (h : CofEq Φ φ ψ) (σ : DSub k d) : CofEq (Φ.dsubst σ) (φ.dsubst σ) (ψ.dsubst σ) :=
  ⟨h.1.dsubst σ, h.2.dsubst σ⟩

theorem FaceEntails.empty {d : Nat} (Φ : FaceCtx d) : FaceEntails Φ [] :=
  fun _ h => nomatch h

theorem FaceEntails.tail {d : Nat} (Φ : FaceCtx d) (φ : Cof d) : FaceEntails (φ :: Φ) Φ :=
  fun _ h => .hyp (List.mem_cons_of_mem _ h)

theorem FaceEntails.cut1 {d : Nat} {Φ : FaceCtx d} {φ : Cof d} (hφ : CofEntails Φ φ) :
    FaceEntails Φ (φ :: Φ) := fun ψ hψ => by
  cases hψ with
  | head => exact hφ
  | tail _ ht => exact .hyp ht

theorem faceCtx_dsubst1_dshift {d : Nat} (r : Dim d) (Φ : FaceCtx d) :
    Φ.dshift.dsubst (DSub.single r) = Φ := by
  induction Φ with
  | nil => rfl
  | cons φ Φ ih =>
      change (φ.dshift.dsubst1 r) :: (FaceCtx.dsubst (DSub.single r) (FaceCtx.dshift Φ)) = φ :: Φ
      rw [Cof.dsubst1_dshift, ih]

theorem ctx_dshift_dsubst {k d n : Nat} (σ : DSub k d) (Γ : Ctx d n) :
    Γ.dshift.dsubst (DSub.lift σ) = (Γ.dsubst σ).dshift := by
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]

theorem faceCtx_dshift_dsubst_cons {k d : Nat} (σ : DSub k d) (φ : Cof d) (Φ : FaceCtx d) :
    FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift) = (φ.dsubst σ).dshift :: (Φ.dsubst σ).dshift := by
  change (φ.dshift.dsubst (DSub.lift σ)) :: (Φ.dshift.dsubst (DSub.lift σ)) = _
  rw [Cof.dsubst_dshift, FaceCtx.dshift_dsubst]

theorem tsub_dshift_lift {d m n : Nat} (γ : TSub d m n) :
    TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]

theorem tsub_dshift_lift2 {d m n : Nat} (γ : TSub d m n) :
    TSub.dshift (TSub.lift2 γ) = TSub.lift2 (TSub.dshift γ) := by
  funext x; refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun j => ?_) y
  simp only [TSub.dshift, TSub.dsubst, TSub.lift2, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]

/-! ## 1. Signature Weakening (`SigPrefix`) -/

set_option maxHeartbeats 2400000 in
mutual
  theorem CtxWf.sigWeaken {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWf S Φ Γ → CtxWf S' Φ Γ
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .snoc hΓ hA => .snoc (hΓ.sigWeaken hS) (hA.sigWeaken hS)

  theorem TyWf.sigWeaken {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A → TyWf S' Φ Γ A
    | _, _, _, _, _, .empty hΓ => .empty (hΓ.sigWeaken hS)
    | _, _, _, _, _, .unit hΓ => .unit (hΓ.sigWeaken hS)
    | _, _, _, _, _, .bool hΓ => .bool (hΓ.sigWeaken hS)
    | _, _, _, _, _, .nat hΓ => .nat (hΓ.sigWeaken hS)
    | _, _, _, _, _, .sum hA hB => .sum (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, .pi hA hB => .pi (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, .sigma hA hB => .sigma (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, .pathP hA h0 h1 => .pathP (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, .u l hΓ => .u l (hΓ.sigWeaken hS)
    | _, _, _, _, _, .el ha => .el (ha.sigWeaken hS)
    | _, _, _, _, _, .glue hT hB he => .glue (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, .list hA => .list (hA.sigWeaken hS)
    | _, _, _, _, _, .s1 hΓ => .s1 (hΓ.sigWeaken hS)
    | _, _, _, _, _, .susp hA => .susp (hA.sigWeaken hS)
    | _, _, _, _, _, .trunc hA => .trunc (hA.sigWeaken hS)
    | _, _, _, _, _, .id hA h0 h1 => .id (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, .quot hA hR => .quot (hA.sigWeaken hS) (hR.sigWeaken hS)
    | _, _, _, _, _, .pushout hA hB hC hf hg =>
        .pushout (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS) (hf.sigWeaken hS) (hg.sigWeaken hS)

  theorem HasType.sigWeaken {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → HasType S' Φ Γ t A
    | _, _, _, _, _, _, .var hΓ x => .var (hΓ.sigWeaken hS) x
    | _, _, _, _, _, _, .const hΓ hc hlen => .const (hΓ.sigWeaken hS) (hS _ _ hc) hlen
    | _, _, _, _, _, _, .emptyRec hC ht => .emptyRec (hC.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .tt hΓ => .tt (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .true hΓ => .true (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .false hΓ => .false (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .boolRec hC ht h0 h1 =>
        .boolRec (hC.sigWeaken hS) (ht.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .zero hΓ => .zero (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .natLit k hΓ => .natLit k (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .succ ht => .succ (ht.sigWeaken hS)
    | _, _, _, _, _, _, .natRec hC hz hs ht =>
        .natRec (hC.sigWeaken hS) (hz.sigWeaken hS) (hs.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .inl hA hB ht => .inl (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .inr hA hB hu => .inr (hA.sigWeaken hS) (hB.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht =>
        .sumRec (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hu.sigWeaken hS) (hv.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .lam hA ht => .lam (hA.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .app hf hu => .app (hf.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, .pair hA hB ht hu =>
        .pair (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, .fst hp => .fst (hp.sigWeaken hS)
    | _, _, _, _, _, _, .snd hp => .snd (hp.sigWeaken hS)
    | _, _, _, _, _, _, .plam hA ht h0 h1 =>
        .plam (hA.sigWeaken hS) (ht.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .papp hp r => .papp (hp.sigWeaken hS) r
    | _, _, _, _, _, _, .abort hbot hA => .abort hbot (hA.sigWeaken hS)
    | _, _, _, _, _, _, .split hcov hA ht hu hov =>
        .split hcov (hA.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS) (hov.sigWeaken hS)
    | _, _, _, _, _, _, .com hA ht hb hcap =>
        .com (hA.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, .fhcom hd hA ht hb hcap =>
        .fhcom hd (hA.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, .ann hA ht => .ann (hA.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .cEmpty l hΓ => .cEmpty l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .cUnit l hΓ => .cUnit l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .cBool l hΓ => .cBool l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .cNat l hΓ => .cNat l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .cU hjl hΓ => .cU hjl (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .cSum ha hb => .cSum (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .cPi ha hb => .cPi (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .cSigma ha hb => .cSigma (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .cPathP ha h0 h1 => .cPathP (ha.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .cGlue ht hb he => .cGlue (ht.sigWeaken hS) (hb.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, .lift ha => .lift (ha.sigWeaken hS)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd =>
        .glueTm (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (ht.sigWeaken hS) (ha.sigWeaken hS) (hbd.sigWeaken hS)
    | _, _, _, _, _, _, .unglue hT hB he hg =>
        .unglue (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (hg.sigWeaken hS)
    | _, _, _, _, _, _, .nil hA => .nil (hA.sigWeaken hS)
    | _, _, _, _, _, _, .cons hh ht => .cons (hh.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .listRec hA hC hz hc hxs =>
        .listRec (hA.sigWeaken hS) (hC.sigWeaken hS) (hz.sigWeaken hS) (hc.sigWeaken hS) (hxs.sigWeaken hS)
    | _, _, _, _, _, _, .cList ha => .cList (ha.sigWeaken hS)
    | _, _, _, _, _, _, .base hΓ => .base (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .loop r hΓ => .loop r (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx =>
        .s1Rec (hC.sigWeaken hS) (hb.sigWeaken hS) (hl.sigWeaken hS)
          (hl0.sigWeaken hS) (hl1.sigWeaken hS) (hx.sigWeaken hS)
    | _, _, _, _, _, _, .cS1 l hΓ => .cS1 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .north hA => .north (hA.sigWeaken hS)
    | _, _, _, _, _, _, .south hA => .south (hA.sigWeaken hS)
    | _, _, _, _, _, _, .merid r ha => .merid r (ha.sigWeaken hS)
    | _, _, _, _, _, _, .suspRec hA hC hn hs hm hm0 hm1 hx =>
        .suspRec (hA.sigWeaken hS) (hC.sigWeaken hS) (hn.sigWeaken hS) (hs.sigWeaken hS)
          (hm.sigWeaken hS) (hm0.sigWeaken hS) (hm1.sigWeaken hS) (hx.sigWeaken hS)
    | _, _, _, _, _, _, .coeSusp hA hb => .coeSusp (hA.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .cSusp ha => .cSusp (ha.sigWeaken hS)
    | _, _, _, _, _, _, .inTrunc ha => .inTrunc (ha.sigWeaken hS)
    | _, _, _, _, _, _, .squash r hx hy => .squash r (hx.sigWeaken hS) (hy.sigWeaken hS)
    | _, _, _, _, _, _, .truncRec hA hC hf hsq hx =>
        .truncRec (hA.sigWeaken hS) (hC.sigWeaken hS) (hf.sigWeaken hS) (hsq.sigWeaken hS) (hx.sigWeaken hS)
    | _, _, _, _, _, _, .coeTrunc hA hb => .coeTrunc (hA.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .cTrunc ha => .cTrunc (ha.sigWeaken hS)
    | _, _, _, _, _, _, .idIn hA h0 h1 hp hc =>
        .idIn (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS) (hp.sigWeaken hS) (hc.sigWeaken hS)
    | _, _, _, _, _, _, .idRec hA h0 hC hd he =>
        .idRec (hA.sigWeaken hS) (h0.sigWeaken hS) (hC.sigWeaken hS) (hd.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, .coeId hA h0 h1 hb =>
        .coeId (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .cId ha h0 h1 => .cId (ha.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .quotIn hA hR ha => .quotIn (hA.sigWeaken hS) (hR.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, .quotEq r hA hR h0 h1 hrel =>
        .quotEq r (hA.sigWeaken hS) (hR.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS) (hrel.sigWeaken hS)
    | _, _, _, _, _, _, .quotTrunc r s hx hy hp hq =>
        .quotTrunc r s (hx.sigWeaken hS) (hy.sigWeaken hS) (hp.sigWeaken hS) (hq.sigWeaken hS)
    | _, _, _, _, _, _, .quotRec hA hR hC hf heq htr hx =>
        .quotRec (hA.sigWeaken hS) (hR.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (heq.sigWeaken hS) (htr.sigWeaken hS) (hx.sigWeaken hS)
    | _, _, _, _, _, _, .coeQuot hA hR hb => .coeQuot (hA.sigWeaken hS) (hR.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .cQuot ha hr => .cQuot (ha.sigWeaken hS) (hr.sigWeaken hS)
    | _, _, _, _, _, _, .inlP hA hB hC hf hg ha =>
        .inlP (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, .inrP hA hB hC hf hg hb =>
        .inrP (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .glueP r hA hB hC hf hg hc =>
        .glueP r (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hc.sigWeaken hS)
    | _, _, _, _, _, _, .pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hx =>
        .pushoutRec (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hM.sigWeaken hS)
          (hfl.sigWeaken hS) (hfr.sigWeaken hS) (hfg.sigWeaken hS)
          (hfg0.sigWeaken hS) (hfg1.sigWeaken hS) (hx.sigWeaken hS)
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb =>
        .coePushout (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .cPushout ha hb hc hf hg =>
        .cPushout (ha.sigWeaken hS) (hb.sigWeaken hS) (hc.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS)
    | _, _, _, _, _, _, .conv ht hAB => .conv (ht.sigWeaken hS) (hAB.sigWeaken hS)

  theorem TyEq.sigWeaken {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n},
        TyEq S Φ Γ A B → TyEq S' Φ Γ A B
    | _, _, _, _, _, _, .refl hA => .refl (hA.sigWeaken hS)
    | _, _, _, _, _, _, .sym h => .sym (h.sigWeaken hS)
    | _, _, _, _, _, _, .trans h1 h2 => .trans (h1.sigWeaken hS) (h2.sigWeaken hS)
    | _, _, _, _, _, _, .absurd hbot hA hB => .absurd hbot (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, _, .split hcov hA hB h1 h2 =>
        .split hcov (hA.sigWeaken hS) (hB.sigWeaken hS) (h1.sigWeaken hS) (h2.sigWeaken hS)
    | _, _, _, _, _, _, .sum hA hB => .sum (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, _, .pi hAwf hA hB => .pi (hAwf.sigWeaken hS) (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, _, .sigma hAwf hA hB => .sigma (hAwf.sigWeaken hS) (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, _, .pathP hA h0 h1 => .pathP (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .u_cong hΓ hEq => .u_cong (hΓ.sigWeaken hS) hEq
    | _, _, _, _, _, _, .el_cong ha => .el_cong (ha.sigWeaken hS)
    | _, _, _, _, _, _, .el_cEmpty l hΓ => .el_cEmpty l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .el_cUnit l hΓ => .el_cUnit l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .el_cBool l hΓ => .el_cBool l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .el_cNat l hΓ => .el_cNat l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .el_cU hjl hΓ => .el_cU hjl (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .el_cSum ha hb => .el_cSum (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .el_cPi ha hb => .el_cPi (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .el_cSigma ha hb => .el_cSigma (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .el_cPathP ha h0 h1 => .el_cPathP (ha.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .el_cGlue ht hb he => .el_cGlue (ht.sigWeaken hS) (hb.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, .el_lift ha => .el_lift (ha.sigWeaken hS)
    | _, _, _, _, _, _, .glue_face hφ hT hB he =>
        .glue_face hφ (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, .glue_cong hφ hT hB he =>
        .glue_cong hφ (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, .sum_inj_l h => .sum_inj_l (h.sigWeaken hS)
    | _, _, _, _, _, _, .sum_inj_r h => .sum_inj_r (h.sigWeaken hS)
    | _, _, _, _, _, _, .pi_inj_dom h => .pi_inj_dom (h.sigWeaken hS)
    | _, _, _, _, _, _, .pi_inj_cod h ha => .pi_inj_cod (h.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, .sigma_inj_dom h => .sigma_inj_dom (h.sigWeaken hS)
    | _, _, _, _, _, _, .sigma_inj_cod h ha => .sigma_inj_cod (h.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, .pathP_inj_ty r h => .pathP_inj_ty r (h.sigWeaken hS)
    | _, _, _, _, _, _, .u_pred_inj h => .u_pred_inj (h.sigWeaken hS)
    | _, _, _, _, _, _, .u_succ_cong h => .u_succ_cong (h.sigWeaken hS)
    | _, _, _, _, _, _, .u_lmax_cong h1 h2 => .u_lmax_cong (h1.sigWeaken hS) (h2.sigWeaken hS)
    | _, _, _, _, _, _, .list h => .list (h.sigWeaken hS)
    | _, _, _, _, _, _, .el_cList ha => .el_cList (ha.sigWeaken hS)
    | _, _, _, _, _, _, .list_inj h => .list_inj (h.sigWeaken hS)
    | _, _, _, _, _, _, .el_cS1 l hΓ => .el_cS1 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .susp h => .susp (h.sigWeaken hS)
    | _, _, _, _, _, _, .el_cSusp ha => .el_cSusp (ha.sigWeaken hS)
    | _, _, _, _, _, _, .susp_inj h => .susp_inj (h.sigWeaken hS)
    | _, _, _, _, _, _, .trunc h => .trunc (h.sigWeaken hS)
    | _, _, _, _, _, _, .el_cTrunc ha => .el_cTrunc (ha.sigWeaken hS)
    | _, _, _, _, _, _, .trunc_inj h => .trunc_inj (h.sigWeaken hS)
    | _, _, _, _, _, _, .id hA h0 h1 => .id (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .el_cId ha h0 h1 => .el_cId (ha.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .id_inj_ty h => .id_inj_ty (h.sigWeaken hS)
    | _, _, _, _, _, _, .quot hAwf hA hR => .quot (hAwf.sigWeaken hS) (hA.sigWeaken hS) (hR.sigWeaken hS)
    | _, _, _, _, _, _, .el_cQuot ha hr => .el_cQuot (ha.sigWeaken hS) (hr.sigWeaken hS)
    | _, _, _, _, _, _, .quot_inj_A h => .quot_inj_A (h.sigWeaken hS)
    | _, _, _, _, _, _, .quot_inj_R h h0 h1 => .quot_inj_R (h.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .pushout hA hB hC hf hg =>
        .pushout (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS) (hf.sigWeaken hS) (hg.sigWeaken hS)
    | _, _, _, _, _, _, .el_cPushout ha hb hc hf hg =>
        .el_cPushout (ha.sigWeaken hS) (hb.sigWeaken hS) (hc.sigWeaken hS) (hf.sigWeaken hS) (hg.sigWeaken hS)
    | _, _, _, _, _, _, .pushout_inj_A h => .pushout_inj_A (h.sigWeaken hS)
    | _, _, _, _, _, _, .pushout_inj_B h => .pushout_inj_B (h.sigWeaken hS)
    | _, _, _, _, _, _, .pushout_inj_C h => .pushout_inj_C (h.sigWeaken hS)

  theorem TmEq.sigWeaken {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
        TmEq S Φ Γ t u A → TmEq S' Φ Γ t u A
    | _, _, _, _, _, _, _, .refl ht => .refl (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .sym h => .sym (h.sigWeaken hS)
    | _, _, _, _, _, _, _, .trans h1 h2 => .trans (h1.sigWeaken hS) (h2.sigWeaken hS)
    | _, _, _, _, _, _, _, .conv h hAB => .conv (h.sigWeaken hS) (hAB.sigWeaken hS)
    | _, _, _, _, _, _, _, .absurd hbot ht hu => .absurd hbot (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, _, .split hcov ht hu h1 h2 =>
        .split hcov (ht.sigWeaken hS) (hu.sigWeaken hS) (h1.sigWeaken hS) (h2.sigWeaken hS)
    | _, _, _, _, _, _, _, .const_delta hΓ hc hlen => .const_delta (hΓ.sigWeaken hS) (hS _ _ hc) hlen
    | _, _, _, _, _, _, _, .const_cong hΓ hc hlen hEq => .const_cong (hΓ.sigWeaken hS) (hS _ _ hc) hlen hEq
    | _, _, _, _, _, _, _, .ann_beta hA ht => .ann_beta (hA.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .unit_eta ht hu => .unit_eta (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1 =>
        .boolRec_true (hC.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1 =>
        .boolRec_false (hC.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .natLit_zero hΓ => .natLit_zero (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .natLit_succ k hΓ => .natLit_succ k (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .natRec_zero hC hz hs =>
        .natRec_zero (hC.sigWeaken hS) (hz.sigWeaken hS) (hs.sigWeaken hS)
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht =>
        .natRec_succ (hC.sigWeaken hS) (hz.sigWeaken hS) (hs.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .sumRec_inl hA hB hC hu hv ha =>
        .sumRec_inl (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hu.sigWeaken hS) (hv.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .sumRec_inr hA hB hC hu hv hb =>
        .sumRec_inr (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hu.sigWeaken hS) (hv.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .pi_beta hA ht hu => .pi_beta (hA.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, _, .pi_eta hA hf hg h =>
        .pi_eta (hA.sigWeaken hS) (hf.sigWeaken hS) (hg.sigWeaken hS) (h.sigWeaken hS)
    | _, _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu =>
        .sigma_fst_beta (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu =>
        .sigma_snd_beta (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, _, .sigma_eta hp hq hfst hsnd =>
        .sigma_eta (hp.sigWeaken hS) (hq.sigWeaken hS) (hfst.sigWeaken hS) (hsnd.sigWeaken hS)
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 h1 =>
        .papp_plam r (hA.sigWeaken hS) (ht.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .papp_zero hp => .papp_zero (hp.sigWeaken hS)
    | _, _, _, _, _, _, _, .papp_one hp => .papp_one (hp.sigWeaken hS)
    | _, _, _, _, _, _, _, .pathP_eta hp hq h => .pathP_eta (hp.sigWeaken hS) (hq.sigWeaken hS) (h.sigWeaken hS)
    | _, _, _, _, _, _, _, .split_l hφ hA ht hu hov =>
        .split_l hφ (hA.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS) (hov.sigWeaken hS)
    | _, _, _, _, _, _, _, .split_r hψ hA ht hu hov =>
        .split_r hψ (hA.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS) (hov.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_refl hrr' hA ht hb hcap =>
        .com_refl hrr' (hA.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hcap =>
        .com_face hφ (hA.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_fhcom hd hA ht hb hcap =>
        .com_fhcom hd (hA.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hcap =>
        .com_pi (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hcap =>
        .com_sigma (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hcap =>
        .com_pathP (hA.sigWeaken hS) (ha0.sigWeaken hS) (ha1.sigWeaken hS)
          (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0 =>
        .com_sum_inl (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (ht0.sigWeaken hS)
          (hteq.sigWeaken hS) (hb.sigWeaken hS) (hb0.sigWeaken hS) (hbeq.sigWeaken hS)
          (hcap.sigWeaken hS) (hcap0.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0 =>
        .com_sum_inr (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (ht0.sigWeaken hS)
          (hteq.sigWeaken hS) (hb.sigWeaken hS) (hb0.sigWeaken hS) (hbeq.sigWeaken hS)
          (hcap.sigWeaken hS) (hcap0.sigWeaken hS)
    | _, _, _, _, _, _, _, .fhcom_refl hd hrr' hA ht hb hcap =>
        .fhcom_refl hd hrr' (hA.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .fhcom_face hd hφ hA ht hb hcap =>
        .fhcom_face hd hφ (hA.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .fhcom_true ht hb hteq hbeq =>
        .fhcom_true (ht.sigWeaken hS) (hb.sigWeaken hS) (hteq.sigWeaken hS) (hbeq.sigWeaken hS)
    | _, _, _, _, _, _, _, .fhcom_false ht hb hteq hbeq =>
        .fhcom_false (ht.sigWeaken hS) (hb.sigWeaken hS) (hteq.sigWeaken hS) (hbeq.sigWeaken hS)
    | _, _, _, _, _, _, _, .fhcom_zero ht hb hteq hbeq =>
        .fhcom_zero (ht.sigWeaken hS) (hb.sigWeaken hS) (hteq.sigWeaken hS) (hbeq.sigWeaken hS)
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 hteq hb hb0 hbeq hcap hcap0 =>
        .fhcom_succ (ht.sigWeaken hS) (ht0.sigWeaken hS) (hteq.sigWeaken hS)
          (hb.sigWeaken hS) (hb0.sigWeaken hS) (hbeq.sigWeaken hS)
          (hcap.sigWeaken hS) (hcap0.sigWeaken hS)
    | _, _, _, _, _, _, _, .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0 =>
        .fhcom_inl (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (ht0.sigWeaken hS)
          (hteq.sigWeaken hS) (hb.sigWeaken hS) (hb0.sigWeaken hS) (hbeq.sigWeaken hS)
          (hcap.sigWeaken hS) (hcap0.sigWeaken hS)
    | _, _, _, _, _, _, _, .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0 =>
        .fhcom_inr (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (ht0.sigWeaken hS)
          (hteq.sigWeaken hS) (hb.sigWeaken hS) (hb0.sigWeaken hS) (hbeq.sigWeaken hS)
          (hcap.sigWeaken hS) (hcap0.sigWeaken hS)
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht => .emptyRec_cong (hC.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .boolRec_cong hC ht h0 h1 =>
        .boolRec_cong (hC.sigWeaken hS) (ht.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .succ_cong ht => .succ_cong (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .natRec_cong hCwf hC hz hs ht =>
        .natRec_cong (hCwf.sigWeaken hS) (hC.sigWeaken hS) (hz.sigWeaken hS) (hs.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .inl_cong hA hB ht => .inl_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .inr_cong hA hB hu => .inr_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, _, .sumRec_cong hA hB hC hu hv ht =>
        .sumRec_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hu.sigWeaken hS) (hv.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .lam_cong hAwf hA ht => .lam_cong (hAwf.sigWeaken hS) (hA.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .app_cong hf hu => .app_cong (hf.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu =>
        .pair_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, _, .fst_cong hp => .fst_cong (hp.sigWeaken hS)
    | _, _, _, _, _, _, _, .snd_cong hp => .snd_cong (hp.sigWeaken hS)
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1 =>
        .plam_cong (hA.sigWeaken hS) (ht.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .papp_cong hp hrr' => .papp_cong (hp.sigWeaken hS) hrr'
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov =>
        .split_cong hcov (hA.sigWeaken hS) hφ hψ (ht.sigWeaken hS) (hu.sigWeaken hS) (hov.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_cong hA hr hr' hφ ht hb hcap =>
        .com_cong (hA.sigWeaken hS) hr hr' hφ (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .fhcom_cong hd1 hd2 hA hr hr' hφ ht hb hcap =>
        .fhcom_cong hd1 hd2 (hA.sigWeaken hS) hr hr' hφ (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .ann_cong hA ht => .ann_cong (hA.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hcap =>
        .com_glue (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_u hΓ ht hb hcap =>
        .com_u (hΓ.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cEmpty l hΓ => .lift_cEmpty l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cUnit l hΓ => .lift_cUnit l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cBool l hΓ => .lift_cBool l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cNat l hΓ => .lift_cNat l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cU hjl hΓ => .lift_cU hjl (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cSum ha hb => .lift_cSum (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cPi ha hb => .lift_cPi (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cSigma ha hb => .lift_cSigma (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cPathP ha h0 h1 => .lift_cPathP (ha.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he => .lift_cGlue (ht.sigWeaken hS) (hb.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb he =>
        .cGlue_face hφ (ht.sigWeaken hS) (hb.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht ha hbd =>
        .glueTm_face hφ (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (ht.sigWeaken hS) (ha.sigWeaken hS) (hbd.sigWeaken hS)
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg =>
        .unglue_face hφ (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (hg.sigWeaken hS)
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hbd =>
        .unglue_beta (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (ht.sigWeaken hS) (ha.sigWeaken hS) (hbd.sigWeaken hS)
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 hface hung =>
        .glue_eta (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (hg1.sigWeaken hS) (hg2.sigWeaken hS) (hface.sigWeaken hS) (hung.sigWeaken hS)
    | _, _, _, _, _, _, _, .cEmpty_cong hΓ hEq => .cEmpty_cong (hΓ.sigWeaken hS) hEq
    | _, _, _, _, _, _, _, .cUnit_cong hΓ hEq => .cUnit_cong (hΓ.sigWeaken hS) hEq
    | _, _, _, _, _, _, _, .cBool_cong hΓ hEq => .cBool_cong (hΓ.sigWeaken hS) hEq
    | _, _, _, _, _, _, _, .cNat_cong hΓ hEq => .cNat_cong (hΓ.sigWeaken hS) hEq
    | _, _, _, _, _, _, _, .cU_cong hΓ hlt hl hj => .cU_cong (hΓ.sigWeaken hS) hlt hl hj
    | _, _, _, _, _, _, _, .cSum_cong ha hb => .cSum_cong (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .cPi_cong hawf ha hb => .cPi_cong (hawf.sigWeaken hS) (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .cSigma_cong hawf ha hb => .cSigma_cong (hawf.sigWeaken hS) (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .cPathP_cong ha h0 h1 => .cPathP_cong (ha.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he => .cGlue_cong hφ (ht.sigWeaken hS) (hb.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cong ha => .lift_cong (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hbd =>
        .glueTm_cong hφ (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (ht.sigWeaken hS) (ha.sigWeaken hS) (hbd.sigWeaken hS)
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg =>
        .unglue_cong hφ (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (hg.sigWeaken hS)
    | _, _, _, _, _, _, _, .listRec_nil hA hC hz hc =>
        .listRec_nil (hA.sigWeaken hS) (hC.sigWeaken hS) (hz.sigWeaken hS) (hc.sigWeaken hS)
    | _, _, _, _, _, _, _, .listRec_cons hA hC hz hc hh ht =>
        .listRec_cons (hA.sigWeaken hS) (hC.sigWeaken hS) (hz.sigWeaken hS) (hc.sigWeaken hS)
          (hh.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_list_nil hA ht hteq hb hbeq =>
        .com_list_nil (hA.sigWeaken hS) (ht.sigWeaken hS) (hteq.sigWeaken hS) (hb.sigWeaken hS) (hbeq.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt =>
        .com_list_cons (hA.sigWeaken hS) (ht.sigWeaken hS) (hth.sigWeaken hS) (htt.sigWeaken hS) (hteq.sigWeaken hS)
          (hb.sigWeaken hS) (hbh.sigWeaken hS) (hbt.sigWeaken hS) (hbeq.sigWeaken hS)
          (hcap.sigWeaken hS) (hcaph.sigWeaken hS) (hcapt.sigWeaken hS)
    | _, _, _, _, _, _, _, .fhcom_nil hA ht hteq hb hbeq =>
        .fhcom_nil (hA.sigWeaken hS) (ht.sigWeaken hS) (hteq.sigWeaken hS) (hb.sigWeaken hS) (hbeq.sigWeaken hS)
    | _, _, _, _, _, _, _, .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt =>
        .fhcom_cons (hA.sigWeaken hS) (ht.sigWeaken hS) (hth.sigWeaken hS) (htt.sigWeaken hS) (hteq.sigWeaken hS)
          (hb.sigWeaken hS) (hbh.sigWeaken hS) (hbt.sigWeaken hS) (hbeq.sigWeaken hS)
          (hcap.sigWeaken hS) (hcaph.sigWeaken hS) (hcapt.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cList ha => .lift_cList (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .cons_cong hh ht => .cons_cong (hh.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .listRec_cong hA hCwf hC hz hc hxs =>
        .listRec_cong (hA.sigWeaken hS) (hCwf.sigWeaken hS) (hC.sigWeaken hS)
          (hz.sigWeaken hS) (hc.sigWeaken hS) (hxs.sigWeaken hS)
    | _, _, _, _, _, _, _, .cList_cong ha => .cList_cong (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .loop_zero hΓ => .loop_zero (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .loop_one hΓ => .loop_one (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .loop_cong hΓ hrr' => .loop_cong (hΓ.sigWeaken hS) hrr'
    | _, _, _, _, _, _, _, .s1Rec_base hC hb hl hl0 hl1 =>
        .s1Rec_base (hC.sigWeaken hS) (hb.sigWeaken hS) (hl.sigWeaken hS)
          (hl0.sigWeaken hS) (hl1.sigWeaken hS)
    | _, _, _, _, _, _, _, .s1Rec_loop r hC hb hl hl0 hl1 =>
        .s1Rec_loop r (hC.sigWeaken hS) (hb.sigWeaken hS) (hl.sigWeaken hS)
          (hl0.sigWeaken hS) (hl1.sigWeaken hS)
    | _, _, _, _, _, _, _, .s1Rec_fhcom hC hb hl hl0 hl1 ht ha hcap =>
        .s1Rec_fhcom (hC.sigWeaken hS) (hb.sigWeaken hS) (hl.sigWeaken hS)
          (hl0.sigWeaken hS) (hl1.sigWeaken hS) (ht.sigWeaken hS)
          (ha.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cS1 l hΓ => .lift_cS1 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .cS1_cong hΓ hEq => .cS1_cong (hΓ.sigWeaken hS) hEq
    | _, _, _, _, _, _, _, .s1Rec_cong hCwf hC hb hl hl0 hl1 hx =>
        .s1Rec_cong (hCwf.sigWeaken hS) (hC.sigWeaken hS) (hb.sigWeaken hS) (hl.sigWeaken hS)
          (hl0.sigWeaken hS) (hl1.sigWeaken hS) (hx.sigWeaken hS)
    | _, _, _, _, _, _, _, .merid_zero ha => .merid_zero (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .merid_one ha => .merid_one (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .merid_cong ha hrr' => .merid_cong (ha.sigWeaken hS) hrr'
    | _, _, _, _, _, _, _, .suspRec_north hA hC hn hs hm hm0 hm1 =>
        .suspRec_north (hA.sigWeaken hS) (hC.sigWeaken hS) (hn.sigWeaken hS) (hs.sigWeaken hS)
          (hm.sigWeaken hS) (hm0.sigWeaken hS) (hm1.sigWeaken hS)
    | _, _, _, _, _, _, _, .suspRec_south hA hC hn hs hm hm0 hm1 =>
        .suspRec_south (hA.sigWeaken hS) (hC.sigWeaken hS) (hn.sigWeaken hS) (hs.sigWeaken hS)
          (hm.sigWeaken hS) (hm0.sigWeaken hS) (hm1.sigWeaken hS)
    | _, _, _, _, _, _, _, .suspRec_merid r hA hC hn hs hm hm0 hm1 ha =>
        .suspRec_merid r (hA.sigWeaken hS) (hC.sigWeaken hS) (hn.sigWeaken hS) (hs.sigWeaken hS)
          (hm.sigWeaken hS) (hm0.sigWeaken hS) (hm1.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .suspRec_fhcom hA hC hn hs hm hm0 hm1 ht ha hcap =>
        .suspRec_fhcom (hA.sigWeaken hS) (hC.sigWeaken hS) (hn.sigWeaken hS) (hs.sigWeaken hS)
          (hm.sigWeaken hS) (hm0.sigWeaken hS) (hm1.sigWeaken hS)
          (ht.sigWeaken hS) (ha.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .suspRec_cong hA hCwf hC hn hs hm hm0 hm1 hx =>
        .suspRec_cong (hA.sigWeaken hS) (hCwf.sigWeaken hS) (hC.sigWeaken hS) (hn.sigWeaken hS)
          (hs.sigWeaken hS) (hm.sigWeaken hS) (hm0.sigWeaken hS) (hm1.sigWeaken hS) (hx.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeSusp_refl hrr' hA hb =>
        .coeSusp_refl hrr' (hA.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeSusp_north hA => .coeSusp_north (hA.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeSusp_south hA => .coeSusp_south (hA.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeSusp_merid hA ha => .coeSusp_merid (hA.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeSusp_fhcom hA hv hc hcap =>
        .coeSusp_fhcom (hA.sigWeaken hS) (hv.sigWeaken hS) (hc.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeSusp_cong hA hr hr' hb =>
        .coeSusp_cong (hA.sigWeaken hS) hr hr' (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_susp hA hu hb hcap =>
        .com_susp (hA.sigWeaken hS) (hu.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cSusp ha => .lift_cSusp (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .cSusp_cong ha => .cSusp_cong (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .inTrunc_cong ha => .inTrunc_cong (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .squash_zero hx hy => .squash_zero (hx.sigWeaken hS) (hy.sigWeaken hS)
    | _, _, _, _, _, _, _, .squash_one hx hy => .squash_one (hx.sigWeaken hS) (hy.sigWeaken hS)
    | _, _, _, _, _, _, _, .squash_cong hx hy hrr' => .squash_cong (hx.sigWeaken hS) (hy.sigWeaken hS) hrr'
    | _, _, _, _, _, _, _, .truncRec_inTrunc hA hC hf hsq ha =>
        .truncRec_inTrunc (hA.sigWeaken hS) (hC.sigWeaken hS) (hf.sigWeaken hS) (hsq.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .truncRec_squash r hA hC hf hsq hx hy =>
        .truncRec_squash r (hA.sigWeaken hS) (hC.sigWeaken hS) (hf.sigWeaken hS) (hsq.sigWeaken hS)
          (hx.sigWeaken hS) (hy.sigWeaken hS)
    | _, _, _, _, _, _, _, .truncRec_fhcom hA hC hf hsq ht ha hcap =>
        .truncRec_fhcom (hA.sigWeaken hS) (hC.sigWeaken hS) (hf.sigWeaken hS) (hsq.sigWeaken hS)
          (ht.sigWeaken hS) (ha.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .truncRec_cong hA hCwf hC hf hsq hx =>
        .truncRec_cong (hA.sigWeaken hS) (hCwf.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hsq.sigWeaken hS) (hx.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeTrunc_refl hrr' hA hb =>
        .coeTrunc_refl hrr' (hA.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc hA ha => .coeTrunc_inTrunc (hA.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeTrunc_squash hA hx hy =>
        .coeTrunc_squash (hA.sigWeaken hS) (hx.sigWeaken hS) (hy.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeTrunc_fhcom hA hv hc hcap =>
        .coeTrunc_fhcom (hA.sigWeaken hS) (hv.sigWeaken hS) (hc.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeTrunc_cong hA hr hr' hb =>
        .coeTrunc_cong (hA.sigWeaken hS) hr hr' (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_trunc hA hu hb hcap =>
        .com_trunc (hA.sigWeaken hS) (hu.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cTrunc ha => .lift_cTrunc (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .cTrunc_cong ha => .cTrunc_cong (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .id_inj_left h => .id_inj_left (h.sigWeaken hS)
    | _, _, _, _, _, _, _, .id_inj_right h => .id_inj_right (h.sigWeaken hS)
    | _, _, _, _, _, _, _, .idIn_cong hA h0 h1 hφ hp hc =>
        .idIn_cong (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS) hφ (hp.sigWeaken hS) (hc.sigWeaken hS)
    | _, _, _, _, _, _, _, .idRec_idIn hA h0 h1 hC hd hp hc =>
        .idRec_idIn (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
          (hC.sigWeaken hS) (hd.sigWeaken hS) (hp.sigWeaken hS) (hc.sigWeaken hS)
    | _, _, _, _, _, _, _, .idRec_fhcom hA h0 h1 hC hd ht ha hcap =>
        .idRec_fhcom (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
          (hC.sigWeaken hS) (hd.sigWeaken hS) (ht.sigWeaken hS) (ha.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .idRec_cong hAwf hA h0wf h0 hCwf hC hd he =>
        .idRec_cong (hAwf.sigWeaken hS) (hA.sigWeaken hS) (h0wf.sigWeaken hS) (h0.sigWeaken hS)
          (hCwf.sigWeaken hS) (hC.sigWeaken hS) (hd.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeId_refl hrr' hA h0 h1 hb =>
        .coeId_refl hrr' (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeId_idIn hA h0 h1 hp hc =>
        .coeId_idIn (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS) (hp.sigWeaken hS) (hc.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeId_fhcom hA h0 h1 hv hc hcap =>
        .coeId_fhcom (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
          (hv.sigWeaken hS) (hc.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeId_cong hA h0 h1 hr hr' hb =>
        .coeId_cong (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS) hr hr' (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_id hA h0 h1 hu hb hcap =>
        .com_id (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
          (hu.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cId ha h0 h1 => .lift_cId (ha.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .cId_cong ha h0 h1 => .cId_cong (ha.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .quotIn_cong hA hR ha => .quotIn_cong (hA.sigWeaken hS) (hR.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .quotEq_zero hA hR h0 h1 hrel =>
        .quotEq_zero (hA.sigWeaken hS) (hR.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS) (hrel.sigWeaken hS)
    | _, _, _, _, _, _, _, .quotEq_one hA hR h0 h1 hrel =>
        .quotEq_one (hA.sigWeaken hS) (hR.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS) (hrel.sigWeaken hS)
    | _, _, _, _, _, _, _, .quotEq_cong hA hR h0 h1 hrel hr =>
        .quotEq_cong (hA.sigWeaken hS) (hR.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS) (hrel.sigWeaken hS) hr
    | _, _, _, _, _, _, _, .quotTrunc_r0 s hx hy hp hq =>
        .quotTrunc_r0 s (hx.sigWeaken hS) (hy.sigWeaken hS) (hp.sigWeaken hS) (hq.sigWeaken hS)
    | _, _, _, _, _, _, _, .quotTrunc_r1 s hx hy hp hq =>
        .quotTrunc_r1 s (hx.sigWeaken hS) (hy.sigWeaken hS) (hp.sigWeaken hS) (hq.sigWeaken hS)
    | _, _, _, _, _, _, _, .quotTrunc_s0 r hx hy hp hq =>
        .quotTrunc_s0 r (hx.sigWeaken hS) (hy.sigWeaken hS) (hp.sigWeaken hS) (hq.sigWeaken hS)
    | _, _, _, _, _, _, _, .quotTrunc_s1 r hx hy hp hq =>
        .quotTrunc_s1 r (hx.sigWeaken hS) (hy.sigWeaken hS) (hp.sigWeaken hS) (hq.sigWeaken hS)
    | _, _, _, _, _, _, _, .quotTrunc_cong hx hy hp hq hr hs =>
        .quotTrunc_cong (hx.sigWeaken hS) (hy.sigWeaken hS) (hp.sigWeaken hS) (hq.sigWeaken hS) hr hs
    | _, _, _, _, _, _, _, .quotRec_quotIn hA hR hC hf heq htr ha =>
        .quotRec_quotIn (hA.sigWeaken hS) (hR.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (heq.sigWeaken hS) (htr.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .quotRec_quotEq r hA hR hC hf heq htr h0 h1 hrel =>
        .quotRec_quotEq r (hA.sigWeaken hS) (hR.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (heq.sigWeaken hS) (htr.sigWeaken hS)
          (h0.sigWeaken hS) (h1.sigWeaken hS) (hrel.sigWeaken hS)
    | _, _, _, _, _, _, _, .quotRec_quotTrunc r s hA hR hC hf heq htr hx hy hp hq =>
        .quotRec_quotTrunc r s (hA.sigWeaken hS) (hR.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (heq.sigWeaken hS) (htr.sigWeaken hS)
          (hx.sigWeaken hS) (hy.sigWeaken hS) (hp.sigWeaken hS) (hq.sigWeaken hS)
    | _, _, _, _, _, _, _, .quotRec_fhcom hA hR hC hf heq htr ht ha hcap =>
        .quotRec_fhcom (hA.sigWeaken hS) (hR.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (heq.sigWeaken hS) (htr.sigWeaken hS)
          (ht.sigWeaken hS) (ha.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .quotRec_cong hA hR hCwf hC hf heq htr hx =>
        .quotRec_cong (hA.sigWeaken hS) (hR.sigWeaken hS) (hCwf.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (heq.sigWeaken hS) (htr.sigWeaken hS) (hx.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeQuot_refl hrr' hA hR hb =>
        .coeQuot_refl hrr' (hA.sigWeaken hS) (hR.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeQuot_quotIn hA hR ha =>
        .coeQuot_quotIn (hA.sigWeaken hS) (hR.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeQuot_quotEq hA hR h0 h1 hrel =>
        .coeQuot_quotEq (hA.sigWeaken hS) (hR.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS) (hrel.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeQuot_quotTrunc hA hR hx hy hp hq =>
        .coeQuot_quotTrunc (hA.sigWeaken hS) (hR.sigWeaken hS)
          (hx.sigWeaken hS) (hy.sigWeaken hS) (hp.sigWeaken hS) (hq.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeQuot_fhcom hA hR hv hc hcap =>
        .coeQuot_fhcom (hA.sigWeaken hS) (hR.sigWeaken hS) (hv.sigWeaken hS) (hc.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .coeQuot_cong hAwf hA hR hr hr' hb =>
        .coeQuot_cong (hAwf.sigWeaken hS) (hA.sigWeaken hS) (hR.sigWeaken hS) hr hr' (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_quot hA hR hu hb hcap =>
        .com_quot (hA.sigWeaken hS) (hR.sigWeaken hS) (hu.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cQuot ha hr => .lift_cQuot (ha.sigWeaken hS) (hr.sigWeaken hS)
    | _, _, _, _, _, _, _, .cQuot_cong hawf ha hr =>
        .cQuot_cong (hawf.sigWeaken hS) (ha.sigWeaken hS) (hr.sigWeaken hS)
    | _, _, _, _, _, _, _, .pushout_inj_f h => .pushout_inj_f (h.sigWeaken hS)
    | _, _, _, _, _, _, _, .pushout_inj_g h => .pushout_inj_g (h.sigWeaken hS)
    | _, _, _, _, _, _, _, .inlP_cong hA hB hC hf hg ha =>
        .inlP_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .inrP_cong hA hB hC hf hg hb =>
        .inrP_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .glueP_zero hA hB hC hf hg hc =>
        .glueP_zero (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hc.sigWeaken hS)
    | _, _, _, _, _, _, _, .glueP_one hA hB hC hf hg hc =>
        .glueP_one (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hc.sigWeaken hS)
    | _, _, _, _, _, _, _, .glueP_cong hA hB hC hf hg hc hr =>
        .glueP_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hc.sigWeaken hS) hr
    | _, _, _, _, _, _, _, .pushoutRec_inlP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ha =>
        .pushoutRec_inlP (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hM.sigWeaken hS)
          (hfl.sigWeaken hS) (hfr.sigWeaken hS) (hfg.sigWeaken hS)
          (hfg0.sigWeaken hS) (hfg1.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .pushoutRec_inrP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hb =>
        .pushoutRec_inrP (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hM.sigWeaken hS)
          (hfl.sigWeaken hS) (hfr.sigWeaken hS) (hfg.sigWeaken hS)
          (hfg0.sigWeaken hS) (hfg1.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .pushoutRec_glueP r hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hc =>
        .pushoutRec_glueP r (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hM.sigWeaken hS)
          (hfl.sigWeaken hS) (hfr.sigWeaken hS) (hfg.sigWeaken hS)
          (hfg0.sigWeaken hS) (hfg1.sigWeaken hS) (hc.sigWeaken hS)
    | _, _, _, _, _, _, _, .pushoutRec_fhcom hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ht ha hcap =>
        .pushoutRec_fhcom (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hM.sigWeaken hS)
          (hfl.sigWeaken hS) (hfr.sigWeaken hS) (hfg.sigWeaken hS)
          (hfg0.sigWeaken hS) (hfg1.sigWeaken hS)
          (ht.sigWeaken hS) (ha.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .pushoutRec_cong hA hB hC hf hg hMwf hM hfl hfr hfg hfg0 hfg1 hx =>
        .pushoutRec_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hMwf.sigWeaken hS) (hM.sigWeaken hS)
          (hfl.sigWeaken hS) (hfr.sigWeaken hS) (hfg.sigWeaken hS)
          (hfg0.sigWeaken hS) (hfg1.sigWeaken hS) (hx.sigWeaken hS)
    | _, _, _, _, _, _, _, .coePushout_refl hrr' hA hB hC hf hg hb =>
        .coePushout_refl hrr' (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .coePushout_inlP hA hB hC hf hg ha =>
        .coePushout_inlP (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .coePushout_inrP hA hB hC hf hg hb =>
        .coePushout_inrP (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .coePushout_glueP hA hB hC hf hg hc =>
        .coePushout_glueP (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hc.sigWeaken hS)
    | _, _, _, _, _, _, _, .coePushout_fhcom hA hB hC hf hg hv hc hcap =>
        .coePushout_fhcom (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hv.sigWeaken hS) (hc.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .coePushout_cong hA hB hC hf hg hr hr' hb =>
        .coePushout_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) hr hr' (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_pushout hA hB hC hf hg hu hb hcap =>
        .com_pushout (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS) (hu.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cPushout ha hb hc hf hg =>
        .lift_cPushout (ha.sigWeaken hS) (hb.sigWeaken hS) (hc.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS)
    | _, _, _, _, _, _, _, .cPushout_cong ha hb hc hf hg =>
        .cPushout_cong (ha.sigWeaken hS) (hb.sigWeaken hS) (hc.sigWeaken hS)
          (hf.sigWeaken hS) (hg.sigWeaken hS)
end

/-! ## 2. `SigWf` Declaration Lookup Lemmas -/

theorem SigWf.lookup_tyWf : ∀ {S : Sig} {c : DeclId} {decl : Decl},
    SigWf S → S.lookup c = some decl → TyWf S [] .nil decl.ty
  | _, _, _, .nil, h => by simp [Sig.lookup_nil] at h
  | _, c, _, .defDecl (S := S) hS _ _ hA _, h => by
      by_cases hc : c = S.len
      · subst hc; rw [Sig.lookup_snoc_eq] at h; cases h; exact hA.sigWeaken (SigPrefix.snoc S _)
      · rw [Sig.lookup_snoc_of_ne hc] at h; exact (hS.lookup_tyWf h).sigWeaken (SigPrefix.snoc S _)
  | _, c, _, .opaqueDecl (S := S) hS _ _ hA _, h => by
      by_cases hc : c = S.len
      · subst hc; rw [Sig.lookup_snoc_eq] at h; cases h; exact hA.sigWeaken (SigPrefix.snoc S _)
      · rw [Sig.lookup_snoc_of_ne hc] at h; exact (hS.lookup_tyWf h).sigWeaken (SigPrefix.snoc S _)
  | _, c, _, .axiomDecl (S := S) hS _ hA, h => by
      by_cases hc : c = S.len
      · subst hc; rw [Sig.lookup_snoc_eq] at h; cases h; exact hA.sigWeaken (SigPrefix.snoc S _)
      · rw [Sig.lookup_snoc_of_ne hc] at h; exact (hS.lookup_tyWf h).sigWeaken (SigPrefix.snoc S _)

theorem SigWf.lookup_def_hasType : ∀ {S : Sig} {c : DeclId} {A : Ty 0 0} {body : Tm 0 0} {u : Nat},
    SigWf S → S.lookup c = some ⟨A, .defDecl body, u⟩ → HasType S [] .nil body A
  | _, _, _, _, _, .nil, h => by simp [Sig.lookup_nil] at h
  | _, c, _, _, _, .defDecl (S := S) hS _ _ _ hbody, h => by
      by_cases hc : c = S.len
      · subst hc; rw [Sig.lookup_snoc_eq] at h; cases h; exact hbody.sigWeaken (SigPrefix.snoc S _)
      · rw [Sig.lookup_snoc_of_ne hc] at h; exact (hS.lookup_def_hasType h).sigWeaken (SigPrefix.snoc S _)
  | _, c, _, _, _, .opaqueDecl (S := S) hS _ _ _ _, h => by
      by_cases hc : c = S.len
      · subst hc; rw [Sig.lookup_snoc_eq] at h; cases h
      · rw [Sig.lookup_snoc_of_ne hc] at h; exact (hS.lookup_def_hasType h).sigWeaken (SigPrefix.snoc S _)
  | _, c, _, _, _, .axiomDecl (S := S) hS _ _, h => by
      by_cases hc : c = S.len
      · subst hc; rw [Sig.lookup_snoc_eq] at h; cases h
      · rw [Sig.lookup_snoc_of_ne hc] at h; exact (hS.lookup_def_hasType h).sigWeaken (SigPrefix.snoc S _)

theorem SigWf.lookup_lvlScoped : ∀ {S : Sig} {c : DeclId} {decl : Decl},
    SigWf S → S.lookup c = some decl → decl.lvlScoped = true
  | _, _, _, .nil, h => by simp [Sig.lookup_nil] at h
  | _, c, _, .defDecl (S := S) hS hAs hBs _ _, h => by
      by_cases hc : c = S.len
      · subst hc; rw [Sig.lookup_snoc_eq] at h; cases h; simp [Decl.lvlScoped, hAs, hBs]
      · rw [Sig.lookup_snoc_of_ne hc] at h; exact hS.lookup_lvlScoped h
  | _, c, _, .opaqueDecl (S := S) hS hAs hBs _ _, h => by
      by_cases hc : c = S.len
      · subst hc; rw [Sig.lookup_snoc_eq] at h; cases h; simp [Decl.lvlScoped, hAs, hBs]
      · rw [Sig.lookup_snoc_of_ne hc] at h; exact hS.lookup_lvlScoped h
  | _, c, _, .axiomDecl (S := S) hS hAs _, h => by
      by_cases hc : c = S.len
      · subst hc; rw [Sig.lookup_snoc_eq] at h; cases h; simp [Decl.lvlScoped, hAs]
      · rw [Sig.lookup_snoc_of_ne hc] at h; exact hS.lookup_lvlScoped h

/-! ## 3. Face-Context Cut & Weakening (`faceCut`, `faceWeaken`, `faceCons`) -/

set_option maxHeartbeats 2400000 in
mutual
  theorem CtxWf.faceCut {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWf S Φ Γ → ∀ {Ψ : FaceCtx d}, FaceEntails Ψ Φ → CtxWf S Ψ Γ
    | _, _, _, _, .nil, _, _ => .nil
    | _, _, _, _, .snoc hΓ hA, _, hΨ => .snoc (hΓ.faceCut hΨ) (hA.faceCut hΨ)

  theorem TyWf.faceCut {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A → ∀ {Ψ : FaceCtx d}, FaceEntails Ψ Φ → TyWf S Ψ Γ A
    | _, _, _, _, _, .empty hΓ, _, hΨ => .empty (hΓ.faceCut hΨ)
    | _, _, _, _, _, .unit hΓ, _, hΨ => .unit (hΓ.faceCut hΨ)
    | _, _, _, _, _, .bool hΓ, _, hΨ => .bool (hΓ.faceCut hΨ)
    | _, _, _, _, _, .nat hΓ, _, hΨ => .nat (hΓ.faceCut hΨ)
    | _, _, _, _, _, .sum hA hB, _, hΨ => .sum (hA.faceCut hΨ) (hB.faceCut hΨ)
    | _, _, _, _, _, .pi hA hB, _, hΨ => .pi (hA.faceCut hΨ) (hB.faceCut hΨ)
    | _, _, _, _, _, .sigma hA hB, _, hΨ => .sigma (hA.faceCut hΨ) (hB.faceCut hΨ)
    | _, _, _, _, _, .pathP hA h0 h1, _, hΨ => .pathP (hA.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, .u l hΓ, _, hΨ => .u l (hΓ.faceCut hΨ)
    | _, _, _, _, _, .el ha, _, hΨ => .el (ha.faceCut hΨ)
    | _, _, _, _, _, .glue hT hB he, _, hΨ => .glue (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, .list hA, _, hΨ => .list (hA.faceCut hΨ)
    | _, _, _, _, _, .s1 hΓ, _, hΨ => .s1 (hΓ.faceCut hΨ)
    | _, _, _, _, _, .susp hA, _, hΨ => .susp (hA.faceCut hΨ)
    | _, _, _, _, _, .trunc hA, _, hΨ => .trunc (hA.faceCut hΨ)
    | _, _, _, _, _, .id hA h0 h1, _, hΨ => .id (hA.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, .quot hA hR, _, hΨ => .quot (hA.faceCut hΨ) (hR.faceCut hΨ)
    | _, _, _, _, _, .pushout hA hB hC hf hg, _, hΨ =>
        .pushout (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ) (hf.faceCut hΨ) (hg.faceCut hΨ)

  theorem HasType.faceCut {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A → ∀ {Ψ : FaceCtx d}, FaceEntails Ψ Φ → HasType S Ψ Γ t A
    | _, _, _, _, _, _, .var hΓ x, _, hΨ => .var (hΓ.faceCut hΨ) x
    | _, _, _, _, _, _, .const hΓ hc hlen, _, hΨ => .const (hΓ.faceCut hΨ) hc hlen
    | _, _, _, _, _, _, .emptyRec hC ht, _, hΨ => .emptyRec (hC.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, .tt hΓ, _, hΨ => .tt (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .true hΓ, _, hΨ => .true (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .false hΓ, _, hΨ => .false (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .boolRec hC ht h0 h1, _, hΨ => .boolRec (hC.faceCut hΨ) (ht.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, .zero hΓ, _, hΨ => .zero (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .natLit k hΓ, _, hΨ => .natLit k (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .succ ht, _, hΨ => .succ (ht.faceCut hΨ)
    | _, _, _, _, _, _, .natRec hC hz hs ht, _, hΨ => .natRec (hC.faceCut hΨ) (hz.faceCut hΨ) (hs.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, .inl hA hB ht, _, hΨ => .inl (hA.faceCut hΨ) (hB.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, .inr hA hB hu, _, hΨ => .inr (hA.faceCut hΨ) (hB.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht, _, hΨ =>
        .sumRec (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ) (hu.faceCut hΨ) (hv.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, .lam hA ht, _, hΨ => .lam (hA.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, .app hf hu, _, hΨ => .app (hf.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, .pair hA hB ht hu, _, hΨ => .pair (hA.faceCut hΨ) (hB.faceCut hΨ) (ht.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, .fst hp, _, hΨ => .fst (hp.faceCut hΨ)
    | _, _, _, _, _, _, .snd hp, _, hΨ => .snd (hp.faceCut hΨ)
    | _, _, _, _, _, _, .plam hA ht h0 h1, _, hΨ => .plam (hA.faceCut hΨ.lift) (ht.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, .papp hp r, _, hΨ => .papp (hp.faceCut hΨ) r
    | _, _, _, _, _, _, .abort hbot hA, _, hΨ => .abort (hbot.cut_all hΨ) (hA.faceCut hΨ)
    | _, _, _, _, _, _, .split hcov hA ht hu hov, _, hΨ =>
        .split (hcov.cut_all hΨ) (hA.faceCut hΨ) (ht.faceCut hΨ.cons) (hu.faceCut hΨ.cons) (hov.faceCut hΨ.cons.cons)
    | _, _, _, _, _, _, .com hA ht hb hcap, _, hΨ =>
        .com (hA.faceCut hΨ.lift) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, .fhcom hd hA ht hb hcap, _, hΨ =>
        .fhcom hd (hA.faceCut hΨ) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, .ann hA ht, _, hΨ => .ann (hA.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, .cEmpty l hΓ, _, hΨ => .cEmpty l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .cUnit l hΓ, _, hΨ => .cUnit l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .cBool l hΓ, _, hΨ => .cBool l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .cNat l hΓ, _, hΨ => .cNat l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .cU hjl hΓ, _, hΨ => .cU hjl (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .cSum ha hb, _, hΨ => .cSum (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .cPi ha hb, _, hΨ => .cPi (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .cSigma ha hb, _, hΨ => .cSigma (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .cPathP ha h0 h1, _, hΨ => .cPathP (ha.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, .cGlue ht hb he, _, hΨ => .cGlue (ht.faceCut hΨ.cons) (hb.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, .lift ha, _, hΨ => .lift (ha.faceCut hΨ)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd, _, hΨ =>
        .glueTm (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (ht.faceCut hΨ.cons) (ha.faceCut hΨ) (hbd.faceCut hΨ.cons)
    | _, _, _, _, _, _, .unglue hT hB he hg, _, hΨ =>
        .unglue (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (hg.faceCut hΨ)
    | _, _, _, _, _, _, .nil hA, _, hΨ => .nil (hA.faceCut hΨ)
    | _, _, _, _, _, _, .cons hh ht, _, hΨ => .cons (hh.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, .listRec hA hC hz hc hxs, _, hΨ =>
        .listRec (hA.faceCut hΨ) (hC.faceCut hΨ) (hz.faceCut hΨ) (hc.faceCut hΨ) (hxs.faceCut hΨ)
    | _, _, _, _, _, _, .cList ha, _, hΨ => .cList (ha.faceCut hΨ)
    | _, _, _, _, _, _, .base hΓ, _, hΨ => .base (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .loop r hΓ, _, hΨ => .loop r (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx, _, hΨ =>
        .s1Rec (hC.faceCut hΨ) (hb.faceCut hΨ) (hl.faceCut hΨ.lift)
          (hl0.faceCut hΨ) (hl1.faceCut hΨ) (hx.faceCut hΨ)
    | _, _, _, _, _, _, .cS1 l hΓ, _, hΨ => .cS1 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .north hA, _, hΨ => .north (hA.faceCut hΨ)
    | _, _, _, _, _, _, .south hA, _, hΨ => .south (hA.faceCut hΨ)
    | _, _, _, _, _, _, .merid r ha, _, hΨ => .merid r (ha.faceCut hΨ)
    | _, _, _, _, _, _, .suspRec hA hC hn hs hm hm0 hm1 hx, _, hΨ =>
        .suspRec (hA.faceCut hΨ) (hC.faceCut hΨ) (hn.faceCut hΨ) (hs.faceCut hΨ)
          (hm.faceCut hΨ.lift) (hm0.faceCut hΨ) (hm1.faceCut hΨ) (hx.faceCut hΨ)
    | _, _, _, _, _, _, .coeSusp hA hb, _, hΨ => .coeSusp (hA.faceCut hΨ.lift) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .cSusp ha, _, hΨ => .cSusp (ha.faceCut hΨ)
    | _, _, _, _, _, _, .inTrunc ha, _, hΨ => .inTrunc (ha.faceCut hΨ)
    | _, _, _, _, _, _, .squash r hx hy, _, hΨ => .squash r (hx.faceCut hΨ) (hy.faceCut hΨ)
    | _, _, _, _, _, _, .truncRec hA hC hf hsq hx, _, hΨ =>
        .truncRec (hA.faceCut hΨ) (hC.faceCut hΨ) (hf.faceCut hΨ) (hsq.faceCut hΨ) (hx.faceCut hΨ)
    | _, _, _, _, _, _, .coeTrunc hA hb, _, hΨ => .coeTrunc (hA.faceCut hΨ.lift) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .cTrunc ha, _, hΨ => .cTrunc (ha.faceCut hΨ)
    | _, _, _, _, _, _, .idIn hA h0 h1 hp hc, _, hΨ =>
        .idIn (hA.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ) (hp.faceCut hΨ) (hc.faceCut hΨ.lift.cons)
    | _, _, _, _, _, _, .idRec hA h0 hC hd he, _, hΨ =>
        .idRec (hA.faceCut hΨ) (h0.faceCut hΨ) (hC.faceCut hΨ) (hd.faceCut hΨ) (he.faceCut hΨ)
    | _, _, _, _, _, _, .coeId hA h0 h1 hb, _, hΨ =>
        .coeId (hA.faceCut hΨ.lift) (h0.faceCut hΨ.lift) (h1.faceCut hΨ.lift) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .cId ha h0 h1, _, hΨ => .cId (ha.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, .quotIn hA hR ha, _, hΨ => .quotIn (hA.faceCut hΨ) (hR.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, .quotEq r hA hR h0 h1 hrel, _, hΨ =>
        .quotEq r (hA.faceCut hΨ) (hR.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ) (hrel.faceCut hΨ)
    | _, _, _, _, _, _, .quotTrunc r s hx hy hp hq, _, hΨ =>
        .quotTrunc r s (hx.faceCut hΨ) (hy.faceCut hΨ) (hp.faceCut hΨ) (hq.faceCut hΨ)
    | _, _, _, _, _, _, .quotRec hA hR hC hf heq htr hx, _, hΨ =>
        .quotRec (hA.faceCut hΨ) (hR.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (heq.faceCut hΨ) (htr.faceCut hΨ) (hx.faceCut hΨ)
    | _, _, _, _, _, _, .coeQuot hA hR hb, _, hΨ =>
        .coeQuot (hA.faceCut hΨ.lift) (hR.faceCut hΨ.lift) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .cQuot ha hr, _, hΨ => .cQuot (ha.faceCut hΨ) (hr.faceCut hΨ)
    | _, _, _, _, _, _, .inlP hA hB hC hf hg ha, _, hΨ =>
        .inlP (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, .inrP hA hB hC hf hg hb, _, hΨ =>
        .inrP (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .glueP r hA hB hC hf hg hc, _, hΨ =>
        .glueP r (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (hc.faceCut hΨ)
    | _, _, _, _, _, _, .pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hx, _, hΨ =>
        .pushoutRec (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (hM.faceCut hΨ)
          (hfl.faceCut hΨ) (hfr.faceCut hΨ) (hfg.faceCut hΨ.lift)
          (hfg0.faceCut hΨ) (hfg1.faceCut hΨ) (hx.faceCut hΨ)
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb, _, hΨ =>
        .coePushout (hA.faceCut hΨ.lift) (hB.faceCut hΨ.lift) (hC.faceCut hΨ.lift)
          (hf.faceCut hΨ.lift) (hg.faceCut hΨ.lift) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .cPushout ha hb hc hf hg, _, hΨ =>
        .cPushout (ha.faceCut hΨ) (hb.faceCut hΨ) (hc.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ)
    | _, _, _, _, _, _, .conv ht hAB, _, hΨ => .conv (ht.faceCut hΨ) (hAB.faceCut hΨ)

  theorem TyEq.faceCut {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEq S Φ Γ A B → ∀ {Ψ : FaceCtx d}, FaceEntails Ψ Φ → TyEq S Ψ Γ A B
    | _, _, _, _, _, _, .refl hA, _, hΨ => .refl (hA.faceCut hΨ)
    | _, _, _, _, _, _, .sym h', _, hΨ => .sym (h'.faceCut hΨ)
    | _, _, _, _, _, _, .trans h1 h2, _, hΨ => .trans (h1.faceCut hΨ) (h2.faceCut hΨ)
    | _, _, _, _, _, _, .absurd hbot hA hB, _, hΨ => .absurd (hbot.cut_all hΨ) (hA.faceCut hΨ) (hB.faceCut hΨ)
    | _, _, _, _, _, _, .split hcov hA hB h1 h2, _, hΨ =>
        .split (hcov.cut_all hΨ) (hA.faceCut hΨ) (hB.faceCut hΨ) (h1.faceCut hΨ.cons) (h2.faceCut hΨ.cons)
    | _, _, _, _, _, _, .sum hA hB, _, hΨ => .sum (hA.faceCut hΨ) (hB.faceCut hΨ)
    | _, _, _, _, _, _, .pi hAwf hA hB, _, hΨ => .pi (hAwf.faceCut hΨ) (hA.faceCut hΨ) (hB.faceCut hΨ)
    | _, _, _, _, _, _, .sigma hAwf hA hB, _, hΨ => .sigma (hAwf.faceCut hΨ) (hA.faceCut hΨ) (hB.faceCut hΨ)
    | _, _, _, _, _, _, .pathP hA h0 h1, _, hΨ => .pathP (hA.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, .u_cong hΓ hEq, _, hΨ => .u_cong (hΓ.faceCut hΨ) hEq
    | _, _, _, _, _, _, .el_cong ha, _, hΨ => .el_cong (ha.faceCut hΨ)
    | _, _, _, _, _, _, .el_cEmpty l hΓ, _, hΨ => .el_cEmpty l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .el_cUnit l hΓ, _, hΨ => .el_cUnit l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .el_cBool l hΓ, _, hΨ => .el_cBool l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .el_cNat l hΓ, _, hΨ => .el_cNat l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .el_cU hjl hΓ, _, hΨ => .el_cU hjl (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .el_cSum ha hb, _, hΨ => .el_cSum (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .el_cPi ha hb, _, hΨ => .el_cPi (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .el_cSigma ha hb, _, hΨ => .el_cSigma (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .el_cPathP ha h0 h1, _, hΨ => .el_cPathP (ha.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, .el_cGlue ht hb he, _, hΨ => .el_cGlue (ht.faceCut hΨ.cons) (hb.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, .el_lift ha, _, hΨ => .el_lift (ha.faceCut hΨ)
    | _, _, _, _, _, _, .glue_face hφ hT hB he, _, hΨ =>
        .glue_face (hφ.cut_all hΨ) (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, .glue_cong hφ hT hB he, _, hΨ =>
        .glue_cong (hφ.cut_all hΨ) (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, .sum_inj_l h, _, hΨ => .sum_inj_l (h.faceCut hΨ)
    | _, _, _, _, _, _, .sum_inj_r h, _, hΨ => .sum_inj_r (h.faceCut hΨ)
    | _, _, _, _, _, _, .pi_inj_dom h, _, hΨ => .pi_inj_dom (h.faceCut hΨ)
    | _, _, _, _, _, _, .pi_inj_cod h ha, _, hΨ => .pi_inj_cod (h.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, .sigma_inj_dom h, _, hΨ => .sigma_inj_dom (h.faceCut hΨ)
    | _, _, _, _, _, _, .sigma_inj_cod h ha, _, hΨ => .sigma_inj_cod (h.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, .pathP_inj_ty r h, _, hΨ => .pathP_inj_ty r (h.faceCut hΨ)
    | _, _, _, _, _, _, .u_pred_inj h, _, hΨ => .u_pred_inj (h.faceCut hΨ)
    | _, _, _, _, _, _, .u_succ_cong h, _, hΨ => .u_succ_cong (h.faceCut hΨ)
    | _, _, _, _, _, _, .u_lmax_cong h1 h2, _, hΨ => .u_lmax_cong (h1.faceCut hΨ) (h2.faceCut hΨ)
    | _, _, _, _, _, _, .list h, _, hΨ => .list (h.faceCut hΨ)
    | _, _, _, _, _, _, .el_cList ha, _, hΨ => .el_cList (ha.faceCut hΨ)
    | _, _, _, _, _, _, .list_inj h, _, hΨ => .list_inj (h.faceCut hΨ)
    | _, _, _, _, _, _, .el_cS1 l hΓ, _, hΨ => .el_cS1 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .susp h, _, hΨ => .susp (h.faceCut hΨ)
    | _, _, _, _, _, _, .el_cSusp ha, _, hΨ => .el_cSusp (ha.faceCut hΨ)
    | _, _, _, _, _, _, .susp_inj h, _, hΨ => .susp_inj (h.faceCut hΨ)
    | _, _, _, _, _, _, .trunc h, _, hΨ => .trunc (h.faceCut hΨ)
    | _, _, _, _, _, _, .el_cTrunc ha, _, hΨ => .el_cTrunc (ha.faceCut hΨ)
    | _, _, _, _, _, _, .trunc_inj h, _, hΨ => .trunc_inj (h.faceCut hΨ)
    | _, _, _, _, _, _, .id hA h0 h1, _, hΨ => .id (hA.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, .el_cId ha h0 h1, _, hΨ => .el_cId (ha.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, .id_inj_ty h, _, hΨ => .id_inj_ty (h.faceCut hΨ)
    | _, _, _, _, _, _, .quot hAwf hA hR, _, hΨ => .quot (hAwf.faceCut hΨ) (hA.faceCut hΨ) (hR.faceCut hΨ)
    | _, _, _, _, _, _, .el_cQuot ha hr, _, hΨ => .el_cQuot (ha.faceCut hΨ) (hr.faceCut hΨ)
    | _, _, _, _, _, _, .quot_inj_A h, _, hΨ => .quot_inj_A (h.faceCut hΨ)
    | _, _, _, _, _, _, .quot_inj_R h h0 h1, _, hΨ => .quot_inj_R (h.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, .pushout hA hB hC hf hg, _, hΨ =>
        .pushout (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ) (hf.faceCut hΨ) (hg.faceCut hΨ)
    | _, _, _, _, _, _, .el_cPushout ha hb hc hf hg, _, hΨ =>
        .el_cPushout (ha.faceCut hΨ) (hb.faceCut hΨ) (hc.faceCut hΨ) (hf.faceCut hΨ) (hg.faceCut hΨ)
    | _, _, _, _, _, _, .pushout_inj_A h, _, hΨ => .pushout_inj_A (h.faceCut hΨ)
    | _, _, _, _, _, _, .pushout_inj_B h, _, hΨ => .pushout_inj_B (h.faceCut hΨ)
    | _, _, _, _, _, _, .pushout_inj_C h, _, hΨ => .pushout_inj_C (h.faceCut hΨ)

  theorem TmEq.faceCut {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEq S Φ Γ t u A → ∀ {Ψ : FaceCtx d}, FaceEntails Ψ Φ → TmEq S Ψ Γ t u A
    | _, _, _, _, _, _, _, .refl ht, _, hΨ => .refl (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .sym h', _, hΨ => .sym (h'.faceCut hΨ)
    | _, _, _, _, _, _, _, .trans h1 h2, _, hΨ => .trans (h1.faceCut hΨ) (h2.faceCut hΨ)
    | _, _, _, _, _, _, _, .conv h' hAB, _, hΨ => .conv (h'.faceCut hΨ) (hAB.faceCut hΨ)
    | _, _, _, _, _, _, _, .absurd hbot ht hu, _, hΨ => .absurd (hbot.cut_all hΨ) (ht.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, _, .split hcov ht hu h1 h2, _, hΨ =>
        .split (hcov.cut_all hΨ) (ht.faceCut hΨ) (hu.faceCut hΨ) (h1.faceCut hΨ.cons) (h2.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .const_delta hΓ hc hlen, _, hΨ => .const_delta (hΓ.faceCut hΨ) hc hlen
    | _, _, _, _, _, _, _, .const_cong hΓ hc hlen hEq, _, hΨ => .const_cong (hΓ.faceCut hΨ) hc hlen hEq
    | _, _, _, _, _, _, _, .ann_beta hA ht, _, hΨ => .ann_beta (hA.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .unit_eta ht hu, _, hΨ => .unit_eta (ht.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1, _, hΨ => .boolRec_true (hC.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1, _, hΨ => .boolRec_false (hC.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .natLit_zero hΓ, _, hΨ => .natLit_zero (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .natLit_succ k hΓ, _, hΨ => .natLit_succ k (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .natRec_zero hC hz hs, _, hΨ => .natRec_zero (hC.faceCut hΨ) (hz.faceCut hΨ) (hs.faceCut hΨ)
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht, _, hΨ =>
        .natRec_succ (hC.faceCut hΨ) (hz.faceCut hΨ) (hs.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .sumRec_inl hA hB hC hu hv ha, _, hΨ =>
        .sumRec_inl (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hu.faceCut hΨ) (hv.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .sumRec_inr hA hB hC hu hv hb, _, hΨ =>
        .sumRec_inr (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hu.faceCut hΨ) (hv.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .pi_beta hA ht hu, _, hΨ => .pi_beta (hA.faceCut hΨ) (ht.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, _, .pi_eta hA hf hg h', _, hΨ => .pi_eta (hA.faceCut hΨ) (hf.faceCut hΨ) (hg.faceCut hΨ) (h'.faceCut hΨ)
    | _, _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu, _, hΨ =>
        .sigma_fst_beta (hA.faceCut hΨ) (hB.faceCut hΨ) (ht.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu, _, hΨ =>
        .sigma_snd_beta (hA.faceCut hΨ) (hB.faceCut hΨ) (ht.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, _, .sigma_eta hp hq hfst hsnd, _, hΨ =>
        .sigma_eta (hp.faceCut hΨ) (hq.faceCut hΨ) (hfst.faceCut hΨ) (hsnd.faceCut hΨ)
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 h1, _, hΨ =>
        .papp_plam r (hA.faceCut hΨ.lift) (ht.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .papp_zero hp, _, hΨ => .papp_zero (hp.faceCut hΨ)
    | _, _, _, _, _, _, _, .papp_one hp, _, hΨ => .papp_one (hp.faceCut hΨ)
    | _, _, _, _, _, _, _, .pathP_eta hp hq h', _, hΨ => .pathP_eta (hp.faceCut hΨ) (hq.faceCut hΨ) (h'.faceCut hΨ.lift)
    | _, _, _, _, _, _, _, .split_l hφ hA ht hu hov, _, hΨ =>
        .split_l (hφ.cut_all hΨ) (hA.faceCut hΨ) (ht.faceCut hΨ.cons) (hu.faceCut hΨ.cons) (hov.faceCut hΨ.cons.cons)
    | _, _, _, _, _, _, _, .split_r hψ hA ht hu hov, _, hΨ =>
        .split_r (hψ.cut_all hΨ) (hA.faceCut hΨ) (ht.faceCut hΨ.cons) (hu.faceCut hΨ.cons) (hov.faceCut hΨ.cons.cons)
    | _, _, _, _, _, _, _, .com_refl hrr' hA ht hb hcap, _, hΨ =>
        .com_refl (hrr'.cut_all hΨ) (hA.faceCut hΨ.lift) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hcap, _, hΨ =>
        .com_face (hφ.cut_all hΨ) (hA.faceCut hΨ.lift) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .com_fhcom hd hA ht hb hcap, _, hΨ =>
        .com_fhcom hd (hA.faceCut hΨ) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hcap, _, hΨ =>
        .com_pi (hA.faceCut hΨ.lift) (hB.faceCut hΨ.lift) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hcap, _, hΨ =>
        .com_sigma (hA.faceCut hΨ.lift) (hB.faceCut hΨ.lift) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hcap, _, hΨ =>
        .com_pathP (hA.faceCut hΨ.lift.lift) (ha0.faceCut hΨ.lift) (ha1.faceCut hΨ.lift)
          (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, hΨ =>
        .com_sum_inl (hA.faceCut hΨ.lift) (hB.faceCut hΨ.lift)
          (ht.faceCut hΨ.lift.cons) (ht0.faceCut hΨ.lift.cons) (hteq.faceCut hΨ.lift.cons)
          (hb.faceCut hΨ) (hb0.faceCut hΨ) (hbeq.faceCut hΨ) (hcap.faceCut hΨ.cons) (hcap0.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, hΨ =>
        .com_sum_inr (hA.faceCut hΨ.lift) (hB.faceCut hΨ.lift)
          (ht.faceCut hΨ.lift.cons) (ht0.faceCut hΨ.lift.cons) (hteq.faceCut hΨ.lift.cons)
          (hb.faceCut hΨ) (hb0.faceCut hΨ) (hbeq.faceCut hΨ) (hcap.faceCut hΨ.cons) (hcap0.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .fhcom_refl hd hrr' hA ht hb hcap, _, hΨ =>
        .fhcom_refl hd (hrr'.cut_all hΨ) (hA.faceCut hΨ) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .fhcom_face hd hφ hA ht hb hcap, _, hΨ =>
        .fhcom_face hd (hφ.cut_all hΨ) (hA.faceCut hΨ) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .fhcom_true ht hb hteq hbeq, _, hΨ =>
        .fhcom_true (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hteq.faceCut hΨ.lift.cons) (hbeq.faceCut hΨ)
    | _, _, _, _, _, _, _, .fhcom_false ht hb hteq hbeq, _, hΨ =>
        .fhcom_false (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hteq.faceCut hΨ.lift.cons) (hbeq.faceCut hΨ)
    | _, _, _, _, _, _, _, .fhcom_zero ht hb hteq hbeq, _, hΨ =>
        .fhcom_zero (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hteq.faceCut hΨ.lift.cons) (hbeq.faceCut hΨ)
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 hteq hb hb0 hbeq hcap hcap0, _, hΨ =>
        .fhcom_succ (ht.faceCut hΨ.lift.cons) (ht0.faceCut hΨ.lift.cons) (hteq.faceCut hΨ.lift.cons)
          (hb.faceCut hΨ) (hb0.faceCut hΨ) (hbeq.faceCut hΨ) (hcap.faceCut hΨ.cons) (hcap0.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, hΨ =>
        .fhcom_inl (hA.faceCut hΨ) (hB.faceCut hΨ)
          (ht.faceCut hΨ.lift.cons) (ht0.faceCut hΨ.lift.cons) (hteq.faceCut hΨ.lift.cons)
          (hb.faceCut hΨ) (hb0.faceCut hΨ) (hbeq.faceCut hΨ) (hcap.faceCut hΨ.cons) (hcap0.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, hΨ =>
        .fhcom_inr (hA.faceCut hΨ) (hB.faceCut hΨ)
          (ht.faceCut hΨ.lift.cons) (ht0.faceCut hΨ.lift.cons) (hteq.faceCut hΨ.lift.cons)
          (hb.faceCut hΨ) (hb0.faceCut hΨ) (hbeq.faceCut hΨ) (hcap.faceCut hΨ.cons) (hcap0.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht, _, hΨ => .emptyRec_cong (hC.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .boolRec_cong hC ht h0 h1, _, hΨ =>
        .boolRec_cong (hC.faceCut hΨ) (ht.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .succ_cong ht, _, hΨ => .succ_cong (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .natRec_cong hCwf hC hz hs ht, _, hΨ =>
        .natRec_cong (hCwf.faceCut hΨ) (hC.faceCut hΨ) (hz.faceCut hΨ) (hs.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .inl_cong hA hB ht, _, hΨ => .inl_cong (hA.faceCut hΨ) (hB.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .inr_cong hA hB hu, _, hΨ => .inr_cong (hA.faceCut hΨ) (hB.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, _, .sumRec_cong hA hB hC hu hv ht, _, hΨ =>
        .sumRec_cong (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hu.faceCut hΨ) (hv.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .lam_cong hAwf hA ht, _, hΨ => .lam_cong (hAwf.faceCut hΨ) (hA.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .app_cong hf hu, _, hΨ => .app_cong (hf.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu, _, hΨ =>
        .pair_cong (hA.faceCut hΨ) (hB.faceCut hΨ) (ht.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, _, .fst_cong hp, _, hΨ => .fst_cong (hp.faceCut hΨ)
    | _, _, _, _, _, _, _, .snd_cong hp, _, hΨ => .snd_cong (hp.faceCut hΨ)
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1, _, hΨ =>
        .plam_cong (hA.faceCut hΨ.lift) (ht.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .papp_cong hp hrr', _, hΨ => .papp_cong (hp.faceCut hΨ) (hrr'.cut_all hΨ)
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov, _, hΨ =>
        .split_cong (hcov.cut_all hΨ) (hA.faceCut hΨ) (hφ.cut_all hΨ) (hψ.cut_all hΨ)
          (ht.faceCut hΨ.cons) (hu.faceCut hΨ.cons) (hov.faceCut hΨ.cons.cons)
    | _, _, _, _, _, _, _, .com_cong hA hr hr' hφ ht hb hcap, _, hΨ =>
        .com_cong (hA.faceCut hΨ.lift) (hr.cut_all hΨ) (hr'.cut_all hΨ) (hφ.cut_all hΨ)
          (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .fhcom_cong hd1 hd2 hA hr hr' hφ ht hb hcap, _, hΨ =>
        .fhcom_cong hd1 hd2 (hA.faceCut hΨ) (hr.cut_all hΨ) (hr'.cut_all hΨ) (hφ.cut_all hΨ)
          (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .ann_cong hA ht, _, hΨ => .ann_cong (hA.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hcap, _, hΨ =>
        .com_glue (hT.faceCut hΨ.lift.cons) (hB.faceCut hΨ.lift) (he.faceCut hΨ.lift.cons)
          (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .com_u hΓ ht hb hcap, _, hΨ =>
        .com_u (hΓ.faceCut hΨ) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .lift_cEmpty l hΓ, _, hΨ => .lift_cEmpty l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cUnit l hΓ, _, hΨ => .lift_cUnit l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cBool l hΓ, _, hΨ => .lift_cBool l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cNat l hΓ, _, hΨ => .lift_cNat l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cU hjl hΓ, _, hΨ => .lift_cU hjl (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cSum ha hb, _, hΨ => .lift_cSum (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cPi ha hb, _, hΨ => .lift_cPi (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cSigma ha hb, _, hΨ => .lift_cSigma (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cPathP ha h0 h1, _, hΨ => .lift_cPathP (ha.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he, _, hΨ => .lift_cGlue (ht.faceCut hΨ.cons) (hb.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb he, _, hΨ =>
        .cGlue_face (hφ.cut_all hΨ) (ht.faceCut hΨ.cons) (hb.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht ha hbd, _, hΨ =>
        .glueTm_face (hφ.cut_all hΨ) (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (ht.faceCut hΨ.cons) (ha.faceCut hΨ) (hbd.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg, _, hΨ =>
        .unglue_face (hφ.cut_all hΨ) (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (hg.faceCut hΨ)
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hbd, _, hΨ =>
        .unglue_beta (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (ht.faceCut hΨ.cons) (ha.faceCut hΨ) (hbd.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 hface hung, _, hΨ =>
        .glue_eta (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (hg1.faceCut hΨ) (hg2.faceCut hΨ) (hface.faceCut hΨ.cons) (hung.faceCut hΨ)
    | _, _, _, _, _, _, _, .cEmpty_cong hΓ hEq, _, hΨ => .cEmpty_cong (hΓ.faceCut hΨ) hEq
    | _, _, _, _, _, _, _, .cUnit_cong hΓ hEq, _, hΨ => .cUnit_cong (hΓ.faceCut hΨ) hEq
    | _, _, _, _, _, _, _, .cBool_cong hΓ hEq, _, hΨ => .cBool_cong (hΓ.faceCut hΨ) hEq
    | _, _, _, _, _, _, _, .cNat_cong hΓ hEq, _, hΨ => .cNat_cong (hΓ.faceCut hΨ) hEq
    | _, _, _, _, _, _, _, .cU_cong hΓ hlt hl hj, _, hΨ => .cU_cong (hΓ.faceCut hΨ) hlt hl hj
    | _, _, _, _, _, _, _, .cSum_cong ha hb, _, hΨ => .cSum_cong (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .cPi_cong hawf ha hb, _, hΨ => .cPi_cong (hawf.faceCut hΨ) (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .cSigma_cong hawf ha hb, _, hΨ => .cSigma_cong (hawf.faceCut hΨ) (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .cPathP_cong ha h0 h1, _, hΨ => .cPathP_cong (ha.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he, _, hΨ => .cGlue_cong (hφ.cut_all hΨ) (ht.faceCut hΨ.cons) (hb.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .lift_cong ha, _, hΨ => .lift_cong (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hbd, _, hΨ =>
        .glueTm_cong (hφ.cut_all hΨ) (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (ht.faceCut hΨ.cons) (ha.faceCut hΨ) (hbd.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg, _, hΨ =>
        .unglue_cong (hφ.cut_all hΨ) (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (hg.faceCut hΨ)
    | _, _, _, _, _, _, _, .listRec_nil hA hC hz hc, _, hΨ =>
        .listRec_nil (hA.faceCut hΨ) (hC.faceCut hΨ) (hz.faceCut hΨ) (hc.faceCut hΨ)
    | _, _, _, _, _, _, _, .listRec_cons hA hC hz hc hh ht, _, hΨ =>
        .listRec_cons (hA.faceCut hΨ) (hC.faceCut hΨ) (hz.faceCut hΨ) (hc.faceCut hΨ)
          (hh.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .com_list_nil hA ht hteq hb hbeq, _, hΨ =>
        .com_list_nil (hA.faceCut hΨ.lift) (ht.faceCut hΨ.lift.cons) (hteq.faceCut hΨ.lift.cons)
          (hb.faceCut hΨ) (hbeq.faceCut hΨ)
    | _, _, _, _, _, _, _, .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, hΨ =>
        .com_list_cons (hA.faceCut hΨ.lift) (ht.faceCut hΨ.lift.cons) (hth.faceCut hΨ.lift.cons)
          (htt.faceCut hΨ.lift.cons) (hteq.faceCut hΨ.lift.cons)
          (hb.faceCut hΨ) (hbh.faceCut hΨ) (hbt.faceCut hΨ) (hbeq.faceCut hΨ)
          (hcap.faceCut hΨ.cons) (hcaph.faceCut hΨ.cons) (hcapt.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .fhcom_nil hA ht hteq hb hbeq, _, hΨ =>
        .fhcom_nil (hA.faceCut hΨ) (ht.faceCut hΨ.lift.cons) (hteq.faceCut hΨ.lift.cons)
          (hb.faceCut hΨ) (hbeq.faceCut hΨ)
    | _, _, _, _, _, _, _, .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, hΨ =>
        .fhcom_cons (hA.faceCut hΨ) (ht.faceCut hΨ.lift.cons) (hth.faceCut hΨ.lift.cons)
          (htt.faceCut hΨ.lift.cons) (hteq.faceCut hΨ.lift.cons)
          (hb.faceCut hΨ) (hbh.faceCut hΨ) (hbt.faceCut hΨ) (hbeq.faceCut hΨ)
          (hcap.faceCut hΨ.cons) (hcaph.faceCut hΨ.cons) (hcapt.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .lift_cList ha, _, hΨ => .lift_cList (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .cons_cong hh ht, _, hΨ => .cons_cong (hh.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .listRec_cong hA hCwf hC hz hc hxs, _, hΨ =>
        .listRec_cong (hA.faceCut hΨ) (hCwf.faceCut hΨ) (hC.faceCut hΨ)
          (hz.faceCut hΨ) (hc.faceCut hΨ) (hxs.faceCut hΨ)
    | _, _, _, _, _, _, _, .cList_cong ha, _, hΨ => .cList_cong (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .loop_zero hΓ, _, hΨ => .loop_zero (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .loop_one hΓ, _, hΨ => .loop_one (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .loop_cong hΓ hrr', _, hΨ => .loop_cong (hΓ.faceCut hΨ) (hrr'.cut_all hΨ)
    | _, _, _, _, _, _, _, .s1Rec_base hC hb hl hl0 hl1, _, hΨ =>
        .s1Rec_base (hC.faceCut hΨ) (hb.faceCut hΨ) (hl.faceCut hΨ.lift)
          (hl0.faceCut hΨ) (hl1.faceCut hΨ)
    | _, _, _, _, _, _, _, .s1Rec_loop r hC hb hl hl0 hl1, _, hΨ =>
        .s1Rec_loop r (hC.faceCut hΨ) (hb.faceCut hΨ) (hl.faceCut hΨ.lift)
          (hl0.faceCut hΨ) (hl1.faceCut hΨ)
    | _, _, _, _, _, _, _, .s1Rec_fhcom hC hb hl hl0 hl1 ht ha hcap, _, hΨ =>
        .s1Rec_fhcom (hC.faceCut hΨ) (hb.faceCut hΨ) (hl.faceCut hΨ.lift)
          (hl0.faceCut hΨ) (hl1.faceCut hΨ) (ht.faceCut hΨ.lift.cons)
          (ha.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .lift_cS1 l hΓ, _, hΨ => .lift_cS1 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .cS1_cong hΓ hEq, _, hΨ => .cS1_cong (hΓ.faceCut hΨ) hEq
    | _, _, _, _, _, _, _, .s1Rec_cong hCwf hC hb hl hl0 hl1 hx, _, hΨ =>
        .s1Rec_cong (hCwf.faceCut hΨ) (hC.faceCut hΨ) (hb.faceCut hΨ) (hl.faceCut hΨ.lift)
          (hl0.faceCut hΨ) (hl1.faceCut hΨ) (hx.faceCut hΨ)
    | _, _, _, _, _, _, _, .merid_zero ha, _, hΨ => .merid_zero (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .merid_one ha, _, hΨ => .merid_one (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .merid_cong ha hrr', _, hΨ => .merid_cong (ha.faceCut hΨ) (hrr'.cut_all hΨ)
    | _, _, _, _, _, _, _, .suspRec_north hA hC hn hs hm hm0 hm1, _, hΨ =>
        .suspRec_north (hA.faceCut hΨ) (hC.faceCut hΨ) (hn.faceCut hΨ) (hs.faceCut hΨ)
          (hm.faceCut hΨ.lift) (hm0.faceCut hΨ) (hm1.faceCut hΨ)
    | _, _, _, _, _, _, _, .suspRec_south hA hC hn hs hm hm0 hm1, _, hΨ =>
        .suspRec_south (hA.faceCut hΨ) (hC.faceCut hΨ) (hn.faceCut hΨ) (hs.faceCut hΨ)
          (hm.faceCut hΨ.lift) (hm0.faceCut hΨ) (hm1.faceCut hΨ)
    | _, _, _, _, _, _, _, .suspRec_merid r hA hC hn hs hm hm0 hm1 ha, _, hΨ =>
        .suspRec_merid r (hA.faceCut hΨ) (hC.faceCut hΨ) (hn.faceCut hΨ) (hs.faceCut hΨ)
          (hm.faceCut hΨ.lift) (hm0.faceCut hΨ) (hm1.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .suspRec_fhcom hA hC hn hs hm hm0 hm1 ht ha hcap, _, hΨ =>
        .suspRec_fhcom (hA.faceCut hΨ) (hC.faceCut hΨ) (hn.faceCut hΨ) (hs.faceCut hΨ)
          (hm.faceCut hΨ.lift) (hm0.faceCut hΨ) (hm1.faceCut hΨ)
          (ht.faceCut hΨ.lift.cons) (ha.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .suspRec_cong hA hCwf hC hn hs hm hm0 hm1 hx, _, hΨ =>
        .suspRec_cong (hA.faceCut hΨ) (hCwf.faceCut hΨ) (hC.faceCut hΨ) (hn.faceCut hΨ)
          (hs.faceCut hΨ) (hm.faceCut hΨ.lift) (hm0.faceCut hΨ) (hm1.faceCut hΨ) (hx.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeSusp_refl hrr' hA hb, _, hΨ =>
        .coeSusp_refl (hrr'.cut_all hΨ) (hA.faceCut hΨ.lift) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeSusp_north hA, _, hΨ => .coeSusp_north (hA.faceCut hΨ.lift)
    | _, _, _, _, _, _, _, .coeSusp_south hA, _, hΨ => .coeSusp_south (hA.faceCut hΨ.lift)
    | _, _, _, _, _, _, _, .coeSusp_merid hA ha, _, hΨ => .coeSusp_merid (hA.faceCut hΨ.lift) (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeSusp_fhcom hA hv hc hcap, _, hΨ =>
        .coeSusp_fhcom (hA.faceCut hΨ.lift) (hv.faceCut hΨ.lift.cons) (hc.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .coeSusp_cong hA hr hr' hb, _, hΨ =>
        .coeSusp_cong (hA.faceCut hΨ.lift) (hr.cut_all hΨ) (hr'.cut_all hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .com_susp hA hu hb hcap, _, hΨ =>
        .com_susp (hA.faceCut hΨ.lift) (hu.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .lift_cSusp ha, _, hΨ => .lift_cSusp (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .cSusp_cong ha, _, hΨ => .cSusp_cong (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .inTrunc_cong ha, _, hΨ => .inTrunc_cong (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .squash_zero hx hy, _, hΨ => .squash_zero (hx.faceCut hΨ) (hy.faceCut hΨ)
    | _, _, _, _, _, _, _, .squash_one hx hy, _, hΨ => .squash_one (hx.faceCut hΨ) (hy.faceCut hΨ)
    | _, _, _, _, _, _, _, .squash_cong hx hy hrr', _, hΨ =>
        .squash_cong (hx.faceCut hΨ) (hy.faceCut hΨ) (hrr'.cut_all hΨ)
    | _, _, _, _, _, _, _, .truncRec_inTrunc hA hC hf hsq ha, _, hΨ =>
        .truncRec_inTrunc (hA.faceCut hΨ) (hC.faceCut hΨ) (hf.faceCut hΨ) (hsq.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .truncRec_squash r hA hC hf hsq hx hy, _, hΨ =>
        .truncRec_squash r (hA.faceCut hΨ) (hC.faceCut hΨ) (hf.faceCut hΨ) (hsq.faceCut hΨ)
          (hx.faceCut hΨ) (hy.faceCut hΨ)
    | _, _, _, _, _, _, _, .truncRec_fhcom hA hC hf hsq ht ha hcap, _, hΨ =>
        .truncRec_fhcom (hA.faceCut hΨ) (hC.faceCut hΨ) (hf.faceCut hΨ) (hsq.faceCut hΨ)
          (ht.faceCut hΨ.lift.cons) (ha.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .truncRec_cong hA hCwf hC hf hsq hx, _, hΨ =>
        .truncRec_cong (hA.faceCut hΨ) (hCwf.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hsq.faceCut hΨ) (hx.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeTrunc_refl hrr' hA hb, _, hΨ =>
        .coeTrunc_refl (hrr'.cut_all hΨ) (hA.faceCut hΨ.lift) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc hA ha, _, hΨ =>
        .coeTrunc_inTrunc (hA.faceCut hΨ.lift) (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeTrunc_squash hA hx hy, _, hΨ =>
        .coeTrunc_squash (hA.faceCut hΨ.lift) (hx.faceCut hΨ) (hy.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeTrunc_fhcom hA hv hc hcap, _, hΨ =>
        .coeTrunc_fhcom (hA.faceCut hΨ.lift) (hv.faceCut hΨ.lift.cons) (hc.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .coeTrunc_cong hA hr hr' hb, _, hΨ =>
        .coeTrunc_cong (hA.faceCut hΨ.lift) (hr.cut_all hΨ) (hr'.cut_all hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .com_trunc hA hu hb hcap, _, hΨ =>
        .com_trunc (hA.faceCut hΨ.lift) (hu.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .lift_cTrunc ha, _, hΨ => .lift_cTrunc (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .cTrunc_cong ha, _, hΨ => .cTrunc_cong (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .id_inj_left h, _, hΨ => .id_inj_left (h.faceCut hΨ)
    | _, _, _, _, _, _, _, .id_inj_right h, _, hΨ => .id_inj_right (h.faceCut hΨ)
    | _, _, _, _, _, _, _, .idIn_cong hA h0 h1 hφ hp hc, _, hΨ =>
        .idIn_cong (hA.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ) (hφ.cut_all hΨ)
          (hp.faceCut hΨ) (hc.faceCut hΨ.lift.cons)
    | _, _, _, _, _, _, _, .idRec_idIn hA h0 h1 hC hd hp hc, _, hΨ =>
        .idRec_idIn (hA.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
          (hC.faceCut hΨ) (hd.faceCut hΨ) (hp.faceCut hΨ) (hc.faceCut hΨ.lift.cons)
    | _, _, _, _, _, _, _, .idRec_fhcom hA h0 h1 hC hd ht ha hcap, _, hΨ =>
        .idRec_fhcom (hA.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
          (hC.faceCut hΨ) (hd.faceCut hΨ) (ht.faceCut hΨ.lift.cons) (ha.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .idRec_cong hAwf hA h0wf h0 hCwf hC hd he, _, hΨ =>
        .idRec_cong (hAwf.faceCut hΨ) (hA.faceCut hΨ) (h0wf.faceCut hΨ) (h0.faceCut hΨ)
          (hCwf.faceCut hΨ) (hC.faceCut hΨ) (hd.faceCut hΨ) (he.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeId_refl hrr' hA h0 h1 hb, _, hΨ =>
        .coeId_refl (hrr'.cut_all hΨ) (hA.faceCut hΨ.lift) (h0.faceCut hΨ.lift) (h1.faceCut hΨ.lift) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeId_idIn hA h0 h1 hp hc, _, hΨ =>
        .coeId_idIn (hA.faceCut hΨ.lift) (h0.faceCut hΨ.lift) (h1.faceCut hΨ.lift)
          (hp.faceCut hΨ) (hc.faceCut hΨ.lift.cons)
    | _, _, _, _, _, _, _, .coeId_fhcom hA h0 h1 hv hc hcap, _, hΨ =>
        .coeId_fhcom (hA.faceCut hΨ.lift) (h0.faceCut hΨ.lift) (h1.faceCut hΨ.lift)
          (hv.faceCut hΨ.lift.cons) (hc.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .coeId_cong hA h0 h1 hr hr' hb, _, hΨ =>
        .coeId_cong (hA.faceCut hΨ.lift) (h0.faceCut hΨ.lift) (h1.faceCut hΨ.lift)
          (hr.cut_all hΨ) (hr'.cut_all hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .com_id hA h0 h1 hu hb hcap, _, hΨ =>
        .com_id (hA.faceCut hΨ.lift) (h0.faceCut hΨ.lift) (h1.faceCut hΨ.lift)
          (hu.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .lift_cId ha h0 h1, _, hΨ =>
        .lift_cId (ha.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .cId_cong ha h0 h1, _, hΨ =>
        .cId_cong (ha.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .quotIn_cong hA hR ha, _, hΨ =>
        .quotIn_cong (hA.faceCut hΨ) (hR.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .quotEq_zero hA hR h0 h1 hrel, _, hΨ =>
        .quotEq_zero (hA.faceCut hΨ) (hR.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ) (hrel.faceCut hΨ)
    | _, _, _, _, _, _, _, .quotEq_one hA hR h0 h1 hrel, _, hΨ =>
        .quotEq_one (hA.faceCut hΨ) (hR.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ) (hrel.faceCut hΨ)
    | _, _, _, _, _, _, _, .quotEq_cong hA hR h0 h1 hrel hr, _, hΨ =>
        .quotEq_cong (hA.faceCut hΨ) (hR.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ) (hrel.faceCut hΨ) (hr.cut_all hΨ)
    | _, _, _, _, _, _, _, .quotTrunc_r0 s hx hy hp hq, _, hΨ =>
        .quotTrunc_r0 s (hx.faceCut hΨ) (hy.faceCut hΨ) (hp.faceCut hΨ) (hq.faceCut hΨ)
    | _, _, _, _, _, _, _, .quotTrunc_r1 s hx hy hp hq, _, hΨ =>
        .quotTrunc_r1 s (hx.faceCut hΨ) (hy.faceCut hΨ) (hp.faceCut hΨ) (hq.faceCut hΨ)
    | _, _, _, _, _, _, _, .quotTrunc_s0 r hx hy hp hq, _, hΨ =>
        .quotTrunc_s0 r (hx.faceCut hΨ) (hy.faceCut hΨ) (hp.faceCut hΨ) (hq.faceCut hΨ)
    | _, _, _, _, _, _, _, .quotTrunc_s1 r hx hy hp hq, _, hΨ =>
        .quotTrunc_s1 r (hx.faceCut hΨ) (hy.faceCut hΨ) (hp.faceCut hΨ) (hq.faceCut hΨ)
    | _, _, _, _, _, _, _, .quotTrunc_cong hx hy hp hq hr hs, _, hΨ =>
        .quotTrunc_cong (hx.faceCut hΨ) (hy.faceCut hΨ) (hp.faceCut hΨ) (hq.faceCut hΨ)
          (hr.cut_all hΨ) (hs.cut_all hΨ)
    | _, _, _, _, _, _, _, .quotRec_quotIn hA hR hC hf heq htr ha, _, hΨ =>
        .quotRec_quotIn (hA.faceCut hΨ) (hR.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (heq.faceCut hΨ) (htr.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .quotRec_quotEq r hA hR hC hf heq htr h0 h1 hrel, _, hΨ =>
        .quotRec_quotEq r (hA.faceCut hΨ) (hR.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (heq.faceCut hΨ) (htr.faceCut hΨ)
          (h0.faceCut hΨ) (h1.faceCut hΨ) (hrel.faceCut hΨ)
    | _, _, _, _, _, _, _, .quotRec_quotTrunc r s hA hR hC hf heq htr hx hy hp hq, _, hΨ =>
        .quotRec_quotTrunc r s (hA.faceCut hΨ) (hR.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (heq.faceCut hΨ) (htr.faceCut hΨ)
          (hx.faceCut hΨ) (hy.faceCut hΨ) (hp.faceCut hΨ) (hq.faceCut hΨ)
    | _, _, _, _, _, _, _, .quotRec_fhcom hA hR hC hf heq htr ht ha hcap, _, hΨ =>
        .quotRec_fhcom (hA.faceCut hΨ) (hR.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (heq.faceCut hΨ) (htr.faceCut hΨ)
          (ht.faceCut hΨ.lift.cons) (ha.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .quotRec_cong hA hR hCwf hC hf heq htr hx, _, hΨ =>
        .quotRec_cong (hA.faceCut hΨ) (hR.faceCut hΨ) (hCwf.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (heq.faceCut hΨ) (htr.faceCut hΨ) (hx.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeQuot_refl hrr' hA hR hb, _, hΨ =>
        .coeQuot_refl (hrr'.cut_all hΨ) (hA.faceCut hΨ.lift) (hR.faceCut hΨ.lift) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeQuot_quotIn hA hR ha, _, hΨ =>
        .coeQuot_quotIn (hA.faceCut hΨ.lift) (hR.faceCut hΨ.lift) (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeQuot_quotEq hA hR h0 h1 hrel, _, hΨ =>
        .coeQuot_quotEq (hA.faceCut hΨ.lift) (hR.faceCut hΨ.lift)
          (h0.faceCut hΨ) (h1.faceCut hΨ) (hrel.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeQuot_quotTrunc hA hR hx hy hp hq, _, hΨ =>
        .coeQuot_quotTrunc (hA.faceCut hΨ.lift) (hR.faceCut hΨ.lift)
          (hx.faceCut hΨ) (hy.faceCut hΨ) (hp.faceCut hΨ) (hq.faceCut hΨ)
    | _, _, _, _, _, _, _, .coeQuot_fhcom hA hR hv hc hcap, _, hΨ =>
        .coeQuot_fhcom (hA.faceCut hΨ.lift) (hR.faceCut hΨ.lift)
          (hv.faceCut hΨ.lift.cons) (hc.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .coeQuot_cong hAwf hA hR hr hr' hb, _, hΨ =>
        .coeQuot_cong (hAwf.faceCut hΨ.lift) (hA.faceCut hΨ.lift) (hR.faceCut hΨ.lift)
          (hr.cut_all hΨ) (hr'.cut_all hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .com_quot hA hR hu hb hcap, _, hΨ =>
        .com_quot (hA.faceCut hΨ.lift) (hR.faceCut hΨ.lift)
          (hu.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .lift_cQuot ha hr, _, hΨ =>
        .lift_cQuot (ha.faceCut hΨ) (hr.faceCut hΨ)
    | _, _, _, _, _, _, _, .cQuot_cong hawf ha hr, _, hΨ =>
        .cQuot_cong (hawf.faceCut hΨ) (ha.faceCut hΨ) (hr.faceCut hΨ)
    | _, _, _, _, _, _, _, .pushout_inj_f h, _, hΨ => .pushout_inj_f (h.faceCut hΨ)
    | _, _, _, _, _, _, _, .pushout_inj_g h, _, hΨ => .pushout_inj_g (h.faceCut hΨ)
    | _, _, _, _, _, _, _, .inlP_cong hA hB hC hf hg ha, _, hΨ =>
        .inlP_cong (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .inrP_cong hA hB hC hf hg hb, _, hΨ =>
        .inrP_cong (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .glueP_zero hA hB hC hf hg hc, _, hΨ =>
        .glueP_zero (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (hc.faceCut hΨ)
    | _, _, _, _, _, _, _, .glueP_one hA hB hC hf hg hc, _, hΨ =>
        .glueP_one (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (hc.faceCut hΨ)
    | _, _, _, _, _, _, _, .glueP_cong hA hB hC hf hg hc hr, _, hΨ =>
        .glueP_cong (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (hc.faceCut hΨ) (hr.cut_all hΨ)
    | _, _, _, _, _, _, _, .pushoutRec_inlP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ha, _, hΨ =>
        .pushoutRec_inlP (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (hM.faceCut hΨ)
          (hfl.faceCut hΨ) (hfr.faceCut hΨ) (hfg.faceCut hΨ.lift)
          (hfg0.faceCut hΨ) (hfg1.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .pushoutRec_inrP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hb, _, hΨ =>
        .pushoutRec_inrP (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (hM.faceCut hΨ)
          (hfl.faceCut hΨ) (hfr.faceCut hΨ) (hfg.faceCut hΨ.lift)
          (hfg0.faceCut hΨ) (hfg1.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .pushoutRec_glueP r hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hc, _, hΨ =>
        .pushoutRec_glueP r (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (hM.faceCut hΨ)
          (hfl.faceCut hΨ) (hfr.faceCut hΨ) (hfg.faceCut hΨ.lift)
          (hfg0.faceCut hΨ) (hfg1.faceCut hΨ) (hc.faceCut hΨ)
    | _, _, _, _, _, _, _, .pushoutRec_fhcom hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ht ha hcap, _, hΨ =>
        .pushoutRec_fhcom (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (hM.faceCut hΨ)
          (hfl.faceCut hΨ) (hfr.faceCut hΨ) (hfg.faceCut hΨ.lift)
          (hfg0.faceCut hΨ) (hfg1.faceCut hΨ)
          (ht.faceCut hΨ.lift.cons) (ha.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .pushoutRec_cong hA hB hC hf hg hMwf hM hfl hfr hfg hfg0 hfg1 hx, _, hΨ =>
        .pushoutRec_cong (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ) (hMwf.faceCut hΨ) (hM.faceCut hΨ)
          (hfl.faceCut hΨ) (hfr.faceCut hΨ) (hfg.faceCut hΨ.lift)
          (hfg0.faceCut hΨ) (hfg1.faceCut hΨ) (hx.faceCut hΨ)
    | _, _, _, _, _, _, _, .coePushout_refl hrr' hA hB hC hf hg hb, _, hΨ =>
        .coePushout_refl (hrr'.cut_all hΨ) (hA.faceCut hΨ.lift) (hB.faceCut hΨ.lift) (hC.faceCut hΨ.lift)
          (hf.faceCut hΨ.lift) (hg.faceCut hΨ.lift) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .coePushout_inlP hA hB hC hf hg ha, _, hΨ =>
        .coePushout_inlP (hA.faceCut hΨ.lift) (hB.faceCut hΨ.lift) (hC.faceCut hΨ.lift)
          (hf.faceCut hΨ.lift) (hg.faceCut hΨ.lift) (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .coePushout_inrP hA hB hC hf hg hb, _, hΨ =>
        .coePushout_inrP (hA.faceCut hΨ.lift) (hB.faceCut hΨ.lift) (hC.faceCut hΨ.lift)
          (hf.faceCut hΨ.lift) (hg.faceCut hΨ.lift) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .coePushout_glueP hA hB hC hf hg hc, _, hΨ =>
        .coePushout_glueP (hA.faceCut hΨ.lift) (hB.faceCut hΨ.lift) (hC.faceCut hΨ.lift)
          (hf.faceCut hΨ.lift) (hg.faceCut hΨ.lift) (hc.faceCut hΨ)
    | _, _, _, _, _, _, _, .coePushout_fhcom hA hB hC hf hg hv hc hcap, _, hΨ =>
        .coePushout_fhcom (hA.faceCut hΨ.lift) (hB.faceCut hΨ.lift) (hC.faceCut hΨ.lift)
          (hf.faceCut hΨ.lift) (hg.faceCut hΨ.lift)
          (hv.faceCut hΨ.lift.cons) (hc.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .coePushout_cong hA hB hC hf hg hr hr' hb, _, hΨ =>
        .coePushout_cong (hA.faceCut hΨ.lift) (hB.faceCut hΨ.lift) (hC.faceCut hΨ.lift)
          (hf.faceCut hΨ.lift) (hg.faceCut hΨ.lift) (hr.cut_all hΨ) (hr'.cut_all hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .com_pushout hA hB hC hf hg hu hb hcap, _, hΨ =>
        .com_pushout (hA.faceCut hΨ.lift) (hB.faceCut hΨ.lift) (hC.faceCut hΨ.lift)
          (hf.faceCut hΨ.lift) (hg.faceCut hΨ.lift)
          (hu.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .lift_cPushout ha hb hc hf hg, _, hΨ =>
        .lift_cPushout (ha.faceCut hΨ) (hb.faceCut hΨ) (hc.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ)
    | _, _, _, _, _, _, _, .cPushout_cong ha hb hc hf hg, _, hΨ =>
        .cPushout_cong (ha.faceCut hΨ) (hb.faceCut hΨ) (hc.faceCut hΨ)
          (hf.faceCut hΨ) (hg.faceCut hΨ)
end

theorem CtxWf.faceCons {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (φ : Cof d)
    (h : CtxWf S Φ Γ) : CtxWf S (φ :: Φ) Γ := h.faceCut (FaceEntails.tail Φ φ)

theorem TyWf.faceCons {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} (φ : Cof d)
    (h : TyWf S Φ Γ A) : TyWf S (φ :: Φ) Γ A := h.faceCut (FaceEntails.tail Φ φ)

theorem HasType.faceCons {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (φ : Cof d) (h : HasType S Φ Γ t A) : HasType S (φ :: Φ) Γ t A := h.faceCut (FaceEntails.tail Φ φ)

theorem TyEq.faceCons {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} (φ : Cof d)
    (h : TyEq S Φ Γ A B) : TyEq S (φ :: Φ) Γ A B := h.faceCut (FaceEntails.tail Φ φ)

theorem TmEq.faceCons {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (φ : Cof d) (h : TmEq S Φ Γ t u A) : TmEq S (φ :: Φ) Γ t u A := h.faceCut (FaceEntails.tail Φ φ)

theorem CtxWf.faceWeaken {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n}
    (h : CtxWf S Φ Γ) (hsub : ∀ φ ∈ Φ, φ ∈ Ψ) : CtxWf S Ψ Γ :=
  h.faceCut (fun _ hx => .hyp (hsub _ hx))

theorem TyWf.faceWeaken {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (h : TyWf S Φ Γ A) (hsub : ∀ φ ∈ Φ, φ ∈ Ψ) : TyWf S Ψ Γ A :=
  h.faceCut (fun _ hx => .hyp (hsub _ hx))

theorem HasType.faceWeaken {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (h : HasType S Φ Γ t A) (hsub : ∀ φ ∈ Φ, φ ∈ Ψ) : HasType S Ψ Γ t A :=
  h.faceCut (fun _ hx => .hyp (hsub _ hx))

theorem TyEq.faceWeaken {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S Φ Γ A B) (hsub : ∀ φ ∈ Φ, φ ∈ Ψ) : TyEq S Ψ Γ A B :=
  h.faceCut (fun _ hx => .hyp (hsub _ hx))

theorem TmEq.faceWeaken {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (h : TmEq S Φ Γ t u A) (hsub : ∀ φ ∈ Φ, φ ∈ Ψ) : TmEq S Ψ Γ t u A :=
  h.faceCut (fun _ hx => .hyp (hsub _ hx))

end Feijoa.Rules
