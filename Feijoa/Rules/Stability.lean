import Feijoa.Rules.Judgments

/-!
# Fragment `F2`/`F3` Structural Stability Laws (`Feijoa.Rules.Stability`)

Proves all structural stability properties of `Feijoa.Rules.Judgments`:
1. Signature weakening (`SigPrefix S S'`) and `SigWf` lookup typing.
2. Face-context cut & weakening (`FaceEntails Ψ Φ`, `faceCut`, `faceWeaken`, `faceCons`).
3. Dimension substitution stability (`dsubst`, including diagonals, plus `dshift` & `dsubst1`).
4. Term renaming stability (`tren`, plus 1-step weakening `tshift` & `closedShift`).
5. Parallel term substitution stability (`tsubst`, plus `tsubst1` & `tsubst2`).
-/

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

private theorem faceCtx_dsubst1_dshift {d : Nat} (r : Dim d) (Φ : FaceCtx d) :
    Φ.dshift.dsubst (DSub.single r) = Φ := by
  induction Φ with
  | nil => rfl
  | cons φ Φ ih =>
      change (φ.dshift.dsubst1 r) :: (FaceCtx.dsubst (DSub.single r) (FaceCtx.dshift Φ)) = φ :: Φ
      rw [Cof.dsubst1_dshift, ih]

private theorem ctx_dshift_dsubst {k d n : Nat} (σ : DSub k d) (Γ : Ctx d n) :
    Γ.dshift.dsubst (DSub.lift σ) = (Γ.dsubst σ).dshift := by
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]

private theorem faceCtx_dshift_dsubst_cons {k d : Nat} (σ : DSub k d) (φ : Cof d) (Φ : FaceCtx d) :
    FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift) = (φ.dsubst σ).dshift :: (Φ.dsubst σ).dshift := by
  change (φ.dshift.dsubst (DSub.lift σ)) :: (Φ.dshift.dsubst (DSub.lift σ)) = _
  rw [Cof.dsubst_dshift, FaceCtx.dshift_dsubst]

private theorem tsub_dshift_lift {d m n : Nat} (γ : TSub d m n) :
    TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]

private theorem tsub_dshift_lift2 {d m n : Nat} (γ : TSub d m n) :
    TSub.dshift (TSub.lift2 γ) = TSub.lift2 (TSub.dshift γ) := by
  funext x; refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun j => ?_) y
  simp only [TSub.dshift, TSub.dsubst, TSub.lift2, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]

/-! ## 1. Signature Weakening (`SigPrefix`) -/

set_option maxHeartbeats 1200000 in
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

  theorem HasType.sigWeaken {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → HasType S' Φ Γ t A
    | _, _, _, _, _, _, .var hΓ x => .var (hΓ.sigWeaken hS) x
    | _, _, _, _, _, _, .const hΓ hc => .const (hΓ.sigWeaken hS) (hS _ _ hc)
    | _, _, _, _, _, _, .emptyRec hC ht => .emptyRec (hC.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .tt hΓ => .tt (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .true hΓ => .true (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .false hΓ => .false (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .boolRec hC ht h0 h1 =>
        .boolRec (hC.sigWeaken hS) (ht.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .zero hΓ => .zero (hΓ.sigWeaken hS)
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
    | _, _, _, _, _, _, _, .const_delta hΓ hc => .const_delta (hΓ.sigWeaken hS) (hS _ _ hc)
    | _, _, _, _, _, _, _, .ann_beta hA ht => .ann_beta (hA.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, _, .unit_eta ht hu => .unit_eta (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1 =>
        .boolRec_true (hC.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1 =>
        .boolRec_false (hC.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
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
end

/-! ## 2. `SigWf` Declaration Lookup Lemmas -/

theorem SigWf.lookup_tyWf : ∀ {S : Sig} {c : DeclId} {decl : Decl},
    SigWf S → S.lookup c = some decl → TyWf S [] .nil decl.ty
  | _, _, _, .nil, h => nomatch h
  | _, _, _, .defDecl (S := S) hS hA _, h => by
      unfold Sig.lookup at h
      split at h
      · cases h; exact hA.sigWeaken (SigPrefix.snoc S _)
      · exact (hS.lookup_tyWf h).sigWeaken (SigPrefix.snoc S _)
  | _, _, _, .opaqueDecl (S := S) hS hA _, h => by
      unfold Sig.lookup at h
      split at h
      · cases h; exact hA.sigWeaken (SigPrefix.snoc S _)
      · exact (hS.lookup_tyWf h).sigWeaken (SigPrefix.snoc S _)
  | _, _, _, .axiomDecl (S := S) hS hA, h => by
      unfold Sig.lookup at h
      split at h
      · cases h; exact hA.sigWeaken (SigPrefix.snoc S _)
      · exact (hS.lookup_tyWf h).sigWeaken (SigPrefix.snoc S _)

theorem SigWf.lookup_def_hasType : ∀ {S : Sig} {c : DeclId} {A : Ty 0 0} {body : Tm 0 0},
    SigWf S → S.lookup c = some ⟨A, .defDecl body⟩ → HasType S [] .nil body A
  | _, _, _, _, .nil, h => nomatch h
  | _, _, _, _, .defDecl (S := S) hS _ hbody, h => by
      unfold Sig.lookup at h
      split at h
      · cases h; exact hbody.sigWeaken (SigPrefix.snoc S _)
      · exact (hS.lookup_def_hasType h).sigWeaken (SigPrefix.snoc S _)
  | _, _, _, _, .opaqueDecl (S := S) hS _ _, h => by
      unfold Sig.lookup at h
      split at h
      · cases h
      · exact (hS.lookup_def_hasType h).sigWeaken (SigPrefix.snoc S _)
  | _, _, _, _, .axiomDecl (S := S) hS _, h => by
      unfold Sig.lookup at h
      split at h
      · cases h
      · exact (hS.lookup_def_hasType h).sigWeaken (SigPrefix.snoc S _)

/-! ## 3. Face-Context Cut & Weakening (`faceCut`, `faceWeaken`, `faceCons`) -/

set_option maxHeartbeats 1200000 in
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

  theorem HasType.faceCut {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A → ∀ {Ψ : FaceCtx d}, FaceEntails Ψ Φ → HasType S Ψ Γ t A
    | _, _, _, _, _, _, .var hΓ x, _, hΨ => .var (hΓ.faceCut hΨ) x
    | _, _, _, _, _, _, .const hΓ hc, _, hΨ => .const (hΓ.faceCut hΨ) hc
    | _, _, _, _, _, _, .emptyRec hC ht, _, hΨ => .emptyRec (hC.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, .tt hΓ, _, hΨ => .tt (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .true hΓ, _, hΨ => .true (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .false hΓ, _, hΨ => .false (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .boolRec hC ht h0 h1, _, hΨ => .boolRec (hC.faceCut hΨ) (ht.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, .zero hΓ, _, hΨ => .zero (hΓ.faceCut hΨ)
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

  theorem TmEq.faceCut {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEq S Φ Γ t u A → ∀ {Ψ : FaceCtx d}, FaceEntails Ψ Φ → TmEq S Ψ Γ t u A
    | _, _, _, _, _, _, _, .refl ht, _, hΨ => .refl (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .sym h', _, hΨ => .sym (h'.faceCut hΨ)
    | _, _, _, _, _, _, _, .trans h1 h2, _, hΨ => .trans (h1.faceCut hΨ) (h2.faceCut hΨ)
    | _, _, _, _, _, _, _, .conv h' hAB, _, hΨ => .conv (h'.faceCut hΨ) (hAB.faceCut hΨ)
    | _, _, _, _, _, _, _, .absurd hbot ht hu, _, hΨ => .absurd (hbot.cut_all hΨ) (ht.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, _, .split hcov ht hu h1 h2, _, hΨ =>
        .split (hcov.cut_all hΨ) (ht.faceCut hΨ) (hu.faceCut hΨ) (h1.faceCut hΨ.cons) (h2.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .const_delta hΓ hc, _, hΨ => .const_delta (hΓ.faceCut hΨ) hc
    | _, _, _, _, _, _, _, .ann_beta hA ht, _, hΨ => .ann_beta (hA.faceCut hΨ) (ht.faceCut hΨ)
    | _, _, _, _, _, _, _, .unit_eta ht hu, _, hΨ => .unit_eta (ht.faceCut hΨ) (hu.faceCut hΨ)
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1, _, hΨ => .boolRec_true (hC.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1, _, hΨ => .boolRec_false (hC.faceCut hΨ) (h0.faceCut hΨ) (h1.faceCut hΨ)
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

/-! ## 4. Dimension Substitution Stability (`dsubst`, Including Diagonals) -/

private theorem dsubst_mk_pathP_ty {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (h0 : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (a0.dsubst σ) ((A.dsubst1 .zero).dsubst σ))
    (h1 : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (a1.dsubst σ) ((A.dsubst1 .one).dsubst σ)) :
    TyWf S (Φ.dsubst σ) (Γ.dsubst σ) ((Ty.pathP A a0 a1).dsubst σ) := by
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [Ty.dsubst1_dsubst] at h0 h1
  exact .pathP hA h0 h1

private theorem dsubst_mk_com {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((A.dsubst1 r).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((A.dsubst1 r).dsubst σ)) :
    HasType S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com A r r' φ t b).dsubst σ) ((A.dsubst1 r').dsubst σ) := by
  rw [Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Ty.dsubst1_dsubst] at hb
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com hA ht hb hcap

private theorem dsubst_mk_fhcom {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true)
    (hA : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) (A.dshift.dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (A.dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (A.dsubst σ)) :
    HasType S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.fhcom A r r' φ t b).dsubst σ) (A.dsubst σ) := by
  have hd' : (A.dsubst σ).hasFhcom = true := by rw [Ty.hasFhcom_dsubst]; exact hd
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  exact .fhcom hd' hA ht hb hcap

private theorem dsubst_mk_com_pi {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hB : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) ((Ctx.snoc Γ.dshift A).dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.pi A B).dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.pi A B) r r' φ t b).dsubst σ)
      ((comPiReduct A B r r' φ t b).dsubst σ) ((Ty.pi (A.dsubst1 r') (B.dsubst1 r')).dsubst σ) := by
  rw [comPiReduct_dsubst]
  simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  simp only [Ctx.dsubst, FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb
  simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_pi hA hB ht hb hcap

private theorem dsubst_mk_com_sigma {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hB : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) ((Ctx.snoc Γ.dshift A).dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sigma A B).dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.sigma A B) r r' φ t b).dsubst σ)
      ((comSigmaReduct A B r r' φ t b).dsubst σ) ((Ty.sigma (A.dsubst1 r') (B.dsubst1 r')).dsubst σ) := by
  rw [comSigmaReduct_dsubst]
  simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  simp only [Ctx.dsubst, FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb
  simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_sigma hA hB ht hb hcap

private theorem dsubst_mk_com_pathP {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S (Φ.dshift.dshift.dsubst (DSub.lift (DSub.lift σ))) (Γ.dshift.dshift.dsubst (DSub.lift (DSub.lift σ))) (A.dsubst (DSub.lift (DSub.lift σ))))
    (ha0 : HasType S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (a0.dsubst (DSub.lift σ)) ((A.dsubst1 .zero).dsubst (DSub.lift σ)))
    (ha1 : HasType S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (a1.dsubst (DSub.lift σ)) ((A.dsubst1 .one).dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.pathP A a0 a1).dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (((Ty.pathP A a0 a1).dsubst1 r).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (((Ty.pathP A a0 a1).dsubst1 r).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.pathP A a0 a1) r r' φ t b).dsubst σ)
      ((comPathPReduct A a0 a1 r r' φ t b).dsubst σ) (((Ty.pathP A a0 a1).dsubst1 r').dsubst σ) := by
  rw [comPathPReduct_dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, FaceCtx.dshift_dsubst, ctx_dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst1_dsubst] at ha0 ha1
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Ty.dsubst1_dsubst] at hb
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_pathP hA ha0 ha1 ht hb hcap

private theorem dsubst_mk_com_sum_inl {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hB : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dsubst (DSub.lift σ)))
    (ht0 : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t0.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Tm.inl t0).dsubst (DSub.lift σ)) ((Ty.sum A B).dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hb0 : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b0.dsubst σ) ((A.dsubst1 r).dsubst σ))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Tm.inl b0).dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap0 : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t0.dsubst1 r).dsubst σ) (b0.dsubst σ) ((A.dsubst1 r).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.sum A B) r r' φ t b).dsubst σ)
      ((Tm.inl (.com A r r' φ t0 b0)).dsubst σ) ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA hB
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht ht0 hteq
  simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb hbeq
  rw [Ty.dsubst1_dsubst] at hb0
  simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap0
  exact .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem dsubst_mk_com_sum_inr {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hB : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dsubst (DSub.lift σ)))
    (ht0 : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t0.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Tm.inr t0).dsubst (DSub.lift σ)) ((Ty.sum A B).dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hb0 : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b0.dsubst σ) ((B.dsubst1 r).dsubst σ))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Tm.inr b0).dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap0 : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t0.dsubst1 r).dsubst σ) (b0.dsubst σ) ((B.dsubst1 r).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.sum A B) r r' φ t b).dsubst σ)
      ((Tm.inr (.com B r r' φ t0 b0)).dsubst σ) ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA hB
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht ht0 hteq
  simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb hbeq
  rw [Ty.dsubst1_dsubst] at hb0
  simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap0
  exact .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem dsubst_mk_fhcom_inl {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (hB : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (B.dsubst σ))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (ht0 : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t0.dsubst (DSub.lift σ)) (A.dshift.dsubst (DSub.lift σ)))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Tm.inl t0).dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hb0 : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b0.dsubst σ) (A.dsubst σ))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Tm.inl b0).dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap0 : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t0.dsubst1 r).dsubst σ) (b0.dsubst σ) (A.dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.fhcom (.sum A B) r r' φ t b).dsubst σ)
      ((Tm.inl (.com A.dshift r r' φ t0 b0)).dsubst σ) ((Ty.sum A B).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, ← Ty.dshift_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht ht0 hteq
  rw [Tm.dsubst1_dsubst] at hcap hcap0
  exact .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem dsubst_mk_fhcom_inr {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (hB : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (B.dsubst σ))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (ht0 : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t0.dsubst (DSub.lift σ)) (B.dshift.dsubst (DSub.lift σ)))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Tm.inr t0).dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hb0 : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b0.dsubst σ) (B.dsubst σ))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Tm.inr b0).dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap0 : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t0.dsubst1 r).dsubst σ) (b0.dsubst σ) (B.dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.fhcom (.sum A B) r r' φ t b).dsubst σ)
      ((Tm.inr (.com B.dshift r r' φ t0 b0)).dsubst σ) ((Ty.sum A B).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, ← Ty.dshift_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht ht0 hteq
  rw [Tm.dsubst1_dsubst] at hcap hcap0
  exact .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem dsubst_mk_com_cong {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hA : TyEq S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)) (A'.dsubst (DSub.lift σ)))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ1.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t1.dsubst (DSub.lift σ)) (t2.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hb : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b1.dsubst σ) (b2.dsubst σ) ((A.dsubst1 r1).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ1 :: Φ)) (Γ.dsubst σ) ((t1.dsubst1 r1).dsubst σ) (b1.dsubst σ) ((A.dsubst1 r1).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com A r1 r1' φ1 t1 b1).dsubst σ)
      ((Tm.com A' r2 r2' φ2 t2 b2).dsubst σ) ((A.dsubst1 r1').dsubst σ) := by
  rw [Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Ty.dsubst1_dsubst] at hb
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_cong hA (hr.dsubst σ) (hr'.dsubst σ) (hφ.dsubst σ) ht hb hcap

private theorem dsubst_mk_fhcom_cong {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hd1 : A.hasFhcom = true) (hd2 : A'.hasFhcom = true)
    (hA : TyEq S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ) (A'.dsubst σ))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ1.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t1.dsubst (DSub.lift σ)) (t2.dsubst (DSub.lift σ)) (A.dshift.dsubst (DSub.lift σ)))
    (hb : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b1.dsubst σ) (b2.dsubst σ) (A.dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ1 :: Φ)) (Γ.dsubst σ) ((t1.dsubst1 r1).dsubst σ) (b1.dsubst σ) (A.dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.fhcom A r1 r1' φ1 t1 b1).dsubst σ)
      ((Tm.fhcom A' r2 r2' φ2 t2 b2).dsubst σ) (A.dsubst σ) := by
  have hd1' : (A.dsubst σ).hasFhcom = true := by rw [Ty.hasFhcom_dsubst]; exact hd1
  have hd2' : (A'.dsubst σ).hasFhcom = true := by rw [Ty.hasFhcom_dsubst]; exact hd2
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  exact .fhcom_cong hd1' hd2' hA (hr.dsubst σ) (hr'.dsubst σ) (hφ.dsubst σ) ht hb hcap

private theorem dsubst_mk_com_glue {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hT : TyWf S (FaceCtx.dsubst (DSub.lift σ) (α :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (T.dsubst (DSub.lift σ)))
    (hB : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (he : HasType S (FaceCtx.dsubst (DSub.lift σ) (α :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (e.dsubst (DSub.lift σ)) ((equivTy T B).dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.glue α T e B).dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (((Ty.glue α T e B).dsubst1 r).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (((Ty.glue α T e B).dsubst1 r).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.com (.glue α T e B) r r' φ t b).dsubst σ)
      ((comGlueReduct α T e B r r' φ t b).dsubst σ)
      (((Ty.glue α T e B).dsubst1 r').dsubst σ) := by
  rw [Ty.dsubst1_dsubst, comGlueReduct_dsubst]
  change TyWf S ((α.dsubst (DSub.lift σ)) :: (Φ.dshift.dsubst (DSub.lift σ))) _ _ at hT
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hT
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB
  change HasType S ((α.dsubst (DSub.lift σ)) :: (Φ.dshift.dsubst (DSub.lift σ))) _ _ _ at he
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, equivTy_dsubst] at he
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Ty.dsubst1_dsubst] at hb
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_glue hT hB he ht hb hcap

private theorem dsubst_mk_com_u {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
    {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΓ : CtxWf S (Φ.dsubst σ) (Γ.dsubst σ))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (α.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) (.u l))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.u l))
    (hcap : TmEq S (FaceCtx.dsubst σ (α :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (.u l)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.com (.u l) r r' α t b).dsubst σ)
      ((comUReduct r r' α t b).dsubst σ)
      (.u l) := by
  rw [comUReduct_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  exact .com_u hΓ ht hb hcap

private theorem dsubst_mk_com_list_nil {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) (.list (A.dsubst (DSub.lift σ))))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) .nil (.list (A.dsubst (DSub.lift σ))))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.list ((A.dsubst1 r).dsubst σ)))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) .nil (.list ((A.dsubst1 r).dsubst σ))) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.com (.list A) r r' φ t b).dsubst σ) .nil (.list ((A.dsubst1 r').dsubst σ)) := by
  rw [Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht hteq
  rw [Ty.dsubst1_dsubst] at hb hbeq
  exact .com_list_nil hA ht hteq hb hbeq

private theorem dsubst_mk_com_list_cons {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) (.list (A.dsubst (DSub.lift σ))))
    (hth : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (th.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (htt : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (tt.dsubst (DSub.lift σ)) (.list (A.dsubst (DSub.lift σ))))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) (.cons (th.dsubst (DSub.lift σ)) (tt.dsubst (DSub.lift σ))) (.list (A.dsubst (DSub.lift σ))))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.list ((A.dsubst1 r).dsubst σ)))
    (hbh : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (bh.dsubst σ) ((A.dsubst1 r).dsubst σ))
    (hbt : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (bt.dsubst σ) (.list ((A.dsubst1 r).dsubst σ)))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.cons (bh.dsubst σ) (bt.dsubst σ)) (.list ((A.dsubst1 r).dsubst σ)))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (.list ((A.dsubst1 r).dsubst σ)))
    (hcaph : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((th.dsubst1 r).dsubst σ) (bh.dsubst σ) ((A.dsubst1 r).dsubst σ))
    (hcapt : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((tt.dsubst1 r).dsubst σ) (bt.dsubst σ) (.list ((A.dsubst1 r).dsubst σ))) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.com (.list A) r r' φ t b).dsubst σ)
      ((Tm.cons (.com A r r' φ th bh) (.com (.list A) r r' φ tt bt)).dsubst σ)
      (.list ((A.dsubst1 r').dsubst σ)) := by
  rw [Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht hth htt hteq
  rw [Ty.dsubst1_dsubst] at hb hbh hbt hbeq
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap hcaph hcapt
  exact .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt

private theorem dsubst_mk_fhcom_nil {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) ((Ty.list A).dshift.dsubst (DSub.lift σ)))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) .nil ((Ty.list A).dshift.dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.list (A.dsubst σ)))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) .nil (.list (A.dsubst σ))) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.fhcom (.list A) r r' φ t b).dsubst σ) .nil (.list (A.dsubst σ)) := by
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht hteq
  exact .fhcom_nil hA ht hteq hb hbeq

private theorem dsubst_mk_fhcom_cons {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) ((Ty.list A).dshift.dsubst (DSub.lift σ)))
    (hth : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (th.dsubst (DSub.lift σ)) (A.dshift.dsubst (DSub.lift σ)))
    (htt : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (tt.dsubst (DSub.lift σ)) ((Ty.list A).dshift.dsubst (DSub.lift σ)))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) (.cons (th.dsubst (DSub.lift σ)) (tt.dsubst (DSub.lift σ))) ((Ty.list A).dshift.dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.list (A.dsubst σ)))
    (hbh : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (bh.dsubst σ) (A.dsubst σ))
    (hbt : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (bt.dsubst σ) (.list (A.dsubst σ)))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.cons (bh.dsubst σ) (bt.dsubst σ)) (.list (A.dsubst σ)))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (.list (A.dsubst σ)))
    (hcaph : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((th.dsubst1 r).dsubst σ) (bh.dsubst σ) (A.dsubst σ))
    (hcapt : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((tt.dsubst1 r).dsubst σ) (bt.dsubst σ) (.list (A.dsubst σ))) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.fhcom (.list A) r r' φ t b).dsubst σ)
      ((Tm.cons (.com A.dshift r r' φ th bh) (.fhcom (.list A) r r' φ tt bt)).dsubst σ)
      (.list (A.dsubst σ)) := by
  simp only [Tm.dsubst, Ty.dsubst, ← Ty.dshift_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht hth htt hteq
  rw [Tm.dsubst1_dsubst] at hcap hcaph hcapt
  exact .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt

set_option maxHeartbeats 1200000 in
mutual
  theorem CtxWf.dsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWf S Φ Γ → ∀ {k : Nat} (σ : DSub k d), CtxWf S (Φ.dsubst σ) (Γ.dsubst σ)
    | _, _, _, _, .nil, _, _ => .nil
    | _, _, _, _, .snoc hΓ hA, _, σ => .snoc (hΓ.dsubst σ) (hA.dsubst σ)

  theorem TyWf.dsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A → ∀ {k : Nat} (σ : DSub k d), TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ)
    | _, _, _, _, _, .empty hΓ, _, σ => .empty (hΓ.dsubst σ)
    | _, _, _, _, _, .unit hΓ, _, σ => .unit (hΓ.dsubst σ)
    | _, _, _, _, _, .bool hΓ, _, σ => .bool (hΓ.dsubst σ)
    | _, _, _, _, _, .nat hΓ, _, σ => .nat (hΓ.dsubst σ)
    | _, _, _, _, _, .sum hA hB, _, σ => .sum (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, .pi hA hB, _, σ => .pi (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, .sigma hA hB, _, σ => .sigma (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, .pathP hA h0 h1, _, σ =>
        dsubst_mk_pathP_ty σ (hA.dsubst (DSub.lift σ)) (h0.dsubst σ) (h1.dsubst σ)
    | _, _, _, _, _, .u l hΓ, _, σ => .u l (hΓ.dsubst σ)
    | _, _, _, _, _, .el ha, _, σ => .el (ha.dsubst σ)
    | _, _, _, _, _, .glue hT hB he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glue (hT.dsubst σ) (hB.dsubst σ) he'
    | _, _, _, _, _, .list hA, _, σ => .list (hA.dsubst σ)
    | _, _, _, _, _, .s1 hΓ, _, σ => .s1 (hΓ.dsubst σ)
    | _, _, _, _, _, .susp hA, _, σ => .susp (hA.dsubst σ)
    | _, _, _, _, _, .trunc hA, _, σ => .trunc (hA.dsubst σ)

  theorem HasType.dsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A → ∀ {k : Nat} (σ : DSub k d), HasType S (Φ.dsubst σ) (Γ.dsubst σ) (t.dsubst σ) (A.dsubst σ)
    | _, _, _, _, _, _, .var hΓ x, _, σ => by
        rw [← Ctx.lookup_dsubst]
        exact .var (hΓ.dsubst σ) x
    | _, _, _, _, _, _, .const hΓ hc, _, σ => by
        rw [Ty.closedShift_dsubst]
        exact .const (hΓ.dsubst σ) hc
    | _, _, _, _, _, _, .emptyRec hC ht, _, σ => by
        rw [Ty.tsubst1_dsubst]
        exact .emptyRec (hC.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, .tt hΓ, _, σ => .tt (hΓ.dsubst σ)
    | _, _, _, _, _, _, .true hΓ, _, σ => .true (hΓ.dsubst σ)
    | _, _, _, _, _, _, .false hΓ, _, σ => .false (hΓ.dsubst σ)
    | _, _, _, _, _, _, .boolRec hC ht h0 h1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have h0' := h0.dsubst σ; rw [Ty.tsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.tsubst1_dsubst] at h1'
        exact .boolRec (hC.dsubst σ) (ht.dsubst σ) h0' h1'
    | _, _, _, _, _, _, .zero hΓ, _, σ => .zero (hΓ.dsubst σ)
    | _, _, _, _, _, _, .succ ht, _, σ => .succ (ht.dsubst σ)
    | _, _, _, _, _, _, .natRec hC hz hs ht, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hs' := hs.dsubst σ; rw [Ty.natStep_dsubst] at hs'
        exact .natRec (hC.dsubst σ) hz' hs' (ht.dsubst σ)
    | _, _, _, _, _, _, .inl hA hB ht, _, σ => .inl (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, .inr hA hB hu, _, σ => .inr (hA.dsubst σ) (hB.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.inlSub_dsubst] at hu'
        have hv' := hv.dsubst σ; rw [Ty.inrSub_dsubst] at hv'
        exact .sumRec (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hu' hv' (ht.dsubst σ)
    | _, _, _, _, _, _, .lam hA ht, _, σ => .lam (hA.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, .app hf hu, _, σ => by
        rw [Ty.tsubst1_dsubst]
        exact .app (hf.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, .pair hA hB ht hu, _, σ => by
        have hu' := hu.dsubst σ; rw [Ty.tsubst1_dsubst] at hu'
        exact .pair (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ) hu'
    | _, _, _, _, _, _, .fst hp, _, σ => .fst (hp.dsubst σ)
    | _, _, _, _, _, _, .snd hp, _, σ => by
        rw [Ty.tsubst1_dsubst]
        exact .snd (hp.dsubst σ)
    | _, _, _, _, _, _, .plam hA ht h0 h1, _, σ => by
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ht'
        have h0' := h0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h1'
        exact .plam hA' ht' h0' h1'
    | _, _, _, _, _, _, .papp hp r, _, σ => by
        rw [Ty.dsubst1_dsubst]
        exact .papp (hp.dsubst σ) (r.subst σ)
    | _, _, _, _, _, _, .abort hbot hA, _, σ => .abort (hbot.dsubst σ) (hA.dsubst σ)
    | _, _, _, _, _, _, .split hcov hA ht hu hov, _, σ =>
        .split (hcov.dsubst σ) (hA.dsubst σ) (ht.dsubst σ) (hu.dsubst σ) (hov.dsubst σ)
    | _, _, _, _, _, _, .com hA ht hb hcap, _, σ =>
        dsubst_mk_com σ (hA.dsubst (DSub.lift σ)) (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, .fhcom hd hA ht hb hcap, _, σ =>
        dsubst_mk_fhcom σ hd (hA.dsubst σ) (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, .ann hA ht, _, σ => .ann (hA.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, .cEmpty l hΓ, _, σ => .cEmpty l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cUnit l hΓ, _, σ => .cUnit l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cBool l hΓ, _, σ => .cBool l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cNat l hΓ, _, σ => .cNat l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cU hjl hΓ, _, σ => .cU hjl (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cSum ha hb, _, σ => .cSum (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .cPi ha hb, _, σ => .cPi (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .cSigma ha hb, _, σ => .cSigma (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .cPathP ha h0 h1, _, σ => by
        have ha' := ha.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ha'
        have h0' := h0.dsubst σ; change HasType S _ _ _ (.el (Tm.dsubst σ _)) at h0'; rw [Tm.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; change HasType S _ _ _ (.el (Tm.dsubst σ _)) at h1'; rw [Tm.dsubst1_dsubst] at h1'
        exact .cPathP ha' h0' h1'
    | _, _, _, _, _, _, .cGlue ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .cGlue (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, .lift ha, _, σ => .lift (ha.dsubst σ)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glueTm (hT.dsubst σ) (hB.dsubst σ) he' (ht.dsubst σ) (ha.dsubst σ) (hbd.dsubst σ)
    | _, _, _, _, _, _, .unglue hT hB he hg, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .unglue (hT.dsubst σ) (hB.dsubst σ) he' (hg.dsubst σ)
    | _, _, _, _, _, _, .nil hA, _, σ => .nil (hA.dsubst σ)
    | _, _, _, _, _, _, .cons hh ht, _, σ => .cons (hh.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, .listRec hA hC hz hc hxs, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hc' := hc.dsubst σ
        rw [Ty.listStep_dsubst, Ctx.dsubst, Ty.listMotive_dsubst, Ctx.dsubst, Ty.dsubst, Ty.dsubst_tren_comm] at hc'
        exact .listRec (hA.dsubst σ) (hC.dsubst σ) hz' hc' (hxs.dsubst σ)
    | _, _, _, _, _, _, .cList ha, _, σ => .cList (ha.dsubst σ)
    | _, _, _, _, _, _, .base hΓ, _, σ => .base (hΓ.dsubst σ)
    | _, _, _, _, _, _, .loop r hΓ, _, σ => .loop (r.subst σ) (hΓ.dsubst σ)
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hb' := hb.dsubst σ; rw [Ty.tsubst1_dsubst] at hb'
        have hl' := hl.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst] at hl'
        have hl0' := hl0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl0'
        have hl1' := hl1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl1'
        exact .s1Rec (hC.dsubst σ) hb' hl' hl0' hl1' (hx.dsubst σ)
    | _, _, _, _, _, _, .cS1 l hΓ, _, σ => .cS1 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .north hA, _, σ => .north (hA.dsubst σ)
    | _, _, _, _, _, _, .south hA, _, σ => .south (hA.dsubst σ)
    | _, _, _, _, _, _, .merid r ha, _, σ => .merid (r.subst σ) (ha.dsubst σ)
    | _, _, _, _, _, _, .suspRec hA hC hn hs hm hm0 hm1 hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hn' := hn.dsubst σ; rw [Ty.tsubst1_dsubst] at hn'
        have hs' := hs.dsubst σ; rw [Ty.tsubst1_dsubst] at hs'
        have hm' := hm.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hm'
        have hm0' := hm0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0'
        have hm1' := hm1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1'
        exact .suspRec (hA.dsubst σ) (hC.dsubst σ) hn' hs' hm' hm0' hm1' (hx.dsubst σ)
    | _, _, _, _, _, _, .coeSusp hA hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeSusp hA' hb'
    | _, _, _, _, _, _, .cSusp ha, _, σ => .cSusp (ha.dsubst σ)
    | _, _, _, _, _, _, .inTrunc ha, _, σ => .inTrunc (ha.dsubst σ)
    | _, _, _, _, _, _, .squash r hx hy, _, σ => .squash (r.subst σ) (hx.dsubst σ) (hy.dsubst σ)
    | _, _, _, _, _, _, .truncRec hA hC hf hsq hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; rw [Ty.inTruncSub_dsubst] at hf'
        have hsq' := hsq.dsubst σ; rw [truncSqTy_dsubst] at hsq'
        exact .truncRec (hA.dsubst σ) (hC.dsubst σ) hf' hsq' (hx.dsubst σ)
    | _, _, _, _, _, _, .coeTrunc hA hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeTrunc hA' hb'
    | _, _, _, _, _, _, .cTrunc ha, _, σ => .cTrunc (ha.dsubst σ)
    | _, _, _, _, _, _, .conv ht hAB, _, σ => .conv (ht.dsubst σ) (hAB.dsubst σ)

  theorem TyEq.dsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEq S Φ Γ A B → ∀ {k : Nat} (σ : DSub k d), TyEq S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ) (B.dsubst σ)
    | _, _, _, _, _, _, .refl hA, _, σ => .refl (hA.dsubst σ)
    | _, _, _, _, _, _, .sym h, _, σ => .sym (h.dsubst σ)
    | _, _, _, _, _, _, .trans h1 h2, _, σ => .trans (h1.dsubst σ) (h2.dsubst σ)
    | _, _, _, _, _, _, .absurd hbot hA hB, _, σ => .absurd (hbot.dsubst σ) (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, _, .split hcov hA hB h1 h2, _, σ =>
        .split (hcov.dsubst σ) (hA.dsubst σ) (hB.dsubst σ) (h1.dsubst σ) (h2.dsubst σ)
    | _, _, _, _, _, _, .sum hA hB, _, σ => .sum (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, _, .pi hAwf hA hB, _, σ => .pi (hAwf.dsubst σ) (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, _, .sigma hAwf hA hB, _, σ => .sigma (hAwf.dsubst σ) (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, _, .pathP hA h0 h1, _, σ => by
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have h0' := h0.dsubst σ; rw [Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.dsubst1_dsubst] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, _, .el_cong ha, _, σ => .el_cong (ha.dsubst σ)
    | _, _, _, _, _, _, .el_cEmpty l hΓ, _, σ => .el_cEmpty l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cUnit l hΓ, _, σ => .el_cUnit l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cBool l hΓ, _, σ => .el_cBool l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cNat l hΓ, _, σ => .el_cNat l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cU hjl hΓ, _, σ => .el_cU hjl (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cSum ha hb, _, σ => .el_cSum (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .el_cPi ha hb, _, σ => .el_cPi (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .el_cSigma ha hb, _, σ => .el_cSigma (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .el_cPathP ha h0 h1, _, σ => by
        have ha' := ha.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ha'
        have h0' := h0.dsubst σ; change HasType S _ _ _ (.el (Tm.dsubst σ _)) at h0'; rw [Tm.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; change HasType S _ _ _ (.el (Tm.dsubst σ _)) at h1'; rw [Tm.dsubst1_dsubst] at h1'
        exact .el_cPathP ha' h0' h1'
    | _, _, _, _, _, _, .el_cGlue ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .el_cGlue (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, .el_lift ha, _, σ => .el_lift (ha.dsubst σ)
    | _, _, _, _, _, _, .glue_face hφ hT hB he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glue_face (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he'
    | _, _, _, _, _, _, .glue_cong hφ hT hB he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glue_cong (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he'
    | _, _, _, _, _, _, .sum_inj_l h, _, σ => .sum_inj_l (h.dsubst σ)
    | _, _, _, _, _, _, .sum_inj_r h, _, σ => .sum_inj_r (h.dsubst σ)
    | _, _, _, _, _, _, .pi_inj_dom h, _, σ => .pi_inj_dom (h.dsubst σ)
    | _, _, _, _, _, _, .pi_inj_cod h ha, _, σ => by
        rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst]; exact .pi_inj_cod (h.dsubst σ) (ha.dsubst σ)
    | _, _, _, _, _, _, .sigma_inj_dom h, _, σ => .sigma_inj_dom (h.dsubst σ)
    | _, _, _, _, _, _, .sigma_inj_cod h ha, _, σ => by
        rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst]; exact .sigma_inj_cod (h.dsubst σ) (ha.dsubst σ)
    | _, _, _, _, _, _, .pathP_inj_ty r h, _, σ => by
        rw [Ty.dsubst1_dsubst, Ty.dsubst1_dsubst]; exact .pathP_inj_ty (r.subst σ) (h.dsubst σ)
    | _, _, _, _, _, _, .u_pred_inj h, _, σ => .u_pred_inj (h.dsubst σ)
    | _, _, _, _, _, _, .u_succ_cong h, _, σ => .u_succ_cong (h.dsubst σ)
    | _, _, _, _, _, _, .list h, _, σ => .list (h.dsubst σ)
    | _, _, _, _, _, _, .el_cList ha, _, σ => .el_cList (ha.dsubst σ)
    | _, _, _, _, _, _, .list_inj h, _, σ => .list_inj (h.dsubst σ)
    | _, _, _, _, _, _, .el_cS1 l hΓ, _, σ => .el_cS1 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .susp h, _, σ => .susp (h.dsubst σ)
    | _, _, _, _, _, _, .el_cSusp ha, _, σ => .el_cSusp (ha.dsubst σ)
    | _, _, _, _, _, _, .susp_inj h, _, σ => .susp_inj (h.dsubst σ)
    | _, _, _, _, _, _, .trunc h, _, σ => .trunc (h.dsubst σ)
    | _, _, _, _, _, _, .el_cTrunc ha, _, σ => .el_cTrunc (ha.dsubst σ)
    | _, _, _, _, _, _, .trunc_inj h, _, σ => .trunc_inj (h.dsubst σ)

  theorem TmEq.dsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEq S Φ Γ t u A → ∀ {k : Nat} (σ : DSub k d), TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (t.dsubst σ) (u.dsubst σ) (A.dsubst σ)
    | _, _, _, _, _, _, _, .refl ht, _, σ => .refl (ht.dsubst σ)
    | _, _, _, _, _, _, _, .sym h, _, σ => .sym (h.dsubst σ)
    | _, _, _, _, _, _, _, .trans h1 h2, _, σ => .trans (h1.dsubst σ) (h2.dsubst σ)
    | _, _, _, _, _, _, _, .conv h hAB, _, σ => .conv (h.dsubst σ) (hAB.dsubst σ)
    | _, _, _, _, _, _, _, .absurd hbot ht hu, _, σ => .absurd (hbot.dsubst σ) (ht.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, _, .split hcov ht hu h1 h2, _, σ =>
        .split (hcov.dsubst σ) (ht.dsubst σ) (hu.dsubst σ) (h1.dsubst σ) (h2.dsubst σ)
    | _, _, _, _, _, _, _, .const_delta hΓ hc, _, σ => by
        rw [Tm.closedShift_dsubst, Ty.closedShift_dsubst]
        exact .const_delta (hΓ.dsubst σ) hc
    | _, _, _, _, _, _, _, .ann_beta hA ht, _, σ => .ann_beta (hA.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .unit_eta ht hu, _, σ => .unit_eta (ht.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have h0' := h0.dsubst σ; rw [Ty.tsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.tsubst1_dsubst] at h1'
        exact .boolRec_true (hC.dsubst σ) h0' h1'
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have h0' := h0.dsubst σ; rw [Ty.tsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.tsubst1_dsubst] at h1'
        exact .boolRec_false (hC.dsubst σ) h0' h1'
    | _, _, _, _, _, _, _, .natRec_zero hC hz hs, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hs' := hs.dsubst σ; rw [Ty.natStep_dsubst] at hs'
        exact .natRec_zero (hC.dsubst σ) hz' hs'
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht, _, σ => by
        rw [Tm.tsubst2_dsubst, Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hs' := hs.dsubst σ; rw [Ty.natStep_dsubst] at hs'
        exact .natRec_succ (hC.dsubst σ) hz' hs' (ht.dsubst σ)
    | _, _, _, _, _, _, _, .sumRec_inl hA hB hC hu hv ha, _, σ => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.inlSub_dsubst] at hu'
        have hv' := hv.dsubst σ; rw [Ty.inrSub_dsubst] at hv'
        exact .sumRec_inl (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hu' hv' (ha.dsubst σ)
    | _, _, _, _, _, _, _, .sumRec_inr hA hB hC hu hv hb, _, σ => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.inlSub_dsubst] at hu'
        have hv' := hv.dsubst σ; rw [Ty.inrSub_dsubst] at hv'
        exact .sumRec_inr (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hu' hv' (hb.dsubst σ)
    | _, _, _, _, _, _, _, .pi_beta hA ht hu, _, σ => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        exact .pi_beta (hA.dsubst σ) (ht.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, _, .pi_eta hA hf hg h, _, σ => by
        have h' := h.dsubst σ
        simp only [Tm.dsubst, Tm.tshift, Tm.dsubst_tren_comm] at h'
        exact .pi_eta (hA.dsubst σ) (hf.dsubst σ) (hg.dsubst σ) h'
    | _, _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu, _, σ => by
        have hu' := hu.dsubst σ; rw [Ty.tsubst1_dsubst] at hu'
        exact .sigma_fst_beta (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ) hu'
    | _, _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.tsubst1_dsubst] at hu'
        exact .sigma_snd_beta (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ) hu'
    | _, _, _, _, _, _, _, .sigma_eta hp hq hfst hsnd, _, σ => by
        have hsnd' := hsnd.dsubst σ; rw [Ty.tsubst1_dsubst] at hsnd'
        exact .sigma_eta (hp.dsubst σ) (hq.dsubst σ) (hfst.dsubst σ) hsnd'
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 h1, _, σ => by
        rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ht'
        have h0' := h0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h1'
        exact .papp_plam (r.subst σ) hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_zero hp, _, σ => by
        rw [Ty.dsubst1_dsubst]
        exact .papp_zero (hp.dsubst σ)
    | _, _, _, _, _, _, _, .papp_one hp, _, σ => by
        rw [Ty.dsubst1_dsubst]
        exact .papp_one (hp.dsubst σ)
    | _, _, _, _, _, _, _, .pathP_eta hp hq h, _, σ => by
        have h' := h.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h'
        simp only [Tm.dsubst, ← Tm.dshift_dsubst] at h'
        exact .pathP_eta (hp.dsubst σ) (hq.dsubst σ) h'
    | _, _, _, _, _, _, _, .split_l hφ hA ht hu hov, _, σ =>
        .split_l (hφ.dsubst σ) (hA.dsubst σ) (ht.dsubst σ) (hu.dsubst σ) (hov.dsubst σ)
    | _, _, _, _, _, _, _, .split_r hψ hA ht hu hov, _, σ =>
        .split_r (hψ.dsubst σ) (hA.dsubst σ) (ht.dsubst σ) (hu.dsubst σ) (hov.dsubst σ)
    | _, _, _, _, _, _, _, .com_refl hrr' hA ht hb hcap, _, σ => by
        rw [Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have hb' := hb.dsubst σ; rw [Ty.dsubst1_dsubst] at hb'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_refl (hrr'.dsubst σ) hA' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hcap, _, σ => by
        rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have hb' := hb.dsubst σ; rw [Ty.dsubst1_dsubst] at hb'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_face (hφ.dsubst σ) hA' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_fhcom (A := A0) hd hA ht hb hcap, _, σ => by
        simp only [Tm.dsubst, ← Ty.dshift_dsubst]
        have hd' : (A0.dsubst σ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_dsubst]; exact hd
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .com_fhcom hd' (hA.dsubst σ) ht' (hb.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hcap, _, σ =>
        dsubst_mk_com_pi σ (hA.dsubst (DSub.lift σ)) (hB.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hcap, _, σ =>
        dsubst_mk_com_sigma σ (hA.dsubst (DSub.lift σ)) (hB.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hcap, _, σ =>
        dsubst_mk_com_pathP σ (hA.dsubst (DSub.lift (DSub.lift σ)))
          (ha0.dsubst (DSub.lift σ)) (ha1.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, σ =>
        dsubst_mk_com_sum_inl σ (hA.dsubst (DSub.lift σ)) (hB.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (ht0.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hb0.dsubst σ) (hbeq.dsubst σ) (hcap.dsubst σ) (hcap0.dsubst σ)
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, σ =>
        dsubst_mk_com_sum_inr σ (hA.dsubst (DSub.lift σ)) (hB.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (ht0.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hb0.dsubst σ) (hbeq.dsubst σ) (hcap.dsubst σ) (hcap0.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_refl (A := A0) hd hrr' hA ht hb hcap, _, σ => by
        have hd' : (A0.dsubst σ).hasFhcom = true := by rw [Ty.hasFhcom_dsubst]; exact hd
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .fhcom_refl hd' (hrr'.dsubst σ) (hA.dsubst σ) ht' (hb.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .fhcom_face (A := A0) hd hφ hA ht hb hcap, _, σ => by
        rw [Tm.dsubst1_dsubst]
        have hd' : (A0.dsubst σ).hasFhcom = true := by rw [Ty.hasFhcom_dsubst]; exact hd
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .fhcom_face hd' (hφ.dsubst σ) (hA.dsubst σ) ht' (hb.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .fhcom_true ht hb hteq hbeq, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have hteq' := hteq.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hteq'
        exact .fhcom_true ht' (hb.dsubst σ) hteq' (hbeq.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_false ht hb hteq hbeq, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have hteq' := hteq.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hteq'
        exact .fhcom_false ht' (hb.dsubst σ) hteq' (hbeq.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_zero ht hb hteq hbeq, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have hteq' := hteq.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hteq'
        exact .fhcom_zero ht' (hb.dsubst σ) hteq' (hbeq.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 hteq hb hb0 hbeq hcap hcap0, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have ht0' := ht0.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht0'
        have hteq' := hteq.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hteq'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        have hcap0' := hcap0.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap0'
        exact .fhcom_succ ht' ht0' hteq' (hb.dsubst σ) (hb0.dsubst σ) (hbeq.dsubst σ) hcap' hcap0'
    | _, _, _, _, _, _, _, .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, σ =>
        dsubst_mk_fhcom_inl σ (hA.dsubst σ) (hB.dsubst σ)
          (ht.dsubst (DSub.lift σ)) (ht0.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hb0.dsubst σ) (hbeq.dsubst σ) (hcap.dsubst σ) (hcap0.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, σ =>
        dsubst_mk_fhcom_inr σ (hA.dsubst σ) (hB.dsubst σ)
          (ht.dsubst (DSub.lift σ)) (ht0.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hb0.dsubst σ) (hbeq.dsubst σ) (hcap.dsubst σ) (hcap0.dsubst σ)
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht, _, σ => by
        rw [Ty.tsubst1_dsubst]
        exact .emptyRec_cong (hC.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .boolRec_cong hC ht h0 h1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have h0' := h0.dsubst σ; rw [Ty.tsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.tsubst1_dsubst] at h1'
        exact .boolRec_cong (hC.dsubst σ) (ht.dsubst σ) h0' h1'
    | _, _, _, _, _, _, _, .succ_cong ht, _, σ => .succ_cong (ht.dsubst σ)
    | _, _, _, _, _, _, _, .natRec_cong hCwf hC hz hs ht, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hs' := hs.dsubst σ; rw [Ty.natStep_dsubst] at hs'
        exact .natRec_cong (hCwf.dsubst σ) (hC.dsubst σ) hz' hs' (ht.dsubst σ)
    | _, _, _, _, _, _, _, .inl_cong hA hB ht, _, σ => .inl_cong (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .inr_cong hA hB hu, _, σ => .inr_cong (hA.dsubst σ) (hB.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, _, .sumRec_cong hA hB hC hu hv ht, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.inlSub_dsubst] at hu'
        have hv' := hv.dsubst σ; rw [Ty.inrSub_dsubst] at hv'
        exact .sumRec_cong (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hu' hv' (ht.dsubst σ)
    | _, _, _, _, _, _, _, .lam_cong hAwf hA ht, _, σ => .lam_cong (hAwf.dsubst σ) (hA.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .app_cong hf hu, _, σ => by
        rw [Ty.tsubst1_dsubst]
        exact .app_cong (hf.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu, _, σ => by
        have hu' := hu.dsubst σ; rw [Ty.tsubst1_dsubst] at hu'
        exact .pair_cong (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ) hu'
    | _, _, _, _, _, _, _, .fst_cong hp, _, σ => .fst_cong (hp.dsubst σ)
    | _, _, _, _, _, _, _, .snd_cong hp, _, σ => by
        rw [Ty.tsubst1_dsubst]
        exact .snd_cong (hp.dsubst σ)
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1, _, σ => by
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ht'
        have h0' := h0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h1'
        exact .plam_cong hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_cong hp hrr', _, σ => by
        rw [Ty.dsubst1_dsubst]
        exact .papp_cong (hp.dsubst σ) (hrr'.dsubst σ)
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov, _, σ =>
        .split_cong (hcov.dsubst σ) (hA.dsubst σ) (hφ.dsubst σ) (hψ.dsubst σ)
          (ht.dsubst σ) (hu.dsubst σ) (hov.dsubst σ)
    | _, _, _, _, _, _, _, .com_cong hA hr hr' hφ ht hb hcap, _, σ =>
        dsubst_mk_com_cong σ (hA.dsubst (DSub.lift σ)) hr hr' hφ (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_cong hd1 hd2 hA hr hr' hφ ht hb hcap, _, σ =>
        dsubst_mk_fhcom_cong σ hd1 hd2 (hA.dsubst σ) hr hr' hφ (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .ann_cong hA ht, _, σ => .ann_cong (hA.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hcap, _, σ =>
        dsubst_mk_com_glue σ (hT.dsubst (DSub.lift σ)) (hB.dsubst (DSub.lift σ)) (he.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .com_u hΓ ht hb hcap, _, σ =>
        dsubst_mk_com_u σ (hΓ.dsubst σ) (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cEmpty l hΓ, _, σ => .lift_cEmpty l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cUnit l hΓ, _, σ => .lift_cUnit l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cBool l hΓ, _, σ => .lift_cBool l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cNat l hΓ, _, σ => .lift_cNat l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cU hjl hΓ, _, σ => .lift_cU hjl (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cSum ha hb, _, σ => .lift_cSum (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cPi ha hb, _, σ => .lift_cPi (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cSigma ha hb, _, σ => .lift_cSigma (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cPathP ha h0 h1, _, σ => by
        have ha' := ha.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ha'
        have h0' := h0.dsubst σ; change HasType S _ _ _ (.el (Tm.dsubst σ _)) at h0'; rw [Tm.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; change HasType S _ _ _ (.el (Tm.dsubst σ _)) at h1'; rw [Tm.dsubst1_dsubst] at h1'
        exact .lift_cPathP ha' h0' h1'
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .lift_cGlue (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .cGlue_face (hφ.dsubst σ) (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht ha hbd, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glueTm_face (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he' (ht.dsubst σ) (ha.dsubst σ) (hbd.dsubst σ)
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .unglue_face (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he' (hg.dsubst σ)
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hbd, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .unglue_beta (hT.dsubst σ) (hB.dsubst σ) he' (ht.dsubst σ) (ha.dsubst σ) (hbd.dsubst σ)
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 hface hung, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glue_eta (hT.dsubst σ) (hB.dsubst σ) he' (hg1.dsubst σ) (hg2.dsubst σ) (hface.dsubst σ) (hung.dsubst σ)
    | _, _, _, _, _, _, _, .cSum_cong ha hb, _, σ => .cSum_cong (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .cPi_cong hawf ha hb, _, σ => .cPi_cong (hawf.dsubst σ) (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .cSigma_cong hawf ha hb, _, σ => .cSigma_cong (hawf.dsubst σ) (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .cPathP_cong ha h0 h1, _, σ => by
        have ha' := ha.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ha'
        have h0' := h0.dsubst σ; change TmEq S _ _ _ _ (.el (Tm.dsubst σ _)) at h0'; rw [Tm.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; change TmEq S _ _ _ _ (.el (Tm.dsubst σ _)) at h1'; rw [Tm.dsubst1_dsubst] at h1'
        exact .cPathP_cong ha' h0' h1'
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .cGlue_cong (hφ.dsubst σ) (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, _, .lift_cong ha, _, σ => .lift_cong (ha.dsubst σ)
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hbd, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glueTm_cong (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he' (ht.dsubst σ) (ha.dsubst σ) (hbd.dsubst σ)
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .unglue_cong (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he' (hg.dsubst σ)
    | _, _, _, _, _, _, _, .listRec_nil hA hC hz hc, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hc' := hc.dsubst σ
        rw [Ty.listStep_dsubst, Ctx.dsubst, Ty.listMotive_dsubst, Ctx.dsubst, Ty.dsubst, Ty.dsubst_tren_comm] at hc'
        exact .listRec_nil (hA.dsubst σ) (hC.dsubst σ) hz' hc'
    | _, _, _, _, _, _, _, .listRec_cons hA hC hz hc hh ht, _, σ => by
        rw [Ty.tsubst1_dsubst, Tm.tsubst3_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hc' := hc.dsubst σ
        rw [Ty.listStep_dsubst, Ctx.dsubst, Ty.listMotive_dsubst, Ctx.dsubst, Ty.dsubst, Ty.dsubst_tren_comm] at hc'
        exact .listRec_cons (hA.dsubst σ) (hC.dsubst σ) hz' hc' (hh.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .com_list_nil hA ht hteq hb hbeq, _, σ =>
        dsubst_mk_com_list_nil σ (hA.dsubst (DSub.lift σ)) (ht.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hbeq.dsubst σ)
    | _, _, _, _, _, _, _, .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, σ =>
        dsubst_mk_com_list_cons σ (hA.dsubst (DSub.lift σ)) (ht.dsubst (DSub.lift σ)) (hth.dsubst (DSub.lift σ))
          (htt.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hbh.dsubst σ) (hbt.dsubst σ) (hbeq.dsubst σ)
          (hcap.dsubst σ) (hcaph.dsubst σ) (hcapt.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_nil hA ht hteq hb hbeq, _, σ =>
        dsubst_mk_fhcom_nil σ (hA.dsubst σ) (ht.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hbeq.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, σ =>
        dsubst_mk_fhcom_cons σ (hA.dsubst σ) (ht.dsubst (DSub.lift σ)) (hth.dsubst (DSub.lift σ))
          (htt.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hbh.dsubst σ) (hbt.dsubst σ) (hbeq.dsubst σ)
          (hcap.dsubst σ) (hcaph.dsubst σ) (hcapt.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cList ha, _, σ => .lift_cList (ha.dsubst σ)
    | _, _, _, _, _, _, _, .cons_cong hh ht, _, σ => .cons_cong (hh.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .listRec_cong hA hCwf hC hz hc hxs, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hc' := hc.dsubst σ
        rw [Ty.listStep_dsubst, Ctx.dsubst, Ty.listMotive_dsubst, Ctx.dsubst, Ty.dsubst, Ty.dsubst_tren_comm] at hc'
        exact .listRec_cong (hA.dsubst σ) (hCwf.dsubst σ) (hC.dsubst σ) hz' hc' (hxs.dsubst σ)
    | _, _, _, _, _, _, _, .cList_cong ha, _, σ => .cList_cong (ha.dsubst σ)
    | _, _, _, _, _, _, _, .loop_zero hΓ, _, σ => .loop_zero (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .loop_one hΓ, _, σ => .loop_one (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .loop_cong hΓ hrr', _, σ => .loop_cong (hΓ.dsubst σ) (hrr'.dsubst σ)
    | _, _, _, _, _, _, _, .s1Rec_base hC hb hl hl0 hl1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hb' := hb.dsubst σ; rw [Ty.tsubst1_dsubst] at hb'
        have hl' := hl.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst] at hl'
        have hl0' := hl0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl0'
        have hl1' := hl1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl1'
        exact .s1Rec_base (hC.dsubst σ) hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_loop r hC hb hl hl0 hl1, _, σ => by
        rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst]
        have hb' := hb.dsubst σ; rw [Ty.tsubst1_dsubst] at hb'
        have hl' := hl.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst] at hl'
        have hl0' := hl0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl0'
        have hl1' := hl1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl1'
        exact .s1Rec_loop (r.subst σ) (hC.dsubst σ) hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_fhcom hC hb hl hl0 hl1 ht ha hcap, _, σ => by
        rw [s1RecFhcomReduct_dsubst, Ty.tsubst1_dsubst]
        have hb' := hb.dsubst σ; rw [Ty.tsubst1_dsubst] at hb'
        have hl' := hl.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst] at hl'
        have hl0' := hl0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl0'
        have hl1' := hl1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl1'
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .s1Rec_fhcom (hC.dsubst σ) hb' hl' hl0' hl1' ht' (ha.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .lift_cS1 l hΓ, _, σ => .lift_cS1 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .s1Rec_cong hCwf hC hb hl hl0 hl1 hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hb' := hb.dsubst σ; rw [Ty.tsubst1_dsubst] at hb'
        have hl' := hl.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst] at hl'
        have hl0_d := hl0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl0_d
        have hl1_d := hl1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl1_d
        exact .s1Rec_cong (hCwf.dsubst σ) (hC.dsubst σ) hb' hl' hl0_d hl1_d (hx.dsubst σ)
    | _, _, _, _, _, _, _, .merid_zero ha, _, σ => .merid_zero (ha.dsubst σ)
    | _, _, _, _, _, _, _, .merid_one ha, _, σ => .merid_one (ha.dsubst σ)
    | _, _, _, _, _, _, _, .merid_cong ha hrr', _, σ => .merid_cong (ha.dsubst σ) (hrr'.dsubst σ)
    | _, _, _, _, _, _, _, .suspRec_north hA hC hn hs hm hm0 hm1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hn' := hn.dsubst σ; rw [Ty.tsubst1_dsubst] at hn'
        have hs' := hs.dsubst σ; rw [Ty.tsubst1_dsubst] at hs'
        have hm' := hm.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hm'
        have hm0' := hm0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0'
        have hm1' := hm1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1'
        exact .suspRec_north (hA.dsubst σ) (hC.dsubst σ) hn' hs' hm' hm0' hm1'
    | _, _, _, _, _, _, _, .suspRec_south hA hC hn hs hm hm0 hm1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hn' := hn.dsubst σ; rw [Ty.tsubst1_dsubst] at hn'
        have hs' := hs.dsubst σ; rw [Ty.tsubst1_dsubst] at hs'
        have hm' := hm.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hm'
        have hm0' := hm0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0'
        have hm1' := hm1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1'
        exact .suspRec_south (hA.dsubst σ) (hC.dsubst σ) hn' hs' hm' hm0' hm1'
    | _, _, _, _, _, _, _, .suspRec_merid r hA hC hn hs hm hm0 hm1 ha, _, σ => by
        rw [Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, Ty.tsubst1_dsubst]
        have hn' := hn.dsubst σ; rw [Ty.tsubst1_dsubst] at hn'
        have hs' := hs.dsubst σ; rw [Ty.tsubst1_dsubst] at hs'
        have hm' := hm.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hm'
        have hm0' := hm0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0'
        have hm1' := hm1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1'
        exact .suspRec_merid (r.subst σ) (hA.dsubst σ) (hC.dsubst σ) hn' hs' hm' hm0' hm1' (ha.dsubst σ)
    | _, _, _, _, _, _, _, .suspRec_fhcom hA hC hn hs hm hm0 hm1 ht ha hcap, _, σ => by
        rw [suspRecFhcomReduct_dsubst, Ty.tsubst1_dsubst]
        have hn' := hn.dsubst σ; rw [Ty.tsubst1_dsubst] at hn'
        have hs' := hs.dsubst σ; rw [Ty.tsubst1_dsubst] at hs'
        have hm' := hm.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hm'
        have hm0' := hm0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0'
        have hm1' := hm1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1'
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst, ← Ty.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .suspRec_fhcom (hA.dsubst σ) (hC.dsubst σ) hn' hs' hm' hm0' hm1' ht' (ha.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .suspRec_cong hA hCwf hC hn hs hm hm0 hm1 hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hn' := hn.dsubst σ; rw [Ty.tsubst1_dsubst] at hn'
        have hs' := hs.dsubst σ; rw [Ty.tsubst1_dsubst] at hs'
        have hm' := hm.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hm'
        have hm0' := hm0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0'
        have hm1' := hm1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1'
        exact .suspRec_cong (hA.dsubst σ) (hCwf.dsubst σ) (hC.dsubst σ) hn' hs' hm' hm0' hm1' (hx.dsubst σ)
    | _, _, _, _, _, _, _, .coeSusp_refl hrr' hA hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeSusp_refl (hrr'.dsubst σ) hA' hb'
    | _, _, _, _, _, _, _, .coeSusp_north hA, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        exact .coeSusp_north hA'
    | _, _, _, _, _, _, _, .coeSusp_south hA, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        exact .coeSusp_south hA'
    | _, _, _, _, _, _, _, .coeSusp_merid hA ha, _, σ => by
        simp only [Tm.dsubst, Tm.coe, Cof.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ha' := ha.dsubst σ; rw [Ty.dsubst1_dsubst] at ha'
        exact .coeSusp_merid hA' ha'
    | _, _, _, _, _, _, _, .coeSusp_fhcom hA hv hc hcap, _, σ => by
        rw [coeSuspFhcomReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hv' := hv.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst, ← Ty.dshift_dsubst, Ty.dsubst1_dsubst] at hv'
        have hc' := hc.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hc'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .coeSusp_fhcom hA' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeSusp_cong hA hr hr' hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeSusp_cong hA' (hr.dsubst σ) (hr'.dsubst σ) hb'
    | _, _, _, _, _, _, _, .com_susp hA hu hb hcap, _, σ => by
        rw [comSuspReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hu' := hu.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hu'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_susp hA' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cSusp ha, _, σ => .lift_cSusp (ha.dsubst σ)
    | _, _, _, _, _, _, _, .cSusp_cong ha, _, σ => .cSusp_cong (ha.dsubst σ)
    | _, _, _, _, _, _, _, .inTrunc_cong ha, _, σ => .inTrunc_cong (ha.dsubst σ)
    | _, _, _, _, _, _, _, .squash_zero hx hy, _, σ => .squash_zero (hx.dsubst σ) (hy.dsubst σ)
    | _, _, _, _, _, _, _, .squash_one hx hy, _, σ => .squash_one (hx.dsubst σ) (hy.dsubst σ)
    | _, _, _, _, _, _, _, .squash_cong hx hy hrr', _, σ =>
        .squash_cong (hx.dsubst σ) (hy.dsubst σ) (hrr'.dsubst σ)
    | _, _, _, _, _, _, _, .truncRec_inTrunc hA hC hf hsq ha, _, σ => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; rw [Ty.inTruncSub_dsubst] at hf'
        have hsq' := hsq.dsubst σ; rw [truncSqTy_dsubst] at hsq'
        exact .truncRec_inTrunc (hA.dsubst σ) (hC.dsubst σ) hf' hsq' (ha.dsubst σ)
    | _, _, _, _, _, _, _, .truncRec_squash r hA hC hf hsq hx hy, _, σ => by
        rw [truncRecSquashReduct_dsubst, Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; rw [Ty.inTruncSub_dsubst] at hf'
        have hsq' := hsq.dsubst σ; rw [truncSqTy_dsubst] at hsq'
        exact .truncRec_squash (r.subst σ) (hA.dsubst σ) (hC.dsubst σ) hf' hsq' (hx.dsubst σ) (hy.dsubst σ)
    | _, _, _, _, _, _, _, .truncRec_fhcom hA hC hf hsq ht ha hcap, _, σ => by
        rw [truncRecFhcomReduct_dsubst, Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; rw [Ty.inTruncSub_dsubst] at hf'
        have hsq' := hsq.dsubst σ; rw [truncSqTy_dsubst] at hsq'
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst, ← Ty.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .truncRec_fhcom (hA.dsubst σ) (hC.dsubst σ) hf' hsq' ht' (ha.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .truncRec_cong hA hCwf hC hf hsq hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; rw [Ty.inTruncSub_dsubst] at hf'
        have hsq' := hsq.dsubst σ; rw [truncSqTy_dsubst] at hsq'
        exact .truncRec_cong (hA.dsubst σ) (hCwf.dsubst σ) (hC.dsubst σ) hf' hsq' (hx.dsubst σ)
    | _, _, _, _, _, _, _, .coeTrunc_refl hrr' hA hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeTrunc_refl (hrr'.dsubst σ) hA' hb'
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc hA ha, _, σ => by
        simp only [Tm.dsubst, Tm.coe, Cof.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ha' := ha.dsubst σ; rw [Ty.dsubst1_dsubst] at ha'
        exact .coeTrunc_inTrunc hA' ha'
    | _, _, _, _, _, _, _, .coeTrunc_squash hA hx hy, _, σ => by
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hx' := hx.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hx'
        have hy' := hy.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hy'
        exact .coeTrunc_squash hA' hx' hy'
    | _, _, _, _, _, _, _, .coeTrunc_fhcom hA hv hc hcap, _, σ => by
        rw [coeTruncFhcomReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hv' := hv.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst, ← Ty.dshift_dsubst, Ty.dsubst1_dsubst] at hv'
        have hc' := hc.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hc'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .coeTrunc_fhcom hA' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeTrunc_cong hA hr hr' hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeTrunc_cong hA' (hr.dsubst σ) (hr'.dsubst σ) hb'
    | _, _, _, _, _, _, _, .com_trunc hA hu hb hcap, _, σ => by
        rw [comTruncReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hu' := hu.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hu'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_trunc hA' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cTrunc ha, _, σ => .lift_cTrunc (ha.dsubst σ)
    | _, _, _, _, _, _, _, .cTrunc_cong ha, _, σ => .cTrunc_cong (ha.dsubst σ)
end

theorem CtxWf.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (h : CtxWf S Φ Γ) :
    CtxWf S Φ.dshift Γ.dshift := h.dsubst DSub.shift

theorem TyWf.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (h : TyWf S Φ Γ A) : TyWf S Φ.dshift Γ.dshift A.dshift := h.dsubst DSub.shift

theorem HasType.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (h : HasType S Φ Γ t A) : HasType S Φ.dshift Γ.dshift t.dshift A.dshift := h.dsubst DSub.shift

theorem TyEq.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S Φ Γ A B) : TyEq S Φ.dshift Γ.dshift A.dshift B.dshift := h.dsubst DSub.shift

theorem TmEq.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (h : TmEq S Φ Γ t u A) : TmEq S Φ.dshift Γ.dshift t.dshift u.dshift A.dshift := h.dsubst DSub.shift

theorem TyWf.dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
    (h : TyWf S Φ.dshift Γ.dshift A) (r : Dim d) : TyWf S Φ Γ (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem HasType.dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : HasType S Φ.dshift Γ.dshift t A) (r : Dim d) : HasType S Φ Γ (t.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem TyEq.dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty (d + 1) n}
    (h : TyEq S Φ.dshift Γ.dshift A A') (r : Dim d) : TyEq S Φ Γ (A.dsubst1 r) (A'.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem TmEq.dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : TmEq S Φ.dshift Γ.dshift t u A) (r : Dim d) :
    TmEq S Φ Γ (t.dsubst1 r) (u.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

private theorem faceCtx_dsubst1_dshift_cons {d : Nat} (r : Dim d) (φ : Cof d) (Φ : FaceCtx d) :
    FaceCtx.dsubst (DSub.single r) (φ.dshift :: Φ.dshift) = φ :: Φ := by
  change (φ.dshift.dsubst1 r) :: (Φ.dshift.dsubst (DSub.single r)) = φ :: Φ
  rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift]

theorem HasType.dsubst1_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A) (r : Dim d) :
    HasType S (φ :: Φ) Γ (t.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift_cons, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem TmEq.dsubst1_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t u : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t u A) (r : Dim d) :
    TmEq S (φ :: Φ) Γ (t.dsubst1 r) (u.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift_cons, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

/-! ## 5. Term Renaming Stability (`tren` & `tshift`) -/

/-- A term renaming `ρ : Δ → Γ` preserves every variable's type. -/
def RenValid {d m n : Nat} (Δ : Ctx d m) (Γ : Ctx d n) (ρ : TRen m n) : Prop :=
  ∀ x : Fin n, (Γ.lookup x).tren ρ = Δ.lookup (ρ x)

theorem RenValid.lift {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n} {ρ : TRen m n}
    (hρ : RenValid Δ Γ ρ) (A : Ty d n) :
    RenValid (.snoc Δ (A.tren ρ)) (.snoc Γ A) (TRen.lift ρ) := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [Ctx.lookup_zero, TRen.lift, Fin.cases_zero, ← Ty.tshift_tren]
  · simp only [Ctx.lookup_succ, TRen.lift, Fin.cases_succ, ← Ty.tshift_tren, hρ j]

theorem RenValid.dshift {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n} {ρ : TRen m n}
    (hρ : RenValid Δ Γ ρ) : RenValid Δ.dshift Γ.dshift ρ := by
  intro x
  simp only [Ctx.dshift, Ctx.lookup_dsubst, ← Ty.dsubst_tren_comm, hρ x]

theorem RenValid.shift {d n : Nat} (Γ : Ctx d n) (A : Ty d n) :
    RenValid (.snoc Γ A) Γ TRen.shift :=
  fun _ => rfl

theorem RenValid.comp {d p m n : Nat} {Θ : Ctx d p} {Δ : Ctx d m} {Γ : Ctx d n}
    {ρ2 : TRen p m} {ρ1 : TRen m n} (h2 : RenValid Θ Δ ρ2) (h1 : RenValid Δ Γ ρ1) :
    RenValid Θ Γ (TRen.comp ρ2 ρ1) := fun x => by
  rw [← Ty.tren_comp, h1 x, h2 (ρ1 x)]; rfl

theorem RenValid.listMotive {d n : Nat} (Γ : Ctx d n) (A : Ty d n) :
    RenValid (.snoc (.snoc Γ A) (.list A.tshift)) (.snoc Γ (.list A)) TRen.listMotive := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [Ctx.lookup_zero, Ty.tshift, Ty.tren_comp, TRen.listMotive, Fin.cases_zero, Ty.tren]; rfl
  · simp only [Ctx.lookup_succ, Ty.tshift, Ty.tren_comp, TRen.listMotive, Fin.cases_succ]; rfl

private theorem tren_mk_com {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((A.dsubst1 r).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((A.dsubst1 r).tren ρ)) :
    HasType S Φ Δ ((Tm.com A r r' φ t b).tren ρ) ((A.dsubst1 r').tren ρ) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com hA ht hb hcap

private theorem tren_mk_fhcom {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true) (hA : TyWf S Φ Δ (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (A.tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (A.tren ρ)) :
    HasType S Φ Δ ((Tm.fhcom A r r' φ t b).tren ρ) (A.tren ρ) := by
  have hd' : (A.tren ρ).hasFhcom = true := by rw [Ty.hasFhcom_tren]; exact hd
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .fhcom hd' hA ht hb hcap

private theorem tren_mk_com_refl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hrr' : CofEntails Φ (.ceq r r')) (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((A.dsubst1 r).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((A.dsubst1 r).tren ρ)) :
    TmEq S Φ Δ ((Tm.com A r r' φ t b).tren ρ) (b.tren ρ) ((A.dsubst1 r').tren ρ) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_refl hrr' hA ht hb hcap

private theorem tren_mk_com_face {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hφ : CofEntails Φ φ) (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((A.dsubst1 r).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((A.dsubst1 r).tren ρ)) :
    TmEq S Φ Δ ((Tm.com A r r' φ t b).tren ρ) ((t.dsubst1 r').tren ρ) ((A.dsubst1 r').tren ρ) := by
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_face hφ hA ht hb hcap

private theorem tren_mk_com_fhcom {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hA : TyWf S Φ Δ (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (A.tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (A.tren ρ)) :
    TmEq S Φ Δ ((Tm.com A.dshift r r' φ t b).tren ρ) ((Tm.fhcom A r r' φ t b).tren ρ) (A.tren ρ) := by
  simp only [Tm.tren, ← Ty.dsubst_tren_comm]
  have hd' : (A.tren ρ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tren]; exact hd
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .com_fhcom hd' hA ht hb hcap

private theorem tren_mk_fhcom_refl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true) (hrr' : CofEntails Φ (.ceq r r')) (hA : TyWf S Φ Δ (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (A.tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (A.tren ρ)) :
    TmEq S Φ Δ ((Tm.fhcom A r r' φ t b).tren ρ) (b.tren ρ) (A.tren ρ) := by
  have hd' : (A.tren ρ).hasFhcom = true := by rw [Ty.hasFhcom_tren]; exact hd
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .fhcom_refl hd' hrr' hA ht hb hcap

private theorem tren_mk_fhcom_face {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true) (hφ : CofEntails Φ φ) (hA : TyWf S Φ Δ (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (A.tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (A.tren ρ)) :
    TmEq S Φ Δ ((Tm.fhcom A r r' φ t b).tren ρ) ((t.dsubst1 r').tren ρ) (A.tren ρ) := by
  rw [Tm.dsubst1_tren]
  have hd' : (A.tren ρ).hasFhcom = true := by rw [Ty.hasFhcom_tren]; exact hd
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .fhcom_face hd' hφ hA ht hb hcap

private theorem tren_mk_com_cong {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hA : TyEq S Φ.dshift Δ.dshift (A.tren ρ) (A'.tren ρ))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEq S (φ1.dshift :: Φ.dshift) Δ.dshift (t1.tren ρ) (t2.tren ρ) (A.tren ρ))
    (hb : TmEq S Φ Δ (b1.tren ρ) (b2.tren ρ) ((A.dsubst1 r1).tren ρ))
    (hcap : TmEq S (φ1 :: Φ) Δ ((t1.dsubst1 r1).tren ρ) (b1.tren ρ) ((A.dsubst1 r1).tren ρ)) :
    TmEq S Φ Δ ((Tm.com A r1 r1' φ1 t1 b1).tren ρ) ((Tm.com A' r2 r2' φ2 t2 b2).tren ρ)
      ((A.dsubst1 r1').tren ρ) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_cong hA hr hr' hφ ht hb hcap

private theorem tren_mk_fhcom_cong {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hd1 : A.hasFhcom = true) (hd2 : A'.hasFhcom = true)
    (hA : TyEq S Φ Δ (A.tren ρ) (A'.tren ρ))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEq S (φ1.dshift :: Φ.dshift) Δ.dshift (t1.tren ρ) (t2.tren ρ) (A.dshift.tren ρ))
    (hb : TmEq S Φ Δ (b1.tren ρ) (b2.tren ρ) (A.tren ρ))
    (hcap : TmEq S (φ1 :: Φ) Δ ((t1.dsubst1 r1).tren ρ) (b1.tren ρ) (A.tren ρ)) :
    TmEq S Φ Δ ((Tm.fhcom A r1 r1' φ1 t1 b1).tren ρ) ((Tm.fhcom A' r2 r2' φ2 t2 b2).tren ρ) (A.tren ρ) := by
  have hd1' : (A.tren ρ).hasFhcom = true := by rw [Ty.hasFhcom_tren]; exact hd1
  have hd2' : (A'.tren ρ).hasFhcom = true := by rw [Ty.hasFhcom_tren]; exact hd2
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .fhcom_cong hd1' hd2' hA hr hr' hφ ht hb hcap

private theorem tren_mk_com_pi {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (hB : TyWf S Φ.dshift (.snoc Δ.dshift (A.tren ρ)) (B.tren (TRen.lift ρ)))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.pi A B).tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).tren ρ)) :
    TmEq S Φ Δ ((Tm.com (.pi A B) r r' φ t b).tren ρ) ((comPiReduct A B r r' φ t b).tren ρ)
      ((Ty.pi (A.dsubst1 r') (B.dsubst1 r')).tren ρ) := by
  rw [comPiReduct_tren]
  simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
  simp only [Ty.tren, Ty.dsubst1_tren] at hb
  simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap
  exact .com_pi hA hB ht hb hcap

private theorem tren_mk_com_sigma {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (hB : TyWf S Φ.dshift (.snoc Δ.dshift (A.tren ρ)) (B.tren (TRen.lift ρ)))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sigma A B).tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).tren ρ)) :
    TmEq S Φ Δ ((Tm.com (.sigma A B) r r' φ t b).tren ρ) ((comSigmaReduct A B r r' φ t b).tren ρ)
      ((Ty.sigma (A.dsubst1 r') (B.dsubst1 r')).tren ρ) := by
  rw [comSigmaReduct_tren]
  simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
  simp only [Ty.tren, Ty.dsubst1_tren] at hb
  simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap
  exact .com_sigma hA hB ht hb hcap

private theorem tren_mk_com_pathP {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift.dshift Δ.dshift.dshift (A.tren ρ))
    (ha0 : HasType S Φ.dshift Δ.dshift (a0.tren ρ) ((A.dsubst1 .zero).tren ρ))
    (ha1 : HasType S Φ.dshift Δ.dshift (a1.tren ρ) ((A.dsubst1 .one).tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.pathP A a0 a1).tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (((Ty.pathP A a0 a1).dsubst1 r).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (((Ty.pathP A a0 a1).dsubst1 r).tren ρ)) :
    TmEq S Φ Δ ((Tm.com (.pathP A a0 a1) r r' φ t b).tren ρ) ((comPathPReduct A a0 a1 r r' φ t b).tren ρ)
      (((Ty.pathP A a0 a1).dsubst1 r').tren ρ) := by
  rw [comPathPReduct_tren, Ty.dsubst1_tren]
  rw [Ty.dsubst1_tren] at ha0 ha1 hb
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_pathP hA ha0 ha1 ht hb hcap

private theorem tren_mk_com_sum_inl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (hB : TyWf S Φ.dshift Δ.dshift (B.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).tren ρ))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tren ρ) (A.tren ρ))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Tm.inl t0).tren ρ) ((Ty.sum A B).tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hb0 : HasType S Φ Δ (b0.tren ρ) ((A.dsubst1 r).tren ρ))
    (hbeq : TmEq S Φ Δ (b.tren ρ) ((Tm.inl b0).tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tren ρ) (b0.tren ρ) ((A.dsubst1 r).tren ρ)) :
    TmEq S Φ Δ ((Tm.com (.sum A B) r r' φ t b).tren ρ) ((Tm.inl (.com A r r' φ t0 b0)).tren ρ)
      ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).tren ρ) := by
  simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
  simp only [Ty.tren, Ty.dsubst1_tren] at hb hbeq
  rw [Ty.dsubst1_tren] at hb0
  simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap0
  exact .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tren_mk_com_sum_inr {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (hB : TyWf S Φ.dshift Δ.dshift (B.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).tren ρ))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tren ρ) (B.tren ρ))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Tm.inr t0).tren ρ) ((Ty.sum A B).tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hb0 : HasType S Φ Δ (b0.tren ρ) ((B.dsubst1 r).tren ρ))
    (hbeq : TmEq S Φ Δ (b.tren ρ) ((Tm.inr b0).tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tren ρ) (b0.tren ρ) ((B.dsubst1 r).tren ρ)) :
    TmEq S Φ Δ ((Tm.com (.sum A B) r r' φ t b).tren ρ) ((Tm.inr (.com B r r' φ t0 b0)).tren ρ)
      ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).tren ρ) := by
  simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
  simp only [Ty.tren, Ty.dsubst1_tren] at hb hbeq
  rw [Ty.dsubst1_tren] at hb0
  simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap0
  exact .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tren_mk_fhcom_inl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ Δ (A.tren ρ)) (hB : TyWf S Φ Δ (B.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tren ρ) (A.dshift.tren ρ))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Tm.inl t0).tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hb0 : HasType S Φ Δ (b0.tren ρ) (A.tren ρ))
    (hbeq : TmEq S Φ Δ (b.tren ρ) ((Tm.inl b0).tren ρ) ((Ty.sum A B).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tren ρ) (b0.tren ρ) (A.tren ρ)) :
    TmEq S Φ Δ ((Tm.fhcom (.sum A B) r r' φ t b).tren ρ) ((Tm.inl (.com A.dshift r r' φ t0 b0)).tren ρ)
      ((Ty.sum A B).tren ρ) := by
  simp only [Tm.tren, Ty.tren, ← Ty.dsubst_tren_comm]
  rw [← Ty.dsubst_tren_comm] at ht ht0 hteq
  rw [Tm.dsubst1_tren] at hcap hcap0
  exact .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tren_mk_fhcom_inr {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ Δ (A.tren ρ)) (hB : TyWf S Φ Δ (B.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tren ρ) (B.dshift.tren ρ))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Tm.inr t0).tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hb0 : HasType S Φ Δ (b0.tren ρ) (B.tren ρ))
    (hbeq : TmEq S Φ Δ (b.tren ρ) ((Tm.inr b0).tren ρ) ((Ty.sum A B).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tren ρ) (b0.tren ρ) (B.tren ρ)) :
    TmEq S Φ Δ ((Tm.fhcom (.sum A B) r r' φ t b).tren ρ) ((Tm.inr (.com B.dshift r r' φ t0 b0)).tren ρ)
      ((Ty.sum A B).tren ρ) := by
  simp only [Tm.tren, Ty.tren, ← Ty.dsubst_tren_comm]
  rw [← Ty.dsubst_tren_comm] at ht ht0 hteq
  rw [Tm.dsubst1_tren] at hcap hcap0
  exact .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tren_mk_com_glue {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hT : TyWf S (α :: Φ.dshift) Δ.dshift (T.tren ρ))
    (hB : TyWf S Φ.dshift Δ.dshift (B.tren ρ))
    (he : HasType S (α :: Φ.dshift) Δ.dshift (e.tren ρ) ((equivTy T B).tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.glue α T e B).tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (((Ty.glue α T e B).dsubst1 r).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (((Ty.glue α T e B).dsubst1 r).tren ρ)) :
    TmEq S Φ Δ
      ((Tm.com (.glue α T e B) r r' φ t b).tren ρ)
      ((comGlueReduct α T e B r r' φ t b).tren ρ)
      (((Ty.glue α T e B).dsubst1 r').tren ρ) := by
  rw [Ty.dsubst1_tren, comGlueReduct_tren]
  rw [equivTy_tren] at he
  rw [Ty.dsubst1_tren] at hb
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_glue hT hB he ht hb hcap

private theorem tren_mk_com_u {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {l : Nat}
    {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΔ : CtxWf S Φ Δ)
    (ht : HasType S (α.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (.u l))
    (hb : HasType S Φ Δ (b.tren ρ) (.u l))
    (hcap : TmEq S (α :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (.u l)) :
    TmEq S Φ Δ
      ((Tm.com (.u l) r r' α t b).tren ρ)
      ((comUReduct r r' α t b).tren ρ)
      (.u l) := by
  rw [comUReduct_tren]
  rw [Tm.dsubst1_tren] at hcap
  exact .com_u hΔ ht hb hcap

private theorem tren_mk_com_list_nil {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (.list (A.tren ρ)))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) .nil (.list (A.tren ρ)))
    (hb : HasType S Φ Δ (b.tren ρ) (.list ((A.dsubst1 r).tren ρ)))
    (hbeq : TmEq S Φ Δ (b.tren ρ) .nil (.list ((A.dsubst1 r).tren ρ))) :
    TmEq S Φ Δ ((Tm.com (.list A) r r' φ t b).tren ρ) .nil (.list ((A.dsubst1 r').tren ρ)) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb hbeq
  exact .com_list_nil hA ht hteq hb hbeq

private theorem tren_mk_com_list_cons {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (.list (A.tren ρ)))
    (hth : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (th.tren ρ) (A.tren ρ))
    (htt : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (tt.tren ρ) (.list (A.tren ρ)))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (.cons (th.tren ρ) (tt.tren ρ)) (.list (A.tren ρ)))
    (hb : HasType S Φ Δ (b.tren ρ) (.list ((A.dsubst1 r).tren ρ)))
    (hbh : HasType S Φ Δ (bh.tren ρ) ((A.dsubst1 r).tren ρ))
    (hbt : HasType S Φ Δ (bt.tren ρ) (.list ((A.dsubst1 r).tren ρ)))
    (hbeq : TmEq S Φ Δ (b.tren ρ) (.cons (bh.tren ρ) (bt.tren ρ)) (.list ((A.dsubst1 r).tren ρ)))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (.list ((A.dsubst1 r).tren ρ)))
    (hcaph : TmEq S (φ :: Φ) Δ ((th.dsubst1 r).tren ρ) (bh.tren ρ) ((A.dsubst1 r).tren ρ))
    (hcapt : TmEq S (φ :: Φ) Δ ((tt.dsubst1 r).tren ρ) (bt.tren ρ) (.list ((A.dsubst1 r).tren ρ))) :
    TmEq S Φ Δ ((Tm.com (.list A) r r' φ t b).tren ρ)
      ((Tm.cons (.com A r r' φ th bh) (.com (.list A) r r' φ tt bt)).tren ρ)
      (.list ((A.dsubst1 r').tren ρ)) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb hbh hbt hbeq
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap hcaph hcapt
  exact .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt

private theorem tren_mk_fhcom_nil {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ Δ (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.list A).dshift.tren ρ))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) .nil ((Ty.list A).dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (.list (A.tren ρ)))
    (hbeq : TmEq S Φ Δ (b.tren ρ) .nil (.list (A.tren ρ))) :
    TmEq S Φ Δ ((Tm.fhcom (.list A) r r' φ t b).tren ρ) .nil (.list (A.tren ρ)) := by
  rw [← Ty.dsubst_tren_comm] at ht hteq
  exact .fhcom_nil hA ht hteq hb hbeq

private theorem tren_mk_fhcom_cons {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyWf S Φ Δ (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.list A).dshift.tren ρ))
    (hth : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (th.tren ρ) (A.dshift.tren ρ))
    (htt : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (tt.tren ρ) ((Ty.list A).dshift.tren ρ))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (.cons (th.tren ρ) (tt.tren ρ)) ((Ty.list A).dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (.list (A.tren ρ)))
    (hbh : HasType S Φ Δ (bh.tren ρ) (A.tren ρ))
    (hbt : HasType S Φ Δ (bt.tren ρ) (.list (A.tren ρ)))
    (hbeq : TmEq S Φ Δ (b.tren ρ) (.cons (bh.tren ρ) (bt.tren ρ)) (.list (A.tren ρ)))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (.list (A.tren ρ)))
    (hcaph : TmEq S (φ :: Φ) Δ ((th.dsubst1 r).tren ρ) (bh.tren ρ) (A.tren ρ))
    (hcapt : TmEq S (φ :: Φ) Δ ((tt.dsubst1 r).tren ρ) (bt.tren ρ) (.list (A.tren ρ))) :
    TmEq S Φ Δ ((Tm.fhcom (.list A) r r' φ t b).tren ρ)
      ((Tm.cons (.com A.dshift r r' φ th bh) (.fhcom (.list A) r r' φ tt bt)).tren ρ)
      (.list (A.tren ρ)) := by
  simp only [Tm.tren, ← Ty.dsubst_tren_comm]
  rw [← Ty.dsubst_tren_comm] at ht hth htt hteq
  rw [Tm.dsubst1_tren] at hcap hcaph hcapt
  exact .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt

set_option maxHeartbeats 1200000 in
mutual
  theorem TyWf.tren {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A → ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}, CtxWf S Φ Δ → RenValid Δ Γ ρ → TyWf S Φ Δ (A.tren ρ)
    | _, _, _, _, _, .empty _, _, _, ρ => fun hΔ hρ => .empty hΔ
    | _, _, _, _, _, .unit _, _, _, ρ => fun hΔ hρ => .unit hΔ
    | _, _, _, _, _, .bool _, _, _, ρ => fun hΔ hρ => .bool hΔ
    | _, _, _, _, _, .nat _, _, _, ρ => fun hΔ hρ => .nat hΔ
    | _, _, _, _, _, .sum hA hB, _, _, ρ => fun hΔ hρ => .sum (hA.tren hΔ hρ) (hB.tren hΔ hρ)
    | _, _, _, _, _, .pi hA hB, _, _, ρ => fun hΔ hρ =>
        let hA' := hA.tren hΔ hρ
        .pi hA' (hB.tren (.snoc hΔ hA') (hρ.lift _))
    | _, _, _, _, _, .sigma hA hB, _, _, ρ => fun hΔ hρ =>
        let hA' := hA.tren hΔ hρ
        .sigma hA' (hB.tren (.snoc hΔ hA') (hρ.lift _))
    | _, _, _, _, _, .pathP hA h0 h1, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.dsubst1_tren] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, .u l _, _, _, _ => fun hΔ _ => .u l hΔ
    | _, _, _, _, _, .el ha, _, _, _ => fun hΔ hρ => .el (ha.tren hΔ hρ)
    | _, _, _, _, _, .glue hT hB he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glue (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
    | _, _, _, _, _, .list hA, _, _, _ => fun hΔ hρ => .list (hA.tren hΔ hρ)
    | _, _, _, _, _, .s1 _, _, _, _ => fun hΔ _ => .s1 hΔ
    | _, _, _, _, _, .susp hA, _, _, _ => fun hΔ hρ => .susp (hA.tren hΔ hρ)
    | _, _, _, _, _, .trunc hA, _, _, _ => fun hΔ hρ => .trunc (hA.tren hΔ hρ)

  theorem HasType.tren {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A → ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}, CtxWf S Φ Δ → RenValid Δ Γ ρ → HasType S Φ Δ (t.tren ρ) (A.tren ρ)
    | _, _, _, _, _, _, .var _ x, _, _, ρ => fun hΔ hρ => by rw [hρ x]; exact .var hΔ _
    | _, _, _, _, _, _, .const _ hc, _, _, ρ => fun hΔ hρ => by rw [Ty.closedShift_tren]; exact .const hΔ hc
    | _, _, _, _, _, _, .emptyRec hC ht, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        exact .emptyRec (hC.tren (.snoc hΔ (.empty hΔ)) (hρ.lift .empty)) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, .tt _, _, _, ρ => fun hΔ hρ => .tt hΔ
    | _, _, _, _, _, _, .true _, _, _, ρ => fun hΔ hρ => .true hΔ
    | _, _, _, _, _, _, .false _, _, _, ρ => fun hΔ hρ => .false hΔ
    | _, _, _, _, _, _, .boolRec hC ht h0 h1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have h0' := h0.tren hΔ hρ; rw [Ty.tsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.tsubst1_tren] at h1'
        exact .boolRec (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool)) (ht.tren hΔ hρ) h0' h1'
    | _, _, _, _, _, _, .zero _, _, _, ρ => fun hΔ hρ => .zero hΔ
    | _, _, _, _, _, _, .succ ht, _, _, ρ => fun hΔ hρ => .succ (ht.tren hΔ hρ)
    | _, _, _, _, _, _, .natRec hC hz hs ht, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hC') ((hρ.lift .nat).lift _)
        change HasType S _ _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec hC' hz' hs' (ht.tren hΔ hρ)
    | _, _, _, _, _, _, .inl hA hB ht, _, _, ρ => fun hΔ hρ => .inl (hA.tren hΔ hρ) (hB.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, .inr hA hB hu, _, _, ρ => fun hΔ hρ => .inr (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, .sumRec (A := A0) (B := B0) hA hB hC hu hv ht, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A0 B0))
        have hu' := hu.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inlSub_tren] at hu'
        have hv' := hv.tren (.snoc hΔ hB') (hρ.lift B0); rw [Ty.inrSub_tren] at hv'
        exact .sumRec hA' hB' hC' hu' hv' (ht.tren hΔ hρ)
    | _, _, _, _, _, _, .lam hA ht, _, _, ρ => fun hΔ hρ =>
        let hA' := hA.tren hΔ hρ
        .lam hA' (ht.tren (.snoc hΔ hA') (hρ.lift _))
    | _, _, _, _, _, _, .app hf hu, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        exact .app (hf.tren hΔ hρ) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, .pair hA hB ht hu, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hu' := hu.tren hΔ hρ; rw [Ty.tsubst1_tren] at hu'
        exact .pair hA' (hB.tren (.snoc hΔ hA') (hρ.lift _)) (ht.tren hΔ hρ) hu'
    | _, _, _, _, _, _, .fst hp, _, _, ρ => fun hΔ hρ => .fst (hp.tren hΔ hρ)
    | _, _, _, _, _, _, .snd hp, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        exact .snd (hp.tren hΔ hρ)
    | _, _, _, _, _, _, .plam hA ht h0 h1, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have ht' := ht.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h1'
        exact .plam hA' ht' h0' h1'
    | _, _, _, _, _, _, .papp hp r, _, _, ρ => fun hΔ hρ => by
        rw [Ty.dsubst1_tren]
        exact .papp (hp.tren hΔ hρ) r
    | _, _, _, _, _, _, .abort hbot hA, _, _, ρ => fun hΔ hρ => .abort hbot (hA.tren hΔ hρ)
    | _, _, _, _, _, _, .split hcov hA ht hu hov, _, _, ρ => fun hΔ hρ =>
        .split hcov (hA.tren hΔ hρ) (ht.tren (hΔ.faceCons _) hρ)
          (hu.tren (hΔ.faceCons _) hρ) (hov.tren ((hΔ.faceCons _).faceCons _) hρ)
    | _, _, _, _, _, _, .com hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com ρ (hA.tren hΔ.dshift hρ.dshift) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, .fhcom hd hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom ρ hd (hA.tren hΔ hρ) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, .ann hA ht, _, _, ρ => fun hΔ hρ => .ann (hA.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, .cEmpty l _, _, _, _ => fun hΔ _ => .cEmpty l hΔ
    | _, _, _, _, _, _, .cUnit l _, _, _, _ => fun hΔ _ => .cUnit l hΔ
    | _, _, _, _, _, _, .cBool l _, _, _, _ => fun hΔ _ => .cBool l hΔ
    | _, _, _, _, _, _, .cNat l _, _, _, _ => fun hΔ _ => .cNat l hΔ
    | _, _, _, _, _, _, .cU hjl _, _, _, _ => fun hΔ _ => .cU hjl hΔ
    | _, _, _, _, _, _, .cSum ha hb, _, _, _ => fun hΔ hρ => .cSum (ha.tren hΔ hρ) (hb.tren hΔ hρ)
    | _, _, _, _, _, _, .cPi ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .cPi ha' (hb.tren (.snoc hΔ (.el ha')) (hρ.lift _))
    | _, _, _, _, _, _, .cSigma ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .cSigma ha' (hb.tren (.snoc hΔ (.el ha')) (hρ.lift _))
    | _, _, _, _, _, _, .cPathP ha h0 h1, _, _, _ => fun hΔ hρ => by
        have ha' := ha.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; change HasType S _ _ _ (.el (Tm.tren _ _)) at h0'; rw [Tm.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; change HasType S _ _ _ (.el (Tm.tren _ _)) at h1'; rw [Tm.dsubst1_tren] at h1'
        exact .cPathP ha' h0' h1'
    | _, _, _, _, _, _, .cGlue ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .cGlue (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, .lift ha, _, _, _ => fun hΔ hρ => .lift (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glueTm (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (ht.tren (hΔ.faceCons _) hρ) (ha.tren hΔ hρ) (hbd.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, .unglue hT hB he hg, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .unglue (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he' (hg.tren hΔ hρ)
    | _, _, _, _, _, _, .nil hA, _, _, _ => fun hΔ hρ => .nil (hA.tren hΔ hρ)
    | _, _, _, _, _, _, .cons hh ht, _, _, _ => fun hΔ hρ => .cons (hh.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, Φ, Γ, _, _, .listRec (A := A0) (C := C0) hA hC hz hc hxs, _, Δ, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hA's : TyWf S Φ (.snoc Δ (A0.tren ρ)) (A0.tren ρ).tshift := by
          rw [Ty.tshift, Ty.tren_comp]; exact hA.tren (.snoc hΔ hA') ((RenValid.shift Δ (A0.tren ρ)).comp hρ)
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hC' := hC.tren (.snoc hΔ (.list hA')) (hρ.lift (.list A0))
        have hCm : TyWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive) := by
          rw [Ty.tren_comp]; exact hC.tren hΔ2 ((RenValid.listMotive Δ (A0.tren ρ)).comp (hρ.lift (.list A0)))
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hρ2 : RenValid (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TRen.lift2 ρ) := by
          have h := (hρ.lift A0).lift (.list A0.tshift)
          simpa only [TRen.lift2, Ty.tren, Ty.tshift_tren] using h
        have hρ3 : RenValid (.snoc (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TRen.lift3 ρ) := by
          have h := hρ2.lift (C0.tren TRen.listMotive)
          simpa only [TRen.lift3, Ty.listMotive_tren] using h
        have hc' := hc.tren (.snoc hΔ2 hCm) hρ3
        rw [Ty.listStep_tren] at hc'
        exact .listRec hA' hC' hz' hc' (hxs.tren hΔ hρ)
    | _, _, _, _, _, _, .cList ha, _, _, _ => fun hΔ hρ => .cList (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .base _, _, _, _ => fun hΔ _ => .base hΔ
    | _, _, _, _, _, _, .loop r _, _, _, _ => fun hΔ _ => .loop r hΔ
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.s1 hΔ)) (hρ.lift .s1)
        have hb' := hb.tren hΔ hρ; rw [Ty.tsubst1_tren] at hb'
        have hl' := hl.tren hΔ.dshift hρ.dshift
        rw [Ty.tsubst1_tren, ← Ty.dsubst_tren_comm] at hl'
        have hl0' := hl0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl0'
        have hl1' := hl1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl1'
        exact .s1Rec hC' hb' hl' hl0' hl1' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, .cS1 l _, _, _, _ => fun hΔ _ => .cS1 l hΔ
    | _, _, _, _, _, _, .north hA, _, _, _ => fun hΔ hρ => .north (hA.tren hΔ hρ)
    | _, _, _, _, _, _, .south hA, _, _, _ => fun hΔ hρ => .south (hA.tren hΔ hρ)
    | _, _, _, _, _, _, .merid r ha, _, _, _ => fun hΔ hρ => .merid r (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .suspRec (A := A0) hA hC hn hs hm hm0 hm1 hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hn' := hn.tren hΔ hρ; rw [Ty.tsubst1_tren] at hn'
        have hs' := hs.tren hΔ hρ; rw [Ty.tsubst1_tren] at hs'
        have hm' := hm.tren (.snoc hΔ.dshift hA'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift A0.dshift)
        rw [Ty.suspMerid_tren] at hm'
        have hm0' := hm0.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm0'
        have hm1' := hm1.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm1'
        exact .suspRec hA' hC' hn' hs' hm' hm0' hm1' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, .coeSusp hA hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeSusp (hA.tren hΔ.dshift hρ.dshift) hb'
    | _, _, _, _, _, _, .cSusp ha, _, _, _ => fun hΔ hρ => .cSusp (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .inTrunc ha, _, _, _ => fun hΔ hρ => .inTrunc (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .squash r hx hy, _, _, _ => fun hΔ hρ => .squash r (hx.tren hΔ hρ) (hy.tren hΔ hρ)
    | _, _, _, _, _, _, .truncRec (A := A0) hA hC hf hsq hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.trunc hA')) (hρ.lift (.trunc A0))
        have hf' := hf.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inTruncSub_tren] at hf'
        have hsq' := hsq.tren hΔ hρ; rw [truncSqTy_tren] at hsq'
        exact .truncRec hA' hC' hf' hsq' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, .coeTrunc hA hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeTrunc (hA.tren hΔ.dshift hρ.dshift) hb'
    | _, _, _, _, _, _, .cTrunc ha, _, _, _ => fun hΔ hρ => .cTrunc (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .conv ht hAB, _, _, ρ => fun hΔ hρ => .conv (ht.tren hΔ hρ) (hAB.tren hΔ hρ)

  theorem TyEq.tren {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEq S Φ Γ A B → ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}, CtxWf S Φ Δ → RenValid Δ Γ ρ → TyEq S Φ Δ (A.tren ρ) (B.tren ρ)
    | _, _, _, _, _, _, .refl hA, _, _, ρ => fun hΔ hρ => .refl (hA.tren hΔ hρ)
    | _, _, _, _, _, _, .sym h', _, _, ρ => fun hΔ hρ => .sym (h'.tren hΔ hρ)
    | _, _, _, _, _, _, .trans h1 h2, _, _, ρ => fun hΔ hρ => .trans (h1.tren hΔ hρ) (h2.tren hΔ hρ)
    | _, _, _, _, _, _, .absurd hbot hA hB, _, _, ρ => fun hΔ hρ => .absurd hbot (hA.tren hΔ hρ) (hB.tren hΔ hρ)
    | _, _, _, _, _, _, .split hcov hA hB h1 h2, _, _, ρ => fun hΔ hρ =>
        .split hcov (hA.tren hΔ hρ) (hB.tren hΔ hρ)
          (h1.tren (hΔ.faceCons _) hρ) (h2.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, .sum hA hB, _, _, ρ => fun hΔ hρ => .sum (hA.tren hΔ hρ) (hB.tren hΔ hρ)
    | _, _, _, _, _, _, .pi hAwf hA hB, _, _, ρ => fun hΔ hρ =>
        let hAwf' := hAwf.tren hΔ hρ
        .pi hAwf' (hA.tren hΔ hρ) (hB.tren (.snoc hΔ hAwf') (hρ.lift _))
    | _, _, _, _, _, _, .sigma hAwf hA hB, _, _, ρ => fun hΔ hρ =>
        let hAwf' := hAwf.tren hΔ hρ
        .sigma hAwf' (hA.tren hΔ hρ) (hB.tren (.snoc hΔ hAwf') (hρ.lift _))
    | _, _, _, _, _, _, .pathP hA h0 h1, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.dsubst1_tren] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, _, .el_cong ha, _, _, _ => fun hΔ hρ => .el_cong (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cEmpty l _, _, _, _ => fun hΔ _ => .el_cEmpty l hΔ
    | _, _, _, _, _, _, .el_cUnit l _, _, _, _ => fun hΔ _ => .el_cUnit l hΔ
    | _, _, _, _, _, _, .el_cBool l _, _, _, _ => fun hΔ _ => .el_cBool l hΔ
    | _, _, _, _, _, _, .el_cNat l _, _, _, _ => fun hΔ _ => .el_cNat l hΔ
    | _, _, _, _, _, _, .el_cU hjl _, _, _, _ => fun hΔ _ => .el_cU hjl hΔ
    | _, _, _, _, _, _, .el_cSum ha hb, _, _, _ => fun hΔ hρ => .el_cSum (ha.tren hΔ hρ) (hb.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cPi ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .el_cPi ha' (hb.tren (.snoc hΔ (.el ha')) (hρ.lift _))
    | _, _, _, _, _, _, .el_cSigma ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .el_cSigma ha' (hb.tren (.snoc hΔ (.el ha')) (hρ.lift _))
    | _, _, _, _, _, _, .el_cPathP ha h0 h1, _, _, _ => fun hΔ hρ => by
        have ha' := ha.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; change HasType S _ _ _ (.el (Tm.tren _ _)) at h0'; rw [Tm.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; change HasType S _ _ _ (.el (Tm.tren _ _)) at h1'; rw [Tm.dsubst1_tren] at h1'
        exact .el_cPathP ha' h0' h1'
    | _, _, _, _, _, _, .el_cGlue ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .el_cGlue (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, .el_lift ha, _, _, _ => fun hΔ hρ => .el_lift (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .glue_face hφ hT hB he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glue_face hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
    | _, _, _, _, _, _, .glue_cong hφ hT hB he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glue_cong hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
    | _, _, _, _, _, _, .sum_inj_l h, _, _, _ => fun hΔ hρ => .sum_inj_l (h.tren hΔ hρ)
    | _, _, _, _, _, _, .sum_inj_r h, _, _, _ => fun hΔ hρ => .sum_inj_r (h.tren hΔ hρ)
    | _, _, _, _, _, _, .pi_inj_dom h, _, _, _ => fun hΔ hρ => .pi_inj_dom (h.tren hΔ hρ)
    | _, _, _, _, _, _, .pi_inj_cod h ha, _, _, _ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren, Ty.tsubst1_tren]; exact .pi_inj_cod (h.tren hΔ hρ) (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .sigma_inj_dom h, _, _, _ => fun hΔ hρ => .sigma_inj_dom (h.tren hΔ hρ)
    | _, _, _, _, _, _, .sigma_inj_cod h ha, _, _, _ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren, Ty.tsubst1_tren]; exact .sigma_inj_cod (h.tren hΔ hρ) (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .pathP_inj_ty r h, _, _, _ => fun hΔ hρ => by
        rw [Ty.dsubst1_tren, Ty.dsubst1_tren]; exact .pathP_inj_ty r (h.tren hΔ hρ)
    | _, _, _, _, _, _, .u_pred_inj h, _, _, _ => fun hΔ hρ => .u_pred_inj (h.tren hΔ hρ)
    | _, _, _, _, _, _, .u_succ_cong h, _, _, _ => fun hΔ hρ => .u_succ_cong (h.tren hΔ hρ)
    | _, _, _, _, _, _, .list h, _, _, _ => fun hΔ hρ => .list (h.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cList ha, _, _, _ => fun hΔ hρ => .el_cList (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .list_inj h, _, _, _ => fun hΔ hρ => .list_inj (h.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cS1 l _, _, _, _ => fun hΔ _ => .el_cS1 l hΔ
    | _, _, _, _, _, _, .susp h, _, _, _ => fun hΔ hρ => .susp (h.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cSusp ha, _, _, _ => fun hΔ hρ => .el_cSusp (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .susp_inj h, _, _, _ => fun hΔ hρ => .susp_inj (h.tren hΔ hρ)
    | _, _, _, _, _, _, .trunc h, _, _, _ => fun hΔ hρ => .trunc (h.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cTrunc ha, _, _, _ => fun hΔ hρ => .el_cTrunc (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .trunc_inj h, _, _, _ => fun hΔ hρ => .trunc_inj (h.tren hΔ hρ)

  theorem TmEq.tren {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEq S Φ Γ t u A → ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}, CtxWf S Φ Δ → RenValid Δ Γ ρ → TmEq S Φ Δ (t.tren ρ) (u.tren ρ) (A.tren ρ)
    | _, _, _, _, _, _, _, .refl ht, _, _, ρ => fun hΔ hρ => .refl (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .sym h', _, _, ρ => fun hΔ hρ => .sym (h'.tren hΔ hρ)
    | _, _, _, _, _, _, _, .trans h1 h2, _, _, ρ => fun hΔ hρ => .trans (h1.tren hΔ hρ) (h2.tren hΔ hρ)
    | _, _, _, _, _, _, _, .conv h' hAB, _, _, ρ => fun hΔ hρ => .conv (h'.tren hΔ hρ) (hAB.tren hΔ hρ)
    | _, _, _, _, _, _, _, .absurd hbot ht hu, _, _, ρ => fun hΔ hρ => .absurd hbot (ht.tren hΔ hρ) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, _, .split hcov ht hu h1 h2, _, _, ρ => fun hΔ hρ =>
        .split hcov (ht.tren hΔ hρ) (hu.tren hΔ hρ)
          (h1.tren (hΔ.faceCons _) hρ) (h2.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .const_delta _ hc, _, _, ρ => fun hΔ hρ => by
        rw [Tm.closedShift_tren, Ty.closedShift_tren]
        exact .const_delta hΔ hc
    | _, _, _, _, _, _, _, .ann_beta hA ht, _, _, ρ => fun hΔ hρ => .ann_beta (hA.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .unit_eta ht hu, _, _, ρ => fun hΔ hρ => .unit_eta (ht.tren hΔ hρ) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have h0' := h0.tren hΔ hρ; rw [Ty.tsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.tsubst1_tren] at h1'
        exact .boolRec_true (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool)) h0' h1'
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have h0' := h0.tren hΔ hρ; rw [Ty.tsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.tsubst1_tren] at h1'
        exact .boolRec_false (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool)) h0' h1'
    | _, _, _, _, _, _, _, .natRec_zero hC hz hs, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hC') ((hρ.lift .nat).lift _)
        change HasType S _ _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec_zero hC' hz' hs'
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst2_tren, Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hC') ((hρ.lift .nat).lift _)
        change HasType S _ _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec_succ hC' hz' hs' (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .sumRec_inl (A := A0) (B := B0) hA hB hC hu hv ha, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A0 B0))
        have hu' := hu.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inlSub_tren] at hu'
        have hv' := hv.tren (.snoc hΔ hB') (hρ.lift B0); rw [Ty.inrSub_tren] at hv'
        exact .sumRec_inl hA' hB' hC' hu' hv' (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .sumRec_inr (A := A0) (B := B0) hA hB hC hu hv hb, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A0 B0))
        have hu' := hu.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inlSub_tren] at hu'
        have hv' := hv.tren (.snoc hΔ hB') (hρ.lift B0); rw [Ty.inrSub_tren] at hv'
        exact .sumRec_inr hA' hB' hC' hu' hv' (hb.tren hΔ hρ)
    | _, _, _, _, _, _, _, .pi_beta hA ht hu, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        exact .pi_beta hA' (ht.tren (.snoc hΔ hA') (hρ.lift _)) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, _, .pi_eta hA hf hg heta, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have h' := heta.tren (.snoc hΔ hA') (hρ.lift _)
        simp only [Tm.tren, ← Tm.tshift_tren] at h'
        exact .pi_eta hA' (hf.tren hΔ hρ) (hg.tren hΔ hρ) h'
    | _, _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hu' := hu.tren hΔ hρ; rw [Ty.tsubst1_tren] at hu'
        exact .sigma_fst_beta hA' (hB.tren (.snoc hΔ hA') (hρ.lift _)) (ht.tren hΔ hρ) hu'
    | _, _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hu' := hu.tren hΔ hρ; rw [Ty.tsubst1_tren] at hu'
        exact .sigma_snd_beta hA' (hB.tren (.snoc hΔ hA') (hρ.lift _)) (ht.tren hΔ hρ) hu'
    | _, _, _, _, _, _, _, .sigma_eta hp hq hfst hsnd, _, _, ρ => fun hΔ hρ => by
        have hsnd' := hsnd.tren hΔ hρ; rw [Ty.tsubst1_tren] at hsnd'
        exact .sigma_eta (hp.tren hΔ hρ) (hq.tren hΔ hρ) (hfst.tren hΔ hρ) hsnd'
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 h1, _, _, ρ => fun hΔ hρ => by
        rw [Tm.dsubst1_tren, Ty.dsubst1_tren]
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have ht' := ht.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h1'
        exact .papp_plam r hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_zero hp, _, _, ρ => fun hΔ hρ => by
        rw [Ty.dsubst1_tren]
        exact .papp_zero (hp.tren hΔ hρ)
    | _, _, _, _, _, _, _, .papp_one hp, _, _, ρ => fun hΔ hρ => by
        rw [Ty.dsubst1_tren]
        exact .papp_one (hp.tren hΔ hρ)
    | _, _, _, _, _, _, _, .pathP_eta hp hq heta, _, _, ρ => fun hΔ hρ => by
        have h' := heta.tren hΔ.dshift hρ.dshift
        simp only [Tm.tren, Tm.dshift, ← Tm.dsubst_tren_comm] at h'
        exact .pathP_eta (hp.tren hΔ hρ) (hq.tren hΔ hρ) h'
    | _, _, _, _, _, _, _, .split_l hφ hA ht hu hov, _, _, ρ => fun hΔ hρ =>
        .split_l hφ (hA.tren hΔ hρ) (ht.tren (hΔ.faceCons _) hρ)
          (hu.tren (hΔ.faceCons _) hρ) (hov.tren ((hΔ.faceCons _).faceCons _) hρ)
    | _, _, _, _, _, _, _, .split_r hψ hA ht hu hov, _, _, ρ => fun hΔ hρ =>
        .split_r hψ (hA.tren hΔ hρ) (ht.tren (hΔ.faceCons _) hρ)
          (hu.tren (hΔ.faceCons _) hρ) (hov.tren ((hΔ.faceCons _).faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_refl hrr' hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_refl ρ hrr' (hA.tren hΔ.dshift hρ.dshift) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_face ρ hφ (hA.tren hΔ.dshift hρ.dshift) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_fhcom hd hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_fhcom ρ hd (hA.tren hΔ hρ) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hcap, _, _, ρ => fun hΔ hρ =>
        let hA' := hA.tren hΔ.dshift hρ.dshift
        tren_mk_com_pi ρ hA' (hB.tren (.snoc hΔ.dshift hA') (hρ.dshift.lift _))
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hcap, _, _, ρ => fun hΔ hρ =>
        let hA' := hA.tren hΔ.dshift hρ.dshift
        tren_mk_com_sigma ρ hA' (hB.tren (.snoc hΔ.dshift hA') (hρ.dshift.lift _))
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_pathP ρ (hA.tren hΔ.dshift.dshift hρ.dshift.dshift)
          (ha0.tren hΔ.dshift hρ.dshift) (ha1.tren hΔ.dshift hρ.dshift)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_sum_inl ρ (hA.tren hΔ.dshift hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (ht0.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hb0.tren hΔ hρ)
          (hbeq.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ) (hcap0.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_sum_inr ρ (hA.tren hΔ.dshift hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (ht0.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hb0.tren hΔ hρ)
          (hbeq.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ) (hcap0.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .fhcom_refl hd hrr' hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_refl ρ hd hrr' (hA.tren hΔ hρ) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .fhcom_face hd hφ hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_face ρ hd hφ (hA.tren hΔ hρ) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .fhcom_true ht hb hteq hbeq, _, _, ρ => fun hΔ hρ =>
        .fhcom_true (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hbeq.tren hΔ hρ)
    | _, _, _, _, _, _, _, .fhcom_false ht hb hteq hbeq, _, _, ρ => fun hΔ hρ =>
        .fhcom_false (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hbeq.tren hΔ hρ)
    | _, _, _, _, _, _, _, .fhcom_zero ht hb hteq hbeq, _, _, ρ => fun hΔ hρ =>
        .fhcom_zero (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hbeq.tren hΔ hρ)
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, ρ => fun hΔ hρ => by
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap'
        have hcap0' := hcap0.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap0'
        exact .fhcom_succ (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (ht0.tren (hΔ.dshift.faceCons _) hρ.dshift) (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hb0.tren hΔ hρ) (hbeq.tren hΔ hρ) hcap' hcap0'
    | _, _, _, _, _, _, _, .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_inl ρ (hA.tren hΔ hρ) (hB.tren hΔ hρ)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (ht0.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hb0.tren hΔ hρ)
          (hbeq.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ) (hcap0.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_inr ρ (hA.tren hΔ hρ) (hB.tren hΔ hρ)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (ht0.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hb0.tren hΔ hρ)
          (hbeq.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ) (hcap0.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        exact .emptyRec_cong (hC.tren (.snoc hΔ (.empty hΔ)) (hρ.lift .empty)) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .boolRec_cong hC ht h0 h1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have h0' := h0.tren hΔ hρ; rw [Ty.tsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.tsubst1_tren] at h1'
        exact .boolRec_cong (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool)) (ht.tren hΔ hρ) h0' h1'
    | _, _, _, _, _, _, _, .succ_cong ht, _, _, ρ => fun hΔ hρ => .succ_cong (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .natRec_cong hCwf hC hz hs ht, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hCwf' := hCwf.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hCwf') ((hρ.lift .nat).lift _)
        change TmEq S _ _ (Tm.tren (TRen.lift2 ρ) _) (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec_cong hCwf' hC' hz' hs' (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .inl_cong hA hB ht, _, _, ρ => fun hΔ hρ => .inl_cong (hA.tren hΔ hρ) (hB.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .inr_cong hA hB hu, _, _, ρ => fun hΔ hρ => .inr_cong (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, _, .sumRec_cong (A := A0) (B := B0) hA hB hC hu hv ht, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A0 B0))
        have hu' := hu.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inlSub_tren] at hu'
        have hv' := hv.tren (.snoc hΔ hB') (hρ.lift B0); rw [Ty.inrSub_tren] at hv'
        exact .sumRec_cong hA' hB' hC' hu' hv' (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .lam_cong hAwf hA ht, _, _, ρ => fun hΔ hρ =>
        let hAwf' := hAwf.tren hΔ hρ
        .lam_cong hAwf' (hA.tren hΔ hρ) (ht.tren (.snoc hΔ hAwf') (hρ.lift _))
    | _, _, _, _, _, _, _, .app_cong hf hu, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        exact .app_cong (hf.tren hΔ hρ) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hu' := hu.tren hΔ hρ; rw [Ty.tsubst1_tren] at hu'
        exact .pair_cong hA' (hB.tren (.snoc hΔ hA') (hρ.lift _)) (ht.tren hΔ hρ) hu'
    | _, _, _, _, _, _, _, .fst_cong hp, _, _, ρ => fun hΔ hρ => .fst_cong (hp.tren hΔ hρ)
    | _, _, _, _, _, _, _, .snd_cong hp, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        exact .snd_cong (hp.tren hΔ hρ)
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have ht' := ht.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h1'
        exact .plam_cong hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_cong hp hrr', _, _, ρ => fun hΔ hρ => by
        rw [Ty.dsubst1_tren]
        exact .papp_cong (hp.tren hΔ hρ) hrr'
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov, _, _, ρ => fun hΔ hρ =>
        .split_cong hcov (hA.tren hΔ hρ) hφ hψ
          (ht.tren (hΔ.faceCons _) hρ) (hu.tren (hΔ.faceCons _) hρ)
          (hov.tren ((hΔ.faceCons _).faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_cong hA hr hr' hφ ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_cong ρ (hA.tren hΔ.dshift hρ.dshift) hr hr' hφ
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .fhcom_cong hd1 hd2 hA hr hr' hφ ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_cong ρ hd1 hd2 (hA.tren hΔ hρ) hr hr' hφ
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .ann_cong hA ht, _, _, ρ => fun hΔ hρ => .ann_cong (hA.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_glue ρ (hT.tren (hΔ.dshift.faceCons _) hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (he.tren (hΔ.dshift.faceCons _) hρ.dshift) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_u _ ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_u ρ hΔ (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .lift_cEmpty l _, _, _, _ => fun hΔ _ => .lift_cEmpty l hΔ
    | _, _, _, _, _, _, _, .lift_cUnit l _, _, _, _ => fun hΔ _ => .lift_cUnit l hΔ
    | _, _, _, _, _, _, _, .lift_cBool l _, _, _, _ => fun hΔ _ => .lift_cBool l hΔ
    | _, _, _, _, _, _, _, .lift_cNat l _, _, _, _ => fun hΔ _ => .lift_cNat l hΔ
    | _, _, _, _, _, _, _, .lift_cU hjl _, _, _, _ => fun hΔ _ => .lift_cU hjl hΔ
    | _, _, _, _, _, _, _, .lift_cSum ha hb, _, _, _ => fun hΔ hρ => .lift_cSum (ha.tren hΔ hρ) (hb.tren hΔ hρ)
    | _, _, _, _, _, _, _, .lift_cPi ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .lift_cPi ha' (hb.tren (.snoc hΔ (.el ha')) (hρ.lift _))
    | _, _, _, _, _, _, _, .lift_cSigma ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .lift_cSigma ha' (hb.tren (.snoc hΔ (.el ha')) (hρ.lift _))
    | _, _, _, _, _, _, _, .lift_cPathP ha h0 h1, _, _, _ => fun hΔ hρ => by
        have ha' := ha.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; change HasType S _ _ _ (.el (Tm.tren _ _)) at h0'; rw [Tm.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; change HasType S _ _ _ (.el (Tm.tren _ _)) at h1'; rw [Tm.dsubst1_tren] at h1'
        exact .lift_cPathP ha' h0' h1'
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .lift_cGlue (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .cGlue_face hφ (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht ha hbd, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glueTm_face hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (ht.tren (hΔ.faceCons _) hρ) (ha.tren hΔ hρ) (hbd.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .unglue_face hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he' (hg.tren hΔ hρ)
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hbd, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .unglue_beta (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (ht.tren (hΔ.faceCons _) hρ) (ha.tren hΔ hρ) (hbd.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 hface hung, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glue_eta (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (hg1.tren hΔ hρ) (hg2.tren hΔ hρ) (hface.tren (hΔ.faceCons _) hρ) (hung.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cSum_cong ha hb, _, _, _ => fun hΔ hρ => .cSum_cong (ha.tren hΔ hρ) (hb.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cPi_cong hawf ha hb, _, _, _ => fun hΔ hρ =>
        let hawf' := hawf.tren hΔ hρ
        .cPi_cong hawf' (ha.tren hΔ hρ) (hb.tren (.snoc hΔ (.el hawf')) (hρ.lift _))
    | _, _, _, _, _, _, _, .cSigma_cong hawf ha hb, _, _, _ => fun hΔ hρ =>
        let hawf' := hawf.tren hΔ hρ
        .cSigma_cong hawf' (ha.tren hΔ hρ) (hb.tren (.snoc hΔ (.el hawf')) (hρ.lift _))
    | _, _, _, _, _, _, _, .cPathP_cong ha h0 h1, _, _, _ => fun hΔ hρ => by
        have ha' := ha.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; change TmEq S _ _ _ _ (.el (Tm.tren _ _)) at h0'; rw [Tm.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; change TmEq S _ _ _ _ (.el (Tm.tren _ _)) at h1'; rw [Tm.dsubst1_tren] at h1'
        exact .cPathP_cong ha' h0' h1'
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .cGlue_cong hφ (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, _, .lift_cong ha, _, _, _ => fun hΔ hρ => .lift_cong (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hbd, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glueTm_cong hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (ht.tren (hΔ.faceCons _) hρ) (ha.tren hΔ hρ) (hbd.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .unglue_cong hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he' (hg.tren hΔ hρ)
    | _, _, Φ, Γ, _, _, _, .listRec_nil (A := A0) (C := C0) hA hC hz hc, _, Δ, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hA's : TyWf S Φ (.snoc Δ (A0.tren ρ)) (A0.tren ρ).tshift := by
          rw [Ty.tshift, Ty.tren_comp]; exact hA.tren (.snoc hΔ hA') ((RenValid.shift Δ (A0.tren ρ)).comp hρ)
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hC' := hC.tren (.snoc hΔ (.list hA')) (hρ.lift (.list A0))
        have hCm : TyWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive) := by
          rw [Ty.tren_comp]; exact hC.tren hΔ2 ((RenValid.listMotive Δ (A0.tren ρ)).comp (hρ.lift (.list A0)))
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hρ2 : RenValid (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TRen.lift2 ρ) := by
          have h := (hρ.lift A0).lift (.list A0.tshift); simpa only [TRen.lift2, Ty.tren, Ty.tshift_tren] using h
        have hρ3 : RenValid (.snoc (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TRen.lift3 ρ) := by
          have h := hρ2.lift (C0.tren TRen.listMotive); simpa only [TRen.lift3, Ty.listMotive_tren] using h
        have hc' := hc.tren (.snoc hΔ2 hCm) hρ3; rw [Ty.listStep_tren] at hc'
        exact .listRec_nil hA' hC' hz' hc'
    | _, _, Φ, Γ, _, _, _, .listRec_cons (A := A0) (C := C0) hA hC hz hc hh ht, _, Δ, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren, Tm.tsubst3_tren]
        have hA' := hA.tren hΔ hρ
        have hA's : TyWf S Φ (.snoc Δ (A0.tren ρ)) (A0.tren ρ).tshift := by
          rw [Ty.tshift, Ty.tren_comp]; exact hA.tren (.snoc hΔ hA') ((RenValid.shift Δ (A0.tren ρ)).comp hρ)
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hC' := hC.tren (.snoc hΔ (.list hA')) (hρ.lift (.list A0))
        have hCm : TyWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive) := by
          rw [Ty.tren_comp]; exact hC.tren hΔ2 ((RenValid.listMotive Δ (A0.tren ρ)).comp (hρ.lift (.list A0)))
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hρ2 : RenValid (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TRen.lift2 ρ) := by
          have h := (hρ.lift A0).lift (.list A0.tshift); simpa only [TRen.lift2, Ty.tren, Ty.tshift_tren] using h
        have hρ3 : RenValid (.snoc (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TRen.lift3 ρ) := by
          have h := hρ2.lift (C0.tren TRen.listMotive); simpa only [TRen.lift3, Ty.listMotive_tren] using h
        have hc' := hc.tren (.snoc hΔ2 hCm) hρ3; rw [Ty.listStep_tren] at hc'
        exact .listRec_cons hA' hC' hz' hc' (hh.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .com_list_nil hA ht hteq hb hbeq, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_list_nil ρ (hA.tren hΔ.dshift hρ.dshift)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hbeq.tren hΔ hρ)
    | _, _, _, _, _, _, _, .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_list_cons ρ (hA.tren hΔ.dshift hρ.dshift)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hth.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (htt.tren (hΔ.dshift.faceCons _) hρ.dshift) (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hbh.tren hΔ hρ) (hbt.tren hΔ hρ) (hbeq.tren hΔ hρ)
          (hcap.tren (hΔ.faceCons _) hρ) (hcaph.tren (hΔ.faceCons _) hρ) (hcapt.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .fhcom_nil hA ht hteq hb hbeq, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_nil ρ (hA.tren hΔ hρ)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hbeq.tren hΔ hρ)
    | _, _, _, _, _, _, _, .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_cons ρ (hA.tren hΔ hρ)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hth.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (htt.tren (hΔ.dshift.faceCons _) hρ.dshift) (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hbh.tren hΔ hρ) (hbt.tren hΔ hρ) (hbeq.tren hΔ hρ)
          (hcap.tren (hΔ.faceCons _) hρ) (hcaph.tren (hΔ.faceCons _) hρ) (hcapt.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .lift_cList ha, _, _, _ => fun hΔ hρ => .lift_cList (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cons_cong hh ht, _, _, _ => fun hΔ hρ => .cons_cong (hh.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, Φ, Γ, _, _, _, .listRec_cong (A := A0) (C := C0) hA hCwf hC hz hc hxs, _, Δ, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hA's : TyWf S Φ (.snoc Δ (A0.tren ρ)) (A0.tren ρ).tshift := by
          rw [Ty.tshift, Ty.tren_comp]; exact hA.tren (.snoc hΔ hA') ((RenValid.shift Δ (A0.tren ρ)).comp hρ)
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hCwf' := hCwf.tren (.snoc hΔ (.list hA')) (hρ.lift (.list A0))
        have hC' := hC.tren (.snoc hΔ (.list hA')) (hρ.lift (.list A0))
        have hCm : TyWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive) := by
          rw [Ty.tren_comp]; exact hCwf.tren hΔ2 ((RenValid.listMotive Δ (A0.tren ρ)).comp (hρ.lift (.list A0)))
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hρ2 : RenValid (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TRen.lift2 ρ) := by
          have h := (hρ.lift A0).lift (.list A0.tshift); simpa only [TRen.lift2, Ty.tren, Ty.tshift_tren] using h
        have hρ3 : RenValid (.snoc (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TRen.lift3 ρ) := by
          have h := hρ2.lift (C0.tren TRen.listMotive); simpa only [TRen.lift3, Ty.listMotive_tren] using h
        have hc' := hc.tren (.snoc hΔ2 hCm) hρ3; rw [Ty.listStep_tren] at hc'
        exact .listRec_cong hA' hCwf' hC' hz' hc' (hxs.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cList_cong ha, _, _, _ => fun hΔ hρ => .cList_cong (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .loop_zero _, _, _, _ => fun hΔ _ => .loop_zero hΔ
    | _, _, _, _, _, _, _, .loop_one _, _, _, _ => fun hΔ _ => .loop_one hΔ
    | _, _, _, _, _, _, _, .loop_cong _ hrr', _, _, _ => fun hΔ _ => .loop_cong hΔ hrr'
    | _, _, _, _, _, _, _, .s1Rec_base hC hb hl hl0 hl1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.s1 hΔ)) (hρ.lift .s1)
        have hb' := hb.tren hΔ hρ; rw [Ty.tsubst1_tren] at hb'
        have hl' := hl.tren hΔ.dshift hρ.dshift
        rw [Ty.tsubst1_tren, ← Ty.dsubst_tren_comm] at hl'
        have hl0' := hl0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl0'
        have hl1' := hl1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl1'
        exact .s1Rec_base hC' hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_loop r hC hb hl hl0 hl1, _, _, ρ => fun hΔ hρ => by
        rw [Tm.dsubst1_tren, Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.s1 hΔ)) (hρ.lift .s1)
        have hb' := hb.tren hΔ hρ; rw [Ty.tsubst1_tren] at hb'
        have hl' := hl.tren hΔ.dshift hρ.dshift
        rw [Ty.tsubst1_tren, ← Ty.dsubst_tren_comm] at hl'
        have hl0' := hl0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl0'
        have hl1' := hl1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl1'
        exact .s1Rec_loop r hC' hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_fhcom hC hb hl hl0 hl1 ht ha hcap, _, _, ρ => fun hΔ hρ => by
        rw [s1RecFhcomReduct_tren, Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.s1 hΔ)) (hρ.lift .s1)
        have hb' := hb.tren hΔ hρ; rw [Ty.tsubst1_tren] at hb'
        have hl' := hl.tren hΔ.dshift hρ.dshift
        rw [Ty.tsubst1_tren, ← Ty.dsubst_tren_comm] at hl'
        have hl0' := hl0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl0'
        have hl1' := hl1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl1'
        have ht' := ht.tren (hΔ.dshift.faceCons _) hρ.dshift
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap'
        exact .s1Rec_fhcom hC' hb' hl' hl0' hl1' ht' (ha.tren hΔ hρ) hcap'
    | _, _, _, _, _, _, _, .lift_cS1 l _, _, _, _ => fun hΔ _ => .lift_cS1 l hΔ
    | _, _, _, _, _, _, _, .s1Rec_cong hCwf hC hb hl hl0 hl1 hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hCwf' := hCwf.tren (.snoc hΔ (.s1 hΔ)) (hρ.lift .s1)
        have hC' := hC.tren (.snoc hΔ (.s1 hΔ)) (hρ.lift .s1)
        have hb' := hb.tren hΔ hρ; rw [Ty.tsubst1_tren] at hb'
        have hl' := hl.tren hΔ.dshift hρ.dshift
        rw [Ty.tsubst1_tren, ← Ty.dsubst_tren_comm] at hl'
        have hl0_r := hl0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl0_r
        have hl1_r := hl1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl1_r
        exact .s1Rec_cong hCwf' hC' hb' hl' hl0_r hl1_r (hx.tren hΔ hρ)
    | _, _, _, _, _, _, _, .merid_zero ha, _, _, _ => fun hΔ hρ => .merid_zero (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .merid_one ha, _, _, _ => fun hΔ hρ => .merid_one (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .merid_cong ha hrr', _, _, _ => fun hΔ hρ => .merid_cong (ha.tren hΔ hρ) hrr'
    | _, _, _, _, _, _, _, .suspRec_north (A := A0) hA hC hn hs hm hm0 hm1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hn' := hn.tren hΔ hρ; rw [Ty.tsubst1_tren] at hn'
        have hs' := hs.tren hΔ hρ; rw [Ty.tsubst1_tren] at hs'
        have hm' := hm.tren (.snoc hΔ.dshift hA'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift A0.dshift)
        rw [Ty.suspMerid_tren] at hm'
        have hm0' := hm0.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm0'
        have hm1' := hm1.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm1'
        exact .suspRec_north hA' hC' hn' hs' hm' hm0' hm1'
    | _, _, _, _, _, _, _, .suspRec_south (A := A0) hA hC hn hs hm hm0 hm1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hn' := hn.tren hΔ hρ; rw [Ty.tsubst1_tren] at hn'
        have hs' := hs.tren hΔ hρ; rw [Ty.tsubst1_tren] at hs'
        have hm' := hm.tren (.snoc hΔ.dshift hA'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift A0.dshift)
        rw [Ty.suspMerid_tren] at hm'
        have hm0' := hm0.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm0'
        have hm1' := hm1.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm1'
        exact .suspRec_south hA' hC' hn' hs' hm' hm0' hm1'
    | _, _, _, _, _, _, _, .suspRec_merid (A := A0) r hA hC hn hs hm hm0 hm1 ha, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Tm.dsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hn' := hn.tren hΔ hρ; rw [Ty.tsubst1_tren] at hn'
        have hs' := hs.tren hΔ hρ; rw [Ty.tsubst1_tren] at hs'
        have hm' := hm.tren (.snoc hΔ.dshift hA'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift A0.dshift)
        rw [Ty.suspMerid_tren] at hm'
        have hm0' := hm0.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm0'
        have hm1' := hm1.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm1'
        exact .suspRec_merid r hA' hC' hn' hs' hm' hm0' hm1' (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .suspRec_fhcom (A := A0) hA hC hn hs hm hm0 hm1 ht ha hcap, _, _, ρ => fun hΔ hρ => by
        rw [suspRecFhcomReduct_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hn' := hn.tren hΔ hρ; rw [Ty.tsubst1_tren] at hn'
        have hs' := hs.tren hΔ hρ; rw [Ty.tsubst1_tren] at hs'
        have hm' := hm.tren (.snoc hΔ.dshift hA'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift A0.dshift)
        rw [Ty.suspMerid_tren] at hm'
        have hm0' := hm0.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm0'
        have hm1' := hm1.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm1'
        have ht' := ht.tren (hΔ.dshift.faceCons _) hρ.dshift
        rw [Ty.tren, ← Ty.dsubst_tren_comm] at ht'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap'
        exact .suspRec_fhcom hA' hC' hn' hs' hm' hm0' hm1' ht' (ha.tren hΔ hρ) hcap'
    | _, _, _, _, _, _, _, .suspRec_cong (A := A0) hA hCwf hC hn hs hm hm0 hm1 hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hCwf' := hCwf.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hC' := hC.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hn' := hn.tren hΔ hρ; rw [Ty.tsubst1_tren] at hn'
        have hs' := hs.tren hΔ hρ; rw [Ty.tsubst1_tren] at hs'
        have hm' := hm.tren (.snoc hΔ.dshift hA'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift A0.dshift)
        rw [Ty.suspMerid_tren] at hm'
        have hm0' := hm0.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm0'
        have hm1' := hm1.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm1'
        exact .suspRec_cong hA' hCwf' hC' hn' hs' hm' hm0' hm1' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, _, .coeSusp_refl hrr' hA hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeSusp_refl hrr' (hA.tren hΔ.dshift hρ.dshift) hb'
    | _, _, _, _, _, _, _, .coeSusp_north hA, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        exact .coeSusp_north (hA.tren hΔ.dshift hρ.dshift)
    | _, _, _, _, _, _, _, .coeSusp_south hA, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        exact .coeSusp_south (hA.tren hΔ.dshift hρ.dshift)
    | _, _, _, _, _, _, _, .coeSusp_merid hA ha, _, _, ρ => fun hΔ hρ => by
        simp only [Tm.tren, Tm.coe, Ty.tren, Ty.dsubst1_tren]
        have ha' := ha.tren hΔ hρ; rw [Ty.dsubst1_tren] at ha'
        exact .coeSusp_merid (hA.tren hΔ.dshift hρ.dshift) ha'
    | _, _, _, _, _, _, _, .coeSusp_fhcom hA hv hc hcap, _, _, ρ => fun hΔ hρ => by
        rw [coeSuspFhcomReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hv' := hv.tren (hΔ.dshift.faceCons _) hρ.dshift
        rw [Ty.tren, ← Ty.dsubst_tren_comm, Ty.dsubst1_tren] at hv'
        have hc' := hc.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hc'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ
        simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .coeSusp_fhcom (hA.tren hΔ.dshift hρ.dshift) hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeSusp_cong hA hr hr' hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeSusp_cong (hA.tren hΔ.dshift hρ.dshift) hr hr' hb'
    | _, _, _, _, _, _, _, .com_susp hA hu hb hcap, _, _, ρ => fun hΔ hρ => by
        rw [comSuspReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hu' := hu.tren (hΔ.dshift.faceCons _) hρ.dshift
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ
        simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .com_susp (hA.tren hΔ.dshift hρ.dshift) hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cSusp ha, _, _, _ => fun hΔ hρ => .lift_cSusp (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cSusp_cong ha, _, _, _ => fun hΔ hρ => .cSusp_cong (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .inTrunc_cong ha, _, _, _ => fun hΔ hρ => .inTrunc_cong (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .squash_zero hx hy, _, _, _ => fun hΔ hρ => .squash_zero (hx.tren hΔ hρ) (hy.tren hΔ hρ)
    | _, _, _, _, _, _, _, .squash_one hx hy, _, _, _ => fun hΔ hρ => .squash_one (hx.tren hΔ hρ) (hy.tren hΔ hρ)
    | _, _, _, _, _, _, _, .squash_cong hx hy hrr', _, _, _ => fun hΔ hρ =>
        .squash_cong (hx.tren hΔ hρ) (hy.tren hΔ hρ) hrr'
    | _, _, _, _, _, _, _, .truncRec_inTrunc (A := A0) hA hC hf hsq ha, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.trunc hA')) (hρ.lift (.trunc A0))
        have hf' := hf.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inTruncSub_tren] at hf'
        have hsq' := hsq.tren hΔ hρ; rw [truncSqTy_tren] at hsq'
        exact .truncRec_inTrunc hA' hC' hf' hsq' (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .truncRec_squash (A := A0) r hA hC hf hsq hx hy, _, _, ρ => fun hΔ hρ => by
        rw [truncRecSquashReduct_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.trunc hA')) (hρ.lift (.trunc A0))
        have hf' := hf.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inTruncSub_tren] at hf'
        have hsq' := hsq.tren hΔ hρ; rw [truncSqTy_tren] at hsq'
        exact .truncRec_squash r hA' hC' hf' hsq' (hx.tren hΔ hρ) (hy.tren hΔ hρ)
    | _, _, _, _, _, _, _, .truncRec_fhcom (A := A0) hA hC hf hsq ht ha hcap, _, _, ρ => fun hΔ hρ => by
        rw [truncRecFhcomReduct_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.trunc hA')) (hρ.lift (.trunc A0))
        have hf' := hf.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inTruncSub_tren] at hf'
        have hsq' := hsq.tren hΔ hρ; rw [truncSqTy_tren] at hsq'
        have ht' := ht.tren (hΔ.dshift.faceCons _) hρ.dshift
        rw [Ty.tren, ← Ty.dsubst_tren_comm] at ht'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap'
        exact .truncRec_fhcom hA' hC' hf' hsq' ht' (ha.tren hΔ hρ) hcap'
    | _, _, _, _, _, _, _, .truncRec_cong (A := A0) hA hCwf hC hf hsq hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hCwf' := hCwf.tren (.snoc hΔ (.trunc hA')) (hρ.lift (.trunc A0))
        have hC' := hC.tren (.snoc hΔ (.trunc hA')) (hρ.lift (.trunc A0))
        have hf' := hf.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inTruncSub_tren] at hf'
        have hsq' := hsq.tren hΔ hρ; rw [truncSqTy_tren] at hsq'
        exact .truncRec_cong hA' hCwf' hC' hf' hsq' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, _, .coeTrunc_refl hrr' hA hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeTrunc_refl hrr' (hA.tren hΔ.dshift hρ.dshift) hb'
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc hA ha, _, _, ρ => fun hΔ hρ => by
        simp only [Tm.tren, Tm.coe, Ty.tren, Ty.dsubst1_tren]
        have ha' := ha.tren hΔ hρ; rw [Ty.dsubst1_tren] at ha'
        exact .coeTrunc_inTrunc (hA.tren hΔ.dshift hρ.dshift) ha'
    | _, _, _, _, _, _, _, .coeTrunc_squash hA hx hy, _, _, ρ => fun hΔ hρ => by
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hx' := hx.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hx'
        have hy' := hy.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hy'
        exact .coeTrunc_squash (hA.tren hΔ.dshift hρ.dshift) hx' hy'
    | _, _, _, _, _, _, _, .coeTrunc_fhcom hA hv hc hcap, _, _, ρ => fun hΔ hρ => by
        rw [coeTruncFhcomReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hv' := hv.tren (hΔ.dshift.faceCons _) hρ.dshift
        rw [Ty.tren, ← Ty.dsubst_tren_comm, Ty.dsubst1_tren] at hv'
        have hc' := hc.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hc'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ
        simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .coeTrunc_fhcom (hA.tren hΔ.dshift hρ.dshift) hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeTrunc_cong hA hr hr' hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeTrunc_cong (hA.tren hΔ.dshift hρ.dshift) hr hr' hb'
    | _, _, _, _, _, _, _, .com_trunc hA hu hb hcap, _, _, ρ => fun hΔ hρ => by
        rw [comTruncReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hu' := hu.tren (hΔ.dshift.faceCons _) hρ.dshift
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ
        simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .com_trunc (hA.tren hΔ.dshift hρ.dshift) hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cTrunc ha, _, _, _ => fun hΔ hρ => .lift_cTrunc (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cTrunc_cong ha, _, _, _ => fun hΔ hρ => .cTrunc_cong (ha.tren hΔ hρ)
end

theorem TyWf.tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) :
    TyWf S Φ (.snoc Γ A) B.tshift :=
  hB.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem HasType.tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {t : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (ht : HasType S Φ Γ t B) :
    HasType S Φ (.snoc Γ A) t.tshift B.tshift :=
  ht.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem TyEq.tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B B' : Ty d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (hB : TyEq S Φ Γ B B') :
    TyEq S Φ (.snoc Γ A) B.tshift B'.tshift :=
  hB.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem TmEq.tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {t u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (h : TmEq S Φ Γ t u B) :
    TmEq S Φ (.snoc Γ A) t.tshift u.tshift B.tshift :=
  h.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem TyWf.closedShift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty 0 0}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S [] .nil A) : TyWf S Φ Γ A.closedShift := by
  have h1 : TyWf S [] (Ctx.nil (d := d)) (A.dsubst DSub.closed) := hA.dsubst DSub.closed
  have h2 : TyWf S Φ (Ctx.nil (d := d)) (A.dsubst DSub.closed) := h1.faceCut (FaceEntails.empty Φ)
  exact h2.tren hΓ (fun x => Fin.elim0 x)

theorem HasType.closedShift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm 0 0} {A : Ty 0 0}
    (hΓ : CtxWf S Φ Γ) (ht : HasType S [] .nil t A) : HasType S Φ Γ t.closedShift A.closedShift := by
  have h1 : HasType S [] (Ctx.nil (d := d)) (t.dsubst DSub.closed) (A.dsubst DSub.closed) :=
    ht.dsubst DSub.closed
  have h2 : HasType S Φ (Ctx.nil (d := d)) (t.dsubst DSub.closed) (A.dsubst DSub.closed) :=
    h1.faceCut (FaceEntails.empty Φ)
  exact h2.tren hΓ (fun x => Fin.elim0 x)

/-! ## 6. Parallel Term Substitution Stability (`tsubst`, `tsubst1`, `tsubst2`) -/

/-- A parallel term substitution `γ : Δ → Γ` maps every variable in `Γ` to a well-typed term in `Δ`. -/
def SubValid (S : Sig) {d m n : Nat} (Φ : FaceCtx d) (Δ : Ctx d m) (Γ : Ctx d n) (γ : TSub d m n) : Prop :=
  ∀ x : Fin n, HasType S Φ Δ (γ x) ((Γ.lookup x).tsubst γ)

theorem SubValid.faceCut {S : Sig} {d m n : Nat} {Φ Ψ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ : TSub d m n}
    (hγ : SubValid S Φ Δ Γ γ) (hΨ : FaceEntails Ψ Φ) : SubValid S Ψ Δ Γ γ :=
  fun x => (hγ x).faceCut hΨ

theorem SubValid.faceCons {S : Sig} {d m n : Nat} {Φ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ : TSub d m n} (φ : Cof d)
    (hγ : SubValid S Φ Δ Γ γ) : SubValid S (φ :: Φ) Δ Γ γ :=
  hγ.faceCut (FaceEntails.tail Φ φ)

theorem SubValid.lift {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m} {Γ : Ctx d n}
    {γ : TSub d m n}
    (hΔ : CtxWf S Φ Δ) (hγ : SubValid S Φ Δ Γ γ) (A : Ty d n) (hAγ : TyWf S Φ Δ (A.tsubst γ)) :
    SubValid S Φ (.snoc Δ (A.tsubst γ)) (.snoc Γ A) (TSub.lift γ) := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [Ctx.lookup_zero, TSub.lift, Fin.cases_zero, ← Ty.tshift_tsubst]
    exact HasType.var (.snoc hΔ hAγ) 0
  · simp only [Ctx.lookup_succ, TSub.lift, Fin.cases_succ, ← Ty.tshift_tsubst]
    exact (hγ j).tshift hΔ hAγ

theorem SubValid.dshift {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m} {Γ : Ctx d n}
    {γ : TSub d m n} (hγ : SubValid S Φ Δ Γ γ) :
    SubValid S Φ.dshift Δ.dshift Γ.dshift (TSub.dshift γ) := by
  intro x
  simp only [Ctx.dshift, Ctx.lookup_dsubst, TSub.dshift, ← Ty.tsubst_dsubst_comm]
  exact (hγ x).dsubst DSub.shift

theorem SubValid.single {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hu : HasType S Φ Γ u A) :
    SubValid S Φ Γ (.snoc Γ A) (TSub.single u) := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ Γ u (A.tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact hu
  · change HasType S Φ Γ (.var j) ((Γ.lookup j).tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact HasType.var hΓ j

theorem SubValid.pair2 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {u1 u0 : Tm d n}
    (hΓ : CtxWf S Φ Γ) (h1 : HasType S Φ Γ u1 A) (h0 : HasType S Φ Γ u0 (B.tsubst1 u1)) :
    SubValid S Φ Γ (.snoc (.snoc Γ A) B) (TSub.pair2 u1 u0) := by
  intro x
  refine Fin.cases ?_ (fun y => ?_) x
  · change HasType S Φ Γ u0 (B.tshift.tsubst (TSub.pair2 u1 u0))
    rw [Ty.tshift, Ty.tsubst_tren]
    have hsub : (fun z : Fin (n + 1) => TSub.pair2 u1 u0 (TRen.shift z)) = TSub.single u1 := by
      funext z; refine Fin.cases rfl (fun _ => rfl) z
    rw [hsub]
    exact h0
  · refine Fin.cases ?_ (fun j => ?_) y
    · change HasType S Φ Γ u1 (A.tshift.tshift.tsubst (TSub.pair2 u1 u0))
      rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tsubst_tren]
      have hsub : (fun z : Fin n => TSub.pair2 u1 u0 (TRen.comp TRen.shift TRen.shift z)) = TSub.id := by
        funext z; rfl
      rw [hsub, Ty.tsubst_id]
      exact h1
    · change HasType S Φ Γ (.var j) ((Γ.lookup j).tshift.tshift.tsubst (TSub.pair2 u1 u0))
      rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tsubst_tren]
      have hsub : (fun z : Fin n => TSub.pair2 u1 u0 (TRen.comp TRen.shift TRen.shift z)) = TSub.id := by
        funext z; rfl
      rw [hsub, Ty.tsubst_id]
      exact HasType.var hΓ j

theorem SubValid.pair3 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {C : Ty d (n + 2)} {u2 u1 u0 : Tm d n}
    (hΓ : CtxWf S Φ Γ) (h2 : HasType S Φ Γ u2 A)
    (h1 : HasType S Φ Γ u1 (B.tsubst1 u2))
    (h0 : HasType S Φ Γ u0 (C.tsubst2 u2 u1)) :
    SubValid S Φ Γ (.snoc (.snoc (.snoc Γ A) B) C) (TSub.pair3 u2 u1 u0) := by
  intro x
  refine Fin.cases ?_ (fun y => ?_) x
  · change HasType S Φ Γ u0 (C.tshift.tsubst (TSub.pair3 u2 u1 u0))
    rw [Ty.tshift, Ty.tsubst_tren]
    have hsub : (fun z : Fin (n + 2) => TSub.pair3 u2 u1 u0 (TRen.shift z)) = TSub.pair2 u2 u1 := by
      funext z; refine Fin.cases rfl (fun w => Fin.cases rfl (fun _ => rfl) w) z
    rw [hsub]; exact h0
  · refine Fin.cases ?_ (fun z => ?_) y
    · change HasType S Φ Γ u1 (B.tshift.tshift.tsubst (TSub.pair3 u2 u1 u0))
      rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tsubst_tren]
      have hsub : (fun w : Fin (n + 1) => TSub.pair3 u2 u1 u0 (TRen.comp TRen.shift TRen.shift w)) = TSub.single u2 := by
        funext w; refine Fin.cases rfl (fun _ => rfl) w
      rw [hsub]; exact h1
    · refine Fin.cases ?_ (fun j => ?_) z
      · change HasType S Φ Γ u2 (A.tshift.tshift.tshift.tsubst (TSub.pair3 u2 u1 u0))
        rw [Ty.tshift, Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tren_comp, Ty.tsubst_tren]
        have hsub : (fun w : Fin n => TSub.pair3 u2 u1 u0 (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift w)) = TSub.id := by
          funext w; rfl
        rw [hsub, Ty.tsubst_id]; exact h2
      · change HasType S Φ Γ (.var j) ((Γ.lookup j).tshift.tshift.tshift.tsubst (TSub.pair3 u2 u1 u0))
        rw [Ty.tshift, Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tren_comp, Ty.tsubst_tren]
        have hsub : (fun w : Fin n => TSub.pair3 u2 u1 u0 (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift w)) = TSub.id := by
          funext w; rfl
        rw [hsub, Ty.tsubst_id]; exact HasType.var hΓ j

private theorem tsubst_mk_com {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((A.dsubst1 r).tsubst γ)) :
    HasType S Φ Δ ((Tm.com A r r' φ t b).tsubst γ) ((A.dsubst1 r').tsubst γ) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com hA ht hb hcap

private theorem tsubst_mk_fhcom {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true) (hA : TyWf S Φ Δ (A.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (A.tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (A.tsubst γ)) :
    HasType S Φ Δ ((Tm.fhcom A r r' φ t b).tsubst γ) (A.tsubst γ) := by
  have hd' : (A.tsubst γ).hasFhcom = true := by rw [Ty.hasFhcom_tsubst]; exact hd
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .fhcom hd' hA ht hb hcap

private theorem tsubst_mk_com_refl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hrr' : CofEntails Φ (.ceq r r')) (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((A.dsubst1 r).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com A r r' φ t b).tsubst γ) (b.tsubst γ) ((A.dsubst1 r').tsubst γ) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_refl hrr' hA ht hb hcap

private theorem tsubst_mk_com_face {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hφ : CofEntails Φ φ) (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((A.dsubst1 r).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com A r r' φ t b).tsubst γ) ((t.dsubst1 r').tsubst γ) ((A.dsubst1 r').tsubst γ) := by
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_face hφ hA ht hb hcap

private theorem tsubst_mk_com_fhcom {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hA : TyWf S Φ Δ (A.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (A.tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (A.tsubst γ)) :
    TmEq S Φ Δ ((Tm.com A.dshift r r' φ t b).tsubst γ) ((Tm.fhcom A r r' φ t b).tsubst γ) (A.tsubst γ) := by
  simp only [Tm.tsubst, ← Ty.dshift_tsubst]
  have hd' : (A.tsubst γ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tsubst]; exact hd
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .com_fhcom hd' hA ht hb hcap

private theorem tsubst_mk_fhcom_refl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true) (hrr' : CofEntails Φ (.ceq r r')) (hA : TyWf S Φ Δ (A.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (A.tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (A.tsubst γ)) :
    TmEq S Φ Δ ((Tm.fhcom A r r' φ t b).tsubst γ) (b.tsubst γ) (A.tsubst γ) := by
  have hd' : (A.tsubst γ).hasFhcom = true := by rw [Ty.hasFhcom_tsubst]; exact hd
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .fhcom_refl hd' hrr' hA ht hb hcap

private theorem tsubst_mk_fhcom_face {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true) (hφ : CofEntails Φ φ) (hA : TyWf S Φ Δ (A.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (A.tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (A.tsubst γ)) :
    TmEq S Φ Δ ((Tm.fhcom A r r' φ t b).tsubst γ) ((t.dsubst1 r').tsubst γ) (A.tsubst γ) := by
  rw [Tm.dsubst1_tsubst]
  have hd' : (A.tsubst γ).hasFhcom = true := by rw [Ty.hasFhcom_tsubst]; exact hd
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .fhcom_face hd' hφ hA ht hb hcap

private theorem tsubst_mk_com_cong {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hA : TyEq S Φ.dshift Δ.dshift (A.tsubst γ.dshift) (A'.tsubst γ.dshift))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEq S (φ1.dshift :: Φ.dshift) Δ.dshift (t1.tsubst γ.dshift) (t2.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hb : TmEq S Φ Δ (b1.tsubst γ) (b2.tsubst γ) ((A.dsubst1 r1).tsubst γ))
    (hcap : TmEq S (φ1 :: Φ) Δ ((t1.dsubst1 r1).tsubst γ) (b1.tsubst γ) ((A.dsubst1 r1).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com A r1 r1' φ1 t1 b1).tsubst γ) ((Tm.com A' r2 r2' φ2 t2 b2).tsubst γ)
      ((A.dsubst1 r1').tsubst γ) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_cong hA hr hr' hφ ht hb hcap

private theorem tsubst_mk_fhcom_cong {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hd1 : A.hasFhcom = true) (hd2 : A'.hasFhcom = true)
    (hA : TyEq S Φ Δ (A.tsubst γ) (A'.tsubst γ))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEq S (φ1.dshift :: Φ.dshift) Δ.dshift (t1.tsubst γ.dshift) (t2.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : TmEq S Φ Δ (b1.tsubst γ) (b2.tsubst γ) (A.tsubst γ))
    (hcap : TmEq S (φ1 :: Φ) Δ ((t1.dsubst1 r1).tsubst γ) (b1.tsubst γ) (A.tsubst γ)) :
    TmEq S Φ Δ ((Tm.fhcom A r1 r1' φ1 t1 b1).tsubst γ) ((Tm.fhcom A' r2 r2' φ2 t2 b2).tsubst γ) (A.tsubst γ) := by
  have hd1' : (A.tsubst γ).hasFhcom = true := by rw [Ty.hasFhcom_tsubst]; exact hd1
  have hd2' : (A'.tsubst γ).hasFhcom = true := by rw [Ty.hasFhcom_tsubst]; exact hd2
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .fhcom_cong hd1' hd2' hA hr hr' hφ ht hb hcap

private theorem tsubst_mk_com_pi {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (hB : TyWf S Φ.dshift (.snoc Δ.dshift (A.tsubst γ.dshift)) (B.tsubst (TSub.lift γ.dshift)))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.pi A B).tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com (.pi A B) r r' φ t b).tsubst γ) ((comPiReduct A B r r' φ t b).tsubst γ)
      ((Ty.pi (A.dsubst1 r') (B.dsubst1 r')).tsubst γ) := by
  rw [comPiReduct_tsubst]
  simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift]
  simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift] at hb
  simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift] at hcap
  exact .com_pi hA hB ht hb hcap

private theorem tsubst_mk_com_sigma {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (hB : TyWf S Φ.dshift (.snoc Δ.dshift (A.tsubst γ.dshift)) (B.tsubst (TSub.lift γ.dshift)))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sigma A B).tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com (.sigma A B) r r' φ t b).tsubst γ) ((comSigmaReduct A B r r' φ t b).tsubst γ)
      ((Ty.sigma (A.dsubst1 r') (B.dsubst1 r')).tsubst γ) := by
  rw [comSigmaReduct_tsubst]
  simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift]
  simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift] at hb
  simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift] at hcap
  exact .com_sigma hA hB ht hb hcap

private theorem tsubst_mk_com_pathP {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift.dshift Δ.dshift.dshift (A.tsubst γ.dshift.dshift))
    (ha0 : HasType S Φ.dshift Δ.dshift (a0.tsubst γ.dshift) ((A.dsubst1 .zero).tsubst γ.dshift))
    (ha1 : HasType S Φ.dshift Δ.dshift (a1.tsubst γ.dshift) ((A.dsubst1 .one).tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.pathP A a0 a1).tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (((Ty.pathP A a0 a1).dsubst1 r).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (((Ty.pathP A a0 a1).dsubst1 r).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com (.pathP A a0 a1) r r' φ t b).tsubst γ) ((comPathPReduct A a0 a1 r r' φ t b).tsubst γ)
      (((Ty.pathP A a0 a1).dsubst1 r').tsubst γ) := by
  rw [comPathPReduct_tsubst, Ty.dsubst1_tsubst]
  rw [Ty.dsubst1_tsubst] at ha0 ha1 hb
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_pathP hA ha0 ha1 ht hb hcap

private theorem tsubst_mk_com_sum_inl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (hB : TyWf S Φ.dshift Δ.dshift (B.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).tsubst γ.dshift))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Tm.inl t0).tsubst γ.dshift) ((Ty.sum A B).tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hb0 : HasType S Φ Δ (b0.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) ((Tm.inl b0).tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tsubst γ) (b0.tsubst γ) ((A.dsubst1 r).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com (.sum A B) r r' φ t b).tsubst γ) ((Tm.inl (.com A r r' φ t0 b0)).tsubst γ)
      ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
  simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb hbeq
  rw [Ty.dsubst1_tsubst] at hb0
  simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap0
  exact .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tsubst_mk_com_sum_inr {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (hB : TyWf S Φ.dshift Δ.dshift (B.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).tsubst γ.dshift))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tsubst γ.dshift) (B.tsubst γ.dshift))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Tm.inr t0).tsubst γ.dshift) ((Ty.sum A B).tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hb0 : HasType S Φ Δ (b0.tsubst γ) ((B.dsubst1 r).tsubst γ))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) ((Tm.inr b0).tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tsubst γ) (b0.tsubst γ) ((B.dsubst1 r).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com (.sum A B) r r' φ t b).tsubst γ) ((Tm.inr (.com B r r' φ t0 b0)).tsubst γ)
      ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
  simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb hbeq
  rw [Ty.dsubst1_tsubst] at hb0
  simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap0
  exact .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tsubst_mk_fhcom_inl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ Δ (A.tsubst γ)) (hB : TyWf S Φ Δ (B.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Tm.inl t0).tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hb0 : HasType S Φ Δ (b0.tsubst γ) (A.tsubst γ))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) ((Tm.inl b0).tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tsubst γ) (b0.tsubst γ) (A.tsubst γ)) :
    TmEq S Φ Δ ((Tm.fhcom (.sum A B) r r' φ t b).tsubst γ) ((Tm.inl (.com A.dshift r r' φ t0 b0)).tsubst γ)
      ((Ty.sum A B).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, ← Ty.dshift_tsubst]
  rw [← Ty.dshift_tsubst] at ht ht0 hteq
  rw [Tm.dsubst1_tsubst] at hcap hcap0
  exact .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tsubst_mk_fhcom_inr {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ Δ (A.tsubst γ)) (hB : TyWf S Φ Δ (B.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tsubst γ.dshift) (B.dshift.tsubst γ.dshift))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Tm.inr t0).tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hb0 : HasType S Φ Δ (b0.tsubst γ) (B.tsubst γ))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) ((Tm.inr b0).tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tsubst γ) (b0.tsubst γ) (B.tsubst γ)) :
    TmEq S Φ Δ ((Tm.fhcom (.sum A B) r r' φ t b).tsubst γ) ((Tm.inr (.com B.dshift r r' φ t0 b0)).tsubst γ)
      ((Ty.sum A B).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, ← Ty.dshift_tsubst]
  rw [← Ty.dshift_tsubst] at ht ht0 hteq
  rw [Tm.dsubst1_tsubst] at hcap hcap0
  exact .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tsubst_mk_com_glue {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hT : TyWf S (α :: Φ.dshift) Δ.dshift (T.tsubst γ.dshift))
    (hB : TyWf S Φ.dshift Δ.dshift (B.tsubst γ.dshift))
    (he : HasType S (α :: Φ.dshift) Δ.dshift (e.tsubst γ.dshift) ((equivTy T B).tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.glue α T e B).tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (((Ty.glue α T e B).dsubst1 r).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (((Ty.glue α T e B).dsubst1 r).tsubst γ)) :
    TmEq S Φ Δ
      ((Tm.com (.glue α T e B) r r' φ t b).tsubst γ)
      ((comGlueReduct α T e B r r' φ t b).tsubst γ)
      (((Ty.glue α T e B).dsubst1 r').tsubst γ) := by
  rw [Ty.dsubst1_tsubst, comGlueReduct_tsubst]
  rw [equivTy_tsubst] at he
  rw [Ty.dsubst1_tsubst] at hb
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_glue hT hB he ht hb hcap

private theorem tsubst_mk_com_u {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {l : Nat}
    {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΔ : CtxWf S Φ Δ)
    (ht : HasType S (α.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (.u l))
    (hb : HasType S Φ Δ (b.tsubst γ) (.u l))
    (hcap : TmEq S (α :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (.u l)) :
    TmEq S Φ Δ
      ((Tm.com (.u l) r r' α t b).tsubst γ)
      ((comUReduct r r' α t b).tsubst γ)
      (.u l) := by
  rw [comUReduct_tsubst]
  rw [Tm.dsubst1_tsubst] at hcap
  exact .com_u hΔ ht hb hcap

private theorem tsubst_mk_com_list_nil {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (.list (A.tsubst γ.dshift)))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) .nil (.list (A.tsubst γ.dshift)))
    (hb : HasType S Φ Δ (b.tsubst γ) (.list ((A.dsubst1 r).tsubst γ)))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) .nil (.list ((A.dsubst1 r).tsubst γ))) :
    TmEq S Φ Δ ((Tm.com (.list A) r r' φ t b).tsubst γ) .nil (.list ((A.dsubst1 r').tsubst γ)) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb hbeq
  exact .com_list_nil hA ht hteq hb hbeq

private theorem tsubst_mk_com_list_cons {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (.list (A.tsubst γ.dshift)))
    (hth : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (th.tsubst γ.dshift) (A.tsubst γ.dshift))
    (htt : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (tt.tsubst γ.dshift) (.list (A.tsubst γ.dshift)))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (.cons (th.tsubst γ.dshift) (tt.tsubst γ.dshift)) (.list (A.tsubst γ.dshift)))
    (hb : HasType S Φ Δ (b.tsubst γ) (.list ((A.dsubst1 r).tsubst γ)))
    (hbh : HasType S Φ Δ (bh.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hbt : HasType S Φ Δ (bt.tsubst γ) (.list ((A.dsubst1 r).tsubst γ)))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) (.cons (bh.tsubst γ) (bt.tsubst γ)) (.list ((A.dsubst1 r).tsubst γ)))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (.list ((A.dsubst1 r).tsubst γ)))
    (hcaph : TmEq S (φ :: Φ) Δ ((th.dsubst1 r).tsubst γ) (bh.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hcapt : TmEq S (φ :: Φ) Δ ((tt.dsubst1 r).tsubst γ) (bt.tsubst γ) (.list ((A.dsubst1 r).tsubst γ))) :
    TmEq S Φ Δ ((Tm.com (.list A) r r' φ t b).tsubst γ)
      ((Tm.cons (.com A r r' φ th bh) (.com (.list A) r r' φ tt bt)).tsubst γ)
      (.list ((A.dsubst1 r').tsubst γ)) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb hbh hbt hbeq
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap hcaph hcapt
  exact .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt

private theorem tsubst_mk_fhcom_nil {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ Δ (A.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.list A).dshift.tsubst γ.dshift))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) .nil ((Ty.list A).dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (.list (A.tsubst γ)))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) .nil (.list (A.tsubst γ))) :
    TmEq S Φ Δ ((Tm.fhcom (.list A) r r' φ t b).tsubst γ) .nil (.list (A.tsubst γ)) := by
  rw [← Ty.dshift_tsubst] at ht hteq
  exact .fhcom_nil hA ht hteq hb hbeq

private theorem tsubst_mk_fhcom_cons {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyWf S Φ Δ (A.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.list A).dshift.tsubst γ.dshift))
    (hth : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (th.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (htt : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (tt.tsubst γ.dshift) ((Ty.list A).dshift.tsubst γ.dshift))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (.cons (th.tsubst γ.dshift) (tt.tsubst γ.dshift)) ((Ty.list A).dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (.list (A.tsubst γ)))
    (hbh : HasType S Φ Δ (bh.tsubst γ) (A.tsubst γ))
    (hbt : HasType S Φ Δ (bt.tsubst γ) (.list (A.tsubst γ)))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) (.cons (bh.tsubst γ) (bt.tsubst γ)) (.list (A.tsubst γ)))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (.list (A.tsubst γ)))
    (hcaph : TmEq S (φ :: Φ) Δ ((th.dsubst1 r).tsubst γ) (bh.tsubst γ) (A.tsubst γ))
    (hcapt : TmEq S (φ :: Φ) Δ ((tt.dsubst1 r).tsubst γ) (bt.tsubst γ) (.list (A.tsubst γ))) :
    TmEq S Φ Δ ((Tm.fhcom (.list A) r r' φ t b).tsubst γ)
      ((Tm.cons (.com A.dshift r r' φ th bh) (.fhcom (.list A) r r' φ tt bt)).tsubst γ)
      (.list (A.tsubst γ)) := by
  simp only [Tm.tsubst, Ty.tsubst, ← Ty.dshift_tsubst]
  rw [← Ty.dshift_tsubst] at ht hth htt hteq
  rw [Tm.dsubst1_tsubst] at hcap hcaph hcapt
  exact .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt

set_option maxHeartbeats 1200000 in
mutual
  theorem TyWf.tsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A → ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}, CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → TyWf S Φ Δ (A.tsubst γ)
    | _, _, _, _, _, .empty _, _, _, γ => fun hΔ hγ => .empty hΔ
    | _, _, _, _, _, .unit _, _, _, γ => fun hΔ hγ => .unit hΔ
    | _, _, _, _, _, .bool _, _, _, γ => fun hΔ hγ => .bool hΔ
    | _, _, _, _, _, .nat _, _, _, γ => fun hΔ hγ => .nat hΔ
    | _, _, _, _, _, .sum hA hB, _, _, γ => fun hΔ hγ => .sum (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
    | _, _, _, _, _, .pi hA hB, _, _, γ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ hγ
        .pi hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA'))
    | _, _, _, _, _, .sigma hA hB, _, _, γ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ hγ
        .sigma hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA'))
    | _, _, _, _, _, .pathP hA h0 h1, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, .u l _, _, _, _ => fun hΔ _ => .u l hΔ
    | _, _, _, _, _, .el ha, _, _, _ => fun hΔ hγ => .el (ha.tsubst hΔ hγ)
    | _, _, _, _, _, .glue hT hB he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glue (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
    | _, _, _, _, _, .list hA, _, _, _ => fun hΔ hγ => .list (hA.tsubst hΔ hγ)
    | _, _, _, _, _, .s1 _, _, _, _ => fun hΔ _ => .s1 hΔ
    | _, _, _, _, _, .susp hA, _, _, _ => fun hΔ hγ => .susp (hA.tsubst hΔ hγ)
    | _, _, _, _, _, .trunc hA, _, _, _ => fun hΔ hγ => .trunc (hA.tsubst hΔ hγ)

  theorem HasType.tsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A → ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}, CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → HasType S Φ Δ (t.tsubst γ) (A.tsubst γ)
    | _, _, _, _, _, _, .var _ x, _, _, γ => fun hΔ hγ => hγ x
    | _, _, _, _, _, _, .const _ hc, _, _, γ => fun hΔ hγ => by rw [Ty.closedShift_tsubst]; exact .const hΔ hc
    | _, _, _, _, _, _, .emptyRec hC ht, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        exact .emptyRec (hC.tsubst (.snoc hΔ (.empty hΔ)) (hγ.lift hΔ .empty (.empty hΔ))) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, .tt _, _, _, γ => fun hΔ hγ => .tt hΔ
    | _, _, _, _, _, _, .true _, _, _, γ => fun hΔ hγ => .true hΔ
    | _, _, _, _, _, _, .false _, _, _, γ => fun hΔ hγ => .false hΔ
    | _, _, _, _, _, _, .boolRec hC ht h0 h1, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have h0' := h0.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h1'
        exact .boolRec (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ))) (ht.tsubst hΔ hγ) h0' h1'
    | _, _, _, _, _, _, .zero _, _, _, γ => fun hΔ hγ => .zero hΔ
    | _, _, _, _, _, _, .succ ht, _, _, γ => fun hΔ hγ => .succ (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, .natRec hC hz hs ht, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hC')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hC')
        change HasType S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec hC' hz' hs' (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, .inl hA hB ht, _, _, γ => fun hΔ hγ => .inl (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, .inr hA hB hu, _, _, γ => fun hΔ hγ => .inr (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sumRec (A := A0) (B := B0) hA hB hC hu hv ht, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A0 B0) (.sum hA' hB'))
        have hu' := hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inlSub_tsubst] at hu'
        have hv' := hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB'); rw [Ty.inrSub_tsubst] at hv'
        exact .sumRec hA' hB' hC' hu' hv' (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, .lam hA ht, _, _, γ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ hγ
        .lam hA' (ht.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA'))
    | _, _, _, _, _, _, .app hf hu, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        exact .app (hf.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pair hA hB ht hu, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ hγ
        have hu' := hu.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hu'
        exact .pair hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (ht.tsubst hΔ hγ) hu'
    | _, _, _, _, _, _, .fst hp, _, _, γ => fun hΔ hγ => .fst (hp.tsubst hΔ hγ)
    | _, _, _, _, _, _, .snd hp, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        exact .snd (hp.tsubst hΔ hγ)
    | _, _, _, _, _, _, .plam hA ht h0 h1, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have ht' := ht.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h1'
        exact .plam hA' ht' h0' h1'
    | _, _, _, _, _, _, .papp hp r, _, _, γ => fun hΔ hγ => by
        rw [Ty.dsubst1_tsubst]
        exact .papp (hp.tsubst hΔ hγ) r
    | _, _, _, _, _, _, .abort hbot hA, _, _, γ => fun hΔ hγ => .abort hbot (hA.tsubst hΔ hγ)
    | _, _, _, _, _, _, .split hcov hA ht hu hov, _, _, γ => fun hΔ hγ =>
        .split hcov (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hu.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hov.tsubst ((hΔ.faceCons _).faceCons _) ((hγ.faceCons _).faceCons _))
    | _, _, _, _, _, _, .com hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com γ (hA.tsubst hΔ.dshift hγ.dshift) (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, .fhcom hd hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom γ hd (hA.tsubst hΔ hγ) (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, .ann hA ht, _, _, γ => fun hΔ hγ => .ann (hA.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, .cEmpty l _, _, _, _ => fun hΔ _ => .cEmpty l hΔ
    | _, _, _, _, _, _, .cUnit l _, _, _, _ => fun hΔ _ => .cUnit l hΔ
    | _, _, _, _, _, _, .cBool l _, _, _, _ => fun hΔ _ => .cBool l hΔ
    | _, _, _, _, _, _, .cNat l _, _, _, _ => fun hΔ _ => .cNat l hΔ
    | _, _, _, _, _, _, .cU hjl _, _, _, _ => fun hΔ _ => .cU hjl hΔ
    | _, _, _, _, _, _, .cSum ha hb, _, _, _ => fun hΔ hγ => .cSum (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, .cPi (a := a0) ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .cPi ha' (hb.tsubst (.snoc hΔ (.el ha')) (hγ.lift hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, .cSigma (a := a0) ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .cSigma ha' (hb.tsubst (.snoc hΔ (.el ha')) (hγ.lift hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, .cPathP ha h0 h1, _, _, _ => fun hΔ hγ => by
        have ha' := ha.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; change HasType S _ _ _ (.el (Tm.tsubst _ _)) at h0'; rw [Tm.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; change HasType S _ _ _ (.el (Tm.tsubst _ _)) at h1'; rw [Tm.dsubst1_tsubst] at h1'
        exact .cPathP ha' h0' h1'
    | _, _, _, _, _, _, .cGlue ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .cGlue (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, .lift ha, _, _, _ => fun hΔ hγ => .lift (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glueTm (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (ha.tsubst hΔ hγ) (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, .unglue hT hB he hg, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .unglue (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he' (hg.tsubst hΔ hγ)
    | _, _, _, _, _, _, .nil hA, _, _, _ => fun hΔ hγ => .nil (hA.tsubst hΔ hγ)
    | _, _, _, _, _, _, .cons hh ht, _, _, _ => fun hΔ hγ => .cons (hh.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, .listRec (A := A0) (C := C0) hA hC hz hc hxs, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hA's := hA'.tshift hΔ hA'
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hC' := hC.tsubst (.snoc hΔ (.list hA')) (hγ.lift hΔ (.list A0) (.list hA'))
        have hCm : TyWf S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive) :=
          hC'.tren hΔ2 (RenValid.listMotive Δ (A0.tsubst γ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hA').lift (.snoc hΔ hA') (.list A0.tshift) (by
            simpa only [Ty.tsubst, Ty.tshift_tsubst] using TyWf.list hA's)
          simpa only [TSub.lift2, Ty.tsubst, Ty.tshift_tsubst] using h
        have hγ3 : SubValid S Φ (.snoc (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TSub.lift3 γ) := by
          have h := hγ2.lift hΔ2 (C0.tren TRen.listMotive) (by
            simpa only [Ty.listMotive_tsubst] using hCm)
          simpa only [TSub.lift3, Ty.listMotive_tsubst] using h
        have hc' := hc.tsubst (.snoc hΔ2 hCm) hγ3
        rw [Ty.listStep_tsubst] at hc'
        exact .listRec hA' hC' hz' hc' (hxs.tsubst hΔ hγ)
    | _, _, _, _, _, _, .cList ha, _, _, _ => fun hΔ hγ => .cList (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .base _, _, _, _ => fun hΔ _ => .base hΔ
    | _, _, _, _, _, _, .loop r _, _, _, _ => fun hΔ _ => .loop r hΔ
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hb' := hb.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hb'
        have hl' := hl.tsubst hΔ.dshift hγ.dshift
        rw [Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← Ty.dshift_tsubst] at hl'
        have hl0' := hl0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl0'
        have hl1' := hl1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl1'
        exact .s1Rec hC' hb' hl' hl0' hl1' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, .cS1 l _, _, _, _ => fun hΔ _ => .cS1 l hΔ
    | _, _, _, _, _, _, .north hA, _, _, _ => fun hΔ hγ => .north (hA.tsubst hΔ hγ)
    | _, _, _, _, _, _, .south hA, _, _, _ => fun hΔ hγ => .south (hA.tsubst hΔ hγ)
    | _, _, _, _, _, _, .merid r ha, _, _, _ => fun hΔ hγ => .merid r (ha.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, .suspRec (A := A0) hA hC hn hs hm hm0 hm1 hx, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hn' := hn.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hn'
        have hs' := hs.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hs'
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hA'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hm' := hm.tsubst (.snoc hΔ.dshift hA'.dshift) hγA
        rw [Ty.suspMerid_tsubst] at hm'
        have hm0' := hm0.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0'
        have hm1' := hm1.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1'
        exact .suspRec hA' hC' hn' hs' hm' hm0' hm1' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, .coeSusp hA hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        exact .coeSusp (hA.tsubst hΔ.dshift hγ.dshift) hb'
    | _, _, _, _, _, _, .cSusp ha, _, _, _ => fun hΔ hγ => .cSusp (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .inTrunc ha, _, _, _ => fun hΔ hγ => .inTrunc (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .squash r hx hy, _, _, _ => fun hΔ hγ => .squash r (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ)
    | _, _, _, _, _, _, .truncRec (A := A0) hA hC hf hsq hx, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.trunc hA')) (hγ.lift hΔ (.trunc A0) (.trunc hA'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inTruncSub_tsubst] at hf'
        have hsq' := hsq.tsubst hΔ hγ; rw [truncSqTy_tsubst] at hsq'
        exact .truncRec hA' hC' hf' hsq' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, .coeTrunc hA hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        exact .coeTrunc (hA.tsubst hΔ.dshift hγ.dshift) hb'
    | _, _, _, _, _, _, .cTrunc ha, _, _, _ => fun hΔ hγ => .cTrunc (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .conv ht hAB, _, _, γ => fun hΔ hγ => .conv (ht.tsubst hΔ hγ) (hAB.tsubst hΔ hγ)

  theorem TyEq.tsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEq S Φ Γ A B → ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}, CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → TyEq S Φ Δ (A.tsubst γ) (B.tsubst γ)
    | _, _, _, _, _, _, .refl hA, _, _, γ => fun hΔ hγ => .refl (hA.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sym h', _, _, γ => fun hΔ hγ => .sym (h'.tsubst hΔ hγ)
    | _, _, _, _, _, _, .trans h1 h2, _, _, γ => fun hΔ hγ => .trans (h1.tsubst hΔ hγ) (h2.tsubst hΔ hγ)
    | _, _, _, _, _, _, .absurd hbot hA hB, _, _, γ => fun hΔ hγ => .absurd hbot (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
    | _, _, _, _, _, _, .split hcov hA hB h1 h2, _, _, γ => fun hΔ hγ =>
        .split hcov (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
          (h1.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (h2.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, .sum hA hB, _, _, γ => fun hΔ hγ => .sum (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pi hAwf hA hB, _, _, γ => fun hΔ hγ =>
        let hAwf' := hAwf.tsubst hΔ hγ
        .pi hAwf' (hA.tsubst hΔ hγ) (hB.tsubst (.snoc hΔ hAwf') (hγ.lift hΔ _ hAwf'))
    | _, _, _, _, _, _, .sigma hAwf hA hB, _, _, γ => fun hΔ hγ =>
        let hAwf' := hAwf.tsubst hΔ hγ
        .sigma hAwf' (hA.tsubst hΔ hγ) (hB.tsubst (.snoc hΔ hAwf') (hγ.lift hΔ _ hAwf'))
    | _, _, _, _, _, _, .pathP hA h0 h1, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, _, .el_cong ha, _, _, _ => fun hΔ hγ => .el_cong (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cEmpty l _, _, _, _ => fun hΔ _ => .el_cEmpty l hΔ
    | _, _, _, _, _, _, .el_cUnit l _, _, _, _ => fun hΔ _ => .el_cUnit l hΔ
    | _, _, _, _, _, _, .el_cBool l _, _, _, _ => fun hΔ _ => .el_cBool l hΔ
    | _, _, _, _, _, _, .el_cNat l _, _, _, _ => fun hΔ _ => .el_cNat l hΔ
    | _, _, _, _, _, _, .el_cU hjl _, _, _, _ => fun hΔ _ => .el_cU hjl hΔ
    | _, _, _, _, _, _, .el_cSum ha hb, _, _, _ => fun hΔ hγ => .el_cSum (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cPi (a := a0) ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .el_cPi ha' (hb.tsubst (.snoc hΔ (.el ha')) (hγ.lift hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, .el_cSigma (a := a0) ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .el_cSigma ha' (hb.tsubst (.snoc hΔ (.el ha')) (hγ.lift hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, .el_cPathP ha h0 h1, _, _, _ => fun hΔ hγ => by
        have ha' := ha.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; change HasType S _ _ _ (.el (Tm.tsubst _ _)) at h0'; rw [Tm.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; change HasType S _ _ _ (.el (Tm.tsubst _ _)) at h1'; rw [Tm.dsubst1_tsubst] at h1'
        exact .el_cPathP ha' h0' h1'
    | _, _, _, _, _, _, .el_cGlue ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .el_cGlue (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, .el_lift ha, _, _, _ => fun hΔ hγ => .el_lift (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .glue_face hφ hT hB he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glue_face hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, .glue_cong hφ hT hB he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glue_cong hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, .sum_inj_l h, _, _, _ => fun hΔ hγ => .sum_inj_l (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sum_inj_r h, _, _, _ => fun hΔ hγ => .sum_inj_r (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pi_inj_dom h, _, _, _ => fun hΔ hγ => .pi_inj_dom (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pi_inj_cod h ha, _, _, _ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst, Ty.tsubst1_tsubst]; exact .pi_inj_cod (h.tsubst hΔ hγ) (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sigma_inj_dom h, _, _, _ => fun hΔ hγ => .sigma_inj_dom (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sigma_inj_cod h ha, _, _, _ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst, Ty.tsubst1_tsubst]; exact .sigma_inj_cod (h.tsubst hΔ hγ) (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pathP_inj_ty r h, _, _, _ => fun hΔ hγ => by
        rw [Ty.dsubst1_tsubst, Ty.dsubst1_tsubst]; exact .pathP_inj_ty r (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .u_pred_inj h, _, _, _ => fun hΔ hγ => .u_pred_inj (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .u_succ_cong h, _, _, _ => fun hΔ hγ => .u_succ_cong (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .list h, _, _, _ => fun hΔ hγ => .list (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cList ha, _, _, _ => fun hΔ hγ => .el_cList (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .list_inj h, _, _, _ => fun hΔ hγ => .list_inj (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cS1 l _, _, _, _ => fun hΔ _ => .el_cS1 l hΔ
    | _, _, _, _, _, _, .susp h, _, _, _ => fun hΔ hγ => .susp (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cSusp ha, _, _, _ => fun hΔ hγ => .el_cSusp (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .susp_inj h, _, _, _ => fun hΔ hγ => .susp_inj (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .trunc h, _, _, _ => fun hΔ hγ => .trunc (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cTrunc ha, _, _, _ => fun hΔ hγ => .el_cTrunc (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .trunc_inj h, _, _, _ => fun hΔ hγ => .trunc_inj (h.tsubst hΔ hγ)

  theorem TmEq.tsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEq S Φ Γ t u A → ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}, CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → TmEq S Φ Δ (t.tsubst γ) (u.tsubst γ) (A.tsubst γ)
    | _, _, _, _, _, _, _, .refl ht, _, _, γ => fun hΔ hγ => .refl (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .sym h', _, _, γ => fun hΔ hγ => .sym (h'.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .trans h1 h2, _, _, γ => fun hΔ hγ => .trans (h1.tsubst hΔ hγ) (h2.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .conv h' hAB, _, _, γ => fun hΔ hγ => .conv (h'.tsubst hΔ hγ) (hAB.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .absurd hbot ht hu, _, _, γ => fun hΔ hγ => .absurd hbot (ht.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .split hcov ht hu h1 h2, _, _, γ => fun hΔ hγ =>
        .split hcov (ht.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
          (h1.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (h2.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .const_delta _ hc, _, _, γ => fun hΔ hγ => by
        rw [Tm.closedShift_tsubst, Ty.closedShift_tsubst]
        exact .const_delta hΔ hc
    | _, _, _, _, _, _, _, .ann_beta hA ht, _, _, γ => fun hΔ hγ => .ann_beta (hA.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .unit_eta ht hu, _, _, γ => fun hΔ hγ => .unit_eta (ht.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have h0' := h0.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h1'
        exact .boolRec_true (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ))) h0' h1'
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have h0' := h0.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h1'
        exact .boolRec_false (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ))) h0' h1'
    | _, _, _, _, _, _, _, .natRec_zero hC hz hs, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hC')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hC')
        change HasType S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec_zero hC' hz' hs'
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht, _, _, γ => fun hΔ hγ => by
        rw [Tm.tsubst2_tsubst, Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hC')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hC')
        change HasType S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec_succ hC' hz' hs' (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .sumRec_inl (A := A0) (B := B0) hA hB hC hu hv ha, _, _, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A0 B0) (.sum hA' hB'))
        have hu' := hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inlSub_tsubst] at hu'
        have hv' := hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB'); rw [Ty.inrSub_tsubst] at hv'
        exact .sumRec_inl hA' hB' hC' hu' hv' (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .sumRec_inr (A := A0) (B := B0) hA hB hC hu hv hb, _, _, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A0 B0) (.sum hA' hB'))
        have hu' := hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inlSub_tsubst] at hu'
        have hv' := hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB'); rw [Ty.inrSub_tsubst] at hv'
        exact .sumRec_inr hA' hB' hC' hu' hv' (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .pi_beta hA ht hu, _, _, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        exact .pi_beta hA' (ht.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .pi_eta hA hf hg heta, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ hγ
        have h' := heta.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')
        simp only [Tm.tsubst, ← Tm.tshift_tsubst] at h'
        exact .pi_eta hA' (hf.tsubst hΔ hγ) (hg.tsubst hΔ hγ) h'
    | _, _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ hγ
        have hu' := hu.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hu'
        exact .sigma_fst_beta hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (ht.tsubst hΔ hγ) hu'
    | _, _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hu' := hu.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hu'
        exact .sigma_snd_beta hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (ht.tsubst hΔ hγ) hu'
    | _, _, _, _, _, _, _, .sigma_eta hp hq hfst hsnd, _, _, γ => fun hΔ hγ => by
        have hsnd' := hsnd.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hsnd'
        exact .sigma_eta (hp.tsubst hΔ hγ) (hq.tsubst hΔ hγ) (hfst.tsubst hΔ hγ) hsnd'
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 h1, _, _, γ => fun hΔ hγ => by
        rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst]
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have ht' := ht.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h1'
        exact .papp_plam r hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_zero hp, _, _, γ => fun hΔ hγ => by
        rw [Ty.dsubst1_tsubst]
        exact .papp_zero (hp.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .papp_one hp, _, _, γ => fun hΔ hγ => by
        rw [Ty.dsubst1_tsubst]
        exact .papp_one (hp.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .pathP_eta hp hq heta, _, _, γ => fun hΔ hγ => by
        have h' := heta.tsubst hΔ.dshift hγ.dshift
        simp only [Tm.tsubst, ← Tm.dshift_tsubst] at h'
        exact .pathP_eta (hp.tsubst hΔ hγ) (hq.tsubst hΔ hγ) h'
    | _, _, _, _, _, _, _, .split_l hφ hA ht hu hov, _, _, γ => fun hΔ hγ =>
        .split_l hφ (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hu.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hov.tsubst ((hΔ.faceCons _).faceCons _) ((hγ.faceCons _).faceCons _))
    | _, _, _, _, _, _, _, .split_r hψ hA ht hu hov, _, _, γ => fun hΔ hγ =>
        .split_r hψ (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hu.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hov.tsubst ((hΔ.faceCons _).faceCons _) ((hγ.faceCons _).faceCons _))
    | _, _, _, _, _, _, _, .com_refl hrr' hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_refl γ hrr' (hA.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_face γ hφ (hA.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_fhcom hd hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_fhcom γ hd (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hcap, _, _, γ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ.dshift hγ.dshift
        tsubst_mk_com_pi γ hA' (hB.tsubst (.snoc hΔ.dshift hA') (hγ.dshift.lift hΔ.dshift _ hA'))
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hcap, _, _, γ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ.dshift hγ.dshift
        tsubst_mk_com_sigma γ hA' (hB.tsubst (.snoc hΔ.dshift hA') (hγ.dshift.lift hΔ.dshift _ hA'))
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_pathP γ (hA.tsubst hΔ.dshift.dshift hγ.dshift.dshift)
          (ha0.tsubst hΔ.dshift hγ.dshift) (ha1.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_sum_inl γ (hA.tsubst hΔ.dshift hγ.dshift) (hB.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht0.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hb0.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hcap0.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_sum_inr γ (hA.tsubst hΔ.dshift hγ.dshift) (hB.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht0.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hb0.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hcap0.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .fhcom_refl hd hrr' hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_refl γ hd hrr' (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .fhcom_face hd hφ hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_face γ hd hφ (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .fhcom_true ht hb hteq hbeq, _, _, γ => fun hΔ hγ =>
        .fhcom_true (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hbeq.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .fhcom_false ht hb hteq hbeq, _, _, γ => fun hΔ hγ =>
        .fhcom_false (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hbeq.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .fhcom_zero ht hb hteq hbeq, _, _, γ => fun hΔ hγ =>
        .fhcom_zero (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hbeq.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, γ => fun hΔ hγ => by
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap'
        have hcap0' := hcap0.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap0'
        exact .fhcom_succ (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht0.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hb0.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ) hcap' hcap0'
    | _, _, _, _, _, _, _, .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_inl γ (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht0.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hb0.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hcap0.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_inr γ (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht0.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hb0.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hcap0.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        exact .emptyRec_cong (hC.tsubst (.snoc hΔ (.empty hΔ)) (hγ.lift hΔ .empty (.empty hΔ))) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .boolRec_cong hC ht h0 h1, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have h0' := h0.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h1'
        exact .boolRec_cong (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ))) (ht.tsubst hΔ hγ) h0' h1'
    | _, _, _, _, _, _, _, .succ_cong ht, _, _, γ => fun hΔ hγ => .succ_cong (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .natRec_cong hCwf hC hz hs ht, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hCwf' := hCwf.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hCwf')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hCwf')
        change TmEq S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec_cong hCwf' hC' hz' hs' (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .inl_cong hA hB ht, _, _, γ => fun hΔ hγ => .inl_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .inr_cong hA hB hu, _, _, γ => fun hΔ hγ => .inr_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .sumRec_cong (A := A0) (B := B0) hA hB hC hu hv ht, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A0 B0) (.sum hA' hB'))
        have hu' := hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inlSub_tsubst] at hu'
        have hv' := hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB'); rw [Ty.inrSub_tsubst] at hv'
        exact .sumRec_cong hA' hB' hC' hu' hv' (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .lam_cong hAwf hA ht, _, _, γ => fun hΔ hγ =>
        let hAwf' := hAwf.tsubst hΔ hγ
        .lam_cong hAwf' (hA.tsubst hΔ hγ) (ht.tsubst (.snoc hΔ hAwf') (hγ.lift hΔ _ hAwf'))
    | _, _, _, _, _, _, _, .app_cong hf hu, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        exact .app_cong (hf.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ hγ
        have hu' := hu.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hu'
        exact .pair_cong hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (ht.tsubst hΔ hγ) hu'
    | _, _, _, _, _, _, _, .fst_cong hp, _, _, γ => fun hΔ hγ => .fst_cong (hp.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .snd_cong hp, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        exact .snd_cong (hp.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have ht' := ht.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h1'
        exact .plam_cong hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_cong hp hrr', _, _, γ => fun hΔ hγ => by
        rw [Ty.dsubst1_tsubst]
        exact .papp_cong (hp.tsubst hΔ hγ) hrr'
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov, _, _, γ => fun hΔ hγ =>
        .split_cong hcov (hA.tsubst hΔ hγ) hφ hψ
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hu.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hov.tsubst ((hΔ.faceCons _).faceCons _) ((hγ.faceCons _).faceCons _))
    | _, _, _, _, _, _, _, .com_cong hA hr hr' hφ ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_cong γ (hA.tsubst hΔ.dshift hγ.dshift) hr hr' hφ
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .fhcom_cong hd1 hd2 hA hr hr' hφ ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_cong γ hd1 hd2 (hA.tsubst hΔ hγ) hr hr' hφ
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .ann_cong hA ht, _, _, γ => fun hΔ hγ => .ann_cong (hA.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_glue γ (hT.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hB.tsubst hΔ.dshift hγ.dshift)
          (he.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_u _ ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_u γ hΔ (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .lift_cEmpty l _, _, _, _ => fun hΔ _ => .lift_cEmpty l hΔ
    | _, _, _, _, _, _, _, .lift_cUnit l _, _, _, _ => fun hΔ _ => .lift_cUnit l hΔ
    | _, _, _, _, _, _, _, .lift_cBool l _, _, _, _ => fun hΔ _ => .lift_cBool l hΔ
    | _, _, _, _, _, _, _, .lift_cNat l _, _, _, _ => fun hΔ _ => .lift_cNat l hΔ
    | _, _, _, _, _, _, _, .lift_cU hjl _, _, _, _ => fun hΔ _ => .lift_cU hjl hΔ
    | _, _, _, _, _, _, _, .lift_cSum ha hb, _, _, _ => fun hΔ hγ => .lift_cSum (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .lift_cPi (a := a0) ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .lift_cPi ha' (hb.tsubst (.snoc hΔ (.el ha')) (hγ.lift hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, _, .lift_cSigma (a := a0) ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .lift_cSigma ha' (hb.tsubst (.snoc hΔ (.el ha')) (hγ.lift hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, _, .lift_cPathP ha h0 h1, _, _, _ => fun hΔ hγ => by
        have ha' := ha.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; change HasType S _ _ _ (.el (Tm.tsubst _ _)) at h0'; rw [Tm.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; change HasType S _ _ _ (.el (Tm.tsubst _ _)) at h1'; rw [Tm.dsubst1_tsubst] at h1'
        exact .lift_cPathP ha' h0' h1'
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .lift_cGlue (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .cGlue_face hφ (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht ha hbd, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glueTm_face hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (ha.tsubst hΔ hγ) (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .unglue_face hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he' (hg.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hbd, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .unglue_beta (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (ha.tsubst hΔ hγ) (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 hface hung, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glue_eta (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (hg1.tsubst hΔ hγ) (hg2.tsubst hΔ hγ) (hface.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hung.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cSum_cong ha hb, _, _, _ => fun hΔ hγ => .cSum_cong (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cPi_cong (a := a0) hawf ha hb, _, _, _ => fun hΔ hγ =>
        let hawf' := hawf.tsubst hΔ hγ
        .cPi_cong hawf' (ha.tsubst hΔ hγ) (hb.tsubst (.snoc hΔ (.el hawf')) (hγ.lift hΔ (.el a0) (.el hawf')))
    | _, _, _, _, _, _, _, .cSigma_cong (a := a0) hawf ha hb, _, _, _ => fun hΔ hγ =>
        let hawf' := hawf.tsubst hΔ hγ
        .cSigma_cong hawf' (ha.tsubst hΔ hγ) (hb.tsubst (.snoc hΔ (.el hawf')) (hγ.lift hΔ (.el a0) (.el hawf')))
    | _, _, _, _, _, _, _, .cPathP_cong ha h0 h1, _, _, _ => fun hΔ hγ => by
        have ha' := ha.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; change TmEq S _ _ _ _ (.el (Tm.tsubst _ _)) at h0'; rw [Tm.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; change TmEq S _ _ _ _ (.el (Tm.tsubst _ _)) at h1'; rw [Tm.dsubst1_tsubst] at h1'
        exact .cPathP_cong ha' h0' h1'
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .cGlue_cong hφ (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, _, .lift_cong ha, _, _, _ => fun hΔ hγ => .lift_cong (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hbd, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glueTm_cong hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (ha.tsubst hΔ hγ) (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .unglue_cong hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he' (hg.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, _, .listRec_nil (A := A0) (C := C0) hA hC hz hc, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hA's := hA'.tshift hΔ hA'
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hC' := hC.tsubst (.snoc hΔ (.list hA')) (hγ.lift hΔ (.list A0) (.list hA'))
        have hCm := hC'.tren hΔ2 (RenValid.listMotive Δ (A0.tsubst γ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hA').lift (.snoc hΔ hA') (.list A0.tshift) (by
            simpa only [Ty.tsubst, Ty.tshift_tsubst] using TyWf.list hA's)
          simpa only [TSub.lift2, Ty.tsubst, Ty.tshift_tsubst] using h
        have hγ3 : SubValid S Φ (.snoc (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TSub.lift3 γ) := by
          have h := hγ2.lift hΔ2 (C0.tren TRen.listMotive) (by
            simpa only [Ty.listMotive_tsubst] using hCm)
          simpa only [TSub.lift3, Ty.listMotive_tsubst] using h
        have hc' := hc.tsubst (.snoc hΔ2 hCm) hγ3; rw [Ty.listStep_tsubst] at hc'
        exact .listRec_nil hA' hC' hz' hc'
    | _, _, Φ, Γ, _, _, _, .listRec_cons (A := A0) (C := C0) hA hC hz hc hh ht, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst, Tm.tsubst3_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hA's := hA'.tshift hΔ hA'
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hC' := hC.tsubst (.snoc hΔ (.list hA')) (hγ.lift hΔ (.list A0) (.list hA'))
        have hCm := hC'.tren hΔ2 (RenValid.listMotive Δ (A0.tsubst γ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hA').lift (.snoc hΔ hA') (.list A0.tshift) (by
            simpa only [Ty.tsubst, Ty.tshift_tsubst] using TyWf.list hA's)
          simpa only [TSub.lift2, Ty.tsubst, Ty.tshift_tsubst] using h
        have hγ3 : SubValid S Φ (.snoc (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TSub.lift3 γ) := by
          have h := hγ2.lift hΔ2 (C0.tren TRen.listMotive) (by
            simpa only [Ty.listMotive_tsubst] using hCm)
          simpa only [TSub.lift3, Ty.listMotive_tsubst] using h
        have hc' := hc.tsubst (.snoc hΔ2 hCm) hγ3; rw [Ty.listStep_tsubst] at hc'
        exact .listRec_cons hA' hC' hz' hc' (hh.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .com_list_nil hA ht hteq hb hbeq, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_list_nil γ (hA.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_list_cons γ (hA.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hth.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (htt.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hbh.tsubst hΔ hγ) (hbt.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hcaph.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hcapt.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .fhcom_nil hA ht hteq hb hbeq, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_nil γ (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_cons γ (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hth.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (htt.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hbh.tsubst hΔ hγ) (hbt.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hcaph.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hcapt.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .lift_cList ha, _, _, _ => fun hΔ hγ => .lift_cList (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cons_cong hh ht, _, _, _ => fun hΔ hγ => .cons_cong (hh.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, _, .listRec_cong (A := A0) (C := C0) hA hCwf hC hz hc hxs, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hA's := hA'.tshift hΔ hA'
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hCwf' := hCwf.tsubst (.snoc hΔ (.list hA')) (hγ.lift hΔ (.list A0) (.list hA'))
        have hC' := hC.tsubst (.snoc hΔ (.list hA')) (hγ.lift hΔ (.list A0) (.list hA'))
        have hCm := hCwf'.tren hΔ2 (RenValid.listMotive Δ (A0.tsubst γ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hA').lift (.snoc hΔ hA') (.list A0.tshift) (by
            simpa only [Ty.tsubst, Ty.tshift_tsubst] using TyWf.list hA's)
          simpa only [TSub.lift2, Ty.tsubst, Ty.tshift_tsubst] using h
        have hγ3 : SubValid S Φ (.snoc (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TSub.lift3 γ) := by
          have h := hγ2.lift hΔ2 (C0.tren TRen.listMotive) (by
            simpa only [Ty.listMotive_tsubst] using hCm)
          simpa only [TSub.lift3, Ty.listMotive_tsubst] using h
        have hc' := hc.tsubst (.snoc hΔ2 hCm) hγ3; rw [Ty.listStep_tsubst] at hc'
        exact .listRec_cong hA' hCwf' hC' hz' hc' (hxs.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cList_cong ha, _, _, _ => fun hΔ hγ => .cList_cong (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .loop_zero _, _, _, _ => fun hΔ _ => .loop_zero hΔ
    | _, _, _, _, _, _, _, .loop_one _, _, _, _ => fun hΔ _ => .loop_one hΔ
    | _, _, _, _, _, _, _, .loop_cong _ hrr', _, _, _ => fun hΔ _ => .loop_cong hΔ hrr'
    | _, _, _, _, _, _, _, .s1Rec_base hC hb hl hl0 hl1, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hb' := hb.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hb'
        have hl' := hl.tsubst hΔ.dshift hγ.dshift
        rw [Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← Ty.dshift_tsubst] at hl'
        have hl0' := hl0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl0'
        have hl1' := hl1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl1'
        exact .s1Rec_base hC' hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_loop r hC hb hl hl0 hl1, _, _, γ => fun hΔ hγ => by
        rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hb' := hb.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hb'
        have hl' := hl.tsubst hΔ.dshift hγ.dshift
        rw [Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← Ty.dshift_tsubst] at hl'
        have hl0' := hl0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl0'
        have hl1' := hl1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl1'
        exact .s1Rec_loop r hC' hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_fhcom hC hb hl hl0 hl1 ht ha hcap, _, _, γ => fun hΔ hγ => by
        rw [s1RecFhcomReduct_tsubst, Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hb' := hb.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hb'
        have hl' := hl.tsubst hΔ.dshift hγ.dshift
        rw [Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← Ty.dshift_tsubst] at hl'
        have hl0' := hl0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl0'
        have hl1' := hl1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl1'
        have ht' := ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap'
        exact .s1Rec_fhcom hC' hb' hl' hl0' hl1' ht' (ha.tsubst hΔ hγ) hcap'
    | _, _, _, _, _, _, _, .lift_cS1 l _, _, _, _ => fun hΔ _ => .lift_cS1 l hΔ
    | _, _, _, _, _, _, _, .s1Rec_cong hCwf hC hb hl hl0 hl1 hx, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hCwf' := hCwf.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hC' := hC.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hb' := hb.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hb'
        have hl' := hl.tsubst hΔ.dshift hγ.dshift
        rw [Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← Ty.dshift_tsubst] at hl'
        have hl0_t := hl0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl0_t
        have hl1_t := hl1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl1_t
        exact .s1Rec_cong hCwf' hC' hb' hl' hl0_t hl1_t (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .merid_zero ha, _, _, _ => fun hΔ hγ => .merid_zero (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .merid_one ha, _, _, _ => fun hΔ hγ => .merid_one (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .merid_cong ha hrr', _, _, _ => fun hΔ hγ => .merid_cong (ha.tsubst hΔ hγ) hrr'
    | _, _, Φ, Γ, _, _, _, .suspRec_north (A := A0) hA hC hn hs hm hm0 hm1, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hn' := hn.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hn'
        have hs' := hs.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hs'
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hA'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hm' := hm.tsubst (.snoc hΔ.dshift hA'.dshift) hγA
        rw [Ty.suspMerid_tsubst] at hm'
        have hm0' := hm0.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0'
        have hm1' := hm1.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1'
        exact .suspRec_north hA' hC' hn' hs' hm' hm0' hm1'
    | _, _, Φ, Γ, _, _, _, .suspRec_south (A := A0) hA hC hn hs hm hm0 hm1, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hn' := hn.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hn'
        have hs' := hs.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hs'
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hA'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hm' := hm.tsubst (.snoc hΔ.dshift hA'.dshift) hγA
        rw [Ty.suspMerid_tsubst] at hm'
        have hm0' := hm0.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0'
        have hm1' := hm1.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1'
        exact .suspRec_south hA' hC' hn' hs' hm' hm0' hm1'
    | _, _, Φ, Γ, _, _, _, .suspRec_merid (A := A0) r hA hC hn hs hm hm0 hm1 ha, _, Δ, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Tm.dsubst1_tsubst, tsub_dshift_lift, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hn' := hn.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hn'
        have hs' := hs.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hs'
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hA'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hm' := hm.tsubst (.snoc hΔ.dshift hA'.dshift) hγA
        rw [Ty.suspMerid_tsubst] at hm'
        have hm0' := hm0.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0'
        have hm1' := hm1.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1'
        exact .suspRec_merid r hA' hC' hn' hs' hm' hm0' hm1' (ha.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, _, .suspRec_fhcom (A := A0) hA hC hn hs hm hm0 hm1 ht ha hcap, _, Δ, γ => fun hΔ hγ => by
        rw [suspRecFhcomReduct_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hn' := hn.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hn'
        have hs' := hs.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hs'
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hA'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hm' := hm.tsubst (.snoc hΔ.dshift hA'.dshift) hγA
        rw [Ty.suspMerid_tsubst] at hm'
        have hm0' := hm0.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0'
        have hm1' := hm1.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1'
        have ht' := ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        rw [Ty.tsubst, ← Ty.dshift_tsubst] at ht'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap'
        exact .suspRec_fhcom hA' hC' hn' hs' hm' hm0' hm1' ht' (ha.tsubst hΔ hγ) hcap'
    | _, _, Φ, Γ, _, _, _, .suspRec_cong (A := A0) hA hCwf hC hn hs hm hm0 hm1 hx, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hCwf' := hCwf.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hC' := hC.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hn' := hn.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hn'
        have hs' := hs.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hs'
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hA'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hm' := hm.tsubst (.snoc hΔ.dshift hA'.dshift) hγA
        rw [Ty.suspMerid_tsubst] at hm'
        have hm0' := hm0.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0'
        have hm1' := hm1.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1'
        exact .suspRec_cong hA' hCwf' hC' hn' hs' hm' hm0' hm1' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .coeSusp_refl hrr' hA hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        exact .coeSusp_refl hrr' (hA.tsubst hΔ.dshift hγ.dshift) hb'
    | _, _, _, _, _, _, _, .coeSusp_north hA, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        exact .coeSusp_north (hA.tsubst hΔ.dshift hγ.dshift)
    | _, _, _, _, _, _, _, .coeSusp_south hA, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        exact .coeSusp_south (hA.tsubst hΔ.dshift hγ.dshift)
    | _, _, _, _, _, _, _, .coeSusp_merid hA ha, _, _, γ => fun hΔ hγ => by
        simp only [Tm.tsubst, Tm.coe, Ty.tsubst, Ty.dsubst1_tsubst]
        have ha' := ha.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at ha'
        exact .coeSusp_merid (hA.tsubst hΔ.dshift hγ.dshift) ha'
    | _, _, _, _, _, _, _, .coeSusp_fhcom hA hv hc hcap, _, _, γ => fun hΔ hγ => by
        rw [coeSuspFhcomReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
        have hv' := hv.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        rw [Ty.tsubst, ← Ty.dshift_tsubst, Ty.dsubst1_tsubst] at hv'
        have hc' := hc.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hc'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .coeSusp_fhcom (hA.tsubst hΔ.dshift hγ.dshift) hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeSusp_cong hA hr hr' hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        exact .coeSusp_cong (hA.tsubst hΔ.dshift hγ.dshift) hr hr' hb'
    | _, _, _, _, _, _, _, .com_susp hA hu hb hcap, _, _, γ => fun hΔ hγ => by
        rw [comSuspReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
        have hu' := hu.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .com_susp (hA.tsubst hΔ.dshift hγ.dshift) hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cSusp ha, _, _, _ => fun hΔ hγ => .lift_cSusp (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cSusp_cong ha, _, _, _ => fun hΔ hγ => .cSusp_cong (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .inTrunc_cong ha, _, _, _ => fun hΔ hγ => .inTrunc_cong (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .squash_zero hx hy, _, _, _ => fun hΔ hγ =>
        .squash_zero (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .squash_one hx hy, _, _, _ => fun hΔ hγ =>
        .squash_one (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .squash_cong hx hy hrr', _, _, _ => fun hΔ hγ =>
        .squash_cong (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ) hrr'
    | _, _, _, _, _, _, _, .truncRec_inTrunc (A := A0) hA hC hf hsq ha, _, _, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.trunc hA')) (hγ.lift hΔ (.trunc A0) (.trunc hA'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inTruncSub_tsubst] at hf'
        have hsq' := hsq.tsubst hΔ hγ; rw [truncSqTy_tsubst] at hsq'
        exact .truncRec_inTrunc hA' hC' hf' hsq' (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .truncRec_squash (A := A0) r hA hC hf hsq hx hy, _, _, γ => fun hΔ hγ => by
        rw [truncRecSquashReduct_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.trunc hA')) (hγ.lift hΔ (.trunc A0) (.trunc hA'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inTruncSub_tsubst] at hf'
        have hsq' := hsq.tsubst hΔ hγ; rw [truncSqTy_tsubst] at hsq'
        exact .truncRec_squash r hA' hC' hf' hsq' (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .truncRec_fhcom (A := A0) hA hC hf hsq ht ha hcap, _, _, γ => fun hΔ hγ => by
        rw [truncRecFhcomReduct_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.trunc hA')) (hγ.lift hΔ (.trunc A0) (.trunc hA'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inTruncSub_tsubst] at hf'
        have hsq' := hsq.tsubst hΔ hγ; rw [truncSqTy_tsubst] at hsq'
        have ht' := ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        rw [Ty.tsubst, ← Ty.dshift_tsubst] at ht'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap'
        exact .truncRec_fhcom hA' hC' hf' hsq' ht' (ha.tsubst hΔ hγ) hcap'
    | _, _, _, _, _, _, _, .truncRec_cong (A := A0) hA hCwf hC hf hsq hx, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hCwf' := hCwf.tsubst (.snoc hΔ (.trunc hA')) (hγ.lift hΔ (.trunc A0) (.trunc hA'))
        have hC' := hC.tsubst (.snoc hΔ (.trunc hA')) (hγ.lift hΔ (.trunc A0) (.trunc hA'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inTruncSub_tsubst] at hf'
        have hsq' := hsq.tsubst hΔ hγ; rw [truncSqTy_tsubst] at hsq'
        exact .truncRec_cong hA' hCwf' hC' hf' hsq' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .coeTrunc_refl hrr' hA hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        exact .coeTrunc_refl hrr' (hA.tsubst hΔ.dshift hγ.dshift) hb'
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc hA ha, _, _, γ => fun hΔ hγ => by
        simp only [Tm.tsubst, Tm.coe, Ty.tsubst, Ty.dsubst1_tsubst]
        have ha' := ha.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at ha'
        exact .coeTrunc_inTrunc (hA.tsubst hΔ.dshift hγ.dshift) ha'
    | _, _, _, _, _, _, _, .coeTrunc_squash hA hx hy, _, _, γ => fun hΔ hγ => by
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
        have hx' := hx.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hx'
        have hy' := hy.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hy'
        exact .coeTrunc_squash (hA.tsubst hΔ.dshift hγ.dshift) hx' hy'
    | _, _, _, _, _, _, _, .coeTrunc_fhcom hA hv hc hcap, _, _, γ => fun hΔ hγ => by
        rw [coeTruncFhcomReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
        have hv' := hv.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        rw [Ty.tsubst, ← Ty.dshift_tsubst, Ty.dsubst1_tsubst] at hv'
        have hc' := hc.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hc'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .coeTrunc_fhcom (hA.tsubst hΔ.dshift hγ.dshift) hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeTrunc_cong hA hr hr' hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        exact .coeTrunc_cong (hA.tsubst hΔ.dshift hγ.dshift) hr hr' hb'
    | _, _, _, _, _, _, _, .com_trunc hA hu hb hcap, _, _, γ => fun hΔ hγ => by
        rw [comTruncReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
        have hu' := hu.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .com_trunc (hA.tsubst hΔ.dshift hγ.dshift) hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cTrunc ha, _, _, _ => fun hΔ hγ => .lift_cTrunc (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cTrunc_cong ha, _, _, _ => fun hΔ hγ => .cTrunc_cong (ha.tsubst hΔ hγ)
end

theorem TyWf.tsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hB : TyWf S Φ (.snoc Γ A) B) (hu : HasType S Φ Γ u A) :
    TyWf S Φ Γ (B.tsubst1 u) :=
  hB.tsubst hΓ (SubValid.single hΓ hu)

theorem HasType.tsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t : Tm d (n + 1)} {u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (ht : HasType S Φ (.snoc Γ A) t B) (hu : HasType S Φ Γ u A) :
    HasType S Φ Γ (t.tsubst1 u) (B.tsubst1 u) :=
  ht.tsubst hΓ (SubValid.single hΓ hu)

theorem HasType.tsubst2 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {C : Ty d (n + 2)} {t : Tm d (n + 2)} {u1 u0 : Tm d n}
    (hΓ : CtxWf S Φ Γ) (ht : HasType S Φ (.snoc (.snoc Γ A) B) t C)
    (h1 : HasType S Φ Γ u1 A) (h0 : HasType S Φ Γ u0 (B.tsubst1 u1)) :
    HasType S Φ Γ (t.tsubst2 u1 u0) (C.tsubst2 u1 u0) :=
  ht.tsubst hΓ (SubValid.pair2 hΓ h1 h0)

theorem HasType.tsubst3 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {C : Ty d (n + 2)} {D : Ty d (n + 3)}
    {t : Tm d (n + 3)} {u2 u1 u0 : Tm d n}
    (hΓ : CtxWf S Φ Γ) (ht : HasType S Φ (.snoc (.snoc (.snoc Γ A) B) C) t D)
    (h2 : HasType S Φ Γ u2 A) (h1 : HasType S Φ Γ u1 (B.tsubst1 u2))
    (h0 : HasType S Φ Γ u0 (C.tsubst2 u2 u1)) :
    HasType S Φ Γ (t.tsubst3 u2 u1 u0) (D.tsubst3 u2 u1 u0) :=
  ht.tsubst hΓ (SubValid.pair3 hΓ h2 h1 h0)

theorem TyEq.tsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B B' : Ty d (n + 1)} {u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hB : TyEq S Φ (.snoc Γ A) B B') (hu : HasType S Φ Γ u A) :
    TyEq S Φ Γ (B.tsubst1 u) (B'.tsubst1 u) :=
  hB.tsubst hΓ (SubValid.single hΓ hu)

theorem TmEq.tsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t t' : Tm d (n + 1)} {u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (ht : TmEq S Φ (.snoc Γ A) t t' B) (hu : HasType S Φ Γ u A) :
    TmEq S Φ Γ (t.tsubst1 u) (t'.tsubst1 u) (B.tsubst1 u) :=
  ht.tsubst hΓ (SubValid.single hΓ hu)

end Feijoa.Rules
