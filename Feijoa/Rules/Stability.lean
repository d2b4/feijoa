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
  theorem CtxWfFrag.sigWeaken {f3 : Bool} {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWfFrag f3 S Φ Γ → CtxWfFrag f3 S' Φ Γ
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .snoc hΓ hA => .snoc (hΓ.sigWeaken hS) (hA.sigWeaken hS)

  theorem TyWfFrag.sigWeaken {f3 : Bool} {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S' Φ Γ A
    | _, _, _, _, _, .empty hΓ => .empty (hΓ.sigWeaken hS)
    | _, _, _, _, _, .unit hΓ => .unit (hΓ.sigWeaken hS)
    | _, _, _, _, _, .bool hΓ => .bool (hΓ.sigWeaken hS)
    | _, _, _, _, _, .nat hΓ => .nat (hΓ.sigWeaken hS)
    | _, _, _, _, _, .sum hA hB => .sum (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, .pi hA hB => .pi (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, .sigma hA hB => .sigma (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, .pathP hA h0 h1 => .pathP (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, .u hf3 l hΓ => .u hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, .el hf3 ha => .el hf3 (ha.sigWeaken hS)
    | _, _, _, _, _, .glue hf3 hT hB he => .glue hf3 (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS)

  theorem HasTypeFrag.sigWeaken {f3 : Bool} {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasTypeFrag f3 S Φ Γ t A → HasTypeFrag f3 S' Φ Γ t A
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
    | _, _, _, _, _, _, .cEmpty hf3 l hΓ => .cEmpty hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .cUnit hf3 l hΓ => .cUnit hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .cBool hf3 l hΓ => .cBool hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .cNat hf3 l hΓ => .cNat hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .cU hf3 hjl hΓ => .cU hf3 hjl (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .cSum hf3 ha hb => .cSum hf3 (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .cPi hf3 ha hb => .cPi hf3 (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .cSigma hf3 ha hb => .cSigma hf3 (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .cPathP hf3 ha h0 h1 => .cPathP hf3 (ha.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .cGlue hf3 ht hb he => .cGlue hf3 (ht.sigWeaken hS) (hb.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, .lift hf3 ha => .lift hf3 (ha.sigWeaken hS)
    | _, _, _, _, _, _, .glueTm hf3 hT hB he ht ha hbd =>
        .glueTm hf3 (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (ht.sigWeaken hS) (ha.sigWeaken hS) (hbd.sigWeaken hS)
    | _, _, _, _, _, _, .unglue hf3 hT hB he hg =>
        .unglue hf3 (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (hg.sigWeaken hS)
    | _, _, _, _, _, _, .conv ht hAB => .conv (ht.sigWeaken hS) (hAB.sigWeaken hS)

  theorem TyEqFrag.sigWeaken {f3 : Bool} {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n},
        TyEqFrag f3 S Φ Γ A B → TyEqFrag f3 S' Φ Γ A B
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
    | _, _, _, _, _, _, .el_cong hf3 ha => .el_cong hf3 (ha.sigWeaken hS)
    | _, _, _, _, _, _, .el_cEmpty hf3 l hΓ => .el_cEmpty hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .el_cUnit hf3 l hΓ => .el_cUnit hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .el_cBool hf3 l hΓ => .el_cBool hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .el_cNat hf3 l hΓ => .el_cNat hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .el_cU hf3 hjl hΓ => .el_cU hf3 hjl (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, .el_cSum hf3 ha hb => .el_cSum hf3 (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .el_cPi hf3 ha hb => .el_cPi hf3 (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .el_cSigma hf3 ha hb => .el_cSigma hf3 (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .el_cPathP hf3 ha h0 h1 => .el_cPathP hf3 (ha.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .el_cGlue hf3 ht hb he => .el_cGlue hf3 (ht.sigWeaken hS) (hb.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, .el_lift hf3 ha => .el_lift hf3 (ha.sigWeaken hS)
    | _, _, _, _, _, _, .glue_face hf3 hφ hT hB he =>
        .glue_face hf3 hφ (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, .glue_cong hf3 hφ hT hB he =>
        .glue_cong hf3 hφ (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, .sum_inj_l hf3 h => .sum_inj_l hf3 (h.sigWeaken hS)
    | _, _, _, _, _, _, .sum_inj_r hf3 h => .sum_inj_r hf3 (h.sigWeaken hS)
    | _, _, _, _, _, _, .pi_inj_dom hf3 h => .pi_inj_dom hf3 (h.sigWeaken hS)
    | _, _, _, _, _, _, .pi_inj_cod hf3 h ha => .pi_inj_cod hf3 (h.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, .sigma_inj_dom hf3 h => .sigma_inj_dom hf3 (h.sigWeaken hS)
    | _, _, _, _, _, _, .sigma_inj_cod hf3 h ha => .sigma_inj_cod hf3 (h.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, .pathP_inj_ty hf3 r h => .pathP_inj_ty hf3 r (h.sigWeaken hS)
    | _, _, _, _, _, _, .u_pred_inj hf3 h => .u_pred_inj hf3 (h.sigWeaken hS)
    | _, _, _, _, _, _, .u_succ_cong hf3 h => .u_succ_cong hf3 (h.sigWeaken hS)

  theorem TmEqFrag.sigWeaken {f3 : Bool} {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
        TmEqFrag f3 S Φ Γ t u A → TmEqFrag f3 S' Φ Γ t u A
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
    | _, _, _, _, _, _, _, .emptyRec_fhcom hC ht hb hcap =>
        .emptyRec_fhcom (hC.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .boolRec_fhcom hC ht hb hcap h0 h1 =>
        .boolRec_fhcom (hC.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
          (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .natRec_fhcom hC hz hs ht hb hcap =>
        .natRec_fhcom (hC.sigWeaken hS) (hz.sigWeaken hS) (hs.sigWeaken hS)
          (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .sumRec_fhcom hA hB hC hu hv ht hb hcap =>
        .sumRec_fhcom (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hu.sigWeaken hS) (hv.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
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
    | _, _, _, _, _, _, _, .com_glue hf3 hT hB he ht hb hcap =>
        .com_glue hf3 (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .com_u hf3 hΓ ht hb hcap =>
        .com_u hf3 (hΓ.sigWeaken hS) (ht.sigWeaken hS) (hb.sigWeaken hS) (hcap.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cEmpty hf3 l hΓ => .lift_cEmpty hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cUnit hf3 l hΓ => .lift_cUnit hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cBool hf3 l hΓ => .lift_cBool hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cNat hf3 l hΓ => .lift_cNat hf3 l (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cU hf3 hjl hΓ => .lift_cU hf3 hjl (hΓ.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cSum hf3 ha hb => .lift_cSum hf3 (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cPi hf3 ha hb => .lift_cPi hf3 (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cSigma hf3 ha hb => .lift_cSigma hf3 (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cPathP hf3 ha h0 h1 => .lift_cPathP hf3 (ha.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cGlue hf3 ht hb he => .lift_cGlue hf3 (ht.sigWeaken hS) (hb.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, _, .cGlue_face hf3 hφ ht hb he =>
        .cGlue_face hf3 hφ (ht.sigWeaken hS) (hb.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, _, .glueTm_face hf3 hφ hT hB he ht ha hbd =>
        .glueTm_face hf3 hφ (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (ht.sigWeaken hS) (ha.sigWeaken hS) (hbd.sigWeaken hS)
    | _, _, _, _, _, _, _, .unglue_face hf3 hφ hT hB he hg =>
        .unglue_face hf3 hφ (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (hg.sigWeaken hS)
    | _, _, _, _, _, _, _, .unglue_beta hf3 hT hB he ht ha hbd =>
        .unglue_beta hf3 (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (ht.sigWeaken hS) (ha.sigWeaken hS) (hbd.sigWeaken hS)
    | _, _, _, _, _, _, _, .glue_eta hf3 hT hB he hg1 hg2 hface hung =>
        .glue_eta hf3 (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (hg1.sigWeaken hS) (hg2.sigWeaken hS) (hface.sigWeaken hS) (hung.sigWeaken hS)
    | _, _, _, _, _, _, _, .cSum_cong hf3 ha hb => .cSum_cong hf3 (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .cPi_cong hf3 hawf ha hb => .cPi_cong hf3 (hawf.sigWeaken hS) (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .cSigma_cong hf3 hawf ha hb => .cSigma_cong hf3 (hawf.sigWeaken hS) (ha.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, _, .cPathP_cong hf3 ha h0 h1 => .cPathP_cong hf3 (ha.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, _, .cGlue_cong hf3 hφ ht hb he => .cGlue_cong hf3 hφ (ht.sigWeaken hS) (hb.sigWeaken hS) (he.sigWeaken hS)
    | _, _, _, _, _, _, _, .lift_cong hf3 ha => .lift_cong hf3 (ha.sigWeaken hS)
    | _, _, _, _, _, _, _, .glueTm_cong hf3 hφ hT hB he ht ha hbd =>
        .glueTm_cong hf3 hφ (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (ht.sigWeaken hS) (ha.sigWeaken hS) (hbd.sigWeaken hS)
    | _, _, _, _, _, _, _, .unglue_cong hf3 hφ hT hB he hg =>
        .unglue_cong hf3 hφ (hT.sigWeaken hS) (hB.sigWeaken hS) (he.sigWeaken hS) (hg.sigWeaken hS)
end

/-! ## 2. `SigWf` Declaration Lookup Lemmas -/

theorem SigWfFrag.lookup_tyWf {f3 : Bool} : ∀ {S : Sig} {c : DeclId} {decl : Decl},
    SigWfFrag f3 S → S.lookup c = some decl → TyWfFrag f3 S [] .nil decl.ty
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

theorem SigWfFrag.lookup_def_hasType {f3 : Bool} : ∀ {S : Sig} {c : DeclId} {A : Ty 0 0} {body : Tm 0 0},
    SigWfFrag f3 S → S.lookup c = some ⟨A, .defDecl body⟩ → HasTypeFrag f3 S [] .nil body A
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
  theorem CtxWfFrag.faceCut {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWfFrag f3 S Φ Γ → ∀ {Ψ : FaceCtx d}, FaceEntails Ψ Φ → CtxWfFrag f3 S Ψ Γ
    | _, _, _, _, .nil, _, _ => .nil
    | _, _, _, _, .snoc hΓ hA, _, hΨ => .snoc (hΓ.faceCut hΨ) (hA.faceCut hΨ)

  theorem TyWfFrag.faceCut {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWfFrag f3 S Φ Γ A → ∀ {Ψ : FaceCtx d}, FaceEntails Ψ Φ → TyWfFrag f3 S Ψ Γ A
    | _, _, _, _, _, .empty hΓ, _, hΨ => .empty (hΓ.faceCut hΨ)
    | _, _, _, _, _, .unit hΓ, _, hΨ => .unit (hΓ.faceCut hΨ)
    | _, _, _, _, _, .bool hΓ, _, hΨ => .bool (hΓ.faceCut hΨ)
    | _, _, _, _, _, .nat hΓ, _, hΨ => .nat (hΓ.faceCut hΨ)
    | _, _, _, _, _, .sum hA hB, _, hΨ => .sum (hA.faceCut hΨ) (hB.faceCut hΨ)
    | _, _, _, _, _, .pi hA hB, _, hΨ => .pi (hA.faceCut hΨ) (hB.faceCut hΨ)
    | _, _, _, _, _, .sigma hA hB, _, hΨ => .sigma (hA.faceCut hΨ) (hB.faceCut hΨ)
    | _, _, _, _, _, .pathP hA h0 h1, _, hΨ => .pathP (hA.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, .u hf3 l hΓ, _, hΨ => .u hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, .el hf3 ha, _, hΨ => .el hf3 (ha.faceCut hΨ)
    | _, _, _, _, _, .glue hf3 hT hB he, _, hΨ => .glue hf3 (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons)

  theorem HasTypeFrag.faceCut {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasTypeFrag f3 S Φ Γ t A → ∀ {Ψ : FaceCtx d}, FaceEntails Ψ Φ → HasTypeFrag f3 S Ψ Γ t A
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
    | _, _, _, _, _, _, .cEmpty hf3 l hΓ, _, hΨ => .cEmpty hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .cUnit hf3 l hΓ, _, hΨ => .cUnit hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .cBool hf3 l hΓ, _, hΨ => .cBool hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .cNat hf3 l hΓ, _, hΨ => .cNat hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .cU hf3 hjl hΓ, _, hΨ => .cU hf3 hjl (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .cSum hf3 ha hb, _, hΨ => .cSum hf3 (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .cPi hf3 ha hb, _, hΨ => .cPi hf3 (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .cSigma hf3 ha hb, _, hΨ => .cSigma hf3 (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .cPathP hf3 ha h0 h1, _, hΨ => .cPathP hf3 (ha.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, .cGlue hf3 ht hb he, _, hΨ => .cGlue hf3 (ht.faceCut hΨ.cons) (hb.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, .lift hf3 ha, _, hΨ => .lift hf3 (ha.faceCut hΨ)
    | _, _, _, _, _, _, .glueTm hf3 hT hB he ht ha hbd, _, hΨ =>
        .glueTm hf3 (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (ht.faceCut hΨ.cons) (ha.faceCut hΨ) (hbd.faceCut hΨ.cons)
    | _, _, _, _, _, _, .unglue hf3 hT hB he hg, _, hΨ =>
        .unglue hf3 (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (hg.faceCut hΨ)
    | _, _, _, _, _, _, .conv ht hAB, _, hΨ => .conv (ht.faceCut hΨ) (hAB.faceCut hΨ)

  theorem TyEqFrag.faceCut {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEqFrag f3 S Φ Γ A B → ∀ {Ψ : FaceCtx d}, FaceEntails Ψ Φ → TyEqFrag f3 S Ψ Γ A B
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
    | _, _, _, _, _, _, .el_cong hf3 ha, _, hΨ => .el_cong hf3 (ha.faceCut hΨ)
    | _, _, _, _, _, _, .el_cEmpty hf3 l hΓ, _, hΨ => .el_cEmpty hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .el_cUnit hf3 l hΓ, _, hΨ => .el_cUnit hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .el_cBool hf3 l hΓ, _, hΨ => .el_cBool hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .el_cNat hf3 l hΓ, _, hΨ => .el_cNat hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .el_cU hf3 hjl hΓ, _, hΨ => .el_cU hf3 hjl (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, .el_cSum hf3 ha hb, _, hΨ => .el_cSum hf3 (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .el_cPi hf3 ha hb, _, hΨ => .el_cPi hf3 (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .el_cSigma hf3 ha hb, _, hΨ => .el_cSigma hf3 (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, .el_cPathP hf3 ha h0 h1, _, hΨ => .el_cPathP hf3 (ha.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, .el_cGlue hf3 ht hb he, _, hΨ => .el_cGlue hf3 (ht.faceCut hΨ.cons) (hb.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, .el_lift hf3 ha, _, hΨ => .el_lift hf3 (ha.faceCut hΨ)
    | _, _, _, _, _, _, .glue_face hf3 hφ hT hB he, _, hΨ =>
        .glue_face hf3 (hφ.cut_all hΨ) (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, .glue_cong hf3 hφ hT hB he, _, hΨ =>
        .glue_cong hf3 (hφ.cut_all hΨ) (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, .sum_inj_l hf3 h, _, hΨ => .sum_inj_l hf3 (h.faceCut hΨ)
    | _, _, _, _, _, _, .sum_inj_r hf3 h, _, hΨ => .sum_inj_r hf3 (h.faceCut hΨ)
    | _, _, _, _, _, _, .pi_inj_dom hf3 h, _, hΨ => .pi_inj_dom hf3 (h.faceCut hΨ)
    | _, _, _, _, _, _, .pi_inj_cod hf3 h ha, _, hΨ => .pi_inj_cod hf3 (h.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, .sigma_inj_dom hf3 h, _, hΨ => .sigma_inj_dom hf3 (h.faceCut hΨ)
    | _, _, _, _, _, _, .sigma_inj_cod hf3 h ha, _, hΨ => .sigma_inj_cod hf3 (h.faceCut hΨ) (ha.faceCut hΨ)
    | _, _, _, _, _, _, .pathP_inj_ty hf3 r h, _, hΨ => .pathP_inj_ty hf3 r (h.faceCut hΨ)
    | _, _, _, _, _, _, .u_pred_inj hf3 h, _, hΨ => .u_pred_inj hf3 (h.faceCut hΨ)
    | _, _, _, _, _, _, .u_succ_cong hf3 h, _, hΨ => .u_succ_cong hf3 (h.faceCut hΨ)

  theorem TmEqFrag.faceCut {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEqFrag f3 S Φ Γ t u A → ∀ {Ψ : FaceCtx d}, FaceEntails Ψ Φ → TmEqFrag f3 S Ψ Γ t u A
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
    | _, _, _, _, _, _, _, .emptyRec_fhcom hC ht hb hcap, _, hΨ =>
        .emptyRec_fhcom (hC.faceCut hΨ) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .boolRec_fhcom hC ht hb hcap h0 h1, _, hΨ =>
        .boolRec_fhcom (hC.faceCut hΨ) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
          (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .natRec_fhcom hC hz hs ht hb hcap, _, hΨ =>
        .natRec_fhcom (hC.faceCut hΨ) (hz.faceCut hΨ) (hs.faceCut hΨ)
          (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .sumRec_fhcom hA hB hC hu hv ht hb hcap, _, hΨ =>
        .sumRec_fhcom (hA.faceCut hΨ) (hB.faceCut hΨ) (hC.faceCut hΨ)
          (hu.faceCut hΨ) (hv.faceCut hΨ) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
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
    | _, _, _, _, _, _, _, .com_glue hf3 hT hB he ht hb hcap, _, hΨ =>
        .com_glue hf3 (hT.faceCut hΨ.lift.cons) (hB.faceCut hΨ.lift) (he.faceCut hΨ.lift.cons)
          (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .com_u hf3 hΓ ht hb hcap, _, hΨ =>
        .com_u hf3 (hΓ.faceCut hΨ) (ht.faceCut hΨ.lift.cons) (hb.faceCut hΨ) (hcap.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .lift_cEmpty hf3 l hΓ, _, hΨ => .lift_cEmpty hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cUnit hf3 l hΓ, _, hΨ => .lift_cUnit hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cBool hf3 l hΓ, _, hΨ => .lift_cBool hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cNat hf3 l hΓ, _, hΨ => .lift_cNat hf3 l (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cU hf3 hjl hΓ, _, hΨ => .lift_cU hf3 hjl (hΓ.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cSum hf3 ha hb, _, hΨ => .lift_cSum hf3 (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cPi hf3 ha hb, _, hΨ => .lift_cPi hf3 (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cSigma hf3 ha hb, _, hΨ => .lift_cSigma hf3 (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cPathP hf3 ha h0 h1, _, hΨ => .lift_cPathP hf3 (ha.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .lift_cGlue hf3 ht hb he, _, hΨ => .lift_cGlue hf3 (ht.faceCut hΨ.cons) (hb.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .cGlue_face hf3 hφ ht hb he, _, hΨ =>
        .cGlue_face hf3 (hφ.cut_all hΨ) (ht.faceCut hΨ.cons) (hb.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .glueTm_face hf3 hφ hT hB he ht ha hbd, _, hΨ =>
        .glueTm_face hf3 (hφ.cut_all hΨ) (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (ht.faceCut hΨ.cons) (ha.faceCut hΨ) (hbd.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .unglue_face hf3 hφ hT hB he hg, _, hΨ =>
        .unglue_face hf3 (hφ.cut_all hΨ) (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (hg.faceCut hΨ)
    | _, _, _, _, _, _, _, .unglue_beta hf3 hT hB he ht ha hbd, _, hΨ =>
        .unglue_beta hf3 (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (ht.faceCut hΨ.cons) (ha.faceCut hΨ) (hbd.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .glue_eta hf3 hT hB he hg1 hg2 hface hung, _, hΨ =>
        .glue_eta hf3 (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (hg1.faceCut hΨ) (hg2.faceCut hΨ) (hface.faceCut hΨ.cons) (hung.faceCut hΨ)
    | _, _, _, _, _, _, _, .cSum_cong hf3 ha hb, _, hΨ => .cSum_cong hf3 (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .cPi_cong hf3 hawf ha hb, _, hΨ => .cPi_cong hf3 (hawf.faceCut hΨ) (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .cSigma_cong hf3 hawf ha hb, _, hΨ => .cSigma_cong hf3 (hawf.faceCut hΨ) (ha.faceCut hΨ) (hb.faceCut hΨ)
    | _, _, _, _, _, _, _, .cPathP_cong hf3 ha h0 h1, _, hΨ => .cPathP_cong hf3 (ha.faceCut hΨ.lift) (h0.faceCut hΨ) (h1.faceCut hΨ)
    | _, _, _, _, _, _, _, .cGlue_cong hf3 hφ ht hb he, _, hΨ => .cGlue_cong hf3 (hφ.cut_all hΨ) (ht.faceCut hΨ.cons) (hb.faceCut hΨ) (he.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .lift_cong hf3 ha, _, hΨ => .lift_cong hf3 (ha.faceCut hΨ)
    | _, _, _, _, _, _, _, .glueTm_cong hf3 hφ hT hB he ht ha hbd, _, hΨ =>
        .glueTm_cong hf3 (hφ.cut_all hΨ) (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (ht.faceCut hΨ.cons) (ha.faceCut hΨ) (hbd.faceCut hΨ.cons)
    | _, _, _, _, _, _, _, .unglue_cong hf3 hφ hT hB he hg, _, hΨ =>
        .unglue_cong hf3 (hφ.cut_all hΨ) (hT.faceCut hΨ.cons) (hB.faceCut hΨ) (he.faceCut hΨ.cons) (hg.faceCut hΨ)
end

theorem CtxWfFrag.faceCons {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (φ : Cof d)
    (h : CtxWfFrag f3 S Φ Γ) : CtxWfFrag f3 S (φ :: Φ) Γ := h.faceCut (FaceEntails.tail Φ φ)

theorem TyWfFrag.faceCons {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} (φ : Cof d)
    (h : TyWfFrag f3 S Φ Γ A) : TyWfFrag f3 S (φ :: Φ) Γ A := h.faceCut (FaceEntails.tail Φ φ)

theorem HasTypeFrag.faceCons {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (φ : Cof d) (h : HasTypeFrag f3 S Φ Γ t A) : HasTypeFrag f3 S (φ :: Φ) Γ t A := h.faceCut (FaceEntails.tail Φ φ)

theorem TyEqFrag.faceCons {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} (φ : Cof d)
    (h : TyEqFrag f3 S Φ Γ A B) : TyEqFrag f3 S (φ :: Φ) Γ A B := h.faceCut (FaceEntails.tail Φ φ)

theorem TmEqFrag.faceCons {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (φ : Cof d) (h : TmEqFrag f3 S Φ Γ t u A) : TmEqFrag f3 S (φ :: Φ) Γ t u A := h.faceCut (FaceEntails.tail Φ φ)

theorem CtxWfFrag.faceWeaken {f3 : Bool} {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n}
    (h : CtxWfFrag f3 S Φ Γ) (hsub : ∀ φ ∈ Φ, φ ∈ Ψ) : CtxWfFrag f3 S Ψ Γ :=
  h.faceCut (fun _ hx => .hyp (hsub _ hx))

theorem TyWfFrag.faceWeaken {f3 : Bool} {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (h : TyWfFrag f3 S Φ Γ A) (hsub : ∀ φ ∈ Φ, φ ∈ Ψ) : TyWfFrag f3 S Ψ Γ A :=
  h.faceCut (fun _ hx => .hyp (hsub _ hx))

theorem HasTypeFrag.faceWeaken {f3 : Bool} {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (h : HasTypeFrag f3 S Φ Γ t A) (hsub : ∀ φ ∈ Φ, φ ∈ Ψ) : HasTypeFrag f3 S Ψ Γ t A :=
  h.faceCut (fun _ hx => .hyp (hsub _ hx))

theorem TyEqFrag.faceWeaken {f3 : Bool} {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEqFrag f3 S Φ Γ A B) (hsub : ∀ φ ∈ Φ, φ ∈ Ψ) : TyEqFrag f3 S Ψ Γ A B :=
  h.faceCut (fun _ hx => .hyp (hsub _ hx))

theorem TmEqFrag.faceWeaken {f3 : Bool} {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (h : TmEqFrag f3 S Φ Γ t u A) (hsub : ∀ φ ∈ Φ, φ ∈ Ψ) : TmEqFrag f3 S Ψ Γ t u A :=
  h.faceCut (fun _ hx => .hyp (hsub _ hx))

/-! ## 4. Dimension Substitution Stability (`dsubst`, Including Diagonals) -/

private theorem dsubst_mk_pathP_ty {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 : Tm d n}
    (hA : TyWfFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (h0 : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (a0.dsubst σ) ((A.dsubst1 .zero).dsubst σ))
    (h1 : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (a1.dsubst σ) ((A.dsubst1 .one).dsubst σ)) :
    TyWfFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) ((Ty.pathP A a0 a1).dsubst σ) := by
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [Ty.dsubst1_dsubst] at h0 h1
  exact .pathP hA h0 h1

private theorem dsubst_mk_com {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((A.dsubst1 r).dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((A.dsubst1 r).dsubst σ)) :
    HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com A r r' φ t b).dsubst σ) ((A.dsubst1 r').dsubst σ) := by
  rw [Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Ty.dsubst1_dsubst] at hb
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com hA ht hb hcap

private theorem dsubst_mk_fhcom {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true)
    (hA : TyWfFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) (A.dshift.dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (A.dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (A.dsubst σ)) :
    HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.fhcom A r r' φ t b).dsubst σ) (A.dsubst σ) := by
  have hd' : (A.dsubst σ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_dsubst]; exact hd
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  exact .fhcom hd' hA ht hb hcap

private theorem dsubst_mk_com_pi {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hB : TyWfFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) ((Ctx.snoc Γ.dshift A).dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.pi A B).dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.pi A B) r r' φ t b).dsubst σ)
      ((comPiReduct A B r r' φ t b).dsubst σ) ((Ty.pi (A.dsubst1 r') (B.dsubst1 r')).dsubst σ) := by
  rw [comPiReduct_dsubst]
  simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  simp only [Ctx.dsubst, FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb
  simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_pi hA hB ht hb hcap

private theorem dsubst_mk_com_sigma {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hB : TyWfFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) ((Ctx.snoc Γ.dshift A).dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sigma A B).dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.sigma A B) r r' φ t b).dsubst σ)
      ((comSigmaReduct A B r r' φ t b).dsubst σ) ((Ty.sigma (A.dsubst1 r') (B.dsubst1 r')).dsubst σ) := by
  rw [comSigmaReduct_dsubst]
  simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  simp only [Ctx.dsubst, FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb
  simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_sigma hA hB ht hb hcap

private theorem dsubst_mk_com_pathP {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S (Φ.dshift.dshift.dsubst (DSub.lift (DSub.lift σ))) (Γ.dshift.dshift.dsubst (DSub.lift (DSub.lift σ))) (A.dsubst (DSub.lift (DSub.lift σ))))
    (ha0 : HasTypeFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (a0.dsubst (DSub.lift σ)) ((A.dsubst1 .zero).dsubst (DSub.lift σ)))
    (ha1 : HasTypeFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (a1.dsubst (DSub.lift σ)) ((A.dsubst1 .one).dsubst (DSub.lift σ)))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.pathP A a0 a1).dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (((Ty.pathP A a0 a1).dsubst1 r).dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (((Ty.pathP A a0 a1).dsubst1 r).dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.pathP A a0 a1) r r' φ t b).dsubst σ)
      ((comPathPReduct A a0 a1 r r' φ t b).dsubst σ) (((Ty.pathP A a0 a1).dsubst1 r').dsubst σ) := by
  rw [comPathPReduct_dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, FaceCtx.dshift_dsubst, ctx_dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst1_dsubst] at ha0 ha1
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Ty.dsubst1_dsubst] at hb
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_pathP hA ha0 ha1 ht hb hcap

private theorem dsubst_mk_com_sum_inl {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWfFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hB : TyWfFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dsubst (DSub.lift σ)))
    (ht0 : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t0.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hteq : TmEqFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Tm.inl t0).dsubst (DSub.lift σ)) ((Ty.sum A B).dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hb0 : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b0.dsubst σ) ((A.dsubst1 r).dsubst σ))
    (hbeq : TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Tm.inl b0).dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap0 : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t0.dsubst1 r).dsubst σ) (b0.dsubst σ) ((A.dsubst1 r).dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.sum A B) r r' φ t b).dsubst σ)
      ((Tm.inl (.com A r r' φ t0 b0)).dsubst σ) ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA hB
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht ht0 hteq
  simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb hbeq
  rw [Ty.dsubst1_dsubst] at hb0
  simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap0
  exact .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem dsubst_mk_com_sum_inr {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWfFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hB : TyWfFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dsubst (DSub.lift σ)))
    (ht0 : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t0.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (hteq : TmEqFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Tm.inr t0).dsubst (DSub.lift σ)) ((Ty.sum A B).dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hb0 : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b0.dsubst σ) ((B.dsubst1 r).dsubst σ))
    (hbeq : TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Tm.inr b0).dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap0 : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t0.dsubst1 r).dsubst σ) (b0.dsubst σ) ((B.dsubst1 r).dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.sum A B) r r' φ t b).dsubst σ)
      ((Tm.inr (.com B r r' φ t0 b0)).dsubst σ) ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA hB
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht ht0 hteq
  simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb hbeq
  rw [Ty.dsubst1_dsubst] at hb0
  simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap0
  exact .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem dsubst_mk_fhcom_inl {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWfFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (hB : TyWfFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (B.dsubst σ))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (ht0 : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t0.dsubst (DSub.lift σ)) (A.dshift.dsubst (DSub.lift σ)))
    (hteq : TmEqFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Tm.inl t0).dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hb0 : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b0.dsubst σ) (A.dsubst σ))
    (hbeq : TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Tm.inl b0).dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap0 : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t0.dsubst1 r).dsubst σ) (b0.dsubst σ) (A.dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.fhcom (.sum A B) r r' φ t b).dsubst σ)
      ((Tm.inl (.com A.dshift r r' φ t0 b0)).dsubst σ) ((Ty.sum A B).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, ← Ty.dshift_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht ht0 hteq
  rw [Tm.dsubst1_dsubst] at hcap hcap0
  exact .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem dsubst_mk_fhcom_inr {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWfFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (hB : TyWfFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (B.dsubst σ))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (ht0 : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t0.dsubst (DSub.lift σ)) (B.dshift.dsubst (DSub.lift σ)))
    (hteq : TmEqFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Tm.inr t0).dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hb0 : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b0.dsubst σ) (B.dsubst σ))
    (hbeq : TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Tm.inr b0).dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap0 : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t0.dsubst1 r).dsubst σ) (b0.dsubst σ) (B.dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.fhcom (.sum A B) r r' φ t b).dsubst σ)
      ((Tm.inr (.com B.dshift r r' φ t0 b0)).dsubst σ) ((Ty.sum A B).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, ← Ty.dshift_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht ht0 hteq
  rw [Tm.dsubst1_dsubst] at hcap hcap0
  exact .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem dsubst_mk_sumRec_fhcom {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {C : Ty d (n + 1)} {u v : Tm d (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (hB : TyWfFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (B.dsubst σ))
    (hC : TyWfFrag f3 S (Φ.dsubst σ) ((Ctx.snoc Γ (.sum A B)).dsubst σ) (C.dsubst σ))
    (hu : HasTypeFrag f3 S (Φ.dsubst σ) ((Ctx.snoc Γ A).dsubst σ) (u.dsubst σ) ((C.tsubst TSub.inlSub).dsubst σ))
    (hv : HasTypeFrag f3 S (Φ.dsubst σ) ((Ctx.snoc Γ B).dsubst σ) (v.dsubst σ) ((C.tsubst TSub.inrSub).dsubst σ))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.sumRec C u v (.fhcom (.sum A B) r r' φ t b)).dsubst σ)
      ((Tm.com (C.dshift.tsubst1 (fhcomFill (.sum A B) r φ t b)) r r' φ
        (.sumRec C.dshift u.dshift v.dshift t) (.sumRec C u v b)).dsubst σ)
      ((C.tsubst1 (.fhcom (.sum A B) r r' φ t b)).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst, ← Tm.dshift_dsubst, fhcomFill_dsubst]
  rw [Ty.inlSub_dsubst] at hu
  rw [Ty.inrSub_dsubst] at hv
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  exact .sumRec_fhcom hA hB hC hu hv ht hb hcap

private theorem dsubst_mk_boolRec_fhcom {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b u0 u1 : Tm d n}
    (hC : TyWfFrag f3 S (Φ.dsubst σ) ((Ctx.snoc Γ .bool).dsubst σ) (C.dsubst σ))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) (Ty.bool.dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (Ty.bool.dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (Ty.bool.dsubst σ))
    (h0 : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (u0.dsubst σ) ((C.tsubst1 .true).dsubst σ))
    (h1 : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (u1.dsubst σ) ((C.tsubst1 .false).dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.boolRec C (.fhcom .bool r r' φ t b) u0 u1).dsubst σ)
      ((Tm.com (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) r r' φ
        (.boolRec C.dshift t u0.dshift u1.dshift) (.boolRec C b u0 u1)).dsubst σ)
      ((C.tsubst1 (.fhcom .bool r r' φ t b)).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst, ← Tm.dshift_dsubst, fhcomFill_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  rw [Ty.tsubst1_dsubst] at h0 h1
  exact .boolRec_fhcom hC ht hb hcap h0 h1

private theorem dsubst_mk_natRec_fhcom {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hC : TyWfFrag f3 S (Φ.dsubst σ) ((Ctx.snoc Γ .nat).dsubst σ) (C.dsubst σ))
    (hz : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (z.dsubst σ) ((C.tsubst1 .zero).dsubst σ))
    (hs : HasTypeFrag f3 S (Φ.dsubst σ) ((Ctx.snoc (.snoc Γ .nat) C).dsubst σ) (s.dsubst σ) ((C.tsubst TSub.natStep).dsubst σ))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) (Ty.nat.dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (Ty.nat.dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (Ty.nat.dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.natRec C z s (.fhcom .nat r r' φ t b)).dsubst σ)
      ((Tm.com (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) r r' φ
        (.natRec C.dshift z.dshift s.dshift t) (.natRec C z s b)).dsubst σ)
      ((C.tsubst1 (.fhcom .nat r r' φ t b)).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst, ← Tm.dshift_dsubst, fhcomFill_dsubst]
  rw [Ty.tsubst1_dsubst] at hz
  rw [Ty.natStep_dsubst] at hs
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  exact .natRec_fhcom hC hz hs ht hb hcap

private theorem dsubst_mk_emptyRec_fhcom {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hC : TyWfFrag f3 S (Φ.dsubst σ) ((Ctx.snoc Γ .empty).dsubst σ) (C.dsubst σ))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) (Ty.empty.dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (Ty.empty.dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (Ty.empty.dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.emptyRec C (.fhcom .empty r r' φ t b)).dsubst σ)
      ((Tm.com (C.dshift.tsubst1 (fhcomFill .empty r φ t b)) r r' φ
        (.emptyRec C.dshift t) (.emptyRec C b)).dsubst σ)
      ((C.tsubst1 (.fhcom .empty r r' φ t b)).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst, fhcomFill_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  exact .emptyRec_fhcom hC ht hb hcap

private theorem dsubst_mk_com_cong {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hA : TyEqFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)) (A'.dsubst (DSub.lift σ)))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEqFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ1.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t1.dsubst (DSub.lift σ)) (t2.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hb : TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b1.dsubst σ) (b2.dsubst σ) ((A.dsubst1 r1).dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ1 :: Φ)) (Γ.dsubst σ) ((t1.dsubst1 r1).dsubst σ) (b1.dsubst σ) ((A.dsubst1 r1).dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com A r1 r1' φ1 t1 b1).dsubst σ)
      ((Tm.com A' r2 r2' φ2 t2 b2).dsubst σ) ((A.dsubst1 r1').dsubst σ) := by
  rw [Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Ty.dsubst1_dsubst] at hb
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_cong hA (hr.dsubst σ) (hr'.dsubst σ) (hφ.dsubst σ) ht hb hcap

private theorem dsubst_mk_fhcom_cong {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hd1 : A.isDiscreteHead = true) (hd2 : A'.isDiscreteHead = true)
    (hA : TyEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ) (A'.dsubst σ))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEqFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ1.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t1.dsubst (DSub.lift σ)) (t2.dsubst (DSub.lift σ)) (A.dshift.dsubst (DSub.lift σ)))
    (hb : TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b1.dsubst σ) (b2.dsubst σ) (A.dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ1 :: Φ)) (Γ.dsubst σ) ((t1.dsubst1 r1).dsubst σ) (b1.dsubst σ) (A.dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.fhcom A r1 r1' φ1 t1 b1).dsubst σ)
      ((Tm.fhcom A' r2 r2' φ2 t2 b2).dsubst σ) (A.dsubst σ) := by
  have hd1' : (A.dsubst σ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_dsubst]; exact hd1
  have hd2' : (A'.dsubst σ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_dsubst]; exact hd2
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  exact .fhcom_cong hd1' hd2' hA (hr.dsubst σ) (hr'.dsubst σ) (hφ.dsubst σ) ht hb hcap

private theorem dsubst_mk_com_glue {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hf3 : f3 = true)
    (hT : TyWfFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (α :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (T.dsubst (DSub.lift σ)))
    (hB : TyWfFrag f3 S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (he : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (α :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (e.dsubst (DSub.lift σ)) ((equivTy T B).dsubst (DSub.lift σ)))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.glue α T e B).dsubst (DSub.lift σ)))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (((Ty.glue α T e B).dsubst1 r).dsubst σ))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (((Ty.glue α T e B).dsubst1 r).dsubst σ)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.com (.glue α T e B) r r' φ t b).dsubst σ)
      ((comGlueReduct α T e B r r' φ t b).dsubst σ)
      (((Ty.glue α T e B).dsubst1 r').dsubst σ) := by
  rw [Ty.dsubst1_dsubst, comGlueReduct_dsubst]
  change TyWfFrag f3 S ((α.dsubst (DSub.lift σ)) :: (Φ.dshift.dsubst (DSub.lift σ))) _ _ at hT
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hT
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB
  change HasTypeFrag f3 S ((α.dsubst (DSub.lift σ)) :: (Φ.dshift.dsubst (DSub.lift σ))) _ _ _ at he
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, equivTy_dsubst] at he
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Ty.dsubst1_dsubst] at hb
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_glue hf3 hT hB he ht hb hcap

private theorem dsubst_mk_com_u {f3 : Bool} {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
    {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hf3 : f3 = true)
    (hΓ : CtxWfFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ))
    (ht : HasTypeFrag f3 S (FaceCtx.dsubst (DSub.lift σ) (α.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) (.u l))
    (hb : HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.u l))
    (hcap : TmEqFrag f3 S (FaceCtx.dsubst σ (α :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (.u l)) :
    TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.com (.u l) r r' α t b).dsubst σ)
      ((comUReduct r r' α t b).dsubst σ)
      (.u l) := by
  rw [comUReduct_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  exact .com_u hf3 hΓ ht hb hcap

set_option maxHeartbeats 1200000 in
mutual
  theorem CtxWfFrag.dsubst {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWfFrag f3 S Φ Γ → ∀ {k : Nat} (σ : DSub k d), CtxWfFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ)
    | _, _, _, _, .nil, _, _ => .nil
    | _, _, _, _, .snoc hΓ hA, _, σ => .snoc (hΓ.dsubst σ) (hA.dsubst σ)

  theorem TyWfFrag.dsubst {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWfFrag f3 S Φ Γ A → ∀ {k : Nat} (σ : DSub k d), TyWfFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ)
    | _, _, _, _, _, .empty hΓ, _, σ => .empty (hΓ.dsubst σ)
    | _, _, _, _, _, .unit hΓ, _, σ => .unit (hΓ.dsubst σ)
    | _, _, _, _, _, .bool hΓ, _, σ => .bool (hΓ.dsubst σ)
    | _, _, _, _, _, .nat hΓ, _, σ => .nat (hΓ.dsubst σ)
    | _, _, _, _, _, .sum hA hB, _, σ => .sum (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, .pi hA hB, _, σ => .pi (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, .sigma hA hB, _, σ => .sigma (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, .pathP hA h0 h1, _, σ =>
        dsubst_mk_pathP_ty σ (hA.dsubst (DSub.lift σ)) (h0.dsubst σ) (h1.dsubst σ)
    | _, _, _, _, _, .u hf3 l hΓ, _, σ => .u hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, .el hf3 ha, _, σ => .el hf3 (ha.dsubst σ)
    | _, _, _, _, _, .glue hf3 hT hB he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glue hf3 (hT.dsubst σ) (hB.dsubst σ) he'

  theorem HasTypeFrag.dsubst {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasTypeFrag f3 S Φ Γ t A → ∀ {k : Nat} (σ : DSub k d), HasTypeFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (t.dsubst σ) (A.dsubst σ)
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
    | _, _, _, _, _, _, .cEmpty hf3 l hΓ, _, σ => .cEmpty hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cUnit hf3 l hΓ, _, σ => .cUnit hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cBool hf3 l hΓ, _, σ => .cBool hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cNat hf3 l hΓ, _, σ => .cNat hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cU hf3 hjl hΓ, _, σ => .cU hf3 hjl (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cSum hf3 ha hb, _, σ => .cSum hf3 (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .cPi hf3 ha hb, _, σ => .cPi hf3 (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .cSigma hf3 ha hb, _, σ => .cSigma hf3 (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .cPathP hf3 ha h0 h1, _, σ => by
        have ha' := ha.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ha'
        have h0' := h0.dsubst σ; change HasTypeFrag f3 S _ _ _ (.el (Tm.dsubst σ _)) at h0'; rw [Tm.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; change HasTypeFrag f3 S _ _ _ (.el (Tm.dsubst σ _)) at h1'; rw [Tm.dsubst1_dsubst] at h1'
        exact .cPathP hf3 ha' h0' h1'
    | _, _, _, _, _, _, .cGlue hf3 ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .cGlue hf3 (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, .lift hf3 ha, _, σ => .lift hf3 (ha.dsubst σ)
    | _, _, _, _, _, _, .glueTm hf3 hT hB he ht ha hbd, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glueTm hf3 (hT.dsubst σ) (hB.dsubst σ) he' (ht.dsubst σ) (ha.dsubst σ) (hbd.dsubst σ)
    | _, _, _, _, _, _, .unglue hf3 hT hB he hg, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .unglue hf3 (hT.dsubst σ) (hB.dsubst σ) he' (hg.dsubst σ)
    | _, _, _, _, _, _, .conv ht hAB, _, σ => .conv (ht.dsubst σ) (hAB.dsubst σ)

  theorem TyEqFrag.dsubst {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEqFrag f3 S Φ Γ A B → ∀ {k : Nat} (σ : DSub k d), TyEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ) (B.dsubst σ)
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
    | _, _, _, _, _, _, .el_cong hf3 ha, _, σ => .el_cong hf3 (ha.dsubst σ)
    | _, _, _, _, _, _, .el_cEmpty hf3 l hΓ, _, σ => .el_cEmpty hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cUnit hf3 l hΓ, _, σ => .el_cUnit hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cBool hf3 l hΓ, _, σ => .el_cBool hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cNat hf3 l hΓ, _, σ => .el_cNat hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cU hf3 hjl hΓ, _, σ => .el_cU hf3 hjl (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cSum hf3 ha hb, _, σ => .el_cSum hf3 (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .el_cPi hf3 ha hb, _, σ => .el_cPi hf3 (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .el_cSigma hf3 ha hb, _, σ => .el_cSigma hf3 (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .el_cPathP hf3 ha h0 h1, _, σ => by
        have ha' := ha.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ha'
        have h0' := h0.dsubst σ; change HasTypeFrag f3 S _ _ _ (.el (Tm.dsubst σ _)) at h0'; rw [Tm.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; change HasTypeFrag f3 S _ _ _ (.el (Tm.dsubst σ _)) at h1'; rw [Tm.dsubst1_dsubst] at h1'
        exact .el_cPathP hf3 ha' h0' h1'
    | _, _, _, _, _, _, .el_cGlue hf3 ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .el_cGlue hf3 (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, .el_lift hf3 ha, _, σ => .el_lift hf3 (ha.dsubst σ)
    | _, _, _, _, _, _, .glue_face hf3 hφ hT hB he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glue_face hf3 (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he'
    | _, _, _, _, _, _, .glue_cong hf3 hφ hT hB he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glue_cong hf3 (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he'
    | _, _, _, _, _, _, .sum_inj_l hf3 h, _, σ => .sum_inj_l hf3 (h.dsubst σ)
    | _, _, _, _, _, _, .sum_inj_r hf3 h, _, σ => .sum_inj_r hf3 (h.dsubst σ)
    | _, _, _, _, _, _, .pi_inj_dom hf3 h, _, σ => .pi_inj_dom hf3 (h.dsubst σ)
    | _, _, _, _, _, _, .pi_inj_cod hf3 h ha, _, σ => by
        rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst]; exact .pi_inj_cod hf3 (h.dsubst σ) (ha.dsubst σ)
    | _, _, _, _, _, _, .sigma_inj_dom hf3 h, _, σ => .sigma_inj_dom hf3 (h.dsubst σ)
    | _, _, _, _, _, _, .sigma_inj_cod hf3 h ha, _, σ => by
        rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst]; exact .sigma_inj_cod hf3 (h.dsubst σ) (ha.dsubst σ)
    | _, _, _, _, _, _, .pathP_inj_ty hf3 r h, _, σ => by
        rw [Ty.dsubst1_dsubst, Ty.dsubst1_dsubst]; exact .pathP_inj_ty hf3 (r.subst σ) (h.dsubst σ)
    | _, _, _, _, _, _, .u_pred_inj hf3 h, _, σ => .u_pred_inj hf3 (h.dsubst σ)
    | _, _, _, _, _, _, .u_succ_cong hf3 h, _, σ => .u_succ_cong hf3 (h.dsubst σ)

  theorem TmEqFrag.dsubst {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEqFrag f3 S Φ Γ t u A → ∀ {k : Nat} (σ : DSub k d), TmEqFrag f3 S (Φ.dsubst σ) (Γ.dsubst σ) (t.dsubst σ) (u.dsubst σ) (A.dsubst σ)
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
        have hd' : (A0.dsubst σ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_dsubst]; exact hd
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .fhcom_refl hd' (hrr'.dsubst σ) (hA.dsubst σ) ht' (hb.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .fhcom_face (A := A0) hd hφ hA ht hb hcap, _, σ => by
        rw [Tm.dsubst1_dsubst]
        have hd' : (A0.dsubst σ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_dsubst]; exact hd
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
    | _, _, _, _, _, _, _, .emptyRec_fhcom hC ht hb hcap, _, σ =>
        dsubst_mk_emptyRec_fhcom σ (hC.dsubst σ) (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .boolRec_fhcom hC ht hb hcap h0 h1, _, σ =>
        dsubst_mk_boolRec_fhcom σ (hC.dsubst σ) (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
          (h0.dsubst σ) (h1.dsubst σ)
    | _, _, _, _, _, _, _, .natRec_fhcom hC hz hs ht hb hcap, _, σ =>
        dsubst_mk_natRec_fhcom σ (hC.dsubst σ) (hz.dsubst σ) (hs.dsubst σ)
          (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .sumRec_fhcom hA hB hC hu hv ht hb hcap, _, σ =>
        dsubst_mk_sumRec_fhcom σ (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) (hu.dsubst σ) (hv.dsubst σ)
          (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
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
    | _, _, _, _, _, _, _, .com_glue hf3 hT hB he ht hb hcap, _, σ =>
        dsubst_mk_com_glue σ hf3 (hT.dsubst (DSub.lift σ)) (hB.dsubst (DSub.lift σ)) (he.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .com_u hf3 hΓ ht hb hcap, _, σ =>
        dsubst_mk_com_u σ hf3 (hΓ.dsubst σ) (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cEmpty hf3 l hΓ, _, σ => .lift_cEmpty hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cUnit hf3 l hΓ, _, σ => .lift_cUnit hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cBool hf3 l hΓ, _, σ => .lift_cBool hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cNat hf3 l hΓ, _, σ => .lift_cNat hf3 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cU hf3 hjl hΓ, _, σ => .lift_cU hf3 hjl (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cSum hf3 ha hb, _, σ => .lift_cSum hf3 (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cPi hf3 ha hb, _, σ => .lift_cPi hf3 (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cSigma hf3 ha hb, _, σ => .lift_cSigma hf3 (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cPathP hf3 ha h0 h1, _, σ => by
        have ha' := ha.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ha'
        have h0' := h0.dsubst σ; change HasTypeFrag f3 S _ _ _ (.el (Tm.dsubst σ _)) at h0'; rw [Tm.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; change HasTypeFrag f3 S _ _ _ (.el (Tm.dsubst σ _)) at h1'; rw [Tm.dsubst1_dsubst] at h1'
        exact .lift_cPathP hf3 ha' h0' h1'
    | _, _, _, _, _, _, _, .lift_cGlue hf3 ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .lift_cGlue hf3 (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, _, .cGlue_face hf3 hφ ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .cGlue_face hf3 (hφ.dsubst σ) (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, _, .glueTm_face hf3 hφ hT hB he ht ha hbd, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glueTm_face hf3 (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he' (ht.dsubst σ) (ha.dsubst σ) (hbd.dsubst σ)
    | _, _, _, _, _, _, _, .unglue_face hf3 hφ hT hB he hg, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .unglue_face hf3 (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he' (hg.dsubst σ)
    | _, _, _, _, _, _, _, .unglue_beta hf3 hT hB he ht ha hbd, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .unglue_beta hf3 (hT.dsubst σ) (hB.dsubst σ) he' (ht.dsubst σ) (ha.dsubst σ) (hbd.dsubst σ)
    | _, _, _, _, _, _, _, .glue_eta hf3 hT hB he hg1 hg2 hface hung, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glue_eta hf3 (hT.dsubst σ) (hB.dsubst σ) he' (hg1.dsubst σ) (hg2.dsubst σ) (hface.dsubst σ) (hung.dsubst σ)
    | _, _, _, _, _, _, _, .cSum_cong hf3 ha hb, _, σ => .cSum_cong hf3 (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .cPi_cong hf3 hawf ha hb, _, σ => .cPi_cong hf3 (hawf.dsubst σ) (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .cSigma_cong hf3 hawf ha hb, _, σ => .cSigma_cong hf3 (hawf.dsubst σ) (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .cPathP_cong hf3 ha h0 h1, _, σ => by
        have ha' := ha.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ha'
        have h0' := h0.dsubst σ; change TmEqFrag f3 S _ _ _ _ (.el (Tm.dsubst σ _)) at h0'; rw [Tm.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; change TmEqFrag f3 S _ _ _ _ (.el (Tm.dsubst σ _)) at h1'; rw [Tm.dsubst1_dsubst] at h1'
        exact .cPathP_cong hf3 ha' h0' h1'
    | _, _, _, _, _, _, _, .cGlue_cong hf3 hφ ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .cGlue_cong hf3 (hφ.dsubst σ) (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, _, .lift_cong hf3 ha, _, σ => .lift_cong hf3 (ha.dsubst σ)
    | _, _, _, _, _, _, _, .glueTm_cong hf3 hφ hT hB he ht ha hbd, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glueTm_cong hf3 (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he' (ht.dsubst σ) (ha.dsubst σ) (hbd.dsubst σ)
    | _, _, _, _, _, _, _, .unglue_cong hf3 hφ hT hB he hg, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .unglue_cong hf3 (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he' (hg.dsubst σ)
end

theorem CtxWfFrag.dshift {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (h : CtxWfFrag f3 S Φ Γ) :
    CtxWfFrag f3 S Φ.dshift Γ.dshift := h.dsubst DSub.shift

theorem TyWfFrag.dshift {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (h : TyWfFrag f3 S Φ Γ A) : TyWfFrag f3 S Φ.dshift Γ.dshift A.dshift := h.dsubst DSub.shift

theorem HasTypeFrag.dshift {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (h : HasTypeFrag f3 S Φ Γ t A) : HasTypeFrag f3 S Φ.dshift Γ.dshift t.dshift A.dshift := h.dsubst DSub.shift

theorem TyEqFrag.dshift {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEqFrag f3 S Φ Γ A B) : TyEqFrag f3 S Φ.dshift Γ.dshift A.dshift B.dshift := h.dsubst DSub.shift

theorem TmEqFrag.dshift {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (h : TmEqFrag f3 S Φ Γ t u A) : TmEqFrag f3 S Φ.dshift Γ.dshift t.dshift u.dshift A.dshift := h.dsubst DSub.shift

theorem TyWfFrag.dsubst1 {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
    (h : TyWfFrag f3 S Φ.dshift Γ.dshift A) (r : Dim d) : TyWfFrag f3 S Φ Γ (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem HasTypeFrag.dsubst1 {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : HasTypeFrag f3 S Φ.dshift Γ.dshift t A) (r : Dim d) : HasTypeFrag f3 S Φ Γ (t.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem TyEqFrag.dsubst1 {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty (d + 1) n}
    (h : TyEqFrag f3 S Φ.dshift Γ.dshift A A') (r : Dim d) : TyEqFrag f3 S Φ Γ (A.dsubst1 r) (A'.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem TmEqFrag.dsubst1 {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : TmEqFrag f3 S Φ.dshift Γ.dshift t u A) (r : Dim d) :
    TmEqFrag f3 S Φ Γ (t.dsubst1 r) (u.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

private theorem faceCtx_dsubst1_dshift_cons {d : Nat} (r : Dim d) (φ : Cof d) (Φ : FaceCtx d) :
    FaceCtx.dsubst (DSub.single r) (φ.dshift :: Φ.dshift) = φ :: Φ := by
  change (φ.dshift.dsubst1 r) :: (Φ.dshift.dsubst (DSub.single r)) = φ :: Φ
  rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift]

theorem HasTypeFrag.dsubst1_face {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t A) (r : Dim d) :
    HasTypeFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift_cons, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem TmEqFrag.dsubst1_face {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t u : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : TmEqFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t u A) (r : Dim d) :
    TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) (u.dsubst1 r) (A.dsubst1 r) := by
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

private theorem tren_mk_com {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) ((A.dsubst1 r).tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((A.dsubst1 r).tren ρ)) :
    HasTypeFrag f3 S Φ Δ ((Tm.com A r r' φ t b).tren ρ) ((A.dsubst1 r').tren ρ) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com hA ht hb hcap

private theorem tren_mk_fhcom {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hA : TyWfFrag f3 S Φ Δ (A.tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.dshift.tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) (A.tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (A.tren ρ)) :
    HasTypeFrag f3 S Φ Δ ((Tm.fhcom A r r' φ t b).tren ρ) (A.tren ρ) := by
  have hd' : (A.tren ρ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tren]; exact hd
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .fhcom hd' hA ht hb hcap

private theorem tren_mk_com_refl {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hrr' : CofEntails Φ (.ceq r r')) (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) ((A.dsubst1 r).tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((A.dsubst1 r).tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com A r r' φ t b).tren ρ) (b.tren ρ) ((A.dsubst1 r').tren ρ) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_refl hrr' hA ht hb hcap

private theorem tren_mk_com_face {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hφ : CofEntails Φ φ) (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) ((A.dsubst1 r).tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((A.dsubst1 r).tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com A r r' φ t b).tren ρ) ((t.dsubst1 r').tren ρ) ((A.dsubst1 r').tren ρ) := by
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_face hφ hA ht hb hcap

private theorem tren_mk_com_fhcom {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hA : TyWfFrag f3 S Φ Δ (A.tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.dshift.tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) (A.tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (A.tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com A.dshift r r' φ t b).tren ρ) ((Tm.fhcom A r r' φ t b).tren ρ) (A.tren ρ) := by
  simp only [Tm.tren, ← Ty.dsubst_tren_comm]
  have hd' : (A.tren ρ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tren]; exact hd
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .com_fhcom hd' hA ht hb hcap

private theorem tren_mk_fhcom_refl {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hrr' : CofEntails Φ (.ceq r r')) (hA : TyWfFrag f3 S Φ Δ (A.tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.dshift.tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) (A.tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (A.tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.fhcom A r r' φ t b).tren ρ) (b.tren ρ) (A.tren ρ) := by
  have hd' : (A.tren ρ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tren]; exact hd
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .fhcom_refl hd' hrr' hA ht hb hcap

private theorem tren_mk_fhcom_face {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hφ : CofEntails Φ φ) (hA : TyWfFrag f3 S Φ Δ (A.tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.dshift.tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) (A.tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (A.tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.fhcom A r r' φ t b).tren ρ) ((t.dsubst1 r').tren ρ) (A.tren ρ) := by
  rw [Tm.dsubst1_tren]
  have hd' : (A.tren ρ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tren]; exact hd
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .fhcom_face hd' hφ hA ht hb hcap

private theorem tren_mk_com_cong {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hA : TyEqFrag f3 S Φ.dshift Δ.dshift (A.tren ρ) (A'.tren ρ))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEqFrag f3 S (φ1.dshift :: Φ.dshift) Δ.dshift (t1.tren ρ) (t2.tren ρ) (A.tren ρ))
    (hb : TmEqFrag f3 S Φ Δ (b1.tren ρ) (b2.tren ρ) ((A.dsubst1 r1).tren ρ))
    (hcap : TmEqFrag f3 S (φ1 :: Φ) Δ ((t1.dsubst1 r1).tren ρ) (b1.tren ρ) ((A.dsubst1 r1).tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com A r1 r1' φ1 t1 b1).tren ρ) ((Tm.com A' r2 r2' φ2 t2 b2).tren ρ)
      ((A.dsubst1 r1').tren ρ) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_cong hA hr hr' hφ ht hb hcap

private theorem tren_mk_fhcom_cong {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hd1 : A.isDiscreteHead = true) (hd2 : A'.isDiscreteHead = true)
    (hA : TyEqFrag f3 S Φ Δ (A.tren ρ) (A'.tren ρ))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEqFrag f3 S (φ1.dshift :: Φ.dshift) Δ.dshift (t1.tren ρ) (t2.tren ρ) (A.dshift.tren ρ))
    (hb : TmEqFrag f3 S Φ Δ (b1.tren ρ) (b2.tren ρ) (A.tren ρ))
    (hcap : TmEqFrag f3 S (φ1 :: Φ) Δ ((t1.dsubst1 r1).tren ρ) (b1.tren ρ) (A.tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.fhcom A r1 r1' φ1 t1 b1).tren ρ) ((Tm.fhcom A' r2 r2' φ2 t2 b2).tren ρ) (A.tren ρ) := by
  have hd1' : (A.tren ρ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tren]; exact hd1
  have hd2' : (A'.tren ρ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tren]; exact hd2
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .fhcom_cong hd1' hd2' hA hr hr' hφ ht hb hcap

private theorem tren_mk_com_pi {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tren ρ))
    (hB : TyWfFrag f3 S Φ.dshift (.snoc Δ.dshift (A.tren ρ)) (B.tren (TRen.lift ρ)))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.pi A B).tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com (.pi A B) r r' φ t b).tren ρ) ((comPiReduct A B r r' φ t b).tren ρ)
      ((Ty.pi (A.dsubst1 r') (B.dsubst1 r')).tren ρ) := by
  rw [comPiReduct_tren]
  simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
  simp only [Ty.tren, Ty.dsubst1_tren] at hb
  simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap
  exact .com_pi hA hB ht hb hcap

private theorem tren_mk_com_sigma {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tren ρ))
    (hB : TyWfFrag f3 S Φ.dshift (.snoc Δ.dshift (A.tren ρ)) (B.tren (TRen.lift ρ)))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sigma A B).tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com (.sigma A B) r r' φ t b).tren ρ) ((comSigmaReduct A B r r' φ t b).tren ρ)
      ((Ty.sigma (A.dsubst1 r') (B.dsubst1 r')).tren ρ) := by
  rw [comSigmaReduct_tren]
  simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
  simp only [Ty.tren, Ty.dsubst1_tren] at hb
  simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap
  exact .com_sigma hA hB ht hb hcap

private theorem tren_mk_com_pathP {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S Φ.dshift.dshift Δ.dshift.dshift (A.tren ρ))
    (ha0 : HasTypeFrag f3 S Φ.dshift Δ.dshift (a0.tren ρ) ((A.dsubst1 .zero).tren ρ))
    (ha1 : HasTypeFrag f3 S Φ.dshift Δ.dshift (a1.tren ρ) ((A.dsubst1 .one).tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.pathP A a0 a1).tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) (((Ty.pathP A a0 a1).dsubst1 r).tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (((Ty.pathP A a0 a1).dsubst1 r).tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com (.pathP A a0 a1) r r' φ t b).tren ρ) ((comPathPReduct A a0 a1 r r' φ t b).tren ρ)
      (((Ty.pathP A a0 a1).dsubst1 r').tren ρ) := by
  rw [comPathPReduct_tren, Ty.dsubst1_tren]
  rw [Ty.dsubst1_tren] at ha0 ha1 hb
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_pathP hA ha0 ha1 ht hb hcap

private theorem tren_mk_com_sum_inl {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tren ρ))
    (hB : TyWfFrag f3 S Φ.dshift Δ.dshift (B.tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).tren ρ))
    (ht0 : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tren ρ) (A.tren ρ))
    (hteq : TmEqFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Tm.inl t0).tren ρ) ((Ty.sum A B).tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hb0 : HasTypeFrag f3 S Φ Δ (b0.tren ρ) ((A.dsubst1 r).tren ρ))
    (hbeq : TmEqFrag f3 S Φ Δ (b.tren ρ) ((Tm.inl b0).tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap0 : TmEqFrag f3 S (φ :: Φ) Δ ((t0.dsubst1 r).tren ρ) (b0.tren ρ) ((A.dsubst1 r).tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com (.sum A B) r r' φ t b).tren ρ) ((Tm.inl (.com A r r' φ t0 b0)).tren ρ)
      ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).tren ρ) := by
  simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
  simp only [Ty.tren, Ty.dsubst1_tren] at hb hbeq
  rw [Ty.dsubst1_tren] at hb0
  simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap0
  exact .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tren_mk_com_sum_inr {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tren ρ))
    (hB : TyWfFrag f3 S Φ.dshift Δ.dshift (B.tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).tren ρ))
    (ht0 : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tren ρ) (B.tren ρ))
    (hteq : TmEqFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Tm.inr t0).tren ρ) ((Ty.sum A B).tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hb0 : HasTypeFrag f3 S Φ Δ (b0.tren ρ) ((B.dsubst1 r).tren ρ))
    (hbeq : TmEqFrag f3 S Φ Δ (b.tren ρ) ((Tm.inr b0).tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap0 : TmEqFrag f3 S (φ :: Φ) Δ ((t0.dsubst1 r).tren ρ) (b0.tren ρ) ((B.dsubst1 r).tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com (.sum A B) r r' φ t b).tren ρ) ((Tm.inr (.com B r r' φ t0 b0)).tren ρ)
      ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).tren ρ) := by
  simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
  simp only [Ty.tren, Ty.dsubst1_tren] at hb hbeq
  rw [Ty.dsubst1_tren] at hb0
  simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap0
  exact .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tren_mk_fhcom_inl {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWfFrag f3 S Φ Δ (A.tren ρ)) (hB : TyWfFrag f3 S Φ Δ (B.tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (ht0 : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tren ρ) (A.dshift.tren ρ))
    (hteq : TmEqFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Tm.inl t0).tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hb0 : HasTypeFrag f3 S Φ Δ (b0.tren ρ) (A.tren ρ))
    (hbeq : TmEqFrag f3 S Φ Δ (b.tren ρ) ((Tm.inl b0).tren ρ) ((Ty.sum A B).tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hcap0 : TmEqFrag f3 S (φ :: Φ) Δ ((t0.dsubst1 r).tren ρ) (b0.tren ρ) (A.tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.fhcom (.sum A B) r r' φ t b).tren ρ) ((Tm.inl (.com A.dshift r r' φ t0 b0)).tren ρ)
      ((Ty.sum A B).tren ρ) := by
  simp only [Tm.tren, Ty.tren, ← Ty.dsubst_tren_comm]
  rw [← Ty.dsubst_tren_comm] at ht ht0 hteq
  rw [Tm.dsubst1_tren] at hcap hcap0
  exact .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tren_mk_fhcom_inr {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWfFrag f3 S Φ Δ (A.tren ρ)) (hB : TyWfFrag f3 S Φ Δ (B.tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (ht0 : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tren ρ) (B.dshift.tren ρ))
    (hteq : TmEqFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Tm.inr t0).tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hb0 : HasTypeFrag f3 S Φ Δ (b0.tren ρ) (B.tren ρ))
    (hbeq : TmEqFrag f3 S Φ Δ (b.tren ρ) ((Tm.inr b0).tren ρ) ((Ty.sum A B).tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hcap0 : TmEqFrag f3 S (φ :: Φ) Δ ((t0.dsubst1 r).tren ρ) (b0.tren ρ) (B.tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.fhcom (.sum A B) r r' φ t b).tren ρ) ((Tm.inr (.com B.dshift r r' φ t0 b0)).tren ρ)
      ((Ty.sum A B).tren ρ) := by
  simp only [Tm.tren, Ty.tren, ← Ty.dsubst_tren_comm]
  rw [← Ty.dsubst_tren_comm] at ht ht0 hteq
  rw [Tm.dsubst1_tren] at hcap hcap0
  exact .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tren_mk_emptyRec_fhcom {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {C : Ty d (n + 1)} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hC : TyWfFrag f3 S Φ (.snoc Δ .empty) (C.tren (TRen.lift ρ)))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) .empty)
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) .empty)
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) .empty) :
    TmEqFrag f3 S Φ Δ ((Tm.emptyRec C (.fhcom .empty r r' φ t b)).tren ρ)
      ((Tm.com (C.dshift.tsubst1 (fhcomFill .empty r φ t b)) r r' φ
        (.emptyRec C.dshift t) (.emptyRec C b)).tren ρ)
      ((C.tsubst1 (.fhcom .empty r r' φ t b)).tren ρ) := by
  simp only [Tm.tren, Ty.tsubst1_tren, ← Ty.dsubst_tren_comm, fhcomFill_tren]
  rw [Tm.dsubst1_tren] at hcap
  exact .emptyRec_fhcom hC ht hb hcap

private theorem tren_mk_boolRec_fhcom {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {C : Ty d (n + 1)} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b u0 u1 : Tm d n}
    (hC : TyWfFrag f3 S Φ (.snoc Δ .bool) (C.tren (TRen.lift ρ)))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) .bool)
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) .bool)
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) .bool)
    (h0 : HasTypeFrag f3 S Φ Δ (u0.tren ρ) ((C.tsubst1 .true).tren ρ))
    (h1 : HasTypeFrag f3 S Φ Δ (u1.tren ρ) ((C.tsubst1 .false).tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.boolRec C (.fhcom .bool r r' φ t b) u0 u1).tren ρ)
      ((Tm.com (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) r r' φ
        (.boolRec C.dshift t u0.dshift u1.dshift) (.boolRec C b u0 u1)).tren ρ)
      ((C.tsubst1 (.fhcom .bool r r' φ t b)).tren ρ) := by
  simp only [Tm.tren, Ty.tsubst1_tren, ← Ty.dsubst_tren_comm, ← Tm.dsubst_tren_comm, fhcomFill_tren]
  rw [Tm.dsubst1_tren] at hcap
  rw [Ty.tsubst1_tren] at h0 h1
  exact .boolRec_fhcom hC ht hb hcap h0 h1

private theorem tren_mk_natRec_fhcom {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hC : TyWfFrag f3 S Φ (.snoc Δ .nat) (C.tren (TRen.lift ρ)))
    (hz : HasTypeFrag f3 S Φ Δ (z.tren ρ) ((C.tsubst1 .zero).tren ρ))
    (hs : HasTypeFrag f3 S Φ (.snoc (.snoc Δ .nat) (C.tren (TRen.lift ρ)))
      (s.tren (TRen.lift (TRen.lift ρ))) ((C.tsubst TSub.natStep).tren (TRen.lift (TRen.lift ρ))))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) .nat)
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) .nat)
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) .nat) :
    TmEqFrag f3 S Φ Δ ((Tm.natRec C z s (.fhcom .nat r r' φ t b)).tren ρ)
      ((Tm.com (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) r r' φ
        (.natRec C.dshift z.dshift s.dshift t) (.natRec C z s b)).tren ρ)
      ((C.tsubst1 (.fhcom .nat r r' φ t b)).tren ρ) := by
  simp only [Tm.tren, Ty.tsubst1_tren, ← Ty.dsubst_tren_comm, ← Tm.dsubst_tren_comm, fhcomFill_tren]
  rw [Ty.tsubst1_tren] at hz
  change HasTypeFrag f3 S _ _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs
  rw [Ty.natStep_tren] at hs
  rw [Tm.dsubst1_tren] at hcap
  exact .natRec_fhcom hC hz hs ht hb hcap

private theorem tren_mk_sumRec_fhcom {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty d n} {C : Ty d (n + 1)} {u v : Tm d (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S Φ Δ (A.tren ρ)) (hB : TyWfFrag f3 S Φ Δ (B.tren ρ))
    (hC : TyWfFrag f3 S Φ (.snoc Δ (.sum (A.tren ρ) (B.tren ρ))) (C.tren (TRen.lift ρ)))
    (hu : HasTypeFrag f3 S Φ (.snoc Δ (A.tren ρ)) (u.tren (TRen.lift ρ)) ((C.tsubst TSub.inlSub).tren (TRen.lift ρ)))
    (hv : HasTypeFrag f3 S Φ (.snoc Δ (B.tren ρ)) (v.tren (TRen.lift ρ)) ((C.tsubst TSub.inrSub).tren (TRen.lift ρ)))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum A B).tren ρ)) :
    TmEqFrag f3 S Φ Δ ((Tm.sumRec C u v (.fhcom (.sum A B) r r' φ t b)).tren ρ)
      ((Tm.com (C.dshift.tsubst1 (fhcomFill (.sum A B) r φ t b)) r r' φ
        (.sumRec C.dshift u.dshift v.dshift t) (.sumRec C u v b)).tren ρ)
      ((C.tsubst1 (.fhcom (.sum A B) r r' φ t b)).tren ρ) := by
  simp only [Tm.tren, Ty.tren, Ty.tsubst1_tren, ← Ty.dsubst_tren_comm, ← Tm.dsubst_tren_comm, fhcomFill_tren]
  rw [Ty.inlSub_tren] at hu
  rw [Ty.inrSub_tren] at hv
  rw [← Ty.dsubst_tren_comm] at ht
  rw [Tm.dsubst1_tren] at hcap
  exact .sumRec_fhcom hA hB hC hu hv ht hb hcap

private theorem tren_mk_com_glue {f3 : Bool} {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hf3 : f3 = true)
    (hT : TyWfFrag f3 S (α :: Φ.dshift) Δ.dshift (T.tren ρ))
    (hB : TyWfFrag f3 S Φ.dshift Δ.dshift (B.tren ρ))
    (he : HasTypeFrag f3 S (α :: Φ.dshift) Δ.dshift (e.tren ρ) ((equivTy T B).tren ρ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.glue α T e B).tren ρ))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) (((Ty.glue α T e B).dsubst1 r).tren ρ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (((Ty.glue α T e B).dsubst1 r).tren ρ)) :
    TmEqFrag f3 S Φ Δ
      ((Tm.com (.glue α T e B) r r' φ t b).tren ρ)
      ((comGlueReduct α T e B r r' φ t b).tren ρ)
      (((Ty.glue α T e B).dsubst1 r').tren ρ) := by
  rw [Ty.dsubst1_tren, comGlueReduct_tren]
  rw [equivTy_tren] at he
  rw [Ty.dsubst1_tren] at hb
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_glue hf3 hT hB he ht hb hcap

private theorem tren_mk_com_u {f3 : Bool} {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {l : Nat}
    {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hf3 : f3 = true)
    (hΔ : CtxWfFrag f3 S Φ Δ)
    (ht : HasTypeFrag f3 S (α.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (.u l))
    (hb : HasTypeFrag f3 S Φ Δ (b.tren ρ) (.u l))
    (hcap : TmEqFrag f3 S (α :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (.u l)) :
    TmEqFrag f3 S Φ Δ
      ((Tm.com (.u l) r r' α t b).tren ρ)
      ((comUReduct r r' α t b).tren ρ)
      (.u l) := by
  rw [comUReduct_tren]
  rw [Tm.dsubst1_tren] at hcap
  exact .com_u hf3 hΔ ht hb hcap

set_option maxHeartbeats 1200000 in
mutual
  theorem TyWfFrag.tren {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWfFrag f3 S Φ Γ A → ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}, CtxWfFrag f3 S Φ Δ → RenValid Δ Γ ρ → TyWfFrag f3 S Φ Δ (A.tren ρ)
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
    | _, _, _, _, _, .u hf3 l _, _, _, _ => fun hΔ _ => .u hf3 l hΔ
    | _, _, _, _, _, .el hf3 ha, _, _, _ => fun hΔ hρ => .el hf3 (ha.tren hΔ hρ)
    | _, _, _, _, _, .glue hf3 hT hB he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glue hf3 (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'

  theorem HasTypeFrag.tren {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasTypeFrag f3 S Φ Γ t A → ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}, CtxWfFrag f3 S Φ Δ → RenValid Δ Γ ρ → HasTypeFrag f3 S Φ Δ (t.tren ρ) (A.tren ρ)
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
        change HasTypeFrag f3 S _ _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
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
    | _, _, _, _, _, _, .cEmpty hf3 l _, _, _, _ => fun hΔ _ => .cEmpty hf3 l hΔ
    | _, _, _, _, _, _, .cUnit hf3 l _, _, _, _ => fun hΔ _ => .cUnit hf3 l hΔ
    | _, _, _, _, _, _, .cBool hf3 l _, _, _, _ => fun hΔ _ => .cBool hf3 l hΔ
    | _, _, _, _, _, _, .cNat hf3 l _, _, _, _ => fun hΔ _ => .cNat hf3 l hΔ
    | _, _, _, _, _, _, .cU hf3 hjl _, _, _, _ => fun hΔ _ => .cU hf3 hjl hΔ
    | _, _, _, _, _, _, .cSum hf3 ha hb, _, _, _ => fun hΔ hρ => .cSum hf3 (ha.tren hΔ hρ) (hb.tren hΔ hρ)
    | _, _, _, _, _, _, .cPi hf3 ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .cPi hf3 ha' (hb.tren (.snoc hΔ (.el hf3 ha')) (hρ.lift _))
    | _, _, _, _, _, _, .cSigma hf3 ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .cSigma hf3 ha' (hb.tren (.snoc hΔ (.el hf3 ha')) (hρ.lift _))
    | _, _, _, _, _, _, .cPathP hf3 ha h0 h1, _, _, _ => fun hΔ hρ => by
        have ha' := ha.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; change HasTypeFrag f3 S _ _ _ (.el (Tm.tren _ _)) at h0'; rw [Tm.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; change HasTypeFrag f3 S _ _ _ (.el (Tm.tren _ _)) at h1'; rw [Tm.dsubst1_tren] at h1'
        exact .cPathP hf3 ha' h0' h1'
    | _, _, _, _, _, _, .cGlue hf3 ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .cGlue hf3 (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, .lift hf3 ha, _, _, _ => fun hΔ hρ => .lift hf3 (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .glueTm hf3 hT hB he ht ha hbd, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glueTm hf3 (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (ht.tren (hΔ.faceCons _) hρ) (ha.tren hΔ hρ) (hbd.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, .unglue hf3 hT hB he hg, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .unglue hf3 (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he' (hg.tren hΔ hρ)
    | _, _, _, _, _, _, .conv ht hAB, _, _, ρ => fun hΔ hρ => .conv (ht.tren hΔ hρ) (hAB.tren hΔ hρ)

  theorem TyEqFrag.tren {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEqFrag f3 S Φ Γ A B → ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}, CtxWfFrag f3 S Φ Δ → RenValid Δ Γ ρ → TyEqFrag f3 S Φ Δ (A.tren ρ) (B.tren ρ)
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
    | _, _, _, _, _, _, .el_cong hf3 ha, _, _, _ => fun hΔ hρ => .el_cong hf3 (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cEmpty hf3 l _, _, _, _ => fun hΔ _ => .el_cEmpty hf3 l hΔ
    | _, _, _, _, _, _, .el_cUnit hf3 l _, _, _, _ => fun hΔ _ => .el_cUnit hf3 l hΔ
    | _, _, _, _, _, _, .el_cBool hf3 l _, _, _, _ => fun hΔ _ => .el_cBool hf3 l hΔ
    | _, _, _, _, _, _, .el_cNat hf3 l _, _, _, _ => fun hΔ _ => .el_cNat hf3 l hΔ
    | _, _, _, _, _, _, .el_cU hf3 hjl _, _, _, _ => fun hΔ _ => .el_cU hf3 hjl hΔ
    | _, _, _, _, _, _, .el_cSum hf3 ha hb, _, _, _ => fun hΔ hρ => .el_cSum hf3 (ha.tren hΔ hρ) (hb.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cPi hf3 ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .el_cPi hf3 ha' (hb.tren (.snoc hΔ (.el hf3 ha')) (hρ.lift _))
    | _, _, _, _, _, _, .el_cSigma hf3 ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .el_cSigma hf3 ha' (hb.tren (.snoc hΔ (.el hf3 ha')) (hρ.lift _))
    | _, _, _, _, _, _, .el_cPathP hf3 ha h0 h1, _, _, _ => fun hΔ hρ => by
        have ha' := ha.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; change HasTypeFrag f3 S _ _ _ (.el (Tm.tren _ _)) at h0'; rw [Tm.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; change HasTypeFrag f3 S _ _ _ (.el (Tm.tren _ _)) at h1'; rw [Tm.dsubst1_tren] at h1'
        exact .el_cPathP hf3 ha' h0' h1'
    | _, _, _, _, _, _, .el_cGlue hf3 ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .el_cGlue hf3 (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, .el_lift hf3 ha, _, _, _ => fun hΔ hρ => .el_lift hf3 (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .glue_face hf3 hφ hT hB he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glue_face hf3 hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
    | _, _, _, _, _, _, .glue_cong hf3 hφ hT hB he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glue_cong hf3 hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
    | _, _, _, _, _, _, .sum_inj_l hf3 h, _, _, _ => fun hΔ hρ => .sum_inj_l hf3 (h.tren hΔ hρ)
    | _, _, _, _, _, _, .sum_inj_r hf3 h, _, _, _ => fun hΔ hρ => .sum_inj_r hf3 (h.tren hΔ hρ)
    | _, _, _, _, _, _, .pi_inj_dom hf3 h, _, _, _ => fun hΔ hρ => .pi_inj_dom hf3 (h.tren hΔ hρ)
    | _, _, _, _, _, _, .pi_inj_cod hf3 h ha, _, _, _ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren, Ty.tsubst1_tren]; exact .pi_inj_cod hf3 (h.tren hΔ hρ) (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .sigma_inj_dom hf3 h, _, _, _ => fun hΔ hρ => .sigma_inj_dom hf3 (h.tren hΔ hρ)
    | _, _, _, _, _, _, .sigma_inj_cod hf3 h ha, _, _, _ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren, Ty.tsubst1_tren]; exact .sigma_inj_cod hf3 (h.tren hΔ hρ) (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .pathP_inj_ty hf3 r h, _, _, _ => fun hΔ hρ => by
        rw [Ty.dsubst1_tren, Ty.dsubst1_tren]; exact .pathP_inj_ty hf3 r (h.tren hΔ hρ)
    | _, _, _, _, _, _, .u_pred_inj hf3 h, _, _, _ => fun hΔ hρ => .u_pred_inj hf3 (h.tren hΔ hρ)
    | _, _, _, _, _, _, .u_succ_cong hf3 h, _, _, _ => fun hΔ hρ => .u_succ_cong hf3 (h.tren hΔ hρ)

  theorem TmEqFrag.tren {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEqFrag f3 S Φ Γ t u A → ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}, CtxWfFrag f3 S Φ Δ → RenValid Δ Γ ρ → TmEqFrag f3 S Φ Δ (t.tren ρ) (u.tren ρ) (A.tren ρ)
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
        change HasTypeFrag f3 S _ _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec_zero hC' hz' hs'
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst2_tren, Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hC') ((hρ.lift .nat).lift _)
        change HasTypeFrag f3 S _ _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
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
    | _, _, _, _, _, _, _, .emptyRec_fhcom hC ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_emptyRec_fhcom ρ (hC.tren (.snoc hΔ (.empty hΔ)) (hρ.lift .empty))
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .boolRec_fhcom hC ht hb hcap h0 h1, _, _, ρ => fun hΔ hρ =>
        tren_mk_boolRec_fhcom ρ (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool))
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
          (h0.tren hΔ hρ) (h1.tren hΔ hρ)
    | _, _, _, _, _, _, _, .natRec_fhcom hC hz hs ht hb hcap, _, _, ρ => fun hΔ hρ =>
        let hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        tren_mk_natRec_fhcom ρ hC' (hz.tren hΔ hρ)
          (hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hC') ((hρ.lift .nat).lift _))
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .sumRec_fhcom (A := A0) (B := B0) hA hB hC hu hv ht hb hcap, _, _, ρ => fun hΔ hρ =>
        let hA' := hA.tren hΔ hρ
        let hB' := hB.tren hΔ hρ
        tren_mk_sumRec_fhcom ρ hA' hB' (hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A0 B0)))
          (hu.tren (.snoc hΔ hA') (hρ.lift A0)) (hv.tren (.snoc hΔ hB') (hρ.lift B0))
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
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
        change TmEqFrag f3 S _ _ (Tm.tren (TRen.lift2 ρ) _) (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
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
    | _, _, _, _, _, _, _, .com_glue hf3 hT hB he ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_glue ρ hf3 (hT.tren (hΔ.dshift.faceCons _) hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (he.tren (hΔ.dshift.faceCons _) hρ.dshift) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_u hf3 _ ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_u ρ hf3 hΔ (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .lift_cEmpty hf3 l _, _, _, _ => fun hΔ _ => .lift_cEmpty hf3 l hΔ
    | _, _, _, _, _, _, _, .lift_cUnit hf3 l _, _, _, _ => fun hΔ _ => .lift_cUnit hf3 l hΔ
    | _, _, _, _, _, _, _, .lift_cBool hf3 l _, _, _, _ => fun hΔ _ => .lift_cBool hf3 l hΔ
    | _, _, _, _, _, _, _, .lift_cNat hf3 l _, _, _, _ => fun hΔ _ => .lift_cNat hf3 l hΔ
    | _, _, _, _, _, _, _, .lift_cU hf3 hjl _, _, _, _ => fun hΔ _ => .lift_cU hf3 hjl hΔ
    | _, _, _, _, _, _, _, .lift_cSum hf3 ha hb, _, _, _ => fun hΔ hρ => .lift_cSum hf3 (ha.tren hΔ hρ) (hb.tren hΔ hρ)
    | _, _, _, _, _, _, _, .lift_cPi hf3 ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .lift_cPi hf3 ha' (hb.tren (.snoc hΔ (.el hf3 ha')) (hρ.lift _))
    | _, _, _, _, _, _, _, .lift_cSigma hf3 ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .lift_cSigma hf3 ha' (hb.tren (.snoc hΔ (.el hf3 ha')) (hρ.lift _))
    | _, _, _, _, _, _, _, .lift_cPathP hf3 ha h0 h1, _, _, _ => fun hΔ hρ => by
        have ha' := ha.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; change HasTypeFrag f3 S _ _ _ (.el (Tm.tren _ _)) at h0'; rw [Tm.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; change HasTypeFrag f3 S _ _ _ (.el (Tm.tren _ _)) at h1'; rw [Tm.dsubst1_tren] at h1'
        exact .lift_cPathP hf3 ha' h0' h1'
    | _, _, _, _, _, _, _, .lift_cGlue hf3 ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .lift_cGlue hf3 (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, _, .cGlue_face hf3 hφ ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .cGlue_face hf3 hφ (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, _, .glueTm_face hf3 hφ hT hB he ht ha hbd, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glueTm_face hf3 hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (ht.tren (hΔ.faceCons _) hρ) (ha.tren hΔ hρ) (hbd.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .unglue_face hf3 hφ hT hB he hg, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .unglue_face hf3 hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he' (hg.tren hΔ hρ)
    | _, _, _, _, _, _, _, .unglue_beta hf3 hT hB he ht ha hbd, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .unglue_beta hf3 (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (ht.tren (hΔ.faceCons _) hρ) (ha.tren hΔ hρ) (hbd.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .glue_eta hf3 hT hB he hg1 hg2 hface hung, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glue_eta hf3 (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (hg1.tren hΔ hρ) (hg2.tren hΔ hρ) (hface.tren (hΔ.faceCons _) hρ) (hung.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cSum_cong hf3 ha hb, _, _, _ => fun hΔ hρ => .cSum_cong hf3 (ha.tren hΔ hρ) (hb.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cPi_cong hf3 hawf ha hb, _, _, _ => fun hΔ hρ =>
        let hawf' := hawf.tren hΔ hρ
        .cPi_cong hf3 hawf' (ha.tren hΔ hρ) (hb.tren (.snoc hΔ (.el hf3 hawf')) (hρ.lift _))
    | _, _, _, _, _, _, _, .cSigma_cong hf3 hawf ha hb, _, _, _ => fun hΔ hρ =>
        let hawf' := hawf.tren hΔ hρ
        .cSigma_cong hf3 hawf' (ha.tren hΔ hρ) (hb.tren (.snoc hΔ (.el hf3 hawf')) (hρ.lift _))
    | _, _, _, _, _, _, _, .cPathP_cong hf3 ha h0 h1, _, _, _ => fun hΔ hρ => by
        have ha' := ha.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; change TmEqFrag f3 S _ _ _ _ (.el (Tm.tren _ _)) at h0'; rw [Tm.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; change TmEqFrag f3 S _ _ _ _ (.el (Tm.tren _ _)) at h1'; rw [Tm.dsubst1_tren] at h1'
        exact .cPathP_cong hf3 ha' h0' h1'
    | _, _, _, _, _, _, _, .cGlue_cong hf3 hφ ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .cGlue_cong hf3 hφ (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, _, .lift_cong hf3 ha, _, _, _ => fun hΔ hρ => .lift_cong hf3 (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .glueTm_cong hf3 hφ hT hB he ht ha hbd, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glueTm_cong hf3 hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (ht.tren (hΔ.faceCons _) hρ) (ha.tren hΔ hρ) (hbd.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .unglue_cong hf3 hφ hT hB he hg, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .unglue_cong hf3 hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he' (hg.tren hΔ hρ)
end

theorem TyWfFrag.tshift {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hΓ : CtxWfFrag f3 S Φ Γ) (hA : TyWfFrag f3 S Φ Γ A) (hB : TyWfFrag f3 S Φ Γ B) :
    TyWfFrag f3 S Φ (.snoc Γ A) B.tshift :=
  hB.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem HasTypeFrag.tshift {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {t : Tm d n}
    (hΓ : CtxWfFrag f3 S Φ Γ) (hA : TyWfFrag f3 S Φ Γ A) (ht : HasTypeFrag f3 S Φ Γ t B) :
    HasTypeFrag f3 S Φ (.snoc Γ A) t.tshift B.tshift :=
  ht.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem TyEqFrag.tshift {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B B' : Ty d n}
    (hΓ : CtxWfFrag f3 S Φ Γ) (hA : TyWfFrag f3 S Φ Γ A) (hB : TyEqFrag f3 S Φ Γ B B') :
    TyEqFrag f3 S Φ (.snoc Γ A) B.tshift B'.tshift :=
  hB.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem TmEqFrag.tshift {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {t u : Tm d n}
    (hΓ : CtxWfFrag f3 S Φ Γ) (hA : TyWfFrag f3 S Φ Γ A) (h : TmEqFrag f3 S Φ Γ t u B) :
    TmEqFrag f3 S Φ (.snoc Γ A) t.tshift u.tshift B.tshift :=
  h.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem TyWfFrag.closedShift {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty 0 0}
    (hΓ : CtxWfFrag f3 S Φ Γ) (hA : TyWfFrag f3 S [] .nil A) : TyWfFrag f3 S Φ Γ A.closedShift := by
  have h1 : TyWfFrag f3 S [] (Ctx.nil (d := d)) (A.dsubst DSub.closed) := hA.dsubst DSub.closed
  have h2 : TyWfFrag f3 S Φ (Ctx.nil (d := d)) (A.dsubst DSub.closed) := h1.faceCut (FaceEntails.empty Φ)
  exact h2.tren hΓ (fun x => Fin.elim0 x)

theorem HasTypeFrag.closedShift {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm 0 0} {A : Ty 0 0}
    (hΓ : CtxWfFrag f3 S Φ Γ) (ht : HasTypeFrag f3 S [] .nil t A) : HasTypeFrag f3 S Φ Γ t.closedShift A.closedShift := by
  have h1 : HasTypeFrag f3 S [] (Ctx.nil (d := d)) (t.dsubst DSub.closed) (A.dsubst DSub.closed) :=
    ht.dsubst DSub.closed
  have h2 : HasTypeFrag f3 S Φ (Ctx.nil (d := d)) (t.dsubst DSub.closed) (A.dsubst DSub.closed) :=
    h1.faceCut (FaceEntails.empty Φ)
  exact h2.tren hΓ (fun x => Fin.elim0 x)

/-! ## 6. Parallel Term Substitution Stability (`tsubst`, `tsubst1`, `tsubst2`) -/

/-- A parallel term substitution `γ : Δ → Γ` maps every variable in `Γ` to a well-typed term in `Δ`. -/
def SubValidFrag (f3 : Bool) (S : Sig) {d m n : Nat} (Φ : FaceCtx d) (Δ : Ctx d m) (Γ : Ctx d n) (γ : TSub d m n) : Prop :=
  ∀ x : Fin n, HasTypeFrag f3 S Φ Δ (γ x) ((Γ.lookup x).tsubst γ)

theorem SubValidFrag.faceCut {f3 : Bool} {S : Sig} {d m n : Nat} {Φ Ψ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ : TSub d m n}
    (hγ : SubValidFrag f3 S Φ Δ Γ γ) (hΨ : FaceEntails Ψ Φ) : SubValidFrag f3 S Ψ Δ Γ γ :=
  fun x => (hγ x).faceCut hΨ

theorem SubValidFrag.faceCons {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ : TSub d m n} (φ : Cof d)
    (hγ : SubValidFrag f3 S Φ Δ Γ γ) : SubValidFrag f3 S (φ :: Φ) Δ Γ γ :=
  hγ.faceCut (FaceEntails.tail Φ φ)

theorem SubValidFrag.lift {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m} {Γ : Ctx d n}
    {γ : TSub d m n}
    (hΔ : CtxWfFrag f3 S Φ Δ) (hγ : SubValidFrag f3 S Φ Δ Γ γ) (A : Ty d n) (hAγ : TyWfFrag f3 S Φ Δ (A.tsubst γ)) :
    SubValidFrag f3 S Φ (.snoc Δ (A.tsubst γ)) (.snoc Γ A) (TSub.lift γ) := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [Ctx.lookup_zero, TSub.lift, Fin.cases_zero, ← Ty.tshift_tsubst]
    exact HasTypeFrag.var (.snoc hΔ hAγ) 0
  · simp only [Ctx.lookup_succ, TSub.lift, Fin.cases_succ, ← Ty.tshift_tsubst]
    exact (hγ j).tshift hΔ hAγ

theorem SubValidFrag.dshift {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m} {Γ : Ctx d n}
    {γ : TSub d m n} (hγ : SubValidFrag f3 S Φ Δ Γ γ) :
    SubValidFrag f3 S Φ.dshift Δ.dshift Γ.dshift (TSub.dshift γ) := by
  intro x
  simp only [Ctx.dshift, Ctx.lookup_dsubst, TSub.dshift, ← Ty.tsubst_dsubst_comm]
  exact (hγ x).dsubst DSub.shift

theorem SubValidFrag.single {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {u : Tm d n}
    (hΓ : CtxWfFrag f3 S Φ Γ) (hu : HasTypeFrag f3 S Φ Γ u A) :
    SubValidFrag f3 S Φ Γ (.snoc Γ A) (TSub.single u) := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasTypeFrag f3 S Φ Γ u (A.tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact hu
  · change HasTypeFrag f3 S Φ Γ (.var j) ((Γ.lookup j).tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact HasTypeFrag.var hΓ j

theorem SubValidFrag.pair2 {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {u1 u0 : Tm d n}
    (hΓ : CtxWfFrag f3 S Φ Γ) (h1 : HasTypeFrag f3 S Φ Γ u1 A) (h0 : HasTypeFrag f3 S Φ Γ u0 (B.tsubst1 u1)) :
    SubValidFrag f3 S Φ Γ (.snoc (.snoc Γ A) B) (TSub.pair2 u1 u0) := by
  intro x
  refine Fin.cases ?_ (fun y => ?_) x
  · change HasTypeFrag f3 S Φ Γ u0 (B.tshift.tsubst (TSub.pair2 u1 u0))
    rw [Ty.tshift, Ty.tsubst_tren]
    have hsub : (fun z : Fin (n + 1) => TSub.pair2 u1 u0 (TRen.shift z)) = TSub.single u1 := by
      funext z; refine Fin.cases rfl (fun _ => rfl) z
    rw [hsub]
    exact h0
  · refine Fin.cases ?_ (fun j => ?_) y
    · change HasTypeFrag f3 S Φ Γ u1 (A.tshift.tshift.tsubst (TSub.pair2 u1 u0))
      rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tsubst_tren]
      have hsub : (fun z : Fin n => TSub.pair2 u1 u0 (TRen.comp TRen.shift TRen.shift z)) = TSub.id := by
        funext z; rfl
      rw [hsub, Ty.tsubst_id]
      exact h1
    · change HasTypeFrag f3 S Φ Γ (.var j) ((Γ.lookup j).tshift.tshift.tsubst (TSub.pair2 u1 u0))
      rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tsubst_tren]
      have hsub : (fun z : Fin n => TSub.pair2 u1 u0 (TRen.comp TRen.shift TRen.shift z)) = TSub.id := by
        funext z; rfl
      rw [hsub, Ty.tsubst_id]
      exact HasTypeFrag.var hΓ j

private theorem tsubst_mk_com {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((A.dsubst1 r).tsubst γ)) :
    HasTypeFrag f3 S Φ Δ ((Tm.com A r r' φ t b).tsubst γ) ((A.dsubst1 r').tsubst γ) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com hA ht hb hcap

private theorem tsubst_mk_fhcom {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hA : TyWfFrag f3 S Φ Δ (A.tsubst γ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) (A.tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (A.tsubst γ)) :
    HasTypeFrag f3 S Φ Δ ((Tm.fhcom A r r' φ t b).tsubst γ) (A.tsubst γ) := by
  have hd' : (A.tsubst γ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tsubst]; exact hd
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .fhcom hd' hA ht hb hcap

private theorem tsubst_mk_com_refl {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hrr' : CofEntails Φ (.ceq r r')) (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((A.dsubst1 r).tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com A r r' φ t b).tsubst γ) (b.tsubst γ) ((A.dsubst1 r').tsubst γ) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_refl hrr' hA ht hb hcap

private theorem tsubst_mk_com_face {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hφ : CofEntails Φ φ) (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((A.dsubst1 r).tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com A r r' φ t b).tsubst γ) ((t.dsubst1 r').tsubst γ) ((A.dsubst1 r').tsubst γ) := by
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_face hφ hA ht hb hcap

private theorem tsubst_mk_com_fhcom {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hA : TyWfFrag f3 S Φ Δ (A.tsubst γ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) (A.tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (A.tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com A.dshift r r' φ t b).tsubst γ) ((Tm.fhcom A r r' φ t b).tsubst γ) (A.tsubst γ) := by
  simp only [Tm.tsubst, ← Ty.dshift_tsubst]
  have hd' : (A.tsubst γ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tsubst]; exact hd
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .com_fhcom hd' hA ht hb hcap

private theorem tsubst_mk_fhcom_refl {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hrr' : CofEntails Φ (.ceq r r')) (hA : TyWfFrag f3 S Φ Δ (A.tsubst γ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) (A.tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (A.tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.fhcom A r r' φ t b).tsubst γ) (b.tsubst γ) (A.tsubst γ) := by
  have hd' : (A.tsubst γ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tsubst]; exact hd
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .fhcom_refl hd' hrr' hA ht hb hcap

private theorem tsubst_mk_fhcom_face {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hφ : CofEntails Φ φ) (hA : TyWfFrag f3 S Φ Δ (A.tsubst γ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) (A.tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (A.tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.fhcom A r r' φ t b).tsubst γ) ((t.dsubst1 r').tsubst γ) (A.tsubst γ) := by
  rw [Tm.dsubst1_tsubst]
  have hd' : (A.tsubst γ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tsubst]; exact hd
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .fhcom_face hd' hφ hA ht hb hcap

private theorem tsubst_mk_com_cong {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hA : TyEqFrag f3 S Φ.dshift Δ.dshift (A.tsubst γ.dshift) (A'.tsubst γ.dshift))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEqFrag f3 S (φ1.dshift :: Φ.dshift) Δ.dshift (t1.tsubst γ.dshift) (t2.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hb : TmEqFrag f3 S Φ Δ (b1.tsubst γ) (b2.tsubst γ) ((A.dsubst1 r1).tsubst γ))
    (hcap : TmEqFrag f3 S (φ1 :: Φ) Δ ((t1.dsubst1 r1).tsubst γ) (b1.tsubst γ) ((A.dsubst1 r1).tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com A r1 r1' φ1 t1 b1).tsubst γ) ((Tm.com A' r2 r2' φ2 t2 b2).tsubst γ)
      ((A.dsubst1 r1').tsubst γ) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_cong hA hr hr' hφ ht hb hcap

private theorem tsubst_mk_fhcom_cong {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hd1 : A.isDiscreteHead = true) (hd2 : A'.isDiscreteHead = true)
    (hA : TyEqFrag f3 S Φ Δ (A.tsubst γ) (A'.tsubst γ))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEqFrag f3 S (φ1.dshift :: Φ.dshift) Δ.dshift (t1.tsubst γ.dshift) (t2.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : TmEqFrag f3 S Φ Δ (b1.tsubst γ) (b2.tsubst γ) (A.tsubst γ))
    (hcap : TmEqFrag f3 S (φ1 :: Φ) Δ ((t1.dsubst1 r1).tsubst γ) (b1.tsubst γ) (A.tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.fhcom A r1 r1' φ1 t1 b1).tsubst γ) ((Tm.fhcom A' r2 r2' φ2 t2 b2).tsubst γ) (A.tsubst γ) := by
  have hd1' : (A.tsubst γ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tsubst]; exact hd1
  have hd2' : (A'.tsubst γ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tsubst]; exact hd2
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .fhcom_cong hd1' hd2' hA hr hr' hφ ht hb hcap

private theorem tsubst_mk_com_pi {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (hB : TyWfFrag f3 S Φ.dshift (.snoc Δ.dshift (A.tsubst γ.dshift)) (B.tsubst (TSub.lift γ.dshift)))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.pi A B).tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com (.pi A B) r r' φ t b).tsubst γ) ((comPiReduct A B r r' φ t b).tsubst γ)
      ((Ty.pi (A.dsubst1 r') (B.dsubst1 r')).tsubst γ) := by
  rw [comPiReduct_tsubst]
  simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift]
  simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift] at hb
  simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift] at hcap
  exact .com_pi hA hB ht hb hcap

private theorem tsubst_mk_com_sigma {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (hB : TyWfFrag f3 S Φ.dshift (.snoc Δ.dshift (A.tsubst γ.dshift)) (B.tsubst (TSub.lift γ.dshift)))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sigma A B).tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com (.sigma A B) r r' φ t b).tsubst γ) ((comSigmaReduct A B r r' φ t b).tsubst γ)
      ((Ty.sigma (A.dsubst1 r') (B.dsubst1 r')).tsubst γ) := by
  rw [comSigmaReduct_tsubst]
  simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift]
  simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift] at hb
  simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift] at hcap
  exact .com_sigma hA hB ht hb hcap

private theorem tsubst_mk_com_pathP {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S Φ.dshift.dshift Δ.dshift.dshift (A.tsubst γ.dshift.dshift))
    (ha0 : HasTypeFrag f3 S Φ.dshift Δ.dshift (a0.tsubst γ.dshift) ((A.dsubst1 .zero).tsubst γ.dshift))
    (ha1 : HasTypeFrag f3 S Φ.dshift Δ.dshift (a1.tsubst γ.dshift) ((A.dsubst1 .one).tsubst γ.dshift))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.pathP A a0 a1).tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) (((Ty.pathP A a0 a1).dsubst1 r).tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (((Ty.pathP A a0 a1).dsubst1 r).tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com (.pathP A a0 a1) r r' φ t b).tsubst γ) ((comPathPReduct A a0 a1 r r' φ t b).tsubst γ)
      (((Ty.pathP A a0 a1).dsubst1 r').tsubst γ) := by
  rw [comPathPReduct_tsubst, Ty.dsubst1_tsubst]
  rw [Ty.dsubst1_tsubst] at ha0 ha1 hb
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_pathP hA ha0 ha1 ht hb hcap

private theorem tsubst_mk_com_sum_inl {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (hB : TyWfFrag f3 S Φ.dshift Δ.dshift (B.tsubst γ.dshift))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).tsubst γ.dshift))
    (ht0 : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hteq : TmEqFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Tm.inl t0).tsubst γ.dshift) ((Ty.sum A B).tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hb0 : HasTypeFrag f3 S Φ Δ (b0.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hbeq : TmEqFrag f3 S Φ Δ (b.tsubst γ) ((Tm.inl b0).tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap0 : TmEqFrag f3 S (φ :: Φ) Δ ((t0.dsubst1 r).tsubst γ) (b0.tsubst γ) ((A.dsubst1 r).tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com (.sum A B) r r' φ t b).tsubst γ) ((Tm.inl (.com A r r' φ t0 b0)).tsubst γ)
      ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
  simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb hbeq
  rw [Ty.dsubst1_tsubst] at hb0
  simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap0
  exact .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tsubst_mk_com_sum_inr {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWfFrag f3 S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (hB : TyWfFrag f3 S Φ.dshift Δ.dshift (B.tsubst γ.dshift))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).tsubst γ.dshift))
    (ht0 : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tsubst γ.dshift) (B.tsubst γ.dshift))
    (hteq : TmEqFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Tm.inr t0).tsubst γ.dshift) ((Ty.sum A B).tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hb0 : HasTypeFrag f3 S Φ Δ (b0.tsubst γ) ((B.dsubst1 r).tsubst γ))
    (hbeq : TmEqFrag f3 S Φ Δ (b.tsubst γ) ((Tm.inr b0).tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap0 : TmEqFrag f3 S (φ :: Φ) Δ ((t0.dsubst1 r).tsubst γ) (b0.tsubst γ) ((B.dsubst1 r).tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.com (.sum A B) r r' φ t b).tsubst γ) ((Tm.inr (.com B r r' φ t0 b0)).tsubst γ)
      ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
  simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb hbeq
  rw [Ty.dsubst1_tsubst] at hb0
  simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap0
  exact .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tsubst_mk_fhcom_inl {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWfFrag f3 S Φ Δ (A.tsubst γ)) (hB : TyWfFrag f3 S Φ Δ (B.tsubst γ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (ht0 : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hteq : TmEqFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Tm.inl t0).tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hb0 : HasTypeFrag f3 S Φ Δ (b0.tsubst γ) (A.tsubst γ))
    (hbeq : TmEqFrag f3 S Φ Δ (b.tsubst γ) ((Tm.inl b0).tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap0 : TmEqFrag f3 S (φ :: Φ) Δ ((t0.dsubst1 r).tsubst γ) (b0.tsubst γ) (A.tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.fhcom (.sum A B) r r' φ t b).tsubst γ) ((Tm.inl (.com A.dshift r r' φ t0 b0)).tsubst γ)
      ((Ty.sum A B).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, ← Ty.dshift_tsubst]
  rw [← Ty.dshift_tsubst] at ht ht0 hteq
  rw [Tm.dsubst1_tsubst] at hcap hcap0
  exact .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tsubst_mk_fhcom_inr {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWfFrag f3 S Φ Δ (A.tsubst γ)) (hB : TyWfFrag f3 S Φ Δ (B.tsubst γ))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (ht0 : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tsubst γ.dshift) (B.dshift.tsubst γ.dshift))
    (hteq : TmEqFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Tm.inr t0).tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hb0 : HasTypeFrag f3 S Φ Δ (b0.tsubst γ) (B.tsubst γ))
    (hbeq : TmEqFrag f3 S Φ Δ (b.tsubst γ) ((Tm.inr b0).tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap0 : TmEqFrag f3 S (φ :: Φ) Δ ((t0.dsubst1 r).tsubst γ) (b0.tsubst γ) (B.tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.fhcom (.sum A B) r r' φ t b).tsubst γ) ((Tm.inr (.com B.dshift r r' φ t0 b0)).tsubst γ)
      ((Ty.sum A B).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, ← Ty.dshift_tsubst]
  rw [← Ty.dshift_tsubst] at ht ht0 hteq
  rw [Tm.dsubst1_tsubst] at hcap hcap0
  exact .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tsubst_mk_emptyRec_fhcom {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {C : Ty d (n + 1)} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hC : TyWfFrag f3 S Φ (.snoc Δ .empty) (C.tsubst (TSub.lift γ)))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) .empty)
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) .empty)
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) .empty) :
    TmEqFrag f3 S Φ Δ ((Tm.emptyRec C (.fhcom .empty r r' φ t b)).tsubst γ)
      ((Tm.com (C.dshift.tsubst1 (fhcomFill .empty r φ t b)) r r' φ
        (.emptyRec C.dshift t) (.emptyRec C b)).tsubst γ)
      ((C.tsubst1 (.fhcom .empty r r' φ t b)).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← Ty.dshift_tsubst, fhcomFill_tsubst]
  rw [Tm.dsubst1_tsubst] at hcap
  exact .emptyRec_fhcom hC ht hb hcap

private theorem tsubst_mk_boolRec_fhcom {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {C : Ty d (n + 1)} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b u0 u1 : Tm d n}
    (hC : TyWfFrag f3 S Φ (.snoc Δ .bool) (C.tsubst (TSub.lift γ)))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) .bool)
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) .bool)
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) .bool)
    (h0 : HasTypeFrag f3 S Φ Δ (u0.tsubst γ) ((C.tsubst1 .true).tsubst γ))
    (h1 : HasTypeFrag f3 S Φ Δ (u1.tsubst γ) ((C.tsubst1 .false).tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.boolRec C (.fhcom .bool r r' φ t b) u0 u1).tsubst γ)
      ((Tm.com (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) r r' φ
        (.boolRec C.dshift t u0.dshift u1.dshift) (.boolRec C b u0 u1)).tsubst γ)
      ((C.tsubst1 (.fhcom .bool r r' φ t b)).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← Ty.dshift_tsubst, ← Tm.dshift_tsubst, fhcomFill_tsubst]
  rw [Tm.dsubst1_tsubst] at hcap
  rw [Ty.tsubst1_tsubst] at h0 h1
  exact .boolRec_fhcom hC ht hb hcap h0 h1

private theorem tsubst_mk_natRec_fhcom {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hC : TyWfFrag f3 S Φ (.snoc Δ .nat) (C.tsubst (TSub.lift γ)))
    (hz : HasTypeFrag f3 S Φ Δ (z.tsubst γ) ((C.tsubst1 .zero).tsubst γ))
    (hs : HasTypeFrag f3 S Φ (.snoc (.snoc Δ .nat) (C.tsubst (TSub.lift γ)))
      (s.tsubst (TSub.lift (TSub.lift γ))) ((C.tsubst TSub.natStep).tsubst (TSub.lift (TSub.lift γ))))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) .nat)
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) .nat)
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) .nat) :
    TmEqFrag f3 S Φ Δ ((Tm.natRec C z s (.fhcom .nat r r' φ t b)).tsubst γ)
      ((Tm.com (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) r r' φ
        (.natRec C.dshift z.dshift s.dshift t) (.natRec C z s b)).tsubst γ)
      ((C.tsubst1 (.fhcom .nat r r' φ t b)).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← tsub_dshift_lift2,
    ← Ty.dshift_tsubst, ← Tm.dshift_tsubst, fhcomFill_tsubst]
  rw [Ty.tsubst1_tsubst] at hz
  change HasTypeFrag f3 S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs
  rw [Ty.natStep_tsubst] at hs
  rw [Tm.dsubst1_tsubst] at hcap
  exact .natRec_fhcom hC hz hs ht hb hcap

private theorem tsubst_mk_sumRec_fhcom {f3 : Bool} {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty d n} {C : Ty d (n + 1)} {u v : Tm d (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWfFrag f3 S Φ Δ (A.tsubst γ)) (hB : TyWfFrag f3 S Φ Δ (B.tsubst γ))
    (hC : TyWfFrag f3 S Φ (.snoc Δ (.sum (A.tsubst γ) (B.tsubst γ))) (C.tsubst (TSub.lift γ)))
    (hu : HasTypeFrag f3 S Φ (.snoc Δ (A.tsubst γ)) (u.tsubst (TSub.lift γ)) ((C.tsubst TSub.inlSub).tsubst (TSub.lift γ)))
    (hv : HasTypeFrag f3 S Φ (.snoc Δ (B.tsubst γ)) (v.tsubst (TSub.lift γ)) ((C.tsubst TSub.inrSub).tsubst (TSub.lift γ)))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum A B).tsubst γ)) :
    TmEqFrag f3 S Φ Δ ((Tm.sumRec C u v (.fhcom (.sum A B) r r' φ t b)).tsubst γ)
      ((Tm.com (C.dshift.tsubst1 (fhcomFill (.sum A B) r φ t b)) r r' φ
        (.sumRec C.dshift u.dshift v.dshift t) (.sumRec C u v b)).tsubst γ)
      ((C.tsubst1 (.fhcom (.sum A B) r r' φ t b)).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, Ty.tsubst1_tsubst, ← tsub_dshift_lift,
    ← Ty.dshift_tsubst, ← Tm.dshift_tsubst, fhcomFill_tsubst]
  rw [Ty.inlSub_tsubst] at hu
  rw [Ty.inrSub_tsubst] at hv
  rw [← Ty.dshift_tsubst] at ht
  rw [Tm.dsubst1_tsubst] at hcap
  exact .sumRec_fhcom hA hB hC hu hv ht hb hcap

private theorem tsubst_mk_com_glue {f3 : Bool} {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hf3 : f3 = true)
    (hT : TyWfFrag f3 S (α :: Φ.dshift) Δ.dshift (T.tsubst γ.dshift))
    (hB : TyWfFrag f3 S Φ.dshift Δ.dshift (B.tsubst γ.dshift))
    (he : HasTypeFrag f3 S (α :: Φ.dshift) Δ.dshift (e.tsubst γ.dshift) ((equivTy T B).tsubst γ.dshift))
    (ht : HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.glue α T e B).tsubst γ.dshift))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) (((Ty.glue α T e B).dsubst1 r).tsubst γ))
    (hcap : TmEqFrag f3 S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (((Ty.glue α T e B).dsubst1 r).tsubst γ)) :
    TmEqFrag f3 S Φ Δ
      ((Tm.com (.glue α T e B) r r' φ t b).tsubst γ)
      ((comGlueReduct α T e B r r' φ t b).tsubst γ)
      (((Ty.glue α T e B).dsubst1 r').tsubst γ) := by
  rw [Ty.dsubst1_tsubst, comGlueReduct_tsubst]
  rw [equivTy_tsubst] at he
  rw [Ty.dsubst1_tsubst] at hb
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_glue hf3 hT hB he ht hb hcap

private theorem tsubst_mk_com_u {f3 : Bool} {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {l : Nat}
    {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hf3 : f3 = true)
    (hΔ : CtxWfFrag f3 S Φ Δ)
    (ht : HasTypeFrag f3 S (α.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (.u l))
    (hb : HasTypeFrag f3 S Φ Δ (b.tsubst γ) (.u l))
    (hcap : TmEqFrag f3 S (α :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (.u l)) :
    TmEqFrag f3 S Φ Δ
      ((Tm.com (.u l) r r' α t b).tsubst γ)
      ((comUReduct r r' α t b).tsubst γ)
      (.u l) := by
  rw [comUReduct_tsubst]
  rw [Tm.dsubst1_tsubst] at hcap
  exact .com_u hf3 hΔ ht hb hcap

set_option maxHeartbeats 1200000 in
mutual
  theorem TyWfFrag.tsubst {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWfFrag f3 S Φ Γ A → ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}, CtxWfFrag f3 S Φ Δ → SubValidFrag f3 S Φ Δ Γ γ → TyWfFrag f3 S Φ Δ (A.tsubst γ)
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
    | _, _, _, _, _, .u hf3 l _, _, _, _ => fun hΔ _ => .u hf3 l hΔ
    | _, _, _, _, _, .el hf3 ha, _, _, _ => fun hΔ hγ => .el hf3 (ha.tsubst hΔ hγ)
    | _, _, _, _, _, .glue hf3 hT hB he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glue hf3 (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'

  theorem HasTypeFrag.tsubst {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasTypeFrag f3 S Φ Γ t A → ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}, CtxWfFrag f3 S Φ Δ → SubValidFrag f3 S Φ Δ Γ γ → HasTypeFrag f3 S Φ Δ (t.tsubst γ) (A.tsubst γ)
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
        change HasTypeFrag f3 S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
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
    | _, _, _, _, _, _, .cEmpty hf3 l _, _, _, _ => fun hΔ _ => .cEmpty hf3 l hΔ
    | _, _, _, _, _, _, .cUnit hf3 l _, _, _, _ => fun hΔ _ => .cUnit hf3 l hΔ
    | _, _, _, _, _, _, .cBool hf3 l _, _, _, _ => fun hΔ _ => .cBool hf3 l hΔ
    | _, _, _, _, _, _, .cNat hf3 l _, _, _, _ => fun hΔ _ => .cNat hf3 l hΔ
    | _, _, _, _, _, _, .cU hf3 hjl _, _, _, _ => fun hΔ _ => .cU hf3 hjl hΔ
    | _, _, _, _, _, _, .cSum hf3 ha hb, _, _, _ => fun hΔ hγ => .cSum hf3 (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, .cPi (a := a0) hf3 ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .cPi hf3 ha' (hb.tsubst (.snoc hΔ (.el hf3 ha')) (hγ.lift hΔ (.el a0) (.el hf3 ha')))
    | _, _, _, _, _, _, .cSigma (a := a0) hf3 ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .cSigma hf3 ha' (hb.tsubst (.snoc hΔ (.el hf3 ha')) (hγ.lift hΔ (.el a0) (.el hf3 ha')))
    | _, _, _, _, _, _, .cPathP hf3 ha h0 h1, _, _, _ => fun hΔ hγ => by
        have ha' := ha.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; change HasTypeFrag f3 S _ _ _ (.el (Tm.tsubst _ _)) at h0'; rw [Tm.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; change HasTypeFrag f3 S _ _ _ (.el (Tm.tsubst _ _)) at h1'; rw [Tm.dsubst1_tsubst] at h1'
        exact .cPathP hf3 ha' h0' h1'
    | _, _, _, _, _, _, .cGlue hf3 ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .cGlue hf3 (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, .lift hf3 ha, _, _, _ => fun hΔ hγ => .lift hf3 (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .glueTm hf3 hT hB he ht ha hbd, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glueTm hf3 (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (ha.tsubst hΔ hγ) (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, .unglue hf3 hT hB he hg, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .unglue hf3 (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he' (hg.tsubst hΔ hγ)
    | _, _, _, _, _, _, .conv ht hAB, _, _, γ => fun hΔ hγ => .conv (ht.tsubst hΔ hγ) (hAB.tsubst hΔ hγ)

  theorem TyEqFrag.tsubst {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEqFrag f3 S Φ Γ A B → ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}, CtxWfFrag f3 S Φ Δ → SubValidFrag f3 S Φ Δ Γ γ → TyEqFrag f3 S Φ Δ (A.tsubst γ) (B.tsubst γ)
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
    | _, _, _, _, _, _, .el_cong hf3 ha, _, _, _ => fun hΔ hγ => .el_cong hf3 (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cEmpty hf3 l _, _, _, _ => fun hΔ _ => .el_cEmpty hf3 l hΔ
    | _, _, _, _, _, _, .el_cUnit hf3 l _, _, _, _ => fun hΔ _ => .el_cUnit hf3 l hΔ
    | _, _, _, _, _, _, .el_cBool hf3 l _, _, _, _ => fun hΔ _ => .el_cBool hf3 l hΔ
    | _, _, _, _, _, _, .el_cNat hf3 l _, _, _, _ => fun hΔ _ => .el_cNat hf3 l hΔ
    | _, _, _, _, _, _, .el_cU hf3 hjl _, _, _, _ => fun hΔ _ => .el_cU hf3 hjl hΔ
    | _, _, _, _, _, _, .el_cSum hf3 ha hb, _, _, _ => fun hΔ hγ => .el_cSum hf3 (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cPi (a := a0) hf3 ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .el_cPi hf3 ha' (hb.tsubst (.snoc hΔ (.el hf3 ha')) (hγ.lift hΔ (.el a0) (.el hf3 ha')))
    | _, _, _, _, _, _, .el_cSigma (a := a0) hf3 ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .el_cSigma hf3 ha' (hb.tsubst (.snoc hΔ (.el hf3 ha')) (hγ.lift hΔ (.el a0) (.el hf3 ha')))
    | _, _, _, _, _, _, .el_cPathP hf3 ha h0 h1, _, _, _ => fun hΔ hγ => by
        have ha' := ha.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; change HasTypeFrag f3 S _ _ _ (.el (Tm.tsubst _ _)) at h0'; rw [Tm.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; change HasTypeFrag f3 S _ _ _ (.el (Tm.tsubst _ _)) at h1'; rw [Tm.dsubst1_tsubst] at h1'
        exact .el_cPathP hf3 ha' h0' h1'
    | _, _, _, _, _, _, .el_cGlue hf3 ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .el_cGlue hf3 (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, .el_lift hf3 ha, _, _, _ => fun hΔ hγ => .el_lift hf3 (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .glue_face hf3 hφ hT hB he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glue_face hf3 hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, .glue_cong hf3 hφ hT hB he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glue_cong hf3 hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, .sum_inj_l hf3 h, _, _, _ => fun hΔ hγ => .sum_inj_l hf3 (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sum_inj_r hf3 h, _, _, _ => fun hΔ hγ => .sum_inj_r hf3 (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pi_inj_dom hf3 h, _, _, _ => fun hΔ hγ => .pi_inj_dom hf3 (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pi_inj_cod hf3 h ha, _, _, _ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst, Ty.tsubst1_tsubst]; exact .pi_inj_cod hf3 (h.tsubst hΔ hγ) (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sigma_inj_dom hf3 h, _, _, _ => fun hΔ hγ => .sigma_inj_dom hf3 (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sigma_inj_cod hf3 h ha, _, _, _ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst, Ty.tsubst1_tsubst]; exact .sigma_inj_cod hf3 (h.tsubst hΔ hγ) (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pathP_inj_ty hf3 r h, _, _, _ => fun hΔ hγ => by
        rw [Ty.dsubst1_tsubst, Ty.dsubst1_tsubst]; exact .pathP_inj_ty hf3 r (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .u_pred_inj hf3 h, _, _, _ => fun hΔ hγ => .u_pred_inj hf3 (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .u_succ_cong hf3 h, _, _, _ => fun hΔ hγ => .u_succ_cong hf3 (h.tsubst hΔ hγ)

  theorem TmEqFrag.tsubst {f3 : Bool} {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEqFrag f3 S Φ Γ t u A → ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}, CtxWfFrag f3 S Φ Δ → SubValidFrag f3 S Φ Δ Γ γ → TmEqFrag f3 S Φ Δ (t.tsubst γ) (u.tsubst γ) (A.tsubst γ)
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
        change HasTypeFrag f3 S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec_zero hC' hz' hs'
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht, _, _, γ => fun hΔ hγ => by
        rw [Tm.tsubst2_tsubst, Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hC')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hC')
        change HasTypeFrag f3 S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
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
    | _, _, _, _, _, _, _, .emptyRec_fhcom hC ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_emptyRec_fhcom γ (hC.tsubst (.snoc hΔ (.empty hΔ)) (hγ.lift hΔ .empty (.empty hΔ)))
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .boolRec_fhcom hC ht hb hcap h0 h1, _, _, γ => fun hΔ hγ =>
        tsubst_mk_boolRec_fhcom γ (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ)))
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .natRec_fhcom hC hz hs ht hb hcap, _, _, γ => fun hΔ hγ =>
        let hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        tsubst_mk_natRec_fhcom γ hC' (hz.tsubst hΔ hγ)
          (hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hC')
            ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hC'))
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .sumRec_fhcom (A := A0) (B := B0) hA hB hC hu hv ht hb hcap, _, _, γ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ hγ
        let hB' := hB.tsubst hΔ hγ
        tsubst_mk_sumRec_fhcom γ hA' hB'
          (hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A0 B0) (.sum hA' hB')))
          (hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')) (hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB'))
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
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
        change TmEqFrag f3 S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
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
    | _, _, _, _, _, _, _, .com_glue hf3 hT hB he ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_glue γ hf3 (hT.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hB.tsubst hΔ.dshift hγ.dshift)
          (he.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_u hf3 _ ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_u γ hf3 hΔ (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .lift_cEmpty hf3 l _, _, _, _ => fun hΔ _ => .lift_cEmpty hf3 l hΔ
    | _, _, _, _, _, _, _, .lift_cUnit hf3 l _, _, _, _ => fun hΔ _ => .lift_cUnit hf3 l hΔ
    | _, _, _, _, _, _, _, .lift_cBool hf3 l _, _, _, _ => fun hΔ _ => .lift_cBool hf3 l hΔ
    | _, _, _, _, _, _, _, .lift_cNat hf3 l _, _, _, _ => fun hΔ _ => .lift_cNat hf3 l hΔ
    | _, _, _, _, _, _, _, .lift_cU hf3 hjl _, _, _, _ => fun hΔ _ => .lift_cU hf3 hjl hΔ
    | _, _, _, _, _, _, _, .lift_cSum hf3 ha hb, _, _, _ => fun hΔ hγ => .lift_cSum hf3 (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .lift_cPi (a := a0) hf3 ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .lift_cPi hf3 ha' (hb.tsubst (.snoc hΔ (.el hf3 ha')) (hγ.lift hΔ (.el a0) (.el hf3 ha')))
    | _, _, _, _, _, _, _, .lift_cSigma (a := a0) hf3 ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .lift_cSigma hf3 ha' (hb.tsubst (.snoc hΔ (.el hf3 ha')) (hγ.lift hΔ (.el a0) (.el hf3 ha')))
    | _, _, _, _, _, _, _, .lift_cPathP hf3 ha h0 h1, _, _, _ => fun hΔ hγ => by
        have ha' := ha.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; change HasTypeFrag f3 S _ _ _ (.el (Tm.tsubst _ _)) at h0'; rw [Tm.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; change HasTypeFrag f3 S _ _ _ (.el (Tm.tsubst _ _)) at h1'; rw [Tm.dsubst1_tsubst] at h1'
        exact .lift_cPathP hf3 ha' h0' h1'
    | _, _, _, _, _, _, _, .lift_cGlue hf3 ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .lift_cGlue hf3 (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, _, .cGlue_face hf3 hφ ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .cGlue_face hf3 hφ (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, _, .glueTm_face hf3 hφ hT hB he ht ha hbd, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glueTm_face hf3 hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (ha.tsubst hΔ hγ) (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .unglue_face hf3 hφ hT hB he hg, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .unglue_face hf3 hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he' (hg.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .unglue_beta hf3 hT hB he ht ha hbd, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .unglue_beta hf3 (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (ha.tsubst hΔ hγ) (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .glue_eta hf3 hT hB he hg1 hg2 hface hung, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glue_eta hf3 (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (hg1.tsubst hΔ hγ) (hg2.tsubst hΔ hγ) (hface.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hung.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cSum_cong hf3 ha hb, _, _, _ => fun hΔ hγ => .cSum_cong hf3 (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cPi_cong (a := a0) hf3 hawf ha hb, _, _, _ => fun hΔ hγ =>
        let hawf' := hawf.tsubst hΔ hγ
        .cPi_cong hf3 hawf' (ha.tsubst hΔ hγ) (hb.tsubst (.snoc hΔ (.el hf3 hawf')) (hγ.lift hΔ (.el a0) (.el hf3 hawf')))
    | _, _, _, _, _, _, _, .cSigma_cong (a := a0) hf3 hawf ha hb, _, _, _ => fun hΔ hγ =>
        let hawf' := hawf.tsubst hΔ hγ
        .cSigma_cong hf3 hawf' (ha.tsubst hΔ hγ) (hb.tsubst (.snoc hΔ (.el hf3 hawf')) (hγ.lift hΔ (.el a0) (.el hf3 hawf')))
    | _, _, _, _, _, _, _, .cPathP_cong hf3 ha h0 h1, _, _, _ => fun hΔ hγ => by
        have ha' := ha.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; change TmEqFrag f3 S _ _ _ _ (.el (Tm.tsubst _ _)) at h0'; rw [Tm.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; change TmEqFrag f3 S _ _ _ _ (.el (Tm.tsubst _ _)) at h1'; rw [Tm.dsubst1_tsubst] at h1'
        exact .cPathP_cong hf3 ha' h0' h1'
    | _, _, _, _, _, _, _, .cGlue_cong hf3 hφ ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .cGlue_cong hf3 hφ (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, _, .lift_cong hf3 ha, _, _, _ => fun hΔ hγ => .lift_cong hf3 (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .glueTm_cong hf3 hφ hT hB he ht ha hbd, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glueTm_cong hf3 hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (ha.tsubst hΔ hγ) (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .unglue_cong hf3 hφ hT hB he hg, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .unglue_cong hf3 hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he' (hg.tsubst hΔ hγ)
end

theorem TyWfFrag.tsubst1 {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {u : Tm d n}
    (hΓ : CtxWfFrag f3 S Φ Γ) (hB : TyWfFrag f3 S Φ (.snoc Γ A) B) (hu : HasTypeFrag f3 S Φ Γ u A) :
    TyWfFrag f3 S Φ Γ (B.tsubst1 u) :=
  hB.tsubst hΓ (SubValidFrag.single hΓ hu)

theorem HasTypeFrag.tsubst1 {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t : Tm d (n + 1)} {u : Tm d n}
    (hΓ : CtxWfFrag f3 S Φ Γ) (ht : HasTypeFrag f3 S Φ (.snoc Γ A) t B) (hu : HasTypeFrag f3 S Φ Γ u A) :
    HasTypeFrag f3 S Φ Γ (t.tsubst1 u) (B.tsubst1 u) :=
  ht.tsubst hΓ (SubValidFrag.single hΓ hu)

theorem HasTypeFrag.tsubst2 {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {C : Ty d (n + 2)} {t : Tm d (n + 2)} {u1 u0 : Tm d n}
    (hΓ : CtxWfFrag f3 S Φ Γ) (ht : HasTypeFrag f3 S Φ (.snoc (.snoc Γ A) B) t C)
    (h1 : HasTypeFrag f3 S Φ Γ u1 A) (h0 : HasTypeFrag f3 S Φ Γ u0 (B.tsubst1 u1)) :
    HasTypeFrag f3 S Φ Γ (t.tsubst2 u1 u0) (C.tsubst2 u1 u0) :=
  ht.tsubst hΓ (SubValidFrag.pair2 hΓ h1 h0)

theorem TyEqFrag.tsubst1 {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B B' : Ty d (n + 1)} {u : Tm d n}
    (hΓ : CtxWfFrag f3 S Φ Γ) (hB : TyEqFrag f3 S Φ (.snoc Γ A) B B') (hu : HasTypeFrag f3 S Φ Γ u A) :
    TyEqFrag f3 S Φ Γ (B.tsubst1 u) (B'.tsubst1 u) :=
  hB.tsubst hΓ (SubValidFrag.single hΓ hu)

theorem TmEqFrag.tsubst1 {f3 : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t t' : Tm d (n + 1)} {u : Tm d n}
    (hΓ : CtxWfFrag f3 S Φ Γ) (ht : TmEqFrag f3 S Φ (.snoc Γ A) t t' B) (hu : HasTypeFrag f3 S Φ Γ u A) :
    TmEqFrag f3 S Φ Γ (t.tsubst1 u) (t'.tsubst1 u) (B.tsubst1 u) :=
  ht.tsubst hΓ (SubValidFrag.single hΓ hu)

/-! ## 7. Full `F3` Stability Exports (`f3 = true`) -/

abbrev SubValid := SubValidFrag true

theorem SubValid.single {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hu : HasType S Φ Γ u A) :
    SubValid S Φ Γ (.snoc Γ A) (TSub.single u) :=
  SubValidFrag.single hΓ hu

theorem SubValid.pair2 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {u1 u0 : Tm d n}
    (hΓ : CtxWf S Φ Γ) (h1 : HasType S Φ Γ u1 A) (h0 : HasType S Φ Γ u0 (B.tsubst1 u1)) :
    SubValid S Φ Γ (.snoc (.snoc Γ A) B) (TSub.pair2 u1 u0) :=
  SubValidFrag.pair2 hΓ h1 h0

theorem HasType.sigWeaken {S S' : Sig} (hS : SigPrefix S S')
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (h : HasType S Φ Γ t A) : HasType S' Φ Γ t A :=
  HasTypeFrag.sigWeaken hS h

theorem HasType.dsubst {S : Sig}
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (h : HasType S Φ Γ t A) {k : Nat} (σ : DSub k d) :
    HasType S (Φ.dsubst σ) (Γ.dsubst σ) (t.dsubst σ) (A.dsubst σ) :=
  HasTypeFrag.dsubst h σ

theorem HasType.tren {S : Sig}
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (h : HasType S Φ Γ t A) {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}
    (hΔ : CtxWf S Φ Δ) (hρ : RenValid Δ Γ ρ) :
    HasType S Φ Δ (t.tren ρ) (A.tren ρ) :=
  HasTypeFrag.tren h hΔ hρ

theorem HasType.tsubst {S : Sig}
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (h : HasType S Φ Γ t A) {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}
    (hΔ : CtxWf S Φ Δ) (hγ : SubValid S Φ Δ Γ γ) :
    HasType S Φ Δ (t.tsubst γ) (A.tsubst γ) :=
  HasTypeFrag.tsubst h hΔ hγ

theorem TyWf.tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) :
    TyWf S Φ (.snoc Γ A) B.tshift :=
  TyWfFrag.tshift hΓ hA hB

theorem HasType.tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {t : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (ht : HasType S Φ Γ t B) :
    HasType S Φ (.snoc Γ A) t.tshift B.tshift :=
  HasTypeFrag.tshift hΓ hA ht

theorem HasType.dsubst1_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A) (r : Dim d) :
    HasType S (φ :: Φ) Γ (t.dsubst1 r) (A.dsubst1 r) :=
  HasTypeFrag.dsubst1_face h r

theorem TyEq.dsubst {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S Φ Γ A B) {k : Nat} (σ : DSub k d) :
    TyEq S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ) (B.dsubst σ) :=
  TyEqFrag.dsubst h σ

theorem TyEq.tsubst {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S Φ Γ A B) {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}
    (hΔ : CtxWf S Φ Δ) (hγ : SubValid S Φ Δ Γ γ) :
    TyEq S Φ Δ (A.tsubst γ) (B.tsubst γ) :=
  TyEqFrag.tsubst h hΔ hγ

theorem TmEq.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (h : TmEq S Φ Γ t u A) : TmEq S Φ.dshift Γ.dshift t.dshift u.dshift A.dshift :=
  TmEqFrag.dshift h

theorem TmEq.dsubst {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (h : TmEq S Φ Γ t u A) {k : Nat} (σ : DSub k d) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (t.dsubst σ) (u.dsubst σ) (A.dsubst σ) :=
  TmEqFrag.dsubst h σ

theorem TmEq.tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {t u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (h : TmEq S Φ Γ t u B) :
    TmEq S Φ (.snoc Γ A) t.tshift u.tshift B.tshift :=
  TmEqFrag.tshift hΓ hA h

theorem TmEq.tsubst {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (h : TmEq S Φ Γ t u A) {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}
    (hΔ : CtxWf S Φ Δ) (hγ : SubValid S Φ Δ Γ γ) :
    TmEq S Φ Δ (t.tsubst γ) (u.tsubst γ) (A.tsubst γ) :=
  TmEqFrag.tsubst h hΔ hγ

end Feijoa.Rules
