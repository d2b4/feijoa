import Feijoa.Rules.Judgments

/-!
# Fragment `F1` Structural Stability Laws (`Feijoa.Rules.Stability`)

Proves all structural stability properties of `Feijoa.Rules.Judgments`:
1. Signature weakening (`SigPrefix S S'`).
2. `SigWf` declaration lookup typing (`SigWf.lookup_tyWf`, `SigWf.lookup_def_hasType`).
3. Dimension substitution stability (`dsubst`, including diagonals, plus `dshift` & `dsubst1`).
4. Term renaming stability (`tren`, plus 1-step weakening `tshift`).
5. Parallel term substitution stability (`tsubst`, plus `tsubst1` & `tsubst2`).
-/

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## 1. Signature Weakening (`SigPrefix`) -/

mutual
  theorem CtxWf.sigWeaken {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Γ : Ctx d n}, CtxWf S Γ → CtxWf S' Γ
    | _, _, _, .nil => .nil
    | _, _, _, .snoc hΓ hA => .snoc (hΓ.sigWeaken hS) (hA.sigWeaken hS)

  theorem TyWf.sigWeaken {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Γ : Ctx d n} {A : Ty d n}, TyWf S Γ A → TyWf S' Γ A
    | _, _, _, _, .empty hΓ => .empty (hΓ.sigWeaken hS)
    | _, _, _, _, .unit hΓ => .unit (hΓ.sigWeaken hS)
    | _, _, _, _, .bool hΓ => .bool (hΓ.sigWeaken hS)
    | _, _, _, _, .nat hΓ => .nat (hΓ.sigWeaken hS)
    | _, _, _, _, .sum hA hB => .sum (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, .pi hA hB => .pi (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, .sigma hA hB => .sigma (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, .pathP hA h0 h1 => .pathP (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)

  theorem HasType.sigWeaken {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Γ t A → HasType S' Γ t A
    | _, _, _, _, _, .var hΓ x => .var (hΓ.sigWeaken hS) x
    | _, _, _, _, _, .const hΓ hc => .const (hΓ.sigWeaken hS) (hS _ _ hc)
    | _, _, _, _, _, .emptyRec hC ht => .emptyRec (hC.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, .tt hΓ => .tt (hΓ.sigWeaken hS)
    | _, _, _, _, _, .true hΓ => .true (hΓ.sigWeaken hS)
    | _, _, _, _, _, .false hΓ => .false (hΓ.sigWeaken hS)
    | _, _, _, _, _, .boolRec hC ht h0 h1 =>
        .boolRec (hC.sigWeaken hS) (ht.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, .zero hΓ => .zero (hΓ.sigWeaken hS)
    | _, _, _, _, _, .succ ht => .succ (ht.sigWeaken hS)
    | _, _, _, _, _, .natRec hC hz hs ht =>
        .natRec (hC.sigWeaken hS) (hz.sigWeaken hS) (hs.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, .inl hA hB ht => .inl (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, .inr hA hB hu => .inr (hA.sigWeaken hS) (hB.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, .sumRec hA hB hC hu hv ht =>
        .sumRec (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hu.sigWeaken hS) (hv.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, .lam hA ht => .lam (hA.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, .app hf hu => .app (hf.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, .pair hA hB ht hu =>
        .pair (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, .fst hp => .fst (hp.sigWeaken hS)
    | _, _, _, _, _, .snd hp => .snd (hp.sigWeaken hS)
    | _, _, _, _, _, .plam hA ht h0 h1 =>
        .plam (hA.sigWeaken hS) (ht.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, .papp hp r => .papp (hp.sigWeaken hS) r
    | _, _, _, _, _, .ann hA ht => .ann (hA.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, .conv ht hAB => .conv (ht.sigWeaken hS) (hAB.sigWeaken hS)

  theorem TyEq.sigWeaken {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Γ : Ctx d n} {A B : Ty d n}, TyEq S Γ A B → TyEq S' Γ A B
    | _, _, _, _, _, .refl hA => .refl (hA.sigWeaken hS)
    | _, _, _, _, _, .sym h => .sym (h.sigWeaken hS)
    | _, _, _, _, _, .trans h1 h2 => .trans (h1.sigWeaken hS) (h2.sigWeaken hS)
    | _, _, _, _, _, .sum hA hB => .sum (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, .pi hAwf hA hB => .pi (hAwf.sigWeaken hS) (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, .sigma hAwf hA hB => .sigma (hAwf.sigWeaken hS) (hA.sigWeaken hS) (hB.sigWeaken hS)
    | _, _, _, _, _, .pathP hA h0 h1 => .pathP (hA.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)

  theorem TmEq.sigWeaken {S S' : Sig} (hS : SigPrefix S S') :
      ∀ {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEq S Γ t u A → TmEq S' Γ t u A
    | _, _, _, _, _, _, .refl ht => .refl (ht.sigWeaken hS)
    | _, _, _, _, _, _, .sym h => .sym (h.sigWeaken hS)
    | _, _, _, _, _, _, .trans h1 h2 => .trans (h1.sigWeaken hS) (h2.sigWeaken hS)
    | _, _, _, _, _, _, .conv h hAB => .conv (h.sigWeaken hS) (hAB.sigWeaken hS)
    | _, _, _, _, _, _, .const_delta hΓ hc => .const_delta (hΓ.sigWeaken hS) (hS _ _ hc)
    | _, _, _, _, _, _, .ann_beta hA ht => .ann_beta (hA.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .unit_eta ht hu => .unit_eta (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, .boolRec_true hC h0 h1 =>
        .boolRec_true (hC.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .boolRec_false hC h0 h1 =>
        .boolRec_false (hC.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .natRec_zero hC hz hs =>
        .natRec_zero (hC.sigWeaken hS) (hz.sigWeaken hS) (hs.sigWeaken hS)
    | _, _, _, _, _, _, .natRec_succ hC hz hs ht =>
        .natRec_succ (hC.sigWeaken hS) (hz.sigWeaken hS) (hs.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .sumRec_inl hA hB hC hu hv ha =>
        .sumRec_inl (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hu.sigWeaken hS) (hv.sigWeaken hS) (ha.sigWeaken hS)
    | _, _, _, _, _, _, .sumRec_inr hA hB hC hu hv hb =>
        .sumRec_inr (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hu.sigWeaken hS) (hv.sigWeaken hS) (hb.sigWeaken hS)
    | _, _, _, _, _, _, .pi_beta hA ht hu => .pi_beta (hA.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, .pi_eta hA hf hg h =>
        .pi_eta (hA.sigWeaken hS) (hf.sigWeaken hS) (hg.sigWeaken hS) (h.sigWeaken hS)
    | _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu =>
        .sigma_fst_beta (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu =>
        .sigma_snd_beta (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, .sigma_eta hp hq hfst hsnd =>
        .sigma_eta (hp.sigWeaken hS) (hq.sigWeaken hS) (hfst.sigWeaken hS) (hsnd.sigWeaken hS)
    | _, _, _, _, _, _, .papp_plam r hA ht h0 h1 =>
        .papp_plam r (hA.sigWeaken hS) (ht.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .papp_zero hp => .papp_zero (hp.sigWeaken hS)
    | _, _, _, _, _, _, .papp_one hp => .papp_one (hp.sigWeaken hS)
    | _, _, _, _, _, _, .pathP_eta hp hq h => .pathP_eta (hp.sigWeaken hS) (hq.sigWeaken hS) (h.sigWeaken hS)
    | _, _, _, _, _, _, .emptyRec_cong hC ht => .emptyRec_cong (hC.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .boolRec_cong hC ht h0 h1 =>
        .boolRec_cong (hC.sigWeaken hS) (ht.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .succ_cong ht => .succ_cong (ht.sigWeaken hS)
    | _, _, _, _, _, _, .natRec_cong hCwf hC hz hs ht =>
        .natRec_cong (hCwf.sigWeaken hS) (hC.sigWeaken hS) (hz.sigWeaken hS) (hs.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .inl_cong hA hB ht => .inl_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .inr_cong hA hB hu => .inr_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, .sumRec_cong hA hB hC hu hv ht =>
        .sumRec_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (hC.sigWeaken hS)
          (hu.sigWeaken hS) (hv.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .lam_cong hAwf hA ht => .lam_cong (hAwf.sigWeaken hS) (hA.sigWeaken hS) (ht.sigWeaken hS)
    | _, _, _, _, _, _, .app_cong hf hu => .app_cong (hf.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, .pair_cong hA hB ht hu =>
        .pair_cong (hA.sigWeaken hS) (hB.sigWeaken hS) (ht.sigWeaken hS) (hu.sigWeaken hS)
    | _, _, _, _, _, _, .fst_cong hp => .fst_cong (hp.sigWeaken hS)
    | _, _, _, _, _, _, .snd_cong hp => .snd_cong (hp.sigWeaken hS)
    | _, _, _, _, _, _, .plam_cong hA ht h0 h1 =>
        .plam_cong (hA.sigWeaken hS) (ht.sigWeaken hS) (h0.sigWeaken hS) (h1.sigWeaken hS)
    | _, _, _, _, _, _, .papp_cong r hp => .papp_cong r (hp.sigWeaken hS)
    | _, _, _, _, _, _, .ann_cong hA ht => .ann_cong (hA.sigWeaken hS) (ht.sigWeaken hS)
end

/-! ## 2. `SigWf` Declaration Lookup Lemmas -/

theorem SigWf.lookup_tyWf : ∀ {S : Sig} {c : DeclId} {decl : Decl},
    SigWf S → S.lookup c = some decl → TyWf S .nil decl.ty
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
    SigWf S → S.lookup c = some ⟨A, .defDecl body⟩ → HasType S .nil body A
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

/-! ## 3. Dimension Substitution Stability (`dsubst`, Including Diagonals) -/

private theorem ctx_dshift_dsubst {k d n : Nat} (σ : DSub k d) (Γ : Ctx d n) :
    Γ.dshift.dsubst (DSub.lift σ) = (Γ.dsubst σ).dshift := by
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]

mutual
  theorem CtxWf.dsubst {S : Sig} {k d n : Nat} (σ : DSub k d) {Γ : Ctx d n} :
      CtxWf S Γ → CtxWf S (Γ.dsubst σ)
    | .nil => .nil
    | .snoc hΓ hA => .snoc (hΓ.dsubst σ) (hA.dsubst σ)

  theorem TyWf.dsubst {S : Sig} {k d n : Nat} (σ : DSub k d) {Γ : Ctx d n} {A : Ty d n} :
      TyWf S Γ A → TyWf S (Γ.dsubst σ) (A.dsubst σ)
    | .empty hΓ => .empty (hΓ.dsubst σ)
    | .unit hΓ => .unit (hΓ.dsubst σ)
    | .bool hΓ => .bool (hΓ.dsubst σ)
    | .nat hΓ => .nat (hΓ.dsubst σ)
    | .sum hA hB => .sum (hA.dsubst σ) (hB.dsubst σ)
    | .pi hA hB => .pi (hA.dsubst σ) (hB.dsubst σ)
    | .sigma hA hB => .sigma (hA.dsubst σ) (hB.dsubst σ)
    | .pathP hA h0 h1 => by
        have hA' := hA.dsubst (DSub.lift σ)
        rw [ctx_dshift_dsubst] at hA'
        have h0' := h0.dsubst σ
        rw [Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ
        rw [Ty.dsubst1_dsubst] at h1'
        exact .pathP hA' h0' h1'

  theorem HasType.dsubst {S : Sig} {k d n : Nat} (σ : DSub k d) {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
      HasType S Γ t A → HasType S (Γ.dsubst σ) (t.dsubst σ) (A.dsubst σ)
    | .var hΓ x => by
        rw [← Ctx.lookup_dsubst]
        exact .var (hΓ.dsubst σ) x
    | .const hΓ hc => by
        rw [Ty.closedShift_dsubst]
        exact .const (hΓ.dsubst σ) hc
    | .emptyRec hC ht => by
        rw [Ty.tsubst1_dsubst]
        exact .emptyRec (hC.dsubst σ) (ht.dsubst σ)
    | .tt hΓ => .tt (hΓ.dsubst σ)
    | .true hΓ => .true (hΓ.dsubst σ)
    | .false hΓ => .false (hΓ.dsubst σ)
    | .boolRec hC ht h0 h1 => by
        rw [Ty.tsubst1_dsubst]
        have h0' := h0.dsubst σ; rw [Ty.tsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.tsubst1_dsubst] at h1'
        exact .boolRec (hC.dsubst σ) (ht.dsubst σ) h0' h1'
    | .zero hΓ => .zero (hΓ.dsubst σ)
    | .succ ht => .succ (ht.dsubst σ)
    | .natRec hC hz hs ht => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hs' := hs.dsubst σ; rw [Ty.natStep_dsubst] at hs'
        exact .natRec (hC.dsubst σ) hz' hs' (ht.dsubst σ)
    | .inl hA hB ht => .inl (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ)
    | .inr hA hB hu => .inr (hA.dsubst σ) (hB.dsubst σ) (hu.dsubst σ)
    | .sumRec hA hB hC hu hv ht => by
        rw [Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.inlSub_dsubst] at hu'
        have hv' := hv.dsubst σ; rw [Ty.inrSub_dsubst] at hv'
        exact .sumRec (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hu' hv' (ht.dsubst σ)
    | .lam hA ht => .lam (hA.dsubst σ) (ht.dsubst σ)
    | .app hf hu => by
        rw [Ty.tsubst1_dsubst]
        exact .app (hf.dsubst σ) (hu.dsubst σ)
    | .pair hA hB ht hu => by
        have hu' := hu.dsubst σ; rw [Ty.tsubst1_dsubst] at hu'
        exact .pair (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ) hu'
    | .fst hp => .fst (hp.dsubst σ)
    | .snd hp => by
        rw [Ty.tsubst1_dsubst]
        exact .snd (hp.dsubst σ)
    | .plam hA ht h0 h1 => by
        have hA' := hA.dsubst (DSub.lift σ); rw [ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [ctx_dshift_dsubst] at ht'
        have h0' := h0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h1'
        exact .plam hA' ht' h0' h1'
    | .papp hp r => by
        rw [Ty.dsubst1_dsubst]
        exact .papp (hp.dsubst σ) (r.subst σ)
    | .ann hA ht => .ann (hA.dsubst σ) (ht.dsubst σ)
    | .conv ht hAB => .conv (ht.dsubst σ) (hAB.dsubst σ)

  theorem TyEq.dsubst {S : Sig} {k d n : Nat} (σ : DSub k d) {Γ : Ctx d n} {A B : Ty d n} :
      TyEq S Γ A B → TyEq S (Γ.dsubst σ) (A.dsubst σ) (B.dsubst σ)
    | .refl hA => .refl (hA.dsubst σ)
    | .sym h => .sym (h.dsubst σ)
    | .trans h1 h2 => .trans (h1.dsubst σ) (h2.dsubst σ)
    | .sum hA hB => .sum (hA.dsubst σ) (hB.dsubst σ)
    | .pi hAwf hA hB => .pi (hAwf.dsubst σ) (hA.dsubst σ) (hB.dsubst σ)
    | .sigma hAwf hA hB => .sigma (hAwf.dsubst σ) (hA.dsubst σ) (hB.dsubst σ)
    | .pathP hA h0 h1 => by
        have hA' := hA.dsubst (DSub.lift σ); rw [ctx_dshift_dsubst] at hA'
        have h0' := h0.dsubst σ; rw [Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.dsubst1_dsubst] at h1'
        exact .pathP hA' h0' h1'

  theorem TmEq.dsubst {S : Sig} {k d n : Nat} (σ : DSub k d) {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} :
      TmEq S Γ t u A → TmEq S (Γ.dsubst σ) (t.dsubst σ) (u.dsubst σ) (A.dsubst σ)
    | .refl ht => .refl (ht.dsubst σ)
    | .sym h => .sym (h.dsubst σ)
    | .trans h1 h2 => .trans (h1.dsubst σ) (h2.dsubst σ)
    | .conv h hAB => .conv (h.dsubst σ) (hAB.dsubst σ)
    | .const_delta hΓ hc => by
        rw [Tm.closedShift_dsubst, Ty.closedShift_dsubst]
        exact .const_delta (hΓ.dsubst σ) hc
    | .ann_beta hA ht => .ann_beta (hA.dsubst σ) (ht.dsubst σ)
    | .unit_eta ht hu => .unit_eta (ht.dsubst σ) (hu.dsubst σ)
    | .boolRec_true hC h0 h1 => by
        rw [Ty.tsubst1_dsubst]
        have h0' := h0.dsubst σ; rw [Ty.tsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.tsubst1_dsubst] at h1'
        exact .boolRec_true (hC.dsubst σ) h0' h1'
    | .boolRec_false hC h0 h1 => by
        rw [Ty.tsubst1_dsubst]
        have h0' := h0.dsubst σ; rw [Ty.tsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.tsubst1_dsubst] at h1'
        exact .boolRec_false (hC.dsubst σ) h0' h1'
    | .natRec_zero hC hz hs => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hs' := hs.dsubst σ; rw [Ty.natStep_dsubst] at hs'
        exact .natRec_zero (hC.dsubst σ) hz' hs'
    | .natRec_succ hC hz hs ht => by
        rw [Tm.tsubst2_dsubst, Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hs' := hs.dsubst σ; rw [Ty.natStep_dsubst] at hs'
        exact .natRec_succ (hC.dsubst σ) hz' hs' (ht.dsubst σ)
    | .sumRec_inl hA hB hC hu hv ha => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.inlSub_dsubst] at hu'
        have hv' := hv.dsubst σ; rw [Ty.inrSub_dsubst] at hv'
        exact .sumRec_inl (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hu' hv' (ha.dsubst σ)
    | .sumRec_inr hA hB hC hu hv hb => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.inlSub_dsubst] at hu'
        have hv' := hv.dsubst σ; rw [Ty.inrSub_dsubst] at hv'
        exact .sumRec_inr (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hu' hv' (hb.dsubst σ)
    | .pi_beta hA ht hu => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        exact .pi_beta (hA.dsubst σ) (ht.dsubst σ) (hu.dsubst σ)
    | .pi_eta hA hf hg h => by
        have h' := h.dsubst σ
        simp only [Tm.dsubst, Tm.tshift, Tm.dsubst_tren_comm] at h'
        exact .pi_eta (hA.dsubst σ) (hf.dsubst σ) (hg.dsubst σ) h'
    | .sigma_fst_beta hA hB ht hu => by
        have hu' := hu.dsubst σ; rw [Ty.tsubst1_dsubst] at hu'
        exact .sigma_fst_beta (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ) hu'
    | .sigma_snd_beta hA hB ht hu => by
        rw [Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.tsubst1_dsubst] at hu'
        exact .sigma_snd_beta (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ) hu'
    | .sigma_eta hp hq hfst hsnd => by
        have hsnd' := hsnd.dsubst σ; rw [Ty.tsubst1_dsubst] at hsnd'
        exact .sigma_eta (hp.dsubst σ) (hq.dsubst σ) (hfst.dsubst σ) hsnd'
    | .papp_plam r hA ht h0 h1 => by
        rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [ctx_dshift_dsubst] at ht'
        have h0' := h0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h1'
        exact .papp_plam (r.subst σ) hA' ht' h0' h1'
    | .papp_zero hp => by
        rw [Ty.dsubst1_dsubst]
        exact .papp_zero (hp.dsubst σ)
    | .papp_one hp => by
        rw [Ty.dsubst1_dsubst]
        exact .papp_one (hp.dsubst σ)
    | .pathP_eta hp hq h => by
        have h' := h.dsubst (DSub.lift σ)
        rw [ctx_dshift_dsubst] at h'
        simp only [Tm.dsubst, ← Tm.dshift_dsubst] at h'
        exact .pathP_eta (hp.dsubst σ) (hq.dsubst σ) h'
    | .emptyRec_cong hC ht => by
        rw [Ty.tsubst1_dsubst]
        exact .emptyRec_cong (hC.dsubst σ) (ht.dsubst σ)
    | .boolRec_cong hC ht h0 h1 => by
        rw [Ty.tsubst1_dsubst]
        have h0' := h0.dsubst σ; rw [Ty.tsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.tsubst1_dsubst] at h1'
        exact .boolRec_cong (hC.dsubst σ) (ht.dsubst σ) h0' h1'
    | .succ_cong ht => .succ_cong (ht.dsubst σ)
    | .natRec_cong hCwf hC hz hs ht => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hs' := hs.dsubst σ; rw [Ty.natStep_dsubst] at hs'
        exact .natRec_cong (hCwf.dsubst σ) (hC.dsubst σ) hz' hs' (ht.dsubst σ)
    | .inl_cong hA hB ht => .inl_cong (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ)
    | .inr_cong hA hB hu => .inr_cong (hA.dsubst σ) (hB.dsubst σ) (hu.dsubst σ)
    | .sumRec_cong hA hB hC hu hv ht => by
        rw [Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.inlSub_dsubst] at hu'
        have hv' := hv.dsubst σ; rw [Ty.inrSub_dsubst] at hv'
        exact .sumRec_cong (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hu' hv' (ht.dsubst σ)
    | .lam_cong hAwf hA ht => .lam_cong (hAwf.dsubst σ) (hA.dsubst σ) (ht.dsubst σ)
    | .app_cong hf hu => by
        rw [Ty.tsubst1_dsubst]
        exact .app_cong (hf.dsubst σ) (hu.dsubst σ)
    | .pair_cong hA hB ht hu => by
        have hu' := hu.dsubst σ; rw [Ty.tsubst1_dsubst] at hu'
        exact .pair_cong (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ) hu'
    | .fst_cong hp => .fst_cong (hp.dsubst σ)
    | .snd_cong hp => by
        rw [Ty.tsubst1_dsubst]
        exact .snd_cong (hp.dsubst σ)
    | .plam_cong hA ht h0 h1 => by
        have hA' := hA.dsubst (DSub.lift σ); rw [ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [ctx_dshift_dsubst] at ht'
        have h0' := h0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h1'
        exact .plam_cong hA' ht' h0' h1'
    | .papp_cong r hp => by
        rw [Ty.dsubst1_dsubst]
        exact .papp_cong (r.subst σ) (hp.dsubst σ)
    | .ann_cong hA ht => .ann_cong (hA.dsubst σ) (ht.dsubst σ)
end

theorem TyWf.dshift {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} (h : TyWf S Γ A) :
    TyWf S Γ.dshift A.dshift := h.dsubst DSub.shift

theorem HasType.dshift {S : Sig} {d n : Nat} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (h : HasType S Γ t A) : HasType S Γ.dshift t.dshift A.dshift := h.dsubst DSub.shift

theorem TyWf.dsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty (d + 1) n}
    (h : TyWf S Γ.dshift A) (r : Dim d) : TyWf S Γ (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem HasType.dsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {t : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : HasType S Γ.dshift t A) (r : Dim d) : HasType S Γ (t.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem TmEq.dsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {t u : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : TmEq S Γ.dshift t u A) (r : Dim d) : TmEq S Γ (t.dsubst1 r) (u.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

/-! ## 4. Term Renaming Stability (`tren` & `tshift`) -/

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

mutual
  theorem TyWf.tren {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} (h : TyWf S Γ A) :
      ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n},
        CtxWf S Δ → RenValid Δ Γ ρ → TyWf S Δ (A.tren ρ) := by
    intro m Δ ρ hΔ hρ
    match h with
    | .empty _ => exact .empty hΔ
    | .unit _ => exact .unit hΔ
    | .bool _ => exact .bool hΔ
    | .nat _ => exact .nat hΔ
    | .sum hA hB => exact .sum (hA.tren hΔ hρ) (hB.tren hΔ hρ)
    | .pi hA hB =>
        let hA' := hA.tren hΔ hρ
        exact .pi hA' (hB.tren (.snoc hΔ hA') (hρ.lift _))
    | .sigma hA hB =>
        let hA' := hA.tren hΔ hρ
        exact .sigma hA' (hB.tren (.snoc hΔ hA') (hρ.lift _))
    | .pathP hA h0 h1 =>
        have hA' := hA.tren (hΔ.dsubst DSub.shift) hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.dsubst1_tren] at h1'
        exact .pathP hA' h0' h1'
  termination_by structural h

  theorem HasType.tren {S : Sig} {d n : Nat} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
      (h : HasType S Γ t A) :
      ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n},
        CtxWf S Δ → RenValid Δ Γ ρ → HasType S Δ (t.tren ρ) (A.tren ρ) := by
    intro m Δ ρ hΔ hρ
    match h with
    | .var _ x => rw [hρ x]; exact .var hΔ _
    | .const _ hc => rw [Ty.closedShift_tren]; exact .const hΔ hc
    | .emptyRec hC ht =>
        rw [Ty.tsubst1_tren]
        exact .emptyRec (hC.tren (.snoc hΔ (.empty hΔ)) (hρ.lift .empty)) (ht.tren hΔ hρ)
    | .tt _ => exact .tt hΔ
    | .true _ => exact .true hΔ
    | .false _ => exact .false hΔ
    | .boolRec hC ht h0 h1 =>
        rw [Ty.tsubst1_tren]
        have h0' := h0.tren hΔ hρ; rw [Ty.tsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.tsubst1_tren] at h1'
        exact .boolRec (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool)) (ht.tren hΔ hρ) h0' h1'
    | .zero _ => exact .zero hΔ
    | .succ ht => exact .succ (ht.tren hΔ hρ)
    | .natRec hC hz hs ht =>
        rw [Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hC') ((hρ.lift .nat).lift _)
        change HasType S _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec hC' hz' hs' (ht.tren hΔ hρ)
    | .inl hA hB ht => exact .inl (hA.tren hΔ hρ) (hB.tren hΔ hρ) (ht.tren hΔ hρ)
    | .inr hA hB hu => exact .inr (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hu.tren hΔ hρ)
    | .sumRec (A := A) (B := B) hA hB hC hu hv ht =>
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A B))
        have hu' := hu.tren (.snoc hΔ hA') (hρ.lift A); rw [Ty.inlSub_tren] at hu'
        have hv' := hv.tren (.snoc hΔ hB') (hρ.lift B); rw [Ty.inrSub_tren] at hv'
        exact .sumRec hA' hB' hC' hu' hv' (ht.tren hΔ hρ)
    | .lam hA ht =>
        let hA' := hA.tren hΔ hρ
        exact .lam hA' (ht.tren (.snoc hΔ hA') (hρ.lift _))
    | .app hf hu =>
        rw [Ty.tsubst1_tren]
        exact .app (hf.tren hΔ hρ) (hu.tren hΔ hρ)
    | .pair hA hB ht hu =>
        have hA' := hA.tren hΔ hρ
        have hu' := hu.tren hΔ hρ; rw [Ty.tsubst1_tren] at hu'
        exact .pair hA' (hB.tren (.snoc hΔ hA') (hρ.lift _)) (ht.tren hΔ hρ) hu'
    | .fst hp => exact .fst (hp.tren hΔ hρ)
    | .snd hp =>
        rw [Ty.tsubst1_tren]
        exact .snd (hp.tren hΔ hρ)
    | .plam hA ht h0 h1 =>
        have hA' := hA.tren (hΔ.dsubst DSub.shift) hρ.dshift
        have ht' := ht.tren (hΔ.dsubst DSub.shift) hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h1'
        exact .plam hA' ht' h0' h1'
    | .papp hp r =>
        rw [Ty.dsubst1_tren]
        exact .papp (hp.tren hΔ hρ) r
    | .ann hA ht => exact .ann (hA.tren hΔ hρ) (ht.tren hΔ hρ)
    | .conv ht hAB => exact .conv (ht.tren hΔ hρ) (hAB.tren hΔ hρ)
  termination_by structural h

  theorem TyEq.tren {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} (h : TyEq S Γ A B) :
      ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n},
        CtxWf S Δ → RenValid Δ Γ ρ → TyEq S Δ (A.tren ρ) (B.tren ρ) := by
    intro m Δ ρ hΔ hρ
    match h with
    | .refl hA => exact .refl (hA.tren hΔ hρ)
    | .sym h' => exact .sym (h'.tren hΔ hρ)
    | .trans h1 h2 => exact .trans (h1.tren hΔ hρ) (h2.tren hΔ hρ)
    | .sum hA hB => exact .sum (hA.tren hΔ hρ) (hB.tren hΔ hρ)
    | .pi hAwf hA hB =>
        let hAwf' := hAwf.tren hΔ hρ
        exact .pi hAwf' (hA.tren hΔ hρ) (hB.tren (.snoc hΔ hAwf') (hρ.lift _))
    | .sigma hAwf hA hB =>
        let hAwf' := hAwf.tren hΔ hρ
        exact .sigma hAwf' (hA.tren hΔ hρ) (hB.tren (.snoc hΔ hAwf') (hρ.lift _))
    | .pathP hA h0 h1 =>
        have hA' := hA.tren (hΔ.dsubst DSub.shift) hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.dsubst1_tren] at h1'
        exact .pathP hA' h0' h1'
  termination_by structural h

  theorem TmEq.tren {S : Sig} {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
      (h : TmEq S Γ t u A) :
      ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n},
        CtxWf S Δ → RenValid Δ Γ ρ → TmEq S Δ (t.tren ρ) (u.tren ρ) (A.tren ρ) := by
    intro m Δ ρ hΔ hρ
    match h with
    | .refl ht => exact .refl (ht.tren hΔ hρ)
    | .sym h' => exact .sym (h'.tren hΔ hρ)
    | .trans h1 h2 => exact .trans (h1.tren hΔ hρ) (h2.tren hΔ hρ)
    | .conv h' hAB => exact .conv (h'.tren hΔ hρ) (hAB.tren hΔ hρ)
    | .const_delta _ hc =>
        rw [Tm.closedShift_tren, Ty.closedShift_tren]
        exact .const_delta hΔ hc
    | .ann_beta hA ht => exact .ann_beta (hA.tren hΔ hρ) (ht.tren hΔ hρ)
    | .unit_eta ht hu => exact .unit_eta (ht.tren hΔ hρ) (hu.tren hΔ hρ)
    | .boolRec_true hC h0 h1 =>
        rw [Ty.tsubst1_tren]
        have h0' := h0.tren hΔ hρ; rw [Ty.tsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.tsubst1_tren] at h1'
        exact .boolRec_true (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool)) h0' h1'
    | .boolRec_false hC h0 h1 =>
        rw [Ty.tsubst1_tren]
        have h0' := h0.tren hΔ hρ; rw [Ty.tsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.tsubst1_tren] at h1'
        exact .boolRec_false (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool)) h0' h1'
    | .natRec_zero hC hz hs =>
        rw [Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hC') ((hρ.lift .nat).lift _)
        change HasType S _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec_zero hC' hz' hs'
    | .natRec_succ hC hz hs ht =>
        rw [Tm.tsubst2_tren, Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hC') ((hρ.lift .nat).lift _)
        change HasType S _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec_succ hC' hz' hs' (ht.tren hΔ hρ)
    | .sumRec_inl (A := A) (B := B) hA hB hC hu hv ha =>
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A B))
        have hu' := hu.tren (.snoc hΔ hA') (hρ.lift A); rw [Ty.inlSub_tren] at hu'
        have hv' := hv.tren (.snoc hΔ hB') (hρ.lift B); rw [Ty.inrSub_tren] at hv'
        exact .sumRec_inl hA' hB' hC' hu' hv' (ha.tren hΔ hρ)
    | .sumRec_inr (A := A) (B := B) hA hB hC hu hv hb =>
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A B))
        have hu' := hu.tren (.snoc hΔ hA') (hρ.lift A); rw [Ty.inlSub_tren] at hu'
        have hv' := hv.tren (.snoc hΔ hB') (hρ.lift B); rw [Ty.inrSub_tren] at hv'
        exact .sumRec_inr hA' hB' hC' hu' hv' (hb.tren hΔ hρ)
    | .pi_beta hA ht hu =>
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        exact .pi_beta hA' (ht.tren (.snoc hΔ hA') (hρ.lift _)) (hu.tren hΔ hρ)
    | .pi_eta hA hf hg heta =>
        have hA' := hA.tren hΔ hρ
        have h' := heta.tren (.snoc hΔ hA') (hρ.lift _)
        simp only [Tm.tren, ← Tm.tshift_tren] at h'
        exact .pi_eta hA' (hf.tren hΔ hρ) (hg.tren hΔ hρ) h'
    | .sigma_fst_beta hA hB ht hu =>
        have hA' := hA.tren hΔ hρ
        have hu' := hu.tren hΔ hρ; rw [Ty.tsubst1_tren] at hu'
        exact .sigma_fst_beta hA' (hB.tren (.snoc hΔ hA') (hρ.lift _)) (ht.tren hΔ hρ) hu'
    | .sigma_snd_beta hA hB ht hu =>
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hu' := hu.tren hΔ hρ; rw [Ty.tsubst1_tren] at hu'
        exact .sigma_snd_beta hA' (hB.tren (.snoc hΔ hA') (hρ.lift _)) (ht.tren hΔ hρ) hu'
    | .sigma_eta hp hq hfst hsnd =>
        have hsnd' := hsnd.tren hΔ hρ; rw [Ty.tsubst1_tren] at hsnd'
        exact .sigma_eta (hp.tren hΔ hρ) (hq.tren hΔ hρ) (hfst.tren hΔ hρ) hsnd'
    | .papp_plam r hA ht h0 h1 =>
        rw [Tm.dsubst1_tren, Ty.dsubst1_tren]
        have hA' := hA.tren (hΔ.dsubst DSub.shift) hρ.dshift
        have ht' := ht.tren (hΔ.dsubst DSub.shift) hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h1'
        exact .papp_plam r hA' ht' h0' h1'
    | .papp_zero hp =>
        rw [Ty.dsubst1_tren]
        exact .papp_zero (hp.tren hΔ hρ)
    | .papp_one hp =>
        rw [Ty.dsubst1_tren]
        exact .papp_one (hp.tren hΔ hρ)
    | .pathP_eta hp hq heta =>
        have h' := heta.tren (hΔ.dsubst DSub.shift) hρ.dshift
        simp only [Tm.tren, Tm.dshift, ← Tm.dsubst_tren_comm] at h'
        exact .pathP_eta (hp.tren hΔ hρ) (hq.tren hΔ hρ) h'
    | .emptyRec_cong hC ht =>
        rw [Ty.tsubst1_tren]
        exact .emptyRec_cong (hC.tren (.snoc hΔ (.empty hΔ)) (hρ.lift .empty)) (ht.tren hΔ hρ)
    | .boolRec_cong hC ht h0 h1 =>
        rw [Ty.tsubst1_tren]
        have h0' := h0.tren hΔ hρ; rw [Ty.tsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.tsubst1_tren] at h1'
        exact .boolRec_cong (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool)) (ht.tren hΔ hρ) h0' h1'
    | .succ_cong ht => exact .succ_cong (ht.tren hΔ hρ)
    | .natRec_cong hCwf hC hz hs ht =>
        rw [Ty.tsubst1_tren]
        have hCwf' := hCwf.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hCwf') ((hρ.lift .nat).lift _)
        change TmEq S _ (Tm.tren (TRen.lift2 ρ) _) (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec_cong hCwf' hC' hz' hs' (ht.tren hΔ hρ)
    | .inl_cong hA hB ht => exact .inl_cong (hA.tren hΔ hρ) (hB.tren hΔ hρ) (ht.tren hΔ hρ)
    | .inr_cong hA hB hu => exact .inr_cong (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hu.tren hΔ hρ)
    | .sumRec_cong (A := A) (B := B) hA hB hC hu hv ht =>
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A B))
        have hu' := hu.tren (.snoc hΔ hA') (hρ.lift A); rw [Ty.inlSub_tren] at hu'
        have hv' := hv.tren (.snoc hΔ hB') (hρ.lift B); rw [Ty.inrSub_tren] at hv'
        exact .sumRec_cong hA' hB' hC' hu' hv' (ht.tren hΔ hρ)
    | .lam_cong hAwf hA ht =>
        let hAwf' := hAwf.tren hΔ hρ
        exact .lam_cong hAwf' (hA.tren hΔ hρ) (ht.tren (.snoc hΔ hAwf') (hρ.lift _))
    | .app_cong hf hu =>
        rw [Ty.tsubst1_tren]
        exact .app_cong (hf.tren hΔ hρ) (hu.tren hΔ hρ)
    | .pair_cong hA hB ht hu =>
        have hA' := hA.tren hΔ hρ
        have hu' := hu.tren hΔ hρ; rw [Ty.tsubst1_tren] at hu'
        exact .pair_cong hA' (hB.tren (.snoc hΔ hA') (hρ.lift _)) (ht.tren hΔ hρ) hu'
    | .fst_cong hp => exact .fst_cong (hp.tren hΔ hρ)
    | .snd_cong hp =>
        rw [Ty.tsubst1_tren]
        exact .snd_cong (hp.tren hΔ hρ)
    | .plam_cong hA ht h0 h1 =>
        have hA' := hA.tren (hΔ.dsubst DSub.shift) hρ.dshift
        have ht' := ht.tren (hΔ.dsubst DSub.shift) hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h1'
        exact .plam_cong hA' ht' h0' h1'
    | .papp_cong r hp =>
        rw [Ty.dsubst1_tren]
        exact .papp_cong r (hp.tren hΔ hρ)
    | .ann_cong hA ht => exact .ann_cong (hA.tren hΔ hρ) (ht.tren hΔ hρ)
  termination_by structural h
end

theorem TyWf.tshift {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n}
    (hΓ : CtxWf S Γ) (hA : TyWf S Γ A) (hB : TyWf S Γ B) :
    TyWf S (.snoc Γ A) B.tshift :=
  hB.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem HasType.tshift {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} {t : Tm d n}
    (hΓ : CtxWf S Γ) (hA : TyWf S Γ A) (ht : HasType S Γ t B) :
    HasType S (.snoc Γ A) t.tshift B.tshift :=
  ht.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem TyWf.closedShift {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty 0 0}
    (hΓ : CtxWf S Γ) (hA : TyWf S .nil A) : TyWf S Γ A.closedShift := by
  have h1 : TyWf S (Ctx.nil (d := d)) (A.dsubst DSub.closed) := hA.dsubst DSub.closed
  exact h1.tren hΓ (fun x => Fin.elim0 x)

theorem HasType.closedShift {S : Sig} {d n : Nat} {Γ : Ctx d n} {t : Tm 0 0} {A : Ty 0 0}
    (hΓ : CtxWf S Γ) (ht : HasType S .nil t A) : HasType S Γ t.closedShift A.closedShift := by
  have h1 : HasType S (Ctx.nil (d := d)) (t.dsubst DSub.closed) (A.dsubst DSub.closed) :=
    ht.dsubst DSub.closed
  exact h1.tren hΓ (fun x => Fin.elim0 x)

/-! ## 5. Parallel Term Substitution Stability (`tsubst`, `tsubst1`, `tsubst2`) -/

/-- A parallel term substitution `γ : Δ → Γ` maps every variable in `Γ` to a well-typed term in `Δ`. -/
def SubValid (S : Sig) {d m n : Nat} (Δ : Ctx d m) (Γ : Ctx d n) (γ : TSub d m n) : Prop :=
  ∀ x : Fin n, HasType S Δ (γ x) ((Γ.lookup x).tsubst γ)

theorem SubValid.lift {S : Sig} {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n} {γ : TSub d m n}
    (hΔ : CtxWf S Δ) (hγ : SubValid S Δ Γ γ) (A : Ty d n) (hAγ : TyWf S Δ (A.tsubst γ)) :
    SubValid S (.snoc Δ (A.tsubst γ)) (.snoc Γ A) (TSub.lift γ) := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [Ctx.lookup_zero, TSub.lift, Fin.cases_zero, ← Ty.tshift_tsubst]
    exact HasType.var (.snoc hΔ hAγ) 0
  · simp only [Ctx.lookup_succ, TSub.lift, Fin.cases_succ, ← Ty.tshift_tsubst]
    exact (hγ j).tshift hΔ hAγ

theorem SubValid.dshift {S : Sig} {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n} {γ : TSub d m n}
    (hγ : SubValid S Δ Γ γ) : SubValid S Δ.dshift Γ.dshift (TSub.dshift γ) := by
  intro x
  simp only [Ctx.dshift, Ctx.lookup_dsubst, TSub.dshift, ← Ty.tsubst_dsubst_comm]
  exact (hγ x).dsubst DSub.shift

theorem SubValid.single {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {u : Tm d n}
    (hΓ : CtxWf S Γ) (hu : HasType S Γ u A) :
    SubValid S Γ (.snoc Γ A) (TSub.single u) := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Γ u (A.tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact hu
  · change HasType S Γ (.var j) ((Γ.lookup j).tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact HasType.var hΓ j

theorem SubValid.pair2 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)}
    {u1 u0 : Tm d n} (hΓ : CtxWf S Γ) (h1 : HasType S Γ u1 A)
    (h0 : HasType S Γ u0 (B.tsubst1 u1)) :
    SubValid S Γ (.snoc (.snoc Γ A) B) (TSub.pair2 u1 u0) := by
  intro x
  refine Fin.cases ?_ (fun y => ?_) x
  · change HasType S Γ u0 (B.tshift.tsubst (TSub.pair2 u1 u0))
    rw [Ty.tshift, Ty.tsubst_tren]
    have hsub : (fun z : Fin (n + 1) => TSub.pair2 u1 u0 (TRen.shift z)) = TSub.single u1 := by
      funext z; refine Fin.cases rfl (fun _ => rfl) z
    rw [hsub]
    exact h0
  · refine Fin.cases ?_ (fun j => ?_) y
    · change HasType S Γ u1 (A.tshift.tshift.tsubst (TSub.pair2 u1 u0))
      rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tsubst_tren]
      have hsub : (fun z : Fin n => TSub.pair2 u1 u0 (TRen.comp TRen.shift TRen.shift z)) = TSub.id := by
        funext z; rfl
      rw [hsub, Ty.tsubst_id]
      exact h1
    · change HasType S Γ (.var j) ((Γ.lookup j).tshift.tshift.tsubst (TSub.pair2 u1 u0))
      rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tsubst_tren]
      have hsub : (fun z : Fin n => TSub.pair2 u1 u0 (TRen.comp TRen.shift TRen.shift z)) = TSub.id := by
        funext z; rfl
      rw [hsub, Ty.tsubst_id]
      exact HasType.var hΓ j

mutual
  theorem TyWf.tsubst {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} (h : TyWf S Γ A) :
      ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n},
        CtxWf S Δ → SubValid S Δ Γ γ → TyWf S Δ (A.tsubst γ) := by
    intro m Δ γ hΔ hγ
    match h with
    | .empty _ => exact .empty hΔ
    | .unit _ => exact .unit hΔ
    | .bool _ => exact .bool hΔ
    | .nat _ => exact .nat hΔ
    | .sum hA hB => exact .sum (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
    | .pi hA hB =>
        let hA' := hA.tsubst hΔ hγ
        exact .pi hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA'))
    | .sigma hA hB =>
        let hA' := hA.tsubst hΔ hγ
        exact .sigma hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA'))
    | .pathP hA h0 h1 =>
        have hA' := hA.tsubst (hΔ.dsubst DSub.shift) hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h1'
        exact .pathP hA' h0' h1'
  termination_by structural h

  theorem HasType.tsubst {S : Sig} {d n : Nat} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
      (h : HasType S Γ t A) :
      ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n},
        CtxWf S Δ → SubValid S Δ Γ γ → HasType S Δ (t.tsubst γ) (A.tsubst γ) := by
    intro m Δ γ hΔ hγ
    match h with
    | .var _ x => exact hγ x
    | .const _ hc => rw [Ty.closedShift_tsubst]; exact .const hΔ hc
    | .emptyRec hC ht =>
        rw [Ty.tsubst1_tsubst]
        exact .emptyRec (hC.tsubst (.snoc hΔ (.empty hΔ)) (hγ.lift hΔ .empty (.empty hΔ))) (ht.tsubst hΔ hγ)
    | .tt _ => exact .tt hΔ
    | .true _ => exact .true hΔ
    | .false _ => exact .false hΔ
    | .boolRec hC ht h0 h1 =>
        rw [Ty.tsubst1_tsubst]
        have h0' := h0.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h1'
        exact .boolRec (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ))) (ht.tsubst hΔ hγ) h0' h1'
    | .zero _ => exact .zero hΔ
    | .succ ht => exact .succ (ht.tsubst hΔ hγ)
    | .natRec hC hz hs ht =>
        rw [Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hC')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hC')
        change HasType S _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec hC' hz' hs' (ht.tsubst hΔ hγ)
    | .inl hA hB ht => exact .inl (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | .inr hA hB hu => exact .inr (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | .sumRec (A := A) (B := B) hA hB hC hu hv ht =>
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A B) (.sum hA' hB'))
        have hu' := hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A hA'); rw [Ty.inlSub_tsubst] at hu'
        have hv' := hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B hB'); rw [Ty.inrSub_tsubst] at hv'
        exact .sumRec hA' hB' hC' hu' hv' (ht.tsubst hΔ hγ)
    | .lam hA ht =>
        let hA' := hA.tsubst hΔ hγ
        exact .lam hA' (ht.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA'))
    | .app hf hu =>
        rw [Ty.tsubst1_tsubst]
        exact .app (hf.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | .pair hA hB ht hu =>
        have hA' := hA.tsubst hΔ hγ
        have hu' := hu.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hu'
        exact .pair hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (ht.tsubst hΔ hγ) hu'
    | .fst hp => exact .fst (hp.tsubst hΔ hγ)
    | .snd hp =>
        rw [Ty.tsubst1_tsubst]
        exact .snd (hp.tsubst hΔ hγ)
    | .plam hA ht h0 h1 =>
        have hA' := hA.tsubst (hΔ.dsubst DSub.shift) hγ.dshift
        have ht' := ht.tsubst (hΔ.dsubst DSub.shift) hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h1'
        exact .plam hA' ht' h0' h1'
    | .papp hp r =>
        rw [Ty.dsubst1_tsubst]
        exact .papp (hp.tsubst hΔ hγ) r
    | .ann hA ht => exact .ann (hA.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | .conv ht hAB => exact .conv (ht.tsubst hΔ hγ) (hAB.tsubst hΔ hγ)
  termination_by structural h

  theorem TyEq.tsubst {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} (h : TyEq S Γ A B) :
      ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n},
        CtxWf S Δ → SubValid S Δ Γ γ → TyEq S Δ (A.tsubst γ) (B.tsubst γ) := by
    intro m Δ γ hΔ hγ
    match h with
    | .refl hA => exact .refl (hA.tsubst hΔ hγ)
    | .sym h' => exact .sym (h'.tsubst hΔ hγ)
    | .trans h1 h2 => exact .trans (h1.tsubst hΔ hγ) (h2.tsubst hΔ hγ)
    | .sum hA hB => exact .sum (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
    | .pi hAwf hA hB =>
        let hAwf' := hAwf.tsubst hΔ hγ
        exact .pi hAwf' (hA.tsubst hΔ hγ) (hB.tsubst (.snoc hΔ hAwf') (hγ.lift hΔ _ hAwf'))
    | .sigma hAwf hA hB =>
        let hAwf' := hAwf.tsubst hΔ hγ
        exact .sigma hAwf' (hA.tsubst hΔ hγ) (hB.tsubst (.snoc hΔ hAwf') (hγ.lift hΔ _ hAwf'))
    | .pathP hA h0 h1 =>
        have hA' := hA.tsubst (hΔ.dsubst DSub.shift) hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h1'
        exact .pathP hA' h0' h1'
  termination_by structural h

  theorem TmEq.tsubst {S : Sig} {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
      (h : TmEq S Γ t u A) :
      ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n},
        CtxWf S Δ → SubValid S Δ Γ γ → TmEq S Δ (t.tsubst γ) (u.tsubst γ) (A.tsubst γ) := by
    intro m Δ γ hΔ hγ
    match h with
    | .refl ht => exact .refl (ht.tsubst hΔ hγ)
    | .sym h' => exact .sym (h'.tsubst hΔ hγ)
    | .trans h1 h2 => exact .trans (h1.tsubst hΔ hγ) (h2.tsubst hΔ hγ)
    | .conv h' hAB => exact .conv (h'.tsubst hΔ hγ) (hAB.tsubst hΔ hγ)
    | .const_delta _ hc =>
        rw [Tm.closedShift_tsubst, Ty.closedShift_tsubst]
        exact .const_delta hΔ hc
    | .ann_beta hA ht => exact .ann_beta (hA.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | .unit_eta ht hu => exact .unit_eta (ht.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | .boolRec_true hC h0 h1 =>
        rw [Ty.tsubst1_tsubst]
        have h0' := h0.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h1'
        exact .boolRec_true (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ))) h0' h1'
    | .boolRec_false hC h0 h1 =>
        rw [Ty.tsubst1_tsubst]
        have h0' := h0.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h1'
        exact .boolRec_false (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ))) h0' h1'
    | .natRec_zero hC hz hs =>
        rw [Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hC')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hC')
        change HasType S _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec_zero hC' hz' hs'
    | .natRec_succ hC hz hs ht =>
        rw [Tm.tsubst2_tsubst, Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hC')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hC')
        change HasType S _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec_succ hC' hz' hs' (ht.tsubst hΔ hγ)
    | .sumRec_inl (A := A) (B := B) hA hB hC hu hv ha =>
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A B) (.sum hA' hB'))
        have hu' := hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A hA'); rw [Ty.inlSub_tsubst] at hu'
        have hv' := hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B hB'); rw [Ty.inrSub_tsubst] at hv'
        exact .sumRec_inl hA' hB' hC' hu' hv' (ha.tsubst hΔ hγ)
    | .sumRec_inr (A := A) (B := B) hA hB hC hu hv hb =>
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A B) (.sum hA' hB'))
        have hu' := hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A hA'); rw [Ty.inlSub_tsubst] at hu'
        have hv' := hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B hB'); rw [Ty.inrSub_tsubst] at hv'
        exact .sumRec_inr hA' hB' hC' hu' hv' (hb.tsubst hΔ hγ)
    | .pi_beta hA ht hu =>
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        exact .pi_beta hA' (ht.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (hu.tsubst hΔ hγ)
    | .pi_eta hA hf hg heta =>
        have hA' := hA.tsubst hΔ hγ
        have h' := heta.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')
        simp only [Tm.tsubst, ← Tm.tshift_tsubst] at h'
        exact .pi_eta hA' (hf.tsubst hΔ hγ) (hg.tsubst hΔ hγ) h'
    | .sigma_fst_beta hA hB ht hu =>
        have hA' := hA.tsubst hΔ hγ
        have hu' := hu.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hu'
        exact .sigma_fst_beta hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (ht.tsubst hΔ hγ) hu'
    | .sigma_snd_beta hA hB ht hu =>
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hu' := hu.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hu'
        exact .sigma_snd_beta hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (ht.tsubst hΔ hγ) hu'
    | .sigma_eta hp hq hfst hsnd =>
        have hsnd' := hsnd.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hsnd'
        exact .sigma_eta (hp.tsubst hΔ hγ) (hq.tsubst hΔ hγ) (hfst.tsubst hΔ hγ) hsnd'
    | .papp_plam r hA ht h0 h1 =>
        rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst]
        have hA' := hA.tsubst (hΔ.dsubst DSub.shift) hγ.dshift
        have ht' := ht.tsubst (hΔ.dsubst DSub.shift) hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h1'
        exact .papp_plam r hA' ht' h0' h1'
    | .papp_zero hp =>
        rw [Ty.dsubst1_tsubst]
        exact .papp_zero (hp.tsubst hΔ hγ)
    | .papp_one hp =>
        rw [Ty.dsubst1_tsubst]
        exact .papp_one (hp.tsubst hΔ hγ)
    | .pathP_eta hp hq heta =>
        have h' := heta.tsubst (hΔ.dsubst DSub.shift) hγ.dshift
        simp only [Tm.tsubst, ← Tm.dshift_tsubst] at h'
        exact .pathP_eta (hp.tsubst hΔ hγ) (hq.tsubst hΔ hγ) h'
    | .emptyRec_cong hC ht =>
        rw [Ty.tsubst1_tsubst]
        exact .emptyRec_cong (hC.tsubst (.snoc hΔ (.empty hΔ)) (hγ.lift hΔ .empty (.empty hΔ))) (ht.tsubst hΔ hγ)
    | .boolRec_cong hC ht h0 h1 =>
        rw [Ty.tsubst1_tsubst]
        have h0' := h0.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h1'
        exact .boolRec_cong (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ))) (ht.tsubst hΔ hγ) h0' h1'
    | .succ_cong ht => exact .succ_cong (ht.tsubst hΔ hγ)
    | .natRec_cong hCwf hC hz hs ht =>
        rw [Ty.tsubst1_tsubst]
        have hCwf' := hCwf.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hCwf')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hCwf')
        change TmEq S _ (Tm.tsubst (TSub.lift2 γ) _) (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec_cong hCwf' hC' hz' hs' (ht.tsubst hΔ hγ)
    | .inl_cong hA hB ht => exact .inl_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | .inr_cong hA hB hu => exact .inr_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | .sumRec_cong (A := A) (B := B) hA hB hC hu hv ht =>
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A B) (.sum hA' hB'))
        have hu' := hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A hA'); rw [Ty.inlSub_tsubst] at hu'
        have hv' := hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B hB'); rw [Ty.inrSub_tsubst] at hv'
        exact .sumRec_cong hA' hB' hC' hu' hv' (ht.tsubst hΔ hγ)
    | .lam_cong hAwf hA ht =>
        let hAwf' := hAwf.tsubst hΔ hγ
        exact .lam_cong hAwf' (hA.tsubst hΔ hγ) (ht.tsubst (.snoc hΔ hAwf') (hγ.lift hΔ _ hAwf'))
    | .app_cong hf hu =>
        rw [Ty.tsubst1_tsubst]
        exact .app_cong (hf.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | .pair_cong hA hB ht hu =>
        have hA' := hA.tsubst hΔ hγ
        have hu' := hu.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hu'
        exact .pair_cong hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (ht.tsubst hΔ hγ) hu'
    | .fst_cong hp => exact .fst_cong (hp.tsubst hΔ hγ)
    | .snd_cong hp =>
        rw [Ty.tsubst1_tsubst]
        exact .snd_cong (hp.tsubst hΔ hγ)
    | .plam_cong hA ht h0 h1 =>
        have hA' := hA.tsubst (hΔ.dsubst DSub.shift) hγ.dshift
        have ht' := ht.tsubst (hΔ.dsubst DSub.shift) hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h1'
        exact .plam_cong hA' ht' h0' h1'
    | .papp_cong r hp =>
        rw [Ty.dsubst1_tsubst]
        exact .papp_cong r (hp.tsubst hΔ hγ)
    | .ann_cong hA ht => exact .ann_cong (hA.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
  termination_by structural h
end

theorem TyWf.tsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {u : Tm d n}
    (hΓ : CtxWf S Γ) (hB : TyWf S (.snoc Γ A) B) (hu : HasType S Γ u A) :
    TyWf S Γ (B.tsubst1 u) :=
  hB.tsubst hΓ (SubValid.single hΓ hu)

theorem HasType.tsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)}
    {t : Tm d (n + 1)} {u : Tm d n}
    (hΓ : CtxWf S Γ) (ht : HasType S (.snoc Γ A) t B) (hu : HasType S Γ u A) :
    HasType S Γ (t.tsubst1 u) (B.tsubst1 u) :=
  ht.tsubst hΓ (SubValid.single hΓ hu)

theorem HasType.tsubst2 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)}
    {C : Ty d (n + 2)} {t : Tm d (n + 2)} {u1 u0 : Tm d n}
    (hΓ : CtxWf S Γ) (ht : HasType S (.snoc (.snoc Γ A) B) t C)
    (h1 : HasType S Γ u1 A) (h0 : HasType S Γ u0 (B.tsubst1 u1)) :
    HasType S Γ (t.tsubst2 u1 u0) (C.tsubst2 u1 u0) :=
  ht.tsubst hΓ (SubValid.pair2 hΓ h1 h0)

end Feijoa.Rules
