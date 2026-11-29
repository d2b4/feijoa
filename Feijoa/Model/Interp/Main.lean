import Feijoa.Model.Interp.Susp
import Feijoa.Model.Interp.Trunc
import Feijoa.Model.Interp.Id
import Feijoa.Model.Interp.QuotRec
import Feijoa.Model.Interp.PushoutRec

/-!
# Mutual Semantic Soundness of All Five Declarative Judgments & `SigWf` (`Feijoa.Model.Interp.Main`)
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 5. Mutual Soundness of All Five Declarative Judgments & `SigWf` -/

private theorem ctxOk_weaken_face {S : Sig} {d : Nat} {Φ : FaceCtx d} {φ : Cof d} :
    ∀ {n : Nat} {Γ : Ctx d n}, CtxOk S Φ Γ → CtxOk S (φ :: Φ) Γ
  | _, .nil, _ => trivial
  | _, .snoc _ _, h => ⟨ctxOk_weaken_face h.1, tyOk_weaken_face h.2⟩

private theorem tyOk_of_dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (h : TyOk S Φ.dshift Γ.dshift A.dshift) : TyOk S Φ Γ A := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  have hΦ' : FaceSat (dsubExt ρ .zero) Φ.dshift := by
    rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact hΦ
  have hΓ' : CtxRel S Γ.dshift (dsubExt ρ .zero) σ1 σ2 := by
    rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact hΓ
  obtain ⟨R, hR⟩ := h hΦ' hΓ'
  exact ⟨R, by simpa only [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using hR⟩

private theorem ctxOk_of_dshift {S : Sig} {d : Nat} {Φ : FaceCtx d} :
    ∀ {n : Nat} {Γ : Ctx d n}, CtxOk S Φ.dshift Γ.dshift → CtxOk S Φ Γ
  | _, .nil, _ => trivial
  | _, .snoc _ _, h => ⟨ctxOk_of_dshift h.1, tyOk_of_dshift h.2⟩

set_option maxHeartbeats 1600000 in
mutual
  /-- Semantic soundness of `CtxWf`. -/
  theorem interp_ctxWf {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWf S Φ Γ → CtxOk S_top Φ Γ
    | _, _, _, _, .nil => by trivial
    | _, _, _, _, .snoc hΓ hA => by exact ⟨interp_ctxWf hPref hSigOk hΓ, (interp_tyWf hPref hSigOk hA).2⟩

  /-- Semantic soundness of `TyWf`. -/
  theorem interp_tyWf {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n},
        TyWf S Φ Γ A → CtxOk S_top Φ Γ ∧ TyOk S_top Φ Γ A
    | _, _, _, _, _, .empty hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_empty⟩
    | _, _, _, _, _, .unit hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_unit⟩
    | _, _, _, _, _, .bool hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_bool⟩
    | _, _, _, _, _, .nat hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_nat⟩
    | _, _, _, _, _, .sum hA hB => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_sum hA' hB'⟩
    | _, _, _, _, _, .pi hA hB => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_pi hA' hB'⟩
    | _, _, _, _, _, .sigma hA hB => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_sigma hA' hB'⟩
    | _, _, _, _, _, .pathP hA ha0 ha1 => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨hΓ, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyEqOk_pathP hA' ha0' ha1'⟩
    | _, _, _, _, _, .u l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u l⟩
    | _, _, _, _, _, .el ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_el ha'⟩
    | _, _, _, _, _, .glue hT hB he => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      exact ⟨hΓ, tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he'⟩
    | _, _, _, _, _, .list hA => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      exact ⟨hΓ, tyEqOk_list hA'⟩
    | _, _, _, _, _, .s1 hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_s1⟩
    | _, _, _, _, _, .susp hA => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      exact ⟨hΓ, tyEqOk_susp hA'⟩
    | _, _, _, _, _, .trunc hA => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      exact ⟨hΓ, tyEqOk_trunc hA'⟩
    | _, _, _, _, _, .id hA ha0 ha1 => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyEqOk_id hA' ha0' ha1'⟩
    | _, _, _, _, _, .quot hA hR => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      exact ⟨hΓ, tyEqOk_quot hA' hR'⟩
    | _, _, _, _, _, .pushout hA hB hC hf hg => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      exact ⟨hΓ, tyEqOk_pushout hA' hB' hC' hf' hg'⟩

  /-- Semantic soundness of `HasType`. -/
  theorem interp_hasType {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → CtxOk S_top Φ Γ ∧ TyOk S_top Φ Γ A ∧ TermOk S_top Φ Γ t A
    | _, _, _, _, _, _, .var hΓ x => by
      have hΓ' := interp_ctxWf hPref hSigOk hΓ
      exact ⟨hΓ', ctxOk_lookup hΓ' x, termOk_var x⟩
    | _, _, _, _, _, _, .const hΓ hlook hlen => by
      have hΓ' := interp_ctxWf hPref hSigOk hΓ
      exact ⟨hΓ', tyOk_closedShift ((hSigOk _ _ hlook).1 _ _ hlen (Lvl.ListEqv.refl _)),
        termOk_const hPref hSigOk hlook hlen⟩
    | _, _, _, _, _, _, .emptyRec hC ht => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 tyOk_empty hC' ht', tmEqOk_emptyRec_cong ht'⟩
    | _, _, _, _, _, _, .tt hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_unit, termOk_tt⟩
    | _, _, _, _, _, _, .true hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_bool, termOk_true⟩
    | _, _, _, _, _, _, .false hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_bool, termOk_false⟩
    | _, _, _, _, _, _, .boolRec hC ht hu0 hu1 => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hu0'⟩ := interp_hasType hPref hSigOk hu0
      have ⟨_, _, hu1'⟩ := interp_hasType hPref hSigOk hu1
      exact ⟨hΓ, tyOk_tsubst1 tyOk_bool hC' ht', tmEqOk_boolRec_cong hC' ht' hu0' hu1'⟩
    | _, _, _, _, _, _, .zero hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_nat, termOk_zero⟩
    | _, _, _, _, _, _, .natLit k hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_nat, termOk_natLit k⟩
    | _, _, _, _, _, _, .succ ht => by
      have ⟨hΓ, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyOk_nat, tmEqOk_succ_cong ht'⟩
    | _, _, _, _, _, _, .natRec hC hz hs ht => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, hz'⟩ := interp_hasType hPref hSigOk hz
      have ⟨_, _, hs'⟩ := interp_hasType hPref hSigOk hs
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 tyOk_nat hC' ht', tmEqOk_natRec_cong hC' hz' hs' ht'⟩
    | _, _, _, _, _, _, .inl hA hB ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_sum hA' hB', tmEqOk_inl_cong ht'⟩
    | _, _, _, _, _, _, .inr hA hB hu => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_sum hA' hB', tmEqOk_inr_cong hu'⟩
    | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨_, _, hv'⟩ := interp_hasType hPref hSigOk hv
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_sum hA' hB') hC' ht',
        tmEqOk_sumRec_cong hA' hB' hC' hu' hv' ht'⟩
    | _, _, _, _, _, _, .lam hA ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB', ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_pi hA' hB', tmEqOk_lam_cong ht'⟩
    | _, _, _, _, _, _, .app hf hu => by
      have ⟨hΓ, hPi', hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_pi_inj_cod hPi' hu', tmEqOk_app_cong hPi' hf' hu'⟩
    | _, _, _, _, _, _, .pair hA hB ht hu => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_sigma hA' hB', tmEqOk_pair_cong ht' hu'⟩
    | _, _, _, _, _, _, .fst hp => by
      have ⟨hΓ, hSig', hp'⟩ := interp_hasType hPref hSigOk hp
      exact ⟨hΓ, tyEqOk_sigma_inj_dom hSig', tmEqOk_fst_cong hSig' hp'⟩
    | _, _, _, _, _, _, .snd hp => by
      have ⟨hΓ, hSig', hp'⟩ := interp_hasType hPref hSigOk hp
      have hfst' : TermOk S_top _ _ (.fst _) _ := tmEqOk_fst_cong hSig' hp'
      exact ⟨hΓ, tyEqOk_sigma_inj_cod hSig' hfst', tmEqOk_snd_cong hSig' hp'⟩
    | _, _, _, _, _, _, .plam hA ht h0 h1 => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, h0'⟩ := interp_tmEq hPref hSigOk h0
      have ⟨_, _, h1'⟩ := interp_tmEq hPref hSigOk h1
      exact ⟨hΓ, tyEqOk_pathP hA' (tmEqOk_refl_right h0') (tmEqOk_refl_right h1'),
        tmEqOk_plam_cong ht' h0' h1'⟩
    | _, _, _, _, _, _, .papp hp r => by
      have ⟨hΓ, hPath', hp'⟩ := interp_hasType hPref hSigOk hp
      exact ⟨hΓ, tyEqOk_pathP_inj_ty r hPath', tmEqOk_papp_cong hPath' hp' (CofEntails.refl r)⟩
    | _, _, _, _, _, _, .abort hbot hA => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      exact ⟨hΓ, hA', termOk_abort hbot⟩
    | _, _, _, _, _, _, .split hcov hA ht hu hov => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨_, _, hov'⟩ := interp_tmEq hPref hSigOk hov
      exact ⟨hΓ, hA', tmEqOk_split_cong hcov ⟨CofEntails.head _ _, CofEntails.head _ _⟩
        ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' hu' hov'⟩
    | _, _, _, _, _, _, .com hA ht hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ hA', tmEqOk_com_cong hA' (CofEntails.refl _) (CofEntails.refl _)
        ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' hb' hbd'⟩
    | _, _, _, _, _, _, .fhcom hf hA ht hb hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, hA', tmEqOk_fhcom_cong hf hf hA' (CofEntails.refl _) (CofEntails.refl _)
        ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' hb' hbd'⟩
    | _, _, _, _, _, _, .ann hA ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, hA', tmEqOk_ann_cong ht'⟩
    | _, _, _, _, _, _, .cEmpty l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u l, termOk_cEmpty l⟩
    | _, _, _, _, _, _, .cUnit l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u l, termOk_cUnit l⟩
    | _, _, _, _, _, _, .cBool l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u l, termOk_cBool l⟩
    | _, _, _, _, _, _, .cNat l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u l, termOk_cNat l⟩
    | _, _, _, _, _, _, .cU hjl hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, termOk_cU hjl⟩
    | _, _, _, _, _, _, .cSum ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cSum_cong ha' hb'⟩
    | _, _, _, _, _, _, .cPi ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cPi_cong ha' hb'⟩
    | _, _, _, _, _, _, .cSigma ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cSigma_cong ha' hb'⟩
    | _, _, _, _, _, _, .cPathP ha ha0 ha1 => by
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨hΓ, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyOk_u _, tmEqOk_cPathP_cong ha' ha0' ha1'⟩
    | _, _, _, _, _, _, .cGlue ht hb he => by
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      exact ⟨hΓ, tyOk_u _, tmEqOk_cGlue_cong ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' hb' he'⟩
    | _, _, _, _, _, _, .lift ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cong ha'⟩
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hcoh => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hcoh'⟩ := interp_tmEq hPref hSigOk hcoh
      exact ⟨hΓ, tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he',
        tmEqOk_glueTm_cong ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he' ht' ha' hcoh'⟩
    | _, _, _, _, _, _, .unglue hT hB he hg => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      exact ⟨hΓ, hB', tmEqOk_unglue_cong ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he' hg'⟩
    | _, _, _, _, _, _, .conv ht hAB => by
      have ⟨hΓ, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, hAB'⟩ := interp_tyEq hPref hSigOk hAB
      exact ⟨hΓ, tyEqOk_refl_right hAB', tmEqOk_conv ht' hAB'⟩
    | _, _, _, _, _, _, .nil hA => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      exact ⟨hΓ, tyEqOk_list hA', termOk_nil⟩
    | _, _, _, _, _, _, .cons hh ht => by
      have ⟨hΓ, hA', hh'⟩ := interp_hasType hPref hSigOk hh
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_list hA', tmEqOk_cons_cong hh' ht'⟩
    | _, _, _, _, _, _, .listRec hA hC hz hc hxs => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hz'⟩ := interp_hasType hPref hSigOk hz
      have ⟨_, _, hc'⟩ := interp_hasType hPref hSigOk hc
      have ⟨_, _, hxs'⟩ := interp_hasType hPref hSigOk hxs
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_list hA') hC' hxs', tmEqOk_listRec_cong hA' hC' hz' hc' hxs'⟩
    | _, _, _, _, _, _, .cList ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_cList_cong ha'⟩
    | _, _, _, _, _, _, .base hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_s1, termOk_base⟩
    | _, _, _, _, _, _, .loop r hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_s1, termOk_loop r⟩
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hl'⟩ := interp_hasType hPref hSigOk hl
      have ⟨_, _, hl0'⟩ := interp_tmEq hPref hSigOk hl0
      have ⟨_, _, hl1'⟩ := interp_tmEq hPref hSigOk hl1
      have ⟨_, _, hx'⟩ := interp_hasType hPref hSigOk hx
      exact ⟨hΓ, tyOk_tsubst1 tyOk_s1 hC' hx', tmEqOk_s1Rec_cong hC' hb' hl' hl0' hl1' hx'⟩
    | _, _, _, _, _, _, .cS1 l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u l, termOk_cS1 l⟩
    | _, _, _, _, _, _, .north hA => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      exact ⟨hΓ, tyEqOk_susp hA', termOk_north⟩
    | _, _, _, _, _, _, .south hA => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      exact ⟨hΓ, tyEqOk_susp hA', termOk_south⟩
    | _, _, _, _, _, _, .merid r ha => by
      have ⟨hΓ, hA', ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_susp hA', tmEqOk_merid_cong ha' (CofEntails.refl r)⟩
    | _, _, _, _, _, _, .suspRec hA hC hn hs hm hm0 hm1 hx => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hn'⟩ := interp_hasType hPref hSigOk hn
      have ⟨_, _, hs'⟩ := interp_hasType hPref hSigOk hs
      have ⟨_, _, hm'⟩ := interp_hasType hPref hSigOk hm
      have ⟨_, _, hm0'⟩ := interp_tmEq hPref hSigOk hm0
      have ⟨_, _, hm1'⟩ := interp_tmEq hPref hSigOk hm1
      have ⟨_, _, hx'⟩ := interp_hasType hPref hSigOk hx
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_susp hA') hC' hx',
        tmEqOk_suspRec_cong hA' hC' hn' hs' hm' hm0' hm1' hx'⟩
    | _, _, _, _, _, _, .coeSusp hA hb => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_susp (tyOk_dsubst1 _ hA'),
        tmEqOk_coeSusp_cong hA' (CofEntails.refl _) (CofEntails.refl _) hb'⟩
    | _, _, _, _, _, _, .cSusp ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_cSusp_cong ha'⟩
    | _, _, _, _, _, _, .inTrunc ha => by
      have ⟨hΓ, hA', ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_trunc hA', tmEqOk_inTrunc_cong ha'⟩
    | _, _, _, _, _, _, .squash r hx hy => by
      have ⟨hΓ, hTA', hx'⟩ := interp_hasType hPref hSigOk hx
      have ⟨_, _, hy'⟩ := interp_hasType hPref hSigOk hy
      exact ⟨hΓ, hTA', tmEqOk_squash_cong hx' hy' (CofEntails.refl r)⟩
    | _, _, _, _, _, _, .truncRec hA hC hf hsq hx => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hsq'⟩ := interp_hasType hPref hSigOk hsq
      have ⟨_, _, hx'⟩ := interp_hasType hPref hSigOk hx
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_trunc hA') hC' hx',
        tmEqOk_truncRec_cong hA' hC' hf' hsq' hx'⟩
    | _, _, _, _, _, _, .coeTrunc hA hb => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_trunc (tyOk_dsubst1 _ hA'),
        tmEqOk_coeTrunc_cong hA' (CofEntails.refl _) (CofEntails.refl _) hb'⟩
    | _, _, _, _, _, _, .cTrunc ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_cTrunc_cong ha'⟩
    | _, _, _, _, _, _, .idIn hA ha0 ha1 hp hconst => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨_, _, hp'⟩ := interp_hasType hPref hSigOk hp
      have ⟨_, _, hc'⟩ := interp_tmEq hPref hSigOk hconst
      exact ⟨hΓ, tyEqOk_id hA' ha0' ha1',
        tmEqOk_idIn_cong ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hp' hc'⟩
    | _, _, _, _, _, _, .idRec hA ha0 hC hd he => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hd'⟩ := interp_hasType hPref hSigOk hd
      have ⟨_, hIdA', he'⟩ := interp_hasType hPref hSigOk he
      have ha1' : TermOk S_top _ _ _ _ := tmEqOk_id_inj_right hIdA'
      exact ⟨hΓ, tyOk_tsubst2_id hA' ha0' ha1' hC' he',
        tmEqOk_idRec_cong hA' ha0' ha1' hC' hd' he'⟩
    | _, _, _, _, _, _, .coeId hA ha0 ha1 hb => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_id hA' ha0' ha1'),
        tmEqOk_coeId_cong hA' ha0' ha1' (CofEntails.refl _) (CofEntails.refl _) hb'⟩
    | _, _, _, _, _, _, .cId ha ha0 ha1 => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyOk_u _, tmEqOk_cId_cong ha' ha0' ha1'⟩
    | _, _, _, _, _, _, .quotIn hA hR ha => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_quot hA' hR', tmEqOk_quotIn_cong ha'⟩
    | _, _, _, _, _, _, .quotEq r hA hR ha0 ha1 hrel => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨_, _, hrel'⟩ := interp_hasType hPref hSigOk hrel
      exact ⟨hΓ, tyEqOk_quot hA' hR', tmEqOk_quotEq_cong ha0' ha1' hrel' (CofEntails.refl r)⟩
    | _, _, _, _, _, _, .quotTrunc r s hx hy hp hq => by
      have ⟨hΓ, hQ, hx'⟩ := interp_hasType hPref hSigOk hx
      have ⟨_, _, hy'⟩ := interp_hasType hPref hSigOk hy
      have ⟨_, _, hp'⟩ := interp_hasType hPref hSigOk hp
      have ⟨_, _, hq'⟩ := interp_hasType hPref hSigOk hq
      exact ⟨hΓ, hQ, tmEqOk_quotTrunc_cong hx' hy' hp' hq' (CofEntails.refl r) (CofEntails.refl s)⟩
    | _, _, _, _, _, _, .quotRec hA hR hC hf heq htr hx => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, heq'⟩ := interp_hasType hPref hSigOk heq
      have ⟨_, _, htr'⟩ := interp_hasType hPref hSigOk htr
      have ⟨_, _, hx'⟩ := interp_hasType hPref hSigOk hx
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_quot hA' hR') hC' hx',
        tmEqOk_quotRec_cong hA' hR' hC' hf' heq' htr' hx'⟩
    | _, _, _, _, _, _, .coeQuot hA hR hb => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_quot hA' hR'),
        tmEqOk_coeQuot_cong hA' hR' (CofEntails.refl _) (CofEntails.refl _) hb'⟩
    | _, _, _, _, _, _, .cQuot ha hr => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hr'⟩ := interp_hasType hPref hSigOk hr
      exact ⟨hΓ, tyOk_u _, tmEqOk_cQuot_cong ha' hr'⟩
    | _, _, _, _, _, _, .inlP hA hB hC hf hg ha => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_pushout hA' hB' hC' hf' hg', tmEqOk_inlP_cong ha'⟩
    | _, _, _, _, _, _, .inrP hA hB hC hf hg hb => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_pushout hA' hB' hC' hf' hg', tmEqOk_inrP_cong hb'⟩
    | _, _, _, _, _, _, .glueP r hA hB hC hf hg hc => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, _, hc'⟩ := interp_hasType hPref hSigOk hc
      exact ⟨hΓ, tyEqOk_pushout hA' hB' hC' hf' hg', tmEqOk_glueP_cong hf' hg' hc' (CofEntails.refl r)⟩
    | _, _, _, _, _, _, .pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hx => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, hM'⟩ := interp_tyWf hPref hSigOk hM
      have ⟨_, _, hfl'⟩ := interp_hasType hPref hSigOk hfl
      have ⟨_, _, hfr'⟩ := interp_hasType hPref hSigOk hfr
      have ⟨_, _, hfg'⟩ := interp_hasType hPref hSigOk hfg
      have ⟨_, _, hfg0'⟩ := interp_tmEq hPref hSigOk hfg0
      have ⟨_, _, hfg1'⟩ := interp_tmEq hPref hSigOk hfg1
      have ⟨_, _, hx'⟩ := interp_hasType hPref hSigOk hx
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_pushout hA' hB' hC' hf' hg') hM' hx',
        tmEqOk_pushoutRec_cong hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' hx'⟩
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_pushout hA' hB' hC' hf' hg'),
        tmEqOk_coePushout_cong hA' hB' hC' hf' hg' (CofEntails.refl _) (CofEntails.refl _) hb'⟩
    | _, _, _, _, _, _, .cPushout ha hb hc hf hg => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hc'⟩ := interp_hasType hPref hSigOk hc
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      exact ⟨hΓ, tyOk_u _, tmEqOk_cPushout_cong ha' hb' hc' hf' hg'⟩

  /-- Semantic soundness of `TyEq`. -/
  theorem interp_tyEq {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n},
        TyEq S Φ Γ A B → CtxOk S_top Φ Γ ∧ TyEqOk S_top Φ Γ A B
    | _, _, _, _, _, _, .refl hA => by exact interp_tyWf hPref hSigOk hA
    | _, _, _, _, _, _, .sym hAB => by
      have ⟨hΓ, hAB'⟩ := interp_tyEq hPref hSigOk hAB
      exact ⟨hΓ, tyEqOk_sym hAB'⟩
    | _, _, _, _, _, _, .trans hAB hBC => by
      have ⟨hΓ, hAB'⟩ := interp_tyEq hPref hSigOk hAB
      have ⟨_, hBC'⟩ := interp_tyEq hPref hSigOk hBC
      exact ⟨hΓ, tyEqOk_trans hAB' hBC'⟩
    | _, _, _, _, _, _, .absurd hbot hA _ => by
      have ⟨hΓ, _⟩ := interp_tyWf hPref hSigOk hA
      exact ⟨hΓ, tyEqOk_absurd hbot⟩
    | _, _, _, _, _, _, .split hcov hA _ h1 h2 => by
      have ⟨hΓ, _⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, h1'⟩ := interp_tyEq hPref hSigOk h1
      have ⟨_, h2'⟩ := interp_tyEq hPref hSigOk h2
      exact ⟨hΓ, tyEqOk_split hcov h1' h2'⟩
    | _, _, _, _, _, _, .sum hA hB => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyEq hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_sum hA' hB'⟩
    | _, _, _, _, _, _, .pi _ hA hB => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyEq hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_pi hA' hB'⟩
    | _, _, _, _, _, _, .sigma _ hA hB => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyEq hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_sigma hA' hB'⟩
    | _, _, _, _, _, _, .pathP hA ha0 ha1 => by
      have ⟨_, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨hΓ, _, ha0'⟩ := interp_tmEq hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_tmEq hPref hSigOk ha1
      exact ⟨hΓ, tyEqOk_pathP hA' ha0' ha1'⟩
    | _, _, _, _, _, _, .u_cong hΓ hl => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyEqOk_u_cong hl⟩
    | _, _, _, _, _, _, .el_cong ha => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_el ha'⟩
    | _, _, _, _, _, _, .el_cEmpty l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyEqOk_el_cEmpty l⟩
    | _, _, _, _, _, _, .el_cUnit l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyEqOk_el_cUnit l⟩
    | _, _, _, _, _, _, .el_cBool l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyEqOk_el_cBool l⟩
    | _, _, _, _, _, _, .el_cNat l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyEqOk_el_cNat l⟩
    | _, _, _, _, _, _, .el_cS1 l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyEqOk_el_cS1 l⟩
    | _, _, _, _, _, _, .el_cU hjl hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyEqOk_el_cU hjl⟩
    | _, _, _, _, _, _, .el_cSum ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_el_cSum ha' hb'⟩
    | _, _, _, _, _, _, .el_cPi ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_el_cPi ha' hb'⟩
    | _, _, _, _, _, _, .el_cSigma ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_el_cSigma ha' hb'⟩
    | _, _, _, _, _, _, .el_cPathP ha ha0 ha1 => by
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨hΓ, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyEqOk_el_cPathP ha' ha0' ha1'⟩
    | _, _, _, _, _, _, .el_cGlue ht hb he => by
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      exact ⟨hΓ, tyEqOk_el_cGlue ht' hb' he'⟩
    | _, _, _, _, _, _, .el_lift ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_el_lift ha'⟩
    | _, _, _, _, _, _, .glue_face hφ hT hB _ => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, _⟩ := interp_tyWf hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_glue_face hφ hT'⟩
    | _, _, _, _, _, _, .glue_cong hφ hT hB he => by
      have ⟨_, hT'⟩ := interp_tyEq hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyEq hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_tmEq hPref hSigOk he
      exact ⟨hΓ, tyEqOk_glue hφ hT' hB' he'⟩
    | _, _, _, _, _, _, .sum_inj_l h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_sum_inj_l h'⟩
    | _, _, _, _, _, _, .sum_inj_r h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_sum_inj_r h'⟩
    | _, _, _, _, _, _, .pi_inj_dom h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_pi_inj_dom h'⟩
    | _, _, _, _, _, _, .pi_inj_cod h ha => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_pi_inj_cod h' ha'⟩
    | _, _, _, _, _, _, .sigma_inj_dom h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_sigma_inj_dom h'⟩
    | _, _, _, _, _, _, .sigma_inj_cod h ha => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_sigma_inj_cod h' ha'⟩
    | _, _, _, _, _, _, .pathP_inj_ty r h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_pathP_inj_ty r h'⟩
    | _, _, _, _, _, _, .u_pred_inj h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_u_pred_inj h'⟩
    | _, _, _, _, _, _, .u_succ_cong h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_u_succ_cong h'⟩
    | _, _, _, _, _, _, .u_lmax_cong h1 h2 => by
      have ⟨hΓ, h1'⟩ := interp_tyEq hPref hSigOk h1
      have ⟨_, h2'⟩ := interp_tyEq hPref hSigOk h2
      exact ⟨hΓ, tyEqOk_u_lmax_cong h1' h2'⟩
    | _, _, _, _, _, _, .list hA => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      exact ⟨hΓ, tyEqOk_list hA'⟩
    | _, _, _, _, _, _, .el_cList ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_el_cList ha'⟩
    | _, _, _, _, _, _, .list_inj h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_list_inj h'⟩
    | _, _, _, _, _, _, .susp hA => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      exact ⟨hΓ, tyEqOk_susp hA'⟩
    | _, _, _, _, _, _, .el_cSusp ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_el_cSusp ha'⟩
    | _, _, _, _, _, _, .susp_inj h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_susp_inj h'⟩
    | _, _, _, _, _, _, .trunc hA => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      exact ⟨hΓ, tyEqOk_trunc hA'⟩
    | _, _, _, _, _, _, .el_cTrunc ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_el_cTrunc ha'⟩
    | _, _, _, _, _, _, .trunc_inj h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_trunc_inj h'⟩
    | _, _, _, _, _, _, .id hA ha0 ha1 => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_tmEq hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_tmEq hPref hSigOk ha1
      exact ⟨hΓ, tyEqOk_id hA' ha0' ha1'⟩
    | _, _, _, _, _, _, .el_cId ha ha0 ha1 => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyEqOk_el_cId ha' ha0' ha1'⟩
    | _, _, _, _, _, _, .id_inj_ty h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_id_inj_ty h'⟩
    | _, _, _, _, _, _, .quot _ hA hR => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyEq hPref hSigOk hR
      exact ⟨hΓ, tyEqOk_quot hA' hR'⟩
    | _, _, _, _, _, _, .el_cQuot ha hr => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hr'⟩ := interp_hasType hPref hSigOk hr
      exact ⟨hΓ, tyEqOk_el_cQuot ha' hr'⟩
    | _, _, _, _, _, _, .quot_inj_A h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_quot_inj_A h'⟩
    | _, _, _, _, _, _, .quot_inj_R h ha0 ha1 => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyEqOk_quot_inj_R h' ha0' ha1'⟩
    | _, _, _, _, _, _, .pushout hA hB hC hf hg => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyEq hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_tmEq hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_tmEq hPref hSigOk hg
      exact ⟨hΓ, tyEqOk_pushout hA' hB' hC' hf' hg'⟩
    | _, _, _, _, _, _, .el_cPushout ha hb hc hf hg => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hc'⟩ := interp_hasType hPref hSigOk hc
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      exact ⟨hΓ, tyEqOk_el_cPushout ha' hb' hc' hf' hg'⟩
    | _, _, _, _, _, _, .pushout_inj_A h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_pushout_inj_A h'⟩
    | _, _, _, _, _, _, .pushout_inj_B h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_pushout_inj_B h'⟩
    | _, _, _, _, _, _, .pushout_inj_C h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_pushout_inj_C h'⟩

  /-- Semantic soundness of `TmEq`. -/
  theorem interp_tmEq {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
        TmEq S Φ Γ t u A → CtxOk S_top Φ Γ ∧ TyOk S_top Φ Γ A ∧ TmEqOk S_top Φ Γ t u A
    | _, _, _, _, _, _, _, .refl ht => by exact interp_hasType hPref hSigOk ht
    | _, _, _, _, _, _, _, .sym htu => by
      have ⟨hΓ, hA, htu'⟩ := interp_tmEq hPref hSigOk htu
      exact ⟨hΓ, hA, tmEqOk_sym htu'⟩
    | _, _, _, _, _, _, _, .trans htu huw => by
      have ⟨hΓ, hA, htu'⟩ := interp_tmEq hPref hSigOk htu
      have ⟨_, _, huw'⟩ := interp_tmEq hPref hSigOk huw
      exact ⟨hΓ, hA, tmEqOk_trans htu' huw'⟩
    | _, _, _, _, _, _, _, .conv htu hAB => by
      have ⟨hΓ, _, htu'⟩ := interp_tmEq hPref hSigOk htu
      have ⟨_, hAB'⟩ := interp_tyEq hPref hSigOk hAB
      exact ⟨hΓ, tyEqOk_refl_right hAB', tmEqOk_conv htu' hAB'⟩
    | _, _, _, _, _, _, _, .absurd hbot ht _ => by
      have ⟨hΓ, hA, _⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, hA, tmEqOk_absurd hbot⟩
    | _, _, _, _, _, _, _, .split hcov ht _ h1 h2 => by
      have ⟨hΓ, hA, _⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, h1'⟩ := interp_tmEq hPref hSigOk h1
      have ⟨_, _, h2'⟩ := interp_tmEq hPref hSigOk h2
      exact ⟨hΓ, hA, tmEqOk_split hcov h1' h2'⟩
    | _, _, _, _, _, _, _, .const_delta hΓ hlook hlen => by
      have hΓ' := interp_ctxWf hPref hSigOk hΓ
      exact ⟨hΓ', tyOk_closedShift ((hSigOk _ _ hlook).1 _ _ hlen (Lvl.ListEqv.refl _)),
        tmEqOk_const_delta hPref hSigOk hlook hlen⟩
    | _, _, _, _, _, _, _, .const_cong hΓ hlook hlen hls => by
      have hΓ' := interp_ctxWf hPref hSigOk hΓ
      exact ⟨hΓ', tyOk_closedShift ((hSigOk _ _ hlook).1 _ _ hlen (Lvl.ListEqv.refl _)),
        tmEqOk_const_cong hPref hSigOk hlook hlen hls⟩
    | _, _, _, _, _, _, _, .ann_beta hA ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, hA', tmEqOk_ann_beta ht'⟩
    | _, _, _, _, _, _, _, .unit_eta ht hu => by
      have ⟨hΓ, hA, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      exact ⟨hΓ, hA, tmEqOk_unit_eta ht' hu'⟩
    | _, _, _, _, _, _, _, .boolRec_true _ hu0 _ => by
      have ⟨hΓ, hA, hu0'⟩ := interp_hasType hPref hSigOk hu0
      exact ⟨hΓ, hA, tmEqOk_boolRec_true hu0'⟩
    | _, _, _, _, _, _, _, .boolRec_false _ _ hu1 => by
      have ⟨hΓ, hA, hu1'⟩ := interp_hasType hPref hSigOk hu1
      exact ⟨hΓ, hA, tmEqOk_boolRec_false hu1'⟩
    | _, _, _, _, _, _, _, .natLit_zero hΓ => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_nat, tmEqOk_natLit_zero⟩
    | _, _, _, _, _, _, _, .natLit_succ m hΓ => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_nat, tmEqOk_natLit_succ m⟩
    | _, _, _, _, _, _, _, .natRec_zero _ hz _ => by
      have ⟨hΓ, hA, hz'⟩ := interp_hasType hPref hSigOk hz
      exact ⟨hΓ, hA, tmEqOk_natRec_zero hz'⟩
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, hz'⟩ := interp_hasType hPref hSigOk hz
      have ⟨_, _, hs'⟩ := interp_hasType hPref hSigOk hs
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 tyOk_nat hC' (tmEqOk_succ_cong ht'),
        tmEqOk_natRec_succ hC' hz' hs' ht'⟩
    | _, _, _, _, _, _, _, .sumRec_inl hA hB hC hu _ ha => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_sum hA' hB') hC' (tmEqOk_inl_cong ha'),
        tmEqOk_sumRec_inl hA' hu' ha'⟩
    | _, _, _, _, _, _, _, .sumRec_inr hA hB hC _ hv hb => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hv'⟩ := interp_hasType hPref hSigOk hv
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_sum hA' hB') hC' (tmEqOk_inr_cong hb'),
        tmEqOk_sumRec_inr hB' hv' hb'⟩
    | _, _, _, _, _, _, _, .pi_beta hA ht hu => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB', ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      exact ⟨hΓ, tyOk_tsubst1 hA' hB' hu', tmEqOk_pi_beta hA' ht' hu'⟩
    | _, _, _, _, _, _, _, .pi_eta _ hf _ heq => by
      have ⟨hΓ, hPi', _⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, heq'⟩ := interp_tmEq hPref hSigOk heq
      exact ⟨hΓ, hPi', tmEqOk_pi_eta heq'⟩
    | _, _, _, _, _, _, _, .sigma_fst_beta _ _ ht _ => by
      have ⟨hΓ, hA', ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, hA', tmEqOk_sigma_fst_beta ht'⟩
    | _, _, _, _, _, _, _, .sigma_snd_beta _ _ _ hu => by
      have ⟨hΓ, hB', hu'⟩ := interp_hasType hPref hSigOk hu
      exact ⟨hΓ, hB', tmEqOk_sigma_snd_beta hu'⟩
    | _, _, _, _, _, _, _, .sigma_eta hp _ hfst hsnd => by
      have ⟨hΓ, hSig', _⟩ := interp_hasType hPref hSigOk hp
      have ⟨_, _, hfst'⟩ := interp_tmEq hPref hSigOk hfst
      have ⟨_, _, hsnd'⟩ := interp_tmEq hPref hSigOk hsnd
      exact ⟨hΓ, hSig', tmEqOk_sigma_eta hfst' hsnd'⟩
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 _ => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, _⟩ := interp_tmEq hPref hSigOk h0
      exact ⟨hΓ, tyOk_dsubst1 r hA', tmEqOk_papp_plam r ht'⟩
    | _, _, _, _, _, _, _, .papp_zero hp => by
      have ⟨hΓ, hPath', hp'⟩ := interp_hasType hPref hSigOk hp
      exact ⟨hΓ, tyEqOk_pathP_inj_ty .zero hPath', tmEqOk_papp_zero hPath' hp'⟩
    | _, _, _, _, _, _, _, .papp_one hp => by
      have ⟨hΓ, hPath', hp'⟩ := interp_hasType hPref hSigOk hp
      exact ⟨hΓ, tyEqOk_pathP_inj_ty .one hPath', tmEqOk_papp_one hPath' hp'⟩
    | _, _, _, _, _, _, _, .pathP_eta hp _ heq => by
      have ⟨hΓ, hPath', hp'⟩ := interp_hasType hPref hSigOk hp
      have ⟨_, _, heq'⟩ := interp_tmEq hPref hSigOk heq
      exact ⟨hΓ, hPath', tmEqOk_pathP_eta hp' heq'⟩
    | _, _, _, _, _, _, _, .split_l hφ hA ht _ _ => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, hA', tmEqOk_split_l hφ ht'⟩
    | _, _, _, _, _, _, _, .split_r hψ hA _ hu hov => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨_, _, hov'⟩ := interp_tmEq hPref hSigOk hov
      exact ⟨hΓ, hA', tmEqOk_split_r hψ hu' hov'⟩
    | _, _, _, _, _, _, _, .com_refl hrr hA _ hb _ => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_dsubst1 _ hA', tmEqOk_com_refl hrr hb'⟩
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, _⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ hA', tmEqOk_com_face hφ ht' hbd'⟩
    | _, _, _, _, _, _, _, .com_fhcom hd hA ht hb hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, hA', tmEqOk_com_fhcom hd hA' ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_pi hA' hB'), tmEqOk_com_pi hA' hB' ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_sigma hA' hB'), tmEqOk_com_sigma hA' hB' ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_pathP hA' ha0' ha1'),
        tmEqOk_com_pathP hA' ha0' ha1' ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hbd hbd0 => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ht0'⟩ := interp_hasType hPref hSigOk ht0
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hb0'⟩ := interp_hasType hPref hSigOk hb0
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      have ⟨_, _, hbd0'⟩ := interp_tmEq hPref hSigOk hbd0
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_sum hA' hB'),
        tmEqOk_com_sum_inl hA' hB' ht' ht0' hteq' hb' hb0' hbeq' hbd' hbd0'⟩
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hbd hbd0 => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ht0'⟩ := interp_hasType hPref hSigOk ht0
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hb0'⟩ := interp_hasType hPref hSigOk hb0
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      have ⟨_, _, hbd0'⟩ := interp_tmEq hPref hSigOk hbd0
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_sum hA' hB'),
        tmEqOk_com_sum_inr hA' hB' ht' ht0' hteq' hb' hb0' hbeq' hbd' hbd0'⟩
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hbd => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he'),
        tmEqOk_com_glue hT' hB' he' ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .com_u hΓ ht hb hbd => by
      have hΓ' := interp_ctxWf hPref hSigOk hΓ
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ', tyOk_u _, tmEqOk_com_u ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .lift_cEmpty l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_lift_cEmpty l⟩
    | _, _, _, _, _, _, _, .lift_cUnit l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_lift_cUnit l⟩
    | _, _, _, _, _, _, _, .lift_cBool l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_lift_cBool l⟩
    | _, _, _, _, _, _, _, .lift_cNat l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_lift_cNat l⟩
    | _, _, _, _, _, _, _, .lift_cU hjl hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_lift_cU hjl⟩
    | _, _, _, _, _, _, _, .lift_cSum ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cSum ha' hb'⟩
    | _, _, _, _, _, _, _, .lift_cPi ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cPi ha' hb'⟩
    | _, _, _, _, _, _, _, .lift_cSigma ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cSigma ha' hb'⟩
    | _, _, _, _, _, _, _, .lift_cPathP ha ha0 ha1 => by
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨hΓ, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cPathP ha' ha0' ha1'⟩
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he => by
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cGlue ht' hb' he'⟩
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb _ => by
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, _⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cGlue_face hφ ht'⟩
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht _ _ => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he',
        tmEqOk_glueTm_face hφ hT' hB' he' ht'⟩
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      exact ⟨hΓ, hB', tmEqOk_unglue_face hφ hT' hB' he' hg'⟩
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hcoh => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hcoh'⟩ := interp_tmEq hPref hSigOk hcoh
      exact ⟨hΓ, hB', tmEqOk_unglue_beta hT' hB' he' ht' ha' hcoh'⟩
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 hgT hu => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, hg1'⟩ := interp_hasType hPref hSigOk hg1
      have ⟨_, _, hg2'⟩ := interp_hasType hPref hSigOk hg2
      have ⟨_, _, hgT'⟩ := interp_tmEq hPref hSigOk hgT
      have ⟨_, _, hu'⟩ := interp_tmEq hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he',
        tmEqOk_glue_eta hT' hB' he' hg1' hg2' hgT' hu'⟩
    | _, _, _, _, _, _, _, .fhcom_refl hf hrr hA ht hb hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, hA', tmEqOk_fhcom_refl hf hrr ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .fhcom_face hf hφ hA ht hb hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, hA', tmEqOk_fhcom_face hf hφ ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .fhcom_true _ hb ht hbeq => by
      have ⟨hΓ, _, _⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      exact ⟨hΓ, tyOk_bool, tmEqOk_fhcom_true ht' hbeq'⟩
    | _, _, _, _, _, _, _, .fhcom_false _ hb ht hbeq => by
      have ⟨hΓ, _, _⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      exact ⟨hΓ, tyOk_bool, tmEqOk_fhcom_false ht' hbeq'⟩
    | _, _, _, _, _, _, _, .fhcom_zero _ hb ht hbeq => by
      have ⟨hΓ, _, _⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      exact ⟨hΓ, tyOk_nat, tmEqOk_fhcom_zero ht' hbeq'⟩
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 hteq hb hb0 hbeq hbd hbd0 => by
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ht0'⟩ := interp_hasType hPref hSigOk ht0
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hb0'⟩ := interp_hasType hPref hSigOk hb0
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      have ⟨_, _, hbd0'⟩ := interp_tmEq hPref hSigOk hbd0
      exact ⟨hΓ, tyOk_nat, tmEqOk_fhcom_succ ht' ht0' hteq' hb' hb0' hbeq' hbd' hbd0'⟩
    | _, _, _, _, _, _, _, .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hbd hbd0 => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ht0'⟩ := interp_hasType hPref hSigOk ht0
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hb0'⟩ := interp_hasType hPref hSigOk hb0
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      have ⟨_, _, hbd0'⟩ := interp_tmEq hPref hSigOk hbd0
      exact ⟨hΓ, tyEqOk_sum hA' hB',
        tmEqOk_fhcom_inl hA' hB' ht' ht0' hteq' hb' hb0' hbeq' hbd' hbd0'⟩
    | _, _, _, _, _, _, _, .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hbd hbd0 => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ht0'⟩ := interp_hasType hPref hSigOk ht0
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hb0'⟩ := interp_hasType hPref hSigOk hb0
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      have ⟨_, _, hbd0'⟩ := interp_tmEq hPref hSigOk hbd0
      exact ⟨hΓ, tyEqOk_sum hA' hB',
        tmEqOk_fhcom_inr hA' hB' ht' ht0' hteq' hb' hb0' hbeq' hbd' hbd0'⟩
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht => by
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨hΓ, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 tyOk_empty (tyEqOk_refl_left hC') (tmEqOk_refl_left ht'),
        tmEqOk_emptyRec_cong ht'⟩
    | _, _, _, _, _, _, _, .boolRec_cong hC ht hu0 hu1 => by
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨hΓ, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hu0'⟩ := interp_tmEq hPref hSigOk hu0
      have ⟨_, _, hu1'⟩ := interp_tmEq hPref hSigOk hu1
      exact ⟨hΓ, tyOk_tsubst1 tyOk_bool (tyEqOk_refl_left hC') (tmEqOk_refl_left ht'),
        tmEqOk_boolRec_cong hC' ht' hu0' hu1'⟩
    | _, _, _, _, _, _, _, .succ_cong ht => by
      have ⟨hΓ, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyOk_nat, tmEqOk_succ_cong ht'⟩
    | _, _, _, _, _, _, _, .natRec_cong hC _ hz hs ht => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, hz'⟩ := interp_tmEq hPref hSigOk hz
      have ⟨_, _, hs'⟩ := interp_tmEq hPref hSigOk hs
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 tyOk_nat hC' (tmEqOk_refl_left ht'),
        tmEqOk_natRec_cong hC' hz' hs' ht'⟩
    | _, _, _, _, _, _, _, .inl_cong hA hB ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_sum hA' hB', tmEqOk_inl_cong ht'⟩
    | _, _, _, _, _, _, _, .inr_cong hA hB hu => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, hu'⟩ := interp_tmEq hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_sum hA' hB', tmEqOk_inr_cong hu'⟩
    | _, _, _, _, _, _, _, .sumRec_cong hA hB hC hu hv ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨_, _, hu'⟩ := interp_tmEq hPref hSigOk hu
      have ⟨_, _, hv'⟩ := interp_tmEq hPref hSigOk hv
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_sum hA' hB') (tyEqOk_refl_left hC') (tmEqOk_refl_left ht'),
        tmEqOk_sumRec_cong hA' hB' (tyEqOk_refl_left hC') hu' hv' ht'⟩
    | _, _, _, _, _, _, _, .lam_cong hA _ ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB', ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_pi hA' hB', tmEqOk_lam_cong ht'⟩
    | _, _, _, _, _, _, _, .app_cong hf hu => by
      have ⟨hΓ, hPi', hf'⟩ := interp_tmEq hPref hSigOk hf
      have ⟨_, _, hu'⟩ := interp_tmEq hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_pi_inj_cod hPi' (tmEqOk_refl_left hu'), tmEqOk_app_cong hPi' hf' hu'⟩
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hu'⟩ := interp_tmEq hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_sigma hA' hB', tmEqOk_pair_cong ht' hu'⟩
    | _, _, _, _, _, _, _, .fst_cong hp => by
      have ⟨hΓ, hSig', hp'⟩ := interp_tmEq hPref hSigOk hp
      exact ⟨hΓ, tyEqOk_sigma_inj_dom hSig', tmEqOk_fst_cong hSig' hp'⟩
    | _, _, _, _, _, _, _, .snd_cong hp => by
      have ⟨hΓ, hSig', hp'⟩ := interp_tmEq hPref hSigOk hp
      have hfst' : TmEqOk S_top _ _ (.fst _) (.fst _) _ := tmEqOk_fst_cong hSig' hp'
      exact ⟨hΓ, tyEqOk_sigma_inj_cod hSig' (tmEqOk_refl_left hfst'), tmEqOk_snd_cong hSig' hp'⟩
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1 => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨hΓ, _, h0'⟩ := interp_tmEq hPref hSigOk h0
      have ⟨_, _, h1'⟩ := interp_tmEq hPref hSigOk h1
      exact ⟨hΓ, tyEqOk_pathP hA' (tmEqOk_refl_right h0') (tmEqOk_refl_right h1'),
        tmEqOk_plam_cong ht' h0' h1'⟩
    | _, _, _, _, _, _, _, .papp_cong hp hrr => by
      have ⟨hΓ, hPath', hp'⟩ := interp_tmEq hPref hSigOk hp
      exact ⟨hΓ, tyEqOk_pathP_inj_ty _ hPath', tmEqOk_papp_cong hPath' hp' hrr⟩
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hu'⟩ := interp_tmEq hPref hSigOk hu
      have ⟨_, _, hov'⟩ := interp_tmEq hPref hSigOk hov
      exact ⟨hΓ, hA', tmEqOk_split_cong hcov hφ hψ ht' hu' hov'⟩
    | _, _, _, _, _, _, _, .com_cong hA hrr hrr' hφ ht hb hbd => by
      have ⟨_, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_refl_left hA'), tmEqOk_com_cong hA' hrr hrr' hφ ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .fhcom_cong hf1 hf2 hA hrr hrr' hφ ht hb hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyEqOk_refl_left hA', tmEqOk_fhcom_cong hf1 hf2 hA' hrr hrr' hφ ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .ann_cong hA ht => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_refl_left hA', tmEqOk_ann_cong ht'⟩
    | _, _, _, _, _, _, _, .cEmpty_cong hΓ _ => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_cEmpty_cong⟩
    | _, _, _, _, _, _, _, .cUnit_cong hΓ _ => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_cUnit_cong⟩
    | _, _, _, _, _, _, _, .cBool_cong hΓ _ => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_cBool_cong⟩
    | _, _, _, _, _, _, _, .cNat_cong hΓ _ => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_cNat_cong⟩
    | _, _, _, _, _, _, _, .cU_cong hΓ hjl _ hj => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_cU_cong hjl hj⟩
    | _, _, _, _, _, _, _, .cSum_cong ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cSum_cong ha' hb'⟩
    | _, _, _, _, _, _, _, .cPi_cong _ ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cPi_cong ha' hb'⟩
    | _, _, _, _, _, _, _, .cSigma_cong _ ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cSigma_cong ha' hb'⟩
    | _, _, _, _, _, _, _, .cPathP_cong ha ha0 ha1 => by
      have ⟨_, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨hΓ, _, ha0'⟩ := interp_tmEq hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_tmEq hPref hSigOk ha1
      exact ⟨hΓ, tyOk_u _, tmEqOk_cPathP_cong ha' ha0' ha1'⟩
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he => by
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      have ⟨_, _, he'⟩ := interp_tmEq hPref hSigOk he
      exact ⟨hΓ, tyOk_u _, tmEqOk_cGlue_cong hφ ht' hb' he'⟩
    | _, _, _, _, _, _, _, .lift_cong ha => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cong ha'⟩
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hcoh => by
      have ⟨_, hT'⟩ := interp_tyEq hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyEq hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_tmEq hPref hSigOk he
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨_, _, hcoh'⟩ := interp_tmEq hPref hSigOk hcoh
      exact ⟨hΓ, tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩
        (tyEqOk_refl_left hT') (tyEqOk_refl_left hB') (tmEqOk_refl_left he'),
        tmEqOk_glueTm_cong hφ hT' hB' he' ht' ha' hcoh'⟩
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyEq hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_tmEq hPref hSigOk he
      have ⟨_, _, hg'⟩ := interp_tmEq hPref hSigOk hg
      exact ⟨hΓ, tyEqOk_refl_left hB', tmEqOk_unglue_cong hφ hT' hB' he' hg'⟩
    | _, _, _, _, _, _, _, .listRec_nil _ _ hz _ => by
      have ⟨hΓ, hA, hz'⟩ := interp_hasType hPref hSigOk hz
      exact ⟨hΓ, hA, tmEqOk_listRec_nil hz'⟩
    | _, _, _, _, _, _, _, .listRec_cons hA hC hz hc hh ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hz'⟩ := interp_hasType hPref hSigOk hz
      have ⟨_, _, hc'⟩ := interp_hasType hPref hSigOk hc
      have ⟨_, _, hh'⟩ := interp_hasType hPref hSigOk hh
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_list hA') hC' (tmEqOk_cons_cong hh' ht'),
        tmEqOk_listRec_cons hA' hC' hz' hc' hh' ht'⟩
    | _, _, _, _, _, _, _, .com_list_nil hA _ hteq hb hbeq => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨hΓ, _, _⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_list hA'), tmEqOk_com_list_nil hA' hteq' hbeq'⟩
    | _, _, _, _, _, _, _, .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hbd hbdh hbdt => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hth'⟩ := interp_hasType hPref hSigOk hth
      have ⟨_, _, htt'⟩ := interp_hasType hPref hSigOk htt
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbh'⟩ := interp_hasType hPref hSigOk hbh
      have ⟨_, _, hbt'⟩ := interp_hasType hPref hSigOk hbt
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      have ⟨_, _, hbdh'⟩ := interp_tmEq hPref hSigOk hbdh
      have ⟨_, _, hbdt'⟩ := interp_tmEq hPref hSigOk hbdt
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_list hA'),
        tmEqOk_com_list_cons hA' ht' hth' htt' hteq' hb' hbh' hbt' hbeq' hbd' hbdh' hbdt'⟩
    | _, _, _, _, _, _, _, .fhcom_nil hA _ hteq _ hbeq => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      exact ⟨hΓ, tyEqOk_list hA', tmEqOk_fhcom_nil hA' hteq' hbeq'⟩
    | _, _, _, _, _, _, _, .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hbd hbdh hbdt => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hth'⟩ := interp_hasType hPref hSigOk hth
      have ⟨_, _, htt'⟩ := interp_hasType hPref hSigOk htt
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbh'⟩ := interp_hasType hPref hSigOk hbh
      have ⟨_, _, hbt'⟩ := interp_hasType hPref hSigOk hbt
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      have ⟨_, _, hbdh'⟩ := interp_tmEq hPref hSigOk hbdh
      have ⟨_, _, hbdt'⟩ := interp_tmEq hPref hSigOk hbdt
      exact ⟨hΓ, tyEqOk_list hA',
        tmEqOk_fhcom_cons hA' ht' hth' htt' hteq' hb' hbh' hbt' hbeq' hbd' hbdh' hbdt'⟩
    | _, _, _, _, _, _, _, .lift_cList ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cList ha'⟩
    | _, _, _, _, _, _, _, .cons_cong hh ht => by
      have ⟨hΓ, hA', hh'⟩ := interp_tmEq hPref hSigOk hh
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_list hA', tmEqOk_cons_cong hh' ht'⟩
    | _, _, _, _, _, _, _, .listRec_cong hA hC _ hz hc hxs => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hz'⟩ := interp_tmEq hPref hSigOk hz
      have ⟨_, _, hc'⟩ := interp_tmEq hPref hSigOk hc
      have ⟨_, _, hxs'⟩ := interp_tmEq hPref hSigOk hxs
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_list hA') hC' (tmEqOk_refl_left hxs'),
        tmEqOk_listRec_cong hA' hC' hz' hc' hxs'⟩
    | _, _, _, _, _, _, _, .cList_cong ha => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_cList_cong ha'⟩
    | _, _, _, _, _, _, _, .loop_zero hΓ => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_s1, tmEqOk_loop_zero⟩
    | _, _, _, _, _, _, _, .loop_one hΓ => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_s1, tmEqOk_loop_one⟩
    | _, _, _, _, _, _, _, .loop_cong hΓ hrr => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_s1, tmEqOk_loop_cong hrr⟩
    | _, _, _, _, _, _, _, .s1Rec_base _ hb _ _ _ => by
      have ⟨hΓ, hA, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, hA, tmEqOk_s1Rec_base hb'⟩
    | _, _, _, _, _, _, _, .s1Rec_loop r hC hb hl hl0 hl1 => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hl'⟩ := interp_hasType hPref hSigOk hl
      have ⟨_, _, hl0'⟩ := interp_tmEq hPref hSigOk hl0
      have ⟨_, _, hl1'⟩ := interp_tmEq hPref hSigOk hl1
      exact ⟨hΓ, tyOk_tsubst1 tyOk_s1 hC' (termOk_loop r), tmEqOk_s1Rec_loop r hC' hb' hl' hl0' hl1'⟩
    | _, _, _, _, _, _, _, .s1Rec_fhcom hC hb hl hl0 hl1 ht ha hbd => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hl'⟩ := interp_hasType hPref hSigOk hl
      have ⟨_, _, hl0'⟩ := interp_tmEq hPref hSigOk hl0
      have ⟨_, _, hl1'⟩ := interp_tmEq hPref hSigOk hl1
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ,
        tyOk_tsubst1 tyOk_s1 hC'
          (tmEqOk_fhcom_cong rfl rfl tyOk_s1 (CofEntails.refl _) (CofEntails.refl _)
            ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' ha' hbd'),
        tmEqOk_s1Rec_fhcom hC' hb' hl' hl0' hl1' ht' ha' hbd'⟩
    | _, _, _, _, _, _, _, .lift_cS1 l hΓ => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u (.succ l), tmEqOk_lift_cS1 l⟩
    | _, _, _, _, _, _, _, .cS1_cong hΓ _ => by
      exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_cS1_cong⟩
    | _, _, _, _, _, _, _, .s1Rec_cong _ hC hb hl hl0 hl1 hx => by
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨hΓ, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      have ⟨_, _, hl'⟩ := interp_tmEq hPref hSigOk hl
      have ⟨_, _, hl0'⟩ := interp_tmEq hPref hSigOk hl0
      have ⟨_, _, hl1'⟩ := interp_tmEq hPref hSigOk hl1
      have ⟨_, _, hx'⟩ := interp_tmEq hPref hSigOk hx
      exact ⟨hΓ, tyOk_tsubst1 tyOk_s1 (tyEqOk_refl_left hC') (tmEqOk_refl_left hx'),
        tmEqOk_s1Rec_cong hC' hb' hl' hl0' hl1' hx'⟩
    | _, _, _, _, _, _, _, .merid_zero ha => by
      have ⟨hΓ, hA', _⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_susp hA', tmEqOk_merid_zero⟩
    | _, _, _, _, _, _, _, .merid_one ha => by
      have ⟨hΓ, hA', _⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_susp hA', tmEqOk_merid_one⟩
    | _, _, _, _, _, _, _, .merid_cong ha hrr => by
      have ⟨hΓ, hA', ha'⟩ := interp_tmEq hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_susp hA', tmEqOk_merid_cong ha' hrr⟩
    | _, _, _, _, _, _, _, .suspRec_north _ _ hn _ _ _ _ => by
      have ⟨hΓ, hCn, hn'⟩ := interp_hasType hPref hSigOk hn
      exact ⟨hΓ, hCn, tmEqOk_suspRec_north hn'⟩
    | _, _, _, _, _, _, _, .suspRec_south _ _ _ hs _ _ _ => by
      have ⟨hΓ, hCs, hs'⟩ := interp_hasType hPref hSigOk hs
      exact ⟨hΓ, hCs, tmEqOk_suspRec_south hs'⟩
    | _, _, _, _, _, _, _, .suspRec_merid r hA hC _ _ hm hm0 hm1 ha => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hm'⟩ := interp_hasType hPref hSigOk hm
      have ⟨_, _, hm0'⟩ := interp_tmEq hPref hSigOk hm0
      have ⟨_, _, hm1'⟩ := interp_tmEq hPref hSigOk hm1
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_susp hA') hC' (tmEqOk_merid_cong ha' (CofEntails.refl r)),
        tmEqOk_suspRec_merid r hA' hC' hm' hm0' hm1' ha'⟩
    | _, _, _, _, _, _, _, .suspRec_fhcom hA hC hn hs hm hm0 hm1 ht ha hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hn'⟩ := interp_hasType hPref hSigOk hn
      have ⟨_, _, hs'⟩ := interp_hasType hPref hSigOk hs
      have ⟨_, _, hm'⟩ := interp_hasType hPref hSigOk hm
      have ⟨_, _, hm0'⟩ := interp_tmEq hPref hSigOk hm0
      have ⟨_, _, hm1'⟩ := interp_tmEq hPref hSigOk hm1
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ,
        tyOk_tsubst1 (tyEqOk_susp hA') hC'
          (tmEqOk_fhcom_cong rfl rfl (tyEqOk_susp hA') (CofEntails.refl _) (CofEntails.refl _)
            ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' ha' hbd'),
        tmEqOk_suspRec_fhcom hA' hC' hn' hs' hm' hm0' hm1' ht' ha' hbd'⟩
    | _, _, _, _, _, _, _, .suspRec_cong hA _ hC hn hs hm hm0 hm1 hx => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨_, _, hn'⟩ := interp_tmEq hPref hSigOk hn
      have ⟨_, _, hs'⟩ := interp_tmEq hPref hSigOk hs
      have ⟨_, _, hm'⟩ := interp_tmEq hPref hSigOk hm
      have ⟨_, _, hm0'⟩ := interp_tmEq hPref hSigOk hm0
      have ⟨_, _, hm1'⟩ := interp_tmEq hPref hSigOk hm1
      have ⟨_, _, hx'⟩ := interp_tmEq hPref hSigOk hx
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_susp hA') (tyEqOk_refl_left hC') (tmEqOk_refl_left hx'),
        tmEqOk_suspRec_cong hA' hC' hn' hs' hm' hm0' hm1' hx'⟩
    | _, _, _, _, _, _, _, .coeSusp_refl hrr hA hb => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_susp (tyOk_dsubst1 _ hA'), tmEqOk_coeSusp_refl hrr hA' hb'⟩
    | _, _, _, _, _, _, _, .coeSusp_north hA => by
      have ⟨hΓd, hA'⟩ := interp_tyWf hPref hSigOk hA
      exact ⟨ctxOk_of_dshift hΓd, tyEqOk_susp (tyOk_dsubst1 _ hA'), tmEqOk_coeSusp_north hA'⟩
    | _, _, _, _, _, _, _, .coeSusp_south hA => by
      have ⟨hΓd, hA'⟩ := interp_tyWf hPref hSigOk hA
      exact ⟨ctxOk_of_dshift hΓd, tyEqOk_susp (tyOk_dsubst1 _ hA'), tmEqOk_coeSusp_south hA'⟩
    | _, _, _, _, _, _, _, .coeSusp_merid hA ha => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_susp (tyOk_dsubst1 _ hA'), tmEqOk_coeSusp_merid hA' ha'⟩
    | _, _, _, _, _, _, _, .coeSusp_fhcom hA hv hc hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, hv'⟩ := interp_hasType hPref hSigOk hv
      have ⟨hΓ, _, hc'⟩ := interp_hasType hPref hSigOk hc
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyEqOk_susp (tyOk_dsubst1 _ hA'), tmEqOk_coeSusp_fhcom hA' hv' hc' hbd'⟩
    | _, _, _, _, _, _, _, .coeSusp_cong hA hrr hrr' hb => by
      have ⟨_, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨hΓ, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_susp (tyOk_dsubst1 _ (tyEqOk_refl_left hA')), tmEqOk_coeSusp_cong hA' hrr hrr' hb'⟩
    | _, _, _, _, _, _, _, .com_susp hA hu hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyEqOk_susp (tyOk_dsubst1 _ hA'), tmEqOk_com_susp hA' hu' hb' hbd'⟩
    | _, _, _, _, _, _, _, .lift_cSusp ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cSusp ha'⟩
    | _, _, _, _, _, _, _, .cSusp_cong ha => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_cSusp_cong ha'⟩
    | _, _, _, _, _, _, _, .inTrunc_cong ha => by
      have ⟨hΓ, hA', ha'⟩ := interp_tmEq hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_trunc hA', tmEqOk_inTrunc_cong ha'⟩
    | _, _, _, _, _, _, _, .squash_zero hx _ => by
      have ⟨hΓ, hTA', hx'⟩ := interp_hasType hPref hSigOk hx
      exact ⟨hΓ, hTA', tmEqOk_squash_zero hx'⟩
    | _, _, _, _, _, _, _, .squash_one _ hy => by
      have ⟨hΓ, hTA', hy'⟩ := interp_hasType hPref hSigOk hy
      exact ⟨hΓ, hTA', tmEqOk_squash_one hy'⟩
    | _, _, _, _, _, _, _, .squash_cong hx hy hrr => by
      have ⟨hΓ, hTA', hx'⟩ := interp_tmEq hPref hSigOk hx
      have ⟨_, _, hy'⟩ := interp_tmEq hPref hSigOk hy
      exact ⟨hΓ, hTA', tmEqOk_squash_cong hx' hy' hrr⟩
    | _, _, _, _, _, _, _, .truncRec_inTrunc hA hC hf _ ha => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_trunc hA') hC' (tmEqOk_inTrunc_cong ha'),
        tmEqOk_truncRec_inTrunc hA' hf' ha'⟩
    | _, _, _, _, _, _, _, .truncRec_squash r hA hC hf hsq hx hy => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hsq'⟩ := interp_hasType hPref hSigOk hsq
      have ⟨_, _, hx'⟩ := interp_hasType hPref hSigOk hx
      have ⟨_, _, hy'⟩ := interp_hasType hPref hSigOk hy
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_trunc hA') hC' (tmEqOk_squash_cong hx' hy' (CofEntails.refl r)),
        tmEqOk_truncRec_squash r hA' hC' hf' hsq' hx' hy'⟩
    | _, _, _, _, _, _, _, .truncRec_fhcom hA hC hf hsq ht ha hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hsq'⟩ := interp_hasType hPref hSigOk hsq
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ,
        tyOk_tsubst1 (tyEqOk_trunc hA') hC'
          (tmEqOk_fhcom_cong rfl rfl (tyEqOk_trunc hA') (CofEntails.refl _) (CofEntails.refl _)
            ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' ha' hbd'),
        tmEqOk_truncRec_fhcom hA' hC' hf' hsq' ht' ha' hbd'⟩
    | _, _, _, _, _, _, _, .truncRec_cong hA _ hC hf hsq hx => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_tmEq hPref hSigOk hf
      have ⟨_, _, hsq'⟩ := interp_tmEq hPref hSigOk hsq
      have ⟨_, _, hx'⟩ := interp_tmEq hPref hSigOk hx
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_trunc hA') (tyEqOk_refl_left hC') (tmEqOk_refl_left hx'),
        tmEqOk_truncRec_cong hA' hC' hf' hsq' hx'⟩
    | _, _, _, _, _, _, _, .coeTrunc_refl hrr hA hb => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_trunc (tyOk_dsubst1 _ hA'), tmEqOk_coeTrunc_refl hrr hA' hb'⟩
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc hA ha => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_trunc (tyOk_dsubst1 _ hA'), tmEqOk_coeTrunc_inTrunc hA' ha'⟩
    | _, _, _, _, _, _, _, .coeTrunc_squash hA hx hy => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨hΓ, _, hx'⟩ := interp_hasType hPref hSigOk hx
      have ⟨_, _, hy'⟩ := interp_hasType hPref hSigOk hy
      exact ⟨hΓ, tyEqOk_trunc (tyOk_dsubst1 _ hA'), tmEqOk_coeTrunc_squash hA' hx' hy'⟩
    | _, _, _, _, _, _, _, .coeTrunc_fhcom hA hv hc hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, hv'⟩ := interp_hasType hPref hSigOk hv
      have ⟨hΓ, _, hc'⟩ := interp_hasType hPref hSigOk hc
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyEqOk_trunc (tyOk_dsubst1 _ hA'), tmEqOk_coeTrunc_fhcom hA' hv' hc' hbd'⟩
    | _, _, _, _, _, _, _, .coeTrunc_cong hA hrr hrr' hb => by
      have ⟨_, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨hΓ, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_trunc (tyOk_dsubst1 _ (tyEqOk_refl_left hA')), tmEqOk_coeTrunc_cong hA' hrr hrr' hb'⟩
    | _, _, _, _, _, _, _, .com_trunc hA hu hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyEqOk_trunc (tyOk_dsubst1 _ hA'), tmEqOk_com_trunc hA' hu' hb' hbd'⟩
    | _, _, _, _, _, _, _, .lift_cTrunc ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cTrunc ha'⟩
    | _, _, _, _, _, _, _, .cTrunc_cong ha => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_cTrunc_cong ha'⟩
    | _, _, _, _, _, _, _, .id_inj_left h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_refl_left (tyEqOk_id_inj_ty h'), tmEqOk_id_inj_left h'⟩
    | _, _, _, _, _, _, _, .id_inj_right h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_refl_left (tyEqOk_id_inj_ty h'), tmEqOk_id_inj_right h'⟩
    | _, _, _, _, _, _, _, .idIn_cong hA ha0 ha1 hφ hp hconst => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨_, _, hp'⟩ := interp_tmEq hPref hSigOk hp
      have ⟨_, _, hc'⟩ := interp_tmEq hPref hSigOk hconst
      exact ⟨hΓ, tyEqOk_id hA' ha0' ha1', tmEqOk_idIn_cong hφ hp' hc'⟩
    | _, _, _, _, _, _, _, .idRec_idIn hA ha0 ha1 hC hd hp hconst => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hd'⟩ := interp_hasType hPref hSigOk hd
      have ⟨_, _, hp'⟩ := interp_hasType hPref hSigOk hp
      have ⟨_, _, hc'⟩ := interp_tmEq hPref hSigOk hconst
      exact ⟨hΓ,
        tyOk_tsubst2_id hA' ha0' ha1' hC'
          (tmEqOk_idIn_cong ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hp' hc'),
        tmEqOk_idRec_idIn hA' ha0' ha1' hC' hd' hp' hc'⟩
    | _, _, _, _, _, _, _, .idRec_fhcom hA ha0 ha1 hC hd ht ha hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hd'⟩ := interp_hasType hPref hSigOk hd
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ,
        tyOk_tsubst2_id hA' ha0' ha1' hC'
          (tmEqOk_fhcom_cong rfl rfl (tyEqOk_id hA' ha0' ha1') (CofEntails.refl _) (CofEntails.refl _)
            ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' ha' hbd'),
        tmEqOk_idRec_fhcom hA' ha0' ha1' hC' hd' ht' ha' hbd'⟩
    | _, _, _, _, _, _, _, .idRec_cong _ hA _ ha0 _ hC hd he => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_tmEq hPref hSigOk ha0
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨_, _, hd'⟩ := interp_tmEq hPref hSigOk hd
      have ⟨_, hIdA', he'⟩ := interp_tmEq hPref hSigOk he
      have ha1' : TermOk S_top _ _ _ _ := tmEqOk_id_inj_right hIdA'
      exact ⟨hΓ,
        tyOk_tsubst2_id (tyEqOk_refl_left hA') (tmEqOk_refl_left ha0') ha1'
          (tyEqOk_refl_left hC') (tmEqOk_refl_left he'),
        tmEqOk_idRec_cong hA' ha0' ha1' hC' hd' he'⟩
    | _, _, _, _, _, _, _, .coeId_refl hrr hA ha0 ha1 hb => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_id hA' ha0' ha1'),
        tmEqOk_coeId_refl hrr hA' ha0' ha1' hb'⟩
    | _, _, _, _, _, _, _, .coeId_idIn hA ha0 ha1 hp hconst => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨hΓ, _, hp'⟩ := interp_hasType hPref hSigOk hp
      have ⟨_, _, hc'⟩ := interp_tmEq hPref hSigOk hconst
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_id hA' ha0' ha1'),
        tmEqOk_coeId_idIn hA' ha0' ha1' hp' hc'⟩
    | _, _, _, _, _, _, _, .coeId_fhcom hA ha0 ha1 hv hc hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨_, _, hv'⟩ := interp_hasType hPref hSigOk hv
      have ⟨hΓ, _, hc'⟩ := interp_hasType hPref hSigOk hc
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_id hA' ha0' ha1'),
        tmEqOk_coeId_fhcom hA' ha0' ha1' hv' hc' hbd'⟩
    | _, _, _, _, _, _, _, .coeId_cong hA ha0 ha1 hrr hrr' hb => by
      have ⟨_, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_tmEq hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_tmEq hPref hSigOk ha1
      have ⟨hΓ, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_id (tyEqOk_refl_left hA') (tmEqOk_refl_left ha0') (tmEqOk_refl_left ha1')),
        tmEqOk_coeId_cong hA' ha0' ha1' hrr hrr' hb'⟩
    | _, _, _, _, _, _, _, .com_id hA ha0 ha1 hu hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_id hA' ha0' ha1'),
        tmEqOk_com_id hA' ha0' ha1' hu' hb' hbd'⟩
    | _, _, _, _, _, _, _, .lift_cId ha ha0 ha1 => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cId ha' ha0' ha1'⟩
    | _, _, _, _, _, _, _, .cId_cong ha ha0 ha1 => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨_, _, ha0'⟩ := interp_tmEq hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_tmEq hPref hSigOk ha1
      exact ⟨hΓ, tyOk_u _, tmEqOk_cId_cong ha' ha0' ha1'⟩
    | _, _, _, _, _, _, _, .quotIn_cong hA hR ha => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_quot hA' hR', tmEqOk_quotIn_cong ha'⟩
    | _, _, _, _, _, _, _, .quotEq_zero hA hR ha0 _ _ => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      exact ⟨hΓ, tyEqOk_quot hA' hR', tmEqOk_quotEq_zero ha0'⟩
    | _, _, _, _, _, _, _, .quotEq_one hA hR _ ha1 _ => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyEqOk_quot hA' hR', tmEqOk_quotEq_one ha1'⟩
    | _, _, _, _, _, _, _, .quotEq_cong hA hR ha0 ha1 hrel hrr => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, _, ha0'⟩ := interp_tmEq hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_tmEq hPref hSigOk ha1
      have ⟨_, _, hrel'⟩ := interp_tmEq hPref hSigOk hrel
      exact ⟨hΓ, tyEqOk_quot hA' hR', tmEqOk_quotEq_cong ha0' ha1' hrel' hrr⟩
    | _, _, _, _, _, _, _, .quotTrunc_r0 _ hx hy hp _ => by
      have ⟨hΓ, hQ, hx'⟩ := interp_hasType hPref hSigOk hx
      have ⟨_, _, hy'⟩ := interp_hasType hPref hSigOk hy
      have ⟨_, _, hp'⟩ := interp_hasType hPref hSigOk hp
      exact ⟨hΓ, hQ, tmEqOk_quotTrunc_r0 hx' hy' hp'⟩
    | _, _, _, _, _, _, _, .quotTrunc_r1 _ hx hy _ hq => by
      have ⟨hΓ, hQ, hx'⟩ := interp_hasType hPref hSigOk hx
      have ⟨_, _, hy'⟩ := interp_hasType hPref hSigOk hy
      have ⟨_, _, hq'⟩ := interp_hasType hPref hSigOk hq
      exact ⟨hΓ, hQ, tmEqOk_quotTrunc_r1 hx' hy' hq'⟩
    | _, _, _, _, _, _, _, .quotTrunc_s0 _ hx hy hp hq => by
      have ⟨hΓ, hQ, hx'⟩ := interp_hasType hPref hSigOk hx
      have ⟨_, _, hy'⟩ := interp_hasType hPref hSigOk hy
      have ⟨_, _, hp'⟩ := interp_hasType hPref hSigOk hp
      have ⟨_, _, hq'⟩ := interp_hasType hPref hSigOk hq
      exact ⟨hΓ, hQ, tmEqOk_quotTrunc_s0 hx' hy' hp' hq'⟩
    | _, _, _, _, _, _, _, .quotTrunc_s1 _ hx hy hp hq => by
      have ⟨hΓ, hQ, hx'⟩ := interp_hasType hPref hSigOk hx
      have ⟨_, _, hy'⟩ := interp_hasType hPref hSigOk hy
      have ⟨_, _, hp'⟩ := interp_hasType hPref hSigOk hp
      have ⟨_, _, hq'⟩ := interp_hasType hPref hSigOk hq
      exact ⟨hΓ, hQ, tmEqOk_quotTrunc_s1 hx' hy' hp' hq'⟩
    | _, _, _, _, _, _, _, .quotTrunc_cong hx hy hp hq hrr hss => by
      have ⟨hΓ, hQ, hx'⟩ := interp_tmEq hPref hSigOk hx
      have ⟨_, _, hy'⟩ := interp_tmEq hPref hSigOk hy
      have ⟨_, _, hp'⟩ := interp_tmEq hPref hSigOk hp
      have ⟨_, _, hq'⟩ := interp_tmEq hPref hSigOk hq
      exact ⟨hΓ, hQ, tmEqOk_quotTrunc_cong hx' hy' hp' hq' hrr hss⟩
    | _, _, _, _, _, _, _, .quotRec_quotIn hA hR hC hf _ _ ha => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_quot hA' hR') hC' (tmEqOk_quotIn_cong ha'),
        tmEqOk_quotRec_quotIn hA' hf' ha'⟩
    | _, _, _, _, _, _, _, .quotRec_quotEq r hA hR hC hf heq htr ha0 ha1 hrel => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, heq'⟩ := interp_hasType hPref hSigOk heq
      have ⟨_, _, htr'⟩ := interp_hasType hPref hSigOk htr
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨_, _, hrel'⟩ := interp_hasType hPref hSigOk hrel
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_quot hA' hR') hC' (tmEqOk_quotEq_cong ha0' ha1' hrel' (CofEntails.refl r)),
        tmEqOk_quotRec_quotEq r hA' hR' hC' hf' heq' htr' ha0' ha1' hrel'⟩
    | _, _, _, _, _, _, _, .quotRec_quotTrunc r s hA hR hC hf heq htr hx hy hp hq => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, heq'⟩ := interp_hasType hPref hSigOk heq
      have ⟨_, _, htr'⟩ := interp_hasType hPref hSigOk htr
      have ⟨_, _, hx'⟩ := interp_hasType hPref hSigOk hx
      have ⟨_, _, hy'⟩ := interp_hasType hPref hSigOk hy
      have ⟨_, _, hp'⟩ := interp_hasType hPref hSigOk hp
      have ⟨_, _, hq'⟩ := interp_hasType hPref hSigOk hq
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_quot hA' hR') hC'
          (tmEqOk_quotTrunc_cong hx' hy' hp' hq' (CofEntails.refl r) (CofEntails.refl s)),
        tmEqOk_quotRec_quotTrunc r s hA' hR' hC' hf' heq' htr' hx' hy' hp' hq'⟩
    | _, _, _, _, _, _, _, .quotRec_fhcom hA hR hC hf heq htr ht ha hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, heq'⟩ := interp_hasType hPref hSigOk heq
      have ⟨_, _, htr'⟩ := interp_hasType hPref hSigOk htr
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ,
        tyOk_tsubst1 (tyEqOk_quot hA' hR') hC'
          (tmEqOk_fhcom_cong rfl rfl (tyEqOk_quot hA' hR') (CofEntails.refl _) (CofEntails.refl _)
            ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' ha' hbd'),
        tmEqOk_quotRec_fhcom hA' hR' hC' hf' heq' htr' ht' ha' hbd'⟩
    | _, _, _, _, _, _, _, .quotRec_cong hA hR _ hC hf heq htr hx => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_tmEq hPref hSigOk hf
      have ⟨_, _, heq'⟩ := interp_tmEq hPref hSigOk heq
      have ⟨_, _, htr'⟩ := interp_tmEq hPref hSigOk htr
      have ⟨_, _, hx'⟩ := interp_tmEq hPref hSigOk hx
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_quot hA' hR') (tyEqOk_refl_left hC') (tmEqOk_refl_left hx'),
        tmEqOk_quotRec_cong hA' hR' hC' hf' heq' htr' hx'⟩
    | _, _, _, _, _, _, _, .coeQuot_refl hrr hA hR hb => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_quot hA' hR'), tmEqOk_coeQuot_refl hrr hA' hR' hb'⟩
    | _, _, _, _, _, _, _, .coeQuot_quotIn hA hR ha => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_quot hA' hR'), tmEqOk_coeQuot_quotIn hA' hR' ha'⟩
    | _, _, _, _, _, _, _, .coeQuot_quotEq hA hR ha0 ha1 hrel => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨hΓ, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨_, _, hrel'⟩ := interp_hasType hPref hSigOk hrel
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_quot hA' hR'), tmEqOk_coeQuot_quotEq hA' hR' ha0' ha1' hrel'⟩
    | _, _, _, _, _, _, _, .coeQuot_quotTrunc hA hR hx hy hp hq => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨hΓ, _, hx'⟩ := interp_hasType hPref hSigOk hx
      have ⟨_, _, hy'⟩ := interp_hasType hPref hSigOk hy
      have ⟨_, _, hp'⟩ := interp_hasType hPref hSigOk hp
      have ⟨_, _, hq'⟩ := interp_hasType hPref hSigOk hq
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_quot hA' hR'), tmEqOk_coeQuot_quotTrunc hA' hR' hx' hy' hp' hq'⟩
    | _, _, _, _, _, _, _, .coeQuot_fhcom hA hR hv hc hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, _, hv'⟩ := interp_hasType hPref hSigOk hv
      have ⟨hΓ, _, hc'⟩ := interp_hasType hPref hSigOk hc
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_quot hA' hR'), tmEqOk_coeQuot_fhcom hA' hR' hv' hc' hbd'⟩
    | _, _, _, _, _, _, _, .coeQuot_cong _ hA hR hrr hrr' hb => by
      have ⟨_, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyEq hPref hSigOk hR
      have ⟨hΓ, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_quot (tyEqOk_refl_left hA') (tyEqOk_refl_left hR')),
        tmEqOk_coeQuot_cong hA' hR' hrr hrr' hb'⟩
    | _, _, _, _, _, _, _, .com_quot hA hR hu hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hR'⟩ := interp_tyWf hPref hSigOk hR
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_quot hA' hR'), tmEqOk_com_quot hA' hR' hu' hb' hbd'⟩
    | _, _, _, _, _, _, _, .lift_cQuot ha hr => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hr'⟩ := interp_hasType hPref hSigOk hr
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cQuot ha' hr'⟩
    | _, _, _, _, _, _, _, .cQuot_cong _ ha hr => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨_, _, hr'⟩ := interp_tmEq hPref hSigOk hr
      exact ⟨hΓ, tyOk_u _, tmEqOk_cQuot_cong ha' hr'⟩
    | _, _, _, _, _, _, _, .pushout_inj_f h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_pi (tyEqOk_refl_left (tyEqOk_pushout_inj_C h'))
        (tyEqOk_tshift_q (tyEqOk_refl_left (tyEqOk_pushout_inj_A h'))),
        tmEqOk_pushout_inj_f h'⟩
    | _, _, _, _, _, _, _, .pushout_inj_g h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_pi (tyEqOk_refl_left (tyEqOk_pushout_inj_C h'))
        (tyEqOk_tshift_q (tyEqOk_refl_left (tyEqOk_pushout_inj_B h'))),
        tmEqOk_pushout_inj_g h'⟩
    | _, _, _, _, _, _, _, .inlP_cong hA hB hC hf hg ha => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_pushout hA' hB' hC' hf' hg', tmEqOk_inlP_cong ha'⟩
    | _, _, _, _, _, _, _, .inrP_cong hA hB hC hf hg hb => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_pushout hA' hB' hC' hf' hg', tmEqOk_inrP_cong hb'⟩
    | _, _, _, _, _, _, _, .glueP_zero hA hB hC hf hg hc => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, _, hc'⟩ := interp_hasType hPref hSigOk hc
      exact ⟨hΓ, tyEqOk_pushout hA' hB' hC' hf' hg', tmEqOk_glueP_zero hf' hc'⟩
    | _, _, _, _, _, _, _, .glueP_one hA hB hC hf hg hc => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, _, hc'⟩ := interp_hasType hPref hSigOk hc
      exact ⟨hΓ, tyEqOk_pushout hA' hB' hC' hf' hg', tmEqOk_glueP_one hg' hc'⟩
    | _, _, _, _, _, _, _, .glueP_cong hA hB hC hf hg hc hrr => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_tmEq hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_tmEq hPref hSigOk hg
      have ⟨_, _, hc'⟩ := interp_tmEq hPref hSigOk hc
      exact ⟨hΓ, tyEqOk_pushout hA' hB' hC' (tmEqOk_refl_left hf') (tmEqOk_refl_left hg'),
        tmEqOk_glueP_cong hf' hg' hc' hrr⟩
    | _, _, _, _, _, _, _, .pushoutRec_inlP hA hB hC hf hg hM hfl _ _ _ _ ha => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, hM'⟩ := interp_tyWf hPref hSigOk hM
      have ⟨_, _, hfl'⟩ := interp_hasType hPref hSigOk hfl
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_pushout hA' hB' hC' hf' hg') hM' (tmEqOk_inlP_cong ha'),
        tmEqOk_pushoutRec_inlP hA' hfl' ha'⟩
    | _, _, _, _, _, _, _, .pushoutRec_inrP hA hB hC hf hg hM _ hfr _ _ _ hb => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, hM'⟩ := interp_tyWf hPref hSigOk hM
      have ⟨_, _, hfr'⟩ := interp_hasType hPref hSigOk hfr
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_pushout hA' hB' hC' hf' hg') hM' (tmEqOk_inrP_cong hb'),
        tmEqOk_pushoutRec_inrP hB' hfr' hb'⟩
    | _, _, _, _, _, _, _, .pushoutRec_glueP r hA hB hC hf hg hM _ _ hfg hfg0 hfg1 hc => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, hM'⟩ := interp_tyWf hPref hSigOk hM
      have ⟨_, _, hfg'⟩ := interp_hasType hPref hSigOk hfg
      have ⟨_, _, hfg0'⟩ := interp_tmEq hPref hSigOk hfg0
      have ⟨_, _, hfg1'⟩ := interp_tmEq hPref hSigOk hfg1
      have ⟨_, _, hc'⟩ := interp_hasType hPref hSigOk hc
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_pushout hA' hB' hC' hf' hg') hM'
          (tmEqOk_glueP_cong hf' hg' hc' (CofEntails.refl r)),
        tmEqOk_pushoutRec_glueP r hA' hB' hC' hf' hg' hM' hfg' hfg0' hfg1' hc'⟩
    | _, _, _, _, _, _, _, .pushoutRec_fhcom hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ht ha hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, hM'⟩ := interp_tyWf hPref hSigOk hM
      have ⟨_, _, hfl'⟩ := interp_hasType hPref hSigOk hfl
      have ⟨_, _, hfr'⟩ := interp_hasType hPref hSigOk hfr
      have ⟨_, _, hfg'⟩ := interp_hasType hPref hSigOk hfg
      have ⟨_, _, hfg0'⟩ := interp_tmEq hPref hSigOk hfg0
      have ⟨_, _, hfg1'⟩ := interp_tmEq hPref hSigOk hfg1
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ,
        tyOk_tsubst1 (tyEqOk_pushout hA' hB' hC' hf' hg') hM'
          (tmEqOk_fhcom_cong rfl rfl (tyEqOk_pushout hA' hB' hC' hf' hg')
            (CofEntails.refl _) (CofEntails.refl _)
            ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' ha' hbd'),
        tmEqOk_pushoutRec_fhcom hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' ht' ha' hbd'⟩
    | _, _, _, _, _, _, _, .pushoutRec_cong hA hB hC hf hg _ hM hfl hfr hfg hfg0 hfg1 hx => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, hM'⟩ := interp_tyEq hPref hSigOk hM
      have ⟨_, _, hfl'⟩ := interp_tmEq hPref hSigOk hfl
      have ⟨_, _, hfr'⟩ := interp_tmEq hPref hSigOk hfr
      have ⟨_, _, hfg'⟩ := interp_tmEq hPref hSigOk hfg
      have ⟨_, _, hfg0'⟩ := interp_tmEq hPref hSigOk hfg0
      have ⟨_, _, hfg1'⟩ := interp_tmEq hPref hSigOk hfg1
      have ⟨_, _, hx'⟩ := interp_tmEq hPref hSigOk hx
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_pushout hA' hB' hC' hf' hg') (tyEqOk_refl_left hM') (tmEqOk_refl_left hx'),
        tmEqOk_pushoutRec_cong hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' hx'⟩
    | _, _, _, _, _, _, _, .coePushout_refl hrr hA hB hC hf hg hb => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_pushout hA' hB' hC' hf' hg'),
        tmEqOk_coePushout_refl hrr hA' hB' hC' hf' hg' hb'⟩
    | _, _, _, _, _, _, _, .coePushout_inlP hA hB hC hf hg ha => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_pushout hA' hB' hC' hf' hg'),
        tmEqOk_coePushout_inlP hA' hB' hC' hf' hg' ha'⟩
    | _, _, _, _, _, _, _, .coePushout_inrP hA hB hC hf hg hb => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_pushout hA' hB' hC' hf' hg'),
        tmEqOk_coePushout_inrP hA' hB' hC' hf' hg' hb'⟩
    | _, _, _, _, _, _, _, .coePushout_glueP hA hB hC hf hg hc => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨hΓ, _, hc'⟩ := interp_hasType hPref hSigOk hc
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_pushout hA' hB' hC' hf' hg'),
        tmEqOk_coePushout_glueP hA' hB' hC' hf' hg' hc'⟩
    | _, _, _, _, _, _, _, .coePushout_fhcom hA hB hC hf hg hv hc hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, _, hv'⟩ := interp_hasType hPref hSigOk hv
      have ⟨hΓ, _, hc'⟩ := interp_hasType hPref hSigOk hc
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_pushout hA' hB' hC' hf' hg'),
        tmEqOk_coePushout_fhcom hA' hB' hC' hf' hg' hv' hc' hbd'⟩
    | _, _, _, _, _, _, _, .coePushout_cong hA hB hC hf hg hrr hrr' hb => by
      have ⟨_, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyEq hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_tmEq hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_tmEq hPref hSigOk hg
      have ⟨hΓ, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_pushout (tyEqOk_refl_left hA') (tyEqOk_refl_left hB')
          (tyEqOk_refl_left hC') (tmEqOk_refl_left hf') (tmEqOk_refl_left hg')),
        tmEqOk_coePushout_cong hA' hB' hC' hf' hg' hrr hrr' hb'⟩
    | _, _, _, _, _, _, _, .com_pushout hA hB hC hf hg hu hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_pushout hA' hB' hC' hf' hg'),
        tmEqOk_com_pushout hA' hB' hC' hf' hg' hu' hb' hbd'⟩
    | _, _, _, _, _, _, _, .lift_cPushout ha hb hc hf hg => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hc'⟩ := interp_hasType hPref hSigOk hc
      have ⟨_, _, hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cPushout ha' hb' hc' hf' hg'⟩
    | _, _, _, _, _, _, _, .cPushout_cong ha hb hc hf hg => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      have ⟨_, _, hc'⟩ := interp_tmEq hPref hSigOk hc
      have ⟨_, _, hf'⟩ := interp_tmEq hPref hSigOk hf
      have ⟨_, _, hg'⟩ := interp_tmEq hPref hSigOk hg
      exact ⟨hΓ, tyOk_u _, tmEqOk_cPushout_cong ha' hb' hc' hf' hg'⟩
end

/-- Semantic soundness of any assumption-free well-formed signature prefix `S` inside `S_top`. -/
theorem sigWf_ok {S_top : Sig} {S : Sig}
    (hPref : SigPrefix S S_top) (hAF : AssumptionFree S) (hSig : SigWf S) : SigOk S_top S := by
  induction hSig with
  | nil => exact fun _ _ h => by simp [Sig.lookup_nil] at h
  | @defDecl S A body u hSig _ _ hA hbody ih =>
      have ⟨hAF, _⟩ := hAF.of_snoc
      have hPrefPrev : SigPrefix S S_top := SigPrefix.trans (SigPrefix.snoc S _) hPref
      have hPrev : SigOk S_top S := ih hPrefPrev hAF
      intro c decl hlook
      by_cases hEq : c = S.len
      · subst hEq
        rw [Sig.lookup_snoc_eq] at hlook
        cases hlook
        refine ⟨fun ls1 ls2 _ hls => (interp_tyEq hPrefPrev hPrev (hA.lsubst_cong hls)).2,
          body, Or.inl rfl, fun ls1 ls2 _ hls => ?_⟩
        exact (interp_tmEq hPrefPrev hPrev (hbody.lmap_cong (fun i => hls.getD_eqv i))).2.2
      · rw [Sig.lookup_snoc_of_ne hEq] at hlook
        exact hPrev c decl hlook
  | @opaqueDecl S A body u hSig _ _ hA hbody ih =>
      have ⟨hAF, _⟩ := hAF.of_snoc
      have hPrefPrev : SigPrefix S S_top := SigPrefix.trans (SigPrefix.snoc S _) hPref
      have hPrev : SigOk S_top S := ih hPrefPrev hAF
      intro c decl hlook
      by_cases hEq : c = S.len
      · subst hEq
        rw [Sig.lookup_snoc_eq] at hlook
        cases hlook
        refine ⟨fun ls1 ls2 _ hls => (interp_tyEq hPrefPrev hPrev (hA.lsubst_cong hls)).2,
          body, Or.inr rfl, fun ls1 ls2 _ hls => ?_⟩
        exact (interp_tmEq hPrefPrev hPrev (hbody.lmap_cong (fun i => hls.getD_eqv i))).2.2
      · rw [Sig.lookup_snoc_of_ne hEq] at hlook
        exact hPrev c decl hlook
  | axiomDecl _ _ _ => exact False.elim (hAF.of_snoc.2 rfl)

/-- Every assumption-free well-formed `F3` signature is semantically valid in itself. -/
theorem sigWf_sound {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) : SigOk S S :=
  sigWf_ok (SigPrefix.refl S) hAF hSig

end Feijoa.Model
