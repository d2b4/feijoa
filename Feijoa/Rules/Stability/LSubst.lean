module

public import Feijoa.Rules.Stability.SigFace

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## Universe Level Substitution Stability (`lmap`, `lsubst`, and `lmap_cong`) -/

set_option maxHeartbeats 2400000 in
mutual
  theorem CtxWf.lmap {S : Sig} (f : Nat → Lvl) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWf S Φ Γ → CtxWf S Φ (Γ.lmap f)
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .snoc hΓ hA => .snoc (hΓ.lmap f) (hA.lmap f)

  theorem TyWf.lmap {S : Sig} (f : Nat → Lvl) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A → TyWf S Φ (Γ.lmap f) (A.lmap f)
    | _, _, _, _, _, .empty hΓ => .empty (hΓ.lmap f)
    | _, _, _, _, _, .unit hΓ => .unit (hΓ.lmap f)
    | _, _, _, _, _, .bool hΓ => .bool (hΓ.lmap f)
    | _, _, _, _, _, .nat hΓ => .nat (hΓ.lmap f)
    | _, _, _, _, _, .sum hA hB => .sum (hA.lmap f) (hB.lmap f)
    | _, _, _, _, _, .pi hA hB => .pi (hA.lmap f) (hB.lmap f)
    | _, _, _, _, _, .sigma hA hB => .sigma (hA.lmap f) (hB.lmap f)
    | _, _, _, _, _, .pathP hA h0 h1 => by
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have h0' := h0.lmap f; rw [Ty.dsubst1_lmap] at h0'
        have h1' := h1.lmap f; rw [Ty.dsubst1_lmap] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, .u l hΓ => .u (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, .el ha => .el (ha.lmap f)
    | _, _, _, _, _, .glue hT hB he => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .glue (hT.lmap f) (hB.lmap f) he'
    | _, _, _, _, _, .list hA => .list (hA.lmap f)
    | _, _, _, _, _, .s1 hΓ => .s1 (hΓ.lmap f)
    | _, _, _, _, _, .susp hA => .susp (hA.lmap f)
    | _, _, _, _, _, .trunc hA => .trunc (hA.lmap f)
    | _, _, _, _, _, .id hA h0 h1 => .id (hA.lmap f) (h0.lmap f) (h1.lmap f)
    | _, _, _, _, _, .quot hA hR => by
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        exact .quot (hA.lmap f) hR'
    | _, _, _, _, _, .pushout hA hB hC hf hg => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .pushout (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg'

  theorem HasType.lmap {S : Sig} (f : Nat → Lvl) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → HasType S Φ (Γ.lmap f) (t.lmap f) (A.lmap f)
    | _, _, _, _, _, _, .var hΓ x => by
        rw [← Ctx.lookup_lmap]
        exact .var (hΓ.lmap f) x
    | _, _, _, _, _, _, .const hΓ hc hlen => by
        rw [Ty.closedShift_lmap, Ty.lmap_lsubst_map]
        exact .const (hΓ.lmap f) hc (by simp [hlen])
    | _, _, _, _, _, _, .emptyRec hC ht => by
        rw [Ty.tsubst1_lmap]
        exact .emptyRec (hC.lmap f) (ht.lmap f)
    | _, _, _, _, _, _, .tt hΓ => .tt (hΓ.lmap f)
    | _, _, _, _, _, _, .true hΓ => .true (hΓ.lmap f)
    | _, _, _, _, _, _, .false hΓ => .false (hΓ.lmap f)
    | _, _, _, _, _, _, .boolRec hC ht h0 h1 => by
        rw [Ty.tsubst1_lmap]
        have h0' := h0.lmap f; rw [Ty.tsubst1_lmap] at h0'
        have h1' := h1.lmap f; rw [Ty.tsubst1_lmap] at h1'
        exact .boolRec (hC.lmap f) (ht.lmap f) h0' h1'
    | _, _, _, _, _, _, .zero hΓ => .zero (hΓ.lmap f)
    | _, _, _, _, _, _, .natLit k hΓ => .natLit k (hΓ.lmap f)
    | _, _, _, _, _, _, .succ ht => .succ (ht.lmap f)
    | _, _, _, _, _, _, .natRec hC hz hs ht => by
        rw [Ty.tsubst1_lmap]
        have hz' := hz.lmap f; rw [Ty.tsubst1_lmap] at hz'
        have hs' := hs.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_natStep] at hs'
        exact .natRec (hC.lmap f) hz' hs' (ht.lmap f)
    | _, _, _, _, _, _, .inl hA hB ht => .inl (hA.lmap f) (hB.lmap f) (ht.lmap f)
    | _, _, _, _, _, _, .inr hA hB hu => .inr (hA.lmap f) (hB.lmap f) (hu.lmap f)
    | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht => by
        rw [Ty.tsubst1_lmap]
        have hu' := hu.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inlSub] at hu'
        have hv' := hv.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inrSub] at hv'
        exact .sumRec (hA.lmap f) (hB.lmap f) (hC.lmap f) hu' hv' (ht.lmap f)
    | _, _, _, _, _, _, .lam hA ht => .lam (hA.lmap f) (ht.lmap f)
    | _, _, _, _, _, _, .app hf hu => by
        rw [Ty.tsubst1_lmap]
        exact .app (hf.lmap f) (hu.lmap f)
    | _, _, _, _, _, _, .pair hA hB ht hu => by
        have hu' := hu.lmap f; rw [Ty.tsubst1_lmap] at hu'
        exact .pair (hA.lmap f) (hB.lmap f) (ht.lmap f) hu'
    | _, _, _, _, _, _, .fst hp => .fst (hp.lmap f)
    | _, _, _, _, _, _, .snd hp => by
        rw [Ty.tsubst1_lmap]
        exact .snd (hp.lmap f)
    | _, _, _, _, _, _, .plam hA ht h0 h1 => by
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have h0' := h0.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at h0'
        have h1' := h1.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at h1'
        exact .plam hA' ht' h0' h1'
    | _, _, _, _, _, _, .papp hp r => by
        rw [Ty.dsubst1_lmap]
        exact .papp (hp.lmap f) r
    | _, _, _, _, _, _, .abort hbot hA => .abort hbot (hA.lmap f)
    | _, _, _, _, _, _, .split hcov hA ht hu hov =>
        .split hcov (hA.lmap f) (ht.lmap f) (hu.lmap f) (hov.lmap f)
    | _, _, _, _, _, _, .com hA ht hb hcap => by
        rw [Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hb' := hb.lmap f; rw [Ty.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at hcap'
        exact .com hA' ht' hb' hcap'
    | _, _, _, _, _, _, .fhcom hd hA ht hb hcap => by
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .fhcom (by rw [Ty.hasFhcom_lmap]; exact hd) (hA.lmap f) ht' (hb.lmap f) hcap'
    | _, _, _, _, _, _, .ann hA ht => .ann (hA.lmap f) (ht.lmap f)
    | _, _, _, _, _, _, .cEmpty l hΓ => .cEmpty (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, .cUnit l hΓ => .cUnit (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, .cBool l hΓ => .cBool (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, .cNat l hΓ => .cNat (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, .cU hjl hΓ => .cU (hjl.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, .cSum ha hb => .cSum (ha.lmap f) (hb.lmap f)
    | _, _, _, _, _, _, .cPi ha hb => .cPi (ha.lmap f) (hb.lmap f)
    | _, _, _, _, _, _, .cSigma ha hb => .cSigma (ha.lmap f) (hb.lmap f)
    | _, _, _, _, _, _, .cPathP ha h0 h1 => by
        have ha' := ha.lmap f; rw [Ctx.dshift_lmap] at ha'
        have h0' := h0.lmap f; simp only [Ty.lmap, Tm.dsubst1_lmap] at h0'
        have h1' := h1.lmap f; simp only [Ty.lmap, Tm.dsubst1_lmap] at h1'
        exact .cPathP ha' h0' h1'
    | _, _, _, _, _, _, .cGlue ht hb he => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .cGlue (ht.lmap f) (hb.lmap f) he'
    | _, _, _, _, _, _, .lift ha => .lift (ha.lmap f)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .glueTm (hT.lmap f) (hB.lmap f) he' (ht.lmap f) (ha.lmap f) (hbd.lmap f)
    | _, _, _, _, _, _, .unglue hT hB he hg => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .unglue (hT.lmap f) (hB.lmap f) he' (hg.lmap f)
    | _, _, _, _, _, _, .nil hA => .nil (hA.lmap f)
    | _, _, _, _, _, _, .cons hh ht => .cons (hh.lmap f) (ht.lmap f)
    | _, _, _, _, _, _, .listRec hA hC hz hc hxs => by
        rw [Ty.tsubst1_lmap]
        have hz' := hz.lmap f; rw [Ty.tsubst1_lmap] at hz'
        have hc' := hc.lmap f
        simp only [Ctx.lmap, Ty.lmap, ← Ty.tren_lmap_comm, ← Ty.tsubst_lmap_comm,
          TSub.lmap_listStep] at hc'
        exact .listRec (hA.lmap f) (hC.lmap f) hz' hc' (hxs.lmap f)
    | _, _, _, _, _, _, .cList ha => .cList (ha.lmap f)
    | _, _, _, _, _, _, .base hΓ => .base (hΓ.lmap f)
    | _, _, _, _, _, _, .loop r hΓ => .loop r (hΓ.lmap f)
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx => by
        rw [Ty.tsubst1_lmap]
        have hb' := hb.lmap f; rw [Ty.tsubst1_lmap] at hb'
        have hl' := hl.lmap f; rw [Ctx.dshift_lmap, Ty.tsubst1_lmap, Ty.dshift_lmap] at hl'
        have hl0' := hl0.lmap f; rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap] at hl0'
        have hl1' := hl1.lmap f; rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap] at hl1'
        exact .s1Rec (hC.lmap f) hb' hl' hl0' hl1' (hx.lmap f)
    | _, _, _, _, _, _, .cS1 l hΓ => .cS1 (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, .north hA => .north (hA.lmap f)
    | _, _, _, _, _, _, .south hA => .south (hA.lmap f)
    | _, _, _, _, _, _, .merid r ha => .merid r (ha.lmap f)
    | _, _, _, _, _, _, .suspRec hA hC hn hs hm hm0 hm1 hx => by
        rw [Ty.tsubst1_lmap]
        have hn' := hn.lmap f; rw [Ty.tsubst1_lmap] at hn'
        have hs' := hs.lmap f; rw [Ty.tsubst1_lmap] at hs'
        have hm' := hm.lmap f
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap, ← Ty.tsubst_lmap_comm,
          TSub.lmap_suspMerid] at hm'
        have hm0' := hm0.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm0'
        have hm1' := hm1.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm1'
        exact .suspRec (hA.lmap f) (hC.lmap f) hn' hs' hm' hm0' hm1' (hx.lmap f)
    | _, _, _, _, _, _, .coeSusp hA hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        exact .coeSusp hA' hb'
    | _, _, _, _, _, _, .cSusp ha => .cSusp (ha.lmap f)
    | _, _, _, _, _, _, .inTrunc ha => .inTrunc (ha.lmap f)
    | _, _, _, _, _, _, .squash r hx hy => .squash r (hx.lmap f) (hy.lmap f)
    | _, _, _, _, _, _, .truncRec hA hC hf hsq hx => by
        rw [Ty.tsubst1_lmap]
        have hf' := hf.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inTruncSub] at hf'
        have hsq' := hsq.lmap f; rw [truncSqTy_lmap] at hsq'
        exact .truncRec (hA.lmap f) (hC.lmap f) hf' hsq' (hx.lmap f)
    | _, _, _, _, _, _, .coeTrunc hA hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        exact .coeTrunc hA' hb'
    | _, _, _, _, _, _, .cTrunc ha => .cTrunc (ha.lmap f)
    | _, _, _, _, _, _, .idIn hA h0 h1 hp hc => by
        have hp' := hp.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hp'
        have hc' := hc.lmap f; simp only [Ctx.dshift_lmap, Tm.lmap, Tm.dshift_lmap, Ty.dshift_lmap] at hc'
        exact .idIn (hA.lmap f) (h0.lmap f) (h1.lmap f) hp' hc'
    | _, _, _, _, _, _, .idRec hA h0 hC hd he => by
        rw [Ty.tsubst2_lmap]
        have hC' := hC.lmap f; simp only [Ctx.lmap, Ty.lmap, Ty.tshift_lmap, Tm.tshift_lmap, Tm.lmap] at hC'
        have hd' := hd.lmap f; rw [Ty.tsubst2_lmap, Tm.reflId_lmap] at hd'
        exact .idRec (hA.lmap f) (h0.lmap f) hC' hd' (he.lmap f)
    | _, _, _, _, _, _, .coeId hA h0 h1 hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have h0' := h0.lmap f; rw [Ctx.dshift_lmap] at h0'
        have h1' := h1.lmap f; rw [Ctx.dshift_lmap] at h1'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hb'
        exact .coeId hA' h0' h1' hb'
    | _, _, _, _, _, _, .cId ha h0 h1 => .cId (ha.lmap f) (h0.lmap f) (h1.lmap f)
    | _, _, _, _, _, _, .quotIn hA hR ha => by
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        exact .quotIn (hA.lmap f) hR' (ha.lmap f)
    | _, _, _, _, _, _, .quotEq r hA hR h0 h1 hrel => by
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        have hrel' := hrel.lmap f; rw [Ty.tsubst2_lmap] at hrel'
        exact .quotEq r (hA.lmap f) hR' (h0.lmap f) (h1.lmap f) hrel'
    | _, _, _, _, _, _, .quotTrunc r s hx hy hp hq => by
        have hp' := hp.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hp'
        have hq' := hq.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hq'
        exact .quotTrunc r s (hx.lmap f) (hy.lmap f) hp' hq'
    | _, _, _, _, _, _, .quotRec hA hR hC hf heq htr hx => by
        rw [Ty.tsubst1_lmap]
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        have hf' := hf.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_quotInSub] at hf'
        have heq' := heq.lmap f; rw [quotEqTy_lmap] at heq'
        have htr' := htr.lmap f; rw [quotSetTy_lmap] at htr'
        exact .quotRec (hA.lmap f) hR' (hC.lmap f) hf' heq' htr' (hx.lmap f)
    | _, _, _, _, _, _, .coeQuot hA hR hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.tshift_lmap] at hR'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        exact .coeQuot hA' hR' hb'
    | _, _, _, _, _, _, .cQuot ha hr => by
        have hr' := hr.lmap f; simp only [Ctx.lmap, Ty.lmap, Ty.tshift_lmap] at hr'
        exact .cQuot (ha.lmap f) hr'
    | _, _, _, _, _, _, .inlP hA hB hC hf hg ha => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .inlP (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg' (ha.lmap f)
    | _, _, _, _, _, _, .inrP hA hB hC hf hg hb => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .inrP (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg' (hb.lmap f)
    | _, _, _, _, _, _, .glueP r hA hB hC hf hg hc => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .glueP r (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg' (hc.lmap f)
    | _, _, _, _, _, _, .pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hx => by
        rw [Ty.tsubst1_lmap]
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        have hfl' := hfl.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfl'
        have hfr' := hfr.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfr'
        have hfg' := hfg.lmap f
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap] at hfg'
        rw [← Ty.tsubst_lmap_comm, TSub.lmap_gluePSub, Ty.dshift_lmap] at hfg'
        have hfg0' := hfg0.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfg0'
        have hfg1' := hfg1.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfg1'
        exact .pushoutRec (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg'
          (hM.lmap f) hfl' hfr' hfg' hfg0' hfg1' (hx.lmap f)
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap f; rw [Ctx.dshift_lmap] at hB'
        have hC' := hC.lmap f; rw [Ctx.dshift_lmap] at hC'
        have hf' := hf.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hg'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hb'
        exact .coePushout hA' hB' hC' hf' hg' hb'
    | _, _, _, _, _, _, .cPushout ha hb hc hf hg => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .cPushout (ha.lmap f) (hb.lmap f) (hc.lmap f) hf' hg'
    | _, _, _, _, _, _, .conv ht hAB => .conv (ht.lmap f) (hAB.lmap f)

  theorem TyEq.lmap {S : Sig} (f : Nat → Lvl) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n},
        TyEq S Φ Γ A B → TyEq S Φ (Γ.lmap f) (A.lmap f) (B.lmap f)
    | _, _, _, _, _, _, .refl hA => .refl (hA.lmap f)
    | _, _, _, _, _, _, .sym h' => .sym (h'.lmap f)
    | _, _, _, _, _, _, .trans h1 h2 => .trans (h1.lmap f) (h2.lmap f)
    | _, _, _, _, _, _, .absurd hbot hA hB => .absurd hbot (hA.lmap f) (hB.lmap f)
    | _, _, _, _, _, _, .split hcov hA hB h1 h2 =>
        .split hcov (hA.lmap f) (hB.lmap f) (h1.lmap f) (h2.lmap f)
    | _, _, _, _, _, _, .sum hA hB => .sum (hA.lmap f) (hB.lmap f)
    | _, _, _, _, _, _, .pi hAwf hA hB => .pi (hAwf.lmap f) (hA.lmap f) (hB.lmap f)
    | _, _, _, _, _, _, .sigma hAwf hA hB => .sigma (hAwf.lmap f) (hA.lmap f) (hB.lmap f)
    | _, _, _, _, _, _, .pathP hA h0 h1 => by
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have h0' := h0.lmap f; rw [Ty.dsubst1_lmap] at h0'
        have h1' := h1.lmap f; rw [Ty.dsubst1_lmap] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, _, .u_cong hΓ hEq => .u_cong (hΓ.lmap f) (hEq.lmap f)
    | _, _, _, _, _, _, .el_cong ha => .el_cong (ha.lmap f)
    | _, _, _, _, _, _, .el_cEmpty l hΓ => .el_cEmpty (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, .el_cUnit l hΓ => .el_cUnit (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, .el_cBool l hΓ => .el_cBool (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, .el_cNat l hΓ => .el_cNat (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, .el_cU hjl hΓ => .el_cU (hjl.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, .el_cSum ha hb => .el_cSum (ha.lmap f) (hb.lmap f)
    | _, _, _, _, _, _, .el_cPi ha hb => .el_cPi (ha.lmap f) (hb.lmap f)
    | _, _, _, _, _, _, .el_cSigma ha hb => .el_cSigma (ha.lmap f) (hb.lmap f)
    | _, _, _, _, _, _, .el_cPathP ha h0 h1 => by
        have ha' := ha.lmap f; rw [Ctx.dshift_lmap] at ha'
        have h0' := h0.lmap f; simp only [Ty.lmap, Tm.dsubst1_lmap] at h0'
        have h1' := h1.lmap f; simp only [Ty.lmap, Tm.dsubst1_lmap] at h1'
        exact .el_cPathP ha' h0' h1'
    | _, _, _, _, _, _, .el_cGlue ht hb he => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .el_cGlue (ht.lmap f) (hb.lmap f) he'
    | _, _, _, _, _, _, .el_lift ha => .el_lift (ha.lmap f)
    | _, _, _, _, _, _, .glue_face hφ hT hB he => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .glue_face hφ (hT.lmap f) (hB.lmap f) he'
    | _, _, _, _, _, _, .glue_cong hφ hT hB he => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .glue_cong hφ (hT.lmap f) (hB.lmap f) he'
    | _, _, _, _, _, _, .sum_inj_l h => .sum_inj_l (h.lmap f)
    | _, _, _, _, _, _, .sum_inj_r h => .sum_inj_r (h.lmap f)
    | _, _, _, _, _, _, .pi_inj_dom h => .pi_inj_dom (h.lmap f)
    | _, _, _, _, _, _, .pi_inj_cod h ha => by
        rw [Ty.tsubst1_lmap, Ty.tsubst1_lmap]
        exact .pi_inj_cod (h.lmap f) (ha.lmap f)
    | _, _, _, _, _, _, .sigma_inj_dom h => .sigma_inj_dom (h.lmap f)
    | _, _, _, _, _, _, .sigma_inj_cod h ha => by
        rw [Ty.tsubst1_lmap, Ty.tsubst1_lmap]
        exact .sigma_inj_cod (h.lmap f) (ha.lmap f)
    | _, _, _, _, _, _, .pathP_inj_ty r h => by
        rw [Ty.dsubst1_lmap, Ty.dsubst1_lmap]
        exact .pathP_inj_ty r (h.lmap f)
    | _, _, _, _, _, _, .u_pred_inj h => .u_pred_inj (h.lmap f)
    | _, _, _, _, _, _, .u_succ_cong h => .u_succ_cong (h.lmap f)
    | _, _, _, _, _, _, .u_lmax_cong h1 h2 => .u_lmax_cong (h1.lmap f) (h2.lmap f)
    | _, _, _, _, _, _, .list h => .list (h.lmap f)
    | _, _, _, _, _, _, .el_cList ha => .el_cList (ha.lmap f)
    | _, _, _, _, _, _, .list_inj h => .list_inj (h.lmap f)
    | _, _, _, _, _, _, .el_cS1 l hΓ => .el_cS1 (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, .susp h => .susp (h.lmap f)
    | _, _, _, _, _, _, .el_cSusp ha => .el_cSusp (ha.lmap f)
    | _, _, _, _, _, _, .susp_inj h => .susp_inj (h.lmap f)
    | _, _, _, _, _, _, .trunc h => .trunc (h.lmap f)
    | _, _, _, _, _, _, .el_cTrunc ha => .el_cTrunc (ha.lmap f)
    | _, _, _, _, _, _, .trunc_inj h => .trunc_inj (h.lmap f)
    | _, _, _, _, _, _, .id hA h0 h1 => .id (hA.lmap f) (h0.lmap f) (h1.lmap f)
    | _, _, _, _, _, _, .el_cId ha h0 h1 => .el_cId (ha.lmap f) (h0.lmap f) (h1.lmap f)
    | _, _, _, _, _, _, .id_inj_ty h => .id_inj_ty (h.lmap f)
    | _, _, _, _, _, _, .quot hAwf hA hR => by
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        exact .quot (hAwf.lmap f) (hA.lmap f) hR'
    | _, _, _, _, _, _, .el_cQuot ha hr => by
        have hr' := hr.lmap f; simp only [Ctx.lmap, Ty.lmap, Ty.tshift_lmap] at hr'
        exact .el_cQuot (ha.lmap f) hr'
    | _, _, _, _, _, _, .quot_inj_A h => .quot_inj_A (h.lmap f)
    | _, _, _, _, _, _, .quot_inj_R h h0 h1 => by
        rw [Ty.tsubst2_lmap, Ty.tsubst2_lmap]
        exact .quot_inj_R (h.lmap f) (h0.lmap f) (h1.lmap f)
    | _, _, _, _, _, _, .pushout hA hB hC hf hg => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .pushout (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg'
    | _, _, _, _, _, _, .el_cPushout ha hb hc hf hg => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .el_cPushout (ha.lmap f) (hb.lmap f) (hc.lmap f) hf' hg'
    | _, _, _, _, _, _, .pushout_inj_A h => .pushout_inj_A (h.lmap f)
    | _, _, _, _, _, _, .pushout_inj_B h => .pushout_inj_B (h.lmap f)
    | _, _, _, _, _, _, .pushout_inj_C h => .pushout_inj_C (h.lmap f)

  theorem TmEq.lmap {S : Sig} (f : Nat → Lvl) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
        TmEq S Φ Γ t u A → TmEq S Φ (Γ.lmap f) (t.lmap f) (u.lmap f) (A.lmap f)
    | _, _, _, _, _, _, _, .refl ht => .refl (ht.lmap f)
    | _, _, _, _, _, _, _, .sym h' => .sym (h'.lmap f)
    | _, _, _, _, _, _, _, .trans h1 h2 => .trans (h1.lmap f) (h2.lmap f)
    | _, _, _, _, _, _, _, .conv h' hAB => .conv (h'.lmap f) (hAB.lmap f)
    | _, _, _, _, _, _, _, .absurd hbot ht hu => .absurd hbot (ht.lmap f) (hu.lmap f)
    | _, _, _, _, _, _, _, .split hcov ht hu h1 h2 =>
        .split hcov (ht.lmap f) (hu.lmap f) (h1.lmap f) (h2.lmap f)
    | _, _, _, _, _, _, _, .const_delta hΓ hc hlen => by
        rw [Tm.closedShift_lmap, Tm.lmap_lsubst_map, Ty.closedShift_lmap, Ty.lmap_lsubst_map]
        exact .const_delta (hΓ.lmap f) hc (by simp [hlen])
    | _, _, _, _, _, _, _, .const_cong hΓ hc hlen hEq => by
        rw [Ty.closedShift_lmap, Ty.lmap_lsubst_map]
        exact .const_cong (hΓ.lmap f) hc (by simp [hlen]) (hEq.lmap f)
    | _, _, _, _, _, _, _, .ann_beta hA ht => .ann_beta (hA.lmap f) (ht.lmap f)
    | _, _, _, _, _, _, _, .unit_eta ht hu => .unit_eta (ht.lmap f) (hu.lmap f)
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1 => by
        rw [Ty.tsubst1_lmap]
        have h0' := h0.lmap f; rw [Ty.tsubst1_lmap] at h0'
        have h1' := h1.lmap f; rw [Ty.tsubst1_lmap] at h1'
        exact .boolRec_true (hC.lmap f) h0' h1'
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1 => by
        rw [Ty.tsubst1_lmap]
        have h0' := h0.lmap f; rw [Ty.tsubst1_lmap] at h0'
        have h1' := h1.lmap f; rw [Ty.tsubst1_lmap] at h1'
        exact .boolRec_false (hC.lmap f) h0' h1'
    | _, _, _, _, _, _, _, .natLit_zero hΓ => .natLit_zero (hΓ.lmap f)
    | _, _, _, _, _, _, _, .natLit_succ k hΓ => .natLit_succ k (hΓ.lmap f)
    | _, _, _, _, _, _, _, .natRec_zero hC hz hs => by
        rw [Ty.tsubst1_lmap]
        have hz' := hz.lmap f; rw [Ty.tsubst1_lmap] at hz'
        have hs' := hs.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_natStep] at hs'
        exact .natRec_zero (hC.lmap f) hz' hs'
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht => by
        rw [Tm.tsubst2_lmap, Ty.tsubst1_lmap]
        have hz' := hz.lmap f; rw [Ty.tsubst1_lmap] at hz'
        have hs' := hs.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_natStep] at hs'
        exact .natRec_succ (hC.lmap f) hz' hs' (ht.lmap f)
    | _, _, _, _, _, _, _, .sumRec_inl hA hB hC hu hv ha => by
        rw [Tm.tsubst1_lmap, Ty.tsubst1_lmap]
        have hu' := hu.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inlSub] at hu'
        have hv' := hv.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inrSub] at hv'
        exact .sumRec_inl (hA.lmap f) (hB.lmap f) (hC.lmap f) hu' hv' (ha.lmap f)
    | _, _, _, _, _, _, _, .sumRec_inr hA hB hC hu hv hb => by
        rw [Tm.tsubst1_lmap, Ty.tsubst1_lmap]
        have hu' := hu.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inlSub] at hu'
        have hv' := hv.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inrSub] at hv'
        exact .sumRec_inr (hA.lmap f) (hB.lmap f) (hC.lmap f) hu' hv' (hb.lmap f)
    | _, _, _, _, _, _, _, .pi_beta hA ht hu => by
        rw [Tm.tsubst1_lmap, Ty.tsubst1_lmap]
        exact .pi_beta (hA.lmap f) (ht.lmap f) (hu.lmap f)
    | _, _, _, _, _, _, _, .pi_eta hA hf hg h' => by
        have h'' := h'.lmap f; simp only [Tm.lmap, Tm.tshift_lmap] at h''
        exact .pi_eta (hA.lmap f) (hf.lmap f) (hg.lmap f) h''
    | _, _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu => by
        have hu' := hu.lmap f; rw [Ty.tsubst1_lmap] at hu'
        exact .sigma_fst_beta (hA.lmap f) (hB.lmap f) (ht.lmap f) hu'
    | _, _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu => by
        rw [Ty.tsubst1_lmap]
        have hu' := hu.lmap f; rw [Ty.tsubst1_lmap] at hu'
        exact .sigma_snd_beta (hA.lmap f) (hB.lmap f) (ht.lmap f) hu'
    | _, _, _, _, _, _, _, .sigma_eta hp hq hfst hsnd => by
        have hsnd' := hsnd.lmap f; rw [Ty.tsubst1_lmap] at hsnd'
        exact .sigma_eta (hp.lmap f) (hq.lmap f) (hfst.lmap f) hsnd'
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 h1 => by
        rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have h0' := h0.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at h0'
        have h1' := h1.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at h1'
        exact .papp_plam r hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_zero hp => by
        rw [Ty.dsubst1_lmap]; exact .papp_zero (hp.lmap f)
    | _, _, _, _, _, _, _, .papp_one hp => by
        rw [Ty.dsubst1_lmap]; exact .papp_one (hp.lmap f)
    | _, _, _, _, _, _, _, .pathP_eta hp hq h' => by
        have h'' := h'.lmap f; simp only [Ctx.dshift_lmap, Tm.lmap, Tm.dshift_lmap] at h''
        exact .pathP_eta (hp.lmap f) (hq.lmap f) h''
    | _, _, _, _, _, _, _, .split_l hφ hA ht hu hov =>
        .split_l hφ (hA.lmap f) (ht.lmap f) (hu.lmap f) (hov.lmap f)
    | _, _, _, _, _, _, _, .split_r hψ hA ht hu hov =>
        .split_r hψ (hA.lmap f) (ht.lmap f) (hu.lmap f) (hov.lmap f)
    | _, _, _, _, _, _, _, .com_refl hrr' hA ht hb hcap => by
        rw [Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hb' := hb.lmap f; rw [Ty.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_refl hrr' hA' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hcap => by
        rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hb' := hb.lmap f; rw [Ty.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_face hφ hA' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_fhcom hd hA ht hb hcap => by
        simp only [Tm.lmap, Ty.dshift_lmap]
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .com_fhcom (by rw [Ty.isDiscreteHead_lmap]; exact hd) (hA.lmap f) ht' (hb.lmap f) hcap'
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hcap => by
        rw [comPiReduct_lmap]
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap f; simp only [Ctx.lmap, Ctx.dshift_lmap] at hB'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_pi hA' hB' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hcap => by
        rw [comSigmaReduct_lmap]
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap f; simp only [Ctx.lmap, Ctx.dshift_lmap] at hB'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_sigma hA' hB' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hcap => by
        rw [comPathPReduct_lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap, Ctx.dshift_lmap] at hA'
        have ha0' := ha0.lmap f; rw [Ctx.dshift_lmap, Ty.dsubst1_lmap] at ha0'
        have ha1' := ha1.lmap f; rw [Ctx.dshift_lmap, Ty.dsubst1_lmap] at ha1'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hb' := hb.lmap f; rw [Ty.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_pathP hA' ha0' ha1' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0 => by
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap f; rw [Ctx.dshift_lmap] at hB'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have ht0' := ht0.lmap f; rw [Ctx.dshift_lmap] at ht0'
        have hteq' := hteq.lmap f; rw [Ctx.dshift_lmap] at hteq'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        have hb0' := hb0.lmap f; rw [Ty.dsubst1_lmap] at hb0'
        have hbeq' := hbeq.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hbeq'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        have hcap0' := hcap0.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at hcap0'
        exact .com_sum_inl hA' hB' ht' ht0' hteq' hb' hb0' hbeq' hcap' hcap0'
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0 => by
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap f; rw [Ctx.dshift_lmap] at hB'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have ht0' := ht0.lmap f; rw [Ctx.dshift_lmap] at ht0'
        have hteq' := hteq.lmap f; rw [Ctx.dshift_lmap] at hteq'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        have hb0' := hb0.lmap f; rw [Ty.dsubst1_lmap] at hb0'
        have hbeq' := hbeq.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hbeq'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        have hcap0' := hcap0.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at hcap0'
        exact .com_sum_inr hA' hB' ht' ht0' hteq' hb' hb0' hbeq' hcap' hcap0'
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hcap => by
        rw [Ty.dsubst1_lmap, comGlueReduct_lmap]
        have hT' := hT.lmap f; rw [Ctx.dshift_lmap] at hT'
        have hB' := hB.lmap f; rw [Ctx.dshift_lmap] at hB'
        have he' := he.lmap f; rw [Ctx.dshift_lmap, equivTy_lmap] at he'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hb' := hb.lmap f; rw [Ty.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_glue hT' hB' he' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_u hΓ ht hb hcap => by
        rw [comUReduct_lmap]
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .com_u (hΓ.lmap f) ht' (hb.lmap f) hcap'
    | _, _, _, _, _, _, _, .lift_cEmpty l hΓ => .lift_cEmpty (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, _, .lift_cUnit l hΓ => .lift_cUnit (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, _, .lift_cBool l hΓ => .lift_cBool (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, _, .lift_cNat l hΓ => .lift_cNat (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, _, .lift_cU hjl hΓ => .lift_cU (hjl.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, _, .lift_cSum ha hb => .lift_cSum (ha.lmap f) (hb.lmap f)
    | _, _, _, _, _, _, _, .lift_cPi ha hb => .lift_cPi (ha.lmap f) (hb.lmap f)
    | _, _, _, _, _, _, _, .lift_cSigma ha hb => .lift_cSigma (ha.lmap f) (hb.lmap f)
    | _, _, _, _, _, _, _, .lift_cPathP ha h0 h1 => by
        have ha' := ha.lmap f; rw [Ctx.dshift_lmap] at ha'
        have h0' := h0.lmap f; simp only [Ty.lmap, Tm.dsubst1_lmap] at h0'
        have h1' := h1.lmap f; simp only [Ty.lmap, Tm.dsubst1_lmap] at h1'
        exact .lift_cPathP ha' h0' h1'
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .lift_cGlue (ht.lmap f) (hb.lmap f) he'
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb he => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .cGlue_face hφ (ht.lmap f) (hb.lmap f) he'
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht ha hbd => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .glueTm_face hφ (hT.lmap f) (hB.lmap f) he' (ht.lmap f) (ha.lmap f) (hbd.lmap f)
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .unglue_face hφ (hT.lmap f) (hB.lmap f) he' (hg.lmap f)
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hbd => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .unglue_beta (hT.lmap f) (hB.lmap f) he' (ht.lmap f) (ha.lmap f) (hbd.lmap f)
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 hface hung => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .glue_eta (hT.lmap f) (hB.lmap f) he' (hg1.lmap f) (hg2.lmap f) (hface.lmap f) (hung.lmap f)
    | _, _, _, _, _, _, _, .fhcom_refl hd hrr' hA ht hb hcap => by
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .fhcom_refl (by rw [Ty.hasFhcom_lmap]; exact hd) hrr' (hA.lmap f) ht' (hb.lmap f) hcap'
    | _, _, _, _, _, _, _, .fhcom_face hd hφ hA ht hb hcap => by
        rw [Tm.dsubst1_lmap]
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .fhcom_face (by rw [Ty.hasFhcom_lmap]; exact hd) hφ (hA.lmap f) ht' (hb.lmap f) hcap'
    | _, _, _, _, _, _, _, .fhcom_true ht hb hteq hbeq => by
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hteq' := hteq.lmap f; rw [Ctx.dshift_lmap] at hteq'
        exact .fhcom_true ht' (hb.lmap f) hteq' (hbeq.lmap f)
    | _, _, _, _, _, _, _, .fhcom_false ht hb hteq hbeq => by
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hteq' := hteq.lmap f; rw [Ctx.dshift_lmap] at hteq'
        exact .fhcom_false ht' (hb.lmap f) hteq' (hbeq.lmap f)
    | _, _, _, _, _, _, _, .fhcom_zero ht hb hteq hbeq => by
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hteq' := hteq.lmap f; rw [Ctx.dshift_lmap] at hteq'
        exact .fhcom_zero ht' (hb.lmap f) hteq' (hbeq.lmap f)
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 hteq hb hb0 hbeq hcap hcap0 => by
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have ht0' := ht0.lmap f; rw [Ctx.dshift_lmap] at ht0'
        have hteq' := hteq.lmap f; rw [Ctx.dshift_lmap] at hteq'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        have hcap0' := hcap0.lmap f; rw [Tm.dsubst1_lmap] at hcap0'
        exact .fhcom_succ ht' ht0' hteq' (hb.lmap f) (hb0.lmap f) (hbeq.lmap f) hcap' hcap0'
    | _, _, _, _, _, _, _, .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0 => by
        simp only [Tm.lmap, Ty.dshift_lmap]
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at ht'
        have ht0' := ht0.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at ht0'
        have hteq' := hteq.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at hteq'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        have hcap0' := hcap0.lmap f; rw [Tm.dsubst1_lmap] at hcap0'
        exact .fhcom_inl (hA.lmap f) (hB.lmap f) ht' ht0' hteq' (hb.lmap f) (hb0.lmap f) (hbeq.lmap f) hcap' hcap0'
    | _, _, _, _, _, _, _, .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0 => by
        simp only [Tm.lmap, Ty.dshift_lmap]
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at ht'
        have ht0' := ht0.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at ht0'
        have hteq' := hteq.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at hteq'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        have hcap0' := hcap0.lmap f; rw [Tm.dsubst1_lmap] at hcap0'
        exact .fhcom_inr (hA.lmap f) (hB.lmap f) ht' ht0' hteq' (hb.lmap f) (hb0.lmap f) (hbeq.lmap f) hcap' hcap0'
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht => by
        rw [Ty.tsubst1_lmap]; exact .emptyRec_cong (hC.lmap f) (ht.lmap f)
    | _, _, _, _, _, _, _, .boolRec_cong hC ht h0 h1 => by
        rw [Ty.tsubst1_lmap]
        have h0' := h0.lmap f; rw [Ty.tsubst1_lmap] at h0'
        have h1' := h1.lmap f; rw [Ty.tsubst1_lmap] at h1'
        exact .boolRec_cong (hC.lmap f) (ht.lmap f) h0' h1'
    | _, _, _, _, _, _, _, .succ_cong ht => .succ_cong (ht.lmap f)
    | _, _, _, _, _, _, _, .natRec_cong hCwf hC hz hs ht => by
        rw [Ty.tsubst1_lmap]
        have hz' := hz.lmap f; rw [Ty.tsubst1_lmap] at hz'
        have hs' := hs.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_natStep] at hs'
        exact .natRec_cong (hCwf.lmap f) (hC.lmap f) hz' hs' (ht.lmap f)
    | _, _, _, _, _, _, _, .inl_cong hA hB ht => .inl_cong (hA.lmap f) (hB.lmap f) (ht.lmap f)
    | _, _, _, _, _, _, _, .inr_cong hA hB hu => .inr_cong (hA.lmap f) (hB.lmap f) (hu.lmap f)
    | _, _, _, _, _, _, _, .sumRec_cong hA hB hC hu hv ht => by
        rw [Ty.tsubst1_lmap]
        have hu' := hu.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inlSub] at hu'
        have hv' := hv.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inrSub] at hv'
        exact .sumRec_cong (hA.lmap f) (hB.lmap f) (hC.lmap f) hu' hv' (ht.lmap f)
    | _, _, _, _, _, _, _, .lam_cong hAwf hA ht => .lam_cong (hAwf.lmap f) (hA.lmap f) (ht.lmap f)
    | _, _, _, _, _, _, _, .app_cong hf hu => by
        rw [Ty.tsubst1_lmap]; exact .app_cong (hf.lmap f) (hu.lmap f)
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu => by
        have hu' := hu.lmap f; rw [Ty.tsubst1_lmap] at hu'
        exact .pair_cong (hA.lmap f) (hB.lmap f) (ht.lmap f) hu'
    | _, _, _, _, _, _, _, .fst_cong hp => .fst_cong (hp.lmap f)
    | _, _, _, _, _, _, _, .snd_cong hp => by
        rw [Ty.tsubst1_lmap]; exact .snd_cong (hp.lmap f)
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1 => by
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have h0' := h0.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at h0'
        have h1' := h1.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at h1'
        exact .plam_cong hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_cong hp hrr' => by
        rw [Ty.dsubst1_lmap]; exact .papp_cong (hp.lmap f) hrr'
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov =>
        .split_cong hcov (hA.lmap f) hφ hψ (ht.lmap f) (hu.lmap f) (hov.lmap f)
    | _, _, _, _, _, _, _, .com_cong hA hr hr' hφ ht hb hcap => by
        rw [Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hb' := hb.lmap f; rw [Ty.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_cong hA' hr hr' hφ ht' hb' hcap'
    | _, _, _, _, _, _, _, .fhcom_cong hd1 hd2 hA hr hr' hφ ht hb hcap => by
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .fhcom_cong (by rw [Ty.hasFhcom_lmap]; exact hd1) (by rw [Ty.hasFhcom_lmap]; exact hd2)
          (hA.lmap f) hr hr' hφ ht' (hb.lmap f) hcap'
    | _, _, _, _, _, _, _, .ann_cong hA ht => .ann_cong (hA.lmap f) (ht.lmap f)
    | _, _, _, _, _, _, _, .cEmpty_cong hΓ hEq => .cEmpty_cong (hΓ.lmap f) (hEq.lmap f)
    | _, _, _, _, _, _, _, .cUnit_cong hΓ hEq => .cUnit_cong (hΓ.lmap f) (hEq.lmap f)
    | _, _, _, _, _, _, _, .cBool_cong hΓ hEq => .cBool_cong (hΓ.lmap f) (hEq.lmap f)
    | _, _, _, _, _, _, _, .cNat_cong hΓ hEq => .cNat_cong (hΓ.lmap f) (hEq.lmap f)
    | _, _, _, _, _, _, _, .cU_cong hΓ hlt hl hj => .cU_cong (hΓ.lmap f) (hlt.lmap f) (hl.lmap f) (hj.lmap f)
    | _, _, _, _, _, _, _, .cSum_cong ha hb => .cSum_cong (ha.lmap f) (hb.lmap f)
    | _, _, _, _, _, _, _, .cPi_cong hawf ha hb => .cPi_cong (hawf.lmap f) (ha.lmap f) (hb.lmap f)
    | _, _, _, _, _, _, _, .cSigma_cong hawf ha hb => .cSigma_cong (hawf.lmap f) (ha.lmap f) (hb.lmap f)
    | _, _, _, _, _, _, _, .cPathP_cong ha h0 h1 => by
        have ha' := ha.lmap f; rw [Ctx.dshift_lmap] at ha'
        have h0' := h0.lmap f; simp only [Ty.lmap, Tm.dsubst1_lmap] at h0'
        have h1' := h1.lmap f; simp only [Ty.lmap, Tm.dsubst1_lmap] at h1'
        exact .cPathP_cong ha' h0' h1'
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .cGlue_cong hφ (ht.lmap f) (hb.lmap f) he'
    | _, _, _, _, _, _, _, .lift_cong ha => .lift_cong (ha.lmap f)
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hbd => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .glueTm_cong hφ (hT.lmap f) (hB.lmap f) he' (ht.lmap f) (ha.lmap f) (hbd.lmap f)
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg => by
        have he' := he.lmap f; rw [equivTy_lmap] at he'
        exact .unglue_cong hφ (hT.lmap f) (hB.lmap f) he' (hg.lmap f)
    | _, _, _, _, _, _, _, .listRec_nil hA hC hz hc => by
        rw [Ty.tsubst1_lmap]
        have hz' := hz.lmap f; rw [Ty.tsubst1_lmap] at hz'
        have hc' := hc.lmap f
        simp only [Ctx.lmap, Ty.lmap, ← Ty.tren_lmap_comm, ← Ty.tsubst_lmap_comm,
          TSub.lmap_listStep] at hc'
        exact .listRec_nil (hA.lmap f) (hC.lmap f) hz' hc'
    | _, _, _, _, _, _, _, .listRec_cons hA hC hz hc hh ht => by
        rw [Tm.tsubst3_lmap, Ty.tsubst1_lmap]
        have hz' := hz.lmap f; rw [Ty.tsubst1_lmap] at hz'
        have hc' := hc.lmap f
        simp only [Ctx.lmap, Ty.lmap, ← Ty.tren_lmap_comm, ← Ty.tsubst_lmap_comm,
          TSub.lmap_listStep] at hc'
        exact .listRec_cons (hA.lmap f) (hC.lmap f) hz' hc' (hh.lmap f) (ht.lmap f)
    | _, _, _, _, _, _, _, .com_list_nil hA ht hteq hb hbeq => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hteq' := hteq.lmap f; rw [Ctx.dshift_lmap] at hteq'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        have hbeq' := hbeq.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hbeq'
        exact .com_list_nil hA' ht' hteq' hb' hbeq'
    | _, _, _, _, _, _, _, .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt => by
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hth' := hth.lmap f; rw [Ctx.dshift_lmap] at hth'
        have htt' := htt.lmap f; rw [Ctx.dshift_lmap] at htt'
        have hteq' := hteq.lmap f; rw [Ctx.dshift_lmap] at hteq'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        have hbh' := hbh.lmap f; rw [Ty.dsubst1_lmap] at hbh'
        have hbt' := hbt.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hbt'
        have hbeq' := hbeq.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hbeq'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        have hcaph' := hcaph.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at hcaph'
        have hcapt' := hcapt.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcapt'
        exact .com_list_cons hA' ht' hth' htt' hteq' hb' hbh' hbt' hbeq' hcap' hcaph' hcapt'
    | _, _, _, _, _, _, _, .fhcom_nil hA ht hteq hb hbeq => by
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at ht'
        have hteq' := hteq.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at hteq'
        exact .fhcom_nil (hA.lmap f) ht' hteq' (hb.lmap f) (hbeq.lmap f)
    | _, _, _, _, _, _, _, .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt => by
        simp only [Tm.lmap, Ty.dshift_lmap]
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at ht'
        have hth' := hth.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at hth'
        have htt' := htt.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at htt'
        have hteq' := hteq.lmap f; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at hteq'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        have hcaph' := hcaph.lmap f; rw [Tm.dsubst1_lmap] at hcaph'
        have hcapt' := hcapt.lmap f; rw [Tm.dsubst1_lmap] at hcapt'
        exact .fhcom_cons (hA.lmap f) ht' hth' htt' hteq' (hb.lmap f) (hbh.lmap f) (hbt.lmap f)
          (hbeq.lmap f) hcap' hcaph' hcapt'
    | _, _, _, _, _, _, _, .lift_cList ha => .lift_cList (ha.lmap f)
    | _, _, _, _, _, _, _, .cons_cong hh ht => .cons_cong (hh.lmap f) (ht.lmap f)
    | _, _, _, _, _, _, _, .listRec_cong hA hCwf hC hz hc hxs => by
        rw [Ty.tsubst1_lmap]
        have hz' := hz.lmap f; rw [Ty.tsubst1_lmap] at hz'
        have hc' := hc.lmap f
        simp only [Ctx.lmap, Ty.lmap, ← Ty.tren_lmap_comm, ← Ty.tsubst_lmap_comm,
          TSub.lmap_listStep] at hc'
        exact .listRec_cong (hA.lmap f) (hCwf.lmap f) (hC.lmap f) hz' hc' (hxs.lmap f)
    | _, _, _, _, _, _, _, .cList_cong ha => .cList_cong (ha.lmap f)
    | _, _, _, _, _, _, _, .loop_zero hΓ => .loop_zero (hΓ.lmap f)
    | _, _, _, _, _, _, _, .loop_one hΓ => .loop_one (hΓ.lmap f)
    | _, _, _, _, _, _, _, .loop_cong hΓ hrr' => .loop_cong (hΓ.lmap f) hrr'
    | _, _, _, _, _, _, _, .s1Rec_base hC hb hl hl0 hl1 => by
        rw [Ty.tsubst1_lmap]
        have hb' := hb.lmap f; rw [Ty.tsubst1_lmap] at hb'
        have hl' := hl.lmap f; rw [Ctx.dshift_lmap, Ty.tsubst1_lmap, Ty.dshift_lmap] at hl'
        have hl0' := hl0.lmap f; rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap] at hl0'
        have hl1' := hl1.lmap f; rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap] at hl1'
        exact .s1Rec_base (hC.lmap f) hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_loop r hC hb hl hl0 hl1 => by
        rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap]
        have hb' := hb.lmap f; rw [Ty.tsubst1_lmap] at hb'
        have hl' := hl.lmap f; rw [Ctx.dshift_lmap, Ty.tsubst1_lmap, Ty.dshift_lmap] at hl'
        have hl0' := hl0.lmap f; rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap] at hl0'
        have hl1' := hl1.lmap f; rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap] at hl1'
        exact .s1Rec_loop r (hC.lmap f) hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_fhcom hC hb hl hl0 hl1 ht ha hcap => by
        rw [s1RecFhcomReduct_lmap, Ty.tsubst1_lmap]
        have hb' := hb.lmap f; rw [Ty.tsubst1_lmap] at hb'
        have hl' := hl.lmap f; rw [Ctx.dshift_lmap, Ty.tsubst1_lmap, Ty.dshift_lmap] at hl'
        have hl0' := hl0.lmap f; rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap] at hl0'
        have hl1' := hl1.lmap f; rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap] at hl1'
        have ht' := ht.lmap f; rw [Ctx.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .s1Rec_fhcom (hC.lmap f) hb' hl' hl0' hl1' ht' (ha.lmap f) hcap'
    | _, _, _, _, _, _, _, .lift_cS1 l hΓ => .lift_cS1 (l.lmap f) (hΓ.lmap f)
    | _, _, _, _, _, _, _, .cS1_cong hΓ hEq => .cS1_cong (hΓ.lmap f) (hEq.lmap f)
    | _, _, _, _, _, _, _, .s1Rec_cong hCwf hC hb hl hl0 hl1 hx => by
        rw [Ty.tsubst1_lmap]
        have hb' := hb.lmap f; rw [Ty.tsubst1_lmap] at hb'
        have hl' := hl.lmap f; rw [Ctx.dshift_lmap, Ty.tsubst1_lmap, Ty.dshift_lmap] at hl'
        have hl0' := hl0.lmap f; rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap] at hl0'
        have hl1' := hl1.lmap f; rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap] at hl1'
        exact .s1Rec_cong (hCwf.lmap f) (hC.lmap f) hb' hl' hl0' hl1' (hx.lmap f)
    | _, _, _, _, _, _, _, .merid_zero ha => .merid_zero (ha.lmap f)
    | _, _, _, _, _, _, _, .merid_one ha => .merid_one (ha.lmap f)
    | _, _, _, _, _, _, _, .merid_cong ha hrr' => .merid_cong (ha.lmap f) hrr'
    | _, _, _, _, _, _, _, .suspRec_north hA hC hn hs hm hm0 hm1 => by
        rw [Ty.tsubst1_lmap]
        have hn' := hn.lmap f; rw [Ty.tsubst1_lmap] at hn'
        have hs' := hs.lmap f; rw [Ty.tsubst1_lmap] at hs'
        have hm' := hm.lmap f
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap, ← Ty.tsubst_lmap_comm,
          TSub.lmap_suspMerid] at hm'
        have hm0' := hm0.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm0'
        have hm1' := hm1.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm1'
        exact .suspRec_north (hA.lmap f) (hC.lmap f) hn' hs' hm' hm0' hm1'
    | _, _, _, _, _, _, _, .suspRec_south hA hC hn hs hm hm0 hm1 => by
        rw [Ty.tsubst1_lmap]
        have hn' := hn.lmap f; rw [Ty.tsubst1_lmap] at hn'
        have hs' := hs.lmap f; rw [Ty.tsubst1_lmap] at hs'
        have hm' := hm.lmap f
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap, ← Ty.tsubst_lmap_comm,
          TSub.lmap_suspMerid] at hm'
        have hm0' := hm0.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm0'
        have hm1' := hm1.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm1'
        exact .suspRec_south (hA.lmap f) (hC.lmap f) hn' hs' hm' hm0' hm1'
    | _, _, _, _, _, _, _, .suspRec_merid r hA hC hn hs hm hm0 hm1 ha => by
        rw [Tm.tsubst1_lmap, Tm.dsubst1_lmap, Ty.tsubst1_lmap]
        have hn' := hn.lmap f; rw [Ty.tsubst1_lmap] at hn'
        have hs' := hs.lmap f; rw [Ty.tsubst1_lmap] at hs'
        have hm' := hm.lmap f
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap, ← Ty.tsubst_lmap_comm,
          TSub.lmap_suspMerid] at hm'
        have hm0' := hm0.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm0'
        have hm1' := hm1.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm1'
        exact .suspRec_merid r (hA.lmap f) (hC.lmap f) hn' hs' hm' hm0' hm1' (ha.lmap f)
    | _, _, _, _, _, _, _, .suspRec_fhcom hA hC hn hs hm hm0 hm1 ht ha hcap => by
        rw [suspRecFhcomReduct_lmap, Ty.tsubst1_lmap]
        have hn' := hn.lmap f; rw [Ty.tsubst1_lmap] at hn'
        have hs' := hs.lmap f; rw [Ty.tsubst1_lmap] at hs'
        have hm' := hm.lmap f
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap, ← Ty.tsubst_lmap_comm,
          TSub.lmap_suspMerid] at hm'
        have hm0' := hm0.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm0'
        have hm1' := hm1.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm1'
        have ht' := ht.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .suspRec_fhcom (hA.lmap f) (hC.lmap f) hn' hs' hm' hm0' hm1' ht' (ha.lmap f) hcap'
    | _, _, _, _, _, _, _, .suspRec_cong hA hCwf hC hn hs hm hm0 hm1 hx => by
        rw [Ty.tsubst1_lmap]
        have hn' := hn.lmap f; rw [Ty.tsubst1_lmap] at hn'
        have hs' := hs.lmap f; rw [Ty.tsubst1_lmap] at hs'
        have hm' := hm.lmap f
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap, ← Ty.tsubst_lmap_comm,
          TSub.lmap_suspMerid] at hm'
        have hm0' := hm0.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm0'
        have hm1' := hm1.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm1'
        exact .suspRec_cong (hA.lmap f) (hCwf.lmap f) (hC.lmap f) hn' hs' hm' hm0' hm1' (hx.lmap f)
    | _, _, _, _, _, _, _, .coeSusp_refl hrr' hA hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        exact .coeSusp_refl hrr' hA' hb'
    | _, _, _, _, _, _, _, .coeSusp_north hA => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        exact .coeSusp_north hA'
    | _, _, _, _, _, _, _, .coeSusp_south hA => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        exact .coeSusp_south hA'
    | _, _, _, _, _, _, _, .coeSusp_merid hA ha => by
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have ha' := ha.lmap f; rw [Ty.dsubst1_lmap] at ha'
        exact .coeSusp_merid hA' ha'
    | _, _, _, _, _, _, _, .coeSusp_fhcom hA hv hc hcap => by
        rw [coeSuspFhcomReduct_lmap]
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hv' := hv.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.dshift_lmap, Ty.dsubst1_lmap] at hv'
        have hc' := hc.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hc'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        exact .coeSusp_fhcom hA' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeSusp_cong hA hr hr' hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        exact .coeSusp_cong hA' hr hr' hb'
    | _, _, _, _, _, _, _, .com_susp hA hu hb hcap => by
        rw [comSuspReduct_lmap]
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hu' := hu.lmap f; rw [Ctx.dshift_lmap] at hu'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_susp hA' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cSusp ha => .lift_cSusp (ha.lmap f)
    | _, _, _, _, _, _, _, .cSusp_cong ha => .cSusp_cong (ha.lmap f)
    | _, _, _, _, _, _, _, .inTrunc_cong ha => .inTrunc_cong (ha.lmap f)
    | _, _, _, _, _, _, _, .squash_zero hx hy => .squash_zero (hx.lmap f) (hy.lmap f)
    | _, _, _, _, _, _, _, .squash_one hx hy => .squash_one (hx.lmap f) (hy.lmap f)
    | _, _, _, _, _, _, _, .squash_cong hx hy hrr' => .squash_cong (hx.lmap f) (hy.lmap f) hrr'
    | _, _, _, _, _, _, _, .truncRec_inTrunc hA hC hf hsq ha => by
        rw [Tm.tsubst1_lmap, Ty.tsubst1_lmap]
        have hf' := hf.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inTruncSub] at hf'
        have hsq' := hsq.lmap f; rw [truncSqTy_lmap] at hsq'
        exact .truncRec_inTrunc (hA.lmap f) (hC.lmap f) hf' hsq' (ha.lmap f)
    | _, _, _, _, _, _, _, .truncRec_squash r hA hC hf hsq hx hy => by
        rw [truncRecSquashReduct_lmap, Ty.tsubst1_lmap]
        have hf' := hf.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inTruncSub] at hf'
        have hsq' := hsq.lmap f; rw [truncSqTy_lmap] at hsq'
        exact .truncRec_squash r (hA.lmap f) (hC.lmap f) hf' hsq' (hx.lmap f) (hy.lmap f)
    | _, _, _, _, _, _, _, .truncRec_fhcom hA hC hf hsq ht ha hcap => by
        rw [truncRecFhcomReduct_lmap, Ty.tsubst1_lmap]
        have hf' := hf.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inTruncSub] at hf'
        have hsq' := hsq.lmap f; rw [truncSqTy_lmap] at hsq'
        have ht' := ht.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .truncRec_fhcom (hA.lmap f) (hC.lmap f) hf' hsq' ht' (ha.lmap f) hcap'
    | _, _, _, _, _, _, _, .truncRec_cong hA hCwf hC hf hsq hx => by
        rw [Ty.tsubst1_lmap]
        have hf' := hf.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inTruncSub] at hf'
        have hsq' := hsq.lmap f; rw [truncSqTy_lmap] at hsq'
        exact .truncRec_cong (hA.lmap f) (hCwf.lmap f) (hC.lmap f) hf' hsq' (hx.lmap f)
    | _, _, _, _, _, _, _, .coeTrunc_refl hrr' hA hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        exact .coeTrunc_refl hrr' hA' hb'
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc hA ha => by
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have ha' := ha.lmap f; rw [Ty.dsubst1_lmap] at ha'
        exact .coeTrunc_inTrunc hA' ha'
    | _, _, _, _, _, _, _, .coeTrunc_squash hA hx hy => by
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hx' := hx.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hx'
        have hy' := hy.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hy'
        exact .coeTrunc_squash hA' hx' hy'
    | _, _, _, _, _, _, _, .coeTrunc_fhcom hA hv hc hcap => by
        rw [coeTruncFhcomReduct_lmap]
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hv' := hv.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.dshift_lmap, Ty.dsubst1_lmap] at hv'
        have hc' := hc.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hc'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        exact .coeTrunc_fhcom hA' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeTrunc_cong hA hr hr' hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        exact .coeTrunc_cong hA' hr hr' hb'
    | _, _, _, _, _, _, _, .com_trunc hA hu hb hcap => by
        rw [comTruncReduct_lmap]
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hu' := hu.lmap f; rw [Ctx.dshift_lmap] at hu'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_trunc hA' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cTrunc ha => .lift_cTrunc (ha.lmap f)
    | _, _, _, _, _, _, _, .cTrunc_cong ha => .cTrunc_cong (ha.lmap f)
    | _, _, _, _, _, _, _, .id_inj_left h => .id_inj_left (h.lmap f)
    | _, _, _, _, _, _, _, .id_inj_right h => .id_inj_right (h.lmap f)
    | _, _, _, _, _, _, _, .idIn_cong hA h0 h1 hφ hp hc => by
        have hp' := hp.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hp'
        have hc' := hc.lmap f; simp only [Ctx.dshift_lmap, Tm.lmap, Tm.dshift_lmap, Ty.dshift_lmap] at hc'
        exact .idIn_cong (hA.lmap f) (h0.lmap f) (h1.lmap f) hφ hp' hc'
    | _, _, _, _, _, _, _, .idRec_idIn hA h0 h1 hC hd hp hc => by
        rw [idRecIdInReduct_lmap, Ty.tsubst2_lmap]
        have hC' := hC.lmap f; simp only [Ctx.lmap, Ty.lmap, Ty.tshift_lmap, Tm.tshift_lmap, Tm.lmap] at hC'
        have hd' := hd.lmap f; rw [Ty.tsubst2_lmap, Tm.reflId_lmap] at hd'
        have hp' := hp.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hp'
        have hc' := hc.lmap f; simp only [Ctx.dshift_lmap, Tm.lmap, Tm.dshift_lmap, Ty.dshift_lmap] at hc'
        exact .idRec_idIn (hA.lmap f) (h0.lmap f) (h1.lmap f) hC' hd' hp' hc'
    | _, _, _, _, _, _, _, .idRec_fhcom hA h0 h1 hC hd ht ha hcap => by
        rw [idRecFhcomReduct_lmap, Ty.tsubst2_lmap]
        have hC' := hC.lmap f; simp only [Ctx.lmap, Ty.lmap, Ty.tshift_lmap, Tm.tshift_lmap, Tm.lmap] at hC'
        have hd' := hd.lmap f; rw [Ty.tsubst2_lmap, Tm.reflId_lmap] at hd'
        have ht' := ht.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.dshift_lmap, Tm.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .idRec_fhcom (hA.lmap f) (h0.lmap f) (h1.lmap f) hC' hd' ht' (ha.lmap f) hcap'
    | _, _, _, _, _, _, _, .idRec_cong hA hAeq h0 h0eq hC hCeq hd he => by
        rw [Ty.tsubst2_lmap]
        have hC' := hC.lmap f; simp only [Ctx.lmap, Ty.lmap, Ty.tshift_lmap, Tm.tshift_lmap, Tm.lmap] at hC'
        have hCeq' := hCeq.lmap f; simp only [Ctx.lmap, Ty.lmap, Ty.tshift_lmap, Tm.tshift_lmap, Tm.lmap] at hCeq'
        have hd' := hd.lmap f; rw [Ty.tsubst2_lmap, Tm.reflId_lmap] at hd'
        exact .idRec_cong (hA.lmap f) (hAeq.lmap f) (h0.lmap f) (h0eq.lmap f) hC' hCeq' hd' (he.lmap f)
    | _, _, _, _, _, _, _, .coeId_refl hrr' hA h0 h1 hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have h0' := h0.lmap f; rw [Ctx.dshift_lmap] at h0'
        have h1' := h1.lmap f; rw [Ctx.dshift_lmap] at h1'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hb'
        exact .coeId_refl hrr' hA' h0' h1' hb'
    | _, _, _, _, _, _, _, .coeId_idIn hA h0 h1 hp hc => by
        rw [coeIdIdInReduct_lmap]
        simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have h0' := h0.lmap f; rw [Ctx.dshift_lmap] at h0'
        have h1' := h1.lmap f; rw [Ctx.dshift_lmap] at h1'
        have hp' := hp.lmap f; simp only [Ty.lmap, Ty.dshift_lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hp'
        have hc' := hc.lmap f; simp only [Ctx.dshift_lmap, Tm.lmap, Tm.dshift_lmap, Tm.dsubst1_lmap, Ty.dshift_lmap, Ty.dsubst1_lmap] at hc'
        exact .coeId_idIn hA' h0' h1' hp' hc'
    | _, _, _, _, _, _, _, .coeId_fhcom hA h0 h1 hv hc hcap => by
        rw [coeIdFhcomReduct_lmap]
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have h0' := h0.lmap f; rw [Ctx.dshift_lmap] at h0'
        have h1' := h1.lmap f; rw [Ctx.dshift_lmap] at h1'
        have hv' := hv.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.dshift_lmap, Ty.dsubst1_lmap, Tm.dshift_lmap, Tm.dsubst1_lmap] at hv'
        have hc' := hc.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hc'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        exact .coeId_fhcom hA' h0' h1' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeId_cong hA h0 h1 hr hr' hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have h0' := h0.lmap f; rw [Ctx.dshift_lmap] at h0'
        have h1' := h1.lmap f; rw [Ctx.dshift_lmap] at h1'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hb'
        exact .coeId_cong hA' h0' h1' hr hr' hb'
    | _, _, _, _, _, _, _, .com_id hA h0 h1 hu hb hcap => by
        rw [comIdReduct_lmap]
        simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have h0' := h0.lmap f; rw [Ctx.dshift_lmap] at h0'
        have h1' := h1.lmap f; rw [Ctx.dshift_lmap] at h1'
        have hu' := hu.lmap f; rw [Ctx.dshift_lmap] at hu'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_id hA' h0' h1' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cId ha h0 h1 => .lift_cId (ha.lmap f) (h0.lmap f) (h1.lmap f)
    | _, _, _, _, _, _, _, .cId_cong ha h0 h1 => .cId_cong (ha.lmap f) (h0.lmap f) (h1.lmap f)
    | _, _, _, _, _, _, _, .quotIn_cong hA hR ha => by
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        exact .quotIn_cong (hA.lmap f) hR' (ha.lmap f)
    | _, _, _, _, _, _, _, .quotEq_zero hA hR h0 h1 hrel => by
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        have hrel' := hrel.lmap f; rw [Ty.tsubst2_lmap] at hrel'
        exact .quotEq_zero (hA.lmap f) hR' (h0.lmap f) (h1.lmap f) hrel'
    | _, _, _, _, _, _, _, .quotEq_one hA hR h0 h1 hrel => by
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        have hrel' := hrel.lmap f; rw [Ty.tsubst2_lmap] at hrel'
        exact .quotEq_one (hA.lmap f) hR' (h0.lmap f) (h1.lmap f) hrel'
    | _, _, _, _, _, _, _, .quotEq_cong hA hR h0 h1 hrel hr => by
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        have hrel' := hrel.lmap f; rw [Ty.tsubst2_lmap] at hrel'
        exact .quotEq_cong (hA.lmap f) hR' (h0.lmap f) (h1.lmap f) hrel' hr
    | _, _, _, _, _, _, _, .quotTrunc_r0 s hx hy hp hq => by
        have hp' := hp.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hp'
        have hq' := hq.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hq'
        exact .quotTrunc_r0 s (hx.lmap f) (hy.lmap f) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_r1 s hx hy hp hq => by
        have hp' := hp.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hp'
        have hq' := hq.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hq'
        exact .quotTrunc_r1 s (hx.lmap f) (hy.lmap f) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_s0 r hx hy hp hq => by
        have hp' := hp.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hp'
        have hq' := hq.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hq'
        exact .quotTrunc_s0 r (hx.lmap f) (hy.lmap f) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_s1 r hx hy hp hq => by
        have hp' := hp.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hp'
        have hq' := hq.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hq'
        exact .quotTrunc_s1 r (hx.lmap f) (hy.lmap f) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_cong hx hy hp hq hr hs => by
        have hp' := hp.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hp'
        have hq' := hq.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hq'
        exact .quotTrunc_cong (hx.lmap f) (hy.lmap f) hp' hq' hr hs
    | _, _, _, _, _, _, _, .quotRec_quotIn hA hR hC hf heq htr ha => by
        rw [Tm.tsubst1_lmap, Ty.tsubst1_lmap]
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        have hf' := hf.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_quotInSub] at hf'
        have heq' := heq.lmap f; rw [quotEqTy_lmap] at heq'
        have htr' := htr.lmap f; rw [quotSetTy_lmap] at htr'
        exact .quotRec_quotIn (hA.lmap f) hR' (hC.lmap f) hf' heq' htr' (ha.lmap f)
    | _, _, _, _, _, _, _, .quotRec_quotEq r hA hR hC hf heq htr h0 h1 hrel => by
        rw [quotRecEqReduct_lmap, Ty.tsubst1_lmap]
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        have hf' := hf.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_quotInSub] at hf'
        have heq' := heq.lmap f; rw [quotEqTy_lmap] at heq'
        have htr' := htr.lmap f; rw [quotSetTy_lmap] at htr'
        have hrel' := hrel.lmap f; rw [Ty.tsubst2_lmap] at hrel'
        exact .quotRec_quotEq r (hA.lmap f) hR' (hC.lmap f) hf' heq' htr' (h0.lmap f) (h1.lmap f) hrel'
    | _, _, _, _, _, _, _, .quotRec_quotTrunc r s hA hR hC hf heq htr hx hy hp hq => by
        rw [quotRecTruncReduct_lmap, Ty.tsubst1_lmap]
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        have hf' := hf.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_quotInSub] at hf'
        have heq' := heq.lmap f; rw [quotEqTy_lmap] at heq'
        have htr' := htr.lmap f; rw [quotSetTy_lmap] at htr'
        have hp' := hp.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hp'
        have hq' := hq.lmap f; simp only [Ty.lmap, Ty.dshift_lmap] at hq'
        exact .quotRec_quotTrunc r s (hA.lmap f) hR' (hC.lmap f) hf' heq' htr'
          (hx.lmap f) (hy.lmap f) hp' hq'
    | _, _, _, _, _, _, _, .quotRec_fhcom hA hR hC hf heq htr ht ha hcap => by
        rw [quotRecFhcomReduct_lmap, Ty.tsubst1_lmap]
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        have hf' := hf.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_quotInSub] at hf'
        have heq' := heq.lmap f; rw [quotEqTy_lmap] at heq'
        have htr' := htr.lmap f; rw [quotSetTy_lmap] at htr'
        have ht' := ht.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .quotRec_fhcom (hA.lmap f) hR' (hC.lmap f) hf' heq' htr' ht' (ha.lmap f) hcap'
    | _, _, _, _, _, _, _, .quotRec_cong hA hR hCwf hC hf heq htr hx => by
        rw [Ty.tsubst1_lmap]
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        have hf' := hf.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_quotInSub] at hf'
        have heq' := heq.lmap f; rw [quotEqTy_lmap] at heq'
        have htr' := htr.lmap f; rw [quotSetTy_lmap] at htr'
        exact .quotRec_cong (hA.lmap f) hR' (hCwf.lmap f) (hC.lmap f) hf' heq' htr' (hx.lmap f)
    | _, _, _, _, _, _, _, .coeQuot_refl hrr' hA hR hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.tshift_lmap] at hR'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        exact .coeQuot_refl hrr' hA' hR' hb'
    | _, _, _, _, _, _, _, .coeQuot_quotIn hA hR ha => by
        simp only [Tm.lmap, Tm.coe, Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.tshift_lmap] at hR'
        have ha' := ha.lmap f; rw [Ty.dsubst1_lmap] at ha'
        exact .coeQuot_quotIn hA' hR' ha'
    | _, _, _, _, _, _, _, .coeQuot_quotEq hA hR h0 h1 hrel => by
        rw [coeQuotEqReduct_lmap]
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.tshift_lmap] at hR'
        have h0' := h0.lmap f; rw [Ty.dsubst1_lmap] at h0'
        have h1' := h1.lmap f; rw [Ty.dsubst1_lmap] at h1'
        have hrel' := hrel.lmap f; rw [Ty.tsubst2_lmap, Ty.dsubst1_lmap] at hrel'
        exact .coeQuot_quotEq hA' hR' h0' h1' hrel'
    | _, _, _, _, _, _, _, .coeQuot_quotTrunc hA hR hx hy hp hq => by
        rw [coeQuotTruncReduct_lmap]
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.tshift_lmap] at hR'
        have hx' := hx.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hx'
        have hy' := hy.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hy'
        have hp' := hp.lmap f; simp only [Ty.lmap, Ty.dshift_lmap, Ty.dsubst1_lmap] at hp'
        have hq' := hq.lmap f; simp only [Ty.lmap, Ty.dshift_lmap, Ty.dsubst1_lmap] at hq'
        exact .coeQuot_quotTrunc hA' hR' hx' hy' hp' hq'
    | _, _, _, _, _, _, _, .coeQuot_fhcom hA hR hv hc hcap => by
        rw [coeQuotFhcomReduct_lmap]
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.tshift_lmap] at hR'
        have hv' := hv.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.dshift_lmap, Ty.dsubst1_lmap] at hv'
        have hc' := hc.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hc'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        exact .coeQuot_fhcom hA' hR' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeQuot_cong hAwf hA hR hr hr' hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hAwf' := hAwf.lmap f; rw [Ctx.dshift_lmap] at hAwf'
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.tshift_lmap] at hR'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        exact .coeQuot_cong hAwf' hA' hR' hr hr' hb'
    | _, _, _, _, _, _, _, .com_quot hA hR hu hb hcap => by
        rw [comQuotReduct_lmap]
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.tshift_lmap] at hR'
        have hu' := hu.lmap f; rw [Ctx.dshift_lmap] at hu'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_quot hA' hR' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cQuot ha hr => by
        have hr' := hr.lmap f; simp only [Ctx.lmap, Ty.lmap, Ty.tshift_lmap] at hr'
        exact .lift_cQuot (ha.lmap f) hr'
    | _, _, _, _, _, _, _, .cQuot_cong hawf ha hr => by
        have hr' := hr.lmap f; simp only [Ctx.lmap, Ty.lmap, Ty.tshift_lmap] at hr'
        exact .cQuot_cong (hawf.lmap f) (ha.lmap f) hr'
    | _, _, _, _, _, _, _, .pushout_inj_f h => by
        simp only [Ty.lmap, Ty.tshift_lmap]
        exact .pushout_inj_f (h.lmap f)
    | _, _, _, _, _, _, _, .pushout_inj_g h => by
        simp only [Ty.lmap, Ty.tshift_lmap]
        exact .pushout_inj_g (h.lmap f)
    | _, _, _, _, _, _, _, .inlP_cong hA hB hC hf hg ha => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .inlP_cong (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg' (ha.lmap f)
    | _, _, _, _, _, _, _, .inrP_cong hA hB hC hf hg hb => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .inrP_cong (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg' (hb.lmap f)
    | _, _, _, _, _, _, _, .glueP_zero hA hB hC hf hg hc => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .glueP_zero (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg' (hc.lmap f)
    | _, _, _, _, _, _, _, .glueP_one hA hB hC hf hg hc => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .glueP_one (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg' (hc.lmap f)
    | _, _, _, _, _, _, _, .glueP_cong hA hB hC hf hg hc hr => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .glueP_cong (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg' (hc.lmap f) hr
    | _, _, _, _, _, _, _, .pushoutRec_inlP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ha => by
        rw [Tm.tsubst1_lmap, Ty.tsubst1_lmap]
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        have hfl' := hfl.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfl'
        have hfr' := hfr.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfr'
        have hfg' := hfg.lmap f
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap] at hfg'
        rw [← Ty.tsubst_lmap_comm, TSub.lmap_gluePSub, Ty.dshift_lmap] at hfg'
        have hfg0' := hfg0.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfg0'
        have hfg1' := hfg1.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfg1'
        exact .pushoutRec_inlP (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg'
          (hM.lmap f) hfl' hfr' hfg' hfg0' hfg1' (ha.lmap f)
    | _, _, _, _, _, _, _, .pushoutRec_inrP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hb => by
        rw [Tm.tsubst1_lmap, Ty.tsubst1_lmap]
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        have hfl' := hfl.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfl'
        have hfr' := hfr.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfr'
        have hfg' := hfg.lmap f
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap] at hfg'
        rw [← Ty.tsubst_lmap_comm, TSub.lmap_gluePSub, Ty.dshift_lmap] at hfg'
        have hfg0' := hfg0.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfg0'
        have hfg1' := hfg1.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfg1'
        exact .pushoutRec_inrP (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg'
          (hM.lmap f) hfl' hfr' hfg' hfg0' hfg1' (hb.lmap f)
    | _, _, _, _, _, _, _, .pushoutRec_glueP r hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hc => by
        rw [Tm.tsubst1_lmap, Tm.dsubst1_lmap, Ty.tsubst1_lmap]
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        have hfl' := hfl.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfl'
        have hfr' := hfr.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfr'
        have hfg' := hfg.lmap f
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap] at hfg'
        rw [← Ty.tsubst_lmap_comm, TSub.lmap_gluePSub, Ty.dshift_lmap] at hfg'
        have hfg0' := hfg0.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfg0'
        have hfg1' := hfg1.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfg1'
        exact .pushoutRec_glueP r (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg'
          (hM.lmap f) hfl' hfr' hfg' hfg0' hfg1' (hc.lmap f)
    | _, _, _, _, _, _, _, .pushoutRec_fhcom hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ht ha hcap => by
        rw [pushoutRecFhcomReduct_lmap, Ty.tsubst1_lmap]
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        have hfl' := hfl.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfl'
        have hfr' := hfr.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfr'
        have hfg' := hfg.lmap f
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap] at hfg'
        rw [← Ty.tsubst_lmap_comm, TSub.lmap_gluePSub, Ty.dshift_lmap] at hfg'
        have hfg0' := hfg0.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfg0'
        have hfg1' := hfg1.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfg1'
        have ht' := ht.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.dshift_lmap, Tm.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .pushoutRec_fhcom (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg'
          (hM.lmap f) hfl' hfr' hfg' hfg0' hfg1' ht' (ha.lmap f) hcap'
    | _, _, _, _, _, _, _, .pushoutRec_cong hA hB hC hf hg hMwf hM hfl hfr hfg hfg0 hfg1 hx => by
        rw [Ty.tsubst1_lmap]
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        have hfl' := hfl.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfl'
        have hfr' := hfr.lmap f; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfr'
        have hfg' := hfg.lmap f
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap] at hfg'
        rw [← Ty.tsubst_lmap_comm, TSub.lmap_gluePSub, Ty.dshift_lmap] at hfg'
        have hfg0' := hfg0.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfg0'
        have hfg1' := hfg1.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfg1'
        exact .pushoutRec_cong (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg'
          (hMwf.lmap f) (hM.lmap f) hfl' hfr' hfg' hfg0' hfg1' (hx.lmap f)
    | _, _, _, _, _, _, _, .coePushout_refl hrr' hA hB hC hf hg hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap f; rw [Ctx.dshift_lmap] at hB'
        have hC' := hC.lmap f; rw [Ctx.dshift_lmap] at hC'
        have hf' := hf.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hg'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hb'
        exact .coePushout_refl hrr' hA' hB' hC' hf' hg' hb'
    | _, _, _, _, _, _, _, .coePushout_inlP hA hB hC hf hg ha => by
        simp only [Tm.lmap, Tm.coe, Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap f; rw [Ctx.dshift_lmap] at hB'
        have hC' := hC.lmap f; rw [Ctx.dshift_lmap] at hC'
        have hf' := hf.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hg'
        have ha' := ha.lmap f; rw [Ty.dsubst1_lmap] at ha'
        exact .coePushout_inlP hA' hB' hC' hf' hg' ha'
    | _, _, _, _, _, _, _, .coePushout_inrP hA hB hC hf hg hb => by
        simp only [Tm.lmap, Tm.coe, Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap f; rw [Ctx.dshift_lmap] at hB'
        have hC' := hC.lmap f; rw [Ctx.dshift_lmap] at hC'
        have hf' := hf.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hg'
        have hb' := hb.lmap f; rw [Ty.dsubst1_lmap] at hb'
        exact .coePushout_inrP hA' hB' hC' hf' hg' hb'
    | _, _, _, _, _, _, _, .coePushout_glueP hA hB hC hf hg hc => by
        rw [coePushoutGlueReduct_lmap]
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap f; rw [Ctx.dshift_lmap] at hB'
        have hC' := hC.lmap f; rw [Ctx.dshift_lmap] at hC'
        have hf' := hf.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hg'
        have hc' := hc.lmap f; rw [Ty.dsubst1_lmap] at hc'
        exact .coePushout_glueP hA' hB' hC' hf' hg' hc'
    | _, _, _, _, _, _, _, .coePushout_fhcom hA hB hC hf hg hv hc hcap => by
        rw [coePushoutFhcomReduct_lmap]
        simp only [Tm.lmap, Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap f; rw [Ctx.dshift_lmap] at hB'
        have hC' := hC.lmap f; rw [Ctx.dshift_lmap] at hC'
        have hf' := hf.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hg'
        have hv' := hv.lmap f
        simp only [Ctx.dshift_lmap, Ty.lmap, Ty.dshift_lmap, Tm.dshift_lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hv'
        have hc' := hc.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hc'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        exact .coePushout_fhcom hA' hB' hC' hf' hg' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coePushout_cong hA hB hC hf hg hr hr' hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap f; rw [Ctx.dshift_lmap] at hB'
        have hC' := hC.lmap f; rw [Ctx.dshift_lmap] at hC'
        have hf' := hf.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hg'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hb'
        exact .coePushout_cong hA' hB' hC' hf' hg' hr hr' hb'
    | _, _, _, _, _, _, _, .com_pushout hA hB hC hf hg hu hb hcap => by
        rw [comPushoutReduct_lmap]
        simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap f; rw [Ctx.dshift_lmap] at hB'
        have hC' := hC.lmap f; rw [Ctx.dshift_lmap] at hC'
        have hf' := hf.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hg'
        have hu' := hu.lmap f; rw [Ctx.dshift_lmap] at hu'
        have hb' := hb.lmap f; simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; simp only [Tm.dsubst1_lmap, Ty.lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_pushout hA' hB' hC' hf' hg' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cPushout ha hb hc hf hg => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .lift_cPushout (ha.lmap f) (hb.lmap f) (hc.lmap f) hf' hg'
    | _, _, _, _, _, _, _, .cPushout_cong ha hb hc hf hg => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .cPushout_cong (ha.lmap f) (hb.lmap f) (hc.lmap f) hf' hg'
end

/-! ## Level List Substitution (`lsubst`) Corollaries -/

theorem CtxWf.lsubst {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (ls : List Lvl)
    (h : CtxWf S Φ Γ) : CtxWf S Φ (Γ.lsubst ls) := h.lmap _

theorem TyWf.lsubst {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} (ls : List Lvl)
    (h : TyWf S Φ Γ A) : TyWf S Φ (Γ.lsubst ls) (A.lsubst ls) := h.lmap _

theorem HasType.lsubst {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (ls : List Lvl) (h : HasType S Φ Γ t A) : HasType S Φ (Γ.lsubst ls) (t.lsubst ls) (A.lsubst ls) :=
  h.lmap _

theorem TyEq.lsubst {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} (ls : List Lvl)
    (h : TyEq S Φ Γ A B) : TyEq S Φ (Γ.lsubst ls) (A.lsubst ls) (B.lsubst ls) := h.lmap _

theorem TmEq.lsubst {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (ls : List Lvl) (h : TmEq S Φ Γ t u A) : TmEq S Φ (Γ.lsubst ls) (t.lsubst ls) (u.lsubst ls) (A.lsubst ls) :=
  h.lmap _

/-! ## Level Substitution Congruence (`lmap_cong` / `lsubst_cong`) -/

set_option maxHeartbeats 1200000 in
mutual
  theorem TyWf.lmap_cong {S : Sig} {f g : Nat → Lvl} (hfg : ∀ i, Lvl.Eqv (f i) (g i)) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n},
        TyWf S Φ Γ A → TyEq S Φ (Γ.lmap f) (A.lmap f) (A.lmap g)
    | _, _, _, _, _, .empty hΓ => .refl (.empty (hΓ.lmap f))
    | _, _, _, _, _, .unit hΓ => .refl (.unit (hΓ.lmap f))
    | _, _, _, _, _, .bool hΓ => .refl (.bool (hΓ.lmap f))
    | _, _, _, _, _, .nat hΓ => .refl (.nat (hΓ.lmap f))
    | _, _, _, _, _, .sum hA hB => .sum (hA.lmap_cong hfg) (hB.lmap_cong hfg)
    | _, _, _, _, _, .pi hA hB => .pi (hA.lmap f) (hA.lmap_cong hfg) (hB.lmap_cong hfg)
    | _, _, _, _, _, .sigma hA hB => .sigma (hA.lmap f) (hA.lmap_cong hfg) (hB.lmap_cong hfg)
    | _, _, _, _, _, .pathP hA h0 h1 => by
        have hA' := hA.lmap_cong hfg; rw [Ctx.dshift_lmap] at hA'
        have h0' := h0.lmap_cong hfg; rw [Ty.dsubst1_lmap] at h0'
        have h1' := h1.lmap_cong hfg; rw [Ty.dsubst1_lmap] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, .u l hΓ => .u_cong (hΓ.lmap f) (Lvl.Eqv.lmap_cong hfg l)
    | _, _, _, _, _, .el ha => .el_cong (ha.lmap_cong hfg)
    | _, _, _, _, _, .glue hT hB he => by
        have he' := he.lmap_cong hfg; rw [equivTy_lmap] at he'
        exact .glue_cong (CofEq.refl _ _) (hT.lmap_cong hfg) (hB.lmap_cong hfg) he'
    | _, _, _, _, _, .list hA => .list (hA.lmap_cong hfg)
    | _, _, _, _, _, .s1 hΓ => .refl (.s1 (hΓ.lmap f))
    | _, _, _, _, _, .susp hA => .susp (hA.lmap_cong hfg)
    | _, _, _, _, _, .trunc hA => .trunc (hA.lmap_cong hfg)
    | _, _, _, _, _, .id hA h0 h1 => .id (hA.lmap_cong hfg) (h0.lmap_cong hfg) (h1.lmap_cong hfg)
    | _, _, _, _, _, .quot hA hR => by
        have hR' := hR.lmap_cong hfg; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        exact .quot (hA.lmap f) (hA.lmap_cong hfg) hR'
    | _, _, _, _, _, .pushout hA hB hC hf hg => by
        have hf' := hf.lmap_cong hfg; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap_cong hfg; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .pushout (hA.lmap_cong hfg) (hB.lmap_cong hfg) (hC.lmap_cong hfg) hf' hg'

  theorem HasType.lmap_cong {S : Sig} {f g : Nat → Lvl} (hfg : ∀ i, Lvl.Eqv (f i) (g i)) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → TmEq S Φ (Γ.lmap f) (t.lmap f) (t.lmap g) (A.lmap f)
    | _, _, _, _, _, _, h@(.var _ _) => .refl (h.lmap f)
    | _, _, _, _, _, _, .const hΓ hc hlen => by
        rw [Ty.closedShift_lmap, Ty.lmap_lsubst_map]
        exact .const_cong (hΓ.lmap f) hc (by simp [hlen]) (Lvl.ListEqv.map_cong hfg _)
    | _, _, _, _, _, _, .emptyRec hC ht => by
        rw [Ty.tsubst1_lmap]
        exact .emptyRec_cong (hC.lmap_cong hfg) (ht.lmap_cong hfg)
    | _, _, _, _, _, _, h@(.tt _) => .refl (h.lmap f)
    | _, _, _, _, _, _, h@(.true _) => .refl (h.lmap f)
    | _, _, _, _, _, _, h@(.false _) => .refl (h.lmap f)
    | _, _, _, _, _, _, .boolRec hC ht h0 h1 => by
        rw [Ty.tsubst1_lmap]
        have h0' := h0.lmap_cong hfg; rw [Ty.tsubst1_lmap] at h0'
        have h1' := h1.lmap_cong hfg; rw [Ty.tsubst1_lmap] at h1'
        exact .boolRec_cong (hC.lmap_cong hfg) (ht.lmap_cong hfg) h0' h1'
    | _, _, _, _, _, _, h@(.zero _) => .refl (h.lmap f)
    | _, _, _, _, _, _, h@(.natLit _ _) => .refl (h.lmap f)
    | _, _, _, _, _, _, .succ ht => .succ_cong (ht.lmap_cong hfg)
    | _, _, _, _, _, _, .natRec hC hz hs ht => by
        rw [Ty.tsubst1_lmap]
        have hz' := hz.lmap_cong hfg; rw [Ty.tsubst1_lmap] at hz'
        have hs' := hs.lmap_cong hfg; rw [← Ty.tsubst_lmap_comm, TSub.lmap_natStep] at hs'
        exact .natRec_cong (hC.lmap f) (hC.lmap_cong hfg) hz' hs' (ht.lmap_cong hfg)
    | _, _, _, _, _, _, .inl hA hB ht => .inl_cong (hA.lmap f) (hB.lmap f) (ht.lmap_cong hfg)
    | _, _, _, _, _, _, .inr hA hB hu => .inr_cong (hA.lmap f) (hB.lmap f) (hu.lmap_cong hfg)
    | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht => by
        rw [Ty.tsubst1_lmap]
        have hu' := hu.lmap_cong hfg; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inlSub] at hu'
        have hv' := hv.lmap_cong hfg; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inrSub] at hv'
        exact .sumRec_cong (hA.lmap f) (hB.lmap f) (hC.lmap_cong hfg) hu' hv' (ht.lmap_cong hfg)
    | _, _, _, _, _, _, .lam hA ht => .lam_cong (hA.lmap f) (hA.lmap_cong hfg) (ht.lmap_cong hfg)
    | _, _, _, _, _, _, .app hf hu => by
        rw [Ty.tsubst1_lmap]
        exact .app_cong (hf.lmap_cong hfg) (hu.lmap_cong hfg)
    | _, _, _, _, _, _, .pair hA hB ht hu => by
        have hu' := hu.lmap_cong hfg; rw [Ty.tsubst1_lmap] at hu'
        exact .pair_cong (hA.lmap f) (hB.lmap f) (ht.lmap_cong hfg) hu'
    | _, _, _, _, _, _, .fst hp => .fst_cong (hp.lmap_cong hfg)
    | _, _, _, _, _, _, .snd hp => by
        rw [Ty.tsubst1_lmap]; exact .snd_cong (hp.lmap_cong hfg)
    | _, _, _, _, _, _, .plam hA ht h0 h1 => by
        have hA' := hA.lmap f; rw [Ctx.dshift_lmap] at hA'
        have ht' := ht.lmap_cong hfg; rw [Ctx.dshift_lmap] at ht'
        have h0' := h0.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at h0'
        have h1' := h1.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at h1'
        exact .plam_cong hA' ht' h0' h1'
    | _, _, _, _, _, _, .papp hp r => by
        rw [Ty.dsubst1_lmap]; exact .papp_cong (hp.lmap_cong hfg) (.refl r)
    | _, _, _, _, _, _, h@(.abort _ _) => .refl (h.lmap f)
    | _, _, _, _, _, _, .split hcov hA ht hu hov =>
        .split_cong hcov (hA.lmap f) (CofEq.refl _ _) (CofEq.refl _ _)
          (ht.lmap_cong hfg) (hu.lmap_cong hfg) (hov.lmap f)
    | _, _, _, _, _, _, .com hA ht hb hcap => by
        rw [Ty.dsubst1_lmap]
        have hA' := hA.lmap_cong hfg; rw [Ctx.dshift_lmap] at hA'
        have ht' := ht.lmap_cong hfg; rw [Ctx.dshift_lmap] at ht'
        have hb' := hb.lmap_cong hfg; rw [Ty.dsubst1_lmap] at hb'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap, Ty.dsubst1_lmap] at hcap'
        exact .com_cong hA' (.refl _) (.refl _) (CofEq.refl _ _) ht' hb' hcap'
    | _, _, _, _, _, _, .fhcom hd hA ht hb hcap => by
        have ht' := ht.lmap_cong hfg; rw [Ctx.dshift_lmap, Ty.dshift_lmap] at ht'
        have hcap' := hcap.lmap f; rw [Tm.dsubst1_lmap] at hcap'
        exact .fhcom_cong (by rw [Ty.hasFhcom_lmap]; exact hd) (by rw [Ty.hasFhcom_lmap]; exact hd)
          (hA.lmap_cong hfg) (.refl _) (.refl _) (CofEq.refl _ _)
          ht' (hb.lmap_cong hfg) hcap'
    | _, _, _, _, _, _, .ann hA ht => .ann_cong (hA.lmap_cong hfg) (ht.lmap_cong hfg)
    | _, _, _, _, _, _, .cEmpty l hΓ => .cEmpty_cong (hΓ.lmap f) (Lvl.Eqv.lmap_cong hfg l)
    | _, _, _, _, _, _, .cUnit l hΓ => .cUnit_cong (hΓ.lmap f) (Lvl.Eqv.lmap_cong hfg l)
    | _, _, _, _, _, _, .cBool l hΓ => .cBool_cong (hΓ.lmap f) (Lvl.Eqv.lmap_cong hfg l)
    | _, _, _, _, _, _, .cNat l hΓ => .cNat_cong (hΓ.lmap f) (Lvl.Eqv.lmap_cong hfg l)
    | _, _, _, _, _, _, .cU hjl hΓ =>
        .cU_cong (hΓ.lmap f) (hjl.lmap f) (Lvl.Eqv.lmap_cong hfg _) (Lvl.Eqv.lmap_cong hfg _)
    | _, _, _, _, _, _, .cSum ha hb => .cSum_cong (ha.lmap_cong hfg) (hb.lmap_cong hfg)
    | _, _, _, _, _, _, .cPi ha hb => .cPi_cong (ha.lmap f) (ha.lmap_cong hfg) (hb.lmap_cong hfg)
    | _, _, _, _, _, _, .cSigma ha hb => .cSigma_cong (ha.lmap f) (ha.lmap_cong hfg) (hb.lmap_cong hfg)
    | _, _, _, _, _, _, .cPathP ha h0 h1 => by
        have ha' := ha.lmap_cong hfg; rw [Ctx.dshift_lmap] at ha'
        have h0' := h0.lmap_cong hfg; simp only [Ty.lmap, Tm.dsubst1_lmap] at h0'
        have h1' := h1.lmap_cong hfg; simp only [Ty.lmap, Tm.dsubst1_lmap] at h1'
        exact .cPathP_cong ha' h0' h1'
    | _, _, _, _, _, _, .cGlue ht hb he => by
        have he' := he.lmap_cong hfg; rw [equivTy_lmap] at he'
        exact .cGlue_cong (CofEq.refl _ _) (ht.lmap_cong hfg) (hb.lmap_cong hfg) he'
    | _, _, _, _, _, _, .lift ha => .lift_cong (ha.lmap_cong hfg)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd => by
        have he' := he.lmap_cong hfg; rw [equivTy_lmap] at he'
        exact .glueTm_cong (CofEq.refl _ _) (hT.lmap_cong hfg) (hB.lmap_cong hfg)
          he' (ht.lmap_cong hfg) (ha.lmap_cong hfg) (hbd.lmap f)
    | _, _, _, _, _, _, .unglue hT hB he hg => by
        have he' := he.lmap_cong hfg; rw [equivTy_lmap] at he'
        exact .unglue_cong (CofEq.refl _ _) (hT.lmap f) (hB.lmap_cong hfg) he' (hg.lmap_cong hfg)
    | _, _, _, _, _, _, h@(.nil _) => .refl (h.lmap f)
    | _, _, _, _, _, _, .cons hh ht => .cons_cong (hh.lmap_cong hfg) (ht.lmap_cong hfg)
    | _, _, _, _, _, _, .listRec hA hC hz hc hxs => by
        rw [Ty.tsubst1_lmap]
        have hz' := hz.lmap_cong hfg; rw [Ty.tsubst1_lmap] at hz'
        have hc' := hc.lmap_cong hfg
        simp only [Ctx.lmap, Ty.lmap, ← Ty.tren_lmap_comm, ← Ty.tsubst_lmap_comm,
          TSub.lmap_listStep] at hc'
        exact .listRec_cong (hA.lmap f) (hC.lmap f) (hC.lmap_cong hfg) hz' hc' (hxs.lmap_cong hfg)
    | _, _, _, _, _, _, .cList ha => .cList_cong (ha.lmap_cong hfg)
    | _, _, _, _, _, _, h@(.base _) => .refl (h.lmap f)
    | _, _, _, _, _, _, h@(.loop _ _) => .refl (h.lmap f)
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx => by
        rw [Ty.tsubst1_lmap]
        have hb' := hb.lmap_cong hfg; rw [Ty.tsubst1_lmap] at hb'
        have hl' := hl.lmap_cong hfg; rw [Ctx.dshift_lmap, Ty.tsubst1_lmap, Ty.dshift_lmap] at hl'
        have hl0' := hl0.lmap f; rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap] at hl0'
        have hl1' := hl1.lmap f; rw [Tm.dsubst1_lmap, Ty.tsubst1_lmap] at hl1'
        exact .s1Rec_cong (hC.lmap f) (hC.lmap_cong hfg) hb' hl' hl0' hl1' (hx.lmap_cong hfg)
    | _, _, _, _, _, _, .cS1 l hΓ => .cS1_cong (hΓ.lmap f) (Lvl.Eqv.lmap_cong hfg l)
    | _, _, _, _, _, _, h@(.north _) => .refl (h.lmap f)
    | _, _, _, _, _, _, h@(.south _) => .refl (h.lmap f)
    | _, _, _, _, _, _, .merid r ha => .merid_cong (ha.lmap_cong hfg) (.refl r)
    | _, _, _, _, _, _, .suspRec hA hC hn hs hm hm0 hm1 hx => by
        rw [Ty.tsubst1_lmap]
        have hn' := hn.lmap_cong hfg; rw [Ty.tsubst1_lmap] at hn'
        have hs' := hs.lmap_cong hfg; rw [Ty.tsubst1_lmap] at hs'
        have hm' := hm.lmap_cong hfg
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap, ← Ty.tsubst_lmap_comm,
          TSub.lmap_suspMerid] at hm'
        have hm0' := hm0.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm0'
        have hm1' := hm1.lmap f; simp only [Tm.dsubst1_lmap, Tm.tshift_lmap, Ty.tshift_lmap, Ty.tsubst1_lmap, Tm.lmap] at hm1'
        exact .suspRec_cong (hA.lmap f) (hC.lmap f) (hC.lmap_cong hfg) hn' hs' hm' hm0' hm1' (hx.lmap_cong hfg)
    | _, _, _, _, _, _, .coeSusp hA hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap_cong hfg; rw [Ctx.dshift_lmap] at hA'
        have hb' := hb.lmap_cong hfg; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        exact .coeSusp_cong hA' (.refl _) (.refl _) hb'
    | _, _, _, _, _, _, .cSusp ha => .cSusp_cong (ha.lmap_cong hfg)
    | _, _, _, _, _, _, .inTrunc ha => .inTrunc_cong (ha.lmap_cong hfg)
    | _, _, _, _, _, _, .squash r hx hy => .squash_cong (hx.lmap_cong hfg) (hy.lmap_cong hfg) (.refl r)
    | _, _, _, _, _, _, .truncRec hA hC hf hsq hx => by
        rw [Ty.tsubst1_lmap]
        have hf' := hf.lmap_cong hfg; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inTruncSub] at hf'
        have hsq' := hsq.lmap_cong hfg; rw [truncSqTy_lmap] at hsq'
        exact .truncRec_cong (hA.lmap f) (hC.lmap f) (hC.lmap_cong hfg) hf' hsq' (hx.lmap_cong hfg)
    | _, _, _, _, _, _, .coeTrunc hA hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hA' := hA.lmap_cong hfg; rw [Ctx.dshift_lmap] at hA'
        have hb' := hb.lmap_cong hfg; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        exact .coeTrunc_cong hA' (.refl _) (.refl _) hb'
    | _, _, _, _, _, _, .cTrunc ha => .cTrunc_cong (ha.lmap_cong hfg)
    | _, _, _, _, _, _, .idIn hA h0 h1 hp hc => by
        have hp' := hp.lmap_cong hfg; simp only [Ty.lmap, Ty.dshift_lmap] at hp'
        have hc' := hc.lmap f; simp only [Ctx.dshift_lmap, Tm.lmap, Tm.dshift_lmap, Ty.dshift_lmap] at hc'
        exact .idIn_cong (hA.lmap f) (h0.lmap f) (h1.lmap f) (CofEq.refl _ _) hp' hc'
    | _, _, _, _, _, _, .idRec hA h0 hC hd he => by
        rw [Ty.tsubst2_lmap]
        have hC' := hC.lmap f; simp only [Ctx.lmap, Ty.lmap, Ty.tshift_lmap, Tm.tshift_lmap, Tm.lmap] at hC'
        have hCeq := hC.lmap_cong hfg; simp only [Ctx.lmap, Ty.lmap, Ty.tshift_lmap, Tm.tshift_lmap, Tm.lmap] at hCeq
        have hd' := hd.lmap_cong hfg; rw [Ty.tsubst2_lmap, Tm.reflId_lmap] at hd'
        exact .idRec_cong (hA.lmap f) (hA.lmap_cong hfg) (h0.lmap f) (h0.lmap_cong hfg)
          hC' hCeq hd' (he.lmap_cong hfg)
    | _, _, _, _, _, _, .coeId hA h0 h1 hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap_cong hfg; rw [Ctx.dshift_lmap] at hA'
        have h0' := h0.lmap_cong hfg; rw [Ctx.dshift_lmap] at h0'
        have h1' := h1.lmap_cong hfg; rw [Ctx.dshift_lmap] at h1'
        have hb' := hb.lmap_cong hfg; simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hb'
        exact .coeId_cong hA' h0' h1' (.refl _) (.refl _) hb'
    | _, _, _, _, _, _, .cId ha h0 h1 => .cId_cong (ha.lmap_cong hfg) (h0.lmap_cong hfg) (h1.lmap_cong hfg)
    | _, _, _, _, _, _, .quotIn hA hR ha => by
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        exact .quotIn_cong (hA.lmap f) hR' (ha.lmap_cong hfg)
    | _, _, _, _, _, _, .quotEq r hA hR h0 h1 hrel => by
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        have hrel' := hrel.lmap_cong hfg; rw [Ty.tsubst2_lmap] at hrel'
        exact .quotEq_cong (hA.lmap f) hR' (h0.lmap_cong hfg) (h1.lmap_cong hfg) hrel' (.refl r)
    | _, _, _, _, _, _, .quotTrunc r s hx hy hp hq => by
        have hp' := hp.lmap_cong hfg; simp only [Ty.lmap, Ty.dshift_lmap] at hp'
        have hq' := hq.lmap_cong hfg; simp only [Ty.lmap, Ty.dshift_lmap] at hq'
        exact .quotTrunc_cong (hx.lmap_cong hfg) (hy.lmap_cong hfg) hp' hq' (.refl r) (.refl s)
    | _, _, _, _, _, _, .quotRec hA hR hC hf heq htr hx => by
        rw [Ty.tsubst1_lmap]
        have hR' := hR.lmap f; simp only [Ctx.lmap, Ty.tshift_lmap] at hR'
        have hf' := hf.lmap_cong hfg; rw [← Ty.tsubst_lmap_comm, TSub.lmap_quotInSub] at hf'
        have heq' := heq.lmap_cong hfg; rw [quotEqTy_lmap] at heq'
        have htr' := htr.lmap_cong hfg; rw [quotSetTy_lmap] at htr'
        exact .quotRec_cong (hA.lmap f) hR' (hC.lmap f) (hC.lmap_cong hfg) hf' heq' htr' (hx.lmap_cong hfg)
    | _, _, _, _, _, _, .coeQuot hA hR hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap]
        have hAwf' := hA.lmap f; rw [Ctx.dshift_lmap] at hAwf'
        have hA' := hA.lmap_cong hfg; rw [Ctx.dshift_lmap] at hA'
        have hR' := hR.lmap_cong hfg; simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.tshift_lmap] at hR'
        have hb' := hb.lmap_cong hfg; simp only [Ty.lmap, Ty.dsubst1_lmap] at hb'
        exact .coeQuot_cong hAwf' hA' hR' (.refl _) (.refl _) hb'
    | _, _, _, _, _, _, .cQuot ha hr => by
        have hr' := hr.lmap_cong hfg; simp only [Ctx.lmap, Ty.lmap, Ty.tshift_lmap] at hr'
        exact .cQuot_cong (ha.lmap f) (ha.lmap_cong hfg) hr'
    | _, _, _, _, _, _, .inlP hA hB hC hf hg ha => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .inlP_cong (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg' (ha.lmap_cong hfg)
    | _, _, _, _, _, _, .inrP hA hB hC hf hg hb => by
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .inrP_cong (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg' (hb.lmap_cong hfg)
    | _, _, _, _, _, _, .glueP r hA hB hC hf hg hc => by
        have hf' := hf.lmap_cong hfg; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap_cong hfg; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .glueP_cong (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg' (hc.lmap_cong hfg) (.refl r)
    | _, _, _, _, _, _, .pushoutRec hA hB hC hf hg hM hfl hfr hfg' hfg0 hfg1 hx => by
        rw [Ty.tsubst1_lmap]
        have hf' := hf.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap f; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        have hfl' := hfl.lmap_cong hfg; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfl'
        have hfr' := hfr.lmap_cong hfg; rw [← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfr'
        have hfg'' := hfg'.lmap_cong hfg
        simp only [Ctx.lmap, Ctx.dshift_lmap, Ty.dshift_lmap] at hfg''
        rw [← Ty.tsubst_lmap_comm, TSub.lmap_gluePSub, Ty.dshift_lmap] at hfg''
        have hfg0' := hfg0.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inlPSub] at hfg0'
        have hfg1' := hfg1.lmap f
        rw [Tm.dsubst1_lmap, ← Tm.tsubst_lmap_comm, TSub.lmap_appVarSub,
          ← Ty.tsubst_lmap_comm, TSub.lmap_appVarSub, ← Ty.tsubst_lmap_comm, TSub.lmap_inrPSub] at hfg1'
        exact .pushoutRec_cong (hA.lmap f) (hB.lmap f) (hC.lmap f) hf' hg'
          (hM.lmap f) (hM.lmap_cong hfg) hfl' hfr' hfg'' hfg0' hfg1' (hx.lmap_cong hfg)
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb => by
        simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap]
        have hA' := hA.lmap_cong hfg; rw [Ctx.dshift_lmap] at hA'
        have hB' := hB.lmap_cong hfg; rw [Ctx.dshift_lmap] at hB'
        have hC' := hC.lmap_cong hfg; rw [Ctx.dshift_lmap] at hC'
        have hf' := hf.lmap_cong hfg; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap_cong hfg; simp only [Ctx.dshift_lmap, Ty.lmap, Ty.tshift_lmap] at hg'
        have hb' := hb.lmap_cong hfg; simp only [Ty.lmap, Ty.dsubst1_lmap, Tm.dsubst1_lmap] at hb'
        exact .coePushout_cong hA' hB' hC' hf' hg' (.refl _) (.refl _) hb'
    | _, _, _, _, _, _, .cPushout ha hb hc hf hg => by
        have hf' := hf.lmap_cong hfg; simp only [Ty.lmap, Ty.tshift_lmap] at hf'
        have hg' := hg.lmap_cong hfg; simp only [Ty.lmap, Ty.tshift_lmap] at hg'
        exact .cPushout_cong (ha.lmap_cong hfg) (hb.lmap_cong hfg) (hc.lmap_cong hfg) hf' hg'
    | _, _, _, _, _, _, .conv ht hAB => .conv (ht.lmap_cong hfg) (hAB.lmap f)
end

theorem TyWf.lsubst_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {ls1 ls2 : List Lvl} (hEq : Lvl.ListEqv ls1 ls2) (hA : TyWf S Φ Γ A) :
    TyEq S Φ (Γ.lsubst ls1) (A.lsubst ls1) (A.lsubst ls2) :=
  hA.lmap_cong hEq.getD_eqv

end Feijoa.Rules
