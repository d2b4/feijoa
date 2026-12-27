module

public import Feijoa.Syntax.CMap
public import Feijoa.Rules.Stability.SigFace

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## Stability under renumbering constants (`cmap`) -/

/-- `T` holds every declaration of `S`, renumbered by `f`: with the same type, the same number of
    universe parameters and, if it is a `def`, the same body. For an opaque declaration or an axiom
    of `S`, `T` may hold any kind of declaration. -/
def SigMaps (f : DeclId → DeclId) (S T : Sig) : Prop :=
  ∀ c d, S.lookup c = some d →
    ∃ d', T.lookup (f c) = some d' ∧ d'.ty = d.ty.cmap f ∧ d'.levelParams = d.levelParams ∧
      (∀ b, d.kind = .defDecl b → d'.kind = .defDecl (b.cmap f))

theorem SigMaps.delta {f : DeclId → DeclId} {S T : Sig} (h : SigMaps f S T) {c : DeclId}
    {A : Ty 0 0} {b : Tm 0 0} {u : Nat} (hc : S.lookup c = some ⟨A, .defDecl b, u⟩) :
    T.lookup (f c) = some ⟨A.cmap f, .defDecl (b.cmap f), u⟩ := by
  obtain ⟨⟨A', k', u'⟩, h1, h2, h3, h4⟩ := h _ _ hc
  have := h4 b rfl; simp_all

set_option maxHeartbeats 2400000 in
mutual
  theorem CtxWf.cmap {S T : Sig} {f : DeclId → DeclId} (hS : SigMaps f S T) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWf S Φ Γ → CtxWf T Φ (Γ.cmap f)
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .snoc hΓ hA => .snoc (hΓ.cmap hS) (hA.cmap hS)

  theorem TyWf.cmap {S T : Sig} {f : DeclId → DeclId} (hS : SigMaps f S T) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A → TyWf T Φ (Γ.cmap f) (A.cmap f)
    | _, _, _, _, _, .empty hΓ => .empty (hΓ.cmap hS)
    | _, _, _, _, _, .unit hΓ => .unit (hΓ.cmap hS)
    | _, _, _, _, _, .bool hΓ => .bool (hΓ.cmap hS)
    | _, _, _, _, _, .nat hΓ => .nat (hΓ.cmap hS)
    | _, _, _, _, _, .sum hA hB => .sum (hA.cmap hS) (hB.cmap hS)
    | _, _, _, _, _, .pi hA hB => .pi (hA.cmap hS) (hB.cmap hS)
    | _, _, _, _, _, .sigma hA hB => .sigma (hA.cmap hS) (hB.cmap hS)
    | _, _, _, _, _, .pathP hA h0 h1 => by
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have h0' := h0.cmap hS; rw [Ty.dsubst1_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ty.dsubst1_cmap] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, .u l hΓ => .u l (hΓ.cmap hS)
    | _, _, _, _, _, .el ha => .el (ha.cmap hS)
    | _, _, _, _, _, .glue hT hB he => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .glue (hT.cmap hS) (hB.cmap hS) he'
    | _, _, _, _, _, .list hA => .list (hA.cmap hS)
    | _, _, _, _, _, .s1 hΓ => .s1 (hΓ.cmap hS)
    | _, _, _, _, _, .susp hA => .susp (hA.cmap hS)
    | _, _, _, _, _, .trunc hA => .trunc (hA.cmap hS)
    | _, _, _, _, _, .id hA h0 h1 => .id (hA.cmap hS) (h0.cmap hS) (h1.cmap hS)
    | _, _, _, _, _, .quot hA hR => by
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        exact .quot (hA.cmap hS) hR'
    | _, _, _, _, _, .pushout hA hB hC hf hg => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .pushout (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg'

  theorem HasType.cmap {S T : Sig} {f : DeclId → DeclId} (hS : SigMaps f S T) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → HasType T Φ (Γ.cmap f) (t.cmap f) (A.cmap f)
    | _, _, _, _, _, _, .var hΓ x => by
        rw [← Ctx.lookup_cmap]
        exact .var (hΓ.cmap hS) x
    | _, _, _, _, _, _, .const hΓ hc hlen => by
        obtain ⟨d, h1, h2, h3, _⟩ := hS _ _ hc
        rw [Ty.closedShift_cmap, ← Ty.lsubst_cmap, ← h2]; exact .const (hΓ.cmap hS) h1 (hlen.trans h3.symm)
    | _, _, _, _, _, _, .emptyRec hC ht => by
        rw [Ty.tsubst1_cmap]
        exact .emptyRec (hC.cmap hS) (ht.cmap hS)
    | _, _, _, _, _, _, .tt hΓ => .tt (hΓ.cmap hS)
    | _, _, _, _, _, _, .true hΓ => .true (hΓ.cmap hS)
    | _, _, _, _, _, _, .false hΓ => .false (hΓ.cmap hS)
    | _, _, _, _, _, _, .boolRec hC ht h0 h1 => by
        rw [Ty.tsubst1_cmap]
        have h0' := h0.cmap hS; rw [Ty.tsubst1_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ty.tsubst1_cmap] at h1'
        exact .boolRec (hC.cmap hS) (ht.cmap hS) h0' h1'
    | _, _, _, _, _, _, .zero hΓ => .zero (hΓ.cmap hS)
    | _, _, _, _, _, _, .natLit k hΓ => .natLit k (hΓ.cmap hS)
    | _, _, _, _, _, _, .succ ht => .succ (ht.cmap hS)
    | _, _, _, _, _, _, .natRec hC hz hs ht => by
        rw [Ty.tsubst1_cmap]
        have hz' := hz.cmap hS; rw [Ty.tsubst1_cmap] at hz'
        have hs' := hs.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_natStep] at hs'
        exact .natRec (hC.cmap hS) hz' hs' (ht.cmap hS)
    | _, _, _, _, _, _, .inl hA hB ht => .inl (hA.cmap hS) (hB.cmap hS) (ht.cmap hS)
    | _, _, _, _, _, _, .inr hA hB hu => .inr (hA.cmap hS) (hB.cmap hS) (hu.cmap hS)
    | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht => by
        rw [Ty.tsubst1_cmap]
        have hu' := hu.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inlSub] at hu'
        have hv' := hv.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inrSub] at hv'
        exact .sumRec (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hu' hv' (ht.cmap hS)
    | _, _, _, _, _, _, .lam hA ht => .lam (hA.cmap hS) (ht.cmap hS)
    | _, _, _, _, _, _, .app hf hu => by
        rw [Ty.tsubst1_cmap]
        exact .app (hf.cmap hS) (hu.cmap hS)
    | _, _, _, _, _, _, .pair hA hB ht hu => by
        have hu' := hu.cmap hS; rw [Ty.tsubst1_cmap] at hu'
        exact .pair (hA.cmap hS) (hB.cmap hS) (ht.cmap hS) hu'
    | _, _, _, _, _, _, .fst hp => .fst (hp.cmap hS)
    | _, _, _, _, _, _, .snd hp => by
        rw [Ty.tsubst1_cmap]
        exact .snd (hp.cmap hS)
    | _, _, _, _, _, _, .plam hA ht h0 h1 => by
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have h0' := h0.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at h0'
        have h1' := h1.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at h1'
        exact .plam hA' ht' h0' h1'
    | _, _, _, _, _, _, .papp hp r => by
        rw [Ty.dsubst1_cmap]
        exact .papp (hp.cmap hS) r
    | _, _, _, _, _, _, .abort hbot hA => .abort hbot (hA.cmap hS)
    | _, _, _, _, _, _, .split hcov hA ht hu hov =>
        .split hcov (hA.cmap hS) (ht.cmap hS) (hu.cmap hS) (hov.cmap hS)
    | _, _, _, _, _, _, .com hA ht hb hcap => by
        rw [Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hb' := hb.cmap hS; rw [Ty.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at hcap'
        exact .com hA' ht' hb' hcap'
    | _, _, _, _, _, _, .fhcom hd hA ht hb hcap => by
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at ht'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        exact .fhcom (by rw [Ty.hasFhcom_cmap]; exact hd) (hA.cmap hS) ht' (hb.cmap hS) hcap'
    | _, _, _, _, _, _, .ann hA ht => .ann (hA.cmap hS) (ht.cmap hS)
    | _, _, _, _, _, _, .cEmpty l hΓ => .cEmpty l (hΓ.cmap hS)
    | _, _, _, _, _, _, .cUnit l hΓ => .cUnit l (hΓ.cmap hS)
    | _, _, _, _, _, _, .cBool l hΓ => .cBool l (hΓ.cmap hS)
    | _, _, _, _, _, _, .cNat l hΓ => .cNat l (hΓ.cmap hS)
    | _, _, _, _, _, _, .cU hjl hΓ => .cU hjl (hΓ.cmap hS)
    | _, _, _, _, _, _, .cSum ha hb => .cSum (ha.cmap hS) (hb.cmap hS)
    | _, _, _, _, _, _, .cPi ha hb => .cPi (ha.cmap hS) (hb.cmap hS)
    | _, _, _, _, _, _, .cSigma ha hb => .cSigma (ha.cmap hS) (hb.cmap hS)
    | _, _, _, _, _, _, .cPathP ha h0 h1 => by
        have ha' := ha.cmap hS; rw [Ctx.dshift_cmap] at ha'
        have h0' := h0.cmap hS; simp only [Ty.cmap, Tm.dsubst1_cmap] at h0'
        have h1' := h1.cmap hS; simp only [Ty.cmap, Tm.dsubst1_cmap] at h1'
        exact .cPathP ha' h0' h1'
    | _, _, _, _, _, _, .cGlue ht hb he => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .cGlue (ht.cmap hS) (hb.cmap hS) he'
    | _, _, _, _, _, _, .lift ha => .lift (ha.cmap hS)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .glueTm (hT.cmap hS) (hB.cmap hS) he' (ht.cmap hS) (ha.cmap hS) (hbd.cmap hS)
    | _, _, _, _, _, _, .unglue hT hB he hg => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .unglue (hT.cmap hS) (hB.cmap hS) he' (hg.cmap hS)
    | _, _, _, _, _, _, .nil hA => .nil (hA.cmap hS)
    | _, _, _, _, _, _, .cons hh ht => .cons (hh.cmap hS) (ht.cmap hS)
    | _, _, _, _, _, _, .listRec hA hC hz hc hxs => by
        rw [Ty.tsubst1_cmap]
        have hz' := hz.cmap hS; rw [Ty.tsubst1_cmap] at hz'
        have hc' := hc.cmap hS
        simp only [Ctx.cmap, Ty.cmap, ← Ty.tren_cmap_comm, ← Ty.tsubst_cmap_comm,
          TSub.cmap_listStep] at hc'
        exact .listRec (hA.cmap hS) (hC.cmap hS) hz' hc' (hxs.cmap hS)
    | _, _, _, _, _, _, .cList ha => .cList (ha.cmap hS)
    | _, _, _, _, _, _, .base hΓ => .base (hΓ.cmap hS)
    | _, _, _, _, _, _, .loop r hΓ => .loop r (hΓ.cmap hS)
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx => by
        rw [Ty.tsubst1_cmap]
        have hb' := hb.cmap hS; rw [Ty.tsubst1_cmap] at hb'
        have hl' := hl.cmap hS; rw [Ctx.dshift_cmap, Ty.tsubst1_cmap, Ty.dshift_cmap] at hl'
        have hl0' := hl0.cmap hS; rw [Tm.dsubst1_cmap, Ty.tsubst1_cmap] at hl0'
        have hl1' := hl1.cmap hS; rw [Tm.dsubst1_cmap, Ty.tsubst1_cmap] at hl1'
        exact .s1Rec (hC.cmap hS) hb' hl' hl0' hl1' (hx.cmap hS)
    | _, _, _, _, _, _, .cS1 l hΓ => .cS1 l (hΓ.cmap hS)
    | _, _, _, _, _, _, .north hA => .north (hA.cmap hS)
    | _, _, _, _, _, _, .south hA => .south (hA.cmap hS)
    | _, _, _, _, _, _, .merid r ha => .merid r (ha.cmap hS)
    | _, _, _, _, _, _, .suspRec hA hC hn hs hm hm0 hm1 hx => by
        rw [Ty.tsubst1_cmap]
        have hn' := hn.cmap hS; rw [Ty.tsubst1_cmap] at hn'
        have hs' := hs.cmap hS; rw [Ty.tsubst1_cmap] at hs'
        have hm' := hm.cmap hS
        simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.dshift_cmap, ← Ty.tsubst_cmap_comm,
          TSub.cmap_suspMerid] at hm'
        have hm0' := hm0.cmap hS; simp only [Tm.dsubst1_cmap, Tm.tshift_cmap, Ty.tshift_cmap, Ty.tsubst1_cmap, Tm.cmap] at hm0'
        have hm1' := hm1.cmap hS; simp only [Tm.dsubst1_cmap, Tm.tshift_cmap, Ty.tshift_cmap, Ty.tsubst1_cmap, Tm.cmap] at hm1'
        exact .suspRec (hA.cmap hS) (hC.cmap hS) hn' hs' hm' hm0' hm1' (hx.cmap hS)
    | _, _, _, _, _, _, .coeSusp hA hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        exact .coeSusp hA' hb'
    | _, _, _, _, _, _, .cSusp ha => .cSusp (ha.cmap hS)
    | _, _, _, _, _, _, .inTrunc ha => .inTrunc (ha.cmap hS)
    | _, _, _, _, _, _, .squash r hx hy => .squash r (hx.cmap hS) (hy.cmap hS)
    | _, _, _, _, _, _, .truncRec hA hC hf hsq hx => by
        rw [Ty.tsubst1_cmap]
        have hf' := hf.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inTruncSub] at hf'
        have hsq' := hsq.cmap hS; rw [truncSqTy_cmap] at hsq'
        exact .truncRec (hA.cmap hS) (hC.cmap hS) hf' hsq' (hx.cmap hS)
    | _, _, _, _, _, _, .coeTrunc hA hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        exact .coeTrunc hA' hb'
    | _, _, _, _, _, _, .cTrunc ha => .cTrunc (ha.cmap hS)
    | _, _, _, _, _, _, .idIn hA h0 h1 hp hc => by
        have hp' := hp.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hp'
        have hc' := hc.cmap hS; simp only [Ctx.dshift_cmap, Tm.cmap, Tm.dshift_cmap, Ty.dshift_cmap] at hc'
        exact .idIn (hA.cmap hS) (h0.cmap hS) (h1.cmap hS) hp' hc'
    | _, _, _, _, _, _, .idRec hA h0 hC hd he => by
        rw [Ty.tsubst2_cmap]
        have hC' := hC.cmap hS; simp only [Ctx.cmap, Ty.cmap, Ty.tshift_cmap, Tm.tshift_cmap, Tm.cmap] at hC'
        have hd' := hd.cmap hS; rw [Ty.tsubst2_cmap, Tm.reflId_cmap] at hd'
        exact .idRec (hA.cmap hS) (h0.cmap hS) hC' hd' (he.cmap hS)
    | _, _, _, _, _, _, .coeId hA h0 h1 hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have h0' := h0.cmap hS; rw [Ctx.dshift_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ctx.dshift_cmap] at h1'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap] at hb'
        exact .coeId hA' h0' h1' hb'
    | _, _, _, _, _, _, .cId ha h0 h1 => .cId (ha.cmap hS) (h0.cmap hS) (h1.cmap hS)
    | _, _, _, _, _, _, .quotIn hA hR ha => by
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        exact .quotIn (hA.cmap hS) hR' (ha.cmap hS)
    | _, _, _, _, _, _, .quotEq r hA hR h0 h1 hrel => by
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        have hrel' := hrel.cmap hS; rw [Ty.tsubst2_cmap] at hrel'
        exact .quotEq r (hA.cmap hS) hR' (h0.cmap hS) (h1.cmap hS) hrel'
    | _, _, _, _, _, _, .quotTrunc r s hx hy hp hq => by
        have hp' := hp.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hp'
        have hq' := hq.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hq'
        exact .quotTrunc r s (hx.cmap hS) (hy.cmap hS) hp' hq'
    | _, _, _, _, _, _, .quotRec hA hR hC hf heq htr hx => by
        rw [Ty.tsubst1_cmap]
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        have hf' := hf.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_quotInSub] at hf'
        have heq' := heq.cmap hS; rw [quotEqTy_cmap] at heq'
        have htr' := htr.cmap hS; rw [quotSetTy_cmap] at htr'
        exact .quotRec (hA.cmap hS) hR' (hC.cmap hS) hf' heq' htr' (hx.cmap hS)
    | _, _, _, _, _, _, .coeQuot hA hR hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.tshift_cmap] at hR'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        exact .coeQuot hA' hR' hb'
    | _, _, _, _, _, _, .cQuot ha hr => by
        have hr' := hr.cmap hS; simp only [Ctx.cmap, Ty.cmap, Ty.tshift_cmap] at hr'
        exact .cQuot (ha.cmap hS) hr'
    | _, _, _, _, _, _, .inlP hA hB hC hf hg ha => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .inlP (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg' (ha.cmap hS)
    | _, _, _, _, _, _, .inrP hA hB hC hf hg hb => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .inrP (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg' (hb.cmap hS)
    | _, _, _, _, _, _, .glueP r hA hB hC hf hg hc => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .glueP r (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg' (hc.cmap hS)
    | _, _, _, _, _, _, .pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hx => by
        rw [Ty.tsubst1_cmap]
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        have hfl' := hfl.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inlPSub] at hfl'
        have hfr' := hfr.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inrPSub] at hfr'
        have hfg' := hfg.cmap hS
        simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.dshift_cmap] at hfg'
        rw [← Ty.tsubst_cmap_comm, TSub.cmap_gluePSub, Ty.dshift_cmap] at hfg'
        have hfg0' := hfg0.cmap hS
        rw [Tm.dsubst1_cmap, ← Tm.tsubst_cmap_comm, TSub.cmap_appVarSub,
          ← Ty.tsubst_cmap_comm, TSub.cmap_appVarSub, ← Ty.tsubst_cmap_comm, TSub.cmap_inlPSub] at hfg0'
        have hfg1' := hfg1.cmap hS
        rw [Tm.dsubst1_cmap, ← Tm.tsubst_cmap_comm, TSub.cmap_appVarSub,
          ← Ty.tsubst_cmap_comm, TSub.cmap_appVarSub, ← Ty.tsubst_cmap_comm, TSub.cmap_inrPSub] at hfg1'
        exact .pushoutRec (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg'
          (hM.cmap hS) hfl' hfr' hfg' hfg0' hfg1' (hx.cmap hS)
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hB' := hB.cmap hS; rw [Ctx.dshift_cmap] at hB'
        have hC' := hC.cmap hS; rw [Ctx.dshift_cmap] at hC'
        have hf' := hf.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hg'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap] at hb'
        exact .coePushout hA' hB' hC' hf' hg' hb'
    | _, _, _, _, _, _, .cPushout ha hb hc hf hg => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .cPushout (ha.cmap hS) (hb.cmap hS) (hc.cmap hS) hf' hg'
    | _, _, _, _, _, _, .conv ht hAB => .conv (ht.cmap hS) (hAB.cmap hS)

  theorem TyEq.cmap {S T : Sig} {f : DeclId → DeclId} (hS : SigMaps f S T) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n},
        TyEq S Φ Γ A B → TyEq T Φ (Γ.cmap f) (A.cmap f) (B.cmap f)
    | _, _, _, _, _, _, .refl hA => .refl (hA.cmap hS)
    | _, _, _, _, _, _, .sym h' => .sym (h'.cmap hS)
    | _, _, _, _, _, _, .trans h1 h2 => .trans (h1.cmap hS) (h2.cmap hS)
    | _, _, _, _, _, _, .absurd hbot hA hB => .absurd hbot (hA.cmap hS) (hB.cmap hS)
    | _, _, _, _, _, _, .split hcov hA hB h1 h2 =>
        .split hcov (hA.cmap hS) (hB.cmap hS) (h1.cmap hS) (h2.cmap hS)
    | _, _, _, _, _, _, .sum hA hB => .sum (hA.cmap hS) (hB.cmap hS)
    | _, _, _, _, _, _, .pi hAwf hA hB => .pi (hAwf.cmap hS) (hA.cmap hS) (hB.cmap hS)
    | _, _, _, _, _, _, .sigma hAwf hA hB => .sigma (hAwf.cmap hS) (hA.cmap hS) (hB.cmap hS)
    | _, _, _, _, _, _, .pathP hA h0 h1 => by
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have h0' := h0.cmap hS; rw [Ty.dsubst1_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ty.dsubst1_cmap] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, _, .u_cong hΓ hEq => .u_cong (hΓ.cmap hS) hEq
    | _, _, _, _, _, _, .el_cong ha => .el_cong (ha.cmap hS)
    | _, _, _, _, _, _, .el_cEmpty l hΓ => .el_cEmpty l (hΓ.cmap hS)
    | _, _, _, _, _, _, .el_cUnit l hΓ => .el_cUnit l (hΓ.cmap hS)
    | _, _, _, _, _, _, .el_cBool l hΓ => .el_cBool l (hΓ.cmap hS)
    | _, _, _, _, _, _, .el_cNat l hΓ => .el_cNat l (hΓ.cmap hS)
    | _, _, _, _, _, _, .el_cU hjl hΓ => .el_cU hjl (hΓ.cmap hS)
    | _, _, _, _, _, _, .el_cSum ha hb => .el_cSum (ha.cmap hS) (hb.cmap hS)
    | _, _, _, _, _, _, .el_cPi ha hb => .el_cPi (ha.cmap hS) (hb.cmap hS)
    | _, _, _, _, _, _, .el_cSigma ha hb => .el_cSigma (ha.cmap hS) (hb.cmap hS)
    | _, _, _, _, _, _, .el_cPathP ha h0 h1 => by
        have ha' := ha.cmap hS; rw [Ctx.dshift_cmap] at ha'
        have h0' := h0.cmap hS; simp only [Ty.cmap, Tm.dsubst1_cmap] at h0'
        have h1' := h1.cmap hS; simp only [Ty.cmap, Tm.dsubst1_cmap] at h1'
        exact .el_cPathP ha' h0' h1'
    | _, _, _, _, _, _, .el_cGlue ht hb he => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .el_cGlue (ht.cmap hS) (hb.cmap hS) he'
    | _, _, _, _, _, _, .el_lift ha => .el_lift (ha.cmap hS)
    | _, _, _, _, _, _, .glue_face hφ hT hB he => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .glue_face hφ (hT.cmap hS) (hB.cmap hS) he'
    | _, _, _, _, _, _, .glue_cong hφ hT hB he => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .glue_cong hφ (hT.cmap hS) (hB.cmap hS) he'
    | _, _, _, _, _, _, .sum_inj_l h => .sum_inj_l (h.cmap hS)
    | _, _, _, _, _, _, .sum_inj_r h => .sum_inj_r (h.cmap hS)
    | _, _, _, _, _, _, .pi_inj_dom h => .pi_inj_dom (h.cmap hS)
    | _, _, _, _, _, _, .pi_inj_cod h ha => by
        rw [Ty.tsubst1_cmap, Ty.tsubst1_cmap]
        exact .pi_inj_cod (h.cmap hS) (ha.cmap hS)
    | _, _, _, _, _, _, .sigma_inj_dom h => .sigma_inj_dom (h.cmap hS)
    | _, _, _, _, _, _, .sigma_inj_cod h ha => by
        rw [Ty.tsubst1_cmap, Ty.tsubst1_cmap]
        exact .sigma_inj_cod (h.cmap hS) (ha.cmap hS)
    | _, _, _, _, _, _, .pathP_inj_ty r h => by
        rw [Ty.dsubst1_cmap, Ty.dsubst1_cmap]
        exact .pathP_inj_ty r (h.cmap hS)
    | _, _, _, _, _, _, .u_pred_inj h => .u_pred_inj (h.cmap hS)
    | _, _, _, _, _, _, .u_succ_cong h => .u_succ_cong (h.cmap hS)
    | _, _, _, _, _, _, .u_lmax_cong h1 h2 => .u_lmax_cong (h1.cmap hS) (h2.cmap hS)
    | _, _, _, _, _, _, .list h => .list (h.cmap hS)
    | _, _, _, _, _, _, .el_cList ha => .el_cList (ha.cmap hS)
    | _, _, _, _, _, _, .list_inj h => .list_inj (h.cmap hS)
    | _, _, _, _, _, _, .el_cS1 l hΓ => .el_cS1 l (hΓ.cmap hS)
    | _, _, _, _, _, _, .susp h => .susp (h.cmap hS)
    | _, _, _, _, _, _, .el_cSusp ha => .el_cSusp (ha.cmap hS)
    | _, _, _, _, _, _, .susp_inj h => .susp_inj (h.cmap hS)
    | _, _, _, _, _, _, .trunc h => .trunc (h.cmap hS)
    | _, _, _, _, _, _, .el_cTrunc ha => .el_cTrunc (ha.cmap hS)
    | _, _, _, _, _, _, .trunc_inj h => .trunc_inj (h.cmap hS)
    | _, _, _, _, _, _, .id hA h0 h1 => .id (hA.cmap hS) (h0.cmap hS) (h1.cmap hS)
    | _, _, _, _, _, _, .el_cId ha h0 h1 => .el_cId (ha.cmap hS) (h0.cmap hS) (h1.cmap hS)
    | _, _, _, _, _, _, .id_inj_ty h => .id_inj_ty (h.cmap hS)
    | _, _, _, _, _, _, .quot hAwf hA hR => by
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        exact .quot (hAwf.cmap hS) (hA.cmap hS) hR'
    | _, _, _, _, _, _, .el_cQuot ha hr => by
        have hr' := hr.cmap hS; simp only [Ctx.cmap, Ty.cmap, Ty.tshift_cmap] at hr'
        exact .el_cQuot (ha.cmap hS) hr'
    | _, _, _, _, _, _, .quot_inj_A h => .quot_inj_A (h.cmap hS)
    | _, _, _, _, _, _, .quot_inj_R h h0 h1 => by
        rw [Ty.tsubst2_cmap, Ty.tsubst2_cmap]
        exact .quot_inj_R (h.cmap hS) (h0.cmap hS) (h1.cmap hS)
    | _, _, _, _, _, _, .pushout hA hB hC hf hg => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .pushout (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg'
    | _, _, _, _, _, _, .el_cPushout ha hb hc hf hg => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .el_cPushout (ha.cmap hS) (hb.cmap hS) (hc.cmap hS) hf' hg'
    | _, _, _, _, _, _, .pushout_inj_A h => .pushout_inj_A (h.cmap hS)
    | _, _, _, _, _, _, .pushout_inj_B h => .pushout_inj_B (h.cmap hS)
    | _, _, _, _, _, _, .pushout_inj_C h => .pushout_inj_C (h.cmap hS)

  theorem TmEq.cmap {S T : Sig} {f : DeclId → DeclId} (hS : SigMaps f S T) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
        TmEq S Φ Γ t u A → TmEq T Φ (Γ.cmap f) (t.cmap f) (u.cmap f) (A.cmap f)
    | _, _, _, _, _, _, _, .refl ht => .refl (ht.cmap hS)
    | _, _, _, _, _, _, _, .sym h' => .sym (h'.cmap hS)
    | _, _, _, _, _, _, _, .trans h1 h2 => .trans (h1.cmap hS) (h2.cmap hS)
    | _, _, _, _, _, _, _, .conv h' hAB => .conv (h'.cmap hS) (hAB.cmap hS)
    | _, _, _, _, _, _, _, .absurd hbot ht hu => .absurd hbot (ht.cmap hS) (hu.cmap hS)
    | _, _, _, _, _, _, _, .split hcov ht hu h1 h2 =>
        .split hcov (ht.cmap hS) (hu.cmap hS) (h1.cmap hS) (h2.cmap hS)
    | _, _, _, _, _, _, _, .const_delta hΓ hc hlen => by
        rw [Tm.closedShift_cmap, ← Tm.lsubst_cmap, Ty.closedShift_cmap, ← Ty.lsubst_cmap]
        exact .const_delta (hΓ.cmap hS) (hS.delta hc) hlen
    | _, _, _, _, _, _, _, .const_cong hΓ hc hlen hEq => by
        obtain ⟨d, h1, h2, h3, _⟩ := hS _ _ hc
        rw [Ty.closedShift_cmap, ← Ty.lsubst_cmap, ← h2]; exact .const_cong (hΓ.cmap hS) h1 (hlen.trans h3.symm) hEq
    | _, _, _, _, _, _, _, .ann_beta hA ht => .ann_beta (hA.cmap hS) (ht.cmap hS)
    | _, _, _, _, _, _, _, .unit_eta ht hu => .unit_eta (ht.cmap hS) (hu.cmap hS)
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1 => by
        rw [Ty.tsubst1_cmap]
        have h0' := h0.cmap hS; rw [Ty.tsubst1_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ty.tsubst1_cmap] at h1'
        exact .boolRec_true (hC.cmap hS) h0' h1'
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1 => by
        rw [Ty.tsubst1_cmap]
        have h0' := h0.cmap hS; rw [Ty.tsubst1_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ty.tsubst1_cmap] at h1'
        exact .boolRec_false (hC.cmap hS) h0' h1'
    | _, _, _, _, _, _, _, .natLit_zero hΓ => .natLit_zero (hΓ.cmap hS)
    | _, _, _, _, _, _, _, .natLit_succ k hΓ => .natLit_succ k (hΓ.cmap hS)
    | _, _, _, _, _, _, _, .natRec_zero hC hz hs => by
        rw [Ty.tsubst1_cmap]
        have hz' := hz.cmap hS; rw [Ty.tsubst1_cmap] at hz'
        have hs' := hs.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_natStep] at hs'
        exact .natRec_zero (hC.cmap hS) hz' hs'
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht => by
        rw [Tm.tsubst2_cmap, Ty.tsubst1_cmap]
        have hz' := hz.cmap hS; rw [Ty.tsubst1_cmap] at hz'
        have hs' := hs.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_natStep] at hs'
        exact .natRec_succ (hC.cmap hS) hz' hs' (ht.cmap hS)
    | _, _, _, _, _, _, _, .sumRec_inl hA hB hC hu hv ha => by
        rw [Tm.tsubst1_cmap, Ty.tsubst1_cmap]
        have hu' := hu.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inlSub] at hu'
        have hv' := hv.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inrSub] at hv'
        exact .sumRec_inl (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hu' hv' (ha.cmap hS)
    | _, _, _, _, _, _, _, .sumRec_inr hA hB hC hu hv hb => by
        rw [Tm.tsubst1_cmap, Ty.tsubst1_cmap]
        have hu' := hu.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inlSub] at hu'
        have hv' := hv.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inrSub] at hv'
        exact .sumRec_inr (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hu' hv' (hb.cmap hS)
    | _, _, _, _, _, _, _, .pi_beta hA ht hu => by
        rw [Tm.tsubst1_cmap, Ty.tsubst1_cmap]
        exact .pi_beta (hA.cmap hS) (ht.cmap hS) (hu.cmap hS)
    | _, _, _, _, _, _, _, .pi_eta hA hf hg h' => by
        have h'' := h'.cmap hS; simp only [Tm.cmap, Tm.tshift_cmap] at h''
        exact .pi_eta (hA.cmap hS) (hf.cmap hS) (hg.cmap hS) h''
    | _, _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu => by
        have hu' := hu.cmap hS; rw [Ty.tsubst1_cmap] at hu'
        exact .sigma_fst_beta (hA.cmap hS) (hB.cmap hS) (ht.cmap hS) hu'
    | _, _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu => by
        rw [Ty.tsubst1_cmap]
        have hu' := hu.cmap hS; rw [Ty.tsubst1_cmap] at hu'
        exact .sigma_snd_beta (hA.cmap hS) (hB.cmap hS) (ht.cmap hS) hu'
    | _, _, _, _, _, _, _, .sigma_eta hp hq hfst hsnd => by
        have hsnd' := hsnd.cmap hS; rw [Ty.tsubst1_cmap] at hsnd'
        exact .sigma_eta (hp.cmap hS) (hq.cmap hS) (hfst.cmap hS) hsnd'
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 h1 => by
        rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have h0' := h0.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at h0'
        have h1' := h1.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at h1'
        exact .papp_plam r hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_zero hp => by
        rw [Ty.dsubst1_cmap]; exact .papp_zero (hp.cmap hS)
    | _, _, _, _, _, _, _, .papp_one hp => by
        rw [Ty.dsubst1_cmap]; exact .papp_one (hp.cmap hS)
    | _, _, _, _, _, _, _, .pathP_eta hp hq h' => by
        have h'' := h'.cmap hS; simp only [Ctx.dshift_cmap, Tm.cmap, Tm.dshift_cmap] at h''
        exact .pathP_eta (hp.cmap hS) (hq.cmap hS) h''
    | _, _, _, _, _, _, _, .split_l hφ hA ht hu hov =>
        .split_l hφ (hA.cmap hS) (ht.cmap hS) (hu.cmap hS) (hov.cmap hS)
    | _, _, _, _, _, _, _, .split_r hψ hA ht hu hov =>
        .split_r hψ (hA.cmap hS) (ht.cmap hS) (hu.cmap hS) (hov.cmap hS)
    | _, _, _, _, _, _, _, .com_refl hrr' hA ht hb hcap => by
        rw [Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hb' := hb.cmap hS; rw [Ty.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at hcap'
        exact .com_refl hrr' hA' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hcap => by
        rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hb' := hb.cmap hS; rw [Ty.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at hcap'
        exact .com_face hφ hA' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_fhcom hd hA ht hb hcap => by
        simp only [Tm.cmap, Ty.dshift_cmap]
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at ht'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        exact .com_fhcom (by rw [Ty.isDiscreteHead_cmap]; exact hd) (hA.cmap hS) ht' (hb.cmap hS) hcap'
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hcap => by
        rw [comPiReduct_cmap]
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hB' := hB.cmap hS; simp only [Ctx.cmap, Ctx.dshift_cmap] at hB'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        exact .com_pi hA' hB' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hcap => by
        rw [comSigmaReduct_cmap]
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hB' := hB.cmap hS; simp only [Ctx.cmap, Ctx.dshift_cmap] at hB'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        exact .com_sigma hA' hB' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hcap => by
        rw [comPathPReduct_cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap, Ctx.dshift_cmap] at hA'
        have ha0' := ha0.cmap hS; rw [Ctx.dshift_cmap, Ty.dsubst1_cmap] at ha0'
        have ha1' := ha1.cmap hS; rw [Ctx.dshift_cmap, Ty.dsubst1_cmap] at ha1'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hb' := hb.cmap hS; rw [Ty.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at hcap'
        exact .com_pathP hA' ha0' ha1' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0 => by
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hB' := hB.cmap hS; rw [Ctx.dshift_cmap] at hB'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have ht0' := ht0.cmap hS; rw [Ctx.dshift_cmap] at ht0'
        have hteq' := hteq.cmap hS; rw [Ctx.dshift_cmap] at hteq'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        have hb0' := hb0.cmap hS; rw [Ty.dsubst1_cmap] at hb0'
        have hbeq' := hbeq.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hbeq'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        have hcap0' := hcap0.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at hcap0'
        exact .com_sum_inl hA' hB' ht' ht0' hteq' hb' hb0' hbeq' hcap' hcap0'
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0 => by
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hB' := hB.cmap hS; rw [Ctx.dshift_cmap] at hB'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have ht0' := ht0.cmap hS; rw [Ctx.dshift_cmap] at ht0'
        have hteq' := hteq.cmap hS; rw [Ctx.dshift_cmap] at hteq'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        have hb0' := hb0.cmap hS; rw [Ty.dsubst1_cmap] at hb0'
        have hbeq' := hbeq.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hbeq'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        have hcap0' := hcap0.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at hcap0'
        exact .com_sum_inr hA' hB' ht' ht0' hteq' hb' hb0' hbeq' hcap' hcap0'
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hcap => by
        rw [Ty.dsubst1_cmap, comGlueReduct_cmap]
        have hT' := hT.cmap hS; rw [Ctx.dshift_cmap] at hT'
        have hB' := hB.cmap hS; rw [Ctx.dshift_cmap] at hB'
        have he' := he.cmap hS; rw [Ctx.dshift_cmap, equivTy_cmap] at he'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hb' := hb.cmap hS; rw [Ty.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at hcap'
        exact .com_glue hT' hB' he' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_u hΓ ht hb hcap => by
        rw [comUReduct_cmap]
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        exact .com_u (hΓ.cmap hS) ht' (hb.cmap hS) hcap'
    | _, _, _, _, _, _, _, .lift_cEmpty l hΓ => .lift_cEmpty l (hΓ.cmap hS)
    | _, _, _, _, _, _, _, .lift_cUnit l hΓ => .lift_cUnit l (hΓ.cmap hS)
    | _, _, _, _, _, _, _, .lift_cBool l hΓ => .lift_cBool l (hΓ.cmap hS)
    | _, _, _, _, _, _, _, .lift_cNat l hΓ => .lift_cNat l (hΓ.cmap hS)
    | _, _, _, _, _, _, _, .lift_cU hjl hΓ => .lift_cU hjl (hΓ.cmap hS)
    | _, _, _, _, _, _, _, .lift_cSum ha hb => .lift_cSum (ha.cmap hS) (hb.cmap hS)
    | _, _, _, _, _, _, _, .lift_cPi ha hb => .lift_cPi (ha.cmap hS) (hb.cmap hS)
    | _, _, _, _, _, _, _, .lift_cSigma ha hb => .lift_cSigma (ha.cmap hS) (hb.cmap hS)
    | _, _, _, _, _, _, _, .lift_cPathP ha h0 h1 => by
        have ha' := ha.cmap hS; rw [Ctx.dshift_cmap] at ha'
        have h0' := h0.cmap hS; simp only [Ty.cmap, Tm.dsubst1_cmap] at h0'
        have h1' := h1.cmap hS; simp only [Ty.cmap, Tm.dsubst1_cmap] at h1'
        exact .lift_cPathP ha' h0' h1'
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .lift_cGlue (ht.cmap hS) (hb.cmap hS) he'
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb he => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .cGlue_face hφ (ht.cmap hS) (hb.cmap hS) he'
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht ha hbd => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .glueTm_face hφ (hT.cmap hS) (hB.cmap hS) he' (ht.cmap hS) (ha.cmap hS) (hbd.cmap hS)
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .unglue_face hφ (hT.cmap hS) (hB.cmap hS) he' (hg.cmap hS)
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hbd => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .unglue_beta (hT.cmap hS) (hB.cmap hS) he' (ht.cmap hS) (ha.cmap hS) (hbd.cmap hS)
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 hface hung => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .glue_eta (hT.cmap hS) (hB.cmap hS) he' (hg1.cmap hS) (hg2.cmap hS) (hface.cmap hS) (hung.cmap hS)
    | _, _, _, _, _, _, _, .fhcom_refl hd hrr' hA ht hb hcap => by
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at ht'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        exact .fhcom_refl (by rw [Ty.hasFhcom_cmap]; exact hd) hrr' (hA.cmap hS) ht' (hb.cmap hS) hcap'
    | _, _, _, _, _, _, _, .fhcom_face hd hφ hA ht hb hcap => by
        rw [Tm.dsubst1_cmap]
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at ht'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        exact .fhcom_face (by rw [Ty.hasFhcom_cmap]; exact hd) hφ (hA.cmap hS) ht' (hb.cmap hS) hcap'
    | _, _, _, _, _, _, _, .fhcom_true ht hb hteq hbeq => by
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hteq' := hteq.cmap hS; rw [Ctx.dshift_cmap] at hteq'
        exact .fhcom_true ht' (hb.cmap hS) hteq' (hbeq.cmap hS)
    | _, _, _, _, _, _, _, .fhcom_false ht hb hteq hbeq => by
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hteq' := hteq.cmap hS; rw [Ctx.dshift_cmap] at hteq'
        exact .fhcom_false ht' (hb.cmap hS) hteq' (hbeq.cmap hS)
    | _, _, _, _, _, _, _, .fhcom_zero ht hb hteq hbeq => by
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hteq' := hteq.cmap hS; rw [Ctx.dshift_cmap] at hteq'
        exact .fhcom_zero ht' (hb.cmap hS) hteq' (hbeq.cmap hS)
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 hteq hb hb0 hbeq hcap hcap0 => by
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have ht0' := ht0.cmap hS; rw [Ctx.dshift_cmap] at ht0'
        have hteq' := hteq.cmap hS; rw [Ctx.dshift_cmap] at hteq'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        have hcap0' := hcap0.cmap hS; rw [Tm.dsubst1_cmap] at hcap0'
        exact .fhcom_succ ht' ht0' hteq' (hb.cmap hS) (hb0.cmap hS) (hbeq.cmap hS) hcap' hcap0'
    | _, _, _, _, _, _, _, .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0 => by
        simp only [Tm.cmap, Ty.dshift_cmap]
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at ht'
        have ht0' := ht0.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at ht0'
        have hteq' := hteq.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at hteq'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        have hcap0' := hcap0.cmap hS; rw [Tm.dsubst1_cmap] at hcap0'
        exact .fhcom_inl (hA.cmap hS) (hB.cmap hS) ht' ht0' hteq' (hb.cmap hS) (hb0.cmap hS) (hbeq.cmap hS) hcap' hcap0'
    | _, _, _, _, _, _, _, .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0 => by
        simp only [Tm.cmap, Ty.dshift_cmap]
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at ht'
        have ht0' := ht0.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at ht0'
        have hteq' := hteq.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at hteq'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        have hcap0' := hcap0.cmap hS; rw [Tm.dsubst1_cmap] at hcap0'
        exact .fhcom_inr (hA.cmap hS) (hB.cmap hS) ht' ht0' hteq' (hb.cmap hS) (hb0.cmap hS) (hbeq.cmap hS) hcap' hcap0'
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht => by
        rw [Ty.tsubst1_cmap]; exact .emptyRec_cong (hC.cmap hS) (ht.cmap hS)
    | _, _, _, _, _, _, _, .boolRec_cong hC ht h0 h1 => by
        rw [Ty.tsubst1_cmap]
        have h0' := h0.cmap hS; rw [Ty.tsubst1_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ty.tsubst1_cmap] at h1'
        exact .boolRec_cong (hC.cmap hS) (ht.cmap hS) h0' h1'
    | _, _, _, _, _, _, _, .succ_cong ht => .succ_cong (ht.cmap hS)
    | _, _, _, _, _, _, _, .natRec_cong hCwf hC hz hs ht => by
        rw [Ty.tsubst1_cmap]
        have hz' := hz.cmap hS; rw [Ty.tsubst1_cmap] at hz'
        have hs' := hs.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_natStep] at hs'
        exact .natRec_cong (hCwf.cmap hS) (hC.cmap hS) hz' hs' (ht.cmap hS)
    | _, _, _, _, _, _, _, .inl_cong hA hB ht => .inl_cong (hA.cmap hS) (hB.cmap hS) (ht.cmap hS)
    | _, _, _, _, _, _, _, .inr_cong hA hB hu => .inr_cong (hA.cmap hS) (hB.cmap hS) (hu.cmap hS)
    | _, _, _, _, _, _, _, .sumRec_cong hA hB hC hu hv ht => by
        rw [Ty.tsubst1_cmap]
        have hu' := hu.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inlSub] at hu'
        have hv' := hv.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inrSub] at hv'
        exact .sumRec_cong (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hu' hv' (ht.cmap hS)
    | _, _, _, _, _, _, _, .lam_cong hAwf hA ht => .lam_cong (hAwf.cmap hS) (hA.cmap hS) (ht.cmap hS)
    | _, _, _, _, _, _, _, .app_cong hf hu => by
        rw [Ty.tsubst1_cmap]; exact .app_cong (hf.cmap hS) (hu.cmap hS)
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu => by
        have hu' := hu.cmap hS; rw [Ty.tsubst1_cmap] at hu'
        exact .pair_cong (hA.cmap hS) (hB.cmap hS) (ht.cmap hS) hu'
    | _, _, _, _, _, _, _, .fst_cong hp => .fst_cong (hp.cmap hS)
    | _, _, _, _, _, _, _, .snd_cong hp => by
        rw [Ty.tsubst1_cmap]; exact .snd_cong (hp.cmap hS)
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1 => by
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have h0' := h0.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at h0'
        have h1' := h1.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at h1'
        exact .plam_cong hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_cong hp hrr' => by
        rw [Ty.dsubst1_cmap]; exact .papp_cong (hp.cmap hS) hrr'
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov =>
        .split_cong hcov (hA.cmap hS) hφ hψ (ht.cmap hS) (hu.cmap hS) (hov.cmap hS)
    | _, _, _, _, _, _, _, .com_cong hA hr hr' hφ ht hb hcap => by
        rw [Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hb' := hb.cmap hS; rw [Ty.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at hcap'
        exact .com_cong hA' hr hr' hφ ht' hb' hcap'
    | _, _, _, _, _, _, _, .fhcom_cong hd1 hd2 hA hr hr' hφ ht hb hcap => by
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at ht'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        exact .fhcom_cong (by rw [Ty.hasFhcom_cmap]; exact hd1) (by rw [Ty.hasFhcom_cmap]; exact hd2)
          (hA.cmap hS) hr hr' hφ ht' (hb.cmap hS) hcap'
    | _, _, _, _, _, _, _, .ann_cong hA ht => .ann_cong (hA.cmap hS) (ht.cmap hS)
    | _, _, _, _, _, _, _, .cEmpty_cong hΓ hEq => .cEmpty_cong (hΓ.cmap hS) hEq
    | _, _, _, _, _, _, _, .cUnit_cong hΓ hEq => .cUnit_cong (hΓ.cmap hS) hEq
    | _, _, _, _, _, _, _, .cBool_cong hΓ hEq => .cBool_cong (hΓ.cmap hS) hEq
    | _, _, _, _, _, _, _, .cNat_cong hΓ hEq => .cNat_cong (hΓ.cmap hS) hEq
    | _, _, _, _, _, _, _, .cU_cong hΓ hlt hl hj => .cU_cong (hΓ.cmap hS) hlt hl hj
    | _, _, _, _, _, _, _, .cSum_cong ha hb => .cSum_cong (ha.cmap hS) (hb.cmap hS)
    | _, _, _, _, _, _, _, .cPi_cong hawf ha hb => .cPi_cong (hawf.cmap hS) (ha.cmap hS) (hb.cmap hS)
    | _, _, _, _, _, _, _, .cSigma_cong hawf ha hb => .cSigma_cong (hawf.cmap hS) (ha.cmap hS) (hb.cmap hS)
    | _, _, _, _, _, _, _, .cPathP_cong ha h0 h1 => by
        have ha' := ha.cmap hS; rw [Ctx.dshift_cmap] at ha'
        have h0' := h0.cmap hS; simp only [Ty.cmap, Tm.dsubst1_cmap] at h0'
        have h1' := h1.cmap hS; simp only [Ty.cmap, Tm.dsubst1_cmap] at h1'
        exact .cPathP_cong ha' h0' h1'
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .cGlue_cong hφ (ht.cmap hS) (hb.cmap hS) he'
    | _, _, _, _, _, _, _, .lift_cong ha => .lift_cong (ha.cmap hS)
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hbd => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .glueTm_cong hφ (hT.cmap hS) (hB.cmap hS) he' (ht.cmap hS) (ha.cmap hS) (hbd.cmap hS)
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg => by
        have he' := he.cmap hS; rw [equivTy_cmap] at he'
        exact .unglue_cong hφ (hT.cmap hS) (hB.cmap hS) he' (hg.cmap hS)
    | _, _, _, _, _, _, _, .listRec_nil hA hC hz hc => by
        rw [Ty.tsubst1_cmap]
        have hz' := hz.cmap hS; rw [Ty.tsubst1_cmap] at hz'
        have hc' := hc.cmap hS
        simp only [Ctx.cmap, Ty.cmap, ← Ty.tren_cmap_comm, ← Ty.tsubst_cmap_comm,
          TSub.cmap_listStep] at hc'
        exact .listRec_nil (hA.cmap hS) (hC.cmap hS) hz' hc'
    | _, _, _, _, _, _, _, .listRec_cons hA hC hz hc hh ht => by
        rw [Tm.tsubst3_cmap, Ty.tsubst1_cmap]
        have hz' := hz.cmap hS; rw [Ty.tsubst1_cmap] at hz'
        have hc' := hc.cmap hS
        simp only [Ctx.cmap, Ty.cmap, ← Ty.tren_cmap_comm, ← Ty.tsubst_cmap_comm,
          TSub.cmap_listStep] at hc'
        exact .listRec_cons (hA.cmap hS) (hC.cmap hS) hz' hc' (hh.cmap hS) (ht.cmap hS)
    | _, _, _, _, _, _, _, .com_list_nil hA ht hteq hb hbeq => by
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hteq' := hteq.cmap hS; rw [Ctx.dshift_cmap] at hteq'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        have hbeq' := hbeq.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hbeq'
        exact .com_list_nil hA' ht' hteq' hb' hbeq'
    | _, _, _, _, _, _, _, .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt => by
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hth' := hth.cmap hS; rw [Ctx.dshift_cmap] at hth'
        have htt' := htt.cmap hS; rw [Ctx.dshift_cmap] at htt'
        have hteq' := hteq.cmap hS; rw [Ctx.dshift_cmap] at hteq'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        have hbh' := hbh.cmap hS; rw [Ty.dsubst1_cmap] at hbh'
        have hbt' := hbt.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hbt'
        have hbeq' := hbeq.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hbeq'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        have hcaph' := hcaph.cmap hS; rw [Tm.dsubst1_cmap, Ty.dsubst1_cmap] at hcaph'
        have hcapt' := hcapt.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcapt'
        exact .com_list_cons hA' ht' hth' htt' hteq' hb' hbh' hbt' hbeq' hcap' hcaph' hcapt'
    | _, _, _, _, _, _, _, .fhcom_nil hA ht hteq hb hbeq => by
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at ht'
        have hteq' := hteq.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at hteq'
        exact .fhcom_nil (hA.cmap hS) ht' hteq' (hb.cmap hS) (hbeq.cmap hS)
    | _, _, _, _, _, _, _, .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt => by
        simp only [Tm.cmap, Ty.dshift_cmap]
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at ht'
        have hth' := hth.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at hth'
        have htt' := htt.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at htt'
        have hteq' := hteq.cmap hS; rw [Ctx.dshift_cmap, Ty.dshift_cmap] at hteq'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        have hcaph' := hcaph.cmap hS; rw [Tm.dsubst1_cmap] at hcaph'
        have hcapt' := hcapt.cmap hS; rw [Tm.dsubst1_cmap] at hcapt'
        exact .fhcom_cons (hA.cmap hS) ht' hth' htt' hteq' (hb.cmap hS) (hbh.cmap hS) (hbt.cmap hS)
          (hbeq.cmap hS) hcap' hcaph' hcapt'
    | _, _, _, _, _, _, _, .lift_cList ha => .lift_cList (ha.cmap hS)
    | _, _, _, _, _, _, _, .cons_cong hh ht => .cons_cong (hh.cmap hS) (ht.cmap hS)
    | _, _, _, _, _, _, _, .listRec_cong hA hCwf hC hz hc hxs => by
        rw [Ty.tsubst1_cmap]
        have hz' := hz.cmap hS; rw [Ty.tsubst1_cmap] at hz'
        have hc' := hc.cmap hS
        simp only [Ctx.cmap, Ty.cmap, ← Ty.tren_cmap_comm, ← Ty.tsubst_cmap_comm,
          TSub.cmap_listStep] at hc'
        exact .listRec_cong (hA.cmap hS) (hCwf.cmap hS) (hC.cmap hS) hz' hc' (hxs.cmap hS)
    | _, _, _, _, _, _, _, .cList_cong ha => .cList_cong (ha.cmap hS)
    | _, _, _, _, _, _, _, .loop_zero hΓ => .loop_zero (hΓ.cmap hS)
    | _, _, _, _, _, _, _, .loop_one hΓ => .loop_one (hΓ.cmap hS)
    | _, _, _, _, _, _, _, .loop_cong hΓ hrr' => .loop_cong (hΓ.cmap hS) hrr'
    | _, _, _, _, _, _, _, .s1Rec_base hC hb hl hl0 hl1 => by
        rw [Ty.tsubst1_cmap]
        have hb' := hb.cmap hS; rw [Ty.tsubst1_cmap] at hb'
        have hl' := hl.cmap hS; rw [Ctx.dshift_cmap, Ty.tsubst1_cmap, Ty.dshift_cmap] at hl'
        have hl0' := hl0.cmap hS; rw [Tm.dsubst1_cmap, Ty.tsubst1_cmap] at hl0'
        have hl1' := hl1.cmap hS; rw [Tm.dsubst1_cmap, Ty.tsubst1_cmap] at hl1'
        exact .s1Rec_base (hC.cmap hS) hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_loop r hC hb hl hl0 hl1 => by
        rw [Tm.dsubst1_cmap, Ty.tsubst1_cmap]
        have hb' := hb.cmap hS; rw [Ty.tsubst1_cmap] at hb'
        have hl' := hl.cmap hS; rw [Ctx.dshift_cmap, Ty.tsubst1_cmap, Ty.dshift_cmap] at hl'
        have hl0' := hl0.cmap hS; rw [Tm.dsubst1_cmap, Ty.tsubst1_cmap] at hl0'
        have hl1' := hl1.cmap hS; rw [Tm.dsubst1_cmap, Ty.tsubst1_cmap] at hl1'
        exact .s1Rec_loop r (hC.cmap hS) hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_fhcom hC hb hl hl0 hl1 ht ha hcap => by
        rw [s1RecFhcomReduct_cmap, Ty.tsubst1_cmap]
        have hb' := hb.cmap hS; rw [Ty.tsubst1_cmap] at hb'
        have hl' := hl.cmap hS; rw [Ctx.dshift_cmap, Ty.tsubst1_cmap, Ty.dshift_cmap] at hl'
        have hl0' := hl0.cmap hS; rw [Tm.dsubst1_cmap, Ty.tsubst1_cmap] at hl0'
        have hl1' := hl1.cmap hS; rw [Tm.dsubst1_cmap, Ty.tsubst1_cmap] at hl1'
        have ht' := ht.cmap hS; rw [Ctx.dshift_cmap] at ht'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        exact .s1Rec_fhcom (hC.cmap hS) hb' hl' hl0' hl1' ht' (ha.cmap hS) hcap'
    | _, _, _, _, _, _, _, .lift_cS1 l hΓ => .lift_cS1 l (hΓ.cmap hS)
    | _, _, _, _, _, _, _, .cS1_cong hΓ hEq => .cS1_cong (hΓ.cmap hS) hEq
    | _, _, _, _, _, _, _, .s1Rec_cong hCwf hC hb hl hl0 hl1 hx => by
        rw [Ty.tsubst1_cmap]
        have hb' := hb.cmap hS; rw [Ty.tsubst1_cmap] at hb'
        have hl' := hl.cmap hS; rw [Ctx.dshift_cmap, Ty.tsubst1_cmap, Ty.dshift_cmap] at hl'
        have hl0' := hl0.cmap hS; rw [Tm.dsubst1_cmap, Ty.tsubst1_cmap] at hl0'
        have hl1' := hl1.cmap hS; rw [Tm.dsubst1_cmap, Ty.tsubst1_cmap] at hl1'
        exact .s1Rec_cong (hCwf.cmap hS) (hC.cmap hS) hb' hl' hl0' hl1' (hx.cmap hS)
    | _, _, _, _, _, _, _, .merid_zero ha => .merid_zero (ha.cmap hS)
    | _, _, _, _, _, _, _, .merid_one ha => .merid_one (ha.cmap hS)
    | _, _, _, _, _, _, _, .merid_cong ha hrr' => .merid_cong (ha.cmap hS) hrr'
    | _, _, _, _, _, _, _, .suspRec_north hA hC hn hs hm hm0 hm1 => by
        rw [Ty.tsubst1_cmap]
        have hn' := hn.cmap hS; rw [Ty.tsubst1_cmap] at hn'
        have hs' := hs.cmap hS; rw [Ty.tsubst1_cmap] at hs'
        have hm' := hm.cmap hS
        simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.dshift_cmap, ← Ty.tsubst_cmap_comm,
          TSub.cmap_suspMerid] at hm'
        have hm0' := hm0.cmap hS; simp only [Tm.dsubst1_cmap, Tm.tshift_cmap, Ty.tshift_cmap, Ty.tsubst1_cmap, Tm.cmap] at hm0'
        have hm1' := hm1.cmap hS; simp only [Tm.dsubst1_cmap, Tm.tshift_cmap, Ty.tshift_cmap, Ty.tsubst1_cmap, Tm.cmap] at hm1'
        exact .suspRec_north (hA.cmap hS) (hC.cmap hS) hn' hs' hm' hm0' hm1'
    | _, _, _, _, _, _, _, .suspRec_south hA hC hn hs hm hm0 hm1 => by
        rw [Ty.tsubst1_cmap]
        have hn' := hn.cmap hS; rw [Ty.tsubst1_cmap] at hn'
        have hs' := hs.cmap hS; rw [Ty.tsubst1_cmap] at hs'
        have hm' := hm.cmap hS
        simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.dshift_cmap, ← Ty.tsubst_cmap_comm,
          TSub.cmap_suspMerid] at hm'
        have hm0' := hm0.cmap hS; simp only [Tm.dsubst1_cmap, Tm.tshift_cmap, Ty.tshift_cmap, Ty.tsubst1_cmap, Tm.cmap] at hm0'
        have hm1' := hm1.cmap hS; simp only [Tm.dsubst1_cmap, Tm.tshift_cmap, Ty.tshift_cmap, Ty.tsubst1_cmap, Tm.cmap] at hm1'
        exact .suspRec_south (hA.cmap hS) (hC.cmap hS) hn' hs' hm' hm0' hm1'
    | _, _, _, _, _, _, _, .suspRec_merid r hA hC hn hs hm hm0 hm1 ha => by
        rw [Tm.tsubst1_cmap, Tm.dsubst1_cmap, Ty.tsubst1_cmap]
        have hn' := hn.cmap hS; rw [Ty.tsubst1_cmap] at hn'
        have hs' := hs.cmap hS; rw [Ty.tsubst1_cmap] at hs'
        have hm' := hm.cmap hS
        simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.dshift_cmap, ← Ty.tsubst_cmap_comm,
          TSub.cmap_suspMerid] at hm'
        have hm0' := hm0.cmap hS; simp only [Tm.dsubst1_cmap, Tm.tshift_cmap, Ty.tshift_cmap, Ty.tsubst1_cmap, Tm.cmap] at hm0'
        have hm1' := hm1.cmap hS; simp only [Tm.dsubst1_cmap, Tm.tshift_cmap, Ty.tshift_cmap, Ty.tsubst1_cmap, Tm.cmap] at hm1'
        exact .suspRec_merid r (hA.cmap hS) (hC.cmap hS) hn' hs' hm' hm0' hm1' (ha.cmap hS)
    | _, _, _, _, _, _, _, .suspRec_fhcom hA hC hn hs hm hm0 hm1 ht ha hcap => by
        rw [suspRecFhcomReduct_cmap, Ty.tsubst1_cmap]
        have hn' := hn.cmap hS; rw [Ty.tsubst1_cmap] at hn'
        have hs' := hs.cmap hS; rw [Ty.tsubst1_cmap] at hs'
        have hm' := hm.cmap hS
        simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.dshift_cmap, ← Ty.tsubst_cmap_comm,
          TSub.cmap_suspMerid] at hm'
        have hm0' := hm0.cmap hS; simp only [Tm.dsubst1_cmap, Tm.tshift_cmap, Ty.tshift_cmap, Ty.tsubst1_cmap, Tm.cmap] at hm0'
        have hm1' := hm1.cmap hS; simp only [Tm.dsubst1_cmap, Tm.tshift_cmap, Ty.tshift_cmap, Ty.tsubst1_cmap, Tm.cmap] at hm1'
        have ht' := ht.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.dshift_cmap] at ht'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        exact .suspRec_fhcom (hA.cmap hS) (hC.cmap hS) hn' hs' hm' hm0' hm1' ht' (ha.cmap hS) hcap'
    | _, _, _, _, _, _, _, .suspRec_cong hA hCwf hC hn hs hm hm0 hm1 hx => by
        rw [Ty.tsubst1_cmap]
        have hn' := hn.cmap hS; rw [Ty.tsubst1_cmap] at hn'
        have hs' := hs.cmap hS; rw [Ty.tsubst1_cmap] at hs'
        have hm' := hm.cmap hS
        simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.dshift_cmap, ← Ty.tsubst_cmap_comm,
          TSub.cmap_suspMerid] at hm'
        have hm0' := hm0.cmap hS; simp only [Tm.dsubst1_cmap, Tm.tshift_cmap, Ty.tshift_cmap, Ty.tsubst1_cmap, Tm.cmap] at hm0'
        have hm1' := hm1.cmap hS; simp only [Tm.dsubst1_cmap, Tm.tshift_cmap, Ty.tshift_cmap, Ty.tsubst1_cmap, Tm.cmap] at hm1'
        exact .suspRec_cong (hA.cmap hS) (hCwf.cmap hS) (hC.cmap hS) hn' hs' hm' hm0' hm1' (hx.cmap hS)
    | _, _, _, _, _, _, _, .coeSusp_refl hrr' hA hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        exact .coeSusp_refl hrr' hA' hb'
    | _, _, _, _, _, _, _, .coeSusp_north hA => by
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        exact .coeSusp_north hA'
    | _, _, _, _, _, _, _, .coeSusp_south hA => by
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        exact .coeSusp_south hA'
    | _, _, _, _, _, _, _, .coeSusp_merid hA ha => by
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have ha' := ha.cmap hS; rw [Ty.dsubst1_cmap] at ha'
        exact .coeSusp_merid hA' ha'
    | _, _, _, _, _, _, _, .coeSusp_fhcom hA hv hc hcap => by
        rw [coeSuspFhcomReduct_cmap]
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hv' := hv.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.dshift_cmap, Ty.dsubst1_cmap] at hv'
        have hc' := hc.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hc'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        exact .coeSusp_fhcom hA' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeSusp_cong hA hr hr' hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        exact .coeSusp_cong hA' hr hr' hb'
    | _, _, _, _, _, _, _, .com_susp hA hu hb hcap => by
        rw [comSuspReduct_cmap]
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hu' := hu.cmap hS; rw [Ctx.dshift_cmap] at hu'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        exact .com_susp hA' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cSusp ha => .lift_cSusp (ha.cmap hS)
    | _, _, _, _, _, _, _, .cSusp_cong ha => .cSusp_cong (ha.cmap hS)
    | _, _, _, _, _, _, _, .inTrunc_cong ha => .inTrunc_cong (ha.cmap hS)
    | _, _, _, _, _, _, _, .squash_zero hx hy => .squash_zero (hx.cmap hS) (hy.cmap hS)
    | _, _, _, _, _, _, _, .squash_one hx hy => .squash_one (hx.cmap hS) (hy.cmap hS)
    | _, _, _, _, _, _, _, .squash_cong hx hy hrr' => .squash_cong (hx.cmap hS) (hy.cmap hS) hrr'
    | _, _, _, _, _, _, _, .truncRec_inTrunc hA hC hf hsq ha => by
        rw [Tm.tsubst1_cmap, Ty.tsubst1_cmap]
        have hf' := hf.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inTruncSub] at hf'
        have hsq' := hsq.cmap hS; rw [truncSqTy_cmap] at hsq'
        exact .truncRec_inTrunc (hA.cmap hS) (hC.cmap hS) hf' hsq' (ha.cmap hS)
    | _, _, _, _, _, _, _, .truncRec_squash r hA hC hf hsq hx hy => by
        rw [truncRecSquashReduct_cmap, Ty.tsubst1_cmap]
        have hf' := hf.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inTruncSub] at hf'
        have hsq' := hsq.cmap hS; rw [truncSqTy_cmap] at hsq'
        exact .truncRec_squash r (hA.cmap hS) (hC.cmap hS) hf' hsq' (hx.cmap hS) (hy.cmap hS)
    | _, _, _, _, _, _, _, .truncRec_fhcom hA hC hf hsq ht ha hcap => by
        rw [truncRecFhcomReduct_cmap, Ty.tsubst1_cmap]
        have hf' := hf.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inTruncSub] at hf'
        have hsq' := hsq.cmap hS; rw [truncSqTy_cmap] at hsq'
        have ht' := ht.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.dshift_cmap] at ht'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        exact .truncRec_fhcom (hA.cmap hS) (hC.cmap hS) hf' hsq' ht' (ha.cmap hS) hcap'
    | _, _, _, _, _, _, _, .truncRec_cong hA hCwf hC hf hsq hx => by
        rw [Ty.tsubst1_cmap]
        have hf' := hf.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inTruncSub] at hf'
        have hsq' := hsq.cmap hS; rw [truncSqTy_cmap] at hsq'
        exact .truncRec_cong (hA.cmap hS) (hCwf.cmap hS) (hC.cmap hS) hf' hsq' (hx.cmap hS)
    | _, _, _, _, _, _, _, .coeTrunc_refl hrr' hA hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        exact .coeTrunc_refl hrr' hA' hb'
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc hA ha => by
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have ha' := ha.cmap hS; rw [Ty.dsubst1_cmap] at ha'
        exact .coeTrunc_inTrunc hA' ha'
    | _, _, _, _, _, _, _, .coeTrunc_squash hA hx hy => by
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hx' := hx.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hx'
        have hy' := hy.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hy'
        exact .coeTrunc_squash hA' hx' hy'
    | _, _, _, _, _, _, _, .coeTrunc_fhcom hA hv hc hcap => by
        rw [coeTruncFhcomReduct_cmap]
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hv' := hv.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.dshift_cmap, Ty.dsubst1_cmap] at hv'
        have hc' := hc.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hc'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        exact .coeTrunc_fhcom hA' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeTrunc_cong hA hr hr' hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        exact .coeTrunc_cong hA' hr hr' hb'
    | _, _, _, _, _, _, _, .com_trunc hA hu hb hcap => by
        rw [comTruncReduct_cmap]
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hu' := hu.cmap hS; rw [Ctx.dshift_cmap] at hu'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        exact .com_trunc hA' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cTrunc ha => .lift_cTrunc (ha.cmap hS)
    | _, _, _, _, _, _, _, .cTrunc_cong ha => .cTrunc_cong (ha.cmap hS)
    | _, _, _, _, _, _, _, .id_inj_left h => .id_inj_left (h.cmap hS)
    | _, _, _, _, _, _, _, .id_inj_right h => .id_inj_right (h.cmap hS)
    | _, _, _, _, _, _, _, .idIn_cong hA h0 h1 hφ hp hc => by
        have hp' := hp.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hp'
        have hc' := hc.cmap hS; simp only [Ctx.dshift_cmap, Tm.cmap, Tm.dshift_cmap, Ty.dshift_cmap] at hc'
        exact .idIn_cong (hA.cmap hS) (h0.cmap hS) (h1.cmap hS) hφ hp' hc'
    | _, _, _, _, _, _, _, .idRec_idIn hA h0 h1 hC hd hp hc => by
        rw [idRecIdInReduct_cmap, Ty.tsubst2_cmap]
        have hC' := hC.cmap hS; simp only [Ctx.cmap, Ty.cmap, Ty.tshift_cmap, Tm.tshift_cmap, Tm.cmap] at hC'
        have hd' := hd.cmap hS; rw [Ty.tsubst2_cmap, Tm.reflId_cmap] at hd'
        have hp' := hp.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hp'
        have hc' := hc.cmap hS; simp only [Ctx.dshift_cmap, Tm.cmap, Tm.dshift_cmap, Ty.dshift_cmap] at hc'
        exact .idRec_idIn (hA.cmap hS) (h0.cmap hS) (h1.cmap hS) hC' hd' hp' hc'
    | _, _, _, _, _, _, _, .idRec_fhcom hA h0 h1 hC hd ht ha hcap => by
        rw [idRecFhcomReduct_cmap, Ty.tsubst2_cmap]
        have hC' := hC.cmap hS; simp only [Ctx.cmap, Ty.cmap, Ty.tshift_cmap, Tm.tshift_cmap, Tm.cmap] at hC'
        have hd' := hd.cmap hS; rw [Ty.tsubst2_cmap, Tm.reflId_cmap] at hd'
        have ht' := ht.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.dshift_cmap, Tm.dshift_cmap] at ht'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        exact .idRec_fhcom (hA.cmap hS) (h0.cmap hS) (h1.cmap hS) hC' hd' ht' (ha.cmap hS) hcap'
    | _, _, _, _, _, _, _, .idRec_cong hA hAeq h0 h0eq hC hCeq hd he => by
        rw [Ty.tsubst2_cmap]
        have hC' := hC.cmap hS; simp only [Ctx.cmap, Ty.cmap, Ty.tshift_cmap, Tm.tshift_cmap, Tm.cmap] at hC'
        have hCeq' := hCeq.cmap hS; simp only [Ctx.cmap, Ty.cmap, Ty.tshift_cmap, Tm.tshift_cmap, Tm.cmap] at hCeq'
        have hd' := hd.cmap hS; rw [Ty.tsubst2_cmap, Tm.reflId_cmap] at hd'
        exact .idRec_cong (hA.cmap hS) (hAeq.cmap hS) (h0.cmap hS) (h0eq.cmap hS) hC' hCeq' hd' (he.cmap hS)
    | _, _, _, _, _, _, _, .coeId_refl hrr' hA h0 h1 hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have h0' := h0.cmap hS; rw [Ctx.dshift_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ctx.dshift_cmap] at h1'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap] at hb'
        exact .coeId_refl hrr' hA' h0' h1' hb'
    | _, _, _, _, _, _, _, .coeId_idIn hA h0 h1 hp hc => by
        rw [coeIdIdInReduct_cmap]
        simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have h0' := h0.cmap hS; rw [Ctx.dshift_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ctx.dshift_cmap] at h1'
        have hp' := hp.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap] at hp'
        have hc' := hc.cmap hS; simp only [Ctx.dshift_cmap, Tm.cmap, Tm.dshift_cmap, Tm.dsubst1_cmap, Ty.dshift_cmap, Ty.dsubst1_cmap] at hc'
        exact .coeId_idIn hA' h0' h1' hp' hc'
    | _, _, _, _, _, _, _, .coeId_fhcom hA h0 h1 hv hc hcap => by
        rw [coeIdFhcomReduct_cmap]
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have h0' := h0.cmap hS; rw [Ctx.dshift_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ctx.dshift_cmap] at h1'
        have hv' := hv.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.dshift_cmap, Ty.dsubst1_cmap, Tm.dshift_cmap, Tm.dsubst1_cmap] at hv'
        have hc' := hc.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap] at hc'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        exact .coeId_fhcom hA' h0' h1' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeId_cong hA h0 h1 hr hr' hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have h0' := h0.cmap hS; rw [Ctx.dshift_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ctx.dshift_cmap] at h1'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap] at hb'
        exact .coeId_cong hA' h0' h1' hr hr' hb'
    | _, _, _, _, _, _, _, .com_id hA h0 h1 hu hb hcap => by
        rw [comIdReduct_cmap]
        simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have h0' := h0.cmap hS; rw [Ctx.dshift_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ctx.dshift_cmap] at h1'
        have hu' := hu.cmap hS; rw [Ctx.dshift_cmap] at hu'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        exact .com_id hA' h0' h1' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cId ha h0 h1 => .lift_cId (ha.cmap hS) (h0.cmap hS) (h1.cmap hS)
    | _, _, _, _, _, _, _, .cId_cong ha h0 h1 => .cId_cong (ha.cmap hS) (h0.cmap hS) (h1.cmap hS)
    | _, _, _, _, _, _, _, .quotIn_cong hA hR ha => by
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        exact .quotIn_cong (hA.cmap hS) hR' (ha.cmap hS)
    | _, _, _, _, _, _, _, .quotEq_zero hA hR h0 h1 hrel => by
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        have hrel' := hrel.cmap hS; rw [Ty.tsubst2_cmap] at hrel'
        exact .quotEq_zero (hA.cmap hS) hR' (h0.cmap hS) (h1.cmap hS) hrel'
    | _, _, _, _, _, _, _, .quotEq_one hA hR h0 h1 hrel => by
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        have hrel' := hrel.cmap hS; rw [Ty.tsubst2_cmap] at hrel'
        exact .quotEq_one (hA.cmap hS) hR' (h0.cmap hS) (h1.cmap hS) hrel'
    | _, _, _, _, _, _, _, .quotEq_cong hA hR h0 h1 hrel hr => by
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        have hrel' := hrel.cmap hS; rw [Ty.tsubst2_cmap] at hrel'
        exact .quotEq_cong (hA.cmap hS) hR' (h0.cmap hS) (h1.cmap hS) hrel' hr
    | _, _, _, _, _, _, _, .quotTrunc_r0 s hx hy hp hq => by
        have hp' := hp.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hp'
        have hq' := hq.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hq'
        exact .quotTrunc_r0 s (hx.cmap hS) (hy.cmap hS) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_r1 s hx hy hp hq => by
        have hp' := hp.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hp'
        have hq' := hq.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hq'
        exact .quotTrunc_r1 s (hx.cmap hS) (hy.cmap hS) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_s0 r hx hy hp hq => by
        have hp' := hp.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hp'
        have hq' := hq.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hq'
        exact .quotTrunc_s0 r (hx.cmap hS) (hy.cmap hS) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_s1 r hx hy hp hq => by
        have hp' := hp.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hp'
        have hq' := hq.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hq'
        exact .quotTrunc_s1 r (hx.cmap hS) (hy.cmap hS) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_cong hx hy hp hq hr hs => by
        have hp' := hp.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hp'
        have hq' := hq.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hq'
        exact .quotTrunc_cong (hx.cmap hS) (hy.cmap hS) hp' hq' hr hs
    | _, _, _, _, _, _, _, .quotRec_quotIn hA hR hC hf heq htr ha => by
        rw [Tm.tsubst1_cmap, Ty.tsubst1_cmap]
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        have hf' := hf.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_quotInSub] at hf'
        have heq' := heq.cmap hS; rw [quotEqTy_cmap] at heq'
        have htr' := htr.cmap hS; rw [quotSetTy_cmap] at htr'
        exact .quotRec_quotIn (hA.cmap hS) hR' (hC.cmap hS) hf' heq' htr' (ha.cmap hS)
    | _, _, _, _, _, _, _, .quotRec_quotEq r hA hR hC hf heq htr h0 h1 hrel => by
        rw [quotRecEqReduct_cmap, Ty.tsubst1_cmap]
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        have hf' := hf.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_quotInSub] at hf'
        have heq' := heq.cmap hS; rw [quotEqTy_cmap] at heq'
        have htr' := htr.cmap hS; rw [quotSetTy_cmap] at htr'
        have hrel' := hrel.cmap hS; rw [Ty.tsubst2_cmap] at hrel'
        exact .quotRec_quotEq r (hA.cmap hS) hR' (hC.cmap hS) hf' heq' htr' (h0.cmap hS) (h1.cmap hS) hrel'
    | _, _, _, _, _, _, _, .quotRec_quotTrunc r s hA hR hC hf heq htr hx hy hp hq => by
        rw [quotRecTruncReduct_cmap, Ty.tsubst1_cmap]
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        have hf' := hf.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_quotInSub] at hf'
        have heq' := heq.cmap hS; rw [quotEqTy_cmap] at heq'
        have htr' := htr.cmap hS; rw [quotSetTy_cmap] at htr'
        have hp' := hp.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hp'
        have hq' := hq.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap] at hq'
        exact .quotRec_quotTrunc r s (hA.cmap hS) hR' (hC.cmap hS) hf' heq' htr'
          (hx.cmap hS) (hy.cmap hS) hp' hq'
    | _, _, _, _, _, _, _, .quotRec_fhcom hA hR hC hf heq htr ht ha hcap => by
        rw [quotRecFhcomReduct_cmap, Ty.tsubst1_cmap]
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        have hf' := hf.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_quotInSub] at hf'
        have heq' := heq.cmap hS; rw [quotEqTy_cmap] at heq'
        have htr' := htr.cmap hS; rw [quotSetTy_cmap] at htr'
        have ht' := ht.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.dshift_cmap] at ht'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        exact .quotRec_fhcom (hA.cmap hS) hR' (hC.cmap hS) hf' heq' htr' ht' (ha.cmap hS) hcap'
    | _, _, _, _, _, _, _, .quotRec_cong hA hR hCwf hC hf heq htr hx => by
        rw [Ty.tsubst1_cmap]
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ty.tshift_cmap] at hR'
        have hf' := hf.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_quotInSub] at hf'
        have heq' := heq.cmap hS; rw [quotEqTy_cmap] at heq'
        have htr' := htr.cmap hS; rw [quotSetTy_cmap] at htr'
        exact .quotRec_cong (hA.cmap hS) hR' (hCwf.cmap hS) (hC.cmap hS) hf' heq' htr' (hx.cmap hS)
    | _, _, _, _, _, _, _, .coeQuot_refl hrr' hA hR hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.tshift_cmap] at hR'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        exact .coeQuot_refl hrr' hA' hR' hb'
    | _, _, _, _, _, _, _, .coeQuot_quotIn hA hR ha => by
        simp only [Tm.cmap, Tm.coe, Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.tshift_cmap] at hR'
        have ha' := ha.cmap hS; rw [Ty.dsubst1_cmap] at ha'
        exact .coeQuot_quotIn hA' hR' ha'
    | _, _, _, _, _, _, _, .coeQuot_quotEq hA hR h0 h1 hrel => by
        rw [coeQuotEqReduct_cmap]
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.tshift_cmap] at hR'
        have h0' := h0.cmap hS; rw [Ty.dsubst1_cmap] at h0'
        have h1' := h1.cmap hS; rw [Ty.dsubst1_cmap] at h1'
        have hrel' := hrel.cmap hS; rw [Ty.tsubst2_cmap, Ty.dsubst1_cmap] at hrel'
        exact .coeQuot_quotEq hA' hR' h0' h1' hrel'
    | _, _, _, _, _, _, _, .coeQuot_quotTrunc hA hR hx hy hp hq => by
        rw [coeQuotTruncReduct_cmap]
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.tshift_cmap] at hR'
        have hx' := hx.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hx'
        have hy' := hy.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hy'
        have hp' := hp.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap, Ty.dsubst1_cmap] at hp'
        have hq' := hq.cmap hS; simp only [Ty.cmap, Ty.dshift_cmap, Ty.dsubst1_cmap] at hq'
        exact .coeQuot_quotTrunc hA' hR' hx' hy' hp' hq'
    | _, _, _, _, _, _, _, .coeQuot_fhcom hA hR hv hc hcap => by
        rw [coeQuotFhcomReduct_cmap]
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.tshift_cmap] at hR'
        have hv' := hv.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.dshift_cmap, Ty.dsubst1_cmap] at hv'
        have hc' := hc.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hc'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        exact .coeQuot_fhcom hA' hR' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeQuot_cong hAwf hA hR hr hr' hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hAwf' := hAwf.cmap hS; rw [Ctx.dshift_cmap] at hAwf'
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.tshift_cmap] at hR'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        exact .coeQuot_cong hAwf' hA' hR' hr hr' hb'
    | _, _, _, _, _, _, _, .com_quot hA hR hu hb hcap => by
        rw [comQuotReduct_cmap]
        simp only [Ty.cmap, Ty.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hR' := hR.cmap hS; simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.tshift_cmap] at hR'
        have hu' := hu.cmap hS; rw [Ctx.dshift_cmap] at hu'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        exact .com_quot hA' hR' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cQuot ha hr => by
        have hr' := hr.cmap hS; simp only [Ctx.cmap, Ty.cmap, Ty.tshift_cmap] at hr'
        exact .lift_cQuot (ha.cmap hS) hr'
    | _, _, _, _, _, _, _, .cQuot_cong hawf ha hr => by
        have hr' := hr.cmap hS; simp only [Ctx.cmap, Ty.cmap, Ty.tshift_cmap] at hr'
        exact .cQuot_cong (hawf.cmap hS) (ha.cmap hS) hr'
    | _, _, _, _, _, _, _, .pushout_inj_f h => by
        simp only [Ty.cmap, Ty.tshift_cmap]
        exact .pushout_inj_f (h.cmap hS)
    | _, _, _, _, _, _, _, .pushout_inj_g h => by
        simp only [Ty.cmap, Ty.tshift_cmap]
        exact .pushout_inj_g (h.cmap hS)
    | _, _, _, _, _, _, _, .inlP_cong hA hB hC hf hg ha => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .inlP_cong (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg' (ha.cmap hS)
    | _, _, _, _, _, _, _, .inrP_cong hA hB hC hf hg hb => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .inrP_cong (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg' (hb.cmap hS)
    | _, _, _, _, _, _, _, .glueP_zero hA hB hC hf hg hc => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .glueP_zero (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg' (hc.cmap hS)
    | _, _, _, _, _, _, _, .glueP_one hA hB hC hf hg hc => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .glueP_one (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg' (hc.cmap hS)
    | _, _, _, _, _, _, _, .glueP_cong hA hB hC hf hg hc hr => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .glueP_cong (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg' (hc.cmap hS) hr
    | _, _, _, _, _, _, _, .pushoutRec_inlP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ha => by
        rw [Tm.tsubst1_cmap, Ty.tsubst1_cmap]
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        have hfl' := hfl.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inlPSub] at hfl'
        have hfr' := hfr.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inrPSub] at hfr'
        have hfg' := hfg.cmap hS
        simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.dshift_cmap] at hfg'
        rw [← Ty.tsubst_cmap_comm, TSub.cmap_gluePSub, Ty.dshift_cmap] at hfg'
        have hfg0' := hfg0.cmap hS
        rw [Tm.dsubst1_cmap, ← Tm.tsubst_cmap_comm, TSub.cmap_appVarSub,
          ← Ty.tsubst_cmap_comm, TSub.cmap_appVarSub, ← Ty.tsubst_cmap_comm, TSub.cmap_inlPSub] at hfg0'
        have hfg1' := hfg1.cmap hS
        rw [Tm.dsubst1_cmap, ← Tm.tsubst_cmap_comm, TSub.cmap_appVarSub,
          ← Ty.tsubst_cmap_comm, TSub.cmap_appVarSub, ← Ty.tsubst_cmap_comm, TSub.cmap_inrPSub] at hfg1'
        exact .pushoutRec_inlP (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg'
          (hM.cmap hS) hfl' hfr' hfg' hfg0' hfg1' (ha.cmap hS)
    | _, _, _, _, _, _, _, .pushoutRec_inrP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hb => by
        rw [Tm.tsubst1_cmap, Ty.tsubst1_cmap]
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        have hfl' := hfl.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inlPSub] at hfl'
        have hfr' := hfr.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inrPSub] at hfr'
        have hfg' := hfg.cmap hS
        simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.dshift_cmap] at hfg'
        rw [← Ty.tsubst_cmap_comm, TSub.cmap_gluePSub, Ty.dshift_cmap] at hfg'
        have hfg0' := hfg0.cmap hS
        rw [Tm.dsubst1_cmap, ← Tm.tsubst_cmap_comm, TSub.cmap_appVarSub,
          ← Ty.tsubst_cmap_comm, TSub.cmap_appVarSub, ← Ty.tsubst_cmap_comm, TSub.cmap_inlPSub] at hfg0'
        have hfg1' := hfg1.cmap hS
        rw [Tm.dsubst1_cmap, ← Tm.tsubst_cmap_comm, TSub.cmap_appVarSub,
          ← Ty.tsubst_cmap_comm, TSub.cmap_appVarSub, ← Ty.tsubst_cmap_comm, TSub.cmap_inrPSub] at hfg1'
        exact .pushoutRec_inrP (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg'
          (hM.cmap hS) hfl' hfr' hfg' hfg0' hfg1' (hb.cmap hS)
    | _, _, _, _, _, _, _, .pushoutRec_glueP r hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hc => by
        rw [Tm.tsubst1_cmap, Tm.dsubst1_cmap, Ty.tsubst1_cmap]
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        have hfl' := hfl.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inlPSub] at hfl'
        have hfr' := hfr.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inrPSub] at hfr'
        have hfg' := hfg.cmap hS
        simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.dshift_cmap] at hfg'
        rw [← Ty.tsubst_cmap_comm, TSub.cmap_gluePSub, Ty.dshift_cmap] at hfg'
        have hfg0' := hfg0.cmap hS
        rw [Tm.dsubst1_cmap, ← Tm.tsubst_cmap_comm, TSub.cmap_appVarSub,
          ← Ty.tsubst_cmap_comm, TSub.cmap_appVarSub, ← Ty.tsubst_cmap_comm, TSub.cmap_inlPSub] at hfg0'
        have hfg1' := hfg1.cmap hS
        rw [Tm.dsubst1_cmap, ← Tm.tsubst_cmap_comm, TSub.cmap_appVarSub,
          ← Ty.tsubst_cmap_comm, TSub.cmap_appVarSub, ← Ty.tsubst_cmap_comm, TSub.cmap_inrPSub] at hfg1'
        exact .pushoutRec_glueP r (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg'
          (hM.cmap hS) hfl' hfr' hfg' hfg0' hfg1' (hc.cmap hS)
    | _, _, _, _, _, _, _, .pushoutRec_fhcom hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ht ha hcap => by
        rw [pushoutRecFhcomReduct_cmap, Ty.tsubst1_cmap]
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        have hfl' := hfl.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inlPSub] at hfl'
        have hfr' := hfr.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inrPSub] at hfr'
        have hfg' := hfg.cmap hS
        simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.dshift_cmap] at hfg'
        rw [← Ty.tsubst_cmap_comm, TSub.cmap_gluePSub, Ty.dshift_cmap] at hfg'
        have hfg0' := hfg0.cmap hS
        rw [Tm.dsubst1_cmap, ← Tm.tsubst_cmap_comm, TSub.cmap_appVarSub,
          ← Ty.tsubst_cmap_comm, TSub.cmap_appVarSub, ← Ty.tsubst_cmap_comm, TSub.cmap_inlPSub] at hfg0'
        have hfg1' := hfg1.cmap hS
        rw [Tm.dsubst1_cmap, ← Tm.tsubst_cmap_comm, TSub.cmap_appVarSub,
          ← Ty.tsubst_cmap_comm, TSub.cmap_appVarSub, ← Ty.tsubst_cmap_comm, TSub.cmap_inrPSub] at hfg1'
        have ht' := ht.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.dshift_cmap, Tm.dshift_cmap] at ht'
        have hcap' := hcap.cmap hS; rw [Tm.dsubst1_cmap] at hcap'
        exact .pushoutRec_fhcom (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg'
          (hM.cmap hS) hfl' hfr' hfg' hfg0' hfg1' ht' (ha.cmap hS) hcap'
    | _, _, _, _, _, _, _, .pushoutRec_cong hA hB hC hf hg hMwf hM hfl hfr hfg hfg0 hfg1 hx => by
        rw [Ty.tsubst1_cmap]
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        have hfl' := hfl.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inlPSub] at hfl'
        have hfr' := hfr.cmap hS; rw [← Ty.tsubst_cmap_comm, TSub.cmap_inrPSub] at hfr'
        have hfg' := hfg.cmap hS
        simp only [Ctx.cmap, Ctx.dshift_cmap, Ty.dshift_cmap] at hfg'
        rw [← Ty.tsubst_cmap_comm, TSub.cmap_gluePSub, Ty.dshift_cmap] at hfg'
        have hfg0' := hfg0.cmap hS
        rw [Tm.dsubst1_cmap, ← Tm.tsubst_cmap_comm, TSub.cmap_appVarSub,
          ← Ty.tsubst_cmap_comm, TSub.cmap_appVarSub, ← Ty.tsubst_cmap_comm, TSub.cmap_inlPSub] at hfg0'
        have hfg1' := hfg1.cmap hS
        rw [Tm.dsubst1_cmap, ← Tm.tsubst_cmap_comm, TSub.cmap_appVarSub,
          ← Ty.tsubst_cmap_comm, TSub.cmap_appVarSub, ← Ty.tsubst_cmap_comm, TSub.cmap_inrPSub] at hfg1'
        exact .pushoutRec_cong (hA.cmap hS) (hB.cmap hS) (hC.cmap hS) hf' hg'
          (hMwf.cmap hS) (hM.cmap hS) hfl' hfr' hfg' hfg0' hfg1' (hx.cmap hS)
    | _, _, _, _, _, _, _, .coePushout_refl hrr' hA hB hC hf hg hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hB' := hB.cmap hS; rw [Ctx.dshift_cmap] at hB'
        have hC' := hC.cmap hS; rw [Ctx.dshift_cmap] at hC'
        have hf' := hf.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hg'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap] at hb'
        exact .coePushout_refl hrr' hA' hB' hC' hf' hg' hb'
    | _, _, _, _, _, _, _, .coePushout_inlP hA hB hC hf hg ha => by
        simp only [Tm.cmap, Tm.coe, Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hB' := hB.cmap hS; rw [Ctx.dshift_cmap] at hB'
        have hC' := hC.cmap hS; rw [Ctx.dshift_cmap] at hC'
        have hf' := hf.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hg'
        have ha' := ha.cmap hS; rw [Ty.dsubst1_cmap] at ha'
        exact .coePushout_inlP hA' hB' hC' hf' hg' ha'
    | _, _, _, _, _, _, _, .coePushout_inrP hA hB hC hf hg hb => by
        simp only [Tm.cmap, Tm.coe, Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hB' := hB.cmap hS; rw [Ctx.dshift_cmap] at hB'
        have hC' := hC.cmap hS; rw [Ctx.dshift_cmap] at hC'
        have hf' := hf.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hg'
        have hb' := hb.cmap hS; rw [Ty.dsubst1_cmap] at hb'
        exact .coePushout_inrP hA' hB' hC' hf' hg' hb'
    | _, _, _, _, _, _, _, .coePushout_glueP hA hB hC hf hg hc => by
        rw [coePushoutGlueReduct_cmap]
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hB' := hB.cmap hS; rw [Ctx.dshift_cmap] at hB'
        have hC' := hC.cmap hS; rw [Ctx.dshift_cmap] at hC'
        have hf' := hf.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hg'
        have hc' := hc.cmap hS; rw [Ty.dsubst1_cmap] at hc'
        exact .coePushout_glueP hA' hB' hC' hf' hg' hc'
    | _, _, _, _, _, _, _, .coePushout_fhcom hA hB hC hf hg hv hc hcap => by
        rw [coePushoutFhcomReduct_cmap]
        simp only [Tm.cmap, Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hB' := hB.cmap hS; rw [Ctx.dshift_cmap] at hB'
        have hC' := hC.cmap hS; rw [Ctx.dshift_cmap] at hC'
        have hf' := hf.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hg'
        have hv' := hv.cmap hS
        simp only [Ctx.dshift_cmap, Ty.cmap, Ty.dshift_cmap, Tm.dshift_cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap] at hv'
        have hc' := hc.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap] at hc'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        exact .coePushout_fhcom hA' hB' hC' hf' hg' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coePushout_cong hA hB hC hf hg hr hr' hb => by
        simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hB' := hB.cmap hS; rw [Ctx.dshift_cmap] at hB'
        have hC' := hC.cmap hS; rw [Ctx.dshift_cmap] at hC'
        have hf' := hf.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hg'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap] at hb'
        exact .coePushout_cong hA' hB' hC' hf' hg' hr hr' hb'
    | _, _, _, _, _, _, _, .com_pushout hA hB hC hf hg hu hb hcap => by
        rw [comPushoutReduct_cmap]
        simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap]
        have hA' := hA.cmap hS; rw [Ctx.dshift_cmap] at hA'
        have hB' := hB.cmap hS; rw [Ctx.dshift_cmap] at hB'
        have hC' := hC.cmap hS; rw [Ctx.dshift_cmap] at hC'
        have hf' := hf.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ctx.dshift_cmap, Ty.cmap, Ty.tshift_cmap] at hg'
        have hu' := hu.cmap hS; rw [Ctx.dshift_cmap] at hu'
        have hb' := hb.cmap hS; simp only [Ty.cmap, Ty.dsubst1_cmap, Tm.dsubst1_cmap] at hb'
        have hcap' := hcap.cmap hS; simp only [Tm.dsubst1_cmap, Ty.cmap, Ty.dsubst1_cmap] at hcap'
        exact .com_pushout hA' hB' hC' hf' hg' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cPushout ha hb hc hf hg => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .lift_cPushout (ha.cmap hS) (hb.cmap hS) (hc.cmap hS) hf' hg'
    | _, _, _, _, _, _, _, .cPushout_cong ha hb hc hf hg => by
        have hf' := hf.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hf'
        have hg' := hg.cmap hS; simp only [Ty.cmap, Ty.tshift_cmap] at hg'
        exact .cPushout_cong (ha.cmap hS) (hb.cmap hS) (hc.cmap hS) hf' hg'
end

end Feijoa.Rules
