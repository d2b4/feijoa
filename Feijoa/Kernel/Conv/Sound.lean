import Feijoa.Kernel.Conv.SoundTm

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

private theorem quotEqTy_tyEq_AR {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 A1 : Ty d n} {R0 R1 : Ty d (n + 2)} {C : Ty d (n + 1)} {f : Tm d (n + 1)}
    (hA0 : TyWf S Φ Γ A0) (hA01 : TyEq S Φ Γ A0 A1)
    (hR0 : TyWf S Φ (.snoc (.snoc Γ A0) A0.tshift) R0)
    (hR01 : TyEq S Φ (.snoc (.snoc Γ A0) A0.tshift) R0 R1)
    (hWf : TyWf S Φ Γ (quotEqTy A0 R0 C f)) :
    TyEq S Φ Γ (quotEqTy A0 R0 C f) (quotEqTy A1 R1 C f) := by
  have hΓ := hA0.ctxWf
  have hA0s : TyWf S Φ (.snoc Γ A0) A0.tshift := hA0.tshift hΓ hA0
  have hA01s : TyEq S Φ (.snoc Γ A0) A0.tshift A1.tshift := hA01.tshift hΓ hA0
  have hbody := hWf.inv_pi.2.inv_pi.2.inv_pi.2
  exact .pi hA0 hA01 (.pi hA0s hA01s (.pi hR0 hR01 (.refl hbody)))

private theorem quotSetTy_tyEq_AR {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 A1 : Ty d n} {R0 R1 : Ty d (n + 2)} {C : Ty d (n + 1)}
    (hQ0 : TyWf S Φ Γ (.quot A0 R0)) (hQ01 : TyEq S Φ Γ (.quot A0 R0) (.quot A1 R1))
    (hWf : TyWf S Φ Γ (quotSetTy A0 R0 C)) :
    TyEq S Φ Γ (quotSetTy A0 R0 C) (quotSetTy A1 R1 C) := by
  let Q0 : Ty d n := .quot A0 R0
  let Q1 : Ty d n := .quot A1 R1
  have hΓ := hQ0.ctxWf
  have hQ0s : TyWf S Φ (.snoc Γ Q0) Q0.tshift := hQ0.tshift hΓ hQ0
  have hQ01s : TyEq S Φ (.snoc Γ Q0) Q0.tshift Q1.tshift := hQ01.tshift hΓ hQ0
  let Γ2 : Ctx d (n + 2) := .snoc (.snoc Γ Q0) Q0.tshift
  have hΓ2 : CtxWf S Φ Γ2 := .snoc (.snoc hΓ hQ0) hQ0s
  have hP1Wf := hWf.inv_pi.2.inv_pi.2.inv_pi.1
  have hP2Wf := hWf.inv_pi.2.inv_pi.2.inv_pi.2.inv_pi.1
  have hRestWf := hWf.inv_pi.2.inv_pi.2.inv_pi.2.inv_pi.2
  have hRen2 : RenValid Γ2.dshift Γ.dshift TRen.shift2 := fun j => by
    change (Γ.dshift.lookup j).tren TRen.shift2 = Γ2.dshift.lookup j.succ.succ
    simp only [Γ2, Ctx.dshift, Ctx.dsubst, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl
  have hQ2dEq : TyEq S Φ.dshift Γ2.dshift (Q0.dshift.tren TRen.shift2) (Q1.dshift.tren TRen.shift2) :=
    hQ01.dshift.tren hΓ2.dshift hRen2
  obtain ⟨_, hv1, hv0⟩ := hP1Wf.inv_pathP
  have hP1Eq : TyEq S Φ Γ2
      (.pathP (Q0.dshift.tren TRen.shift2) (.var 1) (.var 0))
      (.pathP (Q1.dshift.tren TRen.shift2) (.var 1) (.var 0)) :=
    .pathP hQ2dEq (.refl hv1) (.refl hv0)
  let Γ3 : Ctx d (n + 3) := .snoc Γ2 (.pathP (Q0.dshift.tren TRen.shift2) (.var 1) (.var 0))
  have hΓ3 : CtxWf S Φ Γ3 := .snoc hΓ2 hP1Wf
  have hRen3 : RenValid Γ3.dshift Γ.dshift TRen.shift3 := fun j => by
    change (Γ.dshift.lookup j).tren TRen.shift3 = Γ3.dshift.lookup j.succ.succ.succ
    simp only [Γ3, Γ2, Ctx.dshift, Ctx.dsubst, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl
  have hQ3dEq : TyEq S Φ.dshift Γ3.dshift (Q0.dshift.tren TRen.shift3) (Q1.dshift.tren TRen.shift3) :=
    hQ01.dshift.tren hΓ3.dshift hRen3
  obtain ⟨_, hv2, hv1'⟩ := hP2Wf.inv_pathP
  have hP2Eq : TyEq S Φ Γ3
      (.pathP (Q0.dshift.tren TRen.shift3) (.var 2) (.var 1))
      (.pathP (Q1.dshift.tren TRen.shift3) (.var 2) (.var 1)) :=
    .pathP hQ3dEq (.refl hv2) (.refl hv1')
  exact .pi hQ0 hQ01 (.pi hQ0s hQ01s (.pi hP1Wf hP1Eq (.pi hP2Wf hP2Eq (.refl hRestWf))))

private theorem subEq_appVarSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A C : Ty d n} {f0 f1 : Tm d n}
    (hC : TyWf S Φ Γ C)
    (hfeq : TmEq S Φ Γ f0 f1 (.pi C A.tshift)) :
    SubEq S Φ (.snoc Γ C) (.snoc Γ A) (TSub.appVarSub f0) (TSub.appVarSub f1) := by
  have hΓ := hC.ctxWf
  have hΓC : CtxWf S Φ (.snoc Γ C) := .snoc hΓ hC
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.appVarSub, Fin.cases_zero]
    change TmEq S Φ (.snoc Γ C) (.app f0.tshift (.var 0)) (.app f1.tshift (.var 0))
      (A.tshift.tsubst (TSub.appVarSub f0))
    have hcomp : (fun z => TSub.appVarSub f0 (TRen.shift z)) = TSub.ofRen TRen.shift := by
      funext z; rfl
    rw [Ty.tshift, Ty.tsubst_tren, hcomp, Ty.tsubst_ofRen]
    have hft : TmEq S Φ (.snoc Γ C) f0.tshift f1.tshift (.pi C.tshift A.tshift.tshift) := by
      have h := hfeq.tshift hΓ hC
      simpa only [Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
    have happ := TmEq.app_cong hft (.refl (.var hΓC 0))
    rw [ty_tshift_tsubst1] at happ
    exact happ
  · simp only [TSub.appVarSub, Fin.cases_succ]
    change TmEq S Φ (.snoc Γ C) (.var j.succ) (.var j.succ)
      ((Γ.lookup j).tshift.tsubst (TSub.appVarSub f0))
    have hcomp : (fun z => TSub.appVarSub f0 (TRen.shift z)) = TSub.ofRen TRen.shift := by
      funext z; rfl
    rw [Ty.tshift, Ty.tsubst_tren, hcomp, Ty.tsubst_ofRen]
    exact .refl (.var hΓC j.succ)

private theorem subEq_gluePSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f0 f1 g0 g1 : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) (hC : TyWf S Φ Γ C)
    (hfeq : TmEq S Φ Γ f0 f1 (.pi C A.tshift))
    (hgeq : TmEq S Φ Γ g0 g1 (.pi C B.tshift)) :
    SubEq S Φ.dshift (.snoc Γ.dshift C.dshift)
      (.snoc Γ.dshift (.pushout A.dshift B.dshift C.dshift f0.dshift g0.dshift))
      (TSub.gluePSub f0 g0) (TSub.gluePSub f1 g1) := by
  have hΓ := hA.ctxWf
  have hΓd := hΓ.dshift
  have hAd := hA.dshift
  have hBd := hB.dshift
  have hCd := hC.dshift
  have hΓC : CtxWf S Φ.dshift (.snoc Γ.dshift C.dshift) := .snoc hΓd hCd
  have hfd : TmEq S Φ.dshift Γ.dshift f0.dshift f1.dshift (.pi C.dshift A.dshift.tshift) := by
    have h := hfeq.dshift
    simpa only [Ty.dshift, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h
  have hgd : TmEq S Φ.dshift Γ.dshift g0.dshift g1.dshift (.pi C.dshift B.dshift.tshift) := by
    have h := hgeq.dshift
    simpa only [Ty.dshift, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.gluePSub, Fin.cases_zero]
    change TmEq S Φ.dshift (.snoc Γ.dshift C.dshift)
      (.glueP f0.dshift.tshift g0.dshift.tshift (.var 0) (.var 0))
      (.glueP f1.dshift.tshift g1.dshift.tshift (.var 0) (.var 0))
      ((Ty.pushout A.dshift B.dshift C.dshift f0.dshift g0.dshift).tshift.tsubst (TSub.gluePSub f0 g0))
    have hcomp : (fun z => TSub.gluePSub f0 g0 (TRen.shift z)) = TSub.ofRen TRen.shift := by
      funext z; rfl
    rw [Ty.tshift, Ty.tsubst_tren, hcomp, Ty.tsubst_ofRen]
    have hAt := hCd.tshift hΓd hAd
    have hBt := hCd.tshift hΓd hBd
    have hCt := hCd.tshift hΓd hCd
    have hft : TmEq S Φ.dshift (.snoc Γ.dshift C.dshift) f0.tshift.dshift f1.tshift.dshift
        (.pi C.dshift.tshift A.dshift.tshift.tshift) := by
      have h := hfd.tshift hΓd hCd
      simpa only [Tm.dshift, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
    have hgt : TmEq S Φ.dshift (.snoc Γ.dshift C.dshift) g0.tshift.dshift g1.tshift.dshift
        (.pi C.dshift.tshift B.dshift.tshift.tshift) := by
      have h := hgd.tshift hΓd hCd
      simpa only [Tm.dshift, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
    have hgl := TmEq.glueP_cong hAt hBt hCt hft hgt (.refl (.var hΓC 0)) (.refl (.var 0))
    simpa only [Ty.tshift, Ty.tren, Tm.dshift, Tm.tshift, Tm.dsubst_tren_comm] using hgl
  · simp only [TSub.gluePSub, Fin.cases_succ]
    change TmEq S Φ.dshift (.snoc Γ.dshift C.dshift) (.var j.succ) (.var j.succ)
      ((Γ.dshift.lookup j).tshift.tsubst (TSub.gluePSub f0 g0))
    have hcomp : (fun z => TSub.gluePSub f0 g0 (TRen.shift z)) = TSub.ofRen TRen.shift := by
      funext z; rfl
    rw [Ty.tshift, Ty.tsubst_tren, hcomp, Ty.tsubst_ofRen]
    exact .refl (.var hΓC j.succ)

private theorem convNeutCoeHitStep_sound {S : Sig} (hSig : SigWf S)
    {cty : ConvTyFn} {ctm : ConvTmFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm)
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {H1 H2 : Ty (d + 1) n} {r1 r1' r2 r2' : Dim d} {b1 b2 : Tm d n} {T1 T2 T0 : Ty d n}
    (ht : HasType S Φ Γ (.coeHit H1 r1 r1' b1) T1)
    (hu : HasType S Φ Γ (.coeHit H2 r2 r2' b2) T2)
    (h : convNeutCoeHitStep cty ctm Φ Γ H1 H2 r1 r1' b1 r2 r2' b2 = .ok (some T0)) :
    TmEq S Φ Γ (.coeHit H1 r1 r1' b1) (.coeHit H2 r2 r2' b2) T0 ∧
      TyEq S Φ Γ T0 T1 ∧ TyEq S Φ Γ T0 T2 := by
  dsimp only [convNeutCoeHitStep] at h
  cases hcond : (entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2')) with
  | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | true =>
      simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hr12, hr12'⟩ := hcond
      have hr := entailsDec_sound Φ (.ceq r1 r2) hr12
      have hr' := entailsDec_sound Φ (.ceq r1' r2') hr12'
      unfold_fast at h
      split at h
      · next A1 A2 =>
        obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
        cases ok with
        | false => cases h
        | true =>
            cases h
            obtain ⟨hA_ok, hb_ok⟩ := convAnd_true hok
            obtain ⟨hA1, hb1, hT1⟩ := ht.inv_coeSusp hSig
            obtain ⟨hA2, hb2, hT2⟩ := hu.inv_coeSusp hSig
            have hAEq := ihTy hA1 hA2 hA_ok
            have hA12r : TyEq S Φ Γ (A1.dsubst1 r1) (A2.dsubst1 r2) :=
              (hA1.dsubst1_cong hr).trans (hAEq.dsubst1 r2)
            have hb2' : HasType S Φ Γ b2 (.susp (A1.dsubst1 r1)) := .conv hb2 (TyEq.susp hA12r).sym
            have hbEq := ihTm hb1 hb2' hb_ok
            have hEq2 : TyEq S Φ Γ (.susp (A1.dsubst1 r1')) T2 :=
              (TyEq.susp ((hA1.dsubst1_cong hr').trans (hAEq.dsubst1 r2'))).trans hT2
            exact ⟨.coeSusp_cong hAEq hr hr' hbEq, hT1, hEq2⟩
      · next A1 A2 =>
        obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
        cases ok with
        | false => cases h
        | true =>
            cases h
            obtain ⟨hA_ok, hb_ok⟩ := convAnd_true hok
            obtain ⟨hA1, hb1, hT1⟩ := ht.inv_coeTrunc hSig
            obtain ⟨hA2, hb2, hT2⟩ := hu.inv_coeTrunc hSig
            have hAEq := ihTy hA1 hA2 hA_ok
            have hA12r : TyEq S Φ Γ (A1.dsubst1 r1) (A2.dsubst1 r2) :=
              (hA1.dsubst1_cong hr).trans (hAEq.dsubst1 r2)
            have hb2' : HasType S Φ Γ b2 (.trunc (A1.dsubst1 r1)) := .conv hb2 (TyEq.trunc hA12r).sym
            have hbEq := ihTm hb1 hb2' hb_ok
            have hEq2 : TyEq S Φ Γ (.trunc (A1.dsubst1 r1')) T2 :=
              (TyEq.trunc ((hA1.dsubst1_cong hr').trans (hAEq.dsubst1 r2'))).trans hT2
            exact ⟨.coeTrunc_cong hAEq hr hr' hbEq, hT1, hEq2⟩
      · next A1 a01 a11 A2 a02 a12 =>
        obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
        cases ok with
        | false => cases h
        | true =>
            cases h
            obtain ⟨hA_ok, hrest⟩ := convAnd_true hok
            obtain ⟨h0_ok, hrest⟩ := convAnd_true hrest
            obtain ⟨h1_ok, hb_ok⟩ := convAnd_true hrest
            obtain ⟨hA1, h01, h11, hb1, hT1⟩ := ht.inv_coeId hSig
            obtain ⟨hA2, h02, h12, hb2, hT2⟩ := hu.inv_coeId hSig
            have hAEq := ihTy hA1 hA2 hA_ok
            have h0Eq := ihTm h01 (.conv h02 hAEq.sym) h0_ok
            have h1Eq := ihTm h11 (.conv h12 hAEq.sym) h1_ok
            have hA12r : TyEq S Φ Γ (A1.dsubst1 r1) (A2.dsubst1 r2) :=
              (hA1.dsubst1_cong hr).trans (hAEq.dsubst1 r2)
            have h012r : TmEq S Φ Γ (a01.dsubst1 r1) (a02.dsubst1 r2) (A1.dsubst1 r1) :=
              (h01.dsubst1_cong hr).trans (.conv (h0Eq.dsubst1 r2) (hA1.dsubst1_cong hr).sym)
            have h112r : TmEq S Φ Γ (a11.dsubst1 r1) (a12.dsubst1 r2) (A1.dsubst1 r1) :=
              (h11.dsubst1_cong hr).trans (.conv (h1Eq.dsubst1 r2) (hA1.dsubst1_cong hr).sym)
            have hb2' : HasType S Φ Γ b2 (.id (A1.dsubst1 r1) (a01.dsubst1 r1) (a11.dsubst1 r1)) :=
              .conv hb2 (TyEq.id hA12r h012r h112r).sym
            have hbEq := ihTm hb1 hb2' hb_ok
            have hA12r' : TyEq S Φ Γ (A1.dsubst1 r1') (A2.dsubst1 r2') :=
              (hA1.dsubst1_cong hr').trans (hAEq.dsubst1 r2')
            have h012r' : TmEq S Φ Γ (a01.dsubst1 r1') (a02.dsubst1 r2') (A1.dsubst1 r1') :=
              (h01.dsubst1_cong hr').trans (.conv (h0Eq.dsubst1 r2') (hA1.dsubst1_cong hr').sym)
            have h112r' : TmEq S Φ Γ (a11.dsubst1 r1') (a12.dsubst1 r2') (A1.dsubst1 r1') :=
              (h11.dsubst1_cong hr').trans (.conv (h1Eq.dsubst1 r2') (hA1.dsubst1_cong hr').sym)
            have hEq2 : TyEq S Φ Γ (.id (A1.dsubst1 r1') (a01.dsubst1 r1') (a11.dsubst1 r1')) T2 :=
              (TyEq.id hA12r' h012r' h112r').trans hT2
            exact ⟨.coeId_cong hAEq h0Eq h1Eq hr hr' hbEq, hT1, hEq2⟩
      · next A1 R1 A2 R2 =>
        obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
        cases ok with
        | false => cases h
        | true =>
            cases h
            obtain ⟨hA_ok, hrest⟩ := convAnd_true hok
            obtain ⟨hR_ok, hb_ok⟩ := convAnd_true hrest
            obtain ⟨hA1, hR1, hb1, hT1⟩ := ht.inv_coeQuot hSig
            obtain ⟨hA2, hR2, hb2, hT2⟩ := hu.inv_coeQuot hSig
            have hAEq := ihTy hA1 hA2 hA_ok
            have hΓd := hA1.ctxWf
            have hA1s := hA1.tshift hΓd hA1
            have hCtxEq : CtxEq S Φ.dshift
                (.snoc (.snoc Γ.dshift A1) A1.tshift)
                (.snoc (.snoc Γ.dshift A2) A2.tshift) :=
              .snoc (.snoc (CtxEq.refl hΓd) hAEq) (hAEq.tshift hΓd hA1)
            have hR2' : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A1) A1.tshift) R2 :=
              hR2.ctxConv (.snoc (.snoc hΓd hA1) hA1s) hCtxEq
            have hREq := ihTy hR1 hR2' hR_ok
            have hQ12r : TyEq S Φ Γ (.quot (A1.dsubst1 r1) (R1.dsubst1 r1))
                (.quot (A2.dsubst1 r2) (R2.dsubst1 r2)) :=
              ((TyWf.quot hA1 hR1).dsubst1_cong hr).trans ((TyEq.quot hA1 hAEq hREq).dsubst1 r2)
            have hb2' : HasType S Φ Γ b2 (.quot (A1.dsubst1 r1) (R1.dsubst1 r1)) :=
              .conv hb2 hQ12r.sym
            have hbEq := ihTm hb1 hb2' hb_ok
            have hQ12r' : TyEq S Φ Γ (.quot (A1.dsubst1 r1') (R1.dsubst1 r1'))
                (.quot (A2.dsubst1 r2') (R2.dsubst1 r2')) :=
              ((TyWf.quot hA1 hR1).dsubst1_cong hr').trans ((TyEq.quot hA1 hAEq hREq).dsubst1 r2')
            exact ⟨.coeQuot_cong hA1 hAEq hREq hr hr' hbEq, hT1, hQ12r'.trans hT2⟩
      · next A1 B1 C1 f1 g1 A2 B2 C2 f2 g2 =>
        obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
        cases ok with
        | false => cases h
        | true =>
            cases h
            obtain ⟨hA_ok, hrest⟩ := convAnd_true hok
            obtain ⟨hB_ok, hrest⟩ := convAnd_true hrest
            obtain ⟨hC_ok, hrest⟩ := convAnd_true hrest
            obtain ⟨hf_ok, hrest⟩ := convAnd_true hrest
            obtain ⟨hg_ok, hb_ok⟩ := convAnd_true hrest
            obtain ⟨hA1, hB1, hC1, hf1, hg1, hb1, hT1⟩ := ht.inv_coePushout hSig
            obtain ⟨hA2, hB2, hC2, hf2, hg2, hb2, hT2⟩ := hu.inv_coePushout hSig
            have hAEq := ihTy hA1 hA2 hA_ok
            have hBEq := ihTy hB1 hB2 hB_ok
            have hCEq := ihTy hC1 hC2 hC_ok
            have hΓd := hA1.ctxWf
            have hPiCA : TyEq S Φ.dshift Γ.dshift (.pi C1 A1.tshift) (.pi C2 A2.tshift) :=
              .pi hC1 hCEq (hAEq.tshift hΓd hC1)
            have hPiCB : TyEq S Φ.dshift Γ.dshift (.pi C1 B1.tshift) (.pi C2 B2.tshift) :=
              .pi hC1 hCEq (hBEq.tshift hΓd hC1)
            have hfEq := ihTm hf1 (.conv hf2 hPiCA.sym) hf_ok
            have hgEq := ihTm hg1 (.conv hg2 hPiCB.sym) hg_ok
            have hP12r : TyEq S Φ Γ
                (.pushout (A1.dsubst1 r1) (B1.dsubst1 r1) (C1.dsubst1 r1) (f1.dsubst1 r1) (g1.dsubst1 r1))
                (.pushout (A2.dsubst1 r2) (B2.dsubst1 r2) (C2.dsubst1 r2) (f2.dsubst1 r2) (g2.dsubst1 r2)) :=
              ((TyWf.pushout hA1 hB1 hC1 hf1 hg1).dsubst1_cong hr).trans
                ((TyEq.pushout hAEq hBEq hCEq hfEq hgEq).dsubst1 r2)
            have hbEq := ihTm hb1 (.conv hb2 hP12r.sym) hb_ok
            have hP12r' : TyEq S Φ Γ
                (.pushout (A1.dsubst1 r1') (B1.dsubst1 r1') (C1.dsubst1 r1') (f1.dsubst1 r1') (g1.dsubst1 r1'))
                (.pushout (A2.dsubst1 r2') (B2.dsubst1 r2') (C2.dsubst1 r2') (f2.dsubst1 r2') (g2.dsubst1 r2')) :=
              ((TyWf.pushout hA1 hB1 hC1 hf1 hg1).dsubst1_cong hr').trans
                ((TyEq.pushout hAEq hBEq hCEq hfEq hgEq).dsubst1 r2')
            exact ⟨.coePushout_cong hAEq hBEq hCEq hfEq hgEq hr hr' hbEq, hT1, hP12r'.trans hT2⟩
      · cases h

variable [cmp : GlueCmp]

private theorem convNeutStep_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {cty : ConvTyFn} {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvNeutSound S (convNeutStep fuel S cty ctm cneut) := by
  intro d n Φ Γ t u T1 T2 T0 ht hu h
  dsimp only [convNeutStep] at h
  split at h
  · -- var
    next x =>
    split at h
    · next y =>
      unfold_fast at h
      split at h
      · next heq =>
        subst heq; cases h
        exact ⟨.refl (.var ht.ctxWf _), ht.inv_var hSig, hu.inv_var hSig⟩
      · cases h
    · cases h
  · -- const
    next c1 ls1 =>
    split at h
    · next c2 ls2 =>
      unfold_fast at h
      split at h
      · next heq =>
        subst heq
        obtain ⟨decl, hc, hlen1, hT1⟩ := ht.inv_const hSig
        obtain ⟨decl', hc', _, hT2⟩ := hu.inv_const hSig
        rw [hc] at h hc'
        cases hc'
        cases hcond : (Nat.beq ls1.length decl.levelParams && Lvl.listEqDec ls1 ls2) with
        | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | true =>
            simp only [hcond, ↓reduceIte, CheckOutcome.ok.injEq, Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true] at hcond
            have hListEq := (Lvl.listEqDec_iff _ _).mp hcond.2
            have hT2' := (((hSig.lookup_tyWf hc).lsubst_cong hListEq).closedShift ht.ctxWf).trans hT2
            exact ⟨.const_cong ht.ctxWf hc hlen1 hListEq, hT1, hT2'⟩
      · cases h
    · cases h
  · -- app
    next f1 u1 =>
    split at h
    · next f2 u2 =>
      unfold_fast at h
      obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
      cases res with
      | none => cases h
      | some Tf =>
          obtain ⟨Tf', hwh, h⟩ := CheckOutcome.bind_ok h
          split at h
          · next Dom Cod =>
            obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
            cases ok with
            | false => cases h
            | true =>
                cases h
                obtain ⟨A1, B1, hf1, hu1, hT1⟩ := ht.inv_app hSig
                obtain ⟨A2, B2, hf2, hu2, hT2⟩ := hu.inv_app hSig
                obtain ⟨hfEq0, hPi10, hPi20⟩ := ihNeut hf1 hf2 hr
                obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hPi10.tyWfs hSig).1 hwh
                have hfEq := TmEq.conv hfEq0 hWhEq
                have hPi1 := hWhEq.sym.trans hPi10
                have hPi2 := hWhEq.sym.trans hPi20
                obtain ⟨hDom1, hCod1⟩ := hPi1.pi_inj hSig
                obtain ⟨hDom2, hCod2⟩ := hPi2.pi_inj hSig
                have hu1' : HasType S Φ Γ _ Dom := .conv hu1 hDom1.sym
                have hu2' : HasType S Φ Γ _ Dom := .conv hu2 hDom2.sym
                have huEq := ihTm hu1' hu2' hok
                have hCodWf : TyWf S Φ (.snoc Γ Dom) Cod := (hCod1.tyWfs hSig).1
                have hEq1 : TyEq S Φ Γ (Cod.tsubst1 _) T1 :=
                  (hCod1.tsubst1 hu1'.ctxWf hu1').trans hT1
                have hEq2 : TyEq S Φ Γ (Cod.tsubst1 _) T2 :=
                  (TyEq.tsubst1_cong hu1'.ctxWf hCodWf hu1' huEq).trans
                    ((hCod2.tsubst1 hu2'.ctxWf hu2').trans hT2)
                exact ⟨.app_cong hfEq huEq, hEq1, hEq2⟩
          · cases h
    · cases h
  · -- fst
    next p1 =>
    split at h
    · next p2 =>
      obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
      cases res with
      | none => cases h
      | some Tp =>
          obtain ⟨Tp', hwh, h⟩ := CheckOutcome.bind_ok h
          split at h
          · next Dom Cod =>
            cases h
            obtain ⟨A1, B1, hp1, hT1⟩ := ht.inv_fst hSig
            obtain ⟨A2, B2, hp2, hT2⟩ := hu.inv_fst hSig
            obtain ⟨hpEq0, hSig10, hSig20⟩ := ihNeut hp1 hp2 hr
            obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hSig10.tyWfs hSig).1 hwh
            have hpEq := TmEq.conv hpEq0 hWhEq
            have hSig1 := hWhEq.sym.trans hSig10
            have hSig2 := hWhEq.sym.trans hSig20
            exact ⟨.fst_cong hpEq, (hSig1.sigma_inj hSig).1.trans hT1, (hSig2.sigma_inj hSig).1.trans hT2⟩
          · cases h
    · cases h
  · -- snd
    next p1 =>
    split at h
    · next p2 =>
      unfold_fast at h
      obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
      cases res with
      | none => cases h
      | some Tp =>
          obtain ⟨Tp', hwh, h⟩ := CheckOutcome.bind_ok h
          split at h
          · next Dom Cod =>
            cases h
            obtain ⟨A1, B1, hp1, hT1⟩ := ht.inv_snd hSig
            obtain ⟨A2, B2, hp2, hT2⟩ := hu.inv_snd hSig
            obtain ⟨hpEq0, hSig10, hSig20⟩ := ihNeut hp1 hp2 hr
            obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hSig10.tyWfs hSig).1 hwh
            have hpEq := TmEq.conv hpEq0 hWhEq
            have hSig1 := hWhEq.sym.trans hSig10
            have hSig2 := hWhEq.sym.trans hSig20
            obtain ⟨hDom1, hCod1⟩ := hSig1.sigma_inj hSig
            obtain ⟨hDom2, hCod2⟩ := hSig2.sigma_inj hSig
            have hCodWf : TyWf S Φ (.snoc Γ Dom) Cod := (hCod1.tyWfs hSig).1
            have hp1' : HasType S Φ Γ _ (.sigma Dom Cod) := (hpEq.hasTypes hSig).1
            have hp2' : HasType S Φ Γ _ (.sigma Dom Cod) := (hpEq.hasTypes hSig).2
            have hEq1 : TyEq S Φ Γ (Cod.tsubst1 (.fst _)) T1 :=
              (hCod1.tsubst1 hp1'.ctxWf (.fst hp1')).trans hT1
            have hEq2 : TyEq S Φ Γ (Cod.tsubst1 (.fst _)) T2 :=
              (TyEq.tsubst1_cong hp1'.ctxWf hCodWf (.fst hp1') (.fst_cong hpEq)).trans
                ((hCod2.tsubst1 hp2'.ctxWf (.fst hp2')).trans hT2)
            exact ⟨.snd_cong hpEq, hEq1, hEq2⟩
          · cases h
    · cases h
  · -- papp
    next p1 r1 =>
    split at h
    · next p2 r2 =>
      unfold_fast at h
      cases hrDec : entailsDec d Φ (.ceq r1 r2) with
      | false => simp only [hrDec, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
          simp only [hrDec, ↓reduceIte] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Tp =>
              obtain ⟨Tp', hwh, h⟩ := CheckOutcome.bind_ok h
              split at h
              · next Body a0 a1 =>
                cases h
                obtain ⟨A1, _, _, hp1, hT1⟩ := ht.inv_papp hSig
                obtain ⟨A2, _, _, hp2, hT2⟩ := hu.inv_papp hSig
                obtain ⟨hpEq0, hP10, hP20⟩ := ihNeut hp1 hp2 hr
                obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hP10.tyWfs hSig).1 hwh
                have hpEq := TmEq.conv hpEq0 hWhEq
                have hP1 := hWhEq.sym.trans hP10
                have hP2 := hWhEq.sym.trans hP20
                have hrEq := entailsDec_sound Φ (.ceq r1 r2) hrDec
                have hBody1 := hP1.pathP_inj hSig
                have hBody2 := hP2.pathP_inj hSig
                have hBodyWf := (hBody1.tyWfs hSig).1
                exact ⟨.papp_cong hpEq hrEq,
                  (hBody1.dsubst1 r1).trans hT1,
                  ((hBodyWf.dsubst1_cong hrEq).trans (hBody2.dsubst1 r2)).trans hT2⟩
              · cases h
    · cases h
  · -- emptyRec
    next C1 t1 =>
    split at h
    · next C2 t2 =>
      unfold_fast at h
      obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
      cases ok with
      | false => cases h
      | true =>
          cases h
          obtain ⟨hC_ok, ht_ok⟩ := convAnd_true hok
          obtain ⟨hC1, ht1, hT1⟩ := ht.inv_emptyRec hSig
          obtain ⟨hC2, ht2, hT2⟩ := hu.inv_emptyRec hSig
          have hCEq := ihTy hC1 hC2 hC_ok
          have htEq := ihTm ht1 ht2 ht_ok
          have hEq2 := (TyEq.tsubst1_cong ht1.ctxWf hC1 ht1 htEq).trans ((hCEq.tsubst1 ht2.ctxWf ht2).trans hT2)
          exact ⟨.emptyRec_cong hCEq htEq, hT1, hEq2⟩
    · cases h
  · -- boolRec
    next C1 t1 u0 v0 =>
    split at h
    · next C2 t2 u1 v1 =>
      unfold_fast at h
      obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
      cases ok with
      | false => cases h
      | true =>
          cases h
          obtain ⟨hC_ok, hrest1⟩ := convAnd_true hok
          obtain ⟨ht_ok, hrest2⟩ := convAnd_true hrest1
          obtain ⟨h0_ok, h1_ok⟩ := convAnd_true hrest2
          obtain ⟨hC1, ht1, hu0, hv0, hT1⟩ := ht.inv_boolRec hSig
          obtain ⟨hC2, ht2, hu1, hv1, hT2⟩ := hu.inv_boolRec hSig
          have hCEq := ihTy hC1 hC2 hC_ok
          have htEq := ihTm ht1 ht2 ht_ok
          have hΓ := ht1.ctxWf
          have hu1' := HasType.conv hu1 (hCEq.tsubst1 hΓ (.true hΓ)).sym
          have hv1' := HasType.conv hv1 (hCEq.tsubst1 hΓ (.false hΓ)).sym
          have hEq2 := (TyEq.tsubst1_cong hΓ hC1 ht1 htEq).trans ((hCEq.tsubst1 hΓ ht2).trans hT2)
          exact ⟨.boolRec_cong hCEq htEq (ihTm hu0 hu1' h0_ok) (ihTm hv0 hv1' h1_ok), hT1, hEq2⟩
    · cases h
  · -- natRec
    next C1 z1 s1 t1 =>
    split at h
    · next C2 z2 s2 t2 =>
      unfold_fast at h
      obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
      cases ok with
      | false => cases h
      | true =>
          cases h
          obtain ⟨hC_ok, hrest1⟩ := convAnd_true hok
          obtain ⟨hz_ok, hrest2⟩ := convAnd_true hrest1
          obtain ⟨hs_ok, ht_ok⟩ := convAnd_true hrest2
          obtain ⟨hC1, hz1, hs1, ht1, hT1⟩ := ht.inv_natRec hSig
          obtain ⟨hC2, hz2, hs2, ht2, hT2⟩ := hu.inv_natRec hSig
          have hCEq := ihTy hC1 hC2 hC_ok
          have hΓ := ht1.ctxWf
          have hz2' := HasType.conv hz2 (hCEq.tsubst1 hΓ (.zero hΓ)).sym
          have hStepEq : TyEq S Φ (.snoc (.snoc Γ .nat) C1) (C1.tsubst TSub.natStep) (C2.tsubst TSub.natStep) := by
            have hsub : SubValid S Φ (.snoc (.snoc Γ .nat) C1) (.snoc Γ .nat) TSub.natStep := by
              intro x
              refine Fin.cases ?_ (fun j => ?_) x
              · exact .succ (.var (.snoc (.snoc hΓ (.nat hΓ)) hC1) 1)
              · change HasType S Φ _ (.var j.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.natStep)
                rw [Ty.tshift, Ty.tsubst_tren]
                have hren : (fun z : Fin n => TSub.natStep (d := d) (n := n) (TRen.shift z)) =
                    TSub.ofRen (TRen.comp TRen.shift TRen.shift) := by funext z; rfl
                rw [hren, Ty.tsubst_ofRen, ← Ty.tren_comp]
                exact .var (.snoc (.snoc hΓ (.nat hΓ)) hC1) j.succ.succ
            exact hCEq.tsubst (.snoc (.snoc hΓ (.nat hΓ)) hC1) hsub
          have hs2' := HasType.conv (hs2.ctxConv1 hC1 hCEq) hStepEq.sym
          have htEq := ihTm ht1 ht2 ht_ok
          have hEq2 := (TyEq.tsubst1_cong hΓ hC1 ht1 htEq).trans ((hCEq.tsubst1 hΓ ht2).trans hT2)
          exact ⟨.natRec_cong hC1 hCEq (ihTm hz1 hz2' hz_ok) (ihTm hs1 hs2' hs_ok) htEq, hT1, hEq2⟩
    · cases h
  · -- sumRec
    next C1 u1 v1 t1 =>
    split at h
    · next C2 u2 v2 t2 =>
      unfold_fast at h
      obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
      cases res with
      | none => cases h
      | some Ts =>
          obtain ⟨Ts', hwh, h⟩ := CheckOutcome.bind_ok h
          split at h
          · next A0 B0 =>
            obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
            cases ok with
            | false => cases h
            | true =>
                cases h
                obtain ⟨hC_ok, hrest1⟩ := convAnd_true hok
                obtain ⟨hu_ok, hv_ok⟩ := convAnd_true hrest1
                obtain ⟨A1, B1, hA1, hB1, hC1, hu1, hv1, ht1, hT1⟩ := ht.inv_sumRec hSig
                obtain ⟨A2, B2, hA2, hB2, hC2, hu2, hv2, ht2, hT2⟩ := hu.inv_sumRec hSig
                obtain ⟨htEq0, hSum10, hSum20⟩ := ihNeut ht1 ht2 hr
                obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hSum10.tyWfs hSig).1 hwh
                have htEq := TmEq.conv htEq0 hWhEq
                have hSum1 := hWhEq.sym.trans hSum10
                have hSum2 := hWhEq.sym.trans hSum20
                obtain ⟨hA01, hB01⟩ := hSum1.sum_inj hSig
                obtain ⟨hA02, hB02⟩ := hSum2.sum_inj hSig
                have hA0 := (hA01.tyWfs hSig).1
                have hB0 := (hB01.tyWfs hSig).1
                have hΓ := hA0.ctxWf
                have hC1' := hC1.ctxConv1 (.sum hA0 hB0) hSum1
                have hC2' := hC2.ctxConv1 (.sum hA0 hB0) hSum2
                have hCEq := ihTy hC1' hC2' hC_ok
                have hInlEq : TyEq S Φ (.snoc Γ A0) (C1.tsubst TSub.inlSub) (C2.tsubst TSub.inlSub) := by
                  have hsub : SubValid S Φ (.snoc Γ A0) (.snoc Γ (.sum A0 B0)) TSub.inlSub := by
                    intro x
                    refine Fin.cases ?_ (fun j => ?_) x
                    · change HasType S Φ (.snoc Γ A0) (.inl (.var 0)) ((Ty.sum A0 B0).tshift.tsubst TSub.inlSub)
                      rw [Ty.tshift, Ty.tsubst_tren]
                      have hren : (fun z : Fin n => TSub.inlSub (d := d) (n := n) (TRen.shift z)) =
                          TSub.ofRen TRen.shift := by funext z; rfl
                      rw [hren, Ty.tsubst_ofRen]
                      exact .inl (TyWf.tshift hΓ hA0 hA0) (TyWf.tshift hΓ hA0 hB0) (.var (.snoc hΓ hA0) 0)
                    · change HasType S Φ (.snoc Γ A0) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inlSub)
                      rw [Ty.tshift, Ty.tsubst_tren]
                      have hren : (fun z : Fin n => TSub.inlSub (d := d) (n := n) (TRen.shift z)) =
                          TSub.ofRen TRen.shift := by funext z; rfl
                      rw [hren, Ty.tsubst_ofRen]
                      exact .var (.snoc hΓ hA0) j.succ
                  exact hCEq.tsubst (.snoc hΓ hA0) hsub
                have hInrEq : TyEq S Φ (.snoc Γ B0) (C1.tsubst TSub.inrSub) (C2.tsubst TSub.inrSub) := by
                  have hsub : SubValid S Φ (.snoc Γ B0) (.snoc Γ (.sum A0 B0)) TSub.inrSub := by
                    intro x
                    refine Fin.cases ?_ (fun j => ?_) x
                    · change HasType S Φ (.snoc Γ B0) (.inr (.var 0)) ((Ty.sum A0 B0).tshift.tsubst TSub.inrSub)
                      rw [Ty.tshift, Ty.tsubst_tren]
                      have hren : (fun z : Fin n => TSub.inrSub (d := d) (n := n) (TRen.shift z)) =
                          TSub.ofRen TRen.shift := by funext z; rfl
                      rw [hren, Ty.tsubst_ofRen]
                      exact .inr (TyWf.tshift hΓ hB0 hA0) (TyWf.tshift hΓ hB0 hB0) (.var (.snoc hΓ hB0) 0)
                    · change HasType S Φ (.snoc Γ B0) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inrSub)
                      rw [Ty.tshift, Ty.tsubst_tren]
                      have hren : (fun z : Fin n => TSub.inrSub (d := d) (n := n) (TRen.shift z)) =
                          TSub.ofRen TRen.shift := by funext z; rfl
                      rw [hren, Ty.tsubst_ofRen]
                      exact .var (.snoc hΓ hB0) j.succ
                  exact hCEq.tsubst (.snoc hΓ hB0) hsub
                have hu1' := hu1.ctxConv1 hA0 hA01
                have hu2' := HasType.conv (hu2.ctxConv1 hA0 hA02) hInlEq.sym
                have hv1' := hv1.ctxConv1 hB0 hB01
                have hv2' := HasType.conv (hv2.ctxConv1 hB0 hB02) hInrEq.sym
                have ht1' := (htEq.hasTypes hSig).1
                have ht2' := (htEq.hasTypes hSig).2
                have hEq2 := (TyEq.tsubst1_cong hΓ hC1' ht1' htEq).trans ((hCEq.tsubst1 hΓ ht2').trans hT2)
                exact ⟨.sumRec_cong hA0 hB0 hCEq (ihTm hu1' hu2' hu_ok) (ihTm hv1' hv2' hv_ok) htEq, hT1, hEq2⟩
          · cases h
    · cases h
  · -- listRec
    next C1 z1 c1 xs1 =>
    split at h
    · next C2 z2 c2 xs2 =>
      unfold_fast at h
      obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
      cases res with
      | none => cases h
      | some Ts =>
          obtain ⟨Ts', hwh, h⟩ := CheckOutcome.bind_ok h
          split at h
          · next A0 =>
            obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
            cases ok with
            | false => cases h
            | true =>
                cases h
                obtain ⟨hC_ok, hrest1⟩ := convAnd_true hok
                obtain ⟨hz_ok, hc_ok⟩ := convAnd_true hrest1
                obtain ⟨A1, hA1, hC1, hz1, hc1, hxs1, hT1⟩ := ht.inv_listRec hSig
                obtain ⟨A2, hA2, hC2, hz2, hc2, hxs2, hT2⟩ := hu.inv_listRec hSig
                obtain ⟨hxsEq0, hList10, hList20⟩ := ihNeut hxs1 hxs2 hr
                obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hList10.tyWfs hSig).1 hwh
                have hxsEq := TmEq.conv hxsEq0 hWhEq
                have hList1 := hWhEq.sym.trans hList10
                have hList2 := hWhEq.sym.trans hList20
                have hA01 := hList1.list_inj
                have hA02 := hList2.list_inj
                have hA0 := (hA01.tyWfs hSig).1
                have hΓ := hA0.ctxWf
                have hA0s := hA0.tshift hΓ hA0
                have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A0) (.list A0.tshift)) := .snoc (.snoc hΓ hA0) (.list hA0s)
                have hC1' := hC1.ctxConv1 (.list hA0) hList1
                have hC2' := hC2.ctxConv1 (.list hA0) hList2
                have hCEq := ihTy hC1' hC2' hC_ok
                have hz2' := HasType.conv hz2 (hCEq.tsubst1 hΓ (.nil hA0)).sym
                have hC1m : TyWf S Φ (.snoc (.snoc Γ A0) (.list A0.tshift)) (C1.tren TRen.listMotive) :=
                  hC1'.tren hΓ2 (RenValid.listMotive Γ A0)
                have hCEqm : TyEq S Φ (.snoc (.snoc Γ A0) (.list A0.tshift))
                    (C1.tren TRen.listMotive) (C2.tren TRen.listMotive) :=
                  hCEq.tren hΓ2 (RenValid.listMotive Γ A0)
                have hCtx1 : CtxEq S Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C1.tren TRen.listMotive))
                    (.snoc (.snoc (.snoc Γ A1) (.list A1.tshift)) (C1.tren TRen.listMotive)) :=
                  .snoc (.snoc (.snoc (CtxEq.refl hΓ) hA01) (.list (hA01.tshift hΓ hA0))) (.refl hC1m)
                have hCtx2 : CtxEq S Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C1.tren TRen.listMotive))
                    (.snoc (.snoc (.snoc Γ A2) (.list A2.tshift)) (C2.tren TRen.listMotive)) :=
                  .snoc (.snoc (.snoc (CtxEq.refl hΓ) hA02) (.list (hA02.tshift hΓ hA0))) hCEqm
                have hStepEq : TyEq S Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C1.tren TRen.listMotive))
                    (C1.tsubst TSub.listStep) (C2.tsubst TSub.listStep) := by
                  have hsub : SubValid S Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C1.tren TRen.listMotive))
                      (.snoc Γ (.list A0)) TSub.listStep := by
                    intro x
                    refine Fin.cases ?_ (fun j => ?_) x
                    · change HasType S Φ _ (.cons (.var 2) (.var 1)) ((Ty.list A0).tshift.tsubst TSub.listStep)
                      have hrep : (Ty.list A0).tshift.tsubst TSub.listStep = .list A0.tshift.tshift.tshift := by
                        simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
                        exact Ty.tsubst_ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) (.list A0)
                      rw [hrep]
                      exact .cons (.var (.snoc hΓ2 hC1m) 2) (.var (.snoc hΓ2 hC1m) 1)
                    · change HasType S Φ _ (.var j.succ.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.listStep)
                      have hrep : (Γ.lookup j).tshift.tsubst TSub.listStep = (Γ.lookup j).tshift.tshift.tshift := by
                        simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
                        exact Ty.tsubst_ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) _
                      rw [hrep]
                      exact .var (.snoc hΓ2 hC1m) j.succ.succ.succ
                  exact hCEq.tsubst (.snoc hΓ2 hC1m) hsub
                have hc1' := hc1.ctxConv (.snoc hΓ2 hC1m) hCtx1
                have hc2' := HasType.conv (hc2.ctxConv (.snoc hΓ2 hC1m) hCtx2) hStepEq.sym
                have hxs1' := (hxsEq.hasTypes hSig).1
                have hxs2' := (hxsEq.hasTypes hSig).2
                have hEq2 := (TyEq.tsubst1_cong hΓ hC1' hxs1' hxsEq).trans ((hCEq.tsubst1 hΓ hxs2').trans hT2)
                exact ⟨.listRec_cong hA0 hC1' hCEq (ihTm hz1 hz2' hz_ok) (ihTm hc1' hc2' hc_ok) hxsEq, hT1, hEq2⟩
          · cases h
    · cases h
  · -- s1Rec
    next C1 b1 l1 x1 =>
    split at h
    · next C2 b2 l2 x2 =>
      unfold_fast at h
      obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
      cases ok with
      | false => cases h
      | true =>
          cases h
          obtain ⟨hC_ok, hrest⟩ := convAnd_true hok
          obtain ⟨hb_ok, hrest⟩ := convAnd_true hrest
          obtain ⟨hl_ok, hx_ok⟩ := convAnd_true hrest
          obtain ⟨hC1, hb1, hl1, hbd0, hbd1, hx1, hT1⟩ := ht.inv_s1Rec hSig
          obtain ⟨hC2, hb2, hl2, _, _, hx2, hT2⟩ := hu.inv_s1Rec hSig
          have hΓ := hb1.ctxWf
          have hCEq := ihTy hC1 hC2 hC_ok
          have hb2' := HasType.conv hb2 (hCEq.sym.tsubst hΓ (SubValid.single hΓ (.base hΓ)))
          have hl2' := HasType.conv hl2 (hCEq.sym.dshift.tsubst hΓ.dshift (SubValid.single hΓ.dshift (.loop (.var 0) hΓ.dshift)))
          have hxEq := ihTm hx1 hx2 hx_ok
          have hEq2 := (TyEq.tsubst1_cong hΓ hC1 hx1 hxEq).trans ((hCEq.tsubst1 hΓ hx2).trans hT2)
          exact ⟨.s1Rec_cong hC1 hCEq (ihTm hb1 hb2' hb_ok) (ihTm hl1 hl2' hl_ok) hbd0 hbd1 hxEq, hT1, hEq2⟩
    · cases h
  · -- suspRec
    next C1 n1 s1 m1 x1 =>
    split at h
    · next C2 n2 s2 m2 x2 =>
      unfold_fast at h
      obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
      cases res with
      | none => cases h
      | some Ts =>
          obtain ⟨Ts', hwh, h⟩ := CheckOutcome.bind_ok h
          split at h
          · next A0 =>
            obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
            cases ok with
            | false => cases h
            | true =>
                cases h
                obtain ⟨hC_ok, hrest⟩ := convAnd_true hok
                obtain ⟨hn_ok, hrest⟩ := convAnd_true hrest
                obtain ⟨hs_ok, hm_ok⟩ := convAnd_true hrest
                obtain ⟨A1, hA1, hC1, hn1, hs1, hm1, hm01, hm11, hx1, hT1⟩ := ht.inv_suspRec hSig
                obtain ⟨A2, hA2, hC2, hn2, hs2, hm2, _, _, hx2, hT2⟩ := hu.inv_suspRec hSig
                obtain ⟨hxEq0, hTs10, hTs20⟩ := ihNeut hx1 hx2 hr
                obtain ⟨hWhEq, hSuspA0⟩ := whnfTy_sound hSig fuel (hTs10.tyWfs hSig).1 hwh
                have hA0 := hSuspA0.inv_susp
                have hxEq := TmEq.conv hxEq0 hWhEq
                have hSusp1 := hWhEq.sym.trans hTs10
                have hSusp2 := hWhEq.sym.trans hTs20
                have hA01 := hSusp1.susp_inj
                have hA02 := hSusp2.susp_inj
                have hΓ := hn1.ctxWf
                have hC1' := hC1.ctxConv1 (.susp hA0) hSusp1
                have hC2' := hC2.ctxConv1 (.susp hA0) hSusp2
                have hCEq := ihTy hC1' hC2' hC_ok
                have hn2' := HasType.conv hn2 (hCEq.tsubst1 hΓ (.north hA0)).sym
                have hs2' := HasType.conv hs2 (hCEq.tsubst1 hΓ (.south hA0)).sym
                have hm1' := hm1.ctxConv1 hA0.dshift hA01.dshift
                have hsub : SubValid S Φ.dshift (.snoc Γ.dshift A0.dshift)
                    (.snoc Γ.dshift (.susp A0.dshift)) TSub.suspMerid := by
                  intro x
                  refine Fin.cases ?_ (fun j => ?_) x
                  · change HasType S Φ.dshift (.snoc Γ.dshift A0.dshift)
                      (.merid (.var 0) (.var 0)) ((Ty.susp A0.dshift).tshift.tsubst TSub.suspMerid)
                    have hrep : (Ty.susp A0.dshift).tshift.tsubst TSub.suspMerid = .susp A0.dshift.tshift := by
                      simp only [Ty.tshift, Ty.tsubst_tren]
                      exact Ty.tsubst_ofRen TRen.shift (.susp A0.dshift)
                    rw [hrep]
                    exact .merid (.var 0) (.var (.snoc hΓ.dshift hA0.dshift) 0)
                  · change HasType S Φ.dshift (.snoc Γ.dshift A0.dshift)
                      (.var j.succ) ((Γ.dshift.lookup j).tshift.tsubst TSub.suspMerid)
                    have hrep : (Γ.dshift.lookup j).tshift.tsubst TSub.suspMerid = (Γ.dshift.lookup j).tshift := by
                      simp only [Ty.tshift, Ty.tsubst_tren]
                      exact Ty.tsubst_ofRen TRen.shift _
                    rw [hrep]
                    exact .var (.snoc hΓ.dshift hA0.dshift) j.succ
                have hMeridEq : TyEq S Φ.dshift (.snoc Γ.dshift A0.dshift)
                    (C1.dshift.tsubst TSub.suspMerid) (C2.dshift.tsubst TSub.suspMerid) :=
                  hCEq.dshift.tsubst (.snoc hΓ.dshift hA0.dshift) hsub
                have hm2' := HasType.conv (hm2.ctxConv1 hA0.dshift hA02.dshift) hMeridEq.sym
                have hm01' := hm01.ctxConv1 hA0 hA01
                have hm11' := hm11.ctxConv1 hA0 hA01
                have hx1' := (hxEq.hasTypes hSig).1
                have hx2' := (hxEq.hasTypes hSig).2
                have hEq2 := (TyEq.tsubst1_cong hΓ hC1' hx1' hxEq).trans ((hCEq.tsubst1 hΓ hx2').trans hT2)
                exact ⟨.suspRec_cong hA0 hC1' hCEq (ihTm hn1 hn2' hn_ok) (ihTm hs1 hs2' hs_ok)
                  (ihTm hm1' hm2' hm_ok) hm01' hm11' hxEq, hT1, hEq2⟩
          · cases h
    · cases h
  · -- truncRec
    next C1 f1 sq1 x1 =>
    split at h
    · next C2 f2 sq2 x2 =>
      unfold_fast at h
      obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
      cases res with
      | none => cases h
      | some Ts =>
          obtain ⟨Ts', hwh, h⟩ := CheckOutcome.bind_ok h
          split at h
          · next A0 =>
            obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
            cases ok with
            | false => cases h
            | true =>
                cases h
                obtain ⟨hC_ok, hrest⟩ := convAnd_true hok
                obtain ⟨hf_ok, hsq_ok⟩ := convAnd_true hrest
                obtain ⟨A1, hA1, hC1, hf1, hsq1, hx1, hT1⟩ := ht.inv_truncRec hSig
                obtain ⟨A2, hA2, hC2, hf2, hsq2, hx2, hT2⟩ := hu.inv_truncRec hSig
                obtain ⟨hxEq0, hTs10, hTs20⟩ := ihNeut hx1 hx2 hr
                obtain ⟨hWhEq, hTruncA0⟩ := whnfTy_sound hSig fuel (hTs10.tyWfs hSig).1 hwh
                have hA0 := hTruncA0.inv_trunc
                have hxEq := TmEq.conv hxEq0 hWhEq
                have hTrunc1 := hWhEq.sym.trans hTs10
                have hTrunc2 := hWhEq.sym.trans hTs20
                have hA01 := hTrunc1.trunc_inj
                have hA02 := hTrunc2.trunc_inj
                have hΓ := hA0.ctxWf
                have hC1' := hC1.ctxConv1 (.trunc hA0) hTrunc1
                have hC2' := hC2.ctxConv1 (.trunc hA0) hTrunc2
                have hCEq := ihTy hC1' hC2' hC_ok
                have hf1' := hf1.ctxConv1 hA0 hA01
                have hsub : SubValid S Φ (.snoc Γ A0) (.snoc Γ (.trunc A0)) TSub.inTruncSub := by
                  intro x
                  refine Fin.cases ?_ (fun j => ?_) x
                  · change HasType S Φ (.snoc Γ A0)
                      (.inTrunc (.var 0)) ((Ty.trunc A0).tshift.tsubst TSub.inTruncSub)
                    have hrep : (Ty.trunc A0).tshift.tsubst TSub.inTruncSub = .trunc A0.tshift := by
                      simp only [Ty.tshift, Ty.tsubst_tren]
                      exact Ty.tsubst_ofRen TRen.shift (.trunc A0)
                    rw [hrep]
                    exact .inTrunc (.var (.snoc hΓ hA0) 0)
                  · change HasType S Φ (.snoc Γ A0)
                      (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inTruncSub)
                    have hrep : (Γ.lookup j).tshift.tsubst TSub.inTruncSub = (Γ.lookup j).tshift := by
                      simp only [Ty.tshift, Ty.tsubst_tren]
                      exact Ty.tsubst_ofRen TRen.shift _
                    rw [hrep]
                    exact .var (.snoc hΓ hA0) j.succ
                have hInEq : TyEq S Φ (.snoc Γ A0)
                    (C1.tsubst TSub.inTruncSub) (C2.tsubst TSub.inTruncSub) :=
                  hCEq.tsubst (.snoc hΓ hA0) hsub
                have hf2' := HasType.conv (hf2.ctxConv1 hA0 hA02) hInEq.sym
                have hsq1' : HasType S Φ Γ sq1 (truncSqTy A0 C1) :=
                  .conv hsq1 (truncSqTy_tyEq hA0 hA01 hC1' (.refl hC1')).sym
                have hsq2' : HasType S Φ Γ sq2 (truncSqTy A0 C1) :=
                  .conv hsq2 (truncSqTy_tyEq hA0 hA02 hC1' hCEq).sym
                have hx1' := (hxEq.hasTypes hSig).1
                have hx2' := (hxEq.hasTypes hSig).2
                have hEq2 := (TyEq.tsubst1_cong hΓ hC1' hx1' hxEq).trans ((hCEq.tsubst1 hΓ hx2').trans hT2)
                exact ⟨.truncRec_cong hA0 hC1' hCEq (ihTm hf1' hf2' hf_ok)
                  (ihTm hsq1' hsq2' (by unfold_reducts at hsq_ok; exact hsq_ok)) hxEq, hT1, hEq2⟩
          · cases h
    · cases h
  · -- idRec
    next A1 a01 C1 d1 e1 =>
    split at h
    · next A2 a02 C2 d2 e2 =>
      unfold_fast at h
      obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
      cases res with
      | none => cases h
      | some Te =>
          obtain ⟨Te', hwh, h⟩ := CheckOutcome.bind_ok h
          split at h
          · next A0 a0_0 a1 =>
            obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
            cases ok with
            | false => cases h
            | true =>
                cases h
                obtain ⟨hA_ok, hrest⟩ := convAnd_true hok
                obtain ⟨h0_ok, hrest⟩ := convAnd_true hrest
                obtain ⟨hC_ok, hd_ok⟩ := convAnd_true hrest
                obtain ⟨a1_1, hA1, h01, hC1, hd1, he1, hT1⟩ := ht.inv_idRec hSig
                obtain ⟨a1_2, hA2, h02, hC2, hd2, he2, hT2⟩ := hu.inv_idRec hSig
                obtain ⟨heEq0, hTe10, hTe20⟩ := ihNeut he1 he2 hr
                obtain ⟨hWhEq, hId0⟩ := whnfTy_sound hSig fuel (hTe10.tyWfs hSig).1 hwh
                have hId1 : TyEq S Φ Γ (.id A0 a0_0 a1) (.id A1 a01 a1_1) := hWhEq.sym.trans hTe10
                have hId2 : TyEq S Φ Γ (.id A0 a0_0 a1) (.id A2 a02 a1_2) := hWhEq.sym.trans hTe20
                have hA01 : TyEq S Φ Γ A0 A1 := .id_inj_ty hId1
                have ha1_01 : TmEq S Φ Γ a1 a1_1 A1 := .conv (.id_inj_right hId1) hA01
                have ha1_02 : TmEq S Φ Γ a1 a1_2 A1 := .conv (.id_inj_right hId2) hA01
                have ha1_in_A1 : HasType S Φ Γ a1 A1 := .conv hId0.inv_id.2.2 hA01
                have hId_a1_a11 : TyEq S Φ Γ (.id A1 a01 a1) (.id A1 a01 a1_1) :=
                  .id (.refl hA1) (.refl h01) ha1_01
                have heEq : TmEq S Φ Γ e1 e2 (.id A1 a01 a1) :=
                  .conv (TmEq.conv heEq0 hTe10) hId_a1_a11.sym
                have hΓ := hA1.ctxWf
                have hAEq : TyEq S Φ Γ A1 A2 := ihTy hA1 hA2 hA_ok
                have h02_in_A1 : HasType S Φ Γ a02 A1 := .conv h02 hAEq.sym
                have h0Eq : TmEq S Φ Γ a01 a02 A1 := ihTm h01 h02_in_A1 h0_ok
                have hΓ1_1 : CtxWf S Φ (.snoc Γ A1) := .snoc hΓ hA1
                have hId1_ty : TyWf S Φ (.snoc Γ A1) (.id A1.tshift a01.tshift (.var 0)) :=
                  .id (hA1.tshift hΓ hA1) (h01.tshift hΓ hA1) (.var hΓ1_1 0)
                have hCtxEq : CtxEq S Φ
                    (.snoc (.snoc Γ A1) (.id A1.tshift a01.tshift (.var 0)))
                    (.snoc (.snoc Γ A2) (.id A2.tshift a02.tshift (.var 0))) := by
                  have hA_sh : TyEq S Φ (.snoc Γ A1) A1.tshift A2.tshift := hAEq.tshift hΓ hA1
                  have h0_sh : TmEq S Φ (.snoc Γ A1) a01.tshift a02.tshift A1.tshift := h0Eq.tshift hΓ hA1
                  have hv_sh : TmEq S Φ (.snoc Γ A1) (.var 0) (.var 0) A1.tshift := .refl (.var hΓ1_1 0)
                  exact .snoc (.snoc (CtxEq.refl hΓ) hAEq) (.id hA_sh h0_sh hv_sh)
                have hC2' : TyWf S Φ (.snoc (.snoc Γ A1) (.id A1.tshift a01.tshift (.var 0))) C2 :=
                  hC2.ctxConv (.snoc hΓ1_1 hId1_ty) hCtxEq
                have hCEq : TyEq S Φ (.snoc (.snoc Γ A1) (.id A1.tshift a01.tshift (.var 0))) C1 C2 :=
                  ihTy hC1 hC2' hC_ok
                have hRefl_eq : TmEq S Φ Γ (.reflId a01) (.reflId a02) (.id A1 a01 a01) :=
                  TmEq.reflId_cong hA1 h01 h0Eq
                have hCd1 : TyEq S Φ Γ (C1.tsubst2 a01 (.reflId a01)) (C1.tsubst2 a02 (.reflId a02)) :=
                  TyEq.tsubst2_cong hΓ hC1 h01 (by rw [ty_id_motive_tsubst1]; exact HasType.reflId hA1 h01)
                    h0Eq (by rw [ty_id_motive_tsubst1]; exact hRefl_eq)
                have hRefl2_in_A1 : HasType S Φ Γ (.reflId a02) (.id A1 a01 a02) :=
                  .conv (HasType.reflId hA1 h02_in_A1) (.id (.refl hA1) h0Eq.sym (.refl h02_in_A1))
                have hCd2 : TyEq S Φ Γ (C1.tsubst2 a02 (.reflId a02)) (C2.tsubst2 a02 (.reflId a02)) :=
                  hCEq.tsubst hΓ (SubValid.pair2 hΓ h02_in_A1 (by rw [ty_id_motive_tsubst1]; exact hRefl2_in_A1))
                have hd2' : HasType S Φ Γ d2 (C1.tsubst2 a01 (.reflId a01)) :=
                  .conv hd2 (hCd1.trans hCd2).sym
                have hdEq := ihTm hd1 hd2' (by unfold_reducts at hd_ok; exact hd_ok)
                have he1_a1 : HasType S Φ Γ e1 (.id A1 a01 a1) := (heEq.hasTypes hSig).1
                have he2_a1 : HasType S Φ Γ e2 (.id A1 a01 a1) := (heEq.hasTypes hSig).2
                have ha1_2_in_A1 : HasType S Φ Γ a1_2 A1 := .conv (he2.tyWf hSig).inv_id.2.2 hAEq.sym
                have hEq1 : TyEq S Φ Γ (C1.tsubst2 a1 e1) T1 :=
                  (TyEq.tsubst2_cong hΓ hC1 ha1_in_A1 (by rw [ty_id_motive_tsubst1]; exact he1_a1)
                    ha1_01 (by rw [ty_id_motive_tsubst1]; exact .refl he1_a1)).trans hT1
                have hEq2 : TyEq S Φ Γ (C1.tsubst2 a1 e1) T2 :=
                  ((TyEq.tsubst2_cong hΓ hC1 ha1_in_A1 (by rw [ty_id_motive_tsubst1]; exact he1_a1)
                    ha1_02 (by rw [ty_id_motive_tsubst1]; exact heEq)).trans
                    (hCEq.tsubst hΓ (SubValid.pair2 hΓ ha1_2_in_A1
                      (by rw [ty_id_motive_tsubst1]; exact .conv he2_a1 (.id (.refl hA1) (.refl h01) ha1_02))))).trans hT2
                exact ⟨.idRec_cong hA1 hAEq h01 h0Eq hC1 hCEq hdEq heEq, hEq1, hEq2⟩
          · cases h
    · cases h
  · -- quotRec
    next C1 f1 eq1 tr1 x1 =>
    split at h
    · next C2 f2 eq2 tr2 x2 =>
      unfold_fast at h
      obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
      cases res with
      | none => cases h
      | some Tx =>
          obtain ⟨Tx', hwh, h⟩ := CheckOutcome.bind_ok h
          split at h
          · next A0 R0 =>
            obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
            cases ok with
            | false => cases h
            | true =>
                cases h
                obtain ⟨hC_ok, hrest⟩ := convAnd_true hok
                obtain ⟨hf_ok, hrest⟩ := convAnd_true hrest
                obtain ⟨heq_ok, htr_ok⟩ := convAnd_true hrest
                obtain ⟨A1, R1, _, _, hC1, hf1, heq1, htr1, hx1, hT1⟩ := ht.inv_quotRec hSig
                obtain ⟨A2, R2, _, _, hC2, hf2, heq2, htr2, hx2, hT2⟩ := hu.inv_quotRec hSig
                obtain ⟨hxEq0, hTx10, hTx20⟩ := ihNeut hx1 hx2 hr
                obtain ⟨hWhEq, hQuotA0⟩ := whnfTy_sound hSig fuel (hTx10.tyWfs hSig).1 hwh
                obtain ⟨hA0, hR0⟩ := hQuotA0.inv_quot
                have hxEq := TmEq.conv hxEq0 hWhEq
                have hQuot1 := hWhEq.sym.trans hTx10
                have hQuot2 := hWhEq.sym.trans hTx20
                obtain ⟨hA01, hR01⟩ := hQuot1.quot_inj hSig
                obtain ⟨hA02, hR02⟩ := hQuot2.quot_inj hSig
                have hΓ := hA0.ctxWf
                have hC1' := hC1.ctxConv1 (.quot hA0 hR0) hQuot1
                have hC2' := hC2.ctxConv1 (.quot hA0 hR0) hQuot2
                have hCEq := ihTy hC1' hC2' hC_ok
                have hf1' := hf1.ctxConv1 hA0 hA01
                have hsub : SubValid S Φ (.snoc Γ A0) (.snoc Γ (.quot A0 R0)) TSub.quotInSub := by
                  intro x
                  refine Fin.cases ?_ (fun j => ?_) x
                  · change HasType S Φ (.snoc Γ A0)
                      (.quotIn (.var 0)) ((Ty.quot A0 R0).tshift.tsubst TSub.quotInSub)
                    have hrep : (Ty.quot A0 R0).tshift.tsubst TSub.quotInSub = (Ty.quot A0 R0).tshift := by
                      simp only [Ty.tshift, Ty.tsubst_tren]
                      exact Ty.tsubst_ofRen TRen.shift (.quot A0 R0)
                    rw [hrep]
                    obtain ⟨hA0s, hR0s⟩ := (TyWf.tshift hΓ hA0 (.quot hA0 hR0)).inv_quot
                    exact .quotIn hA0s hR0s (.var (.snoc hΓ hA0) 0)
                  · change HasType S Φ (.snoc Γ A0)
                      (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.quotInSub)
                    have hrep : (Γ.lookup j).tshift.tsubst TSub.quotInSub = (Γ.lookup j).tshift := by
                      simp only [Ty.tshift, Ty.tsubst_tren]
                      exact Ty.tsubst_ofRen TRen.shift _
                    rw [hrep]
                    exact .var (.snoc hΓ hA0) j.succ
                have hInEq : TyEq S Φ (.snoc Γ A0)
                    (C1.tsubst TSub.quotInSub) (C2.tsubst TSub.quotInSub) :=
                  hCEq.tsubst (.snoc hΓ hA0) hsub
                have hf2' := HasType.conv (hf2.ctxConv1 hA0 hA02) hInEq.sym
                have hfEq := ihTm hf1' hf2' hf_ok
                have hEqTy01 : TyEq S Φ Γ (quotEqTy A0 R0 C1 f1) (quotEqTy A1 R1 C1 f1) :=
                  quotEqTy_tyEq_AR hA0 hA01 hR0 hR01
                    ((quotEqTy_tyEq hA0 hR0 hC1' (.refl hC1') (.refl hf1')).tyWfs hSig).1
                have heq1' : HasType S Φ Γ eq1 (quotEqTy A0 R0 C1 f1) := .conv heq1 hEqTy01.sym
                have hEqTy02_CF : TyEq S Φ Γ (quotEqTy A0 R0 C1 f1) (quotEqTy A0 R0 C2 f2) :=
                  quotEqTy_tyEq hA0 hR0 hC1' hCEq hfEq
                have hEqTy02_AR : TyEq S Φ Γ (quotEqTy A0 R0 C2 f2) (quotEqTy A2 R2 C2 f2) :=
                  quotEqTy_tyEq_AR hA0 hA02 hR0 hR02 (hEqTy02_CF.tyWfs hSig).2
                have heq2' : HasType S Φ Γ eq2 (quotEqTy A0 R0 C1 f1) :=
                  .conv heq2 (hEqTy02_CF.trans hEqTy02_AR).sym
                have heqEq := ihTm heq1' heq2' (by unfold_reducts at heq_ok; exact heq_ok)
                have hSetTy01 : TyEq S Φ Γ (quotSetTy A0 R0 C1) (quotSetTy A1 R1 C1) :=
                  quotSetTy_tyEq_AR (.quot hA0 hR0) hQuot1
                    ((quotSetTy_tyEq hA0 hR0 hC1' (.refl hC1')).tyWfs hSig).1
                have htr1' : HasType S Φ Γ tr1 (quotSetTy A0 R0 C1) := .conv htr1 hSetTy01.sym
                have hSetTy02_C : TyEq S Φ Γ (quotSetTy A0 R0 C1) (quotSetTy A0 R0 C2) :=
                  quotSetTy_tyEq hA0 hR0 hC1' hCEq
                have hSetTy02_AR : TyEq S Φ Γ (quotSetTy A0 R0 C2) (quotSetTy A2 R2 C2) :=
                  quotSetTy_tyEq_AR (.quot hA0 hR0) hQuot2 (hSetTy02_C.tyWfs hSig).2
                have htr2' : HasType S Φ Γ tr2 (quotSetTy A0 R0 C1) :=
                  .conv htr2 (hSetTy02_C.trans hSetTy02_AR).sym
                have htrEq := ihTm htr1' htr2' (by unfold_reducts at htr_ok; exact htr_ok)
                have hx1' := (hxEq.hasTypes hSig).1
                have hx2' := (hxEq.hasTypes hSig).2
                have hEq2 := (TyEq.tsubst1_cong hΓ hC1' hx1' hxEq).trans ((hCEq.tsubst1 hΓ hx2').trans hT2)
                exact ⟨.quotRec_cong hA0 hR0 hC1' hCEq hfEq heqEq htrEq hxEq, hT1, hEq2⟩
          · cases h
    · cases h
  · -- pushoutRec
    next M1 fl1 fr1 fg1 x1 =>
    split at h
    · next M2 fl2 fr2 fg2 x2 =>
      unfold_fast at h
      obtain ⟨mTx, hr, h⟩ := CheckOutcome.bind_ok h
      cases mTx with
      | none => cases h
      | some Tx =>
          obtain ⟨Tx', hwh, h⟩ := CheckOutcome.bind_ok h
          split at h
          · next A0 B0 C0 f0 g0 =>
            obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
            cases ok with
            | false => cases h
            | true =>
                cases h
                obtain ⟨hM_ok, hrest⟩ := convAnd_true hok
                obtain ⟨hfl_ok, hrest⟩ := convAnd_true hrest
                obtain ⟨hfr_ok, hfg_ok⟩ := convAnd_true hrest
                obtain ⟨A1, B1, C1, f1, g1, _, _, _, _, _, hM1, hfl1, hfr1, hfg1, hfg01, hfg11, hx1, hT1⟩ :=
                  ht.inv_pushoutRec hSig
                obtain ⟨A2, B2, C2, f2, g2, _, _, _, _, _, hM2, hfl2, hfr2, hfg2, _, _, hx2, hT2⟩ :=
                  hu.inv_pushoutRec hSig
                obtain ⟨hxEq0, hTx10, hTx20⟩ := ihNeut hx1 hx2 hr
                obtain ⟨hWhEq, hPushA0⟩ := whnfTy_sound hSig fuel (hTx10.tyWfs hSig).1 hwh
                obtain ⟨hA0, hB0, hC0, hf0, hg0⟩ := hPushA0.inv_pushout
                have hxEq := TmEq.conv hxEq0 hWhEq
                have hPush1 := hWhEq.sym.trans hTx10
                have hPush2 := hWhEq.sym.trans hTx20
                have hA01 : TyEq S Φ Γ A0 A1 := .pushout_inj_A hPush1
                have hB01 : TyEq S Φ Γ B0 B1 := .pushout_inj_B hPush1
                have hC01 : TyEq S Φ Γ C0 C1 := .pushout_inj_C hPush1
                have hf01 : TmEq S Φ Γ f0 f1 (.pi C0 A0.tshift) := .pushout_inj_f hPush1
                have hg01 : TmEq S Φ Γ g0 g1 (.pi C0 B0.tshift) := .pushout_inj_g hPush1
                have hA02 : TyEq S Φ Γ A0 A2 := .pushout_inj_A hPush2
                have hB02 : TyEq S Φ Γ B0 B2 := .pushout_inj_B hPush2
                have hC02 : TyEq S Φ Γ C0 C2 := .pushout_inj_C hPush2
                have hf02 : TmEq S Φ Γ f0 f2 (.pi C0 A0.tshift) := .pushout_inj_f hPush2
                have hg02 : TmEq S Φ Γ g0 g2 (.pi C0 B0.tshift) := .pushout_inj_g hPush2
                have hΓ := hA0.ctxWf
                have hM1' := hM1.ctxConv1 (.pushout hA0 hB0 hC0 hf0 hg0) hPush1
                have hM2' := hM2.ctxConv1 (.pushout hA0 hB0 hC0 hf0 hg0) hPush2
                have hMEq := ihTy hM1' hM2' hM_ok
                have hsubL := SubValid.inlPSub hA0 hB0 hC0 hf0 hg0
                have hsubR := SubValid.inrPSub hA0 hB0 hC0 hf0 hg0
                have hsubG := SubValid.gluePSub hA0 hB0 hC0 hf0 hg0
                have hfl1' := hfl1.ctxConv1 hA0 hA01
                have hfl2' := HasType.conv (hfl2.ctxConv1 hA0 hA02) (hMEq.tsubst (.snoc hΓ hA0) hsubL).sym
                have hflEq := ihTm hfl1' hfl2' hfl_ok
                have hfr1' := hfr1.ctxConv1 hB0 hB01
                have hfr2' := HasType.conv (hfr2.ctxConv1 hB0 hB02) (hMEq.tsubst (.snoc hΓ hB0) hsubR).sym
                have hfrEq := ihTm hfr1' hfr2' hfr_ok
                have hM1G01 : TyEq S Φ.dshift (.snoc Γ.dshift C0.dshift)
                    (M1.dshift.tsubst (TSub.gluePSub f0 g0))
                    (M1.dshift.tsubst (TSub.gluePSub f1 g1)) :=
                  hM1'.dshift.tsubst_cong (.snoc hΓ.dshift hC0.dshift) hsubG (subEq_gluePSub hA0 hB0 hC0 hf01 hg01)
                have hM2G02 : TyEq S Φ.dshift (.snoc Γ.dshift C0.dshift)
                    (M2.dshift.tsubst (TSub.gluePSub f0 g0))
                    (M2.dshift.tsubst (TSub.gluePSub f2 g2)) :=
                  hM2'.dshift.tsubst_cong (.snoc hΓ.dshift hC0.dshift) hsubG (subEq_gluePSub hA0 hB0 hC0 hf02 hg02)
                have hMEqG : TyEq S Φ.dshift (.snoc Γ.dshift C0.dshift)
                    (M1.dshift.tsubst (TSub.gluePSub f0 g0))
                    (M2.dshift.tsubst (TSub.gluePSub f0 g0)) :=
                  hMEq.dshift.tsubst (.snoc hΓ.dshift hC0.dshift) hsubG
                have hfg1' : HasType S Φ.dshift (.snoc Γ.dshift C0.dshift) fg1
                    (M1.dshift.tsubst (TSub.gluePSub f0 g0)) :=
                  .conv (hfg1.ctxConv1 hC0.dshift hC01.dshift) hM1G01.sym
                have hfg2' : HasType S Φ.dshift (.snoc Γ.dshift C0.dshift) fg2
                    (M1.dshift.tsubst (TSub.gluePSub f0 g0)) :=
                  .conv (hfg2.ctxConv1 hC0.dshift hC02.dshift) (hMEqG.trans hM2G02).sym
                have hfgEq := ihTm hfg1' hfg2' hfg_ok
                have hsubAppF := SubValid.appVarSub hC0 hf0
                have hsubEqF := subEq_appVarSub hC0 hf01
                have hM1L : TyWf S Φ (.snoc Γ A0) (M1.tsubst TSub.inlPSub) :=
                  hM1'.tsubst (.snoc hΓ hA0) hsubL
                have hTyF : TyEq S Φ (.snoc Γ C0)
                    ((M1.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f0))
                    ((M1.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f1)) :=
                  hM1L.tsubst_cong (.snoc hΓ hC0) hsubAppF hsubEqF
                have hFlF : TmEq S Φ (.snoc Γ C0)
                    (fl1.tsubst (TSub.appVarSub f0)) (fl1.tsubst (TSub.appVarSub f1))
                    ((M1.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f0)) :=
                  hfl1'.tsubst_cong (.snoc hΓ hC0) hsubAppF hsubEqF
                have hfg01' : TmEq S Φ (.snoc Γ C0) (fg1.dsubst1 .zero) (fl1.tsubst (TSub.appVarSub f0))
                    ((M1.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f0)) :=
                  (TmEq.conv (hfg01.ctxConv1 hC0 hC01) hTyF.sym).trans hFlF.sym
                have hsubAppG := SubValid.appVarSub hC0 hg0
                have hsubEqG := subEq_appVarSub hC0 hg01
                have hM1R : TyWf S Φ (.snoc Γ B0) (M1.tsubst TSub.inrPSub) :=
                  hM1'.tsubst (.snoc hΓ hB0) hsubR
                have hTyG : TyEq S Φ (.snoc Γ C0)
                    ((M1.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g0))
                    ((M1.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g1)) :=
                  hM1R.tsubst_cong (.snoc hΓ hC0) hsubAppG hsubEqG
                have hFrG : TmEq S Φ (.snoc Γ C0)
                    (fr1.tsubst (TSub.appVarSub g0)) (fr1.tsubst (TSub.appVarSub g1))
                    ((M1.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g0)) :=
                  hfr1'.tsubst_cong (.snoc hΓ hC0) hsubAppG hsubEqG
                have hfg11' : TmEq S Φ (.snoc Γ C0) (fg1.dsubst1 .one) (fr1.tsubst (TSub.appVarSub g0))
                    ((M1.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g0)) :=
                  (TmEq.conv (hfg11.ctxConv1 hC0 hC01) hTyG.sym).trans hFrG.sym
                have hx1' := (hxEq.hasTypes hSig).1
                have hx2' := (hxEq.hasTypes hSig).2
                have hEq2 := (TyEq.tsubst1_cong hΓ hM1' hx1' hxEq).trans ((hMEq.tsubst1 hΓ hx2').trans hT2)
                exact ⟨.pushoutRec_cong hA0 hB0 hC0 hf0 hg0 hM1' hMEq hflEq hfrEq hfgEq hfg01' hfg11' hxEq,
                  hT1, hEq2⟩
          · cases h
    · cases h
  · -- coeHit
    next H1 r1 r1' b1 =>
    split at h
    · next H2 r2 r2' b2 =>
      exact convNeutCoeHitStep_sound hSig ihTy ihTm ht hu h
    · cases h
  · -- com
    next A1 r1 r1' φ1 t1 b1 =>
    split at h
    · next A2 r2 r2' φ2 t2 b2 =>
      unfold_fast at h
      cases hcond : (entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2) with
      | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
          simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨⟨hr12, hr12'⟩, hφ12⟩ := hcond
          obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
          cases ok with
          | false => cases h
          | true =>
              cases h
              obtain ⟨hA_ok, hrest⟩ := convAnd_true hok
              obtain ⟨ht_ok, hb_ok⟩ := convAnd_true hrest
              obtain ⟨hA1, ht1, hb1, hcap1, hT1⟩ := ht.inv_com hSig
              obtain ⟨hA2, ht2, hb2, _, hT2⟩ := hu.inv_com hSig
              have hr := entailsDec_sound Φ (.ceq r1 r2) hr12
              have hr' := entailsDec_sound Φ (.ceq r1' r2') hr12'
              have hφ := cofEqDec_sound Φ φ1 φ2 hφ12
              have hAEq := ihTy hA1 hA2 hA_ok
              have ht2' : HasType S (φ1.dshift :: Φ.dshift) Γ.dshift t2 A1 :=
                (HasType.conv ht2 (hAEq.sym.faceCons _)).faceCut (faceEntails_cons_of_cofEq (cofEq_dshift (CofEq.symm hφ)))
              have hA12r : TyEq S Φ Γ (A1.dsubst1 r1) (A2.dsubst1 r2) :=
                (hA1.dsubst1_cong hr).trans (hAEq.dsubst1 r2)
              have hb2' : HasType S Φ Γ b2 (A1.dsubst1 r1) := .conv hb2 hA12r.sym
              have htEq := ihTm ht1 ht2' ht_ok
              have hbEq := ihTm hb1 hb2' hb_ok
              have hEq2 : TyEq S Φ Γ (A1.dsubst1 r1') T2 :=
                ((hA1.dsubst1_cong hr').trans (hAEq.dsubst1 r2')).trans hT2
              exact ⟨.com_cong hAEq hr hr' hφ htEq hbEq hcap1, hT1, hEq2⟩
    · cases h
  · -- fhcom
    next A1 r1 r1' φ1 t1 b1 =>
    split at h
    · next A2 r2 r2' φ2 t2 b2 =>
      unfold_fast at h
      cases hcond : (entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2) with
      | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
          simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨⟨hr12, hr12'⟩, hφ12⟩ := hcond
          obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
          cases ok with
          | false => cases h
          | true =>
              cases h
              obtain ⟨hA_ok, hrest⟩ := convAnd_true hok
              obtain ⟨ht_ok, hb_ok⟩ := convAnd_true hrest
              obtain ⟨hd1, hA1, ht1, hb1, hcap1, hT1⟩ := ht.inv_fhcom hSig
              obtain ⟨hd2, hA2, ht2, hb2, _, hT2⟩ := hu.inv_fhcom hSig
              have hr := entailsDec_sound Φ (.ceq r1 r2) hr12
              have hr' := entailsDec_sound Φ (.ceq r1' r2') hr12'
              have hφ := cofEqDec_sound Φ φ1 φ2 hφ12
              have hAEq := ihTy hA1 hA2 hA_ok
              have ht2' : HasType S (φ1.dshift :: Φ.dshift) Γ.dshift t2 T0.dshift :=
                (HasType.conv ht2 (hAEq.sym.dshift.faceCons _)).faceCut (faceEntails_cons_of_cofEq (cofEq_dshift (CofEq.symm hφ)))
              have hb2' : HasType S Φ Γ b2 T0 := .conv hb2 hAEq.sym
              have htEq := ihTm ht1 ht2' ht_ok
              have hbEq := ihTm hb1 hb2' hb_ok
              exact ⟨.fhcom_cong hd1 hd2 hAEq hr hr' hφ htEq hbEq hcap1, hT1, hAEq.trans hT2⟩
    · cases h
  · -- unglue
    next φ1 e1 B1 g1 =>
    split at h
    · next φ2 e2 B2 g2 =>
      split at h
      · split at h
        · next hmatch =>
          rcases hmatch with ⟨rfl, rfl, rfl⟩
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Tg =>
              cases h
              obtain ⟨U1, hU1, hB1, he1, hg1, hT1⟩ := ht.inv_unglue hSig
              obtain ⟨U2, _, _, _, hg2, hT2⟩ := hu.inv_unglue hSig
              obtain ⟨hgEq, hTg1, _⟩ := ihNeut hg1 hg2 hr
              exact ⟨.unglue_cong (CofEq.refl Φ φ1) hU1 (.refl hB1) (.refl he1) (.conv hgEq hTg1),
                hT1, hT2⟩
        · cases h
      · obtain ⟨ok, hc, h⟩ := CheckOutcome.bind_ok h
        cases ok with
        | false => cases h
        | true =>
          obtain ⟨hsame, hBok⟩ := convAnd_true hc
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Tg =>
              cases h
              obtain ⟨U1, hU1, hB1, he1, hg1, hT1⟩ := ht.inv_unglue hSig
              obtain ⟨U2, hU2, hB2, he2, hg2, hT2⟩ := hu.inv_unglue hSig
              obtain ⟨hgEq, hTg1, _⟩ := ihNeut hg1 hg2 hr
              obtain ⟨hφ, hj⟩ := sameEquivWith_sound hSig (Γ := Γ)
                (fun hm h => whnfTm_sound (cmp := .evaluated) hSig fuel true hm h) hsame
              have hB : TyEq S Φ Γ T0 B2 := by
                split at hBok
                · next hs => exact hs ▸ .refl hB1
                · exact ihTy hB1 hB2 hBok
              exact ⟨.unglue_cong_of_joinable hSig hφ hB hj hU1 he1 hU2 he2 (.conv hgEq hTg1) hg2,
                hT1, hB.trans hT2⟩
    · cases h
  · -- non-neutral
    cases h

private theorem conv_sound_all {S : Sig} (hSig : SigWf S) :
    ∀ fuel : Nat,
      (∀ tryFast, ConvTySound S (convTyWith tryFast fuel S)) ∧
      (∀ tryFast, ConvTmSound S (convTmWith tryFast fuel S)) ∧
      (∀ tryFast, ConvNeutSound S (convNeutWith tryFast fuel S))
  | 0 =>
      ⟨fun _ => fun _ _ h => (by simp only [convTyWith] at h; cases h),
       fun _ => fun _ _ h => (by simp only [convTmWith] at h; cases h),
       fun _ => fun _ _ h => (by simp only [convNeutWith] at h; cases h)⟩
  | fuel + 1 =>
      let ⟨ihTy, ihTm, ihNeut⟩ := conv_sound_all hSig fuel
      ⟨fun tryFast => fun hA hB h => by
         simp only [convTyWith] at h
         exact convTyStep_sound hSig tryFast fuel (ihTy tryFast) (ihTy false) (ihTm tryFast) (ihTm false)
           (ihNeut tryFast) (ihNeut false) hA hB h,
       fun tryFast => fun ht hu h => by
         simp only [convTmWith] at h
         exact convTmStep_sound hSig tryFast fuel (ihTm tryFast) (ihTm false)
           (ihNeut tryFast) (ihNeut false) ht hu h,
       fun tryFast => fun ht hu h => by
         simp only [convNeutWith] at h
         exact convNeutStep_sound hSig fuel (ihTy tryFast) (ihTm tryFast) (ihNeut tryFast) ht hu h⟩

theorem convTy_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (h : convTy fuel S Φ Γ A B = .ok true) : TyEq S Φ Γ A B :=
  (conv_sound_all hSig fuel).1 true hA hB h

theorem convTm_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (ht : HasType S Φ Γ t A) (hu : HasType S Φ Γ u A)
    (h : convTm fuel S Φ Γ t u A = .ok true) : TmEq S Φ Γ t u A :=
  (conv_sound_all hSig fuel).2.1 true ht hu h


end Feijoa.Kernel
