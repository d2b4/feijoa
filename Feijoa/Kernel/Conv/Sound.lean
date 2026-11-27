import Feijoa.Kernel.Conv.SoundTm

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

private theorem convNeutStep_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {cty : ConvTyFn} {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvNeutSound S (convNeutStep fuel S cty ctm cneut) := by
  intro d n Φ Γ t u T1 T2 T0 ht hu h
  cases t with
  | var x =>
      cases u with
      | var y =>
          dsimp only [convNeutStep] at h
          simp only [Ctx.lookupFast_eq] at h
          split at h
          · next heq =>
              subst heq; cases h
              exact ⟨.refl (.var ht.ctxWf _), ht.inv_var hSig, hu.inv_var hSig⟩
          · cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | const c1 ls1 =>
      cases u with
      | const c2 ls2 =>
          dsimp only [convNeutStep] at h
          simp only [Ty.closedShiftFast_eq] at h
          split at h
          · next heq =>
              subst heq
              obtain ⟨decl, hc, hlen1, hT1⟩ := ht.inv_const hSig
              obtain ⟨decl', hc', _, hT2⟩ := hu.inv_const hSig
              rw [hc] at h hc'
              cases hc'
              cases hcond : (decide (ls1.length = decl.levelParams) && Lvl.listEqDec ls1 ls2) with
              | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  simp only [hcond, ↓reduceIte, CheckOutcome.ok.injEq, Option.some.injEq] at h
                  subst h
                  simp only [Bool.and_eq_true] at hcond
                  have hListEq := (Lvl.listEqDec_iff _ _).mp hcond.2
                  have hT2' := (((hSig.lookup_tyWf hc).lsubst_cong hListEq).closedShift ht.ctxWf).trans hT2
                  exact ⟨.const_cong ht.ctxWf hc hlen1 hListEq, hT1, hT2'⟩
          · cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | emptyRec C1 t1 =>
      cases u with
      | emptyRec C2 t2 =>
          dsimp only [convNeutStep] at h
          simp only [Ty.tsubst1Fast_eq] at h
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | boolRec C1 t1 u0 v0 =>
      cases u with
      | boolRec C2 t2 u1 v1 =>
          dsimp only [convNeutStep] at h
          simp only [Ty.tsubst1Fast_eq] at h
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | natRec C1 z1 s1 t1 =>
      cases u with
      | natRec C2 z2 s2 t2 =>
          dsimp only [convNeutStep] at h
          simp only [Ty.tsubstFast_eq, FastTSub.toTSub] at h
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | sumRec C1 u1 v1 t1 =>
      cases u with
      | sumRec C2 u2 v2 t2 =>
          dsimp only [convNeutStep] at h
          simp only [Ty.tsubstFast_eq, FastTSub.toTSub] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Ts =>
              obtain ⟨Ts', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Ts' with
              | sum A0 B0 =>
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
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | listRec C1 z1 c1 xs1 =>
      cases u with
      | listRec C2 z2 c2 xs2 =>
          dsimp only [convNeutStep] at h
          simp only [Ty.tshiftFast_eq, Ty.listMotiveFast_eq, Ty.tsubstFast_eq, FastTSub.toTSub] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Ts =>
              obtain ⟨Ts', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Ts' with
              | list A0 =>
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
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | app f1 u1 =>
      cases u with
      | app f2 u2 =>
          dsimp only [convNeutStep] at h
          simp only [Ty.tsubst1Fast_eq] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Tf =>
              obtain ⟨Tf', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Tf' with
              | pi Dom Cod =>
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
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | fst p1 =>
      cases u with
      | fst p2 =>
          dsimp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Tp =>
              obtain ⟨Tp', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Tp' with
              | sigma Dom Cod =>
                  cases h
                  obtain ⟨A1, B1, hp1, hT1⟩ := ht.inv_fst hSig
                  obtain ⟨A2, B2, hp2, hT2⟩ := hu.inv_fst hSig
                  obtain ⟨hpEq0, hSig10, hSig20⟩ := ihNeut hp1 hp2 hr
                  obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hSig10.tyWfs hSig).1 hwh
                  have hpEq := TmEq.conv hpEq0 hWhEq
                  have hSig1 := hWhEq.sym.trans hSig10
                  have hSig2 := hWhEq.sym.trans hSig20
                  exact ⟨.fst_cong hpEq, (hSig1.sigma_inj hSig).1.trans hT1, (hSig2.sigma_inj hSig).1.trans hT2⟩
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | snd p1 =>
      cases u with
      | snd p2 =>
          dsimp only [convNeutStep] at h
          simp only [Ty.tsubst1Fast_eq] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Tp =>
              obtain ⟨Tp', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Tp' with
              | sigma Dom Cod =>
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
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | papp p1 r1 =>
      cases u with
      | papp p2 r2 =>
          dsimp only [convNeutStep] at h
          simp only [Ty.dsubst1Fast_eq] at h
          cases hrDec : entailsDec d Φ (.ceq r1 r2) with
          | false => simp only [hrDec, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hrDec, ↓reduceIte] at h
              obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
              cases res with
              | none => cases h
              | some Tp =>
                  obtain ⟨Tp', hwh, h⟩ := CheckOutcome.bind_ok h
                  cases Tp' with
                  | pathP Body a0 a1 =>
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
                  | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | s1Rec C1 b1 l1 x1 =>
      cases u with
      | s1Rec C2 b2 l2 x2 =>
          dsimp only [convNeutStep] at h
          simp only [Ty.tsubst1Fast_eq, Ctx.dshiftFast_eq, Ty.dshiftFast_eq] at h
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | suspRec C1 n1 s1 m1 x1 =>
      cases u with
      | suspRec C2 n2 s2 m2 x2 =>
          dsimp only [convNeutStep] at h
          simp only [Ctx.dshiftFast_eq, Ty.dshiftFast_eq, Ty.tsubstFast_eq, FastTSub.toTSub] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Ts =>
              obtain ⟨Ts', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Ts' with
              | susp A0 =>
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
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | coeSusp A1 r1 r1' b1 =>
      cases u with
      | coeSusp A2 r2 r2' b2 =>
          dsimp only [convNeutStep] at h
          simp only [Ctx.dshiftFast_eq, Ty.dsubst1Fast_eq] at h
          cases hcond : (entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2')) with
          | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨hr12, hr12'⟩ := hcond
              obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
              cases ok with
              | false => cases h
              | true =>
                  cases h
                  obtain ⟨hA_ok, hb_ok⟩ := convAnd_true hok
                  obtain ⟨hA1, hb1, hT1⟩ := ht.inv_coeSusp hSig
                  obtain ⟨hA2, hb2, hT2⟩ := hu.inv_coeSusp hSig
                  have hr := entailsDec_sound Φ (.ceq r1 r2) hr12
                  have hr' := entailsDec_sound Φ (.ceq r1' r2') hr12'
                  have hAEq := ihTy hA1 hA2 hA_ok
                  have hA12r : TyEq S Φ Γ (A1.dsubst1 r1) (A2.dsubst1 r2) :=
                    (hA1.dsubst1_cong hr).trans (hAEq.dsubst1 r2)
                  have hb2' : HasType S Φ Γ b2 (.susp (A1.dsubst1 r1)) := .conv hb2 (TyEq.susp hA12r).sym
                  have hbEq := ihTm hb1 hb2' hb_ok
                  have hEq2 : TyEq S Φ Γ (.susp (A1.dsubst1 r1')) T2 :=
                    (TyEq.susp ((hA1.dsubst1_cong hr').trans (hAEq.dsubst1 r2'))).trans hT2
                  exact ⟨.coeSusp_cong hAEq hr hr' hbEq, hT1, hEq2⟩
      | _ => dsimp only [convNeutStep] at h; cases h
  | truncRec C1 f1 sq1 x1 =>
      cases u with
      | truncRec C2 f2 sq2 x2 =>
          dsimp only [convNeutStep] at h
          simp only [Ty.tsubstFast_eq, FastTSub.toTSub] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Ts =>
              obtain ⟨Ts', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Ts' with
              | trunc A0 =>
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
                        (ihTm hsq1' hsq2' hsq_ok) hxEq, hT1, hEq2⟩
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | coeTrunc A1 r1 r1' b1 =>
      cases u with
      | coeTrunc A2 r2 r2' b2 =>
          dsimp only [convNeutStep] at h
          simp only [Ctx.dshiftFast_eq, Ty.dsubst1Fast_eq] at h
          cases hcond : (entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2')) with
          | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨hr12, hr12'⟩ := hcond
              obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
              cases ok with
              | false => cases h
              | true =>
                  cases h
                  obtain ⟨hA_ok, hb_ok⟩ := convAnd_true hok
                  obtain ⟨hA1, hb1, hT1⟩ := ht.inv_coeTrunc hSig
                  obtain ⟨hA2, hb2, hT2⟩ := hu.inv_coeTrunc hSig
                  have hr := entailsDec_sound Φ (.ceq r1 r2) hr12
                  have hr' := entailsDec_sound Φ (.ceq r1' r2') hr12'
                  have hAEq := ihTy hA1 hA2 hA_ok
                  have hA12r : TyEq S Φ Γ (A1.dsubst1 r1) (A2.dsubst1 r2) :=
                    (hA1.dsubst1_cong hr).trans (hAEq.dsubst1 r2)
                  have hb2' : HasType S Φ Γ b2 (.trunc (A1.dsubst1 r1)) := .conv hb2 (TyEq.trunc hA12r).sym
                  have hbEq := ihTm hb1 hb2' hb_ok
                  have hEq2 : TyEq S Φ Γ (.trunc (A1.dsubst1 r1')) T2 :=
                    (TyEq.trunc ((hA1.dsubst1_cong hr').trans (hAEq.dsubst1 r2'))).trans hT2
                  exact ⟨.coeTrunc_cong hAEq hr hr' hbEq, hT1, hEq2⟩
      | _ => dsimp only [convNeutStep] at h; cases h
  | idRec A1 a01 C1 d1 e1 =>
      cases u with
      | idRec A2 a02 C2 d2 e2 =>
          dsimp only [convNeutStep] at h
          simp only [Ty.tshiftFast_eq, Tm.tshiftFast_eq, Ty.tsubst2Fast_eq] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Te =>
              obtain ⟨Te', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Te' with
              | id A0 a0_0 a1 =>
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
                      have hdEq := ihTm hd1 hd2' hd_ok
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
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | coeId A1 a01 a11 r1 r1' b1 =>
      cases u with
      | coeId A2 a02 a12 r2 r2' b2 =>
          dsimp only [convNeutStep] at h
          simp only [Ctx.dshiftFast_eq, Ty.dsubst1Fast_eq, Tm.dsubst1Fast_eq] at h
          cases hcond : (entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2')) with
          | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨hr12, hr12'⟩ := hcond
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
                  have hr := entailsDec_sound Φ (.ceq r1 r2) hr12
                  have hr' := entailsDec_sound Φ (.ceq r1' r2') hr12'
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | com A1 r1 r1' φ1 t1 b1 =>
      cases u with
      | com A2 r2 r2' φ2 t2 b2 =>
          dsimp only [convNeutStep] at h
          simp only [Ctx.dshiftFast_eq, Ty.dsubst1Fast_eq] at h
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | fhcom A1 r1 r1' φ1 t1 b1 =>
      cases u with
      | fhcom A2 r2 r2' φ2 t2 b2 =>
          dsimp only [convNeutStep] at h
          simp only [Ctx.dshiftFast_eq, Ty.dshiftFast_eq] at h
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | unglue φ1 e1 B1 g1 =>
      cases u with
      | unglue φ2 e2 B2 g2 =>
          dsimp only [convNeutStep] at h
          split at h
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | tt | true | false | zero | natLit _ | succ _ | inl _ | inr _ | lam _ _ | pair _ _ | plam _
  | abort | split _ _ _ _ | ann _ _
  | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
  | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _ | cGlue _ _ _ _ | lift _ | glueTm _ _ _ _ _ _
  | nil | cons _ _ | cList _ | base | loop _ | cS1 _
  | north | south | merid _ _ | cSusp _ | inTrunc _ | squash _ _ _ | cTrunc _
  | idIn _ _ | cId _ _ _ =>
      dsimp only [convNeutStep] at h; cases h

private theorem conv_sound_all {S : Sig} (hSig : SigWf S) :
    ∀ fuel : Nat,
      ConvTySound S (convTy fuel S) ∧
      ConvTmSound S (convTm fuel S) ∧
      ConvNeutSound S (convNeut fuel S)
  | 0 =>
      ⟨fun _ _ h => (by simp only [convTy] at h; cases h),
       fun _ _ h => (by simp only [convTm] at h; cases h),
       fun _ _ h => (by simp only [convNeut] at h; cases h)⟩
  | fuel + 1 =>
      let ⟨ihTy, ihTm, ihNeut⟩ := conv_sound_all hSig fuel
      ⟨fun hA hB h => by
         simp only [convTy] at h
         split at h
         · next heq => subst heq; exact .refl hA
         · exact convTyStep_sound hSig fuel ihTy ihTm ihNeut hA hB h,
       fun ht hu h => by
         simp only [convTm] at h
         split at h
         · next heq => subst heq; exact .refl ht
         · exact convTmStep_sound hSig fuel ihTm ihNeut ht hu h,
       fun ht hu h => by
         simp only [convNeut] at h
         exact convNeutStep_sound hSig fuel ihTy ihTm ihNeut ht hu h⟩

theorem convTy_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (h : convTy fuel S Φ Γ A B = .ok true) : TyEq S Φ Γ A B :=
  (conv_sound_all hSig fuel).1 hA hB h

theorem convTm_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (ht : HasType S Φ Γ t A) (hu : HasType S Φ Γ u A)
    (h : convTm fuel S Φ Γ t u A = .ok true) : TmEq S Φ Γ t u A :=
  (conv_sound_all hSig fuel).2.1 ht hu h


end Feijoa.Kernel
