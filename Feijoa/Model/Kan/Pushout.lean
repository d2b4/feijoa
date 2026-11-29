import Feijoa.Model.Kan.Quot

/-!
# Kan Fibrancy & Homogeneous Composition for Homotopy Pushouts (`Feijoa.Model.Kan.Pushout`)

Proves:
- `glueP_ok`, `glueP_zero_eq`, `glueP_one_eq`
- `fhcom_pushout_ok`, `fhcom_pushout_refl_eq`, `fhcom_pushout_face_eq`
- `fhcomFill_pushout_ok`, `fhcomFill_pushout_dsubst1`, `fhcomFill_pushout_at_r`, `fhcomFill_pushout_face`
- `coePushout_refl_eq`, `coePushout_refl_res`, `coePushout_inlP_eq`, `coePushout_inrP_eq`,
  `coePushoutGlueReduct_ok`, `coePushout_glueP_eq`, `coePushout_ok`, `coePushout_fhcom_eq`
- `comPushoutReduct_ok`, `kanTy_pushout`
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Glue Path Constructors & Endpoints -/

private theorem arrow_sym_apply {S : Sig} {d k m : Nat} {RC RA : CubPer d} {ψ : DSub k d} {f1 f2 : Tm k 0}
    (hAv : PerValid S RA) (hCv : PerValid S RC) (h : (ArrowPer RC RA).rel ψ f1 f2)
    (τ : DSub m k) {a1 a2 : Tm m 0} (ha : RC.rel (DSub.comp τ ψ) a1 a2) :
    RA.rel (DSub.comp τ ψ) (.app (f2.dsubst τ) a1) (.app (f1.dsubst τ) a2) :=
  hAv.sym (h τ a2 a1 (hCv.sym ha))

private theorem arrow_trans_apply {S : Sig} {d k m : Nat} {RC RA : CubPer d} {ψ : DSub k d} {f1 f2 f3 : Tm k 0}
    (hAv : PerValid S RA) (hCv : PerValid S RC)
    (h1 : (ArrowPer RC RA).rel ψ f1 f2) (h2 : (ArrowPer RC RA).rel ψ f2 f3)
    (τ : DSub m k) {a1 a2 : Tm m 0} (ha : RC.rel (DSub.comp τ ψ) a1 a2) :
    RA.rel (DSub.comp τ ψ) (.app (f1.dsubst τ) a1) (.app (f3.dsubst τ) a2) :=
  hAv.trans (h1 τ a1 a1 (hCv.refl_left ha)) (h2 τ a1 a2 ha)

private theorem arrow_res_sub {d k m q : Nat} {RC RA : CubPer d} {ψ : DSub k d} {f1 : Tm k 0} {f : Tm d 0}
    (τ : DSub m k) (h : (ArrowPer RC RA).rel ψ f1 (f.dsubst ψ))
    (ρ : DSub q m) {a1 a2 : Tm q 0} (ha : RC.rel (DSub.comp ρ (DSub.comp τ ψ)) a1 a2) :
    RA.rel (DSub.comp ρ (DSub.comp τ ψ)) (.app ((f1.dsubst τ).dsubst ρ) a1)
      (.app ((f.dsubst (DSub.comp τ ψ)).dsubst ρ) a2) := by
  have h0 := h (DSub.comp ρ τ) a1 a2 (by rwa [← DSub.comp_assoc])
  simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0

private theorem dsubExt_0 {m k : Nat} (τ : DSub m k) (u : Dim m) :
    (Dim.var (0 : Fin (k + 1))).subst (dsubExt τ u) = u := rfl

theorem glueP_ok {S : Sig} {d k : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hAv : PerValid S RA) (hBv : PerValid S RB) (hCv : PerValid S RC)
    {ψ : DSub k d} {f1 f2 g1 g2 c1 c2 : Tm k 0} (r : Dim k)
    (hf1 : (ArrowPer RC RA).rel ψ f1 (f.dsubst ψ))
    (hf2 : (ArrowPer RC RA).rel ψ f2 (f.dsubst ψ))
    (hg1 : (ArrowPer RC RB).rel ψ g1 (g.dsubst ψ))
    (hg2 : (ArrowPer RC RB).rel ψ g2 (g.dsubst ψ))
    (hc : RC.rel ψ c1 c2) :
    PushoutRel S RA RB RC f g ψ (.glueP f1 g1 c1 r) (.glueP f2 g2 c2 r) := by
  cases r with
  | zero =>
    have hf12 : (ArrowPer RC RA).rel ψ f1 f2 :=
      fun {_} τ _ _ ha => arrow_trans_apply hAv hCv hf1 (fun {_} ρ _ _ hb => arrow_sym_apply hAv hCv hf2 ρ hb) τ ha
    have happ : RA.rel ψ (.app f1 c1) (.app f2 c2) := by
      have h := hf12 DSub.id c1 c2 (by rwa [DSub.id_comp])
      rwa [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h
    refine .coh_exp (.inlP happ) fun ρ => ?_
    have h1 := hAv.res ρ (hAv.refl_left happ)
    have h2 := hAv.res ρ (hAv.refl_right happ)
    simp only [Tm.dsubst] at h1 h2 ⊢
    exact .mk (.single (.glueP_zero _ _ _)) (.single (.glueP_zero _ _ _)) (.inlP h1) (.inlP h2)
  | one =>
    have hg12 : (ArrowPer RC RB).rel ψ g1 g2 :=
      fun {_} τ _ _ ha => arrow_trans_apply hBv hCv hg1 (fun {_} ρ _ _ hb => arrow_sym_apply hBv hCv hg2 ρ hb) τ ha
    have happ : RB.rel ψ (.app g1 c1) (.app g2 c2) := by
      have h := hg12 DSub.id c1 c2 (by rwa [DSub.id_comp])
      rwa [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h
    refine .coh_exp (.inrP happ) fun ρ => ?_
    have h1 := hBv.res ρ (hBv.refl_left happ)
    have h2 := hBv.res ρ (hBv.refl_right happ)
    simp only [Tm.dsubst] at h1 h2 ⊢
    exact .mk (.single (.glueP_one _ _ _)) (.single (.glueP_one _ _ _)) (.inrP h1) (.inrP h2)
  | var i => exact .glueP i hf1 hf2 hg1 hg2 hc

theorem glueP_zero_eq {S : Sig} {d k : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hAv : PerValid S RA) {ψ : DSub k d} {f0 g0 c : Tm k 0}
    (happ : RA.rel ψ (.app f0 c) (.app f0 c)) :
    PushoutRel S RA RB RC f g ψ (.glueP f0 g0 c .zero) (.inlP (.app f0 c)) := by
  refine .coh_exp (.inlP happ) fun ρ => ?_
  have h1 := hAv.res ρ happ
  simp only [Tm.dsubst] at h1 ⊢
  exact .mk (.single (.glueP_zero _ _ _)) .refl (.inlP h1) (.inlP h1)

theorem glueP_one_eq {S : Sig} {d k : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hBv : PerValid S RB) {ψ : DSub k d} {f0 g0 c : Tm k 0}
    (happ : RB.rel ψ (.app g0 c) (.app g0 c)) :
    PushoutRel S RA RB RC f g ψ (.glueP f0 g0 c .one) (.inrP (.app g0 c)) := by
  refine .coh_exp (.inrP happ) fun ρ => ?_
  have h1 := hBv.res ρ happ
  simp only [Tm.dsubst] at h1 ⊢
  exact .mk (.single (.glueP_one _ _ _)) .refl (.inrP h1) (.inrP h1)

/-! ## 2. Formal Homogeneous Composition (`fhcom`) & Fillers in `Pushout` -/

theorem fhcom_pushout_ok {S : Sig} {d k : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hAv : PerValid S RA) (hBv : PerValid S RB) (hCv : PerValid S RC)
    {ψ : DSub k d} {A1 A2 B1 B2 C1 C2 : Ty k 0} {f1 f2 g1 g2 : Tm k 0}
    {r r' : Dim k} {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
      PushoutRel S RA RB RC f g (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)))
    (ha : PushoutRel S RA RB RC f g ψ a1 a2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      PushoutRel S RA RB RC f g (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) :
    PushoutRel S RA RB RC f g ψ
      (.fhcom (.pushout A1 B1 C1 f1 g1) r r' φ1 t1 a1)
      (.fhcom (.pushout A2 B2 C2 f2 g2) r r' φ2 t2 a2) := by
  have hbd2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      PushoutRel S RA RB RC f g (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ) := by
    intro m τ hτ
    have ht12 : PushoutRel S RA RB RC f g (DSub.comp τ ψ)
        ((t1.dsubst1 r).dsubst τ) ((t2.dsubst1 r).dsubst τ) := by
      rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single]
      exact ht τ (r.subst τ) hτ
    exact ht12.sym.trans ((hbd τ hτ).trans (ha.res hAv hBv hCv τ))
  by_cases hrr : r = r'
  · refine .coh_exp ha fun ρ => ?_
    have hrrρ : r.subst ρ = r'.subst ρ := congrArg (Dim.subst ρ) hrr
    exact .mk (.single (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ hrrρ))
      (.single (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ hrrρ))
      (ha.res hAv hBv hCv ρ).refl_left (ha.res hAv hBv hCv ρ).refl_right
  · cases hc : cofEvalId φ1 with
    | false => exact .fhcom hrr hc hφ ht ha hbd hbd2
    | true =>
      have hsat1 : CofSat DSub.id φ1 := (cofEvalId_iff φ1).mp hc
      have ht12 : PushoutRel S RA RB RC f g ψ (t1.dsubst1 r') (t2.dsubst1 r') := by
        have h0 := ht DSub.id r' hsat1
        rw [DSub.id_comp, dsubExt_id] at h0
        exact h0
      refine .coh_exp ht12 fun ρ => ?_
      have hsat1ρ : CofSat ρ φ1 := by simpa only [DSub.comp_id] using cofSat_mono ρ DSub.id φ1 hsat1
      have hsat2ρ : CofSat ρ φ2 := (hφ ρ).mp hsat1ρ
      by_cases hrrρ : r.subst ρ = r'.subst ρ
      · have h1eq : (t1.dsubst1 r').dsubst ρ = (t1.dsubst1 r).dsubst ρ := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrρ]
        have h2eq : (t2.dsubst1 r').dsubst ρ = (t2.dsubst1 r).dsubst ρ := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrρ]
        refine .mk (.single (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ hrrρ))
          (.single (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ hrrρ)) ?_ ?_
        · rw [h1eq]; exact (hbd ρ hsat1ρ).sym
        · rw [h2eq]; exact (hbd2 ρ hsat1ρ).sym
      · have hc1 : cofEvalId (φ1.dsubst ρ) = true := (cofEvalId_dsubst_iff ρ φ1).mpr hsat1ρ
        have hc2 : cofEvalId (φ2.dsubst ρ) = true := (cofEvalId_dsubst_iff ρ φ2).mpr hsat2ρ
        have hs1 : Steps S ((Tm.fhcom (.pushout A1 B1 C1 f1 g1) r r' φ1 t1 a1).dsubst ρ)
            ((t1.dsubst1 r').dsubst ρ) := by
          simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
          exact .single (.fhcom_pushout_face _ _ _ _ _ _ _ _ _ _ hrrρ hc1)
        have hs2 : Steps S ((Tm.fhcom (.pushout A2 B2 C2 f2 g2) r r' φ2 t2 a2).dsubst ρ)
            ((t2.dsubst1 r').dsubst ρ) := by
          simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
          exact .single (.fhcom_pushout_face _ _ _ _ _ _ _ _ _ _ hrrρ hc2)
        exact .mk hs1 hs2 (ht12.res hAv hBv hCv ρ).refl_left (ht12.res hAv hBv hCv ρ).refl_right

theorem fhcom_pushout_refl_eq {S : Sig} {d k : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hAv : PerValid S RA) (hBv : PerValid S RB) (hCv : PerValid S RC)
    {ψ : DSub k d} {A B C : Ty k 0} {f0 g0 : Tm k 0} {r r' : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0}
    (hrr : r = r') (ha : PushoutRel S RA RB RC f g ψ a a) :
    PushoutRel S RA RB RC f g ψ (.fhcom (.pushout A B C f0 g0) r r' φ t a) a :=
  .coh_exp ha fun ρ =>
    .mk (.single (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ (congrArg (Dim.subst ρ) hrr))) .refl
      (ha.res hAv hBv hCv ρ) (ha.res hAv hBv hCv ρ)

theorem fhcom_pushout_face_eq {S : Sig} {d k : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hAv : PerValid S RA) (hBv : PerValid S RB) (hCv : PerValid S RC)
    {ψ : DSub k d} {A B C : Ty k 0} {f0 g0 : Tm k 0} {r r' : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0}
    (hφ : CofSat DSub.id φ)
    (ht : PushoutRel S RA RB RC f g ψ (t.dsubst1 r') (t.dsubst1 r'))
    (hbd : ∀ {m : Nat} (ρ : DSub m k), r.subst ρ = r'.subst ρ →
      PushoutRel S RA RB RC f g (DSub.comp ρ ψ) (a.dsubst ρ) ((t.dsubst1 r').dsubst ρ)) :
    PushoutRel S RA RB RC f g ψ (.fhcom (.pushout A B C f0 g0) r r' φ t a) (t.dsubst1 r') := by
  refine .coh_exp ht fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · exact .mk (.single (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ hrrρ)) .refl
      (hbd ρ hrrρ) (ht.res hAv hBv hCv ρ)
  · have hsatρ : CofSat ρ φ := by simpa only [DSub.comp_id] using cofSat_mono ρ DSub.id φ hφ
    have hc : cofEvalId (φ.dsubst ρ) = true := (cofEvalId_dsubst_iff ρ φ).mpr hsatρ
    have hs1 : Steps S ((Tm.fhcom (.pushout A B C f0 g0) r r' φ t a).dsubst ρ)
        ((t.dsubst1 r').dsubst ρ) := by
      simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
      exact .single (.fhcom_pushout_face _ _ _ _ _ _ _ _ _ _ hrrρ hc)
    exact .mk hs1 .refl (ht.res hAv hBv hCv ρ) (ht.res hAv hBv hCv ρ)

theorem fhcomFill_pushout_ok {S : Sig} {d k : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hAv : PerValid S RA) (hBv : PerValid S RB) (hCv : PerValid S RC)
    {ψ : DSub k d} {A1 A2 B1 B2 C1 C2 : Ty k 0} {f1 f2 g1 g2 : Tm k 0}
    {r : Dim k} {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
      PushoutRel S RA RB RC f g (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)))
    (ha : PushoutRel S RA RB RC f g ψ a1 a2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      PushoutRel S RA RB RC f g (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) :
    PushoutRel S RA RB RC f g (DSub.comp DSub.shift ψ)
      (fhcomFill (.pushout A1 B1 C1 f1 g1) r φ1 t1 a1)
      (fhcomFill (.pushout A2 B2 C2 f2 g2) r φ2 t2 a2) := by
  refine fhcom_pushout_ok hAv hBv hCv
    (fun τ => by simp only [Cof.dshift, cofSat_dsubst]; exact hφ (DSub.comp τ DSub.shift))
    (fun τ s hτ => by
      simp only [Cof.dshift, cofSat_dsubst] at hτ
      rw [Tm.dsubst_comp, Tm.dsubst_comp, dsub_dsubExt_comp_wk1, DSub.comp_assoc]
      exact ht (DSub.comp τ DSub.shift) s hτ)
    (ha.res hAv hBv hCv DSub.shift)
    (fun τ hτ => by
      simp only [Cof.dshift, cofSat_dsubst] at hτ
      have h0 : ((t1.dsubst DSub.wk1).dsubst1 r.dshift).dsubst τ =
          (t1.dsubst1 r).dsubst (DSub.comp τ DSub.shift) := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_dshift_wk1, DSub.comp_assoc]
      have h1 : (a1.dshift).dsubst τ = a1.dsubst (DSub.comp τ DSub.shift) := by
        simp only [Tm.dshift, Tm.dsubst_comp]
      rw [h0, h1, DSub.comp_assoc]
      exact hbd (DSub.comp τ DSub.shift) hτ)

theorem fhcomFill_pushout_dsubst1 {d n : Nat} (A B C : Ty d n) (f g : Tm d n)
    (r s : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (fhcomFill (.pushout A B C f g) r φ t a).dsubst1 s =
      .fhcom (.pushout A B C f g) r s φ t a := by
  simp only [fhcomFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dshift, Tm.dshift,
    Ty.dsubst_comp, Tm.dsubst_comp, Cof.dshift, Cof.dsubst_comp, Dim.dshift, Dim.subst_comp,
    DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id, Cof.dsubst_id, Dim.subst_id,
    Dim.subst_var, DSub.single, Fin.cases_zero, dsub_lift_single_wk1]

theorem fhcomFill_pushout_at_r {S : Sig} {d k : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hAv : PerValid S RA) (hBv : PerValid S RB) (hCv : PerValid S RC)
    {ψ : DSub k d} {A B C : Ty k 0} {f0 g0 : Tm k 0} {r : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0} (ha : PushoutRel S RA RB RC f g ψ a a) :
    PushoutRel S RA RB RC f g ψ ((fhcomFill (.pushout A B C f0 g0) r φ t a).dsubst1 r) a := by
  rw [fhcomFill_pushout_dsubst1]
  exact fhcom_pushout_refl_eq hAv hBv hCv rfl ha

theorem fhcomFill_pushout_face {S : Sig} {d m k : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hAv : PerValid S RA) (hBv : PerValid S RB) (hCv : PerValid S RC)
    {ψ : DSub k d} {A B C : Ty k 0} {f0 g0 : Tm k 0} {r : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0}
    (τ : DSub m k) (hτ : CofSat τ φ)
    (ht : ∀ {p : Nat} (ρ : DSub p m) (s : Dim p),
      PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp τ ψ))
        (t.dsubst (dsubExt (DSub.comp ρ τ) s)) (t.dsubst (dsubExt (DSub.comp ρ τ) s)))
    (hbd : ∀ {p : Nat} (ρ : DSub p m),
      PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp τ ψ))
        ((t.dsubst1 r).dsubst (DSub.comp ρ τ)) (a.dsubst (DSub.comp ρ τ))) :
    PushoutRel S RA RB RC f g (DSub.comp (DSub.lift τ) (DSub.comp DSub.shift ψ))
      ((fhcomFill (.pushout A B C f0 g0) r φ t a).dsubst (DSub.lift τ))
      (t.dsubst (DSub.lift τ)) := by
  have htLift : PushoutRel S RA RB RC f g (DSub.comp (DSub.lift τ) (DSub.comp DSub.shift ψ))
      (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)) := by
    have h0 := ht DSub.shift (.var 0)
    have hSub : dsubExt (DSub.comp DSub.shift τ) (.var 0) = DSub.lift τ := by
      funext i; refine Fin.cases rfl (fun j => ?_) i
      simp only [dsubExt, DSub.comp, DSub.lift, DSub.shift, DSub.single, Fin.cases_succ, Dim.subst]
      cases τ j <;> rfl
    rw [hSub] at h0
    have hPsi : DSub.comp DSub.shift (DSub.comp τ ψ) =
        DSub.comp (DSub.lift τ) (DSub.comp DSub.shift ψ) := by
      rw [DSub.comp_assoc, DSub.comp_assoc, ← DSub.shift_lift]
    rwa [hPsi] at h0
  refine .coh_exp htLift fun {p} ρ => ?_
  have hSubLift : DSub.comp ρ (DSub.lift τ) = dsubExt (DSub.comp ρ (DSub.comp DSub.shift τ)) (ρ 0) := by
    funext i; refine Fin.cases rfl (fun j => ?_) i
    simp only [DSub.comp, DSub.lift, dsubExt, DSub.shift, DSub.single, Fin.cases_succ, Dim.subst]
    cases τ j with
    | zero => rfl
    | one => rfl
    | var l => dsimp only; cases ρ l.succ <;> rfl
  have hSatρ : CofSat ρ (φ.dshift.dsubst (DSub.lift τ)) := by
    rw [Cof.dshift, cofSat_dsubst, cofSat_dsubst, ← DSub.comp_assoc, DSub.shift_lift, DSub.comp_assoc]
    exact cofSat_mono (DSub.comp ρ DSub.shift) τ φ hτ
  have hrSub : (r.dshift.subst (DSub.lift τ)).subst ρ = r.subst (DSub.comp (DSub.comp ρ DSub.shift) τ) := by
    simp only [Dim.dshift, Dim.subst_comp, DSub.comp_assoc, DSub.shift_lift]
  have h0Sub : ((Dim.var (0 : Fin (k + 1))).subst (DSub.lift τ)).subst ρ = ρ 0 := by
    simp only [Dim.subst, DSub.lift, Fin.cases_zero]
  by_cases hrrρ : (r.dshift.subst (DSub.lift τ)).subst ρ = ((Dim.var (0 : Fin (k + 1))).subst (DSub.lift τ)).subst ρ
  · have hEqR : r.subst (DSub.comp (DSub.comp ρ DSub.shift) τ) = ρ 0 := by
      rw [← hrSub, ← h0Sub]; exact hrrρ
    have hPsi : DSub.comp ρ (DSub.comp (DSub.lift τ) (DSub.comp DSub.shift ψ)) =
        DSub.comp (DSub.comp ρ DSub.shift) (DSub.comp τ ψ) := by
      rw [DSub.comp_assoc (DSub.lift τ), DSub.shift_lift, DSub.comp_assoc, DSub.comp_assoc, DSub.comp_assoc]
    have hEqA : ((a.dshift.dsubst (DSub.lift τ)).dsubst ρ) = a.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ) := by
      simp only [Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc, DSub.shift_lift]
    have hEqT : ((t.dsubst (DSub.lift τ)).dsubst ρ) = (t.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ) := by
      rw [Tm.dsubst_comp, hSubLift, ← hEqR, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single, DSub.comp_assoc]
    have hStep : Steps S (((fhcomFill (.pushout A B C f0 g0) r φ t a).dsubst (DSub.lift τ)).dsubst ρ)
        ((a.dshift.dsubst (DSub.lift τ)).dsubst ρ) := by
      simp only [fhcomFill, Tm.dsubst]
      exact .single (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ hrrρ)
    refine .mk hStep .refl ?_ (htLift.res hAv hBv hCv ρ)
    rw [hEqA, hEqT, hPsi]
    exact (hbd (DSub.comp ρ DSub.shift)).sym
  · have hc : cofEvalId ((φ.dshift.dsubst (DSub.lift τ)).dsubst ρ) = true :=
      (cofEvalId_dsubst_iff ρ _).mpr hSatρ
    have hStep : Steps S (((fhcomFill (.pushout A B C f0 g0) r φ t a).dsubst (DSub.lift τ)).dsubst ρ)
        ((t.dsubst (DSub.lift τ)).dsubst ρ) := by
      have hTarget : (((t.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift τ))).dsubst (DSub.lift ρ)).dsubst1
          (((Dim.var (0 : Fin (k + 1))).subst (DSub.lift τ)).subst ρ) =
          (t.dsubst (DSub.lift τ)).dsubst ρ := by
        rw [h0Sub]
        simp only [Tm.dsubst1, Tm.dsubst_comp]
        congr 1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [DSub.comp, DSub.wk1, DSub.lift, DSub.single, Fin.cases_zero, Dim.subst]
        · simp only [DSub.comp, DSub.wk1, DSub.lift, DSub.single, Fin.cases_succ, Dim.subst]
          cases τ j with
          | zero => rfl
          | one => rfl
          | var l =>
            simp only [DSub.shift, Fin.cases_succ]
            cases ρ l.succ <;> rfl
      rw [← hTarget]
      simp only [fhcomFill, Tm.dsubst, Ty.dsubst]
      exact .single (.fhcom_pushout_face _ _ _ _ _ _ _ _ _ _ hrrρ hc)
    exact .mk hStep .refl (htLift.res hAv hBv hCv ρ) (htLift.res hAv hBv hCv ρ)

/-! ## 3. Pushout Coercion (`coePushout`) Reductions & Soundness -/

theorem coePushout_refl_eq {S : Sig} {d k : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hAv : PerValid S RA) (hBv : PerValid S RB) (hCv : PerValid S RC)
    {σ : DSub (k + 1) d} {A B C : Ty (k + 1) 0} {f0 g0 : Tm (k + 1) 0}
    {r r' : Dim k} {b : Tm k 0}
    (hrr : r = r') (hb : PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ) b b) :
    PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ) (.coePushout A B C f0 g0 r r' b) b :=
  .coh_exp hb fun ρ =>
    .mk (.single (.coePushout_refl _ _ _ _ _ _ _ _ (congrArg (Dim.subst ρ) hrr))) .refl
      (hb.res hAv hBv hCv ρ) (hb.res hAv hBv hCv ρ)

theorem coePushout_refl_res {S : Sig} {d k m : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hAv : PerValid S RA) (hBv : PerValid S RB) (hCv : PerValid S RC)
    {σ : DSub (k + 1) d} (τ : DSub m k) {A B C : Ty (k + 1) 0} {f0 g0 : Tm (k + 1) 0}
    {r r' : Dim k} {b : Tm k 0}
    (hrr : r.subst τ = r'.subst τ)
    (hb : PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ) (b.dsubst τ)) :
    PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r') σ))
      (.coePushout (A.dsubst (DSub.lift τ)) (B.dsubst (DSub.lift τ)) (C.dsubst (DSub.lift τ))
        (f0.dsubst (DSub.lift τ)) (g0.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (b.dsubst τ))
      (b.dsubst τ) := by
  have h0 := coePushout_refl_eq hAv hBv hCv (σ := DSub.comp (DSub.lift τ) σ)
    (A := A.dsubst (DSub.lift τ)) (B := B.dsubst (DSub.lift τ)) (C := C.dsubst (DSub.lift τ))
    (f0 := f0.dsubst (DSub.lift τ)) (g0 := g0.dsubst (DSub.lift τ))
    hrr (by rw [← dsub_comp_single_lift_eq]; exact hb)
  rwa [← dsub_comp_single_lift_eq] at h0

private theorem coe_of_kan_p {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hKA0 : KanTy S l A10 A20 RA)
    {σ : DSub (k + 1) d} {A1 A2 : Ty (k + 1) 0}
    (hA1 : SemTyAt S l A1 (A10.dsubst σ) (RA.res σ))
    (hA2 : SemTyAt S l A2 (A20.dsubst σ) (RA.res σ))
    {r r' : Dim k} {a1 a2 : Tm k 0}
    (ha : RA.rel (DSub.comp (DSub.single r) σ) a1 a2) :
    RA.rel (DSub.comp (DSub.single r') σ) (Tm.coe A1 r r' a1) (Tm.coe A2 r r' a2) :=
  hKA0 σ hA1 hA2 r r' .cbot .cbot .abort .abort a1 a2
    (fun _ => Iff.rfl)
    (fun _ hbot => absurd hbot (by simp [CofSat]))
    ha
    (fun _ hbot => absurd hbot (by simp [CofSat]))

theorem coePushout_inlP_eq {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {RA RB RC : CubPer d}
    {f g : Tm d 0}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    {σ : DSub (k + 1) d} {A B C : Ty (k + 1) 0} {f0 g0 : Tm (k + 1) 0}
    (hA : SemTyAt S l A (A10.dsubst σ) (RA.res σ))
    (r r' : Dim k) {a : Tm k 0}
    (ha : RA.rel (DSub.comp (DSub.single r) σ) a a) :
    PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (.coePushout A B C f0 g0 r r' (.inlP a)) (.inlP (Tm.coe A r r' a)) := by
  have hAv := semTyAt_valid hA0
  have hA2 : SemTyAt S l A (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA (semTyAt_dsubst σ hA0)
  have hCoe : RA.rel (DSub.comp (DSub.single r') σ) (Tm.coe A r r' a) (Tm.coe A r r' a) :=
    coe_of_kan_p hKA0 hA hA2 ha
  refine .coh_exp (.inlP hCoe) fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
    have haρ : RA.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (a.dsubst ρ) (a.dsubst ρ) := by
      rw [← hEqSub]; exact hAv.res ρ ha
    have hCoeRefl : RA.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        ((Tm.coe A r r' a).dsubst ρ) (a.dsubst ρ) := by
      have h0 := com_refl_eq (hAv.res_valid (DSub.comp (DSub.lift ρ) σ))
        (A := A.dsubst (DSub.lift ρ)) (r := r.subst ρ) (r' := r'.subst ρ)
        (φ := .cbot) (t := .abort) (b := a.dsubst ρ) hrrρ
        (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, hEqSub]; exact haρ)
      rw [CubPer.res_rel, ← dsub_comp_single_lift_eq] at h0
      rw [← hEqSub]; exact h0
    exact .mk (.single (.coePushout_refl _ _ _ _ _ _ _ _ hrrρ)) .refl
      (.inlP (hAv.sym hCoeRefl)) (.inlP (hAv.res ρ hCoe))
  · exact .mk (.single (.coePushout_inlP _ _ _ _ _ _ _ _ hrrρ)) .refl
      (.inlP (hAv.res ρ hCoe)) (.inlP (hAv.res ρ hCoe))

theorem coePushout_inrP_eq {S : Sig} {l d k : Nat} {B10 B20 : Ty d 0} {RA RB RC : CubPer d}
    {f g : Tm d 0}
    (hB0 : SemTyAt S l B10 B20 RB) (hKB0 : KanTy S l B10 B20 RB)
    {σ : DSub (k + 1) d} {A B C : Ty (k + 1) 0} {f0 g0 : Tm (k + 1) 0}
    (hB : SemTyAt S l B (B10.dsubst σ) (RB.res σ))
    (r r' : Dim k) {b : Tm k 0}
    (hb : RB.rel (DSub.comp (DSub.single r) σ) b b) :
    PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (.coePushout A B C f0 g0 r r' (.inrP b)) (.inrP (Tm.coe B r r' b)) := by
  have hBv := semTyAt_valid hB0
  have hB2 : SemTyAt S l B (B20.dsubst σ) (RB.res σ) := semTyAt_trans hB (semTyAt_dsubst σ hB0)
  have hCoe : RB.rel (DSub.comp (DSub.single r') σ) (Tm.coe B r r' b) (Tm.coe B r r' b) :=
    coe_of_kan_p hKB0 hB hB2 hb
  refine .coh_exp (.inrP hCoe) fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
    have hbρ : RB.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (b.dsubst ρ) (b.dsubst ρ) := by
      rw [← hEqSub]; exact hBv.res ρ hb
    have hCoeRefl : RB.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        ((Tm.coe B r r' b).dsubst ρ) (b.dsubst ρ) := by
      have h0 := com_refl_eq (hBv.res_valid (DSub.comp (DSub.lift ρ) σ))
        (A := B.dsubst (DSub.lift ρ)) (r := r.subst ρ) (r' := r'.subst ρ)
        (φ := .cbot) (t := .abort) (b := b.dsubst ρ) hrrρ
        (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, hEqSub]; exact hbρ)
      rw [CubPer.res_rel, ← dsub_comp_single_lift_eq] at h0
      rw [← hEqSub]; exact h0
    exact .mk (.single (.coePushout_refl _ _ _ _ _ _ _ _ hrrρ)) .refl
      (.inrP (hBv.sym hCoeRefl)) (.inrP (hBv.res ρ hCoe))
  · exact .mk (.single (.coePushout_inrP _ _ _ _ _ _ _ _ hrrρ)) .refl
      (.inrP (hBv.res ρ hCoe)) (.inrP (hBv.res ρ hCoe))

/-- Congruence & semantic well-formedness of Cavallo–Harper's 1-`fhcom` pushout glue coercion
    `coePushoutGlueReduct`. -/
theorem coePushoutGlueReduct_ok {S : Sig} {l d k : Nat}
    {A10 A20 B10 B20 C10 C20 : Ty d 0} {f g : Tm d 0} {RA RB RC : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hB0 : SemTyAt S l B10 B20 RB) (hKB0 : KanTy S l B10 B20 RB)
    (hC0 : SemTyAt S l C10 C20 RC) (hKC0 : KanTy S l C10 C20 RC)
    {σ : DSub (k + 1) d} {A1 A2 B1 B2 C1 C2 : Ty (k + 1) 0} {f1 f2 g1 g2 : Tm (k + 1) 0}
    (hA1 : SemTyAt S l A1 (A10.dsubst σ) (RA.res σ))
    (hA2 : SemTyAt S l A2 (A20.dsubst σ) (RA.res σ))
    (hB1 : SemTyAt S l B1 (B10.dsubst σ) (RB.res σ))
    (hB2 : SemTyAt S l B2 (B20.dsubst σ) (RB.res σ))
    (hC1 : SemTyAt S l C1 (C10.dsubst σ) (RC.res σ))
    (hC2 : SemTyAt S l C2 (C20.dsubst σ) (RC.res σ))
    (hf1 : (ArrowPer RC RA).rel σ f1 (f.dsubst σ))
    (hf2 : (ArrowPer RC RA).rel σ f2 (f.dsubst σ))
    (hg1 : (ArrowPer RC RB).rel σ g1 (g.dsubst σ))
    (hg2 : (ArrowPer RC RB).rel σ g2 (g.dsubst σ))
    (r r' s : Dim k) {c1 c2 : Tm k 0}
    (hc : RC.rel (DSub.comp (DSub.single r) σ) c1 c2) :
    PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (coePushoutGlueReduct A1 B1 C1 f1 g1 r r' c1 s)
      (coePushoutGlueReduct A2 B2 C2 f2 g2 r r' c2 s) := by
  have hAv := semTyAt_valid hA0
  have hBv := semTyAt_valid hB0
  have hCv := semTyAt_valid hC0
  have hf12 : (ArrowPer RC RA).rel σ f1 f2 :=
    fun {_} τ _ _ ha => arrow_trans_apply hAv hCv hf1 (fun {_} ρ _ _ hb => arrow_sym_apply hAv hCv hf2 ρ hb) τ ha
  have hg12 : (ArrowPer RC RB).rel σ g1 g2 :=
    fun {_} τ _ _ ha => arrow_trans_apply hBv hCv hg1 (fun {_} ρ _ _ hb => arrow_sym_apply hBv hCv hg2 ρ hb) τ ha
  have hCapC : RC.rel (DSub.comp (DSub.single r') σ) (Tm.coe C1 r r' c1) (Tm.coe C2 r r' c2) :=
    coe_of_kan_p hKC0 hC1 hC2 hc
  have hf1r' : (ArrowPer RC RA).rel (DSub.comp (DSub.single r') σ) (f1.dsubst1 r')
      (f.dsubst (DSub.comp (DSub.single r') σ)) :=
    fun {_} ρ _ _ ha => arrow_res_sub (DSub.single r') hf1 ρ ha
  have hf2r' : (ArrowPer RC RA).rel (DSub.comp (DSub.single r') σ) (f2.dsubst1 r')
      (f.dsubst (DSub.comp (DSub.single r') σ)) :=
    fun {_} ρ _ _ ha => arrow_res_sub (DSub.single r') hf2 ρ ha
  have hg1r' : (ArrowPer RC RB).rel (DSub.comp (DSub.single r') σ) (g1.dsubst1 r')
      (g.dsubst (DSub.comp (DSub.single r') σ)) :=
    fun {_} ρ _ _ ha => arrow_res_sub (DSub.single r') hg1 ρ ha
  have hg2r' : (ArrowPer RC RB).rel (DSub.comp (DSub.single r') σ) (g2.dsubst1 r')
      (g.dsubst (DSub.comp (DSub.single r') σ)) :=
    fun {_} ρ _ _ ha => arrow_res_sub (DSub.single r') hg2 ρ ha
  have hCap : PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (.glueP (f1.dsubst1 r') (g1.dsubst1 r') (Tm.coe C1 r r' c1) s)
      (.glueP (f2.dsubst1 r') (g2.dsubst1 r') (Tm.coe C2 r r' c2) s) :=
    glueP_ok hAv hBv hCv s hf1r' hf2r' hg1r' hg2r' hCapC
  -- Helper for evaluating `lBranch` / `rBranch` at `(dsubExt τ u)`
  have hLeftBranch : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      RA.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (Tm.coe (A1.dsubst (DSub.lift τ)) u (r'.subst τ)
          (.app (f1.dsubst (dsubExt τ u)) (Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) u (c1.dsubst τ))))
        (Tm.coe (A2.dsubst (DSub.lift τ)) u (r'.subst τ)
          (.app (f2.dsubst (dsubExt τ u)) (Tm.coe (C2.dsubst (DSub.lift τ)) (r.subst τ) u (c2.dsubst τ)))) := by
    intro m τ u
    have hcFill : RC.rel (DSub.comp (DSub.single u) (DSub.comp (DSub.lift τ) σ))
        (Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) u (c1.dsubst τ))
        (Tm.coe (C2.dsubst (DSub.lift τ)) (r.subst τ) u (c2.dsubst τ)) :=
      coe_of_kan_p hKC0
        (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC1)
        (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC2)
        (by rw [← dsub_comp_single_lift_eq]; exact hCv.res τ hc)
    have hExtEq : DSub.comp (DSub.single u) (DSub.lift τ) = dsubExt τ u := by
      rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
    have hApp : RA.rel (DSub.comp (DSub.single u) (DSub.comp (DSub.lift τ) σ))
        (.app (f1.dsubst (dsubExt τ u)) (Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) u (c1.dsubst τ)))
        (.app (f2.dsubst (dsubExt τ u)) (Tm.coe (C2.dsubst (DSub.lift τ)) (r.subst τ) u (c2.dsubst τ))) := by
      rw [DSub.comp_assoc, hExtEq] at hcFill ⊢
      exact hf12 (dsubExt τ u) _ _ hcFill
    rw [dsub_comp_single_lift_eq]
    exact coe_of_kan_p hKA0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
      hApp
  have hRightBranch : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      RB.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (Tm.coe (B1.dsubst (DSub.lift τ)) u (r'.subst τ)
          (.app (g1.dsubst (dsubExt τ u)) (Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) u (c1.dsubst τ))))
        (Tm.coe (B2.dsubst (DSub.lift τ)) u (r'.subst τ)
          (.app (g2.dsubst (dsubExt τ u)) (Tm.coe (C2.dsubst (DSub.lift τ)) (r.subst τ) u (c2.dsubst τ)))) := by
    intro m τ u
    have hcFill : RC.rel (DSub.comp (DSub.single u) (DSub.comp (DSub.lift τ) σ))
        (Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) u (c1.dsubst τ))
        (Tm.coe (C2.dsubst (DSub.lift τ)) (r.subst τ) u (c2.dsubst τ)) :=
      coe_of_kan_p hKC0
        (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC1)
        (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC2)
        (by rw [← dsub_comp_single_lift_eq]; exact hCv.res τ hc)
    have hExtEq : DSub.comp (DSub.single u) (DSub.lift τ) = dsubExt τ u := by
      rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
    have hApp : RB.rel (DSub.comp (DSub.single u) (DSub.comp (DSub.lift τ) σ))
        (.app (g1.dsubst (dsubExt τ u)) (Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) u (c1.dsubst τ)))
        (.app (g2.dsubst (dsubExt τ u)) (Tm.coe (C2.dsubst (DSub.lift τ)) (r.subst τ) u (c2.dsubst τ))) := by
      rw [DSub.comp_assoc, hExtEq] at hcFill ⊢
      exact hg12 (dsubExt τ u) _ _ hcFill
    rw [dsub_comp_single_lift_eq]
    exact coe_of_kan_p hKB0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB2)
      hApp
  have hTubeL : ∀ {m : Nat} (τ : DSub m k) (u : Dim m)
      (A B C : Ty (k + 1) 0) (f0 g0 : Tm (k + 1) 0) (c : Tm k 0)
      (hs0 : s.subst τ = .zero),
      Steps S
        ((Tm.split (.ceq s.dshift .zero)
          (.inlP (Tm.coe (A.dsubst DSub.wk1) (.var 0) r'.dshift
            (.app f0 (Tm.coe (C.dsubst DSub.wk1) r.dshift (.var 0) c.dshift))))
          (.ceq s.dshift .one)
          (.inrP (Tm.coe (B.dsubst DSub.wk1) (.var 0) r'.dshift
            (.app g0 (Tm.coe (C.dsubst DSub.wk1) r.dshift (.var 0) c.dshift))))).dsubst (dsubExt τ u))
        (.inlP (Tm.coe (A.dsubst (DSub.lift τ)) u (r'.subst τ)
          (.app (f0.dsubst (dsubExt τ u)) (Tm.coe (C.dsubst (DSub.lift τ)) (r.subst τ) u (c.dsubst τ))))) := by
    intro m τ u A B C f0 g0 c hs0
    simp only [Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Ty.dsubst_comp, Tm.dsubst_comp,
      dsub_lift_dsubExt_wk1, dim_dshift_dsubExt, dsubExt_0, Dim.subst_zero, Dim.subst_one,
      Tm.dshift, dsub_dsubExt_comp_shift, hs0]
    exact .single (.split_l _ _ _ _ rfl)
  have hTubeR : ∀ {m : Nat} (τ : DSub m k) (u : Dim m)
      (A B C : Ty (k + 1) 0) (f0 g0 : Tm (k + 1) 0) (c : Tm k 0)
      (hs1 : s.subst τ = .one),
      Steps S
        ((Tm.split (.ceq s.dshift .zero)
          (.inlP (Tm.coe (A.dsubst DSub.wk1) (.var 0) r'.dshift
            (.app f0 (Tm.coe (C.dsubst DSub.wk1) r.dshift (.var 0) c.dshift))))
          (.ceq s.dshift .one)
          (.inrP (Tm.coe (B.dsubst DSub.wk1) (.var 0) r'.dshift
            (.app g0 (Tm.coe (C.dsubst DSub.wk1) r.dshift (.var 0) c.dshift))))).dsubst (dsubExt τ u))
        (.inrP (Tm.coe (B.dsubst (DSub.lift τ)) u (r'.subst τ)
          (.app (g0.dsubst (dsubExt τ u)) (Tm.coe (C.dsubst (DSub.lift τ)) (r.subst τ) u (c.dsubst τ))))) := by
    intro m τ u A B C f0 g0 c hs1
    simp only [Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Ty.dsubst_comp, Tm.dsubst_comp,
      dsub_lift_dsubExt_wk1, dim_dshift_dsubExt, dsubExt_0, Dim.subst_zero, Dim.subst_one,
      Tm.dshift, dsub_dsubExt_comp_shift, hs1]
    exact .single (.split_r _ _ _ _ rfl rfl)
  refine fhcom_pushout_ok hAv hBv hCv (fun _ => Iff.rfl) ?_ hCap ?_
  · intro m τ u hτ
    simp only [CofSat, Dim.subst_zero, Dim.subst_one] at hτ
    rcases hτ with hs0 | hs1
    · have hL := hLeftBranch τ u
      refine .coh_exp (.inlP hL) fun ρ => ?_
      have hs0ρ : s.subst (DSub.comp ρ τ) = .zero := by rw [← Dim.subst_comp, hs0]; rfl
      have hStep1 := hTubeL (DSub.comp ρ τ) (u.subst ρ) A1 B1 C1 f1 g1 c1 hs0ρ
      have hStep2 := hTubeL (DSub.comp ρ τ) (u.subst ρ) A2 B2 C2 f2 g2 c2 hs0ρ
      have h1 := hAv.res ρ (hAv.refl_left hL)
      have h2 := hAv.res ρ (hAv.refl_right hL)
      rw [← dsubExt_comp, ← Tm.dsubst_comp] at hStep1 hStep2
      refine .mk hStep1 hStep2 ?_ ?_
      · simpa only [Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Ty.dsubst_comp, Tm.dsubst_comp,
          DSub.lift_comp, Dim.subst_comp, Dim.subst_zero, Dim.subst_one] using PushoutRel.inlP h1
      · simpa only [Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Ty.dsubst_comp, Tm.dsubst_comp,
          DSub.lift_comp, Dim.subst_comp, Dim.subst_zero, Dim.subst_one] using PushoutRel.inlP h2
    · have hR := hRightBranch τ u
      refine .coh_exp (.inrP hR) fun ρ => ?_
      have hs1ρ : s.subst (DSub.comp ρ τ) = .one := by rw [← Dim.subst_comp, hs1]; rfl
      have hStep1 := hTubeR (DSub.comp ρ τ) (u.subst ρ) A1 B1 C1 f1 g1 c1 hs1ρ
      have hStep2 := hTubeR (DSub.comp ρ τ) (u.subst ρ) A2 B2 C2 f2 g2 c2 hs1ρ
      have h1 := hBv.res ρ (hBv.refl_left hR)
      have h2 := hBv.res ρ (hBv.refl_right hR)
      rw [← dsubExt_comp, ← Tm.dsubst_comp] at hStep1 hStep2
      refine .mk hStep1 hStep2 ?_ ?_
      · simpa only [Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Ty.dsubst_comp, Tm.dsubst_comp,
          DSub.lift_comp, Dim.subst_comp, Dim.subst_zero, Dim.subst_one] using PushoutRel.inrP h1
      · simpa only [Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Ty.dsubst_comp, Tm.dsubst_comp,
          DSub.lift_comp, Dim.subst_comp, Dim.subst_zero, Dim.subst_one] using PushoutRel.inrP h2
  · intro m τ hτ
    simp only [CofSat, Dim.subst_zero, Dim.subst_one] at hτ
    have hSubTube : ∀ (t : Tm (k + 1) 0), (t.dsubst1 r').dsubst τ = t.dsubst (dsubExt τ (r'.subst τ)) := by
      intro t; rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single]
    rw [hSubTube]
    rcases hτ with hs0 | hs1
    · have hL := hAv.refl_left (hLeftBranch τ (r'.subst τ))
      have hExtEq : dsubExt τ (r'.subst τ) = DSub.comp τ (DSub.single r') := by
        rw [dsub_comp_single]
      have hAppEq : RA.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (.app (f1.dsubst (dsubExt τ (r'.subst τ)))
            (Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (c1.dsubst τ)))
          (.app ((f1.dsubst1 r').dsubst τ) ((Tm.coe C1 r r' c1).dsubst τ)) := by
        have hc1τ : RC.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
            ((Tm.coe C1 r r' c1).dsubst τ) ((Tm.coe C1 r r' c1).dsubst τ) :=
          hCv.res τ (hCv.refl_left hCapC)
        have h0 := arrow_trans_apply hAv hCv hf1r' (fun {_} ρ _ _ hb => arrow_sym_apply hAv hCv hf1r' ρ hb) τ hc1τ
        have hEq1 : (Tm.coe C1 r r' c1).dsubst τ =
            Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (c1.dsubst τ) := by
          simp only [Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Dim.subst_zero, Dim.subst_one]
        rw [hExtEq, ← Tm.dsubst_comp, ← Tm.dsubst1, ← hEq1]
        exact h0
      have hCoeRefl : RA.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (Tm.coe (A1.dsubst (DSub.lift τ)) (r'.subst τ) (r'.subst τ)
            (.app (f1.dsubst (dsubExt τ (r'.subst τ)))
              (Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (c1.dsubst τ))))
          (.app ((f1.dsubst1 r').dsubst τ) ((Tm.coe C1 r r' c1).dsubst τ)) := by
        have h0 := com_refl_eq (hAv.res_valid (DSub.comp (DSub.lift τ) σ))
          (A := A1.dsubst (DSub.lift τ)) (r := r'.subst τ) (r' := r'.subst τ)
          (φ := .cbot) (t := .abort)
          (b := .app (f1.dsubst (dsubExt τ (r'.subst τ)))
            (Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (c1.dsubst τ)))
          rfl (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq]; exact hAv.refl_left hAppEq)
        rw [CubPer.res_rel, ← dsub_comp_single_lift_eq] at h0
        exact hAv.trans h0 hAppEq
      have hGlueZero : PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r') σ))
          ((Tm.glueP (f1.dsubst1 r') (g1.dsubst1 r') (Tm.coe C1 r r' c1) s).dsubst τ)
          (.inlP (.app ((f1.dsubst1 r').dsubst τ) ((Tm.coe C1 r r' c1).dsubst τ))) := by
        simp only [Tm.dsubst, hs0]
        exact glueP_zero_eq hAv (hAv.refl_right hAppEq)
      refine PushoutRel.trans ?_ ((PushoutRel.inlP hCoeRefl).trans hGlueZero.sym)
      refine .coh_exp (.inlP hL) fun ρ => ?_
      have hs0ρ : s.subst (DSub.comp ρ τ) = .zero := by rw [← Dim.subst_comp, hs0]; rfl
      have hStep1 := hTubeL (DSub.comp ρ τ) ((r'.subst τ).subst ρ) A1 B1 C1 f1 g1 c1 hs0ρ
      have h1 := hAv.res ρ hL
      rw [← dsubExt_comp, ← Tm.dsubst_comp] at hStep1
      refine .mk hStep1 .refl ?_ ?_
      · simpa only [Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Ty.dsubst_comp, Tm.dsubst_comp,
          DSub.lift_comp, Dim.subst_comp, Dim.subst_zero, Dim.subst_one] using PushoutRel.inlP h1
      · simpa only [Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Ty.dsubst_comp, Tm.dsubst_comp,
          DSub.lift_comp, Dim.subst_comp, Dim.subst_zero, Dim.subst_one] using PushoutRel.inlP h1
    · have hR := hBv.refl_left (hRightBranch τ (r'.subst τ))
      have hExtEq : dsubExt τ (r'.subst τ) = DSub.comp τ (DSub.single r') := by
        rw [dsub_comp_single]
      have hAppEq : RB.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (.app (g1.dsubst (dsubExt τ (r'.subst τ)))
            (Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (c1.dsubst τ)))
          (.app ((g1.dsubst1 r').dsubst τ) ((Tm.coe C1 r r' c1).dsubst τ)) := by
        have hc1τ : RC.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
            ((Tm.coe C1 r r' c1).dsubst τ) ((Tm.coe C1 r r' c1).dsubst τ) :=
          hCv.res τ (hCv.refl_left hCapC)
        have h0 := arrow_trans_apply hBv hCv hg1r' (fun {_} ρ _ _ hb => arrow_sym_apply hBv hCv hg1r' ρ hb) τ hc1τ
        have hEq1 : (Tm.coe C1 r r' c1).dsubst τ =
            Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (c1.dsubst τ) := by
          simp only [Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Dim.subst_zero, Dim.subst_one]
        rw [hExtEq, ← Tm.dsubst_comp, ← Tm.dsubst1, ← hEq1]
        exact h0
      have hCoeRefl : RB.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (Tm.coe (B1.dsubst (DSub.lift τ)) (r'.subst τ) (r'.subst τ)
            (.app (g1.dsubst (dsubExt τ (r'.subst τ)))
              (Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (c1.dsubst τ))))
          (.app ((g1.dsubst1 r').dsubst τ) ((Tm.coe C1 r r' c1).dsubst τ)) := by
        have h0 := com_refl_eq (hBv.res_valid (DSub.comp (DSub.lift τ) σ))
          (A := B1.dsubst (DSub.lift τ)) (r := r'.subst τ) (r' := r'.subst τ)
          (φ := .cbot) (t := .abort)
          (b := .app (g1.dsubst (dsubExt τ (r'.subst τ)))
            (Tm.coe (C1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (c1.dsubst τ)))
          rfl (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq]; exact hBv.refl_left hAppEq)
        rw [CubPer.res_rel, ← dsub_comp_single_lift_eq] at h0
        exact hBv.trans h0 hAppEq
      have hGlueOne : PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r') σ))
          ((Tm.glueP (f1.dsubst1 r') (g1.dsubst1 r') (Tm.coe C1 r r' c1) s).dsubst τ)
          (.inrP (.app ((g1.dsubst1 r').dsubst τ) ((Tm.coe C1 r r' c1).dsubst τ))) := by
        simp only [Tm.dsubst, hs1]
        exact glueP_one_eq hBv (hBv.refl_right hAppEq)
      refine PushoutRel.trans ?_ ((PushoutRel.inrP hCoeRefl).trans hGlueOne.sym)
      refine .coh_exp (.inrP hR) fun ρ => ?_
      have hs1ρ : s.subst (DSub.comp ρ τ) = .one := by rw [← Dim.subst_comp, hs1]; rfl
      have hStep1 := hTubeR (DSub.comp ρ τ) ((r'.subst τ).subst ρ) A1 B1 C1 f1 g1 c1 hs1ρ
      have h1 := hBv.res ρ hR
      rw [← dsubExt_comp, ← Tm.dsubst_comp] at hStep1
      refine .mk hStep1 .refl ?_ ?_
      · simpa only [Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Ty.dsubst_comp, Tm.dsubst_comp,
          DSub.lift_comp, Dim.subst_comp, Dim.subst_zero, Dim.subst_one] using PushoutRel.inrP h1
      · simpa only [Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Ty.dsubst_comp, Tm.dsubst_comp,
          DSub.lift_comp, Dim.subst_comp, Dim.subst_zero, Dim.subst_one] using PushoutRel.inrP h1

theorem coePushout_glueP_eq {S : Sig} {l d k : Nat}
    {A10 A20 B10 B20 C10 C20 : Ty d 0} {f g : Tm d 0} {RA RB RC : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hB0 : SemTyAt S l B10 B20 RB) (hKB0 : KanTy S l B10 B20 RB)
    (hC0 : SemTyAt S l C10 C20 RC) (hKC0 : KanTy S l C10 C20 RC)
    {σ : DSub (k + 1) d} {A B C : Ty (k + 1) 0} {f1 g1 : Tm (k + 1) 0}
    (hA : SemTyAt S l A (A10.dsubst σ) (RA.res σ))
    (hB : SemTyAt S l B (B10.dsubst σ) (RB.res σ))
    (hC : SemTyAt S l C (C10.dsubst σ) (RC.res σ))
    (hf1 : (ArrowPer RC RA).rel σ f1 (f.dsubst σ))
    (hg1 : (ArrowPer RC RB).rel σ g1 (g.dsubst σ))
    (r r' s : Dim k) {f0 g0 c : Tm k 0}
    (hf0 : (ArrowPer RC RA).rel (DSub.comp (DSub.single r) σ) f0
      (f.dsubst (DSub.comp (DSub.single r) σ)))
    (hg0 : (ArrowPer RC RB).rel (DSub.comp (DSub.single r) σ) g0
      (g.dsubst (DSub.comp (DSub.single r) σ)))
    (hc : RC.rel (DSub.comp (DSub.single r) σ) c c) :
    PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (.coePushout A B C f1 g1 r r' (.glueP f0 g0 c s))
      (coePushoutGlueReduct A B C f1 g1 r r' c s) := by
  have hAv := semTyAt_valid hA0
  have hBv := semTyAt_valid hB0
  have hCv := semTyAt_valid hC0
  have hA2 : SemTyAt S l A (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA (semTyAt_dsubst σ hA0)
  have hB2 : SemTyAt S l B (B20.dsubst σ) (RB.res σ) := semTyAt_trans hB (semTyAt_dsubst σ hB0)
  have hC2 : SemTyAt S l C (C20.dsubst σ) (RC.res σ) := semTyAt_trans hC (semTyAt_dsubst σ hC0)
  have hRhs : PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (coePushoutGlueReduct A B C f1 g1 r r' c s)
      (coePushoutGlueReduct A B C f1 g1 r r' c s) :=
    coePushoutGlueReduct_ok hA0 hKA0 hB0 hKB0 hC0 hKC0 hA hA2 hB hB2 hC hC2 hf1 hf1 hg1 hg1 r r' s hc
  refine .coh_exp hRhs fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
    have hcρ : RC.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (c.dsubst ρ) (c.dsubst ρ) := by
      rw [← hEqSub]; exact hCv.res ρ hc
    have hf0ρ : (ArrowPer RC RA).rel (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (f0.dsubst ρ)
        (f.dsubst (DSub.comp ρ (DSub.comp (DSub.single r') σ))) := by
      rw [← hEqSub]; exact fun {_} τ _ _ ha => arrow_res_sub ρ hf0 τ ha
    have hg0ρ : (ArrowPer RC RB).rel (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (g0.dsubst ρ)
        (g.dsubst (DSub.comp ρ (DSub.comp (DSub.single r') σ))) := by
      rw [← hEqSub]; exact fun {_} τ _ _ ha => arrow_res_sub ρ hg0 τ ha
    have hf1ρ : (ArrowPer RC RA).rel (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        ((f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
        (f.dsubst (DSub.comp ρ (DSub.comp (DSub.single r') σ))) := by
      rw [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc]
      exact fun {_} τ _ _ ha => arrow_res_sub (DSub.comp ρ (DSub.single r')) hf1 τ ha
    have hg1ρ : (ArrowPer RC RB).rel (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        ((g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
        (g.dsubst (DSub.comp ρ (DSub.comp (DSub.single r') σ))) := by
      rw [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc]
      exact fun {_} τ _ _ ha => arrow_res_sub (DSub.comp ρ (DSub.single r')) hg1 τ ha
    have hCoeC : RC.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)) (c.dsubst ρ) := by
      have h0 := com_refl_eq (hCv.res_valid (DSub.comp (DSub.lift ρ) σ))
        (A := C.dsubst (DSub.lift ρ)) (r := r.subst ρ) (r' := r'.subst ρ)
        (φ := .cbot) (t := .abort) (b := c.dsubst ρ) hrrρ
        (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, hEqSub]; exact hcρ)
      rw [CubPer.res_rel, ← dsub_comp_single_lift_eq] at h0
      rw [← hEqSub]; exact h0
    have hCapEq : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        (.glueP (f0.dsubst ρ) (g0.dsubst ρ) (c.dsubst ρ) (s.subst ρ))
        (.glueP ((f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          ((g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)) (s.subst ρ)) :=
      glueP_ok hAv hBv hCv (s.subst ρ) hf0ρ hf1ρ hg0ρ hg1ρ (hCv.sym hCoeC)
    have hFhRefl : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        ((coePushoutGlueReduct A B C f1 g1 r r' c s).dsubst ρ)
        (.glueP ((f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          ((g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)) (s.subst ρ)) := by
      rw [coePushoutGlueReduct_dsubst]
      exact fhcom_pushout_refl_eq hAv hBv hCv hrrρ.symm hCapEq.refl_right
    exact .mk (.single (.coePushout_refl _ _ _ _ _ _ _ _ hrrρ)) .refl
      (hCapEq.trans hFhRefl.sym) (hRhs.res hAv hBv hCv ρ)
  · cases hs : s.subst ρ with
    | zero =>
      have hs1 : Steps S ((Tm.coePushout A B C f1 g1 r r' (.glueP f0 g0 c s)).dsubst ρ)
          (.inlP (Tm.coe (A.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (.app (f0.dsubst ρ) (c.dsubst ρ)))) := by
        simp only [Tm.dsubst, hs]
        exact (Steps.single (.coePushout_step hrrρ (.glueP_zero _ _ _))).trans
          (Steps.single (.coePushout_inlP _ _ _ _ _ _ _ _ hrrρ))
      have hCoeC : RC.rel (DSub.comp ρ (DSub.comp (DSub.single r) σ))
          (c.dsubst ρ) (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)) := by
        have h0 := com_refl_eq (hCv.res_valid (DSub.comp (DSub.lift ρ) σ))
          (A := C.dsubst (DSub.lift ρ)) (r := r.subst ρ) (r' := r.subst ρ)
          (φ := .cbot) (t := .abort) (b := c.dsubst ρ) rfl
          (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq]; exact hCv.res ρ hc)
        rw [CubPer.res_rel, ← dsub_comp_single_lift_eq] at h0
        exact hCv.sym h0
      have hf0f1 : (ArrowPer RC RA).rel (DSub.comp ρ (DSub.comp (DSub.single r) σ))
          (f0.dsubst ρ) ((f1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)) := by
        have hL0 : (ArrowPer RC RA).rel (DSub.comp ρ (DSub.comp (DSub.single r) σ)) (f0.dsubst ρ)
            (f.dsubst (DSub.comp ρ (DSub.comp (DSub.single r) σ))) :=
          fun {_} τ _ _ ha => arrow_res_sub ρ hf0 τ ha
        have hR0 : (ArrowPer RC RA).rel (DSub.comp ρ (DSub.comp (DSub.single r) σ))
            ((f1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ))
            (f.dsubst (DSub.comp ρ (DSub.comp (DSub.single r) σ))) := by
          rw [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc]
          exact fun {_} τ _ _ ha => arrow_res_sub (DSub.comp ρ (DSub.single r)) hf1 τ ha
        exact fun {_} τ _ _ ha => arrow_trans_apply hAv hCv hL0 (fun {_} q _ _ hb => arrow_sym_apply hAv hCv hR0 q hb) τ ha
      have hApp : RA.rel (DSub.comp (DSub.single (r.subst ρ)) (DSub.comp (DSub.lift ρ) σ))
          (.app (f0.dsubst ρ) (c.dsubst ρ))
          (.app ((f1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ))
            (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ))) := by
        rw [← dsub_comp_single_lift_eq]
        have h := hf0f1 DSub.id _ _ (by rwa [DSub.id_comp])
        rwa [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h
      have hCoeA : RA.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          (Tm.coe (A.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (.app (f0.dsubst ρ) (c.dsubst ρ)))
          (Tm.coe (A.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ)
            (.app ((f1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ))
              (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)))) := by
        rw [dsub_comp_single_lift_eq]
        exact coe_of_kan_p hKA0
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA2)
          hApp
      have hMid : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          (.inlP (Tm.coe (A.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ)
            (.app ((f1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ))
              (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)))))
          ((coePushoutGlueReduct A B C f1 g1 r r' c s).dsubst ρ) := by
        rw [coePushoutGlueReduct_dsubst]
        simp only [coePushoutGlueReduct, hs]
        let tSplit : Tm (_ + 1) 0 :=
          .split (.ceq (Dim.zero : Dim _).dshift .zero)
            (.inlP (Tm.coe ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (.var 0) (r'.subst ρ).dshift
              (.app (f1.dsubst (DSub.lift ρ))
                (Tm.coe ((C.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (r.subst ρ).dshift (.var 0) (c.dsubst ρ).dshift))))
            (.ceq (Dim.zero : Dim _).dshift .one)
            (.inrP (Tm.coe ((B.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (.var 0) (r'.subst ρ).dshift
              (.app (g1.dsubst (DSub.lift ρ))
                (Tm.coe ((C.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (r.subst ρ).dshift (.var 0) (c.dsubst ρ).dshift))))
        let targetL : Tm _ 0 :=
          Tm.coe (A.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ)
            (.app ((f1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ))
              (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)))
        have hSplitEq : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp (DSub.single r') σ))
            (tSplit.dsubst1 (r.subst ρ)) (.inlP targetL) := by
          refine .coh_exp (.inlP (hAv.refl_right hCoeA)) fun τ => ?_
          have hStep : Steps S ((tSplit.dsubst1 (r.subst ρ)).dsubst τ) ((Tm.inlP targetL).dsubst τ) := by
            simp only [tSplit, targetL, Tm.dsubst1, Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot,
              Ty.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc, dsub_lift_single_wk1,
              DSub.id_comp, Dim.dshift, Dim.subst_comp, DSub.single_shift,
              Dim.subst_var, DSub.single, Fin.cases_zero, Dim.subst_zero, Dim.subst_one,
              Tm.dshift, DSub.lift_comp]
            exact .single (.split_l _ _ _ _ rfl)
          have hT := hAv.res τ (hAv.refl_right hCoeA)
          exact .mk hStep .refl (.inlP hT) (.inlP hT)
        have hFh := fhcom_pushout_face_eq hAv hBv hCv
          (ψ := DSub.comp ρ (DSub.comp (DSub.single r') σ))
          (A := (A.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          (B := (B.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          (C := (C.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          (f0 := (f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          (g0 := (g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          (r := r'.subst ρ) (r' := r.subst ρ)
          (φ := .cor (.ceq .zero .zero) (.ceq .zero .one))
          (t := tSplit)
          (a := .glueP ((f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            ((g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)) .zero)
          (Or.inl rfl)
          hSplitEq.refl_left
          (fun τ hrrτ => by
            have hrr' : r.subst (DSub.comp τ ρ) = r'.subst (DSub.comp τ ρ) := by
              simpa only [Dim.subst_comp] using hrrτ.symm
            have hEqSub : DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r) σ)) =
                DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)) := by
              rw [DSub.comp_assoc τ ρ, DSub.comp_assoc τ ρ, dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrr']
            have hcτ : RC.rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                (c.dsubst (DSub.comp τ ρ)) (c.dsubst (DSub.comp τ ρ)) := by
              rw [← hEqSub, ← Tm.dsubst_comp]; exact hCv.res τ (hCv.res ρ hc)
            have hCoeC1 : RC.rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)).dsubst τ)
                (c.dsubst (DSub.comp τ ρ)) := by
              simp only [Tm.dsubst, Tm.coe, Cof.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Tm.dsubst_comp]
              have h0 := com_refl_eq (hCv.res_valid (DSub.comp (DSub.lift (DSub.comp τ ρ)) σ))
                (A := C.dsubst (DSub.lift (DSub.comp τ ρ))) (r := r.subst (DSub.comp τ ρ))
                (r' := r'.subst (DSub.comp τ ρ)) (φ := .cbot) (t := .abort) (b := c.dsubst (DSub.comp τ ρ)) hrr'
                (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hEqSub]; exact hcτ)
              rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hEqSub] at h0
              exact h0
            have hCoeC2 : RC.rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)).dsubst τ)
                (c.dsubst (DSub.comp τ ρ)) := by
              simp only [Tm.dsubst, Tm.coe, Cof.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Tm.dsubst_comp]
              have h0 := com_refl_eq (hCv.res_valid (DSub.comp (DSub.lift (DSub.comp τ ρ)) σ))
                (A := C.dsubst (DSub.lift (DSub.comp τ ρ))) (r := r.subst (DSub.comp τ ρ))
                (r' := r.subst (DSub.comp τ ρ)) (φ := .cbot) (t := .abort) (b := c.dsubst (DSub.comp τ ρ)) rfl
                (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hEqSub]; exact hcτ)
              rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hEqSub] at h0
              exact h0
            have hf1Eq : ((f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ)).dsubst τ =
                ((f1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)).dsubst τ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc, dsub_comp_single, hrrτ]
            have hf1τ : (ArrowPer RC RA).rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                (((f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ)).dsubst τ)
                (((f1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)).dsubst τ) := by
              rw [← hf1Eq]
              have h0 : (ArrowPer RC RA).rel (DSub.comp (DSub.comp τ ρ) (DSub.comp (DSub.single r') σ))
                  (f1.dsubst (DSub.comp (DSub.comp τ ρ) (DSub.single r')))
                  (f.dsubst (DSub.comp (DSub.comp τ ρ) (DSub.comp (DSub.single r') σ))) := by
                rw [DSub.comp_assoc (DSub.comp τ ρ)]
                exact fun {_} q _ _ ha => arrow_res_sub (DSub.comp (DSub.comp τ ρ) (DSub.single r')) hf1 q ha
              have hEqF : ((f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ)).dsubst τ =
                  f1.dsubst (DSub.comp (DSub.comp τ ρ) (DSub.single r')) := by
                simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc]
              rw [hEqF, DSub.comp_assoc]
              exact fun {_} q _ _ ha => arrow_trans_apply hAv hCv h0 (fun {_} s _ _ hb => arrow_sym_apply hAv hCv h0 s hb) q ha
            have hAppEq : RA.rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                (.app (((f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ)).dsubst τ)
                  ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)).dsubst τ))
                (.app (((f1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)).dsubst τ)
                  ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)).dsubst τ)) := by
              have h := hf1τ DSub.id _ _ (by rw [DSub.id_comp]; exact hCv.trans hCoeC1 (hCv.sym hCoeC2))
              rwa [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h
            have hGlue0 : PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                ((Tm.glueP ((f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
                  ((g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
                  (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)) .zero).dsubst τ)
                (.inlP (.app (((f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ)).dsubst τ)
                  ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)).dsubst τ))) := by
              simp only [Tm.dsubst]
              exact glueP_zero_eq hAv (hAv.refl_left hAppEq)
            have hCoeATarget : RA.rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                (targetL.dsubst τ)
                (.app (((f1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)).dsubst τ)
                  ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)).dsubst τ)) := by
              have h0 := com_refl_eq (hAv.res_valid (DSub.comp (DSub.lift (DSub.comp τ ρ)) σ))
                (A := A.dsubst (DSub.lift (DSub.comp τ ρ))) (r := r.subst (DSub.comp τ ρ))
                (r' := r'.subst (DSub.comp τ ρ)) (φ := .cbot) (t := .abort)
                (b := .app (((f1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)).dsubst τ)
                  ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)).dsubst τ)) hrr'
                (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hEqSub]; exact hAv.refl_right hAppEq)
              rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hEqSub] at h0
              have hEqT : targetL.dsubst τ =
                  Tm.coe (A.dsubst (DSub.lift (DSub.comp τ ρ))) (r.subst (DSub.comp τ ρ)) (r'.subst (DSub.comp τ ρ))
                    (.app (((f1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)).dsubst τ)
                      ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)).dsubst τ)) := by
                simp only [targetL, Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Dim.subst_zero, Dim.subst_one,
                  Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp]
              rw [hEqT]; exact h0
            exact hGlue0.trans ((PushoutRel.inlP (hAv.trans hAppEq (hAv.sym hCoeATarget))).trans (hSplitEq.res hAv hBv hCv τ).sym))
        exact (hFh.trans hSplitEq).sym
      exact .mk hs1 .refl ((PushoutRel.inlP hCoeA).trans hMid) (hRhs.res hAv hBv hCv ρ)
    | one =>
      have hs1 : Steps S ((Tm.coePushout A B C f1 g1 r r' (.glueP f0 g0 c s)).dsubst ρ)
          (.inrP (Tm.coe (B.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (.app (g0.dsubst ρ) (c.dsubst ρ)))) := by
        simp only [Tm.dsubst, hs]
        exact (Steps.single (.coePushout_step hrrρ (.glueP_one _ _ _))).trans
          (Steps.single (.coePushout_inrP _ _ _ _ _ _ _ _ hrrρ))
      have hCoeC : RC.rel (DSub.comp ρ (DSub.comp (DSub.single r) σ))
          (c.dsubst ρ) (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)) := by
        have h0 := com_refl_eq (hCv.res_valid (DSub.comp (DSub.lift ρ) σ))
          (A := C.dsubst (DSub.lift ρ)) (r := r.subst ρ) (r' := r.subst ρ)
          (φ := .cbot) (t := .abort) (b := c.dsubst ρ) rfl
          (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq]; exact hCv.res ρ hc)
        rw [CubPer.res_rel, ← dsub_comp_single_lift_eq] at h0
        exact hCv.sym h0
      have hg0g1 : (ArrowPer RC RB).rel (DSub.comp ρ (DSub.comp (DSub.single r) σ))
          (g0.dsubst ρ) ((g1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)) := by
        have hL0 : (ArrowPer RC RB).rel (DSub.comp ρ (DSub.comp (DSub.single r) σ)) (g0.dsubst ρ)
            (g.dsubst (DSub.comp ρ (DSub.comp (DSub.single r) σ))) :=
          fun {_} τ _ _ ha => arrow_res_sub ρ hg0 τ ha
        have hR0 : (ArrowPer RC RB).rel (DSub.comp ρ (DSub.comp (DSub.single r) σ))
            ((g1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ))
            (g.dsubst (DSub.comp ρ (DSub.comp (DSub.single r) σ))) := by
          rw [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc]
          exact fun {_} τ _ _ ha => arrow_res_sub (DSub.comp ρ (DSub.single r)) hg1 τ ha
        exact fun {_} τ _ _ ha => arrow_trans_apply hBv hCv hL0 (fun {_} q _ _ hb => arrow_sym_apply hBv hCv hR0 q hb) τ ha
      have hApp : RB.rel (DSub.comp (DSub.single (r.subst ρ)) (DSub.comp (DSub.lift ρ) σ))
          (.app (g0.dsubst ρ) (c.dsubst ρ))
          (.app ((g1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ))
            (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ))) := by
        rw [← dsub_comp_single_lift_eq]
        have h := hg0g1 DSub.id _ _ (by rwa [DSub.id_comp])
        rwa [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h
      have hCoeB : RB.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          (Tm.coe (B.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (.app (g0.dsubst ρ) (c.dsubst ρ)))
          (Tm.coe (B.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ)
            (.app ((g1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ))
              (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)))) := by
        rw [dsub_comp_single_lift_eq]
        exact coe_of_kan_p hKB0
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hB)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hB2)
          hApp
      have hMid : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          (.inrP (Tm.coe (B.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ)
            (.app ((g1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ))
              (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)))))
          ((coePushoutGlueReduct A B C f1 g1 r r' c s).dsubst ρ) := by
        rw [coePushoutGlueReduct_dsubst]
        simp only [coePushoutGlueReduct, hs]
        let tSplit : Tm (_ + 1) 0 :=
          .split (.ceq (Dim.one : Dim _).dshift .zero)
            (.inlP (Tm.coe ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (.var 0) (r'.subst ρ).dshift
              (.app (f1.dsubst (DSub.lift ρ))
                (Tm.coe ((C.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (r.subst ρ).dshift (.var 0) (c.dsubst ρ).dshift))))
            (.ceq (Dim.one : Dim _).dshift .one)
            (.inrP (Tm.coe ((B.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (.var 0) (r'.subst ρ).dshift
              (.app (g1.dsubst (DSub.lift ρ))
                (Tm.coe ((C.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (r.subst ρ).dshift (.var 0) (c.dsubst ρ).dshift))))
        let targetR : Tm _ 0 :=
          Tm.coe (B.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ)
            (.app ((g1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ))
              (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)))
        have hSplitEq : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp (DSub.single r') σ))
            (tSplit.dsubst1 (r.subst ρ)) (.inrP targetR) := by
          refine .coh_exp (.inrP (hBv.refl_right hCoeB)) fun τ => ?_
          have hStep : Steps S ((tSplit.dsubst1 (r.subst ρ)).dsubst τ) ((Tm.inrP targetR).dsubst τ) := by
            simp only [tSplit, targetR, Tm.dsubst1, Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot,
              Ty.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc, dsub_lift_single_wk1,
              DSub.id_comp, Dim.dshift, Dim.subst_comp, DSub.single_shift,
              Dim.subst_var, DSub.single, Fin.cases_zero, Dim.subst_zero, Dim.subst_one,
              Tm.dshift, DSub.lift_comp]
            exact .single (.split_r _ _ _ _ rfl rfl)
          have hT := hBv.res τ (hBv.refl_right hCoeB)
          exact .mk hStep .refl (.inrP hT) (.inrP hT)
        have hFh := fhcom_pushout_face_eq hAv hBv hCv
          (ψ := DSub.comp ρ (DSub.comp (DSub.single r') σ))
          (A := (A.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          (B := (B.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          (C := (C.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          (f0 := (f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          (g0 := (g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
          (r := r'.subst ρ) (r' := r.subst ρ)
          (φ := .cor (.ceq .one .zero) (.ceq .one .one))
          (t := tSplit)
          (a := .glueP ((f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            ((g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)) .one)
          (Or.inr rfl)
          hSplitEq.refl_left
          (fun τ hrrτ => by
            have hrr' : r.subst (DSub.comp τ ρ) = r'.subst (DSub.comp τ ρ) := by
              simpa only [Dim.subst_comp] using hrrτ.symm
            have hEqSub : DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r) σ)) =
                DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)) := by
              rw [DSub.comp_assoc τ ρ, DSub.comp_assoc τ ρ, dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrr']
            have hcτ : RC.rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                (c.dsubst (DSub.comp τ ρ)) (c.dsubst (DSub.comp τ ρ)) := by
              rw [← hEqSub, ← Tm.dsubst_comp]; exact hCv.res τ (hCv.res ρ hc)
            have hCoeC1 : RC.rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)).dsubst τ)
                (c.dsubst (DSub.comp τ ρ)) := by
              simp only [Tm.dsubst, Tm.coe, Cof.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Tm.dsubst_comp]
              have h0 := com_refl_eq (hCv.res_valid (DSub.comp (DSub.lift (DSub.comp τ ρ)) σ))
                (A := C.dsubst (DSub.lift (DSub.comp τ ρ))) (r := r.subst (DSub.comp τ ρ))
                (r' := r'.subst (DSub.comp τ ρ)) (φ := .cbot) (t := .abort) (b := c.dsubst (DSub.comp τ ρ)) hrr'
                (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hEqSub]; exact hcτ)
              rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hEqSub] at h0
              exact h0
            have hCoeC2 : RC.rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)).dsubst τ)
                (c.dsubst (DSub.comp τ ρ)) := by
              simp only [Tm.dsubst, Tm.coe, Cof.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Tm.dsubst_comp]
              have h0 := com_refl_eq (hCv.res_valid (DSub.comp (DSub.lift (DSub.comp τ ρ)) σ))
                (A := C.dsubst (DSub.lift (DSub.comp τ ρ))) (r := r.subst (DSub.comp τ ρ))
                (r' := r.subst (DSub.comp τ ρ)) (φ := .cbot) (t := .abort) (b := c.dsubst (DSub.comp τ ρ)) rfl
                (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hEqSub]; exact hcτ)
              rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hEqSub] at h0
              exact h0
            have hg1Eq : ((g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ)).dsubst τ =
                ((g1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)).dsubst τ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc, dsub_comp_single, hrrτ]
            have hg1τ : (ArrowPer RC RB).rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                (((g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ)).dsubst τ)
                (((g1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)).dsubst τ) := by
              rw [← hg1Eq]
              have h0 : (ArrowPer RC RB).rel (DSub.comp (DSub.comp τ ρ) (DSub.comp (DSub.single r') σ))
                  (g1.dsubst (DSub.comp (DSub.comp τ ρ) (DSub.single r')))
                  (g.dsubst (DSub.comp (DSub.comp τ ρ) (DSub.comp (DSub.single r') σ))) := by
                rw [DSub.comp_assoc (DSub.comp τ ρ)]
                exact fun {_} q _ _ ha => arrow_res_sub (DSub.comp (DSub.comp τ ρ) (DSub.single r')) hg1 q ha
              have hEqG : ((g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ)).dsubst τ =
                  g1.dsubst (DSub.comp (DSub.comp τ ρ) (DSub.single r')) := by
                simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc]
              rw [hEqG, DSub.comp_assoc]
              exact fun {_} q _ _ ha => arrow_trans_apply hBv hCv h0 (fun {_} s _ _ hb => arrow_sym_apply hBv hCv h0 s hb) q ha
            have hAppEq : RB.rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                (.app (((g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ)).dsubst τ)
                  ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)).dsubst τ))
                (.app (((g1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)).dsubst τ)
                  ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)).dsubst τ)) := by
              have h := hg1τ DSub.id _ _ (by rw [DSub.id_comp]; exact hCv.trans hCoeC1 (hCv.sym hCoeC2))
              rwa [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h
            have hGlue1 : PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                ((Tm.glueP ((f1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
                  ((g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
                  (Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)) .one).dsubst τ)
                (.inrP (.app (((g1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ)).dsubst τ)
                  ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)).dsubst τ))) := by
              simp only [Tm.dsubst]
              exact glueP_one_eq hBv (hBv.refl_left hAppEq)
            have hCoeBTarget : RB.rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
                (targetR.dsubst τ)
                (.app (((g1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)).dsubst τ)
                  ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)).dsubst τ)) := by
              have h0 := com_refl_eq (hBv.res_valid (DSub.comp (DSub.lift (DSub.comp τ ρ)) σ))
                (A := B.dsubst (DSub.lift (DSub.comp τ ρ))) (r := r.subst (DSub.comp τ ρ))
                (r' := r'.subst (DSub.comp τ ρ)) (φ := .cbot) (t := .abort)
                (b := .app (((g1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)).dsubst τ)
                  ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)).dsubst τ)) hrr'
                (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hEqSub]; exact hBv.refl_right hAppEq)
              rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hEqSub] at h0
              have hEqT : targetR.dsubst τ =
                  Tm.coe (B.dsubst (DSub.lift (DSub.comp τ ρ))) (r.subst (DSub.comp τ ρ)) (r'.subst (DSub.comp τ ρ))
                    (.app (((g1.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)).dsubst τ)
                      ((Tm.coe (C.dsubst (DSub.lift ρ)) (r.subst ρ) (r.subst ρ) (c.dsubst ρ)).dsubst τ)) := by
                simp only [targetR, Tm.dsubst, Tm.coe, Cof.dsubst, Cof.cbot, Dim.subst_zero, Dim.subst_one,
                  Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp]
              rw [hEqT]; exact h0
            exact hGlue1.trans ((PushoutRel.inrP (hBv.trans hAppEq (hBv.sym hCoeBTarget))).trans (hSplitEq.res hAv hBv hCv τ).sym))
        exact (hFh.trans hSplitEq).sym
      exact .mk hs1 .refl ((PushoutRel.inrP hCoeB).trans hMid) (hRhs.res hAv hBv hCv ρ)
    | var j =>
      have hs1 : Steps S ((Tm.coePushout A B C f1 g1 r r' (.glueP f0 g0 c s)).dsubst ρ)
          ((coePushoutGlueReduct A B C f1 g1 r r' c s).dsubst ρ) := by
        rw [coePushoutGlueReduct_dsubst]
        simp only [Tm.dsubst, hs]
        exact .single (.coePushout_glueP _ _ _ _ _ _ _ _ _ _ j hrrρ)
      exact .mk hs1 .refl (hRhs.res hAv hBv hCv ρ) (hRhs.res hAv hBv hCv ρ)

/-- Shared one-sided `coePushout ... (fhcom (pushout ...) ...)` expansion step used by both
    `coePushout_ok` and `coePushout_fhcom_eq`. -/
private theorem coePushout_fhcom_step_left {S : Sig} {d k : Nat} {RA RB RC : CubPer d}
    {f g : Tm d 0} (hAv : PerValid S RA) (hBv : PerValid S RB) (hCv : PerValid S RC)
    {σ : DSub (k + 1) d} {A B C : Ty (k + 1) 0} {f0 g0 : Tm (k + 1) 0}
    {XA XB XC : Ty k 0} {xf xg : Tm k 0}
    (r r' s s' : Dim k) (φ : Cof k) (t : Tm (k + 1) 0) (c : Tm k 0)
    (ht : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r) σ))
        (t.dsubst (dsubExt τ u)) (t.dsubst (dsubExt τ u)))
    (hc : PushoutRel S RA RB RC f g (DSub.comp (DSub.single r) σ) c c)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r) σ))
        ((t.dsubst1 s).dsubst τ) (c.dsubst τ))
    (hTubeW : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((Tm.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
          (f0.dsubst DSub.wk1) (g0.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u))
        ((Tm.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
          (f0.dsubst DSub.wk1) (g0.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u)))
    (hCapW : PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (.coePushout A B C f0 g0 r r' c) (.coePushout A B C f0 g0 r r' c))
    (hBdW : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (((Tm.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
          (f0.dsubst DSub.wk1) (g0.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst τ)
        ((Tm.coePushout A B C f0 g0 r r' c).dsubst τ))
    (hw : PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (coePushoutFhcomReduct A B C f0 g0 r r' s s' φ t c)
      (coePushoutFhcomReduct A B C f0 g0 r r' s s' φ t c)) :
    PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (.coePushout A B C f0 g0 r r' (.fhcom (.pushout XA XB XC xf xg) s s' φ t c))
      (coePushoutFhcomReduct A B C f0 g0 r r' s s' φ t c) := by
  refine .coh_exp hw fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
    have hBase : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        ((Tm.fhcom (.pushout XA XB XC xf xg) s s' φ t c).dsubst ρ)
        ((coePushoutFhcomReduct A B C f0 g0 r r' s s' φ t c).dsubst ρ) := by
      rw [coePushoutFhcomReduct_dsubst]
      simp only [Tm.dsubst, Ty.dsubst, coePushoutFhcomReduct]
      refine fhcom_pushout_ok hAv hBv hCv
        (fun _ => Iff.rfl)
        (fun τ u hτ => by
          rw [cofSat_dsubst] at hτ
          have hSubR : (Tm.coePushout ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              ((B.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((C.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              ((f0.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((g0.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              (r.subst ρ).dshift (r'.subst ρ).dshift (t.dsubst (DSub.lift ρ))).dsubst (dsubExt τ u) =
              .coePushout (A.dsubst (DSub.lift (DSub.comp τ ρ))) (B.dsubst (DSub.lift (DSub.comp τ ρ)))
                (C.dsubst (DSub.lift (DSub.comp τ ρ))) (f0.dsubst (DSub.lift (DSub.comp τ ρ)))
                (g0.dsubst (DSub.lift (DSub.comp τ ρ)))
                (r.subst (DSub.comp τ ρ)) (r'.subst (DSub.comp τ ρ))
                (t.dsubst (dsubExt (DSub.comp τ ρ) u)) := by
            simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Dim.dshift, Dim.subst_comp, Tm.dsubst_comp,
              dsubExt_comp_lift]
            rw [DSub.comp_assoc, dsub_lift_dsubExt_wk1, DSub.lift_comp,
              DSub.comp_assoc, dsub_dsubExt_comp_shift]
          rw [hSubR, Tm.dsubst_comp, dsubExt_comp_lift]
          have hEqR : r.subst (DSub.comp τ ρ) = r'.subst (DSub.comp τ ρ) := by
            rw [← Dim.subst_comp, ← Dim.subst_comp, hrrρ]
          have htu : PushoutRel S RA RB RC f g (DSub.comp (DSub.comp τ ρ) (DSub.comp (DSub.single r) σ))
              (t.dsubst (dsubExt (DSub.comp τ ρ) u)) (t.dsubst (dsubExt (DSub.comp τ ρ) u)) :=
            ht (DSub.comp τ ρ) u hτ
          have hRefl := coePushout_refl_eq hAv hBv hCv
            (σ := DSub.comp (DSub.lift (DSub.comp τ ρ)) σ)
            (A := A.dsubst (DSub.lift (DSub.comp τ ρ))) (B := B.dsubst (DSub.lift (DSub.comp τ ρ)))
            (C := C.dsubst (DSub.lift (DSub.comp τ ρ))) (f0 := f0.dsubst (DSub.lift (DSub.comp τ ρ)))
            (g0 := g0.dsubst (DSub.lift (DSub.comp τ ρ))) hEqR
            (by rw [← dsub_comp_single_lift_eq, ← DSub.comp_assoc, ← hEqSub, DSub.comp_assoc]; exact htu)
          rw [← dsub_comp_single_lift_eq, ← DSub.comp_assoc] at hRefl
          exact hRefl.sym)
        (by
          have hc' : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (c.dsubst ρ) (c.dsubst ρ) := by
            rw [← hEqSub]; exact hc.res hAv hBv hCv ρ
          simpa only [Tm.dsubst, Ty.dsubst] using
            (coePushout_refl_res hAv hBv hCv ρ (A := A) (B := B) (C := C) (f0 := f0) (g0 := g0) hrrρ hc').sym)
        (fun τ hτ => by
          rw [cofSat_dsubst] at hτ
          have h0 := hbd (DSub.comp τ ρ) hτ
          rw [← DSub.comp_assoc, hEqSub, Tm.dsubst1, Tm.dsubst_comp] at h0
          rw [Tm.dsubst1_dsubst, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, Tm.dsubst_comp]
          exact h0)
    exact .mk (.single (.coePushout_refl _ _ _ _ _ _ _ _ hrrρ)) .refl hBase (hw.res hAv hBv hCv ρ)
  · by_cases hssρ : s.subst ρ = s'.subst ρ
    · have hs1 : Steps S ((Tm.coePushout A B C f0 g0 r r' (.fhcom (.pushout XA XB XC xf xg) s s' φ t c)).dsubst ρ)
          ((Tm.coePushout A B C f0 g0 r r' c).dsubst ρ) := by
        simp only [Tm.dsubst, Ty.dsubst]
        exact .single (.coePushout_step hrrρ (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ hssρ))
      have hRhsEq : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          ((Tm.coePushout A B C f0 g0 r r' c).dsubst ρ)
          ((coePushoutFhcomReduct A B C f0 g0 r r' s s' φ t c).dsubst ρ) := by
        rw [coePushoutFhcomReduct_dsubst]
        exact (fhcom_pushout_refl_eq hAv hBv hCv hssρ (hCapW.res hAv hBv hCv ρ)).sym
      exact .mk hs1 .refl hRhsEq (hw.res hAv hBv hCv ρ)
    · cases hcφ : cofEvalId (φ.dsubst ρ) with
      | true =>
        have hsatρ : CofSat ρ φ := (cofEvalId_dsubst_iff ρ φ).mp hcφ
        have hs1 : Steps S ((Tm.coePushout A B C f0 g0 r r' (.fhcom (.pushout XA XB XC xf xg) s s' φ t c)).dsubst ρ)
            (.coePushout (A.dsubst (DSub.lift ρ)) (B.dsubst (DSub.lift ρ)) (C.dsubst (DSub.lift ρ))
              (f0.dsubst (DSub.lift ρ)) (g0.dsubst (DSub.lift ρ))
              (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ)) := by
          simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
          exact .single (.coePushout_step hrrρ (.fhcom_pushout_face _ _ _ _ _ _ _ _ _ _ hssρ hcφ))
        have hFaceEq :
            ((Tm.coePushout ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              ((B.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((C.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              ((f0.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((g0.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              (r.subst ρ).dshift (r'.subst ρ).dshift (t.dsubst (DSub.lift ρ))).dsubst1 (s'.subst ρ)) =
            .coePushout (A.dsubst (DSub.lift ρ)) (B.dsubst (DSub.lift ρ)) (C.dsubst (DSub.lift ρ))
              (f0.dsubst (DSub.lift ρ)) (g0.dsubst (DSub.lift ρ))
              (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ) := by
          simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_comp_wk1,
            Dim.dshift, Dim.subst_comp, dsub_single_comp_shift_comp, Tm.dsubst_comp,
            dsub_single_comp_lift]
        have hVal : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp (DSub.single r') σ))
            (.coePushout (A.dsubst (DSub.lift ρ)) (B.dsubst (DSub.lift ρ)) (C.dsubst (DSub.lift ρ))
              (f0.dsubst (DSub.lift ρ)) (g0.dsubst (DSub.lift ρ))
              (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ))
            (.coePushout (A.dsubst (DSub.lift ρ)) (B.dsubst (DSub.lift ρ)) (C.dsubst (DSub.lift ρ))
              (f0.dsubst (DSub.lift ρ)) (g0.dsubst (DSub.lift ρ))
              (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ)) := by
          have h0 := hTubeW ρ (s'.subst ρ) hsatρ
          simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
            dsub_lift_dsubExt_wk1, dim_dshift_dsubExt] at h0
          rw [← dsub_comp_single, ← Tm.dsubst_comp, ← Tm.dsubst1] at h0
          exact h0
        have hRhsEq : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp (DSub.single r') σ))
            (.coePushout (A.dsubst (DSub.lift ρ)) (B.dsubst (DSub.lift ρ)) (C.dsubst (DSub.lift ρ))
              (f0.dsubst (DSub.lift ρ)) (g0.dsubst (DSub.lift ρ))
              (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ))
            ((coePushoutFhcomReduct A B C f0 g0 r r' s s' φ t c).dsubst ρ) := by
          rw [coePushoutFhcomReduct_dsubst]
          simp only [coePushoutFhcomReduct]
          have hFh := fhcom_pushout_face_eq hAv hBv hCv
            (A := (A.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (B := (B.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (C := (C.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (f0 := (f0.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (g0 := (g0.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (r := s.subst ρ) (r' := s'.subst ρ) (φ := φ.dsubst ρ)
            (t := .coePushout ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              ((B.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((C.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              ((f0.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((g0.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              (r.subst ρ).dshift (r'.subst ρ).dshift (t.dsubst (DSub.lift ρ)))
            (a := .coePushout (A.dsubst (DSub.lift ρ)) (B.dsubst (DSub.lift ρ)) (C.dsubst (DSub.lift ρ))
              (f0.dsubst (DSub.lift ρ)) (g0.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ))
            ((cofSat_dsubst DSub.id ρ φ).mpr (by rwa [DSub.id_comp]))
            (by rw [hFaceEq]; exact hVal)
            (fun η hssη => by
              have hsatη := cofSat_mono η ρ φ hsatρ
              have h0 := hBdW (DSub.comp η ρ) hsatη
              have hss' : s.subst (DSub.comp η ρ) = s'.subst (DSub.comp η ρ) := by
                simpa only [Dim.subst_comp] using hssη
              have hEqT : (((Tm.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
                    (f0.dsubst DSub.wk1) (g0.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst (DSub.comp η ρ)) =
                  (((Tm.coePushout ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
                    ((B.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((C.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
                    ((f0.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((g0.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
                    (r.subst ρ).dshift (r'.subst ρ).dshift (t.dsubst (DSub.lift ρ))).dsubst1 (s'.subst ρ)).dsubst η) := by
                rw [hFaceEq]
                simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp,
                  dsub_lift_single_wk1, DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift,
                  Dim.subst_id, DSub.lift_comp]
                congr 1
                rw [DSub.comp_assoc, dsub_comp_single, hss', ← dsub_comp_single, ← DSub.comp_assoc]
              have hEqC : ((Tm.coePushout A B C f0 g0 r r' c).dsubst (DSub.comp η ρ)) =
                  ((Tm.coePushout (A.dsubst (DSub.lift ρ)) (B.dsubst (DSub.lift ρ)) (C.dsubst (DSub.lift ρ))
                    (f0.dsubst (DSub.lift ρ)) (g0.dsubst (DSub.lift ρ))
                    (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)).dsubst η) := by
                simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Tm.dsubst_comp]
              rw [hEqT, hEqC, ← DSub.comp_assoc] at h0
              exact h0.sym)
          rw [hFaceEq] at hFh
          exact hFh.sym
        exact .mk hs1 .refl hRhsEq (hw.res hAv hBv hCv ρ)
      | false =>
        have hs1 : Steps S ((Tm.coePushout A B C f0 g0 r r' (.fhcom (.pushout XA XB XC xf xg) s s' φ t c)).dsubst ρ)
            ((coePushoutFhcomReduct A B C f0 g0 r r' s s' φ t c).dsubst ρ) := by
          rw [coePushoutFhcomReduct_dsubst]
          simp only [Tm.dsubst, Ty.dsubst]
          exact .single (.coePushout_fhcom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrrρ hssρ hcφ)
        exact .mk hs1 .refl (hw.res hAv hBv hCv ρ) (hw.res hAv hBv hCv ρ)

/-- Main `coePushout` congruence & soundness theorem, proved by induction on `PushoutRel`. -/
theorem coePushout_ok {S : Sig} {l d : Nat}
    {A10 A20 B10 B20 C10 C20 : Ty d 0} {f g : Tm d 0} {RA RB RC : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hB0 : SemTyAt S l B10 B20 RB) (hKB0 : KanTy S l B10 B20 RB)
    (hC0 : SemTyAt S l C10 C20 RC) (hKC0 : KanTy S l C10 C20 RC)
    {k : Nat} {σ : DSub (k + 1) d} {A1 A2 B1 B2 C1 C2 : Ty (k + 1) 0} {f1 f2 g1 g2 : Tm (k + 1) 0}
    (hA1 : SemTyAt S l A1 (A10.dsubst σ) (RA.res σ))
    (hA2 : SemTyAt S l A2 (A20.dsubst σ) (RA.res σ))
    (hB1 : SemTyAt S l B1 (B10.dsubst σ) (RB.res σ))
    (hB2 : SemTyAt S l B2 (B20.dsubst σ) (RB.res σ))
    (hC1 : SemTyAt S l C1 (C10.dsubst σ) (RC.res σ))
    (hC2 : SemTyAt S l C2 (C20.dsubst σ) (RC.res σ))
    (hf1 : (ArrowPer RC RA).rel σ f1 (f.dsubst σ))
    (hf2 : (ArrowPer RC RA).rel σ f2 (f.dsubst σ))
    (hg1 : (ArrowPer RC RB).rel σ g1 (g.dsubst σ))
    (hg2 : (ArrowPer RC RB).rel σ g2 (g.dsubst σ))
    (r r' : Dim k) {b1 b2 : Tm k 0}
    (hb : PushoutRel S RA RB RC f g (DSub.comp (DSub.single r) σ) b1 b2) :
    PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (.coePushout A1 B1 C1 f1 g1 r r' b1) (.coePushout A2 B2 C2 f2 g2 r r' b2) := by
  have hAv := semTyAt_valid hA0
  have hBv := semTyAt_valid hB0
  have hCv := semTyAt_valid hC0
  have hGen : ∀ {m : Nat} {ψ : DSub m d} {u1 u2 : Tm m 0},
      PushoutRel S RA RB RC f g ψ u1 u2 →
      ∀ (σ : DSub (m + 1) d) (r r' : Dim m)
        (A1 A2 B1 B2 C1 C2 : Ty (m + 1) 0) (f1 f2 g1 g2 : Tm (m + 1) 0),
        ψ = DSub.comp (DSub.single r) σ →
        SemTyAt S l A1 (A10.dsubst σ) (RA.res σ) →
        SemTyAt S l A2 (A20.dsubst σ) (RA.res σ) →
        SemTyAt S l B1 (B10.dsubst σ) (RB.res σ) →
        SemTyAt S l B2 (B20.dsubst σ) (RB.res σ) →
        SemTyAt S l C1 (C10.dsubst σ) (RC.res σ) →
        SemTyAt S l C2 (C20.dsubst σ) (RC.res σ) →
        (ArrowPer RC RA).rel σ f1 (f.dsubst σ) →
        (ArrowPer RC RA).rel σ f2 (f.dsubst σ) →
        (ArrowPer RC RB).rel σ g1 (g.dsubst σ) →
        (ArrowPer RC RB).rel σ g2 (g.dsubst σ) →
        PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
          (.coePushout A1 B1 C1 f1 g1 r r' u1) (.coePushout A2 B2 C2 f2 g2 r r' u2) := by
    intro m ψ u1 u2 hu
    refine PushoutRel.ind
      (fun {m} ψ u1 u2 =>
        ∀ (σ : DSub (m + 1) d) (r r' : Dim m)
          (A1 A2 B1 B2 C1 C2 : Ty (m + 1) 0) (f1 f2 g1 g2 : Tm (m + 1) 0),
          ψ = DSub.comp (DSub.single r) σ →
          SemTyAt S l A1 (A10.dsubst σ) (RA.res σ) →
          SemTyAt S l A2 (A20.dsubst σ) (RA.res σ) →
          SemTyAt S l B1 (B10.dsubst σ) (RB.res σ) →
          SemTyAt S l B2 (B20.dsubst σ) (RB.res σ) →
          SemTyAt S l C1 (C10.dsubst σ) (RC.res σ) →
          SemTyAt S l C2 (C20.dsubst σ) (RC.res σ) →
          (ArrowPer RC RA).rel σ f1 (f.dsubst σ) →
          (ArrowPer RC RA).rel σ f2 (f.dsubst σ) →
          (ArrowPer RC RB).rel σ g1 (g.dsubst σ) →
          (ArrowPer RC RB).rel σ g2 (g.dsubst σ) →
          PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
            (.coePushout A1 B1 C1 f1 g1 r r' u1) (.coePushout A2 B2 C2 f2 g2 r r' u2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu
    · -- inlP
      intro _ _ a1 a2 ha σ r r' A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 hψ hA1 hA2 _ _ _ _ _ _ _ _
      subst hψ
      have hCoe : RA.rel (DSub.comp (DSub.single r') σ) (Tm.coe A1 r r' a1) (Tm.coe A2 r r' a2) :=
        coe_of_kan_p hKA0 hA1 hA2 ha
      have hL := coePushout_inlP_eq (f := f) (g := g) (RB := RB) (RC := RC)
        hA0 hKA0 (B := B1) (C := C1) (f0 := f1) (g0 := g1) hA1 r r' (hAv.refl_left ha)
      have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) :=
        semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      have hR := coePushout_inlP_eq (f := f) (g := g) (RB := RB) (RC := RC)
        hA0 hKA0 (B := B2) (C := C2) (f0 := f2) (g0 := g2) hA2_1 r r' (hAv.refl_right ha)
      exact hL.trans ((PushoutRel.inlP hCoe).trans hR.sym)
    · -- inrP
      intro _ _ b1 b2 hb σ r r' A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 hψ _ _ hB1 hB2 _ _ _ _ _ _
      subst hψ
      have hCoe : RB.rel (DSub.comp (DSub.single r') σ) (Tm.coe B1 r r' b1) (Tm.coe B2 r r' b2) :=
        coe_of_kan_p hKB0 hB1 hB2 hb
      have hL := coePushout_inrP_eq (f := f) (g := g) (RA := RA) (RC := RC)
        hB0 hKB0 (A := A1) (C := C1) (f0 := f1) (g0 := g1) hB1 r r' (hBv.refl_left hb)
      have hB2_1 : SemTyAt S l B2 (B10.dsubst σ) (RB.res σ) :=
        semTyAt_trans hB2 (semTyAt_dsubst σ (semTyAt_sym hB0))
      have hR := coePushout_inrP_eq (f := f) (g := g) (RA := RA) (RC := RC)
        hB0 hKB0 (A := A2) (C := C2) (f0 := f2) (g0 := g2) hB2_1 r r' (hBv.refl_right hb)
      exact hL.trans ((PushoutRel.inrP hCoe).trans hR.sym)
    · -- glueP
      intro _ _ f01 f02 g01 g02 c1 c2 i hf01 hf02 hg01 hg02 hc
        σ r r' A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 hψ hA1 hA2 hB1 hB2 hC1 hC2 hf1 hf2 hg1 hg2
      subst hψ
      have hA2_1 := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      have hB2_1 := semTyAt_trans hB2 (semTyAt_dsubst σ (semTyAt_sym hB0))
      have hC2_1 := semTyAt_trans hC2 (semTyAt_dsubst σ (semTyAt_sym hC0))
      have hL := coePushout_glueP_eq hA0 hKA0 hB0 hKB0 hC0 hKC0 hA1 hB1 hC1 hf1 hg1 r r' (.var i)
        hf01 hg01 (hCv.refl_left hc)
      have hR := coePushout_glueP_eq hA0 hKA0 hB0 hKB0 hC0 hKC0 hA2_1 hB2_1 hC2_1 hf2 hg2 r r' (.var i)
        hf02 hg02 (hCv.refl_right hc)
      have hMid := coePushoutGlueReduct_ok hA0 hKA0 hB0 hKB0 hC0 hKC0
        hA1 hA2 hB1 hB2 hC1 hC2 hf1 hf2 hg1 hg2 r r' (.var i) hc
      exact hL.trans (hMid.trans hR.sym)
    · -- fhcom
      intro m ψ XA1 XA2 XB1 XB2 XC1 XC2 xf1 xf2 xg1 xg2 s s' φ1 φ2 t1 t2 c1 c2 _ _
        hφ ht hc ihc hbd1 hbd2
        σ r r' A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 hψ hA1 hA2 hB1 hB2 hC1 hC2 hf1 hf2 hg1 hg2
      subst hψ
      have hTubeW : ∀ {p : Nat} (τ : DSub p m) (u : Dim p), CofSat τ φ1 →
          PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r') σ))
            ((Tm.coePushout (A1.dsubst DSub.wk1) (B1.dsubst DSub.wk1) (C1.dsubst DSub.wk1)
              (f1.dsubst DSub.wk1) (g1.dsubst DSub.wk1) r.dshift r'.dshift t1).dsubst (dsubExt τ u))
            ((Tm.coePushout (A2.dsubst DSub.wk1) (B2.dsubst DSub.wk1) (C2.dsubst DSub.wk1)
              (f2.dsubst DSub.wk1) (g2.dsubst DSub.wk1) r.dshift r'.dshift t2).dsubst (dsubExt τ u)) := by
        intro p τ u hτ
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
          dsub_lift_dsubExt_wk1, dim_dshift_dsubExt]
        rw [dsub_comp_single_lift_eq]
        exact (ht τ u hτ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (B1.dsubst (DSub.lift τ)) (B2.dsubst (DSub.lift τ))
          (C1.dsubst (DSub.lift τ)) (C2.dsubst (DSub.lift τ))
          (f1.dsubst (DSub.lift τ)) (f2.dsubst (DSub.lift τ))
          (g1.dsubst (DSub.lift τ)) (g2.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB2)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC2)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hf1 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hf2 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hg1 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hg2 q ha)
      have hCapW : PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
          (.coePushout A1 B1 C1 f1 g1 r r' c1) (.coePushout A2 B2 C2 f2 g2 r r' c2) :=
        ihc σ r r' A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 rfl hA1 hA2 hB1 hB2 hC1 hC2 hf1 hf2 hg1 hg2
      have hBdW1 : ∀ {p : Nat} (τ : DSub p m), CofSat τ φ1 →
          PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (((Tm.coePushout (A1.dsubst DSub.wk1) (B1.dsubst DSub.wk1) (C1.dsubst DSub.wk1)
              (f1.dsubst DSub.wk1) (g1.dsubst DSub.wk1) r.dshift r'.dshift t1).dsubst1 s).dsubst τ)
            ((Tm.coePushout A1 B1 C1 f1 g1 r r' c1).dsubst τ) := by
        intro p τ hτ
        have hL : ((Tm.coePushout (A1.dsubst DSub.wk1) (B1.dsubst DSub.wk1) (C1.dsubst DSub.wk1)
              (f1.dsubst DSub.wk1) (g1.dsubst DSub.wk1) r.dshift r'.dshift t1).dsubst1 s).dsubst τ =
            .coePushout (A1.dsubst (DSub.lift τ)) (B1.dsubst (DSub.lift τ)) (C1.dsubst (DSub.lift τ))
              (f1.dsubst (DSub.lift τ)) (g1.dsubst (DSub.lift τ))
              (r.subst τ) (r'.subst τ) ((t1.dsubst1 s).dsubst τ) := by
          simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
            DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
        rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        have hA1_2 := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
        have hB1_2 := semTyAt_trans hB1 (semTyAt_dsubst σ hB0)
        have hC1_2 := semTyAt_trans hC1 (semTyAt_dsubst σ hC0)
        exact (hbd1 τ hτ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A1.dsubst (DSub.lift τ))
          (B1.dsubst (DSub.lift τ)) (B1.dsubst (DSub.lift τ))
          (C1.dsubst (DSub.lift τ)) (C1.dsubst (DSub.lift τ))
          (f1.dsubst (DSub.lift τ)) (f1.dsubst (DSub.lift τ))
          (g1.dsubst (DSub.lift τ)) (g1.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1_2)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB1_2)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC1_2)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hf1 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hf1 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hg1 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hg1 q ha)
      have hBdW2 : ∀ {p : Nat} (τ : DSub p m), CofSat τ φ2 →
          PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (((Tm.coePushout (A2.dsubst DSub.wk1) (B2.dsubst DSub.wk1) (C2.dsubst DSub.wk1)
              (f2.dsubst DSub.wk1) (g2.dsubst DSub.wk1) r.dshift r'.dshift t2).dsubst1 s).dsubst τ)
            ((Tm.coePushout A2 B2 C2 f2 g2 r r' c2).dsubst τ) := by
        intro p τ hτ
        have hτ1 := (hφ τ).mpr hτ
        have hL : ((Tm.coePushout (A2.dsubst DSub.wk1) (B2.dsubst DSub.wk1) (C2.dsubst DSub.wk1)
              (f2.dsubst DSub.wk1) (g2.dsubst DSub.wk1) r.dshift r'.dshift t2).dsubst1 s).dsubst τ =
            .coePushout (A2.dsubst (DSub.lift τ)) (B2.dsubst (DSub.lift τ)) (C2.dsubst (DSub.lift τ))
              (f2.dsubst (DSub.lift τ)) (g2.dsubst (DSub.lift τ))
              (r.subst τ) (r'.subst τ) ((t2.dsubst1 s).dsubst τ) := by
          simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
            DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
        rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        have hA2_1 := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
        have hB2_1 := semTyAt_trans hB2 (semTyAt_dsubst σ (semTyAt_sym hB0))
        have hC2_1 := semTyAt_trans hC2 (semTyAt_dsubst σ (semTyAt_sym hC0))
        exact (hbd2 τ hτ1).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A2.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (B2.dsubst (DSub.lift τ)) (B2.dsubst (DSub.lift τ))
          (C2.dsubst (DSub.lift τ)) (C2.dsubst (DSub.lift τ))
          (f2.dsubst (DSub.lift τ)) (f2.dsubst (DSub.lift τ))
          (g2.dsubst (DSub.lift τ)) (g2.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB2)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC2)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hf2 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hf2 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hg2 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hg2 q ha)
      have hw : PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
          (coePushoutFhcomReduct A1 B1 C1 f1 g1 r r' s s' φ1 t1 c1)
          (coePushoutFhcomReduct A2 B2 C2 f2 g2 r r' s s' φ2 t2 c2) :=
        fhcom_pushout_ok hAv hBv hCv hφ hTubeW hCapW hBdW1
      have hL := coePushout_fhcom_step_left hAv hBv hCv (XA := XA1) (XB := XB1) (XC := XC1)
        (xf := xf1) (xg := xg1) r r' s s' φ1 t1 c1
        (fun τ u hτ => (ht τ u hτ).1.refl_left) hc.refl_left (fun τ hτ => (hbd1 τ hτ).1)
        (fun τ u hτ => (hTubeW τ u hτ).refl_left) hCapW.refl_left hBdW1 hw.refl_left
      have hR := coePushout_fhcom_step_left hAv hBv hCv (XA := XA2) (XB := XB2) (XC := XC2)
        (xf := xf2) (xg := xg2) r r' s s' φ2 t2 c2
        (fun τ u hτ => (ht τ u ((hφ τ).mpr hτ)).1.refl_right) hc.refl_right
        (fun τ hτ => (hbd2 τ ((hφ τ).mpr hτ)).1)
        (fun τ u hτ => (hTubeW τ u ((hφ τ).mpr hτ)).refl_right) hCapW.refl_right hBdW2 hw.refl_right
      exact hL.trans (hw.trans hR.sym)
    · -- coh_exp
      intro m ψ u1 u2 u1' u2' hu' ih' hexp
        σ r r' A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 hψ hA1 hA2 hB1 hB2 hC1 hC2 hf1 hf2 hg1 hg2
      subst hψ
      have hTarget := ih' σ r r' A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 rfl hA1 hA2 hB1 hB2 hC1 hC2 hf1 hf2 hg1 hg2
      refine .coh_exp hTarget fun ρ => ?_
      obtain ⟨v1, v2, hs1, hs2, hv1, ihv1, hv2, ihv2⟩ := hexp ρ
      by_cases hrrρ : r.subst ρ = r'.subst ρ
      · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
          rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
        have hRefl1 := coePushout_refl_res hAv hBv hCv ρ (A := A1) (B := B1) (C := C1) (f0 := f1) (g0 := g1) hrrρ
          (by rw [← hEqSub]; exact (hu'.res hAv hBv hCv ρ).refl_left)
        have hRefl2 := coePushout_refl_res hAv hBv hCv ρ (A := A2) (B := B2) (C := C2) (f0 := f2) (g0 := g2) hrrρ
          (by rw [← hEqSub]; exact (hu'.res hAv hBv hCv ρ).refl_right)
        rw [hEqSub] at hv1 hv2
        exact .mk ((Steps.single (.coePushout_refl _ _ _ _ _ _ _ _ hrrρ)).trans hs1)
          ((Steps.single (.coePushout_refl _ _ _ _ _ _ _ _ hrrρ)).trans hs2)
          (hv1.trans hRefl1.sym) (hv2.trans hRefl2.sym)
      · have hA1_2 := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
        have hB1_2 := semTyAt_trans hB1 (semTyAt_dsubst σ hB0)
        have hC1_2 := semTyAt_trans hC1 (semTyAt_dsubst σ hC0)
        have hA2_1 := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
        have hB2_1 := semTyAt_trans hB2 (semTyAt_dsubst σ (semTyAt_sym hB0))
        have hC2_1 := semTyAt_trans hC2 (semTyAt_dsubst σ (semTyAt_sym hC0))
        have h1 := ihv1 (DSub.comp (DSub.lift ρ) σ) (r.subst ρ) (r'.subst ρ)
          (A1.dsubst (DSub.lift ρ)) (A1.dsubst (DSub.lift ρ))
          (B1.dsubst (DSub.lift ρ)) (B1.dsubst (DSub.lift ρ))
          (C1.dsubst (DSub.lift ρ)) (C1.dsubst (DSub.lift ρ))
          (f1.dsubst (DSub.lift ρ)) (f1.dsubst (DSub.lift ρ))
          (g1.dsubst (DSub.lift ρ)) (g1.dsubst (DSub.lift ρ))
          (dsub_comp_single_lift_eq ρ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA1_2)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hB1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hB1_2)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hC1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hC1_2)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift ρ) hf1 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift ρ) hf1 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift ρ) hg1 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift ρ) hg1 q ha)
        have h2 := ihv2 (DSub.comp (DSub.lift ρ) σ) (r.subst ρ) (r'.subst ρ)
          (A2.dsubst (DSub.lift ρ)) (A2.dsubst (DSub.lift ρ))
          (B2.dsubst (DSub.lift ρ)) (B2.dsubst (DSub.lift ρ))
          (C2.dsubst (DSub.lift ρ)) (C2.dsubst (DSub.lift ρ))
          (f2.dsubst (DSub.lift ρ)) (f2.dsubst (DSub.lift ρ))
          (g2.dsubst (DSub.lift ρ)) (g2.dsubst (DSub.lift ρ))
          (dsub_comp_single_lift_eq ρ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA2)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hB2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hB2)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hC2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hC2)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift ρ) hf2 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift ρ) hf2 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift ρ) hg2 q ha)
          (fun {_} q _ _ ha => arrow_res_sub (DSub.lift ρ) hg2 q ha)
        rw [← dsub_comp_single_lift_eq] at h1 h2
        exact .mk (steps_coePushout hrrρ hs1) (steps_coePushout hrrρ hs2) h1 h2
    · -- sym
      intro _ _ _ _ _ ih σ r r' A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 hψ hA1 hA2 hB1 hB2 hC1 hC2 hf1 hf2 hg1 hg2
      have hA1_2 := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
      have hB1_2 := semTyAt_trans hB1 (semTyAt_dsubst σ hB0)
      have hC1_2 := semTyAt_trans hC1 (semTyAt_dsubst σ hC0)
      have hA2_1 := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      have hB2_1 := semTyAt_trans hB2 (semTyAt_dsubst σ (semTyAt_sym hB0))
      have hC2_1 := semTyAt_trans hC2 (semTyAt_dsubst σ (semTyAt_sym hC0))
      exact (ih σ r r' A2 A1 B2 B1 C2 C1 f2 f1 g2 g1 hψ hA2_1 hA1_2 hB2_1 hB1_2 hC2_1 hC1_2 hf2 hf1 hg2 hg1).sym
    · -- trans
      intro _ _ _ _ _ _ _ ih1 ih2 σ r r' A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 hψ hA1 hA2 hB1 hB2 hC1 hC2 hf1 hf2 hg1 hg2
      have hA2_1 := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      have hB2_1 := semTyAt_trans hB2 (semTyAt_dsubst σ (semTyAt_sym hB0))
      have hC2_1 := semTyAt_trans hC2 (semTyAt_dsubst σ (semTyAt_sym hC0))
      exact (ih1 σ r r' A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 hψ hA1 hA2 hB1 hB2 hC1 hC2 hf1 hf2 hg1 hg2).trans
        (ih2 σ r r' A2 A2 B2 B2 C2 C2 f2 f2 g2 g2 hψ hA2_1 hA2 hB2_1 hB2 hC2_1 hC2 hf2 hf2 hg2 hg2)
  exact hGen hb σ r r' A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 rfl hA1 hA2 hB1 hB2 hC1 hC2 hf1 hf2 hg1 hg2

theorem coePushout_fhcom_eq {S : Sig} {l d k : Nat}
    {A10 A20 B10 B20 C10 C20 : Ty d 0} {f g : Tm d 0} {RA RB RC : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hB0 : SemTyAt S l B10 B20 RB) (hKB0 : KanTy S l B10 B20 RB)
    (hC0 : SemTyAt S l C10 C20 RC) (hKC0 : KanTy S l C10 C20 RC)
    {σ : DSub (k + 1) d} {A B C : Ty (k + 1) 0} {f0 g0 : Tm (k + 1) 0}
    {XA XB XC : Ty k 0} {xf xg : Tm k 0}
    (hA : SemTyAt S l A (A10.dsubst σ) (RA.res σ))
    (hB : SemTyAt S l B (B10.dsubst σ) (RB.res σ))
    (hC : SemTyAt S l C (C10.dsubst σ) (RC.res σ))
    (hf0 : (ArrowPer RC RA).rel σ f0 (f.dsubst σ))
    (hg0 : (ArrowPer RC RB).rel σ g0 (g.dsubst σ))
    (r r' s s' : Dim k) (φ : Cof k) (t : Tm (k + 1) 0) (c : Tm k 0)
    (ht : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r) σ))
        (t.dsubst (dsubExt τ u)) (t.dsubst (dsubExt τ u)))
    (hc : PushoutRel S RA RB RC f g (DSub.comp (DSub.single r) σ) c c)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r) σ))
        ((t.dsubst1 s).dsubst τ) (c.dsubst τ)) :
    PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (.coePushout A B C f0 g0 r r' (.fhcom (.pushout XA XB XC xf xg) s s' φ t c))
      (coePushoutFhcomReduct A B C f0 g0 r r' s s' φ t c) := by
  have hAv := semTyAt_valid hA0
  have hBv := semTyAt_valid hB0
  have hCv := semTyAt_valid hC0
  have hA2 := semTyAt_trans hA (semTyAt_dsubst σ hA0)
  have hB2 := semTyAt_trans hB (semTyAt_dsubst σ hB0)
  have hC2 := semTyAt_trans hC (semTyAt_dsubst σ hC0)
  have hTubeW : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((Tm.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
          (f0.dsubst DSub.wk1) (g0.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u))
        ((Tm.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
          (f0.dsubst DSub.wk1) (g0.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u)) := by
    intro m τ u hτ
    simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
      dsub_lift_dsubExt_wk1, dim_dshift_dsubExt]
    rw [dsub_comp_single_lift_eq]
    exact coePushout_ok hA0 hKA0 hB0 hKB0 hC0 hKC0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB2)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC2)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hf0 q ha)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hf0 q ha)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hg0 q ha)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hg0 q ha)
      (r.subst τ) (r'.subst τ) (by rw [← dsub_comp_single_lift_eq]; exact ht τ u hτ)
  have hCapW : PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (.coePushout A B C f0 g0 r r' c) (.coePushout A B C f0 g0 r r' c) :=
    coePushout_ok hA0 hKA0 hB0 hKB0 hC0 hKC0 hA hA2 hB hB2 hC hC2 hf0 hf0 hg0 hg0 r r' hc
  have hBdW : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (((Tm.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
          (f0.dsubst DSub.wk1) (g0.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst τ)
        ((Tm.coePushout A B C f0 g0 r r' c).dsubst τ) := by
    intro m τ hτ
    have hL : ((Tm.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
          (f0.dsubst DSub.wk1) (g0.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst τ =
        .coePushout (A.dsubst (DSub.lift τ)) (B.dsubst (DSub.lift τ)) (C.dsubst (DSub.lift τ))
          (f0.dsubst (DSub.lift τ)) (g0.dsubst (DSub.lift τ))
          (r.subst τ) (r'.subst τ) ((t.dsubst1 s).dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
        DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
    rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
    exact coePushout_ok hA0 hKA0 hB0 hKB0 hC0 hKC0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB2)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hC2)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hf0 q ha)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hf0 q ha)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hg0 q ha)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hg0 q ha)
      (r.subst τ) (r'.subst τ) (by rw [← dsub_comp_single_lift_eq]; exact hbd τ hτ)
  have hw := fhcom_pushout_ok hAv hBv hCv
    (A1 := A.dsubst1 r') (A2 := A.dsubst1 r')
    (B1 := B.dsubst1 r') (B2 := B.dsubst1 r')
    (C1 := C.dsubst1 r') (C2 := C.dsubst1 r')
    (f1 := f0.dsubst1 r') (f2 := f0.dsubst1 r')
    (g1 := g0.dsubst1 r') (g2 := g0.dsubst1 r')
    (r := s) (r' := s') (fun _ => Iff.rfl) hTubeW hCapW hBdW
  exact coePushout_fhcom_step_left hAv hBv hCv r r' s s' φ t c ht hc hbd hTubeW hCapW hBdW hw

/-! ## 4. Kan Composition (`comPushoutReduct_ok` & `kanTy_pushout`) -/

/-- Semantic congruence of `comPushoutReduct` for semantically equal pushout-type lines. -/
theorem comPushoutReduct_ok {S : Sig} {l d : Nat}
    {A10 A20 B10 B20 C10 C20 : Ty d 0} {f g : Tm d 0} {RA RB RC : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hB0 : SemTyAt S l B10 B20 RB) (hKB0 : KanTy S l B10 B20 RB)
    (hC0 : SemTyAt S l C10 C20 RC) (hKC0 : KanTy S l C10 C20 RC)
    {k : Nat} {σ : DSub (k + 1) d}
    {PA1 PA2 PB1 PB2 PC1 PC2 : Ty (k + 1) 0} {pf1 pf2 pg1 pg2 : Tm (k + 1) 0}
    (hPA1 : SemTyAt S l PA1 (A10.dsubst σ) (RA.res σ))
    (hPA2 : SemTyAt S l PA2 (A20.dsubst σ) (RA.res σ))
    (hPB1 : SemTyAt S l PB1 (B10.dsubst σ) (RB.res σ))
    (hPB2 : SemTyAt S l PB2 (B20.dsubst σ) (RB.res σ))
    (hPC1 : SemTyAt S l PC1 (C10.dsubst σ) (RC.res σ))
    (hPC2 : SemTyAt S l PC2 (C20.dsubst σ) (RC.res σ))
    (hpf1 : (ArrowPer RC RA).rel σ pf1 (f.dsubst σ))
    (hpf2 : (ArrowPer RC RA).rel σ pf2 (f.dsubst σ))
    (hpg1 : (ArrowPer RC RB).rel σ pg1 (g.dsubst σ))
    (hpg2 : (ArrowPer RC RB).rel σ pg2 (g.dsubst σ))
    (r r' : Dim k) (φ1 φ2 : Cof k) (t1 t2 : Tm (k + 1) 0) (b1 b2 : Tm k 0)
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      PushoutRel S RA RB RC f g (DSub.comp (DSub.lift τ) σ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : PushoutRel S RA RB RC f g (DSub.comp (DSub.single r) σ) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      PushoutRel S RA RB RC f g (DSub.comp τ (DSub.comp (DSub.single r) σ)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    PushoutRel S RA RB RC f g (DSub.comp (DSub.single r') σ)
      (comPushoutReduct PA1 PB1 PC1 pf1 pg1 r r' φ1 t1 b1)
      (comPushoutReduct PA2 PB2 PC2 pf2 pg2 r r' φ2 t2 b2) := by
  have hAv := semTyAt_valid hA0
  have hBv := semTyAt_valid hB0
  have hCv := semTyAt_valid hC0
  refine fhcom_pushout_ok hAv hBv hCv hφ ?_
    (coePushout_ok hA0 hKA0 hB0 hKB0 hC0 hKC0 hPA1 hPA2 hPB1 hPB2 hPC1 hPC2 hpf1 hpf2 hpg1 hpg2 r r' hb) ?_
  · intro m τ s hτ
    simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
      dsub_lift_dsubExt_wk1, Dim.subst_var, dsubExt, DSub.comp, dim_dshift_dsubExt]
    rw [dsub_comp_single_lift_eq]
    have ht_s : PushoutRel S RA RB RC f g (DSub.comp (DSub.single s) (DSub.comp (DSub.lift τ) σ))
        (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) := by
      have h0 := (ht τ hτ).res hAv hBv hCv (DSub.single s)
      have hEq1 : DSub.comp (DSub.single s) (DSub.lift τ) = dsubExt τ s := by
        rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
      rw [Tm.dsubst_comp, Tm.dsubst_comp, hEq1] at h0
      exact h0
    exact coePushout_ok hA0 hKA0 hB0 hKB0 hC0 hKC0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPA1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPA2)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPB1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPB2)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPC1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPC2)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hpf1 q ha)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hpf2 q ha)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hpg1 q ha)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hpg2 q ha)
      s (r'.subst τ) ht_s
  · intro m τ hτ
    have hL : ((Tm.coePushout (PA1.dsubst DSub.wk1) (PB1.dsubst DSub.wk1) (PC1.dsubst DSub.wk1)
          (pf1.dsubst DSub.wk1) (pg1.dsubst DSub.wk1) (.var 0) r'.dshift t1).dsubst1 r).dsubst τ =
        .coePushout (PA1.dsubst (DSub.lift τ)) (PB1.dsubst (DSub.lift τ)) (PC1.dsubst (DSub.lift τ))
          (pf1.dsubst (DSub.lift τ)) (pg1.dsubst (DSub.lift τ))
          (r.subst τ) (r'.subst τ) ((t1.dsubst1 r).dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
        DSub.comp_id, Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift, Dim.subst_comp,
        DSub.single_shift, Dim.subst_id]
    rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
    have hPA1_2 := semTyAt_trans hPA1 (semTyAt_dsubst σ hA0)
    have hPB1_2 := semTyAt_trans hPB1 (semTyAt_dsubst σ hB0)
    have hPC1_2 := semTyAt_trans hPC1 (semTyAt_dsubst σ hC0)
    exact coePushout_ok hA0 hKA0 hB0 hKB0 hC0 hKC0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPA1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPA1_2)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPB1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPB1_2)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPC1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPC1_2)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hpf1 q ha)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hpf1 q ha)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hpg1 q ha)
      (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hpg1 q ha)
      (r.subst τ) (r'.subst τ) (by rw [← dsub_comp_single_lift_eq]; exact hbd τ hτ)

/-- `Pushout A B C f g` is `KanTy` given `KanTy` on `A`, `B`, `C`. -/
theorem kanTy_pushout {S : Sig} {l d : Nat}
    {T1 T2 A10 A20 B10 B20 C10 C20 : Ty d 0} {f0 g0 : Tm d 0} {RA RB RC : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hB0 : SemTyAt S l B10 B20 RB) (hKB0 : KanTy S l B10 B20 RB)
    (hC0 : SemTyAt S l C10 C20 RC) (hKC0 : KanTy S l C10 C20 RC)
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ∃ XA1 XA2 XB1 XB2 XC1 XC2 xf1 xf2 xg1 xg2,
      TySteps S (T1.dsubst ψ) (.pushout XA1 XB1 XC1 xf1 xg1) ∧
      TySteps S (T2.dsubst ψ) (.pushout XA2 XB2 XC2 xf2 xg2) ∧
      SemTyAt S l XA1 (A10.dsubst ψ) (RA.res ψ) ∧ SemTyAt S l XA2 (A20.dsubst ψ) (RA.res ψ) ∧
      SemTyAt S l XB1 (B10.dsubst ψ) (RB.res ψ) ∧ SemTyAt S l XB2 (B20.dsubst ψ) (RB.res ψ) ∧
      SemTyAt S l XC1 (C10.dsubst ψ) (RC.res ψ) ∧ SemTyAt S l XC2 (C20.dsubst ψ) (RC.res ψ) ∧
      (ArrowPer RC RA).rel ψ xf1 (f0.dsubst ψ) ∧ (ArrowPer RC RA).rel ψ xf2 (f0.dsubst ψ) ∧
      (ArrowPer RC RB).rel ψ xg1 (g0.dsubst ψ) ∧ (ArrowPer RC RB).rel ψ xg2 (g0.dsubst ψ)) :
    KanTy S l T1 T2 (PushoutPer S RA RB RC f0 g0) := by
  have hAv := semTyAt_valid hA0
  have hBv := semTyAt_valid hB0
  have hCv := semTyAt_valid hC0
  have hPv := perValid_pushout hAv hBv hCv (f := f0) (g := g0)
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hHead1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), ∃ PA1 PB1 PC1 pf1 pg1,
      TySteps S (A1.dsubst ψ) (.pushout PA1 PB1 PC1 pf1 pg1) ∧
      SemTyAt S l PA1 (A10.dsubst (DSub.comp ψ σ)) (RA.res (DSub.comp ψ σ)) ∧
      SemTyAt S l PB1 (B10.dsubst (DSub.comp ψ σ)) (RB.res (DSub.comp ψ σ)) ∧
      SemTyAt S l PC1 (C10.dsubst (DSub.comp ψ σ)) (RC.res (DSub.comp ψ σ)) ∧
      (ArrowPer RC RA).rel (DSub.comp ψ σ) pf1 (f0.dsubst (DSub.comp ψ σ)) ∧
      (ArrowPer RC RB).rel (DSub.comp ψ σ) pg1 (g0.dsubst (DSub.comp ψ σ)) := by
    intro m ψ
    obtain ⟨XA1, _, XB1, _, XC1, _, xf1, _, xg1, _, hT1, _, hXA1, _, hXB1, _, hXC1, _, hxf1, _, hxg1, _⟩ :=
      hBr (DSub.comp ψ σ)
    have hA1ψ : SemTyAt S l (A1.dsubst ψ) (T1.dsubst (DSub.comp ψ σ))
        (PushoutPer S (RA.res (DSub.comp ψ σ)) (RB.res (DSub.comp ψ σ)) (RC.res (DSub.comp ψ σ))
          (f0.dsubst (DSub.comp ψ σ)) (g0.dsubst (DSub.comp ψ σ))) := by
      simpa only [pushoutPer_res, Ty.dsubst_comp, Tm.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hA1
    obtain ⟨PA1, PB1, PC1, pf1, pg1, hP1s, hPA1X, hPB1X, hPC1X, hpf1X, hpg1X⟩ :=
      semTyAt_head_pushout hA1ψ hT1 (semTyAt_refl_left hXA1) (semTyAt_refl_left hXB1) (semTyAt_refl_left hXC1)
    have hpf1' : (ArrowPer RC RA).rel (DSub.comp ψ σ) pf1 (f0.dsubst (DSub.comp ψ σ)) := by
      have h0 : (ArrowPer RC RA).rel (DSub.comp ψ σ) pf1 xf1 := by
        intro q τ c1 c2 hc
        have h := hpf1X τ c1 c2 (by simpa only [CubPer.res_rel, DSub.comp_id] using hc)
        simpa only [CubPer.res_rel, DSub.comp_id] using h
      exact fun {_} q _ _ ha => arrow_trans_apply hAv hCv h0 hxf1 q ha
    have hpg1' : (ArrowPer RC RB).rel (DSub.comp ψ σ) pg1 (g0.dsubst (DSub.comp ψ σ)) := by
      have h0 : (ArrowPer RC RB).rel (DSub.comp ψ σ) pg1 xg1 := by
        intro q τ c1 c2 hc
        have h := hpg1X τ c1 c2 (by simpa only [CubPer.res_rel, DSub.comp_id] using hc)
        simpa only [CubPer.res_rel, DSub.comp_id] using h
      exact fun {_} q _ _ ha => arrow_trans_apply hBv hCv h0 hxg1 q ha
    exact ⟨PA1, PB1, PC1, pf1, pg1, hP1s, semTyAt_trans hPA1X hXA1, semTyAt_trans hPB1X hXB1,
      semTyAt_trans hPC1X hXC1, hpf1', hpg1'⟩
  have hHead2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), ∃ PA2 PB2 PC2 pf2 pg2,
      TySteps S (A2.dsubst ψ) (.pushout PA2 PB2 PC2 pf2 pg2) ∧
      SemTyAt S l PA2 (A20.dsubst (DSub.comp ψ σ)) (RA.res (DSub.comp ψ σ)) ∧
      SemTyAt S l PB2 (B20.dsubst (DSub.comp ψ σ)) (RB.res (DSub.comp ψ σ)) ∧
      SemTyAt S l PC2 (C20.dsubst (DSub.comp ψ σ)) (RC.res (DSub.comp ψ σ)) ∧
      (ArrowPer RC RA).rel (DSub.comp ψ σ) pf2 (f0.dsubst (DSub.comp ψ σ)) ∧
      (ArrowPer RC RB).rel (DSub.comp ψ σ) pg2 (g0.dsubst (DSub.comp ψ σ)) := by
    intro m ψ
    obtain ⟨_, XA2, _, XB2, _, XC2, _, xf2, _, xg2, _, hT2, _, hXA2, _, hXB2, _, hXC2, _, hxf2, _, hxg2⟩ :=
      hBr (DSub.comp ψ σ)
    have hA2ψ : SemTyAt S l (A2.dsubst ψ) (T2.dsubst (DSub.comp ψ σ))
        (PushoutPer S (RA.res (DSub.comp ψ σ)) (RB.res (DSub.comp ψ σ)) (RC.res (DSub.comp ψ σ))
          (f0.dsubst (DSub.comp ψ σ)) (g0.dsubst (DSub.comp ψ σ))) := by
      simpa only [pushoutPer_res, Ty.dsubst_comp, Tm.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hA2
    obtain ⟨PA2, PB2, PC2, pf2, pg2, hP2s, hPA2X, hPB2X, hPC2X, hpf2X, hpg2X⟩ :=
      semTyAt_head_pushout hA2ψ hT2 (semTyAt_refl_left hXA2) (semTyAt_refl_left hXB2) (semTyAt_refl_left hXC2)
    have hpf2' : (ArrowPer RC RA).rel (DSub.comp ψ σ) pf2 (f0.dsubst (DSub.comp ψ σ)) := by
      have h0 : (ArrowPer RC RA).rel (DSub.comp ψ σ) pf2 xf2 := by
        intro q τ c1 c2 hc
        have h := hpf2X τ c1 c2 (by simpa only [CubPer.res_rel, DSub.comp_id] using hc)
        simpa only [CubPer.res_rel, DSub.comp_id] using h
      exact fun {_} q _ _ ha => arrow_trans_apply hAv hCv h0 hxf2 q ha
    have hpg2' : (ArrowPer RC RB).rel (DSub.comp ψ σ) pg2 (g0.dsubst (DSub.comp ψ σ)) := by
      have h0 : (ArrowPer RC RB).rel (DSub.comp ψ σ) pg2 xg2 := by
        intro q τ c1 c2 hc
        have h := hpg2X τ c1 c2 (by simpa only [CubPer.res_rel, DSub.comp_id] using hc)
        simpa only [CubPer.res_rel, DSub.comp_id] using h
      exact fun {_} q _ _ ha => arrow_trans_apply hBv hCv h0 hxg2 q ha
    exact ⟨PA2, PB2, PC2, pf2, pg2, hP2s, semTyAt_trans hPA2X hXA2, semTyAt_trans hPB2X hXB2,
      semTyAt_trans hPC2X hXC2, hpf2', hpg2'⟩
  refine com_from_reduct (RA := (PushoutPer S RA RB RC f0 g0).res σ) (hPv.res_valid σ) hφ
    (fun τ hτ => ht τ hτ) hb
    (fun τ hτ => by rw [CubPer.res_rel, ← DSub.comp_assoc]; exact hbd τ hτ) fun hrr hφ0 => ?_
  obtain ⟨PA1, PB1, PC1, pf1, pg1, _, hPA1, hPB1, hPC1, hpf1, hpg1⟩ := hHead1 DSub.id
  obtain ⟨PA2, PB2, PC2, pf2, pg2, _, hPA2, hPB2, hPC2, hpf2, hpg2⟩ := hHead2 DSub.id
  rw [DSub.id_comp] at hPA1 hPB1 hPC1 hpf1 hpg1 hPA2 hPB2 hPC2 hpf2 hpg2
  let w1 := comPushoutReduct PA1 PB1 PC1 pf1 pg1 r r' φ1 t1 b1
  let w2 := comPushoutReduct PA2 PB2 PC2 pf2 pg2 r r' φ2 t2 b2
  have hw : PushoutRel S RA RB RC f0 g0 (DSub.comp (DSub.single r') σ) w1 w2 :=
    comPushoutReduct_ok hA0 hKA0 hB0 hKB0 hC0 hKC0
      hPA1 hPA2 hPB1 hPB2 hPC1 hPC2 hpf1 hpf2 hpg1 hpg2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hbd2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      PushoutRel S RA RB RC f0 g0 (DSub.comp τ (DSub.comp (DSub.single r) σ)) ((t2.dsubst1 r).dsubst τ) (b2.dsubst τ) := by
    intro m τ hτ
    have ht12 := (ht τ hτ).res hAv hBv hCv (DSub.single (r.subst τ))
    have hEq1 : (t1.dsubst (DSub.lift τ)).dsubst (DSub.single (r.subst τ)) = (t1.dsubst1 r).dsubst τ := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
    have hEq2 : (t2.dsubst (DSub.lift τ)).dsubst (DSub.single (r.subst τ)) = (t2.dsubst1 r).dsubst τ := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
    rw [hEq1, hEq2, ← dsub_comp_single_lift_eq] at ht12
    exact ht12.sym.trans ((hbd τ hτ).trans (hb.res hAv hBv hCv τ))
  refine ⟨w1, w2, hw, fun {m} τ hrrτ => ?_, fun {m} τ hφτ => ?_, fun {m} τ hrrτ hφτ => ?_⟩
  · -- r[τ] = r'[τ]
    have hEqSub : DSub.comp τ (DSub.comp (DSub.single r) σ) = DSub.comp τ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrτ]
    have h1 : PushoutRel S RA RB RC f0 g0 (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b1.dsubst τ) (w1.dsubst τ) := by
      rw [comPushoutReduct_dsubst]
      have hRefl := coePushout_refl_res hAv hBv hCv τ (A := PA1) (B := PB1) (C := PC1) (f0 := pf1) (g0 := pg1) hrrτ
        (by rw [← hEqSub]; exact (hb.res hAv hBv hCv τ).refl_left)
      have hFh := fhcom_pushout_refl_eq hAv hBv hCv
        (A := (PA1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (B := (PB1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (C := (PC1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (f0 := (pf1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (g0 := (pg1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (φ := φ1.dsubst τ)
        (t := .coePushout ((PA1.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          ((PB1.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((PC1.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          ((pf1.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((pg1.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          (.var 0) (r'.subst τ).dshift (t1.dsubst (DSub.lift τ)))
        hrrτ hRefl.refl_left
      exact (hFh.trans hRefl).sym
    have h2 : PushoutRel S RA RB RC f0 g0 (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b2.dsubst τ) (w2.dsubst τ) := by
      rw [comPushoutReduct_dsubst]
      have hRefl := coePushout_refl_res hAv hBv hCv τ (A := PA2) (B := PB2) (C := PC2) (f0 := pf2) (g0 := pg2) hrrτ
        (by rw [← hEqSub]; exact (hb.res hAv hBv hCv τ).refl_right)
      have hFh := fhcom_pushout_refl_eq hAv hBv hCv
        (A := (PA2.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (B := (PB2.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (C := (PC2.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (f0 := (pf2.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (g0 := (pg2.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (φ := φ2.dsubst τ)
        (t := .coePushout ((PA2.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          ((PB2.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((PC2.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          ((pf2.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((pg2.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          (.var 0) (r'.subst τ).dshift (t2.dsubst (DSub.lift τ)))
        hrrτ hRefl.refl_left
      exact (hFh.trans hRefl).sym
    rw [CubPer.res_rel, CubPer.res_rel, ← DSub.comp_assoc]
    exact ⟨h1, h2⟩
  · -- CofSat τ φ1
    have hφτ2 := (hφ τ).mp hφτ
    have hFaceSide : ∀ (PA PB PC : Ty (k + 1) 0) (pf pg : Tm (k + 1) 0)
        (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        CofSat τ φ →
        PushoutRel S RA RB RC f0 g0 (DSub.comp τ (DSub.comp (DSub.single r') σ))
          ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) →
        (∀ {p : Nat} (ρ : DSub p m), (r.subst τ).subst ρ = (r'.subst τ).subst ρ →
          PushoutRel S RA RB RC f0 g0 (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)))
            ((b.dsubst τ).dsubst ρ) (((t.dsubst1 r').dsubst τ).dsubst ρ)) →
        PushoutRel S RA RB RC f0 g0 (DSub.comp τ (DSub.comp (DSub.single r') σ))
          ((t.dsubst1 r').dsubst τ) ((comPushoutReduct PA PB PC pf pg r r' φ t b).dsubst τ) := by
      intro PA PB PC pf pg φ t b hφSat htr' hbdSide
      rw [comPushoutReduct_dsubst]
      have hSubEq :
          ((Tm.coePushout ((PA.dsubst (DSub.lift τ)).dsubst DSub.wk1)
            ((PB.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((PC.dsubst (DSub.lift τ)).dsubst DSub.wk1)
            ((pf.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((pg.dsubst (DSub.lift τ)).dsubst DSub.wk1)
            (.var 0) (r'.subst τ).dshift (t.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) =
          .coePushout (PA.dsubst (DSub.lift τ)) (PB.dsubst (DSub.lift τ)) (PC.dsubst (DSub.lift τ))
            (pf.dsubst (DSub.lift τ)) (pg.dsubst (DSub.lift τ))
            (r'.subst τ) (r'.subst τ) ((t.dsubst1 r').dsubst τ) := by
        simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_comp_wk1,
          Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift, Dim.subst_comp,
          dsub_single_comp_shift_comp, Tm.dsubst_comp, dsub_single_comp_lift]
      have hCoeT : PushoutRel S RA RB RC f0 g0 (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (.coePushout (PA.dsubst (DSub.lift τ)) (PB.dsubst (DSub.lift τ)) (PC.dsubst (DSub.lift τ))
            (pf.dsubst (DSub.lift τ)) (pg.dsubst (DSub.lift τ))
            (r'.subst τ) (r'.subst τ) ((t.dsubst1 r').dsubst τ))
          ((t.dsubst1 r').dsubst τ) := by
        have h0 := coePushout_refl_eq hAv hBv hCv
          (σ := DSub.comp (DSub.lift τ) σ)
          (A := PA.dsubst (DSub.lift τ)) (B := PB.dsubst (DSub.lift τ)) (C := PC.dsubst (DSub.lift τ))
          (f0 := pf.dsubst (DSub.lift τ)) (g0 := pg.dsubst (DSub.lift τ)) rfl
          (by rw [← dsub_comp_single_lift_eq]; exact htr')
        rwa [← dsub_comp_single_lift_eq] at h0
      have hFh := fhcom_pushout_face_eq hAv hBv hCv
        (A := (PA.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (B := (PB.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (C := (PC.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (f0 := (pf.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (g0 := (pg.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := .coePushout ((PA.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          ((PB.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((PC.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          ((pf.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((pg.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          (.var 0) (r'.subst τ).dshift (t.dsubst (DSub.lift τ)))
        (a := .coePushout (PA.dsubst (DSub.lift τ)) (PB.dsubst (DSub.lift τ)) (PC.dsubst (DSub.lift τ))
          (pf.dsubst (DSub.lift τ)) (pg.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (b.dsubst τ))
        ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
        (by rw [hSubEq]; exact hCoeT.refl_left)
        (fun {p} ρ hrrρ => by
          rw [hSubEq]
          have hbdρ := hbdSide ρ hrrρ
          have hReflB := coePushout_refl_res hAv hBv hCv (DSub.comp ρ τ)
            (A := PA) (B := PB) (C := PC) (f0 := pf) (g0 := pg)
            (by simpa only [Dim.subst_comp] using hrrρ)
            (by simpa only [DSub.comp_assoc, Tm.dsubst_comp] using hbdρ.refl_left)
          have hReflB' : PushoutRel S RA RB RC f0 g0 (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)))
              ((Tm.coePushout (PA.dsubst (DSub.lift τ)) (PB.dsubst (DSub.lift τ)) (PC.dsubst (DSub.lift τ))
                (pf.dsubst (DSub.lift τ)) (pg.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (b.dsubst τ)).dsubst ρ)
              ((b.dsubst τ).dsubst ρ) := by
            simpa only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
              Tm.dsubst_comp, DSub.comp_assoc] using hReflB
          exact hReflB'.trans (hbdρ.trans (hCoeT.res hAv hBv hCv ρ).sym))
      rw [hSubEq] at hFh
      exact (hFh.trans hCoeT).sym
    have ht12r' : PushoutRel S RA RB RC f0 g0 (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
      have h0 := (ht τ hφτ).res hAv hBv hCv (DSub.single (r'.subst τ))
      have hEq1 : (t1.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (t1.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      have hEq2 : (t2.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (t2.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      rw [hEq1, hEq2, ← dsub_comp_single_lift_eq] at h0
      exact h0
    rw [CubPer.res_rel, CubPer.res_rel, ← DSub.comp_assoc]
    refine ⟨hFaceSide PA1 PB1 PC1 pf1 pg1 φ1 t1 b1 hφτ ht12r'.refl_left (fun ρ hrrρ => ?_),
            hFaceSide PA2 PB2 PC2 pf2 pg2 φ2 t2 b2 hφτ2 ht12r'.refl_right (fun ρ hrrρ => ?_)⟩
    · have hsatρ := cofSat_mono ρ τ φ1 hφτ
      have h0 := hbd (DSub.comp ρ τ) hsatρ
      have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
        simpa only [Dim.subst_comp] using hrrρ
      have hEqS : DSub.comp (DSub.comp ρ τ) (DSub.comp (DSub.single r) σ) =
          DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
        rw [dsub_comp_single_lift_eq, hrr', ← dsub_comp_single_lift_eq, ← DSub.comp_assoc]
      have hEqT : (t1.dsubst1 r).dsubst (DSub.comp ρ τ) = ((t1.dsubst1 r').dsubst τ).dsubst ρ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp]
        rw [dsub_comp_single, hrr', ← dsub_comp_single, DSub.comp_assoc]
      rw [hEqS, hEqT, ← Tm.dsubst_comp] at h0
      exact h0.sym
    · have hsatρ := cofSat_mono ρ τ φ1 hφτ
      have h0 := hbd2 (DSub.comp ρ τ) hsatρ
      have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
        simpa only [Dim.subst_comp] using hrrρ
      have hEqS : DSub.comp (DSub.comp ρ τ) (DSub.comp (DSub.single r) σ) =
          DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
        rw [dsub_comp_single_lift_eq, hrr', ← dsub_comp_single_lift_eq, ← DSub.comp_assoc]
      have hEqT : (t2.dsubst1 r).dsubst (DSub.comp ρ τ) = ((t2.dsubst1 r').dsubst τ).dsubst ρ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp]
        rw [dsub_comp_single, hrr', ← dsub_comp_single, DSub.comp_assoc]
      rw [hEqS, hEqT, ← Tm.dsubst_comp] at h0
      exact h0.sym
  · -- Open face (`r[τ] ≠ r'[τ]`, `¬ CofSat τ φ1`)
    have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
    have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
    have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
    obtain ⟨PA1', PB1', PC1', pf1', pg1', hP1's, hPA1'eq, hPB1'eq, hPC1'eq, hpf1'eq, hpg1'eq⟩ :=
      hHead1 (DSub.lift τ)
    obtain ⟨PA2', PB2', PC2', pf2', pg2', hP2's, hPA2'eq, hPB2'eq, hPC2'eq, hpf2'eq, hpg2'eq⟩ :=
      hHead2 (DSub.lift τ)
    have hs1 : Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
        (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
        (comPushoutReduct PA1' PB1' PC1' pf1' pg1' (r.subst τ) (r'.subst τ)
          (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) :=
      (steps_com_ty hrrτ hf1 hP1's).trans (.single (.com_pushout _ _ _ _ _ _ _ _ _ _ hrrτ hf1))
    have hs2 : Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
        (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
        (comPushoutReduct PA2' PB2' PC2' pf2' pg2' (r.subst τ) (r'.subst τ)
          (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
      (steps_com_ty hrrτ hf2 hP2's).trans (.single (.com_pushout _ _ _ _ _ _ _ _ _ _ hrrτ hf2))
    have hPA1τ_2 : SemTyAt S l (PA1.dsubst (DSub.lift τ)) (A20.dsubst (DSub.comp (DSub.lift τ) σ))
        (RA.res (DSub.comp (DSub.lift τ) σ)) := by
      simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) (semTyAt_trans hPA1 (semTyAt_dsubst σ hA0))
    have hPB1τ_2 : SemTyAt S l (PB1.dsubst (DSub.lift τ)) (B20.dsubst (DSub.comp (DSub.lift τ) σ))
        (RB.res (DSub.comp (DSub.lift τ) σ)) := by
      simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) (semTyAt_trans hPB1 (semTyAt_dsubst σ hB0))
    have hPC1τ_2 : SemTyAt S l (PC1.dsubst (DSub.lift τ)) (C20.dsubst (DSub.comp (DSub.lift τ) σ))
        (RC.res (DSub.comp (DSub.lift τ) σ)) := by
      simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) (semTyAt_trans hPC1 (semTyAt_dsubst σ hC0))
    have hPA2'_1 : SemTyAt S l PA2' (A10.dsubst (DSub.comp (DSub.lift τ) σ))
        (RA.res (DSub.comp (DSub.lift τ) σ)) :=
      semTyAt_trans hPA2'eq (semTyAt_dsubst (DSub.comp (DSub.lift τ) σ) (semTyAt_sym hA0))
    have hPB2'_1 : SemTyAt S l PB2' (B10.dsubst (DSub.comp (DSub.lift τ) σ))
        (RB.res (DSub.comp (DSub.lift τ) σ)) :=
      semTyAt_trans hPB2'eq (semTyAt_dsubst (DSub.comp (DSub.lift τ) σ) (semTyAt_sym hB0))
    have hPC2'_1 : SemTyAt S l PC2' (C10.dsubst (DSub.comp (DSub.lift τ) σ))
        (RC.res (DSub.comp (DSub.lift τ) σ)) :=
      semTyAt_trans hPC2'eq (semTyAt_dsubst (DSub.comp (DSub.lift τ) σ) (semTyAt_sym hC0))
    have hPA2τ : SemTyAt S l (PA2.dsubst (DSub.lift τ)) (A20.dsubst (DSub.comp (DSub.lift τ) σ))
        (RA.res (DSub.comp (DSub.lift τ) σ)) := by
      simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPA2
    have hPB2τ : SemTyAt S l (PB2.dsubst (DSub.lift τ)) (B20.dsubst (DSub.comp (DSub.lift τ) σ))
        (RB.res (DSub.comp (DSub.lift τ) σ)) := by
      simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPB2
    have hPC2τ : SemTyAt S l (PC2.dsubst (DSub.lift τ)) (C20.dsubst (DSub.comp (DSub.lift τ) σ))
        (RC.res (DSub.comp (DSub.lift τ) σ)) := by
      simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hPC2
    have hEq1 : PushoutRel S RA RB RC f0 g0 (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (comPushoutReduct PA1' PB1' PC1' pf1' pg1' (r.subst τ) (r'.subst τ)
          (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
        (w1.dsubst τ) := by
      rw [comPushoutReduct_dsubst, dsub_comp_single_lift_eq]
      exact comPushoutReduct_ok hA0 hKA0 hB0 hKB0 hC0 hKC0
        hPA1'eq hPA1τ_2 hPB1'eq hPB1τ_2 hPC1'eq hPC1τ_2
        hpf1'eq (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hpf1 q ha)
        hpg1'eq (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hpg1 q ha)
        (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ1.dsubst τ)
        (t1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ) (b1.dsubst τ)
        (fun _ => Iff.rfl)
        (fun ρ hρ => by
          rw [cofSat_dsubst] at hρ
          have h0 := (ht (DSub.comp ρ τ) hρ).refl_left
          simpa only [Tm.dsubst_comp, DSub.lift_comp, DSub.comp_assoc] using h0)
        (by rw [← dsub_comp_single_lift_eq]; exact (hb.res hAv hBv hCv τ).refl_left)
        (fun ρ hρ => by
          rw [cofSat_dsubst] at hρ
          have h0 := hbd (DSub.comp ρ τ) hρ
          rw [← DSub.comp_assoc, dsub_comp_single_lift_eq τ σ r, Tm.dsubst1, Tm.dsubst_comp] at h0
          rw [Tm.dsubst1_dsubst, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, Tm.dsubst_comp]
          exact h0)
    have hEq2 : PushoutRel S RA RB RC f0 g0 (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (comPushoutReduct PA2' PB2' PC2' pf2' pg2' (r.subst τ) (r'.subst τ)
          (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
        (w2.dsubst τ) := by
      rw [comPushoutReduct_dsubst, dsub_comp_single_lift_eq]
      exact comPushoutReduct_ok hA0 hKA0 hB0 hKB0 hC0 hKC0
        hPA2'_1 hPA2τ hPB2'_1 hPB2τ hPC2'_1 hPC2τ
        hpf2'eq (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hpf2 q ha)
        hpg2'eq (fun {_} q _ _ ha => arrow_res_sub (DSub.lift τ) hpg2 q ha)
        (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (φ2.dsubst τ)
        (t2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ) (b2.dsubst τ)
        (fun _ => Iff.rfl)
        (fun ρ hρ => by
          rw [cofSat_dsubst] at hρ
          have h0 := (ht (DSub.comp ρ τ) ((hφ (DSub.comp ρ τ)).mpr hρ)).refl_right
          simpa only [Tm.dsubst_comp, DSub.lift_comp, DSub.comp_assoc] using h0)
        (by rw [← dsub_comp_single_lift_eq]; exact (hb.res hAv hBv hCv τ).refl_right)
        (fun ρ hρ => by
          rw [cofSat_dsubst] at hρ
          have h0 := hbd2 (DSub.comp ρ τ) ((hφ (DSub.comp ρ τ)).mpr hρ)
          rw [← DSub.comp_assoc, dsub_comp_single_lift_eq τ σ r, Tm.dsubst1, Tm.dsubst_comp] at h0
          rw [Tm.dsubst1_dsubst, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, Tm.dsubst_comp]
          exact h0)
    refine ⟨_, _, hs1, hs2, ?_, ?_⟩
    · rw [CubPer.res_rel, ← DSub.comp_assoc]; exact hEq1
    · rw [CubPer.res_rel, ← DSub.comp_assoc]; exact hEq2

end Feijoa.Model
