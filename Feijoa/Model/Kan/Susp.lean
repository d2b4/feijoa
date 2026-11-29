import Feijoa.Model.Kan.Base

/-!
# Kan Fibrancy & Homogeneous Composition for Suspension (`Feijoa.Model.Kan.Susp`)

Proves:
- `merid_ok`, `merid_zero_eq`, `merid_one_eq`
- `fhcom_susp_ok`, `fhcom_susp_refl_eq`, `fhcom_susp_face_eq`
- `fhcomFill_susp_ok`, `fhcomFill_susp_dsubst1`, `fhcomFill_susp_at_r`, `fhcomFill_susp_face`
- `coeSusp_refl_eq`, `coeSusp_refl_res`, `coeSusp_north_eq`, `coeSusp_south_eq`,
  `coeSusp_merid_eq`, `coeSusp_ok`, `coeSusp_fhcom_eq`
- `comSuspReduct_ok`, `kanTy_susp`
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Dimension Substitution Helpers for `Susp` -/

theorem dsub_lift_dsubExt_wk1 {m k : Nat} (τ : DSub m k) (s : Dim m) :
    DSub.comp (DSub.lift (dsubExt τ s)) DSub.wk1 = DSub.lift τ := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [DSub.comp, DSub.wk1, DSub.lift, dsubExt, DSub.single, Fin.cases_succ, Dim.subst]
  cases τ j <;> rfl

theorem dim_dshift_dsubExt {m k : Nat} (τ : DSub m k) (s : Dim m) (r : Dim k) :
    r.dshift.subst (dsubExt τ s) = r.subst τ := by
  rw [Dim.dshift, Dim.subst_comp]
  congr 1
  funext i
  simp only [DSub.comp, dsubExt, DSub.shift, DSub.single, DSub.lift, Fin.cases_succ, Dim.subst]
  cases τ i <;> rfl

theorem dsub_dsubExt_comp_shift {m k : Nat} (τ : DSub m k) (s : Dim m) :
    DSub.comp (dsubExt τ s) DSub.shift = τ := by
  funext i
  simp only [DSub.comp, dsubExt, DSub.shift, DSub.single, DSub.lift, Fin.cases_succ, Dim.subst]
  cases τ i <;> rfl

theorem dsub_dsubExt_comp_wk1 {m k : Nat} (τ : DSub m (k + 1)) (s : Dim m) :
    DSub.comp (dsubExt τ s) DSub.wk1 = dsubExt (DSub.comp τ DSub.shift) s := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [DSub.comp, DSub.wk1, dsubExt, DSub.single, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]

theorem dsub_comp_single_lift_eq {p m k : Nat} (τ : DSub p m) (σ : DSub (m + 1) k) (r : Dim m) :
    DSub.comp τ (DSub.comp (DSub.single r) σ) =
      DSub.comp (DSub.single (r.subst τ)) (DSub.comp (DSub.lift τ) σ) := by
  rw [DSub.comp_assoc, ← dsub_single_comp_lift, DSub.comp_assoc]

theorem dsub_lift_single_comp_wk1 {m k : Nat} (s : Dim m) (τ : DSub (m + 1) k) :
    DSub.comp (DSub.lift (DSub.single s)) (DSub.comp DSub.wk1 τ) = τ := by
  rw [DSub.comp_assoc, dsub_lift_single_wk1, DSub.id_comp]

theorem dsub_single_comp_shift_comp {m k : Nat} (s : Dim m) (τ : DSub m k) :
    DSub.comp (DSub.single s) (DSub.comp DSub.shift τ) = τ := by
  rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp]

/-! ## 2. Meridian Constructors & Endpoints -/

theorem merid_ok {S : Sig} {d k : Nat} {RA : CubPer d}
    {ψ : DSub k d} {a1 a2 : Tm k 0} (r : Dim k) (ha : RA.rel ψ a1 a2) :
    SuspRel S RA ψ (.merid a1 r) (.merid a2 r) := by
  cases r with
  | zero =>
    exact .coh_exp .north fun _ =>
      .mk (.single (.merid_zero _)) (.single (.merid_zero _)) .north .north
  | one =>
    exact .coh_exp .south fun _ =>
      .mk (.single (.merid_one _)) (.single (.merid_one _)) .south .south
  | var i => exact .merid i ha

theorem merid_zero_eq {S : Sig} {d k : Nat} {RA : CubPer d} {ψ : DSub k d} (a : Tm k 0) :
    SuspRel S RA ψ (.merid a .zero) .north :=
  .coh_exp .north fun _ => .mk (.single (.merid_zero _)) .refl .north .north

theorem merid_one_eq {S : Sig} {d k : Nat} {RA : CubPer d} {ψ : DSub k d} (a : Tm k 0) :
    SuspRel S RA ψ (.merid a .one) .south :=
  .coh_exp .south fun _ => .mk (.single (.merid_one _)) .refl .south .south

/-! ## 3. Formal Homogeneous Composition (`fhcom`) & Fillers in `Susp` -/

theorem fhcom_susp_ok {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {ψ : DSub k d} {A1 A2 : Ty k 0} {r r' : Dim k} {φ1 φ2 : Cof k}
    {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
      SuspRel S RA (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)))
    (ha : SuspRel S RA ψ a1 a2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      SuspRel S RA (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) :
    SuspRel S RA ψ (.fhcom (.susp A1) r r' φ1 t1 a1) (.fhcom (.susp A2) r r' φ2 t2 a2) := by
  have hbd2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      SuspRel S RA (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ) := by
    intro m τ hτ
    have ht12 : SuspRel S RA (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) ((t2.dsubst1 r).dsubst τ) := by
      rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single]
      exact ht τ (r.subst τ) hτ
    exact ht12.sym.trans ((hbd τ hτ).trans (ha.res hAv τ))
  by_cases hrr : r = r'
  · refine .coh_exp ha fun ρ => ?_
    have hrrρ : r.subst ρ = r'.subst ρ := congrArg (Dim.subst ρ) hrr
    exact .mk (.single (.fhcom_susp_refl _ _ _ _ _ _ hrrρ))
      (.single (.fhcom_susp_refl _ _ _ _ _ _ hrrρ))
      (ha.res hAv ρ).refl_left (ha.res hAv ρ).refl_right
  · cases hc : cofEvalId φ1 with
    | false => exact .fhcom hrr hc hφ ht ha hbd hbd2
    | true =>
      have hsat1 : CofSat DSub.id φ1 := (cofEvalId_iff φ1).mp hc
      have ht12 : SuspRel S RA ψ (t1.dsubst1 r') (t2.dsubst1 r') := by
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
        refine .mk (.single (.fhcom_susp_refl _ _ _ _ _ _ hrrρ))
          (.single (.fhcom_susp_refl _ _ _ _ _ _ hrrρ)) ?_ ?_
        · rw [h1eq]; exact (hbd ρ hsat1ρ).sym
        · rw [h2eq]; exact (hbd2 ρ hsat1ρ).sym
      · have hc1 : cofEvalId (φ1.dsubst ρ) = true := (cofEvalId_dsubst_iff ρ φ1).mpr hsat1ρ
        have hc2 : cofEvalId (φ2.dsubst ρ) = true := (cofEvalId_dsubst_iff ρ φ2).mpr hsat2ρ
        have hs1 : Steps S ((Tm.fhcom (.susp A1) r r' φ1 t1 a1).dsubst ρ) ((t1.dsubst1 r').dsubst ρ) := by
          simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
          exact .single (.fhcom_susp_face _ _ _ _ _ _ hrrρ hc1)
        have hs2 : Steps S ((Tm.fhcom (.susp A2) r r' φ2 t2 a2).dsubst ρ) ((t2.dsubst1 r').dsubst ρ) := by
          simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
          exact .single (.fhcom_susp_face _ _ _ _ _ _ hrrρ hc2)
        exact .mk hs1 hs2 (ht12.res hAv ρ).refl_left (ht12.res hAv ρ).refl_right

theorem fhcom_susp_refl_eq {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {ψ : DSub k d} {A : Ty k 0} {r r' : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0}
    (hrr : r = r') (ha : SuspRel S RA ψ a a) :
    SuspRel S RA ψ (.fhcom (.susp A) r r' φ t a) a :=
  .coh_exp ha fun ρ =>
    .mk (.single (.fhcom_susp_refl _ _ _ _ _ _ (congrArg (Dim.subst ρ) hrr))) .refl
      (ha.res hAv ρ) (ha.res hAv ρ)

theorem fhcom_susp_face_eq {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {ψ : DSub k d} {A : Ty k 0} {r r' : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0}
    (hφ : CofSat DSub.id φ)
    (ht : SuspRel S RA ψ (t.dsubst1 r') (t.dsubst1 r'))
    (hbd : ∀ {m : Nat} (ρ : DSub m k), r.subst ρ = r'.subst ρ →
      SuspRel S RA (DSub.comp ρ ψ) (a.dsubst ρ) ((t.dsubst1 r').dsubst ρ)) :
    SuspRel S RA ψ (.fhcom (.susp A) r r' φ t a) (t.dsubst1 r') := by
  refine .coh_exp ht fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · exact .mk (.single (.fhcom_susp_refl _ _ _ _ _ _ hrrρ)) .refl
      (hbd ρ hrrρ) (ht.res hAv ρ)
  · have hsatρ : CofSat ρ φ := by simpa only [DSub.comp_id] using cofSat_mono ρ DSub.id φ hφ
    have hc : cofEvalId (φ.dsubst ρ) = true := (cofEvalId_dsubst_iff ρ φ).mpr hsatρ
    have hs1 : Steps S ((Tm.fhcom (.susp A) r r' φ t a).dsubst ρ) ((t.dsubst1 r').dsubst ρ) := by
      simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
      exact .single (.fhcom_susp_face _ _ _ _ _ _ hrrρ hc)
    exact .mk hs1 .refl (ht.res hAv ρ) (ht.res hAv ρ)

theorem fhcomFill_susp_ok {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {ψ : DSub k d} {A1 A2 : Ty k 0} {r : Dim k} {φ1 φ2 : Cof k}
    {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
      SuspRel S RA (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)))
    (ha : SuspRel S RA ψ a1 a2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      SuspRel S RA (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) :
    SuspRel S RA (DSub.comp DSub.shift ψ)
      (fhcomFill (.susp A1) r φ1 t1 a1) (fhcomFill (.susp A2) r φ2 t2 a2) := by
  refine fhcom_susp_ok hAv
    (fun τ => by simp only [Cof.dshift, cofSat_dsubst]; exact hφ (DSub.comp τ DSub.shift))
    (fun τ s hτ => by
      simp only [Cof.dshift, cofSat_dsubst] at hτ
      rw [Tm.dsubst_comp, Tm.dsubst_comp, dsub_dsubExt_comp_wk1, DSub.comp_assoc]
      exact ht (DSub.comp τ DSub.shift) s hτ)
    (ha.res hAv DSub.shift)
    (fun τ hτ => by
      simp only [Cof.dshift, cofSat_dsubst] at hτ
      have h0 : ((t1.dsubst DSub.wk1).dsubst1 r.dshift).dsubst τ =
          (t1.dsubst1 r).dsubst (DSub.comp τ DSub.shift) := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_dshift_wk1, DSub.comp_assoc]
      have h1 : (a1.dshift).dsubst τ = a1.dsubst (DSub.comp τ DSub.shift) := by
        rw [Tm.dshift, Tm.dsubst_comp]
      rw [h0, h1, DSub.comp_assoc]
      exact hbd (DSub.comp τ DSub.shift) hτ)

theorem fhcomFill_susp_dsubst1 {d n : Nat} (A : Ty d n) (r s : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (a : Tm d n) :
    (fhcomFill (.susp A) r φ t a).dsubst1 s = .fhcom (.susp A) r s φ t a := by
  simp only [fhcomFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dshift, Dim.dshift, Cof.dshift, Tm.dshift,
    Ty.dsubst_comp, Dim.subst_comp, Cof.dsubst_comp, Tm.dsubst_comp, DSub.single_shift,
    dsub_lift_single_wk1, Ty.dsubst_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id]
  rfl

theorem fhcomFill_susp_at_r {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {ψ : DSub k d} {A : Ty k 0} {r : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0} (ha : SuspRel S RA ψ a a) :
    SuspRel S RA ψ ((fhcomFill (.susp A) r φ t a).dsubst1 r) a := by
  rw [fhcomFill_susp_dsubst1]
  exact fhcom_susp_refl_eq hAv rfl ha

theorem fhcomFill_susp_face {S : Sig} {d m k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {ψ : DSub k d} (τ : DSub m k) {A : Ty k 0} {r : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0}
    (hφτ : CofSat τ φ)
    (ht : SuspRel S RA (DSub.comp DSub.shift (DSub.comp τ ψ)) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hbd : ∀ {p : Nat} (σ : DSub p k), CofSat σ φ →
      SuspRel S RA (DSub.comp σ ψ) ((t.dsubst1 r).dsubst σ) (a.dsubst σ)) :
    SuspRel S RA (DSub.comp DSub.shift (DSub.comp τ ψ))
      ((fhcomFill (.susp A) r φ t a).dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)) := by
  have hEq : (fhcomFill (.susp A) r φ t a).dsubst (DSub.lift τ) =
      .fhcom (.susp (A.dsubst τ).dshift) (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
        ((t.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift τ))) (a.dsubst τ).dshift := by
    simp only [fhcomFill, Tm.dsubst, Ty.dsubst, Ty.dshift, Ty.dsubst_comp, Dim.dshift, Dim.subst_comp,
      DSub.shift_lift, Cof.dshift, Cof.dsubst_comp, Tm.dshift, Tm.dsubst_comp]
    rfl
  have hT_var0 : ((t.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift τ))).dsubst1 (.var 0) =
      t.dsubst (DSub.lift τ) := by
    rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc, dsub_lift_lift_wk1]
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [DSub.comp, DSub.single, DSub.wk1, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
    cases τ j <;> rfl
  rw [hEq, ← hT_var0]
  refine fhcom_susp_face_eq hAv
    (by
      rw [Cof.dshift, cofSat_dsubst, DSub.id_comp, cofSat_dsubst]
      exact cofSat_mono DSub.shift τ φ hφτ)
    (by rwa [hT_var0])
    (fun {p} ρ hrrρ => ?_)
  rw [hT_var0]
  have hsatρ : CofSat (DSub.comp ρ (DSub.comp DSub.shift τ)) φ := by
    have h1 := cofSat_mono (DSub.comp ρ DSub.shift) τ φ hφτ
    rwa [← DSub.comp_assoc] at h1
  have h0 := hbd (DSub.comp ρ (DSub.comp DSub.shift τ)) hsatρ
  have hρ0 : ρ 0 = r.subst (DSub.comp ρ (DSub.comp DSub.shift τ)) := by
    have h1 : (r.subst τ).dshift.subst ρ = (.var 0 : Dim (m + 1)).subst ρ := hrrρ
    simpa only [Dim.dshift, Dim.subst_comp, Dim.subst_var, DSub.comp_assoc] using h1.symm
  have hL : (a.dsubst τ).dshift.dsubst ρ = a.dsubst (DSub.comp ρ (DSub.comp DSub.shift τ)) := by
    simp only [Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc]
  have hR : (t.dsubst (DSub.lift τ)).dsubst ρ = (t.dsubst1 r).dsubst (DSub.comp ρ (DSub.comp DSub.shift τ)) := by
    simp only [Tm.dsubst1, Tm.dsubst_comp]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [DSub.comp, DSub.lift, DSub.single, Fin.cases_zero, Dim.subst]
      exact hρ0
    · simp only [DSub.comp, DSub.lift, DSub.single, DSub.shift, Fin.cases_succ, Dim.subst]
  rw [hL, hR, DSub.comp_assoc, DSub.comp_assoc]
  simpa only [DSub.comp_assoc] using h0.sym

/-! ## 4. Coercion in Suspension (`coeSusp`) Soundness & Equations -/

theorem coeSusp_refl_eq {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {σ : DSub (k + 1) d} {A : Ty (k + 1) 0} {r r' : Dim k} {b : Tm k 0}
    (hrr : r = r') (hb : SuspRel S RA (DSub.comp (DSub.single r) σ) b b) :
    SuspRel S RA (DSub.comp (DSub.single r') σ) (.coeSusp A r r' b) b := by
  subst hrr
  exact .coh_exp hb fun ρ =>
    .mk (.single (.coeSusp_refl _ _ _ _ rfl)) .refl (hb.res hAv ρ) (hb.res hAv ρ)

theorem coeSusp_refl_res {S : Sig} {d k m : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {σ : DSub (k + 1) d} (ρ : DSub m k) {A : Ty (k + 1) 0} {r r' : Dim k} {b : Tm k 0}
    (hrr : r.subst ρ = r'.subst ρ)
    (hb : SuspRel S RA (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (b.dsubst ρ) (b.dsubst ρ)) :
    SuspRel S RA (DSub.comp ρ (DSub.comp (DSub.single r') σ))
      ((Tm.coeSusp A r r' b).dsubst ρ) (b.dsubst ρ) := by
  simp only [Tm.dsubst]
  have h0 := coeSusp_refl_eq hAv (σ := DSub.comp (DSub.lift ρ) σ) (A := A.dsubst (DSub.lift ρ)) hrr
    (by rw [← dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrr, ← dsub_comp_single_lift_eq]; exact hb)
  rwa [← dsub_comp_single_lift_eq] at h0

theorem coeSusp_north_eq {S : Sig} {d k : Nat} {RA : CubPer d}
    {σ : DSub (k + 1) d} (A : Ty (k + 1) 0) (r r' : Dim k) :
    SuspRel S RA (DSub.comp (DSub.single r') σ) (.coeSusp A r r' .north) .north :=
  .coh_exp .north fun ρ => by
    by_cases hrr : r.subst ρ = r'.subst ρ
    · exact .mk (.single (.coeSusp_refl _ _ _ _ hrr)) .refl .north .north
    · exact .mk (.single (.coeSusp_north _ _ _ hrr)) .refl .north .north

theorem coeSusp_south_eq {S : Sig} {d k : Nat} {RA : CubPer d}
    {σ : DSub (k + 1) d} (A : Ty (k + 1) 0) (r r' : Dim k) :
    SuspRel S RA (DSub.comp (DSub.single r') σ) (.coeSusp A r r' .south) .south :=
  .coh_exp .south fun ρ => by
    by_cases hrr : r.subst ρ = r'.subst ρ
    · exact .mk (.single (.coeSusp_refl _ _ _ _ hrr)) .refl .south .south
    · exact .mk (.single (.coeSusp_south _ _ _ hrr)) .refl .south .south

private theorem coe_of_kan {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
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

theorem coeSusp_merid_eq {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    {σ : DSub (k + 1) d} {A : Ty (k + 1) 0}
    (hA : SemTyAt S l A (A10.dsubst σ) (RA.res σ))
    (r r' s : Dim k) {a : Tm k 0}
    (ha : RA.rel (DSub.comp (DSub.single r) σ) a a) :
    SuspRel S RA (DSub.comp (DSub.single r') σ)
      (.coeSusp A r r' (.merid a s)) (.merid (Tm.coe A r r' a) s) := by
  have hAv := semTyAt_valid hA0
  have hA2 : SemTyAt S l A (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA (semTyAt_dsubst σ hA0)
  have hCoe : RA.rel (DSub.comp (DSub.single r') σ) (Tm.coe A r r' a) (Tm.coe A r r' a) :=
    coe_of_kan hKA0 hA hA2 ha
  have hRhs : SuspRel S RA (DSub.comp (DSub.single r') σ)
      (.merid (Tm.coe A r r' a) s) (.merid (Tm.coe A r r' a) s) :=
    merid_ok s hCoe
  refine .coh_exp hRhs fun ρ => ?_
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
      rw [← hEqSub]
      exact h0
    refine .mk (.single (.coeSusp_refl _ _ _ _ hrrρ)) .refl ?_ (hRhs.res hAv ρ)
    simpa only [Tm.dsubst] using merid_ok (s.subst ρ) (hAv.sym hCoeRefl)
  · cases hs : s.subst ρ with
    | zero =>
      have hs1 : Steps S ((Tm.coeSusp A r r' (.merid a s)).dsubst ρ) .north := by
        simp only [Tm.dsubst, hs]
        exact (Steps.single (.coeSusp_step hrrρ (.merid_zero _))).trans (Steps.single (.coeSusp_north _ _ _ hrrρ))
      have hEqN : SuspRel S RA (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          .north ((Tm.merid (Tm.coe A r r' a) s).dsubst ρ) := by
        simp only [Tm.dsubst, hs]; exact (merid_zero_eq _).sym
      exact .mk hs1 .refl hEqN (hRhs.res hAv ρ)
    | one =>
      have hs1 : Steps S ((Tm.coeSusp A r r' (.merid a s)).dsubst ρ) .south := by
        simp only [Tm.dsubst, hs]
        exact (Steps.single (.coeSusp_step hrrρ (.merid_one _))).trans (Steps.single (.coeSusp_south _ _ _ hrrρ))
      have hEqS : SuspRel S RA (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          .south ((Tm.merid (Tm.coe A r r' a) s).dsubst ρ) := by
        simp only [Tm.dsubst, hs]; exact (merid_one_eq _).sym
      exact .mk hs1 .refl hEqS (hRhs.res hAv ρ)
    | var j =>
      have hs1 : Steps S ((Tm.coeSusp A r r' (.merid a s)).dsubst ρ)
          ((Tm.merid (Tm.coe A r r' a) s).dsubst ρ) := by
        simp only [Tm.dsubst, Tm.coe, Cof.dsubst, hs]
        exact .single (.coeSusp_merid _ _ _ _ j hrrρ)
      exact .mk hs1 .refl (hRhs.res hAv ρ) (hRhs.res hAv ρ)

/-- Helper for pushing `coeSusp` through `fhcom` on one side once the coerced tube, cap,
    boundary compatibility, and reduct are already known valid. Shared by `coeSusp_ok` and
    `coeSusp_fhcom_eq`. -/
private theorem coeSusp_fhcom_step_left {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {σ : DSub (k + 1) d} {A : Ty (k + 1) 0} {X : Ty k 0}
    (r r' s s' : Dim k) (φ : Cof k) (t : Tm (k + 1) 0) (c : Tm k 0)
    (ht : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r) σ))
        (t.dsubst (dsubExt τ u)) (t.dsubst (dsubExt τ u)))
    (hc : SuspRel S RA (DSub.comp (DSub.single r) σ) c c)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r) σ))
        ((t.dsubst1 s).dsubst τ) (c.dsubst τ))
    (hTubeW : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((Tm.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u))
        ((Tm.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u)))
    (hCapW : SuspRel S RA (DSub.comp (DSub.single r') σ) (.coeSusp A r r' c) (.coeSusp A r r' c))
    (hBdW : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (((Tm.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst τ)
        ((Tm.coeSusp A r r' c).dsubst τ))
    (hw : SuspRel S RA (DSub.comp (DSub.single r') σ)
      (coeSuspFhcomReduct A r r' s s' φ t c) (coeSuspFhcomReduct A r r' s s' φ t c)) :
    SuspRel S RA (DSub.comp (DSub.single r') σ)
      (.coeSusp A r r' (.fhcom (.susp X) s s' φ t c))
      (coeSuspFhcomReduct A r r' s s' φ t c) := by
  refine .coh_exp hw fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
    have hBase : SuspRel S RA (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        ((Tm.fhcom (.susp X) s s' φ t c).dsubst ρ)
        ((coeSuspFhcomReduct A r r' s s' φ t c).dsubst ρ) := by
      rw [coeSuspFhcomReduct_dsubst]
      simp only [Tm.dsubst, Ty.dsubst, coeSuspFhcomReduct]
      refine fhcom_susp_ok hAv
        (fun _ => Iff.rfl)
        (fun τ u hτ => by
          rw [cofSat_dsubst] at hτ
          have hSubR : (Tm.coeSusp ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              (r.subst ρ).dshift (r'.subst ρ).dshift (t.dsubst (DSub.lift ρ))).dsubst (dsubExt τ u) =
              .coeSusp (A.dsubst (DSub.lift (DSub.comp τ ρ))) (r.subst (DSub.comp τ ρ)) (r'.subst (DSub.comp τ ρ))
                (t.dsubst (dsubExt (DSub.comp τ ρ) u)) := by
            simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Dim.dshift, Dim.subst_comp, Tm.dsubst_comp,
              dsubExt_comp_lift]
            rw [DSub.comp_assoc, dsub_lift_dsubExt_wk1, DSub.lift_comp,
              DSub.comp_assoc, dsub_dsubExt_comp_shift]
          rw [hSubR, Tm.dsubst_comp, dsubExt_comp_lift]
          have hEqR : r.subst (DSub.comp τ ρ) = r'.subst (DSub.comp τ ρ) := by
            rw [← Dim.subst_comp, ← Dim.subst_comp, hrrρ]
          have htu : SuspRel S RA (DSub.comp (DSub.comp τ ρ) (DSub.comp (DSub.single r) σ))
              (t.dsubst (dsubExt (DSub.comp τ ρ) u)) (t.dsubst (dsubExt (DSub.comp τ ρ) u)) :=
            ht (DSub.comp τ ρ) u hτ
          have hRefl := coeSusp_refl_eq hAv
            (σ := DSub.comp (DSub.lift (DSub.comp τ ρ)) σ)
            (A := A.dsubst (DSub.lift (DSub.comp τ ρ))) hEqR
            (by rw [← dsub_comp_single_lift_eq]; exact htu)
          rw [← dsub_comp_single_lift_eq, ← DSub.comp_assoc] at hRefl
          exact hRefl.sym)
        (by
          have hc' : SuspRel S RA (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (c.dsubst ρ) (c.dsubst ρ) := by
            rw [← hEqSub]; exact hc.res hAv ρ
          simpa only [Tm.dsubst, Ty.dsubst] using (coeSusp_refl_res hAv ρ (A := A) hrrρ hc').sym)
        (fun τ hτ => by
          rw [cofSat_dsubst] at hτ
          have h0 := hbd (DSub.comp τ ρ) hτ
          rw [← DSub.comp_assoc, hEqSub, Tm.dsubst1, Tm.dsubst_comp] at h0
          rw [Tm.dsubst1_dsubst, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, Tm.dsubst_comp]
          exact h0)
    exact .mk (.single (.coeSusp_refl _ _ _ _ hrrρ)) .refl hBase (hw.res hAv ρ)
  · by_cases hssρ : s.subst ρ = s'.subst ρ
    · have hs1 : Steps S ((Tm.coeSusp A r r' (.fhcom (.susp X) s s' φ t c)).dsubst ρ)
          ((Tm.coeSusp A r r' c).dsubst ρ) := by
        simp only [Tm.dsubst, Ty.dsubst]
        exact .single (.coeSusp_step hrrρ (.fhcom_susp_refl _ _ _ _ _ _ hssρ))
      have hRhsEq : SuspRel S RA (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          ((Tm.coeSusp A r r' c).dsubst ρ) ((coeSuspFhcomReduct A r r' s s' φ t c).dsubst ρ) := by
        rw [coeSuspFhcomReduct_dsubst]
        exact (fhcom_susp_refl_eq hAv hssρ (hCapW.res hAv ρ)).sym
      exact .mk hs1 .refl hRhsEq (hw.res hAv ρ)
    · cases hcφ : cofEvalId (φ.dsubst ρ) with
      | true =>
        have hsatρ : CofSat ρ φ := (cofEvalId_dsubst_iff ρ φ).mp hcφ
        have hs1 : Steps S ((Tm.coeSusp A r r' (.fhcom (.susp X) s s' φ t c)).dsubst ρ)
            (.coeSusp (A.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ)) := by
          simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
          exact .single (.coeSusp_step hrrρ (.fhcom_susp_face _ _ _ _ _ _ hssρ hcφ))
        have hFaceEq :
            ((Tm.coeSusp ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (r.subst ρ).dshift (r'.subst ρ).dshift
              (t.dsubst (DSub.lift ρ))).dsubst1 (s'.subst ρ)) =
            .coeSusp (A.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ) := by
          simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_comp_wk1,
            Dim.dshift, Dim.subst_comp, dsub_single_comp_shift_comp, Tm.dsubst_comp,
            dsub_single_comp_lift]
        have hVal : SuspRel S RA (DSub.comp ρ (DSub.comp (DSub.single r') σ))
            (.coeSusp (A.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ))
            (.coeSusp (A.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ)) := by
          have h0 := hTubeW ρ (s'.subst ρ) hsatρ
          simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_dsubExt_wk1, dim_dshift_dsubExt] at h0
          rw [← dsub_comp_single, ← Tm.dsubst_comp, ← Tm.dsubst1] at h0
          exact h0
        have hRhsEq : SuspRel S RA (DSub.comp ρ (DSub.comp (DSub.single r') σ))
            (.coeSusp (A.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ))
            ((coeSuspFhcomReduct A r r' s s' φ t c).dsubst ρ) := by
          rw [coeSuspFhcomReduct_dsubst]
          simp only [coeSuspFhcomReduct]
          have hFh := fhcom_susp_face_eq hAv
            (A := (A.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (r := s.subst ρ) (r' := s'.subst ρ) (φ := φ.dsubst ρ)
            (t := .coeSusp ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (r.subst ρ).dshift (r'.subst ρ).dshift
              (t.dsubst (DSub.lift ρ)))
            (a := .coeSusp (A.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ))
            ((cofSat_dsubst DSub.id ρ φ).mpr (by rwa [DSub.id_comp]))
            (by rw [hFaceEq]; exact hVal)
            (fun η hssη => by
              have hsatη := cofSat_mono η ρ φ hsatρ
              have h0 := hBdW (DSub.comp η ρ) hsatη
              have hss' : s.subst (DSub.comp η ρ) = s'.subst (DSub.comp η ρ) := by
                simpa only [Dim.subst_comp] using hssη
              have hEqT : (((Tm.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst (DSub.comp η ρ)) =
                  (((Tm.coeSusp ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (r.subst ρ).dshift (r'.subst ρ).dshift
                    (t.dsubst (DSub.lift ρ))).dsubst1 (s'.subst ρ)).dsubst η) := by
                rw [hFaceEq]
                simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
                  DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id, DSub.lift_comp]
                congr 1
                rw [DSub.comp_assoc, dsub_comp_single, hss', ← dsub_comp_single, ← DSub.comp_assoc]
              have hEqC : ((Tm.coeSusp A r r' c).dsubst (DSub.comp η ρ)) =
                  ((Tm.coeSusp (A.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)).dsubst η) := by
                simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Tm.dsubst_comp]
              rw [hEqT, hEqC, ← DSub.comp_assoc] at h0
              exact h0.sym)
          rw [hFaceEq] at hFh
          exact hFh.sym
        exact .mk hs1 .refl hRhsEq (hw.res hAv ρ)
      | false =>
        have hs1 : Steps S ((Tm.coeSusp A r r' (.fhcom (.susp X) s s' φ t c)).dsubst ρ)
            ((coeSuspFhcomReduct A r r' s s' φ t c).dsubst ρ) := by
          rw [coeSuspFhcomReduct_dsubst]
          simp only [Tm.dsubst, Ty.dsubst]
          exact .single (.coeSusp_fhcom _ _ _ _ _ _ _ _ _ hrrρ hssρ hcφ)
        exact .mk hs1 .refl (hw.res hAv ρ) (hw.res hAv ρ)

/-- Main `coeSusp` congruence & soundness theorem, proved by induction on `SuspRel`. -/
theorem coeSusp_ok {S : Sig} {l d : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    {k : Nat} {σ : DSub (k + 1) d} {A1 A2 : Ty (k + 1) 0}
    (hA1 : SemTyAt S l A1 (A10.dsubst σ) (RA.res σ))
    (hA2 : SemTyAt S l A2 (A20.dsubst σ) (RA.res σ))
    (r r' : Dim k) {b1 b2 : Tm k 0}
    (hb : SuspRel S RA (DSub.comp (DSub.single r) σ) b1 b2) :
    SuspRel S RA (DSub.comp (DSub.single r') σ) (.coeSusp A1 r r' b1) (.coeSusp A2 r r' b2) := by
  have hAv := semTyAt_valid hA0
  have hGen : ∀ {m : Nat} {ψ : DSub m d} {u1 u2 : Tm m 0},
      SuspRel S RA ψ u1 u2 →
      ∀ (σ : DSub (m + 1) d) (r r' : Dim m) (A1 A2 : Ty (m + 1) 0),
        ψ = DSub.comp (DSub.single r) σ →
        SemTyAt S l A1 (A10.dsubst σ) (RA.res σ) →
        SemTyAt S l A2 (A20.dsubst σ) (RA.res σ) →
        SuspRel S RA (DSub.comp (DSub.single r') σ) (.coeSusp A1 r r' u1) (.coeSusp A2 r r' u2) := by
    intro m ψ u1 u2 hu
    refine SuspRel.ind
      (fun {m} ψ u1 u2 =>
        ∀ (σ : DSub (m + 1) d) (r r' : Dim m) (A1 A2 : Ty (m + 1) 0),
          ψ = DSub.comp (DSub.single r) σ →
          SemTyAt S l A1 (A10.dsubst σ) (RA.res σ) →
          SemTyAt S l A2 (A20.dsubst σ) (RA.res σ) →
          SuspRel S RA (DSub.comp (DSub.single r') σ) (.coeSusp A1 r r' u1) (.coeSusp A2 r r' u2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu
    · -- north
      intro _ _ σ r r' A1 A2 _ _ _
      exact (coeSusp_north_eq A1 r r').trans (coeSusp_north_eq A2 r r').sym
    · -- south
      intro _ _ σ r r' A1 A2 _ _ _
      exact (coeSusp_south_eq A1 r r').trans (coeSusp_south_eq A2 r r').sym
    · -- merid
      intro _ _ a1 a2 i ha σ r r' A1 A2 hψ hA1 hA2
      subst hψ
      have hCoe : RA.rel (DSub.comp (DSub.single r') σ) (Tm.coe A1 r r' a1) (Tm.coe A2 r r' a2) :=
        coe_of_kan hKA0 hA1 hA2 ha
      have hL := coeSusp_merid_eq hA0 hKA0 hA1 r r' (.var i) (hAv.refl_left ha)
      have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) :=
        semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      have hR := coeSusp_merid_eq hA0 hKA0 hA2_1 r r' (.var i) (hAv.refl_right ha)
      exact hL.trans ((merid_ok (.var i) hCoe).trans hR.sym)
    · -- fhcom
      intro m ψ X1 X2 s s' φ1 φ2 t1 t2 c1 c2 _ _ hφ ht hc ihc hbd1 hbd2 σ r r' A1 A2 hψ hA1 hA2
      subst hψ
      have hTubeW : ∀ {p : Nat} (τ : DSub p m) (u : Dim p), CofSat τ φ1 →
          SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
            ((Tm.coeSusp (A1.dsubst DSub.wk1) r.dshift r'.dshift t1).dsubst (dsubExt τ u))
            ((Tm.coeSusp (A2.dsubst DSub.wk1) r.dshift r'.dshift t2).dsubst (dsubExt τ u)) := by
        intro p τ u hτ
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_dsubExt_wk1, dim_dshift_dsubExt]
        rw [dsub_comp_single_lift_eq]
        exact (ht τ u hτ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
      have hCapW : SuspRel S RA (DSub.comp (DSub.single r') σ)
          (.coeSusp A1 r r' c1) (.coeSusp A2 r r' c2) :=
        ihc σ r r' A1 A2 rfl hA1 hA2
      have hBdW1 : ∀ {p : Nat} (τ : DSub p m), CofSat τ φ1 →
          SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (((Tm.coeSusp (A1.dsubst DSub.wk1) r.dshift r'.dshift t1).dsubst1 s).dsubst τ)
            ((Tm.coeSusp A1 r r' c1).dsubst τ) := by
        intro p τ hτ
        have hL : ((Tm.coeSusp (A1.dsubst DSub.wk1) r.dshift r'.dshift t1).dsubst1 s).dsubst τ =
            .coeSusp (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) ((t1.dsubst1 s).dsubst τ) := by
          simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
            DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
        rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        have hA1_2 : SemTyAt S l A1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
        exact (hbd1 τ hτ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A1.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1_2)
      have hBdW2 : ∀ {p : Nat} (τ : DSub p m), CofSat τ φ2 →
          SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (((Tm.coeSusp (A2.dsubst DSub.wk1) r.dshift r'.dshift t2).dsubst1 s).dsubst τ)
            ((Tm.coeSusp A2 r r' c2).dsubst τ) := by
        intro p τ hτ
        have hτ1 := (hφ τ).mpr hτ
        have hL : ((Tm.coeSusp (A2.dsubst DSub.wk1) r.dshift r'.dshift t2).dsubst1 s).dsubst τ =
            .coeSusp (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) ((t2.dsubst1 s).dsubst τ) := by
          simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
            DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
        rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
        exact (hbd2 τ hτ1).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A2.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
      have hw : SuspRel S RA (DSub.comp (DSub.single r') σ)
          (coeSuspFhcomReduct A1 r r' s s' φ1 t1 c1) (coeSuspFhcomReduct A2 r r' s s' φ2 t2 c2) :=
        fhcom_susp_ok hAv hφ hTubeW hCapW hBdW1
      have hL := coeSusp_fhcom_step_left hAv (X := X1) r r' s s' φ1 t1 c1
        (fun τ u hτ => (ht τ u hτ).1.refl_left) hc.refl_left (fun τ hτ => (hbd1 τ hτ).1)
        (fun τ u hτ => (hTubeW τ u hτ).refl_left) hCapW.refl_left hBdW1 hw.refl_left
      have hR := coeSusp_fhcom_step_left hAv (X := X2) r r' s s' φ2 t2 c2
        (fun τ u hτ => (ht τ u ((hφ τ).mpr hτ)).1.refl_right) hc.refl_right
        (fun τ hτ => (hbd2 τ ((hφ τ).mpr hτ)).1)
        (fun τ u hτ => (hTubeW τ u ((hφ τ).mpr hτ)).refl_right) hCapW.refl_right hBdW2 hw.refl_right
      exact hL.trans (hw.trans hR.sym)
    · -- coh_exp
      intro m ψ u1 u2 u1' u2' hu' ih' hexp σ r r' A1 A2 hψ hA1 hA2
      subst hψ
      have hTarget := ih' σ r r' A1 A2 rfl hA1 hA2
      refine .coh_exp hTarget fun ρ => ?_
      obtain ⟨v1, v2, hs1, hs2, hv1, ihv1, hv2, ihv2⟩ := hexp ρ
      by_cases hrrρ : r.subst ρ = r'.subst ρ
      · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
          rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
        have hRefl1 := coeSusp_refl_res hAv ρ (A := A1) hrrρ (by rw [← hEqSub]; exact (hu'.res hAv ρ).refl_left)
        have hRefl2 := coeSusp_refl_res hAv ρ (A := A2) hrrρ (by rw [← hEqSub]; exact (hu'.res hAv ρ).refl_right)
        rw [hEqSub] at hv1 hv2
        exact .mk ((Steps.single (.coeSusp_refl _ _ _ _ hrrρ)).trans hs1)
          ((Steps.single (.coeSusp_refl _ _ _ _ hrrρ)).trans hs2)
          (hv1.trans hRefl1.sym) (hv2.trans hRefl2.sym)
      · have hA1_2 : SemTyAt S l A1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
        have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
        have h1 := ihv1 (DSub.comp (DSub.lift ρ) σ) (r.subst ρ) (r'.subst ρ)
          (A1.dsubst (DSub.lift ρ)) (A1.dsubst (DSub.lift ρ))
          (dsub_comp_single_lift_eq ρ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA1_2)
        have h2 := ihv2 (DSub.comp (DSub.lift ρ) σ) (r.subst ρ) (r'.subst ρ)
          (A2.dsubst (DSub.lift ρ)) (A2.dsubst (DSub.lift ρ))
          (dsub_comp_single_lift_eq ρ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA2)
        rw [← dsub_comp_single_lift_eq] at h1 h2
        exact .mk (steps_coeSusp hrrρ hs1) (steps_coeSusp hrrρ hs2) h1 h2
    · -- sym
      intro _ _ _ _ _ ih σ r r' A1 A2 hψ hA1 hA2
      have hA1_2 : SemTyAt S l A1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
      have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      exact (ih σ r r' A2 A1 hψ hA2_1 hA1_2).sym
    · -- trans
      intro _ _ _ _ _ _ _ ih1 ih2 σ r r' A1 A2 hψ hA1 hA2
      have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      exact (ih1 σ r r' A1 A2 hψ hA1 hA2).trans (ih2 σ r r' A2 A2 hψ hA2_1 hA2)
  exact hGen hb σ r r' A1 A2 rfl hA1 hA2

theorem coeSusp_fhcom_eq {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    {σ : DSub (k + 1) d} {A : Ty (k + 1) 0} {X : Ty k 0}
    (hA : SemTyAt S l A (A10.dsubst σ) (RA.res σ))
    (r r' s s' : Dim k) (φ : Cof k) (t : Tm (k + 1) 0) (c : Tm k 0)
    (ht : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r) σ))
        (t.dsubst (dsubExt τ u)) (t.dsubst (dsubExt τ u)))
    (hc : SuspRel S RA (DSub.comp (DSub.single r) σ) c c)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r) σ))
        ((t.dsubst1 s).dsubst τ) (c.dsubst τ)) :
    SuspRel S RA (DSub.comp (DSub.single r') σ)
      (.coeSusp A r r' (.fhcom (.susp X) s s' φ t c))
      (coeSuspFhcomReduct A r r' s s' φ t c) := by
  have hAv := semTyAt_valid hA0
  have hA2 : SemTyAt S l A (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA (semTyAt_dsubst σ hA0)
  have hTubeW : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((Tm.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u))
        ((Tm.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u)) := by
    intro m τ u hτ
    simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_dsubExt_wk1, dim_dshift_dsubExt]
    rw [dsub_comp_single_lift_eq]
    exact coeSusp_ok hA0 hKA0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
      (r.subst τ) (r'.subst τ) (by rw [← dsub_comp_single_lift_eq]; exact ht τ u hτ)
  have hCapW : SuspRel S RA (DSub.comp (DSub.single r') σ) (.coeSusp A r r' c) (.coeSusp A r r' c) :=
    coeSusp_ok hA0 hKA0 hA hA2 r r' hc
  have hBdW : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (((Tm.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst τ)
        ((Tm.coeSusp A r r' c).dsubst τ) := by
    intro m τ hτ
    have hL : ((Tm.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst τ =
        .coeSusp (A.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) ((t.dsubst1 s).dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
        DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
    rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
    exact coeSusp_ok hA0 hKA0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
      (r.subst τ) (r'.subst τ) (by rw [← dsub_comp_single_lift_eq]; exact hbd τ hτ)
  have hw := fhcom_susp_ok hAv (A1 := A.dsubst1 r') (A2 := A.dsubst1 r') (r := s) (r' := s')
    (fun _ => Iff.rfl) hTubeW hCapW hBdW
  exact coeSusp_fhcom_step_left hAv r r' s s' φ t c ht hc hbd hTubeW hCapW hBdW hw

/-! ## 5. Kan Composition (`comSuspReduct_ok` & `kanTy_susp`) -/

/-- Semantic congruence of `comSuspReduct` for any pair of semantically equal element-type lines
    `P1 ~ A10[σ]` and `P2 ~ A20[σ]`. -/
theorem comSuspReduct_ok {S : Sig} {l d : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    {k : Nat} {σ : DSub (k + 1) d} {P1 P2 : Ty (k + 1) 0}
    (hP1 : SemTyAt S l P1 (A10.dsubst σ) (RA.res σ))
    (hP2 : SemTyAt S l P2 (A20.dsubst σ) (RA.res σ))
    (r r' : Dim k) (φ1 φ2 : Cof k) (t1 t2 : Tm (k + 1) 0) (b1 b2 : Tm k 0)
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      SuspRel S RA (DSub.comp (DSub.lift τ) σ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : SuspRel S RA (DSub.comp (DSub.single r) σ) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r) σ)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    SuspRel S RA (DSub.comp (DSub.single r') σ)
      (comSuspReduct P1 r r' φ1 t1 b1) (comSuspReduct P2 r r' φ2 t2 b2) := by
  have hAv := semTyAt_valid hA0
  refine fhcom_susp_ok hAv hφ ?_ (coeSusp_ok hA0 hKA0 hP1 hP2 r r' hb) ?_
  · intro m τ s hτ
    simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_dsubExt_wk1, Dim.subst_var, dsubExt,
      DSub.comp, dim_dshift_dsubExt]
    rw [dsub_comp_single_lift_eq]
    have ht_s : SuspRel S RA (DSub.comp (DSub.single s) (DSub.comp (DSub.lift τ) σ))
        (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) := by
      have h0 := (ht τ hτ).res hAv (DSub.single s)
      have hEq1 : DSub.comp (DSub.single s) (DSub.lift τ) = dsubExt τ s := by
        rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
      rw [Tm.dsubst_comp, Tm.dsubst_comp, hEq1] at h0
      exact h0
    exact coeSusp_ok hA0 hKA0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP2)
      s (r'.subst τ) ht_s
  · intro m τ hτ
    have hL : ((Tm.coeSusp (P1.dsubst DSub.wk1) (.var 0) r'.dshift t1).dsubst1 r).dsubst τ =
        .coeSusp (P1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) ((t1.dsubst1 r).dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
        DSub.comp_id, Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift, Dim.subst_comp,
        DSub.single_shift, Dim.subst_id]
    rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
    have hP1_2 : SemTyAt S l P1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hP1 (semTyAt_dsubst σ hA0)
    exact coeSusp_ok hA0 hKA0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP1_2)
      (r.subst τ) (r'.subst τ) (by rw [← dsub_comp_single_lift_eq]; exact hbd τ hτ)

/-- `Susp A` is `KanTy` given `KanTy` on the element type `A`. -/
theorem kanTy_susp {S : Sig} {l d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ∃ X1 X2,
      TySteps S (T1.dsubst ψ) (.susp X1) ∧ TySteps S (T2.dsubst ψ) (.susp X2) ∧
      SemTyAt S l X1 (A10.dsubst ψ) (RA.res ψ) ∧ SemTyAt S l X2 (A20.dsubst ψ) (RA.res ψ)) :
    KanTy S l T1 T2 (SuspPer S RA) := by
  have hAv := semTyAt_valid hA0
  have hSv := perValid_susp hAv
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hHead1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), ∃ P1, TySteps S (A1.dsubst ψ) (.susp P1) ∧
      SemTyAt S l P1 (A10.dsubst (DSub.comp ψ σ)) (RA.res (DSub.comp ψ σ)) := by
    intro m ψ
    obtain ⟨X1, _, hT1, _, hX1, _⟩ := hBr (DSub.comp ψ σ)
    have hA1ψ : SemTyAt S l (A1.dsubst ψ) (T1.dsubst (DSub.comp ψ σ)) (SuspPer S (RA.res (DSub.comp ψ σ))) := by
      simpa only [suspPer_res, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hA1
    obtain ⟨P1, hP1s, hP1X⟩ := semTyAt_head_susp hA1ψ hT1 (semTyAt_refl_left hX1)
    exact ⟨P1, hP1s, semTyAt_trans hP1X hX1⟩
  have hHead2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), ∃ P2, TySteps S (A2.dsubst ψ) (.susp P2) ∧
      SemTyAt S l P2 (A20.dsubst (DSub.comp ψ σ)) (RA.res (DSub.comp ψ σ)) := by
    intro m ψ
    obtain ⟨_, X2, _, hT2, _, hX2⟩ := hBr (DSub.comp ψ σ)
    have hA2ψ : SemTyAt S l (A2.dsubst ψ) (T2.dsubst (DSub.comp ψ σ)) (SuspPer S (RA.res (DSub.comp ψ σ))) := by
      simpa only [suspPer_res, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hA2
    obtain ⟨P2, hP2s, hP2X⟩ := semTyAt_head_susp hA2ψ hT2 (semTyAt_refl_left hX2)
    exact ⟨P2, hP2s, semTyAt_trans hP2X hX2⟩
  refine com_from_reduct (RA := (SuspPer S RA).res σ) (hSv.res_valid σ) hφ
    (fun τ hτ => ht τ hτ) hb
    (fun τ hτ => by rw [CubPer.res_rel, ← DSub.comp_assoc]; exact hbd τ hτ) fun hrr hφ0 => ?_
  obtain ⟨P1, _, hP1⟩ := hHead1 DSub.id
  obtain ⟨P2, _, hP2⟩ := hHead2 DSub.id
  rw [DSub.id_comp] at hP1 hP2
  let w1 := comSuspReduct P1 r r' φ1 t1 b1
  let w2 := comSuspReduct P2 r r' φ2 t2 b2
  have hw : SuspRel S RA (DSub.comp (DSub.single r') σ) w1 w2 :=
    comSuspReduct_ok hA0 hKA0 hP1 hP2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hbd2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r) σ)) ((t2.dsubst1 r).dsubst τ) (b2.dsubst τ) := by
    intro m τ hτ
    have ht12 := (ht τ hτ).res hAv (DSub.single (r.subst τ))
    have hEq1 : (t1.dsubst (DSub.lift τ)).dsubst (DSub.single (r.subst τ)) = (t1.dsubst1 r).dsubst τ := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
    have hEq2 : (t2.dsubst (DSub.lift τ)).dsubst (DSub.single (r.subst τ)) = (t2.dsubst1 r).dsubst τ := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
    rw [hEq1, hEq2, ← dsub_comp_single_lift_eq] at ht12
    exact ht12.sym.trans ((hbd τ hτ).trans (hb.res hAv τ))
  refine ⟨w1, w2, hw, fun {m} τ hrrτ => ?_, fun {m} τ hφτ => ?_, fun {m} τ hrrτ hφτ => ?_⟩
  · -- r[τ] = r'[τ]
    have hEqSub : DSub.comp τ (DSub.comp (DSub.single r) σ) = DSub.comp τ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrτ]
    have h1 : SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b1.dsubst τ) (w1.dsubst τ) := by
      rw [comSuspReduct_dsubst]
      have hRefl := coeSusp_refl_res hAv τ (A := P1) hrrτ (by rw [← hEqSub]; exact (hb.res hAv τ).refl_left)
      have hFh := fhcom_susp_refl_eq hAv
        (A := (P1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (φ := φ1.dsubst τ)
        (t := .coeSusp ((P1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 0) (r'.subst τ).dshift (t1.dsubst (DSub.lift τ)))
        hrrτ hRefl.refl_left
      exact (hFh.trans hRefl).sym
    have h2 : SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b2.dsubst τ) (w2.dsubst τ) := by
      rw [comSuspReduct_dsubst]
      have hRefl := coeSusp_refl_res hAv τ (A := P2) hrrτ (by rw [← hEqSub]; exact (hb.res hAv τ).refl_right)
      have hFh := fhcom_susp_refl_eq hAv
        (A := (P2.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (φ := φ2.dsubst τ)
        (t := .coeSusp ((P2.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 0) (r'.subst τ).dshift (t2.dsubst (DSub.lift τ)))
        hrrτ hRefl.refl_left
      exact (hFh.trans hRefl).sym
    rw [CubPer.res_rel, CubPer.res_rel, ← DSub.comp_assoc]
    exact ⟨h1, h2⟩
  · -- CofSat τ φ1
    have hφτ2 := (hφ τ).mp hφτ
    have hFaceSide : ∀ (P : Ty (k + 1) 0) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        CofSat τ φ →
        SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
          ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) →
        (∀ {p : Nat} (ρ : DSub p m), (r.subst τ).subst ρ = (r'.subst τ).subst ρ →
          SuspRel S RA (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)))
            ((b.dsubst τ).dsubst ρ) (((t.dsubst1 r').dsubst τ).dsubst ρ)) →
        SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
          ((t.dsubst1 r').dsubst τ) ((comSuspReduct P r r' φ t b).dsubst τ) := by
      intro P φ t b hφSat htr' hbdSide
      rw [comSuspReduct_dsubst]
      have hSubEq :
          ((Tm.coeSusp ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 0) (r'.subst τ).dshift
            (t.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) =
          .coeSusp (P.dsubst (DSub.lift τ)) (r'.subst τ) (r'.subst τ) ((t.dsubst1 r').dsubst τ) := by
        simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_comp_wk1,
          Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift, Dim.subst_comp,
          dsub_single_comp_shift_comp, Tm.dsubst_comp, dsub_single_comp_lift]
      have hCoeT : SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (.coeSusp (P.dsubst (DSub.lift τ)) (r'.subst τ) (r'.subst τ) ((t.dsubst1 r').dsubst τ))
          ((t.dsubst1 r').dsubst τ) := by
        have h0 := coeSusp_refl_eq hAv
          (σ := DSub.comp (DSub.lift τ) σ) (A := P.dsubst (DSub.lift τ)) rfl
          (by rw [← dsub_comp_single_lift_eq]; exact htr')
        rwa [← dsub_comp_single_lift_eq] at h0
      have hFh := fhcom_susp_face_eq hAv
        (A := (P.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := .coeSusp ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 0) (r'.subst τ).dshift (t.dsubst (DSub.lift τ)))
        (a := .coeSusp (P.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (b.dsubst τ))
        ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
        (by rw [hSubEq]; exact hCoeT.refl_left)
        (fun {p} ρ hrrρ => by
          rw [hSubEq]
          have hbdρ := hbdSide ρ hrrρ
          have hReflB := coeSusp_refl_res hAv (DSub.comp ρ τ) (A := P)
            (by simpa only [Dim.subst_comp] using hrrρ)
            (by simpa only [DSub.comp_assoc, Tm.dsubst_comp] using hbdρ.refl_left)
          have hReflB' : SuspRel S RA (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)))
              ((Tm.coeSusp (P.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (b.dsubst τ)).dsubst ρ)
              ((b.dsubst τ).dsubst ρ) := by
            simpa only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
              Tm.dsubst_comp, DSub.comp_assoc] using hReflB
          exact hReflB'.trans (hbdρ.trans (hCoeT.res hAv ρ).sym))
      rw [hSubEq] at hFh
      exact (hFh.trans hCoeT).sym
    have ht12r' : SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
      have h0 := (ht τ hφτ).res hAv (DSub.single (r'.subst τ))
      have hEq1 : (t1.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (t1.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      have hEq2 : (t2.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (t2.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      rw [hEq1, hEq2, ← dsub_comp_single_lift_eq] at h0
      exact h0
    rw [CubPer.res_rel, CubPer.res_rel, ← DSub.comp_assoc]
    refine ⟨hFaceSide P1 φ1 t1 b1 hφτ ht12r'.refl_left (fun ρ hrrρ => ?_),
            hFaceSide P2 φ2 t2 b2 hφτ2 ht12r'.refl_right (fun ρ hrrρ => ?_)⟩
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
    obtain ⟨P1', hP1's, hP1'eq⟩ := hHead1 (DSub.lift τ)
    obtain ⟨P2', hP2's, hP2'eq⟩ := hHead2 (DSub.lift τ)
    have hs1 : Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
        (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
        (comSuspReduct P1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) :=
      (steps_com_ty hrrτ hf1 hP1's).trans (.single (.com_susp _ _ _ _ _ _ hrrτ hf1))
    have hs2 : Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
        (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
        (comSuspReduct P2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
      (steps_com_ty hrrτ hf2 hP2's).trans (.single (.com_susp _ _ _ _ _ _ hrrτ hf2))
    have hP1τ_2 : SemTyAt S l (P1.dsubst (DSub.lift τ)) (A20.dsubst (DSub.comp (DSub.lift τ) σ))
        (RA.res (DSub.comp (DSub.lift τ) σ)) := by
      have h0 := semTyAt_dsubst (DSub.lift τ) (semTyAt_trans hP1 (semTyAt_dsubst σ hA0))
      simpa only [Ty.dsubst_comp, CubPer.res_comp] using h0
    have hP2'_1 : SemTyAt S l P2' (A10.dsubst (DSub.comp (DSub.lift τ) σ))
        (RA.res (DSub.comp (DSub.lift τ) σ)) :=
      semTyAt_trans hP2'eq (semTyAt_dsubst (DSub.comp (DSub.lift τ) σ) (semTyAt_sym hA0))
    have hP2τ : SemTyAt S l (P2.dsubst (DSub.lift τ)) (A20.dsubst (DSub.comp (DSub.lift τ) σ))
        (RA.res (DSub.comp (DSub.lift τ) σ)) := by
      simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP2
    have hEq1 : SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (comSuspReduct P1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
        (w1.dsubst τ) := by
      rw [comSuspReduct_dsubst, dsub_comp_single_lift_eq]
      exact comSuspReduct_ok hA0 hKA0 hP1'eq hP1τ_2 (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ1.dsubst τ)
        (t1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ) (b1.dsubst τ)
        (fun _ => Iff.rfl)
        (fun ρ hρ => by
          rw [cofSat_dsubst] at hρ
          have h0 := (ht (DSub.comp ρ τ) hρ).refl_left
          simpa only [Tm.dsubst_comp, DSub.lift_comp, DSub.comp_assoc] using h0)
        (by rw [← dsub_comp_single_lift_eq]; exact (hb.res hAv τ).refl_left)
        (fun ρ hρ => by
          rw [cofSat_dsubst] at hρ
          have h0 := hbd (DSub.comp ρ τ) hρ
          rw [← DSub.comp_assoc, dsub_comp_single_lift_eq τ σ r, Tm.dsubst1, Tm.dsubst_comp] at h0
          rw [Tm.dsubst1_dsubst, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, Tm.dsubst_comp]
          exact h0)
    have hEq2 : SuspRel S RA (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (comSuspReduct P2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
        (w2.dsubst τ) := by
      rw [comSuspReduct_dsubst, dsub_comp_single_lift_eq]
      exact comSuspReduct_ok hA0 hKA0 hP2'_1 hP2τ (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (φ2.dsubst τ)
        (t2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ) (b2.dsubst τ)
        (fun _ => Iff.rfl)
        (fun ρ hρ => by
          rw [cofSat_dsubst] at hρ
          have h0 := (ht (DSub.comp ρ τ) ((hφ (DSub.comp ρ τ)).mpr hρ)).refl_right
          simpa only [Tm.dsubst_comp, DSub.lift_comp, DSub.comp_assoc] using h0)
        (by rw [← dsub_comp_single_lift_eq]; exact (hb.res hAv τ).refl_right)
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
