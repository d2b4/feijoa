import Feijoa.Model.Kan.Trunc

/-!
# Kan Fibrancy & Homogeneous Composition for Swan's Identity Type (`Feijoa.Model.Kan.Id`)

Proves:
- `idIn_ok`, `reflId_ok`
- `fhcom_id_ok`, `fhcom_id_refl_eq`, `fhcom_id_face_eq`
- `fhcomFill_id_ok`, `fhcomFill_id_dsubst1`, `fhcomFill_id_at_r`, `fhcomFill_id_face`
- `coeId_refl_eq`, `coeId_refl_res`, `coeIdIdInReduct_ok`, `coeId_idIn_eq`,
  `coeId_ok`, `coeId_fhcom_eq`
- `comIdReduct_ok`, `kanTy_id`
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Identity Constructors (`idIn`, `reflId`) -/

theorem idIn_ok {S : Sig} {d k : Nat} {RA : CubPer d} {a0 a1 : Tm d 0}
    {ψ : DSub k d} {φ1 φ2 : Cof k} {p1 p2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (hp : (PathPPer RA.dshift a0 a1).rel ψ p1 p2)
    (hconst : ∀ {m : Nat} (τ : DSub m k) (r : Dim m), CofSat τ φ1 →
      RA.rel (DSub.comp τ ψ) (.papp (p1.dsubst τ) r) (a0.dsubst (DSub.comp τ ψ))) :
    IdRel S RA a0 a1 ψ (.idIn φ1 p1) (.idIn φ2 p2) :=
  .idIn hφ hp hconst

theorem reflId_ok {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {a0 a1 : Tm d 0} {ψ : DSub k d} {x1 x2 : Tm k 0}
    (hx : RA.rel ψ x1 x2)
    (hx0 : RA.rel ψ x1 (a0.dsubst ψ))
    (hx1 : RA.rel ψ x1 (a1.dsubst ψ)) :
    IdRel S RA a0 a1 ψ (Tm.reflId x1) (Tm.reflId x2) := by
  refine .idIn (fun _ => Iff.rfl) ?_ ?_
  · refine plam_ok (hAv.res_valid DSub.shift) ?_ ?_ ?_
    · rw [CubPer.res_rel, dsub_lift_comp_shift]
      exact hAv.res DSub.shift hx
    · rw [CubPer.res_rel, dsubExt_shift, Tm.dsubst1_dshift]
      exact hx0
    · rw [CubPer.res_rel, dsubExt_shift, Tm.dsubst1_dshift]
      exact hx1
  · intro m τ r _
    have hxτ : RA.rel (DSub.comp τ ψ) (x1.dsubst τ) (a0.dsubst (DSub.comp τ ψ)) := by
      simpa only [Tm.dsubst_comp] using hAv.res τ hx0
    have hBeta := papp_plam_eq hAv (ψ := DSub.comp τ ψ) (t := (x1.dsubst τ).dshift) (r := r)
      (by simpa only [Tm.dsubst1_dshift] using hAv.refl_left hxτ)
    rw [Tm.dsubst1_dshift] at hBeta
    simpa only [Tm.dsubst, Tm.dshift_dsubst] using hAv.trans hBeta hxτ

/-! ## 2. Formal Homogeneous Composition (`fhcom`) & Fillers in `Id` -/

theorem fhcom_id_ok {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {a0 a1 : Tm d 0} {ψ : DSub k d}
    {A1 A2 : Ty k 0} {x01 x11 x02 x12 : Tm k 0}
    {r r' : Dim k} {φ1 φ2 : Cof k}
    {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0}
    (hx11 : RA.rel ψ x11 (a1.dsubst ψ))
    (hx12 : RA.rel ψ x12 (a1.dsubst ψ))
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
      IdRel S RA a0 a1 (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)))
    (hb : IdRel S RA a0 a1 ψ b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      IdRel S RA a0 a1 (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    IdRel S RA a0 a1 ψ (.fhcom (.id A1 x01 x11) r r' φ1 t1 b1)
      (.fhcom (.id A2 x02 x12) r r' φ2 t2 b2) := by
  have hbd2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      IdRel S RA a0 a1 (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (b2.dsubst τ) := by
    intro m τ hτ
    have ht12 : IdRel S RA a0 a1 (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) ((t2.dsubst1 r).dsubst τ) := by
      rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single]
      exact ht τ (r.subst τ) hτ
    exact ht12.sym.trans ((hbd τ hτ).trans (hb.res hAv τ))
  by_cases hrr : r = r'
  · refine .coh_exp hb fun ρ => ?_
    have hrrρ : r.subst ρ = r'.subst ρ := congrArg (Dim.subst ρ) hrr
    exact .mk (.single (.fhcom_id_refl _ _ _ _ _ _ _ _ hrrρ))
      (.single (.fhcom_id_refl _ _ _ _ _ _ _ _ hrrρ))
      (hb.res hAv ρ).refl_left (hb.res hAv ρ).refl_right
  · cases hc : cofEvalId φ1 with
    | false => exact .fhcom hrr hc hx11 hx12 hφ ht hb hbd hbd2
    | true =>
      have hsat1 : CofSat DSub.id φ1 := (cofEvalId_iff φ1).mp hc
      have ht12 : IdRel S RA a0 a1 ψ (t1.dsubst1 r') (t2.dsubst1 r') := by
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
        refine .mk (.single (.fhcom_id_refl _ _ _ _ _ _ _ _ hrrρ))
          (.single (.fhcom_id_refl _ _ _ _ _ _ _ _ hrrρ)) ?_ ?_
        · rw [h1eq]; exact (hbd ρ hsat1ρ).sym
        · rw [h2eq]; exact (hbd2 ρ hsat1ρ).sym
      · have hc1 : cofEvalId (φ1.dsubst ρ) = true := (cofEvalId_dsubst_iff ρ φ1).mpr hsat1ρ
        have hc2 : cofEvalId (φ2.dsubst ρ) = true := (cofEvalId_dsubst_iff ρ φ2).mpr hsat2ρ
        have hs1 : Steps S ((Tm.fhcom (.id A1 x01 x11) r r' φ1 t1 b1).dsubst ρ) ((t1.dsubst1 r').dsubst ρ) := by
          simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
          exact .single (.fhcom_id_face _ _ _ _ _ _ _ _ hrrρ hc1)
        have hs2 : Steps S ((Tm.fhcom (.id A2 x02 x12) r r' φ2 t2 b2).dsubst ρ) ((t2.dsubst1 r').dsubst ρ) := by
          simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
          exact .single (.fhcom_id_face _ _ _ _ _ _ _ _ hrrρ hc2)
        exact .mk hs1 hs2 (ht12.res hAv ρ).refl_left (ht12.res hAv ρ).refl_right

theorem fhcom_id_refl_eq {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {a0 a1 : Tm d 0} {ψ : DSub k d} {A : Ty k 0} {x0 x1 : Tm k 0}
    {r r' : Dim k} {φ : Cof k} {t : Tm (k + 1) 0} {b : Tm k 0}
    (hrr : r = r') (hb : IdRel S RA a0 a1 ψ b b) :
    IdRel S RA a0 a1 ψ (.fhcom (.id A x0 x1) r r' φ t b) b :=
  .coh_exp hb fun ρ =>
    .mk (.single (.fhcom_id_refl _ _ _ _ _ _ _ _ (congrArg (Dim.subst ρ) hrr))) .refl
      (hb.res hAv ρ) (hb.res hAv ρ)

theorem fhcom_id_face_eq {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {a0 a1 : Tm d 0} {ψ : DSub k d} {A : Ty k 0} {x0 x1 : Tm k 0}
    {r r' : Dim k} {φ : Cof k} {t : Tm (k + 1) 0} {b : Tm k 0}
    (hφ : CofSat DSub.id φ)
    (ht : IdRel S RA a0 a1 ψ (t.dsubst1 r') (t.dsubst1 r'))
    (hbd : ∀ {m : Nat} (ρ : DSub m k), r.subst ρ = r'.subst ρ →
      IdRel S RA a0 a1 (DSub.comp ρ ψ) (b.dsubst ρ) ((t.dsubst1 r').dsubst ρ)) :
    IdRel S RA a0 a1 ψ (.fhcom (.id A x0 x1) r r' φ t b) (t.dsubst1 r') := by
  refine .coh_exp ht fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · exact .mk (.single (.fhcom_id_refl _ _ _ _ _ _ _ _ hrrρ)) .refl
      (hbd ρ hrrρ) (ht.res hAv ρ)
  · have hsatρ : CofSat ρ φ := by simpa only [DSub.comp_id] using cofSat_mono ρ DSub.id φ hφ
    have hc : cofEvalId (φ.dsubst ρ) = true := (cofEvalId_dsubst_iff ρ φ).mpr hsatρ
    have hs1 : Steps S ((Tm.fhcom (.id A x0 x1) r r' φ t b).dsubst ρ) ((t.dsubst1 r').dsubst ρ) := by
      simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
      exact .single (.fhcom_id_face _ _ _ _ _ _ _ _ hrrρ hc)
    exact .mk hs1 .refl (ht.res hAv ρ) (ht.res hAv ρ)

theorem fhcomFill_id_ok {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {a0 a1 : Tm d 0} {ψ : DSub k d}
    {A1 A2 : Ty k 0} {x01 x11 x02 x12 : Tm k 0}
    {r : Dim k} {φ1 φ2 : Cof k}
    {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0}
    (hx11 : RA.rel ψ x11 (a1.dsubst ψ))
    (hx12 : RA.rel ψ x12 (a1.dsubst ψ))
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
      IdRel S RA a0 a1 (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)))
    (hb : IdRel S RA a0 a1 ψ b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      IdRel S RA a0 a1 (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    IdRel S RA a0 a1 (DSub.comp DSub.shift ψ)
      (fhcomFill (.id A1 x01 x11) r φ1 t1 b1) (fhcomFill (.id A2 x02 x12) r φ2 t2 b2) := by
  refine fhcom_id_ok hAv
    (by simpa only [Tm.dshift, Tm.dsubst_comp] using hAv.res DSub.shift hx11)
    (by simpa only [Tm.dshift, Tm.dsubst_comp] using hAv.res DSub.shift hx12)
    (fun τ => by simp only [Cof.dshift, cofSat_dsubst]; exact hφ (DSub.comp τ DSub.shift))
    (fun τ s hτ => by
      simp only [Cof.dshift, cofSat_dsubst] at hτ
      rw [Tm.dsubst_comp, Tm.dsubst_comp, dsub_dsubExt_comp_wk1, DSub.comp_assoc]
      exact ht (DSub.comp τ DSub.shift) s hτ)
    (hb.res hAv DSub.shift)
    (fun τ hτ => by
      simp only [Cof.dshift, cofSat_dsubst] at hτ
      have h0 : ((t1.dsubst DSub.wk1).dsubst1 r.dshift).dsubst τ =
          (t1.dsubst1 r).dsubst (DSub.comp τ DSub.shift) := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_dshift_wk1, DSub.comp_assoc]
      have h1 : (b1.dshift).dsubst τ = b1.dsubst (DSub.comp τ DSub.shift) := by
        rw [Tm.dshift, Tm.dsubst_comp]
      rw [h0, h1, DSub.comp_assoc]
      exact hbd (DSub.comp τ DSub.shift) hτ)

theorem fhcomFill_id_dsubst1 {d n : Nat} (A : Ty d n) (x0 x1 : Tm d n)
    (r s : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (fhcomFill (.id A x0 x1) r φ t b).dsubst1 s = .fhcom (.id A x0 x1) r s φ t b := by
  simp only [fhcomFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dshift, Dim.dshift, Cof.dshift, Tm.dshift,
    Ty.dsubst_comp, Dim.subst_comp, Cof.dsubst_comp, Tm.dsubst_comp, DSub.single_shift,
    dsub_lift_single_wk1, Ty.dsubst_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id]
  rfl

theorem fhcomFill_id_at_r {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {a0 a1 : Tm d 0} {ψ : DSub k d} {A : Ty k 0} {x0 x1 : Tm k 0}
    {r : Dim k} {φ : Cof k} {t : Tm (k + 1) 0} {b : Tm k 0}
    (hb : IdRel S RA a0 a1 ψ b b) :
    IdRel S RA a0 a1 ψ ((fhcomFill (.id A x0 x1) r φ t b).dsubst1 r) b := by
  rw [fhcomFill_id_dsubst1]
  exact fhcom_id_refl_eq hAv rfl hb

theorem fhcomFill_id_face {S : Sig} {d m k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {a0 a1 : Tm d 0} {ψ : DSub k d} (τ : DSub m k)
    {A : Ty k 0} {x0 x1 : Tm k 0} {r : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {b : Tm k 0}
    (hφτ : CofSat τ φ)
    (ht : IdRel S RA a0 a1 (DSub.comp DSub.shift (DSub.comp τ ψ)) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hbd : ∀ {p : Nat} (σ : DSub p k), CofSat σ φ →
      IdRel S RA a0 a1 (DSub.comp σ ψ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ)) :
    IdRel S RA a0 a1 (DSub.comp DSub.shift (DSub.comp τ ψ))
      ((fhcomFill (.id A x0 x1) r φ t b).dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)) := by
  have hEq : (fhcomFill (.id A x0 x1) r φ t b).dsubst (DSub.lift τ) =
      .fhcom (.id (A.dsubst τ).dshift (x0.dsubst τ).dshift (x1.dsubst τ).dshift)
        (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
        ((t.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift τ))) (b.dsubst τ).dshift := by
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
  refine fhcom_id_face_eq hAv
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
  have hL : (b.dsubst τ).dshift.dsubst ρ = b.dsubst (DSub.comp ρ (DSub.comp DSub.shift τ)) := by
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

/-! ## 3. Coercion in Identity (`coeId`) Soundness & Equations -/

theorem coeId_refl_eq {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {a0 a1 : Tm d 0} {σ : DSub (k + 1) d} {A : Ty (k + 1) 0} {u0 u1 : Tm (k + 1) 0}
    {r r' : Dim k} {b : Tm k 0}
    (hrr : r = r') (hb : IdRel S RA a0 a1 (DSub.comp (DSub.single r) σ) b b) :
    IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ) (.coeId A u0 u1 r r' b) b := by
  subst hrr
  exact .coh_exp hb fun ρ =>
    .mk (.single (.coeId_refl _ _ _ _ _ _ rfl)) .refl (hb.res hAv ρ) (hb.res hAv ρ)

theorem coeId_refl_res {S : Sig} {d k m : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {a0 a1 : Tm d 0} {σ : DSub (k + 1) d} (ρ : DSub m k)
    {A : Ty (k + 1) 0} {u0 u1 : Tm (k + 1) 0} {r r' : Dim k} {b : Tm k 0}
    (hrr : r.subst ρ = r'.subst ρ)
    (hb : IdRel S RA a0 a1 (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (b.dsubst ρ) (b.dsubst ρ)) :
    IdRel S RA a0 a1 (DSub.comp ρ (DSub.comp (DSub.single r') σ))
      ((Tm.coeId A u0 u1 r r' b).dsubst ρ) (b.dsubst ρ) := by
  simp only [Tm.dsubst]
  have h0 := coeId_refl_eq hAv (σ := DSub.comp (DSub.lift ρ) σ)
    (A := A.dsubst (DSub.lift ρ)) (u0 := u0.dsubst (DSub.lift ρ)) (u1 := u1.dsubst (DSub.lift ρ)) hrr
    (by rw [← dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrr, ← dsub_comp_single_lift_eq]; exact hb)
  rwa [← dsub_comp_single_lift_eq] at h0

private theorem dsub_comp_lift_wk1_shift {m k : Nat} (τ : DSub m (k + 1)) :
    DSub.comp (DSub.lift τ) DSub.wk1 = DSub.lift (DSub.comp τ DSub.shift) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rfl

private theorem dsub_single_r_dshift_wk1_comp {m k : Nat} (τ : DSub m (k + 1)) (r : Dim k) :
    DSub.comp τ (DSub.comp (DSub.single r.dshift) DSub.wk1) =
    DSub.comp (DSub.comp τ DSub.shift) (DSub.single r) := by
  rw [dsub_single_dshift_wk1, DSub.comp_assoc]

/-- Semantic congruence & soundness of `coeIdIdInReduct`. -/
theorem coeIdIdInReduct_ok {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    {a0 a1 : Tm d 0} {σ : DSub (k + 1) d}
    {A1 A2 : Ty (k + 1) 0} {u01 u11 u02 u12 : Tm (k + 1) 0}
    (hA1 : SemTyAt S l A1 (A10.dsubst σ) (RA.res σ))
    (hA2 : SemTyAt S l A2 (A20.dsubst σ) (RA.res σ))
    (hu01 : RA.rel σ u01 (a0.dsubst σ)) (hu02 : RA.rel σ u02 (a0.dsubst σ))
    (hu11 : RA.rel σ u11 (a1.dsubst σ)) (hu12 : RA.rel σ u12 (a1.dsubst σ))
    (r r' : Dim k) (φ1 φ2 : Cof k) (p1 p2 : Tm k 0)
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (hp : (PathPPer RA.dshift a0 a1).rel (DSub.comp (DSub.single r) σ) p1 p2)
    (hconst : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
      RA.rel (DSub.comp τ (DSub.comp (DSub.single r) σ)) (.papp (p1.dsubst τ) s)
        (a0.dsubst (DSub.comp τ (DSub.comp (DSub.single r) σ)))) :
    IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ)
      (coeIdIdInReduct A1 u01 u11 r r' φ1 p1)
      (coeIdIdInReduct A2 u02 u12 r r' φ2 p2) := by
  have hAv := semTyAt_valid hA0
  let φj : Cof (k + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tube1 : Tm (k + 2) 0 := .split (.ceq (.var 1) .zero) (u01.dsubst DSub.wk1) (.ceq (.var 1) .one) (u11.dsubst DSub.wk1)
  let tube2 : Tm (k + 2) 0 := .split (.ceq (.var 1) .zero) (u02.dsubst DSub.wk1) (.ceq (.var 1) .one) (u12.dsubst DSub.wk1)
  let body1 : Tm (k + 1) 0 := .com (A1.dsubst DSub.wk1) r.dshift r'.dshift φj tube1 (.papp p1.dshift (.var 0))
  let body2 : Tm (k + 1) 0 := .com (A2.dsubst DSub.wk1) r.dshift r'.dshift φj tube2 (.papp p2.dshift (.var 0))
  -- Step 1: body1 ~ body2 in `RA` at `DSub.comp DSub.shift (DSub.comp (DSub.single r') σ)`
  have hBody : RA.rel (DSub.comp (DSub.single r'.dshift) (DSub.comp DSub.wk1 σ)) body1 body2 := by
    have hA1w : SemTyAt S l (A1.dsubst DSub.wk1) (A10.dsubst (DSub.comp DSub.wk1 σ)) (RA.res (DSub.comp DSub.wk1 σ)) := by
      simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst DSub.wk1 hA1
    have hA2w : SemTyAt S l (A2.dsubst DSub.wk1) (A20.dsubst (DSub.comp DSub.wk1 σ)) (RA.res (DSub.comp DSub.wk1 σ)) := by
      simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst DSub.wk1 hA2
    refine hKA0 (DSub.comp DSub.wk1 σ) hA1w hA2w r.dshift r'.dshift φj φj tube1 tube2
      (.papp p1.dshift (.var 0)) (.papp p2.dshift (.var 0)) (fun _ => Iff.rfl) ?_ ?_ ?_
    · -- Tube congruence on `φj`
      intro m τ hτ
      have hcov : CofSat DSub.id (.cor ((.ceq (.var 1) .zero : Cof (k + 2)).dsubst (DSub.lift τ))
          ((.ceq (.var 1) .one : Cof (k + 2)).dsubst (DSub.lift τ))) := by
        have hv : (DSub.lift τ) 1 = (τ 0).dshift := rfl
        simp only [CofSat, Cof.dsubst, Dim.subst_id, Dim.subst_zero, Dim.subst_one, Dim.subst_var, hv]
        simp only [φj, CofSat, Dim.subst_var, Dim.subst_zero, Dim.subst_one] at hτ
        rcases hτ with h0 | h1
        · left; rw [h0]; rfl
        · right; rw [h1]; rfl
      refine split_ok hAv (fun _ => Iff.rfl) (fun _ => Iff.rfl) hcov ?_ ?_ ?_
      · intro p η _
        rw [Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
          DSub.comp_assoc, DSub.comp_assoc]
        exact hAv.res (DSub.comp (DSub.comp η (DSub.lift τ)) DSub.wk1) (hAv.trans hu01 (hAv.sym hu02))
      · intro p η _
        rw [Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
          DSub.comp_assoc, DSub.comp_assoc]
        exact hAv.res (DSub.comp (DSub.comp η (DSub.lift τ)) DSub.wk1) (hAv.trans hu11 (hAv.sym hu12))
      · intro p η h0 h1
        simp only [CofSat, Cof.dsubst, Dim.subst_comp, Dim.subst_zero, Dim.subst_one] at h0 h1
        have hEq := h0.symm.trans h1
        cases hEq
    · -- Base congruence at `r.dshift`
      have h0 := hp.1 DSub.shift (.var 0)
      rw [CubPer.dshift, CubPer.res_rel, dsubExt_shift] at h0
      simpa only [DSub.comp_assoc, dsub_single_dshift_wk1, Tm.dshift] using h0
    · -- Tube-base boundary compatibility at `r.dshift` on `φj`
      intro m τ hτ
      have hSubEq : DSub.comp τ (DSub.comp (DSub.single r.dshift) (DSub.comp DSub.wk1 σ)) =
          DSub.comp (DSub.comp τ DSub.shift) (DSub.comp (DSub.single r) σ) := by
        rw [DSub.comp_assoc (DSub.single r.dshift), dsub_single_dshift_wk1,
          ← DSub.comp_assoc DSub.shift, DSub.comp_assoc τ]
      have hTubeSub : (tube1.dsubst1 r.dshift).dsubst τ =
          .split (.ceq (τ 0) .zero) (u01.dsubst (DSub.comp (DSub.comp τ DSub.shift) (DSub.single r)))
                 (.ceq (τ 0) .one) (u11.dsubst (DSub.comp (DSub.comp τ DSub.shift) (DSub.single r))) := by
        have hEq1 : DSub.comp τ (DSub.comp (DSub.single r.dshift) DSub.wk1) =
            DSub.comp (DSub.comp τ DSub.shift) (DSub.single r) := dsub_single_r_dshift_wk1_comp τ r
        simp only [tube1, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Tm.dsubst_comp,
          Dim.subst_zero, Dim.subst_one, hEq1]
        have hv1 : ((Dim.var 1 : Dim (k + 2)).subst (DSub.single r.dshift)).subst τ = τ 0 := rfl
        rw [hv1]
      have hBaseSub : ((Tm.papp p1.dshift (.var 0)).dsubst τ) =
          .papp (p1.dsubst (DSub.comp τ DSub.shift)) (τ 0) := by
        simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Dim.subst_var]
      rw [hSubEq, hTubeSub, hBaseSub]
      simp only [φj, CofSat, Dim.subst_var, Dim.subst_zero, Dim.subst_one] at hτ
      rcases hτ with h0 | h1
      · rw [h0]
        have hu0 : RA.rel (DSub.comp (DSub.comp τ DSub.shift) (DSub.comp (DSub.single r) σ))
            (u01.dsubst (DSub.comp (DSub.comp τ DSub.shift) (DSub.single r)))
            (a0.dsubst (DSub.comp (DSub.comp τ DSub.shift) (DSub.comp (DSub.single r) σ))) := by
          simpa only [Tm.dsubst_comp, DSub.comp_assoc] using
            hAv.res (DSub.comp (DSub.comp τ DSub.shift) (DSub.single r)) hu01
        have hp0 : RA.rel (DSub.comp (DSub.comp τ DSub.shift) (DSub.comp (DSub.single r) σ))
            (.papp (p1.dsubst (DSub.comp τ DSub.shift)) .zero)
            (a0.dsubst (DSub.comp (DSub.comp τ DSub.shift) (DSub.comp (DSub.single r) σ))) := by
          have hx := hAv.res (DSub.comp τ DSub.shift) (by
            have h' := hp.2.1
            rw [CubPer.dshift, CubPer.res_rel, dsubExt_shift] at h'
            exact h')
          simpa only [Tm.dsubst, Dim.subst_zero, Tm.dsubst_comp] using hx
        have hSp := split_l_eq hAv (ψ := DSub.comp (DSub.comp τ DSub.shift) (DSub.comp (DSub.single r) σ))
          (φ1 := .ceq .zero .zero) (ψ1 := .ceq .zero .one)
          (t1 := u01.dsubst (DSub.comp (DSub.comp τ DSub.shift) (DSub.single r)))
          (u1 := u11.dsubst (DSub.comp (DSub.comp τ DSub.shift) (DSub.single r)))
          (by simp [CofSat]) (hAv.refl_left hu0)
        exact hAv.trans hSp (hAv.trans hu0 (hAv.sym hp0))
      · rw [h1]
        have hu1 : RA.rel (DSub.comp (DSub.comp τ DSub.shift) (DSub.comp (DSub.single r) σ))
            (u11.dsubst (DSub.comp (DSub.comp τ DSub.shift) (DSub.single r)))
            (a1.dsubst (DSub.comp (DSub.comp τ DSub.shift) (DSub.comp (DSub.single r) σ))) := by
          simpa only [Tm.dsubst_comp, DSub.comp_assoc] using
            hAv.res (DSub.comp (DSub.comp τ DSub.shift) (DSub.single r)) hu11
        have hp1 : RA.rel (DSub.comp (DSub.comp τ DSub.shift) (DSub.comp (DSub.single r) σ))
            (.papp (p1.dsubst (DSub.comp τ DSub.shift)) .one)
            (a1.dsubst (DSub.comp (DSub.comp τ DSub.shift) (DSub.comp (DSub.single r) σ))) := by
          have hx := hAv.res (DSub.comp τ DSub.shift) (by
            have h' := hp.2.2
            rw [CubPer.dshift, CubPer.res_rel, dsubExt_shift] at h'
            exact h')
          simpa only [Tm.dsubst, Dim.subst_one, Tm.dsubst_comp] using hx
        have hSp := split_r_eq hAv (ψ := DSub.comp (DSub.comp τ DSub.shift) (DSub.comp (DSub.single r) σ))
          (φ1 := .ceq .one .zero) (ψ1 := .ceq .one .one)
          (t1 := u01.dsubst (DSub.comp (DSub.comp τ DSub.shift) (DSub.single r)))
          (u1 := u11.dsubst (DSub.comp (DSub.comp τ DSub.shift) (DSub.single r)))
          (by simp [CofSat]) (hAv.refl_left hu1)
          (fun _ hbot => by simp [CofSat] at hbot)
        exact hAv.trans hSp (hAv.trans hu1 (hAv.sym hp1))
  -- Step 2: Endpoints of `body1` at 0 and 1
  have hEnd0 : RA.rel (DSub.comp (DSub.single r') σ) (body1.dsubst1 .zero)
      (a0.dsubst (DSub.comp (DSub.single r') σ)) := by
    have hu0r' : RA.rel (DSub.comp (DSub.single r') σ) (u01.dsubst1 r')
        (a0.dsubst (DSub.comp (DSub.single r') σ)) := by
      simpa only [Tm.dsubst1, Tm.dsubst_comp] using hAv.res (DSub.single r') hu01
    have hSub : body1.dsubst1 .zero =
        .com A1 r r' (.cor (.ceq .zero .zero) (.ceq .zero .one))
          (.split (.ceq .zero .zero) u01 (.ceq .zero .one) u11)
          (.papp p1 .zero) := by
      simp only [body1, φj, tube1, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, Cof.dsubst, Tm.dsubst_comp,
        dsub_lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id, Dim.dshift, Dim.subst_comp,
        DSub.single_shift, Dim.subst_id, Dim.subst_zero, Dim.subst_one, Dim.subst_var,
        DSub.single, Fin.cases_zero, Tm.dshift]
      have hv1 : (DSub.lift (DSub.single (d := k) .zero)) 1 = .zero := rfl
      rw [hv1]
    rw [hSub]
    have hSp0 : RA.rel (DSub.comp (DSub.single r') σ)
        ((Tm.split (.ceq .zero .zero) u01 (.ceq .zero .one) u11).dsubst1 r') (u01.dsubst1 r') := by
      simp only [Tm.dsubst1, Tm.dsubst, Cof.dsubst, Dim.subst_zero, Dim.subst_one]
      exact split_l_eq hAv (by simp [CofSat]) (hAv.refl_left hu0r')
    have hFace := com_face_eq hAv (ψ := DSub.comp (DSub.single r') σ)
      (A := A1) (r := r) (r' := r')
      (φ := .cor (.ceq .zero .zero) (.ceq .zero .one))
      (t := .split (.ceq .zero .zero) u01 (.ceq .zero .one) u11)
      (b := .papp p1 .zero)
      (by simp [CofSat]) (hAv.refl_left hSp0) fun {m} τ hrrτ => by
        have hEqSub : DSub.comp τ (DSub.comp (DSub.single r) σ) = DSub.comp τ (DSub.comp (DSub.single r') σ) := by
          rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrτ]
        have hp0 : RA.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
            ((Tm.papp p1 .zero).dsubst τ) (a0.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))) := by
          rw [← hEqSub]
          have h' := hp.2.1
          rw [CubPer.dshift, CubPer.res_rel, dsubExt_shift] at h'
          simpa only [Tm.dsubst_comp] using hAv.res τ h'
        exact hAv.trans hp0 (hAv.trans (hAv.sym (by simpa only [Tm.dsubst_comp] using hAv.res τ hu0r'))
          (hAv.sym (hAv.res τ hSp0)))
    exact hAv.trans hFace (hAv.trans hSp0 hu0r')
  have hEnd1 : RA.rel (DSub.comp (DSub.single r') σ) (body1.dsubst1 .one)
      (a1.dsubst (DSub.comp (DSub.single r') σ)) := by
    have hu1r' : RA.rel (DSub.comp (DSub.single r') σ) (u11.dsubst1 r')
        (a1.dsubst (DSub.comp (DSub.single r') σ)) := by
      simpa only [Tm.dsubst1, Tm.dsubst_comp] using hAv.res (DSub.single r') hu11
    have hSub : body1.dsubst1 .one =
        .com A1 r r' (.cor (.ceq .one .zero) (.ceq .one .one))
          (.split (.ceq .one .zero) u01 (.ceq .one .one) u11)
          (.papp p1 .one) := by
      simp only [body1, φj, tube1, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, Cof.dsubst, Tm.dsubst_comp,
        dsub_lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id, Dim.dshift, Dim.subst_comp,
        DSub.single_shift, Dim.subst_id, Dim.subst_zero, Dim.subst_one, Dim.subst_var,
        DSub.single, Fin.cases_zero, Tm.dshift]
      have hv1 : (DSub.lift (DSub.single (d := k) .one)) 1 = .one := rfl
      rw [hv1]
    rw [hSub]
    have hSp1 : RA.rel (DSub.comp (DSub.single r') σ)
        ((Tm.split (.ceq .one .zero) u01 (.ceq .one .one) u11).dsubst1 r') (u11.dsubst1 r') := by
      simp only [Tm.dsubst1, Tm.dsubst, Cof.dsubst, Dim.subst_zero, Dim.subst_one]
      exact split_r_eq hAv (by simp [CofSat]) (hAv.refl_left hu1r') (fun _ hbot => by simp [CofSat] at hbot)
    have hFace := com_face_eq hAv (ψ := DSub.comp (DSub.single r') σ)
      (A := A1) (r := r) (r' := r')
      (φ := .cor (.ceq .one .zero) (.ceq .one .one))
      (t := .split (.ceq .one .zero) u01 (.ceq .one .one) u11)
      (b := .papp p1 .one)
      (by simp [CofSat]) (hAv.refl_left hSp1) fun {m} τ hrrτ => by
        have hEqSub : DSub.comp τ (DSub.comp (DSub.single r) σ) = DSub.comp τ (DSub.comp (DSub.single r') σ) := by
          rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrτ]
        have hp1 : RA.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
            ((Tm.papp p1 .one).dsubst τ) (a1.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))) := by
          rw [← hEqSub]
          have h' := hp.2.2
          rw [CubPer.dshift, CubPer.res_rel, dsubExt_shift] at h'
          simpa only [Tm.dsubst_comp] using hAv.res τ h'
        exact hAv.trans hp1 (hAv.trans (hAv.sym (by simpa only [Tm.dsubst_comp] using hAv.res τ hu1r'))
          (hAv.sym (hAv.res τ hSp1)))
    exact hAv.trans hFace (hAv.trans hSp1 hu1r')
  -- Step 3: Assemble `IdRel.idIn`
  refine .idIn
    (fun τ => by simp only [CofSat]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hφ τ).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hφ τ).mpr h2⟩⟩)
    ?_ ?_
  · refine plam_ok (hAv.res_valid DSub.shift) ?_ ?_ ?_
    · rw [CubPer.res_rel, dsub_lift_comp_shift]
      rwa [DSub.comp_assoc, dsub_single_dshift_wk1, ← DSub.comp_assoc] at hBody
    · rw [CubPer.res_rel, dsubExt_shift]; exact hEnd0
    · rw [CubPer.res_rel, dsubExt_shift]; exact hEnd1
  · -- Constancy under `(r = r') ∧ φ1`
    intro m τ s ⟨hrrτ, hφτ⟩
    have hEqSub : DSub.comp τ (DSub.comp (DSub.single r) σ) = DSub.comp τ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrτ]
    have hConst := hconst τ s hφτ
    rw [hEqSub] at hConst
    have hBodySub : (body1.dsubst (DSub.lift τ)).dsubst1 s =
        .com ((A1.dsubst DSub.wk1).dsubst (DSub.lift (dsubExt τ s)))
          (r.subst τ) (r'.subst τ)
          (φj.dsubst (dsubExt τ s))
          (tube1.dsubst (DSub.lift (dsubExt τ s)))
          (.papp (p1.dsubst τ) s) := by
      have hExt : DSub.comp (DSub.single s) (DSub.lift τ) = dsubExt τ s := by
        rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
      rw [Tm.dsubst1, Tm.dsubst_comp, hExt]
      simp only [body1, Tm.dsubst, dim_dshift_dsubExt, Tm.dshift, Tm.dsubst_comp,
        dsub_dsubExt_comp_shift, Dim.subst_var]
      rfl
    have hComRefl : RA.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((body1.dsubst (DSub.lift τ)).dsubst1 s) (.papp (p1.dsubst τ) s) := by
      rw [hBodySub]
      exact com_refl_eq hAv hrrτ (hAv.refl_left hConst)
    have hBeta := papp_plam_eq hAv (ψ := DSub.comp τ (DSub.comp (DSub.single r') σ))
      (t := body1.dsubst (DSub.lift τ)) (r := s) (hAv.refl_left hComRefl)
    exact hAv.trans hBeta (hAv.trans hComRefl hConst)

/-- `coeId A u0 u1 r r' (idIn φ p) ~ coeIdIdInReduct A u0 u1 r r' φ p`. -/
theorem coeId_idIn_eq {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    {a0 a1 : Tm d 0} {σ : DSub (k + 1) d}
    {A : Ty (k + 1) 0} {u0 u1 : Tm (k + 1) 0}
    (hA : SemTyAt S l A (A10.dsubst σ) (RA.res σ))
    (hu0 : RA.rel σ u0 (a0.dsubst σ))
    (hu1 : RA.rel σ u1 (a1.dsubst σ))
    (r r' : Dim k) (φ : Cof k) (p : Tm k 0)
    (hp : (PathPPer RA.dshift a0 a1).rel (DSub.comp (DSub.single r) σ) p p)
    (hconst : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ →
      RA.rel (DSub.comp τ (DSub.comp (DSub.single r) σ)) (.papp (p.dsubst τ) s)
        (a0.dsubst (DSub.comp τ (DSub.comp (DSub.single r) σ)))) :
    IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ)
      (.coeId A u0 u1 r r' (.idIn φ p))
      (coeIdIdInReduct A u0 u1 r r' φ p) := by
  have hAv := semTyAt_valid hA0
  have hA2 : SemTyAt S l A (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA (semTyAt_dsubst σ hA0)
  have hRhs := coeIdIdInReduct_ok hA0 hKA0 hA hA2 hu0 hu0 hu1 hu1 r r' φ φ p p
    (fun _ => Iff.rfl) hp hconst
  refine .coh_exp hRhs fun {m} ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
    refine .mk (.single (.coeId_refl _ _ _ _ _ _ hrrρ)) .refl ?_ (hRhs.res hAv ρ)
    rw [coeIdIdInReduct_dsubst]
    simp only [Tm.dsubst, coeIdIdInReduct]
    have hPv : PerValid S (PathPPer RA.dshift a0 a1) := perValid_pathP (hAv.res_valid DSub.shift)
    refine .idIn
      (fun τ => by
        simp only [CofSat, Dim.subst_comp]
        have hrrτ : (r.subst ρ).subst τ = (r'.subst ρ).subst τ := congrArg (Dim.subst τ) hrrρ
        exact ⟨fun h => ⟨by simpa only [Dim.subst_comp] using hrrτ, h⟩, fun ⟨_, h⟩ => h⟩)
      ?_ ?_
    · -- PathP equality between `p[ρ]` and `plam (com ...)` when `r[ρ] = r'[ρ]`
      refine ⟨fun {q} τ s => ?_, ?_, ?_⟩
      · have hEqSubτ : DSub.comp (DSub.comp τ ρ) (DSub.comp (DSub.single r) σ) =
            DSub.comp (DSub.comp τ ρ) (DSub.comp (DSub.single r') σ) := by
          rw [← DSub.comp_assoc, ← DSub.comp_assoc, hEqSub]
        have hpq : RA.rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
            (.papp ((p.dsubst ρ).dsubst τ) s) (.papp ((p.dsubst ρ).dsubst τ) s) := by
          have h0 := hp.1 (DSub.comp τ ρ) s
          rw [CubPer.dshift, CubPer.res_rel, dsubExt_shift, hEqSubτ, ← DSub.comp_assoc, ← Tm.dsubst_comp] at h0
          exact h0
        have hrrτ : (r.subst ρ).subst τ = (r'.subst ρ).subst τ := congrArg (Dim.subst τ) hrrρ
        let bodyρ : Tm (m + 1) 0 :=
          .com ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (r.subst ρ).dshift (r'.subst ρ).dshift
            (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
            (Tm.split (.ceq (.var 1) .zero) ((u0.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
                      (.ceq (.var 1) .one) ((u1.dsubst (DSub.lift ρ)).dsubst DSub.wk1))
            (.papp (p.dsubst ρ).dshift (.var 0))
        have hBodySub : (bodyρ.dsubst (DSub.lift τ)).dsubst1 s =
            .com (((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1).dsubst (DSub.lift (dsubExt τ s)))
              ((r.subst ρ).subst τ) ((r'.subst ρ).subst τ)
              ((.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one) : Cof (m + 1)).dsubst (dsubExt τ s))
              ((Tm.split (.ceq (.var 1) .zero) ((u0.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
                         (.ceq (.var 1) .one) ((u1.dsubst (DSub.lift ρ)).dsubst DSub.wk1)).dsubst (DSub.lift (dsubExt τ s)))
              (.papp ((p.dsubst ρ).dsubst τ) s) := by
          have hExt : DSub.comp (DSub.single s) (DSub.lift τ) = dsubExt τ s := by
            rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
          rw [Tm.dsubst1, Tm.dsubst_comp, hExt]
          simp only [bodyρ, Tm.dsubst, dim_dshift_dsubExt, Tm.dshift, Tm.dsubst_comp,
            DSub.comp_assoc, dsub_dsubExt_comp_shift, Dim.subst_var]
          rfl
        have hComRefl : RA.rel (DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
            ((bodyρ.dsubst (DSub.lift τ)).dsubst1 s) (.papp ((p.dsubst ρ).dsubst τ) s) := by
          rw [hBodySub]
          exact com_refl_eq hAv hrrτ hpq
        have hBeta := papp_plam_eq hAv (ψ := DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single r') σ)))
          (t := bodyρ.dsubst (DSub.lift τ)) (r := s) (hAv.refl_left hComRefl)
        rw [CubPer.dshift, CubPer.res_rel, dsubExt_shift]
        exact hAv.sym (hAv.trans hBeta hComRefl)
      · rw [← hEqSub]; exact (hPv.res ρ hp).2.1
      · rw [← hEqSub]; exact (hPv.res ρ hp).2.2
    · -- Constancy of `p[ρ]` under `φ[ρ]`
      intro q τ s hτ
      rw [cofSat_dsubst] at hτ
      have h0 := hconst (DSub.comp τ ρ) s hτ
      rw [← DSub.comp_assoc, hEqSub, ← Tm.dsubst_comp] at h0
      exact h0
  · have hs1 : Steps S ((Tm.coeId A u0 u1 r r' (.idIn φ p)).dsubst ρ)
        ((coeIdIdInReduct A u0 u1 r r' φ p).dsubst ρ) := by
      rw [coeIdIdInReduct_dsubst]
      simp only [Tm.dsubst, Ty.dsubst]
      exact .single (.coeId_idIn _ _ _ _ _ _ _ hrrρ)
    exact .mk hs1 .refl (hRhs.res hAv ρ) (hRhs.res hAv ρ)

/-- Helper for pushing `coeId` through `fhcom` on one side once the coerced tube, cap,
    boundary compatibility, and reduct are already known valid. Shared by `coeId_ok` and
    `coeId_fhcom_eq`. -/
private theorem coeId_fhcom_step_left {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {a0 a1 : Tm d 0} {σ : DSub (k + 1) d}
    {A : Ty (k + 1) 0} {u0 u1 : Tm (k + 1) 0} {X : Ty k 0} {x0 x1 : Tm k 0}
    (r r' s s' : Dim k) (φ : Cof k) (t : Tm (k + 1) 0) (c : Tm k 0)
    (hx1 : RA.rel (DSub.comp (DSub.single r) σ) x1 (a1.dsubst (DSub.comp (DSub.single r) σ)))
    (hu1 : RA.rel σ u1 (a1.dsubst σ))
    (ht : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r) σ))
        (t.dsubst (dsubExt τ u)) (t.dsubst (dsubExt τ u)))
    (hc : IdRel S RA a0 a1 (DSub.comp (DSub.single r) σ) c c)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r) σ))
        ((t.dsubst1 s).dsubst τ) (c.dsubst τ))
    (hTubeW : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((Tm.coeId (A.dsubst DSub.wk1) (u0.dsubst DSub.wk1) (u1.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u))
        ((Tm.coeId (A.dsubst DSub.wk1) (u0.dsubst DSub.wk1) (u1.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u)))
    (hCapW : IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ) (.coeId A u0 u1 r r' c) (.coeId A u0 u1 r r' c))
    (hBdW : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (((Tm.coeId (A.dsubst DSub.wk1) (u0.dsubst DSub.wk1) (u1.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst τ)
        ((Tm.coeId A u0 u1 r r' c).dsubst τ))
    (hw : IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ)
      (coeIdFhcomReduct A u0 u1 r r' s s' φ t c) (coeIdFhcomReduct A u0 u1 r r' s s' φ t c)) :
    IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ)
      (.coeId A u0 u1 r r' (.fhcom (.id X x0 x1) s s' φ t c))
      (coeIdFhcomReduct A u0 u1 r r' s s' φ t c) := by
  refine .coh_exp hw fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
    have hx1ρ : RA.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (x1.dsubst ρ)
        (a1.dsubst (DSub.comp ρ (DSub.comp (DSub.single r') σ))) := by
      rw [← hEqSub]; simpa only [Tm.dsubst_comp] using hAv.res ρ hx1
    have hu1ρ : RA.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        ((u1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
        (a1.dsubst (DSub.comp ρ (DSub.comp (DSub.single r') σ))) := by
      have h0 := hAv.res (DSub.comp ρ (DSub.single r')) hu1
      simpa only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using h0
    have hBase : IdRel S RA a0 a1 (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        ((Tm.fhcom (.id X x0 x1) s s' φ t c).dsubst ρ)
        ((coeIdFhcomReduct A u0 u1 r r' s s' φ t c).dsubst ρ) := by
      rw [coeIdFhcomReduct_dsubst]
      simp only [Tm.dsubst, Ty.dsubst, coeIdFhcomReduct]
      refine fhcom_id_ok hAv hx1ρ hu1ρ
        (fun _ => Iff.rfl)
        (fun τ u hτ => by
          rw [cofSat_dsubst] at hτ
          have hSubR : (Tm.coeId ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              ((u0.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((u1.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              (r.subst ρ).dshift (r'.subst ρ).dshift (t.dsubst (DSub.lift ρ))).dsubst (dsubExt τ u) =
              .coeId (A.dsubst (DSub.lift (DSub.comp τ ρ)))
                (u0.dsubst (DSub.lift (DSub.comp τ ρ))) (u1.dsubst (DSub.lift (DSub.comp τ ρ)))
                (r.subst (DSub.comp τ ρ)) (r'.subst (DSub.comp τ ρ))
                (t.dsubst (dsubExt (DSub.comp τ ρ) u)) := by
            simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Dim.dshift, Dim.subst_comp, Tm.dsubst_comp,
              dsubExt_comp_lift]
            rw [DSub.comp_assoc, dsub_lift_dsubExt_wk1, DSub.lift_comp,
              DSub.comp_assoc, dsub_dsubExt_comp_shift]
          rw [hSubR, Tm.dsubst_comp, dsubExt_comp_lift]
          have hEqR : r.subst (DSub.comp τ ρ) = r'.subst (DSub.comp τ ρ) := by
            rw [← Dim.subst_comp, ← Dim.subst_comp, hrrρ]
          have htu : IdRel S RA a0 a1 (DSub.comp (DSub.comp τ ρ) (DSub.comp (DSub.single r) σ))
              (t.dsubst (dsubExt (DSub.comp τ ρ) u)) (t.dsubst (dsubExt (DSub.comp τ ρ) u)) :=
            ht (DSub.comp τ ρ) u hτ
          have hRefl := coeId_refl_eq hAv
            (σ := DSub.comp (DSub.lift (DSub.comp τ ρ)) σ)
            (A := A.dsubst (DSub.lift (DSub.comp τ ρ)))
            (u0 := u0.dsubst (DSub.lift (DSub.comp τ ρ)))
            (u1 := u1.dsubst (DSub.lift (DSub.comp τ ρ))) hEqR
            (by rw [← dsub_comp_single_lift_eq]; exact htu)
          rw [← dsub_comp_single_lift_eq, ← DSub.comp_assoc] at hRefl
          exact hRefl.sym)
        (by
          have hc' : IdRel S RA a0 a1 (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (c.dsubst ρ) (c.dsubst ρ) := by
            rw [← hEqSub]; exact hc.res hAv ρ
          simpa only [Tm.dsubst, Ty.dsubst] using (coeId_refl_res hAv ρ (A := A) (u0 := u0) (u1 := u1) hrrρ hc').sym)
        (fun τ hτ => by
          rw [cofSat_dsubst] at hτ
          have h0 := hbd (DSub.comp τ ρ) hτ
          rw [← DSub.comp_assoc, hEqSub, Tm.dsubst1, Tm.dsubst_comp] at h0
          rw [Tm.dsubst1_dsubst, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, Tm.dsubst_comp]
          exact h0)
    exact .mk (.single (.coeId_refl _ _ _ _ _ _ hrrρ)) .refl hBase (hw.res hAv ρ)
  · by_cases hssρ : s.subst ρ = s'.subst ρ
    · have hs1 : Steps S ((Tm.coeId A u0 u1 r r' (.fhcom (.id X x0 x1) s s' φ t c)).dsubst ρ)
          ((Tm.coeId A u0 u1 r r' c).dsubst ρ) := by
        simp only [Tm.dsubst, Ty.dsubst]
        exact .single (.coeId_step hrrρ (.fhcom_id_refl _ _ _ _ _ _ _ _ hssρ))
      have hRhsEq : IdRel S RA a0 a1 (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          ((Tm.coeId A u0 u1 r r' c).dsubst ρ) ((coeIdFhcomReduct A u0 u1 r r' s s' φ t c).dsubst ρ) := by
        rw [coeIdFhcomReduct_dsubst]
        exact (fhcom_id_refl_eq hAv hssρ (hCapW.res hAv ρ)).sym
      exact .mk hs1 .refl hRhsEq (hw.res hAv ρ)
    · cases hcφ : cofEvalId (φ.dsubst ρ) with
      | true =>
        have hsatρ : CofSat ρ φ := (cofEvalId_dsubst_iff ρ φ).mp hcφ
        have hs1 : Steps S ((Tm.coeId A u0 u1 r r' (.fhcom (.id X x0 x1) s s' φ t c)).dsubst ρ)
            (.coeId (A.dsubst (DSub.lift ρ)) (u0.dsubst (DSub.lift ρ)) (u1.dsubst (DSub.lift ρ))
              (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ)) := by
          simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
          exact .single (.coeId_step hrrρ (.fhcom_id_face _ _ _ _ _ _ _ _ hssρ hcφ))
        have hFaceEq :
            ((Tm.coeId ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              ((u0.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((u1.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              (r.subst ρ).dshift (r'.subst ρ).dshift (t.dsubst (DSub.lift ρ))).dsubst1 (s'.subst ρ)) =
            .coeId (A.dsubst (DSub.lift ρ)) (u0.dsubst (DSub.lift ρ)) (u1.dsubst (DSub.lift ρ))
              (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ) := by
          simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, dsub_lift_single_comp_wk1,
            Dim.dshift, Dim.subst_comp, dsub_single_comp_shift_comp, dsub_single_comp_lift]
        have hVal : IdRel S RA a0 a1 (DSub.comp ρ (DSub.comp (DSub.single r') σ))
            (.coeId (A.dsubst (DSub.lift ρ)) (u0.dsubst (DSub.lift ρ)) (u1.dsubst (DSub.lift ρ))
              (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ))
            (.coeId (A.dsubst (DSub.lift ρ)) (u0.dsubst (DSub.lift ρ)) (u1.dsubst (DSub.lift ρ))
              (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ)) := by
          have h0 := hTubeW ρ (s'.subst ρ) hsatρ
          simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, dsub_lift_dsubExt_wk1, dim_dshift_dsubExt] at h0
          rw [← dsub_comp_single, ← Tm.dsubst_comp, ← Tm.dsubst1] at h0
          exact h0
        have hRhsEq : IdRel S RA a0 a1 (DSub.comp ρ (DSub.comp (DSub.single r') σ))
            (.coeId (A.dsubst (DSub.lift ρ)) (u0.dsubst (DSub.lift ρ)) (u1.dsubst (DSub.lift ρ))
              (r.subst ρ) (r'.subst ρ) ((t.dsubst1 s').dsubst ρ))
            ((coeIdFhcomReduct A u0 u1 r r' s s' φ t c).dsubst ρ) := by
          rw [coeIdFhcomReduct_dsubst]
          simp only [coeIdFhcomReduct]
          have hFh := fhcom_id_face_eq hAv
            (A := (A.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (x0 := (u0.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (x1 := (u1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (r := s.subst ρ) (r' := s'.subst ρ) (φ := φ.dsubst ρ)
            (t := .coeId ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              ((u0.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((u1.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              (r.subst ρ).dshift (r'.subst ρ).dshift (t.dsubst (DSub.lift ρ)))
            (b := .coeId (A.dsubst (DSub.lift ρ)) (u0.dsubst (DSub.lift ρ)) (u1.dsubst (DSub.lift ρ))
              (r.subst ρ) (r'.subst ρ) (c.dsubst ρ))
            ((cofSat_dsubst DSub.id ρ φ).mpr (by rwa [DSub.id_comp]))
            (by rw [hFaceEq]; exact hVal)
            (fun η hssη => by
              have hsatη := cofSat_mono η ρ φ hsatρ
              have h0 := hBdW (DSub.comp η ρ) hsatη
              have hss' : s.subst (DSub.comp η ρ) = s'.subst (DSub.comp η ρ) := by
                simpa only [Dim.subst_comp] using hssη
              have hEqT : (((Tm.coeId (A.dsubst DSub.wk1) (u0.dsubst DSub.wk1) (u1.dsubst DSub.wk1)
                    r.dshift r'.dshift t).dsubst1 s).dsubst (DSub.comp η ρ)) =
                  (((Tm.coeId ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
                    ((u0.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((u1.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
                    (r.subst ρ).dshift (r'.subst ρ).dshift
                    (t.dsubst (DSub.lift ρ))).dsubst1 (s'.subst ρ)).dsubst η) := by
                rw [hFaceEq]
                simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
                  DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id, DSub.lift_comp]
                congr 1
                rw [DSub.comp_assoc, dsub_comp_single, hss', ← dsub_comp_single, ← DSub.comp_assoc]
              have hEqC : ((Tm.coeId A u0 u1 r r' c).dsubst (DSub.comp η ρ)) =
                  ((Tm.coeId (A.dsubst (DSub.lift ρ)) (u0.dsubst (DSub.lift ρ)) (u1.dsubst (DSub.lift ρ))
                    (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)).dsubst η) := by
                simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Tm.dsubst_comp]
              rw [hEqT, hEqC, ← DSub.comp_assoc] at h0
              exact h0.sym)
          rw [hFaceEq] at hFh
          exact hFh.sym
        exact .mk hs1 .refl hRhsEq (hw.res hAv ρ)
      | false =>
        have hs1 : Steps S ((Tm.coeId A u0 u1 r r' (.fhcom (.id X x0 x1) s s' φ t c)).dsubst ρ)
            ((coeIdFhcomReduct A u0 u1 r r' s s' φ t c).dsubst ρ) := by
          rw [coeIdFhcomReduct_dsubst]
          simp only [Tm.dsubst, Ty.dsubst]
          exact .single (.coeId_fhcom _ _ _ _ _ _ _ _ _ _ _ _ _ hrrρ hssρ hcφ)
        exact .mk hs1 .refl (hw.res hAv ρ) (hw.res hAv ρ)

/-- Main `coeId` congruence & soundness theorem, proved by induction on `IdRel`. -/
theorem coeId_ok {S : Sig} {l d : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    {a0 a1 : Tm d 0}
    {k : Nat} {σ : DSub (k + 1) d}
    {A1 A2 : Ty (k + 1) 0} {u01 u11 u02 u12 : Tm (k + 1) 0}
    (hA1 : SemTyAt S l A1 (A10.dsubst σ) (RA.res σ))
    (hA2 : SemTyAt S l A2 (A20.dsubst σ) (RA.res σ))
    (hu01 : RA.rel σ u01 (a0.dsubst σ)) (hu02 : RA.rel σ u02 (a0.dsubst σ))
    (hu11 : RA.rel σ u11 (a1.dsubst σ)) (hu12 : RA.rel σ u12 (a1.dsubst σ))
    (r r' : Dim k) {b1 b2 : Tm k 0}
    (hb : IdRel S RA a0 a1 (DSub.comp (DSub.single r) σ) b1 b2) :
    IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ)
      (.coeId A1 u01 u11 r r' b1) (.coeId A2 u02 u12 r r' b2) := by
  have hAv := semTyAt_valid hA0
  have hPv : PerValid S (PathPPer RA.dshift a0 a1) := perValid_pathP (hAv.res_valid DSub.shift)
  have hGen : ∀ {m : Nat} {ψ : DSub m d} {v1 v2 : Tm m 0},
      IdRel S RA a0 a1 ψ v1 v2 →
      ∀ (σ : DSub (m + 1) d) (r r' : Dim m)
        (A1 A2 : Ty (m + 1) 0) (u01 u11 u02 u12 : Tm (m + 1) 0),
        ψ = DSub.comp (DSub.single r) σ →
        SemTyAt S l A1 (A10.dsubst σ) (RA.res σ) →
        SemTyAt S l A2 (A20.dsubst σ) (RA.res σ) →
        RA.rel σ u01 (a0.dsubst σ) → RA.rel σ u02 (a0.dsubst σ) →
        RA.rel σ u11 (a1.dsubst σ) → RA.rel σ u12 (a1.dsubst σ) →
        IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ)
          (.coeId A1 u01 u11 r r' v1) (.coeId A2 u02 u12 r r' v2) := by
    intro m ψ v1 v2 hv
    refine IdRel.ind
      (fun {m} ψ v1 v2 =>
        ∀ (σ : DSub (m + 1) d) (r r' : Dim m)
          (A1 A2 : Ty (m + 1) 0) (u01 u11 u02 u12 : Tm (m + 1) 0),
          ψ = DSub.comp (DSub.single r) σ →
          SemTyAt S l A1 (A10.dsubst σ) (RA.res σ) →
          SemTyAt S l A2 (A20.dsubst σ) (RA.res σ) →
          RA.rel σ u01 (a0.dsubst σ) → RA.rel σ u02 (a0.dsubst σ) →
          RA.rel σ u11 (a1.dsubst σ) → RA.rel σ u12 (a1.dsubst σ) →
          IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ)
            (.coeId A1 u01 u11 r r' v1) (.coeId A2 u02 u12 r r' v2))
      ?_ ?_ ?_ ?_ ?_ hv
    · -- idIn
      intro _ _ φ1 φ2 p1 p2 hφ hp hconst σ r r' A1 A2 u01 u11 u02 u12 hψ hA1 hA2 hu01 hu02 hu11 hu12
      subst hψ
      have hconst2 : ∀ {p : Nat} (τ : DSub p _) (s : Dim p), CofSat τ φ2 →
          RA.rel (DSub.comp τ (DSub.comp (DSub.single r) σ)) (.papp (p2.dsubst τ) s)
            (a0.dsubst (DSub.comp τ (DSub.comp (DSub.single r) σ))) := by
        intro p τ s hτ
        have hτ1 := (hφ τ).mpr hτ
        have hp12 := hp.1 τ s
        rw [CubPer.dshift, CubPer.res_rel, dsubExt_shift] at hp12
        exact hAv.trans (hAv.sym hp12) (hconst τ s hτ1)
      have hMid := coeIdIdInReduct_ok hA0 hKA0 hA1 hA2 hu01 hu02 hu11 hu12 r r' φ1 φ2 p1 p2 hφ hp hconst
      have hL := coeId_idIn_eq hA0 hKA0 hA1 hu01 hu11 r r' φ1 p1 (hPv.refl_left hp) hconst
      have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) :=
        semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      have hR := coeId_idIn_eq hA0 hKA0 hA2_1 hu02 hu12 r r' φ2 p2 (hPv.refl_right hp) hconst2
      exact hL.trans (hMid.trans hR.sym)
    · -- fhcom
      intro m ψ X1 X2 x01 x11 x02 x12 s s' φ1 φ2 t1 t2 c1 c2 _ _ hx11 hx12 hφ ht hc ihc hbd1 hbd2
        σ r r' A1 A2 u01 u11 u02 u12 hψ hA1 hA2 hu01 hu02 hu11 hu12
      subst hψ
      have hTubeW : ∀ {p : Nat} (τ : DSub p m) (u : Dim p), CofSat τ φ1 →
          IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
            ((Tm.coeId (A1.dsubst DSub.wk1) (u01.dsubst DSub.wk1) (u11.dsubst DSub.wk1) r.dshift r'.dshift t1).dsubst (dsubExt τ u))
            ((Tm.coeId (A2.dsubst DSub.wk1) (u02.dsubst DSub.wk1) (u12.dsubst DSub.wk1) r.dshift r'.dshift t2).dsubst (dsubExt τ u)) := by
        intro p τ u hτ
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, dsub_lift_dsubExt_wk1, dim_dshift_dsubExt]
        rw [dsub_comp_single_lift_eq]
        exact (ht τ u hτ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (u01.dsubst (DSub.lift τ)) (u11.dsubst (DSub.lift τ))
          (u02.dsubst (DSub.lift τ)) (u12.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu01)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu02)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu11)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu12)
      have hCapW : IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ)
          (.coeId A1 u01 u11 r r' c1) (.coeId A2 u02 u12 r r' c2) :=
        ihc σ r r' A1 A2 u01 u11 u02 u12 rfl hA1 hA2 hu01 hu02 hu11 hu12
      have hBdW1 : ∀ {p : Nat} (τ : DSub p m), CofSat τ φ1 →
          IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (((Tm.coeId (A1.dsubst DSub.wk1) (u01.dsubst DSub.wk1) (u11.dsubst DSub.wk1) r.dshift r'.dshift t1).dsubst1 s).dsubst τ)
            ((Tm.coeId A1 u01 u11 r r' c1).dsubst τ) := by
        intro p τ hτ
        have hL : ((Tm.coeId (A1.dsubst DSub.wk1) (u01.dsubst DSub.wk1) (u11.dsubst DSub.wk1) r.dshift r'.dshift t1).dsubst1 s).dsubst τ =
            .coeId (A1.dsubst (DSub.lift τ)) (u01.dsubst (DSub.lift τ)) (u11.dsubst (DSub.lift τ))
              (r.subst τ) (r'.subst τ) ((t1.dsubst1 s).dsubst τ) := by
          simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
            DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
        rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        have hA1_2 : SemTyAt S l A1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
        exact (hbd1 τ hτ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A1.dsubst (DSub.lift τ))
          (u01.dsubst (DSub.lift τ)) (u11.dsubst (DSub.lift τ))
          (u01.dsubst (DSub.lift τ)) (u11.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1_2)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu01)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu01)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu11)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu11)
      have hBdW2 : ∀ {p : Nat} (τ : DSub p m), CofSat τ φ2 →
          IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (((Tm.coeId (A2.dsubst DSub.wk1) (u02.dsubst DSub.wk1) (u12.dsubst DSub.wk1) r.dshift r'.dshift t2).dsubst1 s).dsubst τ)
            ((Tm.coeId A2 u02 u12 r r' c2).dsubst τ) := by
        intro p τ hτ
        have hτ1 := (hφ τ).mpr hτ
        have hL : ((Tm.coeId (A2.dsubst DSub.wk1) (u02.dsubst DSub.wk1) (u12.dsubst DSub.wk1) r.dshift r'.dshift t2).dsubst1 s).dsubst τ =
            .coeId (A2.dsubst (DSub.lift τ)) (u02.dsubst (DSub.lift τ)) (u12.dsubst (DSub.lift τ))
              (r.subst τ) (r'.subst τ) ((t2.dsubst1 s).dsubst τ) := by
          simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
            DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
        rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
        exact (hbd2 τ hτ1).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A2.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (u02.dsubst (DSub.lift τ)) (u12.dsubst (DSub.lift τ))
          (u02.dsubst (DSub.lift τ)) (u12.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu02)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu02)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu12)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu12)
      have hu11r' : RA.rel (DSub.comp (DSub.single r') σ) (u11.dsubst1 r') (a1.dsubst (DSub.comp (DSub.single r') σ)) := by
        simpa only [Tm.dsubst1, Tm.dsubst_comp] using hAv.res (DSub.single r') hu11
      have hu12r' : RA.rel (DSub.comp (DSub.single r') σ) (u12.dsubst1 r') (a1.dsubst (DSub.comp (DSub.single r') σ)) := by
        simpa only [Tm.dsubst1, Tm.dsubst_comp] using hAv.res (DSub.single r') hu12
      have hw : IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ)
          (coeIdFhcomReduct A1 u01 u11 r r' s s' φ1 t1 c1)
          (coeIdFhcomReduct A2 u02 u12 r r' s s' φ2 t2 c2) :=
        fhcom_id_ok hAv hu11r' hu12r' hφ hTubeW hCapW hBdW1
      have hL := coeId_fhcom_step_left hAv (X := X1) (x0 := x01) (x1 := x11) r r' s s' φ1 t1 c1 hx11 hu11
        (fun τ u hτ => (ht τ u hτ).1.refl_left) hc.refl_left (fun τ hτ => (hbd1 τ hτ).1)
        (fun τ u hτ => (hTubeW τ u hτ).refl_left) hCapW.refl_left hBdW1 hw.refl_left
      have hR := coeId_fhcom_step_left hAv (X := X2) (x0 := x02) (x1 := x12) r r' s s' φ2 t2 c2 hx12 hu12
        (fun τ u hτ => (ht τ u ((hφ τ).mpr hτ)).1.refl_right) hc.refl_right
        (fun τ hτ => (hbd2 τ ((hφ τ).mpr hτ)).1)
        (fun τ u hτ => (hTubeW τ u ((hφ τ).mpr hτ)).refl_right) hCapW.refl_right hBdW2 hw.refl_right
      exact hL.trans (hw.trans hR.sym)
    · -- coh_exp
      intro m ψ v1 v2 v1' v2' hv' ih' hexp σ r r' A1 A2 u01 u11 u02 u12 hψ hA1 hA2 hu01 hu02 hu11 hu12
      subst hψ
      have hTarget := ih' σ r r' A1 A2 u01 u11 u02 u12 rfl hA1 hA2 hu01 hu02 hu11 hu12
      refine .coh_exp hTarget fun ρ => ?_
      obtain ⟨w1, w2, hs1, hs2, hw1, ihw1, hw2, ihw2⟩ := hexp ρ
      by_cases hrrρ : r.subst ρ = r'.subst ρ
      · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
          rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
        have hRefl1 := coeId_refl_res hAv ρ (A := A1) (u0 := u01) (u1 := u11) hrrρ
          (by rw [← hEqSub]; exact (hv'.res hAv ρ).refl_left)
        have hRefl2 := coeId_refl_res hAv ρ (A := A2) (u0 := u02) (u1 := u12) hrrρ
          (by rw [← hEqSub]; exact (hv'.res hAv ρ).refl_right)
        rw [hEqSub] at hw1 hw2
        exact .mk ((Steps.single (.coeId_refl _ _ _ _ _ _ hrrρ)).trans hs1)
          ((Steps.single (.coeId_refl _ _ _ _ _ _ hrrρ)).trans hs2)
          (hw1.trans hRefl1.sym) (hw2.trans hRefl2.sym)
      · have hA1_2 : SemTyAt S l A1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
        have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
        have h1 := ihw1 (DSub.comp (DSub.lift ρ) σ) (r.subst ρ) (r'.subst ρ)
          (A1.dsubst (DSub.lift ρ)) (A1.dsubst (DSub.lift ρ))
          (u01.dsubst (DSub.lift ρ)) (u11.dsubst (DSub.lift ρ))
          (u01.dsubst (DSub.lift ρ)) (u11.dsubst (DSub.lift ρ))
          (dsub_comp_single_lift_eq ρ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA1_2)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift ρ) hu01)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift ρ) hu01)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift ρ) hu11)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift ρ) hu11)
        have h2 := ihw2 (DSub.comp (DSub.lift ρ) σ) (r.subst ρ) (r'.subst ρ)
          (A2.dsubst (DSub.lift ρ)) (A2.dsubst (DSub.lift ρ))
          (u02.dsubst (DSub.lift ρ)) (u12.dsubst (DSub.lift ρ))
          (u02.dsubst (DSub.lift ρ)) (u12.dsubst (DSub.lift ρ))
          (dsub_comp_single_lift_eq ρ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA2)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift ρ) hu02)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift ρ) hu02)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift ρ) hu12)
          (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift ρ) hu12)
        rw [← dsub_comp_single_lift_eq] at h1 h2
        exact .mk (steps_coeId hrrρ hs1) (steps_coeId hrrρ hs2) h1 h2
    · -- sym
      intro _ _ _ _ _ ih σ r r' A1 A2 u01 u11 u02 u12 hψ hA1 hA2 hu01 hu02 hu11 hu12
      have hA1_2 : SemTyAt S l A1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
      have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      exact (ih σ r r' A2 A1 u02 u12 u01 u11 hψ hA2_1 hA1_2 hu02 hu01 hu12 hu11).sym
    · -- trans
      intro _ _ _ _ _ _ _ ih1 ih2 σ r r' A1 A2 u01 u11 u02 u12 hψ hA1 hA2 hu01 hu02 hu11 hu12
      have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      exact (ih1 σ r r' A1 A2 u01 u11 u02 u12 hψ hA1 hA2 hu01 hu02 hu11 hu12).trans
        (ih2 σ r r' A2 A2 u02 u12 u02 u12 hψ hA2_1 hA2 hu02 hu02 hu12 hu12)
  exact hGen hb σ r r' A1 A2 u01 u11 u02 u12 rfl hA1 hA2 hu01 hu02 hu11 hu12

theorem coeId_fhcom_eq {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    {a0 a1 : Tm d 0} {σ : DSub (k + 1) d}
    {A : Ty (k + 1) 0} {u0 u1 : Tm (k + 1) 0} {X : Ty k 0} {x0 x1 : Tm k 0}
    (hA : SemTyAt S l A (A10.dsubst σ) (RA.res σ))
    (hu0 : RA.rel σ u0 (a0.dsubst σ))
    (hu1 : RA.rel σ u1 (a1.dsubst σ))
    (r r' s s' : Dim k) (φ : Cof k) (t : Tm (k + 1) 0) (c : Tm k 0)
    (hx1 : RA.rel (DSub.comp (DSub.single r) σ) x1 (a1.dsubst (DSub.comp (DSub.single r) σ)))
    (ht : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r) σ))
        (t.dsubst (dsubExt τ u)) (t.dsubst (dsubExt τ u)))
    (hc : IdRel S RA a0 a1 (DSub.comp (DSub.single r) σ) c c)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r) σ))
        ((t.dsubst1 s).dsubst τ) (c.dsubst τ)) :
    IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ)
      (.coeId A u0 u1 r r' (.fhcom (.id X x0 x1) s s' φ t c))
      (coeIdFhcomReduct A u0 u1 r r' s s' φ t c) := by
  have hAv := semTyAt_valid hA0
  have hA2 : SemTyAt S l A (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA (semTyAt_dsubst σ hA0)
  have hTubeW : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((Tm.coeId (A.dsubst DSub.wk1) (u0.dsubst DSub.wk1) (u1.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u))
        ((Tm.coeId (A.dsubst DSub.wk1) (u0.dsubst DSub.wk1) (u1.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u)) := by
    intro m τ u hτ
    simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, dsub_lift_dsubExt_wk1, dim_dshift_dsubExt]
    rw [dsub_comp_single_lift_eq]
    exact coeId_ok hA0 hKA0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu0)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu0)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu1)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu1)
      (r.subst τ) (r'.subst τ) (by rw [← dsub_comp_single_lift_eq]; exact ht τ u hτ)
  have hCapW : IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ) (.coeId A u0 u1 r r' c) (.coeId A u0 u1 r r' c) :=
    coeId_ok hA0 hKA0 hA hA2 hu0 hu0 hu1 hu1 r r' hc
  have hBdW : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (((Tm.coeId (A.dsubst DSub.wk1) (u0.dsubst DSub.wk1) (u1.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst τ)
        ((Tm.coeId A u0 u1 r r' c).dsubst τ) := by
    intro m τ hτ
    have hL : ((Tm.coeId (A.dsubst DSub.wk1) (u0.dsubst DSub.wk1) (u1.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst τ =
        .coeId (A.dsubst (DSub.lift τ)) (u0.dsubst (DSub.lift τ)) (u1.dsubst (DSub.lift τ))
          (r.subst τ) (r'.subst τ) ((t.dsubst1 s).dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
        DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
    rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
    exact coeId_ok hA0 hKA0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu0)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu0)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu1)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu1)
      (r.subst τ) (r'.subst τ) (by rw [← dsub_comp_single_lift_eq]; exact hbd τ hτ)
  have hu1r' : RA.rel (DSub.comp (DSub.single r') σ) (u1.dsubst1 r') (a1.dsubst (DSub.comp (DSub.single r') σ)) := by
    simpa only [Tm.dsubst1, Tm.dsubst_comp] using hAv.res (DSub.single r') hu1
  have hw := fhcom_id_ok hAv hu1r' hu1r'
    (A1 := A.dsubst1 r') (x01 := u0.dsubst1 r') (x11 := u1.dsubst1 r')
    (A2 := A.dsubst1 r') (x02 := u0.dsubst1 r') (x12 := u1.dsubst1 r')
    (r := s) (r' := s') (fun _ => Iff.rfl) hTubeW hCapW hBdW
  exact coeId_fhcom_step_left hAv r r' s s' φ t c hx1 hu1 ht hc hbd hTubeW hCapW hBdW hw

/-! ## 4. Kan Composition (`comIdReduct_ok` & `kanTy_id`) -/

/-- Semantic congruence of `comIdReduct` for any pair of semantically equal element-type and endpoint lines. -/
theorem comIdReduct_ok {S : Sig} {l d : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    {a0 a1 : Tm d 0} {k : Nat} {σ : DSub (k + 1) d}
    {P1 P2 : Ty (k + 1) 0} {u01 u11 u02 u12 : Tm (k + 1) 0}
    (hP1 : SemTyAt S l P1 (A10.dsubst σ) (RA.res σ))
    (hP2 : SemTyAt S l P2 (A20.dsubst σ) (RA.res σ))
    (hu01 : RA.rel σ u01 (a0.dsubst σ)) (hu02 : RA.rel σ u02 (a0.dsubst σ))
    (hu11 : RA.rel σ u11 (a1.dsubst σ)) (hu12 : RA.rel σ u12 (a1.dsubst σ))
    (r r' : Dim k) (φ1 φ2 : Cof k) (t1 t2 : Tm (k + 1) 0) (b1 b2 : Tm k 0)
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      IdRel S RA a0 a1 (DSub.comp (DSub.lift τ) σ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : IdRel S RA a0 a1 (DSub.comp (DSub.single r) σ) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r) σ)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ)
      (comIdReduct P1 u01 u11 r r' φ1 t1 b1) (comIdReduct P2 u02 u12 r r' φ2 t2 b2) := by
  have hAv := semTyAt_valid hA0
  have hu11r' : RA.rel (DSub.comp (DSub.single r') σ) (u11.dsubst1 r') (a1.dsubst (DSub.comp (DSub.single r') σ)) := by
    simpa only [Tm.dsubst1, Tm.dsubst_comp] using hAv.res (DSub.single r') hu11
  have hu12r' : RA.rel (DSub.comp (DSub.single r') σ) (u12.dsubst1 r') (a1.dsubst (DSub.comp (DSub.single r') σ)) := by
    simpa only [Tm.dsubst1, Tm.dsubst_comp] using hAv.res (DSub.single r') hu12
  refine fhcom_id_ok hAv hu11r' hu12r' hφ ?_ (coeId_ok hA0 hKA0 hP1 hP2 hu01 hu02 hu11 hu12 r r' hb) ?_
  · intro m τ s hτ
    simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, dsub_lift_dsubExt_wk1, Dim.subst_var, dsubExt,
      DSub.comp, dim_dshift_dsubExt]
    rw [dsub_comp_single_lift_eq]
    have ht_s : IdRel S RA a0 a1 (DSub.comp (DSub.single s) (DSub.comp (DSub.lift τ) σ))
        (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) := by
      have h0 := (ht τ hτ).res hAv (DSub.single s)
      have hEq1 : DSub.comp (DSub.single s) (DSub.lift τ) = dsubExt τ s := by
        rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
      rw [Tm.dsubst_comp, Tm.dsubst_comp, hEq1] at h0
      exact h0
    exact coeId_ok hA0 hKA0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP2)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu01)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu02)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu11)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu12)
      s (r'.subst τ) ht_s
  · intro m τ hτ
    have hL : ((Tm.coeId (P1.dsubst DSub.wk1) (u01.dsubst DSub.wk1) (u11.dsubst DSub.wk1)
          (.var 0) r'.dshift t1).dsubst1 r).dsubst τ =
        .coeId (P1.dsubst (DSub.lift τ)) (u01.dsubst (DSub.lift τ)) (u11.dsubst (DSub.lift τ))
          (r.subst τ) (r'.subst τ) ((t1.dsubst1 r).dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
        DSub.comp_id, Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift, Dim.subst_comp,
        DSub.single_shift, Dim.subst_id]
    rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
    have hP1_2 : SemTyAt S l P1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hP1 (semTyAt_dsubst σ hA0)
    exact coeId_ok hA0 hKA0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP1_2)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu01)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu01)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu11)
      (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu11)
      (r.subst τ) (r'.subst τ) (by rw [← dsub_comp_single_lift_eq]; exact hbd τ hτ)

/-- `Id A a0 a1` is `KanTy` given `KanTy` on the element type `A`. -/
theorem kanTy_id {S : Sig} {l d : Nat} {T1 T2 A10 A20 : Ty d 0} {a0 a1 : Tm d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ∃ X1 X2 u0 u1 v0 v1,
      TySteps S (T1.dsubst ψ) (.id X1 u0 u1) ∧ TySteps S (T2.dsubst ψ) (.id X2 v0 v1) ∧
      SemTyAt S l X1 (A10.dsubst ψ) (RA.res ψ) ∧ SemTyAt S l X2 (A20.dsubst ψ) (RA.res ψ) ∧
      (RA.res ψ).rel DSub.id u0 (a0.dsubst ψ) ∧ (RA.res ψ).rel DSub.id v0 (a0.dsubst ψ) ∧
      (RA.res ψ).rel DSub.id u1 (a1.dsubst ψ) ∧ (RA.res ψ).rel DSub.id v1 (a1.dsubst ψ)) :
    KanTy S l T1 T2 (IdPer S RA a0 a1) := by
  have hAv := semTyAt_valid hA0
  have hIv := perValid_id hAv (a0 := a0) (a1 := a1)
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hHead1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), ∃ P1 u01 u11,
      TySteps S (A1.dsubst ψ) (.id P1 u01 u11) ∧
      SemTyAt S l P1 (A10.dsubst (DSub.comp ψ σ)) (RA.res (DSub.comp ψ σ)) ∧
      RA.rel (DSub.comp ψ σ) u01 (a0.dsubst (DSub.comp ψ σ)) ∧
      RA.rel (DSub.comp ψ σ) u11 (a1.dsubst (DSub.comp ψ σ)) := by
    intro m ψ
    obtain ⟨X1, _, x0, x1, _, _, hT1, _, hX1, _, hx0, _, hx1, _⟩ := hBr (DSub.comp ψ σ)
    have hA1ψ : SemTyAt S l (A1.dsubst ψ) (T1.dsubst (DSub.comp ψ σ))
        (IdPer S (RA.res (DSub.comp ψ σ)) (a0.dsubst (DSub.comp ψ σ)) (a1.dsubst (DSub.comp ψ σ))) := by
      simpa only [idPer_res, Ty.dsubst_comp, Tm.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hA1
    obtain ⟨P1, u01, u11, hP1s, hP1X, hu0x, hu1x⟩ := semTyAt_head_id hA1ψ hT1 (semTyAt_refl_left hX1)
    rw [CubPer.res_rel, DSub.id_comp] at hx0 hx1 hu0x hu1x
    exact ⟨P1, u01, u11, hP1s, semTyAt_trans hP1X hX1, hAv.trans hu0x hx0, hAv.trans hu1x hx1⟩
  have hHead2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), ∃ P2 u02 u12,
      TySteps S (A2.dsubst ψ) (.id P2 u02 u12) ∧
      SemTyAt S l P2 (A20.dsubst (DSub.comp ψ σ)) (RA.res (DSub.comp ψ σ)) ∧
      RA.rel (DSub.comp ψ σ) u02 (a0.dsubst (DSub.comp ψ σ)) ∧
      RA.rel (DSub.comp ψ σ) u12 (a1.dsubst (DSub.comp ψ σ)) := by
    intro m ψ
    obtain ⟨_, X2, _, _, y0, y1, _, hT2, _, hX2, _, hy0, _, hy1⟩ := hBr (DSub.comp ψ σ)
    have hA2ψ : SemTyAt S l (A2.dsubst ψ) (T2.dsubst (DSub.comp ψ σ))
        (IdPer S (RA.res (DSub.comp ψ σ)) (a0.dsubst (DSub.comp ψ σ)) (a1.dsubst (DSub.comp ψ σ))) := by
      simpa only [idPer_res, Ty.dsubst_comp, Tm.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hA2
    obtain ⟨P2, u02, u12, hP2s, hP2X, hu0y, hu1y⟩ := semTyAt_head_id hA2ψ hT2 (semTyAt_refl_left hX2)
    rw [CubPer.res_rel, DSub.id_comp] at hy0 hy1 hu0y hu1y
    exact ⟨P2, u02, u12, hP2s, semTyAt_trans hP2X hX2, hAv.trans hu0y hy0, hAv.trans hu1y hy1⟩
  refine com_from_reduct (RA := (IdPer S RA a0 a1).res σ) (hIv.res_valid σ) hφ
    (fun τ hτ => ht τ hτ) hb
    (fun τ hτ => by rw [CubPer.res_rel, ← DSub.comp_assoc]; exact hbd τ hτ) fun hrr hφ0 => ?_
  obtain ⟨P1, u01, u11, _, hP1, hu01, hu11⟩ := hHead1 DSub.id
  obtain ⟨P2, u02, u12, _, hP2, hu02, hu12⟩ := hHead2 DSub.id
  rw [DSub.id_comp] at hP1 hP2 hu01 hu11 hu02 hu12
  let w1 := comIdReduct P1 u01 u11 r r' φ1 t1 b1
  let w2 := comIdReduct P2 u02 u12 r r' φ2 t2 b2
  have hw : IdRel S RA a0 a1 (DSub.comp (DSub.single r') σ) w1 w2 :=
    comIdReduct_ok hA0 hKA0 hP1 hP2 hu01 hu02 hu11 hu12 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hbd2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r) σ)) ((t2.dsubst1 r).dsubst τ) (b2.dsubst τ) := by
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
    have h1 : IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b1.dsubst τ) (w1.dsubst τ) := by
      rw [comIdReduct_dsubst]
      have hRefl := coeId_refl_res hAv τ (A := P1) (u0 := u01) (u1 := u11) hrrτ
        (by rw [← hEqSub]; exact (hb.res hAv τ).refl_left)
      have hFh := fhcom_id_refl_eq hAv
        (A := (P1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (x0 := (u01.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (x1 := (u11.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (φ := φ1.dsubst τ)
        (t := .coeId ((P1.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          ((u01.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((u11.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          (.var 0) (r'.subst τ).dshift (t1.dsubst (DSub.lift τ)))
        hrrτ hRefl.refl_left
      exact (hFh.trans hRefl).sym
    have h2 : IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b2.dsubst τ) (w2.dsubst τ) := by
      rw [comIdReduct_dsubst]
      have hRefl := coeId_refl_res hAv τ (A := P2) (u0 := u02) (u1 := u12) hrrτ
        (by rw [← hEqSub]; exact (hb.res hAv τ).refl_right)
      have hFh := fhcom_id_refl_eq hAv
        (A := (P2.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (x0 := (u02.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (x1 := (u12.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (φ := φ2.dsubst τ)
        (t := .coeId ((P2.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          ((u02.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((u12.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          (.var 0) (r'.subst τ).dshift (t2.dsubst (DSub.lift τ)))
        hrrτ hRefl.refl_left
      exact (hFh.trans hRefl).sym
    rw [CubPer.res_rel, CubPer.res_rel, ← DSub.comp_assoc]
    exact ⟨h1, h2⟩
  · -- CofSat τ φ1
    have hφτ2 := (hφ τ).mp hφτ
    have hFaceSide : ∀ (P : Ty (k + 1) 0) (u0 u1 : Tm (k + 1) 0) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        CofSat τ φ →
        IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
          ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) →
        (∀ {p : Nat} (ρ : DSub p m), (r.subst τ).subst ρ = (r'.subst τ).subst ρ →
          IdRel S RA a0 a1 (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)))
            ((b.dsubst τ).dsubst ρ) (((t.dsubst1 r').dsubst τ).dsubst ρ)) →
        IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
          ((t.dsubst1 r').dsubst τ) ((comIdReduct P u0 u1 r r' φ t b).dsubst τ) := by
      intro P u0 u1 φ t b hφSat htr' hbdSide
      rw [comIdReduct_dsubst]
      have hSubEq :
          ((Tm.coeId ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1)
            ((u0.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((u1.dsubst (DSub.lift τ)).dsubst DSub.wk1)
            (.var 0) (r'.subst τ).dshift (t.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) =
          .coeId (P.dsubst (DSub.lift τ)) (u0.dsubst (DSub.lift τ)) (u1.dsubst (DSub.lift τ))
            (r'.subst τ) (r'.subst τ) ((t.dsubst1 r').dsubst τ) := by
        simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, dsub_lift_single_comp_wk1,
          Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift, Dim.subst_comp,
          dsub_single_comp_shift_comp, dsub_single_comp_lift]
      have hCoeT : IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (.coeId (P.dsubst (DSub.lift τ)) (u0.dsubst (DSub.lift τ)) (u1.dsubst (DSub.lift τ))
            (r'.subst τ) (r'.subst τ) ((t.dsubst1 r').dsubst τ))
          ((t.dsubst1 r').dsubst τ) := by
        have h0 := coeId_refl_eq hAv
          (σ := DSub.comp (DSub.lift τ) σ)
          (A := P.dsubst (DSub.lift τ)) (u0 := u0.dsubst (DSub.lift τ)) (u1 := u1.dsubst (DSub.lift τ)) rfl
          (by rw [← dsub_comp_single_lift_eq]; exact htr')
        rwa [← dsub_comp_single_lift_eq] at h0
      have hFh := fhcom_id_face_eq hAv
        (A := (P.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (x0 := (u0.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (x1 := (u1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := .coeId ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          ((u0.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((u1.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          (.var 0) (r'.subst τ).dshift (t.dsubst (DSub.lift τ)))
        (b := .coeId (P.dsubst (DSub.lift τ)) (u0.dsubst (DSub.lift τ)) (u1.dsubst (DSub.lift τ))
          (r.subst τ) (r'.subst τ) (b.dsubst τ))
        ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
        (by rw [hSubEq]; exact hCoeT.refl_left)
        (fun {p} ρ hrrρ => by
          rw [hSubEq]
          have hbdρ := hbdSide ρ hrrρ
          have hReflB := coeId_refl_res hAv (DSub.comp ρ τ) (A := P) (u0 := u0) (u1 := u1)
            (by simpa only [Dim.subst_comp] using hrrρ)
            (by simpa only [DSub.comp_assoc, Tm.dsubst_comp] using hbdρ.refl_left)
          have hReflB' : IdRel S RA a0 a1 (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)))
              ((Tm.coeId (P.dsubst (DSub.lift τ)) (u0.dsubst (DSub.lift τ)) (u1.dsubst (DSub.lift τ))
                (r.subst τ) (r'.subst τ) (b.dsubst τ)).dsubst ρ)
              ((b.dsubst τ).dsubst ρ) := by
            simpa only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
              Tm.dsubst_comp, DSub.comp_assoc] using hReflB
          exact hReflB'.trans (hbdρ.trans (hCoeT.res hAv ρ).sym))
      rw [hSubEq] at hFh
      exact (hFh.trans hCoeT).sym
    have ht12r' : IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
      have h0 := (ht τ hφτ).res hAv (DSub.single (r'.subst τ))
      have hEq1 : (t1.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (t1.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      have hEq2 : (t2.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (t2.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      rw [hEq1, hEq2, ← dsub_comp_single_lift_eq] at h0
      exact h0
    rw [CubPer.res_rel, CubPer.res_rel, ← DSub.comp_assoc]
    refine ⟨hFaceSide P1 u01 u11 φ1 t1 b1 hφτ ht12r'.refl_left (fun ρ hrrρ => ?_),
            hFaceSide P2 u02 u12 φ2 t2 b2 hφτ2 ht12r'.refl_right (fun ρ hrrρ => ?_)⟩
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
    obtain ⟨P1', u01', u11', hP1's, hP1'eq, hu01', hu11'⟩ := hHead1 (DSub.lift τ)
    obtain ⟨P2', u02', u12', hP2's, hP2'eq, hu02', hu12'⟩ := hHead2 (DSub.lift τ)
    have hs1 : Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
        (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
        (comIdReduct P1' u01' u11' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) :=
      (steps_com_ty hrrτ hf1 hP1's).trans (.single (.com_id _ _ _ _ _ _ _ _ hrrτ hf1))
    have hs2 : Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
        (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
        (comIdReduct P2' u02' u12' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
      (steps_com_ty hrrτ hf2 hP2's).trans (.single (.com_id _ _ _ _ _ _ _ _ hrrτ hf2))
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
    have hEq1 : IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (comIdReduct P1' u01' u11' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
        (w1.dsubst τ) := by
      rw [comIdReduct_dsubst, dsub_comp_single_lift_eq]
      exact comIdReduct_ok hA0 hKA0 hP1'eq hP1τ_2 hu01'
        (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu01)
        hu11' (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu11)
        (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ1.dsubst τ)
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
    have hEq2 : IdRel S RA a0 a1 (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (comIdReduct P2' u02' u12' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
        (w2.dsubst τ) := by
      rw [comIdReduct_dsubst, dsub_comp_single_lift_eq]
      exact comIdReduct_ok hA0 hKA0 hP2'_1 hP2τ hu02'
        (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu02)
        hu12' (by simpa only [Tm.dsubst_comp] using hAv.res (DSub.lift τ) hu12)
        (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (φ2.dsubst τ)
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
