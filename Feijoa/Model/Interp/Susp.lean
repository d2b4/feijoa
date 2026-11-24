import Feijoa.Model.Interp.F3

/-!
# Semantic Interpretation of Suspension HIT (`Susp A`) (`Feijoa.Model.Interp.Susp`)

Proves semantic soundness (`TyEqOk` / `TermOk` / `TmEqOk`) for all `F5` `Susp A` rules:
- Type formation, injectivity, universe code `cSusp`, and `lift_cSusp`
- Constructors `north`, `south`, `merid` and boundary equalities `merid_zero`, `merid_one`
- Coercion `coeSusp` congruence and computation (`refl`, `north`, `south`, `merid`, `fhcom`)
- Kan `com_susp` decomposition
- Eliminator `suspRec` induction (`suspRec_ind_ok`), congruence, and computation
  (`north`, `south`, `merid`, `fhcom`)
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Type Former, Injectivity & Universe Codes (`Susp`, `cSusp`, `lift_cSusp`) -/

theorem tyEqOk_susp {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n}
    (hA : TyEqOk S Φ Γ A A') : TyEqOk S Φ Γ (.susp A) (.susp A') := by
  obtain ⟨lA, hA⟩ := hA
  refine ⟨lA, fun hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  exact ⟨SuspPer S RA, semTyAt_susp hRA⟩

theorem tyEqOk_susp_inj {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A1 A2 : Ty d n}
    (h : TyEqOk S Φ Γ (.susp A1) (.susp A2)) : TyEqOk S Φ Γ A1 A2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨_, hS⟩ := h hΦ hΓ
  obtain ⟨RA, hRA, _⟩ := semTyAt_susp_inj hS
  exact ⟨RA, hRA⟩

theorem tyEqOk_el_cSusp {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n}
    (ha : TermOk S Φ Γ a (.u l)) : TyEqOk S Φ Γ (.el (.cSusp a)) (.susp (.el a)) := by
  refine ⟨l.eval0, fun hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  exact ⟨SuspPer S RA, semTyAt_step_left (semTyAt_susp hRA) fun _ => .el_cSusp _⟩

theorem tmEqOk_cSusp_cong {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm d n} (ha : TmEqOk S Φ Γ a a' (.u l)) :
    TmEqOk S Φ Γ (.cSusp a) (.cSusp a') (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  exact ⟨SuspPer S RA, semTyAt_steps_both (semTyAt_susp hRA)
    (fun _ => TySteps.head (.el_cSusp _) .refl) (fun _ => TySteps.head (.el_cSusp _) .refl)⟩

theorem tmEqOk_lift_cSusp {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} (ha : TermOk S Φ Γ a (.u l)) :
    TmEqOk S Φ Γ (.lift (.cSusp a)) (.cSusp (.lift a)) (.u (.succ l)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  have hRA' := semTyAt_step_right (T2 := .el (.lift ((a.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_succ l.eval0) hRA) fun _ => .el_lift _
  exact ⟨SuspPer S RA, semTyAt_steps_both (semTyAt_susp hRA')
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cSusp _) .refl))
    (fun _ => TySteps.head (.el_cSusp _) .refl)⟩

/-! ## 2. Constructors (`north`, `south`, `merid`) & Endpoints -/

theorem termOk_north {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
    TermOk S Φ Γ .north (.susp A) := by
  intro k ρ σ1 σ2 _ _ l R hR
  obtain ⟨RA, _, rfl⟩ := semTyAt_susp_inj hR
  exact SuspRel.north

theorem termOk_south {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
    TermOk S Φ Γ .south (.susp A) := by
  intro k ρ σ1 σ2 _ _ l R hR
  obtain ⟨RA, _, rfl⟩ := semTyAt_susp_inj hR
  exact SuspRel.south

theorem tmEqOk_merid_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {a a' : Tm d n} {r r' : Dim d}
    (ha : TmEqOk S Φ Γ a a' A) (hrr : CofEntails Φ (.ceq r r')) :
    TmEqOk S Φ Γ (.merid a r) (.merid a' r') (.susp A) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA, rfl⟩ := semTyAt_susp_inj hR
  have hEq : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  simp only [Tm.dsubst, Tm.tsubst, ← hEq]
  exact merid_ok (r.subst ρ) (ha hΦ hΓ hRA)

theorem tmEqOk_merid_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {a : Tm d n} : TmEqOk S Φ Γ (.merid a .zero) .north (.susp A) := by
  intro k ρ σ1 σ2 _ _ l R hR
  obtain ⟨RA, _, rfl⟩ := semTyAt_susp_inj hR
  exact merid_zero_eq _

theorem tmEqOk_merid_one {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {a : Tm d n} : TmEqOk S Φ Γ (.merid a .one) .south (.susp A) := by
  intro k ρ σ1 σ2 _ _ l R hR
  obtain ⟨RA, _, rfl⟩ := semTyAt_susp_inj hR
  exact merid_one_eq _

/-! ## 3. Coercion (`coeSusp`) & Kan Composition (`com_susp`) -/

theorem tmEqOk_coeSusp_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {b1 b2 : Tm d n}
    (hA : TyEqOk S Φ.dshift Γ.dshift A A')
    (hrr : CofEntails Φ (.ceq r1 r2)) (hrr' : CofEntails Φ (.ceq r1' r2'))
    (hb : TmEqOk S Φ Γ b1 b2 (.susp (A.dsubst1 r1))) :
    TmEqOk S Φ Γ (.coeSusp A r1 r1' b1) (.coeSusp A' r2 r2' b2) (.susp (A.dsubst1 r1')) := by
  have hAA := tyEqOk_refl_left hA
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lA1, hAA⟩ := hAA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
  obtain ⟨RA1, hRA1⟩ := hAA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
  let lm := max lA lA1
  have hRAm := semTyAt_mono (Nat.le_max_left lA lA1) hRA
  have hRA1m := semTyAt_mono (Nat.le_max_right lA lA1) hRA1
  have hEqRA : RA1 = RA := semTyAt_unique_left hRA1m hRAm
  rw [hEqRA] at hRA1m
  have hRAr1 : SemTyAt S lm (((A.dsubst1 r1).dsubst ρ).tsubst σ1) (((A.dsubst1 r1).dsubst ρ).tsubst σ2)
      (RA.res (DSub.single (r1.subst ρ))) := by
    rw [ty_eval_dsubst1, ty_eval_dsubst1]
    exact semTyAt_dsubst (DSub.single (r1.subst ρ)) hRA1m
  have hRAr1' : SemTyAt S lm (((A.dsubst1 r1').dsubst ρ).tsubst σ1) (((A.dsubst1 r1').dsubst ρ).tsubst σ2)
      (RA.res (DSub.single (r1'.subst ρ))) := by
    rw [ty_eval_dsubst1, ty_eval_dsubst1]
    exact semTyAt_dsubst (DSub.single (r1'.subst ρ)) hRA1m
  have hREq : R = SuspPer S (RA.res (DSub.single (r1'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) hR)
      (semTyAt_mono (Nat.le_max_right l lm) (semTyAt_susp hRAr1'))
  subst R
  have hb' : SuspRel S RA (DSub.single (r1.subst ρ)) ((b1.dsubst ρ).tsubst σ1) ((b2.dsubst ρ).tsubst σ2) := by
    have h0 := hb hΦ hΓ (semTyAt_susp hRAr1)
    rw [← suspPer_res, CubPer.res_rel, DSub.id_comp] at h0
    exact h0
  have hEq1 : r1.subst ρ = r2.subst ρ := cofEntails_models hrr ρ hΦ
  have hEq2 : r1'.subst ρ = r2'.subst ρ := cofEntails_models hrr' ρ hΦ
  simp only [Tm.dsubst, Tm.tsubst, ← hEq1, ← hEq2]
  have hRes := coeSusp_ok hRAm (semTyAt_kanTy lm hRAm) (σ := DSub.id)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_left hRAm)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_right hRAm)
    (r1.subst ρ) (r1'.subst ρ) (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hRes
  rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]
  exact hRes

theorem tmEqOk_coeSusp_refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {b : Tm d n}
    (hrr : CofEntails Φ (.ceq r r'))
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hb : TermOk S Φ Γ b (.susp (A.dsubst1 r))) :
    TmEqOk S Φ Γ (.coeSusp A r r' b) b (.susp (A.dsubst1 r')) := by
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hEq : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  have hR_r : SemTyAt S l (((Ty.susp (A.dsubst1 r)).dsubst ρ).tsubst σ1)
      (((Ty.susp (A.dsubst1 r)).dsubst ρ).tsubst σ2) R := by
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, hEq] using hR
  have hb12 := hb hΦ hΓ hR_r
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift (ctxRel_refl_left hΓ))
  have hRAr' : SemTyAt S lA (((A.dsubst1 r').dsubst ρ).tsubst σ1) (((A.dsubst1 r').dsubst ρ).tsubst σ1)
      (RA.res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]
    exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hRA
  have hREq : R = SuspPer S (RA.res (DSub.single (r'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_left hR))
      (semTyAt_mono (Nat.le_max_right l lA) (semTyAt_susp hRAr'))
  subst R
  have hb11 : SuspRel S RA (DSub.single (r.subst ρ)) ((b.dsubst ρ).tsubst σ1) ((b.dsubst ρ).tsubst σ1) := by
    have h0 := hRv.refl_left hb12
    rw [← suspPer_res, CubPer.res_rel, DSub.id_comp, ← hEq] at h0
    exact h0
  have hCoe := coeSusp_refl_eq (semTyAt_valid hRA) (σ := DSub.id)
    (A := (A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) hEq (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hCoe
  have hCoe' : (SuspPer S (RA.res (DSub.single (r'.subst ρ)))).rel DSub.id
      ((Tm.coeSusp A r r' b).dsubst ρ |>.tsubst σ1) ((b.dsubst ρ).tsubst σ1) := by
    rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]
    exact hCoe
  exact hRv.trans hCoe' hb12

theorem tmEqOk_coeSusp_north {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d}
    (hA : TyOk S Φ.dshift Γ.dshift A) :
    TmEqOk S Φ Γ (.coeSusp A r r' .north) .north (.susp (A.dsubst1 r')) := by
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift (ctxRel_refl_left hΓ))
  have hRAr' : SemTyAt S lA (((A.dsubst1 r').dsubst ρ).tsubst σ1) (((A.dsubst1 r').dsubst ρ).tsubst σ1)
      (RA.res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hRA
  have hREq : R = SuspPer S (RA.res (DSub.single (r'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_left hR))
      (semTyAt_mono (Nat.le_max_right l lA) (semTyAt_susp hRAr'))
  subst R
  rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]
  have h0 := coeSusp_north_eq (S := S) (RA := RA) (σ := DSub.id)
    ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) (r.subst ρ) (r'.subst ρ)
  rw [DSub.comp_id] at h0
  exact h0

theorem tmEqOk_coeSusp_south {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d}
    (hA : TyOk S Φ.dshift Γ.dshift A) :
    TmEqOk S Φ Γ (.coeSusp A r r' .south) .south (.susp (A.dsubst1 r')) := by
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift (ctxRel_refl_left hΓ))
  have hRAr' : SemTyAt S lA (((A.dsubst1 r').dsubst ρ).tsubst σ1) (((A.dsubst1 r').dsubst ρ).tsubst σ1)
      (RA.res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hRA
  have hREq : R = SuspPer S (RA.res (DSub.single (r'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_left hR))
      (semTyAt_mono (Nat.le_max_right l lA) (semTyAt_susp hRAr'))
  subst R
  rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]
  have h0 := coeSusp_south_eq (S := S) (RA := RA) (σ := DSub.id)
    ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) (r.subst ρ) (r'.subst ρ)
  rw [DSub.comp_id] at h0
  exact h0

theorem tmEqOk_coeSusp_merid {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' s : Dim d} {a : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (ha : TermOk S Φ Γ a (A.dsubst1 r)) :
    TmEqOk S Φ Γ (.coeSusp A r r' (.merid a s)) (.merid (Tm.coe A r r' a) s) (.susp (A.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.coeSusp A r r' (.merid a s)) (.susp (A.dsubst1 r')) :=
    tmEqOk_coeSusp_cong hA (CofEntails.refl r) (CofEntails.refl r')
      (tmEqOk_merid_cong ha (CofEntails.refl s))
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  have hRAr : SemTyAt S lA (((A.dsubst1 r).dsubst ρ).tsubst σ2) (((A.dsubst1 r).dsubst ρ).tsubst σ2)
      (RA.res (DSub.single (r.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hRA
  have hRAr' : SemTyAt S lA (((A.dsubst1 r').dsubst ρ).tsubst σ2) (((A.dsubst1 r').dsubst ρ).tsubst σ2)
      (RA.res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hRA
  have hREq : R = SuspPer S (RA.res (DSub.single (r'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) (semTyAt_susp hRAr'))
  subst R
  have ha2 : RA.rel (DSub.single (r.subst ρ)) ((a.dsubst ρ).tsubst σ2) ((a.dsubst ρ).tsubst σ2) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using ha hΦ hΓ2 hRAr
  have hEq2 := coeSusp_merid_eq hRA (semTyAt_kanTy lA hRA) (σ := DSub.id)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRA)
    (r.subst ρ) (r'.subst ρ) (s.subst ρ) (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hEq2
  have hEq2' : (SuspPer S (RA.res (DSub.single (r'.subst ρ)))).rel DSub.id
      (((Tm.coeSusp A r r' (.merid a s)).dsubst ρ).tsubst σ2)
      (((Tm.merid (Tm.coe A r r' a) s).dsubst ρ).tsubst σ2) := by
    rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]
    simp only [Tm.dsubst, Tm.tsubst, Tm.coe, Cof.dsubst, Dim.subst_zero, Dim.subst_one]
    exact hEq2
  exact hRv.trans h12 hEq2'

theorem tmEqOk_coeSusp_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hv : TermOk S (ψ.dshift :: Φ.dshift) Γ.dshift v (.susp (A.dsubst1 r).dshift))
    (hc : TermOk S Φ Γ c (.susp (A.dsubst1 r)))
    (hbd : TmEqOk S (ψ :: Φ) Γ (v.dsubst1 s) c (.susp (A.dsubst1 r))) :
    TmEqOk S Φ Γ (.coeSusp A r r' (.fhcom (.susp (A.dsubst1 r)) s s' ψ v c))
      (coeSuspFhcomReduct A r r' s s' ψ v c) (.susp (A.dsubst1 r')) := by
  have hFh : TermOk S Φ Γ (.fhcom (.susp (A.dsubst1 r)) s s' ψ v c) (.susp (A.dsubst1 r)) :=
    tmEqOk_fhcom_cong rfl rfl (tyEqOk_susp (tyOk_dsubst1 r hA))
      (CofEntails.refl s) (CofEntails.refl s') ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hv hc hbd
  have hCong : TermOk S Φ Γ (.coeSusp A r r' (.fhcom (.susp (A.dsubst1 r)) s s' ψ v c)) (.susp (A.dsubst1 r')) :=
    tmEqOk_coeSusp_cong hA (CofEntails.refl r) (CofEntails.refl r') hFh
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  have hRAr : SemTyAt S lA (((A.dsubst1 r).dsubst ρ).tsubst σ2) (((A.dsubst1 r).dsubst ρ).tsubst σ2)
      (RA.res (DSub.single (r.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hRA
  have hRAr' : SemTyAt S lA (((A.dsubst1 r').dsubst ρ).tsubst σ2) (((A.dsubst1 r').dsubst ρ).tsubst σ2)
      (RA.res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hRA
  have hREq : R = SuspPer S (RA.res (DSub.single (r'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) (semTyAt_susp hRAr'))
  subst R
  have hEq2 := coeSusp_fhcom_eq hRA (semTyAt_kanTy lA hRA) (σ := DSub.id)
    (X := ((A.dsubst1 r).dsubst ρ).tsubst σ2)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRA)
    (r.subst ρ) (r'.subst ρ) (s.subst ρ) (s'.subst ρ) (ψ.dsubst ρ)
    ((v.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((c.dsubst ρ).tsubst σ2)
    (fun {m} τ u hτ => by
      rw [cofSat_dsubst] at hτ
      have hΦ' : FaceSat (dsubExt (DSub.comp τ ρ) u) (ψ.dshift :: Φ.dshift) := by
        refine faceSat_cons ?_ (fun χ hχ => ?_)
        · rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]; exact hτ
        · obtain ⟨χ0, hχ0, rfl⟩ := List.mem_map.mp hχ
          rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]
          exact faceSat_mono τ hΦ χ0 hχ0
      have hΓ' : CtxRel S Γ.dshift (dsubExt (DSub.comp τ ρ) u) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) := by
        rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact ctxRel_res τ hΓ2
      have hTy' : SemTyAt S lA
          (((Ty.susp (A.dsubst1 r).dshift).dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2))
          (((Ty.susp (A.dsubst1 r).dshift).dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2))
          (SuspPer S ((RA.res (DSub.single (r.subst ρ))).res τ)) := by
        have h0 := semTyAt_dsubst τ hRAr
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, Ty.dsubst1, Ty.dsubst_comp] at h0
        simp only [Ty.dsubst, Ty.tsubst, Ty.dshift, Ty.dsubst_comp, DSub.comp_assoc, dsubExt_comp_shift]
        exact semTyAt_susp h0
      have h0 := hv hΦ' hΓ' hTy'
      have hE : (v.dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2) =
          ((v.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst (dsubExt τ u) := by
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, dsubExt_comp_lift]
        congr 1; funext x
        simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsub_dsubExt_comp_shift]
      rw [hE, ← suspPer_res, CubPer.res_rel, DSub.id_comp, ← suspPer_res, CubPer.res_rel] at h0
      rwa [DSub.comp_id])
    (by
      have h0 := hc hΦ hΓ2 (semTyAt_susp hRAr)
      rw [← suspPer_res, CubPer.res_rel, DSub.id_comp] at h0
      rwa [DSub.comp_id])
    (fun {m} τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst τ hRAr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) (semTyAt_susp hAτ)
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1, ← suspPer_res, CubPer.res_rel, DSub.id_comp, ← suspPer_res, CubPer.res_rel] at h0
      rwa [DSub.comp_id])
  rw [DSub.comp_id] at hEq2
  have hEq2' : (SuspPer S (RA.res (DSub.single (r'.subst ρ)))).rel DSub.id
      (((Tm.coeSusp A r r' (.fhcom (.susp (A.dsubst1 r)) s s' ψ v c)).dsubst ρ).tsubst σ2)
      (((coeSuspFhcomReduct A r r' s s' ψ v c).dsubst ρ).tsubst σ2) := by
    rw [coeSuspFhcomReduct_dsubst, coeSuspFhcomReduct_tsubst, ← suspPer_res, CubPer.res_rel, DSub.id_comp]
    exact hEq2
  exact hRv.trans h12 hEq2'

theorem tmEqOk_com_susp {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hu : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift u (.susp A))
    (hb : TermOk S Φ Γ b (.susp (A.dsubst1 r)))
    (hbd : TmEqOk S (φ :: Φ) Γ (u.dsubst1 r) b (.susp (A.dsubst1 r))) :
    TmEqOk S Φ Γ (.com (.susp A) r r' φ u b) (comSuspReduct A r r' φ u b) (.susp (A.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.com (.susp A) r r' φ u b) (.susp (A.dsubst1 r')) :=
    tmEqOk_com_cong (tyEqOk_susp hA) (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hu hb hbd
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  have hRAr' : SemTyAt S lA (((A.dsubst1 r').dsubst ρ).tsubst σ2) (((A.dsubst1 r').dsubst ρ).tsubst σ2)
      (RA.res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hRA
  have hREq : R = SuspPer S (RA.res (DSub.single (r'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) (semTyAt_susp hRAr'))
  subst R
  have hEq2 := semTyAt_com_susp_eq hRA (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((u.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst (DSub.lift τ) hRA
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.lift_comp, TSub.dsubst_dshift] at hAτ
      have h0 := hu (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) (semTyAt_susp hAτ)
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm,
        ← suspPer_res, CubPer.res_rel, DSub.id_comp] at h0
      exact h0)
    (by
      have hAr := semTyAt_dsubst (DSub.single (r.subst ρ)) hRA
      rw [← Ty.dsubst1, ← ty_eval_dsubst1] at hAr
      have h0 := hb hΦ hΓ2 (semTyAt_susp hAr)
      rw [← suspPer_res, CubPer.res_rel, DSub.id_comp] at h0
      exact h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAr := semTyAt_dsubst (DSub.single (r.subst ρ)) hRA
      rw [← Ty.dsubst1, ← ty_eval_dsubst1] at hAr
      have hArτ := semTyAt_dsubst τ hAr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hArτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) (semTyAt_susp hArτ)
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1, ← suspPer_res, CubPer.res_rel, DSub.id_comp] at h0
      exact h0)
  rw [comSuspReduct_dsubst, comSuspReduct_tsubst]
  have hEq2' : (SuspPer S (RA.res (DSub.single (r'.subst ρ)))).rel DSub.id
      (((Tm.com (.susp A) r r' φ u b).dsubst ρ).tsubst σ2)
      ((comSuspReduct ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) (r.subst ρ) (r'.subst ρ)
        (φ.dsubst ρ) ((u.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2))) := by
    rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]
    exact hEq2
  exact hRv.trans h12 hEq2'

/-! ## 4. Suspension Eliminator (`suspRec`) Induction, Congruence & Computation -/

private theorem tsub_dsubst_comp_s {p m k q n : Nat} (τ : DSub p m) (ρ : DSub m k) (σ : TSub k q n) :
    TSub.dsubst τ (TSub.dsubst ρ σ) = TSub.dsubst (DSub.comp τ ρ) σ := by
  funext x
  simp only [TSub.dsubst, Tm.dsubst_comp]

private theorem tsub_dsubst_lift_dshift_s {m k n : Nat} (θ : DSub m k) (σ : TSub k 0 n) :
    TSub.dsubst (DSub.lift θ) (TSub.dshift σ) = TSub.dshift (TSub.dsubst θ σ) := by
  funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.shift_lift]

private theorem tsub_dsubst_lift_dshift_lift {m k n : Nat} (θ : DSub m k) (σ : TSub k 0 n) :
    TSub.dsubst (DSub.lift θ) (TSub.lift (TSub.dshift σ)) = TSub.lift (TSub.dshift (TSub.dsubst θ σ)) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.dsubst, TSub.lift, TSub.dshift, Fin.cases_succ, Tm.dsubst_tren_comm,
    Tm.dsubst_comp, DSub.shift_lift]

private theorem dsub_comp_single_eq_s {m k : Nat} (τ : DSub m k) {r r' : Dim k}
    (hrr : r.subst τ = r'.subst τ) :
    DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  simpa only [DSub.comp, DSub.single, Fin.cases_zero] using hrr

private theorem dsub_lift_lift_wk1_eq_s {m k : Nat} (τ : DSub m k) :
    DSub.comp (DSub.lift (DSub.lift τ)) DSub.wk1 = DSub.lift (DSub.comp DSub.shift τ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [DSub.comp, DSub.wk1, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]

private theorem dsubExt_shift_var0_s {m k : Nat} (τ : DSub m k) :
    dsubExt (DSub.comp DSub.shift τ) (.var 0) = DSub.lift τ := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp, DSub.comp_assoc,
    DSub.single_shift, DSub.id_comp]

private theorem ty_eval_suspMerid {k d n : Nat} (C : Ty d (n + 1)) (θ : DSub k (d + 1))
    (a : Tm k 0) (σ : TSub k 0 n) :
    ((C.dshift.tsubst TSub.suspMerid).dsubst θ).tsubst (tsubCons a σ) =
    ((C.dsubst (DSub.comp θ DSub.shift)).tsubst (TSub.lift σ)).tsubst1 (.merid a (θ 0)) := by
  rw [Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, Ty.tsubst_comp, Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.dsubst, TSub.suspMerid, TSub.single, TSub.lift, tsubCons,
      Fin.cases_zero, Tm.dsubst, Tm.tsubst, Dim.subst]
  · simp only [TSub.comp, TSub.dsubst, TSub.suspMerid, TSub.single, TSub.lift, tsubCons,
      Fin.cases_succ, Tm.dsubst, Tm.tsubst, Tm.tsubst_tren]
    have hId : (fun x : Fin 0 => Fin.cases (.merid a (θ 0)) Tm.var (TRen.shift x)) = TSub.id :=
      funext fun x => Fin.elim0 x
    rw [hId, Tm.tsubst_id]

private theorem ty_eval_tshift_tsubst1_closed {k d n : Nat} (C : Ty d (n + 1)) (v : Tm d n)
    (ρ : DSub k d) (a : Tm k 0) (σ : TSub k 0 n) :
    (((C.tsubst1 v).tshift).dsubst ρ).tsubst (tsubCons a σ) =
    ((C.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 ((v.dsubst ρ).tsubst σ) := by
  rw [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren, ty_eval_tsubst1]
  rfl

private theorem tm_eval_tshift_cons {k d n : Nat} (t : Tm d n) (ρ : DSub k d)
    (a : Tm k 0) (σ : TSub k 0 n) :
    ((t.tshift).dsubst ρ).tsubst (tsubCons a σ) = (t.dsubst ρ).tsubst σ := by
  rw [Tm.tshift, Tm.dsubst_tren_comm, Tm.tsubst_tren]
  rfl

private theorem tm_eval_merid_dsubst1_tsubst1 {k d n : Nat} (m : Tm (d + 1) (n + 1))
    (ρ : DSub k d) (σ : TSub k 0 n) (r : Dim k) (a : Tm k 0) :
    (m.dsubst (dsubExt ρ r)).tsubst (tsubCons a σ) =
    (((m.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ))).dsubst1 r).tsubst1 a := by
  rw [Tm.dsubst1, Tm.tsubst1, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, Tm.tsubst_comp]
  have hD : DSub.comp (DSub.single r) (DSub.lift ρ) = dsubExt ρ r := by
    rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
  rw [hD]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.dsubst, TSub.lift, TSub.dshift, TSub.single, tsubCons, Fin.cases_succ,
    Tm.dsubst_tren_comm, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id, Tm.tsubst_tren]
  exact (Tm.tsubst_id _).symm

private theorem tm_eval_merid_dsubst1_const {k d n : Nat} (m : Tm (d + 1) (n + 1))
    (ρ : DSub k d) (σ : TSub k 0 n) (c : Dim d) (a : Tm k 0) :
    ((m.dsubst1 c).dsubst ρ).tsubst (tsubCons a σ) =
    (((m.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ))).dsubst1 (c.subst ρ)).tsubst1 a := by
  rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single, tm_eval_merid_dsubst1_tsubst1]

private theorem suspRec_dshift_dsubst_lift {m k d n : Nat}
    (C : Ty d (n + 1)) (nT sT : Tm d n) (mT : Tm (d + 1) (n + 1))
    (ρ : DSub k d) (σ : TSub k 0 n) (τ : DSub m k) (t : Tm (k + 1) 0) :
    (Tm.suspRec ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift
      ((nT.dsubst ρ).tsubst σ).dshift ((sT.dsubst ρ).tsubst σ).dshift
      (((mT.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ))).dsubst DSub.wk1) t).dsubst (DSub.lift τ) =
    Tm.suspRec ((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)))
      ((nT.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.dsubst (DSub.comp DSub.shift τ) σ))
      ((sT.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.dsubst (DSub.comp DSub.shift τ) σ))
      ((mT.dsubst (DSub.lift (DSub.comp (DSub.comp DSub.shift τ) ρ))).tsubst
        (TSub.lift (TSub.dshift (TSub.dsubst (DSub.comp DSub.shift τ) σ))))
      (t.dsubst (DSub.lift τ)) := by
  simp only [Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, tsub_dsubst_comp_s, DSub.shift_lift,
    dsub_lift_lift_wk1_eq_s, TSub.dsubst_lift, tsub_dsubst_lift_dshift_s, DSub.lift_comp, DSub.comp_assoc]

private theorem suspRec_dshift_dsubst1 {k : Nat}
    (C : Ty k 1) (nT sT : Tm k 0) (mT : Tm (k + 1) 1) (t : Tm (k + 1) 0) (r : Dim k) :
    (Tm.suspRec C.dshift nT.dshift sT.dshift (mT.dsubst DSub.wk1) t).dsubst1 r =
    Tm.suspRec C nT sT mT (t.dsubst1 r) := by
  simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
    DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id, dsub_lift_single_wk1]

private theorem suspRec_dsubst_eval {m k d n : Nat}
    (C : Ty d (n + 1)) (nT sT : Tm d n) (mT : Tm (d + 1) (n + 1))
    (ρ : DSub k d) (σ : TSub k 0 n) (τ : DSub m k) (u : Tm k 0) :
    (Tm.suspRec ((C.dsubst ρ).tsubst (TSub.lift σ)) ((nT.dsubst ρ).tsubst σ)
      ((sT.dsubst ρ).tsubst σ) ((mT.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ))) u).dsubst τ =
    Tm.suspRec ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ)))
      ((nT.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ))
      ((sT.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ))
      ((mT.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.lift (TSub.dshift (TSub.dsubst τ σ))))
      (u.dsubst τ) := by
  simp only [Tm.dsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
    Ty.dsubst_comp, Tm.dsubst_comp, TSub.dsubst_lift, tsub_dsubst_lift_dshift_s, DSub.lift_comp]

private theorem tyEqOk_suspMerid {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C1 C2 : Ty d (n + 1)}
    (hA : TyOk S Φ Γ A) (hC : TyEqOk S Φ (.snoc Γ (.susp A)) C1 C2) :
    TyEqOk S Φ.dshift (.snoc Γ.dshift A.dshift)
      (C1.dshift.tsubst TSub.suspMerid) (C2.dshift.tsubst TSub.suspMerid) := by
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨lC, hC'⟩ := hC
  refine ⟨lC, fun {q θ τ1 τ2} hΦq hΓq => ?_⟩
  have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
    have := hΦq ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
    rwa [Cof.dshift, cofSat_dsubst] at this
  have hΓ0 : CtxRel S Γ (DSub.comp θ DSub.shift) (tsubTail τ1) (tsubTail τ2) :=
    ctxRel_dshift_iff.mp hΓq.1
  obtain ⟨RA, hRA⟩ := hA' hΦ0 hΓ0
  obtain ⟨lA0, RA0, hRA0, ha0⟩ := hΓq.2
  have hAeq : (A.dshift.dsubst θ).tsubst (tsubTail τ1) = (A.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail τ1) := by
    rw [Ty.dshift, Ty.dsubst_comp]
  rw [hAeq] at hRA0
  have hEqRA : RA0 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lA0 lA) hRA0)
    (semTyAt_mono (Nat.le_max_right lA0 lA) hRA)
  subst RA0
  have hMerid : SuspRel S RA DSub.id (.merid (τ1 0) (θ 0)) (.merid (τ2 0) (θ 0)) :=
    merid_ok (θ 0) ha0
  obtain ⟨Rm, hRm⟩ := hC' hΦ0 (ctxRel_snoc_ext hΓ0 (semTyAt_susp hRA) hMerid)
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRm
  refine ⟨Rm, ?_⟩
  have hCons1 : tsubCons (τ1 0) (tsubTail τ1) = τ1 := by
    funext x; refine Fin.cases rfl (fun _ => rfl) x
  have hCons2 : tsubCons (τ2 0) (tsubTail τ2) = τ2 := by
    funext x; refine Fin.cases rfl (fun _ => rfl) x
  rw [← hCons1, ← hCons2, ty_eval_suspMerid, ty_eval_suspMerid]
  exact hRm

private theorem tmEqOk_suspRec_boundary_right {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C1 C2 : Ty d (n + 1)} {n1 n2 s1 s2 : Tm d n} {m1 m2 : Tm (d + 1) (n + 1)}
    (hA : TyOk S Φ Γ A)
    (hC : TyEqOk S Φ (.snoc Γ (.susp A)) C1 C2)
    (hn : TmEqOk S Φ Γ n1 n2 (C1.tsubst1 .north))
    (hs : TmEqOk S Φ Γ s1 s2 (C1.tsubst1 .south))
    (hm : TmEqOk S Φ.dshift (.snoc Γ.dshift A.dshift) m1 m2 (C1.dshift.tsubst TSub.suspMerid))
    (hm0 : TmEqOk S Φ (.snoc Γ A) (m1.dsubst1 .zero) n1.tshift (C1.tsubst1 .north).tshift)
    (hm1 : TmEqOk S Φ (.snoc Γ A) (m1.dsubst1 .one) s1.tshift (C1.tsubst1 .south).tshift) :
    TmEqOk S Φ (.snoc Γ A) (m2.dsubst1 .zero) n2.tshift (C2.tsubst1 .north).tshift ∧
    TmEqOk S Φ (.snoc Γ A) (m2.dsubst1 .one) s2.tshift (C2.tsubst1 .south).tshift := by
  have hCn : TyEqOk S Φ Γ (C1.tsubst1 .north) (C2.tsubst1 .north) :=
    tyEqOk_tsubst1 (tyEqOk_susp hA) hC termOk_north
  have hCs : TyEqOk S Φ Γ (C1.tsubst1 .south) (C2.tsubst1 .south) :=
    tyEqOk_tsubst1 (tyEqOk_susp hA) hC termOk_south
  have hTshiftTy : ∀ {T1 T2 : Ty d n}, TyEqOk S Φ Γ T1 T2 →
      TyEqOk S Φ (.snoc Γ A) T1.tshift T2.tshift := fun hT => by
    obtain ⟨lT, hT⟩ := hT
    refine ⟨lT, fun hΦ hΓ => ?_⟩
    obtain ⟨RT, hRT⟩ := hT hΦ hΓ.1
    refine ⟨RT, ?_⟩
    simp only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
    exact hRT
  have hTshiftTm : ∀ {t1 t2 : Tm d n} {T : Ty d n}, TmEqOk S Φ Γ t1 t2 T →
      TmEqOk S Φ (.snoc Γ A) t1.tshift t2.tshift T.tshift := fun {t1 t2 T} ht => by
    intro k ρ σ1 σ2 hΦ hΓ l R hR
    simp only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren] at hR
    simp only [Tm.tshift, Tm.dsubst_tren_comm, Tm.tsubst_tren]
    exact ht hΦ hΓ.1 hR
  have hmEnd : ∀ (c : Dim d) (pole : Tm d n),
      (c = .zero ∧ pole = .north ∨ c = .one ∧ pole = .south) →
      TmEqOk S Φ (.snoc Γ A) (m1.dsubst1 c) (m2.dsubst1 c) (C1.tsubst1 pole).tshift := by
    intro c pole hc
    obtain ⟨lA, hA'⟩ := hA
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left hC
    intro k ρ σ1 σ2 hΦ hΓ l R hR
    have hΦ' : FaceSat (dsubExt ρ (c.subst ρ)) Φ.dshift := by
      rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact hΦ
    have hΓ' : CtxRel S (.snoc Γ.dshift A.dshift) (dsubExt ρ (c.subst ρ)) σ1 σ2 := by
      refine ⟨by rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact hΓ.1, ?_⟩
      obtain ⟨l0, R0, hR0, ha0⟩ := hΓ.2
      exact ⟨l0, R0, by simpa only [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using hR0, ha0⟩
    have hCons1 : tsubCons (σ1 0) (tsubTail σ1) = σ1 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
    have hCons2 : tsubCons (σ2 0) (tsubTail σ2) = σ2 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
    obtain ⟨RA, hRA⟩ := hA' hΦ hΓ.1
    have hEqPole : ∀ (σ : TSub k 0 (n + 1)),
        SuspRel S RA DSub.id (.merid (σ 0) (c.subst ρ)) ((pole.dsubst ρ).tsubst (tsubTail σ)) := by
      intro σ
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact merid_zero_eq _
      · exact merid_one_eq _
    obtain ⟨R1, hR1⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ.1) (semTyAt_susp (semTyAt_refl_left hRA)) (hEqPole σ1))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    obtain ⟨R2, hR2⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ.1) (semTyAt_susp (semTyAt_refl_right hRA)) (hEqPole σ2))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR2
    have hRpole : SemTyAt S l
        (((C1.dsubst ρ).tsubst (TSub.lift (tsubTail σ1))).tsubst1 ((pole.dsubst ρ).tsubst (tsubTail σ1)))
        (((C1.dsubst ρ).tsubst (TSub.lift (tsubTail σ2))).tsubst1 ((pole.dsubst ρ).tsubst (tsubTail σ2))) R := by
      rw [← hCons1, ← hCons2, ty_eval_tshift_tsubst1_closed, ty_eval_tshift_tsubst1_closed] at hR
      exact hR
    have hEq1 : R1 = R := semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lC1 l) hR1)
      (semTyAt_mono (Nat.le_max_right lC1 l) hRpole)
    subst R1
    have hEq2 : R2 = R := semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lC1 l) hR2)
      (semTyAt_mono (Nat.le_max_right lC1 l) (semTyAt_sym hRpole))
    subst R2
    have hRm : SemTyAt S (max lC1 l)
        (((C1.dshift.tsubst TSub.suspMerid).dsubst (dsubExt ρ (c.subst ρ))).tsubst σ1)
        (((C1.dshift.tsubst TSub.suspMerid).dsubst (dsubExt ρ (c.subst ρ))).tsubst σ2) R := by
      rw [← hCons1, ← hCons2, ty_eval_suspMerid, ty_eval_suspMerid, dsubExt_comp_shift, dsubExt_zero]
      exact semTyAt_trans (semTyAt_mono (Nat.le_max_left lC1 l) hR1)
        (semTyAt_trans (semTyAt_mono (Nat.le_max_right lC1 l) hRpole)
          (semTyAt_mono (Nat.le_max_left lC1 l) (semTyAt_sym hR2)))
    have h0 := hm hΦ' hΓ' hRm
    have hSub : ∀ (m : Tm (d + 1) (n + 1)) (σ : TSub k 0 (n + 1)),
        (m.dsubst (dsubExt ρ (c.subst ρ))).tsubst σ = ((m.dsubst1 c).dsubst ρ).tsubst σ := fun m σ => by
      rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single]
    rwa [hSub m1 σ1, hSub m2 σ2] at h0
  have h0m : TmEqOk S Φ (.snoc Γ A) (m1.dsubst1 .zero) (m2.dsubst1 .zero) (C1.tsubst1 .north).tshift :=
    hmEnd .zero .north (Or.inl ⟨rfl, rfl⟩)
  have h1m : TmEqOk S Φ (.snoc Γ A) (m1.dsubst1 .one) (m2.dsubst1 .one) (C1.tsubst1 .south).tshift :=
    hmEnd .one .south (Or.inr ⟨rfl, rfl⟩)
  exact ⟨tmEqOk_conv (tmEqOk_trans (tmEqOk_sym h0m) (tmEqOk_trans hm0 (hTshiftTm hn))) (hTshiftTy hCn),
         tmEqOk_conv (tmEqOk_trans (tmEqOk_sym h1m) (tmEqOk_trans hm1 (hTshiftTm hs))) (hTshiftTy hCs)⟩

private theorem suspRec_fhcom_step_left {S : Sig} {k l : Nat}
    {X : Ty k 0} {C : Ty k 1} {nT sT : Tm k 0} {mT : Tm (k + 1) 1}
    {r r' : Dim k} {φ : Cof k} {t : Tm (k + 1) 0} {a rhs : Tm k 0}
    {RC_line : CubPer (k + 1)}
    (hC_line : SemTyAt S l (C.dshift.tsubst1 (fhcomFill (.susp X) r φ t a))
      (C.dshift.tsubst1 (fhcomFill (.susp X) r φ t a)) RC_line)
    (hRed : RC_line.rel (DSub.single r') (suspRecFhcomReduct X C nT sT mT r r' φ t a) rhs)
    (hCap : RC_line.rel (DSub.single r) (.suspRec C nT sT mT a) (.suspRec C nT sT mT a))
    (hTube : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RC_line.rel (DSub.lift τ)
        ((Tm.suspRec C.dshift nT.dshift sT.dshift (mT.dsubst DSub.wk1) t).dsubst (DSub.lift τ))
        ((Tm.suspRec C.dshift nT.dshift sT.dshift (mT.dsubst DSub.wk1) t).dsubst (DSub.lift τ)))
    (hCompat : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RC_line.rel (DSub.comp τ (DSub.single r))
        (((Tm.suspRec C.dshift nT.dshift sT.dshift (mT.dsubst DSub.wk1) t).dsubst1 r).dsubst τ)
        ((Tm.suspRec C nT sT mT a).dsubst τ)) :
    RC_line.rel (DSub.single r') (.suspRec C nT sT mT (.fhcom (.susp X) r r' φ t a)) rhs := by
  have hRv := semTyAt_valid hC_line
  refine hRv.coh_exp_left hRed fun {m} τ => ?_
  by_cases hrrτ : r.subst τ = r'.subst τ
  · refine ⟨(Tm.suspRec C nT sT mT a).dsubst τ,
      steps_suspRec (Steps.single (.fhcom_susp_refl _ _ _ _ _ _ hrrτ)), ?_⟩
    have hSub : DSub.comp τ (DSub.single r') = DSub.comp τ (DSub.single r) :=
      (dsub_comp_single_eq_s τ hrrτ).symm
    have hCapτ : RC_line.rel (DSub.comp τ (DSub.single r'))
        ((Tm.suspRec C nT sT mT a).dsubst τ) ((Tm.suspRec C nT sT mT a).dsubst τ) := by
      rw [hSub]; exact hRv.res τ hCap
    have hComRefl := com_refl_eq hRv (A := (C.dshift.tsubst1 (fhcomFill (.susp X) r φ t a)).dsubst (DSub.lift τ))
      (φ := φ.dsubst τ)
      (t := (Tm.suspRec C.dshift nT.dshift sT.dshift (mT.dsubst DSub.wk1) t).dsubst (DSub.lift τ))
      (ψ := DSub.comp τ (DSub.single r')) hrrτ hCapτ
    simpa only [suspRecFhcomReduct_dsubst, suspRecFhcomReduct, Tm.dsubst, Ty.dsubst,
      Ty.tsubst1_dsubst, Ty.dshift_dsubst, fhcomFill_dsubst, Tm.dshift_dsubst,
      dsub_lift_lift_wk1] using hRv.sym hComRefl
  · by_cases hφτ : CofSat τ φ
    · have hTubeEq :
          ((Tm.suspRec C.dshift nT.dshift sT.dshift (mT.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ) =
          .suspRec (C.dsubst τ) (nT.dsubst τ) (sT.dsubst τ) (mT.dsubst (DSub.lift τ))
            ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) := by
        have hSub1 : DSub.comp (DSub.single (r'.subst τ)) (DSub.comp (DSub.lift τ) DSub.shift) = τ := by
          rw [DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        have hSub2 : DSub.comp (DSub.lift (DSub.single (r'.subst τ))) (DSub.comp (DSub.lift (DSub.lift τ)) DSub.wk1) = DSub.lift τ := by
          rw [dsub_lift_lift_wk1_eq_s, DSub.lift_comp, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
          hSub1, hSub2]
      refine ⟨((Tm.suspRec C.dshift nT.dshift sT.dshift (mT.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ), ?_, ?_⟩
      · rw [hTubeEq]
        exact steps_suspRec (Steps.single (.fhcom_susp_face _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_iff τ φ).mpr hφτ)))
      · have hTubeR' : RC_line.rel (DSub.comp τ (DSub.single r'))
            (((Tm.suspRec C.dshift nT.dshift sT.dshift (mT.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
            (((Tm.suspRec C.dshift nT.dshift sT.dshift (mT.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) := by
          have h0 := hRv.res (DSub.single (r'.subst τ)) (hTube τ hφτ)
          simpa only [Tm.dsubst1, dsub_single_comp_lift] using h0
        have hComFace := com_face_eq hRv (A := (C.dshift.tsubst1 (fhcomFill (.susp X) r φ t a)).dsubst (DSub.lift τ))
          (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
          (t := (Tm.suspRec C.dshift nT.dshift sT.dshift (mT.dsubst DSub.wk1) t).dsubst (DSub.lift τ))
          (b := (Tm.suspRec C nT sT mT a).dsubst τ)
          (ψ := DSub.comp τ (DSub.single r'))
          ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
          hTubeR'
          (fun {p} ρ hrrρ => by
            have hsatρ := cofSat_mono ρ τ φ hφτ
            have h0 := hCompat (DSub.comp ρ τ) hsatρ
            have hSub : DSub.comp ρ (DSub.comp τ (DSub.single r')) =
                DSub.comp (DSub.comp ρ τ) (DSub.single r) := by
              rw [DSub.comp_assoc]
              exact (dsub_comp_single_eq_s (DSub.comp ρ τ) (by simpa only [Dim.subst_comp] using hrrρ)).symm
            have hR : (((Tm.suspRec C.dshift nT.dshift sT.dshift (mT.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)).dsubst ρ =
                (((Tm.suspRec C.dshift nT.dshift sT.dshift (mT.dsubst DSub.wk1) t).dsubst1 r).dsubst (DSub.comp ρ τ)) := by
              rw [Tm.dsubst1_dsubst, ← hrrρ, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp, ← Tm.dsubst1_dsubst]
            rw [hSub, Tm.dsubst_comp, hR]
            exact hRv.sym h0)
        simpa only [suspRecFhcomReduct_dsubst, suspRecFhcomReduct, Tm.dsubst, Ty.dsubst,
          Ty.tsubst1_dsubst, Ty.dshift_dsubst, fhcomFill_dsubst, Tm.dshift_dsubst,
          dsub_lift_lift_wk1] using hRv.sym hComFace
    · refine ⟨(suspRecFhcomReduct X C nT sT mT r r' φ t a).dsubst τ, ?_,
        hRv.res τ (hRv.refl_left hRed)⟩
      rw [suspRecFhcomReduct_dsubst]
      exact Steps.single (.suspRec_fhcom _ _ _ _ _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_false_iff τ φ).mpr hφτ))

set_option maxHeartbeats 1200000 in
private theorem suspRec_ind_ok {S : Sig} {dA lA m : Nat} {RA : CubPer dA} {ψ : DSub m dA}
    {u1 u2 : Tm m 0} (hAv : PerValid S RA) (hu : SuspRel S RA ψ u1 u2) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
      {C1 C2 : Ty d (n + 1)} {n1 n2 s1 s2 : Tm d n} {m1 m2 : Tm (d + 1) (n + 1)},
      TyOk S Φ Γ A →
      TyEqOk S Φ (.snoc Γ (.susp A)) C1 C2 →
      TmEqOk S Φ Γ n1 n2 (C1.tsubst1 .north) →
      TmEqOk S Φ Γ s1 s2 (C1.tsubst1 .south) →
      TmEqOk S Φ.dshift (.snoc Γ.dshift A.dshift) m1 m2 (C1.dshift.tsubst TSub.suspMerid) →
      TmEqOk S Φ (.snoc Γ A) (m1.dsubst1 .zero) n1.tshift (C1.tsubst1 .north).tshift →
      TmEqOk S Φ (.snoc Γ A) (m1.dsubst1 .one) s1.tshift (C1.tsubst1 .south).tshift →
      ∀ (ρ : DSub m d) (σ1 σ2 : TSub m 0 n),
        FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
        SemTyAt S lA ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) (RA.res ψ) →
        ∀ {lR : Nat} {R : CubPer m},
          SemTyAt S lR (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1)
                       (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 u2) R →
          R.rel DSub.id
            (.suspRec ((C1.dsubst ρ).tsubst (TSub.lift σ1)) ((n1.dsubst ρ).tsubst σ1)
              ((s1.dsubst ρ).tsubst σ1) ((m1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))) u1)
            (.suspRec ((C2.dsubst ρ).tsubst (TSub.lift σ2)) ((n2.dsubst ρ).tsubst σ2)
              ((s2.dsubst ρ).tsubst σ2) ((m2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))) u2) := by
  refine SuspRel.ind
    (fun {k} ψ u1 u2 =>
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C1 C2 : Ty d (n + 1)} {n1 n2 s1 s2 : Tm d n} {m1 m2 : Tm (d + 1) (n + 1)},
        TyOk S Φ Γ A →
        TyEqOk S Φ (.snoc Γ (.susp A)) C1 C2 →
        TmEqOk S Φ Γ n1 n2 (C1.tsubst1 .north) →
        TmEqOk S Φ Γ s1 s2 (C1.tsubst1 .south) →
        TmEqOk S Φ.dshift (.snoc Γ.dshift A.dshift) m1 m2 (C1.dshift.tsubst TSub.suspMerid) →
        TmEqOk S Φ (.snoc Γ A) (m1.dsubst1 .zero) n1.tshift (C1.tsubst1 .north).tshift →
        TmEqOk S Φ (.snoc Γ A) (m1.dsubst1 .one) s1.tshift (C1.tsubst1 .south).tshift →
        ∀ (ρ : DSub k d) (σ1 σ2 : TSub k 0 n),
          FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
          SemTyAt S lA ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) (RA.res ψ) →
          ∀ {lR : Nat} {R : CubPer k},
            SemTyAt S lR (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1)
                         (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 u2) R →
            R.rel DSub.id
              (.suspRec ((C1.dsubst ρ).tsubst (TSub.lift σ1)) ((n1.dsubst ρ).tsubst σ1)
                ((s1.dsubst ρ).tsubst σ1) ((m1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))) u1)
              (.suspRec ((C2.dsubst ρ).tsubst (TSub.lift σ2)) ((n2.dsubst ρ).tsubst σ2)
                ((s2.dsubst ρ).tsubst σ2) ((m2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))) u2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu
  · -- north
    intro k ψ d n Φ Γ A C1 C2 n1 n2 s1 s2 m1 m2 _ hC hn _ _ _ _ ρ σ1 σ2 hΦ hΓ hRA lR R hR
    obtain ⟨lC, hC'⟩ := tyEqOk_refl_left hC
    obtain ⟨R1, hR1⟩ := hC' hΦ (ctxRel_snoc_ext hΓ (semTyAt_susp hRA) SuspRel.north)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEq : R1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) hR1)
      (semTyAt_mono (Nat.le_max_right lC lR) hR)
    subst R1
    have hR1' : SemTyAt S lC (((C1.tsubst1 .north).dsubst ρ).tsubst σ1)
        (((C1.tsubst1 .north).dsubst ρ).tsubst σ2) R := by
      simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hR1
    exact (semTyAt_valid hR).coh_exp_step_both (hn hΦ hΓ hR1')
      (fun _ => Steps.single (.suspRec_north _ _ _ _))
      (fun _ => Steps.single (.suspRec_north _ _ _ _))
  · -- south
    intro k ψ d n Φ Γ A C1 C2 n1 n2 s1 s2 m1 m2 _ hC _ hs _ _ _ ρ σ1 σ2 hΦ hΓ hRA lR R hR
    obtain ⟨lC, hC'⟩ := tyEqOk_refl_left hC
    obtain ⟨R1, hR1⟩ := hC' hΦ (ctxRel_snoc_ext hΓ (semTyAt_susp hRA) SuspRel.south)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEq : R1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) hR1)
      (semTyAt_mono (Nat.le_max_right lC lR) hR)
    subst R1
    have hR1' : SemTyAt S lC (((C1.tsubst1 .south).dsubst ρ).tsubst σ1)
        (((C1.tsubst1 .south).dsubst ρ).tsubst σ2) R := by
      simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hR1
    exact (semTyAt_valid hR).coh_exp_step_both (hs hΦ hΓ hR1')
      (fun _ => Steps.single (.suspRec_south _ _ _ _))
      (fun _ => Steps.single (.suspRec_south _ _ _ _))
  · -- merid
    intro k ψ a1 a2 i ha d n Φ Γ A C1 C2 n1 n2 s1 s2 m1 m2 hA hC hn hs hm hm0 hm1 ρ σ1 σ2 hΦ hΓ hRA lR R hR
    have hRv := semTyAt_valid hR
    obtain ⟨hm0_2, hm1_2⟩ := tmEqOk_suspRec_boundary_right hA hC hn hs hm hm0 hm1
    have hΦm : FaceSat (dsubExt ρ (.var i)) Φ.dshift := by
      rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact hΦ
    have hΓm : CtxRel S (.snoc Γ.dshift A.dshift) (dsubExt ρ (.var i)) (tsubCons a1 σ1) (tsubCons a2 σ2) := by
      refine ctxRel_snoc_ext (by rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact hΓ)
        (by simpa only [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using hRA)
        (by simpa only [CubPer.res_rel, DSub.id_comp] using ha)
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left hC
    obtain ⟨lC2, hC2⟩ := tyEqOk_refl_right hC
    have hMerid12 : (SuspPer S (RA.res ψ)).rel DSub.id (.merid a1 (.var i)) (.merid a2 (.var i)) := by
      rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact .merid i ha
    obtain ⟨R1, hR1⟩ := hC1 hΦ (ctxRel_snoc_ext hΓ (semTyAt_susp hRA) hMerid12)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEq1 : R1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hR1)
      (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
    subst R1
    have hRm : SemTyAt S lC1
        (((C1.dshift.tsubst TSub.suspMerid).dsubst (dsubExt ρ (.var i))).tsubst (tsubCons a1 σ1))
        (((C1.dshift.tsubst TSub.suspMerid).dsubst (dsubExt ρ (.var i))).tsubst (tsubCons a2 σ2)) R := by
      rw [ty_eval_suspMerid, ty_eval_suspMerid, dsubExt_comp_shift, dsubExt_zero]
      exact hR1
    have hm12 := hm hΦm hΓm hRm
    rw [tm_eval_merid_dsubst1_tsubst1, tm_eval_merid_dsubst1_tsubst1] at hm12
    refine hRv.coh_exp hm12 fun {p} τ => ?_
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hRAτ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res (DSub.comp τ ψ)) := by
      have h0 := semTyAt_dsubst τ hRA
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
    have hRτ : SemTyAt S lR
        (((C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (.merid (a1.dsubst τ) (τ i)))
        (((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (.merid (a2.dsubst τ) (τ i)))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ hR
      rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst] at h0
      simpa only [Tm.dsubst, Dim.subst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    cases hτi : τ i with
    | var j =>
      have hStep1 : Steps S
          ((Tm.suspRec ((C1.dsubst ρ).tsubst (TSub.lift σ1)) ((n1.dsubst ρ).tsubst σ1)
            ((s1.dsubst ρ).tsubst σ1) ((m1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1)))
            (.merid a1 (.var i))).dsubst τ)
          (((((m1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst1 (.var i)).tsubst1 a1).dsubst τ) := by
        simp only [Tm.dsubst, Dim.subst, hτi, Tm.tsubst1_dsubst, Tm.dsubst1_dsubst]
        exact Steps.single (.suspRec_merid _ _ _ _ _ j)
      have hStep2 : Steps S
          ((Tm.suspRec ((C2.dsubst ρ).tsubst (TSub.lift σ2)) ((n2.dsubst ρ).tsubst σ2)
            ((s2.dsubst ρ).tsubst σ2) ((m2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2)))
            (.merid a2 (.var i))).dsubst τ)
          (((((m2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))).dsubst1 (.var i)).tsubst1 a2).dsubst τ) := by
        simp only [Tm.dsubst, Dim.subst, hτi, Tm.tsubst1_dsubst, Tm.dsubst1_dsubst]
        exact Steps.single (.suspRec_merid _ _ _ _ _ j)
      exact ⟨_, _, hStep1, hStep2, hRv.res τ (hRv.refl_left hm12), hRv.res τ (hRv.refl_right hm12)⟩
    | zero =>
      rw [hτi] at hRτ
      have hM0_1 : (SuspPer S (RA.res (DSub.comp τ ψ))).rel DSub.id (.merid (a1.dsubst τ) .zero) .north :=
        merid_zero_eq _
      have hM0_2 : (SuspPer S (RA.res (DSub.comp τ ψ))).rel DSub.id (.merid (a2.dsubst τ) .zero) .north :=
        merid_zero_eq _
      obtain ⟨Rn1, hRn1⟩ := hC1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_susp (semTyAt_refl_left hRAτ)) hM0_1)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRn1
      have hEqN1 : Rn1 = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hRn1)
        (semTyAt_mono (Nat.le_max_right lC1 lR) (semTyAt_refl_left hRτ))
      subst hEqN1
      obtain ⟨Rn2, hRn2⟩ := hC2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_susp (semTyAt_refl_right hRAτ)) hM0_2)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRn2
      have hEqN2 : Rn2 = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lR) hRn2)
        (semTyAt_mono (Nat.le_max_right lC2 lR) (semTyAt_refl_right hRτ))
      subst hEqN2
      have hLeft : R.rel τ (((n1.dsubst ρ).tsubst σ1).dsubst τ)
          (((((m1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst1 (.var i)).tsubst1 a1).dsubst τ) := by
        have hΓa1 := ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRAτ)
          (by simpa only [CubPer.res_rel, DSub.id_comp] using hAv.res τ (hAv.refl_left ha))
        have hTy1 : SemTyAt S lC1
            ((((C1.tsubst1 .north).tshift).dsubst (DSub.comp τ ρ)).tsubst (tsubCons (a1.dsubst τ) (TSub.dsubst τ σ1)))
            ((((C1.tsubst1 .north).tshift).dsubst (DSub.comp τ ρ)).tsubst (tsubCons (a1.dsubst τ) (TSub.dsubst τ σ1)))
            (R.res τ) := by
          rw [ty_eval_tshift_tsubst1_closed]; exact semTyAt_refl_right hRn1
        have h0 := hm0 hΦτ hΓa1 hTy1
        rw [tm_eval_merid_dsubst1_const, tm_eval_tshift_cons, CubPer.res_rel_id] at h0
        have hL0 : (((m1.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst
            (TSub.lift (TSub.dshift (TSub.dsubst τ σ1)))).dsubst1 .zero).tsubst1 (a1.dsubst τ) =
            ((((m1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst1 (.var i)).tsubst1 a1).dsubst τ := by
          rw [Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
            DSub.lift_comp, tsub_dsubst_lift_dshift_lift, Dim.subst_var, hτi]
        have hR0 : (n1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) = ((n1.dsubst ρ).tsubst σ1).dsubst τ := by
          rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
        rw [Dim.subst_zero, hL0, hR0] at h0
        exact hRv.sym h0
      have hRight : R.rel τ (((n2.dsubst ρ).tsubst σ2).dsubst τ)
          (((((m2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))).dsubst1 (.var i)).tsubst1 a2).dsubst τ) := by
        have hΓa2 := ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRAτ)
          (by simpa only [CubPer.res_rel, DSub.id_comp] using hAv.res τ (hAv.refl_right ha))
        have hTy2 : SemTyAt S lC2
            ((((C2.tsubst1 .north).tshift).dsubst (DSub.comp τ ρ)).tsubst (tsubCons (a2.dsubst τ) (TSub.dsubst τ σ2)))
            ((((C2.tsubst1 .north).tshift).dsubst (DSub.comp τ ρ)).tsubst (tsubCons (a2.dsubst τ) (TSub.dsubst τ σ2)))
            (R.res τ) := by
          rw [ty_eval_tshift_tsubst1_closed]; exact semTyAt_refl_right hRn2
        have h0 := hm0_2 hΦτ hΓa2 hTy2
        rw [tm_eval_merid_dsubst1_const, tm_eval_tshift_cons, CubPer.res_rel_id] at h0
        have hL0 : (((m2.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst
            (TSub.lift (TSub.dshift (TSub.dsubst τ σ2)))).dsubst1 .zero).tsubst1 (a2.dsubst τ) =
            ((((m2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))).dsubst1 (.var i)).tsubst1 a2).dsubst τ := by
          rw [Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
            DSub.lift_comp, tsub_dsubst_lift_dshift_lift, Dim.subst_var, hτi]
        have hR0 : (n2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2) = ((n2.dsubst ρ).tsubst σ2).dsubst τ := by
          rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
        rw [Dim.subst_zero, hL0, hR0] at h0
        exact hRv.sym h0
      refine ⟨((n1.dsubst ρ).tsubst σ1).dsubst τ, ((n2.dsubst ρ).tsubst σ2).dsubst τ, ?_, ?_, hLeft, hRight⟩
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact (steps_suspRec (Steps.single (.merid_zero _))).trans (Steps.single (.suspRec_north _ _ _ _))
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact (steps_suspRec (Steps.single (.merid_zero _))).trans (Steps.single (.suspRec_north _ _ _ _))
    | one =>
      rw [hτi] at hRτ
      have hM1_1 : (SuspPer S (RA.res (DSub.comp τ ψ))).rel DSub.id (.merid (a1.dsubst τ) .one) .south :=
        merid_one_eq _
      have hM1_2 : (SuspPer S (RA.res (DSub.comp τ ψ))).rel DSub.id (.merid (a2.dsubst τ) .one) .south :=
        merid_one_eq _
      obtain ⟨Rs1, hRs1⟩ := hC1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_susp (semTyAt_refl_left hRAτ)) hM1_1)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRs1
      have hEqS1 : Rs1 = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hRs1)
        (semTyAt_mono (Nat.le_max_right lC1 lR) (semTyAt_refl_left hRτ))
      subst hEqS1
      obtain ⟨Rs2, hRs2⟩ := hC2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_susp (semTyAt_refl_right hRAτ)) hM1_2)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRs2
      have hEqS2 : Rs2 = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lR) hRs2)
        (semTyAt_mono (Nat.le_max_right lC2 lR) (semTyAt_refl_right hRτ))
      subst hEqS2
      have hLeft : R.rel τ (((s1.dsubst ρ).tsubst σ1).dsubst τ)
          (((((m1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst1 (.var i)).tsubst1 a1).dsubst τ) := by
        have hΓa1 := ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRAτ)
          (by simpa only [CubPer.res_rel, DSub.id_comp] using hAv.res τ (hAv.refl_left ha))
        have hTy1 : SemTyAt S lC1
            ((((C1.tsubst1 .south).tshift).dsubst (DSub.comp τ ρ)).tsubst (tsubCons (a1.dsubst τ) (TSub.dsubst τ σ1)))
            ((((C1.tsubst1 .south).tshift).dsubst (DSub.comp τ ρ)).tsubst (tsubCons (a1.dsubst τ) (TSub.dsubst τ σ1)))
            (R.res τ) := by
          rw [ty_eval_tshift_tsubst1_closed]; exact semTyAt_refl_right hRs1
        have h0 := hm1 hΦτ hΓa1 hTy1
        rw [tm_eval_merid_dsubst1_const, tm_eval_tshift_cons, CubPer.res_rel_id] at h0
        have hL0 : (((m1.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst
            (TSub.lift (TSub.dshift (TSub.dsubst τ σ1)))).dsubst1 .one).tsubst1 (a1.dsubst τ) =
            ((((m1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst1 (.var i)).tsubst1 a1).dsubst τ := by
          rw [Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
            DSub.lift_comp, tsub_dsubst_lift_dshift_lift, Dim.subst_var, hτi]
        have hR0 : (s1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) = ((s1.dsubst ρ).tsubst σ1).dsubst τ := by
          rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
        rw [Dim.subst_one, hL0, hR0] at h0
        exact hRv.sym h0
      have hRight : R.rel τ (((s2.dsubst ρ).tsubst σ2).dsubst τ)
          (((((m2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))).dsubst1 (.var i)).tsubst1 a2).dsubst τ) := by
        have hΓa2 := ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRAτ)
          (by simpa only [CubPer.res_rel, DSub.id_comp] using hAv.res τ (hAv.refl_right ha))
        have hTy2 : SemTyAt S lC2
            ((((C2.tsubst1 .south).tshift).dsubst (DSub.comp τ ρ)).tsubst (tsubCons (a2.dsubst τ) (TSub.dsubst τ σ2)))
            ((((C2.tsubst1 .south).tshift).dsubst (DSub.comp τ ρ)).tsubst (tsubCons (a2.dsubst τ) (TSub.dsubst τ σ2)))
            (R.res τ) := by
          rw [ty_eval_tshift_tsubst1_closed]; exact semTyAt_refl_right hRs2
        have h0 := hm1_2 hΦτ hΓa2 hTy2
        rw [tm_eval_merid_dsubst1_const, tm_eval_tshift_cons, CubPer.res_rel_id] at h0
        have hL0 : (((m2.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst
            (TSub.lift (TSub.dshift (TSub.dsubst τ σ2)))).dsubst1 .one).tsubst1 (a2.dsubst τ) =
            ((((m2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))).dsubst1 (.var i)).tsubst1 a2).dsubst τ := by
          rw [Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
            DSub.lift_comp, tsub_dsubst_lift_dshift_lift, Dim.subst_var, hτi]
        have hR0 : (s2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2) = ((s2.dsubst ρ).tsubst σ2).dsubst τ := by
          rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
        rw [Dim.subst_one, hL0, hR0] at h0
        exact hRv.sym h0
      refine ⟨((s1.dsubst ρ).tsubst σ1).dsubst τ, ((s2.dsubst ρ).tsubst σ2).dsubst τ, ?_, ?_, hLeft, hRight⟩
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact (steps_suspRec (Steps.single (.merid_one _))).trans (Steps.single (.suspRec_south _ _ _ _))
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact (steps_suspRec (Steps.single (.merid_one _))).trans (Steps.single (.suspRec_south _ _ _ _))
  · -- fhcom
    intro k ψ X1 X2 r r' φ1 φ2 t1 t2 a1 a2 _ _ hφ ht ha iha hbd1 hbd2
      d n Φ Γ A C1 C2 n1 n2 s1 s2 m1 m2 hA hC hn hs hm hm0 hm1 ρ σ1 σ2 hΦ hΓ hRA lR R hR
    obtain ⟨hm0_2, hm1_2⟩ := tmEqOk_suspRec_boundary_right hA hC hn hs hm hm0 hm1
    have hCn : TyEqOk S Φ Γ (C1.tsubst1 .north) (C2.tsubst1 .north) :=
      tyEqOk_tsubst1 (tyEqOk_susp hA) hC termOk_north
    have hCs : TyEqOk S Φ Γ (C1.tsubst1 .south) (C2.tsubst1 .south) :=
      tyEqOk_tsubst1 (tyEqOk_susp hA) hC termOk_south
    have hCm : TyEqOk S Φ.dshift (.snoc Γ.dshift A.dshift)
        (C1.dshift.tsubst TSub.suspMerid) (C2.dshift.tsubst TSub.suspMerid) :=
      tyEqOk_suspMerid hA hC
    let C1' : Ty k 1 := (C1.dsubst ρ).tsubst (TSub.lift σ1)
    let C2' : Ty k 1 := (C2.dsubst ρ).tsubst (TSub.lift σ2)
    let n1' : Tm k 0 := (n1.dsubst ρ).tsubst σ1
    let n2' : Tm k 0 := (n2.dsubst ρ).tsubst σ2
    let s1' : Tm k 0 := (s1.dsubst ρ).tsubst σ1
    let s2' : Tm k 0 := (s2.dsubst ρ).tsubst σ2
    let m1' : Tm (k + 1) 1 := (m1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))
    let m2' : Tm (k + 1) 1 := (m2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))
    let fill1 : Tm (k + 1) 0 := fhcomFill (.susp X1) r φ1 t1 a1
    let fill2 : Tm (k + 1) 0 := fhcomFill (.susp X2) r φ2 t2 a2
    have hFill : SuspRel S RA (DSub.comp DSub.shift ψ) fill1 fill2 :=
      fhcomFill_susp_ok hAv hφ (fun τ s hτ => (ht τ s hτ).1) ha (fun τ hτ => (hbd1 τ hτ).1)
    have hRAsh : SemTyAt S lA ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
        ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
        (RA.res (DSub.comp DSub.shift ψ)) := by
      have h0 := semTyAt_dsubst DSub.shift hRA
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
    obtain ⟨lC, hC'⟩ := hC
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left ⟨lC, hC'⟩
    obtain ⟨lC2, hC2⟩ := tyEqOk_refl_right ⟨lC, hC'⟩
    have hΦsh := faceSat_mono DSub.shift hΦ
    have hΓsh := ctxRel_res DSub.shift hΓ
    have hFill_per : (SuspPer S (RA.res (DSub.comp DSub.shift ψ))).rel DSub.id fill1 fill2 := by
      rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact hFill
    obtain ⟨RC_line, hC_line⟩ := hC' hΦsh (ctxRel_snoc_ext hΓsh (semTyAt_susp hRAsh) hFill_per)
    have hLineEq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 n) (u : Tm (k + 1) 0),
        (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons u (TSub.dsubst DSub.shift σ)) =
        ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 u := fun C σ u => by
      rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
    rw [hLineEq C1 σ1 fill1, hLineEq C2 σ2 fill2] at hC_line
    have hRCv := semTyAt_valid hC_line
    have hRC_r' : RC_line.res (DSub.single r') = R := by
      have h0 := semTyAt_dsubst (DSub.single r') hC_line
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
      rw [← Tm.dsubst1, ← Tm.dsubst1, fhcomFill_susp_dsubst1, fhcomFill_susp_dsubst1] at h0
      exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
        (semTyAt_mono (Nat.le_max_right lC lR) hR)
    have hTube12 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ1 →
        RC_line.rel (DSub.lift τ)
          ((Tm.suspRec C1'.dshift n1'.dshift s1'.dshift (m1'.dsubst DSub.wk1) t1).dsubst (DSub.lift τ))
          ((Tm.suspRec C2'.dshift n2'.dshift s2'.dshift (m2'.dsubst DSub.wk1) t2).dsubst (DSub.lift τ)) := by
      intro p τ hτ
      have hθ_raw := ht (DSub.comp DSub.shift τ) (.var 0) (cofSat_mono DSub.shift τ φ1 hτ)
      have hθ : SuspRel S RA (DSub.comp (DSub.comp DSub.shift τ) ψ)
          (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) := by
        simpa only [dsubExt_shift_var0_s] using hθ_raw.1
      have hLineτ : SemTyAt S lC
          ((C1'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill1.dsubst (DSub.lift τ)))
          ((C2'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill2.dsubst (DSub.lift τ)))
          (RC_line.res (DSub.lift τ)) := by
        simpa only [Ty.tsubst1_dsubst] using semTyAt_dsubst (DSub.lift τ) hC_line
      have hFill1_t1 : SuspRel S RA (DSub.comp DSub.shift (DSub.comp τ ψ))
          (fill1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) :=
        fhcomFill_susp_face hAv τ hτ (by rw [DSub.comp_assoc]; exact hθ.refl_left) (fun σ hσ => (hbd1 σ hσ).1)
      have hFill2_t2 : SuspRel S RA (DSub.comp DSub.shift (DSub.comp τ ψ))
          (fill2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) :=
        fhcomFill_susp_face hAv τ ((hφ τ).mp hτ) (by rw [DSub.comp_assoc]; exact hθ.refl_right) (fun σ hσ => (hbd2 σ ((hφ σ).mpr hσ)).1)
      have hΦt := faceSat_mono (DSub.comp DSub.shift τ) hΦ
      have hΓt := ctxRel_res (DSub.comp DSub.shift τ) hΓ
      have hRAt : SemTyAt S lA
          ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
          ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
          (RA.res (DSub.comp (DSub.comp DSub.shift τ) ψ)) := by
        have h0 := semTyAt_dsubst (DSub.comp DSub.shift τ) hRA
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
      have hC_eq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 n),
          ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.dsubst (DSub.lift τ) =
          (C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)) := fun C σ => by
        rw [Ty.dshift, Ty.tsubst_dsubst_comm, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, Ty.dsubst_comp,
          tsub_dsubst_comp_s, DSub.shift_lift, TSub.dsubst_lift]
      rw [hC_eq C1 σ1, hC_eq C2 σ2] at hLineτ
      obtain ⟨Rt1, hRt1⟩ := hC1 hΦt (ctxRel_snoc_ext (ctxRel_refl_left hΓt) (semTyAt_susp (semTyAt_refl_left hRAt))
        (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill1_t1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRt1
      have hEq1 : Rt1 = RC_line.res (DSub.lift τ) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRt1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLineτ)
      subst hEq1
      obtain ⟨Rt2, hRt2⟩ := hC2 hΦt (ctxRel_snoc_ext (ctxRel_refl_right hΓt) (semTyAt_susp (semTyAt_refl_right hRAt))
        (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill2_t2))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRt2
      have hEq2 : Rt2 = RC_line.res (DSub.lift τ) :=
        semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lC2 lC) (semTyAt_sym hRt2))
          (semTyAt_mono (Nat.le_max_right lC2 lC) (semTyAt_sym hLineτ))
      subst hEq2
      let lmC := max lC (max lC1 lC2)
      have hT12Ty : SemTyAt S lmC
          (((C1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ1))).tsubst1 (t1.dsubst (DSub.lift τ)))
          (((C2.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ2))).tsubst1 (t2.dsubst (DSub.lift τ)))
          (RC_line.res (DSub.lift τ)) :=
        semTyAt_trans (semTyAt_mono (Nat.le_trans (Nat.le_max_left lC1 lC2) (Nat.le_max_right lC _)) (semTyAt_sym hRt1))
          (semTyAt_trans (semTyAt_mono (Nat.le_max_left lC _) hLineτ)
            (semTyAt_mono (Nat.le_trans (Nat.le_max_right lC1 lC2) (Nat.le_max_right lC _)) hRt2))
      have hCall := hθ_raw.2 hA ⟨lC, hC'⟩ hn hs hm hm0 hm1
        (DSub.comp (DSub.comp DSub.shift τ) ρ)
        (TSub.dsubst (DSub.comp DSub.shift τ) σ1) (TSub.dsubst (DSub.comp DSub.shift τ) σ2)
        hΦt hΓt hRAt (by simpa only [dsubExt_shift_var0_s] using hT12Ty)
      rw [CubPer.res_rel_id] at hCall
      simpa only [dsubExt_shift_var0_s, C1', C2', n1', n2', s1', s2', m1', m2',
        suspRec_dshift_dsubst_lift] using hCall
    have hCap12 : RC_line.rel (DSub.single r) (.suspRec C1' n1' s1' m1' a1) (.suspRec C2' n2' s2' m2' a2) := by
      have hLine_r : SemTyAt S lC (C1'.tsubst1 (fill1.dsubst1 r)) (C2'.tsubst1 (fill2.dsubst1 r))
          (RC_line.res (DSub.single r)) := by
        simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] using
          semTyAt_dsubst (DSub.single r) hC_line
      obtain ⟨Ra1, hRa1⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_susp (semTyAt_refl_left hRA))
        (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact fhcomFill_susp_at_r (A := X1) (r := r) (φ := φ1) (t := t1) hAv ha.refl_left))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
      have hEq1 : Ra1 = RC_line.res (DSub.single r) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRa1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLine_r)
      subst hEq1
      obtain ⟨Ra2, hRa2⟩ := hC2 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_susp (semTyAt_refl_right hRA))
        (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact fhcomFill_susp_at_r (A := X2) (r := r) (φ := φ2) (t := t2) hAv ha.refl_right))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
      have hEq2 : Ra2 = RC_line.res (DSub.single r) :=
        semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lC2 lC) (semTyAt_sym hRa2))
          (semTyAt_mono (Nat.le_max_right lC2 lC) (semTyAt_sym hLine_r))
      subst hEq2
      let lmC := max lC (max lC1 lC2)
      have hCa : SemTyAt S lmC (C1'.tsubst1 a1) (C2'.tsubst1 a2) (RC_line.res (DSub.single r)) :=
        semTyAt_trans (semTyAt_mono (Nat.le_trans (Nat.le_max_left lC1 lC2) (Nat.le_max_right lC _)) (semTyAt_sym hRa1))
          (semTyAt_trans (semTyAt_mono (Nat.le_max_left lC _) hLine_r)
            (semTyAt_mono (Nat.le_trans (Nat.le_max_right lC1 lC2) (Nat.le_max_right lC _)) hRa2))
      have hCall := iha hA ⟨lC, hC'⟩ hn hs hm hm0 hm1 ρ σ1 σ2 hΦ hΓ hRA hCa
      simpa only [CubPer.res_rel_id] using hCall
    have hCompat1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ1 →
        RC_line.rel (DSub.comp τ (DSub.single r))
          (((Tm.suspRec C1'.dshift n1'.dshift s1'.dshift (m1'.dsubst DSub.wk1) t1).dsubst1 r).dsubst τ)
          ((Tm.suspRec C1' n1' s1' m1' a1).dsubst τ) := by
      intro p τ hτ
      have hLine_rτ : SemTyAt S lC
          ((C1'.dsubst τ).tsubst1 ((fill1.dsubst1 r).dsubst τ))
          ((C1'.dsubst τ).tsubst1 ((fill1.dsubst1 r).dsubst τ))
          (RC_line.res (DSub.comp τ (DSub.single r))) := by
        have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single r)) (semTyAt_refl_left hC_line)
        simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
          DSub.single_shift, DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h0
      have hC1_eq : C1'.dsubst τ = (C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1)) := by
        simp only [C1', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
      rw [hC1_eq] at hLine_rτ
      have hΦτ := faceSat_mono τ hΦ
      have hΓ1τ := ctxRel_refl_left (ctxRel_res τ hΓ)
      have hRA1τ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (RA.res (DSub.comp τ ψ)) := by
        have h0 := semTyAt_dsubst τ (semTyAt_refl_left hRA)
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
      obtain ⟨Ra1, hRa1⟩ := hC1 hΦτ (ctxRel_snoc_ext hΓ1τ (semTyAt_susp hRA1τ)
        (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact (fhcomFill_susp_at_r (A := X1) (r := r) (φ := φ1) (t := t1) hAv ha.refl_left).res hAv τ))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
      have hEq1 : Ra1 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRa1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLine_rτ)
      subst hEq1
      obtain ⟨Rta1, hRta1⟩ := hC1 hΦτ (ctxRel_snoc_ext hΓ1τ (semTyAt_susp hRA1τ)
        (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact (hbd1 τ hτ).1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRta1
      have hEq2 : Rta1 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_right hRta1 (semTyAt_refl_right hRa1)
      subst hEq2
      have hCall := (hbd1 τ hτ).2 hA (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hn)
        (tmEqOk_refl_left hs) (tmEqOk_refl_left hm) hm0 hm1
        (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) hΦτ hΓ1τ hRA1τ hRta1
      rw [CubPer.res_rel_id] at hCall
      simpa only [suspRec_dshift_dsubst1, C1', n1', s1', m1', suspRec_dsubst_eval] using hCall
    have hCompat2 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ2 →
        RC_line.rel (DSub.comp τ (DSub.single r))
          (((Tm.suspRec C2'.dshift n2'.dshift s2'.dshift (m2'.dsubst DSub.wk1) t2).dsubst1 r).dsubst τ)
          ((Tm.suspRec C2' n2' s2' m2' a2).dsubst τ) := by
      intro p τ hτ2
      have hτ := (hφ τ).mpr hτ2
      have hLine_rτ : SemTyAt S lC
          ((C2'.dsubst τ).tsubst1 ((fill2.dsubst1 r).dsubst τ))
          ((C2'.dsubst τ).tsubst1 ((fill2.dsubst1 r).dsubst τ))
          (RC_line.res (DSub.comp τ (DSub.single r))) := by
        have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single r)) (semTyAt_refl_right hC_line)
        simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
          DSub.single_shift, DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h0
      have hC2_eq : C2'.dsubst τ = (C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2)) := by
        simp only [C2', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
      rw [hC2_eq] at hLine_rτ
      have hΦτ := faceSat_mono τ hΦ
      have hΓ2τ := ctxRel_refl_right (ctxRel_res τ hΓ)
      have hRA2τ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
          ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res (DSub.comp τ ψ)) := by
        have h0 := semTyAt_dsubst τ (semTyAt_refl_right hRA)
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
      obtain ⟨Ra2, hRa2⟩ := hC2 hΦτ (ctxRel_snoc_ext hΓ2τ (semTyAt_susp hRA2τ)
        (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact (fhcomFill_susp_at_r (A := X2) (r := r) (φ := φ2) (t := t2) hAv ha.refl_right).res hAv τ))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
      have hEq1 : Ra2 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lC) hRa2)
          (semTyAt_mono (Nat.le_max_right lC2 lC) hLine_rτ)
      subst hEq1
      obtain ⟨Rta2, hRta2⟩ := hC2 hΦτ (ctxRel_snoc_ext hΓ2τ (semTyAt_susp hRA2τ)
        (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact (hbd2 τ hτ).1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRta2
      have hEq2 : Rta2 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_right hRta2 (semTyAt_refl_right hRa2)
      subst hEq2
      have hCall := (hbd2 τ hτ).2 hA (tyEqOk_refl_right ⟨lC, hC'⟩)
        (tmEqOk_conv (tmEqOk_refl_right hn) hCn)
        (tmEqOk_conv (tmEqOk_refl_right hs) hCs)
        (tmEqOk_conv (tmEqOk_refl_right hm) hCm)
        hm0_2 hm1_2
        (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) hΦτ hΓ2τ hRA2τ hRta2
      rw [CubPer.res_rel_id] at hCall
      simpa only [suspRec_dshift_dsubst1, C2', n2', s2', m2', suspRec_dsubst_eval] using hCall
    have hRed12 : RC_line.rel (DSub.single r')
        (suspRecFhcomReduct X1 C1' n1' s1' m1' r r' φ1 t1 a1)
        (suspRecFhcomReduct X2 C2' n2' s2' m2' r r' φ2 t2 a2) :=
      KanTy.com hC_line (semTyAt_kanTy lC hC_line) r r' φ1 φ2 _ _ _ _ hφ hTube12 hCap12 hCompat1
    have hLeft := suspRec_fhcom_step_left (semTyAt_refl_left hC_line) hRed12
      (hRCv.refl_left hCap12) (fun τ hτ => hRCv.refl_left (hTube12 τ hτ)) hCompat1
    have hRight := suspRec_fhcom_step_left (semTyAt_refl_right hC_line) (hRCv.refl_right hRed12)
      (hRCv.refl_right hCap12) (fun τ hτ => hRCv.refl_right (hTube12 τ ((hφ τ).mpr hτ))) hCompat2
    have hFin := hRCv.trans hLeft (hRCv.sym hRight)
    rw [← CubPer.res_rel_id, hRC_r'] at hFin
    exact hFin
  · -- coh_exp
    intro k ψ v1 v2 v1' v2' hv' ih' hexp
      d n Φ Γ A C1 C2 n1 n2 s1 s2 m1 m2 hA hC hn hs hm hm0 hm1 ρ σ1 σ2 hΦ hΓ hRA lR R hR
    have hRv := semTyAt_valid hR
    obtain ⟨hm0_2, hm1_2⟩ := tmEqOk_suspRec_boundary_right hA hC hn hs hm hm0 hm1
    have hCn : TyEqOk S Φ Γ (C1.tsubst1 .north) (C2.tsubst1 .north) :=
      tyEqOk_tsubst1 (tyEqOk_susp hA) hC termOk_north
    have hCs : TyEqOk S Φ Γ (C1.tsubst1 .south) (C2.tsubst1 .south) :=
      tyEqOk_tsubst1 (tyEqOk_susp hA) hC termOk_south
    have hCm : TyEqOk S Φ.dshift (.snoc Γ.dshift A.dshift)
        (C1.dshift.tsubst TSub.suspMerid) (C2.dshift.tsubst TSub.suspMerid) :=
      tyEqOk_suspMerid hA hC
    obtain ⟨lC, hC'⟩ := hC
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left ⟨lC, hC'⟩
    obtain ⟨lC2, hC2⟩ := tyEqOk_refl_right ⟨lC, hC'⟩
    have hv1_eq : (SuspPer S (RA.res ψ)).rel DSub.id v1 v1' := by
      rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]
      refine SuspRel.coh_exp hv'.refl_left fun τ => ?_
      obtain ⟨u1, _, hs1τ, _, hu1τ, _, _, _⟩ := hexp τ
      exact .mk hs1τ .refl hu1τ (hv'.res hAv τ).refl_left
    have hv2_eq : (SuspPer S (RA.res ψ)).rel DSub.id v2 v2' := by
      rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]
      refine SuspRel.coh_exp hv'.refl_right fun τ => ?_
      obtain ⟨_, u2, _, hs2τ, _, _, hu2τ, _⟩ := hexp τ
      exact .mk hs2τ .refl hu2τ (hv'.res hAv τ).refl_right
    obtain ⟨Rv1, hRv1⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_susp (semTyAt_refl_left hRA)) hv1_eq)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRv1
    have hEq1 : Rv1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hRv1)
      (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
    subst Rv1
    obtain ⟨Rv2, hRv2⟩ := hC2 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_susp (semTyAt_refl_right hRA)) hv2_eq)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRv2
    have hEq2 : Rv2 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lR) hRv2)
      (semTyAt_mono (Nat.le_max_right lC2 lR) (semTyAt_refl_right hR))
    subst Rv2
    let lmR := max lR (max lC1 lC2)
    have hR' : SemTyAt S lmR
        (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 v1')
        (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 v2') R :=
      semTyAt_trans (semTyAt_mono (Nat.le_trans (Nat.le_max_left lC1 lC2) (Nat.le_max_right lR _)) (semTyAt_sym hRv1))
        (semTyAt_trans (semTyAt_mono (Nat.le_max_left lR _) hR)
          (semTyAt_mono (Nat.le_trans (Nat.le_max_right lC1 lC2) (Nat.le_max_right lR _)) hRv2))
    have hTarget := ih' hA ⟨lC, hC'⟩ hn hs hm hm0 hm1 ρ σ1 σ2 hΦ hΓ hRA hR'
    refine hRv.coh_exp hTarget fun {p} τ => ?_
    obtain ⟨w1, w2, hs1, hs2, hw1, ihw1, hw2, ihw2⟩ := hexp τ
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hRAτ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res (DSub.comp τ ψ)) := by
      have h0 := semTyAt_dsubst τ hRA
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
    have hR1τ : SemTyAt S lmR
        (((C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (v1'.dsubst τ))
        (((C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (v1'.dsubst τ))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_left hR')
      rw [Ty.tsubst1_dsubst] at h0
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨Rw1, hRw1⟩ := hC1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_susp (semTyAt_refl_left hRAτ))
      (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact hw1))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRw1
    have hEqw1 : Rw1 = R.res τ :=
      semTyAt_unique_right (semTyAt_mono (Nat.le_max_left lC1 lmR) hRw1)
        (semTyAt_mono (Nat.le_max_right lC1 lmR) hR1τ)
    subst hEqw1
    have hL := ihw1 hA (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hn) (tmEqOk_refl_left hs)
      (tmEqOk_refl_left hm) hm0 hm1
      (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) hΦτ (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRAτ) hRw1
    have hR2τ : SemTyAt S lmR
        (((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (v2'.dsubst τ))
        (((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (v2'.dsubst τ))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_right hR')
      rw [Ty.tsubst1_dsubst] at h0
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨Rw2, hRw2⟩ := hC2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_susp (semTyAt_refl_right hRAτ))
      (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact hw2))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRw2
    have hEqw2 : Rw2 = R.res τ :=
      semTyAt_unique_right (semTyAt_mono (Nat.le_max_left lC2 lmR) hRw2)
        (semTyAt_mono (Nat.le_max_right lC2 lmR) hR2τ)
    subst hEqw2
    have hRhs := ihw2 hA (tyEqOk_refl_right ⟨lC, hC'⟩)
      (tmEqOk_conv (tmEqOk_refl_right hn) hCn)
      (tmEqOk_conv (tmEqOk_refl_right hs) hCs)
      (tmEqOk_conv (tmEqOk_refl_right hm) hCm)
      hm0_2 hm1_2
      (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) hΦτ (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRAτ) hRw2
    rw [CubPer.res_rel_id] at hL hRhs
    refine ⟨_, _, steps_suspRec hs1, steps_suspRec hs2, ?_, ?_⟩
    · simpa only [suspRec_dsubst_eval, DSub.comp_id, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
        TSub.dsubst_lift, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, tsub_dsubst_lift_dshift_s,
        DSub.lift_comp] using hL
    · simpa only [suspRec_dsubst_eval, DSub.comp_id, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
        TSub.dsubst_lift, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, tsub_dsubst_lift_dshift_s,
        DSub.lift_comp] using hRhs
  · -- sym
    intro k ψ v1 v2 _ ih d n Φ Γ A C1 C2 n1 n2 s1 s2 m1 m2 hA hC hn hs hm hm0 hm1 ρ σ1 σ2 hΦ hΓ hRA lR R hR
    obtain ⟨hm0_2, hm1_2⟩ := tmEqOk_suspRec_boundary_right hA hC hn hs hm hm0 hm1
    have hCn : TyEqOk S Φ Γ (C1.tsubst1 .north) (C2.tsubst1 .north) :=
      tyEqOk_tsubst1 (tyEqOk_susp hA) hC termOk_north
    have hCs : TyEqOk S Φ Γ (C1.tsubst1 .south) (C2.tsubst1 .south) :=
      tyEqOk_tsubst1 (tyEqOk_susp hA) hC termOk_south
    have hCm : TyEqOk S Φ.dshift (.snoc Γ.dshift A.dshift)
        (C1.dshift.tsubst TSub.suspMerid) (C2.dshift.tsubst TSub.suspMerid) :=
      tyEqOk_suspMerid hA hC
    exact (semTyAt_valid hR).sym (ih hA (tyEqOk_sym hC)
      (tmEqOk_conv (tmEqOk_sym hn) hCn)
      (tmEqOk_conv (tmEqOk_sym hs) hCs)
      (tmEqOk_conv (tmEqOk_sym hm) hCm)
      hm0_2 hm1_2 ρ σ2 σ1 hΦ (ctxRel_sym hΓ) (semTyAt_sym hRA) (semTyAt_sym hR))
  · -- trans
    intro k ψ v1 v2 v3 hv12 _ ih12 ih23 d n Φ Γ A C1 C2 n1 n2 s1 s2 m1 m2 hA hC hn hs hm hm0 hm1 ρ σ1 σ2 hΦ hΓ hRA lR R hR
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left hC
    obtain ⟨Rmid, hRmid⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_susp (semTyAt_refl_left hRA))
      (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact hv12))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid
    have hEq : Rmid = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hRmid)
      (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
    subst Rmid
    have hR23 : SemTyAt S (max lC1 lR)
        (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 v2)
        (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 v3) R :=
      semTyAt_trans (semTyAt_mono (Nat.le_max_left lC1 lR) (semTyAt_sym hRmid))
        (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
    have h1 := ih12 hA (tyEqOk_refl_left hC) (tmEqOk_refl_left hn) (tmEqOk_refl_left hs)
      (tmEqOk_refl_left hm) hm0 hm1 ρ σ1 σ1 hΦ (ctxRel_refl_left hΓ) (semTyAt_refl_left hRA) hRmid
    have h2 := ih23 hA hC hn hs hm hm0 hm1 ρ σ1 σ2 hΦ hΓ hRA hR23
    exact (semTyAt_valid hR).trans h1 h2

theorem tmEqOk_suspRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {C1 C2 : Ty d (n + 1)} {n1 n2 s1 s2 : Tm d n} {m1 m2 : Tm (d + 1) (n + 1)} {x1 x2 : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hC : TyEqOk S Φ (.snoc Γ (.susp A)) C1 C2)
    (hn : TmEqOk S Φ Γ n1 n2 (C1.tsubst1 .north))
    (hs : TmEqOk S Φ Γ s1 s2 (C1.tsubst1 .south))
    (hm : TmEqOk S Φ.dshift (.snoc Γ.dshift A.dshift) m1 m2 (C1.dshift.tsubst TSub.suspMerid))
    (hm0 : TmEqOk S Φ (.snoc Γ A) (m1.dsubst1 .zero) n1.tshift (C1.tsubst1 .north).tshift)
    (hm1 : TmEqOk S Φ (.snoc Γ A) (m1.dsubst1 .one) s1.tshift (C1.tsubst1 .south).tshift)
    (hx : TmEqOk S Φ Γ x1 x2 (.susp A)) :
    TmEqOk S Φ Γ (.suspRec C1 n1 s1 m1 x1) (.suspRec C2 n2 s2 m2 x2) (C1.tsubst1 x1) := by
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  have hx' : SuspRel S RA DSub.id ((x1.dsubst ρ).tsubst σ1) ((x2.dsubst ρ).tsubst σ2) :=
    hx hΦ hΓ (semTyAt_susp hRA)
  obtain ⟨RC, hRC⟩ := hC' hΦ (ctxRel_snoc_ext hΓ (semTyAt_susp hRA) hx')
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRC
  rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
  have hEq : RC = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC l) hRC)
    (semTyAt_mono (Nat.le_max_right lC l) hR)
  subst RC
  exact suspRec_ind_ok (semTyAt_valid hRA) hx' ⟨lA, hA'⟩ ⟨lC, hC'⟩ hn hs hm hm0 hm1
    ρ σ1 σ2 hΦ hΓ (by rwa [CubPer.res_id]) hRC

theorem tmEqOk_suspRec_north {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {nT sT : Tm d n} {mT : Tm (d + 1) (n + 1)}
    (hn : TermOk S Φ Γ nT (C.tsubst1 .north)) :
    TmEqOk S Φ Γ (.suspRec C nT sT mT .north) nT (C.tsubst1 .north) := by
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  exact (semTyAt_valid hR).coh_exp_step_left (hn hΦ hΓ hR) fun _ => Steps.single (.suspRec_north _ _ _ _)

theorem tmEqOk_suspRec_south {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {nT sT : Tm d n} {mT : Tm (d + 1) (n + 1)}
    (hs : TermOk S Φ Γ sT (C.tsubst1 .south)) :
    TmEqOk S Φ Γ (.suspRec C nT sT mT .south) sT (C.tsubst1 .south) := by
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  exact (semTyAt_valid hR).coh_exp_step_left (hs hΦ hΓ hR) fun _ => Steps.single (.suspRec_south _ _ _ _)

theorem tmEqOk_suspRec_merid {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {C : Ty d (n + 1)} {nT sT : Tm d n} {mT : Tm (d + 1) (n + 1)} {a : Tm d n} (r : Dim d)
    (hA : TyOk S Φ Γ A)
    (hC : TyOk S Φ (.snoc Γ (.susp A)) C)
    (hm : TermOk S Φ.dshift (.snoc Γ.dshift A.dshift) mT (C.dshift.tsubst TSub.suspMerid))
    (hm0 : TmEqOk S Φ (.snoc Γ A) (mT.dsubst1 .zero) nT.tshift (C.tsubst1 .north).tshift)
    (hm1 : TmEqOk S Φ (.snoc Γ A) (mT.dsubst1 .one) sT.tshift (C.tsubst1 .south).tshift)
    (ha : TermOk S Φ Γ a A) :
    TmEqOk S Φ Γ (.suspRec C nT sT mT (.merid a r)) ((mT.dsubst1 r).tsubst1 a) (C.tsubst1 (.merid a r)) := by
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  have hRv := semTyAt_valid hR
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  have hAv := semTyAt_valid hRA
  have ha12 := ha hΦ hΓ hRA
  have hΦm : FaceSat (dsubExt ρ (r.subst ρ)) Φ.dshift := by
    rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact hΦ
  have hΓm : CtxRel S (.snoc Γ.dshift A.dshift) (dsubExt ρ (r.subst ρ))
      (tsubCons ((a.dsubst ρ).tsubst σ1) σ1) (tsubCons ((a.dsubst ρ).tsubst σ2) σ2) :=
    ctxRel_snoc_ext (by rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact hΓ)
      (by simpa only [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using hRA) ha12
  have hRm : SemTyAt S lR
      (((C.dshift.tsubst TSub.suspMerid).dsubst (dsubExt ρ (r.subst ρ))).tsubst (tsubCons ((a.dsubst ρ).tsubst σ1) σ1))
      (((C.dshift.tsubst TSub.suspMerid).dsubst (dsubExt ρ (r.subst ρ))).tsubst (tsubCons ((a.dsubst ρ).tsubst σ2) σ2)) R := by
    rw [ty_eval_suspMerid, ty_eval_suspMerid, dsubExt_comp_shift, dsubExt_zero]
    simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hR
  have hmr := hm hΦm hΓm hRm
  have hSubM : ∀ (σ : TSub k 0 n),
      (mT.dsubst (dsubExt ρ (r.subst ρ))).tsubst (tsubCons ((a.dsubst ρ).tsubst σ) σ) =
      (((mT.dsubst1 r).tsubst1 a).dsubst ρ).tsubst σ := fun σ => by
    rw [tm_eval_tsubst1, tm_tsubst_cons, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single]
  rw [hSubM σ1, hSubM σ2] at hmr
  refine hRv.coh_exp_left hmr fun {p} τ => ?_
  have hΦτ := faceSat_mono τ hΦ
  have hΓτ := ctxRel_res τ hΓ
  have hRAτ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
      ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
    have h0 := semTyAt_dsubst τ hRA
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
  have hRτ : SemTyAt S lR
      (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1
        (.merid (((a.dsubst ρ).tsubst σ1).dsubst τ) ((r.subst ρ).subst τ)))
      (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1
        (.merid (((a.dsubst ρ).tsubst σ2).dsubst τ) ((r.subst ρ).subst τ)))
      (R.res τ) := by
    have h0 := semTyAt_dsubst τ hR
    rw [ty_eval_tsubst1, ty_eval_tsubst1, Ty.tsubst1_dsubst, Ty.tsubst1_dsubst] at h0
    simpa only [Tm.dsubst, Tm.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
  cases hrt : (r.subst ρ).subst τ with
  | var j =>
    refine ⟨((((mT.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst (DSub.lift τ)).dsubst1 (.var j)).tsubst1
      (((a.dsubst ρ).tsubst σ1).dsubst τ), ?_, ?_⟩
    · simp only [Tm.dsubst, Tm.tsubst, hrt]
      exact Steps.single (.suspRec_merid _ _ _ _ _ j)
    · have hM_eq : ((((mT.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst (DSub.lift τ)).dsubst1 (.var j)).tsubst1
          (((a.dsubst ρ).tsubst σ1).dsubst τ) =
          ((((mT.dsubst1 r).tsubst1 a).dsubst ρ).tsubst σ1).dsubst τ := by
        rw [← hSubM σ1, tm_eval_merid_dsubst1_tsubst1, Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, hrt]
      rw [hM_eq]
      exact hRv.res τ (hRv.refl_left hmr)
  | zero =>
    rw [hrt] at hRτ
    have hM0 : (SuspPer S (RA.res τ)).rel DSub.id (.merid (((a.dsubst ρ).tsubst σ1).dsubst τ) .zero) .north :=
      merid_zero_eq _
    obtain ⟨Rn, hRn⟩ := hC' hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_susp (semTyAt_refl_left hRAτ)) hM0)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRn
    have hEq : Rn = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) hRn)
      (semTyAt_mono (Nat.le_max_right lC lR) (semTyAt_refl_left hRτ))
    subst hEq
    have hN : R.rel τ (((nT.dsubst ρ).tsubst σ1).dsubst τ)
        (((((mT.dsubst1 r).tsubst1 a).dsubst ρ).tsubst σ1).dsubst τ) := by
      have hΓa := ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRAτ)
        (by simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using hAv.res τ (hAv.refl_left ha12))
      have hTy : SemTyAt S lC
          ((((C.tsubst1 .north).tshift).dsubst (DSub.comp τ ρ)).tsubst
            (tsubCons (((a.dsubst ρ).tsubst σ1).dsubst τ) (TSub.dsubst τ σ1)))
          ((((C.tsubst1 .north).tshift).dsubst (DSub.comp τ ρ)).tsubst
            (tsubCons (((a.dsubst ρ).tsubst σ1).dsubst τ) (TSub.dsubst τ σ1)))
          (R.res τ) := by
        rw [ty_eval_tshift_tsubst1_closed]; exact semTyAt_refl_right hRn
      have h0 := hm0 hΦτ hΓa hTy
      rw [tm_eval_merid_dsubst1_const, tm_eval_tshift_cons, CubPer.res_rel_id] at h0
      have hL0 : (((mT.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst
          (TSub.lift (TSub.dshift (TSub.dsubst τ σ1)))).dsubst1 .zero).tsubst1 (((a.dsubst ρ).tsubst σ1).dsubst τ) =
          ((((mT.dsubst1 r).tsubst1 a).dsubst ρ).tsubst σ1).dsubst τ := by
        rw [← hSubM σ1, tm_eval_merid_dsubst1_tsubst1, Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, hrt]
        simp only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, DSub.lift_comp, TSub.dsubst_lift,
          tsub_dsubst_lift_dshift_s]
      have hR0 : (nT.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) = ((nT.dsubst ρ).tsubst σ1).dsubst τ := by
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
      rw [Dim.subst_zero, hL0, hR0] at h0
      exact hRv.sym h0
    refine ⟨((nT.dsubst ρ).tsubst σ1).dsubst τ, ?_, hN⟩
    simp only [Tm.dsubst, Tm.tsubst, hrt]
    exact (steps_suspRec (Steps.single (.merid_zero _))).trans (Steps.single (.suspRec_north _ _ _ _))
  | one =>
    rw [hrt] at hRτ
    have hM1 : (SuspPer S (RA.res τ)).rel DSub.id (.merid (((a.dsubst ρ).tsubst σ1).dsubst τ) .one) .south :=
      merid_one_eq _
    obtain ⟨Rs, hRs⟩ := hC' hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_susp (semTyAt_refl_left hRAτ)) hM1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRs
    have hEq : Rs = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) hRs)
      (semTyAt_mono (Nat.le_max_right lC lR) (semTyAt_refl_left hRτ))
    subst hEq
    have hS : R.rel τ (((sT.dsubst ρ).tsubst σ1).dsubst τ)
        (((((mT.dsubst1 r).tsubst1 a).dsubst ρ).tsubst σ1).dsubst τ) := by
      have hΓa := ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRAτ)
        (by simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using hAv.res τ (hAv.refl_left ha12))
      have hTy : SemTyAt S lC
          ((((C.tsubst1 .south).tshift).dsubst (DSub.comp τ ρ)).tsubst
            (tsubCons (((a.dsubst ρ).tsubst σ1).dsubst τ) (TSub.dsubst τ σ1)))
          ((((C.tsubst1 .south).tshift).dsubst (DSub.comp τ ρ)).tsubst
            (tsubCons (((a.dsubst ρ).tsubst σ1).dsubst τ) (TSub.dsubst τ σ1)))
          (R.res τ) := by
        rw [ty_eval_tshift_tsubst1_closed]; exact semTyAt_refl_right hRs
      have h0 := hm1 hΦτ hΓa hTy
      rw [tm_eval_merid_dsubst1_const, tm_eval_tshift_cons, CubPer.res_rel_id] at h0
      have hL0 : (((mT.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst
          (TSub.lift (TSub.dshift (TSub.dsubst τ σ1)))).dsubst1 .one).tsubst1 (((a.dsubst ρ).tsubst σ1).dsubst τ) =
          ((((mT.dsubst1 r).tsubst1 a).dsubst ρ).tsubst σ1).dsubst τ := by
        rw [← hSubM σ1, tm_eval_merid_dsubst1_tsubst1, Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, hrt]
        simp only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, DSub.lift_comp, TSub.dsubst_lift,
          tsub_dsubst_lift_dshift_s]
      have hR0 : (sT.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) = ((sT.dsubst ρ).tsubst σ1).dsubst τ := by
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
      rw [Dim.subst_one, hL0, hR0] at h0
      exact hRv.sym h0
    refine ⟨((sT.dsubst ρ).tsubst σ1).dsubst τ, ?_, hS⟩
    simp only [Tm.dsubst, Tm.tsubst, hrt]
    exact (steps_suspRec (Steps.single (.merid_one _))).trans (Steps.single (.suspRec_south _ _ _ _))

set_option maxHeartbeats 800000 in
theorem tmEqOk_suspRec_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {C : Ty d (n + 1)} {nT sT : Tm d n} {mT : Tm (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hC : TyOk S Φ (.snoc Γ (.susp A)) C)
    (hn : TermOk S Φ Γ nT (C.tsubst1 .north))
    (hs : TermOk S Φ Γ sT (C.tsubst1 .south))
    (hm : TermOk S Φ.dshift (.snoc Γ.dshift A.dshift) mT (C.dshift.tsubst TSub.suspMerid))
    (hm0 : TmEqOk S Φ (.snoc Γ A) (mT.dsubst1 .zero) nT.tshift (C.tsubst1 .north).tshift)
    (hm1 : TmEqOk S Φ (.snoc Γ A) (mT.dsubst1 .one) sT.tshift (C.tsubst1 .south).tshift)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.susp A.dshift))
    (ha : TermOk S Φ Γ a (.susp A))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) a (.susp A)) :
    TmEqOk S Φ Γ (.suspRec C nT sT mT (.fhcom (.susp A) r r' φ t a))
      (suspRecFhcomReduct A C nT sT mT r r' φ t a) (C.tsubst1 (.fhcom (.susp A) r r' φ t a)) := by
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  have hAv := semTyAt_valid hRA
  let A1' : Ty k 0 := (A.dsubst ρ).tsubst σ1
  let A2' : Ty k 0 := (A.dsubst ρ).tsubst σ2
  let C1' : Ty k 1 := (C.dsubst ρ).tsubst (TSub.lift σ1)
  let C2' : Ty k 1 := (C.dsubst ρ).tsubst (TSub.lift σ2)
  let n1' : Tm k 0 := (nT.dsubst ρ).tsubst σ1
  let n2' : Tm k 0 := (nT.dsubst ρ).tsubst σ2
  let s1' : Tm k 0 := (sT.dsubst ρ).tsubst σ1
  let s2' : Tm k 0 := (sT.dsubst ρ).tsubst σ2
  let m1' : Tm (k + 1) 1 := (mT.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))
  let m2' : Tm (k + 1) 1 := (mT.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))
  let t1 : Tm (k + 1) 0 := (t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)
  let t2 : Tm (k + 1) 0 := (t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  let a1 : Tm k 0 := (a.dsubst ρ).tsubst σ1
  let a2 : Tm k 0 := (a.dsubst ρ).tsubst σ2
  let rk : Dim k := r.subst ρ
  let rk' : Dim k := r'.subst ρ
  let φk : Cof k := φ.dsubst ρ
  have ha12 : SuspRel S RA DSub.id a1 a2 := ha hΦ hΓ (semTyAt_susp hRA)
  have ht12 : ∀ {p : Nat} (τ : DSub p k) (s : Dim p), CofSat τ φk →
      SuspRel S RA (DSub.comp τ DSub.id) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) := by
    intro p τ s hτ
    have hΦ' : FaceSat (dsubExt (DSub.comp τ ρ) s) (φ.dshift :: Φ.dshift) := by
      refine faceSat_cons ?_ fun ψ hψ => ?_
      · rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]; rwa [cofSat_dsubst] at hτ
      · obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
        rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]
        exact faceSat_mono τ hΦ χ hχ
    have hΓ' : CtxRel S Γ.dshift (dsubExt (DSub.comp τ ρ) s) (TSub.dsubst τ σ1) (TSub.dsubst τ σ2) := by
      rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact ctxRel_res τ hΓ
    have hAτ : SemTyAt S lA
        (((Ty.susp A.dshift).dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ1))
        (((Ty.susp A.dshift).dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2))
        (SuspPer S (RA.res τ)) := by
      have h0 := semTyAt_dsubst τ hRA
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at h0
      simpa only [Ty.dsubst, Ty.tsubst, Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using semTyAt_susp h0
    have h0 := ht hΦ' hΓ' hAτ
    have hE : ∀ (σ : TSub k 0 n),
        (t.dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ) =
        ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst (dsubExt τ s) := fun σ => by
      rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, dsubExt_comp_lift]
      congr 1; funext x
      simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsub_dsubExt_comp_shift]
    rw [hE σ1, hE σ2, ← suspPer_res, CubPer.res_rel, DSub.id_comp] at h0
    rwa [DSub.comp_id]
  have hbd1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      SuspRel S RA (DSub.comp τ DSub.id) ((t1.dsubst1 rk).dsubst τ) (a1.dsubst τ) := by
    intro p τ hτ
    have hΦτ : FaceSat (DSub.comp τ ρ) (φ :: Φ) :=
      faceSat_cons (by rwa [cofSat_dsubst] at hτ) (faceSat_mono τ hΦ)
    have hAτ : SemTyAt S lA
        (((Ty.susp A).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.susp A).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (SuspPer S (RA.res τ)) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_left hRA)
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at h0
      exact semTyAt_susp h0
    have h0 := hbd hΦτ (ctxRel_refl_left (ctxRel_res τ hΓ)) hAτ
    have hL : ((t.dsubst1 r).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) =
        (t1.dsubst1 rk).dsubst τ := by
      rw [tm_eval_dsubst1, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
        DSub.lift_comp, tsub_dsubst_lift_dshift_s, ← Dim.subst_comp]
    have hR0 : (a.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) = a1.dsubst τ := by
      rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
    rw [hL, hR0, ← suspPer_res, CubPer.res_rel, DSub.id_comp] at h0
    rwa [DSub.comp_id]
  let fill1 : Tm (k + 1) 0 := fhcomFill (.susp A1') rk φk t1 a1
  let fill2 : Tm (k + 1) 0 := fhcomFill (.susp A2') rk φk t2 a2
  have hFill : SuspRel S RA (DSub.comp DSub.shift DSub.id) fill1 fill2 :=
    fhcomFill_susp_ok hAv (fun _ => Iff.rfl) ht12 ha12 hbd1
  have hΦsh := faceSat_mono DSub.shift hΦ
  have hΓsh := ctxRel_res DSub.shift hΓ
  have hRAsh : SemTyAt S lA ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
      ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2)) (RA.res DSub.shift) := by
    have h0 := semTyAt_dsubst DSub.shift hRA
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
  obtain ⟨RC_line, hC_line⟩ := hC' hΦsh (ctxRel_snoc_ext hΓsh (semTyAt_susp hRAsh)
    (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; rwa [DSub.comp_id] at hFill))
  have hLineEq : ∀ (σ : TSub k 0 n) (u : Tm (k + 1) 0),
      (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons u (TSub.dsubst DSub.shift σ)) =
      ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 u := fun σ u => by
    rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
  rw [hLineEq σ1 fill1, hLineEq σ2 fill2] at hC_line
  have hRCv := semTyAt_valid hC_line
  have hRC_r' : RC_line.res (DSub.single rk') = R := by
    have h0 := semTyAt_dsubst (DSub.single rk') hC_line
    simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
    rw [← Tm.dsubst1, ← Tm.dsubst1, fhcomFill_susp_dsubst1, fhcomFill_susp_dsubst1] at h0
    rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
    exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
      (semTyAt_mono (Nat.le_max_right lC lR) hR)
  have hTube12 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      RC_line.rel (DSub.lift τ)
        ((Tm.suspRec C1'.dshift n1'.dshift s1'.dshift (m1'.dsubst DSub.wk1) t1).dsubst (DSub.lift τ))
        ((Tm.suspRec C2'.dshift n2'.dshift s2'.dshift (m2'.dsubst DSub.wk1) t2).dsubst (DSub.lift τ)) := by
    intro p τ hτ
    have hθ : SuspRel S RA (DSub.comp (DSub.comp DSub.shift τ) DSub.id)
        (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) := by
      rw [← dsubExt_shift_var0_s τ]
      exact ht12 (DSub.comp DSub.shift τ) (.var 0) (cofSat_mono DSub.shift τ φk hτ)
    have hLineτ : SemTyAt S lC
        ((C1'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill1.dsubst (DSub.lift τ)))
        ((C2'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill2.dsubst (DSub.lift τ)))
        (RC_line.res (DSub.lift τ)) := by
      simpa only [Ty.tsubst1_dsubst] using semTyAt_dsubst (DSub.lift τ) hC_line
    have hFill1_t1 : SuspRel S RA (DSub.comp DSub.shift (DSub.comp τ DSub.id))
        (fill1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) :=
      fhcomFill_susp_face hAv τ hτ (by rw [DSub.comp_assoc]; exact hθ.refl_left) hbd1
    have hbd2 : ∀ {q : Nat} (σ : DSub q k), CofSat σ φk →
        SuspRel S RA (DSub.comp σ DSub.id) ((t2.dsubst1 rk).dsubst σ) (a2.dsubst σ) := fun σ hσ => by
      have ht_r : SuspRel S RA (DSub.comp σ DSub.id) ((t1.dsubst1 rk).dsubst σ) ((t2.dsubst1 rk).dsubst σ) := by
        have h0 := ht12 σ (rk.subst σ) hσ
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp, dsubExt, dsub_single_comp_lift] using h0
      exact ht_r.sym.trans ((hbd1 σ hσ).trans (ha12.res hAv σ))
    have hFill2_t2 : SuspRel S RA (DSub.comp DSub.shift (DSub.comp τ DSub.id))
        (fill2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) :=
      fhcomFill_susp_face hAv τ hτ (by rw [DSub.comp_assoc]; exact hθ.refl_right) hbd2
    have hΦt := faceSat_mono (DSub.comp DSub.shift τ) hΦ
    have hΓt := ctxRel_res (DSub.comp DSub.shift τ) hΓ
    have hRAt : SemTyAt S lA
        ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
        ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
        (RA.res (DSub.comp (DSub.comp DSub.shift τ) DSub.id)) := by
      have h0 := semTyAt_dsubst (DSub.comp DSub.shift τ) hRA
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.comp_id] using h0
    have hC_eq : ∀ (σ : TSub k 0 n),
        ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.dsubst (DSub.lift τ) =
        (C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
          (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)) := fun σ => by
      rw [Ty.dshift, Ty.tsubst_dsubst_comm, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, Ty.dsubst_comp,
        tsub_dsubst_comp_s, DSub.shift_lift, TSub.dsubst_lift]
    rw [hC_eq σ1, hC_eq σ2] at hLineτ
    obtain ⟨Rt1, hRt1⟩ := hC' hΦt (ctxRel_snoc_ext (ctxRel_refl_left hΓt) (semTyAt_susp (semTyAt_refl_left hRAt))
      (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill1_t1))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRt1
    have hEq1 : Rt1 = RC_line.res (DSub.lift τ) := semTyAt_unique_left hRt1 hLineτ
    subst hEq1
    obtain ⟨Rt2, hRt2⟩ := hC' hΦt (ctxRel_snoc_ext (ctxRel_refl_right hΓt) (semTyAt_susp (semTyAt_refl_right hRAt))
      (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill2_t2))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRt2
    have hEq2 : Rt2 = RC_line.res (DSub.lift τ) := semTyAt_unique_mid (semTyAt_sym hRt2) (semTyAt_sym hLineτ)
    subst hEq2
    have hT12Ty : SemTyAt S lC
        (((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
          (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ1))).tsubst1 (t1.dsubst (DSub.lift τ)))
        (((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
          (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ2))).tsubst1 (t2.dsubst (DSub.lift τ)))
        (RC_line.res (DSub.lift τ)) :=
      semTyAt_trans (semTyAt_sym hRt1) (semTyAt_trans hLineτ hRt2)
    have hCall := suspRec_ind_ok hAv hθ ⟨lA, hA'⟩ ⟨lC, hC'⟩ hn hs hm hm0 hm1
      (DSub.comp (DSub.comp DSub.shift τ) ρ)
      (TSub.dsubst (DSub.comp DSub.shift τ) σ1)
      (TSub.dsubst (DSub.comp DSub.shift τ) σ2)
      hΦt hΓt hRAt hT12Ty
    rw [CubPer.res_rel_id] at hCall
    simpa only [C1', C2', n1', n2', s1', s2', m1', m2', suspRec_dshift_dsubst_lift] using hCall
  have hCap12 : RC_line.rel (DSub.single rk) (.suspRec C1' n1' s1' m1' a1) (.suspRec C2' n2' s2' m2' a2) := by
    have hLine_r : SemTyAt S lC (C1'.tsubst1 (fill1.dsubst1 rk)) (C2'.tsubst1 (fill2.dsubst1 rk))
        (RC_line.res (DSub.single rk)) := by
      simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] using
        semTyAt_dsubst (DSub.single rk) hC_line
    obtain ⟨Ra1, hRa1⟩ := hC' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_susp (semTyAt_refl_left hRA))
      (fhcomFill_susp_at_r hAv ha12.refl_left))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
    have hEq1 : Ra1 = RC_line.res (DSub.single rk) := semTyAt_unique_left hRa1 hLine_r
    subst hEq1
    obtain ⟨Ra2, hRa2⟩ := hC' hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_susp (semTyAt_refl_right hRA))
      (fhcomFill_susp_at_r hAv ha12.refl_right))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
    have hEq2 : Ra2 = RC_line.res (DSub.single rk) := semTyAt_unique_mid (semTyAt_sym hRa2) (semTyAt_sym hLine_r)
    subst hEq2
    have hCa : SemTyAt S lC (C1'.tsubst1 a1) (C2'.tsubst1 a2) (RC_line.res (DSub.single rk)) :=
      semTyAt_trans (semTyAt_sym hRa1) (semTyAt_trans hLine_r hRa2)
    have hCall := suspRec_ind_ok hAv ha12 ⟨lA, hA'⟩ ⟨lC, hC'⟩ hn hs hm hm0 hm1
      ρ σ1 σ2 hΦ hΓ (by rwa [CubPer.res_id]) hCa
    simpa only [CubPer.res_rel_id] using hCall
  have hCompat1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      RC_line.rel (DSub.comp τ (DSub.single rk))
        (((Tm.suspRec C1'.dshift n1'.dshift s1'.dshift (m1'.dsubst DSub.wk1) t1).dsubst1 rk).dsubst τ)
        ((Tm.suspRec C1' n1' s1' m1' a1).dsubst τ) := by
    intro p τ hτ
    have hLine_rτ : SemTyAt S lC
        ((C1'.dsubst τ).tsubst1 ((fill1.dsubst1 rk).dsubst τ))
        ((C1'.dsubst τ).tsubst1 ((fill1.dsubst1 rk).dsubst τ))
        (RC_line.res (DSub.comp τ (DSub.single rk))) := by
      have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single rk)) (semTyAt_refl_left hC_line)
      simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
        DSub.single_shift, DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h0
    have hC1_eq : C1'.dsubst τ = (C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1)) := by
      simp only [C1', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
    rw [hC1_eq] at hLine_rτ
    have hΦτ := faceSat_mono τ hΦ
    have hΓ1τ := ctxRel_refl_left (ctxRel_res τ hΓ)
    have hRA1τ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (RA.res (DSub.comp τ DSub.id)) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_left hRA)
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.comp_id] using h0
    obtain ⟨Ra1, hRa1⟩ := hC' hΦτ (ctxRel_snoc_ext hΓ1τ (semTyAt_susp hRA1τ)
      (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact (fhcomFill_susp_at_r (A := A1') (r := rk) (φ := φk) (t := t1) hAv ha12.refl_left).res hAv τ))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
    have hEq1 : Ra1 = RC_line.res (DSub.comp τ (DSub.single rk)) := semTyAt_unique_left hRa1 hLine_rτ
    subst hEq1
    obtain ⟨Rta1, hRta1⟩ := hC' hΦτ (ctxRel_snoc_ext hΓ1τ (semTyAt_susp hRA1τ)
      (by rw [← suspPer_res, CubPer.res_rel, DSub.id_comp]; exact hbd1 τ hτ))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRta1
    have hEq2 : Rta1 = RC_line.res (DSub.comp τ (DSub.single rk)) :=
      semTyAt_unique_right hRta1 (semTyAt_refl_right hRa1)
    subst hEq2
    have hCall := suspRec_ind_ok hAv (hbd1 τ hτ) ⟨lA, hA'⟩ ⟨lC, hC'⟩ hn hs hm hm0 hm1
      (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) hΦτ hΓ1τ hRA1τ hRta1
    rw [CubPer.res_rel_id] at hCall
    simpa only [suspRec_dshift_dsubst1, C1', n1', s1', m1', suspRec_dsubst_eval] using hCall
  have hRed12 : RC_line.rel (DSub.single rk')
      (suspRecFhcomReduct A1' C1' n1' s1' m1' rk rk' φk t1 a1)
      (suspRecFhcomReduct A2' C2' n2' s2' m2' rk rk' φk t2 a2) :=
    KanTy.com hC_line (semTyAt_kanTy lC hC_line) rk rk' φk φk _ _ _ _ (fun _ => Iff.rfl) hTube12 hCap12 hCompat1
  have hFhcomStep := suspRec_fhcom_step_left (semTyAt_refl_left hC_line) hRed12
    (hRCv.refl_left hCap12) (fun τ hτ => hRCv.refl_left (hTube12 τ hτ)) hCompat1
  rw [← CubPer.res_rel_id, hRC_r'] at hFhcomStep
  simpa only [Tm.dsubst, Tm.tsubst, Ty.dsubst, Ty.tsubst, suspRecFhcomReduct_dsubst,
    suspRecFhcomReduct_tsubst, A1', A2', C1', C2', n1', n2', s1', s2', m1', m2', t1, t2, a1, a2,
    rk, rk', φk] using hFhcomStep

end Feijoa.Model
