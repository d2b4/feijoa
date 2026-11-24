import Feijoa.Model.Interp.F3

/-!
# Semantic Interpretation of Propositional Truncation HIT (`Trunc A`) (`Feijoa.Model.Interp.Trunc`)

Proves semantic soundness (`TyEqOk` / `TermOk` / `TmEqOk`) for all `F5` `Trunc A` rules:
- Type formation, injectivity, universe code `cTrunc`, and `lift_cTrunc`
- Constructors `inTrunc`, `squash` and boundary equalities `squash_zero`, `squash_one`
- Coercion `coeTrunc` congruence and computation (`refl`, `inTrunc`, `squash`, `fhcom`)
- Kan `com_trunc` decomposition
- Eliminator `truncRec` induction (`truncRec_ind_ok`), congruence, and computation
  (`inTrunc`, `squash`, `fhcom`)
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Type Former, Injectivity & Universe Codes (`Trunc`, `cTrunc`, `lift_cTrunc`) -/

theorem tyEqOk_trunc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n}
    (hA : TyEqOk S Φ Γ A A') : TyEqOk S Φ Γ (.trunc A) (.trunc A') := by
  obtain ⟨lA, hA⟩ := hA
  refine ⟨lA, fun hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  exact ⟨TruncPer S RA, semTyAt_trunc hRA⟩

theorem tyEqOk_trunc_inj {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A1 A2 : Ty d n}
    (h : TyEqOk S Φ Γ (.trunc A1) (.trunc A2)) : TyEqOk S Φ Γ A1 A2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨_, hT⟩ := h hΦ hΓ
  obtain ⟨RA, hRA, _⟩ := semTyAt_trunc_inj hT
  exact ⟨RA, hRA⟩

theorem tyEqOk_el_cTrunc {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n}
    (ha : TermOk S Φ Γ a (.u l)) : TyEqOk S Φ Γ (.el (.cTrunc a)) (.trunc (.el a)) := by
  refine ⟨l.eval0, fun hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  exact ⟨TruncPer S RA, semTyAt_step_left (semTyAt_trunc hRA) fun _ => .el_cTrunc _⟩

theorem tmEqOk_cTrunc_cong {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm d n} (ha : TmEqOk S Φ Γ a a' (.u l)) :
    TmEqOk S Φ Γ (.cTrunc a) (.cTrunc a') (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  exact ⟨TruncPer S RA, semTyAt_steps_both (semTyAt_trunc hRA)
    (fun _ => TySteps.head (.el_cTrunc _) .refl) (fun _ => TySteps.head (.el_cTrunc _) .refl)⟩

theorem tmEqOk_lift_cTrunc {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} (ha : TermOk S Φ Γ a (.u l)) :
    TmEqOk S Φ Γ (.lift (.cTrunc a)) (.cTrunc (.lift a)) (.u (.succ l)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  have hRA' := semTyAt_step_right (T2 := .el (.lift ((a.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_succ l.eval0) hRA) fun _ => .el_lift _
  exact ⟨TruncPer S RA, semTyAt_steps_both (semTyAt_trunc hRA')
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cTrunc _) .refl))
    (fun _ => TySteps.head (.el_cTrunc _) .refl)⟩

/-! ## 2. Constructors (`inTrunc`, `squash`) & Endpoints -/

theorem tmEqOk_inTrunc_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {a a' : Tm d n} (ha : TmEqOk S Φ Γ a a' A) :
    TmEqOk S Φ Γ (.inTrunc a) (.inTrunc a') (.trunc A) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA, rfl⟩ := semTyAt_trunc_inj hR
  exact TruncRel.inTrunc (ha hΦ hΓ hRA)

theorem tmEqOk_squash_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {x x' y y' : Tm d n} {r r' : Dim d}
    (hx : TmEqOk S Φ Γ x x' (.trunc A))
    (hy : TmEqOk S Φ Γ y y' (.trunc A))
    (hrr : CofEntails Φ (.ceq r r')) :
    TmEqOk S Φ Γ (.squash x y r) (.squash x' y' r') (.trunc A) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA, rfl⟩ := semTyAt_trunc_inj hR
  have hEq : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  simp only [Tm.dsubst, Tm.tsubst, ← hEq]
  exact squash_ok (semTyAt_valid hRA) (r.subst ρ) (hx hΦ hΓ hR) (hy hΦ hΓ hR)

theorem tmEqOk_squash_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {x y : Tm d n} (hx : TermOk S Φ Γ x (.trunc A)) :
    TmEqOk S Φ Γ (.squash x y .zero) x (.trunc A) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA, rfl⟩ := semTyAt_trunc_inj hR
  have hx12 := hx hΦ hΓ hR
  exact (squash_zero_eq (semTyAt_valid hRA) hx12.refl_left).trans hx12

theorem tmEqOk_squash_one {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {x y : Tm d n} (hy : TermOk S Φ Γ y (.trunc A)) :
    TmEqOk S Φ Γ (.squash x y .one) y (.trunc A) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA, rfl⟩ := semTyAt_trunc_inj hR
  have hy12 := hy hΦ hΓ hR
  exact (squash_one_eq (semTyAt_valid hRA) hy12.refl_left).trans hy12

/-! ## 3. Coercion (`coeTrunc`) & Kan Composition (`com_trunc`) -/

theorem tmEqOk_coeTrunc_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {b1 b2 : Tm d n}
    (hA : TyEqOk S Φ.dshift Γ.dshift A A')
    (hrr : CofEntails Φ (.ceq r1 r2)) (hrr' : CofEntails Φ (.ceq r1' r2'))
    (hb : TmEqOk S Φ Γ b1 b2 (.trunc (A.dsubst1 r1))) :
    TmEqOk S Φ Γ (.coeTrunc A r1 r1' b1) (.coeTrunc A' r2 r2' b2) (.trunc (A.dsubst1 r1')) := by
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
  have hREq : R = TruncPer S (RA.res (DSub.single (r1'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) hR)
      (semTyAt_mono (Nat.le_max_right l lm) (semTyAt_trunc hRAr1'))
  subst R
  have hb' : TruncRel S RA (DSub.single (r1.subst ρ)) ((b1.dsubst ρ).tsubst σ1) ((b2.dsubst ρ).tsubst σ2) := by
    have h0 := hb hΦ hΓ (semTyAt_trunc hRAr1)
    rw [← truncPer_res, CubPer.res_rel, DSub.id_comp] at h0
    exact h0
  have hEq1 : r1.subst ρ = r2.subst ρ := cofEntails_models hrr ρ hΦ
  have hEq2 : r1'.subst ρ = r2'.subst ρ := cofEntails_models hrr' ρ hΦ
  simp only [Tm.dsubst, Tm.tsubst, ← hEq1, ← hEq2]
  have hRes := coeTrunc_ok hRAm (semTyAt_kanTy lm hRAm) (σ := DSub.id)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_left hRAm)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_right hRAm)
    (r1.subst ρ) (r1'.subst ρ) (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hRes
  rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]
  exact hRes

theorem tmEqOk_coeTrunc_refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {b : Tm d n}
    (hrr : CofEntails Φ (.ceq r r'))
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hb : TermOk S Φ Γ b (.trunc (A.dsubst1 r))) :
    TmEqOk S Φ Γ (.coeTrunc A r r' b) b (.trunc (A.dsubst1 r')) := by
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hEq : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  have hR_r : SemTyAt S l (((Ty.trunc (A.dsubst1 r)).dsubst ρ).tsubst σ1)
      (((Ty.trunc (A.dsubst1 r)).dsubst ρ).tsubst σ2) R := by
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, hEq] using hR
  have hb12 := hb hΦ hΓ hR_r
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift (ctxRel_refl_left hΓ))
  have hRAr' : SemTyAt S lA (((A.dsubst1 r').dsubst ρ).tsubst σ1) (((A.dsubst1 r').dsubst ρ).tsubst σ1)
      (RA.res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]
    exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hRA
  have hREq : R = TruncPer S (RA.res (DSub.single (r'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_left hR))
      (semTyAt_mono (Nat.le_max_right l lA) (semTyAt_trunc hRAr'))
  subst R
  have hb11 : TruncRel S RA (DSub.single (r.subst ρ)) ((b.dsubst ρ).tsubst σ1) ((b.dsubst ρ).tsubst σ1) := by
    have h0 := hRv.refl_left hb12
    rw [← truncPer_res, CubPer.res_rel, DSub.id_comp, ← hEq] at h0
    exact h0
  have hCoe := coeTrunc_refl_eq (semTyAt_valid hRA) (σ := DSub.id)
    (A := (A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) hEq (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hCoe
  have hCoe' : (TruncPer S (RA.res (DSub.single (r'.subst ρ)))).rel DSub.id
      ((Tm.coeTrunc A r r' b).dsubst ρ |>.tsubst σ1) ((b.dsubst ρ).tsubst σ1) := by
    rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]
    exact hCoe
  exact hRv.trans hCoe' hb12

theorem tmEqOk_coeTrunc_inTrunc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {a : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (ha : TermOk S Φ Γ a (A.dsubst1 r)) :
    TmEqOk S Φ Γ (.coeTrunc A r r' (.inTrunc a)) (.inTrunc (Tm.coe A r r' a)) (.trunc (A.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.coeTrunc A r r' (.inTrunc a)) (.trunc (A.dsubst1 r')) :=
    tmEqOk_coeTrunc_cong hA (CofEntails.refl r) (CofEntails.refl r') (tmEqOk_inTrunc_cong ha)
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
  have hREq : R = TruncPer S (RA.res (DSub.single (r'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) (semTyAt_trunc hRAr'))
  subst R
  have ha2 : RA.rel (DSub.single (r.subst ρ)) ((a.dsubst ρ).tsubst σ2) ((a.dsubst ρ).tsubst σ2) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using ha hΦ hΓ2 hRAr
  have hEq2 := coeTrunc_inTrunc_eq hRA (semTyAt_kanTy lA hRA) (σ := DSub.id)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRA)
    (r.subst ρ) (r'.subst ρ) (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hEq2
  have hEq2' : (TruncPer S (RA.res (DSub.single (r'.subst ρ)))).rel DSub.id
      (((Tm.coeTrunc A r r' (.inTrunc a)).dsubst ρ).tsubst σ2)
      (((Tm.inTrunc (Tm.coe A r r' a)).dsubst ρ).tsubst σ2) := by
    rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]
    simp only [Tm.dsubst, Tm.tsubst, Tm.coe, Cof.dsubst, Dim.subst_zero, Dim.subst_one]
    exact hEq2
  exact hRv.trans h12 hEq2'

theorem tmEqOk_coeTrunc_squash {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' s : Dim d} {x y : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hx : TermOk S Φ Γ x (.trunc (A.dsubst1 r)))
    (hy : TermOk S Φ Γ y (.trunc (A.dsubst1 r))) :
    TmEqOk S Φ Γ (.coeTrunc A r r' (.squash x y s))
      (.squash (.coeTrunc A r r' x) (.coeTrunc A r r' y) s) (.trunc (A.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.coeTrunc A r r' (.squash x y s)) (.trunc (A.dsubst1 r')) :=
    tmEqOk_coeTrunc_cong hA (CofEntails.refl r) (CofEntails.refl r')
      (tmEqOk_squash_cong hx hy (CofEntails.refl s))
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
  have hREq : R = TruncPer S (RA.res (DSub.single (r'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) (semTyAt_trunc hRAr'))
  subst R
  have hx2 : TruncRel S RA (DSub.single (r.subst ρ)) ((x.dsubst ρ).tsubst σ2) ((x.dsubst ρ).tsubst σ2) := by
    have h0 := hx hΦ hΓ2 (semTyAt_trunc hRAr)
    rwa [← truncPer_res, CubPer.res_rel, DSub.id_comp] at h0
  have hy2 : TruncRel S RA (DSub.single (r.subst ρ)) ((y.dsubst ρ).tsubst σ2) ((y.dsubst ρ).tsubst σ2) := by
    have h0 := hy hΦ hΓ2 (semTyAt_trunc hRAr)
    rwa [← truncPer_res, CubPer.res_rel, DSub.id_comp] at h0
  have hEq2 := coeTrunc_squash_eq hRA (semTyAt_kanTy lA hRA) (σ := DSub.id)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRA)
    (r.subst ρ) (r'.subst ρ) (s.subst ρ)
    (by simpa only [DSub.comp_id] using hx2) (by simpa only [DSub.comp_id] using hy2)
  rw [DSub.comp_id] at hEq2
  have hEq2' : (TruncPer S (RA.res (DSub.single (r'.subst ρ)))).rel DSub.id
      (((Tm.coeTrunc A r r' (.squash x y s)).dsubst ρ).tsubst σ2)
      (((Tm.squash (.coeTrunc A r r' x) (.coeTrunc A r r' y) s).dsubst ρ).tsubst σ2) := by
    rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]
    exact hEq2
  exact hRv.trans h12 hEq2'

theorem tmEqOk_coeTrunc_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hv : TermOk S (ψ.dshift :: Φ.dshift) Γ.dshift v (.trunc (A.dsubst1 r).dshift))
    (hc : TermOk S Φ Γ c (.trunc (A.dsubst1 r)))
    (hbd : TmEqOk S (ψ :: Φ) Γ (v.dsubst1 s) c (.trunc (A.dsubst1 r))) :
    TmEqOk S Φ Γ (.coeTrunc A r r' (.fhcom (.trunc (A.dsubst1 r)) s s' ψ v c))
      (coeTruncFhcomReduct A r r' s s' ψ v c) (.trunc (A.dsubst1 r')) := by
  have hFh : TermOk S Φ Γ (.fhcom (.trunc (A.dsubst1 r)) s s' ψ v c) (.trunc (A.dsubst1 r)) :=
    tmEqOk_fhcom_cong rfl rfl (tyEqOk_trunc (tyOk_dsubst1 r hA))
      (CofEntails.refl s) (CofEntails.refl s') ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hv hc hbd
  have hCong : TermOk S Φ Γ (.coeTrunc A r r' (.fhcom (.trunc (A.dsubst1 r)) s s' ψ v c)) (.trunc (A.dsubst1 r')) :=
    tmEqOk_coeTrunc_cong hA (CofEntails.refl r) (CofEntails.refl r') hFh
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
  have hREq : R = TruncPer S (RA.res (DSub.single (r'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) (semTyAt_trunc hRAr'))
  subst R
  have hEq2 := coeTrunc_fhcom_eq hRA (semTyAt_kanTy lA hRA) (σ := DSub.id)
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
          (((Ty.trunc (A.dsubst1 r).dshift).dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2))
          (((Ty.trunc (A.dsubst1 r).dshift).dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2))
          (TruncPer S ((RA.res (DSub.single (r.subst ρ))).res τ)) := by
        have h0 := semTyAt_dsubst τ hRAr
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, Ty.dsubst1, Ty.dsubst_comp] at h0
        simp only [Ty.dsubst, Ty.tsubst, Ty.dshift, Ty.dsubst_comp, DSub.comp_assoc, dsubExt_comp_shift]
        exact semTyAt_trunc h0
      have h0 := hv hΦ' hΓ' hTy'
      have hE : (v.dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2) =
          ((v.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst (dsubExt τ u) := by
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, dsubExt_comp_lift]
        congr 1; funext x
        simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsub_dsubExt_comp_shift]
      rw [hE, ← truncPer_res, CubPer.res_rel, DSub.id_comp, ← truncPer_res, CubPer.res_rel] at h0
      rwa [DSub.comp_id])
    (by
      have h0 := hc hΦ hΓ2 (semTyAt_trunc hRAr)
      rw [← truncPer_res, CubPer.res_rel, DSub.id_comp] at h0
      rwa [DSub.comp_id])
    (fun {m} τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst τ hRAr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) (semTyAt_trunc hAτ)
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1, ← truncPer_res, CubPer.res_rel, DSub.id_comp, ← truncPer_res, CubPer.res_rel] at h0
      rwa [DSub.comp_id])
  rw [DSub.comp_id] at hEq2
  have hEq2' : (TruncPer S (RA.res (DSub.single (r'.subst ρ)))).rel DSub.id
      (((Tm.coeTrunc A r r' (.fhcom (.trunc (A.dsubst1 r)) s s' ψ v c)).dsubst ρ).tsubst σ2)
      (((coeTruncFhcomReduct A r r' s s' ψ v c).dsubst ρ).tsubst σ2) := by
    rw [coeTruncFhcomReduct_dsubst, coeTruncFhcomReduct_tsubst, ← truncPer_res, CubPer.res_rel, DSub.id_comp]
    exact hEq2
  exact hRv.trans h12 hEq2'

theorem tmEqOk_com_trunc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hu : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift u (.trunc A))
    (hb : TermOk S Φ Γ b (.trunc (A.dsubst1 r)))
    (hbd : TmEqOk S (φ :: Φ) Γ (u.dsubst1 r) b (.trunc (A.dsubst1 r))) :
    TmEqOk S Φ Γ (.com (.trunc A) r r' φ u b) (comTruncReduct A r r' φ u b) (.trunc (A.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.com (.trunc A) r r' φ u b) (.trunc (A.dsubst1 r')) :=
    tmEqOk_com_cong (tyEqOk_trunc hA) (CofEntails.refl r) (CofEntails.refl r')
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
  have hREq : R = TruncPer S (RA.res (DSub.single (r'.subst ρ))) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) (semTyAt_trunc hRAr'))
  subst R
  have hEq2 := semTyAt_com_trunc_eq hRA (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((u.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst (DSub.lift τ) hRA
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.lift_comp, TSub.dsubst_dshift] at hAτ
      have h0 := hu (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) (semTyAt_trunc hAτ)
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm,
        ← truncPer_res, CubPer.res_rel, DSub.id_comp] at h0
      exact h0)
    (by
      have hAr := semTyAt_dsubst (DSub.single (r.subst ρ)) hRA
      rw [← Ty.dsubst1, ← ty_eval_dsubst1] at hAr
      have h0 := hb hΦ hΓ2 (semTyAt_trunc hAr)
      rw [← truncPer_res, CubPer.res_rel, DSub.id_comp] at h0
      exact h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAr := semTyAt_dsubst (DSub.single (r.subst ρ)) hRA
      rw [← Ty.dsubst1, ← ty_eval_dsubst1] at hAr
      have hArτ := semTyAt_dsubst τ hAr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hArτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) (semTyAt_trunc hArτ)
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1, ← truncPer_res, CubPer.res_rel, DSub.id_comp] at h0
      exact h0)
  rw [comTruncReduct_dsubst, comTruncReduct_tsubst]
  have hEq2' : (TruncPer S (RA.res (DSub.single (r'.subst ρ)))).rel DSub.id
      (((Tm.com (.trunc A) r r' φ u b).dsubst ρ).tsubst σ2)
      ((comTruncReduct ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) (r.subst ρ) (r'.subst ρ)
        (φ.dsubst ρ) ((u.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2))) := by
    rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]
    exact hEq2
  exact hRv.trans h12 hEq2'

/-! ## 4. `inTruncSub` & `truncSqTy` Semantic Helpers -/

private theorem tsub_dsubst_comp_t {p m k q n : Nat} (τ : DSub p m) (ρ : DSub m k) (σ : TSub k q n) :
    TSub.dsubst τ (TSub.dsubst ρ σ) = TSub.dsubst (DSub.comp τ ρ) σ := by
  funext x
  simp only [TSub.dsubst, Tm.dsubst_comp]

private theorem dsub_comp_single_eq_t {m k : Nat} (τ : DSub m k) {r r' : Dim k}
    (hrr : r.subst τ = r'.subst τ) :
    DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  simpa only [DSub.comp, DSub.single, Fin.cases_zero] using hrr

private theorem dsubExt_shift_var0_t {m k : Nat} (τ : DSub m k) :
    dsubExt (DSub.comp DSub.shift τ) (.var 0) = DSub.lift τ := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp, DSub.comp_assoc,
    DSub.single_shift, DSub.id_comp]

private theorem ty_eval_inTruncSub {k d n : Nat} (C : Ty d (n + 1)) (ρ : DSub k d)
    (a : Tm k 0) (σ : TSub k 0 n) :
    ((C.tsubst TSub.inTruncSub).dsubst ρ).tsubst (tsubCons a σ) =
    ((C.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 (.inTrunc a) := by
  rw [Ty.tsubst_dsubst_comm, Ty.tsubst_comp, Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.dsubst, TSub.inTruncSub, TSub.single, TSub.lift, tsubCons,
      Fin.cases_zero, Tm.dsubst, Tm.tsubst]
  · simp only [TSub.comp, TSub.dsubst, TSub.inTruncSub, TSub.single, TSub.lift, tsubCons,
      Fin.cases_succ, Tm.dsubst, Tm.tsubst, Tm.tsubst_tren]
    have hId : (fun x : Fin 0 => Fin.cases (.inTrunc a) Tm.var (TRen.shift x)) = TSub.id :=
      funext fun x => Fin.elim0 x
    rw [hId, Tm.tsubst_id]

private theorem tyEqOk_inTruncSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C1 C2 : Ty d (n + 1)}
    (hA : TyOk S Φ Γ A) (hC : TyEqOk S Φ (.snoc Γ (.trunc A)) C1 C2) :
    TyEqOk S Φ (.snoc Γ A) (C1.tsubst TSub.inTruncSub) (C2.tsubst TSub.inTruncSub) := by
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨lC, hC'⟩ := hC
  refine ⟨lC, fun {q θ τ1 τ2} hΦq hΓq => ?_⟩
  obtain ⟨RA, hRA⟩ := hA' hΦq hΓq.1
  obtain ⟨lA0, RA0, hRA0, ha0⟩ := hΓq.2
  have hEqRA : RA0 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lA0 lA) hRA0)
    (semTyAt_mono (Nat.le_max_right lA0 lA) hRA)
  subst RA0
  have hIn : TruncRel S RA DSub.id (.inTrunc (τ1 0)) (.inTrunc (τ2 0)) := .inTrunc ha0
  obtain ⟨Rm, hRm⟩ := hC' hΦq (ctxRel_snoc_ext hΓq.1 (semTyAt_trunc hRA) hIn)
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRm
  refine ⟨Rm, ?_⟩
  have hCons1 : tsubCons (τ1 0) (tsubTail τ1) = τ1 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  have hCons2 : tsubCons (τ2 0) (tsubTail τ2) = τ2 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  rw [← hCons1, ← hCons2, ty_eval_inTruncSub, ty_eval_inTruncSub]
  exact hRm

private theorem tyEqOk_tshift_t {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {B T1 T2 : Ty d n} (hT : TyEqOk S Φ Γ T1 T2) :
    TyEqOk S Φ (.snoc Γ B) T1.tshift T2.tshift := by
  obtain ⟨l, hT⟩ := hT
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hT hΦ hΓ.1
  refine ⟨R, ?_⟩
  simp only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
  exact hR

private theorem tsub_fin4_3 {k n : Nat} (σ : TSub k 0 (n + 4)) :
    σ (3 : Fin (n + 4)) = tsubTail (tsubTail (tsubTail σ)) 0 := by
  have h3 : (3 : Fin (n + 4)) = (0 : Fin (n + 1)).succ.succ.succ :=
    Fin.ext (by show 3 % (n + 4) = 3; exact Nat.mod_eq_of_lt (by omega))
  rw [h3]; rfl

private theorem tsub_fin4_2 {k n : Nat} (σ : TSub k 0 (n + 4)) :
    σ (2 : Fin (n + 4)) = tsubTail (tsubTail σ) 0 := by
  have h2 : (2 : Fin (n + 4)) = (0 : Fin (n + 2)).succ.succ :=
    Fin.ext (by show 2 % (n + 4) = 2; exact Nat.mod_eq_of_lt (by omega))
  rw [h2]; rfl

private theorem tsub_fin4_1 {k n : Nat} (σ : TSub k 0 (n + 4)) :
    σ (1 : Fin (n + 4)) = tsubTail σ 0 := by
  have h1 : (1 : Fin (n + 4)) = (0 : Fin (n + 3)).succ :=
    Fin.ext (by show 1 % (n + 4) = 1; exact Nat.mod_eq_of_lt (by omega))
  rw [h1]; rfl

private theorem ty_eval_truncSquash {k d n : Nat} (C : Ty d (n + 1)) (θ : DSub k (d + 1))
    (σ : TSub k 0 (n + 4)) :
    ((C.dshift.tsubst TSub.truncSquash).dsubst θ).tsubst σ =
    ((C.dsubst (DSub.comp θ DSub.shift)).tsubst
      (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail σ)))))).tsubst1
      (.squash (σ 3) (σ 2) (θ 0)) := by
  rw [Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, Ty.tsubst_comp, Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.dsubst, TSub.truncSquash, TSub.single, TSub.lift,
      Fin.cases_zero, Tm.dsubst, Tm.tsubst, Dim.subst]
  · simp only [TSub.comp, TSub.dsubst, TSub.truncSquash, TSub.single, TSub.lift,
      Fin.cases_succ, Tm.dsubst, Tm.tsubst, Tm.tsubst_tren, tsubTail]
    have hId : (fun x : Fin 0 => Fin.cases (.squash (σ 3) (σ 2) (θ 0)) Tm.var (TRen.shift x)) = TSub.id :=
      funext fun x => Fin.elim0 x
    rw [hId, Tm.tsubst_id]

private theorem ty_eval_truncSquash_dsubst1 {k d n : Nat} (C : Ty d (n + 1)) (c : Dim d)
    (ρ : DSub k d) (σ : TSub k 0 (n + 4)) :
    (((C.dshift.tsubst TSub.truncSquash).dsubst1 c).dsubst ρ).tsubst σ =
    ((C.dsubst ρ).tsubst (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail σ)))))).tsubst1
      (.squash (σ 3) (σ 2) (c.subst ρ)) := by
  rw [Ty.dsubst1, Ty.dsubst_comp, dsub_comp_single, ty_eval_truncSquash,
    dsubExt_comp_shift, dsubExt_zero]

private theorem tyEqOk_truncSqTy {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C1 C2 : Ty d (n + 1)}
    (hA : TyOk S Φ Γ A) (hC : TyEqOk S Φ (.snoc Γ (.trunc A)) C1 C2) :
    TyEqOk S Φ Γ (truncSqTy A C1) (truncSqTy A C2) := by
  have hC1 := tyEqOk_refl_left hC
  let Γ1 : Ctx d (n + 1) := .snoc Γ (.trunc A)
  let Γ2 : Ctx d (n + 2) := .snoc Γ1 (.trunc A.tshift)
  let Γ3 : Ctx d (n + 3) := .snoc Γ2 C1.tshift
  let Γ4 : Ctx d (n + 4) := .snoc Γ3 (C1.tren (TRen.lift TRen.shift)).tshift
  have hT1 : TyEqOk S Φ Γ (.trunc A) (.trunc A) := tyEqOk_trunc hA
  have hT2 : TyEqOk S Φ Γ1 (.trunc A.tshift) (.trunc A.tshift) :=
    tyEqOk_trunc (tyEqOk_tshift_t hA)
  have hT3 : TyEqOk S Φ Γ2 C1.tshift C2.tshift := tyEqOk_tshift_t hC
  have hT4 : TyEqOk S Φ Γ3 (C1.tren (TRen.lift TRen.shift)).tshift
      (C2.tren (TRen.lift TRen.shift)).tshift := by
    obtain ⟨lC, hC'⟩ := hC
    refine ⟨lC, fun {k ρ σ1 σ2} hΦ hΓ3 => ?_⟩
    have hΓ2 := hΓ3.1
    have hΓ1 := hΓ2.1
    have hΓ0 := hΓ1.1
    obtain ⟨lY, RY, hRY, hy⟩ := hΓ2.2
    have hY_sub : CtxRel S (.snoc Γ (.trunc A)) ρ
        (tsubCons (tsubTail σ1 0) (tsubTail (tsubTail (tsubTail σ1))))
        (tsubCons (tsubTail σ2 0) (tsubTail (tsubTail (tsubTail σ2)))) := by
      refine ctxRel_snoc_ext (l := lY) hΓ0 ?_ hy
      simp only [Ty.dsubst, Ty.tsubst, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren] at hRY
      exact hRY
    obtain ⟨R, hR⟩ := hC' hΦ hY_sub
    refine ⟨R, ?_⟩
    have hEq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 (n + 3)),
        (((C.tren (TRen.lift TRen.shift)).tshift).dsubst ρ).tsubst σ =
        (C.dsubst ρ).tsubst (tsubCons (tsubTail σ 0) (tsubTail (tsubTail (tsubTail σ)))) := fun C σ => by
      rw [Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_tren_comm, Ty.tsubst_tren, Ty.tsubst_tren]
      congr 1; funext x
      refine Fin.cases rfl (fun j => rfl) x
    rwa [hEq C1 σ1, hEq C2 σ2]
  have hLine : TyEqOk S Φ.dshift Γ4.dshift
      (C1.dshift.tsubst TSub.truncSquash) (C2.dshift.tsubst TSub.truncSquash) := by
    obtain ⟨lA, hA'⟩ := hA
    obtain ⟨lC, hC'⟩ := hC
    refine ⟨lC, fun {k θ τ1 τ2} hΦk hΓ4k => ?_⟩
    have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
      have := hΦk ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
      rwa [Cof.dshift, cofSat_dsubst] at this
    have hΓ3k := hΓ4k.1
    have hΓ2k := hΓ3k.1
    have hΓ1k := hΓ2k.1
    have hΓ0 : CtxRel S Γ (DSub.comp θ DSub.shift)
        (tsubTail (tsubTail (tsubTail (tsubTail τ1))))
        (tsubTail (tsubTail (tsubTail (tsubTail τ2)))) :=
      ctxRel_dshift_iff.mp hΓ1k.1
    obtain ⟨RA, hRA⟩ := hA' hΦ0 hΓ0
    obtain ⟨lx, Rx, hRx, hx⟩ := hΓ1k.2
    have hRx' : SemTyAt S lx
        (((Ty.trunc A).dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail (tsubTail (tsubTail (tsubTail τ1)))))
        (((Ty.trunc A).dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail (tsubTail (tsubTail (tsubTail τ2)))))
        Rx := by
      simpa only [Ty.dshift, Ty.dsubst_comp] using hRx
    have hEqRx : Rx = TruncPer S RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lx lA) hRx')
      (semTyAt_mono (Nat.le_max_right lx lA) (semTyAt_trunc hRA))
    subst hEqRx
    obtain ⟨ly, Ry, hRy, hy⟩ := hΓ2k.2
    have hRy' : SemTyAt S ly
        (((Ty.trunc A).dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail (tsubTail (tsubTail (tsubTail τ1)))))
        (((Ty.trunc A).dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail (tsubTail (tsubTail (tsubTail τ2)))))
        Ry := by
      simp only [Ty.dsubst_comp, Ty.dsubst, Ty.tsubst, Ty.tshift,
        Ty.dsubst_tren_comm, Ty.tsubst_tren] at hRy
      exact hRy
    have hEqRy : Ry = TruncPer S RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left ly lA) hRy')
      (semTyAt_mono (Nat.le_max_right ly lA) (semTyAt_trunc hRA))
    subst hEqRy
    have hSq : TruncRel S RA DSub.id (.squash (τ1 3) (τ1 2) (θ 0)) (.squash (τ2 3) (τ2 2) (θ 0)) := by
      rw [tsub_fin4_3 τ1, tsub_fin4_3 τ2, tsub_fin4_2 τ1, tsub_fin4_2 τ2]
      exact squash_ok (semTyAt_valid hRA) (θ 0) hx hy
    obtain ⟨R, hR⟩ := hC' hΦ0 (ctxRel_snoc_ext hΓ0 (semTyAt_trunc hRA) hSq)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR
    refine ⟨R, ?_⟩
    rw [ty_eval_truncSquash, ty_eval_truncSquash]
    exact hR
  have hEnd0 : TermOk S Φ Γ4 (.var 1) ((C1.dshift.tsubst TSub.truncSquash).dsubst1 .zero) := by
    obtain ⟨lA, hA'⟩ := hA
    obtain ⟨lC1, hC1'⟩ := hC1
    intro k ρ σ1 σ2 hΦ hΓ4 l R hR
    have hΓ3 := hΓ4.1
    have hΓ2 := hΓ3.1
    have hΓ1 := hΓ2.1
    have hΓ0 := hΓ1.1
    obtain ⟨RA, hRA⟩ := hA' hΦ hΓ0
    obtain ⟨lx, Rx, hRx, hx⟩ := hΓ1.2
    have hEqRx : Rx = TruncPer S RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lx lA) hRx)
      (semTyAt_mono (Nat.le_max_right lx lA) (semTyAt_trunc hRA))
    subst hEqRx
    obtain ⟨lu, Ru, hRu, hu⟩ := hΓ3.2
    have hSq0 : TruncRel S RA DSub.id (.squash (σ1 3) (σ1 2) .zero) (σ1 3) := by
      rw [tsub_fin4_3 σ1]
      exact squash_zero_eq (semTyAt_valid hRA) hx.refl_left
    obtain ⟨R0, hR0⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ0)
      (semTyAt_trunc (semTyAt_refl_left hRA)) hSq0)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
    rw [ty_eval_truncSquash_dsubst1, ty_eval_truncSquash_dsubst1, Dim.subst_zero] at hR
    have hEq0 : R0 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 l) hR0)
      (semTyAt_mono (Nat.le_max_right lC1 l) hR)
    subst R0
    have hRu' : SemTyAt S lu
        (((C1.dsubst ρ).tsubst (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail σ1)))))).tsubst1 (σ1 3))
        (((C1.dsubst ρ).tsubst (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail σ2)))))).tsubst1 (σ2 3))
        Ru := by
      simp only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren] at hRu
      have hSub : ∀ (σ : TSub k 0 (n + 4)),
          (C1.dsubst ρ).tsubst (fun x => tsubTail (tsubTail σ) (TRen.shift x)) =
          ((C1.dsubst ρ).tsubst (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail σ)))))).tsubst1 (σ 3) := fun σ => by
        rw [← ty_tsubst_cons, tsub_fin4_3 σ]
        congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
      rwa [hSub σ1, hSub σ2] at hRu
    have hEqU : Ru = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lu lC1) hRu')
      (semTyAt_mono (Nat.le_max_right lu lC1) (semTyAt_refl_right hR0))
    subst Ru
    simp only [Tm.dsubst, Tm.tsubst, tsub_fin4_1 σ1, tsub_fin4_1 σ2]
    exact hu
  have hEnd1 : TermOk S Φ Γ4 (.var 0) ((C1.dshift.tsubst TSub.truncSquash).dsubst1 .one) := by
    obtain ⟨lA, hA'⟩ := hA
    obtain ⟨lC1, hC1'⟩ := hC1
    intro k ρ σ1 σ2 hΦ hΓ4 l R hR
    have hΓ3 := hΓ4.1
    have hΓ2 := hΓ3.1
    have hΓ1 := hΓ2.1
    have hΓ0 := hΓ1.1
    obtain ⟨RA, hRA⟩ := hA' hΦ hΓ0
    obtain ⟨ly, Ry, hRy, hy⟩ := hΓ2.2
    have hRy' : SemTyAt S ly
        (((Ty.trunc A).dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail (tsubTail σ1)))))
        (((Ty.trunc A).dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail (tsubTail σ2))))) Ry := by
      simp only [Ty.dsubst, Ty.tsubst, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren] at hRy
      exact hRy
    have hEqRy : Ry = TruncPer S RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left ly lA) hRy')
      (semTyAt_mono (Nat.le_max_right ly lA) (semTyAt_trunc hRA))
    subst hEqRy
    obtain ⟨lv, Rv, hRv, hv⟩ := hΓ4.2
    have hSq1 : TruncRel S RA DSub.id (.squash (σ1 3) (σ1 2) .one) (σ1 2) := by
      rw [tsub_fin4_2 σ1]
      exact squash_one_eq (semTyAt_valid hRA) hy.refl_left
    obtain ⟨R1, hR1⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ0)
      (semTyAt_trunc (semTyAt_refl_left hRA)) hSq1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    rw [ty_eval_truncSquash_dsubst1, ty_eval_truncSquash_dsubst1, Dim.subst_one] at hR
    have hEq1 : R1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 l) hR1)
      (semTyAt_mono (Nat.le_max_right lC1 l) hR)
    subst R1
    have hRv' : SemTyAt S lv
        (((C1.dsubst ρ).tsubst (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail σ1)))))).tsubst1 (σ1 2))
        (((C1.dsubst ρ).tsubst (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail σ2)))))).tsubst1 (σ2 2))
        Rv := by
      simp only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren] at hRv
      have hSub : ∀ (σ : TSub k 0 (n + 4)),
          (C1.dsubst ρ).tsubst (fun x => tsubTail σ (TRen.shift (TRen.lift TRen.shift x))) =
          ((C1.dsubst ρ).tsubst (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail σ)))))).tsubst1 (σ 2) := fun σ => by
        rw [← ty_tsubst_cons, tsub_fin4_2 σ]
        congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
      rwa [hSub σ1, hSub σ2] at hRv
    have hEqV : Rv = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lv lC1) hRv')
      (semTyAt_mono (Nat.le_max_right lv lC1) (semTyAt_refl_right hR1))
    subst Rv
    simp only [Tm.dsubst, Tm.tsubst]
    exact hv
  exact tyEqOk_pi hT1 (tyEqOk_pi hT2 (tyEqOk_pi hT3 (tyEqOk_pi hT4 (tyEqOk_pathP hLine hEnd0 hEnd1))))

private theorem tm_tren_succ_tsubst_single {k : Nat} (t x : Tm k 0) :
    (t.tren Fin.succ).tsubst (TSub.single x) = t := by
  rw [Tm.tsubst_tren]
  have hId : (fun i : Fin 0 => TSub.single x i.succ) = TSub.id := funext fun i => Fin.elim0 i
  rw [hId, Tm.tsubst_id]

private theorem tsub_dsubst_single_t {m k n : Nat} (θ : DSub m k) (t : Tm k n) :
    TSub.dsubst θ (TSub.single t) = TSub.single (t.dsubst θ) := by
  funext x
  refine Fin.cases rfl (fun _ => rfl) x

private theorem ty_tshift_tsubst1_closed {k : Nat} (A : Ty k 0) (x : Tm k 0) :
    A.tshift.tsubst1 x = A := by
  rw [Ty.tshift, Ty.tsubst1, Ty.tsubst_tren]
  have hId : (fun i : Fin 0 => TSub.single x (TRen.shift i)) = TSub.id := funext fun i => Fin.elim0 i
  rw [hId, Ty.tsubst_id]

/-- Unpack a semantic proof `sq1 ~ sq2` of `truncSqTy A1' C1'` on closed types `A1', A2' : Ty k 0`,
    `C1', C2' : Ty k 1` at `x1 ~ x2`, `y1 ~ y2`, `u1 ~ u2`, `v1 ~ v2` to obtain the resulting
    `PathPPer R_line u1 v1` witness on `sq1 x1 y1 u1 v1` and `sq2 x2 y2 u2 v2`. -/
private theorem truncSqTy_apply {S : Sig} {k lsq lA lCx lCy lL : Nat}
    {A1' A2' : Ty k 0} {C1' C2' : Ty k 1} {Tx Ty' : Ty k 0} {TL' : Ty (k + 1) 0}
    {Rsq RA RCx RCy : CubPer k} {R_line : CubPer (k + 1)}
    {sq1 sq2 x1 x2 y1 y2 u1 u2 v1 v2 : Tm k 0}
    (hRsq : SemTyAt S lsq (truncSqTy A1' C1') (truncSqTy A2' C2') Rsq)
    (hsq : Rsq.rel DSub.id sq1 sq2)
    (hRA : SemTyAt S lA A1' A2' RA)
    (hx : TruncRel S RA DSub.id x1 x2)
    (hy : TruncRel S RA DSub.id y1 y2)
    (hRCx : SemTyAt S lCx (C1'.tsubst1 x1) Tx RCx)
    (hRCy : SemTyAt S lCy (C1'.tsubst1 y1) Ty' RCy)
    (hu : RCx.rel DSub.id u1 u2)
    (hv : RCy.rel DSub.id v1 v2)
    (hRL : SemTyAt S lL (C1'.dshift.tsubst1 (.squash x1.dshift y1.dshift (.var 0))) TL' R_line) :
    (PathPPer R_line u1 v1).rel DSub.id
      (.app (.app (.app (.app sq1 x1) y1) u1) v1)
      (.app (.app (.app (.app sq2 x2) y2) u2) v2) := by
  -- Step 1: apply x1, x2
  obtain ⟨RT1, RB1, hT1, hB1, rfl⟩ := semTyAt_pi_inj hRsq
  have hEqT1 : RT1 = TruncPer S RA :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lsq lA) hT1)
      (semTyAt_mono (Nat.le_max_right lsq lA) (semTyAt_trunc hRA))
  subst hEqT1
  have hsq1 := app_ok hsq hx
  have hR1 := hB1 DSub.id hx
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, ty_tshift_tsubst1_closed] at hR1
  -- Step 2: apply y1, y2
  obtain ⟨RT2, RB2, hT2, hB2, hEq2⟩ := semTyAt_pi_inj hR1
  rw [hEq2] at hsq1
  have hT2' : SemTyAt S lsq (.trunc A1') (.trunc A2') RT2 := by
    have hEqA : ∀ (A : Ty k 0) (x : Tm k 0), A.tshift.tsubst (TSub.single x) = A := fun A x =>
      ty_tshift_tsubst1_closed A x
    simpa only [hEqA] using hT2
  have hEqT2 : RT2 = TruncPer S RA :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lsq lA) hT2')
      (semTyAt_mono (Nat.le_max_right lsq lA) (semTyAt_trunc hRA))
  subst hEqT2
  have hsq2 := app_ok hsq1 hy
  have hR2 := hB2 DSub.id hy
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, Ty.tsubst_comp] at hR2
  -- Step 3: apply u1, u2
  obtain ⟨RCx', RB3, hCx', hB3, hEq3⟩ := semTyAt_pi_inj hR2
  rw [hEq3] at hsq2
  have hCx_eq : (C1'.tshift.tsubst (TSub.comp (TSub.single y1) (TSub.lift (TSub.single x1)))) = C1'.tsubst1 x1 := by
    rw [Ty.tshift, Ty.tsubst_tren, Ty.tsubst1]
    congr 1; funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    simp only [TSub.comp, TSub.lift, TSub.single, TRen.shift, Fin.cases_zero, Fin.cases_succ,
      tm_tren_succ_tsubst_single]
  rw [hCx_eq] at hCx'
  have hEqCx : RCx' = RCx :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lsq lCx) hCx')
      (semTyAt_mono (Nat.le_max_right lsq lCx) hRCx)
  subst hEqCx
  have hsq3 := app_ok hsq2 hu
  have hR3 := hB3 DSub.id hu
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, Ty.tsubst_comp] at hR3
  -- Step 4: apply v1, v2
  obtain ⟨RCy', RB4, hCy', hB4, hEq4⟩ := semTyAt_pi_inj hR3
  rw [hEq4] at hsq3
  have hCy_eq : ((C1'.tren (TRen.lift TRen.shift)).tshift.tsubst
      (TSub.comp (TSub.single u1) (TSub.comp (TSub.lift (TSub.single y1)) (TSub.lift (TSub.lift (TSub.single x1)))))) =
      C1'.tsubst1 y1 := by
    rw [Ty.tshift, Ty.tsubst_tren, Ty.tsubst_tren, Ty.tsubst1]
    congr 1; funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    simp only [TSub.comp, TSub.lift, TSub.single, TRen.shift, TRen.lift, Fin.cases_zero,
      Fin.cases_succ, Tm.tsubst, Tm.tren, tm_tren_succ_tsubst_single]
  rw [hCy_eq] at hCy'
  have hEqCy : RCy' = RCy :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lsq lCy) hCy')
      (semTyAt_mono (Nat.le_max_right lsq lCy) hRCy)
  subst hEqCy
  have hsq4 := app_ok hsq3 hv
  have hR4 := hB4 DSub.id hv
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, Ty.tsubst_comp] at hR4
  -- Step 5: unpack PathPPer
  obtain ⟨RL', hL', _, _, hEq5⟩ := semTyAt_pathP_inj hR4
  rw [hEq5] at hsq4
  have hLine_eq : (C1'.dshift.tsubst
      (TSub.comp (TSub.dshift (TSub.single v1))
        (TSub.comp (TSub.dshift (TSub.lift (TSub.single u1)))
          (TSub.comp (TSub.dshift (TSub.lift (TSub.lift (TSub.single y1))))
            (TSub.comp (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1))))) TSub.truncSquash))))) =
      C1'.dshift.tsubst1 (.squash x1.dshift y1.dshift (.var 0)) := by
    rw [Ty.tsubst1]
    congr 1; funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    have h3 : (3 : Fin 4) = (0 : Fin 1).succ.succ.succ := rfl
    have h2 : (2 : Fin 4) = (0 : Fin 2).succ.succ := rfl
    simp only [TSub.comp, TSub.truncSquash, TSub.dshift, TSub.dsubst_lift, tsub_dsubst_single_t,
      h3, h2, Fin.cases_zero, Fin.cases_succ, Tm.tsubst, TSub.lift, TSub.single,
      Tm.tren, TRen.shift, Tm.dshift, Tm.tsubst_comp, Tm.tsubst_tren, Tm.tren_comp]
    have hId0 : ∀ (σ : TSub (k + 1) 0 0) (t : Tm (k + 1) 0), t.tsubst σ = t := fun σ t => by
      rw [show σ = TSub.id from funext fun x => Fin.elim0 x, Tm.tsubst_id]
    rw [hId0, hId0]
  rw [hLine_eq] at hL'
  have hEqL : RL' = R_line :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lsq lL) hL')
      (semTyAt_mono (Nat.le_max_right lsq lL) hRL)
  subst hEqL
  have hEnd0_eq :
      Tm.tsubst (TSub.single v1)
        (Tm.tsubst (TSub.lift (TSub.single u1))
          (Tm.tsubst (TSub.lift (TSub.lift (TSub.single y1)))
            (Tm.tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.single x1)))) (.var 1)))) = u1 := by
    have h1_4 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    simp only [h1_4, Tm.tsubst, TSub.lift, TSub.single, Fin.cases_zero, Fin.cases_succ,
      Tm.tren, TRen.shift, tm_tren_succ_tsubst_single]
  have hEnd1_eq :
      Tm.tsubst (TSub.single v1)
        (Tm.tsubst (TSub.lift (TSub.single u1))
          (Tm.tsubst (TSub.lift (TSub.lift (TSub.single y1)))
            (Tm.tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.single x1)))) (.var 0)))) = v1 := by
    simp only [Tm.tsubst, TSub.lift, TSub.single, Fin.cases_zero]
  simpa only [hEnd0_eq, hEnd1_eq] using hsq4

/-! ## 5. Truncation Eliminator (`truncRec`) Induction, Congruence & Computation -/

private theorem truncRec_dshift_dsubst_lift {m k d n : Nat}
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n)
    (ρ : DSub k d) (σ : TSub k 0 n) (τ : DSub m k) (t : Tm (k + 1) 0) :
    (Tm.truncRec ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift
      ((f.dsubst ρ).tsubst (TSub.lift σ)).dshift ((sq.dsubst ρ).tsubst σ).dshift t).dsubst (DSub.lift τ) =
    Tm.truncRec ((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)))
      ((f.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)))
      ((sq.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.dsubst (DSub.comp DSub.shift τ) σ))
      (t.dsubst (DSub.lift τ)) := by
  simp only [Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, tsub_dsubst_comp_t, DSub.shift_lift,
    TSub.dsubst_lift, DSub.comp_assoc]

private theorem truncRec_dshift_dsubst1 {k : Nat}
    (C : Ty k 1) (f : Tm k 1) (sq : Tm k 0) (t : Tm (k + 1) 0) (r : Dim k) :
    (Tm.truncRec C.dshift f.dshift sq.dshift t).dsubst1 r =
    Tm.truncRec C f sq (t.dsubst1 r) := by
  simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
    DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id]

private theorem truncRec_dsubst_eval {m k d n : Nat}
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n)
    (ρ : DSub k d) (σ : TSub k 0 n) (τ : DSub m k) (u : Tm k 0) :
    (Tm.truncRec ((C.dsubst ρ).tsubst (TSub.lift σ)) ((f.dsubst ρ).tsubst (TSub.lift σ))
      ((sq.dsubst ρ).tsubst σ) u).dsubst τ =
    Tm.truncRec ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ)))
      ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ)))
      ((sq.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ))
      (u.dsubst τ) := by
  simp only [Tm.dsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
    Ty.dsubst_comp, Tm.dsubst_comp, TSub.dsubst_lift]

private theorem truncRec_fhcom_step_left {S : Sig} {k l : Nat}
    {X : Ty k 0} {C : Ty k 1} {f : Tm k 1} {sq : Tm k 0}
    {r r' : Dim k} {φ : Cof k} {t : Tm (k + 1) 0} {a rhs : Tm k 0}
    {RC_line : CubPer (k + 1)}
    (hC_line : SemTyAt S l (C.dshift.tsubst1 (fhcomFill (.trunc X) r φ t a))
      (C.dshift.tsubst1 (fhcomFill (.trunc X) r φ t a)) RC_line)
    (hRed : RC_line.rel (DSub.single r') (truncRecFhcomReduct X C f sq r r' φ t a) rhs)
    (hCap : RC_line.rel (DSub.single r) (.truncRec C f sq a) (.truncRec C f sq a))
    (hTube : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RC_line.rel (DSub.lift τ)
        ((Tm.truncRec C.dshift f.dshift sq.dshift t).dsubst (DSub.lift τ))
        ((Tm.truncRec C.dshift f.dshift sq.dshift t).dsubst (DSub.lift τ)))
    (hCompat : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RC_line.rel (DSub.comp τ (DSub.single r))
        (((Tm.truncRec C.dshift f.dshift sq.dshift t).dsubst1 r).dsubst τ)
        ((Tm.truncRec C f sq a).dsubst τ)) :
    RC_line.rel (DSub.single r') (.truncRec C f sq (.fhcom (.trunc X) r r' φ t a)) rhs := by
  have hRv := semTyAt_valid hC_line
  refine hRv.coh_exp_left hRed fun {m} τ => ?_
  by_cases hrrτ : r.subst τ = r'.subst τ
  · refine ⟨(Tm.truncRec C f sq a).dsubst τ,
      steps_truncRec (Steps.single (.fhcom_trunc_refl _ _ _ _ _ _ hrrτ)), ?_⟩
    have hSub : DSub.comp τ (DSub.single r') = DSub.comp τ (DSub.single r) :=
      (dsub_comp_single_eq_t τ hrrτ).symm
    have hCapτ : RC_line.rel (DSub.comp τ (DSub.single r'))
        ((Tm.truncRec C f sq a).dsubst τ) ((Tm.truncRec C f sq a).dsubst τ) := by
      rw [hSub]; exact hRv.res τ hCap
    have hComRefl := com_refl_eq hRv (A := (C.dshift.tsubst1 (fhcomFill (.trunc X) r φ t a)).dsubst (DSub.lift τ))
      (φ := φ.dsubst τ)
      (t := (Tm.truncRec C.dshift f.dshift sq.dshift t).dsubst (DSub.lift τ))
      (ψ := DSub.comp τ (DSub.single r')) hrrτ hCapτ
    simpa only [truncRecFhcomReduct_dsubst, truncRecFhcomReduct, Tm.dsubst, Ty.dsubst,
      Ty.tsubst1_dsubst, Ty.dshift_dsubst, fhcomFill_dsubst, Tm.dshift_dsubst] using hRv.sym hComRefl
  · by_cases hφτ : CofSat τ φ
    · have hTubeEq :
          ((Tm.truncRec C.dshift f.dshift sq.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ) =
          .truncRec (C.dsubst τ) (f.dsubst τ) (sq.dsubst τ) ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) := by
        have hSub1 : DSub.comp (DSub.single (r'.subst τ)) (DSub.comp (DSub.lift τ) DSub.shift) = τ := by
          rw [DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp, hSub1]
      refine ⟨((Tm.truncRec C.dshift f.dshift sq.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ), ?_, ?_⟩
      · rw [hTubeEq]
        exact steps_truncRec (Steps.single (.fhcom_trunc_face _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_iff τ φ).mpr hφτ)))
      · have hTubeR' : RC_line.rel (DSub.comp τ (DSub.single r'))
            (((Tm.truncRec C.dshift f.dshift sq.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
            (((Tm.truncRec C.dshift f.dshift sq.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) := by
          have h0 := hRv.res (DSub.single (r'.subst τ)) (hTube τ hφτ)
          simpa only [Tm.dsubst1, dsub_single_comp_lift] using h0
        have hComFace := com_face_eq hRv (A := (C.dshift.tsubst1 (fhcomFill (.trunc X) r φ t a)).dsubst (DSub.lift τ))
          (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
          (t := (Tm.truncRec C.dshift f.dshift sq.dshift t).dsubst (DSub.lift τ))
          (b := (Tm.truncRec C f sq a).dsubst τ)
          (ψ := DSub.comp τ (DSub.single r'))
          ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
          hTubeR'
          (fun {p} ρ hrrρ => by
            have hsatρ := cofSat_mono ρ τ φ hφτ
            have h0 := hCompat (DSub.comp ρ τ) hsatρ
            have hSub : DSub.comp ρ (DSub.comp τ (DSub.single r')) =
                DSub.comp (DSub.comp ρ τ) (DSub.single r) := by
              rw [DSub.comp_assoc]
              exact (dsub_comp_single_eq_t (DSub.comp ρ τ) (by simpa only [Dim.subst_comp] using hrrρ)).symm
            have hR : (((Tm.truncRec C.dshift f.dshift sq.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)).dsubst ρ =
                (((Tm.truncRec C.dshift f.dshift sq.dshift t).dsubst1 r).dsubst (DSub.comp ρ τ)) := by
              rw [Tm.dsubst1_dsubst, ← hrrρ, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp, ← Tm.dsubst1_dsubst]
            rw [hSub, Tm.dsubst_comp, hR]
            exact hRv.sym h0)
        simpa only [truncRecFhcomReduct_dsubst, truncRecFhcomReduct, Tm.dsubst, Ty.dsubst,
          Ty.tsubst1_dsubst, Ty.dshift_dsubst, fhcomFill_dsubst, Tm.dshift_dsubst] using hRv.sym hComFace
    · refine ⟨(truncRecFhcomReduct X C f sq r r' φ t a).dsubst τ, ?_,
        hRv.res τ (hRv.refl_left hRed)⟩
      rw [truncRecFhcomReduct_dsubst]
      exact Steps.single (.truncRec_fhcom _ _ _ _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_false_iff τ φ).mpr hφτ))

set_option maxHeartbeats 1200000 in
private theorem truncRec_ind_ok {S : Sig} {dA lA m : Nat} {RA : CubPer dA} {ψ : DSub m dA}
    {u1 u2 : Tm m 0} (hAv : PerValid S RA) (hu : TruncRel S RA ψ u1 u2) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
      {C1 C2 : Ty d (n + 1)} {f1 f2 : Tm d (n + 1)} {sq1 sq2 : Tm d n},
      TyOk S Φ Γ A →
      TyEqOk S Φ (.snoc Γ (.trunc A)) C1 C2 →
      TmEqOk S Φ (.snoc Γ A) f1 f2 (C1.tsubst TSub.inTruncSub) →
      TmEqOk S Φ Γ sq1 sq2 (truncSqTy A C1) →
      ∀ (ρ : DSub m d) (σ1 σ2 : TSub m 0 n),
        FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
        SemTyAt S lA ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) (RA.res ψ) →
        ∀ {lR : Nat} {R : CubPer m},
          SemTyAt S lR (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1)
                       (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 u2) R →
          R.rel DSub.id
            (.truncRec ((C1.dsubst ρ).tsubst (TSub.lift σ1)) ((f1.dsubst ρ).tsubst (TSub.lift σ1))
              ((sq1.dsubst ρ).tsubst σ1) u1)
            (.truncRec ((C2.dsubst ρ).tsubst (TSub.lift σ2)) ((f2.dsubst ρ).tsubst (TSub.lift σ2))
              ((sq2.dsubst ρ).tsubst σ2) u2) := by
  refine TruncRel.ind
    (fun {k} ψ u1 u2 =>
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C1 C2 : Ty d (n + 1)} {f1 f2 : Tm d (n + 1)} {sq1 sq2 : Tm d n},
        TyOk S Φ Γ A →
        TyEqOk S Φ (.snoc Γ (.trunc A)) C1 C2 →
        TmEqOk S Φ (.snoc Γ A) f1 f2 (C1.tsubst TSub.inTruncSub) →
        TmEqOk S Φ Γ sq1 sq2 (truncSqTy A C1) →
        ∀ (ρ : DSub k d) (σ1 σ2 : TSub k 0 n),
          FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
          SemTyAt S lA ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) (RA.res ψ) →
          ∀ {lR : Nat} {R : CubPer k},
            SemTyAt S lR (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1)
                         (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 u2) R →
            R.rel DSub.id
              (.truncRec ((C1.dsubst ρ).tsubst (TSub.lift σ1)) ((f1.dsubst ρ).tsubst (TSub.lift σ1))
                ((sq1.dsubst ρ).tsubst σ1) u1)
              (.truncRec ((C2.dsubst ρ).tsubst (TSub.lift σ2)) ((f2.dsubst ρ).tsubst (TSub.lift σ2))
                ((sq2.dsubst ρ).tsubst σ2) u2))
    ?_ ?_ ?_ ?_ ?_ ?_ hu
  · -- inTrunc
    intro k ψ a1 a2 ha d n Φ Γ A C1 C2 f1 f2 sq1 sq2 _ hC hf _ ρ σ1 σ2 hΦ hΓ hRA lR R hR
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left hC
    have hIn : (TruncPer S (RA.res ψ)).rel DSub.id (.inTrunc a1) (.inTrunc a2) := by
      rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact .inTrunc ha
    obtain ⟨R1, hR1⟩ := hC1 hΦ (ctxRel_snoc_ext hΓ (semTyAt_trunc hRA) hIn)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEq : R1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hR1)
      (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
    subst R1
    have hRf : SemTyAt S lC1
        (((C1.tsubst TSub.inTruncSub).dsubst ρ).tsubst (tsubCons a1 σ1))
        (((C1.tsubst TSub.inTruncSub).dsubst ρ).tsubst (tsubCons a2 σ2)) R := by
      rw [ty_eval_inTruncSub, ty_eval_inTruncSub]
      exact hR1
    have hf12 := hf hΦ (ctxRel_snoc_ext hΓ hRA (by simpa only [CubPer.res_rel, DSub.id_comp] using ha)) hRf
    rw [tm_tsubst_cons, tm_tsubst_cons] at hf12
    exact (semTyAt_valid hR).coh_exp_step_both hf12
      (fun τ => by
        simp only [Tm.dsubst, Tm.tsubst1_dsubst]
        exact Steps.single (.truncRec_inTrunc _ _ _ _))
      (fun τ => by
        simp only [Tm.dsubst, Tm.tsubst1_dsubst]
        exact Steps.single (.truncRec_inTrunc _ _ _ _))
  · -- squash
    intro k ψ x1 x2 y1 y2 i hx ihx hy ihy d n Φ Γ A C1 C2 f1 f2 sq1 sq2 hA hC hf hsq ρ σ1 σ2 hΦ hΓ hRA lR R hR
    have hRv := semTyAt_valid hR
    let C1' : Ty k 1 := (C1.dsubst ρ).tsubst (TSub.lift σ1)
    let C2' : Ty k 1 := (C2.dsubst ρ).tsubst (TSub.lift σ2)
    let f1' : Tm k 1 := (f1.dsubst ρ).tsubst (TSub.lift σ1)
    let f2' : Tm k 1 := (f2.dsubst ρ).tsubst (TSub.lift σ2)
    let sq1' : Tm k 0 := (sq1.dsubst ρ).tsubst σ1
    let sq2' : Tm k 0 := (sq2.dsubst ρ).tsubst σ2
    let u1 : Tm k 0 := .truncRec C1' f1' sq1' x1
    let u2 : Tm k 0 := .truncRec C2' f2' sq2' x2
    let v1 : Tm k 0 := .truncRec C1' f1' sq1' y1
    let v2 : Tm k 0 := .truncRec C2' f2' sq2' y2
    obtain ⟨lC, hC'⟩ := hC
    -- Get RCx, RCy, and ihx / ihy
    have hx' : (TruncPer S (RA.res ψ)).rel DSub.id x1 x2 := by
      rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact hx
    have hy' : (TruncPer S (RA.res ψ)).rel DSub.id y1 y2 := by
      rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact hy
    obtain ⟨RCx, hRCx⟩ := hC' hΦ (ctxRel_snoc_ext hΓ (semTyAt_trunc hRA) hx')
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRCx
    obtain ⟨RCy, hRCy⟩ := hC' hΦ (ctxRel_snoc_ext hΓ (semTyAt_trunc hRA) hy')
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRCy
    have hu12 : RCx.rel DSub.id u1 u2 := ihx hA ⟨lC, hC'⟩ hf hsq ρ σ1 σ2 hΦ hΓ hRA hRCx
    have hv12 : RCy.rel DSub.id v1 v2 := ihy hA ⟨lC, hC'⟩ hf hsq ρ σ1 σ2 hΦ hΓ hRA hRCy
    -- Get R_line along `squash x.dshift y.dshift (.var 0)`
    have hΦsh := faceSat_mono DSub.shift hΦ
    have hΓsh := ctxRel_res DSub.shift hΓ
    have hRAsh : SemTyAt S lA ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
        ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
        (RA.res (DSub.comp DSub.shift ψ)) := by
      have h0 := semTyAt_dsubst DSub.shift hRA
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
    have hSqSh : (TruncPer S (RA.res (DSub.comp DSub.shift ψ))).rel DSub.id
        (.squash x1.dshift y1.dshift (.var 0)) (.squash x2.dshift y2.dshift (.var 0)) := by
      rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]
      exact squash_ok hAv (.var 0) (hx.res hAv DSub.shift) (hy.res hAv DSub.shift)
    obtain ⟨R_line, hRL⟩ := hC' hΦsh (ctxRel_snoc_ext hΓsh (semTyAt_trunc hRAsh) hSqSh)
    have hLineEq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 n) (w : Tm (k + 1) 0),
        (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons w (TSub.dsubst DSub.shift σ)) =
        ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 w := fun C σ w => by
      rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
    rw [hLineEq C1 σ1 _, hLineEq C2 σ2 _] at hRL
    have hRLv := semTyAt_valid hRL
    -- Show R_line.res (DSub.single (.var i)) = R
    have hRL_i : R_line.res (DSub.single (.var i)) = R := by
      have h0 := semTyAt_dsubst (DSub.single (.var i)) hRL
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst, DSub.single, Fin.cases_zero] at h0
      exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
        (semTyAt_mono (Nat.le_max_right lC lR) hR)
    -- Show R_line.res (DSub.single .zero) = RCx and .one = RCy
    obtain ⟨lC1, hC1'⟩ := tyEqOk_refl_left ⟨lC, hC'⟩
    have hRL_0 : R_line.res (DSub.single .zero) = RCx := by
      have h0 := semTyAt_dsubst (DSub.single .zero) hRL
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst, DSub.single, Fin.cases_zero] at h0
      obtain ⟨R0, hR0⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_trunc (semTyAt_refl_left hRA))
        (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact squash_zero_eq (y := y1) hAv hx.refl_left))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
      have hEq1 : R0 = R_line.res (DSub.single .zero) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hR0)
          (semTyAt_mono (Nat.le_max_right lC1 lC) h0)
      have hEq2 : R0 = RCx :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) (semTyAt_refl_right hR0))
          (semTyAt_mono (Nat.le_max_right lC1 lC) hRCx)
      exact hEq1.symm.trans hEq2
    have hRL_1 : R_line.res (DSub.single .one) = RCy := by
      have h0 := semTyAt_dsubst (DSub.single .one) hRL
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst, DSub.single, Fin.cases_zero] at h0
      obtain ⟨R1, hR1⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_trunc (semTyAt_refl_left hRA))
        (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact squash_one_eq (x := x1) hAv hy.refl_left))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
      have hEq1 : R1 = R_line.res (DSub.single .one) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hR1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) h0)
      have hEq2 : R1 = RCy :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) (semTyAt_refl_right hR1))
          (semTyAt_mono (Nat.le_max_right lC1 lC) hRCy)
      exact hEq1.symm.trans hEq2
    -- Unpack sq1' ~ sq2' via truncSqTy_apply
    obtain ⟨lsq, hSqTy⟩ := tyEqOk_truncSqTy hA (tyEqOk_refl_left ⟨lC, hC'⟩)
    obtain ⟨Rsq, hRsq⟩ := hSqTy hΦ hΓ
    have hsq12 : Rsq.rel DSub.id sq1' sq2' := hsq hΦ hΓ hRsq
    rw [truncSqTy_dsubst, truncSqTy_tsubst, truncSqTy_tsubst] at hRsq
    have hp : (PathPPer R_line u1 v1).rel DSub.id
        (.app (.app (.app (.app sq1' x1) y1) u1) v1)
        (.app (.app (.app (.app sq2' x2) y2) u2) v2) :=
      truncSqTy_apply hRsq hsq12 hRA hx' hy' hRCx hRCy hu12 hv12 hRL
    -- Target reducts related in R
    have hRed : R.rel DSub.id
        (truncRecSquashReduct C1' f1' sq1' x1 y1 (.var i))
        (truncRecSquashReduct C2' f2' sq2' x2 y2 (.var i)) := by
      have h0 := papp_ok hp (.var i)
      rw [dsubExt_id] at h0
      rw [← hRL_i, CubPer.res_rel_id]
      exact h0
    -- Coherent expansion over τ
    refine hRv.coh_exp hRed fun {p} τ => ?_
    cases hτi : τ i with
    | var j =>
      refine ⟨(truncRecSquashReduct C1' f1' sq1' x1 y1 (.var i)).dsubst τ,
              (truncRecSquashReduct C2' f2' sq2' x2 y2 (.var i)).dsubst τ, ?_, ?_,
              hRv.res τ (hRv.refl_left hRed), hRv.res τ (hRv.refl_right hRed)⟩
      · rw [truncRecSquashReduct_dsubst]
        simp only [Tm.dsubst, Dim.subst, hτi]
        exact Steps.single (.truncRec_squash _ _ _ _ _ j)
      · rw [truncRecSquashReduct_dsubst]
        simp only [Tm.dsubst, Dim.subst, hτi]
        exact Steps.single (.truncRec_squash _ _ _ _ _ j)
    | zero =>
      have hSub : DSub.comp τ (DSub.single (.var i)) = DSub.comp τ (DSub.single .zero) :=
        dsub_comp_single_eq_t τ (by simpa only [Dim.subst_var, Dim.subst_zero] using hτi)
      have hP0_1 : R_line.rel (DSub.comp τ (DSub.single .zero))
          ((truncRecSquashReduct C1' f1' sq1' x1 y1 (.var i)).dsubst τ) (u1.dsubst τ) := by
        have h0 := hRLv.res τ (papp_zero_eq hp)
        simpa only [u1, v1, truncRecSquashReduct, Tm.dsubst, Dim.subst_var, Dim.subst_zero, hτi] using h0
      have hu12τ : R_line.rel (DSub.comp τ (DSub.single .zero)) (u1.dsubst τ) (u2.dsubst τ) := by
        have h0 := (semTyAt_valid hRCx).res τ hu12
        rwa [← hRL_0, CubPer.res_rel, DSub.comp_id] at h0
      have hP0_12 : R_line.rel (DSub.comp τ (DSub.single .zero))
          ((truncRecSquashReduct C1' f1' sq1' x1 y1 (.var i)).dsubst τ)
          ((truncRecSquashReduct C2' f2' sq2' x2 y2 (.var i)).dsubst τ) := by
        have h0 := hRv.res τ hRed
        rwa [← hRL_i, CubPer.res_rel, DSub.comp_id, hSub] at h0
      have hLeft : R.rel τ (u1.dsubst τ) ((truncRecSquashReduct C1' f1' sq1' x1 y1 (.var i)).dsubst τ) := by
        rw [← hRL_i, CubPer.res_rel, hSub]
        exact hRLv.sym hP0_1
      have hRight : R.rel τ (u2.dsubst τ) ((truncRecSquashReduct C2' f2' sq2' x2 y2 (.var i)).dsubst τ) := by
        rw [← hRL_i, CubPer.res_rel, hSub]
        exact hRLv.trans (hRLv.sym hu12τ) (hRLv.trans (hRLv.sym hP0_1) hP0_12)
      refine ⟨u1.dsubst τ, u2.dsubst τ, ?_, ?_, hLeft, hRight⟩
      · simp only [u1, Tm.dsubst, Dim.subst_var, hτi]
        exact steps_truncRec (Steps.single (.squash_zero _ _))
      · simp only [u2, Tm.dsubst, Dim.subst_var, hτi]
        exact steps_truncRec (Steps.single (.squash_zero _ _))
    | one =>
      have hSub : DSub.comp τ (DSub.single (.var i)) = DSub.comp τ (DSub.single .one) :=
        dsub_comp_single_eq_t τ (by simpa only [Dim.subst_var, Dim.subst_one] using hτi)
      have hP1_1 : R_line.rel (DSub.comp τ (DSub.single .one))
          ((truncRecSquashReduct C1' f1' sq1' x1 y1 (.var i)).dsubst τ) (v1.dsubst τ) := by
        have h0 := hRLv.res τ (papp_one_eq hp)
        simpa only [u1, v1, truncRecSquashReduct, Tm.dsubst, Dim.subst_var, Dim.subst_one, hτi] using h0
      have hv12τ : R_line.rel (DSub.comp τ (DSub.single .one)) (v1.dsubst τ) (v2.dsubst τ) := by
        have h0 := (semTyAt_valid hRCy).res τ hv12
        rwa [← hRL_1, CubPer.res_rel, DSub.comp_id] at h0
      have hP1_12 : R_line.rel (DSub.comp τ (DSub.single .one))
          ((truncRecSquashReduct C1' f1' sq1' x1 y1 (.var i)).dsubst τ)
          ((truncRecSquashReduct C2' f2' sq2' x2 y2 (.var i)).dsubst τ) := by
        have h0 := hRv.res τ hRed
        rwa [← hRL_i, CubPer.res_rel, DSub.comp_id, hSub] at h0
      have hLeft : R.rel τ (v1.dsubst τ) ((truncRecSquashReduct C1' f1' sq1' x1 y1 (.var i)).dsubst τ) := by
        rw [← hRL_i, CubPer.res_rel, hSub]
        exact hRLv.sym hP1_1
      have hRight : R.rel τ (v2.dsubst τ) ((truncRecSquashReduct C2' f2' sq2' x2 y2 (.var i)).dsubst τ) := by
        rw [← hRL_i, CubPer.res_rel, hSub]
        exact hRLv.trans (hRLv.sym hv12τ) (hRLv.trans (hRLv.sym hP1_1) hP1_12)
      refine ⟨v1.dsubst τ, v2.dsubst τ, ?_, ?_, hLeft, hRight⟩
      · simp only [v1, Tm.dsubst, Dim.subst_var, hτi]
        exact steps_truncRec (Steps.single (.squash_one _ _))
      · simp only [v2, Tm.dsubst, Dim.subst_var, hτi]
        exact steps_truncRec (Steps.single (.squash_one _ _))
  · -- fhcom
    intro k ψ X1 X2 r r' φ1 φ2 t1 t2 a1 a2 _ _ hφ ht ha iha hbd1 hbd2
      d n Φ Γ A C1 C2 f1 f2 sq1 sq2 hA hC hf hsq ρ σ1 σ2 hΦ hΓ hRA lR R hR
    have hCf : TyEqOk S Φ (.snoc Γ A) (C1.tsubst TSub.inTruncSub) (C2.tsubst TSub.inTruncSub) :=
      tyEqOk_inTruncSub hA hC
    have hCsq : TyEqOk S Φ Γ (truncSqTy A C1) (truncSqTy A C2) :=
      tyEqOk_truncSqTy hA hC
    let C1' : Ty k 1 := (C1.dsubst ρ).tsubst (TSub.lift σ1)
    let C2' : Ty k 1 := (C2.dsubst ρ).tsubst (TSub.lift σ2)
    let f1' : Tm k 1 := (f1.dsubst ρ).tsubst (TSub.lift σ1)
    let f2' : Tm k 1 := (f2.dsubst ρ).tsubst (TSub.lift σ2)
    let sq1' : Tm k 0 := (sq1.dsubst ρ).tsubst σ1
    let sq2' : Tm k 0 := (sq2.dsubst ρ).tsubst σ2
    let fill1 : Tm (k + 1) 0 := fhcomFill (.trunc X1) r φ1 t1 a1
    let fill2 : Tm (k + 1) 0 := fhcomFill (.trunc X2) r φ2 t2 a2
    have hFill : TruncRel S RA (DSub.comp DSub.shift ψ) fill1 fill2 :=
      fhcomFill_trunc_ok hAv hφ (fun τ s hτ => (ht τ s hτ).1) ha (fun τ hτ => (hbd1 τ hτ).1)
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
    have hFill_per : (TruncPer S (RA.res (DSub.comp DSub.shift ψ))).rel DSub.id fill1 fill2 := by
      rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact hFill
    obtain ⟨RC_line, hC_line⟩ := hC' hΦsh (ctxRel_snoc_ext hΓsh (semTyAt_trunc hRAsh) hFill_per)
    have hLineEq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 n) (u : Tm (k + 1) 0),
        (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons u (TSub.dsubst DSub.shift σ)) =
        ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 u := fun C σ u => by
      rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
    rw [hLineEq C1 σ1 fill1, hLineEq C2 σ2 fill2] at hC_line
    have hRCv := semTyAt_valid hC_line
    have hRC_r' : RC_line.res (DSub.single r') = R := by
      have h0 := semTyAt_dsubst (DSub.single r') hC_line
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
      rw [← Tm.dsubst1, ← Tm.dsubst1, fhcomFill_trunc_dsubst1, fhcomFill_trunc_dsubst1] at h0
      exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
        (semTyAt_mono (Nat.le_max_right lC lR) hR)
    have hTube12 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ1 →
        RC_line.rel (DSub.lift τ)
          ((Tm.truncRec C1'.dshift f1'.dshift sq1'.dshift t1).dsubst (DSub.lift τ))
          ((Tm.truncRec C2'.dshift f2'.dshift sq2'.dshift t2).dsubst (DSub.lift τ)) := by
      intro p τ hτ
      have hθ_raw := ht (DSub.comp DSub.shift τ) (.var 0) (cofSat_mono DSub.shift τ φ1 hτ)
      have hθ : TruncRel S RA (DSub.comp (DSub.comp DSub.shift τ) ψ)
          (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) := by
        simpa only [dsubExt_shift_var0_t] using hθ_raw.1
      have hLineτ : SemTyAt S lC
          ((C1'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill1.dsubst (DSub.lift τ)))
          ((C2'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill2.dsubst (DSub.lift τ)))
          (RC_line.res (DSub.lift τ)) := by
        simpa only [Ty.tsubst1_dsubst] using semTyAt_dsubst (DSub.lift τ) hC_line
      have hFill1_t1 : TruncRel S RA (DSub.comp DSub.shift (DSub.comp τ ψ))
          (fill1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) :=
        fhcomFill_trunc_face hAv τ hτ (by rw [DSub.comp_assoc]; exact hθ.refl_left) (fun σ hσ => (hbd1 σ hσ).1)
      have hFill2_t2 : TruncRel S RA (DSub.comp DSub.shift (DSub.comp τ ψ))
          (fill2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) :=
        fhcomFill_trunc_face hAv τ ((hφ τ).mp hτ) (by rw [DSub.comp_assoc]; exact hθ.refl_right)
          (fun σ hσ => (hbd2 σ ((hφ σ).mpr hσ)).1)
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
          tsub_dsubst_comp_t, DSub.shift_lift, TSub.dsubst_lift]
      rw [hC_eq C1 σ1, hC_eq C2 σ2] at hLineτ
      obtain ⟨Rt1, hRt1⟩ := hC1 hΦt (ctxRel_snoc_ext (ctxRel_refl_left hΓt) (semTyAt_trunc (semTyAt_refl_left hRAt))
        (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill1_t1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRt1
      have hEq1 : Rt1 = RC_line.res (DSub.lift τ) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRt1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLineτ)
      subst hEq1
      obtain ⟨Rt2, hRt2⟩ := hC2 hΦt (ctxRel_snoc_ext (ctxRel_refl_right hΓt) (semTyAt_trunc (semTyAt_refl_right hRAt))
        (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill2_t2))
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
      have hCall := hθ_raw.2 hA ⟨lC, hC'⟩ hf hsq
        (DSub.comp (DSub.comp DSub.shift τ) ρ)
        (TSub.dsubst (DSub.comp DSub.shift τ) σ1) (TSub.dsubst (DSub.comp DSub.shift τ) σ2)
        hΦt hΓt hRAt (by simpa only [dsubExt_shift_var0_t] using hT12Ty)
      rw [CubPer.res_rel_id] at hCall
      simpa only [dsubExt_shift_var0_t, C1', C2', f1', f2', sq1', sq2', truncRec_dshift_dsubst_lift] using hCall
    have hCap12 : RC_line.rel (DSub.single r) (.truncRec C1' f1' sq1' a1) (.truncRec C2' f2' sq2' a2) := by
      have hLine_r : SemTyAt S lC (C1'.tsubst1 (fill1.dsubst1 r)) (C2'.tsubst1 (fill2.dsubst1 r))
          (RC_line.res (DSub.single r)) := by
        simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] using
          semTyAt_dsubst (DSub.single r) hC_line
      obtain ⟨Ra1, hRa1⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_trunc (semTyAt_refl_left hRA))
        (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact fhcomFill_trunc_at_r (A := X1) (r := r) (φ := φ1) (t := t1) hAv ha.refl_left))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
      have hEq1 : Ra1 = RC_line.res (DSub.single r) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRa1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLine_r)
      subst hEq1
      obtain ⟨Ra2, hRa2⟩ := hC2 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_trunc (semTyAt_refl_right hRA))
        (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact fhcomFill_trunc_at_r (A := X2) (r := r) (φ := φ2) (t := t2) hAv ha.refl_right))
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
      have hCall := iha hA ⟨lC, hC'⟩ hf hsq ρ σ1 σ2 hΦ hΓ hRA hCa
      simpa only [CubPer.res_rel_id] using hCall
    have hCompat1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ1 →
        RC_line.rel (DSub.comp τ (DSub.single r))
          (((Tm.truncRec C1'.dshift f1'.dshift sq1'.dshift t1).dsubst1 r).dsubst τ)
          ((Tm.truncRec C1' f1' sq1' a1).dsubst τ) := by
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
      obtain ⟨Ra1, hRa1⟩ := hC1 hΦτ (ctxRel_snoc_ext hΓ1τ (semTyAt_trunc hRA1τ)
        (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact (fhcomFill_trunc_at_r (A := X1) (r := r) (φ := φ1) (t := t1) hAv ha.refl_left).res hAv τ))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
      have hEq1 : Ra1 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRa1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLine_rτ)
      subst hEq1
      obtain ⟨Rta1, hRta1⟩ := hC1 hΦτ (ctxRel_snoc_ext hΓ1τ (semTyAt_trunc hRA1τ)
        (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact (hbd1 τ hτ).1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRta1
      have hEq2 : Rta1 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_right hRta1 (semTyAt_refl_right hRa1)
      subst hEq2
      have hCall := (hbd1 τ hτ).2 hA (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hf)
        (tmEqOk_refl_left hsq) (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) hΦτ hΓ1τ hRA1τ hRta1
      rw [CubPer.res_rel_id] at hCall
      simpa only [truncRec_dshift_dsubst1, C1', f1', sq1', truncRec_dsubst_eval] using hCall
    have hCompat2 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ2 →
        RC_line.rel (DSub.comp τ (DSub.single r))
          (((Tm.truncRec C2'.dshift f2'.dshift sq2'.dshift t2).dsubst1 r).dsubst τ)
          ((Tm.truncRec C2' f2' sq2' a2).dsubst τ) := by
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
      obtain ⟨Ra2, hRa2⟩ := hC2 hΦτ (ctxRel_snoc_ext hΓ2τ (semTyAt_trunc hRA2τ)
        (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact (fhcomFill_trunc_at_r (A := X2) (r := r) (φ := φ2) (t := t2) hAv ha.refl_right).res hAv τ))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
      have hEq1 : Ra2 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lC) hRa2)
          (semTyAt_mono (Nat.le_max_right lC2 lC) hLine_rτ)
      subst hEq1
      obtain ⟨Rta2, hRta2⟩ := hC2 hΦτ (ctxRel_snoc_ext hΓ2τ (semTyAt_trunc hRA2τ)
        (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact (hbd2 τ hτ).1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRta2
      have hEq2 : Rta2 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_right hRta2 (semTyAt_refl_right hRa2)
      subst hEq2
      have hCall := (hbd2 τ hτ).2 hA (tyEqOk_refl_right ⟨lC, hC'⟩)
        (tmEqOk_conv (tmEqOk_refl_right hf) hCf)
        (tmEqOk_conv (tmEqOk_refl_right hsq) hCsq)
        (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) hΦτ hΓ2τ hRA2τ hRta2
      rw [CubPer.res_rel_id] at hCall
      simpa only [truncRec_dshift_dsubst1, C2', f2', sq2', truncRec_dsubst_eval] using hCall
    have hRed12 : RC_line.rel (DSub.single r')
        (truncRecFhcomReduct X1 C1' f1' sq1' r r' φ1 t1 a1)
        (truncRecFhcomReduct X2 C2' f2' sq2' r r' φ2 t2 a2) :=
      KanTy.com hC_line (semTyAt_kanTy lC hC_line) r r' φ1 φ2 _ _ _ _ hφ hTube12 hCap12 hCompat1
    have hLeft := truncRec_fhcom_step_left (semTyAt_refl_left hC_line) hRed12
      (hRCv.refl_left hCap12) (fun τ hτ => hRCv.refl_left (hTube12 τ hτ)) hCompat1
    have hRight := truncRec_fhcom_step_left (semTyAt_refl_right hC_line) (hRCv.refl_right hRed12)
      (hRCv.refl_right hCap12) (fun τ hτ => hRCv.refl_right (hTube12 τ ((hφ τ).mpr hτ))) hCompat2
    have hFin := hRCv.trans hLeft (hRCv.sym hRight)
    rw [← CubPer.res_rel_id, hRC_r'] at hFin
    exact hFin
  · -- coh_exp
    intro k ψ v1 v2 v1' v2' hv' ih' hexp
      d n Φ Γ A C1 C2 f1 f2 sq1 sq2 hA hC hf hsq ρ σ1 σ2 hΦ hΓ hRA lR R hR
    have hRv := semTyAt_valid hR
    have hCf : TyEqOk S Φ (.snoc Γ A) (C1.tsubst TSub.inTruncSub) (C2.tsubst TSub.inTruncSub) :=
      tyEqOk_inTruncSub hA hC
    have hCsq : TyEqOk S Φ Γ (truncSqTy A C1) (truncSqTy A C2) :=
      tyEqOk_truncSqTy hA hC
    obtain ⟨lC, hC'⟩ := hC
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left ⟨lC, hC'⟩
    obtain ⟨lC2, hC2⟩ := tyEqOk_refl_right ⟨lC, hC'⟩
    have hv1_eq : (TruncPer S (RA.res ψ)).rel DSub.id v1 v1' := by
      rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]
      refine TruncRel.coh_exp hv'.refl_left fun τ => ?_
      obtain ⟨u1, _, hs1τ, _, hu1τ, _, _, _⟩ := hexp τ
      exact .mk hs1τ .refl hu1τ (hv'.res hAv τ).refl_left
    have hv2_eq : (TruncPer S (RA.res ψ)).rel DSub.id v2 v2' := by
      rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]
      refine TruncRel.coh_exp hv'.refl_right fun τ => ?_
      obtain ⟨_, u2, _, hs2τ, _, _, hu2τ, _⟩ := hexp τ
      exact .mk hs2τ .refl hu2τ (hv'.res hAv τ).refl_right
    obtain ⟨Rv1, hRv1⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_trunc (semTyAt_refl_left hRA)) hv1_eq)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRv1
    have hEq1 : Rv1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hRv1)
      (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
    subst Rv1
    obtain ⟨Rv2, hRv2⟩ := hC2 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_trunc (semTyAt_refl_right hRA)) hv2_eq)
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
    have hTarget := ih' hA ⟨lC, hC'⟩ hf hsq ρ σ1 σ2 hΦ hΓ hRA hR'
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
    obtain ⟨Rw1, hRw1⟩ := hC1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_trunc (semTyAt_refl_left hRAτ))
      (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact hw1))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRw1
    have hEqw1 : Rw1 = R.res τ :=
      semTyAt_unique_right (semTyAt_mono (Nat.le_max_left lC1 lmR) hRw1)
        (semTyAt_mono (Nat.le_max_right lC1 lmR) hR1τ)
    subst hEqw1
    have hL := ihw1 hA (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hf) (tmEqOk_refl_left hsq)
      (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) hΦτ (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRAτ) hRw1
    have hR2τ : SemTyAt S lmR
        (((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (v2'.dsubst τ))
        (((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (v2'.dsubst τ))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_right hR')
      rw [Ty.tsubst1_dsubst] at h0
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨Rw2, hRw2⟩ := hC2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_trunc (semTyAt_refl_right hRAτ))
      (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact hw2))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRw2
    have hEqw2 : Rw2 = R.res τ :=
      semTyAt_unique_right (semTyAt_mono (Nat.le_max_left lC2 lmR) hRw2)
        (semTyAt_mono (Nat.le_max_right lC2 lmR) hR2τ)
    subst hEqw2
    have hRhs := ihw2 hA (tyEqOk_refl_right ⟨lC, hC'⟩)
      (tmEqOk_conv (tmEqOk_refl_right hf) hCf)
      (tmEqOk_conv (tmEqOk_refl_right hsq) hCsq)
      (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) hΦτ (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRAτ) hRw2
    rw [CubPer.res_rel_id] at hL hRhs
    refine ⟨_, _, steps_truncRec hs1, steps_truncRec hs2, ?_, ?_⟩
    · simpa only [truncRec_dsubst_eval, DSub.comp_id, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
        TSub.dsubst_lift, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hL
    · simpa only [truncRec_dsubst_eval, DSub.comp_id, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
        TSub.dsubst_lift, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hRhs
  · -- sym
    intro k ψ v1 v2 _ ih d n Φ Γ A C1 C2 f1 f2 sq1 sq2 hA hC hf hsq ρ σ1 σ2 hΦ hΓ hRA lR R hR
    have hCf : TyEqOk S Φ (.snoc Γ A) (C1.tsubst TSub.inTruncSub) (C2.tsubst TSub.inTruncSub) :=
      tyEqOk_inTruncSub hA hC
    have hCsq : TyEqOk S Φ Γ (truncSqTy A C1) (truncSqTy A C2) :=
      tyEqOk_truncSqTy hA hC
    exact (semTyAt_valid hR).sym (ih hA (tyEqOk_sym hC)
      (tmEqOk_conv (tmEqOk_sym hf) hCf)
      (tmEqOk_conv (tmEqOk_sym hsq) hCsq)
      ρ σ2 σ1 hΦ (ctxRel_sym hΓ) (semTyAt_sym hRA) (semTyAt_sym hR))
  · -- trans
    intro k ψ v1 v2 v3 hv12 _ ih12 ih23 d n Φ Γ A C1 C2 f1 f2 sq1 sq2 hA hC hf hsq ρ σ1 σ2 hΦ hΓ hRA lR R hR
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left hC
    obtain ⟨Rmid, hRmid⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_trunc (semTyAt_refl_left hRA))
      (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact hv12))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid
    have hEq : Rmid = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hRmid)
      (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
    subst Rmid
    have hR23 : SemTyAt S (max lC1 lR)
        (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 v2)
        (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 v3) R :=
      semTyAt_trans (semTyAt_mono (Nat.le_max_left lC1 lR) (semTyAt_sym hRmid))
        (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
    have h1 := ih12 hA (tyEqOk_refl_left hC) (tmEqOk_refl_left hf) (tmEqOk_refl_left hsq)
      ρ σ1 σ1 hΦ (ctxRel_refl_left hΓ) (semTyAt_refl_left hRA) hRmid
    have h2 := ih23 hA hC hf hsq ρ σ1 σ2 hΦ hΓ hRA hR23
    exact (semTyAt_valid hR).trans h1 h2

theorem tmEqOk_truncRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {C1 C2 : Ty d (n + 1)} {f1 f2 : Tm d (n + 1)} {sq1 sq2 x1 x2 : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hC : TyEqOk S Φ (.snoc Γ (.trunc A)) C1 C2)
    (hf : TmEqOk S Φ (.snoc Γ A) f1 f2 (C1.tsubst TSub.inTruncSub))
    (hsq : TmEqOk S Φ Γ sq1 sq2 (truncSqTy A C1))
    (hx : TmEqOk S Φ Γ x1 x2 (.trunc A)) :
    TmEqOk S Φ Γ (.truncRec C1 f1 sq1 x1) (.truncRec C2 f2 sq2 x2) (C1.tsubst1 x1) := by
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  have hx' : TruncRel S RA DSub.id ((x1.dsubst ρ).tsubst σ1) ((x2.dsubst ρ).tsubst σ2) :=
    hx hΦ hΓ (semTyAt_trunc hRA)
  obtain ⟨RC, hRC⟩ := hC' hΦ (ctxRel_snoc_ext hΓ (semTyAt_trunc hRA) hx')
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRC
  rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
  have hEq : RC = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC l) hRC)
    (semTyAt_mono (Nat.le_max_right lC l) hR)
  subst RC
  exact truncRec_ind_ok (semTyAt_valid hRA) hx' ⟨lA, hA'⟩ ⟨lC, hC'⟩ hf hsq
    ρ σ1 σ2 hΦ hΓ (by rwa [CubPer.res_id]) hRC

theorem tmEqOk_truncRec_inTrunc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq a : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hf : TermOk S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub))
    (ha : TermOk S Φ Γ a A) :
    TmEqOk S Φ Γ (.truncRec C f sq (.inTrunc a)) (f.tsubst1 a) (C.tsubst1 (.inTrunc a)) := by
  obtain ⟨lA, hA'⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  have ha12 := ha hΦ hΓ hRA
  have hRf : SemTyAt S lR
      (((C.tsubst TSub.inTruncSub).dsubst ρ).tsubst (tsubCons ((a.dsubst ρ).tsubst σ1) σ1))
      (((C.tsubst TSub.inTruncSub).dsubst ρ).tsubst (tsubCons ((a.dsubst ρ).tsubst σ2) σ2)) R := by
    rw [ty_eval_inTruncSub, ty_eval_inTruncSub]
    simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hR
  have hf12 := hf hΦ (ctxRel_snoc_ext hΓ hRA ha12) hRf
  rw [tm_tsubst_cons, tm_tsubst_cons, ← tm_eval_tsubst1, ← tm_eval_tsubst1] at hf12
  refine (semTyAt_valid hR).coh_exp_step_left hf12 fun τ => ?_
  rw [tm_eval_tsubst1, Tm.tsubst1_dsubst]
  exact Steps.single (.truncRec_inTrunc _ _ _ _)

theorem tmEqOk_truncRec_squash {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq x y : Tm d n} (r : Dim d)
    (hA : TyOk S Φ Γ A)
    (hC : TyOk S Φ (.snoc Γ (.trunc A)) C)
    (hf : TermOk S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub))
    (hsq : TermOk S Φ Γ sq (truncSqTy A C))
    (hx : TermOk S Φ Γ x (.trunc A))
    (hy : TermOk S Φ Γ y (.trunc A)) :
    TmEqOk S Φ Γ (.truncRec C f sq (.squash x y r))
      (truncRecSquashReduct C f sq x y r) (C.tsubst1 (.squash x y r)) := by
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  have hRv := semTyAt_valid hR
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  have hAv := semTyAt_valid hRA
  let C1' : Ty k 1 := (C.dsubst ρ).tsubst (TSub.lift σ1)
  let C2' : Ty k 1 := (C.dsubst ρ).tsubst (TSub.lift σ2)
  let f1' : Tm k 1 := (f.dsubst ρ).tsubst (TSub.lift σ1)
  let f2' : Tm k 1 := (f.dsubst ρ).tsubst (TSub.lift σ2)
  let sq1' : Tm k 0 := (sq.dsubst ρ).tsubst σ1
  let sq2' : Tm k 0 := (sq.dsubst ρ).tsubst σ2
  let x1 : Tm k 0 := (x.dsubst ρ).tsubst σ1
  let x2 : Tm k 0 := (x.dsubst ρ).tsubst σ2
  let y1 : Tm k 0 := (y.dsubst ρ).tsubst σ1
  let y2 : Tm k 0 := (y.dsubst ρ).tsubst σ2
  let rk : Dim k := r.subst ρ
  let u1 : Tm k 0 := .truncRec C1' f1' sq1' x1
  let u2 : Tm k 0 := .truncRec C2' f2' sq2' x2
  let v1 : Tm k 0 := .truncRec C1' f1' sq1' y1
  let v2 : Tm k 0 := .truncRec C2' f2' sq2' y2
  have hx12 : TruncRel S RA DSub.id x1 x2 := hx hΦ hΓ (semTyAt_trunc hRA)
  have hy12 : TruncRel S RA DSub.id y1 y2 := hy hΦ hΓ (semTyAt_trunc hRA)
  obtain ⟨RCx, hRCx⟩ := hC' hΦ (ctxRel_snoc_ext hΓ (semTyAt_trunc hRA) hx12)
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRCx
  obtain ⟨RCy, hRCy⟩ := hC' hΦ (ctxRel_snoc_ext hΓ (semTyAt_trunc hRA) hy12)
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRCy
  have hu12 : RCx.rel DSub.id u1 u2 :=
    truncRec_ind_ok hAv hx12 ⟨lA, hA'⟩ ⟨lC, hC'⟩ hf hsq ρ σ1 σ2 hΦ hΓ (by rwa [CubPer.res_id]) hRCx
  have hv12 : RCy.rel DSub.id v1 v2 :=
    truncRec_ind_ok hAv hy12 ⟨lA, hA'⟩ ⟨lC, hC'⟩ hf hsq ρ σ1 σ2 hΦ hΓ (by rwa [CubPer.res_id]) hRCy
  have hΦsh := faceSat_mono DSub.shift hΦ
  have hΓsh := ctxRel_res DSub.shift hΓ
  have hRAsh : SemTyAt S lA ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
      ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2)) (RA.res DSub.shift) := by
    have h0 := semTyAt_dsubst DSub.shift hRA
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
  have hSqSh : (TruncPer S (RA.res DSub.shift)).rel DSub.id
      (.squash x1.dshift y1.dshift (.var 0)) (.squash x2.dshift y2.dshift (.var 0)) := by
    rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]
    have h0 := squash_ok hAv (.var 0) (hx12.res hAv DSub.shift) (hy12.res hAv DSub.shift)
    rwa [DSub.comp_id] at h0
  obtain ⟨R_line, hRL⟩ := hC' hΦsh (ctxRel_snoc_ext hΓsh (semTyAt_trunc hRAsh) hSqSh)
  have hLineEq : ∀ (σ : TSub k 0 n) (w : Tm (k + 1) 0),
      (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons w (TSub.dsubst DSub.shift σ)) =
      ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 w := fun σ w => by
    rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
  rw [hLineEq σ1 _, hLineEq σ2 _] at hRL
  have hRLv := semTyAt_valid hRL
  have hRL_r : R_line.res (DSub.single rk) = R := by
    have h0 := semTyAt_dsubst (DSub.single rk) hRL
    simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
      Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst, DSub.single, Fin.cases_zero] at h0
    rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
    exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
      (semTyAt_mono (Nat.le_max_right lC lR) hR)
  obtain ⟨lsq, hSqTy⟩ := tyEqOk_truncSqTy ⟨lA, hA'⟩ ⟨lC, hC'⟩
  obtain ⟨Rsq, hRsq⟩ := hSqTy hΦ hΓ
  have hsq12 : Rsq.rel DSub.id sq1' sq2' := hsq hΦ hΓ hRsq
  rw [truncSqTy_dsubst, truncSqTy_tsubst, truncSqTy_tsubst] at hRsq
  have hp : (PathPPer R_line u1 v1).rel DSub.id
      (.app (.app (.app (.app sq1' x1) y1) u1) v1)
      (.app (.app (.app (.app sq2' x2) y2) u2) v2) :=
    truncSqTy_apply hRsq hsq12 hRA hx12 hy12 hRCx hRCy hu12 hv12 hRL
  have hRed : R.rel DSub.id
      (truncRecSquashReduct C1' f1' sq1' x1 y1 rk)
      (truncRecSquashReduct C2' f2' sq2' x2 y2 rk) := by
    have h0 := papp_ok hp rk
    rw [dsubExt_id] at h0
    rw [← hRL_r, CubPer.res_rel_id]
    exact h0
  rw [truncRecSquashReduct_dsubst, truncRecSquashReduct_tsubst]
  refine hRv.coh_exp_left hRed fun {p} τ => ?_
  cases hrt : rk.subst τ with
  | var j =>
    refine ⟨(truncRecSquashReduct C1' f1' sq1' x1 y1 rk).dsubst τ, ?_,
      hRv.res τ (hRv.refl_left hRed)⟩
    rw [truncRecSquashReduct_dsubst]
    simp only [Tm.dsubst, Tm.tsubst]
    rw [show Dim.subst τ (Dim.subst ρ r) = rk.subst τ from rfl, hrt]
    exact Steps.single (.truncRec_squash _ _ _ _ _ j)
  | zero =>
    have hSub : DSub.comp τ (DSub.single rk) = DSub.comp τ (DSub.single .zero) :=
      dsub_comp_single_eq_t τ (by simpa only [Dim.subst_zero] using hrt)
    have hP0 : R_line.rel (DSub.comp τ (DSub.single .zero))
        ((truncRecSquashReduct C1' f1' sq1' x1 y1 rk).dsubst τ) (u1.dsubst τ) := by
      have h0 := hRLv.res τ (papp_zero_eq hp)
      simpa only [u1, v1, truncRecSquashReduct, Tm.dsubst, Dim.subst_zero, hrt] using h0
    refine ⟨u1.dsubst τ, ?_, ?_⟩
    · simp only [u1, Tm.dsubst, Tm.tsubst]
      rw [show Dim.subst τ (Dim.subst ρ r) = rk.subst τ from rfl, hrt]
      exact steps_truncRec (Steps.single (.squash_zero _ _))
    · rw [← hRL_r, CubPer.res_rel, DSub.comp_id, hSub]
      exact hRLv.sym hP0
  | one =>
    have hSub : DSub.comp τ (DSub.single rk) = DSub.comp τ (DSub.single .one) :=
      dsub_comp_single_eq_t τ (by simpa only [Dim.subst_one] using hrt)
    have hP1 : R_line.rel (DSub.comp τ (DSub.single .one))
        ((truncRecSquashReduct C1' f1' sq1' x1 y1 rk).dsubst τ) (v1.dsubst τ) := by
      have h0 := hRLv.res τ (papp_one_eq hp)
      simpa only [u1, v1, truncRecSquashReduct, Tm.dsubst, Dim.subst_one, hrt] using h0
    refine ⟨v1.dsubst τ, ?_, ?_⟩
    · simp only [v1, Tm.dsubst, Tm.tsubst]
      rw [show Dim.subst τ (Dim.subst ρ r) = rk.subst τ from rfl, hrt]
      exact steps_truncRec (Steps.single (.squash_one _ _))
    · rw [← hRL_r, CubPer.res_rel, DSub.comp_id, hSub]
      exact hRLv.sym hP1

set_option maxHeartbeats 800000 in
theorem tmEqOk_truncRec_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq : Tm d n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hC : TyOk S Φ (.snoc Γ (.trunc A)) C)
    (hf : TermOk S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub))
    (hsq : TermOk S Φ Γ sq (truncSqTy A C))
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.trunc A.dshift))
    (ha : TermOk S Φ Γ a (.trunc A))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) a (.trunc A)) :
    TmEqOk S Φ Γ (.truncRec C f sq (.fhcom (.trunc A) r r' φ t a))
      (truncRecFhcomReduct A C f sq r r' φ t a) (C.tsubst1 (.fhcom (.trunc A) r r' φ t a)) := by
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  have hAv := semTyAt_valid hRA
  let A1' : Ty k 0 := (A.dsubst ρ).tsubst σ1
  let A2' : Ty k 0 := (A.dsubst ρ).tsubst σ2
  let C1' : Ty k 1 := (C.dsubst ρ).tsubst (TSub.lift σ1)
  let C2' : Ty k 1 := (C.dsubst ρ).tsubst (TSub.lift σ2)
  let f1' : Tm k 1 := (f.dsubst ρ).tsubst (TSub.lift σ1)
  let f2' : Tm k 1 := (f.dsubst ρ).tsubst (TSub.lift σ2)
  let sq1' : Tm k 0 := (sq.dsubst ρ).tsubst σ1
  let sq2' : Tm k 0 := (sq.dsubst ρ).tsubst σ2
  let t1 : Tm (k + 1) 0 := (t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)
  let t2 : Tm (k + 1) 0 := (t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  let a1 : Tm k 0 := (a.dsubst ρ).tsubst σ1
  let a2 : Tm k 0 := (a.dsubst ρ).tsubst σ2
  let rk : Dim k := r.subst ρ
  let rk' : Dim k := r'.subst ρ
  let φk : Cof k := φ.dsubst ρ
  have ha12 : TruncRel S RA DSub.id a1 a2 := ha hΦ hΓ (semTyAt_trunc hRA)
  have ht12 : ∀ {p : Nat} (τ : DSub p k) (s : Dim p), CofSat τ φk →
      TruncRel S RA (DSub.comp τ DSub.id) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) := by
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
        (((Ty.trunc A.dshift).dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ1))
        (((Ty.trunc A.dshift).dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2))
        (TruncPer S (RA.res τ)) := by
      have h0 := semTyAt_dsubst τ hRA
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at h0
      simpa only [Ty.dsubst, Ty.tsubst, Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using semTyAt_trunc h0
    have h0 := ht hΦ' hΓ' hAτ
    have hE : ∀ (σ : TSub k 0 n),
        (t.dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ) =
        ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst (dsubExt τ s) := fun σ => by
      rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, dsubExt_comp_lift]
      congr 1; funext x
      simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsub_dsubExt_comp_shift]
    rw [hE σ1, hE σ2, ← truncPer_res, CubPer.res_rel, DSub.id_comp] at h0
    rwa [DSub.comp_id]
  have hbd1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      TruncRel S RA (DSub.comp τ DSub.id) ((t1.dsubst1 rk).dsubst τ) (a1.dsubst τ) := by
    intro p τ hτ
    have hΦτ : FaceSat (DSub.comp τ ρ) (φ :: Φ) :=
      faceSat_cons (by rwa [cofSat_dsubst] at hτ) (faceSat_mono τ hΦ)
    have hAτ : SemTyAt S lA
        (((Ty.trunc A).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.trunc A).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (TruncPer S (RA.res τ)) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_left hRA)
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at h0
      exact semTyAt_trunc h0
    have h0 := hbd hΦτ (ctxRel_refl_left (ctxRel_res τ hΓ)) hAτ
    have hL : ((t.dsubst1 r).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) =
        (t1.dsubst1 rk).dsubst τ := by
      have hLiftD : TSub.dsubst (DSub.lift τ) (TSub.dshift σ1) = TSub.dshift (TSub.dsubst τ σ1) := by
        funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.shift_lift]
      rw [tm_eval_dsubst1, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
        DSub.lift_comp, hLiftD, ← Dim.subst_comp]
    have hR0 : (a.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) = a1.dsubst τ := by
      rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
    rw [hL, hR0, ← truncPer_res, CubPer.res_rel, DSub.id_comp] at h0
    rwa [DSub.comp_id]
  let fill1 : Tm (k + 1) 0 := fhcomFill (.trunc A1') rk φk t1 a1
  let fill2 : Tm (k + 1) 0 := fhcomFill (.trunc A2') rk φk t2 a2
  have hFill : TruncRel S RA (DSub.comp DSub.shift DSub.id) fill1 fill2 :=
    fhcomFill_trunc_ok hAv (fun _ => Iff.rfl) ht12 ha12 hbd1
  have hΦsh := faceSat_mono DSub.shift hΦ
  have hΓsh := ctxRel_res DSub.shift hΓ
  have hRAsh : SemTyAt S lA ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
      ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2)) (RA.res DSub.shift) := by
    have h0 := semTyAt_dsubst DSub.shift hRA
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
  obtain ⟨RC_line, hC_line⟩ := hC' hΦsh (ctxRel_snoc_ext hΓsh (semTyAt_trunc hRAsh)
    (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; rwa [DSub.comp_id] at hFill))
  have hLineEq : ∀ (σ : TSub k 0 n) (u : Tm (k + 1) 0),
      (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons u (TSub.dsubst DSub.shift σ)) =
      ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 u := fun σ u => by
    rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
  rw [hLineEq σ1 fill1, hLineEq σ2 fill2] at hC_line
  have hRCv := semTyAt_valid hC_line
  have hRC_r' : RC_line.res (DSub.single rk') = R := by
    have h0 := semTyAt_dsubst (DSub.single rk') hC_line
    simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
    rw [← Tm.dsubst1, ← Tm.dsubst1, fhcomFill_trunc_dsubst1, fhcomFill_trunc_dsubst1] at h0
    rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
    exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
      (semTyAt_mono (Nat.le_max_right lC lR) hR)
  have hTube12 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      RC_line.rel (DSub.lift τ)
        ((Tm.truncRec C1'.dshift f1'.dshift sq1'.dshift t1).dsubst (DSub.lift τ))
        ((Tm.truncRec C2'.dshift f2'.dshift sq2'.dshift t2).dsubst (DSub.lift τ)) := by
    intro p τ hτ
    have hθ : TruncRel S RA (DSub.comp (DSub.comp DSub.shift τ) DSub.id)
        (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) := by
      rw [← dsubExt_shift_var0_t τ]
      exact ht12 (DSub.comp DSub.shift τ) (.var 0) (cofSat_mono DSub.shift τ φk hτ)
    have hLineτ : SemTyAt S lC
        ((C1'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill1.dsubst (DSub.lift τ)))
        ((C2'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill2.dsubst (DSub.lift τ)))
        (RC_line.res (DSub.lift τ)) := by
      simpa only [Ty.tsubst1_dsubst] using semTyAt_dsubst (DSub.lift τ) hC_line
    have hFill1_t1 : TruncRel S RA (DSub.comp DSub.shift (DSub.comp τ DSub.id))
        (fill1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) :=
      fhcomFill_trunc_face hAv τ hτ (by rw [DSub.comp_assoc]; exact hθ.refl_left) hbd1
    have hbd2 : ∀ {q : Nat} (σ : DSub q k), CofSat σ φk →
        TruncRel S RA (DSub.comp σ DSub.id) ((t2.dsubst1 rk).dsubst σ) (a2.dsubst σ) := fun σ hσ => by
      have ht_r : TruncRel S RA (DSub.comp σ DSub.id) ((t1.dsubst1 rk).dsubst σ) ((t2.dsubst1 rk).dsubst σ) := by
        have h0 := ht12 σ (rk.subst σ) hσ
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp, dsubExt, dsub_single_comp_lift] using h0
      exact ht_r.sym.trans ((hbd1 σ hσ).trans (ha12.res hAv σ))
    have hFill2_t2 : TruncRel S RA (DSub.comp DSub.shift (DSub.comp τ DSub.id))
        (fill2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) :=
      fhcomFill_trunc_face hAv τ hτ (by rw [DSub.comp_assoc]; exact hθ.refl_right) hbd2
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
        tsub_dsubst_comp_t, DSub.shift_lift, TSub.dsubst_lift]
    rw [hC_eq σ1, hC_eq σ2] at hLineτ
    obtain ⟨Rt1, hRt1⟩ := hC' hΦt (ctxRel_snoc_ext (ctxRel_refl_left hΓt) (semTyAt_trunc (semTyAt_refl_left hRAt))
      (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill1_t1))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRt1
    have hEq1 : Rt1 = RC_line.res (DSub.lift τ) := semTyAt_unique_left hRt1 hLineτ
    subst hEq1
    obtain ⟨Rt2, hRt2⟩ := hC' hΦt (ctxRel_snoc_ext (ctxRel_refl_right hΓt) (semTyAt_trunc (semTyAt_refl_right hRAt))
      (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill2_t2))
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
    have hCall := truncRec_ind_ok hAv hθ ⟨lA, hA'⟩ ⟨lC, hC'⟩ hf hsq
      (DSub.comp (DSub.comp DSub.shift τ) ρ)
      (TSub.dsubst (DSub.comp DSub.shift τ) σ1)
      (TSub.dsubst (DSub.comp DSub.shift τ) σ2)
      hΦt hΓt hRAt hT12Ty
    rw [CubPer.res_rel_id] at hCall
    simpa only [C1', C2', f1', f2', sq1', sq2', truncRec_dshift_dsubst_lift] using hCall
  have hCap12 : RC_line.rel (DSub.single rk) (.truncRec C1' f1' sq1' a1) (.truncRec C2' f2' sq2' a2) := by
    have hLine_r : SemTyAt S lC (C1'.tsubst1 (fill1.dsubst1 rk)) (C2'.tsubst1 (fill2.dsubst1 rk))
        (RC_line.res (DSub.single rk)) := by
      simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] using
        semTyAt_dsubst (DSub.single rk) hC_line
    obtain ⟨Ra1, hRa1⟩ := hC' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_trunc (semTyAt_refl_left hRA))
      (fhcomFill_trunc_at_r hAv ha12.refl_left))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
    have hEq1 : Ra1 = RC_line.res (DSub.single rk) := semTyAt_unique_left hRa1 hLine_r
    subst hEq1
    obtain ⟨Ra2, hRa2⟩ := hC' hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_trunc (semTyAt_refl_right hRA))
      (fhcomFill_trunc_at_r hAv ha12.refl_right))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
    have hEq2 : Ra2 = RC_line.res (DSub.single rk) := semTyAt_unique_mid (semTyAt_sym hRa2) (semTyAt_sym hLine_r)
    subst hEq2
    have hCa : SemTyAt S lC (C1'.tsubst1 a1) (C2'.tsubst1 a2) (RC_line.res (DSub.single rk)) :=
      semTyAt_trans (semTyAt_sym hRa1) (semTyAt_trans hLine_r hRa2)
    have hCall := truncRec_ind_ok hAv ha12 ⟨lA, hA'⟩ ⟨lC, hC'⟩ hf hsq
      ρ σ1 σ2 hΦ hΓ (by rwa [CubPer.res_id]) hCa
    simpa only [CubPer.res_rel_id] using hCall
  have hCompat1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      RC_line.rel (DSub.comp τ (DSub.single rk))
        (((Tm.truncRec C1'.dshift f1'.dshift sq1'.dshift t1).dsubst1 rk).dsubst τ)
        ((Tm.truncRec C1' f1' sq1' a1).dsubst τ) := by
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
    obtain ⟨Ra1, hRa1⟩ := hC' hΦτ (ctxRel_snoc_ext hΓ1τ (semTyAt_trunc hRA1τ)
      (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact (fhcomFill_trunc_at_r (A := A1') (r := rk) (φ := φk) (t := t1) hAv ha12.refl_left).res hAv τ))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
    have hEq1 : Ra1 = RC_line.res (DSub.comp τ (DSub.single rk)) := semTyAt_unique_left hRa1 hLine_rτ
    subst hEq1
    obtain ⟨Rta1, hRta1⟩ := hC' hΦτ (ctxRel_snoc_ext hΓ1τ (semTyAt_trunc hRA1τ)
      (by rw [← truncPer_res, CubPer.res_rel, DSub.id_comp]; exact hbd1 τ hτ))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRta1
    have hEq2 : Rta1 = RC_line.res (DSub.comp τ (DSub.single rk)) :=
      semTyAt_unique_right hRta1 (semTyAt_refl_right hRa1)
    subst hEq2
    have hCall := truncRec_ind_ok hAv (hbd1 τ hτ) ⟨lA, hA'⟩ ⟨lC, hC'⟩ hf hsq
      (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) hΦτ hΓ1τ hRA1τ hRta1
    rw [CubPer.res_rel_id] at hCall
    simpa only [truncRec_dshift_dsubst1, C1', f1', sq1', truncRec_dsubst_eval] using hCall
  have hRed12 : RC_line.rel (DSub.single rk')
      (truncRecFhcomReduct A1' C1' f1' sq1' rk rk' φk t1 a1)
      (truncRecFhcomReduct A2' C2' f2' sq2' rk rk' φk t2 a2) :=
    KanTy.com hC_line (semTyAt_kanTy lC hC_line) rk rk' φk φk _ _ _ _ (fun _ => Iff.rfl) hTube12 hCap12 hCompat1
  have hFhcomStep := truncRec_fhcom_step_left (semTyAt_refl_left hC_line) hRed12
    (hRCv.refl_left hCap12) (fun τ hτ => hRCv.refl_left (hTube12 τ hτ)) hCompat1
  rw [← CubPer.res_rel_id, hRC_r'] at hFhcomStep
  simpa only [Tm.dsubst, Tm.tsubst, Ty.dsubst, Ty.tsubst, truncRecFhcomReduct_dsubst,
    truncRecFhcomReduct_tsubst, A1', A2', C1', C2', f1', f2', sq1', sq2', t1, t2, a1, a2,
    rk, rk', φk] using hFhcomStep

end Feijoa.Model
