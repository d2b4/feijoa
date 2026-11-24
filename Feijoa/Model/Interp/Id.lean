import Feijoa.Model.Interp.Trunc

/-!
# Semantic Interpretation of Swan's Identity Type (`Id A a0 a1`) (`Feijoa.Model.Interp.Id`)

Proves semantic soundness (`TyEqOk` / `TermOk` / `TmEqOk`) for all `F5c` `Id` rules:
- Type formation, injectivity (`id_inj_ty`, `id_inj_left`, `id_inj_right`), universe code `cId`, and `lift_cId`
- Constructor `idIn` congruence
- Coercion `coeId` congruence and computation (`refl`, `idIn`, `fhcom`)
- Kan `com_id` decomposition
- Eliminator `idRec` (`J`) induction (`idRec_ind_ok`), congruence, and computation (`idIn`, `fhcom`)
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Type Former, Injectivity & Universe Codes (`Id`, `cId`, `lift_cId`) -/

theorem tyEqOk_id {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {a0 a1 b0 b1 : Tm d n}
    (hA : TyEqOk S Φ Γ A1 A2)
    (h0 : TmEqOk S Φ Γ a0 b0 A1)
    (h1 : TmEqOk S Φ Γ a1 b1 A1) :
    TyEqOk S Φ Γ (.id A1 a0 a1) (.id A2 b0 b1) := by
  have hAA := tyEqOk_refl_left hA
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lA1, hAA⟩ := hAA
  refine ⟨max lA lA1, fun hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  obtain ⟨RA1, hRA1⟩ := hAA hΦ hΓ
  have hRAm := semTyAt_mono (Nat.le_max_left lA lA1) hRA
  have hRA1m := semTyAt_mono (Nat.le_max_right lA lA1) hRA1
  have hEqRA : RA1 = RA := semTyAt_unique_left hRA1m hRAm
  rw [hEqRA] at hRA1m
  exact ⟨IdPer S RA ((a0.dsubst _).tsubst _) ((a1.dsubst _).tsubst _),
    semTyAt_id hRAm (h0 hΦ hΓ hRA1m) (h1 hΦ hΓ hRA1m)⟩

theorem tyEqOk_id_inj_ty {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {a0 a1 b0 b1 : Tm d n}
    (h : TyEqOk S Φ Γ (.id A1 a0 a1) (.id A2 b0 b1)) :
    TyEqOk S Φ Γ A1 A2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨_, hT⟩ := h hΦ hΓ
  obtain ⟨RA, hRA, _, _, _⟩ := semTyAt_id_inj hT
  exact ⟨RA, hRA⟩

theorem tmEqOk_id_inj_left {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {a0 a1 b0 b1 : Tm d n}
    (h : TyEqOk S Φ Γ (.id A1 a0 a1) (.id A2 b0 b1)) :
    TmEqOk S Φ Γ a0 b0 A1 := by
  obtain ⟨lI, h⟩ := h
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨_, hT⟩ := h hΦ hΓ
  obtain ⟨RA, hRA, h0, _, _⟩ := semTyAt_id_inj hT
  have hEq : RA = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lI l) hRA)
    (semTyAt_mono (Nat.le_max_right lI l) hR)
  subst hEq
  exact h0

theorem tmEqOk_id_inj_right {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {a0 a1 b0 b1 : Tm d n}
    (h : TyEqOk S Φ Γ (.id A1 a0 a1) (.id A2 b0 b1)) :
    TmEqOk S Φ Γ a1 b1 A1 := by
  obtain ⟨lI, h⟩ := h
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨_, hT⟩ := h hΦ hΓ
  obtain ⟨RA, hRA, _, h1, _⟩ := semTyAt_id_inj hT
  have hEq : RA = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lI l) hRA)
    (semTyAt_mono (Nat.le_max_right lI l) hR)
  subst hEq
  exact h1

theorem tyEqOk_el_cId {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a0 a1 : Tm d n}
    (ha : TermOk S Φ Γ a (.u l))
    (h0 : TermOk S Φ Γ a0 (.el a))
    (h1 : TermOk S Φ Γ a1 (.el a)) :
    TyEqOk S Φ Γ (.el (.cId a a0 a1)) (.id (.el a) a0 a1) := by
  refine ⟨l.eval0, fun hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  exact ⟨IdPer S RA ((a0.dsubst _).tsubst _) ((a1.dsubst _).tsubst _),
    semTyAt_step_left (semTyAt_id hRA (h0 hΦ hΓ hRA) (h1 hΦ hΓ hRA)) fun _ => .el_cId _ _ _⟩

theorem tmEqOk_cId_cong {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' a0 a0' a1 a1' : Tm d n}
    (ha : TmEqOk S Φ Γ a a' (.u l))
    (h0 : TmEqOk S Φ Γ a0 a0' (.el a))
    (h1 : TmEqOk S Φ Γ a1 a1' (.el a)) :
    TmEqOk S Φ Γ (.cId a a0 a1) (.cId a' a0' a1') (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  obtain ⟨RA1, hRA1⟩ := (tmEqOk_refl_left ha) hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  have hEqRA : RA1 = RA := semTyAt_unique_left hRA1 hRA
  subst RA1
  exact ⟨IdPer S RA ((a0.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ1),
    semTyAt_steps_both (semTyAt_id hRA (h0 hΦ hΓ hRA1) (h1 hΦ hΓ hRA1))
      (fun _ => TySteps.head (.el_cId _ _ _) .refl)
      (fun _ => TySteps.head (.el_cId _ _ _) .refl)⟩

theorem tmEqOk_lift_cId {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a0 a1 : Tm d n}
    (ha : TermOk S Φ Γ a (.u l))
    (h0 : TermOk S Φ Γ a0 (.el a))
    (h1 : TermOk S Φ Γ a1 (.el a)) :
    TmEqOk S Φ Γ (.lift (.cId a a0 a1)) (.cId (.lift a) a0 a1) (.u (.succ l)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  have hRA' := semTyAt_step_right (T2 := .el (.lift ((a.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_succ l.eval0) hRA) fun _ => .el_lift _
  exact ⟨IdPer S RA ((a0.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ1),
    semTyAt_steps_both (semTyAt_id hRA' (h0 hΦ hΓ hRA) (h1 hΦ hΓ hRA))
      (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cId _ _ _) .refl))
      (fun _ => TySteps.head (.el_cId _ _ _) .refl)⟩

/-! ## 2. Constructor (`idIn`) Congruence -/

theorem tmEqOk_idIn_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {a0 a1 p1 p2 : Tm d n} {φ1 φ2 : Cof d}
    (hφ : CofEq Φ φ1 φ2)
    (hp : TmEqOk S Φ Γ p1 p2 (.pathP A.dshift a0 a1))
    (hconst : TmEqOk S (φ1.dshift :: Φ.dshift) Γ.dshift (.papp p1.dshift (.var 0)) a0.dshift A.dshift) :
    TmEqOk S Φ Γ (.idIn φ1 p1) (.idIn φ2 p2) (.id A a0 a1) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA, ha0, ha1, rfl⟩ := semTyAt_id_inj hR
  have hPathTy : SemTyAt S l
      (((Ty.pathP A.dshift a0 a1).dsubst ρ).tsubst σ1)
      (((Ty.pathP A.dshift a0 a1).dsubst ρ).tsubst σ2)
      (PathPPer RA.dshift ((a0.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ1)) := by
    simp only [Ty.dsubst, Ty.tsubst, ty_dshift_dsubst_eval]
    refine semTyAt_pathP (semTyAt_dsubst DSub.shift hRA) ?_ ?_
    · simpa only [CubPer.res_rel, DSub.single_shift] using ha0
    · simpa only [CubPer.res_rel, DSub.single_shift] using ha1
  have hp12 := hp hΦ hΓ hPathTy
  refine .idIn
    (fun τ => by
      rw [cofSat_dsubst, cofSat_dsubst]
      exact ⟨fun h => cofEntails_models hφ.1 _ (faceSat_cons h (faceSat_mono τ hΦ)),
             fun h => cofEntails_models hφ.2 _ (faceSat_cons h (faceSat_mono τ hΦ))⟩)
    hp12
    (fun {m} τ r hτ => by
      rw [cofSat_dsubst] at hτ
      have hΦ' : FaceSat (dsubExt (DSub.comp τ ρ) r) (φ1.dshift :: Φ.dshift) := by
        refine faceSat_cons ?_ (fun χ hχ => ?_)
        · rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]; exact hτ
        · obtain ⟨χ0, hχ0, rfl⟩ := List.mem_map.mp hχ
          rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]
          exact faceSat_mono τ hΦ χ0 hχ0
      have hΓ' : CtxRel S Γ.dshift (dsubExt (DSub.comp τ ρ) r) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) := by
        rw [ctxRel_dshift_iff, dsubExt_comp_shift]
        exact ctxRel_refl_left (ctxRel_res τ hΓ)
      have hRA' : SemTyAt S l
          ((A.dshift.dsubst (dsubExt (DSub.comp τ ρ) r)).tsubst (TSub.dsubst τ σ1))
          ((A.dshift.dsubst (dsubExt (DSub.comp τ ρ) r)).tsubst (TSub.dsubst τ σ1))
          (RA.res τ) := by
        have h0 := semTyAt_dsubst τ (semTyAt_refl_left hRA)
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at h0
        simpa only [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using h0
      have h0 := hconst hΦ' hΓ' hRA'
      simp only [Tm.dsubst, Tm.tsubst, Tm.dshift, Tm.dsubst_comp, dsubExt_comp_shift,
        Dim.subst_var, dsubExt_zero] at h0
      rw [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using h0)

/-! ## 3. Coercion (`coeId`) & Kan Composition (`com_id`) -/

theorem tmEqOk_coeId_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty (d + 1) n} {a0 a0' a1 a1' : Tm (d + 1) n}
    {r1 r2 r1' r2' : Dim d} {b1 b2 : Tm d n}
    (hA : TyEqOk S Φ.dshift Γ.dshift A A')
    (ha0 : TmEqOk S Φ.dshift Γ.dshift a0 a0' A)
    (ha1 : TmEqOk S Φ.dshift Γ.dshift a1 a1' A)
    (hrr : CofEntails Φ (.ceq r1 r2)) (hrr' : CofEntails Φ (.ceq r1' r2'))
    (hb : TmEqOk S Φ Γ b1 b2 (.id (A.dsubst1 r1) (a0.dsubst1 r1) (a1.dsubst1 r1))) :
    TmEqOk S Φ Γ (.coeId A a0 a1 r1 r1' b1) (.coeId A' a0' a1' r2 r2' b2)
      (.id (A.dsubst1 r1') (a0.dsubst1 r1') (a1.dsubst1 r1')) := by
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
  have hAv := semTyAt_valid hRAm
  have ha0_12 : RA.rel DSub.id ((a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      ((a0'.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) :=
    ha0 (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ) hRA1m
  have ha1_12 : RA.rel DSub.id ((a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      ((a1'.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) :=
    ha1 (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ) hRA1m
  have ha0_11 : RA.rel DSub.id ((a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      ((a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) :=
    (tmEqOk_refl_left ha0) (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ) hRA1m
  have ha1_11 : RA.rel DSub.id ((a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      ((a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) :=
    (tmEqOk_refl_left ha1) (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ) hRA1m
  let u0 := (a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)
  let u1 := (a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)
  have hIdLine : SemTyAt S lm
      (.id ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
           ((a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
           ((a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)))
      (.id ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
           ((a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
           ((a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)))
      (IdPer S RA u0 u1) :=
    semTyAt_id hRA1m ha0_11 ha1_11
  have hId_r1 : SemTyAt S lm
      (((Ty.id (A.dsubst1 r1) (a0.dsubst1 r1) (a1.dsubst1 r1)).dsubst ρ).tsubst σ1)
      (((Ty.id (A.dsubst1 r1) (a0.dsubst1 r1) (a1.dsubst1 r1)).dsubst ρ).tsubst σ2)
      ((IdPer S RA u0 u1).res (DSub.single (r1.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r1.subst ρ)) hIdLine
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, tm_eval_dsubst1] using h0
  have hId_r1' : SemTyAt S lm
      (((Ty.id (A.dsubst1 r1') (a0.dsubst1 r1') (a1.dsubst1 r1')).dsubst ρ).tsubst σ1)
      (((Ty.id (A.dsubst1 r1') (a0.dsubst1 r1') (a1.dsubst1 r1')).dsubst ρ).tsubst σ2)
      ((IdPer S RA u0 u1).res (DSub.single (r1'.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r1'.subst ρ)) hIdLine
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, tm_eval_dsubst1] using h0
  have hREq : R = (IdPer S RA u0 u1).res (DSub.single (r1'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) hR)
      (semTyAt_mono (Nat.le_max_right l lm) hId_r1')
  subst R
  have hb' : IdRel S RA u0 u1 (DSub.single (r1.subst ρ)) ((b1.dsubst ρ).tsubst σ1) ((b2.dsubst ρ).tsubst σ2) := by
    have h0 := hb hΦ hΓ hId_r1
    rwa [CubPer.res_rel, DSub.id_comp] at h0
  have hEq1 : r1.subst ρ = r2.subst ρ := cofEntails_models hrr ρ hΦ
  have hEq2 : r1'.subst ρ = r2'.subst ρ := cofEntails_models hrr' ρ hΦ
  simp only [Tm.dsubst, Tm.tsubst, ← hEq1, ← hEq2]
  have hRes := coeId_ok hRAm (semTyAt_kanTy lm hRAm) (σ := DSub.id)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_left hRAm)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_right hRAm)
    (by simpa only [Tm.dsubst_id] using hAv.refl_left ha0_12)
    (by simpa only [Tm.dsubst_id] using hAv.sym ha0_12)
    (by simpa only [Tm.dsubst_id] using hAv.refl_left ha1_12)
    (by simpa only [Tm.dsubst_id] using hAv.sym ha1_12)
    (r1.subst ρ) (r1'.subst ρ) (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hRes
  rwa [CubPer.res_rel, DSub.id_comp]

theorem tmEqOk_coeId_refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n}
    (hrr : CofEntails Φ (.ceq r r'))
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (ha0 : TermOk S Φ.dshift Γ.dshift a0 A)
    (ha1 : TermOk S Φ.dshift Γ.dshift a1 A)
    (hb : TermOk S Φ Γ b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r))) :
    TmEqOk S Φ Γ (.coeId A a0 a1 r r' b) b (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) := by
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hEq : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  have hR_r : SemTyAt S l
      (((Ty.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)).dsubst ρ).tsubst σ1)
      (((Ty.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)).dsubst ρ).tsubst σ2) R := by
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, tm_eval_dsubst1, hEq] using hR
  have hb12 := hb hΦ hΓ hR_r
  have hΓ1 := ctxRel_refl_left hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ1)
  have ha0_1 := ha0 (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ1) hRA
  have ha1_1 := ha1 (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ1) hRA
  let u0 := (a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)
  let u1 := (a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)
  have hId_r' : SemTyAt S lA
      (((Ty.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')).dsubst ρ).tsubst σ1)
      (((Ty.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')).dsubst ρ).tsubst σ1)
      ((IdPer S RA u0 u1).res (DSub.single (r'.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r'.subst ρ)) (semTyAt_id hRA ha0_1 ha1_1)
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, tm_eval_dsubst1] using h0
  have hREq : R = (IdPer S RA u0 u1).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_left hR))
      (semTyAt_mono (Nat.le_max_right l lA) hId_r')
  subst R
  have hb11 : IdRel S RA u0 u1 (DSub.single (r.subst ρ)) ((b.dsubst ρ).tsubst σ1) ((b.dsubst ρ).tsubst σ1) := by
    have h0 := hRv.refl_left hb12
    rwa [CubPer.res_rel, DSub.id_comp, ← hEq] at h0
  have hCoe := coeId_refl_eq (semTyAt_valid hRA) (σ := DSub.id)
    (A := (A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) (u0 := u0) (u1 := u1) hEq (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hCoe
  have hCoe' : ((IdPer S RA u0 u1).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.coeId A a0 a1 r r' b).dsubst ρ).tsubst σ1) ((b.dsubst ρ).tsubst σ1) := by
    rwa [CubPer.res_rel, DSub.id_comp]
  exact hRv.trans hCoe' hb12

theorem tmEqOk_coeId_idIn {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d} {p : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (ha0 : TermOk S Φ.dshift Γ.dshift a0 A)
    (ha1 : TermOk S Φ.dshift Γ.dshift a1 A)
    (hp : TermOk S Φ Γ p (.pathP (A.dsubst1 r).dshift (a0.dsubst1 r) (a1.dsubst1 r)))
    (hconst : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) (a0.dsubst1 r).dshift (A.dsubst1 r).dshift) :
    TmEqOk S Φ Γ (.coeId A a0 a1 r r' (.idIn φ p))
      (coeIdIdInReduct A a0 a1 r r' φ p) (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) := by
  have hIdIn : TermOk S Φ Γ (.idIn φ p) (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) :=
    tmEqOk_idIn_cong ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hp hconst
  have hCong : TermOk S Φ Γ (.coeId A a0 a1 r r' (.idIn φ p)) (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) :=
    tmEqOk_coeId_cong hA ha0 ha1 (CofEntails.refl r) (CofEntails.refl r') hIdIn
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  have hAv := semTyAt_valid hRA
  have ha0_2 := ha0 (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2) hRA
  have ha1_2 := ha1 (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2) hRA
  let u0 := (a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  let u1 := (a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  have hId_r' : SemTyAt S lA
      (((Ty.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')).dsubst ρ).tsubst σ2)
      (((Ty.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')).dsubst ρ).tsubst σ2)
      ((IdPer S RA u0 u1).res (DSub.single (r'.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r'.subst ρ)) (semTyAt_id hRA ha0_2 ha1_2)
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, tm_eval_dsubst1] using h0
  have hREq : R = (IdPer S RA u0 u1).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) hId_r')
  subst R
  have hRAr : SemTyAt S lA (((A.dsubst1 r).dsubst ρ).tsubst σ2) (((A.dsubst1 r).dsubst ρ).tsubst σ2)
      (RA.res (DSub.single (r.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hRA
  have hp2 : (PathPPer RA.dshift u0 u1).rel (DSub.single (r.subst ρ))
      ((p.dsubst ρ).tsubst σ2) ((p.dsubst ρ).tsubst σ2) := by
    have hPathTy : SemTyAt S lA
        (((Ty.pathP (A.dsubst1 r).dshift (a0.dsubst1 r) (a1.dsubst1 r)).dsubst ρ).tsubst σ2)
        (((Ty.pathP (A.dsubst1 r).dshift (a0.dsubst1 r) (a1.dsubst1 r)).dsubst ρ).tsubst σ2)
        ((PathPPer RA.dshift u0 u1).res (DSub.single (r.subst ρ))) := by
      rw [pathPPer_dshift_res]
      simp only [Ty.dsubst, Ty.tsubst, ty_dshift_dsubst_eval, tm_eval_dsubst1]
      refine semTyAt_pathP (semTyAt_dsubst DSub.shift hRAr) ?_ ?_
      · simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_id, Tm.dsubst1] using hAv.res (DSub.single (r.subst ρ)) ha0_2
      · simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_id, Tm.dsubst1] using hAv.res (DSub.single (r.subst ρ)) ha1_2
    have h0 := hp hΦ hΓ2 hPathTy
    rwa [CubPer.res_rel, DSub.id_comp] at h0
  have hEq2 := coeId_idIn_eq hRA (semTyAt_kanTy lA hRA) (σ := DSub.id)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRA)
    (by simpa only [Tm.dsubst_id] using ha0_2)
    (by simpa only [Tm.dsubst_id] using ha1_2)
    (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ) ((p.dsubst ρ).tsubst σ2)
    (by rwa [DSub.comp_id])
    (fun {m} τ s hτ => by
      rw [cofSat_dsubst] at hτ
      have hΦ' : FaceSat (dsubExt (DSub.comp τ ρ) s) (φ.dshift :: Φ.dshift) := by
        refine faceSat_cons ?_ (fun χ hχ => ?_)
        · rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]; exact hτ
        · obtain ⟨χ0, hχ0, rfl⟩ := List.mem_map.mp hχ
          rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]
          exact faceSat_mono τ hΦ χ0 hχ0
      have hΓ' : CtxRel S Γ.dshift (dsubExt (DSub.comp τ ρ) s) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) := by
        rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact ctxRel_res τ hΓ2
      have hRA' : SemTyAt S lA
          (((A.dsubst1 r).dshift.dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2))
          (((A.dsubst1 r).dshift.dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2))
          ((RA.res (DSub.single (r.subst ρ))).res τ) := by
        have h0 := semTyAt_dsubst τ hRAr
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at h0
        rw [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift]
        exact h0
      have h0 := hconst hΦ' hΓ' hRA'
      rw [Tm.dsubst, Tm.tsubst, Tm.dshift, Tm.dsubst_comp, dsubExt_comp_shift,
        Tm.dshift, Tm.dsubst_comp, dsubExt_comp_shift, Dim.subst_var, dsubExt_zero] at h0
      rw [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1, CubPer.res_rel, CubPer.res_rel, DSub.id_comp] at h0
      simpa only [DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h0)
  rw [DSub.comp_id] at hEq2
  have hEq2' : ((IdPer S RA u0 u1).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.coeId A a0 a1 r r' (.idIn φ p)).dsubst ρ).tsubst σ2)
      (((coeIdIdInReduct A a0 a1 r r' φ p).dsubst ρ).tsubst σ2) := by
    rw [coeIdIdInReduct_dsubst, coeIdIdInReduct_tsubst, CubPer.res_rel, DSub.id_comp]
    exact hEq2
  exact hRv.trans h12 hEq2'

private theorem termOk_dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {t : Tm (d + 1) n} (r : Dim d)
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (ht : TermOk S Φ.dshift Γ.dshift t A) :
    TermOk S Φ Γ (t.dsubst1 r) (A.dsubst1 r) := by
  obtain ⟨lA, hA'⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA' (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
  have hAr : SemTyAt S lA (((A.dsubst1 r).dsubst ρ).tsubst σ1) (((A.dsubst1 r).dsubst ρ).tsubst σ2)
      (RA.res (DSub.single (r.subst ρ))) := by
    rw [ty_eval_dsubst1, ty_eval_dsubst1]
    exact semTyAt_dsubst (DSub.single (r.subst ρ)) hRA
  have hEq : R = RA.res (DSub.single (r.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) hR)
      (semTyAt_mono (Nat.le_max_right l lA) hAr)
  subst R
  have ht1 := ht (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ) hRA
  have ht2 := (semTyAt_valid hRA).res (DSub.single (r.subst ρ)) ht1
  rw [tm_eval_dsubst1, tm_eval_dsubst1, CubPer.res_rel, DSub.id_comp]
  simpa only [Tm.dsubst1, DSub.comp_id] using ht2

theorem tmEqOk_coeId_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d}
    {v : Tm (d + 1) n} {c : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (ha0 : TermOk S Φ.dshift Γ.dshift a0 A)
    (ha1 : TermOk S Φ.dshift Γ.dshift a1 A)
    (hv : TermOk S (ψ.dshift :: Φ.dshift) Γ.dshift v
      (.id (A.dsubst1 r).dshift (a0.dsubst1 r).dshift (a1.dsubst1 r).dshift))
    (hc : TermOk S Φ Γ c (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)))
    (hbd : TmEqOk S (ψ :: Φ) Γ (v.dsubst1 s) c (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r))) :
    TmEqOk S Φ Γ (.coeId A a0 a1 r r' (.fhcom (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) s s' ψ v c))
      (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c) (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) := by
  have hIdR : TyOk S Φ Γ (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) :=
    tyEqOk_id (tyOk_dsubst1 r hA) (termOk_dsubst1 r hA ha0) (termOk_dsubst1 r hA ha1)
  have hFh : TermOk S Φ Γ (.fhcom (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) s s' ψ v c)
      (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) :=
    tmEqOk_fhcom_cong rfl rfl hIdR
      (CofEntails.refl s) (CofEntails.refl s') ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hv hc hbd
  have hCong : TermOk S Φ Γ (.coeId A a0 a1 r r' (.fhcom (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) s s' ψ v c))
      (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) :=
    tmEqOk_coeId_cong hA ha0 ha1 (CofEntails.refl r) (CofEntails.refl r') hFh
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  have hAv := semTyAt_valid hRA
  have ha0_2 := ha0 (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2) hRA
  have ha1_2 := ha1 (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2) hRA
  let u0 := (a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  let u1 := (a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  have hIdLine := semTyAt_id hRA ha0_2 ha1_2
  have hId_r : SemTyAt S lA
      (((Ty.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)).dsubst ρ).tsubst σ2)
      (((Ty.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)).dsubst ρ).tsubst σ2)
      ((IdPer S RA u0 u1).res (DSub.single (r.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r.subst ρ)) hIdLine
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, tm_eval_dsubst1] using h0
  have hId_r' : SemTyAt S lA
      (((Ty.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')).dsubst ρ).tsubst σ2)
      (((Ty.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')).dsubst ρ).tsubst σ2)
      ((IdPer S RA u0 u1).res (DSub.single (r'.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r'.subst ρ)) hIdLine
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, tm_eval_dsubst1] using h0
  have hREq : R = (IdPer S RA u0 u1).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) hId_r')
  subst R
  have hEq2 := coeId_fhcom_eq hRA (semTyAt_kanTy lA hRA) (σ := DSub.id)
    (X := ((A.dsubst1 r).dsubst ρ).tsubst σ2)
    (x0 := ((a0.dsubst1 r).dsubst ρ).tsubst σ2)
    (x1 := ((a1.dsubst1 r).dsubst ρ).tsubst σ2)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRA)
    (by simpa only [Tm.dsubst_id] using ha0_2)
    (by simpa only [Tm.dsubst_id] using ha1_2)
    (r.subst ρ) (r'.subst ρ) (s.subst ρ) (s'.subst ρ) (ψ.dsubst ρ)
    ((v.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((c.dsubst ρ).tsubst σ2)
    (by rw [DSub.comp_id, tm_eval_dsubst1]; exact hAv.res (DSub.single (r.subst ρ)) ha1_2)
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
          (((Ty.id (A.dsubst1 r).dshift (a0.dsubst1 r).dshift (a1.dsubst1 r).dshift).dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2))
          (((Ty.id (A.dsubst1 r).dshift (a0.dsubst1 r).dshift (a1.dsubst1 r).dshift).dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2))
          (((IdPer S RA u0 u1).res (DSub.single (r.subst ρ))).res τ) := by
        have h0 := semTyAt_dsubst τ hId_r
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, Ty.dsubst, Ty.tsubst] at h0
        have hA_eq : (A.dsubst1 r).dshift.dsubst (dsubExt (DSub.comp τ ρ) u) = (A.dsubst1 r).dsubst (DSub.comp τ ρ) := by
          rw [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift]
        have ha0_eq : (a0.dsubst1 r).dshift.dsubst (dsubExt (DSub.comp τ ρ) u) = (a0.dsubst1 r).dsubst (DSub.comp τ ρ) := by
          rw [Tm.dshift, Tm.dsubst_comp, dsubExt_comp_shift]
        have ha1_eq : (a1.dsubst1 r).dshift.dsubst (dsubExt (DSub.comp τ ρ) u) = (a1.dsubst1 r).dsubst (DSub.comp τ ρ) := by
          rw [Tm.dshift, Tm.dsubst_comp, dsubExt_comp_shift]
        rw [Ty.dsubst, Ty.tsubst, hA_eq, ha0_eq, ha1_eq]
        exact h0
      have h0 := hv hΦ' hΓ' hTy'
      have hE : (v.dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2) =
          ((v.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst (dsubExt τ u) := by
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, dsubExt_comp_lift]
        congr 1; funext x
        simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsub_dsubExt_comp_shift]
      rw [hE, CubPer.res_rel, CubPer.res_rel, DSub.id_comp] at h0
      rwa [DSub.comp_id])
    (by
      have h0 := hc hΦ hΓ2 hId_r
      rw [CubPer.res_rel, DSub.id_comp] at h0
      rwa [DSub.comp_id])
    (fun {m} τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hIdτ := semTyAt_dsubst τ hId_r
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hIdτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hIdτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1, CubPer.res_rel, CubPer.res_rel, DSub.id_comp] at h0
      rwa [DSub.comp_id])
  rw [DSub.comp_id] at hEq2
  have hEq2' : ((IdPer S RA u0 u1).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.coeId A a0 a1 r r' (.fhcom (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) s s' ψ v c)).dsubst ρ).tsubst σ2)
      (((coeIdFhcomReduct A a0 a1 r r' s s' ψ v c).dsubst ρ).tsubst σ2) := by
    rw [coeIdFhcomReduct_dsubst, coeIdFhcomReduct_tsubst, CubPer.res_rel, DSub.id_comp]
    exact hEq2
  exact hRv.trans h12 hEq2'

theorem tmEqOk_com_id {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (ha0 : TermOk S Φ.dshift Γ.dshift a0 A)
    (ha1 : TermOk S Φ.dshift Γ.dshift a1 A)
    (hu : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift u (.id A a0 a1))
    (hb : TermOk S Φ Γ b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)))
    (hbd : TmEqOk S (φ :: Φ) Γ (u.dsubst1 r) b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r))) :
    TmEqOk S Φ Γ (.com (.id A a0 a1) r r' φ u b) (comIdReduct A a0 a1 r r' φ u b)
      (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.com (.id A a0 a1) r r' φ u b)
      (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) :=
    tmEqOk_com_cong (tyEqOk_id hA ha0 ha1) (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hu hb hbd
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  have ha0_2 := ha0 (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2) hRA
  have ha1_2 := ha1 (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2) hRA
  let u0 := (a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  let u1 := (a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  have hIdLine := semTyAt_id hRA ha0_2 ha1_2
  have hId_r' : SemTyAt S lA
      (((Ty.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')).dsubst ρ).tsubst σ2)
      (((Ty.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')).dsubst ρ).tsubst σ2)
      ((IdPer S RA u0 u1).res (DSub.single (r'.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r'.subst ρ)) hIdLine
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, tm_eval_dsubst1] using h0
  have hREq : R = (IdPer S RA u0 u1).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) hId_r')
  subst R
  have hIdr : SemTyAt S lA
      (((Ty.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)).dsubst ρ).tsubst σ2)
      (((Ty.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)).dsubst ρ).tsubst σ2)
      ((IdPer S RA u0 u1).res (DSub.single (r.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r.subst ρ)) hIdLine
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, tm_eval_dsubst1] using h0
  have hEq2 := semTyAt_com_id_eq hRA ha0_2 ha1_2 (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((u.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hIdτ := semTyAt_dsubst (DSub.lift τ) hIdLine
      simp only [Ty.dsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, Ty.dsubst_comp, Tm.dsubst_comp,
        DSub.lift_comp, TSub.dsubst_dshift] at hIdτ
      have h0 := hu (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) (by simpa only [Ty.dsubst, Ty.tsubst] using hIdτ)
      rwa [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm,
        CubPer.res_rel, DSub.id_comp] at h0)
    (by
      have h0 := hb hΦ hΓ2 hIdr
      rwa [CubPer.res_rel, DSub.id_comp] at h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hIdrτ := semTyAt_dsubst τ hIdr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hIdrτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hIdrτ
      rwa [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1, CubPer.res_rel, DSub.id_comp] at h0)
  rw [comIdReduct_dsubst, comIdReduct_tsubst]
  have hEq2' : ((IdPer S RA u0 u1).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.com (.id A a0 a1) r r' φ u b).dsubst ρ).tsubst σ2)
      ((comIdReduct ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) u0 u1 (r.subst ρ) (r'.subst ρ)
        (φ.dsubst ρ) ((u.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2))) := by
    rwa [CubPer.res_rel, DSub.id_comp]
  exact hRv.trans h12 hEq2'

/-! ## 4. `Id` Motive Context & Substitution Helpers -/

private theorem tsub_dsubst_comp_i {p m k q n : Nat} (τ : DSub p m) (ρ : DSub m k) (σ : TSub k q n) :
    TSub.dsubst τ (TSub.dsubst ρ σ) = TSub.dsubst (DSub.comp τ ρ) σ := by
  funext x; simp only [TSub.dsubst, Tm.dsubst_comp]

private theorem dsub_comp_single_eq_i {m k : Nat} (τ : DSub m k) {r r' : Dim k}
    (hrr : r.subst τ = r'.subst τ) :
    DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  simpa only [DSub.comp, DSub.single, Fin.cases_zero] using hrr

private theorem dsubExt_shift_var0_i {m k : Nat} (τ : DSub m k) :
    dsubExt (DSub.comp DSub.shift τ) (.var 0) = DSub.lift τ := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp, DSub.comp_assoc,
    DSub.single_shift, DSub.id_comp]

private theorem tsub_dsubst_lift2_i {m k n : Nat} (τ : DSub m k) (σ : TSub k 0 n) :
    TSub.dsubst τ (TSub.lift2 σ) = TSub.lift2 (TSub.dsubst τ σ) := by
  simp only [TSub.lift2, TSub.dsubst_lift]

private theorem ctxRel_idMotive_ext {S : Sig} {d n k lA : Nat} {Γ : Ctx d n}
    {A : Ty d n} {a0 : Tm d n} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n}
    {RA : CubPer k} {x1 x2 q1 q2 : Tm k 0}
    (hΓ : CtxRel S Γ ρ σ1 σ2)
    (hRA : SemTyAt S lA ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) RA)
    (ha0 : RA.rel DSub.id ((a0.dsubst ρ).tsubst σ1) ((a0.dsubst ρ).tsubst σ2))
    (hx : RA.rel DSub.id x1 x2)
    (hq : IdRel S RA ((a0.dsubst ρ).tsubst σ1) x1 DSub.id q1 q2) :
    CtxRel S (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) ρ
      (tsubCons q1 (tsubCons x1 σ1)) (tsubCons q2 (tsubCons x2 σ2)) := by
  refine ctxRel_snoc_ext (l := lA) (R := IdPer S RA ((a0.dsubst ρ).tsubst σ1) x1) (ctxRel_snoc_ext hΓ hRA hx) ?_ hq
  simp only [Ty.dsubst, Ty.tsubst, Ty.tshift, Tm.tshift, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm,
    Ty.tsubst_tren, Tm.tsubst_tren, tsubCons]
  exact semTyAt_id hRA ha0 hx

private theorem ctxRel_idMotive_conv {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {a0_1 a0_2 : Tm d n} {ρ : DSub k d} {τ1 τ2 : TSub k 0 (n + 2)}
    (hΦ : FaceSat ρ Φ)
    (hA : TyEqOk S Φ Γ A1 A2) (ha0 : TmEqOk S Φ Γ a0_1 a0_2 A1)
    (hΓ2 : CtxRel S (.snoc (.snoc Γ A1) (.id A1.tshift a0_1.tshift (.var 0))) ρ τ1 τ2) :
    CtxRel S (.snoc (.snoc Γ A2) (.id A2.tshift a0_2.tshift (.var 0))) ρ τ1 τ2 := by
  have hΓ1 := hΓ2.1
  have hΓ0 := hΓ1.1
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ0
  obtain ⟨RA_l, hRA_l⟩ := hA' hΦ (ctxRel_refl_left hΓ0)
  obtain ⟨RA_r, hRA_r⟩ := hA' hΦ (ctxRel_refl_right hΓ0)
  have hEqL : RA_l = RA := semTyAt_unique_left hRA_l hRA
  subst RA_l
  have hEqR : RA_r = RA := semTyAt_unique_right hRA_r hRA
  subst RA_r
  have hA1_12 : SemTyAt S lA ((A1.dsubst ρ).tsubst (tsubTail (tsubTail τ1)))
      ((A1.dsubst ρ).tsubst (tsubTail (tsubTail τ2))) RA :=
    semTyAt_trans hRA (semTyAt_sym hRA_r)
  have hA2_12 : SemTyAt S lA ((A2.dsubst ρ).tsubst (tsubTail (tsubTail τ1)))
      ((A2.dsubst ρ).tsubst (tsubTail (tsubTail τ2))) RA :=
    semTyAt_trans (semTyAt_sym hRA_l) hRA
  obtain ⟨lA0, RA0, hRA0, hx⟩ := hΓ1.2
  have hEqRA : RA0 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lA0 lA) hRA0)
    (semTyAt_mono (Nat.le_max_right lA0 lA) hA1_12)
  subst RA0
  obtain ⟨lI, RI, hRI, hq⟩ := hΓ2.2
  have hAv := semTyAt_valid hRA
  have ha0_12 : RA.rel DSub.id ((a0_1.dsubst ρ).tsubst (tsubTail (tsubTail τ1)))
      ((a0_2.dsubst ρ).tsubst (tsubTail (tsubTail τ2))) :=
    ha0 hΦ hΓ0 hA1_12
  have ha0_1l : RA.rel DSub.id ((a0_1.dsubst ρ).tsubst (tsubTail (tsubTail τ1)))
      ((a0_2.dsubst ρ).tsubst (tsubTail (tsubTail τ1))) :=
    ha0 hΦ (ctxRel_refl_left hΓ0) (semTyAt_refl_left hRA)
  have ha0_11 : RA.rel DSub.id ((a0_1.dsubst ρ).tsubst (tsubTail (tsubTail τ1)))
      ((a0_1.dsubst ρ).tsubst (tsubTail (tsubTail τ2))) :=
    (tmEqOk_refl_left ha0) hΦ hΓ0 hA1_12
  have ha0_22 : RA.rel DSub.id ((a0_2.dsubst ρ).tsubst (tsubTail (tsubTail τ1)))
      ((a0_2.dsubst ρ).tsubst (tsubTail (tsubTail τ2))) :=
    hAv.trans (hAv.sym ha0_1l) ha0_12
  have hId1 : SemTyAt S lA
      (((Ty.id A1.tshift a0_1.tshift (.var 0)).dsubst ρ).tsubst (tsubTail τ1))
      (((Ty.id A1.tshift a0_1.tshift (.var 0)).dsubst ρ).tsubst (tsubTail τ2))
      (IdPer S RA ((a0_1.dsubst ρ).tsubst (tsubTail (tsubTail τ1))) (tsubTail τ1 0)) := by
    simp only [Ty.dsubst, Ty.tsubst, Ty.tshift, Tm.tshift, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm,
      Ty.tsubst_tren, Tm.tsubst_tren]
    exact semTyAt_id hA1_12 ha0_11 hx
  have hEqRI : RI = IdPer S RA ((a0_1.dsubst ρ).tsubst (tsubTail (tsubTail τ1))) (tsubTail τ1 0) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lI lA) hRI)
      (semTyAt_mono (Nat.le_max_right lI lA) hId1)
  subst hEqRI
  have hPerEq : IdPer S RA ((a0_1.dsubst ρ).tsubst (tsubTail (tsubTail τ1))) (tsubTail τ1 0) =
      IdPer S RA ((a0_2.dsubst ρ).tsubst (tsubTail (tsubTail τ1))) (tsubTail τ1 0) :=
    idPer_eq hAv ha0_1l (hAv.refl_left hx)
  refine ⟨⟨hΓ0, lA, RA, hA2_12, hx⟩, lA,
    IdPer S RA ((a0_2.dsubst ρ).tsubst (tsubTail (tsubTail τ1))) (tsubTail τ1 0), ?_, ?_⟩
  · simp only [Ty.dsubst, Ty.tsubst, Ty.tshift, Tm.tshift, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm,
      Ty.tsubst_tren, Tm.tsubst_tren]
    exact semTyAt_id hA2_12 ha0_22 hx
  · rwa [← hPerEq]

private theorem tyEqOk_idMotive_conv {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {a0_1 a0_2 : Tm d n} {C1 C2 : Ty d (n + 2)}
    (hA : TyEqOk S Φ Γ A1 A2) (ha0 : TmEqOk S Φ Γ a0_1 a0_2 A1)
    (hC : TyEqOk S Φ (.snoc (.snoc Γ A1) (.id A1.tshift a0_1.tshift (.var 0))) C1 C2) :
    TyEqOk S Φ (.snoc (.snoc Γ A2) (.id A2.tshift a0_2.tshift (.var 0))) C1 C2 := by
  obtain ⟨lC, hC'⟩ := hC
  refine ⟨lC, fun hΦ hΓ2 => hC' hΦ (ctxRel_idMotive_conv hΦ (tyEqOk_sym hA) (tmEqOk_conv (tmEqOk_sym ha0) hA) hΓ2)⟩

private theorem tyEqOk_tsubst2_reflId {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {a0_1 a0_2 : Tm d n} {C1 C2 : Ty d (n + 2)}
    (hA : TyEqOk S Φ Γ A1 A2) (ha0 : TmEqOk S Φ Γ a0_1 a0_2 A1)
    (hC : TyEqOk S Φ (.snoc (.snoc Γ A1) (.id A1.tshift a0_1.tshift (.var 0))) C1 C2) :
    TyEqOk S Φ Γ (C1.tsubst2 a0_1 (.reflId a0_1)) (C2.tsubst2 a0_2 (.reflId a0_2)) := by
  obtain ⟨lA, hA'⟩ := tyEqOk_refl_left hA
  obtain ⟨lC, hC'⟩ := hC
  refine ⟨lC, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  have hAv := semTyAt_valid hRA
  have ha0_12 := ha0 hΦ hΓ hRA
  have ha0_11 := (tmEqOk_refl_left ha0) hΦ hΓ hRA
  have hRefl : IdRel S RA ((a0_1.dsubst ρ).tsubst σ1) ((a0_1.dsubst ρ).tsubst σ1) DSub.id
      (Tm.reflId ((a0_1.dsubst ρ).tsubst σ1)) (Tm.reflId ((a0_2.dsubst ρ).tsubst σ2)) :=
    reflId_ok hAv ha0_12 (by rw [Tm.dsubst_id]; exact hAv.refl_left ha0_12)
      (by rw [Tm.dsubst_id]; exact hAv.refl_left ha0_12)
  obtain ⟨R, hR⟩ := hC' hΦ (ctxRel_idMotive_ext hΓ hRA ha0_11 ha0_12 hRefl)
  rw [ty_tsubst_cons2, ty_tsubst_cons2] at hR
  refine ⟨R, ?_⟩
  simpa only [Ty.tsubst2_dsubst, Ty.tsubst2_tsubst, Tm.reflId_dsubst, Tm.reflId_tsubst] using hR

theorem tyOk_tsubst2_id {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {a0 a1 e : Tm d n} {C : Ty d (n + 2)}
    (hA : TyOk S Φ Γ A) (ha0 : TermOk S Φ Γ a0 A) (ha1 : TermOk S Φ Γ a1 A)
    (hC : TyOk S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C)
    (he : TermOk S Φ Γ e (.id A a0 a1)) :
    TyOk S Φ Γ (C.tsubst2 a1 e) := by
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨lC, hC'⟩ := hC
  refine ⟨lC, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  have ha0' := ha0 hΦ hΓ hRA
  have ha1' := ha1 hΦ hΓ hRA
  have he' : IdRel S RA ((a0.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ1) DSub.id
      ((e.dsubst ρ).tsubst σ1) ((e.dsubst ρ).tsubst σ2) :=
    he hΦ hΓ (semTyAt_id hRA ha0' ha1')
  obtain ⟨R, hR⟩ := hC' hΦ (ctxRel_idMotive_ext hΓ hRA ha0' ha1' he')
  rw [ty_tsubst_cons2, ty_tsubst_cons2] at hR
  refine ⟨R, ?_⟩
  simpa only [Ty.tsubst2_dsubst, Ty.tsubst2_tsubst] using hR

/-! ## 5. Eliminator `idRec` (`J`) Soundness, Induction & Computation -/

/-- Closed-level soundness of `idRecIdInReduct`: given semantically related `A1 ~ A2`, `a01 ~ a02`,
    motive `C1 ~ C2`, reflexivity case `d1 ~ d2`, cofibration `φ1 ↔ φ2`, and constant-on-`φ` path
    `p1 ~ p2`, the connection-free `hcom` + `com` reduct `idRecIdInReduct` is semantically related
    in the motive fiber at `(y1, idIn φ1 p1) ~ (y2, idIn φ2 p2)`. -/
private theorem idRec_idIn_ok {S : Sig} {d n k lA lC lR : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {a0_1 a0_2 : Tm d n} {C1 C2 : Ty d (n + 2)} {d1 d2 : Tm d n}
    {dA : Nat} {RA : CubPer dA} {x0 x1 : Tm dA 0} {ψ : DSub k dA}
    {ρ : DSub k d} {σ1 σ2 : TSub k 0 n}
    {y1 y2 : Tm k 0} {φ1 φ2 : Cof k} {p1 p2 : Tm k 0} {R : CubPer k}
    (hAv : PerValid S RA)
    (hA : TyEqOk S Φ Γ A1 A2)
    (ha0 : TmEqOk S Φ Γ a0_1 a0_2 A1)
    (hC' : ∀ {m : Nat} {θ : DSub m d} {τ1 τ2 : TSub m 0 (n + 2)},
      FaceSat θ Φ → CtxRel S (.snoc (.snoc Γ A1) (.id A1.tshift a0_1.tshift (.var 0))) θ τ1 τ2 →
      ∃ Rm : CubPer m, SemTyAt S lC ((C1.dsubst θ).tsubst τ1) ((C2.dsubst θ).tsubst τ2) Rm)
    (hd : TmEqOk S Φ Γ d1 d2 (C1.tsubst2 a0_1 (.reflId a0_1)))
    (hΦ : FaceSat ρ Φ) (hΓ : CtxRel S Γ ρ σ1 σ2)
    (hRA : SemTyAt S lA ((A1.dsubst ρ).tsubst σ1) ((A2.dsubst ρ).tsubst σ2) (RA.res ψ))
    (ha01 : RA.rel ψ ((a0_1.dsubst ρ).tsubst σ1) (x0.dsubst ψ))
    (ha02 : RA.rel ψ ((a0_2.dsubst ρ).tsubst σ2) (x0.dsubst ψ))
    (hy1 : RA.rel ψ y1 (x1.dsubst ψ))
    (hy2 : RA.rel ψ y2 (x1.dsubst ψ))
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (hp : (PathPPer RA.dshift x0 x1).rel ψ p1 p2)
    (hconst : ∀ {m : Nat} (τ : DSub m k) (r : Dim m), CofSat τ φ1 →
      RA.rel (DSub.comp τ ψ) (.papp (p1.dsubst τ) r) (x0.dsubst (DSub.comp τ ψ)))
    (hR : SemTyAt S lR
      (((C1.dsubst ρ).tsubst (TSub.lift2 σ1)).tsubst2 y1 (.idIn φ1 p1))
      (((C2.dsubst ρ).tsubst (TSub.lift2 σ2)).tsubst2 y2 (.idIn φ2 p2)) R) :
    R.rel DSub.id
      (idRecIdInReduct ((A1.dsubst ρ).tsubst σ1) ((a0_1.dsubst ρ).tsubst σ1)
        ((C1.dsubst ρ).tsubst (TSub.lift2 σ1)) ((d1.dsubst ρ).tsubst σ1) φ1 p1)
      (idRecIdInReduct ((A2.dsubst ρ).tsubst σ2) ((a0_2.dsubst ρ).tsubst σ2)
        ((C2.dsubst ρ).tsubst (TSub.lift2 σ2)) ((d2.dsubst ρ).tsubst σ2) φ2 p2) := by
  let A1' : Ty k 0 := (A1.dsubst ρ).tsubst σ1
  let A2' : Ty k 0 := (A2.dsubst ρ).tsubst σ2
  let a01' : Tm k 0 := (a0_1.dsubst ρ).tsubst σ1
  let a02' : Tm k 0 := (a0_2.dsubst ρ).tsubst σ2
  let C1' : Ty k 2 := (C1.dsubst ρ).tsubst (TSub.lift2 σ1)
  let C2' : Ty k 2 := (C2.dsubst ρ).tsubst (TSub.lift2 σ2)
  let d1' : Tm k 0 := (d1.dsubst ρ).tsubst σ1
  let d2' : Tm k 0 := (d2.dsubst ρ).tsubst σ2
  let RA' : CubPer k := RA.res ψ
  have hAv' : PerValid S RA' := hAv.res_valid ψ
  have hKanA : KanTy S lA A1' A2' RA' := semTyAt_kanTy lA hRA
  have ha012 : RA'.rel DSub.id a01' a02' := by
    rw [CubPer.res_rel, DSub.id_comp]; exact hAv.trans ha01 (hAv.sym ha02)
  have hconst1 : ∀ {m : Nat} (τ : DSub m k) (r : Dim m), CofSat τ φ1 →
      RA'.rel τ (.papp (p1.dsubst τ) r) (a01'.dsubst τ) := fun τ r hτ => by
    rw [CubPer.res_rel]
    exact hAv.trans (hconst τ r hτ) (hAv.sym (by simpa only [Tm.dsubst_comp] using hAv.res τ ha01))
  have hconst2 : ∀ {m : Nat} (τ : DSub m k) (r : Dim m), CofSat τ φ2 →
      RA'.rel τ (.papp (p2.dsubst τ) r) (a02'.dsubst τ) := fun τ r hτ => by
    have hτ1 := (hφ τ).mpr hτ
    have hp12 := hp.1 τ r; rw [CubPer.res_rel, dsubExt_shift] at hp12
    rw [CubPer.res_rel]
    exact hAv.trans (hAv.sym hp12)
      (hAv.trans (hconst τ r hτ1) (hAv.sym (by simpa only [Tm.dsubst_comp] using hAv.res τ ha02)))
  have hp0_1 : RA'.rel DSub.id (.papp p1 .zero) a01' := by
    rw [CubPer.res_rel, DSub.id_comp]
    have h0 := hp.2.1; rw [CubPer.res_rel, dsubExt_shift] at h0
    exact hAv.trans h0 (hAv.sym ha01)
  have hp0_2 : RA'.rel DSub.id (.papp p2 .zero) a02' := by
    have hp12 := hp.1 DSub.id .zero; rw [CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at hp12
    have h0 := hp.2.1; rw [CubPer.res_rel, dsubExt_shift] at h0
    rw [CubPer.res_rel, DSub.id_comp]
    exact hAv.trans (hAv.sym hp12) (hAv.trans h0 (hAv.sym ha02))
  have hp1_1 : RA'.rel DSub.id (.papp p1 .one) y1 := by
    rw [CubPer.res_rel, DSub.id_comp]
    have h1 := hp.2.2; rw [CubPer.res_rel, dsubExt_shift] at h1
    exact hAv.trans h1 (hAv.sym hy1)
  have hp1_2 : RA'.rel DSub.id (.papp p2 .one) y2 := by
    have hp12 := hp.1 DSub.id .one; rw [CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at hp12
    have h1 := hp.2.2; rw [CubPer.res_rel, dsubExt_shift] at h1
    rw [CubPer.res_rel, DSub.id_comp]
    exact hAv.trans (hAv.sym hp12) (hAv.trans h1 (hAv.sym hy2))
  -- Definitions of the two `idRecIdInReduct` internal squares `h1, h2`, lines `yL1, yL2`, and `q1, q2`
  let φ_i1 : Cof (k + 1) := .cor φ1.dshift (.ceq (.var 0) .zero)
  let φ_i2 : Cof (k + 1) := .cor φ2.dshift (.ceq (.var 0) .zero)
  let φ_ijl1 : Cof (k + 2) := φ_i1.dshift
  let φ_ijl2 : Cof (k + 2) := φ_i2.dshift
  let φ_ijr : Cof (k + 2) := .ceq (.var 1) .one
  let tube1 : Tm (k + 3) 0 :=
    .split φ_ijl1.dshift a01'.dshift.dshift.dshift φ_ijr.dshift (.papp p1.dshift.dshift.dshift (.var 0))
  let tube2 : Tm (k + 3) 0 :=
    .split φ_ijl2.dshift a02'.dshift.dshift.dshift φ_ijr.dshift (.papp p2.dshift.dshift.dshift (.var 0))
  let h1 : Tm (k + 2) 0 :=
    .com A1'.dshift.dshift.dshift .zero (.var 0) (.cor φ_ijl1 φ_ijr) tube1 a01'.dshift.dshift
  let h2 : Tm (k + 2) 0 :=
    .com A2'.dshift.dshift.dshift .zero (.var 0) (.cor φ_ijl2 φ_ijr) tube2 a02'.dshift.dshift
  let yL1 : Tm (k + 1) 0 := h1.dsubst1 .one
  let yL2 : Tm (k + 1) 0 := h2.dsubst1 .one
  let q1 : Tm (k + 1) 0 := .idIn φ_i1 (.plam h1)
  let q2 : Tm (k + 1) 0 := .idIn φ_i2 (.plam h2)
  have hφ_i : ∀ {m : Nat} (τ : DSub m (k + 1)), CofSat τ φ_i1 ↔ CofSat τ φ_i2 := fun τ => by
    simp only [φ_i1, φ_i2, CofSat, Cof.dshift, cofSat_dsubst]
    exact ⟨fun h => h.elim (fun h1 => Or.inl ((hφ _).mp h1)) Or.inr,
           fun h => h.elim (fun h2 => Or.inl ((hφ _).mpr h2)) Or.inr⟩
  have hφ_ijl : ∀ {m : Nat} (τ : DSub m (k + 2)), CofSat τ φ_ijl1 ↔ CofSat τ φ_ijl2 := fun τ => by
    simp only [φ_ijl1, φ_ijl2, Cof.dshift, cofSat_dsubst]
    exact hφ_i _
  -- Step 1: `h1 ~ h2` in `RA'` at `DSub.comp DSub.shift DSub.shift`
  have hh12 : RA'.rel (DSub.comp DSub.shift DSub.shift) h1 h2 := by
    let σ3 : DSub (k + 3) k := DSub.comp DSub.shift (DSub.comp DSub.shift DSub.shift)
    have hA1_3 : SemTyAt S lA A1'.dshift.dshift.dshift (A1'.dsubst σ3) (RA'.res σ3) := by
      have h0 := semTyAt_dsubst σ3 (semTyAt_refl_left hRA)
      simpa only [Ty.dshift, Ty.dsubst_comp, DSub.comp_assoc, σ3] using h0
    have hA2_3 : SemTyAt S lA A2'.dshift.dshift.dshift (A2'.dsubst σ3) (RA'.res σ3) := by
      have h0 := semTyAt_dsubst σ3 (semTyAt_refl_right hRA)
      simpa only [Ty.dshift, Ty.dsubst_comp, DSub.comp_assoc, σ3] using h0
    have hCom := hKanA σ3 hA1_3 hA2_3 .zero (.var 0) (.cor φ_ijl1 φ_ijr) (.cor φ_ijl2 φ_ijr)
      tube1 tube2 a01'.dshift.dshift a02'.dshift.dshift
      (fun τ => by
        simp only [CofSat]
        exact ⟨fun h => h.elim (fun h1 => Or.inl ((hφ_ijl τ).mp h1)) Or.inr,
               fun h => h.elim (fun h2 => Or.inl ((hφ_ijl τ).mpr h2)) Or.inr⟩)
      (fun {m} τ hτ => by
        have hcov : CofSat DSub.id (.cor (φ_ijl1.dshift.dsubst (DSub.lift τ)) (φ_ijr.dshift.dsubst (DSub.lift τ))) := by
          simp only [CofSat, Cof.dshift, cofSat_dsubst, DSub.id_comp, DSub.shift_lift]
          exact cofSat_mono DSub.shift τ (.cor φ_ijl1 φ_ijr) hτ
        refine split_ok hAv'
          (fun η => by
            simp only [Cof.dshift, cofSat_dsubst]
            exact hφ_ijl _)
          (fun _ => Iff.rfl) hcov
          (fun {p} η _ => by
            have hSub : DSub.comp η (DSub.comp (DSub.lift τ) σ3) =
                DSub.comp (DSub.comp η (DSub.lift τ)) σ3 := DSub.comp_assoc ..
            rw [Tm.dsubst_comp, Tm.dsubst_comp, hSub]
            simpa only [Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc, σ3, DSub.comp_id] using
              hAv'.res (DSub.comp (DSub.comp η (DSub.lift τ)) σ3) ha012)
          (fun {p} η _ => by
            have hp0 := hp.1 (DSub.comp (DSub.comp η (DSub.lift τ)) σ3) ((DSub.lift τ 0).subst η)
            rw [CubPer.res_rel, dsubExt_shift] at hp0
            simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc, σ3, Dim.subst_var]
            rw [CubPer.res_rel]
            simpa only [σ3, DSub.comp_assoc] using hp0)
          (fun {p} η hl hr => by
            simp only [φ_ijl1, φ_i1, φ_ijr, Cof.dshift, cofSat_dsubst, CofSat, Dim.subst_var,
              Dim.subst_zero, Dim.subst_one, DSub.comp] at hl hr
            rcases hl with hφp | h0
            · have hc := hconst1 (DSub.comp (DSub.comp η (DSub.lift τ)) σ3) ((DSub.lift τ 0).subst η)
                (by simpa only [σ3, DSub.comp_assoc] using hφp)
              simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc, σ3, Dim.subst_var]
              exact hAv'.sym hc
            · exfalso
              have hEq : (DSub.comp η (DSub.lift τ)) 2 = .zero := h0
              have hEq1 : (DSub.comp η (DSub.lift τ)) 2 = .one := hr
              cases hEq.symm.trans hEq1))
      (by
        have hSub : DSub.comp (DSub.single .zero) σ3 = DSub.comp DSub.shift DSub.shift := by
          simp only [σ3, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        rw [hSub]
        simpa only [Tm.dshift, Tm.dsubst_comp, DSub.comp_id] using hAv'.res (DSub.comp DSub.shift DSub.shift) ha012)
      (fun {m} τ hτ => by
        have hSub : DSub.comp τ (DSub.comp (DSub.single .zero) σ3) =
            DSub.comp τ (DSub.comp DSub.shift DSub.shift) := by
          simp only [σ3, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        rw [hSub]
        have hTube0 : (tube1.dsubst1 .zero).dsubst τ =
            .split (φ_ijl1.dsubst τ) (a01'.dsubst (DSub.comp τ (DSub.comp DSub.shift DSub.shift)))
                   (φ_ijr.dsubst τ) (.papp (p1.dsubst (DSub.comp τ (DSub.comp DSub.shift DSub.shift))) .zero) := by
          simp only [tube1, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, DSub.single_shift,
            Cof.dsubst_id, Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc, DSub.id_comp, Dim.subst_var,
            DSub.single, Fin.cases_zero, Dim.subst_zero]
        have hBase0 : (a01'.dshift.dshift).dsubst τ = a01'.dsubst (DSub.comp τ (DSub.comp DSub.shift DSub.shift)) := by
          simp only [Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc]
        rw [hTube0, hBase0]
        rcases hτ with hl | hr
        · exact split_l_eq hAv' ((cofSat_dsubst DSub.id τ φ_ijl1).mpr (by rwa [DSub.id_comp]))
            (by simpa only [DSub.comp_id] using hAv'.res (DSub.comp τ (DSub.comp DSub.shift DSub.shift)) (hAv'.refl_left ha012))
        · have hp0τ : RA'.rel (DSub.comp τ (DSub.comp DSub.shift DSub.shift))
              (.papp (p1.dsubst (DSub.comp τ (DSub.comp DSub.shift DSub.shift))) .zero)
              (a01'.dsubst (DSub.comp τ (DSub.comp DSub.shift DSub.shift))) := by
            simpa only [Tm.dsubst, Dim.subst_zero, DSub.comp_id] using
              hAv'.res (DSub.comp τ (DSub.comp DSub.shift DSub.shift)) hp0_1
          refine hAv'.trans (split_r_eq hAv' ((cofSat_dsubst DSub.id τ φ_ijr).mpr (by rwa [DSub.id_comp]))
            (hAv'.refl_left hp0τ) fun η _ =>
              hAv'.sym (by simpa only [Tm.dsubst, Tm.dsubst_comp, Dim.subst_zero, DSub.comp_assoc] using hAv'.res η hp0τ)) hp0τ)
    have hSub : DSub.comp (DSub.single (.var 0)) σ3 = DSub.comp DSub.shift DSub.shift := by
      simp only [σ3, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
    rwa [hSub] at hCom
  -- Step 2: Uniform boundary lemmas for `h_side` (parameterized by side 1 / side 2)
  have hSub_eq : ∀ (A' : Ty k 0) (a0' p : Tm k 0) (φ_i : Cof (k + 1))
      {m : Nat} (τ : DSub m (k + 1)) (s : Dim m),
      (Tm.com A'.dshift.dshift.dshift .zero (.var 0) (.cor φ_i.dshift (.ceq (.var 1) .one))
        (.split φ_i.dshift.dshift a0'.dshift.dshift.dshift (.ceq (.var 1) .one : Cof (k + 2)).dshift
          (.papp p.dshift.dshift.dshift (.var 0)))
        a0'.dshift.dshift).dsubst (dsubExt τ s) =
      .com ((A'.dsubst (DSub.comp τ DSub.shift)).dshift) .zero s
        (.cor (φ_i.dsubst τ) (.ceq (τ 0) .one))
        (.split (φ_i.dsubst τ).dshift (a0'.dsubst (DSub.comp τ DSub.shift)).dshift
          (Cof.ceq (τ 0) .one).dshift (.papp (p.dsubst (DSub.comp τ DSub.shift)).dshift (.var 0)))
        (a0'.dsubst (DSub.comp τ DSub.shift)) := by
    intro A' a0' p φ_i m τ s
    have hS1 : DSub.comp (DSub.comp (dsubExt τ s) DSub.shift) DSub.shift = DSub.comp τ DSub.shift := by
      rw [dsub_dsubExt_comp_shift]
    have hS2 : DSub.comp (DSub.comp (DSub.comp (DSub.lift (dsubExt τ s)) DSub.shift) DSub.shift) DSub.shift =
        DSub.comp (DSub.comp DSub.shift τ) DSub.shift := by
      rw [DSub.shift_lift, ← DSub.comp_assoc DSub.shift, dsub_dsubExt_comp_shift]
    have hv1 : (Dim.var 1 : Dim (k + 2)).subst (dsubExt τ s) = τ 0 := by
      change ((τ 0).dshift).subst (DSub.single s) = τ 0
      rw [Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
    have hv2 : (Dim.var 2 : Dim (k + 3)).subst (DSub.lift (dsubExt τ s)) = (τ 0).dshift :=
      congrArg Dim.dshift hv1
    have hv0 : (Dim.var 0 : Dim (k + 2)).subst (dsubExt τ s) = s := rfl
    have hv0' : (Dim.var 0 : Dim (k + 3)).subst (DSub.lift (dsubExt τ s)) = .var 0 := rfl
    have hC1 : φ_i.dshift.dsubst (dsubExt τ s) = φ_i.dsubst τ := by
      rw [Cof.dshift, Cof.dsubst_comp, dsub_dsubExt_comp_shift]
    have hC2 : φ_i.dshift.dshift.dsubst (DSub.lift (dsubExt τ s)) = (φ_i.dsubst τ).dshift := by
      rw [Cof.dshift, Cof.dshift, Cof.dsubst_comp, Cof.dsubst_comp, DSub.shift_lift,
        ← DSub.comp_assoc DSub.shift, dsub_dsubExt_comp_shift, ← Cof.dsubst_comp]
    have hv2' : Dim.subst (DSub.lift (dsubExt τ s)) (Dim.subst DSub.shift (Dim.var 1)) = Dim.subst DSub.shift (τ 0) := hv2
    simp only [Tm.dsubst, Cof.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
      DSub.comp_assoc, hS1, hS2, Dim.subst_zero, Dim.subst_one, hv0, hv0', hv1, hC1]
    rw [hC2, hv2']
  have h_on_φ_i : ∀ (A' : Ty k 0) (a0' p : Tm k 0) (φ : Cof k),
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ → RA'.rel τ (.papp (p.dsubst τ) s) (a0'.dsubst τ)) →
      RA'.rel DSub.id a0' a0' →
      let φ_i : Cof (k + 1) := .cor φ.dshift (.ceq (.var 0) .zero)
      let h : Tm (k + 2) 0 :=
        .com A'.dshift.dshift.dshift .zero (.var 0) (.cor φ_i.dshift (.ceq (.var 1) .one))
          (.split φ_i.dshift.dshift a0'.dshift.dshift.dshift (.ceq (.var 1) .one : Cof (k + 2)).dshift
            (.papp p.dshift.dshift.dshift (.var 0)))
          a0'.dshift.dshift
      ∀ {m : Nat} (τ : DSub m (k + 1)) (s : Dim m), CofSat τ φ_i →
        RA'.rel (DSub.comp τ DSub.shift) (h.dsubst (dsubExt τ s)) (a0'.dsubst (DSub.comp τ DSub.shift)) := by
    intro A' a0' p φ _ ha0' φ_i h m τ s hτ
    rw [hSub_eq A' a0' p φ_i τ s]
    have ha0τ : RA'.rel (DSub.comp τ DSub.shift) (a0'.dsubst (DSub.comp τ DSub.shift))
        (a0'.dsubst (DSub.comp τ DSub.shift)) := by
      simpa only [DSub.comp_id] using hAv'.res (DSub.comp τ DSub.shift) ha0'
    have hSp : RA'.rel (DSub.comp τ DSub.shift)
        ((Tm.split (φ_i.dsubst τ).dshift (a0'.dsubst (DSub.comp τ DSub.shift)).dshift
          (Cof.ceq (τ 0) .one).dshift (.papp (p.dsubst (DSub.comp τ DSub.shift)).dshift (.var 0))).dsubst1 s)
        (a0'.dsubst (DSub.comp τ DSub.shift)) := by
      simp only [Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, DSub.comp_assoc, DSub.single_shift,
        DSub.id_comp, Cof.dsubst_id, Tm.dshift, Tm.dsubst_comp]
      exact split_l_eq hAv' ((cofSat_dsubst DSub.id τ φ_i).mpr (by rwa [DSub.id_comp])) ha0τ
    have hFace := com_face_eq hAv' (ψ := DSub.comp τ DSub.shift)
      (A := (A'.dsubst (DSub.comp τ DSub.shift)).dshift)
      (r := .zero) (r' := s) (φ := .cor (φ_i.dsubst τ) (.ceq (τ 0) .one))
      (hφ := Or.inl ((cofSat_dsubst DSub.id τ φ_i).mpr (by rwa [DSub.id_comp])))
      (ht := hAv'.refl_left hSp)
      (hbd := fun η _ => hAv'.sym (hAv'.res η hSp))
    exact hAv'.trans hFace hSp
  have h_on_one : ∀ (A' : Ty k 0) (a0' p : Tm k 0) (φ : Cof k),
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ → RA'.rel τ (.papp (p.dsubst τ) s) (a0'.dsubst τ)) →
      RA'.rel DSub.id (.papp p .zero) a0' →
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), RA'.rel τ (.papp (p.dsubst τ) s) (.papp (p.dsubst τ) s)) →
      let φ_i : Cof (k + 1) := .cor φ.dshift (.ceq (.var 0) .zero)
      let h : Tm (k + 2) 0 :=
        .com A'.dshift.dshift.dshift .zero (.var 0) (.cor φ_i.dshift (.ceq (.var 1) .one))
          (.split φ_i.dshift.dshift a0'.dshift.dshift.dshift (.ceq (.var 1) .one : Cof (k + 2)).dshift
            (.papp p.dshift.dshift.dshift (.var 0)))
          a0'.dshift.dshift
      ∀ {m : Nat} (τ : DSub m (k + 1)) (s : Dim m), τ 0 = .one →
        RA'.rel (DSub.comp τ DSub.shift) (h.dsubst (dsubExt τ s)) (.papp (p.dsubst (DSub.comp τ DSub.shift)) s) := by
    intro A' a0' p φ hc hp0 hpR φ_i h m τ s hτ1
    rw [hSub_eq A' a0' p φ_i τ s]
    have hps : RA'.rel (DSub.comp τ DSub.shift) (.papp (p.dsubst (DSub.comp τ DSub.shift)) s)
        (.papp (p.dsubst (DSub.comp τ DSub.shift)) s) := hpR (DSub.comp τ DSub.shift) s
    have hSp : RA'.rel (DSub.comp τ DSub.shift)
        ((Tm.split (φ_i.dsubst τ).dshift (a0'.dsubst (DSub.comp τ DSub.shift)).dshift
          (Cof.ceq (τ 0) .one).dshift (.papp (p.dsubst (DSub.comp τ DSub.shift)).dshift (.var 0))).dsubst1 s)
        (.papp (p.dsubst (DSub.comp τ DSub.shift)) s) := by
      simp only [Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, DSub.comp_assoc, DSub.single_shift,
        DSub.id_comp, Cof.dsubst_id, Tm.dshift, Tm.dsubst_comp, Dim.subst_var,
        DSub.single, Fin.cases_zero]
      refine split_r_eq hAv' (by simp only [CofSat, Dim.subst_id, Dim.subst_one]; exact hτ1) hps fun η hη => ?_
      rw [cofSat_dsubst] at hη
      simp only [φ_i, CofSat, Cof.dshift, cofSat_dsubst, Dim.subst_var, Dim.subst_zero, DSub.comp, hτ1] at hη
      rcases hη with hφ | hbot
      · rw [Tm.dsubst, Tm.dsubst_comp, Tm.dsubst_comp]
        exact hAv'.sym (hc (DSub.comp η (DSub.comp τ DSub.shift)) (s.subst η) (by simpa only [DSub.comp_assoc] using hφ))
      · cases hbot
    have hFace := com_face_eq hAv' (ψ := DSub.comp τ DSub.shift)
      (A := (A'.dsubst (DSub.comp τ DSub.shift)).dshift)
      (r := .zero) (r' := s) (φ := .cor (φ_i.dsubst τ) (.ceq (τ 0) .one))
      (hφ := Or.inr (by simp only [CofSat, Dim.subst_id, Dim.subst_one]; exact hτ1))
      (ht := hAv'.refl_left hSp)
      (hbd := fun η h0s => by
        have hs0 : s.subst η = .zero := by simpa only [Dim.subst_zero] using h0s.symm
        have hp0η : RA'.rel (DSub.comp η (DSub.comp τ DSub.shift))
            (.papp ((p.dsubst (DSub.comp τ DSub.shift)).dsubst η) (s.subst η))
            ((a0'.dsubst (DSub.comp τ DSub.shift)).dsubst η) := by
          rw [hs0, Tm.dsubst_comp, Tm.dsubst_comp]
          simpa only [Tm.dsubst, Dim.subst_zero, DSub.comp_id] using hAv'.res (DSub.comp η (DSub.comp τ DSub.shift)) hp0
        exact hAv'.trans (hAv'.sym (by simpa only [Tm.dsubst] using hp0η)) (hAv'.sym (hAv'.res η hSp)))
    exact hAv'.trans hFace hSp
  -- Step 3: `yL1 ~ yL2` and `q1 ~ q2`, plus endpoints at 0, 1, and φ
  have hpR1 : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), RA'.rel τ (.papp (p1.dsubst τ) s) (.papp (p1.dsubst τ) s) :=
    fun τ s => by have h0 := hp.1 τ s; rw [CubPer.res_rel, dsubExt_shift] at h0; exact hAv'.refl_left h0
  have hpR2 : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), RA'.rel τ (.papp (p2.dsubst τ) s) (.papp (p2.dsubst τ) s) :=
    fun τ s => by have h0 := hp.1 τ s; rw [CubPer.res_rel, dsubExt_shift] at h0; exact hAv'.refl_right h0
  have hyL12 : (RA'.res DSub.shift).rel DSub.id yL1 yL2 := by
    rw [CubPer.res_rel, DSub.id_comp]
    have h0 := hAv'.res (DSub.single .one) hh12
    rwa [DSub.comp_assoc, DSub.single_shift, DSub.id_comp] at h0
  have hh1_0 : RA'.rel DSub.shift (h1.dsubst1 .zero) a01'.dshift := by
    have hSub : h1.dsubst1 .zero =
        .com A1'.dshift.dshift .zero .zero (.cor φ_i1 (.ceq (.var 0) .one))
          ((tube1.dsubst (DSub.lift (DSub.single .zero)))) a01'.dshift := by
      simp only [h1, φ_ijl1, φ_ijr, Tm.dsubst1, Tm.dsubst, Ty.dshift, Ty.dsubst_comp, Cof.dshift,
        Cof.dsubst_comp, DSub.single_shift, Cof.dsubst_id, Cof.dsubst, Dim.subst_zero, Dim.subst_one,
        Dim.subst_var, DSub.single, Fin.cases_zero, Tm.dshift, Tm.dsubst_comp]
      rfl
    rw [hSub]
    exact com_refl_eq hAv' rfl (by simpa only [Tm.dshift, DSub.comp_id] using hAv'.res DSub.shift (hAv'.refl_left ha012))
  have hq12 : IdRel S (RA'.res DSub.shift) a01'.dshift yL1 DSub.id q1 q2 := by
    refine .idIn hφ_i ?_ ?_
    · refine plam_ok ((hAv'.res_valid DSub.shift).res_valid DSub.shift) ?_ ?_ ?_
      · rw [CubPer.res_rel, CubPer.res_rel, DSub.lift_id, DSub.id_comp]; exact hh12
      · rw [CubPer.res_rel, CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id]; exact hh1_0
      · rw [CubPer.res_rel, CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id]
        exact (hAv'.res_valid DSub.shift).refl_left hyL12
    · intro m τ s hτ
      have hEq1 : (h1.dsubst (DSub.lift τ)).dsubst1 s = h1.dsubst (dsubExt τ s) := by
        rw [Tm.dsubst1, Tm.dsubst_comp, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
      have hC := h_on_φ_i A1' a01' p1 φ1 hconst1 (hAv'.refl_left ha012) τ s hτ
      have hBeta := papp_plam_eq hAv' (ψ := DSub.comp τ DSub.shift) (t := h1.dsubst (DSub.lift τ)) (r := s)
        (by rw [hEq1]; exact hAv'.refl_left hC)
      rw [hEq1] at hBeta
      rw [CubPer.res_rel, DSub.comp_id, Tm.dshift, Tm.dsubst_comp]
      exact hAv'.trans hBeta hC
  -- Endpoints of `(yL1, q1)` and `(yL2, q2)` at `i = 0`, `i = 1`, and `φ`
  have hyL_0 : ∀ (A' : Ty k 0) (a0' p : Tm k 0) (φ : Cof k),
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ → RA'.rel τ (.papp (p.dsubst τ) s) (a0'.dsubst τ)) →
      RA'.rel DSub.id a0' a0' →
      let φ_i : Cof (k + 1) := .cor φ.dshift (.ceq (.var 0) .zero)
      let h : Tm (k + 2) 0 :=
        .com A'.dshift.dshift.dshift .zero (.var 0) (.cor φ_i.dshift (.ceq (.var 1) .one))
          (.split φ_i.dshift.dshift a0'.dshift.dshift.dshift (.ceq (.var 1) .one : Cof (k + 2)).dshift
            (.papp p.dshift.dshift.dshift (.var 0)))
          a0'.dshift.dshift
      RA'.rel DSub.id ((h.dsubst1 .one).dsubst1 .zero) a0' := fun A' a0' p φ hc ha0' => by
    have h0 := h_on_φ_i A' a0' p φ hc ha0' (DSub.single .zero) .one (Or.inr rfl)
    have hE : dsubExt (DSub.single (d := k) .zero) .one = DSub.comp (DSub.single .zero) (DSub.single .one) := by
      funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun l => rfl) j) i
    simpa only [DSub.single_shift, Tm.dsubst1, Tm.dsubst_comp, ← hE, Tm.dsubst_id] using h0
  have hyL_1 : ∀ (A' : Ty k 0) (a0' p y : Tm k 0) (φ : Cof k),
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ → RA'.rel τ (.papp (p.dsubst τ) s) (a0'.dsubst τ)) →
      RA'.rel DSub.id (.papp p .zero) a0' →
      RA'.rel DSub.id (.papp p .one) y →
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), RA'.rel τ (.papp (p.dsubst τ) s) (.papp (p.dsubst τ) s)) →
      let φ_i : Cof (k + 1) := .cor φ.dshift (.ceq (.var 0) .zero)
      let h : Tm (k + 2) 0 :=
        .com A'.dshift.dshift.dshift .zero (.var 0) (.cor φ_i.dshift (.ceq (.var 1) .one))
          (.split φ_i.dshift.dshift a0'.dshift.dshift.dshift (.ceq (.var 1) .one : Cof (k + 2)).dshift
            (.papp p.dshift.dshift.dshift (.var 0)))
          a0'.dshift.dshift
      RA'.rel DSub.id ((h.dsubst1 .one).dsubst1 .one) y := by
    intro A' a0' p y φ hc hp0 hp1 hpR φ_i h
    have h0 := h_on_one A' a0' p φ hc hp0 hpR (DSub.single .one) .one rfl
    have hE : dsubExt (DSub.single (d := k) .one) .one = DSub.comp (DSub.single .one) (DSub.single .one) := by
      funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun l => rfl) j) i
    rw [DSub.single_shift, Tm.dsubst_id] at h0
    change RA'.rel DSub.id ((h.dsubst (DSub.single .one)).dsubst (DSub.single .one)) y
    rw [Tm.dsubst_comp, ← hE]
    exact hAv'.trans h0 hp1
  have hq_0 : ∀ (A' : Ty k 0) (a0' p : Tm k 0) (φ : Cof k),
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ → RA'.rel τ (.papp (p.dsubst τ) s) (a0'.dsubst τ)) →
      RA'.rel DSub.id a0' a0' →
      let φ_i : Cof (k + 1) := .cor φ.dshift (.ceq (.var 0) .zero)
      let h : Tm (k + 2) 0 :=
        .com A'.dshift.dshift.dshift .zero (.var 0) (.cor φ_i.dshift (.ceq (.var 1) .one))
          (.split φ_i.dshift.dshift a0'.dshift.dshift.dshift (.ceq (.var 1) .one : Cof (k + 2)).dshift
            (.papp p.dshift.dshift.dshift (.var 0)))
          a0'.dshift.dshift
      IdRel S RA' a0' a0' DSub.id ((Tm.idIn φ_i (.plam h)).dsubst1 .zero) (Tm.reflId a0') := by
    intro A' a0' p φ hc ha0' φ_i h
    refine .idIn (fun τ => by simp only [φ_i, CofSat, Cof.dsubst, Dim.subst_zero]; exact ⟨fun _ => trivial, fun _ => Or.inr rfl⟩)
      ?_ ?_
    · refine ⟨fun {m} τ s => ?_, ?_, ?_⟩
      · have hEq : ((h.dsubst (DSub.lift (DSub.single .zero))).dsubst (DSub.lift τ)).dsubst1 s =
            h.dsubst (dsubExt (DSub.comp τ (DSub.single .zero)) s) := by
          rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc, DSub.lift_comp,
            ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
        have hC := h_on_φ_i A' a0' p φ hc ha0' (DSub.comp τ (DSub.single .zero)) s (Or.inr rfl)
        rw [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id] at hC
        have hL := papp_plam_eq hAv' (ψ := τ)
          (t := (h.dsubst (DSub.lift (DSub.single .zero))).dsubst (DSub.lift τ)) (r := s)
          (by rw [hEq]; exact hAv'.refl_left hC)
        have hR' := papp_plam_eq hAv' (ψ := τ) (t := (a0'.dsubst τ).dshift) (r := s)
          (by rw [Tm.dsubst1_dshift]; exact hAv'.refl_right hC)
        rw [hEq] at hL; rw [Tm.dsubst1_dshift] at hR'
        rw [CubPer.res_rel, dsubExt_shift, DSub.comp_id]
        simpa only [Tm.dsubst, Tm.dshift_dsubst] using hAv'.trans hL (hAv'.trans hC (hAv'.sym hR'))
      · have hC := h_on_φ_i A' a0' p φ hc ha0' (DSub.single .zero) .zero (Or.inr rfl)
        rw [DSub.single_shift, Tm.dsubst_id] at hC
        have hEq : (h.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .zero = h.dsubst (dsubExt (DSub.single .zero) .zero) := by
          rw [Tm.dsubst1, Tm.dsubst_comp, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
        have hL := papp_plam_eq hAv' (ψ := DSub.id) (t := h.dsubst (DSub.lift (DSub.single .zero))) (r := .zero)
          (by rw [hEq]; exact hAv'.refl_left hC)
        rw [hEq] at hL; rw [CubPer.res_rel, dsubExt_shift, Tm.dsubst_id]
        exact hAv'.trans hL hC
      · have hC := h_on_φ_i A' a0' p φ hc ha0' (DSub.single .zero) .one (Or.inr rfl)
        rw [DSub.single_shift, Tm.dsubst_id] at hC
        have hEq : (h.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .one = h.dsubst (dsubExt (DSub.single .zero) .one) := by
          rw [Tm.dsubst1, Tm.dsubst_comp, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
        have hL := papp_plam_eq hAv' (ψ := DSub.id) (t := h.dsubst (DSub.lift (DSub.single .zero))) (r := .one)
          (by rw [hEq]; exact hAv'.refl_left hC)
        rw [hEq] at hL; rw [CubPer.res_rel, dsubExt_shift, Tm.dsubst_id]
        exact hAv'.trans hL hC
    · intro m τ s _
      have hEq : ((h.dsubst (DSub.lift (DSub.single .zero))).dsubst (DSub.lift τ)).dsubst1 s =
          h.dsubst (dsubExt (DSub.comp τ (DSub.single .zero)) s) := by
        rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc, DSub.lift_comp,
          ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
      have hC := h_on_φ_i A' a0' p φ hc ha0' (DSub.comp τ (DSub.single .zero)) s (Or.inr rfl)
      rw [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id] at hC
      have hL := papp_plam_eq hAv' (ψ := τ)
        (t := (h.dsubst (DSub.lift (DSub.single .zero))).dsubst (DSub.lift τ)) (r := s)
        (by rw [hEq]; exact hAv'.refl_left hC)
      rw [hEq] at hL
      simpa only [Tm.dsubst, DSub.comp_id] using hAv'.trans hL hC
  have hq_1 : ∀ (A' : Ty k 0) (a0' p y : Tm k 0) (φ : Cof k),
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ → RA'.rel τ (.papp (p.dsubst τ) s) (a0'.dsubst τ)) →
      RA'.rel DSub.id (.papp p .zero) a0' →
      RA'.rel DSub.id (.papp p .one) y →
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), RA'.rel τ (.papp (p.dsubst τ) s) (.papp (p.dsubst τ) s)) →
      let φ_i : Cof (k + 1) := .cor φ.dshift (.ceq (.var 0) .zero)
      let h : Tm (k + 2) 0 :=
        .com A'.dshift.dshift.dshift .zero (.var 0) (.cor φ_i.dshift (.ceq (.var 1) .one))
          (.split φ_i.dshift.dshift a0'.dshift.dshift.dshift (.ceq (.var 1) .one : Cof (k + 2)).dshift
            (.papp p.dshift.dshift.dshift (.var 0)))
          a0'.dshift.dshift
      IdRel S RA' a0' y DSub.id ((Tm.idIn φ_i (.plam h)).dsubst1 .one) (.idIn φ p) := by
    intro A' a0' p y φ hc hp0 hp1 hpR φ_i h
    have hφ1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ (φ_i.dsubst (DSub.single .one)) ↔ CofSat τ φ := fun τ => by
      simp only [φ_i, Cof.dsubst, Cof.dshift, Cof.dsubst_comp, DSub.single_shift, Cof.dsubst_id,
        CofSat, Dim.subst_var, DSub.single, Fin.cases_zero, Dim.subst_zero, Dim.subst_one]
      exact ⟨fun h => h.elim id (fun hbot => by cases hbot), Or.inl⟩
    refine .idIn hφ1 ?_ ?_
    · refine ⟨fun {m} τ s => ?_, ?_, ?_⟩
      · have hEq : ((h.dsubst (DSub.lift (DSub.single .one))).dsubst (DSub.lift τ)).dsubst1 s =
            h.dsubst (dsubExt (DSub.comp τ (DSub.single .one)) s) := by
          rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc, DSub.lift_comp,
            ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
        have hC := h_on_one A' a0' p φ hc hp0 hpR (DSub.comp τ (DSub.single .one)) s rfl
        rw [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id] at hC
        have hL := papp_plam_eq hAv' (ψ := τ)
          (t := (h.dsubst (DSub.lift (DSub.single .one))).dsubst (DSub.lift τ)) (r := s)
          (by rw [hEq]; exact hAv'.refl_left hC)
        rw [hEq] at hL; rw [CubPer.res_rel, dsubExt_shift, DSub.comp_id]
        simpa only [Tm.dsubst] using hAv'.trans hL hC
      · have hC := h_on_one A' a0' p φ hc hp0 hpR (DSub.single .one) .zero rfl
        rw [DSub.single_shift, Tm.dsubst_id] at hC
        have hEq : (h.dsubst (DSub.lift (DSub.single .one))).dsubst1 .zero = h.dsubst (dsubExt (DSub.single .one) .zero) := by
          rw [Tm.dsubst1, Tm.dsubst_comp, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
        have hL := papp_plam_eq hAv' (ψ := DSub.id) (t := h.dsubst (DSub.lift (DSub.single .one))) (r := .zero)
          (by rw [hEq]; exact hAv'.refl_left hC)
        rw [hEq] at hL; rw [CubPer.res_rel, dsubExt_shift, Tm.dsubst_id]
        exact hAv'.trans hL (hAv'.trans hC hp0)
      · have hC := h_on_one A' a0' p φ hc hp0 hpR (DSub.single .one) .one rfl
        rw [DSub.single_shift, Tm.dsubst_id] at hC
        have hEq : (h.dsubst (DSub.lift (DSub.single .one))).dsubst1 .one = h.dsubst (dsubExt (DSub.single .one) .one) := by
          rw [Tm.dsubst1, Tm.dsubst_comp, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
        have hL := papp_plam_eq hAv' (ψ := DSub.id) (t := h.dsubst (DSub.lift (DSub.single .one))) (r := .one)
          (by rw [hEq]; exact hAv'.refl_left hC)
        rw [hEq] at hL; rw [CubPer.res_rel, dsubExt_shift, Tm.dsubst_id]
        exact hAv'.trans hL (hAv'.trans hC hp1)
    · intro m τ s hτ
      have hφτ := (hφ1 τ).mp hτ
      have hEq : ((h.dsubst (DSub.lift (DSub.single .one))).dsubst (DSub.lift τ)).dsubst1 s =
          h.dsubst (dsubExt (DSub.comp τ (DSub.single .one)) s) := by
        rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc, DSub.lift_comp,
          ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
      have hC := h_on_one A' a0' p φ hc hp0 hpR (DSub.comp τ (DSub.single .one)) s rfl
      rw [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id] at hC
      have hL := papp_plam_eq hAv' (ψ := τ)
        (t := (h.dsubst (DSub.lift (DSub.single .one))).dsubst (DSub.lift τ)) (r := s)
        (by rw [hEq]; exact hAv'.refl_left hC)
      rw [hEq] at hL
      simpa only [Tm.dsubst, DSub.comp_id] using hAv'.trans hL (hAv'.trans hC (hc τ s hφτ))
  -- Step 4: Semantic type line `C1'.dshift.tsubst2 yL1 q1 ~ C2'.dshift.tsubst2 yL2 q2`
  obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left ⟨lC, hC'⟩
  obtain ⟨lA1, hA1'⟩ := tyEqOk_refl_left hA
  obtain ⟨RA1g, hRA1g⟩ := hA1' hΦ hΓ
  have hEqRA1g : RA1g = RA' := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lA1 lA) hRA1g)
    (semTyAt_mono (Nat.le_max_right lA1 lA) hRA)
  subst RA1g
  have ha011 : RA'.rel DSub.id ((a0_1.dsubst ρ).tsubst σ1) ((a0_1.dsubst ρ).tsubst σ2) :=
    (tmEqOk_refl_left ha0) hΦ hΓ hRA1g
  have hΦsh := faceSat_mono DSub.shift hΦ
  have hΓsh := ctxRel_res DSub.shift hΓ
  have hRAsh : SemTyAt S lA1 ((A1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
      ((A1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2)) (RA'.res DSub.shift) := by
    have h0 := semTyAt_dsubst DSub.shift hRA1g
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
  have ha0sh : (RA'.res DSub.shift).rel DSub.id
      ((a0_1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
      ((a0_1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2)) := by
    rw [CubPer.res_rel, DSub.id_comp]
    simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, DSub.comp_id] using hAv'.res DSub.shift ha011
  have hq12' : IdRel S (RA'.res DSub.shift)
      ((a0_1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1)) yL1 DSub.id q1 q2 := by
    simpa only [a01', Tm.dshift, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hq12
  obtain ⟨RC_line, hC_line⟩ := hC' hΦsh (ctxRel_idMotive_ext hΓsh hRAsh ha0sh hyL12 hq12')
  have hLineEq : ∀ (C : Ty d (n + 2)) (σ : TSub k 0 n) (y q : Tm (k + 1) 0),
      (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons q (tsubCons y (TSub.dsubst DSub.shift σ))) =
      ((C.dsubst ρ).tsubst (TSub.lift2 σ)).dshift.tsubst2 y q := fun C σ y q => by
    rw [ty_tsubst_cons2, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, tsub_dsubst_lift2_i]
  rw [hLineEq C1 σ1 yL1 q1, hLineEq C2 σ2 yL2 q2] at hC_line
  -- Relate `RC_line.res (DSub.single .zero)` to `R_refl` and `RC_line.res (DSub.single .one)` to `R`
  have hRA1 := semTyAt_refl_left hRA1g
  obtain ⟨R_refl, hR_refl⟩ := hC1 hΦ (ctxRel_idMotive_ext (ctxRel_refl_left hΓ) hRA1
    (hAv'.refl_left ha012) (hAv'.refl_left ha012)
    (reflId_ok hAv' (hAv'.refl_left ha012) (by rw [Tm.dsubst_id]; exact hAv'.refl_left ha012)
      (by rw [Tm.dsubst_id]; exact hAv'.refl_left ha012)))
  rw [ty_tsubst_cons2] at hR_refl
  have hRC_0 : RC_line.res (DSub.single .zero) = R_refl := by
    have h0 := semTyAt_dsubst (DSub.single .zero) hC_line
    simp only [Ty.tsubst2_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
    have hy0 : RA'.rel DSub.id (yL1.dsubst1 .zero) a01' := hyL_0 A1' a01' p1 φ1 hconst1 (hAv'.refl_left ha012)
    have hq0 : IdRel S RA' a01' (yL1.dsubst1 .zero) DSub.id (q1.dsubst1 .zero) (Tm.reflId a01') := by
      have hEqP := idPer_eq hAv' (hAv'.refl_left ha012) (hAv'.sym hy0)
      have hBase := hq_0 A1' a01' p1 φ1 hconst1 (hAv'.refl_left ha012)
      change (IdPer S RA' a01' (yL1.dsubst1 .zero)).rel DSub.id _ _
      rw [← hEqP]; exact hBase
    obtain ⟨R0, hR0⟩ := hC1 hΦ (ctxRel_idMotive_ext (ctxRel_refl_left hΓ) hRA1
      (hAv'.refl_left ha012) hy0 hq0)
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hR0
    have h1 := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lC1) h0)
      (semTyAt_mono (Nat.le_max_right lC lC1) hR0)
    have h2 := semTyAt_unique_right hR0 hR_refl
    exact h1.trans h2
  have hRC_1 : RC_line.res (DSub.single .one) = R := by
    have h0 := semTyAt_dsubst (DSub.single .one) hC_line
    simp only [Ty.tsubst2_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
    have hy1' : RA'.rel DSub.id (yL1.dsubst1 .one) y1 := hyL_1 A1' a01' p1 y1 φ1 hconst1 hp0_1 hp1_1 hpR1
    have hq1' : IdRel S RA' a01' (yL1.dsubst1 .one) DSub.id (q1.dsubst1 .one) (.idIn φ1 p1) := by
      have hEqP := idPer_eq hAv' (hAv'.refl_left ha012) (hAv'.sym hy1')
      have hBase := hq_1 A1' a01' p1 y1 φ1 hconst1 hp0_1 hp1_1 hpR1
      change (IdPer S RA' a01' (yL1.dsubst1 .one)).rel DSub.id _ _
      rw [← hEqP]; exact hBase
    obtain ⟨R1, hR1⟩ := hC1 hΦ (ctxRel_idMotive_ext (ctxRel_refl_left hΓ) hRA1
      (hAv'.refl_left ha012) hy1' hq1')
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hR1
    have h1 := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lC1) h0)
      (semTyAt_mono (Nat.le_max_right lC lC1) hR1)
    have h2 := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) (semTyAt_refl_right hR1))
      (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
    exact h1.trans h2
  -- Relate `RC_line.res (DSub.lift τ)` to `R_refl.res (DSub.comp DSub.shift τ)` on `CofSat τ φ1`
  have hRC_φ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      RC_line.res (DSub.lift τ) = R_refl.res (DSub.comp DSub.shift τ) := by
    intro m τ hτ
    have hLineτ : SemTyAt S lC
        ((C1'.dshift.tsubst2 yL1 q1).dsubst (DSub.lift τ))
        ((C2'.dshift.tsubst2 yL2 q2).dsubst (DSub.lift τ))
        (RC_line.res (DSub.lift τ)) := semTyAt_dsubst (DSub.lift τ) hC_line
    have hReflτ : SemTyAt S lC1
        ((C1'.tsubst2 a01' (Tm.reflId a01')).dsubst (DSub.comp DSub.shift τ))
        ((C1'.tsubst2 a01' (Tm.reflId a01')).dsubst (DSub.comp DSub.shift τ))
        (R_refl.res (DSub.comp DSub.shift τ)) := semTyAt_dsubst (DSub.comp DSub.shift τ) hR_refl
    have hΦτ := faceSat_mono (DSub.comp DSub.shift τ) hΦ
    have hΓ1τ := ctxRel_refl_left (ctxRel_res (DSub.comp DSub.shift τ) hΓ)
    have hRA1τ : SemTyAt S lA1
        ((A1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
        ((A1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
        (RA'.res (DSub.comp DSub.shift τ)) := by
      have h0 := semTyAt_dsubst (DSub.comp DSub.shift τ) hRA1
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
    have hyφ : (RA'.res (DSub.comp DSub.shift τ)).rel DSub.id
        (yL1.dsubst (DSub.lift τ)) ((a0_1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1)) := by
      have hφs : CofSat (DSub.lift τ) φ_i1 := Or.inl (by rw [Cof.dshift, cofSat_dsubst, DSub.shift_lift]; exact cofSat_mono DSub.shift τ φ1 hτ)
      have h0 := h_on_φ_i A1' a01' p1 φ1 hconst1 (hAv'.refl_left ha012) (DSub.lift τ) .one hφs
      have hE : dsubExt (DSub.lift τ) .one = DSub.comp (DSub.lift τ) (DSub.single .one) := by
        funext i; refine Fin.cases rfl (fun j => ?_) i
        simp only [dsubExt, DSub.comp, DSub.single, DSub.lift, Fin.cases_succ, Dim.subst_var]
        rw [Dim.subst_comp, DSub.single_shift, Dim.subst_id]
      rw [hE, ← Tm.dsubst_comp, ← Tm.dsubst1, DSub.shift_lift] at h0
      have ha0_eq : a01'.dsubst (DSub.comp DSub.shift τ) =
          (a0_1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1) := by
        simp only [a01', Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
      rw [ha0_eq] at h0
      rw [CubPer.res_rel, DSub.id_comp]
      exact h0
    have hqφ : IdRel S (RA'.res (DSub.comp DSub.shift τ))
        ((a0_1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
        (yL1.dsubst (DSub.lift τ)) DSub.id
        (q1.dsubst (DSub.lift τ)) ((Tm.reflId a01').dsubst (DSub.comp DSub.shift τ)) := by
      have hAvτ := hAv'.res_valid (DSub.comp DSub.shift τ)
      have hEqP := idPer_eq hAvτ (hAvτ.refl_right hyφ) (hAvτ.sym hyφ)
      change (IdPer S (RA'.res (DSub.comp DSub.shift τ)) _ (yL1.dsubst (DSub.lift τ))).rel DSub.id _ _
      rw [← hEqP]
      have hφeq : ∀ {p : Nat} (η : DSub p (m + 1)), CofSat η (φ_i1.dsubst (DSub.lift τ)) ↔ CofSat η .ctop := fun η => by
        constructor
        · intro _; simp [CofSat]
        · intro _; rw [cofSat_dsubst]
          exact Or.inl (by
            rw [Cof.dshift, cofSat_dsubst, ← DSub.comp_assoc, DSub.shift_lift, DSub.comp_assoc]
            exact cofSat_mono (DSub.comp η DSub.shift) τ φ1 hτ)
      have ha0Eq : (a0_1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1) =
          a01'.dsubst (DSub.comp DSub.shift τ) := by
        simp only [a01', Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
      rw [ha0Eq]
      simp only [q1, Tm.dsubst, Cof.dsubst, Dim.subst_zero]
      refine .idIn hφeq ?_ ?_
      · refine ⟨fun {p} η s => ?_, ?_, ?_⟩
        · have hφη : CofSat (DSub.comp η (DSub.lift τ)) φ_i1 :=
            (cofSat_dsubst η (DSub.lift τ) φ_i1).mp ((hφeq η).mpr (by simp [CofSat]))
          have hC := h_on_φ_i A1' a01' p1 φ1 hconst1 (hAv'.refl_left ha012) (DSub.comp η (DSub.lift τ)) s hφη
          rw [← DSub.comp_assoc, DSub.shift_lift] at hC
          have hEq : ((h1.dsubst (DSub.lift (DSub.lift τ))).dsubst (DSub.lift η)).dsubst1 s =
              h1.dsubst (dsubExt (DSub.comp η (DSub.lift τ)) s) := by
            rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc, DSub.lift_comp,
              ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
          have hL := papp_plam_eq hAv' (ψ := DSub.comp η (DSub.comp DSub.shift τ))
            (t := (h1.dsubst (DSub.lift (DSub.lift τ))).dsubst (DSub.lift η)) (r := s)
            (by rw [hEq]; exact hAv'.refl_left hC)
          have hR' := papp_plam_eq hAv' (ψ := DSub.comp η (DSub.comp DSub.shift τ))
            (t := ((a01'.dsubst (DSub.comp DSub.shift τ)).dsubst η).dshift) (r := s)
            (by rw [Tm.dsubst1_dshift, Tm.dsubst_comp]; exact hAv'.refl_right hC)
          rw [hEq] at hL; rw [Tm.dsubst1_dshift, Tm.dsubst_comp] at hR'
          rw [CubPer.res_rel, CubPer.res_rel, dsubExt_shift, DSub.comp_id]
          simpa only [Tm.dsubst, Tm.dshift_dsubst, Tm.dsubst_comp, DSub.lift_comp, DSub.shift_lift, DSub.comp_assoc] using hAv'.trans hL (hAv'.trans hC (hAv'.sym hR'))
        · have hφ0 : CofSat (DSub.lift τ) φ_i1 := by
            have h := (cofSat_dsubst DSub.id (DSub.lift τ) φ_i1).mp ((hφeq DSub.id).mpr (by simp [CofSat]))
            rwa [DSub.id_comp] at h
          have hC := h_on_φ_i A1' a01' p1 φ1 hconst1 (hAv'.refl_left ha012) (DSub.lift τ) .zero hφ0
          rw [DSub.shift_lift] at hC
          have hEq : (h1.dsubst (DSub.lift (DSub.lift τ))).dsubst1 .zero = h1.dsubst (dsubExt (DSub.lift τ) .zero) := by
            rw [Tm.dsubst1, Tm.dsubst_comp, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
          have hL := papp_plam_eq hAv' (ψ := DSub.comp DSub.shift τ) (t := h1.dsubst (DSub.lift (DSub.lift τ))) (r := .zero)
            (by rw [hEq]; exact hAv'.refl_left hC)
          rw [hEq] at hL; rw [CubPer.res_rel, CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id]
          exact hAv'.trans hL hC
        · have hφ0 : CofSat (DSub.lift τ) φ_i1 := by
            have h := (cofSat_dsubst DSub.id (DSub.lift τ) φ_i1).mp ((hφeq DSub.id).mpr (by simp [CofSat]))
            rwa [DSub.id_comp] at h
          have hC := h_on_φ_i A1' a01' p1 φ1 hconst1 (hAv'.refl_left ha012) (DSub.lift τ) .one hφ0
          rw [DSub.shift_lift] at hC
          have hEq : (h1.dsubst (DSub.lift (DSub.lift τ))).dsubst1 .one = h1.dsubst (dsubExt (DSub.lift τ) .one) := by
            rw [Tm.dsubst1, Tm.dsubst_comp, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
          have hL := papp_plam_eq hAv' (ψ := DSub.comp DSub.shift τ) (t := h1.dsubst (DSub.lift (DSub.lift τ))) (r := .one)
            (by rw [hEq]; exact hAv'.refl_left hC)
          rw [hEq] at hL; rw [CubPer.res_rel, CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id]
          exact hAv'.trans hL hC
      · intro p η s hη
        have hφη : CofSat (DSub.comp η (DSub.lift τ)) φ_i1 := (cofSat_dsubst η (DSub.lift τ) φ_i1).mp hη
        have hC := h_on_φ_i A1' a01' p1 φ1 hconst1 (hAv'.refl_left ha012) (DSub.comp η (DSub.lift τ)) s hφη
        rw [← DSub.comp_assoc, DSub.shift_lift] at hC
        have hEq : ((h1.dsubst (DSub.lift (DSub.lift τ))).dsubst (DSub.lift η)).dsubst1 s =
            h1.dsubst (dsubExt (DSub.comp η (DSub.lift τ)) s) := by
          rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc, DSub.lift_comp,
            ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
        have hL := papp_plam_eq hAv' (ψ := DSub.comp η (DSub.comp DSub.shift τ))
          (t := (h1.dsubst (DSub.lift (DSub.lift τ))).dsubst (DSub.lift η)) (r := s)
          (by rw [hEq]; exact hAv'.refl_left hC)
        rw [hEq] at hL
        rw [CubPer.res_rel, DSub.comp_id, Tm.dsubst_comp]
        simpa only [Tm.dsubst] using hAv'.trans hL hC
    obtain ⟨Rφ, hRφ⟩ := hC1 hΦτ (ctxRel_idMotive_ext hΓ1τ hRA1τ
      (by simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id, a01', Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hAv'.res (DSub.comp DSub.shift τ) (hAv'.refl_left ha012))
      hyφ hqφ)
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRφ
    have hL_eq : ((C1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.lift2 (TSub.dsubst (DSub.comp DSub.shift τ) σ1))).tsubst2
        (yL1.dsubst (DSub.lift τ)) (q1.dsubst (DSub.lift τ)) =
        (C1'.dshift.tsubst2 yL1 q1).dsubst (DSub.lift τ) := by
      rw [Ty.tsubst2_dsubst]
      simp only [C1', Ty.dshift, Ty.dsubst_comp, Ty.tsubst_dsubst_comm, tsub_dsubst_comp_i,
        tsub_dsubst_lift2_i, DSub.shift_lift, DSub.comp_assoc]
    have hR_eq : ((C1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.lift2 (TSub.dsubst (DSub.comp DSub.shift τ) σ1))).tsubst2
        ((a0_1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
        ((Tm.reflId a01').dsubst (DSub.comp DSub.shift τ)) =
        (C1'.tsubst2 a01' (Tm.reflId a01')).dsubst (DSub.comp DSub.shift τ) := by
      rw [Ty.tsubst2_dsubst]
      simp only [C1', a01', Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, Ty.dsubst_comp,
        Tm.dsubst_comp, tsub_dsubst_lift2_i]
    rw [hL_eq, hR_eq] at hRφ
    have h1 := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lC1) hLineτ)
      (semTyAt_mono (Nat.le_max_right lC lC1) hRφ)
    have h2 := semTyAt_unique_right hRφ hReflτ
    exact h1.trans h2
  -- Step 5: Obtain `d1' ~ d2'` in `R_refl` and finish via `KanTy.com` on `C1'.dshift.tsubst2 yL1 q1`!
  have hd12 : R_refl.rel DSub.id d1' d2' := by
    obtain ⟨R_d, hR_d⟩ := hC1 hΦ (ctxRel_idMotive_ext hΓ
      (by
        obtain ⟨RA1g, hRA1g⟩ := hA1' hΦ hΓ
        have hEq := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lA1 lA) hRA1g)
          (semTyAt_mono (Nat.le_max_right lA1 lA) hRA)
        subst hEq; exact hRA1g)
      ((tmEqOk_refl_left ha0) hΦ hΓ (by
        obtain ⟨RA1g, hRA1g⟩ := hA1' hΦ hΓ
        have hEq := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lA1 lA) hRA1g)
          (semTyAt_mono (Nat.le_max_right lA1 lA) hRA)
        subst hEq; exact hRA1g))
      ((tmEqOk_refl_left ha0) hΦ hΓ (by
        obtain ⟨RA1g, hRA1g⟩ := hA1' hΦ hΓ
        have hEq := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lA1 lA) hRA1g)
          (semTyAt_mono (Nat.le_max_right lA1 lA) hRA)
        subst hEq; exact hRA1g))
      (reflId_ok hAv'
        ((tmEqOk_refl_left ha0) hΦ hΓ (by
          obtain ⟨RA1g, hRA1g⟩ := hA1' hΦ hΓ
          have hEq := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lA1 lA) hRA1g)
            (semTyAt_mono (Nat.le_max_right lA1 lA) hRA)
          subst hEq; exact hRA1g))
        (by rw [Tm.dsubst_id]; exact hAv'.refl_left ha012)
        (by rw [Tm.dsubst_id]; exact hAv'.refl_left ha012)))
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hR_d
    have hEqRd : R_d = R_refl := semTyAt_unique_left hR_d hR_refl
    subst hEqRd
    have hR_d' : SemTyAt S lC1
        (((C1.tsubst2 a0_1 (.reflId a0_1)).dsubst ρ).tsubst σ1)
        (((C1.tsubst2 a0_1 (.reflId a0_1)).dsubst ρ).tsubst σ2) R_d := by
      simpa only [Ty.tsubst2_dsubst, Ty.tsubst2_tsubst, Tm.reflId_dsubst, Tm.reflId_tsubst] using hR_d
    exact hd hΦ hΓ hR_d'
  have hReflV := semTyAt_valid hR_refl
  have hOut := KanTy.com hC_line (semTyAt_kanTy lC hC_line) .zero .one φ1 φ2 d1'.dshift d2'.dshift d1' d2'
    hφ
    (fun τ hτ => by
      rw [← CubPer.res_rel_id, hRC_φ τ hτ, CubPer.res_rel_id]
      have h0 := hReflV.res (DSub.comp DSub.shift τ) hd12
      simpa only [Tm.dshift, Tm.dsubst_comp, DSub.shift_lift, DSub.comp_id] using h0)
    (by rwa [← CubPer.res_rel_id, hRC_0])
    (fun τ hτ => by
      rw [← CubPer.res_rel, hRC_0]
      simpa only [Tm.dsubst1_dshift, DSub.comp_id] using hReflV.res τ (hReflV.refl_left hd12))
  rw [← CubPer.res_rel_id, hRC_1] at hOut
  exact hOut

private theorem idRec_dshift_dsubst_lift {m k d n : Nat}
    (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n)
    (ρ : DSub k d) (σ : TSub k 0 n) (τ : DSub m k) (t : Tm (k + 1) 0) :
    (Tm.idRec ((A.dsubst ρ).tsubst σ).dshift ((a0.dsubst ρ).tsubst σ).dshift
      ((C.dsubst ρ).tsubst (TSub.lift2 σ)).dshift ((dTerm.dsubst ρ).tsubst σ).dshift t).dsubst (DSub.lift τ) =
    Tm.idRec ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.dsubst (DSub.comp DSub.shift τ) σ))
      ((a0.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.dsubst (DSub.comp DSub.shift τ) σ))
      ((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.lift2 (TSub.dsubst (DSub.comp DSub.shift τ) σ)))
      ((dTerm.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.dsubst (DSub.comp DSub.shift τ) σ))
      (t.dsubst (DSub.lift τ)) := by
  simp only [Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, tsub_dsubst_comp_i, DSub.shift_lift,
    tsub_dsubst_lift2_i, DSub.comp_assoc]

private theorem idRec_dshift_dsubst1 {k : Nat}
    (A : Ty k 0) (a0 : Tm k 0) (C : Ty k 2) (dTerm : Tm k 0) (t : Tm (k + 1) 0) (r : Dim k) :
    (Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t).dsubst1 r =
    Tm.idRec A a0 C dTerm (t.dsubst1 r) := by
  simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
    DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id]

private theorem idRec_dsubst_eval {m k d n : Nat}
    (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n)
    (ρ : DSub k d) (σ : TSub k 0 n) (τ : DSub m k) (u : Tm k 0) :
    (Tm.idRec ((A.dsubst ρ).tsubst σ) ((a0.dsubst ρ).tsubst σ)
      ((C.dsubst ρ).tsubst (TSub.lift2 σ)) ((dTerm.dsubst ρ).tsubst σ) u).dsubst τ =
    Tm.idRec ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ))
      ((a0.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ))
      ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift2 (TSub.dsubst τ σ)))
      ((dTerm.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ))
      (u.dsubst τ) := by
  simp only [Tm.dsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
    Ty.dsubst_comp, Tm.dsubst_comp, tsub_dsubst_lift2_i]

private theorem idRec_fhcom_step_left {S : Sig} {k l : Nat}
    {A X : Ty k 0} {a0 x0 x1 : Tm k 0} {C : Ty k 2} {dTerm : Tm k 0}
    {r r' : Dim k} {φ : Cof k} {t : Tm (k + 1) 0} {a rhs : Tm k 0}
    {RC_line : CubPer (k + 1)}
    (hC_line : SemTyAt S l (C.dshift.tsubst2 x1.dshift (fhcomFill (.id A a0 x1) r φ t a))
      (C.dshift.tsubst2 x1.dshift (fhcomFill (.id A a0 x1) r φ t a)) RC_line)
    (hRed : RC_line.rel (DSub.single r') (idRecFhcomReduct A a0 x1 C dTerm r r' φ t a) rhs)
    (hCap : RC_line.rel (DSub.single r) (.idRec A a0 C dTerm a) (.idRec A a0 C dTerm a))
    (hTube : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RC_line.rel (DSub.lift τ)
        ((Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t).dsubst (DSub.lift τ))
        ((Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t).dsubst (DSub.lift τ)))
    (hCompat : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RC_line.rel (DSub.comp τ (DSub.single r))
        (((Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t).dsubst1 r).dsubst τ)
        ((Tm.idRec A a0 C dTerm a).dsubst τ)) :
    RC_line.rel (DSub.single r') (.idRec A a0 C dTerm (.fhcom (.id X x0 x1) r r' φ t a)) rhs := by
  have hRv := semTyAt_valid hC_line
  refine hRv.coh_exp_left hRed fun {m} τ => ?_
  by_cases hrrτ : r.subst τ = r'.subst τ
  · refine ⟨(Tm.idRec A a0 C dTerm a).dsubst τ,
      steps_idRec (Steps.single (.fhcom_id_refl _ _ _ _ _ _ _ _ hrrτ)), ?_⟩
    have hSub : DSub.comp τ (DSub.single r') = DSub.comp τ (DSub.single r) :=
      (dsub_comp_single_eq_i τ hrrτ).symm
    have hCapτ : RC_line.rel (DSub.comp τ (DSub.single r'))
        ((Tm.idRec A a0 C dTerm a).dsubst τ) ((Tm.idRec A a0 C dTerm a).dsubst τ) := by
      rw [hSub]; exact hRv.res τ hCap
    have hComRefl := com_refl_eq hRv
      (A := (C.dshift.tsubst2 x1.dshift (fhcomFill (.id A a0 x1) r φ t a)).dsubst (DSub.lift τ))
      (φ := φ.dsubst τ)
      (t := (Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t).dsubst (DSub.lift τ))
      (ψ := DSub.comp τ (DSub.single r')) hrrτ hCapτ
    simpa only [idRecFhcomReduct_dsubst, idRecFhcomReduct, Tm.dsubst, Ty.dsubst,
      Ty.tsubst2_dsubst, Ty.dshift_dsubst, fhcomFill_dsubst, Tm.dshift_dsubst] using hRv.sym hComRefl
  · by_cases hφτ : CofSat τ φ
    · have hTubeEq :
          ((Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ) =
          .idRec (A.dsubst τ) (a0.dsubst τ) (C.dsubst τ) (dTerm.dsubst τ) ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) := by
        have hSub1 : DSub.comp (DSub.single (r'.subst τ)) (DSub.comp (DSub.lift τ) DSub.shift) = τ := by
          rw [DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp, hSub1]
      refine ⟨((Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ), ?_, ?_⟩
      · rw [hTubeEq]
        exact steps_idRec (Steps.single (.fhcom_id_face _ _ _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_iff τ φ).mpr hφτ)))
      · have hTubeR' : RC_line.rel (DSub.comp τ (DSub.single r'))
            (((Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
            (((Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) := by
          have h0 := hRv.res (DSub.single (r'.subst τ)) (hTube τ hφτ)
          simpa only [Tm.dsubst1, dsub_single_comp_lift] using h0
        have hComFace := com_face_eq hRv
          (A := (C.dshift.tsubst2 x1.dshift (fhcomFill (.id A a0 x1) r φ t a)).dsubst (DSub.lift τ))
          (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
          (t := (Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t).dsubst (DSub.lift τ))
          (b := (Tm.idRec A a0 C dTerm a).dsubst τ)
          (ψ := DSub.comp τ (DSub.single r'))
          ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
          hTubeR'
          (fun {p} ρ hrrρ => by
            have hsatρ := cofSat_mono ρ τ φ hφτ
            have h0 := hCompat (DSub.comp ρ τ) hsatρ
            have hSub : DSub.comp ρ (DSub.comp τ (DSub.single r')) =
                DSub.comp (DSub.comp ρ τ) (DSub.single r) := by
              rw [DSub.comp_assoc]
              exact (dsub_comp_single_eq_i (DSub.comp ρ τ) (by simpa only [Dim.subst_comp] using hrrρ)).symm
            have hR : (((Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)).dsubst ρ =
                (((Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t).dsubst1 r).dsubst (DSub.comp ρ τ)) := by
              rw [Tm.dsubst1_dsubst, ← hrrρ, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp, ← Tm.dsubst1_dsubst]
            rw [hSub, Tm.dsubst_comp, hR]
            exact hRv.sym h0)
        simpa only [idRecFhcomReduct_dsubst, idRecFhcomReduct, Tm.dsubst, Ty.dsubst,
          Ty.tsubst2_dsubst, Ty.dshift_dsubst, fhcomFill_dsubst, Tm.dshift_dsubst] using hRv.sym hComFace
    · refine ⟨(idRecFhcomReduct A a0 x1 C dTerm r r' φ t a).dsubst τ, ?_,
        hRv.res τ (hRv.refl_left hRed)⟩
      rw [idRecFhcomReduct_dsubst]
      exact Steps.single (.idRec_fhcom _ _ _ _ _ _ _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_false_iff τ φ).mpr hφτ))

private theorem idRec_ind_ok {S : Sig} {dA lA m : Nat} {RA : CubPer dA} {x0 x1 : Tm dA 0}
    {ψ : DSub m dA} {u1 u2 : Tm m 0} (hAv : PerValid S RA) (hu : IdRel S RA x0 x1 ψ u1 u2) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
      {A1 A2 : Ty d n} {a0_1 a0_2 : Tm d n} {C1 C2 : Ty d (n + 2)} {d1 d2 : Tm d n},
      TyEqOk S Φ Γ A1 A2 →
      TmEqOk S Φ Γ a0_1 a0_2 A1 →
      TyEqOk S Φ (.snoc (.snoc Γ A1) (.id A1.tshift a0_1.tshift (.var 0))) C1 C2 →
      TmEqOk S Φ Γ d1 d2 (C1.tsubst2 a0_1 (.reflId a0_1)) →
      ∀ (ρ : DSub m d) (σ1 σ2 : TSub m 0 n) (y1 y2 : Tm m 0),
        FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
        SemTyAt S lA ((A1.dsubst ρ).tsubst σ1) ((A2.dsubst ρ).tsubst σ2) (RA.res ψ) →
        RA.rel ψ ((a0_1.dsubst ρ).tsubst σ1) (x0.dsubst ψ) →
        RA.rel ψ ((a0_2.dsubst ρ).tsubst σ2) (x0.dsubst ψ) →
        RA.rel ψ y1 (x1.dsubst ψ) →
        RA.rel ψ y2 (x1.dsubst ψ) →
        ∀ {lR : Nat} {R : CubPer m},
          SemTyAt S lR
            (((C1.dsubst ρ).tsubst (TSub.lift2 σ1)).tsubst2 y1 u1)
            (((C2.dsubst ρ).tsubst (TSub.lift2 σ2)).tsubst2 y2 u2) R →
          R.rel DSub.id
            (.idRec ((A1.dsubst ρ).tsubst σ1) ((a0_1.dsubst ρ).tsubst σ1)
              ((C1.dsubst ρ).tsubst (TSub.lift2 σ1)) ((d1.dsubst ρ).tsubst σ1) u1)
            (.idRec ((A2.dsubst ρ).tsubst σ2) ((a0_2.dsubst ρ).tsubst σ2)
              ((C2.dsubst ρ).tsubst (TSub.lift2 σ2)) ((d2.dsubst ρ).tsubst σ2) u2) := by
  refine IdRel.ind
    (fun {k} ψ u1 u2 =>
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {a0_1 a0_2 : Tm d n} {C1 C2 : Ty d (n + 2)} {d1 d2 : Tm d n},
        TyEqOk S Φ Γ A1 A2 →
        TmEqOk S Φ Γ a0_1 a0_2 A1 →
        TyEqOk S Φ (.snoc (.snoc Γ A1) (.id A1.tshift a0_1.tshift (.var 0))) C1 C2 →
        TmEqOk S Φ Γ d1 d2 (C1.tsubst2 a0_1 (.reflId a0_1)) →
        ∀ (ρ : DSub k d) (σ1 σ2 : TSub k 0 n) (y1 y2 : Tm k 0),
          FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
          SemTyAt S lA ((A1.dsubst ρ).tsubst σ1) ((A2.dsubst ρ).tsubst σ2) (RA.res ψ) →
          RA.rel ψ ((a0_1.dsubst ρ).tsubst σ1) (x0.dsubst ψ) →
          RA.rel ψ ((a0_2.dsubst ρ).tsubst σ2) (x0.dsubst ψ) →
          RA.rel ψ y1 (x1.dsubst ψ) →
          RA.rel ψ y2 (x1.dsubst ψ) →
          ∀ {lR : Nat} {R : CubPer k},
            SemTyAt S lR
              (((C1.dsubst ρ).tsubst (TSub.lift2 σ1)).tsubst2 y1 u1)
              (((C2.dsubst ρ).tsubst (TSub.lift2 σ2)).tsubst2 y2 u2) R →
            R.rel DSub.id
              (.idRec ((A1.dsubst ρ).tsubst σ1) ((a0_1.dsubst ρ).tsubst σ1)
                ((C1.dsubst ρ).tsubst (TSub.lift2 σ1)) ((d1.dsubst ρ).tsubst σ1) u1)
              (.idRec ((A2.dsubst ρ).tsubst σ2) ((a0_2.dsubst ρ).tsubst σ2)
                ((C2.dsubst ρ).tsubst (TSub.lift2 σ2)) ((d2.dsubst ρ).tsubst σ2) u2))
    ?_ ?_ ?_ ?_ ?_ hu
  · -- idIn
    intro k ψ φ1 φ2 p1 p2 hφ hp hconst
      d n Φ Γ A1 A2 a0_1 a0_2 C1 C2 d1 d2 hA ha0 ⟨lC, hC'⟩ hd ρ σ1 σ2 y1 y2 hΦ hΓ hRA ha01 ha02 hy1 hy2 lR R hR
    have hRed := idRec_idIn_ok hAv hA ha0 hC' hd hΦ hΓ hRA ha01 ha02 hy1 hy2 hφ hp hconst hR
    exact (semTyAt_valid hR).coh_exp_step_both hRed
      (fun τ => by
        rw [idRecIdInReduct_dsubst]
        exact Steps.single (.idRec_idIn _ _ _ _ _ _))
      (fun τ => by
        rw [idRecIdInReduct_dsubst]
        exact Steps.single (.idRec_idIn _ _ _ _ _ _))
  · -- fhcom
    intro k ψ X1 X2 z01 z11 z02 z12 r r' φ1 φ2 t1 t2 a1 a2 _ _ hz11 hz12 hφ ht ha iha hbd1 hbd2
      d n Φ Γ A1 A2 a0_1 a0_2 C1 C2 d1 d2 hA ha0 hC hd ρ σ1 σ2 y1 y2 hΦ hΓ hRA ha01 ha02 hy1 hy2 lR R hR
    let A1' : Ty k 0 := (A1.dsubst ρ).tsubst σ1
    let A2' : Ty k 0 := (A2.dsubst ρ).tsubst σ2
    let a01' : Tm k 0 := (a0_1.dsubst ρ).tsubst σ1
    let a02' : Tm k 0 := (a0_2.dsubst ρ).tsubst σ2
    let C1' : Ty k 2 := (C1.dsubst ρ).tsubst (TSub.lift2 σ1)
    let C2' : Ty k 2 := (C2.dsubst ρ).tsubst (TSub.lift2 σ2)
    let d1' : Tm k 0 := (d1.dsubst ρ).tsubst σ1
    let d2' : Tm k 0 := (d2.dsubst ρ).tsubst σ2
    let fill1 : Tm (k + 1) 0 := fhcomFill (.id A1' a01' z11) r φ1 t1 a1
    let fill2 : Tm (k + 1) 0 := fhcomFill (.id A2' a02' z12) r φ2 t2 a2
    have hFill : IdRel S RA x0 x1 (DSub.comp DSub.shift ψ) fill1 fill2 :=
      fhcomFill_id_ok hAv hz11 hz12 hφ (fun τ s hτ => (ht τ s hτ).1) ha (fun τ hτ => (hbd1 τ hτ).1)
    have hRA1_g : ∃ lA1, SemTyAt S lA1 ((A1.dsubst ρ).tsubst σ1) ((A1.dsubst ρ).tsubst σ2) (RA.res ψ) := by
      obtain ⟨lA1, hA1'⟩ := tyEqOk_refl_left hA
      obtain ⟨RA1, hRA1⟩ := hA1' hΦ hΓ
      have hEq := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lA1 lA) hRA1)
        (semTyAt_mono (Nat.le_max_right lA1 lA) hRA)
      subst RA1; exact ⟨lA1, hRA1⟩
    obtain ⟨lA1, hRA1_12⟩ := hRA1_g
    have ha0_11 : (RA.res ψ).rel DSub.id ((a0_1.dsubst ρ).tsubst σ1) ((a0_1.dsubst ρ).tsubst σ2) :=
      (tmEqOk_refl_left ha0) hΦ hΓ hRA1_12
    have hRAsh : SemTyAt S lA1 ((A1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
        ((A1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
        (RA.res (DSub.comp DSub.shift ψ)) := by
      have h0 := semTyAt_dsubst DSub.shift hRA1_12
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
    have hAvψ := hAv.res_valid ψ
    have hC2_conv : TyEqOk S Φ (.snoc (.snoc Γ A2) (.id A2.tshift a0_2.tshift (.var 0))) C2 C2 :=
      tyEqOk_idMotive_conv hA ha0 (tyEqOk_refl_right hC)
    have hd2_conv : TmEqOk S Φ Γ d2 d2 (C2.tsubst2 a0_2 (.reflId a0_2)) :=
      tmEqOk_conv (tmEqOk_refl_right hd) (tyEqOk_tsubst2_reflId hA ha0 hC)
    have ha02_conv : TmEqOk S Φ Γ a0_2 a0_2 A2 := tmEqOk_conv (tmEqOk_refl_right ha0) hA
    obtain ⟨lC, hC'⟩ := hC
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left ⟨lC, hC'⟩
    obtain ⟨lC2, hC2⟩ := hC2_conv
    have hΦsh := faceSat_mono DSub.shift hΦ
    have hΓsh := ctxRel_res DSub.shift hΓ
    have ha012_sh : (RA.res (DSub.comp DSub.shift ψ)).rel DSub.id
        ((a0_1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
        ((a0_1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2)) := by
      rw [CubPer.res_rel, DSub.id_comp]
      rw [CubPer.res_rel, DSub.id_comp] at ha0_11
      simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hAv.res DSub.shift ha0_11
    have hz12_sh : (RA.res (DSub.comp DSub.shift ψ)).rel DSub.id z11.dshift z12.dshift := by
      rw [CubPer.res_rel, DSub.id_comp]; exact hAv.res DSub.shift (hAv.trans hz11 (hAv.sym hz12))
    have hFill_per : IdRel S (RA.res (DSub.comp DSub.shift ψ))
        ((a0_1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1)) z11.dshift DSub.id fill1 fill2 := by
      have hEqP := idPer_eq (hAv.res_valid (DSub.comp DSub.shift ψ))
        (by rw [CubPer.res_rel, DSub.id_comp]; simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, Tm.dsubst_comp] using hAv.res DSub.shift ha01)
        (by rw [CubPer.res_rel, DSub.id_comp]; simpa only [Tm.dshift, Tm.dsubst_comp] using hAv.res DSub.shift hz11)
      change (IdPer S (RA.res (DSub.comp DSub.shift ψ)) _ z11.dshift).rel DSub.id fill1 fill2
      rw [hEqP, ← idPer_res, CubPer.res_rel, DSub.id_comp]
      exact hFill
    obtain ⟨RC_line, hC_line⟩ := hC' hΦsh (ctxRel_idMotive_ext hΓsh hRAsh ha012_sh hz12_sh hFill_per)
    have hLineEq : ∀ (C : Ty d (n + 2)) (σ : TSub k 0 n) (z u : Tm (k + 1) 0),
        (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons u (tsubCons z (TSub.dsubst DSub.shift σ))) =
        ((C.dsubst ρ).tsubst (TSub.lift2 σ)).dshift.tsubst2 z u := fun C σ z u => by
      rw [ty_tsubst_cons2, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, tsub_dsubst_lift2_i]
    rw [hLineEq C1 σ1 z11.dshift fill1, hLineEq C2 σ2 z12.dshift fill2] at hC_line
    have hRCv := semTyAt_valid hC_line
    have hRC_r' : RC_line.res (DSub.single r') = R := by
      have h0 := semTyAt_dsubst (DSub.single r') hC_line
      simp only [Ty.tsubst2_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
        Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id] at h0
      rw [← Tm.dsubst1, ← Tm.dsubst1, fhcomFill_id_dsubst1, fhcomFill_id_dsubst1] at h0
      have hFhRel : IdRel S (RA.res ψ) a01' z11 DSub.id
          (.fhcom (.id A1' a01' z11) r r' φ1 t1 a1) (.fhcom (.id X1 z01 z11) r r' φ1 t1 a1) := by
        have hEqP := idPer_eq hAvψ
          (by rw [CubPer.res_rel, DSub.id_comp]; exact ha01)
          (by rw [CubPer.res_rel, DSub.id_comp]; exact hz11)
        change (IdPer S (RA.res ψ) a01' z11).rel DSub.id _ _
        rw [hEqP, ← idPer_res, CubPer.res_rel, DSub.id_comp]
        exact fhcom_id_ok hAv hz11 hz11 (fun _ => Iff.rfl) (fun τ s hτ => (ht τ s hτ).1.refl_left)
          ha.refl_left (fun τ hτ => (hbd1 τ hτ).1)
      obtain ⟨Rr, hRr⟩ := hC1 hΦ (ctxRel_idMotive_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRA)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha01)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.trans hz11 (hAv.sym hy1)) hFhRel)
      rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRr
      have h1 := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lC1) h0)
        (semTyAt_mono (Nat.le_max_right lC lC1) hRr)
      have h2 := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) (semTyAt_refl_right hRr))
        (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
      exact h1.trans h2
    -- Tube congruence via IH
    have hTube12 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ1 →
        RC_line.rel (DSub.lift τ)
          ((Tm.idRec A1'.dshift a01'.dshift C1'.dshift d1'.dshift t1).dsubst (DSub.lift τ))
          ((Tm.idRec A2'.dshift a02'.dshift C2'.dshift d2'.dshift t2).dsubst (DSub.lift τ)) := by
      intro p τ hτ
      have hθ_raw := ht (DSub.comp DSub.shift τ) (.var 0) (cofSat_mono DSub.shift τ φ1 hτ)
      have hθ : IdRel S RA x0 x1 (DSub.comp (DSub.comp DSub.shift τ) ψ)
          (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) := by
        simpa only [dsubExt_shift_var0_i] using hθ_raw.1
      have hLineτ : SemTyAt S lC
          ((C1'.dshift.dsubst (DSub.lift τ)).tsubst2 (z11.dshift.dsubst (DSub.lift τ)) (fill1.dsubst (DSub.lift τ)))
          ((C2'.dshift.dsubst (DSub.lift τ)).tsubst2 (z12.dshift.dsubst (DSub.lift τ)) (fill2.dsubst (DSub.lift τ)))
          (RC_line.res (DSub.lift τ)) := by
        simpa only [Ty.tsubst2_dsubst] using semTyAt_dsubst (DSub.lift τ) hC_line
      have hFill1_t1 : IdRel S RA x0 x1 (DSub.comp DSub.shift (DSub.comp τ ψ))
          (fill1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) :=
        fhcomFill_id_face hAv τ hτ (by rw [DSub.comp_assoc]; exact hθ.refl_left) (fun σ hσ => (hbd1 σ hσ).1)
      have hFill2_t2 : IdRel S RA x0 x1 (DSub.comp DSub.shift (DSub.comp τ ψ))
          (fill2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) :=
        fhcomFill_id_face hAv τ ((hφ τ).mp hτ) (by rw [DSub.comp_assoc]; exact hθ.refl_right)
          (fun σ hσ => (hbd2 σ ((hφ σ).mpr hσ)).1)
      have hΦt := faceSat_mono (DSub.comp DSub.shift τ) hΦ
      have hΓt := ctxRel_res (DSub.comp DSub.shift τ) hΓ
      have hRAt : SemTyAt S lA
          ((A1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
          ((A2.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
          (RA.res (DSub.comp (DSub.comp DSub.shift τ) ψ)) := by
        have h0 := semTyAt_dsubst (DSub.comp DSub.shift τ) hRA
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
      have hC_eq : ∀ (C : Ty d (n + 2)) (σ : TSub k 0 n),
          ((C.dsubst ρ).tsubst (TSub.lift2 σ)).dshift.dsubst (DSub.lift τ) =
          (C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift2 (TSub.dsubst (DSub.comp DSub.shift τ) σ)) := fun C σ => by
        rw [Ty.dshift, Ty.tsubst_dsubst_comm, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, Ty.dsubst_comp,
          tsub_dsubst_comp_i, DSub.shift_lift, tsub_dsubst_lift2_i]
      rw [hC_eq C1 σ1, hC_eq C2 σ2] at hLineτ
      have hz1t : RA.rel (DSub.comp (DSub.comp DSub.shift τ) ψ) (z11.dshift.dsubst (DSub.lift τ))
          (x1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ψ)) := by
        simpa only [Tm.dshift, Tm.dsubst_comp, DSub.shift_lift] using hAv.res (DSub.comp DSub.shift τ) hz11
      have hz2t : RA.rel (DSub.comp (DSub.comp DSub.shift τ) ψ) (z12.dshift.dsubst (DSub.lift τ))
          (x1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ψ)) := by
        simpa only [Tm.dshift, Tm.dsubst_comp, DSub.shift_lift] using hAv.res (DSub.comp DSub.shift τ) hz12
      have ha01t : RA.rel (DSub.comp (DSub.comp DSub.shift τ) ψ)
          ((a0_1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
          (x0.dsubst (DSub.comp (DSub.comp DSub.shift τ) ψ)) := by
        simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hAv.res (DSub.comp DSub.shift τ) ha01
      have ha02t : RA.rel (DSub.comp (DSub.comp DSub.shift τ) ψ)
          ((a0_2.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
          (x0.dsubst (DSub.comp (DSub.comp DSub.shift τ) ψ)) := by
        simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hAv.res (DSub.comp DSub.shift τ) ha02
      have hAvt := hAv.res_valid (DSub.comp (DSub.comp DSub.shift τ) ψ)
      obtain ⟨Rt1, hRt1⟩ := hC1 hΦt (ctxRel_idMotive_ext (ctxRel_refl_left hΓt) (semTyAt_refl_left hRAt)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha01t)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hz1t)
        (by
          have hEqP := idPer_eq hAvt (by rw [CubPer.res_rel, DSub.id_comp]; exact ha01t)
            (by rw [CubPer.res_rel, DSub.id_comp]; exact hz1t)
          change (IdPer S _ _ _).rel DSub.id _ _
          rw [hEqP, ← idPer_res, CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill1_t1))
      rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRt1
      have hEq1 : Rt1 = RC_line.res (DSub.lift τ) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRt1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLineτ)
      subst hEq1
      obtain ⟨Rt2, hRt2⟩ := hC2 hΦt (ctxRel_idMotive_ext (ctxRel_refl_right hΓt) (semTyAt_refl_right hRAt)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha02t)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hz2t)
        (by
          have hEqP := idPer_eq hAvt (by rw [CubPer.res_rel, DSub.id_comp]; exact ha02t)
            (by rw [CubPer.res_rel, DSub.id_comp]; exact hz2t)
          change (IdPer S _ _ _).rel DSub.id _ _
          rw [hEqP, ← idPer_res, CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill2_t2))
      rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRt2
      have hEq2 : Rt2 = RC_line.res (DSub.lift τ) :=
        semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lC2 lC) (semTyAt_sym hRt2))
          (semTyAt_mono (Nat.le_max_right lC2 lC) (semTyAt_sym hLineτ))
      subst hEq2
      let lmC := max lC (max lC1 lC2)
      have hT12Ty : SemTyAt S lmC
          (((C1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift2 (TSub.dsubst (DSub.comp DSub.shift τ) σ1))).tsubst2
            (z11.dshift.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)))
          (((C2.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift2 (TSub.dsubst (DSub.comp DSub.shift τ) σ2))).tsubst2
            (z12.dshift.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
          (RC_line.res (DSub.lift τ)) :=
        semTyAt_trans (semTyAt_mono (Nat.le_trans (Nat.le_max_left lC1 lC2) (Nat.le_max_right lC _)) (semTyAt_sym hRt1))
          (semTyAt_trans (semTyAt_mono (Nat.le_max_left lC _) hLineτ)
            (semTyAt_mono (Nat.le_trans (Nat.le_max_right lC1 lC2) (Nat.le_max_right lC _)) hRt2))
      have hCall := hθ_raw.2 hA ha0 ⟨lC, hC'⟩ hd
        (DSub.comp (DSub.comp DSub.shift τ) ρ)
        (TSub.dsubst (DSub.comp DSub.shift τ) σ1) (TSub.dsubst (DSub.comp DSub.shift τ) σ2)
        (z11.dshift.dsubst (DSub.lift τ)) (z12.dshift.dsubst (DSub.lift τ))
        hΦt hΓt hRAt ha01t ha02t hz1t hz2t (by simpa only [dsubExt_shift_var0_i] using hT12Ty)
      rw [CubPer.res_rel_id] at hCall
      simpa only [dsubExt_shift_var0_i, A1', A2', a01', a02', C1', C2', d1', d2', idRec_dshift_dsubst_lift] using hCall
    -- Cap congruence via IH
    have hCap12 : RC_line.rel (DSub.single r) (.idRec A1' a01' C1' d1' a1) (.idRec A2' a02' C2' d2' a2) := by
      have hLine_r : SemTyAt S lC (C1'.tsubst2 z11 (fill1.dsubst1 r)) (C2'.tsubst2 z12 (fill2.dsubst1 r))
          (RC_line.res (DSub.single r)) := by
        simpa only [Ty.tsubst2_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
          Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id] using semTyAt_dsubst (DSub.single r) hC_line
      obtain ⟨Ra1, hRa1⟩ := hC1 hΦ (ctxRel_idMotive_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRA)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha01)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hz11)
        (by
          have hEqP := idPer_eq hAvψ (by rw [CubPer.res_rel, DSub.id_comp]; exact ha01)
            (by rw [CubPer.res_rel, DSub.id_comp]; exact hz11)
          change (IdPer S _ _ _).rel DSub.id _ _
          rw [hEqP, ← idPer_res, CubPer.res_rel, DSub.id_comp]
          exact fhcomFill_id_at_r (A := A1') (x0 := a01') (x1 := z11) (r := r) (φ := φ1) (t := t1) hAv ha.refl_left))
      rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRa1
      have hEq1 : Ra1 = RC_line.res (DSub.single r) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRa1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLine_r)
      subst hEq1
      obtain ⟨Ra2, hRa2⟩ := hC2 hΦ (ctxRel_idMotive_ext (ctxRel_refl_right hΓ) (semTyAt_refl_right hRA)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha02)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hz12)
        (by
          have hEqP := idPer_eq hAvψ (by rw [CubPer.res_rel, DSub.id_comp]; exact ha02)
            (by rw [CubPer.res_rel, DSub.id_comp]; exact hz12)
          change (IdPer S _ _ _).rel DSub.id _ _
          rw [hEqP, ← idPer_res, CubPer.res_rel, DSub.id_comp]
          exact fhcomFill_id_at_r (A := A2') (x0 := a02') (x1 := z12) (r := r) (φ := φ2) (t := t2) hAv ha.refl_right))
      rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRa2
      have hEq2 : Ra2 = RC_line.res (DSub.single r) :=
        semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lC2 lC) (semTyAt_sym hRa2))
          (semTyAt_mono (Nat.le_max_right lC2 lC) (semTyAt_sym hLine_r))
      subst hEq2
      let lmC := max lC (max lC1 lC2)
      have hCa : SemTyAt S lmC (C1'.tsubst2 z11 a1) (C2'.tsubst2 z12 a2) (RC_line.res (DSub.single r)) :=
        semTyAt_trans (semTyAt_mono (Nat.le_trans (Nat.le_max_left lC1 lC2) (Nat.le_max_right lC _)) (semTyAt_sym hRa1))
          (semTyAt_trans (semTyAt_mono (Nat.le_max_left lC _) hLine_r)
            (semTyAt_mono (Nat.le_trans (Nat.le_max_right lC1 lC2) (Nat.le_max_right lC _)) hRa2))
      have hCall := iha hA ha0 ⟨lC, hC'⟩ hd ρ σ1 σ2 z11 z12 hΦ hΓ hRA ha01 ha02 hz11 hz12 hCa
      simpa only [CubPer.res_rel_id] using hCall
    -- Boundary compatibility side 1 & side 2
    have hCompat1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ1 →
        RC_line.rel (DSub.comp τ (DSub.single r))
          (((Tm.idRec A1'.dshift a01'.dshift C1'.dshift d1'.dshift t1).dsubst1 r).dsubst τ)
          ((Tm.idRec A1' a01' C1' d1' a1).dsubst τ) := by
      intro p τ hτ
      have hLine_rτ : SemTyAt S lC
          ((C1'.dsubst τ).tsubst2 (z11.dsubst τ) ((fill1.dsubst1 r).dsubst τ))
          ((C1'.dsubst τ).tsubst2 (z11.dsubst τ) ((fill1.dsubst1 r).dsubst τ))
          (RC_line.res (DSub.comp τ (DSub.single r))) := by
        have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single r)) (semTyAt_refl_left hC_line)
        simpa only [Ty.tsubst2_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
          DSub.single_shift, DSub.comp_id, Tm.dshift, Tm.dsubst1, Tm.dsubst_comp] using h0
      have hC1_eq : C1'.dsubst τ = (C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift2 (TSub.dsubst τ σ1)) := by
        simp only [C1', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, tsub_dsubst_lift2_i]
      rw [hC1_eq] at hLine_rτ
      have hΦτ := faceSat_mono τ hΦ
      have hΓ1τ := ctxRel_refl_left (ctxRel_res τ hΓ)
      have hRA1τ : SemTyAt S lA ((A1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          ((A1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (RA.res (DSub.comp τ ψ)) := by
        have h0 := semTyAt_dsubst τ (semTyAt_refl_left hRA)
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
      have ha01τ : RA.rel (DSub.comp τ ψ) ((a0_1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          (x0.dsubst (DSub.comp τ ψ)) := by
        simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hAv.res τ ha01
      have hz11τ : RA.rel (DSub.comp τ ψ) (z11.dsubst τ) (x1.dsubst (DSub.comp τ ψ)) := by
        simpa only [Tm.dsubst_comp] using hAv.res τ hz11
      have hAvτ := hAv.res_valid (DSub.comp τ ψ)
      have hEqP := idPer_eq hAvτ (by rw [CubPer.res_rel, DSub.id_comp]; exact ha01τ)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hz11τ)
      obtain ⟨Ra1, hRa1⟩ := hC1 hΦτ (ctxRel_idMotive_ext hΓ1τ hRA1τ
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha01τ)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hz11τ)
        (by
          change (IdPer S _ _ _).rel DSub.id _ _
          rw [hEqP, ← idPer_res, CubPer.res_rel, DSub.id_comp]
          exact (fhcomFill_id_at_r (A := A1') (x0 := a01') (x1 := z11) (r := r) (φ := φ1) (t := t1) hAv ha.refl_left).res hAv τ))
      rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRa1
      have hEq1 : Ra1 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRa1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLine_rτ)
      subst hEq1
      obtain ⟨Rta1, hRta1⟩ := hC1 hΦτ (ctxRel_idMotive_ext hΓ1τ hRA1τ
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha01τ)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hz11τ)
        (by
          change (IdPer S _ _ _).rel DSub.id _ _
          rw [hEqP, ← idPer_res, CubPer.res_rel, DSub.id_comp]; exact (hbd1 τ hτ).1))
      rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRta1
      have hEq2 : Rta1 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_right hRta1 (semTyAt_refl_right hRa1)
      subst hEq2
      have hCall := (hbd1 τ hτ).2 (tyEqOk_refl_left hA) (tmEqOk_refl_left ha0)
        (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hd)
        (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) (z11.dsubst τ) (z11.dsubst τ)
        hΦτ hΓ1τ hRA1τ ha01τ ha01τ hz11τ hz11τ hRta1
      rw [CubPer.res_rel_id] at hCall
      simpa only [idRec_dshift_dsubst1, A1', a01', C1', d1', idRec_dsubst_eval] using hCall
    have hCompat2 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ2 →
        RC_line.rel (DSub.comp τ (DSub.single r))
          (((Tm.idRec A2'.dshift a02'.dshift C2'.dshift d2'.dshift t2).dsubst1 r).dsubst τ)
          ((Tm.idRec A2' a02' C2' d2' a2).dsubst τ) := by
      intro p τ hτ2
      have hτ := (hφ τ).mpr hτ2
      have hLine_rτ : SemTyAt S lC
          ((C2'.dsubst τ).tsubst2 (z12.dsubst τ) ((fill2.dsubst1 r).dsubst τ))
          ((C2'.dsubst τ).tsubst2 (z12.dsubst τ) ((fill2.dsubst1 r).dsubst τ))
          (RC_line.res (DSub.comp τ (DSub.single r))) := by
        have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single r)) (semTyAt_refl_right hC_line)
        simpa only [Ty.tsubst2_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
          DSub.single_shift, DSub.comp_id, Tm.dshift, Tm.dsubst1, Tm.dsubst_comp] using h0
      have hC2_eq : C2'.dsubst τ = (C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift2 (TSub.dsubst τ σ2)) := by
        simp only [C2', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, tsub_dsubst_lift2_i]
      rw [hC2_eq] at hLine_rτ
      have hΦτ := faceSat_mono τ hΦ
      have hΓ2τ := ctxRel_refl_right (ctxRel_res τ hΓ)
      have hRA2τ : SemTyAt S lA ((A2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
          ((A2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res (DSub.comp τ ψ)) := by
        have h0 := semTyAt_dsubst τ (semTyAt_refl_right hRA)
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
      have ha02τ : RA.rel (DSub.comp τ ψ) ((a0_2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
          (x0.dsubst (DSub.comp τ ψ)) := by
        simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hAv.res τ ha02
      have hz12τ : RA.rel (DSub.comp τ ψ) (z12.dsubst τ) (x1.dsubst (DSub.comp τ ψ)) := by
        simpa only [Tm.dsubst_comp] using hAv.res τ hz12
      have hAvτ := hAv.res_valid (DSub.comp τ ψ)
      have hEqP := idPer_eq hAvτ (by rw [CubPer.res_rel, DSub.id_comp]; exact ha02τ)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hz12τ)
      obtain ⟨Ra2, hRa2⟩ := hC2 hΦτ (ctxRel_idMotive_ext hΓ2τ hRA2τ
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha02τ)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hz12τ)
        (by
          change (IdPer S _ _ _).rel DSub.id _ _
          rw [hEqP, ← idPer_res, CubPer.res_rel, DSub.id_comp]
          exact (fhcomFill_id_at_r (A := A2') (x0 := a02') (x1 := z12) (r := r) (φ := φ2) (t := t2) hAv ha.refl_right).res hAv τ))
      rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRa2
      have hEq1 : Ra2 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lC) hRa2)
          (semTyAt_mono (Nat.le_max_right lC2 lC) hLine_rτ)
      subst hEq1
      obtain ⟨Rta2, hRta2⟩ := hC2 hΦτ (ctxRel_idMotive_ext hΓ2τ hRA2τ
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha02τ)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hz12τ)
        (by
          change (IdPer S _ _ _).rel DSub.id _ _
          rw [hEqP, ← idPer_res, CubPer.res_rel, DSub.id_comp]; exact (hbd2 τ hτ).1))
      rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRta2
      have hEq2 : Rta2 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_right hRta2 (semTyAt_refl_right hRa2)
      subst hEq2
      have hCall := (hbd2 τ hτ).2 (tyEqOk_refl_right hA) ha02_conv
        ⟨lC2, hC2⟩ hd2_conv
        (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) (z12.dsubst τ) (z12.dsubst τ)
        hΦτ hΓ2τ hRA2τ ha02τ ha02τ hz12τ hz12τ hRta2
      rw [CubPer.res_rel_id] at hCall
      simpa only [idRec_dshift_dsubst1, A2', a02', C2', d2', idRec_dsubst_eval] using hCall
    have hRed12 : RC_line.rel (DSub.single r')
        (idRecFhcomReduct A1' a01' z11 C1' d1' r r' φ1 t1 a1)
        (idRecFhcomReduct A2' a02' z12 C2' d2' r r' φ2 t2 a2) :=
      KanTy.com hC_line (semTyAt_kanTy lC hC_line) r r' φ1 φ2 _ _ _ _ hφ hTube12 hCap12 hCompat1
    have hLeft := idRec_fhcom_step_left (X := X1) (x0 := z01) (semTyAt_refl_left hC_line) hRed12
      (hRCv.refl_left hCap12) (fun τ hτ => hRCv.refl_left (hTube12 τ hτ)) hCompat1
    have hRight := idRec_fhcom_step_left (X := X2) (x0 := z02) (semTyAt_refl_right hC_line) (hRCv.refl_right hRed12)
      (hRCv.refl_right hCap12) (fun τ hτ => hRCv.refl_right (hTube12 τ ((hφ τ).mpr hτ))) hCompat2
    have hFin := hRCv.trans hLeft (hRCv.sym hRight)
    rw [← CubPer.res_rel_id, hRC_r'] at hFin
    exact hFin
  · -- coh_exp
    intro k ψ v1 v2 v1' v2' hv' ih' hexp
      d n Φ Γ A1 A2 a0_1 a0_2 C1 C2 d1 d2 hA ha0 hC hd ρ σ1 σ2 y1 y2 hΦ hΓ hRA ha01 ha02 hy1 hy2 lR R hR
    have hRv := semTyAt_valid hR
    have hAvψ := hAv.res_valid ψ
    have hC2_conv : TyEqOk S Φ (.snoc (.snoc Γ A2) (.id A2.tshift a0_2.tshift (.var 0))) C2 C2 :=
      tyEqOk_idMotive_conv hA ha0 (tyEqOk_refl_right hC)
    have hd2_conv : TmEqOk S Φ Γ d2 d2 (C2.tsubst2 a0_2 (.reflId a0_2)) :=
      tmEqOk_conv (tmEqOk_refl_right hd) (tyEqOk_tsubst2_reflId hA ha0 hC)
    have ha02_conv : TmEqOk S Φ Γ a0_2 a0_2 A2 := tmEqOk_conv (tmEqOk_refl_right ha0) hA
    obtain ⟨lC, hC'⟩ := hC
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left ⟨lC, hC'⟩
    obtain ⟨lC2, hC2⟩ := hC2_conv
    have hv1_eq : IdRel S RA x0 x1 ψ v1 v1' :=
      IdRel.coh_exp hv'.refl_left fun τ => by
        obtain ⟨w1, _, hs1τ, _, hw1τ, _, _, _⟩ := hexp τ
        exact .mk hs1τ .refl hw1τ (hv'.res hAv τ).refl_left
    have hv2_eq : IdRel S RA x0 x1 ψ v2 v2' :=
      IdRel.coh_exp hv'.refl_right fun τ => by
        obtain ⟨_, w2, _, hs2τ, _, _, hw2τ, _⟩ := hexp τ
        exact .mk hs2τ .refl hw2τ (hv'.res hAv τ).refl_right
    have hEqP1 := idPer_eq hAvψ (by rw [CubPer.res_rel, DSub.id_comp]; exact ha01)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hy1)
    have hEqP2 := idPer_eq hAvψ (by rw [CubPer.res_rel, DSub.id_comp]; exact ha02)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hy2)
    obtain ⟨Rv1, hRv1⟩ := hC1 hΦ (ctxRel_idMotive_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRA)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha01)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hy1)
      (by change (IdPer S _ _ _).rel DSub.id _ _; rw [hEqP1, ← idPer_res, CubPer.res_rel, DSub.id_comp]; exact hv1_eq))
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRv1
    have hEq1 : Rv1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hRv1)
      (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
    subst Rv1
    obtain ⟨Rv2, hRv2⟩ := hC2 hΦ (ctxRel_idMotive_ext (ctxRel_refl_right hΓ) (semTyAt_refl_right hRA)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha02)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hy2)
      (by change (IdPer S _ _ _).rel DSub.id _ _; rw [hEqP2, ← idPer_res, CubPer.res_rel, DSub.id_comp]; exact hv2_eq))
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRv2
    have hEq2 : Rv2 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lR) hRv2)
      (semTyAt_mono (Nat.le_max_right lC2 lR) (semTyAt_refl_right hR))
    subst Rv2
    let lmR := max lR (max lC1 lC2)
    have hR' : SemTyAt S lmR
        (((C1.dsubst ρ).tsubst (TSub.lift2 σ1)).tsubst2 y1 v1')
        (((C2.dsubst ρ).tsubst (TSub.lift2 σ2)).tsubst2 y2 v2') R :=
      semTyAt_trans (semTyAt_mono (Nat.le_trans (Nat.le_max_left lC1 lC2) (Nat.le_max_right lR _)) (semTyAt_sym hRv1))
        (semTyAt_trans (semTyAt_mono (Nat.le_max_left lR _) hR)
          (semTyAt_mono (Nat.le_trans (Nat.le_max_right lC1 lC2) (Nat.le_max_right lR _)) hRv2))
    have hTarget := ih' hA ha0 ⟨lC, hC'⟩ hd ρ σ1 σ2 y1 y2 hΦ hΓ hRA ha01 ha02 hy1 hy2 hR'
    refine hRv.coh_exp hTarget fun {p} τ => ?_
    obtain ⟨w1, w2, hs1, hs2, hw1, ihw1, hw2, ihw2⟩ := hexp τ
    have hΦτ := faceSat_mono τ hΦ
    have hΓ1τ := ctxRel_refl_left (ctxRel_res τ hΓ)
    have hΓ2τ := ctxRel_refl_right (ctxRel_res τ hΓ)
    have hRA1τ : SemTyAt S lA ((A1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((A1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (RA.res (DSub.comp τ ψ)) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_left hRA)
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
    have hRA2τ : SemTyAt S lA ((A2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        ((A2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res (DSub.comp τ ψ)) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_right hRA)
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using h0
    have ha01τ : RA.rel (DSub.comp τ ψ) ((a0_1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (x0.dsubst (DSub.comp τ ψ)) := by simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hAv.res τ ha01
    have ha02τ : RA.rel (DSub.comp τ ψ) ((a0_2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        (x0.dsubst (DSub.comp τ ψ)) := by simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hAv.res τ ha02
    have hy1τ : RA.rel (DSub.comp τ ψ) (y1.dsubst τ) (x1.dsubst (DSub.comp τ ψ)) := by
      simpa only [Tm.dsubst_comp] using hAv.res τ hy1
    have hy2τ : RA.rel (DSub.comp τ ψ) (y2.dsubst τ) (x1.dsubst (DSub.comp τ ψ)) := by
      simpa only [Tm.dsubst_comp] using hAv.res τ hy2
    have hAvτ := hAv.res_valid (DSub.comp τ ψ)
    have hEqP1τ := idPer_eq hAvτ (by rw [CubPer.res_rel, DSub.id_comp]; exact ha01τ)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hy1τ)
    have hEqP2τ := idPer_eq hAvτ (by rw [CubPer.res_rel, DSub.id_comp]; exact ha02τ)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hy2τ)
    obtain ⟨Rw1, hRw1⟩ := hC1 hΦτ (ctxRel_idMotive_ext hΓ1τ hRA1τ
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha01τ)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hy1τ)
      (by change (IdPer S _ _ _).rel DSub.id _ _; rw [hEqP1τ, ← idPer_res, CubPer.res_rel, DSub.id_comp]; exact hw1))
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRw1
    have hR1'τ : SemTyAt S lmR
        (((C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift2 (TSub.dsubst τ σ1))).tsubst2 (y1.dsubst τ) (v1'.dsubst τ))
        (((C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift2 (TSub.dsubst τ σ1))).tsubst2 (y1.dsubst τ) (v1'.dsubst τ))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_left hR')
      rw [Ty.tsubst2_dsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, tsub_dsubst_lift2_i] at h0
      exact h0
    have hEqw1 : Rw1 = R.res τ := semTyAt_unique_right (semTyAt_mono (Nat.le_max_left lC1 lmR) hRw1)
      (semTyAt_mono (Nat.le_max_right lC1 lmR) hR1'τ)
    subst hEqw1
    obtain ⟨Rw2, hRw2⟩ := hC2 hΦτ (ctxRel_idMotive_ext hΓ2τ hRA2τ
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha02τ)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hy2τ)
      (by change (IdPer S _ _ _).rel DSub.id _ _; rw [hEqP2τ, ← idPer_res, CubPer.res_rel, DSub.id_comp]; exact hw2))
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRw2
    have hR2'τ : SemTyAt S lmR
        (((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift2 (TSub.dsubst τ σ2))).tsubst2 (y2.dsubst τ) (v2'.dsubst τ))
        (((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift2 (TSub.dsubst τ σ2))).tsubst2 (y2.dsubst τ) (v2'.dsubst τ))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_right hR')
      rw [Ty.tsubst2_dsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, tsub_dsubst_lift2_i] at h0
      exact h0
    have hEqw2 : Rw2 = R.res τ := semTyAt_unique_right (semTyAt_mono (Nat.le_max_left lC2 lmR) hRw2)
      (semTyAt_mono (Nat.le_max_right lC2 lmR) hR2'τ)
    subst hEqw2
    have h1 := ihw1 (tyEqOk_refl_left hA) (tmEqOk_refl_left ha0) (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hd)
      (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) (y1.dsubst τ) (y1.dsubst τ)
      hΦτ hΓ1τ hRA1τ ha01τ ha01τ hy1τ hy1τ hRw1
    have h2 := ihw2 (tyEqOk_refl_right hA) ha02_conv ⟨lC2, hC2⟩ hd2_conv
      (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) (y2.dsubst τ) (y2.dsubst τ)
      hΦτ hΓ2τ hRA2τ ha02τ ha02τ hy2τ hy2τ hRw2
    rw [CubPer.res_rel_id] at h1 h2
    refine ⟨.idRec ((A1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((a0_1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift2 (TSub.dsubst τ σ1)))
        ((d1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) w1,
      .idRec ((A2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        ((a0_2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        ((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift2 (TSub.dsubst τ σ2)))
        ((d2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) w2,
      ?_, ?_, ?_, ?_⟩
    · rw [idRec_dsubst_eval]; exact steps_idRec hs1
    · rw [idRec_dsubst_eval]; exact steps_idRec hs2
    · simpa only [idRec_dsubst_eval, DSub.comp_id] using h1
    · simpa only [idRec_dsubst_eval, DSub.comp_id] using h2
  · -- sym
    intro k ψ v1 v2 _ ih d n Φ Γ A1 A2 a0_1 a0_2 C1 C2 d1 d2 hA ha0 hC hd ρ σ1 σ2 y1 y2
      hΦ hΓ hRA ha01 ha02 hy1 hy2 lR R hR
    have h0 := ih (tyEqOk_sym hA) (tmEqOk_conv (tmEqOk_sym ha0) hA)
      (tyEqOk_idMotive_conv hA ha0 (tyEqOk_sym hC))
      (tmEqOk_conv (tmEqOk_sym hd) (tyEqOk_tsubst2_reflId hA ha0 hC))
      ρ σ2 σ1 y2 y1 hΦ (ctxRel_sym hΓ) (semTyAt_sym hRA) ha02 ha01 hy2 hy1 (semTyAt_sym hR)
    exact (semTyAt_valid hR).sym h0
  · -- trans
    intro k ψ v1 v2 v3 hv12 hv23 ih1 ih2 d n Φ Γ A1 A2 a0_1 a0_2 C1 C2 d1 d2 hA ha0 hC hd ρ σ1 σ2 y1 y2
      hΦ hΓ hRA ha01 ha02 hy1 hy2 lR R hR
    have hAvψ := hAv.res_valid ψ
    have hC2_conv : TyEqOk S Φ (.snoc (.snoc Γ A2) (.id A2.tshift a0_2.tshift (.var 0))) C2 C2 :=
      tyEqOk_idMotive_conv hA ha0 (tyEqOk_refl_right hC)
    have hd2_conv : TmEqOk S Φ Γ d2 d2 (C2.tsubst2 a0_2 (.reflId a0_2)) :=
      tmEqOk_conv (tmEqOk_refl_right hd) (tyEqOk_tsubst2_reflId hA ha0 hC)
    have ha02_conv : TmEqOk S Φ Γ a0_2 a0_2 A2 := tmEqOk_conv (tmEqOk_refl_right ha0) hA
    obtain ⟨lC, hC'⟩ := hC
    obtain ⟨lC2, hC2⟩ := hC2_conv
    have hEqP1 := idPer_eq hAvψ (by rw [CubPer.res_rel, DSub.id_comp]; exact ha01)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hy1)
    have hEqP2 := idPer_eq hAvψ (by rw [CubPer.res_rel, DSub.id_comp]; exact ha02)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hy2)
    obtain ⟨lA1, hA1'⟩ := tyEqOk_refl_left hA
    obtain ⟨RA1, hRA1⟩ := hA1' hΦ hΓ
    have hEqRA1 : RA1 = RA.res ψ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lA1 lA) hRA1)
      (semTyAt_mono (Nat.le_max_right lA1 lA) hRA)
    subst RA1
    have ha0_11 : (RA.res ψ).rel DSub.id ((a0_1.dsubst ρ).tsubst σ1) ((a0_1.dsubst ρ).tsubst σ2) :=
      (tmEqOk_refl_left ha0) hΦ hΓ hRA1
    obtain ⟨R12, hR12⟩ := hC' hΦ (ctxRel_idMotive_ext hΓ hRA1 ha0_11
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.trans hy1 (hAv.sym hy2))
      (by change (IdPer S _ _ _).rel DSub.id _ _; rw [hEqP1, ← idPer_res, CubPer.res_rel, DSub.id_comp]; exact hv12))
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hR12
    have hEq1 : R12 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) hR12)
      (semTyAt_mono (Nat.le_max_right lC lR) hR)
    subst R12
    obtain ⟨R23, hR23⟩ := hC2 hΦ (ctxRel_idMotive_ext (ctxRel_refl_right hΓ) (semTyAt_refl_right hRA)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left ha02)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.refl_left hy2)
      (by change (IdPer S _ _ _).rel DSub.id _ _; rw [hEqP2, ← idPer_res, CubPer.res_rel, DSub.id_comp]; exact hv23))
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hR23
    have hEq2 : R23 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lC) hR23)
      (semTyAt_mono (Nat.le_max_right lC2 lC) (semTyAt_refl_right hR12))
    subst R23
    exact (semTyAt_valid hR).trans
      (ih1 hA ha0 ⟨lC, hC'⟩ hd ρ σ1 σ2 y1 y2 hΦ hΓ hRA ha01 ha02 hy1 hy2 hR12)
      (ih2 (tyEqOk_refl_right hA) ha02_conv ⟨lC2, hC2⟩ hd2_conv ρ σ2 σ2 y2 y2 hΦ (ctxRel_refl_right hΓ)
        (semTyAt_refl_right hRA) ha02 ha02 hy2 hy2 hR23)

theorem tmEqOk_idRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {a0 a0' a1 : Tm d n} {C C' : Ty d (n + 2)} {dTerm dTerm' e e' : Tm d n}
    (hA : TyEqOk S Φ Γ A A')
    (ha0 : TmEqOk S Φ Γ a0 a0' A)
    (ha1 : TermOk S Φ Γ a1 A)
    (hC : TyEqOk S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C C')
    (hd : TmEqOk S Φ Γ dTerm dTerm' (C.tsubst2 a0 (.reflId a0)))
    (he : TmEqOk S Φ Γ e e' (.id A a0 a1)) :
    TmEqOk S Φ Γ (.idRec A a0 C dTerm e) (.idRec A' a0' C' dTerm' e') (C.tsubst2 a1 e) := by
  have hAA := tyEqOk_refl_left hA
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨lA1, hAA'⟩ := hAA
  obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  obtain ⟨RA1, hRA1⟩ := hAA' hΦ hΓ
  let lm := max lA lA1
  have hRAm := semTyAt_mono (Nat.le_max_left lA lA1) hRA
  have hRA1m := semTyAt_mono (Nat.le_max_right lA lA1) hRA1
  have hEqRA : RA1 = RA := semTyAt_unique_left hRA1m hRAm
  rw [hEqRA] at hRA1m
  have hAv := semTyAt_valid hRAm
  have ha0_12 := ha0 hΦ hΓ hRA1m
  have ha0_11 := (tmEqOk_refl_left ha0) hΦ hΓ hRA1m
  have ha1_11 := ha1 hΦ hΓ hRA1m
  have he12 : IdRel S RA ((a0.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ1) DSub.id
      ((e.dsubst ρ).tsubst σ1) ((e'.dsubst ρ).tsubst σ2) :=
    he hΦ hΓ (semTyAt_id hRA1m ha0_11 ha1_11)
  have hC12 : SemTyAt S lC
      (((C.dsubst ρ).tsubst (TSub.lift2 σ1)).tsubst2 ((a1.dsubst ρ).tsubst σ1) ((e.dsubst ρ).tsubst σ1))
      (((C'.dsubst ρ).tsubst (TSub.lift2 σ2)).tsubst2 ((a1.dsubst ρ).tsubst σ2) ((e'.dsubst ρ).tsubst σ2))
      R := by
    obtain ⟨Rc, hRc⟩ := hC' hΦ (ctxRel_idMotive_ext hΓ hRA1m ha0_11 ha1_11 he12)
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRc
    rw [Ty.tsubst2_dsubst, Ty.tsubst2_tsubst] at hR
    have hEq : Rc = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) hRc)
      (semTyAt_mono (Nat.le_max_right lC lR) hR)
    rwa [hEq] at hRc
  exact idRec_ind_ok hAv he12 ⟨lA, hA'⟩ ha0 ⟨lC, hC'⟩ hd ρ σ1 σ2
    ((a1.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ2) hΦ hΓ
    (by simpa only [CubPer.res_id] using hRAm)
    (by rw [Tm.dsubst_id]; exact hAv.refl_left ha0_12)
    (by rw [Tm.dsubst_id]; exact hAv.sym ha0_12)
    (by rw [Tm.dsubst_id]; exact hAv.refl_left ha1_11)
    (by rw [Tm.dsubst_id]; exact hAv.sym ha1_11) hC12

theorem tmEqOk_idRec_idIn {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {a0 a1 : Tm d n} {C : Ty d (n + 2)} {dTerm p : Tm d n} {φ : Cof d}
    (hA : TyOk S Φ Γ A)
    (ha0 : TermOk S Φ Γ a0 A)
    (ha1 : TermOk S Φ Γ a1 A)
    (hC : TyOk S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C)
    (hd : TermOk S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)))
    (hp : TermOk S Φ Γ p (.pathP A.dshift a0 a1))
    (hconst : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) a0.dshift A.dshift) :
    TmEqOk S Φ Γ (.idRec A a0 C dTerm (.idIn φ p))
      (idRecIdInReduct A a0 C dTerm φ p) (C.tsubst2 a1 (.idIn φ p)) := by
  have hIdIn : TermOk S Φ Γ (.idIn φ p) (.id A a0 a1) :=
    tmEqOk_idIn_cong ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hp hconst
  have hCong : TermOk S Φ Γ (.idRec A a0 C dTerm (.idIn φ p)) (C.tsubst2 a1 (.idIn φ p)) :=
    tmEqOk_idRec_cong hA ha0 ha1 hC hd hIdIn
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hRed2 : R.rel DSub.id
      (((Tm.idRec A a0 C dTerm (.idIn φ p)).dsubst ρ).tsubst σ2)
      (((idRecIdInReduct A a0 C dTerm φ p).dsubst ρ).tsubst σ2) := by
    have hRefl := hRv.refl_right h12
    have hTarget : R.rel DSub.id
        (((idRecIdInReduct A a0 C dTerm φ p).dsubst ρ).tsubst σ2)
        (((idRecIdInReduct A a0 C dTerm φ p).dsubst ρ).tsubst σ2) := by
      obtain ⟨lA, hA'⟩ := hA
      obtain ⟨lC, hC'⟩ := hC
      have hΓ2 := ctxRel_refl_right hΓ
      obtain ⟨RA, hRA⟩ := hA' hΦ hΓ2
      have hAv := semTyAt_valid hRA
      have ha0_2 := ha0 hΦ hΓ2 hRA
      have ha1_2 := ha1 hΦ hΓ2 hRA
      have hPathTy : SemTyAt S lA
          (((Ty.pathP A.dshift a0 a1).dsubst ρ).tsubst σ2)
          (((Ty.pathP A.dshift a0 a1).dsubst ρ).tsubst σ2)
          (PathPPer RA.dshift ((a0.dsubst ρ).tsubst σ2) ((a1.dsubst ρ).tsubst σ2)) := by
        simp only [Ty.dsubst, Ty.tsubst, ty_dshift_dsubst_eval]
        refine semTyAt_pathP (semTyAt_dsubst DSub.shift hRA) ?_ ?_
        · simpa only [CubPer.res_rel, DSub.single_shift] using ha0_2
        · simpa only [CubPer.res_rel, DSub.single_shift] using ha1_2
      have hp2 := hp hΦ hΓ2 hPathTy
      rw [idRecIdInReduct_dsubst, idRecIdInReduct_tsubst]
      refine idRec_idIn_ok hAv ⟨lA, hA'⟩ ha0 hC' hd hΦ hΓ2
        (by simpa only [CubPer.res_id] using hRA)
        (by rw [Tm.dsubst_id]; exact ha0_2) (by rw [Tm.dsubst_id]; exact ha0_2)
        (by rw [Tm.dsubst_id]; exact ha1_2) (by rw [Tm.dsubst_id]; exact ha1_2)
        (fun _ => Iff.rfl) hp2
        (fun {m} τ s hτ => by
          rw [cofSat_dsubst] at hτ
          have hΦ' : FaceSat (dsubExt (DSub.comp τ ρ) s) (φ.dshift :: Φ.dshift) := by
            refine faceSat_cons ?_ (fun χ hχ => ?_)
            · rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]; exact hτ
            · obtain ⟨χ0, hχ0, rfl⟩ := List.mem_map.mp hχ
              rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]
              exact faceSat_mono τ hΦ χ0 hχ0
          have hΓ' : CtxRel S Γ.dshift (dsubExt (DSub.comp τ ρ) s) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) := by
            rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact ctxRel_res τ hΓ2
          have hRA' : SemTyAt S lA
              ((A.dshift.dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2))
              ((A.dshift.dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2))
              (RA.res τ) := by
            have h0 := semTyAt_dsubst τ hRA
            rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at h0
            simpa only [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using h0
          have h0 := hconst hΦ' hΓ' hRA'
          simp only [Tm.dsubst, Tm.tsubst, Tm.dshift, Tm.dsubst_comp, dsubExt_comp_shift,
            Dim.subst_var, dsubExt_zero] at h0
          rw [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
          simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using h0)
        (by
          have hR2 := semTyAt_refl_right hR
          simpa only [Ty.tsubst2_dsubst, Ty.tsubst2_tsubst, Tm.dsubst, Tm.tsubst] using hR2)
    refine hRv.coh_exp_step_left hTarget fun τ => ?_
    rw [idRecIdInReduct_dsubst, idRecIdInReduct_tsubst, idRecIdInReduct_dsubst]
    exact Steps.single (.idRec_idIn _ _ _ _ _ _)
  exact hRv.trans h12 hRed2

theorem tmEqOk_idRec_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {a0 a1 : Tm d n} {C : Ty d (n + 2)} {dTerm : Tm d n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hA : TyOk S Φ Γ A)
    (ha0 : TermOk S Φ Γ a0 A)
    (ha1 : TermOk S Φ Γ a1 A)
    (hC : TyOk S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C)
    (hd : TermOk S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)))
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.id A.dshift a0.dshift a1.dshift))
    (ha : TermOk S Φ Γ a (.id A a0 a1))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) a (.id A a0 a1)) :
    TmEqOk S Φ Γ (.idRec A a0 C dTerm (.fhcom (.id A a0 a1) r r' φ t a))
      (idRecFhcomReduct A a0 a1 C dTerm r r' φ t a)
      (C.tsubst2 a1 (.fhcom (.id A a0 a1) r r' φ t a)) := by
  have hFh : TermOk S Φ Γ (.fhcom (.id A a0 a1) r r' φ t a) (.id A a0 a1) :=
    tmEqOk_fhcom_cong rfl rfl (tyEqOk_id hA ha0 ha1)
      (CofEntails.refl r) (CofEntails.refl r') ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht ha hbd
  have hCong : TermOk S Φ Γ (.idRec A a0 C dTerm (.fhcom (.id A a0 a1) r r' φ t a))
      (C.tsubst2 a1 (.fhcom (.id A a0 a1) r r' φ t a)) :=
    tmEqOk_idRec_cong hA ha0 ha1 hC hd hFh
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ2
  have hAv := semTyAt_valid hRA
  have ha0_2 := ha0 hΦ hΓ2 hRA
  have ha1_2 := ha1 hΦ hΓ2 hRA
  let A' : Ty k 0 := (A.dsubst ρ).tsubst σ2
  let a0' : Tm k 0 := (a0.dsubst ρ).tsubst σ2
  let a1' : Tm k 0 := (a1.dsubst ρ).tsubst σ2
  let C' : Ty k 2 := (C.dsubst ρ).tsubst (TSub.lift2 σ2)
  let d' : Tm k 0 := (dTerm.dsubst ρ).tsubst σ2
  let t' : Tm (k + 1) 0 := (t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  let a' : Tm k 0 := (a.dsubst ρ).tsubst σ2
  let fill' : Tm (k + 1) 0 := fhcomFill (.id A' a0' a1') (r.subst ρ) (φ.dsubst ρ) t' a'
  have hId2 := semTyAt_id hRA ha0_2 ha1_2
  have ha' : IdRel S RA a0' a1' DSub.id a' a' := ha hΦ hΓ2 hId2
  have ht' : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ (φ.dsubst ρ) →
      IdRel S RA a0' a1' τ (t'.dsubst (dsubExt τ s)) (t'.dsubst (dsubExt τ s)) := by
    intro m τ s hτ
    rw [cofSat_dsubst] at hτ
    have hΦ' : FaceSat (dsubExt (DSub.comp τ ρ) s) (φ.dshift :: Φ.dshift) := by
      refine faceSat_cons ?_ (fun χ hχ => ?_)
      · rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]; exact hτ
      · obtain ⟨χ0, hχ0, rfl⟩ := List.mem_map.mp hχ
        rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]
        exact faceSat_mono τ hΦ χ0 hχ0
    have hΓ' : CtxRel S Γ.dshift (dsubExt (DSub.comp τ ρ) s) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) := by
      rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact ctxRel_res τ hΓ2
    have hIdτ : SemTyAt S lA
        (((Ty.id A.dshift a0.dshift a1.dshift).dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2))
        (((Ty.id A.dshift a0.dshift a1.dshift).dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2))
        ((IdPer S RA a0' a1').res τ) := by
      have h0 := semTyAt_dsubst τ hId2
      simp only [Ty.dsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, Ty.dsubst_comp, Tm.dsubst_comp] at h0
      simpa only [Ty.dsubst, Ty.tsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
        dsubExt_comp_shift] using h0
    have h0 := ht hΦ' hΓ' hIdτ
    have hE : (t.dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2) = t'.dsubst (dsubExt τ s) := by
      rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, dsubExt_comp_lift]
      congr 1; funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsub_dsubExt_comp_shift]
    rwa [hE, CubPer.res_rel, DSub.id_comp] at h0
  have hbd' : ∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ρ) →
      IdRel S RA a0' a1' τ ((t'.dsubst1 (r.subst ρ)).dsubst τ) (a'.dsubst τ) := by
    intro m τ hτ
    rw [cofSat_dsubst] at hτ
    have hIdτ := semTyAt_dsubst τ hId2
    simp only [Ty.dsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, Ty.dsubst_comp, Tm.dsubst_comp] at hIdτ
    have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2)
      (by simpa only [Ty.dsubst, Ty.tsubst] using hIdτ)
    rwa [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
      tm_eval_dsubst1, CubPer.res_rel, DSub.id_comp] at h0
  have hFill : IdRel S RA a0' a1' DSub.shift fill' fill' := by
    have h0 := fhcomFill_id_ok hAv (ψ := DSub.id) (A1 := A') (x01 := a0') (A2 := A') (x02 := a0')
      (by rw [Tm.dsubst_id]; exact ha1_2) (by rw [Tm.dsubst_id]; exact ha1_2)
      (fun _ => Iff.rfl) (fun τ s hτ => by rw [DSub.comp_id]; exact ht' τ s hτ) ha'
      (fun τ hτ => by rw [DSub.comp_id]; exact hbd' τ hτ)
    rwa [DSub.comp_id] at h0
  have hΦsh := faceSat_mono DSub.shift hΦ
  have hΓsh := ctxRel_res DSub.shift hΓ2
  have hRAsh : SemTyAt S lA ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
      ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2)) (RA.res DSub.shift) := by
    have h0 := semTyAt_dsubst DSub.shift hRA
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
  obtain ⟨RC_line, hC_line⟩ := hC' hΦsh (ctxRel_idMotive_ext hΓsh hRAsh
    (by rw [CubPer.res_rel, DSub.id_comp]; simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, DSub.comp_id] using hAv.res DSub.shift ha0_2)
    (by rw [CubPer.res_rel, DSub.id_comp]; simpa only [DSub.comp_id] using hAv.res DSub.shift ha1_2)
    (by
      have hEq1 : (a0.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2) = a0'.dshift := by
        simp only [a0', Tm.dshift, Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
      rw [hEq1]
      change (IdPer S (RA.res DSub.shift) a0'.dshift a1'.dshift).rel DSub.id fill' fill'
      rw [← idPer_res, CubPer.res_rel, DSub.id_comp]; exact hFill))
  have hLineEq : (C.dsubst (DSub.comp DSub.shift ρ)).tsubst
      (tsubCons fill' (tsubCons a1'.dshift (TSub.dsubst DSub.shift σ2))) =
      C'.dshift.tsubst2 a1'.dshift fill' := by
    rw [ty_tsubst_cons2, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, tsub_dsubst_lift2_i]
  rw [hLineEq] at hC_line
  have hRC_r' : RC_line.res (DSub.single (r'.subst ρ)) = R := by
    have h0 := semTyAt_dsubst (DSub.single (r'.subst ρ)) hC_line
    simp only [Ty.tsubst2_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
      Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id] at h0
    rw [← Tm.dsubst1, fhcomFill_id_dsubst1] at h0
    have hR2 := semTyAt_refl_right hR
    rw [Ty.tsubst2_dsubst, Ty.tsubst2_tsubst] at hR2
    exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
      (semTyAt_mono (Nat.le_max_right lC lR) hR2)
  have hTube : ∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ρ) →
      RC_line.rel (DSub.lift τ)
        ((Tm.idRec A'.dshift a0'.dshift C'.dshift d'.dshift t').dsubst (DSub.lift τ))
        ((Tm.idRec A'.dshift a0'.dshift C'.dshift d'.dshift t').dsubst (DSub.lift τ)) := by
    intro m τ hτ
    have hθ := ht' (DSub.comp DSub.shift τ) (.var 0) (cofSat_mono DSub.shift τ (φ.dsubst ρ) hτ)
    rw [dsubExt_shift_var0_i] at hθ
    have hLineτ : SemTyAt S lC
        ((C'.dshift.dsubst (DSub.lift τ)).tsubst2 (a1'.dshift.dsubst (DSub.lift τ)) (fill'.dsubst (DSub.lift τ)))
        ((C'.dshift.dsubst (DSub.lift τ)).tsubst2 (a1'.dshift.dsubst (DSub.lift τ)) (fill'.dsubst (DSub.lift τ)))
        (RC_line.res (DSub.lift τ)) := by
      simpa only [Ty.tsubst2_dsubst] using semTyAt_dsubst (DSub.lift τ) hC_line
    have hFill_t : IdRel S RA a0' a1' (DSub.comp DSub.shift (DSub.comp τ DSub.id))
        (fill'.dsubst (DSub.lift τ)) (t'.dsubst (DSub.lift τ)) :=
      fhcomFill_id_face hAv τ hτ (by rw [DSub.comp_id]; exact hθ) (fun σ hσ => by rw [DSub.comp_id]; exact hbd' σ hσ)
    have hΦt := faceSat_mono (DSub.comp DSub.shift τ) hΦ
    have hΓt := ctxRel_res (DSub.comp DSub.shift τ) hΓ2
    have hRAt : SemTyAt S lA ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
        ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
        (RA.res (DSub.comp DSub.shift τ)) := by
      have h0 := semTyAt_dsubst (DSub.comp DSub.shift τ) hRA
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
    have hC_eq : C'.dshift.dsubst (DSub.lift τ) =
        (C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.lift2 (TSub.dsubst (DSub.comp DSub.shift τ) σ2)) := by
      simp only [C', Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, tsub_dsubst_comp_i,
        DSub.shift_lift, tsub_dsubst_lift2_i, DSub.comp_assoc]
    rw [hC_eq] at hLineτ
    have ha0t : (a0.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2) =
        a0'.dsubst (DSub.comp DSub.shift τ) := by simp only [a0', Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
    have ha1t : a1'.dshift.dsubst (DSub.lift τ) = a1'.dsubst (DSub.comp DSub.shift τ) := by
      simp only [Tm.dshift, Tm.dsubst_comp, DSub.shift_lift]
    obtain ⟨Rt, hRt⟩ := hC' hΦt (ctxRel_idMotive_ext (x1 := a1'.dshift.dsubst (DSub.lift τ))
      (x2 := a1'.dshift.dsubst (DSub.lift τ)) (q1 := fill'.dsubst (DSub.lift τ)) (q2 := t'.dsubst (DSub.lift τ)) hΓt hRAt
      (by rw [ha0t, CubPer.res_rel, DSub.id_comp]; simpa only [DSub.comp_id] using hAv.res (DSub.comp DSub.shift τ) ha0_2)
      (by rw [ha1t, CubPer.res_rel, DSub.id_comp]; simpa only [DSub.comp_id] using hAv.res (DSub.comp DSub.shift τ) ha1_2)
      (by
        rw [ha0t, ha1t]
        change (IdPer S (RA.res (DSub.comp DSub.shift τ)) _ _).rel DSub.id _ _
        rw [← idPer_res, CubPer.res_rel, DSub.id_comp]
        rw [DSub.comp_id] at hFill_t
        exact hFill_t))
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRt
    have hEqRt : Rt = RC_line.res (DSub.lift τ) := semTyAt_unique_left hRt hLineτ
    subst hEqRt
    have hCall := idRec_ind_ok hAv hθ ⟨lA, hA'⟩ ha0 ⟨lC, hC'⟩ hd
      (DSub.comp (DSub.comp DSub.shift τ) ρ)
      (TSub.dsubst (DSub.comp DSub.shift τ) σ2) (TSub.dsubst (DSub.comp DSub.shift τ) σ2)
      (a1'.dshift.dsubst (DSub.lift τ)) (a1'.dshift.dsubst (DSub.lift τ))
      hΦt hΓt hRAt (by rw [ha0t]; exact hAv.res _ ha0_2) (by rw [ha0t]; exact hAv.res _ ha0_2)
      (by rw [ha1t]; exact hAv.res _ ha1_2) (by rw [ha1t]; exact hAv.res _ ha1_2)
      (semTyAt_refl_right hRt)
    rw [CubPer.res_rel_id] at hCall
    simpa only [A', a0', C', d', idRec_dshift_dsubst_lift] using hCall
  have hCap : RC_line.rel (DSub.single (r.subst ρ)) (.idRec A' a0' C' d' a') (.idRec A' a0' C' d' a') := by
    have hLine_r : SemTyAt S lC (C'.tsubst2 a1' (fill'.dsubst1 (r.subst ρ))) (C'.tsubst2 a1' (fill'.dsubst1 (r.subst ρ)))
        (RC_line.res (DSub.single (r.subst ρ))) := by
      simpa only [Ty.tsubst2_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
        Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id] using semTyAt_dsubst (DSub.single (r.subst ρ)) hC_line
    obtain ⟨Ra, hRa⟩ := hC' hΦ (ctxRel_idMotive_ext hΓ2 hRA ha0_2 ha1_2
      (fhcomFill_id_at_r (A := A') (x0 := a0') (x1 := a1') (r := r.subst ρ) (φ := φ.dsubst ρ) (t := t') hAv ha'))
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRa
    have hEqRa : Ra = RC_line.res (DSub.single (r.subst ρ)) := semTyAt_unique_left hRa hLine_r
    subst hEqRa
    have hCall := idRec_ind_ok hAv ha' ⟨lA, hA'⟩ ha0 ⟨lC, hC'⟩ hd ρ σ2 σ2 a1' a1' hΦ hΓ2
      (by simpa only [CubPer.res_id] using hRA) (by rw [Tm.dsubst_id]; exact ha0_2) (by rw [Tm.dsubst_id]; exact ha0_2)
      (by rw [Tm.dsubst_id]; exact ha1_2) (by rw [Tm.dsubst_id]; exact ha1_2) (semTyAt_refl_right hRa)
    simpa only [CubPer.res_rel_id] using hCall
  have hCompat : ∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ρ) →
      RC_line.rel (DSub.comp τ (DSub.single (r.subst ρ)))
        (((Tm.idRec A'.dshift a0'.dshift C'.dshift d'.dshift t').dsubst1 (r.subst ρ)).dsubst τ)
        ((Tm.idRec A' a0' C' d' a').dsubst τ) := by
    intro m τ hτ
    have hLine_rτ : SemTyAt S lC
        ((C'.dsubst τ).tsubst2 (a1'.dsubst τ) ((fill'.dsubst1 (r.subst ρ)).dsubst τ))
        ((C'.dsubst τ).tsubst2 (a1'.dsubst τ) ((fill'.dsubst1 (r.subst ρ)).dsubst τ))
        (RC_line.res (DSub.comp τ (DSub.single (r.subst ρ)))) := by
      have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single (r.subst ρ))) hC_line
      simpa only [Ty.tsubst2_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
        DSub.single_shift, DSub.comp_id, Tm.dshift, Tm.dsubst1, Tm.dsubst_comp] using h0
    have hC_eq : C'.dsubst τ = (C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift2 (TSub.dsubst τ σ2)) := by
      simp only [C', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, tsub_dsubst_lift2_i]
    rw [hC_eq] at hLine_rτ
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ2
    have hRAτ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
      have h0 := semTyAt_dsubst τ hRA
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
    have ha0τ : (a0.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2) = a0'.dsubst τ := by
      simp only [a0', Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
    obtain ⟨Ra, hRa⟩ := hC' hΦτ (ctxRel_idMotive_ext hΓτ hRAτ
      (by rw [ha0τ, CubPer.res_rel, DSub.id_comp]; exact hAv.res τ ha0_2)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.res τ ha1_2)
      (by
        rw [ha0τ]
        change (IdPer S (RA.res τ) (a0'.dsubst τ) (a1'.dsubst τ)).rel DSub.id _ _
        rw [← idPer_res, CubPer.res_rel, DSub.id_comp]
        exact (fhcomFill_id_at_r (A := A') (x0 := a0') (x1 := a1') (r := r.subst ρ) (φ := φ.dsubst ρ) (t := t') hAv ha').res hAv τ))
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRa
    have hEqRa : Ra = RC_line.res (DSub.comp τ (DSub.single (r.subst ρ))) := semTyAt_unique_left hRa hLine_rτ
    subst hEqRa
    obtain ⟨Rta, hRta⟩ := hC' hΦτ (ctxRel_idMotive_ext hΓτ hRAτ
      (by rw [ha0τ, CubPer.res_rel, DSub.id_comp]; exact hAv.res τ ha0_2)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hAv.res τ ha1_2)
      (by
        rw [ha0τ]
        change (IdPer S (RA.res τ) (a0'.dsubst τ) (a1'.dsubst τ)).rel DSub.id _ _
        rw [← idPer_res, CubPer.res_rel, DSub.id_comp]; exact hbd' τ hτ))
    rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRta
    have hEqRta : Rta = RC_line.res (DSub.comp τ (DSub.single (r.subst ρ))) :=
      semTyAt_unique_right hRta (semTyAt_refl_right hRa)
    subst hEqRta
    have hCall := idRec_ind_ok hAv (hbd' τ hτ) ⟨lA, hA'⟩ ha0 ⟨lC, hC'⟩ hd
      (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) (a1'.dsubst τ) (a1'.dsubst τ)
      hΦτ hΓτ hRAτ (by rw [ha0τ]; exact hAv.res τ ha0_2) (by rw [ha0τ]; exact hAv.res τ ha0_2)
      (hAv.res τ ha1_2) (hAv.res τ ha1_2) hRta
    rw [CubPer.res_rel_id] at hCall
    simpa only [idRec_dshift_dsubst1, A', a0', C', d', idRec_dsubst_eval] using hCall
  have hRed := KanTy.com hC_line (semTyAt_kanTy lC hC_line) (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ) (φ.dsubst ρ)
    _ _ _ _ (fun _ => Iff.rfl) hTube hCap hCompat
  have hEq2 := idRec_fhcom_step_left (X := A') (x0 := a0') hC_line hRed hCap hTube hCompat
  rw [← CubPer.res_rel_id, hRC_r'] at hEq2
  have hEq2' : R.rel DSub.id
      (((Tm.idRec A a0 C dTerm (.fhcom (.id A a0 a1) r r' φ t a)).dsubst ρ).tsubst σ2)
      (((idRecFhcomReduct A a0 a1 C dTerm r r' φ t a).dsubst ρ).tsubst σ2) := by
    rw [idRecFhcomReduct_dsubst, idRecFhcomReduct_tsubst]
    exact hEq2
  exact hRv.trans h12 hEq2'

end Feijoa.Model
