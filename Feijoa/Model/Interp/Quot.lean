import Feijoa.Model.Interp.F3

/-!
# Semantic Interpretation of Set Quotients (`Quot A R`) — Core (`Feijoa.Model.Interp.Quot`)

Proves semantic soundness (`TyEqOk` / `TermOk` / `TmEqOk`) for `F6a` `Quot A R`:
- Type formation, injectivity (`quot_inj_A`, `quot_inj_R`), universe code `cQuot`, and `lift_cQuot`
- Constructors `quotIn`, `quotEq`, `quotTrunc` and boundary equalities
  (`quotEq_zero`, `quotEq_one`, `quotTrunc_r0`, `quotTrunc_r1`, `quotTrunc_s0`, `quotTrunc_s1`)
- Coercion `coeQuot` congruence and computation (`refl`, `quotIn`, `quotEq`, `quotTrunc`, `fhcom`)
- Kan `com_quot` decomposition

Eliminator (`quotRec`) soundness lives in `Feijoa.Model.Interp.QuotRec`.
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Relation PER & Binary Term-Substitution Helpers -/

/-- Canonical relation PER induced by a 2-variable type family `R : Ty k 2`. -/
def elRelPer (S : Sig) (l : Nat) {k : Nat} (R : Ty k 2) : RelPer k where
  rel {_} ψ a0 a1 u1 u2 := (ElPer S l ((R.dsubst ψ).tsubst2 a0 a1)).rel DSub.id u1 u2

theorem elRelPer_at_eq {S : Sig} {l k m : Nat} {R1 : Ty k 2} {R2 : Ty m 0}
    {ψ : DSub m k} {a0 a1 : Tm m 0} {RR : CubPer m}
    (h : SemTyAt S l ((R1.dsubst ψ).tsubst2 a0 a1) R2 RR) :
    (elRelPer S l R1).at ψ a0 a1 = RR := by
  have h1 := semTyAt_refl_left h
  ext p τ u1 u2
  simp only [RelPer.at_rel, elRelPer]
  have hD := semTyAt_dsubst τ h1
  rw [Ty.tsubst2_dsubst, Ty.dsubst_comp] at hD
  rw [elPer_eq hD, CubPer.res_rel_id]

theorem ty_eval_tsubst2 {k d n : Nat} (R : Ty d (n + 2)) (a0 a1 : Tm d n)
    (ρ : DSub k d) (σ : TSub k 0 n) :
    ((R.tsubst2 a0 a1).dsubst ρ).tsubst σ =
    ((R.dsubst ρ).tsubst (TSub.lift2 σ)).tsubst2 ((a0.dsubst ρ).tsubst σ) ((a1.dsubst ρ).tsubst σ) := by
  rw [Ty.tsubst2_dsubst, Ty.tsubst2_tsubst]

theorem ty_eval_dsubst1_lift2 {k d n : Nat} (R : Ty (d + 1) (n + 2)) (r : Dim d)
    (ρ : DSub k d) (σ : TSub k 0 n) :
    ((R.dsubst1 r).dsubst ρ).tsubst (TSub.lift2 σ) =
    ((R.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ))).dsubst1 (r.subst ρ) := by
  rw [Ty.dsubst1_dsubst, Ty.dsubst1, Ty.dsubst1, Ty.tsubst_dsubst_comm, TSub.dsubst_lift2]
  congr 1; congr 1; funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

theorem ctxRel_snoc2_ext {S : Sig} {d n k lA : Nat} {Γ : Ctx d n} {A : Ty d n}
    {ρ : DSub k d} {σ1 σ2 : TSub k 0 n} {RA : CubPer k} {a01 a02 a11 a12 : Tm k 0}
    (hΓ : CtxRel S Γ ρ σ1 σ2)
    (hA : SemTyAt S lA ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) RA)
    (ha0 : RA.rel DSub.id a01 a02) (ha1 : RA.rel DSub.id a11 a12) :
    CtxRel S (.snoc (.snoc Γ A) A.tshift) ρ
      (tsubCons a11 (tsubCons a01 σ1)) (tsubCons a12 (tsubCons a02 σ2)) := by
  have h1 := ctxRel_snoc_ext hΓ hA ha0
  refine ctxRel_snoc_ext (l := lA) h1 ?_ ha1
  have hsh1 : (fun x => tsubCons a01 σ1 (TRen.shift x)) = σ1 := by funext x; rfl
  have hsh2 : (fun x => tsubCons a02 σ2 (TRen.shift x)) = σ2 := by funext x; rfl
  simpa only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren, hsh1, hsh2] using hA

/-! ## 2. Type Former, Injectivity & Universe Codes (`Quot`, `cQuot`, `lift_cQuot`) -/

theorem tyEqOk_quot {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {R1 R2 : Ty d (n + 2)}
    (hA : TyEqOk S Φ Γ A1 A2)
    (hR : TyEqOk S Φ (.snoc (.snoc Γ A1) A1.tshift) R1 R2) :
    TyEqOk S Φ Γ (.quot A1 R1) (.quot A2 R2) := by
  have hA1 := tyEqOk_refl_left hA
  obtain ⟨lA, hA'⟩ := hA
  obtain ⟨lA1, hA1'⟩ := hA1
  obtain ⟨lR, hR'⟩ := hR
  refine ⟨max lA lR, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  obtain ⟨RA1, hRA1⟩ := hA1' hΦ hΓ
  have hEqRA : RA1 = RA := semTyAt_unique_left
    (semTyAt_mono (Nat.le_max_left lA1 lA) hRA1)
    (semTyAt_mono (Nat.le_max_right lA1 lA) hRA)
  subst RA1
  let R1' : Ty k 2 := (R1.dsubst ρ).tsubst (TSub.lift2 σ1)
  let R2' : Ty k 2 := (R2.dsubst ρ).tsubst (TSub.lift2 σ2)
  let RR : RelPer k := elRelPer S (max lA lR) R1'
  refine ⟨QuotPer S RA RR, semTyAt_quot (semTyAt_mono (Nat.le_max_left lA lR) hRA) ?_⟩
  intro m ψ a01 a02 a11 a12 ha0 ha1
  have hΦψ := faceSat_mono ψ hΦ
  have hΓψ := ctxRel_res ψ hΓ
  have hAψ : SemTyAt S lA1 ((A1.dsubst (DSub.comp ψ ρ)).tsubst (TSub.dsubst ψ σ1))
      ((A1.dsubst (DSub.comp ψ ρ)).tsubst (TSub.dsubst ψ σ2)) (RA.res ψ) := by
    have hD := semTyAt_dsubst ψ hRA1
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using hD
  have ha0' : (RA.res ψ).rel DSub.id a01 a02 := by simpa only [CubPer.res_rel, DSub.id_comp] using ha0
  have ha1' : (RA.res ψ).rel DSub.id a11 a12 := by simpa only [CubPer.res_rel, DSub.id_comp] using ha1
  obtain ⟨Rx, hRx⟩ := hR' hΦψ (ctxRel_snoc2_ext hΓψ hAψ ha0' ha1')
  rw [ty_tsubst_cons2, ty_tsubst_cons2] at hRx
  have hEq1 : (R1.dsubst (DSub.comp ψ ρ)).tsubst (TSub.lift2 (TSub.dsubst ψ σ1)) = R1'.dsubst ψ := by
    simp only [R1', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift2]
  have hEq2 : (R2.dsubst (DSub.comp ψ ρ)).tsubst (TSub.lift2 (TSub.dsubst ψ σ2)) = R2'.dsubst ψ := by
    simp only [R2', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift2]
  rw [hEq1, hEq2] at hRx
  have hRxm := semTyAt_mono (Nat.le_max_right lA lR) hRx
  have hAt : RR.at ψ a01 a11 = Rx := elRelPer_at_eq hRxm
  rwa [hAt]

theorem tyEqOk_quot_inj_A {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {R1 R2 : Ty d (n + 2)}
    (h : TyEqOk S Φ Γ (.quot A1 R1) (.quot A2 R2)) : TyEqOk S Φ Γ A1 A2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨_, hQ⟩ := h hΦ hΓ
  obtain ⟨RA, _, hRA, _, _⟩ := semTyAt_quot_inj hQ
  exact ⟨RA, hRA⟩

theorem tyEqOk_quot_inj_R {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {R1 R2 : Ty d (n + 2)} {a0 a1 : Tm d n}
    (h : TyEqOk S Φ Γ (.quot A1 R1) (.quot A2 R2))
    (ha0 : TermOk S Φ Γ a0 A1) (ha1 : TermOk S Φ Γ a1 A1) :
    TyEqOk S Φ Γ (R1.tsubst2 a0 a1) (R2.tsubst2 a0 a1) := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨_, hQ⟩ := h hΦ hΓ
  obtain ⟨RA, RR, hRA, hRR, _⟩ := semTyAt_quot_inj hQ
  have hRA1 : SemTyAt S l ((A1.dsubst ρ).tsubst σ1) ((A1.dsubst ρ).tsubst σ2) RA := by
    obtain ⟨_, hQ2⟩ := h hΦ (ctxRel_refl_right hΓ)
    obtain ⟨RA2, _, hRA2, _, _⟩ := semTyAt_quot_inj hQ2
    have hEq2 : RA2 = RA := semTyAt_unique_right hRA2 hRA
    subst RA2
    exact semTyAt_trans hRA (semTyAt_sym hRA2)
  have ha0' : RA.rel DSub.id ((a0.dsubst ρ).tsubst σ1) ((a0.dsubst ρ).tsubst σ2) := ha0 hΦ hΓ hRA1
  have ha1' : RA.rel DSub.id ((a1.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ2) := ha1 hΦ hΓ hRA1
  have hRes := hRR DSub.id ha0' ha1'
  rw [Ty.dsubst_id, Ty.dsubst_id, ← ty_eval_tsubst2, ← ty_eval_tsubst2] at hRes
  exact ⟨RR.at DSub.id ((a0.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ1), hRes⟩

theorem tyEqOk_el_cQuot {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {r : Tm d (n + 2)}
    (ha : TermOk S Φ Γ a (.u l1))
    (hr : TermOk S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) r (.u l2)) :
    TyEqOk S Φ Γ (.el (.cQuot a r)) (.quot (.el a) (.el r)) := by
  obtain ⟨lQ, hQ⟩ := tyEqOk_quot (tyEqOk_el ha) (tyEqOk_el hr)
  refine ⟨lQ, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hQ hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_cQuot _ _⟩

theorem tmEqOk_cQuot_cong {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm d n} {r r' : Tm d (n + 2)}
    (ha : TmEqOk S Φ Γ a a' (.u l1))
    (hr : TmEqOk S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) r r' (.u l2)) :
    TmEqOk S Φ Γ (.cQuot a r) (.cQuot a' r') (.u (.lmax l1 l2)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
  have hRA' : SemTyAt S (Lvl.lmax l1 l2).eval0 _ _ RA := semTyAt_mono (Nat.le_max_left l1.eval0 l2.eval0) hRA
  let R1 : Ty k 2 := .el ((r.dsubst ρ).tsubst (TSub.lift2 σ1))
  let RR : RelPer k := elRelPer S (Lvl.lmax l1 l2).eval0 R1
  have hRR : ∀ {m : Nat} (ψ : DSub m k) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      SemTyAt S (Lvl.lmax l1 l2).eval0 ((R1.dsubst ψ).tsubst2 a01 a11)
        ((((Ty.el ((r'.dsubst ρ).tsubst (TSub.lift2 σ2))).dsubst ψ).tsubst2 a02 a12))
        (RR.at ψ a01 a11) := by
    intro m ψ a01 a02 a11 a12 ha0 ha1
    have hΦψ := faceSat_mono ψ hΦ
    have hΓψ := ctxRel_res ψ hΓ
    have hAψ : SemTyAt S l1.eval0 (((Ty.el a).dsubst (DSub.comp ψ ρ)).tsubst (TSub.dsubst ψ σ1))
        (((Ty.el a).dsubst (DSub.comp ψ ρ)).tsubst (TSub.dsubst ψ σ2)) (RA.res ψ) := by
      obtain ⟨RA1, hRA1⟩ := (tmEqOk_refl_left ha) hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
      have hEqA : RA1 = RA := semTyAt_unique_left hRA1 hRA
      rw [hEqA] at hRA1
      have hD := semTyAt_dsubst ψ hRA1
      simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hD
    have ha0' : (RA.res ψ).rel DSub.id a01 a02 := by simpa only [CubPer.res_rel, DSub.id_comp] using ha0
    have ha1' : (RA.res ψ).rel DSub.id a11 a12 := by simpa only [CubPer.res_rel, DSub.id_comp] using ha1
    obtain ⟨Rx, hRx⟩ := hr hΦψ (ctxRel_snoc2_ext hΓψ hAψ ha0' ha1')
      (semTyAt_u (l := l2.eval0 + 1) (Nat.lt_succ_self l2.eval0))
    rw [tm_tsubst_cons2, tm_tsubst_cons2] at hRx
    have hRx0 : SemTyAt S l2.eval0 ((R1.dsubst ψ).tsubst2 a01 a11)
        (((Ty.el ((r'.dsubst ρ).tsubst (TSub.lift2 σ2))).dsubst ψ).tsubst2 a02 a12) Rx := by
      simpa only [R1, Ty.dsubst, Ty.tsubst2, Ty.tsubst, Tm.tsubst2, Tm.tsubst_dsubst_comm,
        Tm.dsubst_comp, TSub.dsubst_lift2] using hRx
    have hRxm := semTyAt_mono (Nat.le_max_right l1.eval0 l2.eval0) hRx0
    have hAt : RR.at ψ a01 a11 = Rx := elRelPer_at_eq hRxm
    rwa [hAt]
  exact ⟨QuotPer S RA RR, semTyAt_steps_both (semTyAt_quot hRA' hRR)
    (fun _ => TySteps.head (.el_cQuot _ _) .refl) (fun _ => TySteps.head (.el_cQuot _ _) .refl)⟩

theorem tmEqOk_lift_cQuot {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {r : Tm d (n + 2)}
    (ha : TermOk S Φ Γ a (.u l1))
    (hr : TermOk S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) r (.u l2)) :
    TmEqOk S Φ Γ (.lift (.cQuot a r)) (.cQuot (.lift a) (.lift r)) (.u (.succ (.lmax l1 l2))) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
  have hRA' := semTyAt_step_right (T2 := .el (.lift ((a.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_trans (Nat.le_max_left l1.eval0 l2.eval0) (Nat.le_succ _)) hRA)
    fun _ => .el_lift _
  let R1 : Ty k 2 := .el ((r.dsubst ρ).tsubst (TSub.lift2 σ1))
  let RR : RelPer k := elRelPer S (Lvl.succ (.lmax l1 l2)).eval0 R1
  have hRR : ∀ {m : Nat} (ψ : DSub m k) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      SemTyAt S (Lvl.succ (.lmax l1 l2)).eval0 ((R1.dsubst ψ).tsubst2 a01 a11)
        ((((Ty.el ((Tm.lift r |>.dsubst ρ).tsubst (TSub.lift2 σ2))).dsubst ψ).tsubst2 a02 a12))
        (RR.at ψ a01 a11) := by
    intro m ψ a01 a02 a11 a12 ha0 ha1
    have hΦψ := faceSat_mono ψ hΦ
    have hΓψ := ctxRel_res ψ hΓ
    have hAψ : SemTyAt S l1.eval0 (((Ty.el a).dsubst (DSub.comp ψ ρ)).tsubst (TSub.dsubst ψ σ1))
        (((Ty.el a).dsubst (DSub.comp ψ ρ)).tsubst (TSub.dsubst ψ σ2)) (RA.res ψ) := by
      have hD := semTyAt_dsubst ψ hRA
      simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hD
    have ha0' : (RA.res ψ).rel DSub.id a01 a02 := by simpa only [CubPer.res_rel, DSub.id_comp] using ha0
    have ha1' : (RA.res ψ).rel DSub.id a11 a12 := by simpa only [CubPer.res_rel, DSub.id_comp] using ha1
    obtain ⟨Rx, hRx⟩ := hr hΦψ (ctxRel_snoc2_ext hΓψ hAψ ha0' ha1')
      (semTyAt_u (l := l2.eval0 + 1) (Nat.lt_succ_self l2.eval0))
    rw [tm_tsubst_cons2, tm_tsubst_cons2] at hRx
    have hRx0 : SemTyAt S l2.eval0 ((R1.dsubst ψ).tsubst2 a01 a11)
        (.el ((((r.dsubst ρ).tsubst (TSub.lift2 σ2)).dsubst ψ).tsubst2 a02 a12)) Rx := by
      simpa only [R1, Ty.dsubst, Ty.tsubst2, Ty.tsubst, Tm.tsubst2, Tm.tsubst_dsubst_comm,
        Tm.dsubst_comp, TSub.dsubst_lift2] using hRx
    have hRx1 := semTyAt_step_right
      (T2 := (((Ty.el ((Tm.lift r |>.dsubst ρ).tsubst (TSub.lift2 σ2))).dsubst ψ).tsubst2 a02 a12))
      (semTyAt_mono (Nat.le_trans (Nat.le_max_right l1.eval0 l2.eval0) (Nat.le_succ _)) hRx0)
      fun τ => by
        simp only [Ty.dsubst, Ty.tsubst2, Ty.tsubst, Tm.dsubst, Tm.tsubst2, Tm.tsubst]
        exact .el_lift _
    have hAt : RR.at ψ a01 a11 = Rx := elRelPer_at_eq hRx1
    rwa [hAt]
  exact ⟨QuotPer S RA RR, semTyAt_steps_both (semTyAt_quot hRA' hRR)
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cQuot _ _) .refl))
    (fun _ => TySteps.head (.el_cQuot _ _) .refl)⟩

/-! ## 3. Constructors (`quotIn`, `quotEq`, `quotTrunc`) & Boundary Equalities -/

theorem tmEqOk_quotIn_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {a a' : Tm d n}
    (ha : TmEqOk S Φ Γ a a' A) :
    TmEqOk S Φ Γ (.quotIn a) (.quotIn a') (.quot A R) := by
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  obtain ⟨RA, RR, hRA, _, rfl⟩ := semTyAt_quot_inj hT
  exact QuotRel.quotIn (ha hΦ hΓ hRA)

theorem tmEqOk_quotEq_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)}
    {a0 a0' a1 a1' rel rel' : Tm d n} {r r' : Dim d}
    (ha0 : TmEqOk S Φ Γ a0 a0' A)
    (ha1 : TmEqOk S Φ Γ a1 a1' A)
    (hrel : TmEqOk S Φ Γ rel rel' (R.tsubst2 a0 a1))
    (hrr : CofEntails Φ (.ceq r r')) :
    TmEqOk S Φ Γ (.quotEq a0 a1 rel r) (.quotEq a0' a1' rel' r') (.quot A R) := by
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  obtain ⟨RA, RR, hRA, hRR, rfl⟩ := semTyAt_quot_inj hT
  have hAv := semTyAt_valid hRA
  have hRv : ∀ {m : Nat} {ψ : DSub m k} {x y : Tm m 0},
      RA.rel ψ x x → RA.rel ψ y y → PerValid S (RR.at ψ x y) :=
    fun hx hy => semTyAt_valid (hRR _ hx hy)
  have ha0' : RA.rel DSub.id ((a0.dsubst ρ).tsubst σ1) ((a0'.dsubst ρ).tsubst σ2) := ha0 hΦ hΓ hRA
  have ha1' : RA.rel DSub.id ((a1.dsubst ρ).tsubst σ1) ((a1'.dsubst ρ).tsubst σ2) := ha1 hΦ hΓ hRA
  have hR1 : SemTyAt S l (((R.tsubst2 a0 a1).dsubst ρ).tsubst σ1)
      (((R.tsubst2 a0 a1).dsubst ρ).tsubst σ2)
      (RR.at DSub.id ((a0.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ1)) := by
    have ha0L := (tmEqOk_refl_left ha0) hΦ hΓ hRA
    have ha1L := (tmEqOk_refl_left ha1) hΦ hΓ hRA
    have h0 := hRR DSub.id ha0L ha1L
    rwa [Ty.dsubst_id, Ty.dsubst_id, ← ty_eval_tsubst2, ← ty_eval_tsubst2] at h0
  have hrel' : RR.rel DSub.id ((a0.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ1)
      ((rel.dsubst ρ).tsubst σ1) ((rel'.dsubst ρ).tsubst σ2) := by
    have h0 := hrel hΦ hΓ hR1
    simpa only [RelPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
  have hEq : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  simp only [Tm.dsubst, Tm.tsubst, ← hEq]
  exact quotEq_ok hAv hRv (r.subst ρ) ha0' ha1' hrel'

theorem tmEqOk_quotEq_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {a0 a1 rel : Tm d n}
    (ha0 : TermOk S Φ Γ a0 A) :
    TmEqOk S Φ Γ (.quotEq a0 a1 rel .zero) (.quotIn a0) (.quot A R) := by
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  obtain ⟨RA, RR, hRA, hRR, rfl⟩ := semTyAt_quot_inj hT
  have hAv := semTyAt_valid hRA
  have hRv : ∀ {m : Nat} {ψ : DSub m k} {x y : Tm m 0},
      RA.rel ψ x x → RA.rel ψ y y → PerValid S (RR.at ψ x y) :=
    fun hx hy => semTyAt_valid (hRR _ hx hy)
  have ha0' := ha0 hΦ hΓ hRA
  exact (quotEq_zero_eq hAv hRv (hAv.refl_left ha0')).trans (QuotRel.quotIn ha0')

theorem tmEqOk_quotEq_one {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {a0 a1 rel : Tm d n}
    (ha1 : TermOk S Φ Γ a1 A) :
    TmEqOk S Φ Γ (.quotEq a0 a1 rel .one) (.quotIn a1) (.quot A R) := by
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  obtain ⟨RA, RR, hRA, hRR, rfl⟩ := semTyAt_quot_inj hT
  have hAv := semTyAt_valid hRA
  have hRv : ∀ {m : Nat} {ψ : DSub m k} {x y : Tm m 0},
      RA.rel ψ x x → RA.rel ψ y y → PerValid S (RR.at ψ x y) :=
    fun hx hy => semTyAt_valid (hRR _ hx hy)
  have ha1' := ha1 hΦ hΓ hRA
  exact (quotEq_one_eq hAv hRv (hAv.refl_left ha1')).trans (QuotRel.quotIn ha1')

/-- Helper: extract a `PathPPer ((QuotPer S RA RR).res DSub.shift)` relation from `TmEqOk` on a
    `PathP (Quot A R).dshift x y` term. -/
private theorem quot_pathP_eval {S : Sig} {d n k l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {x y p1 p2 : Tm d n}
    {ρ : DSub k d} {σ1 σ2 : TSub k 0 n} {RA : CubPer k} {RR : RelPer k}
    (hΦ : FaceSat ρ Φ) (hΓ : CtxRel S Γ ρ σ1 σ2)
    (hQ : SemTyAt S l (((Ty.quot A R).dsubst ρ).tsubst σ1) (((Ty.quot A R).dsubst ρ).tsubst σ2)
      (QuotPer S RA RR))
    (hx : QuotRel S RA RR DSub.id ((x.dsubst ρ).tsubst σ1) ((x.dsubst ρ).tsubst σ2))
    (hy : QuotRel S RA RR DSub.id ((y.dsubst ρ).tsubst σ1) ((y.dsubst ρ).tsubst σ2))
    (hp : TmEqOk S Φ Γ p1 p2 (.pathP (Ty.quot A R).dshift x y)) :
    (PathPPer ((QuotPer S RA RR).res DSub.shift) ((x.dsubst ρ).tsubst σ1) ((y.dsubst ρ).tsubst σ1)).rel
      DSub.id ((p1.dsubst ρ).tsubst σ1) ((p2.dsubst ρ).tsubst σ2) := by
  have hQsh : SemTyAt S l
      ((((Ty.quot A R).dshift).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      ((((Ty.quot A R).dshift).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((QuotPer S RA RR).res DSub.shift) := by
    have h0 := semTyAt_dsubst DSub.shift hQ
    simpa only [Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.shift_lift, TSub.dshift] using h0
  have hPath : SemTyAt S l
      (((Ty.pathP (Ty.quot A R).dshift x y).dsubst ρ).tsubst σ1)
      (((Ty.pathP (Ty.quot A R).dshift x y).dsubst ρ).tsubst σ2)
      (PathPPer ((QuotPer S RA RR).res DSub.shift) ((x.dsubst ρ).tsubst σ1) ((y.dsubst ρ).tsubst σ1)) := by
    refine semTyAt_pathP hQsh ?_ ?_
    · simpa only [CubPer.res_rel, DSub.single_shift, QuotPer] using hx
    · simpa only [CubPer.res_rel, DSub.single_shift, QuotPer] using hy
  exact hp hΦ hΓ hPath

theorem tmEqOk_quotTrunc_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)}
    {x x' y y' p p' q q' : Tm d n} {r r' s s' : Dim d}
    (hx : TmEqOk S Φ Γ x x' (.quot A R))
    (hy : TmEqOk S Φ Γ y y' (.quot A R))
    (hp : TmEqOk S Φ Γ p p' (.pathP (Ty.quot A R).dshift x y))
    (hq : TmEqOk S Φ Γ q q' (.pathP (Ty.quot A R).dshift x y))
    (hrr : CofEntails Φ (.ceq r r')) (hss : CofEntails Φ (.ceq s s')) :
    TmEqOk S Φ Γ (.quotTrunc x y p q r s) (.quotTrunc x' y' p' q' r' s') (.quot A R) := by
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  obtain ⟨RA, RR, hRA, hRR, rfl⟩ := semTyAt_quot_inj hT
  have hAv := semTyAt_valid hRA
  have hRv : ∀ {m : Nat} {ψ : DSub m k} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
  have hx12 : QuotRel S RA RR DSub.id ((x.dsubst ρ).tsubst σ1) ((x'.dsubst ρ).tsubst σ2) := hx hΦ hΓ hT
  have hy12 : QuotRel S RA RR DSub.id ((y.dsubst ρ).tsubst σ1) ((y'.dsubst ρ).tsubst σ2) := hy hΦ hΓ hT
  have hxL : QuotRel S RA RR DSub.id ((x.dsubst ρ).tsubst σ1) ((x.dsubst ρ).tsubst σ2) :=
    (tmEqOk_refl_left hx) hΦ hΓ hT
  have hyL : QuotRel S RA RR DSub.id ((y.dsubst ρ).tsubst σ1) ((y.dsubst ρ).tsubst σ2) :=
    (tmEqOk_refl_left hy) hΦ hΓ hT
  have hp12 := quot_pathP_eval hΦ hΓ hT hxL hyL hp
  have hq12 := quot_pathP_eval hΦ hΓ hT hxL hyL hq
  have hEqR : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  have hEqS : s.subst ρ = s'.subst ρ := cofEntails_models hss ρ hΦ
  simp only [Tm.dsubst, Tm.tsubst, ← hEqR, ← hEqS]
  have hp_app : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      QuotRel S RA RR (DSub.comp τ DSub.id)
        (.papp (((p.dsubst ρ).tsubst σ1).dsubst τ) u) (.papp (((p'.dsubst ρ).tsubst σ2).dsubst τ) u) := by
    intro m τ u
    have h0 := hp12.1 τ u
    simpa only [CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id, QuotPer] using h0
  have hp10 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ DSub.id)
        (.papp (((p.dsubst ρ).tsubst σ1).dsubst τ) .zero) (((x.dsubst ρ).tsubst σ1).dsubst τ) := by
    intro m τ
    have h0 := papp_zero_eq hp12
    rw [CubPer.res_rel, DSub.single_shift] at h0
    have h1 := h0.res hAv hRv τ
    simpa only [Tm.dsubst, Dim.subst_zero] using h1
  have hp11 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ DSub.id)
        (.papp (((p.dsubst ρ).tsubst σ1).dsubst τ) .one) (((y.dsubst ρ).tsubst σ1).dsubst τ) := by
    intro m τ
    have h0 := papp_one_eq hp12
    rw [CubPer.res_rel, DSub.single_shift] at h0
    have h1 := h0.res hAv hRv τ
    simpa only [Tm.dsubst, Dim.subst_one] using h1
  have hp20 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ DSub.id)
        (.papp (((p'.dsubst ρ).tsubst σ2).dsubst τ) .zero) (((x'.dsubst ρ).tsubst σ2).dsubst τ) := by
    intro m τ
    exact (hp_app τ .zero).sym.trans ((hp10 τ).trans (hx12.res hAv hRv τ))
  have hp21 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ DSub.id)
        (.papp (((p'.dsubst ρ).tsubst σ2).dsubst τ) .one) (((y'.dsubst ρ).tsubst σ2).dsubst τ) := by
    intro m τ
    exact (hp_app τ .one).sym.trans ((hp11 τ).trans (hy12.res hAv hRv τ))
  have hq_app : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      QuotRel S RA RR (DSub.comp τ DSub.id)
        (.papp (((q.dsubst ρ).tsubst σ1).dsubst τ) u) (.papp (((q'.dsubst ρ).tsubst σ2).dsubst τ) u) := by
    intro m τ u
    have h0 := hq12.1 τ u
    simpa only [CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id, QuotPer] using h0
  have hq10 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ DSub.id)
        (.papp (((q.dsubst ρ).tsubst σ1).dsubst τ) .zero) (((x.dsubst ρ).tsubst σ1).dsubst τ) := by
    intro m τ
    have h0 := papp_zero_eq hq12
    rw [CubPer.res_rel, DSub.single_shift] at h0
    have h1 := h0.res hAv hRv τ
    simpa only [Tm.dsubst, Dim.subst_zero] using h1
  have hq11 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ DSub.id)
        (.papp (((q.dsubst ρ).tsubst σ1).dsubst τ) .one) (((y.dsubst ρ).tsubst σ1).dsubst τ) := by
    intro m τ
    have h0 := papp_one_eq hq12
    rw [CubPer.res_rel, DSub.single_shift] at h0
    have h1 := h0.res hAv hRv τ
    simpa only [Tm.dsubst, Dim.subst_one] using h1
  have hq20 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ DSub.id)
        (.papp (((q'.dsubst ρ).tsubst σ2).dsubst τ) .zero) (((x'.dsubst ρ).tsubst σ2).dsubst τ) := by
    intro m τ
    exact (hq_app τ .zero).sym.trans ((hq10 τ).trans (hx12.res hAv hRv τ))
  have hq21 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ DSub.id)
        (.papp (((q'.dsubst ρ).tsubst σ2).dsubst τ) .one) (((y'.dsubst ρ).tsubst σ2).dsubst τ) := by
    intro m τ
    exact (hq_app τ .one).sym.trans ((hq11 τ).trans (hy12.res hAv hRv τ))
  exact quotTrunc_ok hAv hRv (r.subst ρ) (s.subst ρ) hx12 hy12
    hp_app hp10 hp11 hp20 hp21 hq_app hq10 hq11 hq20 hq21

theorem tmEqOk_quotTrunc_r0 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {x y p q : Tm d n} {s : Dim d}
    (hx : TermOk S Φ Γ x (.quot A R)) (hy : TermOk S Φ Γ y (.quot A R))
    (hp : TermOk S Φ Γ p (.pathP (Ty.quot A R).dshift x y)) :
    TmEqOk S Φ Γ (.quotTrunc x y p q .zero s) (.papp p s) (.quot A R) := by
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  obtain ⟨RA, RR, hRA, hRR, rfl⟩ := semTyAt_quot_inj hT
  have hAv := semTyAt_valid hRA
  have hRv : ∀ {m : Nat} {ψ : DSub m k} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
  have hp12 := quot_pathP_eval hΦ hΓ hT (hx hΦ hΓ hT) (hy hΦ hΓ hT) hp
  have hps : QuotRel S RA RR DSub.id (.papp ((p.dsubst ρ).tsubst σ1) (s.subst ρ))
      (.papp ((p.dsubst ρ).tsubst σ2) (s.subst ρ)) := by
    have h0 := papp_ok hp12 (s.subst ρ)
    simpa only [CubPer.res_rel, dsubExt_comp_shift, QuotPer] using h0
  exact (quotTrunc_r0_eq hAv hRv hps.refl_left).trans hps

theorem tmEqOk_quotTrunc_r1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {x y p q : Tm d n} {s : Dim d}
    (hx : TermOk S Φ Γ x (.quot A R)) (hy : TermOk S Φ Γ y (.quot A R))
    (hq : TermOk S Φ Γ q (.pathP (Ty.quot A R).dshift x y)) :
    TmEqOk S Φ Γ (.quotTrunc x y p q .one s) (.papp q s) (.quot A R) := by
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  obtain ⟨RA, RR, hRA, hRR, rfl⟩ := semTyAt_quot_inj hT
  have hAv := semTyAt_valid hRA
  have hRv : ∀ {m : Nat} {ψ : DSub m k} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
  have hq12 := quot_pathP_eval hΦ hΓ hT (hx hΦ hΓ hT) (hy hΦ hΓ hT) hq
  have hqs : QuotRel S RA RR DSub.id (.papp ((q.dsubst ρ).tsubst σ1) (s.subst ρ))
      (.papp ((q.dsubst ρ).tsubst σ2) (s.subst ρ)) := by
    have h0 := papp_ok hq12 (s.subst ρ)
    simpa only [CubPer.res_rel, dsubExt_comp_shift, QuotPer] using h0
  exact (quotTrunc_r1_eq hAv hRv hqs.refl_left).trans hqs

theorem tmEqOk_quotTrunc_s0 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {x y p q : Tm d n} {r : Dim d}
    (hx : TermOk S Φ Γ x (.quot A R)) (hy : TermOk S Φ Γ y (.quot A R))
    (hp : TermOk S Φ Γ p (.pathP (Ty.quot A R).dshift x y))
    (hq : TermOk S Φ Γ q (.pathP (Ty.quot A R).dshift x y)) :
    TmEqOk S Φ Γ (.quotTrunc x y p q r .zero) x (.quot A R) := by
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  obtain ⟨RA, RR, hRA, hRR, rfl⟩ := semTyAt_quot_inj hT
  have hAv := semTyAt_valid hRA
  have hRv : ∀ {m : Nat} {ψ : DSub m k} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
  have hx12 := hx hΦ hΓ hT
  have hy12 := hy hΦ hΓ hT
  have hp12 := quot_pathP_eval hΦ hΓ hT hx12 hy12 hp
  have hq12 := quot_pathP_eval hΦ hΓ hT hx12 hy12 hq
  have hp0 : ∀ {m : Nat} (τ : DSub m k), QuotRel S RA RR (DSub.comp τ DSub.id)
      (.papp (((p.dsubst ρ).tsubst σ1).dsubst τ) .zero) (((x.dsubst ρ).tsubst σ1).dsubst τ) := fun τ => by
    have h0 := papp_zero_eq hp12
    rw [CubPer.res_rel, DSub.single_shift] at h0
    simpa only [Tm.dsubst, Dim.subst_zero] using h0.res hAv hRv τ
  have hq0 : ∀ {m : Nat} (τ : DSub m k), QuotRel S RA RR (DSub.comp τ DSub.id)
      (.papp (((q.dsubst ρ).tsubst σ1).dsubst τ) .zero) (((x.dsubst ρ).tsubst σ1).dsubst τ) := fun τ => by
    have h0 := papp_zero_eq hq12
    rw [CubPer.res_rel, DSub.single_shift] at h0
    simpa only [Tm.dsubst, Dim.subst_zero] using h0.res hAv hRv τ
  exact (quotTrunc_s0_eq hAv hRv (r.subst ρ) hx12.refl_left hp0 hq0).trans hx12

theorem tmEqOk_quotTrunc_s1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {x y p q : Tm d n} {r : Dim d}
    (hx : TermOk S Φ Γ x (.quot A R)) (hy : TermOk S Φ Γ y (.quot A R))
    (hp : TermOk S Φ Γ p (.pathP (Ty.quot A R).dshift x y))
    (hq : TermOk S Φ Γ q (.pathP (Ty.quot A R).dshift x y)) :
    TmEqOk S Φ Γ (.quotTrunc x y p q r .one) y (.quot A R) := by
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  obtain ⟨RA, RR, hRA, hRR, rfl⟩ := semTyAt_quot_inj hT
  have hAv := semTyAt_valid hRA
  have hRv : ∀ {m : Nat} {ψ : DSub m k} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
  have hx12 := hx hΦ hΓ hT
  have hy12 := hy hΦ hΓ hT
  have hp12 := quot_pathP_eval hΦ hΓ hT hx12 hy12 hp
  have hq12 := quot_pathP_eval hΦ hΓ hT hx12 hy12 hq
  have hp1 : ∀ {m : Nat} (τ : DSub m k), QuotRel S RA RR (DSub.comp τ DSub.id)
      (.papp (((p.dsubst ρ).tsubst σ1).dsubst τ) .one) (((y.dsubst ρ).tsubst σ1).dsubst τ) := fun τ => by
    have h0 := papp_one_eq hp12
    rw [CubPer.res_rel, DSub.single_shift] at h0
    simpa only [Tm.dsubst, Dim.subst_one] using h0.res hAv hRv τ
  have hq1 : ∀ {m : Nat} (τ : DSub m k), QuotRel S RA RR (DSub.comp τ DSub.id)
      (.papp (((q.dsubst ρ).tsubst σ1).dsubst τ) .one) (((y.dsubst ρ).tsubst σ1).dsubst τ) := fun τ => by
    have h0 := papp_one_eq hq12
    rw [CubPer.res_rel, DSub.single_shift] at h0
    simpa only [Tm.dsubst, Dim.subst_one] using h0.res hAv hRv τ
  exact (quotTrunc_s1_eq hAv hRv (r.subst ρ) hy12.refl_left hp1 hq1).trans hy12

/-! ## 4. Coercion (`coeQuot`) & Kan Composition (`com_quot`) -/

/-- Helper: evaluate a `Quot A R` line along `DSub.lift ρ` and extract `(RA, RR, hRA, hRR)`. -/
private theorem quot_line_sem {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty (d + 1) n} {R R' : Ty (d + 1) (n + 2)}
    (hA : TyEqOk S Φ.dshift Γ.dshift A A')
    (hR : TyEqOk S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R R')
    {ρ : DSub k d} {σ1 σ2 : TSub k 0 n}
    (hΦ : FaceSat ρ Φ) (hΓ : CtxRel S Γ ρ σ1 σ2) :
    ∃ (l : Nat) (RA : CubPer (k + 1)) (RR : RelPer (k + 1)),
      SemTyAt S l ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
                  ((A'.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) RA ∧
      (∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
        RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
        SemTyAt S l
          ((((R.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ1))).dsubst ψ).tsubst2 a01 a11)
          ((((R'.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ2))).dsubst ψ).tsubst2 a02 a12)
          (RR.at ψ a01 a11)) ∧
      SemTyAt S l (((Ty.quot A R).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
                  (((Ty.quot A' R').dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
                  (QuotPer S RA RR) := by
  obtain ⟨lQ, hQ⟩ := tyEqOk_quot hA hR
  obtain ⟨TQ, hTQ⟩ := hQ (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
  obtain ⟨RA, RR, hRA, hRR, rfl⟩ := semTyAt_quot_inj hTQ
  exact ⟨lQ, RA, RR, hRA, hRR, hTQ⟩

theorem tmEqOk_coeQuot_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty (d + 1) n} {R R' : Ty (d + 1) (n + 2)}
    {r1 r2 r1' r2' : Dim d} {b1 b2 : Tm d n}
    (hA : TyEqOk S Φ.dshift Γ.dshift A A')
    (hR : TyEqOk S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R R')
    (hrr : CofEntails Φ (.ceq r1 r2)) (hrr' : CofEntails Φ (.ceq r1' r2'))
    (hb : TmEqOk S Φ Γ b1 b2 (.quot (A.dsubst1 r1) (R.dsubst1 r1))) :
    TmEqOk S Φ Γ (.coeQuot A R r1 r1' b1) (.coeQuot A' R' r2 r2' b2)
      (.quot (A.dsubst1 r1') (R.dsubst1 r1')) := by
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_line_sem hA hR hΦ hΓ
  obtain ⟨lQ1, RA1, RR1, _, _, hQ1⟩ := quot_line_sem (tyEqOk_refl_left hA) (tyEqOk_refl_left hR) hΦ hΓ
  let lm := max lQ lQ1
  have hQ_m := semTyAt_mono (Nat.le_max_left lQ lQ1) hQ
  have hQ1_m := semTyAt_mono (Nat.le_max_right lQ lQ1) hQ1
  have hEqQ : QuotPer S RA1 RR1 = QuotPer S RA RR := semTyAt_unique_left hQ1_m hQ_m
  rw [hEqQ] at hQ1_m
  have hQr1 : SemTyAt S lm
      (((Ty.quot (A.dsubst1 r1) (R.dsubst1 r1)).dsubst ρ).tsubst σ1)
      (((Ty.quot (A.dsubst1 r1) (R.dsubst1 r1)).dsubst ρ).tsubst σ2)
      ((QuotPer S RA RR).res (DSub.single (r1.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r1.subst ρ)) hQ1_m
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, Ty.dsubst1] using h0
  have hQr1' : SemTyAt S lm
      (((Ty.quot (A.dsubst1 r1') (R.dsubst1 r1')).dsubst ρ).tsubst σ1)
      (((Ty.quot (A.dsubst1 r1') (R.dsubst1 r1')).dsubst ρ).tsubst σ2)
      ((QuotPer S RA RR).res (DSub.single (r1'.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r1'.subst ρ)) hQ1_m
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, Ty.dsubst1] using h0
  have hEqT : T = (QuotPer S RA RR).res (DSub.single (r1'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) hT)
      (semTyAt_mono (Nat.le_max_right l lm) hQr1')
  subst T
  have hb' : QuotRel S RA RR (DSub.single (r1.subst ρ)) ((b1.dsubst ρ).tsubst σ1) ((b2.dsubst ρ).tsubst σ2) := by
    have h0 := hb hΦ hΓ hQr1
    rwa [CubPer.res_rel_id] at h0
  have hEq1 : r1.subst ρ = r2.subst ρ := cofEntails_models hrr ρ hΦ
  have hEq2 : r1'.subst ρ = r2'.subst ρ := cofEntails_models hrr' ρ hΦ
  simp only [Tm.dsubst, Tm.tsubst, ← hEq1, ← hEq2]
  have hAv := semTyAt_valid hRA
  have hKA : KanTy S lQ _ _ RA := semTyAt_kanTy lQ hRA
  have hKR : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      KanTy S lQ
        ((((R.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ1))).dsubst ψ).tsubst2 a01 a11)
        ((((R'.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ2))).dsubst ψ).tsubst2 a02 a12)
        (RR.at ψ a01 a11) := fun {_} ψ {_ _ _ _} ha0 ha1 => semTyAt_kanTy lQ (hRR ψ ha0 ha1)
  have hRes := coeQuot_ok hRA hKA hRR hKR (σ := DSub.id)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_left hRA)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_right hRA)
    (fun {_} ψ {_ _ _ _} ha0 ha1 => by
      rw [DSub.comp_id] at ha0 ha1 ⊢
      have h12 := hRR ψ ha0 ha1
      have h22 := hRR ψ (hAv.refl_right ha0) (hAv.refl_right ha1)
      have hEqR := semTyAt_unique_right h12 h22
      rw [← hEqR] at h22
      exact semTyAt_trans h12 (semTyAt_sym h22))
    (fun {_} ψ {_ _ _ _} ha0 ha1 => by
      rw [DSub.comp_id] at ha0 ha1 ⊢
      have h11 := hRR ψ (hAv.refl_left ha0) (hAv.refl_left ha1)
      have h12 := hRR ψ ha0 ha1
      exact semTyAt_trans (semTyAt_sym h11) h12)
    (r1.subst ρ) (r1'.subst ρ) (by rw [DSub.comp_id]; exact hb')
  rw [DSub.comp_id] at hRes
  rwa [CubPer.res_rel_id]

theorem tmEqOk_coeQuot_refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' : Dim d} {b : Tm d n}
    (hrr : CofEntails Φ (.ceq r r'))
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hR : TyOk S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R)
    (hb : TermOk S Φ Γ b (.quot (A.dsubst1 r) (R.dsubst1 r))) :
    TmEqOk S Φ Γ (.coeQuot A R r r' b) b (.quot (A.dsubst1 r') (R.dsubst1 r')) := by
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  have hTv := semTyAt_valid hT
  have hEq : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  have hT_r : SemTyAt S l
      (((Ty.quot (A.dsubst1 r) (R.dsubst1 r)).dsubst ρ).tsubst σ1)
      (((Ty.quot (A.dsubst1 r) (R.dsubst1 r)).dsubst ρ).tsubst σ2) T := by
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, hEq] using hT
  have hb12 := hb hΦ hΓ hT_r
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_line_sem hA hR hΦ (ctxRel_refl_left hΓ)
  have hAv := semTyAt_valid hRA
  have hRv : ∀ {m : Nat} {ψ : DSub m (k + 1)} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
  have hQr' : SemTyAt S lQ
      (((Ty.quot (A.dsubst1 r') (R.dsubst1 r')).dsubst ρ).tsubst σ1)
      (((Ty.quot (A.dsubst1 r') (R.dsubst1 r')).dsubst ρ).tsubst σ1)
      ((QuotPer S RA RR).res (DSub.single (r'.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r'.subst ρ)) hQ
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, Ty.dsubst1] using h0
  have hEqT : T = (QuotPer S RA RR).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lQ) (semTyAt_refl_left hT))
      (semTyAt_mono (Nat.le_max_right l lQ) hQr')
  subst T
  have hb11 : QuotRel S RA RR (DSub.single (r.subst ρ)) ((b.dsubst ρ).tsubst σ1) ((b.dsubst ρ).tsubst σ1) := by
    have h0 := hTv.refl_left hb12
    rw [CubPer.res_rel_id, ← hEq] at h0
    exact h0
  have hCoe := coeQuot_refl_eq hAv hRv (σ := DSub.id)
    (A := (A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
    (R := (R.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ1)))
    hEq (by rw [DSub.comp_id]; exact hb11)
  rw [DSub.comp_id] at hCoe
  have hCoe' : ((QuotPer S RA RR).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.coeQuot A R r r' b).dsubst ρ).tsubst σ1) ((b.dsubst ρ).tsubst σ1) := by
    rwa [CubPer.res_rel_id]
  exact hTv.trans hCoe' hb12

theorem tmEqOk_coeQuot_quotIn {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' : Dim d} {a : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hR : TyOk S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R)
    (ha : TermOk S Φ Γ a (A.dsubst1 r)) :
    TmEqOk S Φ Γ (.coeQuot A R r r' (.quotIn a)) (.quotIn (Tm.coe A r r' a))
      (.quot (A.dsubst1 r') (R.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.coeQuot A R r r' (.quotIn a)) (.quot (A.dsubst1 r') (R.dsubst1 r')) :=
    tmEqOk_coeQuot_cong hA hR (CofEntails.refl r) (CofEntails.refl r') (tmEqOk_quotIn_cong ha)
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  have hTv := semTyAt_valid hT
  have h12 := hCong hΦ hΓ hT
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_line_sem hA hR hΦ hΓ2
  have hRAr : SemTyAt S lQ (((A.dsubst1 r).dsubst ρ).tsubst σ2) (((A.dsubst1 r).dsubst ρ).tsubst σ2)
      (RA.res (DSub.single (r.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hRA
  have hQr' : SemTyAt S lQ
      (((Ty.quot (A.dsubst1 r') (R.dsubst1 r')).dsubst ρ).tsubst σ2)
      (((Ty.quot (A.dsubst1 r') (R.dsubst1 r')).dsubst ρ).tsubst σ2)
      ((QuotPer S RA RR).res (DSub.single (r'.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r'.subst ρ)) hQ
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, Ty.dsubst1] using h0
  have hEqT : T = (QuotPer S RA RR).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lQ) (semTyAt_refl_right hT))
      (semTyAt_mono (Nat.le_max_right l lQ) hQr')
  subst T
  have ha2 : RA.rel (DSub.single (r.subst ρ)) ((a.dsubst ρ).tsubst σ2) ((a.dsubst ρ).tsubst σ2) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using ha hΦ hΓ2 hRAr
  have hKA : KanTy S lQ _ _ RA := semTyAt_kanTy lQ hRA
  have hEq2 := coeQuot_quotIn_eq hRA hKA hRR (σ := DSub.id)
    (R := (R.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ2)))
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRA)
    (r.subst ρ) (r'.subst ρ) (by rw [DSub.comp_id]; exact ha2)
  rw [DSub.comp_id] at hEq2
  have hEq2' : ((QuotPer S RA RR).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.coeQuot A R r r' (.quotIn a)).dsubst ρ).tsubst σ2)
      (((Tm.quotIn (Tm.coe A r r' a)).dsubst ρ).tsubst σ2) := by
    rw [CubPer.res_rel_id]
    simp only [Tm.dsubst, Tm.tsubst, Tm.coe, Cof.dsubst, Dim.subst_zero, Dim.subst_one]
    exact hEq2
  exact hTv.trans h12 hEq2'

theorem tmEqOk_coeQuot_quotEq {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' s : Dim d} {a0 a1 rel : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hR : TyOk S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R)
    (ha0 : TermOk S Φ Γ a0 (A.dsubst1 r))
    (ha1 : TermOk S Φ Γ a1 (A.dsubst1 r))
    (hrel : TermOk S Φ Γ rel ((R.dsubst1 r).tsubst2 a0 a1)) :
    TmEqOk S Φ Γ (.coeQuot A R r r' (.quotEq a0 a1 rel s))
      (coeQuotEqReduct A R r r' a0 a1 rel s) (.quot (A.dsubst1 r') (R.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.coeQuot A R r r' (.quotEq a0 a1 rel s)) (.quot (A.dsubst1 r') (R.dsubst1 r')) :=
    tmEqOk_coeQuot_cong hA hR (CofEntails.refl r) (CofEntails.refl r')
      (tmEqOk_quotEq_cong ha0 ha1 hrel (CofEntails.refl s))
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  have hTv := semTyAt_valid hT
  have h12 := hCong hΦ hΓ hT
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_line_sem hA hR hΦ hΓ2
  have hRAr : SemTyAt S lQ (((A.dsubst1 r).dsubst ρ).tsubst σ2) (((A.dsubst1 r).dsubst ρ).tsubst σ2)
      (RA.res (DSub.single (r.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hRA
  have hQr' : SemTyAt S lQ
      (((Ty.quot (A.dsubst1 r') (R.dsubst1 r')).dsubst ρ).tsubst σ2)
      (((Ty.quot (A.dsubst1 r') (R.dsubst1 r')).dsubst ρ).tsubst σ2)
      ((QuotPer S RA RR).res (DSub.single (r'.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r'.subst ρ)) hQ
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, Ty.dsubst1] using h0
  have hEqT : T = (QuotPer S RA RR).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lQ) (semTyAt_refl_right hT))
      (semTyAt_mono (Nat.le_max_right l lQ) hQr')
  subst T
  have ha0_2 : RA.rel (DSub.single (r.subst ρ)) ((a0.dsubst ρ).tsubst σ2) ((a0.dsubst ρ).tsubst σ2) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using ha0 hΦ hΓ2 hRAr
  have ha1_2 : RA.rel (DSub.single (r.subst ρ)) ((a1.dsubst ρ).tsubst σ2) ((a1.dsubst ρ).tsubst σ2) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using ha1 hΦ hΓ2 hRAr
  have hRrel : SemTyAt S lQ
      ((((R.dsubst1 r).tsubst2 a0 a1).dsubst ρ).tsubst σ2)
      ((((R.dsubst1 r).tsubst2 a0 a1).dsubst ρ).tsubst σ2)
      (RR.at (DSub.single (r.subst ρ)) ((a0.dsubst ρ).tsubst σ2) ((a1.dsubst ρ).tsubst σ2)) := by
    have h0 := hRR (DSub.single (r.subst ρ)) ha0_2 ha1_2
    rwa [← Ty.dsubst1, ← ty_eval_dsubst1_lift2, ← ty_eval_tsubst2] at h0
  have hrel_2 : RR.rel (DSub.single (r.subst ρ)) ((a0.dsubst ρ).tsubst σ2) ((a1.dsubst ρ).tsubst σ2)
      ((rel.dsubst ρ).tsubst σ2) ((rel.dsubst ρ).tsubst σ2) := by
    have h0 := hrel hΦ hΓ2 hRrel
    simpa only [RelPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
  have hKA : KanTy S lQ _ _ RA := semTyAt_kanTy lQ hRA
  have hKR : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      KanTy S lQ
        ((((R.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ2))).dsubst ψ).tsubst2 a01 a11)
        ((((R.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ2))).dsubst ψ).tsubst2 a02 a12)
        (RR.at ψ a01 a11) := fun {_} ψ {_ _ _ _} hx hy => semTyAt_kanTy lQ (hRR ψ hx hy)
  have hEq2 := coeQuot_quotEq_eq hRA hKA hRR hKR (σ := DSub.id)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRA)
    (fun {_} ψ {_ _ _ _} hx hy => by
      rw [DSub.comp_id] at hx hy ⊢
      exact hRR ψ hx hy)
    (r.subst ρ) (r'.subst ρ) (s.subst ρ)
    (by rw [DSub.comp_id]; exact ha0_2)
    (by rw [DSub.comp_id]; exact ha1_2)
    (by rw [DSub.comp_id]; exact hrel_2)
  rw [DSub.comp_id] at hEq2
  have hEq2' : ((QuotPer S RA RR).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.coeQuot A R r r' (.quotEq a0 a1 rel s)).dsubst ρ).tsubst σ2)
      (((coeQuotEqReduct A R r r' a0 a1 rel s).dsubst ρ).tsubst σ2) := by
    rw [coeQuotEqReduct_dsubst, coeQuotEqReduct_tsubst, CubPer.res_rel_id]
    exact hEq2
  exact hTv.trans h12 hEq2'

theorem tmEqOk_coeQuot_quotTrunc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {t0 t1 r s : Dim d} {x y p q : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hR : TyOk S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R)
    (hx : TermOk S Φ Γ x (.quot (A.dsubst1 t0) (R.dsubst1 t0)))
    (hy : TermOk S Φ Γ y (.quot (A.dsubst1 t0) (R.dsubst1 t0)))
    (hp : TermOk S Φ Γ p (.pathP (Ty.quot (A.dsubst1 t0) (R.dsubst1 t0)).dshift x y))
    (hq : TermOk S Φ Γ q (.pathP (Ty.quot (A.dsubst1 t0) (R.dsubst1 t0)).dshift x y)) :
    TmEqOk S Φ Γ (.coeQuot A R t0 t1 (.quotTrunc x y p q r s))
      (coeQuotTruncReduct A R t0 t1 x y p q r s) (.quot (A.dsubst1 t1) (R.dsubst1 t1)) := by
  have hCong : TermOk S Φ Γ (.coeQuot A R t0 t1 (.quotTrunc x y p q r s))
      (.quot (A.dsubst1 t1) (R.dsubst1 t1)) :=
    tmEqOk_coeQuot_cong hA hR (CofEntails.refl t0) (CofEntails.refl t1)
      (tmEqOk_quotTrunc_cong hx hy hp hq (CofEntails.refl r) (CofEntails.refl s))
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  have hTv := semTyAt_valid hT
  have h12 := hCong hΦ hΓ hT
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_line_sem hA hR hΦ hΓ2
  have hAv := semTyAt_valid hRA
  have hRv : ∀ {m : Nat} {ψ : DSub m (k + 1)} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
  have hQt0 : SemTyAt S lQ
      (((Ty.quot (A.dsubst1 t0) (R.dsubst1 t0)).dsubst ρ).tsubst σ2)
      (((Ty.quot (A.dsubst1 t0) (R.dsubst1 t0)).dsubst ρ).tsubst σ2)
      (QuotPer S (RA.res (DSub.single (t0.subst ρ))) (RR.res (DSub.single (t0.subst ρ)))) := by
    have h0 := semTyAt_dsubst (DSub.single (t0.subst ρ)) hQ
    simpa only [quotPer_res, Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, Ty.dsubst1] using h0
  have hQt1 : SemTyAt S lQ
      (((Ty.quot (A.dsubst1 t1) (R.dsubst1 t1)).dsubst ρ).tsubst σ2)
      (((Ty.quot (A.dsubst1 t1) (R.dsubst1 t1)).dsubst ρ).tsubst σ2)
      ((QuotPer S RA RR).res (DSub.single (t1.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (t1.subst ρ)) hQ
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, Ty.dsubst1] using h0
  have hEqT : T = (QuotPer S RA RR).res (DSub.single (t1.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lQ) (semTyAt_refl_right hT))
      (semTyAt_mono (Nat.le_max_right l lQ) hQt1)
  subst T
  have hx2 : QuotRel S (RA.res (DSub.single (t0.subst ρ))) (RR.res (DSub.single (t0.subst ρ)))
      DSub.id ((x.dsubst ρ).tsubst σ2) ((x.dsubst ρ).tsubst σ2) := hx hΦ hΓ2 hQt0
  have hy2 : QuotRel S (RA.res (DSub.single (t0.subst ρ))) (RR.res (DSub.single (t0.subst ρ)))
      DSub.id ((y.dsubst ρ).tsubst σ2) ((y.dsubst ρ).tsubst σ2) := hy hΦ hΓ2 hQt0
  have hp2 := quot_pathP_eval hΦ hΓ2 hQt0 hx2 hy2 hp
  have hq2 := quot_pathP_eval hΦ hΓ2 hQt0 hx2 hy2 hq
  have hx2' : QuotRel S RA RR (DSub.single (t0.subst ρ)) ((x.dsubst ρ).tsubst σ2) ((x.dsubst ρ).tsubst σ2) := by
    change (QuotPer S (RA.res (DSub.single (t0.subst ρ))) (RR.res (DSub.single (t0.subst ρ)))).rel DSub.id _ _ at hx2
    rw [← quotPer_res, CubPer.res_rel, DSub.id_comp] at hx2
    exact hx2
  have hy2' : QuotRel S RA RR (DSub.single (t0.subst ρ)) ((y.dsubst ρ).tsubst σ2) ((y.dsubst ρ).tsubst σ2) := by
    change (QuotPer S (RA.res (DSub.single (t0.subst ρ))) (RR.res (DSub.single (t0.subst ρ)))).rel DSub.id _ _ at hy2
    rw [← quotPer_res, CubPer.res_rel, DSub.id_comp] at hy2
    exact hy2
  have hKA : KanTy S lQ _ _ RA := semTyAt_kanTy lQ hRA
  have hKR : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      KanTy S lQ
        ((((R.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ2))).dsubst ψ).tsubst2 a01 a11)
        ((((R.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ2))).dsubst ψ).tsubst2 a02 a12)
        (RR.at ψ a01 a11) := fun {_} ψ {_ _ _ _} ha0 ha1 => semTyAt_kanTy lQ (hRR ψ ha0 ha1)
  have hEq2 := coeQuot_quotTrunc_eq hRA hKA hRR hKR (σ := DSub.id)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRA)
    (fun {_} ψ {_ _ _ _} ha0 ha1 => by rw [DSub.comp_id] at ha0 ha1 ⊢; exact hRR ψ ha0 ha1)
    (t0.subst ρ) (t1.subst ρ) (r.subst ρ) (s.subst ρ)
    (by rw [DSub.comp_id]; exact hx2') (by rw [DSub.comp_id]; exact hy2')
    (fun τ u => by
      have h0 := hp2.1 τ u
      rw [CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id] at h0
      change (QuotPer S (RA.res (DSub.single (t0.subst ρ))) (RR.res (DSub.single (t0.subst ρ)))).rel τ _ _ at h0
      rw [← quotPer_res, CubPer.res_rel] at h0
      exact h0)
    (fun τ => by
      have h0 := papp_zero_eq hp2
      rw [CubPer.res_rel, DSub.single_shift, ← quotPer_res, CubPer.res_rel, DSub.id_comp] at h0
      have h1 := h0.res hAv hRv τ
      simpa only [Tm.dsubst, Dim.subst_zero, DSub.comp_id] using h1)
    (fun τ => by
      have h0 := papp_one_eq hp2
      rw [CubPer.res_rel, DSub.single_shift, ← quotPer_res, CubPer.res_rel, DSub.id_comp] at h0
      have h1 := h0.res hAv hRv τ
      simpa only [Tm.dsubst, Dim.subst_one, DSub.comp_id] using h1)
    (fun τ u => by
      have h0 := hq2.1 τ u
      rw [CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id] at h0
      change (QuotPer S (RA.res (DSub.single (t0.subst ρ))) (RR.res (DSub.single (t0.subst ρ)))).rel τ _ _ at h0
      rw [← quotPer_res, CubPer.res_rel] at h0
      exact h0)
    (fun τ => by
      have h0 := papp_zero_eq hq2
      rw [CubPer.res_rel, DSub.single_shift, ← quotPer_res, CubPer.res_rel, DSub.id_comp] at h0
      have h1 := h0.res hAv hRv τ
      simpa only [Tm.dsubst, Dim.subst_zero, DSub.comp_id] using h1)
    (fun τ => by
      have h0 := papp_one_eq hq2
      rw [CubPer.res_rel, DSub.single_shift, ← quotPer_res, CubPer.res_rel, DSub.id_comp] at h0
      have h1 := h0.res hAv hRv τ
      simpa only [Tm.dsubst, Dim.subst_one, DSub.comp_id] using h1)
  rw [DSub.comp_id] at hEq2
  have hEq2' : ((QuotPer S RA RR).res (DSub.single (t1.subst ρ))).rel DSub.id
      (((Tm.coeQuot A R t0 t1 (.quotTrunc x y p q r s)).dsubst ρ).tsubst σ2)
      (((coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst ρ).tsubst σ2) := by
    rw [coeQuotTruncReduct_dsubst, coeQuotTruncReduct_tsubst, CubPer.res_rel_id]
    exact hEq2
  exact hTv.trans h12 hEq2'

theorem tmEqOk_coeQuot_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)}
    {r r' s s' : Dim d} {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hR : TyOk S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R)
    (hv : TermOk S (ψ.dshift :: Φ.dshift) Γ.dshift v (.quot (A.dsubst1 r).dshift (R.dsubst1 r).dshift))
    (hc : TermOk S Φ Γ c (.quot (A.dsubst1 r) (R.dsubst1 r)))
    (hbd : TmEqOk S (ψ :: Φ) Γ (v.dsubst1 s) c (.quot (A.dsubst1 r) (R.dsubst1 r))) :
    TmEqOk S Φ Γ (.coeQuot A R r r' (.fhcom (.quot (A.dsubst1 r) (R.dsubst1 r)) s s' ψ v c))
      (coeQuotFhcomReduct A R r r' s s' ψ v c) (.quot (A.dsubst1 r') (R.dsubst1 r')) := by
  have hQ_r : TyOk S Φ Γ (.quot (A.dsubst1 r) (R.dsubst1 r)) := by
    have h0 := tyOk_dsubst1 r (tyEqOk_quot hA hR)
    simpa only [Ty.dsubst1, Ty.dsubst] using h0
  have hFh : TermOk S Φ Γ (.fhcom (.quot (A.dsubst1 r) (R.dsubst1 r)) s s' ψ v c)
      (.quot (A.dsubst1 r) (R.dsubst1 r)) :=
    tmEqOk_fhcom_cong rfl rfl hQ_r
      (CofEntails.refl s) (CofEntails.refl s') ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hv hc hbd
  have hCong : TermOk S Φ Γ (.coeQuot A R r r' (.fhcom (.quot (A.dsubst1 r) (R.dsubst1 r)) s s' ψ v c))
      (.quot (A.dsubst1 r') (R.dsubst1 r')) :=
    tmEqOk_coeQuot_cong hA hR (CofEntails.refl r) (CofEntails.refl r') hFh
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  have hTv := semTyAt_valid hT
  have h12 := hCong hΦ hΓ hT
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_line_sem hA hR hΦ hΓ2
  have hQr : SemTyAt S lQ
      (((Ty.quot (A.dsubst1 r) (R.dsubst1 r)).dsubst ρ).tsubst σ2)
      (((Ty.quot (A.dsubst1 r) (R.dsubst1 r)).dsubst ρ).tsubst σ2)
      ((QuotPer S RA RR).res (DSub.single (r.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r.subst ρ)) hQ
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, Ty.dsubst1] using h0
  have hQr' : SemTyAt S lQ
      (((Ty.quot (A.dsubst1 r') (R.dsubst1 r')).dsubst ρ).tsubst σ2)
      (((Ty.quot (A.dsubst1 r') (R.dsubst1 r')).dsubst ρ).tsubst σ2)
      ((QuotPer S RA RR).res (DSub.single (r'.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r'.subst ρ)) hQ
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, Ty.dsubst1] using h0
  have hEqT : T = (QuotPer S RA RR).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lQ) (semTyAt_refl_right hT))
      (semTyAt_mono (Nat.le_max_right l lQ) hQr')
  subst T
  have hKA : KanTy S lQ _ _ RA := semTyAt_kanTy lQ hRA
  have hKR : ∀ {m : Nat} (φ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel φ a01 a02 → RA.rel φ a11 a12 →
      KanTy S lQ
        ((((R.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ2))).dsubst φ).tsubst2 a01 a11)
        ((((R.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ2))).dsubst φ).tsubst2 a02 a12)
        (RR.at φ a01 a11) := fun {_} φ {_ _ _ _} ha0 ha1 => semTyAt_kanTy lQ (hRR φ ha0 ha1)
  have hEq2 := coeQuot_fhcom_eq hRA hKA hRR hKR (σ := DSub.id)
    (X := ((A.dsubst1 r).dsubst ρ).tsubst σ2)
    (Y := ((R.dsubst1 r).dsubst ρ).tsubst (TSub.lift2 σ2))
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRA)
    (fun {_} φ {_ _ _ _} ha0 ha1 => by rw [DSub.comp_id] at ha0 ha1 ⊢; exact hRR φ ha0 ha1)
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
      have hTy' : SemTyAt S lQ
          (((Ty.quot (A.dsubst1 r).dshift (R.dsubst1 r).dshift).dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2))
          (((Ty.quot (A.dsubst1 r).dshift (R.dsubst1 r).dshift).dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2))
          (((QuotPer S RA RR).res (DSub.single (r.subst ρ))).res τ) := by
        have h0 := semTyAt_dsubst τ hQr
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at h0
        simpa only [Ty.dsubst, Ty.tsubst, Ty.dshift, Ty.dsubst_comp, DSub.comp_assoc, dsubExt_comp_shift] using h0
      have h0 := hv hΦ' hΓ' hTy'
      have hE : (v.dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2) =
          ((v.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst (dsubExt τ u) := by
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, dsubExt_comp_lift]
        congr 1; funext x
        simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsub_dsubExt_comp_shift]
      rw [hE, CubPer.res_rel_id, CubPer.res_rel] at h0
      rwa [DSub.comp_id])
    (by
      have h0 := hc hΦ hΓ2 hQr
      rw [CubPer.res_rel_id] at h0
      rwa [DSub.comp_id])
    (fun {m} τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hQτ := semTyAt_dsubst τ hQr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hQτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hQτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1, CubPer.res_rel_id, CubPer.res_rel] at h0
      rwa [DSub.comp_id])
  rw [DSub.comp_id] at hEq2
  have hEq2' : ((QuotPer S RA RR).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.coeQuot A R r r' (.fhcom (.quot (A.dsubst1 r) (R.dsubst1 r)) s s' ψ v c)).dsubst ρ).tsubst σ2)
      (((coeQuotFhcomReduct A R r r' s s' ψ v c).dsubst ρ).tsubst σ2) := by
    rw [coeQuotFhcomReduct_dsubst, coeQuotFhcomReduct_tsubst, CubPer.res_rel_id]
    exact hEq2
  exact hTv.trans h12 hEq2'

theorem tmEqOk_com_quot {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)}
    {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hR : TyOk S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R)
    (hu : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift u (.quot A R))
    (hb : TermOk S Φ Γ b (.quot (A.dsubst1 r) (R.dsubst1 r)))
    (hbd : TmEqOk S (φ :: Φ) Γ (u.dsubst1 r) b (.quot (A.dsubst1 r) (R.dsubst1 r))) :
    TmEqOk S Φ Γ (.com (.quot A R) r r' φ u b) (comQuotReduct A R r r' φ u b)
      (.quot (A.dsubst1 r') (R.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.com (.quot A R) r r' φ u b) (.quot (A.dsubst1 r') (R.dsubst1 r')) := by
    have h0 : TermOk S Φ Γ (.com (.quot A R) r r' φ u b) ((Ty.quot A R).dsubst1 r') :=
      tmEqOk_com_cong (tyEqOk_quot hA hR) (CofEntails.refl r) (CofEntails.refl r')
        ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hu hb hbd
    intro k ρ σ1 σ2 hΦ hΓ l T hT
    exact h0 hΦ hΓ (by simpa only [Ty.dsubst1, Ty.dsubst] using hT)
  intro k ρ σ1 σ2 hΦ hΓ l T hT
  have hTv := semTyAt_valid hT
  have h12 := hCong hΦ hΓ hT
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_line_sem hA hR hΦ hΓ2
  have hQr' : SemTyAt S lQ
      (((Ty.quot (A.dsubst1 r') (R.dsubst1 r')).dsubst ρ).tsubst σ2)
      (((Ty.quot (A.dsubst1 r') (R.dsubst1 r')).dsubst ρ).tsubst σ2)
      ((QuotPer S RA RR).res (DSub.single (r'.subst ρ))) := by
    have h0 := semTyAt_dsubst (DSub.single (r'.subst ρ)) hQ
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, Ty.dsubst1] using h0
  have hEqT : T = (QuotPer S RA RR).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lQ) (semTyAt_refl_right hT))
      (semTyAt_mono (Nat.le_max_right l lQ) hQr')
  subst T
  have hEq2 := semTyAt_com_quot_eq hRA hRR (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((u.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hQτ := semTyAt_dsubst (DSub.lift τ) hQ
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.lift_comp, TSub.dsubst_dshift] at hQτ
      have h0 := hu (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hQτ
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm,
        CubPer.res_rel_id] at h0
      exact h0)
    (by
      have hQr := semTyAt_dsubst (DSub.single (r.subst ρ)) hQ
      have hQr' : SemTyAt S lQ
          (((Ty.quot (A.dsubst1 r) (R.dsubst1 r)).dsubst ρ).tsubst σ2)
          (((Ty.quot (A.dsubst1 r) (R.dsubst1 r)).dsubst ρ).tsubst σ2)
          ((QuotPer S RA RR).res (DSub.single (r.subst ρ))) := by
        simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, Ty.dsubst1] using hQr
      have h0 := hb hΦ hΓ2 hQr'
      rwa [CubPer.res_rel_id] at h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hQr := semTyAt_dsubst (DSub.single (r.subst ρ)) hQ
      have hQr' : SemTyAt S lQ
          (((Ty.quot (A.dsubst1 r) (R.dsubst1 r)).dsubst ρ).tsubst σ2)
          (((Ty.quot (A.dsubst1 r) (R.dsubst1 r)).dsubst ρ).tsubst σ2)
          ((QuotPer S RA RR).res (DSub.single (r.subst ρ))) := by
        simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, ty_eval_dsubst1_lift2, Ty.dsubst1] using hQr
      have hQrτ := semTyAt_dsubst τ hQr'
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hQrτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hQrτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1, CubPer.res_rel_id] at h0
      exact h0)
  rw [comQuotReduct_dsubst, comQuotReduct_tsubst]
  have hEq2' : ((QuotPer S RA RR).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.com (.quot A R) r r' φ u b).dsubst ρ).tsubst σ2)
      (comQuotReduct ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((R.dsubst (DSub.lift ρ)).tsubst (TSub.lift2 (TSub.dshift σ2)))
        (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
        ((u.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)) := by
    rwa [CubPer.res_rel_id]
  exact hTv.trans h12 hEq2'

end Feijoa.Model
