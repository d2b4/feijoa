import Feijoa.Model.Kan.Base

/-!
# Dependent Kan Composition for `Pi`, `Sigma`, and `PathP` (`Feijoa.Model.Kan.PiSigmaPath`)
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 4. Dependent Kan Composition for `Pi`, `Sigma`, and `PathP` -/

/-- Dimension substitution identity: `DSub.comp (DSub.single s.dshift) DSub.swap01 = DSub.lift (DSub.single s)`. -/
theorem dsub_single_dshift_swap01 {k : Nat} (s : Dim k) :
    DSub.comp (DSub.single s.dshift) DSub.swap01 = DSub.lift (DSub.single s) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · rfl

/-- Dimension substitution identity: `DSub.comp (DSub.lift ρ) DSub.wk1 = DSub.lift (DSub.comp ρ DSub.shift)`. -/
theorem dsub_lift_comp_wk1 {m k : Nat} (ρ : DSub m (k + 1)) :
    DSub.comp (DSub.lift ρ) DSub.wk1 = DSub.lift (DSub.comp ρ DSub.shift) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- `DSub.comp (DSub.single r) (DSub.comp (DSub.lift ρ) DSub.wk1) = DSub.comp (DSub.single r) (DSub.lift (DSub.comp ρ DSub.shift))`. -/
theorem dsub_single_lift_comp_wk1 {m k : Nat} (ρ : DSub m (k + 1)) (r : Dim m) :
    DSub.comp (DSub.single r) (DSub.comp (DSub.lift ρ) DSub.wk1) =
    DSub.comp (DSub.single r) (DSub.lift (DSub.comp ρ DSub.shift)) := by
  rw [dsub_lift_comp_wk1]

/-- `FamPer.at` commutes with restriction `CubPer.res`. -/
theorem famPer_at_res {d k m : Nat} (RB : FamPer d) (ψ : DSub k d) (τ : DSub m k) (a : Tm k 0) :
    (RB.at ψ a).res τ = RB.at (DSub.comp τ ψ) (a.dsubst τ) := by
  ext p ρ u1 u2
  simp only [CubPer.res_rel, FamPer.at_rel, DSub.comp_assoc, Tm.dsubst_comp]

/-- `Ty.tshift` cancelled by `TSub.single`. -/
theorem ty_tshift_tsubst_single {d : Nat} (A : Ty d 0) (u : Tm d 0) :
    A.tshift.tsubst (TSub.single u) = A :=
  Ty.tsubst1_tshift A u

/-- Substituting `s` into `Tm.coe (P.dsubst DSub.wk1) r.dshift (.var 0) u.dshift` yields `Tm.coe P r s u`. -/
theorem coe_wk1_dsubst1 {d : Nat} (P : Ty (d + 1) 0) (r s : Dim d) (u : Tm d 0) :
    (Tm.coe (P.dsubst DSub.wk1) r.dshift (.var 0) u.dshift).dsubst1 s =
    Tm.coe P r s u := by
  simp only [Tm.coe, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1, Ty.dsubst_id,
    Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id, Dim.subst_var, Dim.subst_zero,
    Dim.subst_one, Cof.cbot, Cof.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id]
  rfl

/-- Substituting `u` into the `lam`-body of `comPiReduct`. -/
theorem comPiReduct_body_tsubst1 {d : Nat} (P : Ty (d + 1) 0) (Q : Ty (d + 1) 1)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b u : Tm d 0) :
    (Tm.com (Q.tsubst (TSub.replace0 (Tm.coe (P.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
      r r' φ
      (.app t.tshift (Tm.coe (P.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
      (.app b.tshift (Tm.coe P.tshift r' r (.var 0)))).tsubst1 u =
    Tm.com (Q.tsubst1 (Tm.coe (P.dsubst DSub.wk1) r'.dshift (.var 0) u.dshift))
      r r' φ
      (.app t (Tm.coe (P.dsubst DSub.wk1) r'.dshift (.var 0) u.dshift))
      (.app b (Tm.coe P r' r u)) := by
  have h1 : (Tm.coe (P.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)).tsubst1 u.dshift =
      Tm.coe (P.dsubst DSub.wk1) r'.dshift (.var 0) u.dshift := by
    simp only [Tm.coe, Tm.tsubst1, Tm.tsubst, Ty.tshift, Ty.dsubst_tren_comm,
      tsub_dshift_single, TSub.single, Fin.cases_zero]
    rw [← Ty.tshift, ty_tshift_tsubst_single]
  have h2 : (Tm.coe P.tshift r' r (.var 0)).tsubst1 u = Tm.coe P r' r u := by
    simp only [Tm.coe, Tm.tsubst1, Tm.tsubst, tsub_dshift_single, TSub.single, Fin.cases_zero]
    rw [ty_tshift_tsubst_single]
  rw [Tm.tsubst1, Tm.tsubst, ty_tsubst_replace0_dshift_single, h1,
    Tm.tsubst, Tm.tsubst, tsub_dshift_single,
    ← Tm.tsubst1, ← Tm.tsubst1, Tm.tsubst1_tshift, h1,
    ← Tm.tsubst1, ← Tm.tsubst1, Tm.tsubst1_tshift, h2]

/-- Cast a `PiPer` relation along an equality of cube maps without unfolding `{m}`. -/
theorem piPer_rel_cast {d k : Nat} {RA : CubPer d} {RB : FamPer d} {ψ1 ψ2 : DSub k d}
    {f1 f2 : Tm k 0} (hψ : ψ1 = ψ2) (h : (PiPer RA RB).rel ψ1 f1 f2) :
    (PiPer RA RB).rel ψ2 f1 f2 :=
  hψ ▸ h

/-- `Pi` is `KanTy`. -/
theorem kanTy_pi {S : Sig} {l d : Nat} {T1 T2 A10 A20 : Ty d 0} {B10 B20 : Ty d 1}
    {RA : CubPer d} {RB : FamPer d}
    (hA0 : SemTyAt S l A10 A20 RA)
    (hB0 : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (hKanA0 : KanTy S l A10 A20 RA)
    (hKanB0 : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      KanTy S l ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ∃ (X1 X2 : Ty k 0) (Y1 Y2 : Ty k 1),
      TySteps S (T1.dsubst ψ) (.pi X1 Y1) ∧ TySteps S (T2.dsubst ψ) (.pi X2 Y2) ∧
      SemTyAt S l X1 (A10.dsubst ψ) (RA.res ψ) ∧ SemTyAt S l X2 (A20.dsubst ψ) (RA.res ψ) ∧
      (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
        SemTyAt S l ((Y1.dsubst τ).tsubst1 a) (((B10.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a)) ∧
      (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
        SemTyAt S l ((Y2.dsubst τ).tsubst1 a) (((B20.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a))) :
    KanTy S l T1 T2 (PiPer RA RB) := by
  have hAv0 : PerValid S RA := semTyAt_valid hA0
  have hBv0 : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1) :=
    fun ha => semTyAt_valid (hB0 _ ha)
  have hBeq0 : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2 :=
    fun ha => semTyAt_unique_right (hB0 _ ha) (hB0 _ (hAv0.refl_right ha))
  have hPiv0 : PerValid S (PiPer RA RB) := perValid_pi hAv0 hBv0 hBeq0
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  -- Helper: extract head decomposition of any `A ~ T1[ψ]` or `A ~ T2[ψ]`
  have hHead1Fn : ∀ {m : Nat} (ψ : DSub m d) {A : Ty m 0},
      SemTyAt S l A (T1.dsubst ψ) ((PiPer RA RB).res ψ) →
      ∃ (P : Ty m 0) (Q : Ty m 1), TySteps S A (.pi P Q) ∧
        SemTyAt S l P (A10.dsubst ψ) (RA.res ψ) ∧
        (∀ {p : Nat} (ρ : DSub p m) {a1 a2 : Tm p 0}, RA.rel (DSub.comp ρ ψ) a1 a2 →
          SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) (((B10.dsubst ψ).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ ψ) a1)) := by
    intro m ψ A hA
    obtain ⟨X1, _, Y1, _, hT1s, _, hX1, _, hY1, _⟩ := hBr ψ
    obtain ⟨P, Q, hPs, hPX, hQY⟩ := semTyAt_head_pi hA hT1s (semTyAt_refl_left hX1)
      (fun {_} ρ {_} ha => semTyAt_refl_left (hY1 ρ ha))
    refine ⟨P, Q, hPs, semTyAt_trans hPX hX1, fun {_} ρ {a1 a2} ha => ?_⟩
    have h1 := hQY ρ (by simpa only [CubPer.res_rel] using ha)
    have h2 := hY1 ρ (by simpa only [CubPer.res_rel] using hAv0.refl_right ha)
    have hEq := hBeq0 ha
    have h1' : SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) ((Y1.dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      simpa only [FamPer.res_at] using h1
    have h2' : SemTyAt S l ((Y1.dsubst ρ).tsubst1 a2) (((B10.dsubst ψ).dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      rw [hEq]; simpa only [FamPer.res_at] using h2
    exact semTyAt_trans h1' h2'
  have hHead2Fn : ∀ {m : Nat} (ψ : DSub m d) {A : Ty m 0},
      SemTyAt S l A (T2.dsubst ψ) ((PiPer RA RB).res ψ) →
      ∃ (P : Ty m 0) (Q : Ty m 1), TySteps S A (.pi P Q) ∧
        SemTyAt S l P (A20.dsubst ψ) (RA.res ψ) ∧
        (∀ {p : Nat} (ρ : DSub p m) {a1 a2 : Tm p 0}, RA.rel (DSub.comp ρ ψ) a1 a2 →
          SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) (((B20.dsubst ψ).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ ψ) a1)) := by
    intro m ψ A hA
    obtain ⟨_, X2, _, Y2, _, hT2s, _, hX2, _, hY2⟩ := hBr ψ
    obtain ⟨P, Q, hPs, hPX, hQY⟩ := semTyAt_head_pi hA hT2s (semTyAt_refl_left hX2)
      (fun {_} ρ {_} ha => semTyAt_refl_left (hY2 ρ ha))
    refine ⟨P, Q, hPs, semTyAt_trans hPX hX2, fun {_} ρ {a1 a2} ha => ?_⟩
    have h1 := hQY ρ (by simpa only [CubPer.res_rel] using ha)
    have h2 := hY2 ρ (by simpa only [CubPer.res_rel] using hAv0.refl_right ha)
    have hEq := hBeq0 ha
    have h1' : SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) ((Y2.dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      simpa only [FamPer.res_at] using h1
    have h2' : SemTyAt S l ((Y2.dsubst ρ).tsubst1 a2) (((B20.dsubst ψ).dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      rw [hEq]; simpa only [FamPer.res_at] using h2
    exact semTyAt_trans h1' h2'
  obtain ⟨P1, Q1, _, hP1, hQ1⟩ := hHead1Fn σ hA1
  obtain ⟨P2, Q2, _, hP2, hQ2⟩ := hHead2Fn σ hA2
  -- Core lemma: `comPiReduct` preserves `PiPer` for any semantically equal `(P1', Q1') ~ (P2', Q2')`
  have hReductOk :
      ∀ {m : Nat} (τ : DSub m k)
        (P1' P2' : Ty (m + 1) 0) (Q1' Q2' : Ty (m + 1) 1),
        SemTyAt S l P1' (A10.dsubst (DSub.comp (DSub.lift τ) σ)) (RA.res (DSub.comp (DSub.lift τ) σ)) →
        SemTyAt S l P2' (A20.dsubst (DSub.comp (DSub.lift τ) σ)) (RA.res (DSub.comp (DSub.lift τ) σ)) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)) {a1 a2 : Tm p 0},
          RA.rel (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1 a2 →
          SemTyAt S l ((Q1'.dsubst ρ).tsubst1 a1)
            (((B10.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1)) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)) {a1 a2 : Tm p 0},
          RA.rel (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1 a2 →
          SemTyAt S l ((Q2'.dsubst ρ).tsubst1 a1)
            (((B20.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1)) →
        (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPiReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comPiReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) := by
    intro m τ P1' P2' Q1' Q2' hP1' hP2' hQ1' hQ2'
    refine lam_ok hBv0 ?_
    intro p ρ u1 u2 hu
    let τ' : DSub p k := DSub.comp ρ τ
    have hτ'_lift : DSub.comp (DSub.lift ρ) (DSub.lift τ) = DSub.lift τ' := DSub.lift_comp ρ τ
    have hσ' : DSub.comp (DSub.lift ρ) (DSub.comp (DSub.lift τ) σ) = DSub.comp (DSub.lift τ') σ := by
      rw [DSub.comp_assoc, hτ'_lift]
    have hP1ρ : SemTyAt S l (P1'.dsubst (DSub.lift ρ)) (A10.dsubst (DSub.comp (DSub.lift τ') σ))
        (RA.res (DSub.comp (DSub.lift τ') σ)) := by
      have h0 := semTyAt_dsubst (DSub.lift ρ) hP1'
      rwa [Ty.dsubst_comp, CubPer.res_comp, hσ'] at h0
    have hP2ρ : SemTyAt S l (P2'.dsubst (DSub.lift ρ)) (A20.dsubst (DSub.comp (DSub.lift τ') σ))
        (RA.res (DSub.comp (DSub.lift τ') σ)) := by
      have h0 := semTyAt_dsubst (DSub.lift ρ) hP2'
      rwa [Ty.dsubst_comp, CubPer.res_comp, hσ'] at h0
    let back1 : Tm (p + 1) 0 :=
      Tm.coe ((P1'.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) u1.dshift
    let back2 : Tm (p + 1) 0 :=
      Tm.coe ((P2'.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) u2.dshift
    let backAtR1 : Tm p 0 := Tm.coe (P1'.dsubst (DSub.lift ρ)) (r'.subst τ') (r.subst τ') u1
    let backAtR2 : Tm p 0 := Tm.coe (P2'.dsubst (DSub.lift ρ)) (r'.subst τ') (r.subst τ') u2
    have hBack : RA.rel (DSub.comp (DSub.lift τ') σ) back1 back2 := by
      have h0 := KanTy.coe (kanTy_dsubst (DSub.comp DSub.wk1 (DSub.comp (DSub.lift τ') σ)) hKanA0)
        (by
          have h1 := semTyAt_dsubst DSub.wk1 hP1ρ
          simp only [Ty.dsubst_comp, CubPer.res_comp] at h1
          exact h1)
        (by
          have h1 := semTyAt_dsubst DSub.wk1 hP2ρ
          simp only [Ty.dsubst_comp, CubPer.res_comp] at h1
          exact h1)
        (r'.subst τ').dshift (.var 0)
        (by
          have hu' : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1 u2 := by
            simpa only [τ', DSub.comp_assoc] using hu
          have h1 := hAv0.res DSub.shift hu'
          rw [CubPer.res_rel, DSub.comp_assoc, dsub_single_dshift_wk1, ← DSub.comp_assoc,
            DSub.comp_assoc (DSub.single _), dsub_single_comp_lift, ← DSub.comp_assoc]
          simpa only [Tm.dshift, DSub.comp_assoc] using h1)
      simpa only [back1, back2, Ty.dsubst_comp, Tm.dshift, CubPer.res_rel, DSub.comp_assoc,
        dsub_single_var0_wk1, DSub.id_comp] using h0
    have hBack_r : back1.dsubst1 (r.subst τ') = backAtR1 ∧ back2.dsubst1 (r.subst τ') = backAtR2 :=
      ⟨coe_wk1_dsubst1 _ _ _ _, coe_wk1_dsubst1 _ _ _ _⟩
    have hBackAtR : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r) σ)) backAtR1 backAtR2 := by
      have h0 := hAv0.res (DSub.single (r.subst τ')) hBack
      rw [← Tm.dsubst1, ← Tm.dsubst1, hBack_r.1, hBack_r.2,
        DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc] at h0
      exact h0
    have hBack_r' : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r') σ)) (back1.dsubst1 (r'.subst τ')) u1 := by
      rw [coe_wk1_dsubst1]
      exact com_refl_eq hAv0 rfl (hAv0.refl_left (by simpa only [τ', DSub.comp_assoc] using hu))
    have hCom : (RB.at (DSub.comp (DSub.lift τ') σ) back1).rel (DSub.single (r'.subst τ'))
        (.com ((Q1'.dsubst (DSub.lift ρ)).tsubst1 back1) (r.subst τ') (r'.subst τ') (φ1.dsubst τ')
          (.app (t1.dsubst (DSub.lift τ')) back1) (.app (b1.dsubst τ') backAtR1))
        (.com ((Q2'.dsubst (DSub.lift ρ)).tsubst1 back2) (r.subst τ') (r'.subst τ') (φ2.dsubst τ')
          (.app (t2.dsubst (DSub.lift τ')) back2) (.app (b2.dsubst τ') backAtR2)) := by
      refine KanTy.at_id (hKanB0 (DSub.comp (DSub.lift τ') σ) hBack)
        (by
          have h0 := hQ1' (DSub.lift ρ) (hAv0.refl_left (by rwa [hσ']))
          rwa [Ty.dsubst_comp, hσ'] at h0)
        (by
          have h0 := hQ2' (DSub.lift ρ) (hAv0.refl_right (by rwa [hσ']))
          rw [Ty.dsubst_comp, hσ'] at h0
          rw [hBeq0 hBack]; exact h0)
        (r.subst τ') (r'.subst τ') (φ1.dsubst τ') (φ2.dsubst τ')
        (.app (t1.dsubst (DSub.lift τ')) back1) (.app (t2.dsubst (DSub.lift τ')) back2)
        (.app (b1.dsubst τ') backAtR1) (.app (b2.dsubst τ') backAtR2)
        (fun η => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ (DSub.comp η τ'))
        (fun η hη => by
          rw [cofSat_dsubst] at hη
          have hbr := hAv0.res (DSub.lift η) hBack
          rw [DSub.comp_assoc, DSub.lift_comp] at hbr
          have happ := app_ok (ht (DSub.comp η τ') hη) hbr
          simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.lift_comp, FamPer.at_rel,
            DSub.id_comp, Tm.dsubst_id, DSub.comp_assoc] using happ)
        (by
          have happ := app_ok (hPiv0.res τ' hb) hBackAtR
          have hEqR : (RB.at (DSub.comp (DSub.lift τ') σ) back1).rel (DSub.single (r.subst τ'))
              (.app (b1.dsubst τ') backAtR1) (.app (b2.dsubst τ') backAtR2) ↔
              (RB.at (DSub.comp τ' (DSub.comp (DSub.single r) σ)) backAtR1).rel DSub.id
              (.app (b1.dsubst τ') backAtR1) (.app (b2.dsubst τ') backAtR2) := by
            simp only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, DSub.comp_assoc, dsub_single_comp_lift]
            rw [← Tm.dsubst1, hBack_r.1]
          exact hEqR.mpr happ)
        (fun η hη => by
          rw [cofSat_dsubst] at hη
          have hbr := hAv0.res η hBackAtR
          rw [DSub.comp_assoc] at hbr
          have happ := app_ok (hbd (DSub.comp η τ') hη) (hAv0.refl_left hbr)
          have hGoalSub : DSub.comp (DSub.comp η (DSub.single (r.subst τ'))) (DSub.comp (DSub.lift τ') σ) =
              DSub.comp (DSub.comp η τ') (DSub.comp (DSub.single r) σ) := by
            rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_comp_lift,
              ← DSub.comp_assoc, DSub.comp_assoc]
          have hback_eq : (back1.dsubst1 (r.subst τ')).dsubst η = backAtR1.dsubst η := by rw [hBack_r.1]
          have hback_eq2 : back1.dsubst (DSub.comp η (DSub.single (r.subst τ'))) = backAtR1.dsubst η := by
            rw [← Tm.dsubst_comp, ← Tm.dsubst1, hBack_r.1]
          simp only [Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp, FamPer.at_rel, DSub.id_comp] at happ ⊢
          rw [hGoalSub, hback_eq2]
          simpa only [DSub.comp_assoc, dsub_single_comp_lift, hback_eq] using happ)
    -- Convert `RB.at ((lift τ') ∘ σ) back1` at `single (r'[τ'])` to `RB.at (ρ ∘ τ ∘ single r' ∘ σ) u1`
    have hCom' : (RB.at (DSub.comp τ' (DSub.comp (DSub.single r') σ)) (back1.dsubst1 (r'.subst τ'))).rel DSub.id
        (.com ((Q1'.dsubst (DSub.lift ρ)).tsubst1 back1) (r.subst τ') (r'.subst τ') (φ1.dsubst τ')
          (.app (t1.dsubst (DSub.lift τ')) back1) (.app (b1.dsubst τ') backAtR1))
        (.com ((Q2'.dsubst (DSub.lift ρ)).tsubst1 back2) (r.subst τ') (r'.subst τ') (φ2.dsubst τ')
          (.app (t2.dsubst (DSub.lift τ')) back2) (.app (b2.dsubst τ') backAtR2)) := by
      simp only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] at hCom ⊢
      rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1] at hCom
      exact hCom
    rw [hBeq0 hBack_r'] at hCom'
    -- Match the exact substituted body of `comPiReduct`
    have hBody1 : ((Tm.com
          (Q1'.tsubst (TSub.replace0 (Tm.coe (P1'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0))))
          (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
          (.app (t1.dsubst (DSub.lift τ)).tshift
            (Tm.coe (P1'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0)))
          (.app (b1.dsubst τ).tshift (Tm.coe P1'.tshift (r'.subst τ) (r.subst τ) (.var 0)))).dsubst ρ).tsubst1 u1 =
        .com ((Q1'.dsubst (DSub.lift ρ)).tsubst1 back1) (r.subst τ') (r'.subst τ') (φ1.dsubst τ')
          (.app (t1.dsubst (DSub.lift τ')) back1) (.app (b1.dsubst τ') backAtR1) := by
      have hd1 : (Tm.com
          (Q1'.tsubst (TSub.replace0 (Tm.coe (P1'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0))))
          (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
          (.app (t1.dsubst (DSub.lift τ)).tshift
            (Tm.coe (P1'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0)))
          (.app (b1.dsubst τ).tshift (Tm.coe P1'.tshift (r'.subst τ) (r.subst τ) (.var 0)))).dsubst ρ =
        .com ((Q1'.dsubst (DSub.lift ρ)).tsubst
            (TSub.replace0 (Tm.coe ((P1'.dsubst (DSub.lift ρ)).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0))))
          (r.subst τ') (r'.subst τ') (φ1.dsubst τ')
          (.app (t1.dsubst (DSub.lift τ')).tshift
            (Tm.coe ((P1'.dsubst (DSub.lift ρ)).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0)))
          (.app (b1.dsubst τ').tshift (Tm.coe (P1'.dsubst (DSub.lift ρ)).tshift (r'.subst τ') (r.subst τ') (.var 0))) := by
        simp only [Tm.dsubst, Tm.coe, Ty.tshift, Tm.tshift, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm,
          Ty.dsubst_comp, Tm.dsubst_comp, DSub.lift_wk1, DSub.lift_comp, Dim.subst_comp,
          Dim.subst_zero, Dim.subst_one, Dim.subst_var, Ty.tsubst_dsubst_comm, TSub.replace0_dsubst,
          Cof.cbot, Cof.dsubst, Cof.dsubst_comp, DSub.comp_assoc, dsub_lift_comp_shift, τ']
        rfl
      rw [hd1, comPiReduct_body_tsubst1]
    have hBody2 : ((Tm.com
          (Q2'.tsubst (TSub.replace0 (Tm.coe (P2'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0))))
          (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
          (.app (t2.dsubst (DSub.lift τ)).tshift
            (Tm.coe (P2'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0)))
          (.app (b2.dsubst τ).tshift (Tm.coe P2'.tshift (r'.subst τ) (r.subst τ) (.var 0)))).dsubst ρ).tsubst1 u2 =
        .com ((Q2'.dsubst (DSub.lift ρ)).tsubst1 back2) (r.subst τ') (r'.subst τ') (φ2.dsubst τ')
          (.app (t2.dsubst (DSub.lift τ')) back2) (.app (b2.dsubst τ') backAtR2) := by
      have hd2 : (Tm.com
          (Q2'.tsubst (TSub.replace0 (Tm.coe (P2'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0))))
          (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
          (.app (t2.dsubst (DSub.lift τ)).tshift
            (Tm.coe (P2'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0)))
          (.app (b2.dsubst τ).tshift (Tm.coe P2'.tshift (r'.subst τ) (r.subst τ) (.var 0)))).dsubst ρ =
        .com ((Q2'.dsubst (DSub.lift ρ)).tsubst
            (TSub.replace0 (Tm.coe ((P2'.dsubst (DSub.lift ρ)).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0))))
          (r.subst τ') (r'.subst τ') (φ2.dsubst τ')
          (.app (t2.dsubst (DSub.lift τ')).tshift
            (Tm.coe ((P2'.dsubst (DSub.lift ρ)).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0)))
          (.app (b2.dsubst τ').tshift (Tm.coe (P2'.dsubst (DSub.lift ρ)).tshift (r'.subst τ') (r.subst τ') (.var 0))) := by
        simp only [Tm.dsubst, Tm.coe, Ty.tshift, Tm.tshift, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm,
          Ty.dsubst_comp, Tm.dsubst_comp, DSub.lift_wk1, DSub.lift_comp, Dim.subst_comp,
          Dim.subst_zero, Dim.subst_one, Dim.subst_var, Ty.tsubst_dsubst_comm, TSub.replace0_dsubst,
          Cof.cbot, Cof.dsubst, Cof.dsubst_comp, DSub.comp_assoc, dsub_lift_comp_shift, τ']
        rfl
      rw [hd2, comPiReduct_body_tsubst1]
    rw [hBody1, hBody2]
    simpa only [τ', DSub.comp_assoc] using hCom'
  -- Apply `com_from_reduct` with `w1 = comPiReduct P1 Q1 ...`, `w2 = comPiReduct P2 Q2 ...`
  have hFinal : ((PiPer RA RB).res σ).rel (DSub.single r')
      (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
    refine com_from_reduct (RA := (PiPer RA RB).res σ) (hPiv0.res_valid σ) hφ
      (fun τ hτ => ht τ hτ)
      hb
      (fun τ hτ => piPer_rel_cast (DSub.comp_assoc _ _ _) (hbd τ hτ))
      fun _ _ => ?_
    let w1 : Tm k 0 := comPiReduct P1 Q1 r r' φ1 t1 b1
    let w2 : Tm k 0 := comPiReduct P2 Q2 r r' φ2 t2 b2
    have hw12 : (PiPer RA RB).rel (DSub.comp (DSub.single r') σ) w1 w2 := by
      have h0 : (PiPer RA RB).rel (DSub.comp DSub.id (DSub.comp (DSub.single r') σ))
          (comPiReduct P1 Q1 (r.subst DSub.id) (r'.subst DSub.id) (φ1.dsubst DSub.id)
            (t1.dsubst (DSub.lift DSub.id)) (b1.dsubst DSub.id))
          (comPiReduct P2 Q2 (r.subst DSub.id) (r'.subst DSub.id) (φ2.dsubst DSub.id)
            (t2.dsubst (DSub.lift DSub.id)) (b2.dsubst DSub.id)) :=
        hReductOk DSub.id P1 P2 Q1 Q2
          (by simpa only [DSub.lift_id, DSub.id_comp] using hP1)
          (by simpa only [DSub.lift_id, DSub.id_comp] using hP2)
          (fun {_} ρ {_ _} ha => by
            have h1 := hQ1 ρ (by simpa only [DSub.lift_id, DSub.id_comp] using ha)
            simpa only [DSub.lift_id, DSub.id_comp] using h1)
          (fun {_} ρ {_ _} ha => by
            have h1 := hQ2 ρ (by simpa only [DSub.lift_id, DSub.id_comp] using ha)
            simpa only [DSub.lift_id, DSub.id_comp] using h1)
      simp only [DSub.id_comp, DSub.lift_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id] at h0
      exact fun {_} τ a1 a2 ha => h0 τ a1 a2 ha
    -- Helper for boundary equations of `comPiReduct` at any `(τ, b_side, t_side)`
    have hPiRefl : ∀ {m : Nat} (τ : DSub m k), r.subst τ = r'.subst τ →
        ∀ (P : Ty (k + 1) 0) (Q : Ty (k + 1) 1) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
          (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ) (b.dsubst τ) →
          (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ)
            ((comPiReduct P Q r r' φ t b).dsubst τ) := by
      intro m τ hrrτ P Q φ t b hbSide
      intro p ρ u1 u2 hu
      let τ' : DSub p k := DSub.comp ρ τ
      have hrr' : r.subst τ' = r'.subst τ' := by
        simp only [τ', ← Dim.subst_comp, hrrτ]
      have hu' : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1 u2 := by
        simpa only [τ', DSub.comp_assoc] using hu
      have hBv := hBv0 hu'
      have hBackAtR : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r') σ))
          (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2) u2 :=
        com_refl_eq hAv0 hrr'.symm (hAv0.refl_right hu')
      have hApp : (RB.at (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1).rel DSub.id
          (.app (b.dsubst τ') u1)
          (.app (b.dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2)) := by
        have h0 := app_ok (hPiv0.res ρ hbSide)
          (by simpa only [τ', DSub.comp_assoc] using hAv0.trans hu' (hAv0.sym hBackAtR))
        simpa only [τ', Tm.dsubst_comp, DSub.comp_assoc] using h0
      have hComR : (RB.at (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1).rel DSub.id
          (.app (b.dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2))
          (.app ((comPiReduct P Q r r' φ t b).dsubst τ') u2) := by
        let back_u2 : Tm (p + 1) 0 :=
          Tm.coe ((P.dsubst (DSub.lift τ')).dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) u2.dshift
        have h1 := com_refl_eq hBv (A := (Q.dsubst (DSub.lift τ')).tsubst1 back_u2)
          (r := r.subst τ') (r' := r'.subst τ') (φ := φ.dsubst τ')
          (t := .app (t.dsubst (DSub.lift τ')) back_u2)
          (b := .app (b.dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2))
          hrr' (hBv.refl_right hApp)
        have h2 := app_lam_eq hBv (A := (P.dsubst (DSub.lift τ')).dsubst1 (r'.subst τ'))
          (t := .com ((Q.dsubst (DSub.lift τ')).tsubst
            (TSub.replace0 (Tm.coe ((P.dsubst (DSub.lift τ')).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0))))
            (r.subst τ') (r'.subst τ') (φ.dsubst τ')
            (.app (t.dsubst (DSub.lift τ')).tshift
              (Tm.coe ((P.dsubst (DSub.lift τ')).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0)))
            (.app (b.dsubst τ').tshift (Tm.coe (P.dsubst (DSub.lift τ')).tshift (r'.subst τ') (r.subst τ') (.var 0))))
          (a := u2) (by rw [comPiReduct_body_tsubst1]; exact hBv.refl_left h1)
        rw [comPiReduct_body_tsubst1] at h2
        rw [comPiReduct_dsubst]
        exact hBv.sym (hBv.trans h2 h1)
      have hRes := hBv.trans hApp hComR
      simpa only [τ', Tm.dsubst_comp, FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, DSub.comp_assoc] using hRes
    have hPiFace : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        ∀ (P : Ty (k + 1) 0) (Q : Ty (k + 1) 1) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
          CofSat τ φ →
          (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) →
          (∀ {p : Nat} (ρ : DSub p m),
            (PiPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
              (((t.dsubst1 r).dsubst τ).dsubst ρ) ((b.dsubst τ).dsubst ρ)) →
          (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) ((t.dsubst1 r').dsubst τ)
            ((comPiReduct P Q r r' φ t b).dsubst τ) := by
      intro m τ _ P Q φ t b hφτ htSide hbdSide
      intro p ρ u1 u2 hu
      let τ' : DSub p k := DSub.comp ρ τ
      have hφτ' : CofSat DSub.id (φ.dsubst τ') := by
        rw [cofSat_dsubst, DSub.id_comp]
        exact cofSat_mono ρ τ φ hφτ
      have hu' : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1 u2 := by
        simpa only [τ', DSub.comp_assoc] using hu
      have hBv := hBv0 hu'
      have hBackR' : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r') σ))
          (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r'.subst τ') u2) u2 :=
        com_refl_eq hAv0 rfl (hAv0.refl_right hu')
      have hApp : (RB.at (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1).rel DSub.id
          (.app ((t.dsubst1 r').dsubst τ') u1)
          (.app ((t.dsubst1 r').dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r'.subst τ') u2)) := by
        have h0 := app_ok (hPiv0.res ρ htSide)
          (by simpa only [τ', DSub.comp_assoc] using hAv0.trans hu' (hAv0.sym hBackR'))
        simpa only [τ', Tm.dsubst_comp, DSub.comp_assoc] using h0
      let back_u2 : Tm (p + 1) 0 :=
        Tm.coe ((P.dsubst (DSub.lift τ')).dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) u2.dshift
      have hBack_r'eq : back_u2.dsubst1 (r'.subst τ') =
          Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r'.subst τ') u2 :=
        coe_wk1_dsubst1 _ _ _ _
      have hBack_req : back_u2.dsubst1 (r.subst τ') =
          Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2 :=
        coe_wk1_dsubst1 _ _ _ _
      have hComF : (RB.at (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1).rel DSub.id
          (.com ((Q.dsubst (DSub.lift τ')).tsubst1 back_u2) (r.subst τ') (r'.subst τ') (φ.dsubst τ')
            (.app (t.dsubst (DSub.lift τ')) back_u2)
            (.app (b.dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2)))
          (.app ((t.dsubst1 r').dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r'.subst τ') u2)) := by
        have h1 := com_face_eq hBv (A := (Q.dsubst (DSub.lift τ')).tsubst1 back_u2)
          (r := r.subst τ') (r' := r'.subst τ') (φ := φ.dsubst τ')
          (t := .app (t.dsubst (DSub.lift τ')) back_u2)
          (b := .app (b.dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2))
          hφτ'
          (by
            have h0 := hBv.refl_right hApp
            simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dsubst, hBack_r'eq] using h0)
          (fun η hrrη => by
            have hrr'' : r.subst (DSub.comp η τ') = r'.subst (DSub.comp η τ') := by
              simpa only [Dim.subst_comp] using hrrη
            have hbd_η : (PiPer RA RB).rel
                (DSub.comp (DSub.comp η ρ) (DSub.comp τ (DSub.comp (DSub.single r) σ)))
                (((t.dsubst1 r).dsubst τ).dsubst (DSub.comp η ρ))
                ((b.dsubst τ).dsubst (DSub.comp η ρ)) := hbdSide (DSub.comp η ρ)
            have hD : DSub.comp (DSub.comp η ρ) (DSub.comp τ (DSub.comp (DSub.single r) σ)) =
                DSub.comp η (DSub.comp τ' (DSub.comp (DSub.single r') σ)) := by
              rw [DSub.comp_assoc, DSub.comp_assoc, dsub_comp_single, ← DSub.comp_assoc η ρ τ]
              change DSub.comp (dsubExt (DSub.comp η τ') (r.subst (DSub.comp η τ'))) σ = _
              rw [hrr'', ← dsub_comp_single, ← DSub.comp_assoc, ← DSub.comp_assoc]
            rw [hD] at hbd_η
            have hCoeR : RA.rel (DSub.comp η (DSub.comp τ' (DSub.comp (DSub.single r') σ)))
                (Tm.coe (P.dsubst (DSub.lift (DSub.comp η τ'))) (r'.subst (DSub.comp η τ')) (r.subst (DSub.comp η τ')) (u2.dsubst η))
                (u2.dsubst η) :=
              com_refl_eq hAv0 hrr''.symm (hAv0.res η (hAv0.refl_right hu'))
            have hCoeR' : RA.rel (DSub.comp η (DSub.comp τ' (DSub.comp (DSub.single r') σ)))
                (Tm.coe (P.dsubst (DSub.lift (DSub.comp η τ'))) (r'.subst (DSub.comp η τ')) (r'.subst (DSub.comp η τ')) (u2.dsubst η))
                (u2.dsubst η) :=
              com_refl_eq hAv0 rfl (hAv0.res η (hAv0.refl_right hu'))
            have hCoeEq : RA.rel (DSub.comp η (DSub.comp τ' (DSub.comp (DSub.single r') σ)))
                ((Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2).dsubst η)
                ((Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r'.subst τ') u2).dsubst η) := by
              have hC1 : (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2).dsubst η =
                  Tm.coe (P.dsubst (DSub.lift (DSub.comp η τ'))) (r'.subst (DSub.comp η τ')) (r.subst (DSub.comp η τ')) (u2.dsubst η) := by
                simp only [Tm.coe, Tm.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Cof.cbot, Cof.dsubst, Dim.subst_zero, Dim.subst_one]
              have hC2 : (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r'.subst τ') u2).dsubst η =
                  Tm.coe (P.dsubst (DSub.lift (DSub.comp η τ'))) (r'.subst (DSub.comp η τ')) (r'.subst (DSub.comp η τ')) (u2.dsubst η) := by
                simp only [Tm.coe, Tm.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Cof.cbot, Cof.dsubst, Dim.subst_zero, Dim.subst_one]
              rw [hC1, hC2]
              exact hAv0.trans (by simpa only [DSub.comp_assoc] using hCoeR)
                (hAv0.sym (by simpa only [DSub.comp_assoc] using hCoeR'))
            have hbd_app := app_ok (hPiv0.sym hbd_η) hCoeEq
            have hEqT : (((t.dsubst1 r).dsubst τ).dsubst (DSub.comp η ρ)) =
                (((t.dsubst1 r').dsubst τ').dsubst η) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
              rw [← DSub.comp_assoc η ρ τ, dsub_comp_single, dsub_comp_single]
              change Tm.dsubst (dsubExt (DSub.comp η τ') (r.subst (DSub.comp η τ'))) t = _
              rw [hrr'']
            rw [hEqT] at hbd_app
            have hEqU : RA.rel (DSub.comp η (DSub.comp τ' (DSub.comp (DSub.single r') σ)))
                (u1.dsubst η) ((Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2).dsubst η) := by
              have hC1 : (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2).dsubst η =
                  Tm.coe (P.dsubst (DSub.lift (DSub.comp η τ'))) (r'.subst (DSub.comp η τ')) (r.subst (DSub.comp η τ')) (u2.dsubst η) := by
                simp only [Tm.coe, Tm.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Cof.cbot, Cof.dsubst, Dim.subst_zero, Dim.subst_one]
              rw [hC1]
              exact hAv0.trans (hAv0.res η hu') (hAv0.sym (by simpa only [DSub.comp_assoc] using hCoeR))
            rw [← hBeq0 hEqU] at hbd_app
            have hSubEq : DSub.comp (DSub.comp η (DSub.single (r'.subst τ'))) (DSub.lift τ') =
                DSub.comp (DSub.comp η τ') (DSub.single r') := by
              rw [← DSub.comp_assoc, dsub_single_comp_lift, DSub.comp_assoc]
            have hBsub : DSub.comp (DSub.comp η ρ) τ = DSub.comp η τ' := (DSub.comp_assoc η ρ τ).symm
            simpa only [Tm.dsubst, Tm.dsubst1, Tm.dsubst1_dsubst, Tm.dsubst_comp, DSub.comp_assoc,
              DSub.comp_id, FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, hBack_r'eq, hSubEq, hBsub] using hbd_app)
        simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dsubst, hBack_r'eq] using h1
      have hAppLam : (RB.at (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1).rel DSub.id
          (.app ((comPiReduct P Q r r' φ t b).dsubst τ') u2)
          (.com ((Q.dsubst (DSub.lift τ')).tsubst1 back_u2) (r.subst τ') (r'.subst τ') (φ.dsubst τ')
            (.app (t.dsubst (DSub.lift τ')) back_u2)
            (.app (b.dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2))) := by
        rw [comPiReduct_dsubst]
        have h0 := app_lam_eq hBv (A := (P.dsubst (DSub.lift τ')).dsubst1 (r'.subst τ'))
          (t := .com ((Q.dsubst (DSub.lift τ')).tsubst
            (TSub.replace0 (Tm.coe ((P.dsubst (DSub.lift τ')).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0))))
            (r.subst τ') (r'.subst τ') (φ.dsubst τ')
            (.app (t.dsubst (DSub.lift τ')).tshift
              (Tm.coe ((P.dsubst (DSub.lift τ')).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0)))
            (.app (b.dsubst τ').tshift (Tm.coe (P.dsubst (DSub.lift τ')).tshift (r'.subst τ') (r.subst τ') (.var 0))))
          (a := u2) (by rw [comPiReduct_body_tsubst1]; exact hBv.refl_left hComF)
        rw [comPiReduct_body_tsubst1] at h0
        exact h0
      have hRes := hBv.trans hApp (hBv.sym (hBv.trans hAppLam hComF))
      simpa only [τ', Tm.dsubst_comp, FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, DSub.comp_assoc] using hRes
    refine ⟨w1, w2, hw12, fun τ hrrτ => ?_, fun τ hφτ => ?_,
      fun τ hrrτ hφτ => ?_⟩
    · have hbτ : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b1.dsubst τ) (b2.dsubst τ) := by
        have h0 : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r) σ)) (b1.dsubst τ) (b2.dsubst τ) :=
          hPiv0.res τ hb
        rw [DSub.comp_assoc, dsub_comp_single, hrrτ, ← dsub_comp_single, ← DSub.comp_assoc] at h0
        exact fun {_} η a1 a2 ha => h0 η a1 a2 ha
      exact ⟨piPer_rel_cast (DSub.comp_assoc _ _ _) (hPiRefl τ hrrτ P1 Q1 φ1 t1 b1 (hPiv0.refl_left hbτ)),
             piPer_rel_cast (DSub.comp_assoc _ _ _) (hPiRefl τ hrrτ P2 Q2 φ2 t2 b2 (hPiv0.refl_right hbτ))⟩
    · have hφτ2 := (hφ τ).mp hφτ
      have htτ : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
        have h0 : (PiPer RA RB).rel (DSub.comp (DSub.single (r'.subst τ)) (DSub.comp (DSub.lift τ) σ))
            ((t1.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)))
            ((t2.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ))) :=
          hPiv0.res (DSub.single (r'.subst τ)) (ht τ hφτ)
        rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, ← Tm.dsubst1,
          ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
        exact fun {_} η a1 a2 ha => h0 η a1 a2 ha
      have hbd1 : ∀ {p : Nat} (ρ : DSub p _),
          (PiPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t1.dsubst1 r).dsubst τ).dsubst ρ) ((b1.dsubst τ).dsubst ρ) := fun ρ => by
        have h0 : (PiPer RA RB).rel (DSub.comp (DSub.comp ρ τ) (DSub.comp (DSub.single r) σ))
            ((t1.dsubst1 r).dsubst (DSub.comp ρ τ)) (b1.dsubst (DSub.comp ρ τ)) :=
          hbd (DSub.comp ρ τ) (cofSat_mono ρ τ φ1 hφτ)
        rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← DSub.comp_assoc] at h0
        exact fun {_} η a1 a2 ha => h0 η a1 a2 ha
      have hbd2 : ∀ {p : Nat} (ρ : DSub p _),
          (PiPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t2.dsubst1 r).dsubst τ).dsubst ρ) ((b2.dsubst τ).dsubst ρ) := fun ρ => by
        have h0 : (PiPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t1.dsubst1 r).dsubst τ).dsubst ρ) ((b1.dsubst τ).dsubst ρ) := hbd1 ρ
        have ht_r : (PiPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t1.dsubst1 r).dsubst τ).dsubst ρ) (((t2.dsubst1 r).dsubst τ).dsubst ρ) := by
          have h1 : (PiPer RA RB).rel (DSub.comp (DSub.single (r.subst (DSub.comp ρ τ))) (DSub.comp (DSub.lift (DSub.comp ρ τ)) σ))
              ((t1.dsubst (DSub.lift (DSub.comp ρ τ))).dsubst (DSub.single (r.subst (DSub.comp ρ τ))))
              ((t2.dsubst (DSub.lift (DSub.comp ρ τ))).dsubst (DSub.single (r.subst (DSub.comp ρ τ)))) :=
            hPiv0.res (DSub.single (r.subst (DSub.comp ρ τ))) (ht (DSub.comp ρ τ) (cofSat_mono ρ τ φ1 hφτ))
          rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, ← Tm.dsubst1,
            ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst, ← Tm.dsubst_comp, ← Tm.dsubst_comp, ← DSub.comp_assoc] at h1
          exact fun {_} η a1 a2 ha => h1 η a1 a2 ha
        have hb_r : (PiPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            ((b1.dsubst τ).dsubst ρ) ((b2.dsubst τ).dsubst ρ) := by
          have h1 : (PiPer RA RB).rel (DSub.comp (DSub.comp ρ τ) (DSub.comp (DSub.single r) σ))
              (b1.dsubst (DSub.comp ρ τ)) (b2.dsubst (DSub.comp ρ τ)) :=
            hPiv0.res (DSub.comp ρ τ) hb
          rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← DSub.comp_assoc] at h1
          exact fun {_} η a1 a2 ha => h1 η a1 a2 ha
        exact fun {_} η a1 a2 ha =>
          (hPiv0.trans (hPiv0.sym ht_r) (hPiv0.trans h0 hb_r)) η a1 a2 ha
      exact ⟨piPer_rel_cast (DSub.comp_assoc _ _ _)
               (hPiFace τ hφτ P1 Q1 φ1 t1 b1 hφτ (hPiv0.refl_left htτ) hbd1),
             piPer_rel_cast (DSub.comp_assoc _ _ _)
               (hPiFace τ hφτ P2 Q2 φ2 t2 b2 hφτ2 (hPiv0.refl_right htτ) hbd2)⟩
    · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
      have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
      have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
      have hH1 := hHead1Fn (DSub.comp (DSub.lift τ) σ)
        (by
          have h0 := semTyAt_dsubst (DSub.lift τ) hA1
          rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
      have hH2 := hHead2Fn (DSub.comp (DSub.lift τ) σ)
        (by
          have h0 := semTyAt_dsubst (DSub.lift τ) hA2
          rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
      obtain ⟨P1', Q1', hsP1', hP1', hQ1'⟩ := hH1
      obtain ⟨P2', Q2', hsP2', hP2', hQ2'⟩ := hH2
      have hStep1 : Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
          (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comPiReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) :=
        (steps_com_ty hrrτ hf1 hsP1').trans (Steps.single (Step.com_pi _ _ _ _ _ _ _ hrrτ hf1))
      have hStep2 : Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
          (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
          (comPiReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
        (steps_com_ty hrrτ hf2 hsP2').trans (Steps.single (Step.com_pi _ _ _ _ _ _ _ hrrτ hf2))
      have hRed12 : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPiReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comPiReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
        hReductOk τ P1' P2' Q1' Q2' hP1' hP2' hQ1' hQ2'
      have hRed1w : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPiReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comPiReduct (P2.dsubst (DSub.lift τ)) (Q2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
            (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
        hReductOk τ P1' (P2.dsubst (DSub.lift τ)) Q1' (Q2.dsubst (DSub.lift τ))
          hP1'
          (by have h0 := semTyAt_dsubst (DSub.lift τ) hP2; rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
          hQ1'
          (fun {_} ρ {_ _} ha => by
            have h0 := hQ2 (DSub.comp ρ (DSub.lift τ)) (by simpa only [DSub.comp_assoc] using ha)
            simpa only [Ty.dsubst_comp, DSub.comp_assoc] using h0)
      have hW12 : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (w1.dsubst τ) (w2.dsubst τ) :=
        hPiv0.res τ hw12
      simp only [w1, w2, comPiReduct_dsubst] at hW12
      have hEq1 : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPiReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (w1.dsubst τ) := by
        simp only [w1, comPiReduct_dsubst]
        exact hPiv0.trans hRed1w (hPiv0.sym hW12)
      have hEq2 : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPiReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
          (w2.dsubst τ) := by
        simp only [w2, comPiReduct_dsubst]
        exact hPiv0.trans (hPiv0.sym hRed12) hRed1w
      exact ⟨_, _, hStep1, hStep2,
        piPer_rel_cast (DSub.comp_assoc _ _ _) hEq1,
        piPer_rel_cast (DSub.comp_assoc _ _ _) hEq2⟩
  exact fun {_} τ a1 a2 ha => hFinal τ a1 a2 ha

/-- `Sigma` is `KanTy`. -/
theorem kanTy_sigma {S : Sig} {l d : Nat} {T1 T2 A10 A20 : Ty d 0} {B10 B20 : Ty d 1}
    {RA : CubPer d} {RB : FamPer d}
    (hA0 : SemTyAt S l A10 A20 RA)
    (hB0 : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (hKanA0 : KanTy S l A10 A20 RA)
    (hKanB0 : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      KanTy S l ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ∃ (X1 X2 : Ty k 0) (Y1 Y2 : Ty k 1),
      TySteps S (T1.dsubst ψ) (.sigma X1 Y1) ∧ TySteps S (T2.dsubst ψ) (.sigma X2 Y2) ∧
      SemTyAt S l X1 (A10.dsubst ψ) (RA.res ψ) ∧ SemTyAt S l X2 (A20.dsubst ψ) (RA.res ψ) ∧
      (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
        SemTyAt S l ((Y1.dsubst τ).tsubst1 a) (((B10.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a)) ∧
      (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
        SemTyAt S l ((Y2.dsubst τ).tsubst1 a) (((B20.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a))) :
    KanTy S l T1 T2 (SigmaPer RA RB) := by
  have hAv0 : PerValid S RA := semTyAt_valid hA0
  have hBv0 : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1) :=
    fun ha => semTyAt_valid (hB0 _ ha)
  have hBeq0 : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2 :=
    fun ha => semTyAt_unique_right (hB0 _ ha) (hB0 _ (hAv0.refl_right ha))
  have hSigv0 : PerValid S (SigmaPer RA RB) := perValid_sigma hAv0 hBv0 hBeq0
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hHead1Fn : ∀ {m : Nat} (ψ : DSub m d) {A : Ty m 0},
      SemTyAt S l A (T1.dsubst ψ) ((SigmaPer RA RB).res ψ) →
      ∃ (P : Ty m 0) (Q : Ty m 1), TySteps S A (.sigma P Q) ∧
        SemTyAt S l P (A10.dsubst ψ) (RA.res ψ) ∧
        (∀ {p : Nat} (ρ : DSub p m) {a1 a2 : Tm p 0}, RA.rel (DSub.comp ρ ψ) a1 a2 →
          SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) (((B10.dsubst ψ).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ ψ) a1)) := by
    intro m ψ A hA
    obtain ⟨X1, _, Y1, _, hT1s, _, hX1, _, hY1, _⟩ := hBr ψ
    obtain ⟨P, Q, hPs, hPX, hQY⟩ := semTyAt_head_sigma hA hT1s (semTyAt_refl_left hX1)
      (fun {_} ρ {_} ha => semTyAt_refl_left (hY1 ρ ha))
    refine ⟨P, Q, hPs, semTyAt_trans hPX hX1, fun {_} ρ {a1 a2} ha => ?_⟩
    have h1 := hQY ρ (by simpa only [CubPer.res_rel] using ha)
    have h2 := hY1 ρ (by simpa only [CubPer.res_rel] using hAv0.refl_right ha)
    have hEq := hBeq0 ha
    have h1' : SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) ((Y1.dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      simpa only [FamPer.res_at] using h1
    have h2' : SemTyAt S l ((Y1.dsubst ρ).tsubst1 a2) (((B10.dsubst ψ).dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      rw [hEq]; simpa only [FamPer.res_at] using h2
    exact semTyAt_trans h1' h2'
  have hHead2Fn : ∀ {m : Nat} (ψ : DSub m d) {A : Ty m 0},
      SemTyAt S l A (T2.dsubst ψ) ((SigmaPer RA RB).res ψ) →
      ∃ (P : Ty m 0) (Q : Ty m 1), TySteps S A (.sigma P Q) ∧
        SemTyAt S l P (A20.dsubst ψ) (RA.res ψ) ∧
        (∀ {p : Nat} (ρ : DSub p m) {a1 a2 : Tm p 0}, RA.rel (DSub.comp ρ ψ) a1 a2 →
          SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) (((B20.dsubst ψ).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ ψ) a1)) := by
    intro m ψ A hA
    obtain ⟨_, X2, _, Y2, _, hT2s, _, hX2, _, hY2⟩ := hBr ψ
    obtain ⟨P, Q, hPs, hPX, hQY⟩ := semTyAt_head_sigma hA hT2s (semTyAt_refl_left hX2)
      (fun {_} ρ {_} ha => semTyAt_refl_left (hY2 ρ ha))
    refine ⟨P, Q, hPs, semTyAt_trans hPX hX2, fun {_} ρ {a1 a2} ha => ?_⟩
    have h1 := hQY ρ (by simpa only [CubPer.res_rel] using ha)
    have h2 := hY2 ρ (by simpa only [CubPer.res_rel] using hAv0.refl_right ha)
    have hEq := hBeq0 ha
    have h1' : SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) ((Y2.dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      simpa only [FamPer.res_at] using h1
    have h2' : SemTyAt S l ((Y2.dsubst ρ).tsubst1 a2) (((B20.dsubst ψ).dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      rw [hEq]; simpa only [FamPer.res_at] using h2
    exact semTyAt_trans h1' h2'
  obtain ⟨P1, Q1, _, hP1, hQ1⟩ := hHead1Fn σ hA1
  obtain ⟨P2, Q2, _, hP2, hQ2⟩ := hHead2Fn σ hA2
  -- Core lemma: `comSigmaReduct` preserves `SigmaPer` for any semantically equal `(P1', Q1') ~ (P2', Q2')`
  have hReductOk :
      ∀ {m : Nat} (τ : DSub m k)
        (P1' P2' : Ty (m + 1) 0) (Q1' Q2' : Ty (m + 1) 1),
        SemTyAt S l P1' (A10.dsubst (DSub.comp (DSub.lift τ) σ)) (RA.res (DSub.comp (DSub.lift τ) σ)) →
        SemTyAt S l P2' (A20.dsubst (DSub.comp (DSub.lift τ) σ)) (RA.res (DSub.comp (DSub.lift τ) σ)) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)) {a1 a2 : Tm p 0},
          RA.rel (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1 a2 →
          SemTyAt S l ((Q1'.dsubst ρ).tsubst1 a1)
            (((B10.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1)) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)) {a1 a2 : Tm p 0},
          RA.rel (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1 a2 →
          SemTyAt S l ((Q2'.dsubst ρ).tsubst1 a1)
            (((B20.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1)) →
        (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comSigmaReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comSigmaReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) := by
    intro m τ P1' P2' Q1' Q2' hP1' hP2' hQ1' hQ2'
    let fstFill1 : Tm (m + 1) 0 :=
      .com (P1'.dsubst DSub.wk1) (r.subst τ).dshift (.var 0) (φ1.dsubst τ).dshift
        (.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)) (.fst (b1.dsubst τ).dshift)
    let fstFill2 : Tm (m + 1) 0 :=
      .com (P2'.dsubst DSub.wk1) (r.subst τ).dshift (.var 0) (φ2.dsubst τ).dshift
        (.fst ((t2.dsubst (DSub.lift τ)).dsubst DSub.wk1)) (.fst (b2.dsubst τ).dshift)
    let p1_1 : Tm m 0 :=
      .com P1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (.fst (t1.dsubst (DSub.lift τ))) (.fst (b1.dsubst τ))
    let p1_2 : Tm m 0 :=
      .com P2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (.fst (t2.dsubst (DSub.lift τ))) (.fst (b2.dsubst τ))
    -- 1. `fstFill1 ~ fstFill2` along `DSub.comp (DSub.lift τ) σ`
    have hFill : RA.rel (DSub.comp (DSub.lift τ) σ) fstFill1 fstFill2 := by
      have h0 := hKanA0 (DSub.comp DSub.wk1 (DSub.comp (DSub.lift τ) σ))
        (by have h1 := semTyAt_dsubst DSub.wk1 hP1'; rwa [Ty.dsubst_comp, CubPer.res_comp] at h1)
        (by have h1 := semTyAt_dsubst DSub.wk1 hP2'; rwa [Ty.dsubst_comp, CubPer.res_comp] at h1)
        (r.subst τ).dshift (.var 0) (φ1.dsubst τ).dshift (φ2.dsubst τ).dshift
        (.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1))
        (.fst ((t2.dsubst (DSub.lift τ)).dsubst DSub.wk1))
        (.fst (b1.dsubst τ).dshift) (.fst (b2.dsubst τ).dshift)
        (fun ρ => by
          simp only [Cof.dshift, cofSat_dsubst]
          exact hφ (DSub.comp (DSub.comp ρ DSub.shift) τ))
        (fun ρ hρ => by
          simp only [Cof.dshift, cofSat_dsubst] at hρ
          have h1 := fst_ok (ht (DSub.comp (DSub.comp ρ DSub.shift) τ) hρ)
          have hd : DSub.comp (DSub.lift ρ) (DSub.comp DSub.wk1 (DSub.comp (DSub.lift τ) σ)) =
              DSub.comp (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ)) σ := by
            rw [DSub.comp_assoc, dsub_lift_comp_wk1, DSub.comp_assoc, DSub.lift_comp]
          have htm1 : ((Tm.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst (DSub.lift ρ)) =
              .fst (t1.dsubst (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) := by
            simp only [Tm.dsubst, Tm.dsubst_comp, DSub.comp_assoc, dsub_lift_comp_wk1, DSub.lift_comp]
          have htm2 : ((Tm.fst ((t2.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst (DSub.lift ρ)) =
              .fst (t2.dsubst (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) := by
            simp only [Tm.dsubst, Tm.dsubst_comp, DSub.comp_assoc, dsub_lift_comp_wk1, DSub.lift_comp]
          rw [hd, htm1, htm2]; exact h1)
        (by
          have h1 := hAv0.res (DSub.comp DSub.shift τ) (fst_ok hb)
          rw [DSub.comp_assoc, dsub_single_dshift_wk1, ← DSub.comp_assoc,
            DSub.comp_assoc (DSub.single (r.subst τ)), dsub_single_comp_lift,
            ← DSub.comp_assoc, DSub.comp_assoc]
          simpa only [Tm.dshift, Tm.dsubst, Tm.dsubst_comp, DSub.comp_assoc] using h1)
        (fun ρ hρ => by
          simp only [Cof.dshift, cofSat_dsubst] at hρ
          have h1 := fst_ok (hbd (DSub.comp (DSub.comp ρ DSub.shift) τ) hρ)
          have hd : DSub.comp ρ (DSub.comp (DSub.single (r.subst τ).dshift) (DSub.comp DSub.wk1 (DSub.comp (DSub.lift τ) σ))) =
              DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ) := by
            rw [DSub.comp_assoc (DSub.single _), dsub_single_dshift_wk1, ← DSub.comp_assoc,
              DSub.comp_assoc (DSub.single _), dsub_single_comp_lift, ← DSub.comp_assoc,
              DSub.comp_assoc, DSub.comp_assoc]
          have htm1 : ((Tm.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst1 (r.subst τ).dshift).dsubst ρ =
              (Tm.fst (t1.dsubst1 r)).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ) := by
            simp only [Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp]
            congr 2
            rw [DSub.comp_assoc (DSub.single _), dsub_single_dshift_wk1, ← DSub.comp_assoc,
              dsub_single_comp_lift, DSub.comp_assoc, DSub.comp_assoc]
          have htm2 : (Tm.fst (b1.dsubst τ).dshift).dsubst ρ =
              (Tm.fst b1).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ) := by
            simp only [Tm.dshift, Tm.dsubst, Tm.dsubst_comp, DSub.comp_assoc]
          rw [hd, htm1, htm2]; exact h1)
      simpa only [DSub.comp_assoc, dsub_single_var0_wk1, DSub.id_comp] using h0
    -- 2. `fstFill1.dsubst1 r' = p1_1` and `fstFill2.dsubst1 r' = p1_2`
    have hFill_r' : fstFill1.dsubst1 (r'.subst τ) = p1_1 ∧ fstFill2.dsubst1 (r'.subst τ) = p1_2 := by
      constructor <;> (simp only [fstFill1, fstFill2, p1_1, p1_2, Tm.dsubst1, Tm.dsubst,
        Ty.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc, dsub_lift_single_wk1, Ty.dsubst_id,
        Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_var,
        Cof.dshift, Cof.dsubst_comp, Tm.dshift, DSub.id_comp]; rfl)
    have hP1eq : RA.rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) p1_1 p1_2 := by
      have h0 := hAv0.res (DSub.single (r'.subst τ)) hFill
      rw [← Tm.dsubst1, ← Tm.dsubst1, hFill_r'.1, hFill_r'.2, DSub.comp_assoc,
        dsub_single_comp_lift, ← DSub.comp_assoc] at h0
      exact h0
    -- 3. `fstFill1.dsubst1 r ~ fst b1[τ]` and on `φ1`: `fstFill1[ρ.lift] ~ fst t1[(ρ∘τ).lift]`
    have hFill_r : RA.rel (DSub.comp τ (DSub.comp (DSub.single r) σ))
        (fstFill1.dsubst1 (r.subst τ)) (.fst (b1.dsubst τ)) := by
      have hEq : fstFill1.dsubst1 (r.subst τ) =
          .com P1' (r.subst τ) (r.subst τ) (φ1.dsubst τ) (.fst (t1.dsubst (DSub.lift τ))) (.fst (b1.dsubst τ)) := by
        simp only [fstFill1, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc,
          dsub_lift_single_wk1, Ty.dsubst_id, Dim.dshift, Dim.subst_comp,
          DSub.single_shift, Dim.subst_var, Cof.dshift, Cof.dsubst_comp, Tm.dshift, DSub.id_comp]
        rfl
      rw [hEq]
      exact com_refl_eq hAv0 rfl (hAv0.refl_left (hAv0.res τ (fst_ok hb)))
    have hFill_face : ∀ {p : Nat} (ρ : DSub p m), CofSat ρ (φ1.dsubst τ) →
        RA.rel (DSub.comp (DSub.lift (DSub.comp ρ τ)) σ)
          (fstFill1.dsubst (DSub.lift ρ)) (.fst (t1.dsubst (DSub.lift (DSub.comp ρ τ)))) := by
      intro p ρ hρ
      rw [cofSat_dsubst] at hρ
      have hφ' : CofSat DSub.id ((φ1.dsubst τ).dshift.dsubst (DSub.lift ρ)) := by
        simp only [Cof.dshift, cofSat_dsubst, DSub.id_comp, dsub_lift_comp_shift, ← DSub.comp_assoc]
        exact cofSat_mono DSub.shift (DSub.comp ρ τ) φ1 hρ
      have hFt := hAv0.refl_left (fst_ok (ht (DSub.comp ρ τ) hρ))
      have hEqT : (((Tm.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst (DSub.lift (DSub.lift ρ))).dsubst1
          ((.var 0 : Dim (m + 1)).subst (DSub.lift ρ))) =
          .fst (t1.dsubst (DSub.lift (DSub.comp ρ τ))) := by
        have hvar0 : (.var 0 : Dim (m + 1)).subst (DSub.lift ρ) = .var 0 := rfl
        rw [hvar0]
        simp only [Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp]
        congr 2
        rw [DSub.comp_assoc (DSub.lift (DSub.lift ρ)), dsub_lift_lift_wk1,
          DSub.comp_assoc (DSub.single _), DSub.comp_assoc (DSub.single _),
          dsub_single_var0_wk1, DSub.id_comp, DSub.lift_comp]
      have h0 := com_face_eq hAv0
        (A := (P1'.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift ρ)))
        (r := (r.subst τ).dshift.subst (DSub.lift ρ)) (r' := (.var 0 : Dim (m + 1)).subst (DSub.lift ρ))
        (φ := (φ1.dsubst τ).dshift.dsubst (DSub.lift ρ))
        (t := (Tm.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst (DSub.lift (DSub.lift ρ)))
        (b := (Tm.fst (b1.dsubst τ).dshift).dsubst (DSub.lift ρ))
        hφ'
        (by rw [hEqT]; exact hFt)
        (fun η hrrη => by
          have hrr' : Dim.subst (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ)) r = η 0 := by
            have hvar0 : (.var 0 : Dim (m + 1)).subst (DSub.lift ρ) = .var 0 := rfl
            rw [hvar0] at hrrη
            simpa only [Dim.dshift, Dim.subst_var, Dim.subst_comp, dsub_lift_comp_shift,
              DSub.comp_assoc] using hrrη
          have hρ' : CofSat (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ)) φ1 :=
            cofSat_mono (DSub.comp η DSub.shift) (DSub.comp ρ τ) φ1 hρ
          have hbd1 := fst_ok (hbd (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ)) hρ')
          have hSubEq : DSub.comp (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ)) (DSub.single r) =
              DSub.comp η (DSub.lift (DSub.comp ρ τ)) := by
            rw [dsub_comp_single, hrr', ← dsubExt_comp_lift, dsub_eta_ext]
          have hd : DSub.comp (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ)) (DSub.comp (DSub.single r) σ) =
              DSub.comp η (DSub.comp (DSub.lift (DSub.comp ρ τ)) σ) := by
            rw [DSub.comp_assoc, hSubEq, ← DSub.comp_assoc]
          have htm1 : ((Tm.fst (t1.dsubst1 r)).dsubst (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ))) =
              ((((Tm.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst (DSub.lift (DSub.lift ρ))).dsubst1
                ((.var 0 : Dim (m + 1)).subst (DSub.lift ρ))).dsubst η) := by
            rw [hEqT]
            simp only [Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp, hSubEq]
          have htm2 : ((Tm.fst b1).dsubst (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ))) =
              (((Tm.fst (b1.dsubst τ).dshift).dsubst (DSub.lift ρ)).dsubst η) := by
            simp only [Tm.dshift, Tm.dsubst, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc]
          rw [hd] at hbd1
          simp only [Tm.dsubst] at htm1 htm2
          rw [htm1, htm2] at hbd1
          exact hAv0.sym hbd1)
      have hEqL : fstFill1.dsubst (DSub.lift ρ) =
          .com ((P1'.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift ρ)))
            ((r.subst τ).dshift.subst (DSub.lift ρ)) ((.var 0 : Dim (m + 1)).subst (DSub.lift ρ))
            ((φ1.dsubst τ).dshift.dsubst (DSub.lift ρ))
            ((Tm.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst (DSub.lift (DSub.lift ρ)))
            ((Tm.fst (b1.dsubst τ).dshift).dsubst (DSub.lift ρ)) := rfl
      rw [hEqL, ← hEqT]; exact h0
    -- 4. Second projection `p2_1 ~ p2_2` via `hKanB0 (DSub.comp (DSub.lift τ) σ) hFill`
    have hP2eq : (RB.at (DSub.comp (DSub.lift τ) σ) fstFill1).rel (DSub.single (r'.subst τ))
        (.com (Q1'.tsubst1 fstFill1) (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
          (.snd (t1.dsubst (DSub.lift τ))) (.snd (b1.dsubst τ)))
        (.com (Q2'.tsubst1 fstFill2) (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
          (.snd (t2.dsubst (DSub.lift τ))) (.snd (b2.dsubst τ))) := by
      refine KanTy.at_id (hKanB0 (DSub.comp (DSub.lift τ) σ) hFill)
        (by
          have h0 := hQ1' DSub.id (hAv0.refl_left (by simpa only [DSub.id_comp] using hFill))
          simpa only [Ty.dsubst_id, DSub.id_comp] using h0)
        (by
          have h0 := hQ2' DSub.id (hAv0.refl_right (by simpa only [DSub.id_comp] using hFill))
          simp only [Ty.dsubst_id, DSub.id_comp] at h0
          rw [hBeq0 hFill]; exact h0)
        (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ2.dsubst τ)
        (.snd (t1.dsubst (DSub.lift τ))) (.snd (t2.dsubst (DSub.lift τ)))
        (.snd (b1.dsubst τ)) (.snd (b2.dsubst τ))
        (fun ρ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ (DSub.comp ρ τ))
        (fun ρ hρ => by
          have hρ' := (cofSat_dsubst ..).mp hρ
          have hsnd := snd_ok (ht (DSub.comp ρ τ) hρ')
          have hEqF := hBeq0 (hFill_face ρ hρ)
          have hsnd' : (RB.at (DSub.comp (DSub.lift (DSub.comp ρ τ)) σ) (fstFill1.dsubst (DSub.lift ρ))).rel DSub.id
              (.snd (t1.dsubst (DSub.lift (DSub.comp ρ τ)))) (.snd (t2.dsubst (DSub.lift (DSub.comp ρ τ)))) := by
            rw [hEqF]; exact hsnd
          simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.lift_comp, FamPer.at_rel,
            DSub.id_comp, Tm.dsubst_id, DSub.comp_assoc] using hsnd')
        (by
          have hsnd := snd_ok (hSigv0.res τ hb)
          rw [← hBeq0 hFill_r] at hsnd
          simp only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] at hsnd ⊢
          rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1]
          exact hsnd)
        (fun ρ hρ => by
          have hρ' := (cofSat_dsubst ..).mp hρ
          have hsnd := snd_ok (hbd (DSub.comp ρ τ) hρ')
          have hFr := hAv0.res ρ hFill_r
          have hFbd := fst_ok (hbd (DSub.comp ρ τ) hρ')
          rw [DSub.comp_assoc] at hFr
          have hEq := hBeq0 (hAv0.trans hFr
            (hAv0.sym (by simpa only [Tm.dsubst, Tm.dsubst_comp] using hFbd)))
          have hsnd' : (RB.at (DSub.comp (DSub.comp ρ τ) (DSub.comp (DSub.single r) σ))
              ((fstFill1.dsubst1 (r.subst τ)).dsubst ρ)).rel DSub.id
              (.snd ((t1.dsubst1 r).dsubst (DSub.comp ρ τ))) (.snd (b1.dsubst (DSub.comp ρ τ))) := by
            rw [hEq]
            simpa only [Tm.dsubst1, Tm.dsubst_comp] using hsnd
          have hGoalSub : DSub.comp (DSub.comp ρ (DSub.single (r.subst τ))) (DSub.comp (DSub.lift τ) σ) =
              DSub.comp (DSub.comp ρ τ) (DSub.comp (DSub.single r) σ) := by
            rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_comp_lift,
              ← DSub.comp_assoc, DSub.comp_assoc]
          simp only [Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp, FamPer.at_rel, DSub.id_comp] at hsnd' ⊢
          rw [hGoalSub]
          simpa only [DSub.comp_assoc, dsub_single_comp_lift] using hsnd')
    have hP2eq' : (RB.at (DSub.comp τ (DSub.comp (DSub.single r') σ)) p1_1).rel DSub.id
        (.com (Q1'.tsubst1 fstFill1) (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
          (.snd (t1.dsubst (DSub.lift τ))) (.snd (b1.dsubst τ)))
        (.com (Q2'.tsubst1 fstFill2) (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
          (.snd (t2.dsubst (DSub.lift τ))) (.snd (b2.dsubst τ))) := by
      simp only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] at hP2eq ⊢
      rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, hFill_r'.1] at hP2eq
      exact hP2eq
    exact pair_ok hAv0 hBv0 hBeq0 hP1eq hP2eq'
  -- Apply `com_from_reduct` with `w1 = comSigmaReduct P1 Q1 ...`, `w2 = comSigmaReduct P2 Q2 ...`
  have hFinal : ((SigmaPer RA RB).res σ).rel (DSub.single r')
      (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
    refine com_from_reduct (RA := (SigmaPer RA RB).res σ) (hSigv0.res_valid σ) hφ
      (fun τ hτ => by simpa only [CubPer.res_rel] using ht τ hτ)
      (by simpa only [CubPer.res_rel] using hb)
      (fun τ hτ => by simpa only [CubPer.res_rel, DSub.comp_assoc] using hbd τ hτ)
      fun _ _ => ?_
    let w1 : Tm k 0 := comSigmaReduct P1 Q1 r r' φ1 t1 b1
    let w2 : Tm k 0 := comSigmaReduct P2 Q2 r r' φ2 t2 b2
    have hw12 : (SigmaPer RA RB).rel (DSub.comp (DSub.single r') σ) w1 w2 := by
      have h0 := hReductOk DSub.id P1 P2 Q1 Q2
        (by simpa only [DSub.lift_id, DSub.id_comp] using hP1)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hP2)
        (fun {_} ρ {_ _} ha => by
          have h1 := hQ1 ρ (by simpa only [DSub.lift_id, DSub.id_comp] using ha)
          simpa only [DSub.lift_id, DSub.id_comp] using h1)
        (fun {_} ρ {_ _} ha => by
          have h1 := hQ2 ρ (by simpa only [DSub.lift_id, DSub.id_comp] using ha)
          simpa only [DSub.lift_id, DSub.id_comp] using h1)
      simpa only [DSub.id_comp, DSub.lift_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id] using h0
    have hSigRefl : ∀ {m : Nat} (τ : DSub m k), r.subst τ = r'.subst τ →
        ∀ (P : Ty (k + 1) 0) (Q : Ty (k + 1) 1) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
          (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ) (b.dsubst τ) →
          (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ)
            ((comSigmaReduct P Q r r' φ t b).dsubst τ) := by
      intro m τ hrrτ P Q φ t b hbSide
      rw [comSigmaReduct_dsubst]
      have hFstB := fst_ok hbSide
      have hSndB := snd_ok hbSide
      have hBv := hBv0 hFstB
      have hFstC := com_refl_eq hAv0 (A := P.dsubst (DSub.lift τ)) (φ := φ.dsubst τ)
        (t := .fst (t.dsubst (DSub.lift τ))) hrrτ hFstB
      have hSndC := com_refl_eq hBv
        (A := (Q.dsubst (DSub.lift τ)).tsubst1
          (.com ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1) (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
            (.fst ((t.dsubst (DSub.lift τ)).dsubst DSub.wk1)) (.fst (b.dsubst τ).dshift)))
        (φ := φ.dsubst τ) (t := .snd (t.dsubst (DSub.lift τ))) hrrτ hSndB
      have hFstPair := fst_pair_eq hAv0 (b := .com ((Q.dsubst (DSub.lift τ)).tsubst1
          (.com ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1) (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
            (.fst ((t.dsubst (DSub.lift τ)).dsubst DSub.wk1)) (.fst (b.dsubst τ).dshift)))
          (r.subst τ) (r'.subst τ) (φ.dsubst τ) (.snd (t.dsubst (DSub.lift τ))) (.snd (b.dsubst τ)))
        (hAv0.refl_left hFstC)
      have hSndPair := snd_pair_eq hBv (a := .com (P.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
          (.fst (t.dsubst (DSub.lift τ))) (.fst (b.dsubst τ)))
        (hBv.refl_left hSndC)
      exact ⟨hAv0.sym (hAv0.trans hFstPair hFstC),
        by simpa only [comSigmaReduct, FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hBv.sym (hBv.trans hSndPair hSndC)⟩
    have hSigFace : ∀ {m : Nat} (τ : DSub m k),
        ∀ (P : Ty (k + 1) 0) (Q : Ty (k + 1) 1) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
          CofSat τ φ →
          (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) →
          (∀ {p : Nat} (ρ : DSub p m),
            (SigmaPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
              (((t.dsubst1 r).dsubst τ).dsubst ρ) ((b.dsubst τ).dsubst ρ)) →
          (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) ((t.dsubst1 r').dsubst τ)
            ((comSigmaReduct P Q r r' φ t b).dsubst τ) := by
      intro m τ P Q φ t b hφτ htSide hbdSide
      rw [comSigmaReduct_dsubst]
      have hφτ0 : CofSat DSub.id (φ.dsubst τ) := by rwa [cofSat_dsubst, DSub.id_comp]
      have hFstT := fst_ok htSide
      have hSndT := snd_ok htSide
      have hBv := hBv0 hFstT
      have hFstC := com_face_eq hAv0 (A := P.dsubst (DSub.lift τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := .fst (t.dsubst (DSub.lift τ))) (b := .fst (b.dsubst τ)) hφτ0
        (by simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dsubst] using hFstT)
        (fun ρ hrrρ => by
          have hrr'' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
            simpa only [Dim.subst_comp] using hrrρ
          have h0 := fst_ok (hbdSide ρ)
          have hD : DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)) =
              DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
            rw [DSub.comp_assoc, DSub.comp_assoc, dsub_comp_single, hrr'', ← dsub_comp_single,
              ← DSub.comp_assoc, ← DSub.comp_assoc]
          rw [hD] at h0
          have hEqT : (((t.dsubst1 r).dsubst τ).dsubst ρ) = (((t.dsubst1 r').dsubst τ).dsubst ρ) := by
            rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrρ]
          rw [hEqT] at h0
          simpa only [Tm.dsubst, Tm.dsubst1, Tm.dsubst1_dsubst] using hAv0.sym h0)
      have hSndC := com_face_eq hBv
        (A := (Q.dsubst (DSub.lift τ)).tsubst1
          (.com ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1) (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
            (.fst ((t.dsubst (DSub.lift τ)).dsubst DSub.wk1)) (.fst (b.dsubst τ).dshift)))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := .snd (t.dsubst (DSub.lift τ))) (b := .snd (b.dsubst τ)) hφτ0
        (by simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dsubst] using hSndT)
        (fun ρ hrrρ => by
          have hrr'' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
            simpa only [Dim.subst_comp] using hrrρ
          have h0 := snd_ok (hbdSide ρ)
          have hD : DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)) =
              DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
            rw [DSub.comp_assoc, DSub.comp_assoc, dsub_comp_single, hrr'', ← dsub_comp_single,
              ← DSub.comp_assoc, ← DSub.comp_assoc]
          rw [hD] at h0
          have hEqT : (((t.dsubst1 r).dsubst τ).dsubst ρ) = (((t.dsubst1 r').dsubst τ).dsubst ρ) := by
            rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrρ]
          rw [hEqT] at h0
          have h0' : (RB.at (DSub.comp τ (DSub.comp (DSub.single r') σ)) (.fst ((t.dsubst1 r').dsubst τ))).rel
              (DSub.comp ρ DSub.id) (((Tm.snd ((t.dsubst1 r').dsubst τ)).dsubst ρ)) ((Tm.snd (b.dsubst τ)).dsubst ρ) := by
            simpa only [Tm.dsubst, FamPer.at_rel, DSub.id_comp, DSub.comp_id, Tm.dsubst_id, DSub.comp_assoc] using h0
          simpa only [Tm.dsubst, Tm.dsubst1, Tm.dsubst1_dsubst] using hBv.sym h0')
      have hFstPair := fst_pair_eq hAv0
        (b := .com ((Q.dsubst (DSub.lift τ)).tsubst1
          (.com ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1) (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
            (.fst ((t.dsubst (DSub.lift τ)).dsubst DSub.wk1)) (.fst (b.dsubst τ).dshift)))
          (r.subst τ) (r'.subst τ) (φ.dsubst τ) (.snd (t.dsubst (DSub.lift τ))) (.snd (b.dsubst τ)))
        (hAv0.refl_left hFstC)
      have hSndPair := snd_pair_eq hBv
        (a := .com (P.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
          (.fst (t.dsubst (DSub.lift τ))) (.fst (b.dsubst τ)))
        (hBv.refl_left hSndC)
      exact ⟨by simpa only [comSigmaReduct, Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dsubst] using
               hAv0.sym (hAv0.trans hFstPair hFstC),
        by
          have hSnd := hBv.sym (hBv.trans hSndPair hSndC)
          simp only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] at hSnd
          simpa only [comSigmaReduct, Tm.dsubst, Tm.dsubst1, Tm.dsubst1_dsubst] using hSnd⟩
    refine ⟨w1, w2, by simpa only [CubPer.res_rel] using hw12, fun τ hrrτ => ?_, fun τ hφτ => ?_,
      fun τ hrrτ hφτ => ?_⟩
    · have hbτ : (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b1.dsubst τ) (b2.dsubst τ) := by
        have h0 := hSigv0.res τ hb
        rwa [DSub.comp_assoc, dsub_comp_single, hrrτ, ← dsub_comp_single, ← DSub.comp_assoc] at h0
      exact ⟨by simpa only [CubPer.res_rel, DSub.comp_assoc] using hSigRefl τ hrrτ P1 Q1 φ1 t1 b1 (hSigv0.refl_left hbτ),
             by simpa only [CubPer.res_rel, DSub.comp_assoc] using hSigRefl τ hrrτ P2 Q2 φ2 t2 b2 (hSigv0.refl_right hbτ)⟩
    · have hφτ2 := (hφ τ).mp hφτ
      have htτ := hSigv0.res (DSub.single (r'.subst τ)) (ht τ hφτ)
      rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, ← Tm.dsubst1,
        ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at htτ
      have hbd1 : ∀ {p : Nat} (ρ : DSub p _),
          (SigmaPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t1.dsubst1 r).dsubst τ).dsubst ρ) ((b1.dsubst τ).dsubst ρ) := fun ρ => by
        have h0 := hbd (DSub.comp ρ τ) (cofSat_mono ρ τ φ1 hφτ)
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0
      have hbd2 : ∀ {p : Nat} (ρ : DSub p _),
          (SigmaPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t2.dsubst1 r).dsubst τ).dsubst ρ) ((b2.dsubst τ).dsubst ρ) := fun ρ => by
        have h0 := hbd1 ρ
        have ht_r := hSigv0.res (DSub.single (r.subst (DSub.comp ρ τ))) (ht (DSub.comp ρ τ) (cofSat_mono ρ τ φ1 hφτ))
        rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, ← Tm.dsubst1,
          ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at ht_r
        have hb_r := hSigv0.res (DSub.comp ρ τ) hb
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using
          hSigv0.trans (hSigv0.sym ht_r) (hSigv0.trans (by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0) hb_r)
      exact ⟨by simpa only [CubPer.res_rel, DSub.comp_assoc] using
               hSigFace τ P1 Q1 φ1 t1 b1 hφτ (hSigv0.refl_left htτ) hbd1,
             by simpa only [CubPer.res_rel, DSub.comp_assoc] using
               hSigFace τ P2 Q2 φ2 t2 b2 hφτ2 (hSigv0.refl_right htτ) hbd2⟩
    · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
      have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
      have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
      have hH1 := hHead1Fn (DSub.comp (DSub.lift τ) σ)
        (by
          have h0 := semTyAt_dsubst (DSub.lift τ) hA1
          rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
      have hH2 := hHead2Fn (DSub.comp (DSub.lift τ) σ)
        (by
          have h0 := semTyAt_dsubst (DSub.lift τ) hA2
          rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
      obtain ⟨P1', Q1', hsP1', hP1', hQ1'⟩ := hH1
      obtain ⟨P2', Q2', hsP2', hP2', hQ2'⟩ := hH2
      have hStep1 : Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
          (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comSigmaReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) :=
        (steps_com_ty hrrτ hf1 hsP1').trans (Steps.single (Step.com_sigma _ _ _ _ _ _ _ hrrτ hf1))
      have hStep2 : Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
          (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
          (comSigmaReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
        (steps_com_ty hrrτ hf2 hsP2').trans (Steps.single (Step.com_sigma _ _ _ _ _ _ _ hrrτ hf2))
      have hRed12 := hReductOk τ P1' P2' Q1' Q2' hP1' hP2' hQ1' hQ2'
      have hRed1w := hReductOk τ P1' (P2.dsubst (DSub.lift τ)) Q1' (Q2.dsubst (DSub.lift τ))
        hP1'
        (by have h0 := semTyAt_dsubst (DSub.lift τ) hP2; rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
        hQ1'
        (fun {_} ρ {_ _} ha => by
          have h0 := hQ2 (DSub.comp ρ (DSub.lift τ)) (by simpa only [DSub.comp_assoc] using ha)
          simpa only [Ty.dsubst_comp, DSub.comp_assoc] using h0)
      have hW12 : (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (w1.dsubst τ) (w2.dsubst τ) :=
        hSigv0.res τ hw12
      simp only [w1, w2, comSigmaReduct_dsubst] at hW12
      have hEq1 : (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comSigmaReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (w1.dsubst τ) := by
        simp only [w1, comSigmaReduct_dsubst]
        exact hSigv0.trans hRed1w (hSigv0.sym hW12)
      have hEq2 : (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comSigmaReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
          (w2.dsubst τ) := by
        simp only [w2, comSigmaReduct_dsubst]
        exact hSigv0.trans (hSigv0.sym hRed12) hRed1w
      exact ⟨_, _, hStep1, hStep2,
        by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq1,
        by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq2⟩
  simpa only [CubPer.res_rel] using hFinal

/-- Dimension substitution identity:
    `DSub.comp (DSub.lift ρ) DSub.swap01 = dsubExt (DSub.lift (DSub.comp ρ DSub.shift)) (ρ 0).dshift`. -/
theorem dsub_lift_comp_swap01 {p m : Nat} (ρ : DSub p (m + 1)) :
    DSub.comp (DSub.lift ρ) DSub.swap01 = dsubExt (DSub.lift (DSub.comp ρ DSub.shift)) (ρ 0).dshift := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · simp only [DSub.comp, DSub.lift, DSub.swap01, dsubExt, DSub.shift, Fin.cases_succ, Dim.subst]
      cases ρ l.succ <;> rfl

/-- Core lemma: `comPathPReduct` preserves `PathPPer` for any semantically equal `(P1', u0', u1') ~ (P2', v0', v1')`. -/
theorem comPathPReduct_ok {S : Sig} {l d k : Nat} {A10 A20 : Ty (d + 1) 0}
    {a0 a1 : Tm d 0} {RA : CubPer (d + 1)}
    (hA0 : SemTyAt S l A10 A20 RA)
    (hKanA0 : KanTy S l A10 A20 RA)
    {σ : DSub (k + 1) d} {r r' : Dim k} {φ1 φ2 : Cof k}
    {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (PathPPer RA a0 a1).rel (DSub.comp (DSub.lift τ) σ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : (PathPPer RA a0 a1).rel (DSub.comp (DSub.single r) σ) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r) σ)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    ∀ {m : Nat} (τ : DSub m k)
      (P1' P2' : Ty (m + 2) 0) (u0' u1' v0' v1' : Tm (m + 1) 0),
      SemTyAt S l P1' (A10.dsubst (DSub.lift (DSub.comp (DSub.lift τ) σ)))
        (RA.res (DSub.lift (DSub.comp (DSub.lift τ) σ))) →
      SemTyAt S l P2' (A20.dsubst (DSub.lift (DSub.comp (DSub.lift τ) σ)))
        (RA.res (DSub.lift (DSub.comp (DSub.lift τ) σ))) →
      RA.rel (dsubExt (DSub.comp (DSub.lift τ) σ) .zero) u0' (a0.dsubst (DSub.comp (DSub.lift τ) σ)) →
      RA.rel (dsubExt (DSub.comp (DSub.lift τ) σ) .zero) v0' (a0.dsubst (DSub.comp (DSub.lift τ) σ)) →
      RA.rel (dsubExt (DSub.comp (DSub.lift τ) σ) .one) u1' (a1.dsubst (DSub.comp (DSub.lift τ) σ)) →
      RA.rel (dsubExt (DSub.comp (DSub.lift τ) σ) .one) v1' (a1.dsubst (DSub.comp (DSub.lift τ) σ)) →
      (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (comPathPReduct P1' u0' u1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
        (comPathPReduct P2' v0' v1' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) := by
    have hAv0 : PerValid S RA := semTyAt_valid hA0
    have hPathV0 : PerValid S (PathPPer RA a0 a1) := perValid_pathP hAv0
    intro m τ P1' P2' u0' u1' v0' v1' hP1' hP2' hu0' hv0' hu1' hv1'
    let φ_ext1 : Cof (m + 1) := .cor (φ1.dsubst τ).dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
    let φ_ext2 : Cof (m + 1) := .cor (φ2.dsubst τ).dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
    let tube1 : Tm (m + 2) 0 :=
      .split (φ1.dsubst τ).dshift.dshift (.papp ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1))
        (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
        (.split (.ceq (.var 1) .zero) (u0'.dsubst DSub.wk1)
                (.ceq (.var 1) .one) (u1'.dsubst DSub.wk1))
    let tube2 : Tm (m + 2) 0 :=
      .split (φ2.dsubst τ).dshift.dshift (.papp ((t2.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1))
        (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
        (.split (.ceq (.var 1) .zero) (v0'.dsubst DSub.wk1)
                (.ceq (.var 1) .one) (v1'.dsubst DSub.wk1))
    let cap1 : Tm (m + 1) 0 := .papp (b1.dsubst τ).dshift (.var 0)
    let cap2 : Tm (m + 1) 0 := .papp (b2.dsubst τ).dshift (.var 0)
    let σ_sw : DSub (m + 2) (d + 1) := DSub.comp DSub.swap01 (DSub.lift (DSub.comp (DSub.lift τ) σ))
    -- 1. Key cube-map identities along `σ_sw`
    have hSubR' : DSub.comp (DSub.single (r'.subst τ).dshift) σ_sw =
        DSub.lift (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
      simp only [σ_sw]
      rw [DSub.comp_assoc, dsub_single_dshift_swap01, DSub.lift_comp, DSub.comp_assoc,
        dsub_single_comp_lift, ← DSub.comp_assoc]
    have hSubR : DSub.comp (DSub.single (r.subst τ).dshift) σ_sw =
        DSub.lift (DSub.comp τ (DSub.comp (DSub.single r) σ)) := by
      simp only [σ_sw]
      rw [DSub.comp_assoc, dsub_single_dshift_swap01, DSub.lift_comp, DSub.comp_assoc,
        dsub_single_comp_lift, ← DSub.comp_assoc]
    have hSubLift : ∀ {p : Nat} (ρ : DSub p (m + 1)),
        DSub.comp (DSub.lift ρ) σ_sw =
        dsubExt (DSub.comp (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ)) σ) (ρ 0).dshift := by
      intro p ρ
      simp only [σ_sw]
      rw [DSub.comp_assoc, dsub_lift_comp_swap01, dsubExt_comp_lift, DSub.comp_assoc, DSub.lift_comp]
    -- 2. Equivalence of `φ_ext1` and `φ_ext2`
    have hφext : ∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ φ_ext1 ↔ CofSat ρ φ_ext2 := by
      intro p ρ
      simp only [φ_ext1, φ_ext2, Cof.dshift, CofSat, cofSat_dsubst]
      exact or_congr (hφ (DSub.comp (DSub.comp ρ DSub.shift) τ)) Iff.rfl
    -- 3. `tube1[ρ.lift] ~ tube2[ρ.lift]` on `CofSat ρ φ_ext1`
    have hTube : ∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ φ_ext1 →
        RA.rel (DSub.comp (DSub.lift ρ) σ_sw) (tube1.dsubst (DSub.lift ρ)) (tube2.dsubst (DSub.lift ρ)) := by
      intro p ρ hρ
      have hcov : CofSat DSub.id (.cor ((φ1.dsubst τ).dshift.dshift.dsubst (DSub.lift ρ))
          ((Cof.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one)).dsubst (DSub.lift ρ))) := by
        simp only [Cof.dshift, CofSat, cofSat_dsubst, DSub.id_comp, dsub_lift_comp_shift,
          Cof.dsubst, Dim.subst_var, Dim.subst_zero, Dim.subst_one, Dim.subst_id]
        rcases hρ with h1 | h2 | h3
        · left
          simp only [Cof.dshift, cofSat_dsubst] at h1
          simpa only [DSub.comp_assoc] using cofSat_mono DSub.shift (DSub.comp (DSub.comp ρ DSub.shift) τ) φ1 h1
        · right; left; have h2' : ρ 0 = .zero := h2; change (ρ 0).dshift = .zero; rw [h2']; rfl
        · right; right; have h3' : ρ 0 = .one := h3; change (ρ 0).dshift = .one; rw [h3']; rfl
      have hSubZero : ∀ {q : Nat} (η : DSub q (p + 1)),
          CofSat η ((Cof.ceq (.var 1) .zero).dsubst (DSub.lift ρ)) ↔ (ρ 0).dshift.subst η = .zero := by
        intro q η
        simp only [Cof.dsubst, CofSat, Dim.subst_var, Dim.subst_zero]
        rfl
      have hSubOne : ∀ {q : Nat} (η : DSub q (p + 1)),
          CofSat η ((Cof.ceq (.var 1) .one).dsubst (DSub.lift ρ)) ↔ (ρ 0).dshift.subst η = .one := by
        intro q η
        simp only [Cof.dsubst, CofSat, Dim.subst_var, Dim.subst_one]
        rfl
      -- Helper: on `CofSat η ((φ1[τ]).dshift.dshift[ρ.lift])`, `papp (t1[τ.lift][wk1]) (var 1)` relates to `papp (t2...)`
      have hLeftOk : ∀ {q : Nat} (η : DSub q (p + 1)),
          CofSat η ((φ1.dsubst τ).dshift.dshift.dsubst (DSub.lift ρ)) →
          RA.rel (DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw))
            (((Tm.papp ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1)).dsubst (DSub.lift ρ)).dsubst η)
            (((Tm.papp ((t2.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1)).dsubst (DSub.lift ρ)).dsubst η) := by
        intro q η hη
        have hη1 : CofSat (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)) φ1 := by
          simp only [Cof.dshift, cofSat_dsubst] at hη
          rw [← DSub.comp_assoc η (DSub.lift ρ) DSub.shift, dsub_lift_comp_shift] at hη
          simpa only [DSub.comp_assoc] using hη
        have ht0 := ht (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)) hη1
        have hpapp := papp_ok (hPathV0.res (DSub.single (η 0)) ht0) ((ρ 0).dshift.subst η)
        have hSubEq : DSub.comp (DSub.single (η 0)) (DSub.lift (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ))) =
            DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ)) := by
          rw [← DSub.lift_comp, DSub.comp_assoc, dsub_factor_lift]
        have hd : dsubExt (DSub.comp (DSub.single (η 0)) (DSub.comp (DSub.lift (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ))
            ((ρ 0).dshift.subst η) =
            DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw) := by
          rw [hSubLift, dsubExt_comp, DSub.comp_assoc, hSubEq, ← DSub.comp_assoc]
        have htm1 : ((t1.dsubst (DSub.lift (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)))).dsubst (DSub.single (η 0))) =
            (((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          rw [Tm.dsubst_comp, hSubEq, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
            ← DSub.comp_assoc η (DSub.lift ρ) DSub.wk1, dsub_lift_comp_wk1,
            ← DSub.comp_assoc η (DSub.lift (DSub.comp ρ DSub.shift)) (DSub.lift τ), DSub.lift_comp]
        have htm2 : ((t2.dsubst (DSub.lift (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)))).dsubst (DSub.single (η 0))) =
            (((t2.dsubst (DSub.lift τ)).dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          rw [Tm.dsubst_comp, hSubEq, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
            ← DSub.comp_assoc η (DSub.lift ρ) DSub.wk1, dsub_lift_comp_wk1,
            ← DSub.comp_assoc η (DSub.lift (DSub.comp ρ DSub.shift)) (DSub.lift τ), DSub.lift_comp]
        rw [hd, htm1, htm2] at hpapp
        have hv1 : Dim.subst η (Dim.subst (DSub.lift ρ) (.var 1)) = (ρ 0).dshift.subst η := rfl
        simp only [Tm.dsubst, hv1]
        exact hpapp
      -- Helper: on `(ρ 0).dshift.subst η = .zero`, `u0'[wk1][ρ.lift][η] ~ v0'[wk1][ρ.lift][η]` and agrees with `papp t1` on `φ1`
      have hZeroOk : ∀ {q : Nat} (η : DSub q (p + 1)),
          (ρ 0).dshift.subst η = .zero →
          RA.rel (DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw))
            (((u0'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η)
            (((v0'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η) ∧
          RA.rel (DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw))
            (((u0'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η)
            (a0.dsubst (DSub.comp (DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ)) := by
        intro q η h0
        have hu := hAv0.res (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) hu0'
        have hv := hAv0.res (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) hv0'
        have hd : DSub.comp (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) (dsubExt (DSub.comp (DSub.lift τ) σ) .zero) =
            DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw) := by
          rw [hSubLift, dsubExt_comp, dsubExt_comp, h0, Dim.subst_zero]
          congr 1
          rw [DSub.comp_assoc (DSub.comp η _), ← DSub.comp_assoc η (DSub.lift _), DSub.lift_comp,
            ← DSub.comp_assoc η]
        rw [hd] at hu hv
        have htmU : u0'.dsubst (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) =
            ((u0'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          simp only [Tm.dsubst_comp, dsub_lift_comp_wk1]
        have htmV : v0'.dsubst (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) =
            ((v0'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          simp only [Tm.dsubst_comp, dsub_lift_comp_wk1]
        have htmA : (a0.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) =
            a0.dsubst (DSub.comp (DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ) := by
          rw [Tm.dsubst_comp, DSub.comp_assoc (DSub.comp η _), ← DSub.comp_assoc η (DSub.lift _), DSub.lift_comp]
        rw [htmU, htmA] at hu
        rw [htmV, htmA] at hv
        exact ⟨hAv0.trans hu (hAv0.sym hv), hu⟩
      have hOneOk : ∀ {q : Nat} (η : DSub q (p + 1)),
          (ρ 0).dshift.subst η = .one →
          RA.rel (DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw))
            (((u1'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η)
            (((v1'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η) ∧
          RA.rel (DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw))
            (((u1'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η)
            (a1.dsubst (DSub.comp (DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ)) := by
        intro q η h1
        have hu := hAv0.res (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) hu1'
        have hv := hAv0.res (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) hv1'
        have hd : DSub.comp (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) (dsubExt (DSub.comp (DSub.lift τ) σ) .one) =
            DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw) := by
          rw [hSubLift, dsubExt_comp, dsubExt_comp, h1, Dim.subst_one]
          congr 1
          rw [DSub.comp_assoc (DSub.comp η _), ← DSub.comp_assoc η (DSub.lift _), DSub.lift_comp,
            ← DSub.comp_assoc η]
        rw [hd] at hu hv
        have htmU : u1'.dsubst (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) =
            ((u1'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          simp only [Tm.dsubst_comp, dsub_lift_comp_wk1]
        have htmV : v1'.dsubst (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) =
            ((v1'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          simp only [Tm.dsubst_comp, dsub_lift_comp_wk1]
        have htmA : (a1.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) =
            a1.dsubst (DSub.comp (DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ) := by
          rw [Tm.dsubst_comp, DSub.comp_assoc (DSub.comp η _), ← DSub.comp_assoc η (DSub.lift _), DSub.lift_comp]
        rw [htmU, htmA] at hu
        rw [htmV, htmA] at hv
        exact ⟨hAv0.trans hu (hAv0.sym hv), hu⟩
      -- Assemble outer `split` over `φ1` vs `var 1 = 0 ∨ var 1 = 1`
      refine split_ok hAv0
        (fun η => by
          simp only [Cof.dshift, cofSat_dsubst]
          rw [← DSub.comp_assoc η (DSub.lift ρ) DSub.shift, dsub_lift_comp_shift]
          simp only [DSub.comp_assoc]
          exact hφ (DSub.comp (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ DSub.shift)) τ))
        (fun _ => Iff.rfl) hcov hLeftOk ?_ ?_
      · intro q η hη
        have hcov2 : CofSat DSub.id (.cor (((Cof.ceq (.var 1) .zero).dsubst (DSub.lift ρ)).dsubst η)
            (((Cof.ceq (.var 1) .one).dsubst (DSub.lift ρ)).dsubst η)) := by
          rcases hη with h0 | h1
          · left; exact (cofSat_dsubst DSub.id η _).mpr (by rwa [DSub.id_comp])
          · right; exact (cofSat_dsubst DSub.id η _).mpr (by rwa [DSub.id_comp])
        refine split_ok hAv0 (fun _ => Iff.rfl) (fun _ => Iff.rfl) hcov2 ?_ ?_ ?_
        · intro s ζ hζ
          rw [cofSat_dsubst] at hζ
          have h0 := (hSubZero (DSub.comp ζ η)).mp hζ
          have hk := (hZeroOk (DSub.comp ζ η) h0).1
          simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hk
        · intro s ζ hζ
          rw [cofSat_dsubst] at hζ
          have h1 := (hSubOne (DSub.comp ζ η)).mp hζ
          have hk := (hOneOk (DSub.comp ζ η) h1).1
          simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hk
        · intro s ζ hζ0 hζ1
          rw [cofSat_dsubst] at hζ0 hζ1
          have h0 := (hSubZero (DSub.comp ζ η)).mp hζ0
          have h1 := (hSubOne (DSub.comp ζ η)).mp hζ1
          exact absurd (h0.symm.trans h1) (fun hc => by cases hc)
      · intro q η hηφ hη01
        have hη1 : CofSat (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)) φ1 := by
          simp only [Cof.dshift, cofSat_dsubst] at hηφ
          rw [← DSub.comp_assoc η (DSub.lift ρ) DSub.shift, dsub_lift_comp_shift] at hηφ
          simpa only [DSub.comp_assoc] using hηφ
        have ht0 := hPathV0.res (DSub.single (η 0))
          (ht (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)) hη1)
        have hSubEq : DSub.comp (DSub.single (η 0)) (DSub.lift (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ))) =
            DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ)) := by
          rw [← DSub.lift_comp, DSub.comp_assoc, dsub_factor_lift]
        have htm1 : ((t1.dsubst (DSub.lift (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)))).dsubst (DSub.single (η 0))) =
            (((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          rw [Tm.dsubst_comp, hSubEq, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
            ← DSub.comp_assoc η (DSub.lift ρ) DSub.wk1, dsub_lift_comp_wk1,
            ← DSub.comp_assoc η (DSub.lift (DSub.comp ρ DSub.shift)) (DSub.lift τ), DSub.lift_comp]
        rcases hη01 with hη0 | hη1'
        · have h0 := (hSubZero η).mp hη0
          have hEnd0 := ht0.2.1
          rw [DSub.comp_assoc, hSubEq, htm1] at hEnd0
          have hd0 : dsubExt (DSub.comp (DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ) .zero =
              DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw) := by
            rw [hSubLift, dsubExt_comp, h0, DSub.comp_assoc]
          rw [hd0] at hEnd0
          have hU0 := (hZeroOk η h0).2
          have hEqU := hAv0.trans hEnd0 (hAv0.sym hU0)
          have hSp := split_l_eq hAv0 (φ1 := ((Cof.ceq (.var 1) .zero).dsubst (DSub.lift ρ)).dsubst η)
            (ψ1 := ((Cof.ceq (.var 1) .one).dsubst (DSub.lift ρ)).dsubst η)
            (u1 := ((u1'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η)
            ((cofSat_dsubst DSub.id η _).mpr (by rwa [DSub.id_comp])) (hAv0.refl_right hEqU)
          have hLhs : (((Tm.papp ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1)).dsubst (DSub.lift ρ)).dsubst η) =
              .papp ((((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η) .zero := by
            have hv1 : Dim.subst η (Dim.subst (DSub.lift ρ) (.var 1)) = (ρ 0).dshift.subst η := rfl
            simp only [Tm.dsubst, hv1, h0]
          rw [hLhs]
          exact hAv0.trans hEqU (hAv0.sym hSp)
        · have h1 := (hSubOne η).mp hη1'
          have hEnd1 := ht0.2.2
          rw [DSub.comp_assoc, hSubEq, htm1] at hEnd1
          have hd1 : dsubExt (DSub.comp (DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ) .one =
              DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw) := by
            rw [hSubLift, dsubExt_comp, h1, DSub.comp_assoc]
          rw [hd1] at hEnd1
          have hU1 := (hOneOk η h1).2
          have hEqU := hAv0.trans hEnd1 (hAv0.sym hU1)
          have hSp := split_r_eq hAv0 (φ1 := ((Cof.ceq (.var 1) .zero).dsubst (DSub.lift ρ)).dsubst η)
            (ψ1 := ((Cof.ceq (.var 1) .one).dsubst (DSub.lift ρ)).dsubst η)
            (t1 := ((u0'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η)
            ((cofSat_dsubst DSub.id η _).mpr (by rwa [DSub.id_comp])) (hAv0.refl_right hEqU)
            (fun ζ hζ0 => by
              rw [cofSat_dsubst] at hζ0
              have hz := (hSubZero (DSub.comp ζ η)).mp hζ0
              have ho : (ρ 0).dshift.subst (DSub.comp ζ η) = .one := by
                rw [← Dim.subst_comp, h1]; rfl
              exact absurd (hz.symm.trans ho) (fun hc => by cases hc))
          have hLhs : (((Tm.papp ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1)).dsubst (DSub.lift ρ)).dsubst η) =
              .papp ((((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η) .one := by
            have hv1 : Dim.subst η (Dim.subst (DSub.lift ρ) (.var 1)) = (ρ 0).dshift.subst η := rfl
            simp only [Tm.dsubst, hv1, h1]
          rw [hLhs]
          exact hAv0.trans hEqU (hAv0.sym hSp)
    -- 4. Base cap `cap1 ~ cap2` at `DSub.single (r[τ]).dshift ∘ σ_sw`
    have hCap : RA.rel (DSub.comp (DSub.single (r.subst τ).dshift) σ_sw) cap1 cap2 := by
      rw [hSubR]
      have hb0 := papp_ok (hPathV0.res (DSub.comp DSub.shift τ) hb) (.var 0)
      have hd : dsubExt (DSub.comp (DSub.comp DSub.shift τ) (DSub.comp (DSub.single r) σ)) (.var 0) =
          DSub.lift (DSub.comp τ (DSub.comp (DSub.single r) σ)) := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp,
          DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
      rw [hd] at hb0
      simpa only [cap1, cap2, Tm.dshift, Tm.dsubst_comp] using hb0
    -- 5. Boundary agreement `tube1[r[τ].dshift][ρ] ~ cap1[ρ]` on `CofSat ρ φ_ext1`
    have hBd : ∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ φ_ext1 →
        RA.rel (DSub.comp ρ (DSub.comp (DSub.single (r.subst τ).dshift) σ_sw))
          ((tube1.dsubst1 (r.subst τ).dshift).dsubst ρ) (cap1.dsubst ρ) := by
      intro p ρ hρ
      rw [hSubR]
      have hSubRρ : DSub.comp ρ (DSub.lift (DSub.comp τ (DSub.comp (DSub.single r) σ))) =
          dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) (ρ 0) := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp,
          DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
      have hCapρ : cap1.dsubst ρ = .papp (b1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) (ρ 0) := by
        simp only [cap1, Tm.dshift, Tm.dsubst, Tm.dsubst_comp, Dim.subst_var, DSub.comp_assoc]
      have hSubT1 : DSub.comp (DSub.comp ρ (DSub.single (r.subst τ).dshift)) (DSub.comp DSub.wk1 (DSub.lift τ)) =
          DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.single r) := by
        rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_dshift_wk1,
          ← DSub.comp_assoc, dsub_single_comp_lift, DSub.comp_assoc, DSub.comp_assoc]
      have hSubU : DSub.comp (DSub.comp ρ (DSub.single (r.subst τ).dshift)) DSub.wk1 =
          DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ)) := by
        rw [← DSub.comp_assoc, dsub_single_dshift_wk1, DSub.comp_assoc]
      have hVar1 : Dim.subst ρ (Dim.subst (DSub.single (r.subst τ).dshift) (.var 1)) = ρ 0 := rfl
      have hCofL : (((φ1.dsubst τ).dshift.dshift.dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ) =
          φ1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ) := by
        simp only [Cof.dshift, Cof.dsubst_comp, DSub.single_shift, DSub.comp_id, DSub.comp_assoc]
      have hT1L : ((((Tm.papp ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1)).dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ)) =
          .papp ((t1.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) (ρ 0) := by
        simp only [Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp, hVar1]
        congr 2
        rw [DSub.comp_assoc ρ, hSubT1]
      have hU0L : (((u0'.dsubst DSub.wk1).dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ) =
          (u0'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift) := by
        simp only [Tm.dsubst1, Tm.dsubst_comp]
        congr 1
        rw [DSub.comp_assoc ρ, hSubU]
      have hU1L : (((u1'.dsubst DSub.wk1).dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ) =
          (u1'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift) := by
        simp only [Tm.dsubst1, Tm.dsubst_comp]
        congr 1
        rw [DSub.comp_assoc ρ, hSubU]
      have hTubeEq : (tube1.dsubst1 (r.subst τ).dshift).dsubst ρ =
          .split (φ1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ))
            (.papp ((t1.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) (ρ 0))
            (.cor (.ceq (ρ 0) .zero) (.ceq (ρ 0) .one))
            (.split (.ceq (ρ 0) .zero) ((u0'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))
                    (.ceq (ρ 0) .one) ((u1'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))) := by
        change Tm.split (((φ1.dsubst τ).dshift.dshift.dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ)
          ((((Tm.papp ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1)).dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ))
          (.cor (.ceq (Dim.subst ρ (Dim.subst (DSub.single (r.subst τ).dshift) (.var 1))) .zero)
                (.ceq (Dim.subst ρ (Dim.subst (DSub.single (r.subst τ).dshift) (.var 1))) .one))
          (.split (.ceq (Dim.subst ρ (Dim.subst (DSub.single (r.subst τ).dshift) (.var 1))) .zero)
                  (((u0'.dsubst DSub.wk1).dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ)
                  (.ceq (Dim.subst ρ (Dim.subst (DSub.single (r.subst τ).dshift) (.var 1))) .one)
                  (((u1'.dsubst DSub.wk1).dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ)) = _
        rw [hCofL, hT1L, hU0L, hU1L, hVar1]
      rw [hTubeEq, hCapρ, hSubRρ]
      rcases hρ with h1 | h2 | h3
      · simp only [Cof.dshift, cofSat_dsubst] at h1
        have hbd0 := papp_ok (hbd (DSub.comp (DSub.comp ρ DSub.shift) τ) h1) (ρ 0)
        have hSp := split_l_eq hAv0 (φ1 := φ1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ))
          (ψ1 := .cor (.ceq (ρ 0) .zero) (.ceq (ρ 0) .one))
          (u1 := .split (.ceq (ρ 0) .zero) ((u0'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))
                        (.ceq (ρ 0) .one) ((u1'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift)))
          (by rwa [cofSat_dsubst, DSub.id_comp]) (hAv0.refl_left hbd0)
        exact hAv0.trans hSp hbd0
      · have h0 : ρ 0 = .zero := h2
        rw [h0]
        have hu0r := hAv0.res (DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ))) hu0'
        have hd0 : DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ))) (dsubExt (DSub.comp (DSub.lift τ) σ) .zero) =
            dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) .zero := by
          rw [dsubExt_comp, Dim.subst_zero]
          congr 1
          rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_comp_lift]
          simp only [DSub.comp_assoc]
        rw [hd0] at hu0r
        have hA0 : (a0.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst (DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ))) =
            a0.dsubst (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) := by
          rw [Tm.dsubst_comp]
          congr 1
          rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_comp_lift]
          simp only [DSub.comp_assoc]
        rw [hA0, ← Tm.dsubst_comp, ← Tm.dsubst1] at hu0r
        have hb0 := (hPathV0.res (DSub.comp (DSub.comp ρ DSub.shift) τ) hb).2.1
        have hU0B : RA.rel (dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) .zero)
            ((u0'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))
            (.papp (b1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) .zero) :=
          hAv0.trans hu0r (hAv0.sym hb0)
        have hSpIn := split_l_eq hAv0 (φ1 := .ceq .zero .zero) (ψ1 := .ceq .zero .one)
          (u1 := (u1'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))
          rfl (hAv0.refl_left hU0B)
        have hSpOut := split_r_eq hAv0
          (φ1 := φ1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ))
          (ψ1 := .cor (.ceq .zero .zero) (.ceq .zero .one))
          (t1 := .papp ((t1.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) .zero)
          (Or.inl rfl) (hAv0.refl_left hSpIn)
          (fun η hηφ => by
            rw [cofSat_dsubst] at hηφ
            have hbd0 := papp_ok (hbd (DSub.comp η (DSub.comp (DSub.comp ρ DSub.shift) τ)) hηφ) .zero
            have hU0Bη := hAv0.res η hU0B
            have hSpInη := hAv0.res η hSpIn
            have hbd0' : RA.rel (DSub.comp η (dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) .zero))
                (.papp (((t1.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)).dsubst η) .zero)
                (.papp ((b1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)).dsubst η) .zero) := by
              rw [dsubExt_comp, Dim.subst_zero]
              simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hbd0
            have hFin := hAv0.trans hbd0' (hAv0.trans (hAv0.sym hU0Bη) (hAv0.sym hSpInη))
            simpa only [Tm.dsubst, Dim.subst_zero] using hFin)
        exact hAv0.trans hSpOut (hAv0.trans hSpIn hU0B)
      · have h1 : ρ 0 = .one := h3
        rw [h1]
        have hu1r := hAv0.res (DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ))) hu1'
        have hd1 : DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ))) (dsubExt (DSub.comp (DSub.lift τ) σ) .one) =
            dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) .one := by
          rw [dsubExt_comp, Dim.subst_one]
          congr 1
          rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_comp_lift]
          simp only [DSub.comp_assoc]
        rw [hd1] at hu1r
        have hA1 : (a1.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst (DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ))) =
            a1.dsubst (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) := by
          rw [Tm.dsubst_comp]
          congr 1
          rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_comp_lift]
          simp only [DSub.comp_assoc]
        rw [hA1, ← Tm.dsubst_comp, ← Tm.dsubst1] at hu1r
        have hb1 := (hPathV0.res (DSub.comp (DSub.comp ρ DSub.shift) τ) hb).2.2
        have hU1B : RA.rel (dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) .one)
            ((u1'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))
            (.papp (b1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) .one) :=
          hAv0.trans hu1r (hAv0.sym hb1)
        have hSpIn := split_r_eq hAv0 (φ1 := .ceq .one .zero) (ψ1 := .ceq .one .one)
          (t1 := (u0'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))
          rfl (hAv0.refl_left hU1B) (fun _ h0 => absurd h0 (by simp [CofSat]))
        have hSpOut := split_r_eq hAv0
          (φ1 := φ1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ))
          (ψ1 := .cor (.ceq .one .zero) (.ceq .one .one))
          (t1 := .papp ((t1.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) .one)
          (Or.inr rfl) (hAv0.refl_left hSpIn)
          (fun η hηφ => by
            rw [cofSat_dsubst] at hηφ
            have hbd1 := papp_ok (hbd (DSub.comp η (DSub.comp (DSub.comp ρ DSub.shift) τ)) hηφ) .one
            have hU1Bη := hAv0.res η hU1B
            have hSpInη := hAv0.res η hSpIn
            have hbd1' : RA.rel (DSub.comp η (dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) .one))
                (.papp (((t1.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)).dsubst η) .one)
                (.papp ((b1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)).dsubst η) .one) := by
              rw [dsubExt_comp, Dim.subst_one]
              simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hbd1
            have hFin := hAv0.trans hbd1' (hAv0.trans (hAv0.sym hU1Bη) (hAv0.sym hSpInη))
            simpa only [Tm.dsubst, Dim.subst_one] using hFin)
        exact hAv0.trans hSpOut (hAv0.trans hSpIn hU1B)
    -- 6. Apply `hKanA0 σ_sw` to get the inner `com` relation along `DSub.lift (τ ∘ single r' ∘ σ)`
    have hInner : RA.rel (DSub.lift (DSub.comp τ (DSub.comp (DSub.single r') σ)))
        (.com (P1'.dsubst DSub.swap01) (r.subst τ).dshift (r'.subst τ).dshift φ_ext1 tube1 cap1)
        (.com (P2'.dsubst DSub.swap01) (r.subst τ).dshift (r'.subst τ).dshift φ_ext2 tube2 cap2) := by
      have h0 := hKanA0 σ_sw
        (by
          have h1 := semTyAt_dsubst DSub.swap01 hP1'
          simp only [Ty.dsubst_comp, CubPer.res_comp] at h1
          exact h1)
        (by
          have h1 := semTyAt_dsubst DSub.swap01 hP2'
          simp only [Ty.dsubst_comp, CubPer.res_comp] at h1
          exact h1)
        (r.subst τ).dshift (r'.subst τ).dshift φ_ext1 φ_ext2 tube1 tube2 cap1 cap2
        hφext hTube hCap hBd
      rwa [hSubR'] at h0
    -- 7. Endpoints of the inner `com` at `j = 0` and `j = 1`
    have hEnd0 : RA.rel (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero)
        ((Tm.com (P1'.dsubst DSub.swap01) (r.subst τ).dshift (r'.subst τ).dshift φ_ext1 tube1 cap1).dsubst1 .zero)
        (a0.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))) := by
      have hSubZ : DSub.comp (DSub.single .zero) (DSub.lift (DSub.comp τ (DSub.comp (DSub.single r') σ))) =
          dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero := by
        rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
      have hU0r' : RA.rel (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero)
          (u0'.dsubst1 (r'.subst τ)) (a0.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))) := by
        have h0 := hAv0.res (DSub.single (r'.subst τ)) hu0'
        have hd : DSub.comp (DSub.single (r'.subst τ)) (dsubExt (DSub.comp (DSub.lift τ) σ) .zero) =
            dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero := by
          rw [dsubExt_comp, Dim.subst_zero, DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc]
        have ha : (a0.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst (DSub.single (r'.subst τ)) =
            a0.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
          simp only [Tm.dsubst_comp, DSub.comp_assoc, dsub_single_comp_lift]
        rw [hd, ha, ← Tm.dsubst1] at h0; exact h0
      have hT1Z : ((tube1.dsubst (DSub.lift (DSub.single .zero))).dsubst1 (r'.subst τ)) =
          .split (φ1.dsubst τ) (.papp ((t1.dsubst1 r').dsubst τ) .zero)
            (.cor (.ceq .zero .zero) (.ceq .zero .one))
            (.split (.ceq .zero .zero) (u0'.dsubst1 (r'.subst τ))
                    (.ceq .zero .one) (u1'.dsubst1 (r'.subst τ))) := by
        have hvar1 : Dim.subst (DSub.single (r'.subst τ)) (Dim.subst (DSub.lift (DSub.single .zero)) (.var 1)) = .zero := rfl
        have hsubC : DSub.comp (DSub.single (r'.subst τ))
            (DSub.comp (DSub.lift (DSub.single .zero)) (DSub.comp DSub.shift (DSub.comp DSub.shift τ))) = τ := by
          rw [DSub.comp_assoc (DSub.lift _), dsub_lift_comp_shift,
            DSub.comp_assoc (DSub.single (r'.subst τ)), DSub.comp_assoc (DSub.single (r'.subst τ)),
            DSub.single_shift, DSub.id_comp, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        have hsubT : DSub.comp (DSub.single (r'.subst τ))
            (DSub.comp (DSub.lift (DSub.single .zero)) (DSub.comp DSub.wk1 (DSub.lift τ))) =
            DSub.comp τ (DSub.single r') := by
          rw [DSub.comp_assoc (DSub.lift _), dsub_lift_single_wk1, DSub.id_comp, dsub_single_comp_lift]
        have hsubU : DSub.comp (DSub.single (r'.subst τ))
            (DSub.comp (DSub.lift (DSub.single .zero)) DSub.wk1) = DSub.single (r'.subst τ) := by
          rw [dsub_lift_single_wk1, DSub.comp_id]
        simp only [tube1, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst, Cof.dsubst_comp,
          Tm.dsubst_comp, Dim.subst_zero, Dim.subst_one, hvar1, hsubC, hsubT, hsubU]
      have hSpZ : RA.rel (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero)
          ((tube1.dsubst (DSub.lift (DSub.single .zero))).dsubst1 (r'.subst τ))
          (u0'.dsubst1 (r'.subst τ)) := by
        rw [hT1Z]
        have hIn := split_l_eq hAv0 (φ1 := .ceq .zero .zero) (ψ1 := .ceq .zero .one)
          (u1 := u1'.dsubst1 (r'.subst τ)) rfl (hAv0.refl_left hU0r')
        have hOut := split_r_eq hAv0 (φ1 := φ1.dsubst τ) (ψ1 := .cor (.ceq .zero .zero) (.ceq .zero .one))
          (t1 := .papp ((t1.dsubst1 r').dsubst τ) .zero) (Or.inl rfl) (hAv0.refl_left hIn)
          (fun η hη => by
            rw [cofSat_dsubst] at hη
            have ht0 := hPathV0.res (DSub.single (r'.subst (DSub.comp η τ))) (ht (DSub.comp η τ) hη)
            have htEnd := ht0.2.1
            have hd : dsubExt (DSub.comp (DSub.single (r'.subst (DSub.comp η τ))) (DSub.comp (DSub.lift (DSub.comp η τ)) σ)) .zero =
                DSub.comp η (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero) := by
              rw [dsubExt_comp, Dim.subst_zero]
              congr 1
              rw [DSub.comp_assoc, dsub_single_comp_lift]
              simp only [DSub.comp_assoc]
            rw [hd] at htEnd
            have htm : (t1.dsubst (DSub.lift (DSub.comp η τ))).dsubst (DSub.single (r'.subst (DSub.comp η τ))) =
                ((t1.dsubst1 r').dsubst τ).dsubst η := by
              simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc]
            have ha : a0.dsubst (DSub.comp (DSub.single (r'.subst (DSub.comp η τ))) (DSub.comp (DSub.lift (DSub.comp η τ)) σ)) =
                (a0.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))).dsubst η := by
              simp only [Tm.dsubst_comp, DSub.comp_assoc, dsub_single_comp_lift]
            rw [htm, ha] at htEnd
            have hFin := hAv0.trans htEnd (hAv0.trans (hAv0.sym (hAv0.res η hU0r')) (hAv0.sym (hAv0.res η hIn)))
            simpa only [Tm.dsubst, Dim.subst_zero] using hFin)
        exact hAv0.trans hOut hIn
      have hComZ := com_face_eq hAv0
        (A := (P1'.dsubst DSub.swap01).dsubst (DSub.lift (DSub.single .zero)))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ_ext1.dsubst (DSub.single .zero))
        (t := tube1.dsubst (DSub.lift (DSub.single .zero))) (b := cap1.dsubst (DSub.single .zero))
        (Or.inr (Or.inl rfl)) (hAv0.refl_left hSpZ)
        (fun η hrrη => by
          have hrr'' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
            simpa only [Dim.subst_comp] using hrrη
          have hbdZ := hBd (DSub.comp η (DSub.single .zero)) (Or.inr (Or.inl rfl))
          have hd : DSub.comp (DSub.comp η (DSub.single .zero)) (DSub.comp (DSub.single (r.subst τ).dshift) σ_sw) =
              DSub.comp η (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero) := by
            rw [hSubR, ← DSub.comp_assoc, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp,
              dsubExt_comp, Dim.subst_zero, DSub.comp_assoc, DSub.comp_assoc, dsub_comp_single,
              hrr'', ← dsub_comp_single, ← DSub.comp_assoc, ← DSub.comp_assoc, dsubExt_comp, Dim.subst_zero]
          rw [hd] at hbdZ
          have hT1Eq : ((tube1.dsubst1 (r.subst τ).dshift).dsubst (DSub.comp η (DSub.single .zero))) =
              (((tube1.dsubst (DSub.lift (DSub.single .zero))).dsubst1 (r'.subst τ)).dsubst η) := by
            simp only [Tm.dsubst1, Tm.dsubst_comp]
            congr 1
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · change Dim.subst (DSub.comp η (DSub.single .zero)) (r.subst τ).dshift =
                Dim.subst η (r'.subst τ)
              rw [Dim.dshift, Dim.subst_comp, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
              exact hrrη
            · refine Fin.cases rfl (fun l => ?_) j
              simp only [DSub.comp, DSub.single, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
          rw [hT1Eq, ← Tm.dsubst_comp] at hbdZ
          exact hAv0.sym hbdZ)
      have hComZ' : ((Tm.com (P1'.dsubst DSub.swap01) (r.subst τ).dshift (r'.subst τ).dshift φ_ext1 tube1 cap1).dsubst1 .zero) =
          .com ((P1'.dsubst DSub.swap01).dsubst (DSub.lift (DSub.single .zero)))
            (r.subst τ) (r'.subst τ) (φ_ext1.dsubst (DSub.single .zero))
            (tube1.dsubst (DSub.lift (DSub.single .zero))) (cap1.dsubst (DSub.single .zero)) := by
        simp only [Tm.dsubst1, Tm.dsubst, Dim.dshift, Dim.subst_comp, DSub.comp_assoc,
          DSub.single_shift, DSub.id_comp]
      rw [hComZ']
      exact hAv0.trans hComZ (hAv0.trans hSpZ hU0r')
    have hEnd1 : RA.rel (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .one)
        ((Tm.com (P1'.dsubst DSub.swap01) (r.subst τ).dshift (r'.subst τ).dshift φ_ext1 tube1 cap1).dsubst1 .one)
        (a1.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))) := by
      have hU1r' : RA.rel (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .one)
          (u1'.dsubst1 (r'.subst τ)) (a1.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))) := by
        have h0 := hAv0.res (DSub.single (r'.subst τ)) hu1'
        have hd : DSub.comp (DSub.single (r'.subst τ)) (dsubExt (DSub.comp (DSub.lift τ) σ) .one) =
            dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .one := by
          rw [dsubExt_comp, Dim.subst_one, DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc]
        have ha : (a1.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst (DSub.single (r'.subst τ)) =
            a1.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
          simp only [Tm.dsubst_comp, DSub.comp_assoc, dsub_single_comp_lift]
        rw [hd, ha, ← Tm.dsubst1] at h0; exact h0
      have hT1O : ((tube1.dsubst (DSub.lift (DSub.single .one))).dsubst1 (r'.subst τ)) =
          .split (φ1.dsubst τ) (.papp ((t1.dsubst1 r').dsubst τ) .one)
            (.cor (.ceq .one .zero) (.ceq .one .one))
            (.split (.ceq .one .zero) (u0'.dsubst1 (r'.subst τ))
                    (.ceq .one .one) (u1'.dsubst1 (r'.subst τ))) := by
        have hvar1 : Dim.subst (DSub.single (r'.subst τ)) (Dim.subst (DSub.lift (DSub.single .one)) (.var 1)) = .one := rfl
        have hsubC : DSub.comp (DSub.single (r'.subst τ))
            (DSub.comp (DSub.lift (DSub.single .one)) (DSub.comp DSub.shift (DSub.comp DSub.shift τ))) = τ := by
          rw [DSub.comp_assoc (DSub.lift _), dsub_lift_comp_shift,
            DSub.comp_assoc (DSub.single (r'.subst τ)), DSub.comp_assoc (DSub.single (r'.subst τ)),
            DSub.single_shift, DSub.id_comp, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        have hsubT : DSub.comp (DSub.single (r'.subst τ))
            (DSub.comp (DSub.lift (DSub.single .one)) (DSub.comp DSub.wk1 (DSub.lift τ))) =
            DSub.comp τ (DSub.single r') := by
          rw [DSub.comp_assoc (DSub.lift _), dsub_lift_single_wk1, DSub.id_comp, dsub_single_comp_lift]
        have hsubU : DSub.comp (DSub.single (r'.subst τ))
            (DSub.comp (DSub.lift (DSub.single .one)) DSub.wk1) = DSub.single (r'.subst τ) := by
          rw [dsub_lift_single_wk1, DSub.comp_id]
        simp only [tube1, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst, Cof.dsubst_comp,
          Tm.dsubst_comp, Dim.subst_zero, Dim.subst_one, hvar1, hsubC, hsubT, hsubU]
      have hSpO : RA.rel (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .one)
          ((tube1.dsubst (DSub.lift (DSub.single .one))).dsubst1 (r'.subst τ))
          (u1'.dsubst1 (r'.subst τ)) := by
        rw [hT1O]
        have hIn := split_r_eq hAv0 (φ1 := .ceq .one .zero) (ψ1 := .ceq .one .one)
          (t1 := u0'.dsubst1 (r'.subst τ)) rfl (hAv0.refl_left hU1r')
          (fun _ h0 => absurd h0 (by simp [CofSat]))
        have hOut := split_r_eq hAv0 (φ1 := φ1.dsubst τ) (ψ1 := .cor (.ceq .one .zero) (.ceq .one .one))
          (t1 := .papp ((t1.dsubst1 r').dsubst τ) .one) (Or.inr rfl) (hAv0.refl_left hIn)
          (fun η hη => by
            rw [cofSat_dsubst] at hη
            have ht0 := hPathV0.res (DSub.single (r'.subst (DSub.comp η τ))) (ht (DSub.comp η τ) hη)
            have htEnd := ht0.2.2
            have hd : dsubExt (DSub.comp (DSub.single (r'.subst (DSub.comp η τ))) (DSub.comp (DSub.lift (DSub.comp η τ)) σ)) .one =
                DSub.comp η (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .one) := by
              rw [dsubExt_comp, Dim.subst_one]
              congr 1
              rw [DSub.comp_assoc, dsub_single_comp_lift]
              simp only [DSub.comp_assoc]
            rw [hd] at htEnd
            have htm : (t1.dsubst (DSub.lift (DSub.comp η τ))).dsubst (DSub.single (r'.subst (DSub.comp η τ))) =
                ((t1.dsubst1 r').dsubst τ).dsubst η := by
              simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc]
            have ha : a1.dsubst (DSub.comp (DSub.single (r'.subst (DSub.comp η τ))) (DSub.comp (DSub.lift (DSub.comp η τ)) σ)) =
                (a1.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))).dsubst η := by
              simp only [Tm.dsubst_comp, DSub.comp_assoc, dsub_single_comp_lift]
            rw [htm, ha] at htEnd
            have hFin := hAv0.trans htEnd (hAv0.trans (hAv0.sym (hAv0.res η hU1r')) (hAv0.sym (hAv0.res η hIn)))
            simpa only [Tm.dsubst, Dim.subst_one] using hFin)
        exact hAv0.trans hOut hIn
      have hComO := com_face_eq hAv0
        (A := (P1'.dsubst DSub.swap01).dsubst (DSub.lift (DSub.single .one)))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ_ext1.dsubst (DSub.single .one))
        (t := tube1.dsubst (DSub.lift (DSub.single .one))) (b := cap1.dsubst (DSub.single .one))
        (Or.inr (Or.inr rfl)) (hAv0.refl_left hSpO)
        (fun η hrrη => by
          have hrr'' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
            simpa only [Dim.subst_comp] using hrrη
          have hbdO := hBd (DSub.comp η (DSub.single .one)) (Or.inr (Or.inr rfl))
          have hd : DSub.comp (DSub.comp η (DSub.single .one)) (DSub.comp (DSub.single (r.subst τ).dshift) σ_sw) =
              DSub.comp η (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .one) := by
            rw [hSubR, ← DSub.comp_assoc, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp,
              dsubExt_comp, Dim.subst_one, DSub.comp_assoc, DSub.comp_assoc, dsub_comp_single,
              hrr'', ← dsub_comp_single, ← DSub.comp_assoc, ← DSub.comp_assoc, dsubExt_comp, Dim.subst_one]
          rw [hd] at hbdO
          have hT1Eq : ((tube1.dsubst1 (r.subst τ).dshift).dsubst (DSub.comp η (DSub.single .one))) =
              (((tube1.dsubst (DSub.lift (DSub.single .one))).dsubst1 (r'.subst τ)).dsubst η) := by
            simp only [Tm.dsubst1, Tm.dsubst_comp]
            congr 1
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · change Dim.subst (DSub.comp η (DSub.single .one)) (r.subst τ).dshift =
                Dim.subst η (r'.subst τ)
              rw [Dim.dshift, Dim.subst_comp, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
              exact hrrη
            · refine Fin.cases rfl (fun l => ?_) j
              simp only [DSub.comp, DSub.single, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
          rw [hT1Eq, ← Tm.dsubst_comp] at hbdO
          exact hAv0.sym hbdO)
      have hComO' : ((Tm.com (P1'.dsubst DSub.swap01) (r.subst τ).dshift (r'.subst τ).dshift φ_ext1 tube1 cap1).dsubst1 .one) =
          .com ((P1'.dsubst DSub.swap01).dsubst (DSub.lift (DSub.single .one)))
            (r.subst τ) (r'.subst τ) (φ_ext1.dsubst (DSub.single .one))
            (tube1.dsubst (DSub.lift (DSub.single .one))) (cap1.dsubst (DSub.single .one)) := by
        simp only [Tm.dsubst1, Tm.dsubst, Dim.dshift, Dim.subst_comp, DSub.comp_assoc,
          DSub.single_shift, DSub.id_comp]
      rw [hComO']
      exact hAv0.trans hComO (hAv0.trans hSpO hU1r')
    exact plam_ok hAv0 hInner hEnd0 hEnd1

theorem comPathPReduct_refl_eq {S : Sig} {d k : Nat} {a0 a1 : Tm d 0} {RA : CubPer (d + 1)}
    (hAv0 : PerValid S RA) {σ : DSub (k + 1) d} {r r' : Dim k} :
    ∀ {m : Nat} (τ : DSub m k), r.subst τ = r'.subst τ →
      ∀ (P : Ty (k + 2) 0) (w0 w1' : Tm (k + 1) 0) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ) (b.dsubst τ) →
        (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ)
          ((comPathPReduct P w0 w1' r r' φ t b).dsubst τ) := by
      intro m τ hrrτ P w0 w1' φ t b hbSide
      refine ⟨fun ρ s => ?_, hbSide.2.1, hbSide.2.2⟩
      let τ' : DSub _ k := DSub.comp ρ τ
      have hrr' : r.subst τ' = r'.subst τ' := by simp only [τ', ← Dim.subst_comp, hrrτ]
      have hB : RA.rel (dsubExt (DSub.comp τ' (DSub.comp (DSub.single r') σ)) s)
          (.papp (b.dsubst τ') s) (.papp (b.dsubst τ') s) := by
        simpa only [τ', Tm.dsubst_comp, DSub.comp_assoc] using hbSide.1 ρ s
      rw [Tm.dsubst_comp (t := comPathPReduct P w0 w1' r r' φ t b), comPathPReduct_dsubst]
      let inner : Tm (_ + 1) 0 :=
        .com ((P.dsubst (DSub.lift (DSub.lift τ'))).dsubst DSub.swap01)
          (r.subst τ').dshift (r'.subst τ').dshift
          (.cor (φ.dsubst τ').dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)))
          (.split (φ.dsubst τ').dshift.dshift (.papp ((t.dsubst (DSub.lift τ')).dsubst DSub.wk1) (.var 1))
            (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
            (.split (.ceq (.var 1) .zero) ((w0.dsubst (DSub.lift τ')).dsubst DSub.wk1)
                    (.ceq (.var 1) .one) ((w1'.dsubst (DSub.lift τ')).dsubst DSub.wk1)))
          (.papp (b.dsubst τ').dshift (.var 0))
      have hComR : RA.rel (dsubExt (DSub.comp τ' (DSub.comp (DSub.single r') σ)) s)
          (inner.dsubst1 s) (.papp (b.dsubst τ') s) := by
        have hEq : inner.dsubst1 s =
            .com (((P.dsubst (DSub.lift (DSub.lift τ'))).dsubst DSub.swap01).dsubst (DSub.lift (DSub.single s)))
              (r.subst τ') (r'.subst τ')
              ((Cof.cor (φ.dsubst τ').dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))).dsubst (DSub.single s))
              ((Tm.split (φ.dsubst τ').dshift.dshift (.papp ((t.dsubst (DSub.lift τ')).dsubst DSub.wk1) (.var 1))
                (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
                (.split (.ceq (.var 1) .zero) ((w0.dsubst (DSub.lift τ')).dsubst DSub.wk1)
                        (.ceq (.var 1) .one) ((w1'.dsubst (DSub.lift τ')).dsubst DSub.wk1))).dsubst (DSub.lift (DSub.single s)))
              (.papp (b.dsubst τ') s) := by
          simp only [inner, Tm.dsubst1, Tm.dsubst, Dim.dshift, Dim.subst_comp, DSub.comp_assoc,
            DSub.single_shift, DSub.id_comp, Tm.dshift, Tm.dsubst_comp, Dim.subst_var]
          rfl
        rw [hEq]
        exact com_refl_eq hAv0 hrr' hB
      have hPapp := papp_plam_eq hAv0 (t := inner) (r := s) (hAv0.refl_left hComR)
      simpa only [comPathPReduct, inner, τ', Tm.dsubst_comp, DSub.comp_assoc] using
        hAv0.sym (hAv0.trans hPapp hComR)

theorem comPathPReduct_face_eq {S : Sig} {d k : Nat} {a0 a1 : Tm d 0} {RA : CubPer (d + 1)}
    (hAv0 : PerValid S RA) {σ : DSub (k + 1) d} {r r' : Dim k} :
    ∀ {m : Nat} (τ : DSub m k),
      ∀ (P : Ty (k + 2) 0) (w0 w1' : Tm (k + 1) 0) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        CofSat τ φ →
        (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) →
        (∀ {p : Nat} (ρ : DSub p m),
          (PathPPer RA a0 a1).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t.dsubst1 r).dsubst τ).dsubst ρ) ((b.dsubst τ).dsubst ρ)) →
        (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) ((t.dsubst1 r').dsubst τ)
          ((comPathPReduct P w0 w1' r r' φ t b).dsubst τ) := by
      intro m τ P w0 w1' φ t b hφτ htSide hbdSide
      refine ⟨fun ρ s => ?_, htSide.2.1, htSide.2.2⟩
      let τ' : DSub _ k := DSub.comp ρ τ
      have hφτ' : CofSat τ' φ := cofSat_mono ρ τ φ hφτ
      have hT : RA.rel (dsubExt (DSub.comp τ' (DSub.comp (DSub.single r') σ)) s)
          (.papp ((t.dsubst1 r').dsubst τ') s) (.papp ((t.dsubst1 r').dsubst τ') s) := by
        simpa only [τ', Tm.dsubst_comp, DSub.comp_assoc] using htSide.1 ρ s
      rw [Tm.dsubst_comp (t := comPathPReduct P w0 w1' r r' φ t b), comPathPReduct_dsubst]
      let inner : Tm (_ + 1) 0 :=
        .com ((P.dsubst (DSub.lift (DSub.lift τ'))).dsubst DSub.swap01)
          (r.subst τ').dshift (r'.subst τ').dshift
          (.cor (φ.dsubst τ').dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)))
          (.split (φ.dsubst τ').dshift.dshift (.papp ((t.dsubst (DSub.lift τ')).dsubst DSub.wk1) (.var 1))
            (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
            (.split (.ceq (.var 1) .zero) ((w0.dsubst (DSub.lift τ')).dsubst DSub.wk1)
                    (.ceq (.var 1) .one) ((w1'.dsubst (DSub.lift τ')).dsubst DSub.wk1)))
          (.papp (b.dsubst τ').dshift (.var 0))
      let tubeS : Tm (_ + 1) 0 :=
        (Tm.split (φ.dsubst τ').dshift.dshift (.papp ((t.dsubst (DSub.lift τ')).dsubst DSub.wk1) (.var 1))
          (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
          (.split (.ceq (.var 1) .zero) ((w0.dsubst (DSub.lift τ')).dsubst DSub.wk1)
                  (.ceq (.var 1) .one) ((w1'.dsubst (DSub.lift τ')).dsubst DSub.wk1))).dsubst (DSub.lift (DSub.single s))
      have hTubeSr' : tubeS.dsubst1 (r'.subst τ') =
          .split (φ.dsubst τ') (.papp ((t.dsubst1 r').dsubst τ') s)
            (.cor (.ceq s .zero) (.ceq s .one))
            (.split (.ceq s .zero) ((w0.dsubst (DSub.lift τ')).dsubst1 (r'.subst τ'))
                    (.ceq s .one) ((w1'.dsubst (DSub.lift τ')).dsubst1 (r'.subst τ'))) := by
        have hvar1 : Dim.subst (DSub.single (r'.subst τ')) (Dim.subst (DSub.lift (DSub.single s)) (.var 1)) = s := by
          change Dim.subst (DSub.single (r'.subst τ')) s.dshift = s
          rw [Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
        have hsubC : DSub.comp (DSub.single (r'.subst τ'))
            (DSub.comp (DSub.lift (DSub.single s)) (DSub.comp DSub.shift (DSub.comp DSub.shift τ'))) = τ' := by
          rw [DSub.comp_assoc (DSub.lift _), dsub_lift_comp_shift,
            DSub.comp_assoc (DSub.single (r'.subst τ')), DSub.comp_assoc (DSub.single (r'.subst τ')),
            DSub.single_shift, DSub.id_comp, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        have hsubT : DSub.comp (DSub.single (r'.subst τ'))
            (DSub.comp (DSub.lift (DSub.single s)) (DSub.comp DSub.wk1 (DSub.lift τ'))) =
            DSub.comp τ' (DSub.single r') := by
          rw [DSub.comp_assoc (DSub.lift _), dsub_lift_single_wk1, DSub.id_comp, dsub_single_comp_lift]
        simp only [tubeS, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst, Cof.dsubst_comp,
          Tm.dsubst_comp, Dim.subst_zero, Dim.subst_one, hvar1, hsubC, hsubT,
          dsub_single_comp_lift]
      have hSpL : RA.rel (dsubExt (DSub.comp τ' (DSub.comp (DSub.single r') σ)) s)
          (tubeS.dsubst1 (r'.subst τ')) (.papp ((t.dsubst1 r').dsubst τ') s) := by
        rw [hTubeSr']
        exact split_l_eq hAv0 (φ1 := φ.dsubst τ') (by rwa [cofSat_dsubst, DSub.id_comp]) hT
      have hComF : RA.rel (dsubExt (DSub.comp τ' (DSub.comp (DSub.single r') σ)) s)
          (inner.dsubst1 s) (tubeS.dsubst1 (r'.subst τ')) := by
        have hEq : inner.dsubst1 s =
            .com (((P.dsubst (DSub.lift (DSub.lift τ'))).dsubst DSub.swap01).dsubst (DSub.lift (DSub.single s)))
              (r.subst τ') (r'.subst τ')
              ((Cof.cor (φ.dsubst τ').dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))).dsubst (DSub.single s))
              tubeS (.papp (b.dsubst τ') s) := by
          simp only [inner, tubeS, Tm.dsubst1, Tm.dsubst, Dim.dshift, Dim.subst_comp, DSub.comp_assoc,
            DSub.single_shift, DSub.id_comp, Tm.dshift, Tm.dsubst_comp, Dim.subst_var]
          rfl
        rw [hEq]
        refine com_face_eq hAv0
          (Or.inl (by simp only [Cof.dshift, cofSat_dsubst, DSub.single_shift, DSub.id_comp]; exact hφτ'))
          (hAv0.refl_left hSpL) (fun η hrrη => ?_)
        have hrr'' : r.subst (DSub.comp η τ') = r'.subst (DSub.comp η τ') := by
          simpa only [Dim.subst_comp] using hrrη
        have hbd0 := papp_ok (hbdSide (DSub.comp η ρ)) (s.subst η)
        have hd : dsubExt (DSub.comp (DSub.comp η ρ) (DSub.comp τ (DSub.comp (DSub.single r) σ))) (s.subst η) =
            DSub.comp η (dsubExt (DSub.comp τ' (DSub.comp (DSub.single r') σ)) s) := by
          rw [dsubExt_comp, DSub.comp_assoc, DSub.comp_assoc, dsub_comp_single, ← DSub.comp_assoc η ρ τ]
          change dsubExt (DSub.comp (dsubExt (DSub.comp η τ') (r.subst (DSub.comp η τ'))) σ) (s.subst η) = _
          rw [hrr'', ← dsub_comp_single, ← DSub.comp_assoc, ← DSub.comp_assoc]
        rw [hd] at hbd0
        have hEqT : (((t.dsubst1 r).dsubst τ).dsubst (DSub.comp η ρ)) = (((t.dsubst1 r').dsubst τ').dsubst η) := by
          simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
          rw [← DSub.comp_assoc η ρ τ, dsub_comp_single, dsub_comp_single]
          change Tm.dsubst (dsubExt (DSub.comp η τ') (r.subst (DSub.comp η τ'))) t = _
          rw [hrr'']
        have hEqB : ((b.dsubst τ).dsubst (DSub.comp η ρ)) = ((b.dsubst τ').dsubst η) := by
          simp only [τ', Tm.dsubst_comp, DSub.comp_assoc]
        rw [hEqT, hEqB] at hbd0
        exact hAv0.trans (hAv0.sym (by simpa only [Tm.dsubst] using hbd0)) (hAv0.sym (hAv0.res η hSpL))
      have hPapp := papp_plam_eq hAv0 (t := inner) (r := s) (hAv0.refl_left hComF)
      simpa only [comPathPReduct, inner, τ', Tm.dsubst_comp, DSub.comp_assoc] using
        hAv0.sym (hAv0.trans hPapp (hAv0.trans hComF hSpL))

/-- `PathP` is `KanTy`. -/
theorem kanTy_pathP {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} {A10 A20 : Ty (d + 1) 0}
    {a0 a1 : Tm d 0} {RA : CubPer (d + 1)}
    (hA0 : SemTyAt S l A10 A20 RA)
    (hKanA0 : KanTy S l A10 A20 RA)
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ∃ (X1 X2 : Ty (k + 1) 0) (u0 u1 v0 v1 : Tm k 0),
      TySteps S (T1.dsubst ψ) (.pathP X1 u0 u1) ∧ TySteps S (T2.dsubst ψ) (.pathP X2 v0 v1) ∧
      SemTyAt S l X1 (A10.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
      SemTyAt S l X2 (A20.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
      RA.rel (dsubExt ψ .zero) u0 (a0.dsubst ψ) ∧ RA.rel (dsubExt ψ .zero) v0 (a0.dsubst ψ) ∧
      RA.rel (dsubExt ψ .one) u1 (a1.dsubst ψ) ∧ RA.rel (dsubExt ψ .one) v1 (a1.dsubst ψ)) :
    KanTy S l T1 T2 (PathPPer RA a0 a1) := by
  have hAv0 : PerValid S RA := semTyAt_valid hA0
  have hPathV0 : PerValid S (PathPPer RA a0 a1) := perValid_pathP hAv0
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hHead1Fn : ∀ {m : Nat} (ψ : DSub m d) {A : Ty m 0},
      SemTyAt S l A (T1.dsubst ψ) ((PathPPer RA a0 a1).res ψ) →
      ∃ (P : Ty (m + 1) 0) (u0 u1 : Tm m 0),
        TySteps S A (.pathP P u0 u1) ∧
        SemTyAt S l P (A10.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
        RA.rel (dsubExt ψ .zero) u0 (a0.dsubst ψ) ∧
        RA.rel (dsubExt ψ .one) u1 (a1.dsubst ψ) := by
    intro m ψ A hA
    obtain ⟨X1, _, x0, x1, _, _, hT1s, _, hX1, _, hx0, _, hx1, _⟩ := hBr ψ
    obtain ⟨P, u0, u1, hPs, hPX, hu0x, hu1x⟩ :=
      semTyAt_head_pathP hA hT1s (semTyAt_refl_left hX1)
    have hu0 : RA.rel (dsubExt ψ .zero) u0 x0 := by
      simpa only [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp] using hu0x
    have hu1 : RA.rel (dsubExt ψ .one) u1 x1 := by
      simpa only [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp] using hu1x
    exact ⟨P, u0, u1, hPs, semTyAt_trans hPX hX1, hAv0.trans hu0 hx0, hAv0.trans hu1 hx1⟩
  have hHead2Fn : ∀ {m : Nat} (ψ : DSub m d) {A : Ty m 0},
      SemTyAt S l A (T2.dsubst ψ) ((PathPPer RA a0 a1).res ψ) →
      ∃ (P : Ty (m + 1) 0) (v0 v1 : Tm m 0),
        TySteps S A (.pathP P v0 v1) ∧
        SemTyAt S l P (A20.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
        RA.rel (dsubExt ψ .zero) v0 (a0.dsubst ψ) ∧
        RA.rel (dsubExt ψ .one) v1 (a1.dsubst ψ) := by
    intro m ψ A hA
    obtain ⟨_, X2, _, _, y0, y1, _, hT2s, _, hX2, _, hy0, _, hy1⟩ := hBr ψ
    obtain ⟨P, v0, v1, hPs, hPX, hv0y, hv1y⟩ :=
      semTyAt_head_pathP hA hT2s (semTyAt_refl_left hX2)
    have hv0 : RA.rel (dsubExt ψ .zero) v0 y0 := by
      simpa only [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp] using hv0y
    have hv1 : RA.rel (dsubExt ψ .one) v1 y1 := by
      simpa only [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp] using hv1y
    exact ⟨P, v0, v1, hPs, semTyAt_trans hPX hX2, hAv0.trans hv0 hy0, hAv0.trans hv1 hy1⟩
  obtain ⟨P1, u0, u1, _, hP1, hu0, hu1⟩ := hHead1Fn σ hA1
  obtain ⟨P2, v0, v1, _, hP2, hv0, hv1⟩ := hHead2Fn σ hA2
  have hReductOk := fun {m} => comPathPReduct_ok hA0 hKanA0 (r' := r') hφ ht hb hbd (m := m)
  have hPathRefl := fun {m} => comPathPReduct_refl_eq (a0 := a0) (a1 := a1) hAv0 (σ := σ) (r := r) (r' := r') (m := m)
  have hPathFace := fun {m} => comPathPReduct_face_eq (a0 := a0) (a1 := a1) hAv0 (σ := σ) (r := r) (r' := r') (m := m)
  have hFinal : ((PathPPer RA a0 a1).res σ).rel (DSub.single r')
      (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
    refine com_from_reduct (RA := (PathPPer RA a0 a1).res σ) (hPathV0.res_valid σ) hφ
      (fun τ hτ => by simpa only [CubPer.res_rel] using ht τ hτ)
      (by simpa only [CubPer.res_rel] using hb)
      (fun τ hτ => by simpa only [CubPer.res_rel, DSub.comp_assoc] using hbd τ hτ)
      fun _ _ => ?_
    let w1 : Tm k 0 := comPathPReduct P1 u0 u1 r r' φ1 t1 b1
    let w2 : Tm k 0 := comPathPReduct P2 v0 v1 r r' φ2 t2 b2
    have hw12 : (PathPPer RA a0 a1).rel (DSub.comp (DSub.single r') σ) w1 w2 := by
      have h0 := hReductOk DSub.id P1 P2 u0 u1 v0 v1
        (by simpa only [DSub.lift_id, DSub.id_comp] using hP1)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hP2)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hu0)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hv0)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hu1)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hv1)
      simpa only [DSub.id_comp, DSub.lift_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id] using h0
    refine ⟨w1, w2, by simpa only [CubPer.res_rel] using hw12, fun τ hrrτ => ?_, fun τ hφτ => ?_,
      fun τ hrrτ hφτ => ?_⟩
    · have hbτ : (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b1.dsubst τ) (b2.dsubst τ) := by
        have h0 := hPathV0.res τ hb
        rwa [DSub.comp_assoc, dsub_comp_single, hrrτ, ← dsub_comp_single, ← DSub.comp_assoc] at h0
      exact ⟨by simpa only [CubPer.res_rel, DSub.comp_assoc] using hPathRefl τ hrrτ P1 u0 u1 φ1 t1 b1 (hPathV0.refl_left hbτ),
             by simpa only [CubPer.res_rel, DSub.comp_assoc] using hPathRefl τ hrrτ P2 v0 v1 φ2 t2 b2 (hPathV0.refl_right hbτ)⟩
    · have hφτ2 := (hφ τ).mp hφτ
      have htτ := hPathV0.res (DSub.single (r'.subst τ)) (ht τ hφτ)
      rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, ← Tm.dsubst1,
        ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at htτ
      have hbd1 : ∀ {p : Nat} (ρ : DSub p _),
          (PathPPer RA a0 a1).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t1.dsubst1 r).dsubst τ).dsubst ρ) ((b1.dsubst τ).dsubst ρ) := fun ρ => by
        have h0 := hbd (DSub.comp ρ τ) (cofSat_mono ρ τ φ1 hφτ)
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0
      have hbd2 : ∀ {p : Nat} (ρ : DSub p _),
          (PathPPer RA a0 a1).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t2.dsubst1 r).dsubst τ).dsubst ρ) ((b2.dsubst τ).dsubst ρ) := fun ρ => by
        have h0 := hbd1 ρ
        have ht_r := hPathV0.res (DSub.single (r.subst (DSub.comp ρ τ))) (ht (DSub.comp ρ τ) (cofSat_mono ρ τ φ1 hφτ))
        rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, ← Tm.dsubst1,
          ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at ht_r
        have hb_r := hPathV0.res (DSub.comp ρ τ) hb
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using
          hPathV0.trans (hPathV0.sym ht_r) (hPathV0.trans (by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0) hb_r)
      exact ⟨by simpa only [CubPer.res_rel, DSub.comp_assoc] using
               hPathFace τ P1 u0 u1 φ1 t1 b1 hφτ (hPathV0.refl_left htτ) hbd1,
             by simpa only [CubPer.res_rel, DSub.comp_assoc] using
               hPathFace τ P2 v0 v1 φ2 t2 b2 hφτ2 (hPathV0.refl_right htτ) hbd2⟩
    · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
      have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
      have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
      have hH1 := hHead1Fn (DSub.comp (DSub.lift τ) σ)
        (by have h0 := semTyAt_dsubst (DSub.lift τ) hA1; rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
      have hH2 := hHead2Fn (DSub.comp (DSub.lift τ) σ)
        (by have h0 := semTyAt_dsubst (DSub.lift τ) hA2; rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
      obtain ⟨P1', u0', u1', hsP1', hP1', hu0', hu1'⟩ := hH1
      obtain ⟨P2', v0', v1', hsP2', hP2', hv0', hv1'⟩ := hH2
      have hStep1 : Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
          (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comPathPReduct P1' u0' u1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) :=
        (steps_com_ty hrrτ hf1 hsP1').trans (Steps.single (Step.com_pathP _ _ _ _ _ _ _ _ hrrτ hf1))
      have hStep2 : Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
          (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
          (comPathPReduct P2' v0' v1' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
        (steps_com_ty hrrτ hf2 hsP2').trans (Steps.single (Step.com_pathP _ _ _ _ _ _ _ _ hrrτ hf2))
      have hRed12 := hReductOk τ P1' P2' u0' u1' v0' v1' hP1' hP2' hu0' hv0' hu1' hv1'
      have hRed1w := hReductOk τ P1' (P2.dsubst (DSub.lift (DSub.lift τ))) u0' u1'
        (v0.dsubst (DSub.lift τ)) (v1.dsubst (DSub.lift τ))
        hP1'
        (by
          have h0 := semTyAt_dsubst (DSub.lift (DSub.lift τ)) hP2
          simpa only [Ty.dsubst_comp, CubPer.res_comp, DSub.lift_comp] using h0)
        hu0'
        (by
          have h0 := hAv0.res (DSub.lift τ) hv0
          simpa only [dsubExt_comp, Dim.subst_zero, Tm.dsubst_comp] using h0)
        hu1'
        (by
          have h0 := hAv0.res (DSub.lift τ) hv1
          simpa only [dsubExt_comp, Dim.subst_one, Tm.dsubst_comp] using h0)
      have hW12 : (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (w1.dsubst τ) (w2.dsubst τ) :=
        hPathV0.res τ hw12
      simp only [w1, w2, comPathPReduct_dsubst] at hW12
      have hEq1 : (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPathPReduct P1' u0' u1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (w1.dsubst τ) := by
        simp only [w1, comPathPReduct_dsubst]
        exact hPathV0.trans hRed1w (hPathV0.sym hW12)
      have hEq2 : (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPathPReduct P2' v0' v1' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
          (w2.dsubst τ) := by
        simp only [w2, comPathPReduct_dsubst]
        exact hPathV0.trans (hPathV0.sym hRed12) hRed1w
      exact ⟨_, _, hStep1, hStep2,
        by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq1,
        by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq2⟩
  simpa only [CubPer.res_rel] using hFinal

end Feijoa.Model
