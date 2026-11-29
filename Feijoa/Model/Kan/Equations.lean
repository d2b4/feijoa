import Feijoa.Model.Kan.Universe

/-!
# Type-Directed `com` and `fhcom` Computation Equations (`Feijoa.Model.Kan.Equations`)
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ### 7B. Constructive `SplitTyPer` and Type-Directed `com` / `fhcom` Computation Equations -/

/-- Constructive PER extraction for a partial type `T : Ty d 0` at level `l`
    (no `Classical.choice`). At any restriction `ψ` where `T[ψ]` is a semantic type
    at level `l`, `(SplitTyPer S l T).res ψ` equals its unique PER. -/
def SplitTyPer (S : Sig) (l : Nat) {d : Nat} (T : Ty d 0) : CubPer d where
  rel {_} ψ u1 u2 :=
    ∃ R : CubPer _, SemTyAt S l (T.dsubst ψ) (T.dsubst ψ) R ∧ R.rel DSub.id u1 u2

theorem splitTyPer_res_eq {S : Sig} {l k d : Nat} {T1 : Ty d 0} {T2 : Ty k 0}
    {ψ : DSub k d} {R : CubPer k}
    (h : SemTyAt S l (T1.dsubst ψ) T2 R) :
    (SplitTyPer S l T1).res ψ = R := by
  have h1 := semTyAt_refl_left h
  ext m τ u1 u2
  simp only [SplitTyPer, CubPer.res_rel]
  constructor
  · rintro ⟨R', hR', hu⟩
    have hD := semTyAt_dsubst τ h1
    rw [Ty.dsubst_comp] at hD
    rw [semTyAt_unique_left hR' hD] at hu
    simpa only [CubPer.res_rel, DSub.id_comp] using hu
  · intro hu
    have hD := semTyAt_dsubst τ h1
    rw [Ty.dsubst_comp] at hD
    exact ⟨R.res τ, hD, by simpa only [CubPer.res_rel, DSub.id_comp] using hu⟩

/-- Universal `com` computation-equation lemma: equates `.com A r r' φ t b` with a
    target reduct `w` once `w` agrees with `b` on `r = r'`, `t[r']` on `φ`, and the
    weak-head reduct on open faces `r ≠ r' ∧ ¬ φ`. -/
theorem com_eq_reduct {S : Sig} {k : Nat} {RA : CubPer (k + 1)} (hRA : PerValid S RA)
    {A : Ty (k + 1) 0} {r r' : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {b w : Tm k 0}
    (hw : RA.rel (DSub.single r') w w)
    (hRefl : ∀ {m : Nat} (τ : DSub m k), r.subst τ = r'.subst τ →
      RA.rel (DSub.comp τ (DSub.single r')) (b.dsubst τ) (w.dsubst τ))
    (hFace : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RA.rel (DSub.comp τ (DSub.single r')) ((t.dsubst1 r').dsubst τ) (w.dsubst τ))
    (hOpen : ∀ {m : Nat} (τ : DSub m k), r.subst τ ≠ r'.subst τ → ¬ CofSat τ φ →
      ∃ u : Tm m 0,
        Steps S (.com (A.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
                  (φ.dsubst τ) (t.dsubst (DSub.lift τ)) (b.dsubst τ)) u ∧
        RA.rel (DSub.comp τ (DSub.single r')) u (w.dsubst τ)) :
    RA.rel (DSub.single r') (.com A r r' φ t b) w := by
  refine hRA.coh_exp_left hw fun {m} τ => ?_
  by_cases hrrτ : r.subst τ = r'.subst τ
  · refine ⟨b.dsubst τ, ?_, hRefl τ hrrτ⟩
    simp only [Tm.dsubst]
    exact Steps.single (.com_refl _ _ _ _ _ _ hrrτ)
  · by_cases hφτ : CofSat τ φ
    · refine ⟨(t.dsubst1 r').dsubst τ, ?_, hFace τ hφτ⟩
      simp only [Tm.dsubst, Tm.dsubst1_dsubst]
      exact Steps.single (.com_face _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_iff τ φ).mpr hφτ))
    · obtain ⟨u, hsu, huw⟩ := hOpen τ hrrτ hφτ
      exact ⟨u, by simpa only [Tm.dsubst] using hsu, huw⟩

/-- `com .bool r r' φ t b ~ .true` when `t ~ .true` on `φ` and `b ~ .true`. -/
theorem semTyAt_com_bool_true_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (BoolPer S).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) .true)
    (hb : (BoolPer S).rel (DSub.single r) b .true) :
    (BoolPer S).rel (DSub.single r') (.com .bool r r' φ t b) .true := by
  have hBv : PerValid S (BoolPer S (d := d + 1)) := perValid_bool
  refine com_eq_reduct hBv (Or.inl fun _ => ⟨.refl, .refl⟩)
    (fun τ hrr => by
      have h0 := hBv.res τ hb
      rw [dsub_comp_single, hrr, ← dsub_comp_single] at h0
      simpa only [Tm.dsubst] using h0)
    (fun τ hτ => by
      have h0 := hBv.res (DSub.single (r'.subst τ)) (ht τ hτ)
      rw [dsub_single_comp_lift, Tm.dsubst, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0)
    (fun τ hrrτ hφτ => ?_)
  have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
  have hbt : ∀ {p : Nat} (ν : DSub p _), Steps S (b.dsubst ν) .true := by
    rcases hb with h1 | h2
    · intro p ν; exact (h1 ν).1
    · exfalso; cases steps_nf_eq (h2 DSub.id).2 not_step_true
  exact ⟨.true, (steps_com_bool hrrτ hf (hbt τ)).trans (Steps.single (.com_bool_true _ _ _ _ hrrτ hf)),
    Or.inl fun _ => ⟨.refl, .refl⟩⟩

/-- `com .bool r r' φ t b ~ .false` when `t ~ .false` on `φ` and `b ~ .false`. -/
theorem semTyAt_com_bool_false_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (BoolPer S).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) .false)
    (hb : (BoolPer S).rel (DSub.single r) b .false) :
    (BoolPer S).rel (DSub.single r') (.com .bool r r' φ t b) .false := by
  have hBv : PerValid S (BoolPer S (d := d + 1)) := perValid_bool
  refine com_eq_reduct hBv (Or.inr fun _ => ⟨.refl, .refl⟩)
    (fun τ hrr => by
      have h0 := hBv.res τ hb
      rw [dsub_comp_single, hrr, ← dsub_comp_single] at h0
      simpa only [Tm.dsubst] using h0)
    (fun τ hτ => by
      have h0 := hBv.res (DSub.single (r'.subst τ)) (ht τ hτ)
      rw [dsub_single_comp_lift, Tm.dsubst, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0)
    (fun τ hrrτ hφτ => ?_)
  have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
  have hbf : ∀ {p : Nat} (ν : DSub p _), Steps S (b.dsubst ν) .false := by
    rcases hb with h1 | h2
    · exfalso; cases steps_nf_eq (h1 DSub.id).2 not_step_false
    · intro p ν; exact (h2 ν).1
  exact ⟨.false, (steps_com_bool hrrτ hf (hbf τ)).trans (Steps.single (.com_bool_false _ _ _ _ hrrτ hf)),
    Or.inr fun _ => ⟨.refl, .refl⟩⟩

/-- `com .nat r r' φ t b ~ .zero` when `t ~ .zero` on `φ` and `b ~ .zero`. -/
theorem semTyAt_com_nat_zero_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) .zero)
    (hb : (NatPer S).rel (DSub.single r) b .zero) :
    (NatPer S).rel (DSub.single r') (.com .nat r r' φ t b) .zero := by
  have hNv : PerValid S (NatPer S (d := d + 1)) := perValid_nat
  refine com_eq_reduct hNv ⟨0, fun _ => ⟨.refl, .refl⟩⟩
    (fun τ hrr => by
      have h0 := hNv.res τ hb
      rw [dsub_comp_single, hrr, ← dsub_comp_single] at h0
      simpa only [Tm.dsubst] using h0)
    (fun τ hτ => by
      have h0 := hNv.res (DSub.single (r'.subst τ)) (ht τ hτ)
      rw [dsub_single_comp_lift, Tm.dsubst, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0)
    (fun τ hrrτ hφτ => ?_)
  have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
  have hbz : Steps S (b.dsubst τ) .zero := by
    obtain ⟨n, hbn⟩ := hb
    cases n with
    | zero => exact (hbn τ).1
    | succ _ =>
      obtain ⟨_, _, _, hs2, _⟩ := hbn DSub.id
      cases steps_nf_eq hs2 not_step_zero
  exact ⟨.zero, (steps_com_nat hrrτ hf hbz).trans (Steps.single (.com_nat_zero _ _ _ _ hrrτ hf)),
    ⟨0, fun _ => ⟨.refl, .refl⟩⟩⟩

/-- `com .nat r r' φ t b ~ .succ (.com .nat r r' φ t0 b0)` when `t ~ .succ t0` and `b ~ .succ b0`. -/
theorem semTyAt_com_nat_succ_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t t0 : Tm (d + 1) 0) (b b0 : Tm d 0)
    (ht0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.lift τ) (t0.dsubst (DSub.lift τ)) (t0.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (.succ (t0.dsubst (DSub.lift τ))))
    (hb0 : (NatPer S).rel (DSub.single r) b0 b0)
    (hbeq : (NatPer S).rel (DSub.single r) b (.succ b0))
    (hbd0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.comp τ (DSub.single r)) ((t0.dsubst1 r).dsubst τ) (b0.dsubst τ)) :
    (NatPer S).rel (DSub.single r') (.com .nat r r' φ t b) (.succ (.com .nat r r' φ t0 b0)) := by
  have hNv : PerValid S (NatPer S (d := d + 1)) := perValid_nat
  have hCom0 : (NatPer S).rel (DSub.single r') (.com .nat r r' φ t0 b0) (.com .nat r r' φ t0 b0) :=
    semTyAt_com (semTyAt_nat (l := 0)) r r' φ φ t0 t0 b0 b0 (fun _ => Iff.rfl) ht0 hb0 hbd0
  have hSucc : ∀ {m : Nat} {ψ : DSub m (d + 1)} {u1 u2 : Tm m 0},
      (NatPer S).rel ψ u1 u2 → (NatPer S).rel ψ (.succ u1) (.succ u2) := by
    intro m ψ u1 u2 ⟨n, hn⟩
    refine ⟨n + 1, fun ρ => ⟨u1.dsubst ρ, u2.dsubst ρ, .refl, .refl, ?_⟩⟩
    have hres := (perValid_natPerN (S := S) n (d := d + 1)).res ρ hn
    cases n <;> exact fun {_} => hres
  refine com_eq_reduct hNv (hSucc hCom0) ?_ ?_ ?_
  · intro m τ hrr
    have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrr]
    have hRefl0 := com_refl_eq (hNv.res_valid (DSub.lift τ)) (A := .nat) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := t0.dsubst (DSub.lift τ)) (b := b0.dsubst τ) hrr
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hNv.res τ hb0)
    rw [CubPer.res_rel, dsub_single_comp_lift, hd] at hRefl0
    have hbτ := hNv.res τ hbeq
    rw [hd] at hbτ
    have hSuccR : (NatPer S).rel (DSub.comp τ (DSub.single r'))
        (.succ (b0.dsubst τ)) (.succ ((Tm.com .nat r r' φ t0 b0).dsubst τ)) :=
      hSucc (hNv.sym (by simpa only [Tm.dsubst, Ty.dsubst] using hRefl0))
    exact hNv.trans (by simpa only [Tm.dsubst] using hbτ) hSuccR
  · intro m τ hτ
    have ht0r' : (NatPer S).rel (DSub.comp τ (DSub.single r'))
        ((t0.dsubst1 r').dsubst τ) ((t0.dsubst1 r').dsubst τ) := by
      have h0 := hNv.res (DSub.single (r'.subst τ)) (ht0 τ hτ)
      rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have hFace0 := com_face_eq (hNv.res_valid (DSub.lift τ)) (A := .nat) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := t0.dsubst (DSub.lift τ)) (b := b0.dsubst τ)
      ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; simpa only [Tm.dsubst1_dsubst] using ht0r')
      (fun η hrrη => by
        have hη : CofSat (DSub.comp η τ) φ := cofSat_mono η τ φ hτ
        have hbdη := hbd0 (DSub.comp η τ) hη
        have hrr' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
          simpa only [Dim.subst_comp] using hrrη
        have hd : DSub.comp (DSub.comp η τ) (DSub.single r) = DSub.comp (DSub.comp η τ) (DSub.single r') := by
          rw [dsub_comp_single, dsub_comp_single, hrr']
        have heq : (t0.dsubst1 r).dsubst (DSub.comp η τ) = (t0.dsubst1 r').dsubst (DSub.comp η τ) := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr']
        rw [hd, heq] at hbdη
        rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hNv.sym hbdη)
    rw [CubPer.res_rel, dsub_single_comp_lift] at hFace0
    have hteq' : (NatPer S).rel (DSub.comp τ (DSub.single r'))
        ((t.dsubst1 r').dsubst τ) (.succ ((t0.dsubst1 r').dsubst τ)) := by
      have h0 := hNv.res (DSub.single (r'.subst τ)) (hteq τ hτ)
      rw [dsub_single_comp_lift] at h0
      simp only [Tm.dsubst] at h0
      rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    exact hNv.trans hteq' (hSucc (hNv.sym (by simpa only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst] using hFace0)))
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    -- Extract `b.dsubst τ →* .succ b0'` with `b0' ~ b0.dsubst τ`
    obtain ⟨n, hbn⟩ := hbeq
    cases n with
    | zero =>
      exfalso; cases steps_nf_eq (hbn DSub.id).2 not_step_succ
    | succ n' =>
      obtain ⟨b0', sb0', hs1, hs2, hsub⟩ := hbn τ
      have hsb0' : sb0' = b0.dsubst τ := by
        have h := steps_nf_eq hs2 not_step_succ
        cases h; rfl
      subst hsb0'
      have hb0'eq : (NatPer S).rel (DSub.single (r.subst τ)) b0' (b0.dsubst τ) :=
        ⟨n', by cases n' <;> exact hsub⟩
      have hStep : Steps S
          (.com .nat (r.subst τ) (r'.subst τ) (φ.dsubst τ) (t.dsubst (DSub.lift τ)) (b.dsubst τ))
          (.succ (.com .nat (r.subst τ) (r'.subst τ) (φ.dsubst τ)
            (.natRec .nat .zero (.var 1) (t.dsubst (DSub.lift τ))) b0')) :=
        (steps_com_nat hrrτ hf hs1).trans (Steps.single (.com_nat_succ _ _ _ _ _ hrrτ hf))
      refine ⟨.succ (.com .nat (r.subst τ) (r'.subst τ) (φ.dsubst τ)
          (.natRec .nat .zero (.var 1) (t.dsubst (DSub.lift τ))) b0'), hStep, ?_⟩
      -- Show `.natRec .nat .zero (.var 1) (t[τ.lift]) ~ t0[τ.lift]` on `φ[τ]`
      have hPredEq : ∀ {p : Nat} (η : DSub p m), CofSat η (φ.dsubst τ) →
          (NatPer S).rel (DSub.lift η)
            ((Tm.natRec .nat .zero (.var 1) (t.dsubst (DSub.lift τ))).dsubst (DSub.lift η))
            ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := fun η hη => by
        rw [cofSat_dsubst] at hη
        have htη := hteq (DSub.comp η τ) hη
        rw [← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at htη
        have hNatV : PerValid S (NatPer S (d := m + 1)) := perValid_nat
        obtain ⟨k0, hk0⟩ := htη
        cases k0 with
        | zero => exfalso; cases steps_nf_eq (hk0 DSub.id).2 not_step_succ
        | succ k' =>
          have hP : (NatPer S).rel (DSub.lift η)
              (.natRec .nat .zero (.var 1) ((t.dsubst (DSub.lift τ)).dsubst (DSub.lift η)))
              (.natRec .nat .zero (.var 1) (.succ ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)))) := by
            have hp0 := natPred_ok (d := d + 1) (ψ := DSub.comp (DSub.lift η) (DSub.lift τ)) hk0
            exact ⟨k', by cases k' <;> exact fun {_} => hp0⟩
          have ht0ok : (NatPer S).rel (DSub.lift η)
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η))
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := by
            have h0 := ht0 (DSub.comp η τ) hη
            rw [← DSub.lift_comp, ← Tm.dsubst_comp] at h0
            obtain ⟨j0, hj0⟩ := h0
            exact ⟨j0, by cases j0 <;> exact hj0⟩
          have h1 : (NatPer S).rel (DSub.lift η)
              (.natRec .nat .zero (.var 1) (.succ ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η))))
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) :=
            hNatV.coh_exp_step_left ht0ok fun ν => by
              have hs := Step.natRec_succ (S := S) .nat .zero (.var 1) (((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)).dsubst ν)
              exact Steps.single hs
          simpa only [Tm.dsubst, Ty.dsubst] using hNatV.trans hP h1
      have hComEq := semTyAt_com (semTyAt_nat (l := 0)) (r.subst τ) (r'.subst τ) (φ.dsubst τ) (φ.dsubst τ)
        (.natRec .nat .zero (.var 1) (t.dsubst (DSub.lift τ))) (t0.dsubst (DSub.lift τ))
        b0' (b0.dsubst τ) (fun _ => Iff.rfl) hPredEq hb0'eq (fun η hη => by
          have h1 := (perValid_nat (S := S) (d := m + 1)).res (DSub.single ((r.subst τ).subst η)) (hPredEq η hη)
          rw [dsub_single_comp_lift] at h1
          rw [cofSat_dsubst] at hη
          have h2 := hbd0 (DSub.comp η τ) hη
          have h3 := (perValid_nat (S := S) (d := m + 1)).res η hb0'eq
          have h1' : (NatPer S).rel (DSub.comp η (DSub.single (r.subst τ)))
              (((Tm.natRec .nat .zero (.var 1) (t.dsubst (DSub.lift τ))).dsubst1 (r.subst τ)).dsubst η)
              (((t0.dsubst (DSub.lift τ)).dsubst1 (r.subst τ)).dsubst η) := by
            rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h1
            exact h1
          have h2' : (NatPer S).rel (DSub.comp η (DSub.single (r.subst τ)))
              (((t0.dsubst (DSub.lift τ)).dsubst1 (r.subst τ)).dsubst η)
              ((b0.dsubst τ).dsubst η) := by
            rw [← Tm.dsubst1_dsubst, Tm.dsubst_comp (t := t0.dsubst1 r), Tm.dsubst_comp (t := b0)]
            obtain ⟨k0, hk0⟩ := h2
            exact ⟨k0, by cases k0 <;> exact fun {_} => hk0⟩
          have hNatVm : PerValid S (NatPer S (d := m + 1)) := perValid_nat
          exact hNatVm.trans h1' (hNatVm.trans h2' (hNatVm.sym h3)))
      have hComEq' : (NatPer S).rel (DSub.comp τ (DSub.single r'))
          (.com .nat (r.subst τ) (r'.subst τ) (φ.dsubst τ)
            (.natRec .nat .zero (.var 1) (t.dsubst (DSub.lift τ))) b0')
          ((Tm.com .nat r r' φ t0 b0).dsubst τ) := by
        obtain ⟨k0, hk0⟩ := hComEq
        exact ⟨k0, by cases k0 <;> exact fun {_} => by simpa only [Tm.dsubst, Ty.dsubst] using hk0⟩
      exact hSucc hComEq'

/-- `com (.sum A B) r r' φ t b ~ .inl (.com A r r' φ t0 b0)` when `t ~ .inl t0` and `b ~ .inl b0`. -/
theorem semTyAt_com_sum_inl_eq {S : Sig} {l d : Nat} {A B : Ty (d + 1) 0} {RA RB : CubPer (d + 1)}
    (hA : SemTyAt S l A A RA) (hB : SemTyAt S l B B RB)
    (r r' : Dim d) (φ : Cof d) (t t0 : Tm (d + 1) 0) (b b0 : Tm d 0)
    (ht0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.lift τ) (t0.dsubst (DSub.lift τ)) (t0.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SumPer S RA RB).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (.inl (t0.dsubst (DSub.lift τ))))
    (hb0 : RA.rel (DSub.single r) b0 b0)
    (hbeq : (SumPer S RA RB).rel (DSub.single r) b (.inl b0))
    (hbd0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.comp τ (DSub.single r)) ((t0.dsubst1 r).dsubst τ) (b0.dsubst τ)) :
    (SumPer S RA RB).rel (DSub.single r') (.com (.sum A B) r r' φ t b) (.inl (.com A r r' φ t0 b0)) := by
  have hAv := semTyAt_valid hA
  have hBv := semTyAt_valid hB
  have hSv := perValid_sum hAv hBv
  have hCom0 : RA.rel (DSub.single r') (.com A r r' φ t0 b0) (.com A r r' φ t0 b0) :=
    semTyAt_com hA r r' φ φ t0 t0 b0 b0 (fun _ => Iff.rfl) ht0 hb0 hbd0
  have hInl : ∀ {m : Nat} {ψ : DSub m (d + 1)} {u1 u2 : Tm m 0},
      RA.rel ψ u1 u2 → (SumPer S RA RB).rel ψ (.inl u1) (.inl u2) := fun {m ψ u1 u2} hu =>
    Or.inl ⟨u1, u2, hu, fun ρ => ⟨u1.dsubst ρ, u2.dsubst ρ, .refl, .refl,
      hAv.res ρ (hAv.refl_left hu), hAv.res ρ (hAv.refl_right hu)⟩⟩
  refine com_eq_reduct hSv (hInl hCom0) ?_ ?_ ?_
  · intro m τ hrr
    have hRefl0 := com_refl_eq (hAv.res_valid (DSub.lift τ))
      (A := A.dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := t0.dsubst (DSub.lift τ)) (b := b0.dsubst τ) hrr
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hAv.res τ hb0)
    rw [CubPer.res_rel, dsub_single_comp_lift] at hRefl0
    have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrr]
    rw [hd] at hRefl0
    have hbτ := hSv.res τ hbeq
    rw [hd] at hbτ
    exact hSv.trans (by simpa only [Tm.dsubst] using hbτ)
      (hInl (hAv.sym (by simpa only [Tm.dsubst] using hRefl0)))
  · intro m τ hτ
    have ht0r' : RA.rel (DSub.comp τ (DSub.single r'))
        ((t0.dsubst1 r').dsubst τ) ((t0.dsubst1 r').dsubst τ) := by
      have h0 := hAv.res (DSub.single (r'.subst τ)) (ht0 τ hτ)
      rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have hFace0 := com_face_eq (hAv.res_valid (DSub.lift τ))
      (A := A.dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := t0.dsubst (DSub.lift τ)) (b := b0.dsubst τ)
      ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; simpa only [Tm.dsubst1_dsubst] using ht0r')
      (fun η hrrη => by
        have hη : CofSat (DSub.comp η τ) φ := cofSat_mono η τ φ hτ
        have hbdη := hbd0 (DSub.comp η τ) hη
        have hrr' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
          simpa only [Dim.subst_comp] using hrrη
        have hd : DSub.comp (DSub.comp η τ) (DSub.single r) = DSub.comp (DSub.comp η τ) (DSub.single r') := by
          rw [dsub_comp_single, dsub_comp_single, hrr']
        have heq : (t0.dsubst1 r).dsubst (DSub.comp η τ) = (t0.dsubst1 r').dsubst (DSub.comp η τ) := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr']
        rw [hd, heq] at hbdη
        rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hAv.sym hbdη)
    rw [CubPer.res_rel, dsub_single_comp_lift] at hFace0
    have hteq' : (SumPer S RA RB).rel (DSub.comp τ (DSub.single r'))
        ((t.dsubst1 r').dsubst τ) (.inl ((t0.dsubst1 r').dsubst τ)) := by
      have h0 := hSv.res (DSub.single (r'.subst τ)) (hteq τ hτ)
      rw [dsub_single_comp_lift] at h0
      simp only [Tm.dsubst] at h0
      rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    exact hSv.trans hteq' (hInl (hAv.sym (by simpa only [Tm.dsubst, Tm.dsubst1_dsubst] using hFace0)))
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    rcases hbeq with ⟨a1, a2, ha, hs⟩ | ⟨_, _, _, hs⟩
    · obtain ⟨v1, v2, hs1, hs2, hv1, hv2⟩ := hs τ
      have hv2eq : v2 = b0.dsubst τ := by
        have h := steps_nf_eq hs2 not_step_inl
        cases h; rfl
      subst hv2eq
      have hv1b0 : RA.rel (DSub.comp τ (DSub.single r)) v1 (b0.dsubst τ) :=
        hAv.trans hv1 (hAv.trans (hAv.res τ ha) (hAv.sym hv2))
      have hStep : Steps S
          (.com (.sum (A.dsubst (DSub.lift τ)) (B.dsubst (DSub.lift τ))) (r.subst τ) (r'.subst τ)
            (φ.dsubst τ) (t.dsubst (DSub.lift τ)) (b.dsubst τ))
          (.inl (.com (A.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
            (.sumRec (A.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t.dsubst (DSub.lift τ))) v1)) :=
        (steps_com_sum hrrτ hf hs1).trans (Steps.single (.com_sum_inl _ _ _ _ _ _ _ hrrτ hf))
      refine ⟨.inl (.com (A.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
          (.sumRec (A.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t.dsubst (DSub.lift τ))) v1),
        by simpa only [Ty.dsubst] using hStep, ?_⟩
      -- Show `.sumRec (A[τ.lift])↑ (.var 0) .abort (t[τ.lift]) ~ t0[τ.lift]` on `φ[τ]`
      have hUnInl : ∀ {p : Nat} (η : DSub p m), CofSat η (φ.dsubst τ) →
          (RA.res (DSub.lift τ)).rel (DSub.lift η)
            ((Tm.sumRec (A.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t.dsubst (DSub.lift τ))).dsubst (DSub.lift η))
            ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := fun η hη => by
        rw [cofSat_dsubst] at hη
        have htη := hteq (DSub.comp η τ) hη
        rw [← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at htη
        rcases htη with ⟨c1, c2, hc, hsc⟩ | ⟨_, _, _, hsc⟩
        · rw [CubPer.res_rel]
          have ht0ok : RA.rel (DSub.comp (DSub.lift η) (DSub.lift τ))
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η))
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := by
            have := ht0 (DSub.comp η τ) hη; rwa [← DSub.lift_comp, ← Tm.dsubst_comp] at this
          refine hAv.coh_exp_left ht0ok fun ν => ?_
          obtain ⟨w1, w2, hsw1, hsw2, hw1, hw2⟩ := hsc ν
          have hw2eq : w2 = ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)).dsubst ν := by
            have h := steps_nf_eq hsw2 not_step_inl
            cases h; rfl
          subst hw2eq
          refine ⟨w1, ?_, hAv.trans hw1 (hAv.trans (hAv.res ν hc) (hAv.sym hw2))⟩
          simp only [Tm.dsubst]
          have hstep1 := steps_sumRec (C := ((A.dsubst (DSub.lift τ)).tshift.dsubst (DSub.lift η)).dsubst ν)
            (u := .var 0) (v := .abort) hsw1
          have hstep2 : Step S (.sumRec (((A.dsubst (DSub.lift τ)).tshift.dsubst (DSub.lift η)).dsubst ν) (.var 0) .abort (.inl w1)) w1 := by
            have := Step.sumRec_inl (S := S)
              (((A.dsubst (DSub.lift τ)).tshift.dsubst (DSub.lift η)).dsubst ν) (.var 0) .abort w1
            simpa only [Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero] using this
          exact hstep1.trans (Steps.single hstep2)
        · exfalso
          obtain ⟨_, _, _, hsw2, _, _⟩ := hsc DSub.id
          cases steps_nf_eq hsw2 not_step_inl
      have hComEq := semTyAt_com (semTyAt_dsubst (DSub.lift τ) hA) (r.subst τ) (r'.subst τ) (φ.dsubst τ) (φ.dsubst τ)
        (.sumRec (A.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t.dsubst (DSub.lift τ)))
        (t0.dsubst (DSub.lift τ)) v1 (b0.dsubst τ)
        (fun _ => Iff.rfl) hUnInl
        (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hv1b0)
        (fun η hη => by
          have h1 := (hAv.res_valid (DSub.lift τ)).res (DSub.single (r.subst (DSub.comp η τ))) (hUnInl η hη)
          rw [cofSat_dsubst] at hη
          have h2 := hbd0 (DSub.comp η τ) hη
          have h3 := hAv.res η hv1b0
          rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
          rw [CubPer.res_rel, ← Dim.subst_comp, dsub_single_comp_lift, ← DSub.comp_assoc η,
            dsub_single_comp_lift, DSub.comp_assoc] at h1
          have h1' : RA.rel (DSub.comp (DSub.comp η τ) (DSub.single r))
              (((Tm.sumRec (A.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t.dsubst (DSub.lift τ))).dsubst1 (r.subst τ)).dsubst η)
              ((t0.dsubst1 r).dsubst (DSub.comp η τ)) := by
            rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h1
            simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, Dim.subst_comp, dsub_single_comp_lift, DSub.comp_assoc] using h1
          exact hAv.trans h1' (hAv.trans h2 (hAv.sym (by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h3))))
      rw [CubPer.res_rel, dsub_single_comp_lift] at hComEq
      exact hInl (by simpa only [Tm.dsubst] using hComEq)
    · exfalso
      obtain ⟨_, _, _, hs2, _, _⟩ := hs DSub.id
      cases steps_nf_eq hs2 not_step_inl

/-- `com (.sum A B) r r' φ t b ~ .inr (.com B r r' φ t0 b0)` when `t ~ .inr t0` and `b ~ .inr b0`. -/
theorem semTyAt_com_sum_inr_eq {S : Sig} {l d : Nat} {A B : Ty (d + 1) 0} {RA RB : CubPer (d + 1)}
    (hA : SemTyAt S l A A RA) (hB : SemTyAt S l B B RB)
    (r r' : Dim d) (φ : Cof d) (t t0 : Tm (d + 1) 0) (b b0 : Tm d 0)
    (ht0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RB.rel (DSub.lift τ) (t0.dsubst (DSub.lift τ)) (t0.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SumPer S RA RB).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (.inr (t0.dsubst (DSub.lift τ))))
    (hb0 : RB.rel (DSub.single r) b0 b0)
    (hbeq : (SumPer S RA RB).rel (DSub.single r) b (.inr b0))
    (hbd0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RB.rel (DSub.comp τ (DSub.single r)) ((t0.dsubst1 r).dsubst τ) (b0.dsubst τ)) :
    (SumPer S RA RB).rel (DSub.single r') (.com (.sum A B) r r' φ t b) (.inr (.com B r r' φ t0 b0)) := by
  have hAv := semTyAt_valid hA
  have hBv := semTyAt_valid hB
  have hSv := perValid_sum hAv hBv
  have hCom0 : RB.rel (DSub.single r') (.com B r r' φ t0 b0) (.com B r r' φ t0 b0) :=
    semTyAt_com hB r r' φ φ t0 t0 b0 b0 (fun _ => Iff.rfl) ht0 hb0 hbd0
  have hInr : ∀ {m : Nat} {ψ : DSub m (d + 1)} {u1 u2 : Tm m 0},
      RB.rel ψ u1 u2 → (SumPer S RA RB).rel ψ (.inr u1) (.inr u2) := fun {m ψ u1 u2} hu =>
    Or.inr ⟨u1, u2, hu, fun ρ => ⟨u1.dsubst ρ, u2.dsubst ρ, .refl, .refl,
      hBv.res ρ (hBv.refl_left hu), hBv.res ρ (hBv.refl_right hu)⟩⟩
  refine com_eq_reduct hSv (hInr hCom0) ?_ ?_ ?_
  · intro m τ hrr
    have hRefl0 := com_refl_eq (hBv.res_valid (DSub.lift τ))
      (A := B.dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := t0.dsubst (DSub.lift τ)) (b := b0.dsubst τ) hrr
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hBv.res τ hb0)
    rw [CubPer.res_rel, dsub_single_comp_lift] at hRefl0
    have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrr]
    rw [hd] at hRefl0
    have hbτ := hSv.res τ hbeq
    rw [hd] at hbτ
    exact hSv.trans (by simpa only [Tm.dsubst] using hbτ)
      (hInr (hBv.sym (by simpa only [Tm.dsubst] using hRefl0)))
  · intro m τ hτ
    have ht0r' : RB.rel (DSub.comp τ (DSub.single r'))
        ((t0.dsubst1 r').dsubst τ) ((t0.dsubst1 r').dsubst τ) := by
      have h0 := hBv.res (DSub.single (r'.subst τ)) (ht0 τ hτ)
      rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have hFace0 := com_face_eq (hBv.res_valid (DSub.lift τ))
      (A := B.dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := t0.dsubst (DSub.lift τ)) (b := b0.dsubst τ)
      ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; simpa only [Tm.dsubst1_dsubst] using ht0r')
      (fun η hrrη => by
        have hη : CofSat (DSub.comp η τ) φ := cofSat_mono η τ φ hτ
        have hbdη := hbd0 (DSub.comp η τ) hη
        have hrr' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
          simpa only [Dim.subst_comp] using hrrη
        have hd : DSub.comp (DSub.comp η τ) (DSub.single r) = DSub.comp (DSub.comp η τ) (DSub.single r') := by
          rw [dsub_comp_single, dsub_comp_single, hrr']
        have heq : (t0.dsubst1 r).dsubst (DSub.comp η τ) = (t0.dsubst1 r').dsubst (DSub.comp η τ) := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr']
        rw [hd, heq] at hbdη
        rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hBv.sym hbdη)
    rw [CubPer.res_rel, dsub_single_comp_lift] at hFace0
    have hteq' : (SumPer S RA RB).rel (DSub.comp τ (DSub.single r'))
        ((t.dsubst1 r').dsubst τ) (.inr ((t0.dsubst1 r').dsubst τ)) := by
      have h0 := hSv.res (DSub.single (r'.subst τ)) (hteq τ hτ)
      rw [dsub_single_comp_lift] at h0
      simp only [Tm.dsubst] at h0
      rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    exact hSv.trans hteq' (hInr (hBv.sym (by simpa only [Tm.dsubst, Tm.dsubst1_dsubst] using hFace0)))
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    rcases hbeq with ⟨_, _, _, hs⟩ | ⟨a1, a2, ha, hs⟩
    · exfalso
      obtain ⟨_, _, _, hs2, _, _⟩ := hs DSub.id
      cases steps_nf_eq hs2 not_step_inr
    · obtain ⟨v1, v2, hs1, hs2, hv1, hv2⟩ := hs τ
      have hv2eq : v2 = b0.dsubst τ := by
        have h := steps_nf_eq hs2 not_step_inr
        cases h; rfl
      subst hv2eq
      have hv1b0 : RB.rel (DSub.comp τ (DSub.single r)) v1 (b0.dsubst τ) :=
        hBv.trans hv1 (hBv.trans (hBv.res τ ha) (hBv.sym hv2))
      have hStep : Steps S
          (.com (.sum (A.dsubst (DSub.lift τ)) (B.dsubst (DSub.lift τ))) (r.subst τ) (r'.subst τ)
            (φ.dsubst τ) (t.dsubst (DSub.lift τ)) (b.dsubst τ))
          (.inr (.com (B.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
            (.sumRec (B.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t.dsubst (DSub.lift τ))) v1)) :=
        (steps_com_sum hrrτ hf hs1).trans (Steps.single (.com_sum_inr _ _ _ _ _ _ _ hrrτ hf))
      refine ⟨.inr (.com (B.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
          (.sumRec (B.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t.dsubst (DSub.lift τ))) v1),
        by simpa only [Ty.dsubst] using hStep, ?_⟩
      have hUnInr : ∀ {p : Nat} (η : DSub p m), CofSat η (φ.dsubst τ) →
          (RB.res (DSub.lift τ)).rel (DSub.lift η)
            ((Tm.sumRec (B.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t.dsubst (DSub.lift τ))).dsubst (DSub.lift η))
            ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := fun η hη => by
        rw [cofSat_dsubst] at hη
        have htη := hteq (DSub.comp η τ) hη
        rw [← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at htη
        rcases htη with ⟨_, _, _, hsc⟩ | ⟨c1, c2, hc, hsc⟩
        · exfalso
          obtain ⟨_, _, _, hsw2, _, _⟩ := hsc DSub.id
          cases steps_nf_eq hsw2 not_step_inr
        · rw [CubPer.res_rel]
          have ht0ok : RB.rel (DSub.comp (DSub.lift η) (DSub.lift τ))
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η))
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := by
            have := ht0 (DSub.comp η τ) hη; rwa [← DSub.lift_comp, ← Tm.dsubst_comp] at this
          refine hBv.coh_exp_left ht0ok fun ν => ?_
          obtain ⟨w1, w2, hsw1, hsw2, hw1, hw2⟩ := hsc ν
          have hw2eq : w2 = ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)).dsubst ν := by
            have h := steps_nf_eq hsw2 not_step_inr
            cases h; rfl
          subst hw2eq
          refine ⟨w1, ?_, hBv.trans hw1 (hBv.trans (hBv.res ν hc) (hBv.sym hw2))⟩
          simp only [Tm.dsubst]
          have hstep1 := steps_sumRec (C := ((B.dsubst (DSub.lift τ)).tshift.dsubst (DSub.lift η)).dsubst ν)
            (u := .abort) (v := .var 0) hsw1
          have hstep2 : Step S (.sumRec (((B.dsubst (DSub.lift τ)).tshift.dsubst (DSub.lift η)).dsubst ν) .abort (.var 0) (.inr w1)) w1 := by
            have := Step.sumRec_inr (S := S)
              (((B.dsubst (DSub.lift τ)).tshift.dsubst (DSub.lift η)).dsubst ν) .abort (.var 0) w1
            simpa only [Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero] using this
          exact hstep1.trans (Steps.single hstep2)
      have hComEq := semTyAt_com (semTyAt_dsubst (DSub.lift τ) hB) (r.subst τ) (r'.subst τ) (φ.dsubst τ) (φ.dsubst τ)
        (.sumRec (B.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t.dsubst (DSub.lift τ)))
        (t0.dsubst (DSub.lift τ)) v1 (b0.dsubst τ)
        (fun _ => Iff.rfl) hUnInr
        (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hv1b0)
        (fun η hη => by
          have h1 := (hBv.res_valid (DSub.lift τ)).res (DSub.single (r.subst (DSub.comp η τ))) (hUnInr η hη)
          rw [cofSat_dsubst] at hη
          have h2 := hbd0 (DSub.comp η τ) hη
          have h3 := hBv.res η hv1b0
          rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
          rw [CubPer.res_rel, ← Dim.subst_comp, dsub_single_comp_lift, ← DSub.comp_assoc η,
            dsub_single_comp_lift, DSub.comp_assoc] at h1
          have h1' : RB.rel (DSub.comp (DSub.comp η τ) (DSub.single r))
              (((Tm.sumRec (B.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t.dsubst (DSub.lift τ))).dsubst1 (r.subst τ)).dsubst η)
              ((t0.dsubst1 r).dsubst (DSub.comp η τ)) := by
            rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h1
            simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, Dim.subst_comp, dsub_single_comp_lift, DSub.comp_assoc] using h1
          exact hBv.trans h1' (hBv.trans h2 (hBv.sym (by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h3))))
      rw [CubPer.res_rel, dsub_single_comp_lift] at hComEq
      exact hInr (by simpa only [Tm.dsubst] using hComEq)

/-- `com (.pi A B) r r' φ t b ~ comPiReduct A B r r' φ t b`. -/
theorem semTyAt_com_pi_eq {S : Sig} {l d : Nat} {A : Ty (d + 1) 0} {B : Ty (d + 1) 1}
    {RA : CubPer (d + 1)} {RB : FamPer (d + 1)}
    (hA : SemTyAt S l A A RA)
    (hB : ∀ {k : Nat} (ψ : DSub k (d + 1)) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B.dsubst ψ).tsubst1 a1) ((B.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (PiPer RA RB).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : (PiPer RA RB).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (PiPer RA RB).rel (DSub.comp τ (DSub.single r)) ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (PiPer RA RB).rel (DSub.single r') (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b) := by
  have hAv := semTyAt_valid hA
  have hBv : ∀ {k : Nat} {ψ : DSub k (d + 1)} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1) :=
    fun ha => semTyAt_valid (hB _ ha)
  have hBeq : ∀ {k : Nat} {ψ : DSub k (d + 1)} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2 :=
    fun ha => semTyAt_unique_right (hB _ ha) (hB _ (hAv.refl_right ha))
  have hPiv := perValid_pi hAv hBv hBeq
  have hKanA : KanTy S l A A RA := semTyAt_kanTy l hA
  -- Helper: evaluate `comPiReduct` at any restriction `τ : DSub m d` and argument `a1 ~ a2`
  have hBodyAt : ∀ {m : Nat} (τ : DSub m d) {a1 a2 : Tm m 0},
      RA.rel (DSub.comp τ (DSub.single r')) a1 a2 →
      let P := A.dsubst (DSub.lift τ)
      let Q := B.dsubst (DSub.lift τ)
      let back (a : Tm m 0) := Tm.coe (P.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) a.dshift
      let body (a : Tm m 0) :=
        Tm.com (Q.tsubst1 (back a)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
          (.app (t.dsubst (DSub.lift τ)) (back a)) (.app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a))
      (RB.at (DSub.comp τ (DSub.single r')) a1).rel DSub.id (body a1) (body a2) ∧
      (r.subst τ = r'.subst τ →
        (RB.at (DSub.comp τ (DSub.single r')) a1).rel DSub.id (.app (b.dsubst τ) a1) (body a2)) ∧
      (CofSat τ φ →
        (RB.at (DSub.comp τ (DSub.single r')) a1).rel DSub.id (.app ((t.dsubst1 r').dsubst τ) a1) (body a2)) := by
    intro m τ a1 a2 ha P Q back body
    have hBack : RA.rel (DSub.lift τ) (back a1) (back a2) := by
      have h0 := hKanA (DSub.comp DSub.wk1 (DSub.lift τ))
        (by rw [← Ty.dsubst_comp, ← CubPer.res_comp]; exact semTyAt_dsubst _ (semTyAt_dsubst _ hA))
        (by rw [← Ty.dsubst_comp, ← CubPer.res_comp]; exact semTyAt_dsubst _ (semTyAt_dsubst _ hA))
        (r'.subst τ).dshift (.var 0) .cbot .cbot .abort .abort a1.dshift a2.dshift
        (fun _ => Iff.rfl) (fun _ hc => absurd hc (by simp [CofSat]))
        (by
          rw [DSub.comp_assoc, dsub_single_dshift_wk1, ← DSub.comp_assoc, dsub_single_comp_lift]
          exact hAv.res DSub.shift ha)
        (fun _ hc => absurd hc (by simp [CofSat]))
      rw [DSub.comp_assoc, dsub_single_var0_wk1, DSub.id_comp] at h0
      exact h0
    have hBackAt : ∀ s : Dim m, (back a1).dsubst1 s = Tm.coe P (r'.subst τ) s a1 :=
      fun s => coe_wk1_dsubst1 P (r'.subst τ) s a1
    have hBackR' : RA.rel (DSub.comp τ (DSub.single r')) ((back a1).dsubst1 (r'.subst τ)) a1 := by
      rw [hBackAt]
      have h0 := com_refl_eq (hAv.res_valid (DSub.lift τ)) (A := P) (r := r'.subst τ) (r' := r'.subst τ)
        (φ := .cbot) (t := .abort) (b := a1) rfl
        (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hAv.refl_left ha)
      rw [CubPer.res_rel, dsub_single_comp_lift] at h0; exact h0
    have hBackR12 : RA.rel (DSub.comp τ (DSub.single r))
        (Tm.coe P (r'.subst τ) (r.subst τ) a1) (Tm.coe P (r'.subst τ) (r.subst τ) a2) := by
      have h0 := hAv.res (DSub.single (r.subst τ)) hBack
      rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1, hBackAt, coe_wk1_dsubst1] at h0
      exact h0
    have hLine : SemTyAt S l (Q.tsubst1 (back a1)) (Q.tsubst1 (back a2)) (RB.at (DSub.lift τ) (back a1)) :=
      hB (DSub.lift τ) hBack
    have hLineV := semTyAt_valid hLine
    have hResR' : (RB.at (DSub.lift τ) (back a1)).res (DSub.single (r'.subst τ)) =
        RB.at (DSub.comp τ (DSub.single r')) a1 := by
      rw [famPer_at_res, dsub_single_comp_lift, ← Tm.dsubst1]
      exact hBeq hBackR'
    have hResR : (RB.at (DSub.lift τ) (back a1)).res (DSub.single (r.subst τ)) =
        RB.at (DSub.comp τ (DSub.single r)) (Tm.coe P (r'.subst τ) (r.subst τ) a1) := by
      rw [famPer_at_res, dsub_single_comp_lift, ← Tm.dsubst1, hBackAt]
    have hTube : ∀ {p : Nat} (η : DSub p m), CofSat η (φ.dsubst τ) →
        (RB.at (DSub.lift τ) (back a1)).rel (DSub.lift η)
          ((Tm.app (t.dsubst (DSub.lift τ)) (back a1)).dsubst (DSub.lift η))
          ((Tm.app (t.dsubst (DSub.lift τ)) (back a2)).dsubst (DSub.lift η)) := fun η hη => by
      rw [cofSat_dsubst] at hη
      have htη := ht (DSub.comp η τ) hη DSub.id ((back a1).dsubst (DSub.lift η)) ((back a2).dsubst (DSub.lift η))
        (by rw [DSub.id_comp, ← DSub.lift_comp]; exact hAv.res (DSub.lift η) hBack)
      rw [DSub.id_comp, Tm.dsubst_id, ← DSub.lift_comp, ← Tm.dsubst_comp] at htη
      simpa only [FamPer.at_rel, Tm.dsubst] using htη
    have hCap : (RB.at (DSub.lift τ) (back a1)).rel (DSub.single (r.subst τ))
        (.app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a1))
        (.app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a2)) := by
      rw [← CubPer.res_rel_id, hResR, FamPer.at_rel, DSub.id_comp, Tm.dsubst_id]
      exact hb τ _ _ hBackR12
    have hCapBd : ∀ {p : Nat} (η : DSub p m), CofSat η (φ.dsubst τ) →
        (RB.at (DSub.lift τ) (back a1)).rel (DSub.comp η (DSub.single (r.subst τ)))
          (((Tm.app (t.dsubst (DSub.lift τ)) (back a1)).dsubst1 (r.subst τ)).dsubst η)
          ((Tm.app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a1)).dsubst η) := fun η hη => by
      rw [cofSat_dsubst] at hη
      have h0 := hbd (DSub.comp η τ) hη DSub.id ((Tm.coe P (r'.subst τ) (r.subst τ) a1).dsubst η)
        ((Tm.coe P (r'.subst τ) (r.subst τ) a1).dsubst η)
        (by rw [DSub.id_comp, ← DSub.comp_assoc]; exact hAv.res η (hAv.refl_left hBackR12))
      rw [DSub.id_comp, Tm.dsubst_id] at h0
      rw [FamPer.at_rel, ← DSub.comp_assoc, dsub_single_comp_lift, DSub.comp_assoc]
      have hBackη : (back a1).dsubst (DSub.comp η (DSub.single (r.subst τ))) =
          (Tm.coe P (r'.subst τ) (r.subst τ) a1).dsubst η := by
        rw [← Tm.dsubst_comp, ← Tm.dsubst1, hBackAt]
      have h1eq : ((Tm.app (t.dsubst (DSub.lift τ)) (back a1)).dsubst1 (r.subst τ)).dsubst η =
          .app ((t.dsubst1 r).dsubst (DSub.comp η τ)) ((Tm.coe P (r'.subst τ) (r.subst τ) a1).dsubst η) := by
        rw [Tm.dsubst1, Tm.dsubst, Tm.dsubst]
        congr 1
        · rw [Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc, dsub_single_comp_lift, DSub.comp_assoc,
            Tm.dsubst1, Tm.dsubst_comp]
        · rw [← Tm.dsubst1, hBackAt]
      rw [hBackη, h1eq]
      simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.id_comp] using h0
    have hCom := semTyAt_com hLine (r.subst τ) (r'.subst τ) (φ.dsubst τ) (φ.dsubst τ)
      (.app (t.dsubst (DSub.lift τ)) (back a1)) (.app (t.dsubst (DSub.lift τ)) (back a2))
      (.app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a1))
      (.app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a2))
      (fun _ => Iff.rfl) hTube hCap hCapBd
    have hCom' : (RB.at (DSub.comp τ (DSub.single r')) a1).rel DSub.id (body a1) (body a2) := by
      rw [← hResR', CubPer.res_rel_id]; exact hCom
    refine ⟨hCom', ?_, ?_⟩
    · intro hrr
      have hRefl := com_refl_eq hLineV (A := Q.tsubst1 (back a1))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := .app (t.dsubst (DSub.lift τ)) (back a1))
        (b := .app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a1)) hrr (hLineV.refl_left hCap)
      have hdR : DSub.single (r.subst τ) = DSub.single (r'.subst τ) := by rw [hrr]
      rw [← CubPer.res_rel_id, hdR, hResR'] at hRefl
      have hCoeEq : RA.rel (DSub.comp τ (DSub.single r)) a1 (Tm.coe P (r'.subst τ) (r.subst τ) a1) := by
        have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
          rw [dsub_comp_single, dsub_comp_single, hrr]
        rw [hd, hrr]; exact hAv.sym (by rw [← hBackAt]; exact hBackR')
      have hbApp := hb τ a1 (Tm.coe P (r'.subst τ) (r.subst τ) a1) hCoeEq
      have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
        rw [dsub_comp_single, dsub_comp_single, hrr]
      rw [hd] at hbApp
      exact (hBv ha).trans (by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hbApp)
        ((hBv ha).trans ((hBv ha).sym hRefl) hCom')
    · intro hτ
      have hFace := com_face_eq hLineV (A := Q.tsubst1 (back a1))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := .app (t.dsubst (DSub.lift τ)) (back a1))
        (b := .app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a1))
        ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
        (by
          have h0 := hLineV.res (DSub.single (r'.subst τ)) (hLineV.refl_left (hTube DSub.id
            ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))))
          rw [DSub.lift_id, Tm.dsubst_id, DSub.comp_id, ← Tm.dsubst1] at h0
          exact h0)
        (fun η hrrη => by
          have hη := cofSat_mono η τ φ hτ
          have hCapη := hCapBd η ((cofSat_dsubst η τ φ).mpr hη)
          have hd : DSub.comp η (DSub.single (r.subst τ)) = DSub.comp η (DSub.single (r'.subst τ)) := by
            rw [dsub_comp_single, dsub_comp_single, hrrη]
          have heq : ((Tm.app (t.dsubst (DSub.lift τ)) (back a1)).dsubst1 (r.subst τ)).dsubst η =
              ((Tm.app (t.dsubst (DSub.lift τ)) (back a1)).dsubst1 (r'.subst τ)).dsubst η := by
            rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrη]
          rw [hd, heq] at hCapη; exact hLineV.sym hCapη)
      rw [← CubPer.res_rel_id, hResR'] at hFace
      have htApp := ht τ hτ (DSub.single (r'.subst τ)) a1 ((back a1).dsubst1 (r'.subst τ))
        (by rw [dsub_single_comp_lift]; exact hAv.sym hBackR')
      rw [dsub_single_comp_lift] at htApp
      have hFace' : (RB.at (DSub.comp τ (DSub.single r')) a1).rel DSub.id
          (body a1)
          (.app ((t.dsubst1 r').dsubst τ) ((back a1).dsubst1 (r'.subst τ))) := by
        rw [Tm.dsubst1, Tm.dsubst, ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hFace
        exact hFace
      have htApp' : (RB.at (DSub.comp τ (DSub.single r')) a1).rel DSub.id
          (.app ((t.dsubst1 r').dsubst τ) a1)
          (.app ((t.dsubst1 r').dsubst τ) ((back a1).dsubst1 (r'.subst τ))) := by
        rw [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id]
        rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at htApp
        exact htApp
      exact (hBv ha).trans htApp' ((hBv ha).trans ((hBv ha).sym hFace') hCom')
  have hBodySubst : ∀ {m : Nat} (τ : DSub m d) (a : Tm m 0),
      (((Tm.com (B.tsubst (TSub.replace0 (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
        r r' φ
        (.app t.tshift (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
        (.app b.tshift (Tm.coe A.tshift r' r (.var 0)))).dsubst τ).tsubst1 a) =
      Tm.com ((B.dsubst (DSub.lift τ)).tsubst1 (Tm.coe ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) a.dshift))
        (r.subst τ) (r'.subst τ) (φ.dsubst τ)
        (.app (t.dsubst (DSub.lift τ)) (Tm.coe ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) a.dshift))
        (.app (b.dsubst τ) (Tm.coe (A.dsubst (DSub.lift τ)) (r'.subst τ) (r.subst τ) a)) := fun τ a => by
    have h0 := comPiReduct_dsubst τ A B r r' φ t b
    simp only [comPiReduct, Tm.dsubst] at h0
    have hbody := congrArg (fun | Tm.lam _ body => body.tsubst1 a | _ => a) h0
    exact hbody.trans (comPiReduct_body_tsubst1 _ _ _ _ _ _ _ _)
  have hWok : (PiPer RA RB).rel (DSub.single r') (comPiReduct A B r r' φ t b) (comPiReduct A B r r' φ t b) :=
    lam_ok (fun {_ _ _ _} ha => hBv ha) fun {m} τ {a1 a2} ha => by
      rw [hBodySubst τ a1, hBodySubst τ a2]
      exact (hBodyAt τ ha).1
  have hRes : (PiPer RA RB).rel (DSub.single r') (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b) := by
    refine com_eq_reduct (RA := PiPer RA RB) hPiv (fun {_} => hWok) ?_ ?_ ?_
    · intro m τ hrr p η a1 a2 ha
      rw [DSub.comp_assoc] at ha ⊢
      rw [Tm.dsubst_comp, Tm.dsubst_comp, comPiReduct_dsubst]
      have hrrη : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
        rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
      have hBeta := app_lam_eq (hBv ha)
        (A := (A.dsubst (DSub.lift (DSub.comp η τ))).dsubst1 (r'.subst (DSub.comp η τ)))
        (a := a2)
        (t := (Tm.com (B.tsubst (TSub.replace0 (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
          r r' φ
          (.app t.tshift (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
          (.app b.tshift (Tm.coe A.tshift r' r (.var 0)))).dsubst (DSub.comp η τ))
        (by
          rw [hBodySubst (DSub.comp η τ) a2]
          have h0 := (hBodyAt (DSub.comp η τ) (hAv.refl_right ha)).1
          rwa [← hBeq ha] at h0)
      rw [hBodySubst (DSub.comp η τ) a2] at hBeta
      have hLamEq : comPiReduct (A.dsubst (DSub.lift (DSub.comp η τ))) (B.dsubst (DSub.lift (DSub.comp η τ)))
          (r.subst (DSub.comp η τ)) (r'.subst (DSub.comp η τ)) (φ.dsubst (DSub.comp η τ))
          (t.dsubst (DSub.lift (DSub.comp η τ))) (b.dsubst (DSub.comp η τ)) =
          .lam ((A.dsubst (DSub.lift (DSub.comp η τ))).dsubst1 (r'.subst (DSub.comp η τ)))
            ((Tm.com (B.tsubst (TSub.replace0 (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
              r r' φ
              (.app t.tshift (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
              (.app b.tshift (Tm.coe A.tshift r' r (.var 0)))).dsubst (DSub.comp η τ)) := by
        rw [← comPiReduct_dsubst]
        simp only [comPiReduct, Tm.dsubst, Ty.dsubst1_dsubst]
      rw [hLamEq]
      have h0 := (hBodyAt (DSub.comp η τ) ha).2.1 hrrη
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using (hBv ha).trans h0 ((hBv ha).sym hBeta)
    · intro m τ hτ p η a1 a2 ha
      rw [DSub.comp_assoc] at ha ⊢
      rw [Tm.dsubst_comp (t := comPiReduct A B r r' φ t b), Tm.dsubst_comp (t := t.dsubst1 r')]
      have hη := cofSat_mono η τ φ hτ
      have hBeta := app_lam_eq (hBv ha)
        (A := (A.dsubst (DSub.lift (DSub.comp η τ))).dsubst1 (r'.subst (DSub.comp η τ)))
        (a := a2)
        (t := (Tm.com (B.tsubst (TSub.replace0 (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
          r r' φ
          (.app t.tshift (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
          (.app b.tshift (Tm.coe A.tshift r' r (.var 0)))).dsubst (DSub.comp η τ))
        (by
          rw [hBodySubst (DSub.comp η τ) a2]
          have h0 := (hBodyAt (DSub.comp η τ) (hAv.refl_right ha)).1
          rwa [← hBeq ha] at h0)
      rw [hBodySubst (DSub.comp η τ) a2] at hBeta
      have hLamEq : (comPiReduct A B r r' φ t b).dsubst (DSub.comp η τ) =
          .lam ((A.dsubst (DSub.lift (DSub.comp η τ))).dsubst1 (r'.subst (DSub.comp η τ)))
            ((Tm.com (B.tsubst (TSub.replace0 (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
              r r' φ
              (.app t.tshift (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
              (.app b.tshift (Tm.coe A.tshift r' r (.var 0)))).dsubst (DSub.comp η τ)) := by
        simp only [comPiReduct, Tm.dsubst, Ty.dsubst1_dsubst]
      rw [hLamEq]
      have h0 := (hBodyAt (DSub.comp η τ) ha).2.2 hη
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using (hBv ha).trans h0 ((hBv ha).sym hBeta)
    · intro m τ hrrτ hφτ
      have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
      exact ⟨(comPiReduct A B r r' φ t b).dsubst τ,
        by rw [comPiReduct_dsubst]; exact Steps.single (.com_pi _ _ _ _ _ _ _ hrrτ hf),
        hPiv.res τ (fun {_} => hWok)⟩
  exact fun {_} => hRes

/-- `com (.sigma A B) r r' φ t b ~ comSigmaReduct A B r r' φ t b`. -/
theorem semTyAt_com_sigma_eq {S : Sig} {l d : Nat} {A : Ty (d + 1) 0} {B : Ty (d + 1) 1}
    {RA : CubPer (d + 1)} {RB : FamPer (d + 1)}
    (hA : SemTyAt S l A A RA)
    (hB : ∀ {k : Nat} (ψ : DSub k (d + 1)) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B.dsubst ψ).tsubst1 a1) ((B.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SigmaPer RA RB).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : (SigmaPer RA RB).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SigmaPer RA RB).rel (DSub.comp τ (DSub.single r)) ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (SigmaPer RA RB).rel (DSub.single r') (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b) := by
  have hAv := semTyAt_valid hA
  have hBv : ∀ {k : Nat} {ψ : DSub k (d + 1)} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1) :=
    fun ha => semTyAt_valid (hB _ ha)
  have hBeq : ∀ {k : Nat} {ψ : DSub k (d + 1)} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2 :=
    fun ha => semTyAt_unique_right (hB _ ha) (hB _ (hAv.refl_right ha))
  have hSigv := perValid_sigma hAv hBv hBeq
  have hKanA : KanTy S l A A RA := semTyAt_kanTy l hA
  let fstFill : Tm (d + 1) 0 :=
    .com (A.dsubst DSub.wk1) r.dshift (.var 0) φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst b.dshift)
  let p1 : Tm d 0 := .com A r r' φ (.fst t) (.fst b)
  let p2 : Tm d 0 := .com (B.tsubst1 fstFill) r r' φ (.snd t) (.snd b)
  have hFstFill : RA.rel DSub.id fstFill fstFill := by
    have h0 := hKanA DSub.wk1 (semTyAt_dsubst DSub.wk1 hA) (semTyAt_dsubst DSub.wk1 hA)
      r.dshift (.var 0) φ.dshift φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst (t.dsubst DSub.wk1))
      (.fst b.dshift) (.fst b.dshift)
      (fun _ => Iff.rfl)
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        have h1 := (ht (DSub.comp η DSub.shift) hη).1
        have hsub : DSub.comp (DSub.lift η) DSub.wk1 = DSub.lift (DSub.comp η DSub.shift) := dsub_lift_comp_wk1 η
        rw [Tm.dsubst, Tm.dsubst_comp, hsub]
        exact h1)
      (by
        rw [dsub_single_dshift_wk1]
        simpa only [Tm.dsubst, Tm.dshift] using hAv.res DSub.shift hb.1)
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        have h1 := (hbd (DSub.comp η DSub.shift) hη).1
        have hsubT : DSub.comp η (DSub.comp (DSub.single r.dshift) DSub.wk1) =
            DSub.comp (DSub.comp η DSub.shift) (DSub.single r) := by
          rw [dsub_single_dshift_wk1, DSub.comp_assoc]
        rw [hsubT]
        simpa only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp, hsubT] using h1)
    rwa [dsub_single_var0_wk1] at h0
  have hFstFill_at : ∀ s : Dim d, fstFill.dsubst1 s = .com A r s φ (.fst t) (.fst b) := fun s => by
    simp only [fstFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1, Ty.dsubst_id,
      Tm.dsubst_comp, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id, Dim.subst_var,
      Cof.dshift, Cof.dsubst_comp, Cof.dsubst_id, Tm.dshift, Tm.dsubst_id, DSub.single, Fin.cases_zero]
  have hP1 : RA.rel (DSub.single r') p1 p1 := by
    have h0 := hAv.res (DSub.single r') hFstFill
    rw [DSub.comp_id, ← Tm.dsubst1, hFstFill_at] at h0; exact h0
  have hFstFill_r : RA.rel (DSub.single r) (fstFill.dsubst1 r) (.fst b) := by
    rw [hFstFill_at]
    exact com_refl_eq hAv rfl hb.1
  have hFstFill_φ : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.lift τ) (fstFill.dsubst (DSub.lift τ)) (.fst (t.dsubst (DSub.lift τ))) := fun τ hτ => by
    have hSubWk : DSub.comp (DSub.single (Dim.var 0)) (DSub.comp (DSub.lift (DSub.lift τ)) DSub.wk1) = DSub.lift τ := by
      rw [dsub_lift_lift_wk1, DSub.comp_assoc, dsub_single_var0_wk1, DSub.id_comp]
    have hφL : CofSat DSub.id (φ.dshift.dsubst (DSub.lift τ)) := by
      rw [cofSat_dsubst, DSub.id_comp, Cof.dshift, cofSat_dsubst, dsub_lift_comp_shift]
      exact cofSat_mono DSub.shift τ φ hτ
    have h0 := com_face_eq hAv (ψ := DSub.lift τ)
      (A := (A.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift τ)))
      (r := (r.subst τ).dshift) (r' := .var 0) (φ := φ.dshift.dsubst (DSub.lift τ))
      (t := (Tm.fst (t.dsubst DSub.wk1)).dsubst (DSub.lift (DSub.lift τ)))
      (b := (Tm.fst b.dshift).dsubst (DSub.lift τ))
      hφL
      (by simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp, hSubWk] using (ht τ hτ).1)
      (fun η hrrη => by
        have hη : CofSat (DSub.comp (DSub.comp η DSub.shift) τ) φ :=
          cofSat_mono (DSub.comp η DSub.shift) τ φ hτ
        have h1 := (hbd (DSub.comp (DSub.comp η DSub.shift) τ) hη).1
        have hsub0 : DSub.comp η (DSub.lift τ) =
            DSub.comp (DSub.comp (DSub.comp η DSub.shift) τ) (DSub.single r) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · have hη0 : Dim.subst η (r.subst τ).dshift = η 0 := hrrη
            simpa only [DSub.comp, DSub.lift, DSub.single, Dim.dshift, Fin.cases_zero,
              Dim.subst_var, Dim.subst_comp, DSub.comp_assoc] using hη0.symm
          · simp only [DSub.comp, DSub.lift, DSub.single, Fin.cases_succ,
              Dim.subst_var, Dim.subst_comp]
        rw [hsub0]
        have htm : (((Tm.fst (t.dsubst DSub.wk1)).dsubst (DSub.lift (DSub.lift τ))).dsubst1 (.var 0)).dsubst η =
            (Tm.fst (t.dsubst1 r)).dsubst (DSub.comp (DSub.comp η DSub.shift) τ) := by
          simp only [Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp, hSubWk, hsub0]
        rw [htm]
        have hbEq : ((Tm.fst b.dshift).dsubst (DSub.lift τ)).dsubst η =
            (Tm.fst b).dsubst (DSub.comp (DSub.comp η DSub.shift) τ) := by
          simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc, dsub_lift_comp_shift]
        rw [hbEq]
        exact hAv.sym h1)
    simpa only [fstFill, Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp, Ty.dsubst_comp,
      Dim.dshift_subst, hSubWk, Dim.subst_var, DSub.lift, Fin.cases_zero] using h0
  have hBLine : SemTyAt S l (B.tsubst1 fstFill) (B.tsubst1 fstFill) (RB.at DSub.id fstFill) := by
    have h0 := hB DSub.id hFstFill; rwa [Ty.dsubst_id] at h0
  have hBLineV := semTyAt_valid hBLine
  have hResR : (RB.at DSub.id fstFill).res (DSub.single r) = RB.at (DSub.single r) (.fst b) := by
    rw [famPer_at_res, DSub.comp_id, ← Tm.dsubst1]; exact hBeq hFstFill_r
  have hResR' : (RB.at DSub.id fstFill).res (DSub.single r') = RB.at (DSub.single r') p1 := by
    rw [famPer_at_res, DSub.comp_id, ← Tm.dsubst1, hFstFill_at]
  have hSndTube : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (RB.at DSub.id fstFill).rel (DSub.lift τ) ((Tm.snd t).dsubst (DSub.lift τ)) ((Tm.snd t).dsubst (DSub.lift τ)) :=
    fun τ hτ => by
      rw [← CubPer.res_rel_id, famPer_at_res, DSub.comp_id, hBeq (hFstFill_φ τ hτ)]
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst] using (ht τ hτ).2
  have hSndCap : (RB.at DSub.id fstFill).rel (DSub.single r) (.snd b) (.snd b) := by
    rw [← CubPer.res_rel_id, hResR]
    simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hb.2
  have hSndBd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (RB.at DSub.id fstFill).rel (DSub.comp τ (DSub.single r))
        (((Tm.snd t).dsubst1 r).dsubst τ) ((Tm.snd b).dsubst τ) := fun τ hτ => by
    rw [← CubPer.res_rel_id, famPer_at_res, DSub.comp_id]
    have hEq := hBeq (hAv.res (DSub.single (r.subst τ)) (hFstFill_φ τ hτ))
    rw [dsub_single_comp_lift, Tm.dsubst_comp, dsub_single_comp_lift] at hEq
    rw [hEq]
    have h0 := (hbd τ hτ).2
    simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp,
      dsub_single_comp_lift] using h0
  have hP2 : (RB.at (DSub.single r') p1).rel DSub.id p2 p2 := by
    rw [← hResR', CubPer.res_rel_id]
    exact semTyAt_com hBLine r r' φ φ (.snd t) (.snd t) (.snd b) (.snd b)
      (fun _ => Iff.rfl) hSndTube hSndCap hSndBd
  have hWok : (SigmaPer RA RB).rel (DSub.single r') (comSigmaReduct A B r r' φ t b) (comSigmaReduct A B r r' φ t b) :=
    pair_ok hAv hBv hBeq hP1 hP2
  refine com_eq_reduct hSigv hWok ?_ ?_ ?_
  · intro m τ hrr
    have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrr]
    have hb1τ : RA.rel (DSub.comp τ (DSub.single r')) (.fst (b.dsubst τ)) (.fst (b.dsubst τ)) := by
      have h := hAv.res τ hb.1; rw [hd] at h; exact h
    have hF1 : RA.rel (DSub.comp τ (DSub.single r')) (.fst (b.dsubst τ)) (p1.dsubst τ) := by
      have h0 := com_refl_eq hAv (ψ := DSub.comp τ (DSub.single r')) (A := A.dsubst (DSub.lift τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := (Tm.fst t).dsubst (DSub.lift τ)) (b := (Tm.fst b).dsubst τ) hrr hb1τ
      exact hAv.sym (by simpa only [p1, Tm.dsubst] using h0)
    have hFst : RA.rel (DSub.comp τ (DSub.single r')) (.fst (b.dsubst τ)) (.fst ((comSigmaReduct A B r r' φ t b).dsubst τ)) := by
      have hStep := fst_pair_eq hAv (a := p1.dsubst τ) (b := p2.dsubst τ) (hAv.res τ hP1)
      exact hAv.trans hF1 (hAv.sym hStep)
    have hSnd : RB.rel (DSub.comp τ (DSub.single r')) (.fst (b.dsubst τ))
        (.snd (b.dsubst τ)) (.snd ((comSigmaReduct A B r r' φ t b).dsubst τ)) := by
      have hSndCapτ : (RB.at DSub.id fstFill).rel (DSub.comp τ (DSub.single r')) (.snd (b.dsubst τ)) (.snd (b.dsubst τ)) := by
        have h := hBLineV.res τ hSndCap; rw [hd] at h; exact h
      have h0 := com_refl_eq hBLineV (ψ := DSub.comp τ (DSub.single r'))
        (A := (B.tsubst1 fstFill).dsubst (DSub.lift τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := (Tm.snd t).dsubst (DSub.lift τ)) (b := (Tm.snd b).dsubst τ) hrr hSndCapτ
      rw [← CubPer.res_rel_id, famPer_at_res, DSub.comp_id] at h0
      have hFstR : RA.rel (DSub.comp τ (DSub.single r')) (fstFill.dsubst (DSub.comp τ (DSub.single r'))) (.fst (b.dsubst τ)) := by
        have h := hAv.res τ hFstFill_r
        rw [hd] at h
        rw [Tm.dsubst1, Tm.dsubst_comp, hd] at h
        exact h
      rw [hBeq hFstR] at h0
      have hStep := snd_pair_eq (hBv (hAv.refl_left hFst)) (a := p1.dsubst τ) (b := p2.dsubst τ)
        (by
          rw [hBeq hF1]
          have hp2τ := hBLineV.res τ (by rw [← CubPer.res_rel_id, hResR']; exact hP2)
          rw [← CubPer.res_rel_id, famPer_at_res, DSub.comp_id] at hp2τ
          have hfillEq : fstFill.dsubst (DSub.comp τ (DSub.single r')) = p1.dsubst τ := by
            rw [← Tm.dsubst_comp, ← Tm.dsubst1, hFstFill_at]
          rw [hfillEq] at hp2τ
          exact hp2τ)
      have hres := (hBv (hAv.refl_left hFst)).trans
        ((hBv (hAv.refl_left hFst)).sym (by simpa only [p2, Tm.dsubst] using h0))
        ((hBv (hAv.refl_left hFst)).sym hStep)
      simpa only [comSigmaReduct, p1, p2, fstFill, FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst] using hres
    exact ⟨hFst, hSnd⟩
  · intro m τ hτ
    have hF1 : RA.rel (DSub.comp τ (DSub.single r')) (.fst ((t.dsubst1 r').dsubst τ)) (p1.dsubst τ) := by
      have h0 := com_face_eq hAv (ψ := DSub.comp τ (DSub.single r')) (A := A.dsubst (DSub.lift τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := (Tm.fst t).dsubst (DSub.lift τ)) (b := (Tm.fst b).dsubst τ)
        ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
        (by
          have ht1 := hAv.res (DSub.single (r'.subst τ)) (ht τ hτ).1
          rw [dsub_single_comp_lift] at ht1
          simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp] using ht1)
        (fun η hrrη => by
          have hη := cofSat_mono η τ φ hτ
          have h1 := (hbd (DSub.comp η τ) hη).1
          have hd : DSub.comp (DSub.comp η τ) (DSub.single r) = DSub.comp (DSub.comp η τ) (DSub.single r') := by
            rw [dsub_comp_single, dsub_comp_single, ← Dim.subst_comp, ← Dim.subst_comp, hrrη]
          have heq : (t.dsubst1 r).dsubst (DSub.comp η τ) = (t.dsubst1 r').dsubst (DSub.comp η τ) := by
            rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, ← Dim.subst_comp, ← Dim.subst_comp, hrrη]
          rw [hd, heq] at h1
          rw [DSub.comp_assoc]
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hAv.sym h1)
      exact hAv.sym (by simpa only [p1, Tm.dsubst, Tm.dsubst1_dsubst] using h0)
    have hFst : RA.rel (DSub.comp τ (DSub.single r')) (.fst ((t.dsubst1 r').dsubst τ))
        (.fst ((comSigmaReduct A B r r' φ t b).dsubst τ)) := by
      have hStep := fst_pair_eq hAv (a := p1.dsubst τ) (b := p2.dsubst τ) (hAv.res τ hP1)
      exact hAv.trans hF1 (hAv.sym hStep)
    have hSnd : RB.rel (DSub.comp τ (DSub.single r')) (.fst ((t.dsubst1 r').dsubst τ))
        (.snd ((t.dsubst1 r').dsubst τ)) (.snd ((comSigmaReduct A B r r' φ t b).dsubst τ)) := by
      have h0 := com_face_eq hBLineV (ψ := DSub.comp τ (DSub.single r'))
        (A := (B.tsubst1 fstFill).dsubst (DSub.lift τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := (Tm.snd t).dsubst (DSub.lift τ)) (b := (Tm.snd b).dsubst τ)
        ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
        (by
          have ht2 := hBLineV.res (DSub.single (r'.subst τ)) (hSndTube τ hτ)
          rw [dsub_single_comp_lift] at ht2
          simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp] using ht2)
        (fun η hrrη => by
          have hη := cofSat_mono η τ φ hτ
          have h1 := hSndBd (DSub.comp η τ) hη
          have hd : DSub.comp (DSub.comp η τ) (DSub.single r) = DSub.comp (DSub.comp η τ) (DSub.single r') := by
            rw [dsub_comp_single, dsub_comp_single, ← Dim.subst_comp, ← Dim.subst_comp, hrrη]
          have heq : ((Tm.snd t).dsubst1 r).dsubst (DSub.comp η τ) = ((Tm.snd t).dsubst1 r').dsubst (DSub.comp η τ) := by
            rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, ← Dim.subst_comp, ← Dim.subst_comp, hrrη]
          rw [hd, heq] at h1
          rw [DSub.comp_assoc]
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hBLineV.sym h1)
      rw [← CubPer.res_rel_id, famPer_at_res, DSub.comp_id] at h0
      have hEq := hBeq (hAv.res (DSub.single (r'.subst τ)) (hFstFill_φ τ hτ))
      rw [dsub_single_comp_lift, Tm.dsubst_comp, dsub_single_comp_lift] at hEq
      have hFstEq : (Tm.fst (t.dsubst (DSub.lift τ))).dsubst (DSub.single (r'.subst τ)) =
          .fst ((t.dsubst1 r').dsubst τ) := by
        rw [Tm.dsubst, ← Tm.dsubst1, ← Tm.dsubst1_dsubst]
      rw [hFstEq] at hEq
      rw [hEq] at h0
      have hStep := snd_pair_eq (hBv (hAv.refl_left hFst)) (a := p1.dsubst τ) (b := p2.dsubst τ)
        (by
          rw [hBeq hF1]
          have hp2τ := hBLineV.res τ (by rw [← CubPer.res_rel_id, hResR']; exact hP2)
          rw [← CubPer.res_rel_id, famPer_at_res, DSub.comp_id] at hp2τ
          have hfillEq : fstFill.dsubst (DSub.comp τ (DSub.single r')) = p1.dsubst τ := by
            rw [← Tm.dsubst_comp, ← Tm.dsubst1, hFstFill_at]
          rw [hfillEq] at hp2τ
          exact hp2τ)
      have hres := (hBv (hAv.refl_left hFst)).trans
        ((hBv (hAv.refl_left hFst)).sym (by simpa only [p2, Tm.dsubst, Tm.dsubst1_dsubst] using h0))
        ((hBv (hAv.refl_left hFst)).sym hStep)
      simpa only [comSigmaReduct, p1, p2, fstFill, FamPer.at_rel, DSub.id_comp, DSub.lift_id,
        Dim.subst_id, Tm.dsubst_id, Tm.dsubst, Tm.dsubst1, Tm.dsubst1_dsubst] using hres
    exact ⟨hFst, hSnd⟩
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    exact ⟨(comSigmaReduct A B r r' φ t b).dsubst τ,
      by rw [comSigmaReduct_dsubst]; exact Steps.single (.com_sigma _ _ _ _ _ _ _ hrrτ hf),
      hSigv.res τ hWok⟩

/-- `com (.pathP A a0 a1) r r' φ t b ~ comPathPReduct A a0 a1 r r' φ t b`. -/
theorem semTyAt_com_pathP_eq {S : Sig} {l d : Nat} {A : Ty (d + 2) 0} {a0 a1 : Tm (d + 1) 0}
    {RA : CubPer (d + 2)}
    (hA : SemTyAt S l A A RA)
    (ha0 : RA.rel (DSub.single .zero) a0 a0)
    (ha1 : RA.rel (DSub.single .one) a1 a1)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (PathPPer RA a0 a1).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : (PathPPer RA a0 a1).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.single r)) ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (PathPPer RA a0 a1).rel (DSub.single r') (.com (.pathP A a0 a1) r r' φ t b)
      (comPathPReduct A a0 a1 r r' φ t b) := by
  have hAv := semTyAt_valid hA
  have hPathV := perValid_pathP (a0 := a0) (a1 := a1) hAv
  have hKanA : KanTy S l A A RA := semTyAt_kanTy l hA
  have hWok : (PathPPer RA a0 a1).rel (DSub.single r')
      (comPathPReduct A a0 a1 r r' φ t b) (comPathPReduct A a0 a1 r r' φ t b) := by
    have h0 := comPathPReduct_ok hA hKanA (σ := DSub.id) (r := r) (r' := r') (φ1 := φ) (φ2 := φ)
      (t1 := t) (t2 := t) (b1 := b) (b2 := b) (fun _ => Iff.rfl)
      (fun τ hτ => by simpa only [DSub.comp_id] using ht τ hτ)
      (by simpa only [DSub.comp_id] using hb)
      (fun τ hτ => by simpa only [DSub.comp_id] using hbd τ hτ)
      DSub.id A A a0 a1 a0 a1
      (by simpa only [DSub.lift_id, DSub.comp_id, Ty.dsubst_id, CubPer.res_id] using hA)
      (by simpa only [DSub.lift_id, DSub.comp_id, Ty.dsubst_id, CubPer.res_id] using hA)
      (by simpa only [DSub.lift_id, DSub.comp_id, dsubExt_id, Tm.dsubst_id] using ha0)
      (by simpa only [DSub.lift_id, DSub.comp_id, dsubExt_id, Tm.dsubst_id] using ha0)
      (by simpa only [DSub.lift_id, DSub.comp_id, dsubExt_id, Tm.dsubst_id] using ha1)
      (by simpa only [DSub.lift_id, DSub.comp_id, dsubExt_id, Tm.dsubst_id] using ha1)
    simpa only [DSub.id_comp, DSub.comp_id, DSub.lift_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id] using h0
  refine com_eq_reduct hPathV hWok ?_ ?_ ?_
  · intro m τ hrr
    have hbτ : (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.single r')) (b.dsubst τ) (b.dsubst τ) := by
      have h0 := hPathV.res τ hb
      rwa [dsub_comp_single, hrr, ← dsub_comp_single] at h0
    have h0 := comPathPReduct_refl_eq (a0 := a0) (a1 := a1) hAv (σ := DSub.id) (r := r) (r' := r')
      τ hrr A a0 a1 φ t b (by simpa only [DSub.comp_id] using hbτ)
    simpa only [DSub.comp_id] using h0
  · intro m τ hτ
    have htτ : (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.single r'))
        ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) := by
      have h0 := hPathV.res (DSub.single (r'.subst τ)) (ht τ hτ)
      rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have h0 := comPathPReduct_face_eq (a0 := a0) (a1 := a1) hAv (σ := DSub.id) (r := r) (r' := r')
      τ A a0 a1 φ t b hτ (by simpa only [DSub.comp_id] using htτ)
      (fun ρ => by
        have h1 := hbd (DSub.comp ρ τ) (cofSat_mono ρ τ φ hτ)
        simpa only [DSub.comp_id, Tm.dsubst_comp, DSub.comp_assoc] using h1)
    simpa only [DSub.comp_id] using h0
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    exact ⟨(comPathPReduct A a0 a1 r r' φ t b).dsubst τ,
      by rw [comPathPReduct_dsubst]; exact Steps.single (.com_pathP _ _ _ _ _ _ _ _ hrrτ hf),
      hPathV.res τ hWok⟩

/-- `com (.glue α T e B) r r' φ t b ~ comGlueReduct α T e B r r' φ t b` (Angiuli et al. §2.11). -/
theorem semTyAt_com_glue_eq {S : Sig} {l d : Nat} {α : Cof (d + 1)}
    {T B : Ty (d + 1) 0} {e : Tm (d + 1) 0} {RT RB : CubPer (d + 1)}
    (hG : ∀ {k : Nat} (ψ : DSub k (d + 1)), CofSat ψ α → SemTyAt S l (T.dsubst ψ) (T.dsubst ψ) (RT.res ψ))
    (hB : SemTyAt S l B B RB)
    (he : ∀ {k : Nat} (ψ : DSub k (d + 1)), CofSat ψ α →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e.dsubst ψ) (e.dsubst ψ))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (GluePer α e RT RB).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : (GluePer α e RT RB).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (GluePer α e RT RB).rel (DSub.comp τ (DSub.single r)) ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (GluePer α e RT RB).rel (DSub.single r')
      (.com (.glue α T e B) r r' φ t b) (comGlueReduct α T e B r r' φ t b) := by
  have hBv := semTyAt_valid hB
  have hTv : ∀ {k : Nat} {ψ : DSub k (d + 1)}, CofSat ψ α → PerValid S (RT.res ψ) :=
    fun h => semTyAt_valid (hG _ h)
  have hGv := perValid_glue hTv hBv (fun h => he _ h)
  have hKanG : ∀ {k : Nat} (ψ : DSub k (d + 1)), CofSat ψ α → KanTy S l (T.dsubst ψ) (T.dsubst ψ) (RT.res ψ) :=
    fun ψ hψ => semTyAt_kanTy l (hG ψ hψ)
  have hKanB : KanTy S l B B RB := semTyAt_kanTy l hB
  have hAt : ∀ {m : Nat} (τ : DSub m d),
      (GluePer α e RT RB).rel (DSub.comp τ (DSub.single r'))
        ((comGlueReduct α T e B r r' φ t b).dsubst τ) ((comGlueReduct α T e B r r' φ t b).dsubst τ) ∧
      (r.subst τ = r'.subst τ →
        (GluePer α e RT RB).rel (DSub.comp τ (DSub.single r'))
          ((comGlueReduct α T e B r r' φ t b).dsubst τ) (b.dsubst τ)) ∧
      (CofSat τ φ →
        (GluePer α e RT RB).rel (DSub.comp τ (DSub.single r'))
          ((comGlueReduct α T e B r r' φ t b).dsubst τ) ((t.dsubst1 r').dsubst τ)) ∧
      (CofSat (DSub.lift τ) α →
        (GluePer α e RT RB).rel (DSub.comp τ (DSub.single r'))
          ((comGlueReduct α T e B r r' φ t b).dsubst τ)
          (.com (T.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
            (t.dsubst (DSub.lift τ)) (b.dsubst τ))) := by
    intro m τ
    have h0 := comGlueReduct_ok_and_faces
      (φ_ref := α.dsubst (DSub.lift τ)) (e_ref := e.dsubst (DSub.lift τ))
      (RT := RT.res (DSub.lift τ)) (RB := RB.res (DSub.lift τ))
      (α1 := α.dsubst (DSub.lift τ)) (α2 := α.dsubst (DSub.lift τ))
      (T1 := T.dsubst (DSub.lift τ)) (T2 := T.dsubst (DSub.lift τ))
      (B1 := B.dsubst (DSub.lift τ)) (B2 := B.dsubst (DSub.lift τ))
      (f1 := e.dsubst (DSub.lift τ)) (f2 := e.dsubst (DSub.lift τ))
      (fun ψ hψ => by
        rw [cofSat_dsubst] at hψ
        simpa only [Ty.dsubst_comp, CubPer.res_comp] using hG (DSub.comp ψ (DSub.lift τ)) hψ)
      (fun ψ hψ => by
        rw [cofSat_dsubst] at hψ
        have h1 : KanTy S l ((T.dsubst (DSub.lift τ)).dsubst ψ) ((T.dsubst (DSub.lift τ)).dsubst ψ)
            ((RT.res (DSub.lift τ)).res ψ) := by
          rw [Ty.dsubst_comp, CubPer.res_comp]
          exact fun {_} => hKanG (DSub.comp ψ (DSub.lift τ)) hψ
        exact fun {_} => h1)
      (semTyAt_dsubst (DSub.lift τ) hB) (kanTy_dsubst (DSub.lift τ) hKanB)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun ψ hψ => by
        rw [cofSat_dsubst] at hψ
        simpa only [Tm.dsubst_comp, CubPer.res_comp] using he (DSub.comp ψ (DSub.lift τ)) hψ)
      (fun ψ hψ => by
        rw [cofSat_dsubst] at hψ
        simpa only [Tm.dsubst_comp, CubPer.res_comp] using he (DSub.comp ψ (DSub.lift τ)) hψ)
      (r := r.subst τ) (r' := r'.subst τ) (c1 := φ.dsubst τ) (c2 := φ.dsubst τ)
      (t1 := t.dsubst (DSub.lift τ)) (t2 := t.dsubst (DSub.lift τ))
      (b1 := b.dsubst τ) (b2 := b.dsubst τ)
      (fun _ => Iff.rfl)
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        rw [← gluePer_res_false, CubPer.res_rel, Tm.dsubst_comp, DSub.lift_comp]
        exact ht (DSub.comp η τ) hη)
      (by rw [← gluePer_res_false, CubPer.res_rel, dsub_single_comp_lift]; exact hGv.res τ hb)
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        rw [← gluePer_res_false, CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hbd (DSub.comp η τ) hη)
    simp only [← gluePer_res_false, CubPer.res_rel, dsub_single_comp_lift, ← comGlueReduct_dsubst] at h0
    refine ⟨h0.1, h0.2.1,
      fun hτ => by
        have h1 := h0.2.2.1 ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
        simpa only [Tm.dsubst1_dsubst] using h1,
      fun hα => h0.2.2.2 ((cofSat_dsubst (DSub.lift DSub.id) (DSub.lift τ) α).mpr
        (by simpa only [DSub.lift_id, DSub.id_comp] using hα))⟩
  have hWok : (GluePer α e RT RB).rel (DSub.single r')
      (comGlueReduct α T e B r r' φ t b) (comGlueReduct α T e B r r' φ t b) := by
    have h0 := (hAt DSub.id).1
    simpa only [DSub.id_comp, Tm.dsubst_id] using h0
  refine com_eq_reduct hGv hWok
    (fun τ hrr => hGv.sym ((hAt τ).2.1 hrr))
    (fun τ hτ => hGv.sym ((hAt τ).2.2.1 hτ))
    (fun τ hrrτ hφτ => ?_)
  have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
  by_cases hατ : CofSat (DSub.lift τ) α
  · have hαt : cofEvalId (α.dsubst (DSub.lift τ)) = true :=
      (cofEvalId_dsubst_iff (DSub.lift τ) α).mpr hατ
    refine ⟨.com (T.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
        (t.dsubst (DSub.lift τ)) (b.dsubst τ), ?_, hGv.sym ((hAt τ).2.2.2 hατ)⟩
    simp only [Ty.dsubst]
    exact Steps.single (.com_ty_step hrrτ hf (.glue_face _ _ _ _ hαt))
  · have hαf : cofEvalId (α.dsubst (DSub.lift τ)) = false :=
      (cofEvalId_dsubst_false_iff (DSub.lift τ) α).mpr hατ
    refine ⟨(comGlueReduct α T e B r r' φ t b).dsubst τ, ?_, (hAt τ).1⟩
    rw [comGlueReduct_dsubst]
    exact Steps.single (.com_glue _ _ _ _ _ _ _ _ _ hrrτ hf hαf)

/-- `com (.u j) r r' φ t b ~ comUReduct r r' φ t b` (Angiuli et al. §2.12). -/
theorem semTyAt_com_u_eq {S : Sig} {d : Nat} {j : Lvl}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (UnivPer S j.eval0).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : (UnivPer S j.eval0).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (UnivPer S j.eval0).rel (DSub.comp τ (DSub.single r)) ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (UnivPer S j.eval0).rel (DSub.single r') (.com (.u j) r r' φ t b) (comUReduct r r' φ t b) := by
  have hUv : PerValid S (UnivPer S j.eval0 (d := d + 1)) := perValid_univ
  have hWok : (UnivPer S j.eval0).rel (DSub.single r') (comUReduct r r' φ t b) (comUReduct r r' φ t b) :=
    comUReduct_ok (Nat.lt_succ_self j.eval0) (fun {_} _ => semTyAt_kanTy _) (fun _ => Iff.rfl) ht hb hbd
  refine com_eq_reduct hUv hWok ?_ ?_ ?_
  · intro m τ hrr
    have hUvm : PerValid S (UnivPer S j.eval0 (d := m)) := perValid_univ
    rw [comUReduct_dsubst]
    have hrrId : CofSat DSub.id (.ceq (r.subst τ) (r'.subst τ)) := by
      simp only [CofSat, Dim.subst_id]; exact hrr
    have hCov : CofSat DSub.id (.cor (φ.dsubst τ) (.ceq (r.subst τ) (r'.subst τ))) := Or.inr hrrId
    obtain ⟨RB, hB⟩ := hb
    have hSp : (UnivPer S j.eval0).rel DSub.id
        (.split (φ.dsubst τ) ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
          (.ceq (r.subst τ) (r'.subst τ)) (b.dsubst τ)) (b.dsubst τ) := by
      refine split_r_eq hUvm hrrId ⟨RB.res τ, semTyAt_dsubst τ hB⟩ fun ν hν => ?_
      rw [cofSat_dsubst] at hν
      have hrrν : r.subst (DSub.comp ν τ) = r'.subst (DSub.comp ν τ) := by
        rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
      have heq : (t.dsubst1 r).dsubst (DSub.comp ν τ) = (t.dsubst1 r').dsubst (DSub.comp ν τ) := by
        rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrν]
      obtain ⟨R, hR⟩ := hbd (DSub.comp ν τ) hν
      rw [heq] at hR
      refine ⟨R, ?_⟩
      rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc ν, dsub_single_comp_lift,
        DSub.comp_assoc, Tm.dsubst_comp]
      rw [Tm.dsubst1, Tm.dsubst_comp] at hR
      exact hR
    exact hUvm.sym (hUvm.trans (cGlue_face_ok hCov (hUvm.refl_left hSp)) hSp)
  · intro m τ hτ
    have hUvm : PerValid S (UnivPer S j.eval0 (d := m)) := perValid_univ
    rw [comUReduct_dsubst]
    have hφId : CofSat DSub.id (φ.dsubst τ) :=
      (cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ)
    have hCov : CofSat DSub.id (.cor (φ.dsubst τ) (.ceq (r.subst τ) (r'.subst τ))) := Or.inl hφId
    obtain ⟨R_l, hL⟩ := ht τ hτ
    have hDr' := semTyAt_dsubst (DSub.single (r'.subst τ)) hL
    simp only [Ty.dsubst] at hDr'
    have hSp : (UnivPer S j.eval0).rel DSub.id
        (.split (φ.dsubst τ) ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
          (.ceq (r.subst τ) (r'.subst τ)) (b.dsubst τ)) ((t.dsubst1 r').dsubst τ) := by
      rw [Tm.dsubst1_dsubst]
      exact split_l_eq hUvm hφId ⟨_, hDr'⟩
    exact hUvm.sym (hUvm.trans (cGlue_face_ok hCov (hUvm.refl_left hSp)) hSp)
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    exact ⟨(comUReduct r r' φ t b).dsubst τ,
      by rw [comUReduct_dsubst]; exact Steps.single (.com_u j _ _ _ _ _ hrrτ hf),
      hUv.res τ hWok⟩

/-! ### 7C. Homogeneous Composition (`fhcom`) Computation Equations -/

theorem semTyAt_fhcom_refl_eq {S : Sig} {l d : Nat} {A : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A A RA) (hf : A.hasFhcom = true)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (hrr : r = r')
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : RA.rel DSub.id b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel τ ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    RA.rel DSub.id (.fhcom A r r' φ t b) b := by
  rcases hasFhcom_cases hf with hd | ⟨X, rfl⟩ | ⟨X, rfl⟩ | ⟨X, x0, x1, rfl⟩ | ⟨X, XR, rfl⟩ | ⟨XA, XB, XC, xf, xg, rfl⟩
  · have hAv := semTyAt_valid hA
    have h1 := semTyAt_com_fhcom_eq hA hd r r' φ t b ht hb hbd
    have h2 := com_refl_eq hAv (ψ := DSub.id) (A := A.dshift) (r := r) (r' := r')
      (φ := φ) (t := t) (b := b) hrr hb
    exact hAv.trans (hAv.sym h1) h2
  · obtain ⟨RX, hX, rfl⟩ := semTyAt_susp_inj hA
    exact fhcom_susp_refl_eq (semTyAt_valid hX) hrr hb
  · obtain ⟨RX, hX, rfl⟩ := semTyAt_trunc_inj hA
    exact fhcom_trunc_refl_eq (semTyAt_valid hX) hrr hb
  · obtain ⟨RX, hX, _, _, rfl⟩ := semTyAt_id_inj hA
    exact fhcom_id_refl_eq (semTyAt_valid hX) hrr hb
  · obtain ⟨RX, RR, hX, hXR, rfl⟩ := semTyAt_quot_inj hA
    exact fhcom_quot_refl_eq (semTyAt_valid hX) (fun ha0 ha1 => semTyAt_valid (hXR _ ha0 ha1)) hrr hb
  · obtain ⟨RXA, RXB, RXC, hXA, hXB, hXC, _, _, rfl⟩ := semTyAt_pushout_inj hA
    exact fhcom_pushout_refl_eq (semTyAt_valid hXA) (semTyAt_valid hXB) (semTyAt_valid hXC) hrr hb

theorem semTyAt_fhcom_face_eq {S : Sig} {l d : Nat} {A : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A A RA) (hf : A.hasFhcom = true)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (hφ : CofSat DSub.id φ)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : RA.rel DSub.id b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel τ ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    RA.rel DSub.id (.fhcom A r r' φ t b) (t.dsubst1 r') := by
  rcases hasFhcom_cases hf with hd | ⟨X, rfl⟩ | ⟨X, rfl⟩ | ⟨X, x0, x1, rfl⟩ | ⟨X, XR, rfl⟩ | ⟨XA, XB, XC, xf, xg, rfl⟩
  · have hAv := semTyAt_valid hA
    have h1 := semTyAt_com_fhcom_eq hA hd r r' φ t b ht hb hbd
    have ht0 : RA.rel DSub.shift t t := by
      have h := ht DSub.id hφ; rwa [DSub.comp_id, DSub.lift_id, Tm.dsubst_id] at h
    have h2 := com_face_eq hAv (ψ := DSub.id) (A := A.dshift) (r := r) (r' := r')
      (φ := φ) (t := t) (b := b) hφ
      (by have h := hAv.res (DSub.single r') ht0; rwa [DSub.single_shift] at h)
      (fun τ hrrτ => by
        have hτ : CofSat τ φ := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ hφ
        have heq : (t.dsubst1 r).dsubst τ = (t.dsubst1 r').dsubst τ := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrτ]
        rw [DSub.comp_id]
        have h := hbd τ hτ; rw [heq] at h; exact hAv.sym h)
    exact hAv.trans (hAv.sym h1) h2
  · obtain ⟨RX, hX, rfl⟩ := semTyAt_susp_inj hA
    have hXv := semTyAt_valid hX
    have ht0 : SuspRel S RX DSub.shift t t := by
      have h := ht DSub.id hφ; rwa [DSub.comp_id, DSub.lift_id, Tm.dsubst_id] at h
    refine fhcom_susp_face_eq hXv hφ
      (by have h := ht0.res hXv (DSub.single r'); rwa [DSub.single_shift] at h)
      (fun τ hrrτ => by
        have hτ : CofSat τ φ := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ hφ
        have heq : (t.dsubst1 r).dsubst τ = (t.dsubst1 r').dsubst τ := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrτ]
        rw [DSub.comp_id]
        have h := hbd τ hτ; rw [heq] at h; exact h.sym)
  · obtain ⟨RX, hX, rfl⟩ := semTyAt_trunc_inj hA
    have hXv := semTyAt_valid hX
    have ht0 : TruncRel S RX DSub.shift t t := by
      have h := ht DSub.id hφ; rwa [DSub.comp_id, DSub.lift_id, Tm.dsubst_id] at h
    refine fhcom_trunc_face_eq hXv hφ
      (by have h := ht0.res hXv (DSub.single r'); rwa [DSub.single_shift] at h)
      (fun τ hrrτ => by
        have hτ : CofSat τ φ := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ hφ
        have heq : (t.dsubst1 r).dsubst τ = (t.dsubst1 r').dsubst τ := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrτ]
        rw [DSub.comp_id]
        have h := hbd τ hτ; rw [heq] at h; exact h.sym)
  · obtain ⟨RX, hX, _, _, rfl⟩ := semTyAt_id_inj hA
    have hXv := semTyAt_valid hX
    have ht0 : IdRel S RX x0 x1 DSub.shift t t := by
      have h := ht DSub.id hφ; rwa [DSub.comp_id, DSub.lift_id, Tm.dsubst_id] at h
    refine fhcom_id_face_eq hXv hφ
      (by have h := ht0.res hXv (DSub.single r'); rwa [DSub.single_shift] at h)
      (fun τ hrrτ => by
        have hτ : CofSat τ φ := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ hφ
        have heq : (t.dsubst1 r).dsubst τ = (t.dsubst1 r').dsubst τ := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrτ]
        rw [DSub.comp_id]
        have h := hbd τ hτ; rw [heq] at h; exact h.sym)
  · obtain ⟨RX, RR, hX, hXR, rfl⟩ := semTyAt_quot_inj hA
    have hXv := semTyAt_valid hX
    have hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
        RX.rel ψ a0 a0 → RX.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
      fun ha0 ha1 => semTyAt_valid (hXR _ ha0 ha1)
    have ht0 : QuotRel S RX RR DSub.shift t t := by
      have h := ht DSub.id hφ; rwa [DSub.comp_id, DSub.lift_id, Tm.dsubst_id] at h
    refine fhcom_quot_face_eq hXv hRv hφ
      (by have h := ht0.res hXv hRv (DSub.single r'); rwa [DSub.single_shift] at h)
      (fun τ hrrτ => by
        have hτ : CofSat τ φ := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ hφ
        have heq : (t.dsubst1 r).dsubst τ = (t.dsubst1 r').dsubst τ := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrτ]
        rw [DSub.comp_id]
        have h := hbd τ hτ; rw [heq] at h; exact h.sym)
  · obtain ⟨RXA, RXB, RXC, hXA, hXB, hXC, _, _, rfl⟩ := semTyAt_pushout_inj hA
    have hAv := semTyAt_valid hXA
    have hBv := semTyAt_valid hXB
    have hCv := semTyAt_valid hXC
    have ht0 : PushoutRel S RXA RXB RXC xf xg DSub.shift t t := by
      have h := ht DSub.id hφ; rwa [DSub.comp_id, DSub.lift_id, Tm.dsubst_id] at h
    refine fhcom_pushout_face_eq hAv hBv hCv hφ
      (by have h := ht0.res hAv hBv hCv (DSub.single r'); rwa [DSub.single_shift] at h)
      (fun τ hrrτ => by
        have hτ : CofSat τ φ := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ hφ
        have heq : (t.dsubst1 r).dsubst τ = (t.dsubst1 r').dsubst τ := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrτ]
        rw [DSub.comp_id]
        have h := hbd τ hτ; rw [heq] at h; exact h.sym)

theorem semTyAt_fhcom_true_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (BoolPer S).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) .true)
    (hb : (BoolPer S).rel DSub.id b .true) :
    (BoolPer S).rel DSub.id (.fhcom .bool r r' φ t b) .true := by
  have hBv : PerValid S (BoolPer S (d := d)) := perValid_bool
  have hCom := semTyAt_com_bool_true_eq r r' φ t b (fun τ hτ => ht τ hτ) hb
  have hStep : (BoolPer S).rel DSub.id (.fhcom .bool r r' φ t b) (.com .bool r r' φ t b) :=
    hBv.coh_exp_step_left (ψ := DSub.id) (hBv.refl_left hCom) fun τ => Steps.single (.fhcom_to_com .bool _ _ _ _ _ rfl)
  exact hBv.trans hStep hCom

theorem semTyAt_fhcom_false_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (BoolPer S).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) .false)
    (hb : (BoolPer S).rel DSub.id b .false) :
    (BoolPer S).rel DSub.id (.fhcom .bool r r' φ t b) .false := by
  have hBv : PerValid S (BoolPer S (d := d)) := perValid_bool
  have hCom := semTyAt_com_bool_false_eq r r' φ t b (fun τ hτ => ht τ hτ) hb
  have hStep : (BoolPer S).rel DSub.id (.fhcom .bool r r' φ t b) (.com .bool r r' φ t b) :=
    hBv.coh_exp_step_left (ψ := DSub.id) (hBv.refl_left hCom) fun τ => Steps.single (.fhcom_to_com .bool _ _ _ _ _ rfl)
  exact hBv.trans hStep hCom

theorem semTyAt_fhcom_zero_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) .zero)
    (hb : (NatPer S).rel DSub.id b .zero) :
    (NatPer S).rel DSub.id (.fhcom .nat r r' φ t b) .zero := by
  have hNv : PerValid S (NatPer S (d := d)) := perValid_nat
  have hCast : ∀ {d1 d2 m : Nat} {ψ1 : DSub m d1} {ψ2 : DSub m d2} {u1 u2 : Tm m 0},
      (NatPer S).rel ψ1 u1 u2 → (NatPer S).rel ψ2 u1 u2 := fun ⟨n, hn⟩ =>
    ⟨n, by cases n <;> exact hn⟩
  have hCom : (NatPer S).rel DSub.id (.com .nat r r' φ t b) .zero :=
    hCast (semTyAt_com_nat_zero_eq r r' φ t b (fun τ hτ => hCast (ht τ hτ)) (hCast hb))
  have hStep : (NatPer S).rel DSub.id (.fhcom .nat r r' φ t b) (.com .nat r r' φ t b) :=
    hNv.coh_exp_step_left (ψ := DSub.id) (hNv.refl_left hCom) fun τ => Steps.single (.fhcom_to_com .nat _ _ _ _ _ rfl)
  exact hNv.trans hStep hCom

theorem semTyAt_fhcom_succ_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t t0 : Tm (d + 1) 0) (b b0 : Tm d 0)
    (ht0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.comp DSub.shift τ) (t0.dsubst (DSub.lift τ)) (t0.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) (.succ (t0.dsubst (DSub.lift τ))))
    (hb0 : (NatPer S).rel DSub.id b0 b0)
    (hbeq : (NatPer S).rel DSub.id b (.succ b0))
    (hbd0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel τ ((t0.dsubst1 r).dsubst τ) (b0.dsubst τ)) :
    (NatPer S).rel DSub.id (.fhcom .nat r r' φ t b) (.succ (.fhcom .nat r r' φ t0 b0)) := by
  have hNv : PerValid S (NatPer S (d := d)) := perValid_nat
  have hCast : ∀ {d1 d2 m : Nat} {ψ1 : DSub m d1} {ψ2 : DSub m d2} {u1 u2 : Tm m 0},
      (NatPer S).rel ψ1 u1 u2 → (NatPer S).rel ψ2 u1 u2 := fun ⟨n, hn⟩ =>
    ⟨n, by cases n <;> exact hn⟩
  have hCom : (NatPer S).rel DSub.id (.com .nat r r' φ t b) (.succ (.com .nat r r' φ t0 b0)) :=
    hCast (semTyAt_com_nat_succ_eq r r' φ t t0 b b0
      (fun τ hτ => hCast (ht0 τ hτ)) (fun τ hτ => hCast (hteq τ hτ))
      (hCast hb0) (hCast hbeq) (fun τ hτ => hCast (hbd0 τ hτ)))
  have hStep : (NatPer S).rel DSub.id (.fhcom .nat r r' φ t b) (.com .nat r r' φ t b) :=
    hNv.coh_exp_step_left (ψ := DSub.id) (hNv.refl_left hCom) fun τ => Steps.single (.fhcom_to_com .nat _ _ _ _ _ rfl)
  have hSub := semTyAt_com_fhcom_eq (semTyAt_nat (l := 0)) rfl r r' φ t0 b0 ht0 hb0 hbd0
  have hSuccSub : (NatPer S).rel DSub.id (.succ (.com .nat r r' φ t0 b0)) (.succ (.fhcom .nat r r' φ t0 b0)) := by
    obtain ⟨n, hn⟩ := hSub
    refine ⟨n + 1, fun ρ => ⟨_, _, .refl, .refl, ?_⟩⟩
    have hres := (perValid_natPerN (S := S) n (d := d)).res ρ hn
    cases n <;> exact fun {_} => hres
  exact hNv.trans (hNv.trans hStep hCom) hSuccSub

theorem semTyAt_fhcom_inl_eq {S : Sig} {l d : Nat} {A B : Ty d 0} {RA RB : CubPer d}
    (hA : SemTyAt S l A A RA) (hB : SemTyAt S l B B RB)
    (r r' : Dim d) (φ : Cof d) (t t0 : Tm (d + 1) 0) (b b0 : Tm d 0)
    (ht0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.comp DSub.shift τ) (t0.dsubst (DSub.lift τ)) (t0.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SumPer S RA RB).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) (.inl (t0.dsubst (DSub.lift τ))))
    (hb0 : RA.rel DSub.id b0 b0)
    (hbeq : (SumPer S RA RB).rel DSub.id b (.inl b0))
    (hbd0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel τ ((t0.dsubst1 r).dsubst τ) (b0.dsubst τ)) :
    (SumPer S RA RB).rel DSub.id (.fhcom (.sum A B) r r' φ t b) (.inl (.com A.dshift r r' φ t0 b0)) := by
  have hAv := semTyAt_valid hA
  have hBv := semTyAt_valid hB
  have hSv := perValid_sum hAv hBv
  have hCom := semTyAt_com_sum_inl_eq (semTyAt_dsubst DSub.shift hA) (semTyAt_dsubst DSub.shift hB)
    r r' φ t t0 b b0
    (fun τ hτ => by rw [CubPer.res_rel, dsub_lift_comp_shift]; exact ht0 τ hτ)
    (fun τ hτ => by rw [← sumPer_res, CubPer.res_rel, dsub_lift_comp_shift]; exact hteq τ hτ)
    (by rw [CubPer.res_rel, DSub.single_shift]; exact hb0)
    (by rw [← sumPer_res, CubPer.res_rel, DSub.single_shift]; exact hbeq)
    (fun τ hτ => by rw [CubPer.res_rel, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]; exact hbd0 τ hτ)
  rw [← sumPer_res, CubPer.res_rel, DSub.single_shift] at hCom
  have hStep : (SumPer S RA RB).rel DSub.id (.fhcom (.sum A B) r r' φ t b) (.com (Ty.sum A B).dshift r r' φ t b) :=
    hSv.coh_exp_step_left (ψ := DSub.id) (hSv.refl_left hCom) fun τ => by
      simp only [Tm.dsubst]; rw [← Ty.dshift_dsubst]; exact Steps.single (.fhcom_to_com _ _ _ _ _ _ rfl)
  exact hSv.trans hStep hCom

theorem semTyAt_fhcom_inr_eq {S : Sig} {l d : Nat} {A B : Ty d 0} {RA RB : CubPer d}
    (hA : SemTyAt S l A A RA) (hB : SemTyAt S l B B RB)
    (r r' : Dim d) (φ : Cof d) (t t0 : Tm (d + 1) 0) (b b0 : Tm d 0)
    (ht0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RB.rel (DSub.comp DSub.shift τ) (t0.dsubst (DSub.lift τ)) (t0.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SumPer S RA RB).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) (.inr (t0.dsubst (DSub.lift τ))))
    (hb0 : RB.rel DSub.id b0 b0)
    (hbeq : (SumPer S RA RB).rel DSub.id b (.inr b0))
    (hbd0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RB.rel τ ((t0.dsubst1 r).dsubst τ) (b0.dsubst τ)) :
    (SumPer S RA RB).rel DSub.id (.fhcom (.sum A B) r r' φ t b) (.inr (.com B.dshift r r' φ t0 b0)) := by
  have hAv := semTyAt_valid hA
  have hBv := semTyAt_valid hB
  have hSv := perValid_sum hAv hBv
  have hCom := semTyAt_com_sum_inr_eq (semTyAt_dsubst DSub.shift hA) (semTyAt_dsubst DSub.shift hB)
    r r' φ t t0 b b0
    (fun τ hτ => by rw [CubPer.res_rel, dsub_lift_comp_shift]; exact ht0 τ hτ)
    (fun τ hτ => by rw [← sumPer_res, CubPer.res_rel, dsub_lift_comp_shift]; exact hteq τ hτ)
    (by rw [CubPer.res_rel, DSub.single_shift]; exact hb0)
    (by rw [← sumPer_res, CubPer.res_rel, DSub.single_shift]; exact hbeq)
    (fun τ hτ => by rw [CubPer.res_rel, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]; exact hbd0 τ hτ)
  rw [← sumPer_res, CubPer.res_rel, DSub.single_shift] at hCom
  have hStep : (SumPer S RA RB).rel DSub.id (.fhcom (.sum A B) r r' φ t b) (.com (Ty.sum A B).dshift r r' φ t b) :=
    hSv.coh_exp_step_left (ψ := DSub.id) (hSv.refl_left hCom) fun τ => by
      simp only [Tm.dsubst]; rw [← Ty.dshift_dsubst]; exact Steps.single (.fhcom_to_com _ _ _ _ _ _ rfl)
  exact hSv.trans hStep hCom

/-- `com (.list A) r r' φ t b ~ .nil` when `t ~ .nil` on `φ` and `b ~ .nil`. -/
theorem semTyAt_com_list_nil_eq {S : Sig} {l d : Nat} {A : Ty (d + 1) 0} {RA : CubPer (d + 1)}
    (hA : SemTyAt S l A A RA)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (ListPer S RA).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) .nil)
    (hb : (ListPer S RA).rel (DSub.single r) b .nil) :
    (ListPer S RA).rel (DSub.single r') (.com (.list A) r r' φ t b) .nil := by
  have hLv : PerValid S (ListPer S RA) := perValid_list (semTyAt_valid hA)
  refine com_eq_reduct hLv ⟨0, fun _ => ⟨.refl, .refl⟩⟩
    (fun τ hrr => by
      have h0 := hLv.res τ hb
      rw [dsub_comp_single, hrr, ← dsub_comp_single] at h0
      simpa only [Tm.dsubst] using h0)
    (fun τ hτ => by
      have h0 := hLv.res (DSub.single (r'.subst τ)) (ht τ hτ)
      rw [dsub_single_comp_lift, Tm.dsubst, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0)
    (fun τ hrrτ hφτ => ?_)
  have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
  have hbn : Steps S (b.dsubst τ) .nil := by
    obtain ⟨n, hbn⟩ := hb
    cases n with
    | zero => exact (hbn τ).1
    | succ _ =>
      obtain ⟨_, _, _, _, _, _, hst⟩ := hbn
      obtain ⟨_, _, _, _, _, hs2, _, _, _, _⟩ := hst DSub.id
      cases steps_nf_eq hs2 not_step_nil
  exact ⟨.nil, (steps_com_list hrrτ hf hbn).trans (Steps.single (.com_list_nil _ _ _ _ _ hrrτ hf)),
    ⟨0, fun _ => ⟨.refl, .refl⟩⟩⟩

/-- `com (.list A) r r' φ t b ~ .cons (.com A r r' φ th bh) (.com (.list A) r r' φ tt bt)`
    when `t ~ .cons th tt` on `φ` and `b ~ .cons bh bt`. -/
theorem semTyAt_com_list_cons_eq {S : Sig} {l d : Nat} {A : Ty (d + 1) 0} {RA : CubPer (d + 1)}
    (hA : SemTyAt S l A A RA)
    (r r' : Dim d) (φ : Cof d) (t th tt : Tm (d + 1) 0) (b bh bt : Tm d 0)
    (hth : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.lift τ) (th.dsubst (DSub.lift τ)) (th.dsubst (DSub.lift τ)))
    (htt : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (ListPer S RA).rel (DSub.lift τ) (tt.dsubst (DSub.lift τ)) (tt.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (ListPer S RA).rel (DSub.lift τ) (t.dsubst (DSub.lift τ))
        (.cons (th.dsubst (DSub.lift τ)) (tt.dsubst (DSub.lift τ))))
    (hbh : RA.rel (DSub.single r) bh bh)
    (hbt : (ListPer S RA).rel (DSub.single r) bt bt)
    (hbeq : (ListPer S RA).rel (DSub.single r) b (.cons bh bt))
    (hbdh : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.comp τ (DSub.single r)) ((th.dsubst1 r).dsubst τ) (bh.dsubst τ))
    (hbdt : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (ListPer S RA).rel (DSub.comp τ (DSub.single r)) ((tt.dsubst1 r).dsubst τ) (bt.dsubst τ)) :
    (ListPer S RA).rel (DSub.single r') (.com (.list A) r r' φ t b)
      (.cons (.com A r r' φ th bh) (.com (.list A) r r' φ tt bt)) := by
  have hAv := semTyAt_valid hA
  have hLv := perValid_list hAv
  have hComH : RA.rel (DSub.single r') (.com A r r' φ th bh) (.com A r r' φ th bh) :=
    semTyAt_com hA r r' φ φ th th bh bh (fun _ => Iff.rfl) hth hbh hbdh
  have hComT : (ListPer S RA).rel (DSub.single r') (.com (.list A) r r' φ tt bt) (.com (.list A) r r' φ tt bt) :=
    semTyAt_com (semTyAt_list hA) r r' φ φ tt tt bt bt (fun _ => Iff.rfl) htt hbt hbdt
  have hCons : ∀ {m : Nat} {ψ : DSub m (d + 1)} {u1 u2 v1 v2 : Tm m 0},
      RA.rel ψ u1 u2 → (ListPer S RA).rel ψ v1 v2 →
      (ListPer S RA).rel ψ (.cons u1 v1) (.cons u2 v2) := by
    intro m ψ u1 u2 v1 v2 hu ⟨n, hv⟩
    have hTn := perValid_listPerN n hAv
    exact ⟨n + 1, u1, u2, v1, v2, hu, hv, fun ρ =>
      ⟨u1.dsubst ρ, u2.dsubst ρ, v1.dsubst ρ, v2.dsubst ρ, .refl, .refl,
        hAv.res ρ (hAv.refl_left hu), hAv.res ρ (hAv.refl_right hu),
        hTn.res ρ (hTn.refl_left hv), hTn.res ρ (hTn.refl_right hv)⟩⟩
  refine com_eq_reduct hLv (hCons hComH hComT) ?_ ?_ ?_
  · intro m τ hrr
    have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrr]
    have hReflH := com_refl_eq (hAv.res_valid (DSub.lift τ))
      (A := A.dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := th.dsubst (DSub.lift τ)) (b := bh.dsubst τ) hrr
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hAv.res τ hbh)
    rw [CubPer.res_rel, dsub_single_comp_lift, hd] at hReflH
    have hReflT := com_refl_eq (hLv.res_valid (DSub.lift τ))
      (A := (Ty.list A).dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := tt.dsubst (DSub.lift τ)) (b := bt.dsubst τ) hrr
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hLv.res τ hbt)
    rw [CubPer.res_rel, dsub_single_comp_lift, hd] at hReflT
    have hbτ := hLv.res τ hbeq; rw [hd] at hbτ
    exact hLv.trans (by simpa only [Tm.dsubst] using hbτ)
      (hCons (hAv.sym (by simpa only [Tm.dsubst] using hReflH))
             (hLv.sym (by simpa only [Tm.dsubst, Ty.dsubst] using hReflT)))
  · intro m τ hτ
    have hthr' : RA.rel (DSub.comp τ (DSub.single r'))
        ((th.dsubst1 r').dsubst τ) ((th.dsubst1 r').dsubst τ) := by
      have h0 := hAv.res (DSub.single (r'.subst τ)) (hth τ hτ)
      rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0; exact h0
    have httr' : (ListPer S RA).rel (DSub.comp τ (DSub.single r'))
        ((tt.dsubst1 r').dsubst τ) ((tt.dsubst1 r').dsubst τ) := by
      have h0 := hLv.res (DSub.single (r'.subst τ)) (htt τ hτ)
      rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0; exact h0
    have hFaceH := com_face_eq (hAv.res_valid (DSub.lift τ))
      (A := A.dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := th.dsubst (DSub.lift τ)) (b := bh.dsubst τ)
      ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; simpa only [Tm.dsubst1_dsubst] using hthr')
      (fun η hrrη => by
        have hη : CofSat (DSub.comp η τ) φ := cofSat_mono η τ φ hτ
        have hbdη := hbdh (DSub.comp η τ) hη
        have hrr' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
          simpa only [Dim.subst_comp] using hrrη
        have hd : DSub.comp (DSub.comp η τ) (DSub.single r) = DSub.comp (DSub.comp η τ) (DSub.single r') := by
          rw [dsub_comp_single, dsub_comp_single, hrr']
        have heq : (th.dsubst1 r).dsubst (DSub.comp η τ) = (th.dsubst1 r').dsubst (DSub.comp η τ) := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr']
        rw [hd, heq] at hbdη
        rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hAv.sym hbdη)
    rw [CubPer.res_rel, dsub_single_comp_lift] at hFaceH
    have hFaceT := com_face_eq (hLv.res_valid (DSub.lift τ))
      (A := (Ty.list A).dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := tt.dsubst (DSub.lift τ)) (b := bt.dsubst τ)
      ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; simpa only [Tm.dsubst1_dsubst] using httr')
      (fun η hrrη => by
        have hη : CofSat (DSub.comp η τ) φ := cofSat_mono η τ φ hτ
        have hbdη := hbdt (DSub.comp η τ) hη
        have hrr' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
          simpa only [Dim.subst_comp] using hrrη
        have hd : DSub.comp (DSub.comp η τ) (DSub.single r) = DSub.comp (DSub.comp η τ) (DSub.single r') := by
          rw [dsub_comp_single, dsub_comp_single, hrr']
        have heq : (tt.dsubst1 r).dsubst (DSub.comp η τ) = (tt.dsubst1 r').dsubst (DSub.comp η τ) := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr']
        rw [hd, heq] at hbdη
        rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hLv.sym hbdη)
    rw [CubPer.res_rel, dsub_single_comp_lift] at hFaceT
    have hteq' : (ListPer S RA).rel (DSub.comp τ (DSub.single r'))
        ((t.dsubst1 r').dsubst τ) (.cons ((th.dsubst1 r').dsubst τ) ((tt.dsubst1 r').dsubst τ)) := by
      have h0 := hLv.res (DSub.single (r'.subst τ)) (hteq τ hτ)
      rw [dsub_single_comp_lift] at h0; simp only [Tm.dsubst] at h0
      rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1,
          ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    exact hLv.trans hteq'
      (hCons (hAv.sym (by simpa only [Tm.dsubst, Tm.dsubst1_dsubst] using hFaceH))
             (hLv.sym (by simpa only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst] using hFaceT)))
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    obtain ⟨n, hbn⟩ := hbeq
    cases n with
    | zero =>
      exfalso; cases steps_nf_eq (hbn DSub.id).2 not_step_cons
    | succ n' =>
      obtain ⟨h1, h2, r1, r2, hh, hr, hst⟩ := hbn
      have hTn := perValid_listPerN n' hAv
      obtain ⟨vh1, vh2, vr1, vr2, hs1, hs2, hvh1, hvh2, hvr1, hvr2⟩ := hst τ
      have hv2eq : vh2 = bh.dsubst τ ∧ vr2 = bt.dsubst τ := by
        have h := steps_nf_eq hs2 not_step_cons
        cases h; exact ⟨rfl, rfl⟩
      rcases hv2eq with ⟨rfl, rfl⟩
      have hvh1bh : RA.rel (DSub.comp τ (DSub.single r)) vh1 (bh.dsubst τ) :=
        hAv.trans hvh1 (hAv.trans (hAv.res τ hh) (hAv.sym hvh2))
      have hvr1bt : (ListPer S RA).rel (DSub.comp τ (DSub.single r)) vr1 (bt.dsubst τ) :=
        ⟨n', hTn.trans hvr1 (hTn.trans (hTn.res τ hr) (hTn.sym hvr2))⟩
      have hStep : Steps S
          (.com (.list (A.dsubst (DSub.lift τ))) (r.subst τ) (r'.subst τ)
            (φ.dsubst τ) (t.dsubst (DSub.lift τ)) (b.dsubst τ))
          (.cons (.com (A.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
                    (.listRec (A.dsubst (DSub.lift τ)).tshift .abort (.var 2) (t.dsubst (DSub.lift τ))) vh1)
                 (.com (.list (A.dsubst (DSub.lift τ))) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
                    (.listRec (Ty.list (A.dsubst (DSub.lift τ))).tshift .nil (.var 1) (t.dsubst (DSub.lift τ))) vr1)) :=
        (steps_com_list hrrτ hf hs1).trans (Steps.single (.com_list_cons _ _ _ _ _ _ _ hrrτ hf))
      refine ⟨_, by simpa only [Ty.dsubst] using hStep, ?_⟩
      -- Head extraction matches `th[τ.lift]` on `φ[τ]`
      have hUnH : ∀ {p : Nat} (η : DSub p m), CofSat η (φ.dsubst τ) →
          (RA.res (DSub.lift τ)).rel (DSub.lift η)
            ((Tm.listRec (A.dsubst (DSub.lift τ)).tshift .abort (.var 2) (t.dsubst (DSub.lift τ))).dsubst (DSub.lift η))
            ((th.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := fun η hη => by
        rw [cofSat_dsubst] at hη
        have htη := hteq (DSub.comp η τ) hη
        rw [← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at htη
        obtain ⟨k0, hk0⟩ := htη
        cases k0 with
        | zero => exfalso; cases steps_nf_eq (hk0 DSub.id).2 not_step_cons
        | succ k' =>
          obtain ⟨c1, c2, d1, d2, hc, _, hsc⟩ := hk0
          rw [CubPer.res_rel]
          have hthok : RA.rel (DSub.comp (DSub.lift η) (DSub.lift τ))
              ((th.dsubst (DSub.lift τ)).dsubst (DSub.lift η))
              ((th.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := by
            have := hth (DSub.comp η τ) hη; rwa [← DSub.lift_comp, ← Tm.dsubst_comp] at this
          refine hAv.coh_exp_left hthok fun ν => ?_
          obtain ⟨wh1, wh2, wr1, wr2, hsw1, hsw2, hwh1, hwh2, _, _⟩ := hsc ν
          have hw2eq : wh2 = ((th.dsubst (DSub.lift τ)).dsubst (DSub.lift η)).dsubst ν := by
            have h := steps_nf_eq hsw2 not_step_cons; cases h; rfl
          subst hw2eq
          refine ⟨wh1, ?_, hAv.trans hwh1 (hAv.trans (hAv.res ν hc) (hAv.sym hwh2))⟩
          simp only [Tm.dsubst]
          exact (steps_listRec hsw1).trans (Steps.single (Step.listRec_cons _ _ _ _ _))
      -- Tail extraction matches `tt[τ.lift]` on `φ[τ]`
      have hUnT : ∀ {p : Nat} (η : DSub p m), CofSat η (φ.dsubst τ) →
          ((ListPer S RA).res (DSub.lift τ)).rel (DSub.lift η)
            ((Tm.listRec (Ty.list (A.dsubst (DSub.lift τ))).tshift .nil (.var 1) (t.dsubst (DSub.lift τ))).dsubst (DSub.lift η))
            ((tt.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := fun η hη => by
        rw [cofSat_dsubst] at hη
        have htη := hteq (DSub.comp η τ) hη
        rw [← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at htη
        obtain ⟨k0, hk0⟩ := htη
        cases k0 with
        | zero => exfalso; cases steps_nf_eq (hk0 DSub.id).2 not_step_cons
        | succ k' =>
          obtain ⟨_, _, d1, d2, _, hd0, hsc⟩ := hk0
          have hTk := perValid_listPerN k' hAv
          rw [CubPer.res_rel]
          have httok : (ListPer S RA).rel (DSub.comp (DSub.lift η) (DSub.lift τ))
              ((tt.dsubst (DSub.lift τ)).dsubst (DSub.lift η))
              ((tt.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := by
            have := htt (DSub.comp η τ) hη; rwa [← DSub.lift_comp, ← Tm.dsubst_comp] at this
          refine hLv.coh_exp_left httok fun ν => ?_
          obtain ⟨wh1, wh2, wr1, wr2, hsw1, hsw2, _, _, hwr1, hwr2⟩ := hsc ν
          have hw2eq : wr2 = ((tt.dsubst (DSub.lift τ)).dsubst (DSub.lift η)).dsubst ν := by
            have h := steps_nf_eq hsw2 not_step_cons; cases h; rfl
          subst hw2eq
          refine ⟨wr1, ?_, ⟨k', hTk.trans hwr1 (hTk.trans (hTk.res ν hd0) (hTk.sym hwr2))⟩⟩
          simp only [Tm.dsubst]
          exact (steps_listRec hsw1).trans (Steps.single (Step.listRec_cons _ _ _ _ _))
      have hComEqH := semTyAt_com (semTyAt_dsubst (DSub.lift τ) hA) (r.subst τ) (r'.subst τ) (φ.dsubst τ) (φ.dsubst τ)
        (.listRec (A.dsubst (DSub.lift τ)).tshift .abort (.var 2) (t.dsubst (DSub.lift τ)))
        (th.dsubst (DSub.lift τ)) vh1 (bh.dsubst τ)
        (fun _ => Iff.rfl) hUnH
        (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hvh1bh)
        (fun η hη => by
          have h1 := (hAv.res_valid (DSub.lift τ)).res (DSub.single (r.subst (DSub.comp η τ))) (hUnH η hη)
          rw [cofSat_dsubst] at hη
          have h2 := hbdh (DSub.comp η τ) hη
          have h3 := hAv.res η hvh1bh
          rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
          rw [CubPer.res_rel, ← Dim.subst_comp, dsub_single_comp_lift, ← DSub.comp_assoc η,
            dsub_single_comp_lift, DSub.comp_assoc] at h1
          have h1' : RA.rel (DSub.comp (DSub.comp η τ) (DSub.single r))
              (((Tm.listRec (A.dsubst (DSub.lift τ)).tshift .abort (.var 2) (t.dsubst (DSub.lift τ))).dsubst1 (r.subst τ)).dsubst η)
              ((th.dsubst1 r).dsubst (DSub.comp η τ)) := by
            rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h1
            simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, Dim.subst_comp, dsub_single_comp_lift, DSub.comp_assoc] using h1
          exact hAv.trans h1' (hAv.trans h2 (hAv.sym (by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h3))))
      rw [CubPer.res_rel, dsub_single_comp_lift] at hComEqH
      have hComEqT := semTyAt_com (semTyAt_dsubst (DSub.lift τ) (semTyAt_list hA)) (r.subst τ) (r'.subst τ) (φ.dsubst τ) (φ.dsubst τ)
        (.listRec (Ty.list (A.dsubst (DSub.lift τ))).tshift .nil (.var 1) (t.dsubst (DSub.lift τ)))
        (tt.dsubst (DSub.lift τ)) vr1 (bt.dsubst τ)
        (fun _ => Iff.rfl) hUnT
        (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hvr1bt)
        (fun η hη => by
          have h1 := (hLv.res_valid (DSub.lift τ)).res (DSub.single (r.subst (DSub.comp η τ))) (hUnT η hη)
          rw [cofSat_dsubst] at hη
          have h2 := hbdt (DSub.comp η τ) hη
          have h3 := hLv.res η hvr1bt
          rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
          rw [CubPer.res_rel, ← Dim.subst_comp, dsub_single_comp_lift, ← DSub.comp_assoc η,
            dsub_single_comp_lift, DSub.comp_assoc] at h1
          have h1' : (ListPer S RA).rel (DSub.comp (DSub.comp η τ) (DSub.single r))
              (((Tm.listRec (Ty.list (A.dsubst (DSub.lift τ))).tshift .nil (.var 1) (t.dsubst (DSub.lift τ))).dsubst1 (r.subst τ)).dsubst η)
              ((tt.dsubst1 r).dsubst (DSub.comp η τ)) := by
            rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h1
            simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, Dim.subst_comp, dsub_single_comp_lift, DSub.comp_assoc] using h1
          exact hLv.trans h1' (hLv.trans h2 (hLv.sym (by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h3))))
      rw [CubPer.res_rel, dsub_single_comp_lift] at hComEqT
      exact hCons (by simpa only [Tm.dsubst] using hComEqH) (by simpa only [Tm.dsubst, Ty.dsubst] using hComEqT)

theorem semTyAt_fhcom_list_nil_eq {S : Sig} {l d : Nat} {A : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A A RA)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (ListPer S RA).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) .nil)
    (hb : (ListPer S RA).rel DSub.id b .nil) :
    (ListPer S RA).rel DSub.id (.fhcom (.list A) r r' φ t b) .nil := by
  have hLv := perValid_list (semTyAt_valid hA)
  have hCom := semTyAt_com_list_nil_eq (semTyAt_dsubst DSub.shift hA) r r' φ t b
    (fun τ hτ => by rw [← listPer_res, CubPer.res_rel, dsub_lift_comp_shift]; exact ht τ hτ)
    (by rw [← listPer_res, CubPer.res_rel, DSub.single_shift]; exact hb)
  rw [← listPer_res, CubPer.res_rel, DSub.single_shift] at hCom
  have hStep : (ListPer S RA).rel DSub.id (.fhcom (.list A) r r' φ t b) (.com (Ty.list A).dshift r r' φ t b) :=
    hLv.coh_exp_step_left (ψ := DSub.id) (hLv.refl_left hCom) fun τ => by
      simp only [Tm.dsubst]; rw [← Ty.dshift_dsubst]; exact Steps.single (.fhcom_to_com _ _ _ _ _ _ rfl)
  exact hLv.trans hStep hCom

theorem semTyAt_fhcom_list_cons_eq {S : Sig} {l d : Nat} {A : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A A RA)
    (r r' : Dim d) (φ : Cof d) (t th tt : Tm (d + 1) 0) (b bh bt : Tm d 0)
    (hth : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.comp DSub.shift τ) (th.dsubst (DSub.lift τ)) (th.dsubst (DSub.lift τ)))
    (htt : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (ListPer S RA).rel (DSub.comp DSub.shift τ) (tt.dsubst (DSub.lift τ)) (tt.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (ListPer S RA).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ))
        (.cons (th.dsubst (DSub.lift τ)) (tt.dsubst (DSub.lift τ))))
    (hbh : RA.rel DSub.id bh bh)
    (hbt : (ListPer S RA).rel DSub.id bt bt)
    (hbeq : (ListPer S RA).rel DSub.id b (.cons bh bt))
    (hbdh : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel τ ((th.dsubst1 r).dsubst τ) (bh.dsubst τ))
    (hbdt : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (ListPer S RA).rel τ ((tt.dsubst1 r).dsubst τ) (bt.dsubst τ)) :
    (ListPer S RA).rel DSub.id (.fhcom (.list A) r r' φ t b)
      (.cons (.com A.dshift r r' φ th bh) (.fhcom (.list A) r r' φ tt bt)) := by
  have hAv := semTyAt_valid hA
  have hLv := perValid_list hAv
  have hCom := semTyAt_com_list_cons_eq (semTyAt_dsubst DSub.shift hA) r r' φ t th tt b bh bt
    (fun τ hτ => by rw [CubPer.res_rel, dsub_lift_comp_shift]; exact hth τ hτ)
    (fun τ hτ => by rw [← listPer_res, CubPer.res_rel, dsub_lift_comp_shift]; exact htt τ hτ)
    (fun τ hτ => by rw [← listPer_res, CubPer.res_rel, dsub_lift_comp_shift]; exact hteq τ hτ)
    (by rw [CubPer.res_rel, DSub.single_shift]; exact hbh)
    (by rw [← listPer_res, CubPer.res_rel, DSub.single_shift]; exact hbt)
    (by rw [← listPer_res, CubPer.res_rel, DSub.single_shift]; exact hbeq)
    (fun τ hτ => by rw [CubPer.res_rel, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]; exact hbdh τ hτ)
    (fun τ hτ => by rw [← listPer_res, CubPer.res_rel, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]; exact hbdt τ hτ)
  rw [← listPer_res, CubPer.res_rel, DSub.single_shift] at hCom
  have hStep : (ListPer S RA).rel DSub.id (.fhcom (.list A) r r' φ t b) (.com (Ty.list A).dshift r r' φ t b) :=
    hLv.coh_exp_step_left (ψ := DSub.id) (hLv.refl_left hCom) fun τ => by
      simp only [Tm.dsubst]; rw [← Ty.dshift_dsubst]; exact Steps.single (.fhcom_to_com _ _ _ _ _ _ rfl)
  have hHeadOk : RA.rel DSub.id (.com A.dshift r r' φ th bh) (.com A.dshift r r' φ th bh) := by
    have h0 := semTyAt_com (semTyAt_dsubst DSub.shift hA) r r' φ φ th th bh bh
      (fun _ => Iff.rfl)
      (fun τ hτ => by rw [CubPer.res_rel, dsub_lift_comp_shift]; exact hth τ hτ)
      (by rw [CubPer.res_rel, DSub.single_shift]; exact hbh)
      (fun τ hτ => by rw [CubPer.res_rel, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]; exact hbdh τ hτ)
    rwa [CubPer.res_rel, DSub.single_shift] at h0
  have hSub := semTyAt_com_fhcom_eq (semTyAt_list hA) rfl r r' φ tt bt htt hbt hbdt
  have hConsSub : (ListPer S RA).rel DSub.id
      (.cons (.com A.dshift r r' φ th bh) (.com (Ty.list A).dshift r r' φ tt bt))
      (.cons (.com A.dshift r r' φ th bh) (.fhcom (.list A) r r' φ tt bt)) := by
    obtain ⟨n, hn⟩ := hSub
    have hTn := perValid_listPerN n hAv
    exact ⟨n + 1, _, _, _, _, hHeadOk, hn, fun ρ =>
      ⟨_, _, _, _, .refl, .refl,
        hAv.res ρ hHeadOk, hAv.res ρ hHeadOk,
        hTn.res ρ (hTn.refl_left hn), hTn.res ρ (hTn.refl_right hn)⟩⟩
  exact hLv.trans (hLv.trans hStep hCom) hConsSub

/-- `com (.susp A) r r' φ u b ~ comSuspReduct A r r' φ u b` in `SuspPer S RA`. -/
theorem semTyAt_com_susp_eq {S : Sig} {l d : Nat} {A : Ty (d + 1) 0} {RA : CubPer (d + 1)}
    (hA : SemTyAt S l A A RA)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) 0) (b : Tm d 0)
    (hu : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SuspPer S RA).rel (DSub.lift τ) (u.dsubst (DSub.lift τ)) (u.dsubst (DSub.lift τ)))
    (hb : (SuspPer S RA).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SuspPer S RA).rel (DSub.comp τ (DSub.single r)) ((u.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (SuspPer S RA).rel (DSub.single r') (.com (.susp A) r r' φ u b) (comSuspReduct A r r' φ u b) := by
  have hAv := semTyAt_valid hA
  have hSv := perValid_susp hAv
  have hKA : KanTy S l A A RA := semTyAt_kanTy l hA
  have hw : SuspRel S RA (DSub.single r') (comSuspReduct A r r' φ u b) (comSuspReduct A r r' φ u b) := by
    have h0 := comSuspReduct_ok hA hKA (σ := DSub.id)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hA)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hA)
      r r' φ φ u u b b (fun _ => Iff.rfl)
      (fun τ hτ => by rw [DSub.comp_id]; exact hu τ hτ)
      (by rw [DSub.comp_id]; exact hb)
      (fun τ hτ => by rw [DSub.comp_id]; exact hbd τ hτ)
    simpa only [DSub.comp_id] using h0
  refine com_eq_reduct hSv hw ?_ ?_ ?_
  · intro m τ hrrτ
    rw [comSuspReduct_dsubst]
    have hEqSub : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrrτ]
    have hRefl := coeSusp_refl_res hAv (σ := DSub.id) τ (A := A) hrrτ
      (by rw [DSub.comp_id, ← hEqSub]; exact hb.res hAv τ)
    rw [DSub.comp_id] at hRefl
    have hFh := fhcom_susp_refl_eq hAv
      (A := (A.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (φ := φ.dsubst τ)
      (t := .coeSusp ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ)))
      hrrτ hRefl.refl_left
    exact (hFh.trans hRefl).sym
  · intro m τ hτ
    rw [comSuspReduct_dsubst]
    have hSubEq :
        ((Tm.coeSusp ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 0) (r'.subst τ).dshift
          (u.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) =
        .coeSusp (A.dsubst (DSub.lift τ)) (r'.subst τ) (r'.subst τ) ((u.dsubst1 r').dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_comp_wk1,
        Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift, Dim.subst_comp,
        dsub_single_comp_shift_comp, Tm.dsubst_comp, dsub_single_comp_lift]
    have hur' : SuspRel S RA (DSub.comp τ (DSub.single r'))
        ((u.dsubst1 r').dsubst τ) ((u.dsubst1 r').dsubst τ) := by
      have h0 := (hu τ hτ).res hAv (DSub.single (r'.subst τ))
      have hEq1 : (u.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (u.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      rw [hEq1, dsub_single_comp_lift] at h0
      exact h0
    have hCoeU : SuspRel S RA (DSub.comp τ (DSub.single r'))
        (.coeSusp (A.dsubst (DSub.lift τ)) (r'.subst τ) (r'.subst τ) ((u.dsubst1 r').dsubst τ))
        ((u.dsubst1 r').dsubst τ) := by
      have h0 := coeSusp_refl_eq hAv (σ := DSub.lift τ) (A := A.dsubst (DSub.lift τ)) rfl
        (by rw [dsub_single_comp_lift]; exact hur')
      rwa [dsub_single_comp_lift] at h0
    have hFh := fhcom_susp_face_eq hAv
      (A := (A.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
      (t := .coeSusp ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ)))
      (a := .coeSusp (A.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (b.dsubst τ))
      ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
      (by rw [hSubEq]; exact hCoeU.refl_left)
      (fun {p} ρ hrrρ => by
        rw [hSubEq]
        have hsatρ := cofSat_mono ρ τ φ hτ
        have h0 := hbd (DSub.comp ρ τ) hsatρ
        have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
          simpa only [Dim.subst_comp] using hrrρ
        have hEqS : DSub.comp (DSub.comp ρ τ) (DSub.single r) =
            DSub.comp ρ (DSub.comp τ (DSub.single r')) := by
          rw [dsub_comp_single, hrr', ← dsub_comp_single, ← DSub.comp_assoc]
        have hEqT : (u.dsubst1 r).dsubst (DSub.comp ρ τ) = ((u.dsubst1 r').dsubst τ).dsubst ρ := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]
          rw [dsub_comp_single, hrr', ← dsub_comp_single, DSub.comp_assoc]
        rw [hEqS, hEqT, ← Tm.dsubst_comp] at h0
        have hReflB := coeSusp_refl_res hAv (σ := DSub.id) (DSub.comp ρ τ) (A := A)
          (by simpa only [Dim.subst_comp] using hrrρ)
          (by simpa only [DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h0.refl_right)
        have hReflB' : SuspRel S RA (DSub.comp ρ (DSub.comp τ (DSub.single r')))
            ((Tm.coeSusp (A.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (b.dsubst τ)).dsubst ρ)
            ((b.dsubst τ).dsubst ρ) := by
          simpa only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst_comp, DSub.comp_id, DSub.comp_assoc] using hReflB
        exact hReflB'.trans (h0.sym.trans (hCoeU.res hAv ρ).sym))
    rw [hSubEq] at hFh
    exact (hFh.trans hCoeU).sym
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    exact ⟨(comSuspReduct A r r' φ u b).dsubst τ,
      by rw [comSuspReduct_dsubst]; exact .single (.com_susp _ _ _ _ _ _ hrrτ hf),
      hw.res hAv τ⟩

/-- `com (.trunc A) r r' φ u b ~ comTruncReduct A r r' φ u b` in `TruncPer S RA`. -/
theorem semTyAt_com_trunc_eq {S : Sig} {l d : Nat} {A : Ty (d + 1) 0} {RA : CubPer (d + 1)}
    (hA : SemTyAt S l A A RA)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) 0) (b : Tm d 0)
    (hu : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (TruncPer S RA).rel (DSub.lift τ) (u.dsubst (DSub.lift τ)) (u.dsubst (DSub.lift τ)))
    (hb : (TruncPer S RA).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (TruncPer S RA).rel (DSub.comp τ (DSub.single r)) ((u.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (TruncPer S RA).rel (DSub.single r') (.com (.trunc A) r r' φ u b) (comTruncReduct A r r' φ u b) := by
  have hAv := semTyAt_valid hA
  have hTv := perValid_trunc hAv
  have hKA : KanTy S l A A RA := semTyAt_kanTy l hA
  have hw : TruncRel S RA (DSub.single r') (comTruncReduct A r r' φ u b) (comTruncReduct A r r' φ u b) := by
    have h0 := comTruncReduct_ok hA hKA (σ := DSub.id)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hA)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hA)
      r r' φ φ u u b b (fun _ => Iff.rfl)
      (fun τ hτ => by rw [DSub.comp_id]; exact hu τ hτ)
      (by rw [DSub.comp_id]; exact hb)
      (fun τ hτ => by rw [DSub.comp_id]; exact hbd τ hτ)
    simpa only [DSub.comp_id] using h0
  refine com_eq_reduct hTv hw ?_ ?_ ?_
  · intro m τ hrrτ
    rw [comTruncReduct_dsubst]
    have hEqSub : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrrτ]
    have hRefl := coeTrunc_refl_res hAv (σ := DSub.id) τ (A := A) hrrτ
      (by rw [DSub.comp_id, ← hEqSub]; exact hb.res hAv τ)
    rw [DSub.comp_id] at hRefl
    have hFh := fhcom_trunc_refl_eq hAv
      (A := (A.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (φ := φ.dsubst τ)
      (t := .coeTrunc ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ)))
      hrrτ hRefl.refl_left
    exact (hFh.trans hRefl).sym
  · intro m τ hτ
    rw [comTruncReduct_dsubst]
    have hSubEq :
        ((Tm.coeTrunc ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 0) (r'.subst τ).dshift
          (u.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) =
        .coeTrunc (A.dsubst (DSub.lift τ)) (r'.subst τ) (r'.subst τ) ((u.dsubst1 r').dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_comp_wk1,
        Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift, Dim.subst_comp,
        dsub_single_comp_shift_comp, Tm.dsubst_comp, dsub_single_comp_lift]
    have hur' : TruncRel S RA (DSub.comp τ (DSub.single r'))
        ((u.dsubst1 r').dsubst τ) ((u.dsubst1 r').dsubst τ) := by
      have h0 := (hu τ hτ).res hAv (DSub.single (r'.subst τ))
      have hEq1 : (u.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (u.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      rw [hEq1, dsub_single_comp_lift] at h0
      exact h0
    have hCoeU : TruncRel S RA (DSub.comp τ (DSub.single r'))
        (.coeTrunc (A.dsubst (DSub.lift τ)) (r'.subst τ) (r'.subst τ) ((u.dsubst1 r').dsubst τ))
        ((u.dsubst1 r').dsubst τ) := by
      have h0 := coeTrunc_refl_eq hAv (σ := DSub.lift τ) (A := A.dsubst (DSub.lift τ)) rfl
        (by rw [dsub_single_comp_lift]; exact hur')
      rwa [dsub_single_comp_lift] at h0
    have hFh := fhcom_trunc_face_eq hAv
      (A := (A.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
      (t := .coeTrunc ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ)))
      (a := .coeTrunc (A.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (b.dsubst τ))
      ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
      (by rw [hSubEq]; exact hCoeU.refl_left)
      (fun {p} ρ hrrρ => by
        rw [hSubEq]
        have hsatρ := cofSat_mono ρ τ φ hτ
        have h0 := hbd (DSub.comp ρ τ) hsatρ
        have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
          simpa only [Dim.subst_comp] using hrrρ
        have hEqS : DSub.comp (DSub.comp ρ τ) (DSub.single r) =
            DSub.comp ρ (DSub.comp τ (DSub.single r')) := by
          rw [dsub_comp_single, hrr', ← dsub_comp_single, ← DSub.comp_assoc]
        have hEqT : (u.dsubst1 r).dsubst (DSub.comp ρ τ) = ((u.dsubst1 r').dsubst τ).dsubst ρ := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]
          rw [dsub_comp_single, hrr', ← dsub_comp_single, DSub.comp_assoc]
        rw [hEqS, hEqT, ← Tm.dsubst_comp] at h0
        have hReflB := coeTrunc_refl_res hAv (σ := DSub.id) (DSub.comp ρ τ) (A := A)
          (by simpa only [Dim.subst_comp] using hrrρ)
          (by simpa only [DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h0.refl_right)
        have hReflB' : TruncRel S RA (DSub.comp ρ (DSub.comp τ (DSub.single r')))
            ((Tm.coeTrunc (A.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (b.dsubst τ)).dsubst ρ)
            ((b.dsubst τ).dsubst ρ) := by
          simpa only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst_comp, DSub.comp_id, DSub.comp_assoc] using hReflB
        exact hReflB'.trans (h0.sym.trans (hCoeU.res hAv ρ).sym))
    rw [hSubEq] at hFh
    exact (hFh.trans hCoeU).sym
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    exact ⟨(comTruncReduct A r r' φ u b).dsubst τ,
      by rw [comTruncReduct_dsubst]; exact .single (.com_trunc _ _ _ _ _ _ hrrτ hf),
      hw.res hAv τ⟩

/-- `com (.id A a0 a1) r r' φ u b ~ comIdReduct A a0 a1 r r' φ u b` in `IdPer S RA a0 a1`. -/
theorem semTyAt_com_id_eq {S : Sig} {l d : Nat} {A : Ty (d + 1) 0} {a0 a1 : Tm (d + 1) 0}
    {RA : CubPer (d + 1)}
    (hA : SemTyAt S l A A RA)
    (ha0 : RA.rel DSub.id a0 a0) (ha1 : RA.rel DSub.id a1 a1)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) 0) (b : Tm d 0)
    (hu : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (IdPer S RA a0 a1).rel (DSub.lift τ) (u.dsubst (DSub.lift τ)) (u.dsubst (DSub.lift τ)))
    (hb : (IdPer S RA a0 a1).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (IdPer S RA a0 a1).rel (DSub.comp τ (DSub.single r)) ((u.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (IdPer S RA a0 a1).rel (DSub.single r') (.com (.id A a0 a1) r r' φ u b)
      (comIdReduct A a0 a1 r r' φ u b) := by
  have hAv := semTyAt_valid hA
  have hIv := perValid_id hAv (a0 := a0) (a1 := a1)
  have hKA : KanTy S l A A RA := semTyAt_kanTy l hA
  have hw : IdRel S RA a0 a1 (DSub.single r') (comIdReduct A a0 a1 r r' φ u b) (comIdReduct A a0 a1 r r' φ u b) := by
    have h0 := comIdReduct_ok hA hKA (σ := DSub.id)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hA)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hA)
      (by simpa only [Tm.dsubst_id] using ha0) (by simpa only [Tm.dsubst_id] using ha0)
      (by simpa only [Tm.dsubst_id] using ha1) (by simpa only [Tm.dsubst_id] using ha1)
      r r' φ φ u u b b (fun _ => Iff.rfl)
      (fun τ hτ => by rw [DSub.comp_id]; exact hu τ hτ)
      (by rw [DSub.comp_id]; exact hb)
      (fun τ hτ => by rw [DSub.comp_id]; exact hbd τ hτ)
    simpa only [DSub.comp_id] using h0
  refine com_eq_reduct hIv hw ?_ ?_ ?_
  · intro m τ hrrτ
    rw [comIdReduct_dsubst]
    have hEqSub : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrrτ]
    have hRefl := coeId_refl_res hAv (σ := DSub.id) τ (A := A) (u0 := a0) (u1 := a1) hrrτ
      (by rw [DSub.comp_id, ← hEqSub]; exact hb.res hAv τ)
    rw [DSub.comp_id] at hRefl
    have hFh := fhcom_id_refl_eq hAv
      (A := (A.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (x0 := (a0.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (x1 := (a1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (φ := φ.dsubst τ)
      (t := .coeId ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1)
        ((a0.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((a1.dsubst (DSub.lift τ)).dsubst DSub.wk1)
        (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ)))
      hrrτ hRefl.refl_left
    exact (hFh.trans hRefl).sym
  · intro m τ hτ
    rw [comIdReduct_dsubst]
    have hSubEq :
        ((Tm.coeId ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          ((a0.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((a1.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) =
        .coeId (A.dsubst (DSub.lift τ)) (a0.dsubst (DSub.lift τ)) (a1.dsubst (DSub.lift τ))
          (r'.subst τ) (r'.subst τ) ((u.dsubst1 r').dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, dsub_lift_single_comp_wk1,
        Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift, Dim.subst_comp,
        dsub_single_comp_shift_comp, dsub_single_comp_lift]
    have hur' : IdRel S RA a0 a1 (DSub.comp τ (DSub.single r'))
        ((u.dsubst1 r').dsubst τ) ((u.dsubst1 r').dsubst τ) := by
      have h0 := (hu τ hτ).res hAv (DSub.single (r'.subst τ))
      have hEq1 : (u.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (u.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      rw [hEq1, dsub_single_comp_lift] at h0
      exact h0
    have hCoeU : IdRel S RA a0 a1 (DSub.comp τ (DSub.single r'))
        (.coeId (A.dsubst (DSub.lift τ)) (a0.dsubst (DSub.lift τ)) (a1.dsubst (DSub.lift τ))
          (r'.subst τ) (r'.subst τ) ((u.dsubst1 r').dsubst τ))
        ((u.dsubst1 r').dsubst τ) := by
      have h0 := coeId_refl_eq hAv (σ := DSub.lift τ)
        (A := A.dsubst (DSub.lift τ)) (u0 := a0.dsubst (DSub.lift τ)) (u1 := a1.dsubst (DSub.lift τ)) rfl
        (by rw [dsub_single_comp_lift]; exact hur')
      rwa [dsub_single_comp_lift] at h0
    have hFh := fhcom_id_face_eq hAv
      (A := (A.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (x0 := (a0.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (x1 := (a1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
      (t := .coeId ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1)
        ((a0.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((a1.dsubst (DSub.lift τ)).dsubst DSub.wk1)
        (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ)))
      (b := .coeId (A.dsubst (DSub.lift τ)) (a0.dsubst (DSub.lift τ)) (a1.dsubst (DSub.lift τ))
        (r.subst τ) (r'.subst τ) (b.dsubst τ))
      ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
      (by rw [hSubEq]; exact hCoeU.refl_left)
      (fun {p} ρ hrrρ => by
        rw [hSubEq]
        have hsatρ := cofSat_mono ρ τ φ hτ
        have h0 := hbd (DSub.comp ρ τ) hsatρ
        have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
          simpa only [Dim.subst_comp] using hrrρ
        have hEqS : DSub.comp (DSub.comp ρ τ) (DSub.single r) =
            DSub.comp ρ (DSub.comp τ (DSub.single r')) := by
          rw [dsub_comp_single, hrr', ← dsub_comp_single, ← DSub.comp_assoc]
        have hEqT : (u.dsubst1 r).dsubst (DSub.comp ρ τ) = ((u.dsubst1 r').dsubst τ).dsubst ρ := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]
          rw [dsub_comp_single, hrr', ← dsub_comp_single, DSub.comp_assoc]
        rw [hEqS, hEqT, ← Tm.dsubst_comp] at h0
        have hReflB := coeId_refl_res hAv (σ := DSub.id) (DSub.comp ρ τ) (A := A) (u0 := a0) (u1 := a1)
          (by simpa only [Dim.subst_comp] using hrrρ)
          (by simpa only [DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h0.refl_right)
        have hReflB' : IdRel S RA a0 a1 (DSub.comp ρ (DSub.comp τ (DSub.single r')))
            ((Tm.coeId (A.dsubst (DSub.lift τ)) (a0.dsubst (DSub.lift τ)) (a1.dsubst (DSub.lift τ))
              (r.subst τ) (r'.subst τ) (b.dsubst τ)).dsubst ρ)
            ((b.dsubst τ).dsubst ρ) := by
          simpa only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst_comp, DSub.comp_id, DSub.comp_assoc] using hReflB
        exact hReflB'.trans (h0.sym.trans (hCoeU.res hAv ρ).sym))
    rw [hSubEq] at hFh
    exact (hFh.trans hCoeU).sym
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    exact ⟨(comIdReduct A a0 a1 r r' φ u b).dsubst τ,
      by rw [comIdReduct_dsubst]; exact .single (.com_id _ _ _ _ _ _ _ _ hrrτ hf),
      hw.res hAv τ⟩

/-- `com (i. Quot A R) r r' φ u b ~ comQuotReduct A R r r' φ u b` unconditionally. -/
theorem semTyAt_com_quot_eq {S : Sig} {l d : Nat} {A : Ty (d + 1) 0} {R : Ty (d + 1) 2}
    {RA : CubPer (d + 1)} {RR : RelPer (d + 1)}
    (hA : SemTyAt S l A A RA)
    (hR : ∀ {m : Nat} (ψ : DSub m (d + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      SemTyAt S l ((R.dsubst ψ).tsubst2 a01 a11) ((R.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) 0) (b : Tm d 0)
    (hu : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      QuotRel S RA RR (DSub.lift τ) (u.dsubst (DSub.lift τ)) (u.dsubst (DSub.lift τ)))
    (hb : QuotRel S RA RR (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      QuotRel S RA RR (DSub.comp τ (DSub.single r)) ((u.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    QuotRel S RA RR (DSub.single r') (.com (.quot A R) r r' φ u b) (comQuotReduct A R r r' φ u b) := by
  have hAv := semTyAt_valid hA
  have hRv : ∀ {m : Nat} {ψ : DSub m (d + 1)} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hR _ ha0 ha1)
  have hQv : PerValid S (QuotPer S RA RR) := perValid_quot hAv hRv
  have hKA : KanTy S l A A RA := semTyAt_kanTy l hA
  have hKR : ∀ {m : Nat} (ψ : DSub m (d + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      KanTy S l ((R.dsubst ψ).tsubst2 a01 a11) ((R.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11) :=
    fun {_} ψ {_ _ _ _} ha0 ha1 => semTyAt_kanTy l (hR ψ ha0 ha1)
  have hw : QuotRel S RA RR (DSub.single r') (comQuotReduct A R r r' φ u b) (comQuotReduct A R r r' φ u b) := by
    have h0 := comQuotReduct_ok hA hKA hR hKR (σ := DSub.id)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hA)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hA)
      (fun {_} ψ {_ _ _ _} ha0 ha1 => by simpa only [DSub.comp_id] using hR ψ (by rwa [DSub.comp_id] at ha0) (by rwa [DSub.comp_id] at ha1))
      (fun {_} ψ {_ _ _ _} ha0 ha1 => by simpa only [DSub.comp_id] using hR ψ (by rwa [DSub.comp_id] at ha0) (by rwa [DSub.comp_id] at ha1))
      r r' φ φ u u b b (fun _ => Iff.rfl)
      (fun τ hτ => by rw [DSub.comp_id]; exact hu τ hτ)
      (by rw [DSub.comp_id]; exact hb)
      (fun τ hτ => by rw [DSub.comp_id]; exact hbd τ hτ)
    simpa only [DSub.comp_id] using h0
  refine com_eq_reduct hQv hw ?_ ?_ ?_
  · intro m τ hrrτ
    rw [comQuotReduct_dsubst]
    have hEqSub : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrrτ]
    have hRefl := coeQuot_refl_res hAv hRv (σ := DSub.id) τ (A := A) (R := R) hrrτ
      (by rw [DSub.comp_id, ← hEqSub]; exact hb.res hAv hRv τ)
    rw [DSub.comp_id] at hRefl
    have hFh := fhcom_quot_refl_eq hAv hRv
      (A := (A.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (R := (R.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (φ := φ.dsubst τ)
      (t := .coeQuot ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((R.dsubst (DSub.lift τ)).dsubst DSub.wk1)
        (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ)))
      hrrτ hRefl.refl_left
    exact (hFh.trans hRefl).sym
  · intro m τ hτ
    rw [comQuotReduct_dsubst]
    have hSubEq :
        ((Tm.coeQuot ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((R.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) =
        .coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ))
          (r'.subst τ) (r'.subst τ) ((u.dsubst1 r').dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, dsub_lift_single_comp_wk1,
        Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift, Dim.subst_comp,
        dsub_single_comp_shift_comp, dsub_single_comp_lift]
    have hur' : QuotRel S RA RR (DSub.comp τ (DSub.single r'))
        ((u.dsubst1 r').dsubst τ) ((u.dsubst1 r').dsubst τ) := by
      have h0 := (hu τ hτ).res hAv hRv (DSub.single (r'.subst τ))
      have hEq1 : (u.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (u.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      rw [hEq1, dsub_single_comp_lift] at h0
      exact h0
    have hCoeU : QuotRel S RA RR (DSub.comp τ (DSub.single r'))
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ))
          (r'.subst τ) (r'.subst τ) ((u.dsubst1 r').dsubst τ))
        ((u.dsubst1 r').dsubst τ) := by
      have h0 := coeQuot_refl_eq hAv hRv (σ := DSub.lift τ)
        (A := A.dsubst (DSub.lift τ)) (R := R.dsubst (DSub.lift τ)) rfl
        (by rw [dsub_single_comp_lift]; exact hur')
      rwa [dsub_single_comp_lift] at h0
    have hFh := fhcom_quot_face_eq hAv hRv
      (A := (A.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (R := (R.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
      (t := .coeQuot ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((R.dsubst (DSub.lift τ)).dsubst DSub.wk1)
        (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ)))
      (a := .coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ))
        (r.subst τ) (r'.subst τ) (b.dsubst τ))
      ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
      (by rw [hSubEq]; exact hCoeU.refl_left)
      (fun {p} ρ hrrρ => by
        rw [hSubEq]
        have hsatρ := cofSat_mono ρ τ φ hτ
        have h0 := hbd (DSub.comp ρ τ) hsatρ
        have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
          simpa only [Dim.subst_comp] using hrrρ
        have hEqS : DSub.comp (DSub.comp ρ τ) (DSub.single r) =
            DSub.comp ρ (DSub.comp τ (DSub.single r')) := by
          rw [dsub_comp_single, hrr', ← dsub_comp_single, ← DSub.comp_assoc]
        have hEqT : (u.dsubst1 r).dsubst (DSub.comp ρ τ) = ((u.dsubst1 r').dsubst τ).dsubst ρ := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]
          rw [dsub_comp_single, hrr', ← dsub_comp_single, DSub.comp_assoc]
        rw [hEqS, hEqT, ← Tm.dsubst_comp] at h0
        have hReflB := coeQuot_refl_res hAv hRv (σ := DSub.id) (DSub.comp ρ τ) (A := A) (R := R)
          (by simpa only [Dim.subst_comp] using hrrρ)
          (by simpa only [DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h0.refl_right)
        have hReflB' : QuotRel S RA RR (DSub.comp ρ (DSub.comp τ (DSub.single r')))
            ((Tm.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ))
              (r.subst τ) (r'.subst τ) (b.dsubst τ)).dsubst ρ)
            ((b.dsubst τ).dsubst ρ) := by
          simpa only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst_comp, DSub.comp_id, DSub.comp_assoc] using hReflB
        exact hReflB'.trans (h0.sym.trans (hCoeU.res hAv hRv ρ).sym))
    rw [hSubEq] at hFh
    exact (hFh.trans hCoeU).sym
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    exact ⟨(comQuotReduct A R r r' φ u b).dsubst τ,
      by rw [comQuotReduct_dsubst]; exact .single (.com_quot _ _ _ _ _ _ _ hrrτ hf),
      hw.res hAv hRv τ⟩

/-- `com (i. Pushout A B C f g) r r' φ u b ~ comPushoutReduct A B C f g r r' φ u b` unconditionally. -/
theorem semTyAt_com_pushout_eq {S : Sig} {l d : Nat} {A B C : Ty (d + 1) 0} {f g : Tm (d + 1) 0}
    {RA RB RC : CubPer (d + 1)}
    (hA : SemTyAt S l A A RA) (hB : SemTyAt S l B B RB) (hC : SemTyAt S l C C RC)
    (hf : (ArrowPer RC RA).rel DSub.id f f) (hg : (ArrowPer RC RB).rel DSub.id g g)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) 0) (b : Tm d 0)
    (hu : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      PushoutRel S RA RB RC f g (DSub.lift τ) (u.dsubst (DSub.lift τ)) (u.dsubst (DSub.lift τ)))
    (hb : PushoutRel S RA RB RC f g (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      PushoutRel S RA RB RC f g (DSub.comp τ (DSub.single r)) ((u.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    PushoutRel S RA RB RC f g (DSub.single r') (.com (.pushout A B C f g) r r' φ u b)
      (comPushoutReduct A B C f g r r' φ u b) := by
  have hAv := semTyAt_valid hA
  have hBv := semTyAt_valid hB
  have hCv := semTyAt_valid hC
  have hPv := perValid_pushout hAv hBv hCv (f := f) (g := g)
  have hKA : KanTy S l A A RA := semTyAt_kanTy l hA
  have hKB : KanTy S l B B RB := semTyAt_kanTy l hB
  have hKC : KanTy S l C C RC := semTyAt_kanTy l hC
  have hw : PushoutRel S RA RB RC f g (DSub.single r')
      (comPushoutReduct A B C f g r r' φ u b) (comPushoutReduct A B C f g r r' φ u b) := by
    have h0 := comPushoutReduct_ok hA hKA hB hKB hC hKC (σ := DSub.id)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hA)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hA)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hB)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hB)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hC)
      (by simpa only [Ty.dsubst_id, CubPer.res_id] using hC)
      (f := f) (g := g)
      (by intro _ τ a1 a2 ha; simpa only [Tm.dsubst_id] using hf τ a1 a2 ha)
      (by intro _ τ a1 a2 ha; simpa only [Tm.dsubst_id] using hf τ a1 a2 ha)
      (by intro _ τ a1 a2 ha; simpa only [Tm.dsubst_id] using hg τ a1 a2 ha)
      (by intro _ τ a1 a2 ha; simpa only [Tm.dsubst_id] using hg τ a1 a2 ha)
      r r' φ φ u u b b (fun _ => Iff.rfl)
      (fun τ hτ => by rw [DSub.comp_id]; exact hu τ hτ)
      (by rw [DSub.comp_id]; exact hb)
      (fun τ hτ => by rw [DSub.comp_id]; exact hbd τ hτ)
    simpa only [DSub.comp_id] using h0
  refine com_eq_reduct hPv hw ?_ ?_ ?_
  · intro m τ hrrτ
    rw [comPushoutReduct_dsubst]
    have hEqSub : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrrτ]
    have hRefl := coePushout_refl_res hAv hBv hCv (σ := DSub.id) τ
      (A := A) (B := B) (C := C) (f0 := f) (g0 := g) hrrτ
      (by rw [DSub.comp_id, ← hEqSub]; exact hb.res hAv hBv hCv τ)
    rw [DSub.comp_id] at hRefl
    have hFh := fhcom_pushout_refl_eq hAv hBv hCv
      (A := (A.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (B := (B.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (C := (C.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (f0 := (f.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (g0 := (g.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (φ := φ.dsubst τ)
      (t := .coePushout ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1)
        ((B.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((C.dsubst (DSub.lift τ)).dsubst DSub.wk1)
        ((f.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((g.dsubst (DSub.lift τ)).dsubst DSub.wk1)
        (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ)))
      hrrτ hRefl.refl_left
    exact (hFh.trans hRefl).sym
  · intro m τ hτ
    rw [comPushoutReduct_dsubst]
    have hSubEq :
        ((Tm.coePushout ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          ((B.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((C.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          ((f.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((g.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) =
        .coePushout (A.dsubst (DSub.lift τ)) (B.dsubst (DSub.lift τ)) (C.dsubst (DSub.lift τ))
          (f.dsubst (DSub.lift τ)) (g.dsubst (DSub.lift τ))
          (r'.subst τ) (r'.subst τ) ((u.dsubst1 r').dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
        dsub_lift_single_comp_wk1, Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift,
        Dim.subst_comp, dsub_single_comp_shift_comp, dsub_single_comp_lift]
    have hur' : PushoutRel S RA RB RC f g (DSub.comp τ (DSub.single r'))
        ((u.dsubst1 r').dsubst τ) ((u.dsubst1 r').dsubst τ) := by
      have h0 := (hu τ hτ).res hAv hBv hCv (DSub.single (r'.subst τ))
      have hEq1 : (u.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (u.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      rw [hEq1, dsub_single_comp_lift] at h0
      exact h0
    have hCoeU : PushoutRel S RA RB RC f g (DSub.comp τ (DSub.single r'))
        (.coePushout (A.dsubst (DSub.lift τ)) (B.dsubst (DSub.lift τ)) (C.dsubst (DSub.lift τ))
          (f.dsubst (DSub.lift τ)) (g.dsubst (DSub.lift τ))
          (r'.subst τ) (r'.subst τ) ((u.dsubst1 r').dsubst τ))
        ((u.dsubst1 r').dsubst τ) := by
      have h0 := coePushout_refl_eq hAv hBv hCv (σ := DSub.lift τ)
        (A := A.dsubst (DSub.lift τ)) (B := B.dsubst (DSub.lift τ)) (C := C.dsubst (DSub.lift τ))
        (f0 := f.dsubst (DSub.lift τ)) (g0 := g.dsubst (DSub.lift τ)) rfl
        (by rw [dsub_single_comp_lift]; exact hur')
      rwa [dsub_single_comp_lift] at h0
    have hFh := fhcom_pushout_face_eq hAv hBv hCv
      (A := (A.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (B := (B.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (C := (C.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (f0 := (f.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (g0 := (g.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
      (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
      (t := .coePushout ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1)
        ((B.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((C.dsubst (DSub.lift τ)).dsubst DSub.wk1)
        ((f.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((g.dsubst (DSub.lift τ)).dsubst DSub.wk1)
        (.var 0) (r'.subst τ).dshift (u.dsubst (DSub.lift τ)))
      (a := .coePushout (A.dsubst (DSub.lift τ)) (B.dsubst (DSub.lift τ)) (C.dsubst (DSub.lift τ))
        (f.dsubst (DSub.lift τ)) (g.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (b.dsubst τ))
      ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
      (by rw [hSubEq]; exact hCoeU.refl_left)
      (fun {p} ρ hrrρ => by
        rw [hSubEq]
        have hsatρ := cofSat_mono ρ τ φ hτ
        have h0 := hbd (DSub.comp ρ τ) hsatρ
        have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
          simpa only [Dim.subst_comp] using hrrρ
        have hEqS : DSub.comp (DSub.comp ρ τ) (DSub.single r) =
            DSub.comp ρ (DSub.comp τ (DSub.single r')) := by
          rw [dsub_comp_single, hrr', ← dsub_comp_single, ← DSub.comp_assoc]
        have hEqT : (u.dsubst1 r).dsubst (DSub.comp ρ τ) = ((u.dsubst1 r').dsubst τ).dsubst ρ := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]
          rw [dsub_comp_single, hrr', ← dsub_comp_single, DSub.comp_assoc]
        rw [hEqS, hEqT, ← Tm.dsubst_comp] at h0
        have hReflB := coePushout_refl_res hAv hBv hCv (σ := DSub.id) (DSub.comp ρ τ)
          (A := A) (B := B) (C := C) (f0 := f) (g0 := g)
          (by simpa only [Dim.subst_comp] using hrrρ)
          (by simpa only [DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h0.refl_right)
        have hReflB' : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp τ (DSub.single r')))
            ((Tm.coePushout (A.dsubst (DSub.lift τ)) (B.dsubst (DSub.lift τ)) (C.dsubst (DSub.lift τ))
              (f.dsubst (DSub.lift τ)) (g.dsubst (DSub.lift τ))
              (r.subst τ) (r'.subst τ) (b.dsubst τ)).dsubst ρ)
            ((b.dsubst τ).dsubst ρ) := by
          simpa only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst_comp, DSub.comp_id, DSub.comp_assoc] using hReflB
        exact hReflB'.trans (h0.sym.trans (hCoeU.res hAv hBv hCv ρ).sym))
    rw [hSubEq] at hFh
    exact (hFh.trans hCoeU).sym
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    exact ⟨(comPushoutReduct A B C f g r r' φ u b).dsubst τ,
      by rw [comPushoutReduct_dsubst]; exact .single (.com_pushout _ _ _ _ _ _ _ _ _ _ hrrτ hf),
      hw.res hAv hBv hCv τ⟩

end Feijoa.Model
