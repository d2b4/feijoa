/-
Feijoa.Model.Interp.QuotRec
============================
Semantic soundness for the Set Quotient (`Quot A R`, Fragment `F6a`) dependent
eliminator (`quotRec`): congruence (`tmEqOk_quotRec_cong`) and all four
computation rules (`quotIn`, `quotEq`, `quotTrunc`, `fhcom`).
-/

import Feijoa.Model.Interp.QuotTy

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Substitution, Semantic Restriction & Step Helpers for `quotRec` -/

private theorem quotRec_dshift_dsubst_lift {m k d n : Nat}
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n)
    (ρ : DSub k d) (σ : TSub k 0 n) (τ : DSub m k) (t : Tm (k + 1) 0) :
    (Tm.quotRec ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift
      ((f.dsubst ρ).tsubst (TSub.lift σ)).dshift
      ((eq.dsubst ρ).tsubst σ).dshift ((tr.dsubst ρ).tsubst σ).dshift t).dsubst (DSub.lift τ) =
    Tm.quotRec ((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)))
      ((f.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)))
      ((eq.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.dsubst (DSub.comp DSub.shift τ) σ))
      ((tr.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.dsubst (DSub.comp DSub.shift τ) σ))
      (t.dsubst (DSub.lift τ)) := by
  simp only [Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, tsub_dsubst_comp_q, DSub.shift_lift,
    TSub.dsubst_lift, DSub.comp_assoc]

private theorem quotRec_dshift_dsubst1 {k : Nat}
    (C : Ty k 1) (f : Tm k 1) (eq tr : Tm k 0) (t : Tm (k + 1) 0) (r : Dim k) :
    (Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t).dsubst1 r =
    Tm.quotRec C f eq tr (t.dsubst1 r) := by
  simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
    DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id]

private theorem quotRec_dsubst_eval {m k d n : Nat}
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n)
    (ρ : DSub k d) (σ : TSub k 0 n) (τ : DSub m k) (u : Tm k 0) :
    (Tm.quotRec ((C.dsubst ρ).tsubst (TSub.lift σ)) ((f.dsubst ρ).tsubst (TSub.lift σ))
      ((eq.dsubst ρ).tsubst σ) ((tr.dsubst ρ).tsubst σ) u).dsubst τ =
    Tm.quotRec ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ)))
      ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ)))
      ((eq.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ))
      ((tr.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ))
      (u.dsubst τ) := by
  simp only [Tm.dsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
    Ty.dsubst_comp, Tm.dsubst_comp, TSub.dsubst_lift]

private theorem dsub_comp_single_ext_q {m k : Nat} (τ : DSub m k) {r r' s s' : Dim k}
    (hr : r.subst τ = r'.subst τ) (hs : s.subst τ = s'.subst τ) :
    DSub.comp τ (dsubExt (DSub.single r) s) = DSub.comp τ (dsubExt (DSub.single r') s') := by
  funext x; refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun _ => rfl) y) x
  · exact hs
  · simp only [DSub.comp, dsubExt, DSub.single, DSub.lift, Fin.cases_succ, Fin.cases_zero,
      Dim.subst_comp, DSub.single_shift, Dim.subst_id]
    exact hr

private theorem dsub_single_comp_lift_single_q {k : Nat} (r s : Dim k) :
    DSub.comp (DSub.single s) (DSub.lift (DSub.single r)) = dsubExt (DSub.single r) s := by
  funext x; refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun z => ?_) y) x
  · simp only [DSub.comp, DSub.single, DSub.lift, dsubExt, Fin.cases_zero, Dim.subst_var]
  · simp only [DSub.comp, DSub.single, DSub.lift, dsubExt, Fin.cases_succ, Fin.cases_zero,
      Dim.subst_comp, DSub.single_shift, Dim.subst_id]
  · simp only [DSub.comp, DSub.single, DSub.lift, dsubExt, Fin.cases_succ,
      Dim.subst_var]

private def QuotRelSem (S : Sig) (lQ : Nat) {dA d n k : Nat}
    (RA : CubPer dA) (RR : RelPer dA) (ψ : DSub k dA)
    (R : Ty d (n + 2)) (ρ : DSub k d) (σ1 σ2 : TSub k 0 n) : Prop :=
  ∀ {m : Nat} (χ : DSub m k) {a01 a02 a11 a12 : Tm m 0},
    (RA.res ψ).rel χ a01 a02 → (RA.res ψ).rel χ a11 a12 →
    SemTyAt S lQ
      ((((R.dsubst ρ).tsubst (TSub.lift2 σ1)).dsubst χ).tsubst2 a01 a11)
      ((((R.dsubst ρ).tsubst (TSub.lift2 σ2)).dsubst χ).tsubst2 a02 a12)
      ((RR.res ψ).at χ a01 a11)

private theorem relPer_res_at_eq {d k m : Nat} (RR : RelPer d) (τ : DSub m k) (ψ : DSub k d)
    {p : Nat} (χ : DSub p m) (a0 a1 : Tm p 0) :
    (RR.res (DSub.comp τ ψ)).at χ a0 a1 = (RR.res ψ).at (DSub.comp χ τ) a0 a1 := by
  ext q ρ t1 t2
  simp only [RelPer.at, RelPer.res, DSub.comp_assoc]

private theorem quotRelSem_res {S : Sig} {lQ dA d n k p : Nat}
    {RA : CubPer dA} {RR : RelPer dA} {ψ : DSub k dA}
    {R : Ty d (n + 2)} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n}
    (hRR : QuotRelSem S lQ RA RR ψ R ρ σ1 σ2) (τ : DSub p k) :
    QuotRelSem S lQ RA RR (DSub.comp τ ψ) R (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ2) := by
  intro m χ a01 a02 a11 a12 ha0 ha1
  have h0 := hRR (DSub.comp χ τ)
    (by rw [CubPer.res_rel] at ha0 ⊢; rw [← DSub.comp_assoc]; exact ha0)
    (by rw [CubPer.res_rel] at ha1 ⊢; rw [← DSub.comp_assoc]; exact ha1)
  rw [relPer_res_at_eq]
  simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift2, DSub.comp_assoc,
    tsub_dsubst_comp_q] using h0

private theorem quotRelSem_refl_left {S : Sig} {lQ dA d n k : Nat}
    {RA : CubPer dA} {RR : RelPer dA} {ψ : DSub k dA}
    {R : Ty d (n + 2)} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n}
    (hAv : PerValid S RA) (hRR : QuotRelSem S lQ RA RR ψ R ρ σ1 σ2) :
    QuotRelSem S lQ RA RR ψ R ρ σ1 σ1 := by
  intro m χ a01 a02 a11 a12 ha0 ha1
  have hAvψ := hAv.res_valid ψ
  have h1 := hRR χ ha0 ha1
  have h2 := hRR χ (hAvψ.refl_right ha0) (hAvψ.refl_right ha1)
  have hEq : (RR.res ψ).at χ a01 a11 = (RR.res ψ).at χ a02 a12 :=
    semTyAt_unique_right h1 h2
  have h2' : SemTyAt S lQ
      ((((R.dsubst ρ).tsubst (TSub.lift2 σ1)).dsubst χ).tsubst2 a02 a12)
      ((((R.dsubst ρ).tsubst (TSub.lift2 σ2)).dsubst χ).tsubst2 a02 a12)
      ((RR.res ψ).at χ a01 a11) := hEq ▸ h2
  exact semTyAt_trans h1 (semTyAt_sym h2')

private theorem quotRelSem_refl_right {S : Sig} {lQ dA d n k : Nat}
    {RA : CubPer dA} {RR : RelPer dA} {ψ : DSub k dA}
    {R : Ty d (n + 2)} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n}
    (hAv : PerValid S RA) (hRR : QuotRelSem S lQ RA RR ψ R ρ σ1 σ2) :
    QuotRelSem S lQ RA RR ψ R ρ σ2 σ2 := by
  intro m χ a01 a02 a11 a12 ha0 ha1
  have hAvψ := hAv.res_valid ψ
  have h1 := hRR χ (hAvψ.refl_left ha0) (hAvψ.refl_left ha1)
  have h2 := hRR χ ha0 ha1
  exact semTyAt_trans (semTyAt_sym h1) h2

private theorem quotRelSem_sym {S : Sig} {lQ dA d n k : Nat}
    {RA : CubPer dA} {RR : RelPer dA} {ψ : DSub k dA}
    {R : Ty d (n + 2)} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n}
    (hAv : PerValid S RA) (hRR : QuotRelSem S lQ RA RR ψ R ρ σ1 σ2) :
    QuotRelSem S lQ RA RR ψ R ρ σ2 σ1 := by
  intro m χ a01 a02 a11 a12 ha0 ha1
  have hAvψ := hAv.res_valid ψ
  have h1 := hRR χ ha0 ha1
  have h2 := hRR χ (hAvψ.refl_right ha0) (hAvψ.refl_right ha1)
  have hEq : (RR.res ψ).at χ a01 a11 = (RR.res ψ).at χ a02 a12 :=
    semTyAt_unique_right h1 h2
  have h3 := hRR χ (hAvψ.sym ha0) (hAvψ.sym ha1)
  exact hEq ▸ semTyAt_sym h3

private theorem quotRec_fhcom_step_left {S : Sig} {k l : Nat}
    {A0 : Ty k 0} {R0 : Ty k 2} {C : Ty k 1} {f : Tm k 1} {eq tr : Tm k 0}
    {r r' : Dim k} {φ : Cof k} {t : Tm (k + 1) 0} {a rhs : Tm k 0}
    {RC_line : CubPer (k + 1)}
    (hC_line : SemTyAt S l (C.dshift.tsubst1 (fhcomFill (.quot A0 R0) r φ t a))
      (C.dshift.tsubst1 (fhcomFill (.quot A0 R0) r φ t a)) RC_line)
    (hRed : RC_line.rel (DSub.single r') (quotRecFhcomReduct A0 R0 C f eq tr r r' φ t a) rhs)
    (hCap : RC_line.rel (DSub.single r) (.quotRec C f eq tr a) (.quotRec C f eq tr a))
    (hTube : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RC_line.rel (DSub.lift τ)
        ((Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t).dsubst (DSub.lift τ))
        ((Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t).dsubst (DSub.lift τ)))
    (hCompat : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RC_line.rel (DSub.comp τ (DSub.single r))
        (((Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t).dsubst1 r).dsubst τ)
        ((Tm.quotRec C f eq tr a).dsubst τ)) :
    RC_line.rel (DSub.single r') (.quotRec C f eq tr (.fhcom (.quot A0 R0) r r' φ t a)) rhs := by
  have hRv := semTyAt_valid hC_line
  refine hRv.coh_exp_left hRed fun {m} τ => ?_
  by_cases hrrτ : r.subst τ = r'.subst τ
  · refine ⟨(Tm.quotRec C f eq tr a).dsubst τ,
      steps_quotRec (Steps.single (.fhcom_quot_refl _ _ _ _ _ _ _ hrrτ)), ?_⟩
    have hSub : DSub.comp τ (DSub.single r') = DSub.comp τ (DSub.single r) :=
      (dsub_comp_single_eq_q τ hrrτ).symm
    have hCapτ : RC_line.rel (DSub.comp τ (DSub.single r'))
        ((Tm.quotRec C f eq tr a).dsubst τ) ((Tm.quotRec C f eq tr a).dsubst τ) := by
      rw [hSub]; exact hRv.res τ hCap
    have hComRefl := com_refl_eq hRv
      (A := (C.dshift.tsubst1 (fhcomFill (.quot A0 R0) r φ t a)).dsubst (DSub.lift τ))
      (φ := φ.dsubst τ)
      (t := (Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t).dsubst (DSub.lift τ))
      (ψ := DSub.comp τ (DSub.single r')) hrrτ hCapτ
    simpa only [quotRecFhcomReduct_dsubst, quotRecFhcomReduct, Tm.dsubst, Ty.dsubst,
      Ty.tsubst1_dsubst, Ty.dshift_dsubst, fhcomFill_dsubst, Tm.dshift_dsubst] using hRv.sym hComRefl
  · by_cases hφτ : CofSat τ φ
    · have hTubeEq :
          ((Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ) =
          .quotRec (C.dsubst τ) (f.dsubst τ) (eq.dsubst τ) (tr.dsubst τ) ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) := by
        have hSub1 : DSub.comp (DSub.single (r'.subst τ)) (DSub.comp (DSub.lift τ) DSub.shift) = τ := by
          rw [DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp, hSub1]
      refine ⟨((Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ), ?_, ?_⟩
      · rw [hTubeEq]
        exact steps_quotRec (Steps.single (.fhcom_quot_face _ _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_iff τ φ).mpr hφτ)))
      · have hTubeR' : RC_line.rel (DSub.comp τ (DSub.single r'))
            (((Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
            (((Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) := by
          have h0 := hRv.res (DSub.single (r'.subst τ)) (hTube τ hφτ)
          simpa only [Tm.dsubst1, dsub_single_comp_lift] using h0
        have hComFace := com_face_eq hRv
          (A := (C.dshift.tsubst1 (fhcomFill (.quot A0 R0) r φ t a)).dsubst (DSub.lift τ))
          (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
          (t := (Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t).dsubst (DSub.lift τ))
          (b := (Tm.quotRec C f eq tr a).dsubst τ)
          (ψ := DSub.comp τ (DSub.single r'))
          ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
          hTubeR'
          (fun {p} ρ hrrρ => by
            have hsatρ := cofSat_mono ρ τ φ hφτ
            have h0 := hCompat (DSub.comp ρ τ) hsatρ
            have hSub : DSub.comp ρ (DSub.comp τ (DSub.single r')) =
                DSub.comp (DSub.comp ρ τ) (DSub.single r) := by
              rw [DSub.comp_assoc]
              exact (dsub_comp_single_eq_q (DSub.comp ρ τ) (by simpa only [Dim.subst_comp] using hrrρ)).symm
            have hR : (((Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)).dsubst ρ =
                (((Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t).dsubst1 r).dsubst (DSub.comp ρ τ)) := by
              rw [Tm.dsubst1_dsubst, ← hrrρ, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp, ← Tm.dsubst1_dsubst]
            rw [hSub, Tm.dsubst_comp, hR]
            exact hRv.sym h0)
        simpa only [quotRecFhcomReduct_dsubst, quotRecFhcomReduct, Tm.dsubst, Ty.dsubst,
          Ty.tsubst1_dsubst, Ty.dshift_dsubst, fhcomFill_dsubst, Tm.dshift_dsubst] using hRv.sym hComFace
    · refine ⟨(quotRecFhcomReduct A0 R0 C f eq tr r r' φ t a).dsubst τ, ?_,
        hRv.res τ (hRv.refl_left hRed)⟩
      rw [quotRecFhcomReduct_dsubst]
      exact Steps.single (.quotRec_fhcom _ _ _ _ _ _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_false_iff τ φ).mpr hφτ))

/-! ## 2. Inductive Semantic Soundness of `quotRec` over `QuotRel` -/

set_option maxHeartbeats 3200000 in
private theorem quotRec_ind_ok {S : Sig} {dA lQ m : Nat} {RA : CubPer dA} {RR : RelPer dA}
    {ψ : DSub m dA} {u1 u2 : Tm m 0}
    (hAv : PerValid S RA) (hRv : RelPerValid S RA RR)
    (hu : QuotRel S RA RR ψ u1 u2) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
      {C1 C2 : Ty d (n + 1)} {f1 f2 : Tm d (n + 1)} {eq1 eq2 tr1 tr2 : Tm d n},
      TyOk S Φ Γ A →
      TyOk S Φ (.snoc (.snoc Γ A) A.tshift) R →
      TyEqOk S Φ (.snoc Γ (.quot A R)) C1 C2 →
      TmEqOk S Φ (.snoc Γ A) f1 f2 (C1.tsubst TSub.quotInSub) →
      TmEqOk S Φ Γ eq1 eq2 (quotEqTy A R C1 f1) →
      TmEqOk S Φ Γ tr1 tr2 (quotSetTy A R C1) →
      ∀ (ρ : DSub m d) (σ1 σ2 : TSub m 0 n),
        FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
        SemTyAt S lQ ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) (RA.res ψ) →
        QuotRelSem S lQ RA RR ψ R ρ σ1 σ2 →
        ∀ {lR : Nat} {RC : CubPer m},
          SemTyAt S lR (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1)
                       (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 u2) RC →
          RC.rel DSub.id
            (.quotRec ((C1.dsubst ρ).tsubst (TSub.lift σ1)) ((f1.dsubst ρ).tsubst (TSub.lift σ1))
              ((eq1.dsubst ρ).tsubst σ1) ((tr1.dsubst ρ).tsubst σ1) u1)
            (.quotRec ((C2.dsubst ρ).tsubst (TSub.lift σ2)) ((f2.dsubst ρ).tsubst (TSub.lift σ2))
              ((eq2.dsubst ρ).tsubst σ2) ((tr2.dsubst ρ).tsubst σ2) u2) := by
  refine QuotRel.ind
    (fun {k} ψ u1 u2 =>
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {C1 C2 : Ty d (n + 1)} {f1 f2 : Tm d (n + 1)} {eq1 eq2 tr1 tr2 : Tm d n},
        TyOk S Φ Γ A →
        TyOk S Φ (.snoc (.snoc Γ A) A.tshift) R →
        TyEqOk S Φ (.snoc Γ (.quot A R)) C1 C2 →
        TmEqOk S Φ (.snoc Γ A) f1 f2 (C1.tsubst TSub.quotInSub) →
        TmEqOk S Φ Γ eq1 eq2 (quotEqTy A R C1 f1) →
        TmEqOk S Φ Γ tr1 tr2 (quotSetTy A R C1) →
        ∀ (ρ : DSub k d) (σ1 σ2 : TSub k 0 n),
          FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
          SemTyAt S lQ ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) (RA.res ψ) →
          QuotRelSem S lQ RA RR ψ R ρ σ1 σ2 →
          ∀ {lR : Nat} {RC : CubPer k},
            SemTyAt S lR (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1)
                         (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 u2) RC →
            RC.rel DSub.id
              (.quotRec ((C1.dsubst ρ).tsubst (TSub.lift σ1)) ((f1.dsubst ρ).tsubst (TSub.lift σ1))
                ((eq1.dsubst ρ).tsubst σ1) ((tr1.dsubst ρ).tsubst σ1) u1)
              (.quotRec ((C2.dsubst ρ).tsubst (TSub.lift σ2)) ((f2.dsubst ρ).tsubst (TSub.lift σ2))
                ((eq2.dsubst ρ).tsubst σ2) ((tr2.dsubst ρ).tsubst σ2) u2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu
  · -- 1. quotIn
    intro k ψ a1 a2 ha d n Φ Γ A R C1 C2 f1 f2 eq1 eq2 tr1 tr2 _ _ hC hf _ _ ρ σ1 σ2 hΦ hΓ hRA hRR lR RC hRC
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left hC
    have hRQ : SemTyAt S lQ (((Ty.quot A R).dsubst ρ).tsubst σ1) (((Ty.quot A R).dsubst ρ).tsubst σ2)
        ((QuotPer S RA RR).res ψ) := by rw [quotPer_res]; exact semTyAt_quot hRA hRR
    have hIn : ((QuotPer S RA RR).res ψ).rel DSub.id (.quotIn a1) (.quotIn a2) := by
      rw [CubPer.res_rel, DSub.id_comp]; exact .quotIn ha
    obtain ⟨R1, hR1⟩ := hC1 hΦ (ctxRel_snoc_ext hΓ hRQ hIn)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEq : R1 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hR1)
      (semTyAt_mono (Nat.le_max_right lC1 lR) hRC)
    subst R1
    have hRf : SemTyAt S lC1
        (((C1.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons a1 σ1))
        (((C1.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons a2 σ2)) RC := by
      rw [ty_eval_quotInSub, ty_eval_quotInSub]; exact hR1
    have hf12 := hf hΦ (ctxRel_snoc_ext hΓ hRA (by simpa only [CubPer.res_rel, DSub.id_comp] using ha)) hRf
    rw [tm_tsubst_cons, tm_tsubst_cons] at hf12
    exact (semTyAt_valid hRC).coh_exp_step_both hf12
      (fun τ => by simp only [Tm.dsubst, Tm.tsubst1_dsubst]; exact Steps.single (.quotRec_quotIn _ _ _ _ _))
      (fun τ => by simp only [Tm.dsubst, Tm.tsubst1_dsubst]; exact Steps.single (.quotRec_quotIn _ _ _ _ _))
  · -- 2. quotEq
    intro k ψ a01 a02 a11 a12 rel1 rel2 i ha0 ha1 hrel d n Φ Γ A R C1 C2 f1 f2 eq1 eq2 tr1 tr2
      hA hR hC hf heq _ ρ σ1 σ2 hΦ hΓ hRA hRR lR RC hRC
    have hRCv := semTyAt_valid hRC
    let C1' : Ty k 1 := (C1.dsubst ρ).tsubst (TSub.lift σ1)
    let C2' : Ty k 1 := (C2.dsubst ρ).tsubst (TSub.lift σ2)
    let f1' : Tm k 1 := (f1.dsubst ρ).tsubst (TSub.lift σ1)
    let f2' : Tm k 1 := (f2.dsubst ρ).tsubst (TSub.lift σ2)
    let eq1' : Tm k 0 := (eq1.dsubst ρ).tsubst σ1
    let eq2' : Tm k 0 := (eq2.dsubst ρ).tsubst σ2
    obtain ⟨lC, hC'⟩ := hC
    obtain ⟨lC1, hC1'⟩ := tyEqOk_refl_left ⟨lC, hC'⟩
    have hRQ : SemTyAt S lQ (((Ty.quot A R).dsubst ρ).tsubst σ1) (((Ty.quot A R).dsubst ρ).tsubst σ2)
        ((QuotPer S RA RR).res ψ) := by rw [quotPer_res]; exact semTyAt_quot hRA hRR
    -- R_line along `quotEq a0.dshift a1.dshift rel.dshift (.var 0)`
    have hΦsh := faceSat_mono DSub.shift hΦ
    have hΓsh := ctxRel_res DSub.shift hΓ
    have hRAsh : SemTyAt S lQ ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
        ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
        (RA.res (DSub.comp DSub.shift ψ)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst DSub.shift hRA
    have hRRsh : QuotRelSem S lQ RA RR (DSub.comp DSub.shift ψ) R (DSub.comp DSub.shift ρ)
        (TSub.dsubst DSub.shift σ1) (TSub.dsubst DSub.shift σ2) := quotRelSem_res hRR DSub.shift
    have hRQsh : SemTyAt S lQ
        (((Ty.quot A R).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
        (((Ty.quot A R).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
        ((QuotPer S RA RR).res (DSub.comp DSub.shift ψ)) := by
      rw [quotPer_res]; exact semTyAt_quot hRAsh hRRsh
    have hEqSh : ((QuotPer S RA RR).res (DSub.comp DSub.shift ψ)).rel DSub.id
        (.quotEq a01.dshift a11.dshift rel1.dshift (.var 0))
        (.quotEq a02.dshift a12.dshift rel2.dshift (.var 0)) := by
      rw [CubPer.res_rel, DSub.id_comp]
      have ha0s := hAv.res DSub.shift ha0
      have ha1s := hAv.res DSub.shift ha1
      have hrels : RR.rel (DSub.comp DSub.shift ψ) a01.dshift a11.dshift rel1.dshift rel2.dshift := by
        have h0 := (hRv (hAv.refl_left ha0) (hAv.refl_left ha1)).res DSub.shift
          (by simpa only [RelPer.at, DSub.id_comp, Tm.dsubst_id] using hrel : (RR.at ψ a01 a11).rel DSub.id rel1 rel2)
        simpa only [RelPer.at, Tm.dshift, DSub.comp_id] using h0
      exact quotEq_ok hAv hRv (.var 0) ha0s ha1s hrels
    obtain ⟨R_line, hRL⟩ := hC' hΦsh (ctxRel_snoc_ext hΓsh hRQsh hEqSh)
    have hLineEq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 n) (w : Tm (k + 1) 0),
        (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons w (TSub.dsubst DSub.shift σ)) =
        ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 w := fun C σ w => by
      rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
    rw [hLineEq C1 σ1 _, hLineEq C2 σ2 _] at hRL
    have hRLv := semTyAt_valid hRL
    have hRL_i : R_line.res (DSub.single (.var i)) = RC := by
      have h0 := semTyAt_dsubst (DSub.single (.var i)) hRL
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst, DSub.single, Fin.cases_zero] at h0
      exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
        (semTyAt_mono (Nat.le_max_right lC lR) hRC)
    -- f1[a01] ~ f2[a02] in R_line.res (DSub.single .zero) and f1[a11] ~ f2[a12] in R_line.res (DSub.single .one)
    have hf0 : R_line.rel (DSub.single .zero) (f1'.tsubst1 a01) (f2'.tsubst1 a02) := by
      have h0 := semTyAt_dsubst (DSub.single .zero) hRL
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst, DSub.single, Fin.cases_zero] at h0
      obtain ⟨R0, hR0⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRQ)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact quotEq_zero_eq (a1 := a11) (rel := rel1) hAv hRv (hAv.refl_left ha0)))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
      have hE1 : R0 = R_line.res (DSub.single .zero) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hR0)
          (semTyAt_mono (Nat.le_max_right lC1 lC) h0)
      subst R0
      obtain ⟨R1, hR1⟩ := hC1' hΦ (ctxRel_snoc_ext hΓ hRQ (by rw [CubPer.res_rel, DSub.id_comp]; exact .quotIn ha0))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
      have hE2 : R1 = R_line.res (DSub.single .zero) := semTyAt_unique_left hR1 (semTyAt_refl_right hR0)
      subst R1
      have hRf : SemTyAt S lC1
          (((C1.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons a01 σ1))
          (((C1.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons a02 σ2))
          (R_line.res (DSub.single .zero)) := by
        rw [ty_eval_quotInSub, ty_eval_quotInSub]; exact hR1
      have hRes := hf hΦ (ctxRel_snoc_ext hΓ hRA (by simpa only [CubPer.res_rel, DSub.id_comp] using ha0)) hRf
      rw [tm_tsubst_cons, tm_tsubst_cons, CubPer.res_rel_id] at hRes
      exact hRes
    have hf1 : R_line.rel (DSub.single .one) (f1'.tsubst1 a11) (f2'.tsubst1 a12) := by
      have h0 := semTyAt_dsubst (DSub.single .one) hRL
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst, DSub.single, Fin.cases_zero] at h0
      obtain ⟨R0, hR0⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRQ)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact quotEq_one_eq (a0 := a01) (rel := rel1) hAv hRv (hAv.refl_left ha1)))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
      have hE1 : R0 = R_line.res (DSub.single .one) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hR0)
          (semTyAt_mono (Nat.le_max_right lC1 lC) h0)
      subst R0
      obtain ⟨R1, hR1⟩ := hC1' hΦ (ctxRel_snoc_ext hΓ hRQ (by rw [CubPer.res_rel, DSub.id_comp]; exact .quotIn ha1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
      have hE2 : R1 = R_line.res (DSub.single .one) := semTyAt_unique_left hR1 (semTyAt_refl_right hR0)
      subst R1
      have hRf : SemTyAt S lC1
          (((C1.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons a11 σ1))
          (((C1.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons a12 σ2))
          (R_line.res (DSub.single .one)) := by
        rw [ty_eval_quotInSub, ty_eval_quotInSub]; exact hR1
      have hRes := hf hΦ (ctxRel_snoc_ext hΓ hRA (by simpa only [CubPer.res_rel, DSub.id_comp] using ha1)) hRf
      rw [tm_tsubst_cons, tm_tsubst_cons, CubPer.res_rel_id] at hRes
      exact hRes
    -- Unpack eq1' ~ eq2' via quotEqTy_apply
    obtain ⟨leq, hEqTy⟩ := tyEqOk_quotEqTy hA hR (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hf)
    obtain ⟨Req, hReq⟩ := hEqTy hΦ hΓ
    have heq12 : Req.rel DSub.id eq1' eq2' := heq hΦ hΓ hReq
    rw [quotEqTy_dsubst, quotEqTy_tsubst, quotEqTy_tsubst] at hReq
    have hRrel0 := hRR DSub.id (by simpa only [CubPer.res_rel, DSub.id_comp] using ha0)
      (by simpa only [CubPer.res_rel, DSub.id_comp] using ha1)
    rw [Ty.dsubst_id, Ty.dsubst_id] at hRrel0
    have hrel0 : ((RR.res ψ).at DSub.id a01 a11).rel DSub.id rel1 rel2 := by
      simpa only [RelPer.at, RelPer.res, DSub.id_comp, Tm.dsubst_id] using hrel
    have hp := quotEqTy_apply hReq heq12 hRA
      (by simpa only [CubPer.res_rel, DSub.id_comp] using ha0)
      (by simpa only [CubPer.res_rel, DSub.id_comp] using ha1)
      hRrel0 hrel0 hRL
    have hRed : RC.rel DSub.id (quotRecEqReduct eq1' a01 a11 rel1 (.var i))
        (quotRecEqReduct eq2' a02 a12 rel2 (.var i)) := by
      have h0 := papp_ok hp (.var i)
      rw [dsubExt_id] at h0
      rw [← hRL_i, CubPer.res_rel_id]; exact h0
    refine hRCv.coh_exp hRed fun {p} τ => ?_
    cases hτi : τ i with
    | var j =>
      refine ⟨(quotRecEqReduct eq1' a01 a11 rel1 (.var i)).dsubst τ,
              (quotRecEqReduct eq2' a02 a12 rel2 (.var i)).dsubst τ, ?_, ?_,
              hRCv.res τ (hRCv.refl_left hRed), hRCv.res τ (hRCv.refl_right hRed)⟩
      · simp only [quotRecEqReduct_dsubst, Tm.dsubst, Dim.subst, hτi]; exact Steps.single (.quotRec_quotEq _ _ _ _ _ _ _ j)
      · simp only [quotRecEqReduct_dsubst, Tm.dsubst, Dim.subst, hτi]; exact Steps.single (.quotRec_quotEq _ _ _ _ _ _ _ j)
    | zero =>
      have hSub : DSub.comp τ (DSub.single (.var i)) = DSub.comp τ (DSub.single .zero) :=
        dsub_comp_single_eq_q τ (by simpa only [Dim.subst_var, Dim.subst_zero] using hτi)
      have hP0_1 : R_line.rel (DSub.comp τ (DSub.single .zero))
          ((quotRecEqReduct eq1' a01 a11 rel1 (.var i)).dsubst τ) ((f1'.tsubst1 a01).dsubst τ) := by
        have h0 := hRLv.res τ (papp_zero_eq hp)
        simpa only [quotRecEqReduct, Tm.dsubst, Dim.subst_var, Dim.subst_zero, hτi] using h0
      have hf0τ := hRLv.res τ hf0
      have hP0_12 : R_line.rel (DSub.comp τ (DSub.single .zero))
          ((quotRecEqReduct eq1' a01 a11 rel1 (.var i)).dsubst τ)
          ((quotRecEqReduct eq2' a02 a12 rel2 (.var i)).dsubst τ) := by
        have h0 := hRCv.res τ hRed
        rwa [← hRL_i, CubPer.res_rel, DSub.comp_id, hSub] at h0
      refine ⟨(f1'.tsubst1 a01).dsubst τ, (f2'.tsubst1 a02).dsubst τ, ?_, ?_, ?_, ?_⟩
      · simp only [Tm.dsubst, Dim.subst_var, hτi, Tm.tsubst1_dsubst]
        exact (steps_quotRec (Steps.single (.quotEq_zero _ _ _))).trans (Steps.single (.quotRec_quotIn _ _ _ _ _))
      · simp only [Tm.dsubst, Dim.subst_var, hτi, Tm.tsubst1_dsubst]
        exact (steps_quotRec (Steps.single (.quotEq_zero _ _ _))).trans (Steps.single (.quotRec_quotIn _ _ _ _ _))
      · rw [DSub.comp_id, ← hRL_i, CubPer.res_rel, hSub]; exact hRLv.sym hP0_1
      · rw [DSub.comp_id, ← hRL_i, CubPer.res_rel, hSub]; exact hRLv.trans (hRLv.sym hf0τ) (hRLv.trans (hRLv.sym hP0_1) hP0_12)
    | one =>
      have hSub : DSub.comp τ (DSub.single (.var i)) = DSub.comp τ (DSub.single .one) :=
        dsub_comp_single_eq_q τ (by simpa only [Dim.subst_var, Dim.subst_one] using hτi)
      have hP1_1 : R_line.rel (DSub.comp τ (DSub.single .one))
          ((quotRecEqReduct eq1' a01 a11 rel1 (.var i)).dsubst τ) ((f1'.tsubst1 a11).dsubst τ) := by
        have h0 := hRLv.res τ (papp_one_eq hp)
        simpa only [quotRecEqReduct, Tm.dsubst, Dim.subst_var, Dim.subst_one, hτi] using h0
      have hf1τ := hRLv.res τ hf1
      have hP1_12 : R_line.rel (DSub.comp τ (DSub.single .one))
          ((quotRecEqReduct eq1' a01 a11 rel1 (.var i)).dsubst τ)
          ((quotRecEqReduct eq2' a02 a12 rel2 (.var i)).dsubst τ) := by
        have h0 := hRCv.res τ hRed
        rwa [← hRL_i, CubPer.res_rel, DSub.comp_id, hSub] at h0
      refine ⟨(f1'.tsubst1 a11).dsubst τ, (f2'.tsubst1 a12).dsubst τ, ?_, ?_, ?_, ?_⟩
      · simp only [Tm.dsubst, Dim.subst_var, hτi, Tm.tsubst1_dsubst]
        exact (steps_quotRec (Steps.single (.quotEq_one _ _ _))).trans (Steps.single (.quotRec_quotIn _ _ _ _ _))
      · simp only [Tm.dsubst, Dim.subst_var, hτi, Tm.tsubst1_dsubst]
        exact (steps_quotRec (Steps.single (.quotEq_one _ _ _))).trans (Steps.single (.quotRec_quotIn _ _ _ _ _))
      · rw [DSub.comp_id, ← hRL_i, CubPer.res_rel, hSub]; exact hRLv.sym hP1_1
      · rw [DSub.comp_id, ← hRL_i, CubPer.res_rel, hSub]; exact hRLv.trans (hRLv.sym hf1τ) (hRLv.trans (hRLv.sym hP1_1) hP1_12)
  · -- 3. quotTrunc
    intro k ψ x1 x2 y1 y2 p1 p2 q1 q2 i j hx ihx hy ihy hp_b hp10_b hp11_b hp20_b hp21_b hq_b hq10_b hq11_b hq20_b hq21_b
      d n Φ Γ A R C1 C2 f1 f2 eq1 eq2 tr1 tr2 hA hR hC hf heq htr ρ σ1 σ2 hΦ hΓ hRA hRR lR RC hRC
    have hp : ∀ {m : Nat} (τ : DSub m k) (s : Dim m),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (p1.dsubst τ) s) (.papp (p2.dsubst τ) s) :=
      fun τ s => (hp_b τ s).1
    have hp10 : ∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (p1.dsubst τ) .zero) (x1.dsubst τ) :=
      fun τ => (hp10_b τ).1
    have hp11 : ∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (p1.dsubst τ) .one) (y1.dsubst τ) :=
      fun τ => (hp11_b τ).1
    have hp20 : ∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (p2.dsubst τ) .zero) (x2.dsubst τ) :=
      fun τ => (hp20_b τ).1
    have hp21 : ∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (p2.dsubst τ) .one) (y2.dsubst τ) :=
      fun τ => (hp21_b τ).1
    have hq : ∀ {m : Nat} (τ : DSub m k) (s : Dim m),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (q1.dsubst τ) s) (.papp (q2.dsubst τ) s) :=
      fun τ s => (hq_b τ s).1
    have hq10 : ∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (q1.dsubst τ) .zero) (x1.dsubst τ) :=
      fun τ => (hq10_b τ).1
    have hq11 : ∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (q1.dsubst τ) .one) (y1.dsubst τ) :=
      fun τ => (hq11_b τ).1
    have hq20 : ∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (q2.dsubst τ) .zero) (x2.dsubst τ) :=
      fun τ => (hq20_b τ).1
    have hq21 : ∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (q2.dsubst τ) .one) (y2.dsubst τ) :=
      fun τ => (hq21_b τ).1
    have hRCv := semTyAt_valid hRC
    have hCf := tyEqOk_quotInSub hA hR hC
    have hCeq := tyEqOk_quotEqTy hA hR hC hf
    have hCtr := tyEqOk_quotSetTy hA hR hC
    let C1' : Ty k 1 := (C1.dsubst ρ).tsubst (TSub.lift σ1)
    let C2' : Ty k 1 := (C2.dsubst ρ).tsubst (TSub.lift σ2)
    let f1' : Tm k 1 := (f1.dsubst ρ).tsubst (TSub.lift σ1)
    let f2' : Tm k 1 := (f2.dsubst ρ).tsubst (TSub.lift σ2)
    let eq1' : Tm k 0 := (eq1.dsubst ρ).tsubst σ1
    let eq2' : Tm k 0 := (eq2.dsubst ρ).tsubst σ2
    let tr1' : Tm k 0 := (tr1.dsubst ρ).tsubst σ1
    let tr2' : Tm k 0 := (tr2.dsubst ρ).tsubst σ2
    let u1 : Tm k 0 := .quotRec C1' f1' eq1' tr1' x1
    let u2 : Tm k 0 := .quotRec C2' f2' eq2' tr2' x2
    let v1 : Tm k 0 := .quotRec C1' f1' eq1' tr1' y1
    let v2 : Tm k 0 := .quotRec C2' f2' eq2' tr2' y2
    let hp1 : Tm k 0 := .plam (.quotRec C1'.dshift f1'.dshift eq1'.dshift tr1'.dshift (.papp p1.dshift (.var 0)))
    let hp2 : Tm k 0 := .plam (.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp p2.dshift (.var 0)))
    let hq1 : Tm k 0 := .plam (.quotRec C1'.dshift f1'.dshift eq1'.dshift tr1'.dshift (.papp q1.dshift (.var 0)))
    let hq2 : Tm k 0 := .plam (.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp q2.dshift (.var 0)))
    obtain ⟨lC, hC'⟩ := hC
    obtain ⟨lC1, hC1'⟩ := tyEqOk_refl_left ⟨lC, hC'⟩
    obtain ⟨lC2, hC2'⟩ := tyEqOk_refl_right ⟨lC, hC'⟩
    have hRQ : SemTyAt S lQ (((Ty.quot A R).dsubst ρ).tsubst σ1) (((Ty.quot A R).dsubst ρ).tsubst σ2)
        ((QuotPer S RA RR).res ψ) := by rw [quotPer_res]; exact semTyAt_quot hRA hRR
    have hx' : ((QuotPer S RA RR).res ψ).rel DSub.id x1 x2 := by rw [CubPer.res_rel, DSub.id_comp]; exact hx
    have hy' : ((QuotPer S RA RR).res ψ).rel DSub.id y1 y2 := by rw [CubPer.res_rel, DSub.id_comp]; exact hy
    have hp_path : (PathPPer ((QuotPer S RA RR).res ψ).dshift x1 y1).rel DSub.id p1 p2 := by
      refine ⟨fun τ s => ?_, ?_, ?_⟩
      · rw [CubPer.dshift, CubPer.res_rel, CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id]; exact hp τ s
      · rw [CubPer.dshift, CubPer.res_rel, CubPer.res_rel, dsubExt_id, DSub.single_shift, DSub.id_comp, Tm.dsubst_id]
        have h0 := hp10 DSub.id; rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h0; exact h0
      · rw [CubPer.dshift, CubPer.res_rel, CubPer.res_rel, dsubExt_id, DSub.single_shift, DSub.id_comp, Tm.dsubst_id]
        have h0 := hp11 DSub.id; rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h0; exact h0
    have hq_path : (PathPPer ((QuotPer S RA RR).res ψ).dshift x1 y1).rel DSub.id q1 q2 := by
      refine ⟨fun τ s => ?_, ?_, ?_⟩
      · rw [CubPer.dshift, CubPer.res_rel, CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id]; exact hq τ s
      · rw [CubPer.dshift, CubPer.res_rel, CubPer.res_rel, dsubExt_id, DSub.single_shift, DSub.id_comp, Tm.dsubst_id]
        have h0 := hq10 DSub.id; rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h0; exact h0
      · rw [CubPer.dshift, CubPer.res_rel, CubPer.res_rel, dsubExt_id, DSub.single_shift, DSub.id_comp, Tm.dsubst_id]
        have h0 := hq11 DSub.id; rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h0; exact h0
    -- RCx, RCy, u1 ~ u2, v1 ~ v2
    obtain ⟨RCx, hRCx⟩ := hC' hΦ (ctxRel_snoc_ext hΓ hRQ hx')
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRCx
    obtain ⟨RCy, hRCy⟩ := hC' hΦ (ctxRel_snoc_ext hΓ hRQ hy')
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRCy
    have hu12 : RCx.rel DSub.id u1 u2 := ihx hA hR ⟨lC, hC'⟩ hf heq htr ρ σ1 σ2 hΦ hΓ hRA hRR hRCx
    have hv12 : RCy.rel DSub.id v1 v2 := ihy hA hR ⟨lC, hC'⟩ hf heq htr ρ σ1 σ2 hΦ hΓ hRA hRR hRCy
    -- Shifted context for RLp and RLq
    have hΦsh := faceSat_mono DSub.shift hΦ
    have hΓsh := ctxRel_res DSub.shift hΓ
    have hRAsh : SemTyAt S lQ ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
        ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
        (RA.res (DSub.comp DSub.shift ψ)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst DSub.shift hRA
    have hRRsh : QuotRelSem S lQ RA RR (DSub.comp DSub.shift ψ) R (DSub.comp DSub.shift ρ)
        (TSub.dsubst DSub.shift σ1) (TSub.dsubst DSub.shift σ2) := quotRelSem_res hRR DSub.shift
    have hRQsh : SemTyAt S lQ
        (((Ty.quot A R).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
        (((Ty.quot A R).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
        ((QuotPer S RA RR).res (DSub.comp DSub.shift ψ)) := by
      rw [quotPer_res]; exact semTyAt_quot hRAsh hRRsh
    have hLineEq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 n) (w : Tm (k + 1) 0),
        (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons w (TSub.dsubst DSub.shift σ)) =
        ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 w := fun C σ w => by
      rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
    -- RLp and hhp : (PathPPer RLp u1 v1).rel DSub.id hp1 hp2
    obtain ⟨RLp, hRLp⟩ := hC' hΦsh (ctxRel_snoc_ext hΓsh hRQsh
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hp DSub.shift (.var 0)))
    rw [hLineEq C1 σ1 _, hLineEq C2 σ2 _] at hRLp
    have hRLpv := semTyAt_valid hRLp
    have hhp_body : RLp.rel DSub.id
        (.quotRec C1'.dshift f1'.dshift eq1'.dshift tr1'.dshift (.papp p1.dshift (.var 0)))
        (.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp p2.dshift (.var 0))) := by
      have hRLp' : SemTyAt S lC
          (((C1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.lift (TSub.dsubst DSub.shift σ1))).tsubst1 (.papp (p1.dsubst DSub.shift) (.var 0)))
          (((C2.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.lift (TSub.dsubst DSub.shift σ2))).tsubst1 (.papp (p2.dsubst DSub.shift) (.var 0)))
          RLp := by
        simpa only [Ty.dshift, Tm.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using hRLp
      have hCall := (hp_b DSub.shift (.var 0)).2 hA hR ⟨lC, hC'⟩ hf heq htr (DSub.comp DSub.shift ρ)
        (TSub.dsubst DSub.shift σ1) (TSub.dsubst DSub.shift σ2) hΦsh hΓsh hRAsh hRRsh hRLp'
      simpa only [Ty.dshift, Tm.dshift, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
        Ty.dsubst_comp, Tm.dsubst_comp, TSub.dsubst_lift, C1', C2', f1', f2', eq1', eq2', tr1', tr2'] using hCall
    have hhp : (PathPPer RLp u1 v1).rel DSub.id hp1 hp2 := by
      refine plam_ok hRLpv (by rwa [DSub.lift_id]) ?_ ?_
      · have h0 := semTyAt_dsubst (DSub.single .zero) (semTyAt_refl_left hRLp)
        simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
          Tm.dsubst, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] at h0
        have hp10_id : QuotRel S RA RR ψ (.papp p1 .zero) x1 := by
          have h := hp10 DSub.id; rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h; exact h
        obtain ⟨R0, hR0⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRQ)
          (by rw [CubPer.res_rel, DSub.id_comp]; exact hp10_id))
        rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
        have hE : R0 = RLp.res (DSub.single .zero) := semTyAt_unique_left
          (semTyAt_mono (Nat.le_max_left lC1 lC) hR0) (semTyAt_mono (Nat.le_max_right lC1 lC) h0)
        subst R0
        have hCall := (hp10_b DSub.id).2 hA hR (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hf)
          (tmEqOk_refl_left heq) (tmEqOk_refl_left htr) ρ σ1 σ1 hΦ (ctxRel_refl_left hΓ)
          (by rw [DSub.id_comp]; exact semTyAt_refl_left hRA)
          (by rw [DSub.id_comp]; exact quotRelSem_refl_left hAv hRR)
          (by simpa only [Tm.dsubst_id] using hR0)
        rw [CubPer.res_rel_id] at hCall
        rw [dsubExt_id, Tm.dsubst_id, quotRec_dshift_dsubst1]
        simpa only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp,
          DSub.single_shift, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] using hCall
      · have h0 := semTyAt_dsubst (DSub.single .one) (semTyAt_refl_left hRLp)
        simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
          Tm.dsubst, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] at h0
        have hp11_id : QuotRel S RA RR ψ (.papp p1 .one) y1 := by
          have h := hp11 DSub.id; rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h; exact h
        obtain ⟨R1, hR1⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRQ)
          (by rw [CubPer.res_rel, DSub.id_comp]; exact hp11_id))
        rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
        have hE : R1 = RLp.res (DSub.single .one) := semTyAt_unique_left
          (semTyAt_mono (Nat.le_max_left lC1 lC) hR1) (semTyAt_mono (Nat.le_max_right lC1 lC) h0)
        subst R1
        have hCall := (hp11_b DSub.id).2 hA hR (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hf)
          (tmEqOk_refl_left heq) (tmEqOk_refl_left htr) ρ σ1 σ1 hΦ (ctxRel_refl_left hΓ)
          (by rw [DSub.id_comp]; exact semTyAt_refl_left hRA)
          (by rw [DSub.id_comp]; exact quotRelSem_refl_left hAv hRR)
          (by simpa only [Tm.dsubst_id] using hR1)
        rw [CubPer.res_rel_id] at hCall
        rw [dsubExt_id, Tm.dsubst_id, quotRec_dshift_dsubst1]
        simpa only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp,
          DSub.single_shift, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] using hCall
    -- RLq and hhq : (PathPPer RLq u1 v1).rel DSub.id hq1 hq2
    obtain ⟨RLq, hRLq⟩ := hC' hΦsh (ctxRel_snoc_ext hΓsh hRQsh
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hq DSub.shift (.var 0)))
    rw [hLineEq C1 σ1 _, hLineEq C2 σ2 _] at hRLq
    have hRLqv := semTyAt_valid hRLq
    have hhq_body : RLq.rel DSub.id
        (.quotRec C1'.dshift f1'.dshift eq1'.dshift tr1'.dshift (.papp q1.dshift (.var 0)))
        (.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp q2.dshift (.var 0))) := by
      have hRLq' : SemTyAt S lC
          (((C1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.lift (TSub.dsubst DSub.shift σ1))).tsubst1 (.papp (q1.dsubst DSub.shift) (.var 0)))
          (((C2.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.lift (TSub.dsubst DSub.shift σ2))).tsubst1 (.papp (q2.dsubst DSub.shift) (.var 0)))
          RLq := by
        simpa only [Ty.dshift, Tm.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using hRLq
      have hCall := (hq_b DSub.shift (.var 0)).2 hA hR ⟨lC, hC'⟩ hf heq htr (DSub.comp DSub.shift ρ)
        (TSub.dsubst DSub.shift σ1) (TSub.dsubst DSub.shift σ2) hΦsh hΓsh hRAsh hRRsh hRLq'
      simpa only [Ty.dshift, Tm.dshift, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
        Ty.dsubst_comp, Tm.dsubst_comp, TSub.dsubst_lift, C1', C2', f1', f2', eq1', eq2', tr1', tr2'] using hCall
    have hhq : (PathPPer RLq u1 v1).rel DSub.id hq1 hq2 := by
      refine plam_ok hRLqv (by rwa [DSub.lift_id]) ?_ ?_
      · have h0 := semTyAt_dsubst (DSub.single .zero) (semTyAt_refl_left hRLq)
        simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
          Tm.dsubst, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] at h0
        have hq10_id : QuotRel S RA RR ψ (.papp q1 .zero) x1 := by
          have h := hq10 DSub.id; rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h; exact h
        obtain ⟨R0, hR0⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRQ)
          (by rw [CubPer.res_rel, DSub.id_comp]; exact hq10_id))
        rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
        have hE : R0 = RLq.res (DSub.single .zero) := semTyAt_unique_left
          (semTyAt_mono (Nat.le_max_left lC1 lC) hR0) (semTyAt_mono (Nat.le_max_right lC1 lC) h0)
        subst R0
        have hCall := (hq10_b DSub.id).2 hA hR (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hf)
          (tmEqOk_refl_left heq) (tmEqOk_refl_left htr) ρ σ1 σ1 hΦ (ctxRel_refl_left hΓ)
          (by rw [DSub.id_comp]; exact semTyAt_refl_left hRA)
          (by rw [DSub.id_comp]; exact quotRelSem_refl_left hAv hRR)
          (by simpa only [Tm.dsubst_id] using hR0)
        rw [CubPer.res_rel_id] at hCall
        rw [dsubExt_id, Tm.dsubst_id, quotRec_dshift_dsubst1]
        simpa only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp,
          DSub.single_shift, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] using hCall
      · have h0 := semTyAt_dsubst (DSub.single .one) (semTyAt_refl_left hRLq)
        simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
          Tm.dsubst, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] at h0
        have hq11_id : QuotRel S RA RR ψ (.papp q1 .one) y1 := by
          have h := hq11 DSub.id; rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h; exact h
        obtain ⟨R1, hR1⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRQ)
          (by rw [CubPer.res_rel, DSub.id_comp]; exact hq11_id))
        rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
        have hE : R1 = RLq.res (DSub.single .one) := semTyAt_unique_left
          (semTyAt_mono (Nat.le_max_left lC1 lC) hR1) (semTyAt_mono (Nat.le_max_right lC1 lC) h0)
        subst R1
        have hCall := (hq11_b DSub.id).2 hA hR (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hf)
          (tmEqOk_refl_left heq) (tmEqOk_refl_left htr) ρ σ1 σ1 hΦ (ctxRel_refl_left hΓ)
          (by rw [DSub.id_comp]; exact semTyAt_refl_left hRA)
          (by rw [DSub.id_comp]; exact quotRelSem_refl_left hAv hRR)
          (by simpa only [Tm.dsubst_id] using hR1)
        rw [CubPer.res_rel_id] at hCall
        rw [dsubExt_id, Tm.dsubst_id, quotRec_dshift_dsubst1]
        simpa only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp,
          DSub.single_shift, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] using hCall
    -- Double-shifted context for R_sq along `quotTrunc x↑↑ y↑↑ p↑↑ q↑↑ (var 1) (var 0)`
    let sh2 : DSub (k + 2) k := DSub.comp DSub.shift DSub.shift
    have hΦsh2 := faceSat_mono sh2 hΦ
    have hΓsh2 := ctxRel_res sh2 hΓ
    have hRAsh2 : SemTyAt S lQ ((A.dsubst (DSub.comp sh2 ρ)).tsubst (TSub.dsubst sh2 σ1))
        ((A.dsubst (DSub.comp sh2 ρ)).tsubst (TSub.dsubst sh2 σ2)) (RA.res (DSub.comp sh2 ψ)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst sh2 hRA
    have hRRsh2 : QuotRelSem S lQ RA RR (DSub.comp sh2 ψ) R (DSub.comp sh2 ρ)
        (TSub.dsubst sh2 σ1) (TSub.dsubst sh2 σ2) := quotRelSem_res hRR sh2
    have hRQsh2 : SemTyAt S lQ
        (((Ty.quot A R).dsubst (DSub.comp sh2 ρ)).tsubst (TSub.dsubst sh2 σ1))
        (((Ty.quot A R).dsubst (DSub.comp sh2 ρ)).tsubst (TSub.dsubst sh2 σ2))
        ((QuotPer S RA RR).res (DSub.comp sh2 ψ)) := by
      rw [quotPer_res]; exact semTyAt_quot hRAsh2 hRRsh2
    have hTruncSh2 : ((QuotPer S RA RR).res (DSub.comp sh2 ψ)).rel DSub.id
        (.quotTrunc x1.dshift.dshift y1.dshift.dshift p1.dshift.dshift q1.dshift.dshift (.var 1) (.var 0))
        (.quotTrunc x2.dshift.dshift y2.dshift.dshift p2.dshift.dshift q2.dshift.dshift (.var 1) (.var 0)) := by
      rw [CubPer.res_rel, DSub.id_comp]
      have hDsh2 : ∀ (t : Tm k 0), t.dshift.dshift = t.dsubst sh2 := fun t => by
        simp only [Tm.dshift, Tm.dsubst_comp, sh2]
      simp only [hDsh2]
      exact quotTrunc_ok hAv hRv (.var 1) (.var 0) (hx.res hAv hRv sh2) (hy.res hAv hRv sh2)
        (fun τ s => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact hp (DSub.comp τ sh2) s)
        (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact hp10 (DSub.comp τ sh2))
        (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact hp11 (DSub.comp τ sh2))
        (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact hp20 (DSub.comp τ sh2))
        (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact hp21 (DSub.comp τ sh2))
        (fun τ s => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact hq (DSub.comp τ sh2) s)
        (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact hq10 (DSub.comp τ sh2))
        (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact hq11 (DSub.comp τ sh2))
        (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact hq20 (DSub.comp τ sh2))
        (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact hq21 (DSub.comp τ sh2))
    obtain ⟨R_sq, hRSq⟩ := hC' hΦsh2 (ctxRel_snoc_ext hΓsh2 hRQsh2 hTruncSh2)
    have hSqEq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 n) (w : Tm (k + 2) 0),
        (C.dsubst (DSub.comp sh2 ρ)).tsubst (tsubCons w (TSub.dsubst sh2 σ)) =
        ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.dshift.tsubst1 w := fun C σ w => by
      simp only [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm,
        Ty.dsubst_comp, tsub_dsubst_comp_q, TSub.dsubst_lift, sh2, DSub.comp_assoc]
    rw [hSqEq C1 σ1 _, hSqEq C2 σ2 _] at hRSq
    have hRSqv := semTyAt_valid hRSq
    -- R_sq restricted at (i, j) equals RC
    have hRSq_ij : R_sq.res (dsubExt (DSub.single (.var i)) (.var j)) = RC := by
      have h0 := semTyAt_dsubst (dsubExt (DSub.single (.var i)) (.var j)) hRSq
      have hSh2 : DSub.comp (dsubExt (DSub.single (.var i)) (.var j)) (DSub.comp DSub.shift DSub.shift) = DSub.id := by
        rw [DSub.comp_assoc, dsubExt_comp_shift, DSub.single_shift]
      have h1 : dsubExt (DSub.single (.var i)) (.var j) (1 : Fin (k + 2)) = .var i := by
        have h1' : (1 : Fin (k + 2)) = (0 : Fin (k + 1)).succ :=
          Fin.ext (by show 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega))
        rw [h1']; simp only [dsubExt, DSub.comp, DSub.lift, DSub.single, Fin.cases_succ, Fin.cases_zero,
          Dim.subst_comp, DSub.single_shift, Dim.subst_id]
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, hSh2, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, h1, dsubExt_zero] at h0
      exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
        (semTyAt_mono (Nat.le_max_right lC lR) hRC)
    -- Unpack tr1' ~ tr2' via quotSetTy_apply
    obtain ⟨ltr, hTrTy⟩ := tyEqOk_quotSetTy hA hR (tyEqOk_refl_left ⟨lC, hC'⟩)
    obtain ⟨Rtr, hRtr⟩ := hTrTy hΦ hΓ
    have htr12 : Rtr.rel DSub.id tr1' tr2' := htr hΦ hΓ hRtr
    rw [quotSetTy_dsubst, quotSetTy_tsubst, quotSetTy_tsubst] at hRtr
    have hsq := quotSetTy_apply hRtr htr12 hRQ hx' hy' hp_path hq_path hRCx hRCy hu12 hv12 hRLp hRLq hhp hhq hRSq
    let app8_1 := Tm.app (.app (.app (.app (.app (.app (.app (.app tr1' x1) y1) p1) q1) u1) v1) hp1) hq1
    let app8_2 := Tm.app (.app (.app (.app (.app (.app (.app (.app tr2' x2) y2) p2) q2) u2) v2) hp2) hq2
    have hsq_i : (PathPPer (R_sq.res (DSub.lift (DSub.single (.var i)))) u1 v1).rel DSub.id
        (.papp app8_1 (.var i)) (.papp app8_2 (.var i)) := by
      have h0 := papp_ok hsq (.var i)
      rw [dsubExt_id, ← CubPer.res_rel_id, pathPPer_res] at h0
      simpa only [Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id] using h0
    have hRed : RC.rel DSub.id
        (quotRecTruncReduct C1' f1' eq1' tr1' x1 y1 p1 q1 (.var i) (.var j))
        (quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 (.var i) (.var j)) := by
      have h0 := papp_ok hsq_i (.var j)
      rw [dsubExt_id, CubPer.res_rel, dsub_single_comp_lift_single_q] at h0
      rw [← hRSq_ij, CubPer.res_rel_id]; exact h0
    -- Helper equalities relating R_sq boundaries to RLp, RLq, RCx, RCy
    have hRSq_r0 : R_sq.res (DSub.lift (DSub.single .zero)) = RLp := by
      have h0 := semTyAt_dsubst (DSub.lift (DSub.single .zero)) (semTyAt_refl_left hRSq)
      have hSh2 : DSub.comp (DSub.lift (DSub.single (d := k) .zero)) (DSub.comp DSub.shift DSub.shift) = DSub.shift := rfl
      have h1 : DSub.lift (DSub.single .zero) (1 : Fin (k + 2)) = .zero := rfl
      have h0' : DSub.lift (DSub.single .zero) (0 : Fin (k + 2)) = .var 0 := rfl
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, hSh2,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Dim.subst_var, h1, h0'] at h0
      have hR0 : ((QuotPer S RA RR).res (DSub.comp DSub.shift ψ)).rel DSub.id
          (.quotTrunc x1.dshift y1.dshift p1.dshift q1.dshift .zero (.var 0))
          (.papp p1.dshift (.var 0)) := by
        rw [CubPer.res_rel, DSub.id_comp]
        exact quotTrunc_r0_eq hAv hRv (hp DSub.shift (.var 0)).refl_left
      obtain ⟨Rm, hRm⟩ := hC1' hΦsh (ctxRel_snoc_ext (ctxRel_refl_left hΓsh) (semTyAt_refl_left hRQsh) hR0)
      rw [hLineEq C1 σ1 _, hLineEq C1 σ1 _] at hRm
      have hE1 : Rm = R_sq.res (DSub.lift (DSub.single .zero)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRm) (semTyAt_mono (Nat.le_max_right lC1 lC) h0)
      have hE2 : Rm = RLp :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) (semTyAt_refl_right hRm))
          (semTyAt_mono (Nat.le_max_right lC1 lC) hRLp)
      exact hE1.symm.trans hE2
    have hRSq_r1 : R_sq.res (DSub.lift (DSub.single .one)) = RLq := by
      have h0 := semTyAt_dsubst (DSub.lift (DSub.single .one)) (semTyAt_refl_left hRSq)
      have hSh2 : DSub.comp (DSub.lift (DSub.single (d := k) .one)) (DSub.comp DSub.shift DSub.shift) = DSub.shift := rfl
      have h1 : DSub.lift (DSub.single .one) (1 : Fin (k + 2)) = .one := rfl
      have h0' : DSub.lift (DSub.single .one) (0 : Fin (k + 2)) = .var 0 := rfl
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, hSh2,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Dim.subst_var, h1, h0'] at h0
      have hR1 : ((QuotPer S RA RR).res (DSub.comp DSub.shift ψ)).rel DSub.id
          (.quotTrunc x1.dshift y1.dshift p1.dshift q1.dshift .one (.var 0))
          (.papp q1.dshift (.var 0)) := by
        rw [CubPer.res_rel, DSub.id_comp]
        exact quotTrunc_r1_eq hAv hRv (hq DSub.shift (.var 0)).refl_left
      obtain ⟨Rm, hRm⟩ := hC1' hΦsh (ctxRel_snoc_ext (ctxRel_refl_left hΓsh) (semTyAt_refl_left hRQsh) hR1)
      rw [hLineEq C1 σ1 _, hLineEq C1 σ1 _] at hRm
      have hE1 : Rm = R_sq.res (DSub.lift (DSub.single .one)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRm) (semTyAt_mono (Nat.le_max_right lC1 lC) h0)
      have hE2 : Rm = RLq :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) (semTyAt_refl_right hRm))
          (semTyAt_mono (Nat.le_max_right lC1 lC) hRLq)
      exact hE1.symm.trans hE2
    have hRSq_s0 : R_sq.res (dsubExt (DSub.single (.var i)) .zero) = RCx := by
      have h0 := semTyAt_dsubst (dsubExt (DSub.single (.var i)) .zero) (semTyAt_refl_left hRSq)
      have hSh2 : DSub.comp (dsubExt (DSub.single (.var i)) .zero) (DSub.comp DSub.shift DSub.shift) = DSub.id := by
        rw [DSub.comp_assoc, dsubExt_comp_shift, DSub.single_shift]
      have h1 : dsubExt (DSub.single (.var i)) .zero (1 : Fin (k + 2)) = .var i := by
        have h1' : (1 : Fin (k + 2)) = (0 : Fin (k + 1)).succ :=
          Fin.ext (by show 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega))
        rw [h1']; simp only [dsubExt, DSub.comp, DSub.lift, DSub.single, Fin.cases_succ, Fin.cases_zero,
          Dim.subst_comp, DSub.single_shift, Dim.subst_id]
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, hSh2, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, h1, dsubExt_zero] at h0
      have hS0 : ((QuotPer S RA RR).res ψ).rel DSub.id (.quotTrunc x1 y1 p1 q1 (.var i) .zero) x1 := by
        rw [CubPer.res_rel, DSub.id_comp]
        exact quotTrunc_s0_eq hAv hRv (.var i) hx.refl_left hp10 hq10
      obtain ⟨Rm, hRm⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRQ) hS0)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRm
      have hE1 : Rm = R_sq.res (dsubExt (DSub.single (.var i)) .zero) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRm) (semTyAt_mono (Nat.le_max_right lC1 lC) h0)
      have hE2 : Rm = RCx :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) (semTyAt_refl_right hRm))
          (semTyAt_mono (Nat.le_max_right lC1 lC) hRCx)
      exact hE1.symm.trans hE2
    have hRSq_s1 : R_sq.res (dsubExt (DSub.single (.var i)) .one) = RCy := by
      have h0 := semTyAt_dsubst (dsubExt (DSub.single (.var i)) .one) (semTyAt_refl_left hRSq)
      have hSh2 : DSub.comp (dsubExt (DSub.single (.var i)) .one) (DSub.comp DSub.shift DSub.shift) = DSub.id := by
        rw [DSub.comp_assoc, dsubExt_comp_shift, DSub.single_shift]
      have h1 : dsubExt (DSub.single (.var i)) .one (1 : Fin (k + 2)) = .var i := by
        have h1' : (1 : Fin (k + 2)) = (0 : Fin (k + 1)).succ :=
          Fin.ext (by show 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega))
        rw [h1']; simp only [dsubExt, DSub.comp, DSub.lift, DSub.single, Fin.cases_succ, Fin.cases_zero,
          Dim.subst_comp, DSub.single_shift, Dim.subst_id]
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, hSh2, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, h1, dsubExt_zero] at h0
      have hS1 : ((QuotPer S RA RR).res ψ).rel DSub.id (.quotTrunc x1 y1 p1 q1 (.var i) .one) y1 := by
        rw [CubPer.res_rel, DSub.id_comp]
        exact quotTrunc_s1_eq hAv hRv (.var i) hy.refl_left hp11 hq11
      obtain ⟨Rm, hRm⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRQ) hS1)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRm
      have hE1 : Rm = R_sq.res (dsubExt (DSub.single (.var i)) .one) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRm) (semTyAt_mono (Nat.le_max_right lC1 lC) h0)
      have hE2 : Rm = RCy :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) (semTyAt_refl_right hRm))
          (semTyAt_mono (Nat.le_max_right lC1 lC) hRCy)
      exact hE1.symm.trans hE2
    -- Coherent expansion over τ : DSub m k
    refine hRCv.coh_exp hRed fun {p} τ => ?_
    cases hτi : τ i with
    | zero =>
      have hSub : DSub.comp τ (dsubExt (DSub.single (.var i)) (.var j)) =
          DSub.comp (dsubExt τ (τ j)) (DSub.lift (DSub.single .zero)) := by
        rw [dsubExt_comp, Dim.subst_var, dsubExt, dsubExt, ← DSub.comp_assoc, DSub.lift_comp,
          dsub_comp_single_eq_q (r' := .zero) τ (by simpa only [Dim.subst_var, Dim.subst_zero] using hτi)]
      have hP0 := papp_zero_eq hsq
      rw [← CubPer.res_rel_id, pathPPer_res, hRSq_r0] at hP0
      have hP0s := hP0.1 τ (τ j)
      have hhp12s : RLp.rel (dsubExt τ (τ j)) (.papp (hp1.dsubst τ) (τ j)) (.papp (hp2.dsubst τ) (τ j)) := by
        simpa only [DSub.comp_id] using hhp.1 τ (τ j)
      have hP0_red : RLp.rel (dsubExt τ (τ j))
          ((quotRecTruncReduct C1' f1' eq1' tr1' x1 y1 p1 q1 (.var i) (.var j)).dsubst τ)
          (.papp (hp1.dsubst τ) (τ j)) := by
        change RLp.rel (dsubExt τ (τ j))
          (.papp (.papp (app8_1.dsubst τ) (τ i)) (τ j))
          (.papp (hp1.dsubst τ) (τ j))
        rw [hτi]
        simpa only [app8_1, Tm.dsubst, Dim.subst_zero, DSub.comp_id] using hP0s
      have hP0_12 : RLp.rel (dsubExt τ (τ j))
          ((quotRecTruncReduct C1' f1' eq1' tr1' x1 y1 p1 q1 (.var i) (.var j)).dsubst τ)
          ((quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 (.var i) (.var j)).dsubst τ) := by
        have h0 := hRCv.res τ hRed
        rwa [← hRSq_ij, CubPer.res_rel, DSub.comp_id, hSub, ← CubPer.res_rel, hRSq_r0] at h0
      have hRec1 : RLp.rel (dsubExt τ (τ j))
          (.quotRec (C1'.dsubst τ) (f1'.dsubst τ) (eq1'.dsubst τ) (tr1'.dsubst τ) (.papp (p1.dsubst τ) (τ j)))
          (.papp (hp1.dsubst τ) (τ j)) := by
        have hBody : RLp.rel (dsubExt τ (τ j))
            (.quotRec (C1'.dsubst τ) (f1'.dsubst τ) (eq1'.dsubst τ) (tr1'.dsubst τ) (.papp (p1.dsubst τ) (τ j)))
            (.quotRec (C1'.dsubst τ) (f1'.dsubst τ) (eq1'.dsubst τ) (tr1'.dsubst τ) (.papp (p1.dsubst τ) (τ j))) := by
          have h0 := hRLpv.res (dsubExt τ (τ j)) (hRLpv.refl_left hhp_body)
          simpa only [DSub.comp_id, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
            dsubExt_comp_shift, Dim.subst_var, dsubExt_zero] using h0
        have h1 : (RLp.res (dsubExt τ (τ j))).rel DSub.id
            (.papp (hp1.dsubst τ) (τ j))
            (.quotRec (C1'.dsubst τ) (f1'.dsubst τ) (eq1'.dsubst τ) (tr1'.dsubst τ) (.papp (p1.dsubst τ) (τ j))) := by
          refine (hRLpv.res_valid (dsubExt τ (τ j))).coh_exp_step_left
            (by rw [CubPer.res_rel_id]; exact hBody) fun θ => ?_
          have hEq1 : ((Tm.quotRec C1'.dshift f1'.dshift eq1'.dshift tr1'.dshift (.papp p1.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 (τ j) =
              .quotRec (C1'.dsubst τ) (f1'.dsubst τ) (eq1'.dsubst τ) (tr1'.dsubst τ) (.papp (p1.dsubst τ) (τ j)) := by
            have hS : DSub.comp (DSub.single (τ j)) (DSub.comp (DSub.lift τ) DSub.shift) = τ := by
              rw [DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
            simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp, hS,
              Dim.subst_var, DSub.lift, DSub.single, Fin.cases_zero]
          have hStep : Steps S ((Tm.papp (hp1.dsubst τ) (τ j)).dsubst θ)
              ((((Tm.quotRec C1'.dshift f1'.dshift eq1'.dshift tr1'.dshift (.papp p1.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 (τ j)).dsubst θ) := by
            rw [Tm.dsubst1_dsubst]; exact Steps.single (.papp_plam _ _)
          rwa [hEq1] at hStep
        rw [CubPer.res_rel_id] at h1; exact hRLpv.sym h1
      have hRec2 : RLp.rel (dsubExt τ (τ j))
          (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (p2.dsubst τ) (τ j)))
          (.papp (hp2.dsubst τ) (τ j)) := by
        have hBody : RLp.rel (dsubExt τ (τ j))
            (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (p2.dsubst τ) (τ j)))
            (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (p2.dsubst τ) (τ j))) := by
          have h0 := hRLpv.res (dsubExt τ (τ j)) (hRLpv.refl_right hhp_body)
          simpa only [DSub.comp_id, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
            dsubExt_comp_shift, Dim.subst_var, dsubExt_zero] using h0
        have h1 : (RLp.res (dsubExt τ (τ j))).rel DSub.id
            (.papp (hp2.dsubst τ) (τ j))
            (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (p2.dsubst τ) (τ j))) := by
          refine (hRLpv.res_valid (dsubExt τ (τ j))).coh_exp_step_left
            (by rw [CubPer.res_rel_id]; exact hBody) fun θ => ?_
          have hEq2 : ((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp p2.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 (τ j) =
              .quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (p2.dsubst τ) (τ j)) := by
            have hS : DSub.comp (DSub.single (τ j)) (DSub.comp (DSub.lift τ) DSub.shift) = τ := by
              rw [DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
            simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp, hS,
              Dim.subst_var, DSub.lift, DSub.single, Fin.cases_zero]
          have hStep : Steps S ((Tm.papp (hp2.dsubst τ) (τ j)).dsubst θ)
              ((((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp p2.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 (τ j)).dsubst θ) := by
            rw [Tm.dsubst1_dsubst]; exact Steps.single (.papp_plam _ _)
          rwa [hEq2] at hStep
        rw [CubPer.res_rel_id] at h1; exact hRLpv.sym h1
      refine ⟨.quotRec (C1'.dsubst τ) (f1'.dsubst τ) (eq1'.dsubst τ) (tr1'.dsubst τ) (.papp (p1.dsubst τ) (τ j)),
              .quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (p2.dsubst τ) (τ j)),
              ?_, ?_, ?_, ?_⟩
      · simp only [Tm.dsubst, Dim.subst_var, hτi]; exact steps_quotRec (Steps.single (.quotTrunc_r0 _ _ _ _ _))
      · simp only [Tm.dsubst, Dim.subst_var, hτi]; exact steps_quotRec (Steps.single (.quotTrunc_r0 _ _ _ _ _))
      · rw [DSub.comp_id, ← hRSq_ij, CubPer.res_rel, hSub, ← CubPer.res_rel, hRSq_r0]
        exact hRLpv.trans hRec1 (hRLpv.sym hP0_red)
      · rw [DSub.comp_id, ← hRSq_ij, CubPer.res_rel, hSub, ← CubPer.res_rel, hRSq_r0]
        exact hRLpv.trans hRec2 (hRLpv.trans (hRLpv.sym hhp12s) (hRLpv.trans (hRLpv.sym hP0_red) hP0_12))
    | one =>
      have hSub : DSub.comp τ (dsubExt (DSub.single (.var i)) (.var j)) =
          DSub.comp (dsubExt τ (τ j)) (DSub.lift (DSub.single .one)) := by
        rw [dsubExt_comp, Dim.subst_var, dsubExt, dsubExt, ← DSub.comp_assoc, DSub.lift_comp,
          dsub_comp_single_eq_q (r' := .one) τ (by simpa only [Dim.subst_var, Dim.subst_one] using hτi)]
      have hP1 := papp_one_eq hsq
      rw [← CubPer.res_rel_id, pathPPer_res, hRSq_r1] at hP1
      have hP1s := hP1.1 τ (τ j)
      have hhq12s : RLq.rel (dsubExt τ (τ j)) (.papp (hq1.dsubst τ) (τ j)) (.papp (hq2.dsubst τ) (τ j)) := by
        simpa only [DSub.comp_id] using hhq.1 τ (τ j)
      have hP1_red : RLq.rel (dsubExt τ (τ j))
          ((quotRecTruncReduct C1' f1' eq1' tr1' x1 y1 p1 q1 (.var i) (.var j)).dsubst τ)
          (.papp (hq1.dsubst τ) (τ j)) := by
        change RLq.rel (dsubExt τ (τ j))
          (.papp (.papp (app8_1.dsubst τ) (τ i)) (τ j))
          (.papp (hq1.dsubst τ) (τ j))
        rw [hτi]
        simpa only [app8_1, Tm.dsubst, Dim.subst_one, DSub.comp_id] using hP1s
      have hP1_12 : RLq.rel (dsubExt τ (τ j))
          ((quotRecTruncReduct C1' f1' eq1' tr1' x1 y1 p1 q1 (.var i) (.var j)).dsubst τ)
          ((quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 (.var i) (.var j)).dsubst τ) := by
        have h0 := hRCv.res τ hRed
        rwa [← hRSq_ij, CubPer.res_rel, DSub.comp_id, hSub, ← CubPer.res_rel, hRSq_r1] at h0
      have hRec1 : RLq.rel (dsubExt τ (τ j))
          (.quotRec (C1'.dsubst τ) (f1'.dsubst τ) (eq1'.dsubst τ) (tr1'.dsubst τ) (.papp (q1.dsubst τ) (τ j)))
          (.papp (hq1.dsubst τ) (τ j)) := by
        have hBody : RLq.rel (dsubExt τ (τ j))
            (.quotRec (C1'.dsubst τ) (f1'.dsubst τ) (eq1'.dsubst τ) (tr1'.dsubst τ) (.papp (q1.dsubst τ) (τ j)))
            (.quotRec (C1'.dsubst τ) (f1'.dsubst τ) (eq1'.dsubst τ) (tr1'.dsubst τ) (.papp (q1.dsubst τ) (τ j))) := by
          have h0 := hRLqv.res (dsubExt τ (τ j)) (hRLqv.refl_left hhq_body)
          simpa only [DSub.comp_id, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
            dsubExt_comp_shift, Dim.subst_var, dsubExt_zero] using h0
        have h1 : (RLq.res (dsubExt τ (τ j))).rel DSub.id
            (.papp (hq1.dsubst τ) (τ j))
            (.quotRec (C1'.dsubst τ) (f1'.dsubst τ) (eq1'.dsubst τ) (tr1'.dsubst τ) (.papp (q1.dsubst τ) (τ j))) := by
          refine (hRLqv.res_valid (dsubExt τ (τ j))).coh_exp_step_left
            (by rw [CubPer.res_rel_id]; exact hBody) fun θ => ?_
          have hEq1 : ((Tm.quotRec C1'.dshift f1'.dshift eq1'.dshift tr1'.dshift (.papp q1.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 (τ j) =
              .quotRec (C1'.dsubst τ) (f1'.dsubst τ) (eq1'.dsubst τ) (tr1'.dsubst τ) (.papp (q1.dsubst τ) (τ j)) := by
            have hS : DSub.comp (DSub.single (τ j)) (DSub.comp (DSub.lift τ) DSub.shift) = τ := by
              rw [DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
            simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp, hS,
              Dim.subst_var, DSub.lift, DSub.single, Fin.cases_zero]
          have hStep : Steps S ((Tm.papp (hq1.dsubst τ) (τ j)).dsubst θ)
              ((((Tm.quotRec C1'.dshift f1'.dshift eq1'.dshift tr1'.dshift (.papp q1.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 (τ j)).dsubst θ) := by
            rw [Tm.dsubst1_dsubst]; exact Steps.single (.papp_plam _ _)
          rwa [hEq1] at hStep
        rw [CubPer.res_rel_id] at h1; exact hRLqv.sym h1
      have hRec2 : RLq.rel (dsubExt τ (τ j))
          (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (q2.dsubst τ) (τ j)))
          (.papp (hq2.dsubst τ) (τ j)) := by
        have hBody : RLq.rel (dsubExt τ (τ j))
            (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (q2.dsubst τ) (τ j)))
            (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (q2.dsubst τ) (τ j))) := by
          have h0 := hRLqv.res (dsubExt τ (τ j)) (hRLqv.refl_right hhq_body)
          simpa only [DSub.comp_id, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
            dsubExt_comp_shift, Dim.subst_var, dsubExt_zero] using h0
        have h1 : (RLq.res (dsubExt τ (τ j))).rel DSub.id
            (.papp (hq2.dsubst τ) (τ j))
            (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (q2.dsubst τ) (τ j))) := by
          refine (hRLqv.res_valid (dsubExt τ (τ j))).coh_exp_step_left
            (by rw [CubPer.res_rel_id]; exact hBody) fun θ => ?_
          have hEq2 : ((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp q2.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 (τ j) =
              .quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (q2.dsubst τ) (τ j)) := by
            have hS : DSub.comp (DSub.single (τ j)) (DSub.comp (DSub.lift τ) DSub.shift) = τ := by
              rw [DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
            simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp, hS,
              Dim.subst_var, DSub.lift, DSub.single, Fin.cases_zero]
          have hStep : Steps S ((Tm.papp (hq2.dsubst τ) (τ j)).dsubst θ)
              ((((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp q2.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 (τ j)).dsubst θ) := by
            rw [Tm.dsubst1_dsubst]; exact Steps.single (.papp_plam _ _)
          rwa [hEq2] at hStep
        rw [CubPer.res_rel_id] at h1; exact hRLqv.sym h1
      refine ⟨.quotRec (C1'.dsubst τ) (f1'.dsubst τ) (eq1'.dsubst τ) (tr1'.dsubst τ) (.papp (q1.dsubst τ) (τ j)),
              .quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (q2.dsubst τ) (τ j)),
              ?_, ?_, ?_, ?_⟩
      · simp only [Tm.dsubst, Dim.subst_var, hτi]; exact steps_quotRec (Steps.single (.quotTrunc_r1 _ _ _ _ _))
      · simp only [Tm.dsubst, Dim.subst_var, hτi]; exact steps_quotRec (Steps.single (.quotTrunc_r1 _ _ _ _ _))
      · rw [DSub.comp_id, ← hRSq_ij, CubPer.res_rel, hSub, ← CubPer.res_rel, hRSq_r1]
        exact hRLqv.trans hRec1 (hRLqv.sym hP1_red)
      · rw [DSub.comp_id, ← hRSq_ij, CubPer.res_rel, hSub, ← CubPer.res_rel, hRSq_r1]
        exact hRLqv.trans hRec2 (hRLqv.trans (hRLqv.sym hhq12s) (hRLqv.trans (hRLqv.sym hP1_red) hP1_12))
    | var i' =>
      cases hτj : τ j with
      | zero =>
        have hSub : DSub.comp τ (dsubExt (DSub.single (.var i)) (.var j)) =
            DSub.comp τ (dsubExt (DSub.single (.var i)) .zero) :=
          dsub_comp_single_ext_q τ rfl (by simpa only [Dim.subst_var, Dim.subst_zero] using hτj)
        have hS0_1 : R_sq.rel (DSub.comp τ (dsubExt (DSub.single (.var i)) .zero))
            ((quotRecTruncReduct C1' f1' eq1' tr1' x1 y1 p1 q1 (.var i) (.var j)).dsubst τ) (u1.dsubst τ) := by
          have h0 := papp_zero_eq hsq_i
          rw [CubPer.res_rel, dsub_single_comp_lift_single_q] at h0
          have h1 := hRSqv.res τ h0
          change R_sq.rel (DSub.comp τ (dsubExt (DSub.single (.var i)) .zero))
            (.papp (.papp (app8_1.dsubst τ) (τ i)) (τ j)) (u1.dsubst τ)
          rw [hτj]
          simpa only [app8_1, Tm.dsubst, Dim.subst_var, Dim.subst_zero] using h1
        have hu12τ : R_sq.rel (DSub.comp τ (dsubExt (DSub.single (.var i)) .zero)) (u1.dsubst τ) (u2.dsubst τ) := by
          have h0 := (semTyAt_valid hRCx).res τ hu12
          rwa [← hRSq_s0, CubPer.res_rel, DSub.comp_id] at h0
        have hS0_12 : R_sq.rel (DSub.comp τ (dsubExt (DSub.single (.var i)) .zero))
            ((quotRecTruncReduct C1' f1' eq1' tr1' x1 y1 p1 q1 (.var i) (.var j)).dsubst τ)
            ((quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 (.var i) (.var j)).dsubst τ) := by
          have h0 := hRCv.res τ hRed
          rwa [← hRSq_ij, CubPer.res_rel, DSub.comp_id, hSub] at h0
        refine ⟨u1.dsubst τ, u2.dsubst τ, ?_, ?_, ?_, ?_⟩
        · simp only [u1, Tm.dsubst, Dim.subst_var, hτi, hτj]; exact steps_quotRec (Steps.single (.quotTrunc_s0 _ _ _ _ i'))
        · simp only [u2, Tm.dsubst, Dim.subst_var, hτi, hτj]; exact steps_quotRec (Steps.single (.quotTrunc_s0 _ _ _ _ i'))
        · rw [DSub.comp_id, ← hRSq_ij, CubPer.res_rel, hSub]; exact hRSqv.sym hS0_1
        · rw [DSub.comp_id, ← hRSq_ij, CubPer.res_rel, hSub]; exact hRSqv.trans (hRSqv.sym hu12τ) (hRSqv.trans (hRSqv.sym hS0_1) hS0_12)
      | one =>
        have hSub : DSub.comp τ (dsubExt (DSub.single (.var i)) (.var j)) =
            DSub.comp τ (dsubExt (DSub.single (.var i)) .one) :=
          dsub_comp_single_ext_q τ rfl (by simpa only [Dim.subst_var, Dim.subst_one] using hτj)
        have hS1_1 : R_sq.rel (DSub.comp τ (dsubExt (DSub.single (.var i)) .one))
            ((quotRecTruncReduct C1' f1' eq1' tr1' x1 y1 p1 q1 (.var i) (.var j)).dsubst τ) (v1.dsubst τ) := by
          have h0 := papp_one_eq hsq_i
          rw [CubPer.res_rel, dsub_single_comp_lift_single_q] at h0
          have h1 := hRSqv.res τ h0
          change R_sq.rel (DSub.comp τ (dsubExt (DSub.single (.var i)) .one))
            (.papp (.papp (app8_1.dsubst τ) (τ i)) (τ j)) (v1.dsubst τ)
          rw [hτj]
          simpa only [app8_1, Tm.dsubst, Dim.subst_var, Dim.subst_one] using h1
        have hv12τ : R_sq.rel (DSub.comp τ (dsubExt (DSub.single (.var i)) .one)) (v1.dsubst τ) (v2.dsubst τ) := by
          have h0 := (semTyAt_valid hRCy).res τ hv12
          rwa [← hRSq_s1, CubPer.res_rel, DSub.comp_id] at h0
        have hS1_12 : R_sq.rel (DSub.comp τ (dsubExt (DSub.single (.var i)) .one))
            ((quotRecTruncReduct C1' f1' eq1' tr1' x1 y1 p1 q1 (.var i) (.var j)).dsubst τ)
            ((quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 (.var i) (.var j)).dsubst τ) := by
          have h0 := hRCv.res τ hRed
          rwa [← hRSq_ij, CubPer.res_rel, DSub.comp_id, hSub] at h0
        refine ⟨v1.dsubst τ, v2.dsubst τ, ?_, ?_, ?_, ?_⟩
        · simp only [v1, Tm.dsubst, Dim.subst_var, hτi, hτj]; exact steps_quotRec (Steps.single (.quotTrunc_s1 _ _ _ _ i'))
        · simp only [v2, Tm.dsubst, Dim.subst_var, hτi, hτj]; exact steps_quotRec (Steps.single (.quotTrunc_s1 _ _ _ _ i'))
        · rw [DSub.comp_id, ← hRSq_ij, CubPer.res_rel, hSub]; exact hRSqv.sym hS1_1
        · rw [DSub.comp_id, ← hRSq_ij, CubPer.res_rel, hSub]; exact hRSqv.trans (hRSqv.sym hv12τ) (hRSqv.trans (hRSqv.sym hS1_1) hS1_12)
      | var j' =>
        refine ⟨(quotRecTruncReduct C1' f1' eq1' tr1' x1 y1 p1 q1 (.var i) (.var j)).dsubst τ,
                (quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 (.var i) (.var j)).dsubst τ,
                ?_, ?_, hRCv.res τ (hRCv.refl_left hRed), hRCv.res τ (hRCv.refl_right hRed)⟩
        · rw [quotRecTruncReduct_dsubst]; simp only [Tm.dsubst, Dim.subst, hτi, hτj]
          exact Steps.single (.quotRec_quotTrunc _ _ _ _ _ _ _ _ i' j')
        · rw [quotRecTruncReduct_dsubst]; simp only [Tm.dsubst, Dim.subst, hτi, hτj]
          exact Steps.single (.quotRec_quotTrunc _ _ _ _ _ _ _ _ i' j')
  · -- 4. fhcom
    intro k ψ A1 A2 R1 R2 r r' φ1 φ2 t1 t2 a1 a2 _ _ hφ ht ha iha hbd1 hbd2
      d n Φ Γ A R C1 C2 f1 f2 eq1 eq2 tr1 tr2 hA hR hC hf heq htr ρ σ1 σ2 hΦ hΓ hRA hRR lR RC hRC
    have hCf := tyEqOk_quotInSub hA hR hC
    have hCeq := tyEqOk_quotEqTy hA hR hC hf
    have hCtr := tyEqOk_quotSetTy hA hR hC
    let C1' : Ty k 1 := (C1.dsubst ρ).tsubst (TSub.lift σ1)
    let C2' : Ty k 1 := (C2.dsubst ρ).tsubst (TSub.lift σ2)
    let f1' : Tm k 1 := (f1.dsubst ρ).tsubst (TSub.lift σ1)
    let f2' : Tm k 1 := (f2.dsubst ρ).tsubst (TSub.lift σ2)
    let eq1' : Tm k 0 := (eq1.dsubst ρ).tsubst σ1
    let eq2' : Tm k 0 := (eq2.dsubst ρ).tsubst σ2
    let tr1' : Tm k 0 := (tr1.dsubst ρ).tsubst σ1
    let tr2' : Tm k 0 := (tr2.dsubst ρ).tsubst σ2
    let fill1 : Tm (k + 1) 0 := fhcomFill (.quot A1 R1) r φ1 t1 a1
    let fill2 : Tm (k + 1) 0 := fhcomFill (.quot A2 R2) r φ2 t2 a2
    have hFill : QuotRel S RA RR (DSub.comp DSub.shift ψ) fill1 fill2 :=
      fhcomFill_quot_ok hAv hRv hφ (fun τ s hτ => (ht τ s hτ).1) ha (fun τ hτ => (hbd1 τ hτ).1)
    have hRAsh : SemTyAt S lQ ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
        ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
        (RA.res (DSub.comp DSub.shift ψ)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst DSub.shift hRA
    have hRRsh : QuotRelSem S lQ RA RR (DSub.comp DSub.shift ψ) R (DSub.comp DSub.shift ρ)
        (TSub.dsubst DSub.shift σ1) (TSub.dsubst DSub.shift σ2) := quotRelSem_res hRR DSub.shift
    have hRQsh : SemTyAt S lQ
        (((Ty.quot A R).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
        (((Ty.quot A R).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
        ((QuotPer S RA RR).res (DSub.comp DSub.shift ψ)) := by
      rw [quotPer_res]; exact semTyAt_quot hRAsh hRRsh
    have hRQ : SemTyAt S lQ (((Ty.quot A R).dsubst ρ).tsubst σ1) (((Ty.quot A R).dsubst ρ).tsubst σ2)
        ((QuotPer S RA RR).res ψ) := by rw [quotPer_res]; exact semTyAt_quot hRA hRR
    obtain ⟨lC, hC'⟩ := hC
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left ⟨lC, hC'⟩
    obtain ⟨lC2, hC2⟩ := tyEqOk_refl_right ⟨lC, hC'⟩
    have hΦsh := faceSat_mono DSub.shift hΦ
    have hΓsh := ctxRel_res DSub.shift hΓ
    have hFill_per : ((QuotPer S RA RR).res (DSub.comp DSub.shift ψ)).rel DSub.id fill1 fill2 := by
      rw [CubPer.res_rel, DSub.id_comp]; exact hFill
    obtain ⟨RC_line, hC_line⟩ := hC' hΦsh (ctxRel_snoc_ext hΓsh hRQsh hFill_per)
    have hLineEq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 n) (u : Tm (k + 1) 0),
        (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons u (TSub.dsubst DSub.shift σ)) =
        ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 u := fun C σ u => by
      rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
    rw [hLineEq C1 σ1 fill1, hLineEq C2 σ2 fill2] at hC_line
    have hRCv := semTyAt_valid hC_line
    have hRC_r' : RC_line.res (DSub.single r') = RC := by
      have h0 := semTyAt_dsubst (DSub.single r') hC_line
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
      rw [← Tm.dsubst1, ← Tm.dsubst1, fhcomFill_quot_dsubst1, fhcomFill_quot_dsubst1] at h0
      exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
        (semTyAt_mono (Nat.le_max_right lC lR) hRC)
    have hTube12 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ1 →
        RC_line.rel (DSub.lift τ)
          ((Tm.quotRec C1'.dshift f1'.dshift eq1'.dshift tr1'.dshift t1).dsubst (DSub.lift τ))
          ((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift t2).dsubst (DSub.lift τ)) := by
      intro p τ hτ
      have hθ_raw := ht (DSub.comp DSub.shift τ) (.var 0) (cofSat_mono DSub.shift τ φ1 hτ)
      have hθ : QuotRel S RA RR (DSub.comp (DSub.comp DSub.shift τ) ψ)
          (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) := by
        simpa only [dsubExt_shift_var0_q] using hθ_raw.1
      have hLineτ : SemTyAt S lC
          ((C1'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill1.dsubst (DSub.lift τ)))
          ((C2'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill2.dsubst (DSub.lift τ)))
          (RC_line.res (DSub.lift τ)) := by
        simpa only [Ty.tsubst1_dsubst] using semTyAt_dsubst (DSub.lift τ) hC_line
      have hFill1_t1 : QuotRel S RA RR (DSub.comp DSub.shift (DSub.comp τ ψ))
          (fill1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) :=
        fhcomFill_quot_face hAv hRv τ hτ (by rw [DSub.comp_assoc]; exact hθ.refl_left) (fun σ hσ => (hbd1 σ hσ).1)
      have hFill2_t2 : QuotRel S RA RR (DSub.comp DSub.shift (DSub.comp τ ψ))
          (fill2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) :=
        fhcomFill_quot_face hAv hRv τ ((hφ τ).mp hτ) (by rw [DSub.comp_assoc]; exact hθ.refl_right)
          (fun σ hσ => (hbd2 σ ((hφ σ).mpr hσ)).1)
      have hΦt := faceSat_mono (DSub.comp DSub.shift τ) hΦ
      have hΓt := ctxRel_res (DSub.comp DSub.shift τ) hΓ
      have hRAt : SemTyAt S lQ
          ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
          ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
          (RA.res (DSub.comp (DSub.comp DSub.shift τ) ψ)) := by
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.comp DSub.shift τ) hRA
      have hRRt : QuotRelSem S lQ RA RR (DSub.comp (DSub.comp DSub.shift τ) ψ) R
          (DSub.comp (DSub.comp DSub.shift τ) ρ)
          (TSub.dsubst (DSub.comp DSub.shift τ) σ1) (TSub.dsubst (DSub.comp DSub.shift τ) σ2) :=
        quotRelSem_res hRR (DSub.comp DSub.shift τ)
      have hRQt : SemTyAt S lQ
          (((Ty.quot A R).dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
          (((Ty.quot A R).dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
          ((QuotPer S RA RR).res (DSub.comp (DSub.comp DSub.shift τ) ψ)) := by
        rw [quotPer_res]; exact semTyAt_quot hRAt hRRt
      have hC_eq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 n),
          ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.dsubst (DSub.lift τ) =
          (C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)) := fun C σ => by
        rw [Ty.dshift, Ty.tsubst_dsubst_comm, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, Ty.dsubst_comp,
          tsub_dsubst_comp_q, DSub.shift_lift, TSub.dsubst_lift]
      rw [hC_eq C1 σ1, hC_eq C2 σ2] at hLineτ
      obtain ⟨Rt1, hRt1⟩ := hC1 hΦt (ctxRel_snoc_ext (ctxRel_refl_left hΓt) (semTyAt_refl_left hRQt)
        (by rw [CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill1_t1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRt1
      have hEq1 : Rt1 = RC_line.res (DSub.lift τ) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRt1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLineτ)
      subst Rt1
      obtain ⟨Rt2, hRt2⟩ := hC2 hΦt (ctxRel_snoc_ext (ctxRel_refl_right hΓt) (semTyAt_refl_right hRQt)
        (by rw [CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill2_t2))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRt2
      have hEq2 : Rt2 = RC_line.res (DSub.lift τ) :=
        semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lC2 lC) (semTyAt_sym hRt2))
          (semTyAt_mono (Nat.le_max_right lC2 lC) (semTyAt_sym hLineτ))
      subst Rt2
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
      have hCall := hθ_raw.2 hA hR ⟨lC, hC'⟩ hf heq htr
        (DSub.comp (DSub.comp DSub.shift τ) ρ)
        (TSub.dsubst (DSub.comp DSub.shift τ) σ1) (TSub.dsubst (DSub.comp DSub.shift τ) σ2)
        hΦt hΓt hRAt hRRt (by simpa only [dsubExt_shift_var0_q] using hT12Ty)
      rw [CubPer.res_rel_id] at hCall
      simpa only [dsubExt_shift_var0_q, C1', C2', f1', f2', eq1', eq2', tr1', tr2', quotRec_dshift_dsubst_lift] using hCall
    have hCap12 : RC_line.rel (DSub.single r) (.quotRec C1' f1' eq1' tr1' a1) (.quotRec C2' f2' eq2' tr2' a2) := by
      have hLine_r : SemTyAt S lC (C1'.tsubst1 (fill1.dsubst1 r)) (C2'.tsubst1 (fill2.dsubst1 r))
          (RC_line.res (DSub.single r)) := by
        simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] using
          semTyAt_dsubst (DSub.single r) hC_line
      obtain ⟨Ra1, hRa1⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRQ)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact fhcomFill_quot_at_r (A := A1) (R := R1) (r := r) (φ := φ1) (t := t1) hAv hRv ha.refl_left))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
      have hEq1 : Ra1 = RC_line.res (DSub.single r) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRa1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLine_r)
      subst Ra1
      obtain ⟨Ra2, hRa2⟩ := hC2 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_refl_right hRQ)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact fhcomFill_quot_at_r (A := A2) (R := R2) (r := r) (φ := φ2) (t := t2) hAv hRv ha.refl_right))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
      have hEq2 : Ra2 = RC_line.res (DSub.single r) :=
        semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lC2 lC) (semTyAt_sym hRa2))
          (semTyAt_mono (Nat.le_max_right lC2 lC) (semTyAt_sym hLine_r))
      subst Ra2
      let lmC := max lC (max lC1 lC2)
      have hCa : SemTyAt S lmC (C1'.tsubst1 a1) (C2'.tsubst1 a2) (RC_line.res (DSub.single r)) :=
        semTyAt_trans (semTyAt_mono (Nat.le_trans (Nat.le_max_left lC1 lC2) (Nat.le_max_right lC _)) (semTyAt_sym hRa1))
          (semTyAt_trans (semTyAt_mono (Nat.le_max_left lC _) hLine_r)
            (semTyAt_mono (Nat.le_trans (Nat.le_max_right lC1 lC2) (Nat.le_max_right lC _)) hRa2))
      have hCall := iha hA hR ⟨lC, hC'⟩ hf heq htr ρ σ1 σ2 hΦ hΓ hRA hRR hCa
      simpa only [CubPer.res_rel_id] using hCall
    have hCompat1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ1 →
        RC_line.rel (DSub.comp τ (DSub.single r))
          (((Tm.quotRec C1'.dshift f1'.dshift eq1'.dshift tr1'.dshift t1).dsubst1 r).dsubst τ)
          ((Tm.quotRec C1' f1' eq1' tr1' a1).dsubst τ) := by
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
      have hRA1τ : SemTyAt S lQ ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (RA.res (DSub.comp τ ψ)) := by
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ (semTyAt_refl_left hRA)
      have hRR1τ : QuotRelSem S lQ RA RR (DSub.comp τ ψ) R (DSub.comp τ ρ)
          (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) := quotRelSem_res (quotRelSem_refl_left hAv hRR) τ
      have hRQ1τ : SemTyAt S lQ
          (((Ty.quot A R).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          (((Ty.quot A R).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          ((QuotPer S RA RR).res (DSub.comp τ ψ)) := by rw [quotPer_res]; exact semTyAt_quot hRA1τ hRR1τ
      obtain ⟨Ra1, hRa1⟩ := hC1 hΦτ (ctxRel_snoc_ext hΓ1τ hRQ1τ
        (by rw [CubPer.res_rel, DSub.id_comp]; exact (fhcomFill_quot_at_r (A := A1) (R := R1) (r := r) (φ := φ1) (t := t1) hAv hRv ha.refl_left).res hAv hRv τ))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
      have hEq1 : Ra1 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRa1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLine_rτ)
      subst Ra1
      obtain ⟨Rta1, hRta1⟩ := hC1 hΦτ (ctxRel_snoc_ext hΓ1τ hRQ1τ
        (by rw [CubPer.res_rel, DSub.id_comp]; exact (hbd1 τ hτ).1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRta1
      have hEq2 : Rta1 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_right hRta1 (semTyAt_refl_right hRa1)
      subst Rta1
      have hCall := (hbd1 τ hτ).2 hA hR (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hf)
        (tmEqOk_refl_left heq) (tmEqOk_refl_left htr) (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1)
        hΦτ hΓ1τ hRA1τ hRR1τ hRta1
      rw [CubPer.res_rel_id] at hCall
      simpa only [quotRec_dshift_dsubst1, C1', f1', eq1', tr1', quotRec_dsubst_eval] using hCall
    have hCompat2 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ2 →
        RC_line.rel (DSub.comp τ (DSub.single r))
          (((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift t2).dsubst1 r).dsubst τ)
          ((Tm.quotRec C2' f2' eq2' tr2' a2).dsubst τ) := by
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
      have hRA2τ : SemTyAt S lQ ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
          ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res (DSub.comp τ ψ)) := by
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ (semTyAt_refl_right hRA)
      have hRR2τ : QuotRelSem S lQ RA RR (DSub.comp τ ψ) R (DSub.comp τ ρ)
          (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) := quotRelSem_res (quotRelSem_refl_right hAv hRR) τ
      have hRQ2τ : SemTyAt S lQ
          (((Ty.quot A R).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
          (((Ty.quot A R).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
          ((QuotPer S RA RR).res (DSub.comp τ ψ)) := by rw [quotPer_res]; exact semTyAt_quot hRA2τ hRR2τ
      obtain ⟨Ra2, hRa2⟩ := hC2 hΦτ (ctxRel_snoc_ext hΓ2τ hRQ2τ
        (by rw [CubPer.res_rel, DSub.id_comp]; exact (fhcomFill_quot_at_r (A := A2) (R := R2) (r := r) (φ := φ2) (t := t2) hAv hRv ha.refl_right).res hAv hRv τ))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
      have hEq1 : Ra2 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lC) hRa2)
          (semTyAt_mono (Nat.le_max_right lC2 lC) hLine_rτ)
      subst Ra2
      obtain ⟨Rta2, hRta2⟩ := hC2 hΦτ (ctxRel_snoc_ext hΓ2τ hRQ2τ
        (by rw [CubPer.res_rel, DSub.id_comp]; exact (hbd2 τ hτ).1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRta2
      have hEq2 : Rta2 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_right hRta2 (semTyAt_refl_right hRa2)
      subst Rta2
      have hCall := (hbd2 τ hτ).2 hA hR (tyEqOk_refl_right ⟨lC, hC'⟩)
        (tmEqOk_conv (tmEqOk_refl_right hf) hCf)
        (tmEqOk_conv (tmEqOk_refl_right heq) hCeq)
        (tmEqOk_conv (tmEqOk_refl_right htr) hCtr)
        (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) hΦτ hΓ2τ hRA2τ hRR2τ hRta2
      rw [CubPer.res_rel_id] at hCall
      simpa only [quotRec_dshift_dsubst1, C2', f2', eq2', tr2', quotRec_dsubst_eval] using hCall
    have hRed12 : RC_line.rel (DSub.single r')
        (quotRecFhcomReduct A1 R1 C1' f1' eq1' tr1' r r' φ1 t1 a1)
        (quotRecFhcomReduct A2 R2 C2' f2' eq2' tr2' r r' φ2 t2 a2) :=
      KanTy.com hC_line (semTyAt_kanTy lC hC_line) r r' φ1 φ2 _ _ _ _ hφ hTube12 hCap12 hCompat1
    have hLeft := quotRec_fhcom_step_left (semTyAt_refl_left hC_line) hRed12
      (hRCv.refl_left hCap12) (fun τ hτ => hRCv.refl_left (hTube12 τ hτ)) hCompat1
    have hRight := quotRec_fhcom_step_left (semTyAt_refl_right hC_line) (hRCv.refl_right hRed12)
      (hRCv.refl_right hCap12) (fun τ hτ => hRCv.refl_right (hTube12 τ ((hφ τ).mpr hτ))) hCompat2
    have hFin := hRCv.trans hLeft (hRCv.sym hRight)
    rw [← CubPer.res_rel_id, hRC_r'] at hFin
    exact hFin
  · -- 5. coh_exp
    intro k ψ v1 v2 v1' v2' hv' ih' hexp
      d n Φ Γ A R C1 C2 f1 f2 eq1 eq2 tr1 tr2 hA hR hC hf heq htr ρ σ1 σ2 hΦ hΓ hRA hRR lR RC hRC
    have hRCv := semTyAt_valid hRC
    have hCf := tyEqOk_quotInSub hA hR hC
    have hCeq := tyEqOk_quotEqTy hA hR hC hf
    have hCtr := tyEqOk_quotSetTy hA hR hC
    obtain ⟨lC, hC'⟩ := hC
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left ⟨lC, hC'⟩
    obtain ⟨lC2, hC2⟩ := tyEqOk_refl_right ⟨lC, hC'⟩
    have hRQ : SemTyAt S lQ (((Ty.quot A R).dsubst ρ).tsubst σ1) (((Ty.quot A R).dsubst ρ).tsubst σ2)
        ((QuotPer S RA RR).res ψ) := by rw [quotPer_res]; exact semTyAt_quot hRA hRR
    have hv1_eq : ((QuotPer S RA RR).res ψ).rel DSub.id v1 v1' := by
      rw [CubPer.res_rel, DSub.id_comp]
      refine QuotRel.coh_exp hv'.refl_left fun τ => ?_
      obtain ⟨u1, _, hs1τ, _, hu1τ, _, _, _⟩ := hexp τ
      exact .mk hs1τ .refl hu1τ (hv'.res hAv hRv τ).refl_left
    have hv2_eq : ((QuotPer S RA RR).res ψ).rel DSub.id v2 v2' := by
      rw [CubPer.res_rel, DSub.id_comp]
      refine QuotRel.coh_exp hv'.refl_right fun τ => ?_
      obtain ⟨_, u2, _, hs2τ, _, _, hu2τ, _⟩ := hexp τ
      exact .mk hs2τ .refl hu2τ (hv'.res hAv hRv τ).refl_right
    obtain ⟨Rv1, hRv1⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRQ) hv1_eq)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRv1
    have hEq1 : Rv1 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hRv1)
      (semTyAt_mono (Nat.le_max_right lC1 lR) hRC)
    subst Rv1
    obtain ⟨Rv2, hRv2⟩ := hC2 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_refl_right hRQ) hv2_eq)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRv2
    have hEq2 : Rv2 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lR) hRv2)
      (semTyAt_mono (Nat.le_max_right lC2 lR) (semTyAt_refl_right hRC))
    subst Rv2
    let lmR := max lR (max lC1 lC2)
    have hR' : SemTyAt S lmR
        (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 v1')
        (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 v2') RC :=
      semTyAt_trans (semTyAt_mono (Nat.le_trans (Nat.le_max_left lC1 lC2) (Nat.le_max_right lR _)) (semTyAt_sym hRv1))
        (semTyAt_trans (semTyAt_mono (Nat.le_max_left lR _) hRC)
          (semTyAt_mono (Nat.le_trans (Nat.le_max_right lC1 lC2) (Nat.le_max_right lR _)) hRv2))
    have hTarget := ih' hA hR ⟨lC, hC'⟩ hf heq htr ρ σ1 σ2 hΦ hΓ hRA hRR hR'
    refine hRCv.coh_exp hTarget fun {p} τ => ?_
    obtain ⟨w1, w2, hs1, hs2, hw1, ihw1, hw2, ihw2⟩ := hexp τ
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hRAτ : SemTyAt S lQ ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res (DSub.comp τ ψ)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ hRA
    have hRRτ : QuotRelSem S lQ RA RR (DSub.comp τ ψ) R (DSub.comp τ ρ)
        (TSub.dsubst τ σ1) (TSub.dsubst τ σ2) := quotRelSem_res hRR τ
    have hRQτ : SemTyAt S lQ
        (((Ty.quot A R).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.quot A R).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        ((QuotPer S RA RR).res (DSub.comp τ ψ)) := by rw [quotPer_res]; exact semTyAt_quot hRAτ hRRτ
    have hR1τ : SemTyAt S lmR
        (((C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (v1'.dsubst τ))
        (((C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (v1'.dsubst τ))
        (RC.res τ) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_left hR')
      rw [Ty.tsubst1_dsubst] at h0
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨Rw1, hRw1⟩ := hC1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRQτ)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hw1))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRw1
    have hEqw1 : Rw1 = RC.res τ :=
      semTyAt_unique_right (semTyAt_mono (Nat.le_max_left lC1 lmR) hRw1)
        (semTyAt_mono (Nat.le_max_right lC1 lmR) hR1τ)
    subst Rw1
    have hL := ihw1 hA hR (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hf)
      (tmEqOk_refl_left heq) (tmEqOk_refl_left htr) (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1)
      hΦτ (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRAτ) (quotRelSem_refl_left hAv hRRτ) hRw1
    have hR2τ : SemTyAt S lmR
        (((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (v2'.dsubst τ))
        (((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (v2'.dsubst τ))
        (RC.res τ) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_right hR')
      rw [Ty.tsubst1_dsubst] at h0
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨Rw2, hRw2⟩ := hC2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRQτ)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hw2))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRw2
    have hEqw2 : Rw2 = RC.res τ :=
      semTyAt_unique_right (semTyAt_mono (Nat.le_max_left lC2 lmR) hRw2)
        (semTyAt_mono (Nat.le_max_right lC2 lmR) hR2τ)
    subst Rw2
    have hRhs := ihw2 hA hR (tyEqOk_refl_right ⟨lC, hC'⟩)
      (tmEqOk_conv (tmEqOk_refl_right hf) hCf)
      (tmEqOk_conv (tmEqOk_refl_right heq) hCeq)
      (tmEqOk_conv (tmEqOk_refl_right htr) hCtr)
      (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2)
      hΦτ (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRAτ) (quotRelSem_refl_right hAv hRRτ) hRw2
    rw [CubPer.res_rel_id] at hL hRhs
    refine ⟨_, _, steps_quotRec hs1, steps_quotRec hs2, ?_, ?_⟩
    · simpa only [quotRec_dsubst_eval, DSub.comp_id, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
        TSub.dsubst_lift, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hL
    · simpa only [quotRec_dsubst_eval, DSub.comp_id, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
        TSub.dsubst_lift, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hRhs
  · -- 6. sym
    intro k ψ v1 v2 _ ih d n Φ Γ A R C1 C2 f1 f2 eq1 eq2 tr1 tr2 hA hR hC hf heq htr ρ σ1 σ2 hΦ hΓ hRA hRR lR RC hRC
    have hCf := tyEqOk_quotInSub hA hR hC
    have hCeq := tyEqOk_quotEqTy hA hR hC hf
    have hCtr := tyEqOk_quotSetTy hA hR hC
    exact (semTyAt_valid hRC).sym (ih hA hR (tyEqOk_sym hC)
      (tmEqOk_conv (tmEqOk_sym hf) hCf)
      (tmEqOk_conv (tmEqOk_sym heq) hCeq)
      (tmEqOk_conv (tmEqOk_sym htr) hCtr)
      ρ σ2 σ1 hΦ (ctxRel_sym hΓ) (semTyAt_sym hRA) (quotRelSem_sym hAv hRR) (semTyAt_sym hRC))
  · -- 7. trans
    intro k ψ v1 v2 v3 hv12 _ ih12 ih23 d n Φ Γ A R C1 C2 f1 f2 eq1 eq2 tr1 tr2 hA hR hC hf heq htr ρ σ1 σ2 hΦ hΓ hRA hRR lR RC hRC
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left hC
    have hRQ : SemTyAt S lQ (((Ty.quot A R).dsubst ρ).tsubst σ1) (((Ty.quot A R).dsubst ρ).tsubst σ2)
        ((QuotPer S RA RR).res ψ) := by rw [quotPer_res]; exact semTyAt_quot hRA hRR
    obtain ⟨Rmid, hRmid⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRQ)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hv12))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid
    have hEq : Rmid = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hRmid)
      (semTyAt_mono (Nat.le_max_right lC1 lR) hRC)
    subst Rmid
    have hR23 : SemTyAt S (max lC1 lR)
        (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 v2)
        (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 v3) RC :=
      semTyAt_trans (semTyAt_mono (Nat.le_max_left lC1 lR) (semTyAt_sym hRmid))
        (semTyAt_mono (Nat.le_max_right lC1 lR) hRC)
    have h1 := ih12 hA hR (tyEqOk_refl_left hC) (tmEqOk_refl_left hf) (tmEqOk_refl_left heq)
      (tmEqOk_refl_left htr) ρ σ1 σ1 hΦ (ctxRel_refl_left hΓ) (semTyAt_refl_left hRA)
      (quotRelSem_refl_left hAv hRR) hRmid
    have h2 := ih23 hA hR hC hf heq htr ρ σ1 σ2 hΦ hΓ hRA hRR hR23
    exact (semTyAt_valid hRC).trans h1 h2

/-! ## 3. Congruence & Computation Rules (`tmEqOk_quotRec_*`) -/

theorem tmEqOk_quotRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)}
    {C1 C2 : Ty d (n + 1)} {f1 f2 : Tm d (n + 1)} {eq1 eq2 tr1 tr2 x1 x2 : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hR : TyOk S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hC : TyEqOk S Φ (.snoc Γ (.quot A R)) C1 C2)
    (hf : TmEqOk S Φ (.snoc Γ A) f1 f2 (C1.tsubst TSub.quotInSub))
    (heq : TmEqOk S Φ Γ eq1 eq2 (quotEqTy A R C1 f1))
    (htr : TmEqOk S Φ Γ tr1 tr2 (quotSetTy A R C1))
    (hx : TmEqOk S Φ Γ x1 x2 (.quot A R)) :
    TmEqOk S Φ Γ (.quotRec C1 f1 eq1 tr1 x1) (.quotRec C2 f2 eq2 tr2 x2) (C1.tsubst1 x1) := by
  obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ l RC hRC
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_sem_of_tyOk hA hR hΦ hΓ
  have hAv := semTyAt_valid hRA
  have hRv : RelPerValid S RA RR := fun {_ _ _ _} ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
  have hx' : QuotRel S RA RR DSub.id ((x1.dsubst ρ).tsubst σ1) ((x2.dsubst ρ).tsubst σ2) :=
    hx hΦ hΓ hQ
  obtain ⟨RC0, hRC0⟩ := hC' hΦ (ctxRel_snoc_ext hΓ hQ hx')
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRC0
  rw [ty_eval_tsubst1, ty_eval_tsubst1] at hRC
  have hEq : RC0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC l) hRC0)
    (semTyAt_mono (Nat.le_max_right lC l) hRC)
  subst RC0
  exact quotRec_ind_ok hAv hRv hx' hA hR ⟨lC, hC'⟩ hf heq htr
    ρ σ1 σ2 hΦ hΓ (by rwa [CubPer.res_id])
    (fun {_} χ {a01 a02 a11 a12} ha0 ha1 => by
      have hId : (RR.res DSub.id).at χ a01 a11 = RR.at χ a01 a11 := by
        ext p τ t1 t2; simp only [RelPer.at, RelPer.res, DSub.comp_id]
      rw [hId]
      exact hRR χ (by rwa [CubPer.res_id] at ha0) (by rwa [CubPer.res_id] at ha1))
    hRC0

theorem tmEqOk_quotRec_quotIn {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n}
    {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr a : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hf : TermOk S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub))
    (ha : TermOk S Φ Γ a A) :
    TmEqOk S Φ Γ (.quotRec C f eq tr (.quotIn a)) (f.tsubst1 a) (C.tsubst1 (.quotIn a)) := by
  obtain ⟨lA, hA'⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ lR RC hRC
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  have ha12 := ha hΦ hΓ hRA
  have hRf : SemTyAt S lR
      (((C.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons ((a.dsubst ρ).tsubst σ1) σ1))
      (((C.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons ((a.dsubst ρ).tsubst σ2) σ2)) RC := by
    rw [ty_eval_quotInSub, ty_eval_quotInSub]
    simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hRC
  have hf12 := hf hΦ (ctxRel_snoc_ext hΓ hRA ha12) hRf
  rw [tm_tsubst_cons, tm_tsubst_cons, ← tm_eval_tsubst1, ← tm_eval_tsubst1] at hf12
  refine (semTyAt_valid hRC).coh_exp_step_left hf12 fun τ => ?_
  rw [tm_eval_tsubst1, Tm.tsubst1_dsubst]
  exact Steps.single (.quotRec_quotIn _ _ _ _ _)

theorem tmEqOk_quotRec_quotEq {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)}
    {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr a0 a1 rel : Tm d n} (r : Dim d)
    (hA : TyOk S Φ Γ A)
    (hR : TyOk S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hC : TyOk S Φ (.snoc Γ (.quot A R)) C)
    (hf : TermOk S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub))
    (heq : TermOk S Φ Γ eq (quotEqTy A R C f))
    (htr : TermOk S Φ Γ tr (quotSetTy A R C))
    (ha0 : TermOk S Φ Γ a0 A)
    (ha1 : TermOk S Φ Γ a1 A)
    (hrel : TermOk S Φ Γ rel (R.tsubst2 a0 a1)) :
    TmEqOk S Φ Γ (.quotRec C f eq tr (.quotEq a0 a1 rel r))
      (quotRecEqReduct eq a0 a1 rel r) (C.tsubst1 (.quotEq a0 a1 rel r)) := by
  have hCong : TermOk S Φ Γ (.quotRec C f eq tr (.quotEq a0 a1 rel r)) (C.tsubst1 (.quotEq a0 a1 rel r)) :=
    tmEqOk_quotRec_cong hA hR hC hf heq htr (tmEqOk_quotEq_cong ha0 ha1 hrel (CofEntails.refl r))
  obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ lR RC hRC
  have hRCv := semTyAt_valid hRC
  have h12 := hCong hΦ hΓ hRC
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_sem_of_tyOk hA hR hΦ hΓ2
  have hAv := semTyAt_valid hRA
  have hRv : RelPerValid S RA RR := fun {_ _ _ _} ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
  let C2' : Ty k 1 := (C.dsubst ρ).tsubst (TSub.lift σ2)
  let f2' : Tm k 1 := (f.dsubst ρ).tsubst (TSub.lift σ2)
  let eq2' : Tm k 0 := (eq.dsubst ρ).tsubst σ2
  let tr2' : Tm k 0 := (tr.dsubst ρ).tsubst σ2
  let a02 : Tm k 0 := (a0.dsubst ρ).tsubst σ2
  let a12 : Tm k 0 := (a1.dsubst ρ).tsubst σ2
  let rel2 : Tm k 0 := (rel.dsubst ρ).tsubst σ2
  let rk : Dim k := r.subst ρ
  have ha0_2 : RA.rel DSub.id a02 a02 := ha0 hΦ hΓ2 hRA
  have ha1_2 : RA.rel DSub.id a12 a12 := ha1 hΦ hΓ2 hRA
  have hRrel2 := hRR DSub.id ha0_2 ha1_2
  rw [Ty.dsubst_id] at hRrel2
  have hrel_2 : (RR.at DSub.id a02 a12).rel DSub.id rel2 rel2 :=
    hrel hΦ hΓ2 (by rw [ty_eval_tsubst2]; exact hRrel2)
  have hΦsh := faceSat_mono DSub.shift hΦ
  have hΓ2sh := ctxRel_res DSub.shift hΓ2
  have hQsh : SemTyAt S lQ
      (((Ty.quot A R).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
      (((Ty.quot A R).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
      ((QuotPer S RA RR).res DSub.shift) := by
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using semTyAt_dsubst DSub.shift hQ
  have hEqSh : ((QuotPer S RA RR).res DSub.shift).rel DSub.id
      (.quotEq a02.dshift a12.dshift rel2.dshift (.var 0))
      (.quotEq a02.dshift a12.dshift rel2.dshift (.var 0)) := by
    rw [CubPer.res_rel, DSub.id_comp]
    have h0 := (hRv ha0_2 ha1_2).res DSub.shift hrel_2
    exact quotEq_ok hAv hRv (.var 0) (hAv.res DSub.shift ha0_2) (hAv.res DSub.shift ha1_2)
      (by simpa only [RelPer.at, DSub.comp_id, Tm.dshift] using h0)
  obtain ⟨R_line, hRL⟩ := hC' hΦsh (ctxRel_snoc_ext hΓ2sh hQsh hEqSh)
  have hLineEq : ∀ (w : Tm (k + 1) 0),
      (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons w (TSub.dsubst DSub.shift σ2)) =
      C2'.dshift.tsubst1 w := fun w => by
    rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
  rw [hLineEq _] at hRL
  have hRLv := semTyAt_valid hRL
  have hRL_r : R_line.res (DSub.single rk) = RC := by
    have h0 := semTyAt_dsubst (DSub.single rk) hRL
    simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
      Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] at h0
    have hRC2 := semTyAt_refl_right hRC
    rw [ty_eval_tsubst1] at hRC2
    exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
      (semTyAt_mono (Nat.le_max_right lC lR) hRC2)
  obtain ⟨leq, hEqTy⟩ := tyEqOk_quotEqTy hA hR ⟨lC, hC'⟩ hf
  obtain ⟨Req, hReq⟩ := hEqTy hΦ hΓ2
  have heq2 : Req.rel DSub.id eq2' eq2' := heq hΦ hΓ2 hReq
  rw [quotEqTy_dsubst, quotEqTy_tsubst] at hReq
  have hp := quotEqTy_apply hReq heq2 hRA ha0_2 ha1_2 hRrel2 hrel_2 hRL
  have hRed : RC.rel DSub.id (quotRecEqReduct eq2' a02 a12 rel2 rk) (quotRecEqReduct eq2' a02 a12 rel2 rk) := by
    have h0 := papp_ok hp rk
    rw [dsubExt_id, ← CubPer.res_rel_id, hRL_r] at h0; exact h0
  have hEq2 : RC.rel DSub.id (.quotRec C2' f2' eq2' tr2' (.quotEq a02 a12 rel2 rk))
      (quotRecEqReduct eq2' a02 a12 rel2 rk) := by
    refine hRCv.coh_exp_left hRed fun {p} τ => ?_
    cases hrt : rk.subst τ with
    | var j =>
      refine ⟨(quotRecEqReduct eq2' a02 a12 rel2 rk).dsubst τ, ?_, hRCv.res τ hRed⟩
      rw [quotRecEqReduct_dsubst]
      simp only [Tm.dsubst, hrt]
      exact Steps.single (.quotRec_quotEq _ _ _ _ _ _ _ j)
    | zero =>
      have hSub : DSub.comp τ (DSub.single rk) = DSub.comp τ (DSub.single .zero) :=
        dsub_comp_single_eq_q τ (by simpa only [Dim.subst_zero] using hrt)
      have hP0 : R_line.rel (DSub.comp τ (DSub.single .zero))
          ((quotRecEqReduct eq2' a02 a12 rel2 rk).dsubst τ) ((f2'.tsubst1 a02).dsubst τ) := by
        have h0 := hRLv.res τ (papp_zero_eq hp)
        simpa only [quotRecEqReduct, Tm.dsubst, Dim.subst_zero, hrt] using h0
      refine ⟨(f2'.tsubst1 a02).dsubst τ, ?_, ?_⟩
      · simp only [Tm.dsubst, hrt, Tm.tsubst1_dsubst]
        exact (steps_quotRec (Steps.single (.quotEq_zero _ _ _))).trans (Steps.single (.quotRec_quotIn _ _ _ _ _))
      · rw [DSub.comp_id, ← hRL_r, CubPer.res_rel, hSub]; exact hRLv.sym hP0
    | one =>
      have hSub : DSub.comp τ (DSub.single rk) = DSub.comp τ (DSub.single .one) :=
        dsub_comp_single_eq_q τ (by simpa only [Dim.subst_one] using hrt)
      have hP1 : R_line.rel (DSub.comp τ (DSub.single .one))
          ((quotRecEqReduct eq2' a02 a12 rel2 rk).dsubst τ) ((f2'.tsubst1 a12).dsubst τ) := by
        have h0 := hRLv.res τ (papp_one_eq hp)
        simpa only [quotRecEqReduct, Tm.dsubst, Dim.subst_one, hrt] using h0
      refine ⟨(f2'.tsubst1 a12).dsubst τ, ?_, ?_⟩
      · simp only [Tm.dsubst, hrt, Tm.tsubst1_dsubst]
        exact (steps_quotRec (Steps.single (.quotEq_one _ _ _))).trans (Steps.single (.quotRec_quotIn _ _ _ _ _))
      · rw [DSub.comp_id, ← hRL_r, CubPer.res_rel, hSub]; exact hRLv.sym hP1
  rw [quotRecEqReduct_dsubst, quotRecEqReduct_tsubst]
  exact hRCv.trans h12 hEq2

set_option maxHeartbeats 1600000 in
theorem tmEqOk_quotRec_quotTrunc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)}
    {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr x y p q : Tm d n} (r s : Dim d)
    (hA : TyOk S Φ Γ A)
    (hR : TyOk S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hC : TyOk S Φ (.snoc Γ (.quot A R)) C)
    (hf : TermOk S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub))
    (heq : TermOk S Φ Γ eq (quotEqTy A R C f))
    (htr : TermOk S Φ Γ tr (quotSetTy A R C))
    (hx : TermOk S Φ Γ x (.quot A R))
    (hy : TermOk S Φ Γ y (.quot A R))
    (hp : TermOk S Φ Γ p (.pathP (Ty.quot A R).dshift x y))
    (hq : TermOk S Φ Γ q (.pathP (Ty.quot A R).dshift x y)) :
    TmEqOk S Φ Γ (.quotRec C f eq tr (.quotTrunc x y p q r s))
      (quotRecTruncReduct C f eq tr x y p q r s) (C.tsubst1 (.quotTrunc x y p q r s)) := by
  have hCong : TermOk S Φ Γ (.quotRec C f eq tr (.quotTrunc x y p q r s)) (C.tsubst1 (.quotTrunc x y p q r s)) :=
    tmEqOk_quotRec_cong hA hR hC hf heq htr
      (tmEqOk_quotTrunc_cong hx hy hp hq (CofEntails.refl r) (CofEntails.refl s))
  obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ lR RC hRC
  have hRCv := semTyAt_valid hRC
  have h12 := hCong hΦ hΓ hRC
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_sem_of_tyOk hA hR hΦ hΓ2
  have hAv := semTyAt_valid hRA
  have hRv : RelPerValid S RA RR := fun {_ _ _ _} ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
  let C2' : Ty k 1 := (C.dsubst ρ).tsubst (TSub.lift σ2)
  let f2' : Tm k 1 := (f.dsubst ρ).tsubst (TSub.lift σ2)
  let eq2' : Tm k 0 := (eq.dsubst ρ).tsubst σ2
  let tr2' : Tm k 0 := (tr.dsubst ρ).tsubst σ2
  let x2 : Tm k 0 := (x.dsubst ρ).tsubst σ2
  let y2 : Tm k 0 := (y.dsubst ρ).tsubst σ2
  let p2 : Tm k 0 := (p.dsubst ρ).tsubst σ2
  let q2 : Tm k 0 := (q.dsubst ρ).tsubst σ2
  let rk : Dim k := r.subst ρ
  let sk : Dim k := s.subst ρ
  let u2 : Tm k 0 := .quotRec C2' f2' eq2' tr2' x2
  let v2 : Tm k 0 := .quotRec C2' f2' eq2' tr2' y2
  let hp2 : Tm k 0 := .plam (.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp p2.dshift (.var 0)))
  let hq2 : Tm k 0 := .plam (.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp q2.dshift (.var 0)))
  have hx2 : (QuotPer S RA RR).rel DSub.id x2 x2 := hx hΦ hΓ2 hQ
  have hy2 : (QuotPer S RA RR).rel DSub.id y2 y2 := hy hΦ hΓ2 hQ
  have hPathQ : SemTyAt S lQ
      (((Ty.pathP (Ty.quot A R).dshift x y).dsubst ρ).tsubst σ2)
      (((Ty.pathP (Ty.quot A R).dshift x y).dsubst ρ).tsubst σ2)
      (PathPPer (QuotPer S RA RR).dshift x2 y2) := by
    have hQsh := semTyAt_dsubst DSub.shift hQ
    have hEqSh : (((Ty.quot A R).dshift.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) =
        (((Ty.quot A R).dsubst ρ).tsubst σ2).dsubst DSub.shift := by
      rw [Ty.dshift, Ty.dsubst_comp, DSub.shift_lift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp]
      rfl
    change SemTyAt S lQ
      (.pathP (((Ty.quot A R).dshift.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) x2 y2)
      (.pathP (((Ty.quot A R).dshift.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) x2 y2)
      (PathPPer (QuotPer S RA RR).dshift x2 y2)
    rw [hEqSh]
    exact semTyAt_pathP hQsh
      (by rw [CubPer.res_rel, DSub.single_shift]; exact hx2)
      (by rw [CubPer.res_rel, DSub.single_shift]; exact hy2)
  have hp2_path : (PathPPer (QuotPer S RA RR).dshift x2 y2).rel DSub.id p2 p2 := hp hΦ hΓ2 hPathQ
  have hq2_path : (PathPPer (QuotPer S RA RR).dshift x2 y2).rel DSub.id q2 q2 := hq hΦ hΓ2 hPathQ
  have hp0 : QuotRel S RA RR DSub.id (.papp p2 .zero) x2 := by
    have h1 := papp_zero_eq hp2_path
    rw [CubPer.dshift, CubPer.res_rel, DSub.single_shift] at h1; exact h1
  have hp1 : QuotRel S RA RR DSub.id (.papp p2 .one) y2 := by
    have h1 := papp_one_eq hp2_path
    rw [CubPer.dshift, CubPer.res_rel, DSub.single_shift] at h1; exact h1
  have hq0 : QuotRel S RA RR DSub.id (.papp q2 .zero) x2 := by
    have h1 := papp_zero_eq hq2_path
    rw [CubPer.dshift, CubPer.res_rel, DSub.single_shift] at h1; exact h1
  have hq1 : QuotRel S RA RR DSub.id (.papp q2 .one) y2 := by
    have h1 := papp_one_eq hq2_path
    rw [CubPer.dshift, CubPer.res_rel, DSub.single_shift] at h1; exact h1
  -- RCx, RCy, u2 ~ u2, v2 ~ v2
  obtain ⟨RCx, hRCx⟩ := hC' hΦ (ctxRel_snoc_ext hΓ2 hQ hx2)
  rw [ty_tsubst_cons] at hRCx
  obtain ⟨RCy, hRCy⟩ := hC' hΦ (ctxRel_snoc_ext hΓ2 hQ hy2)
  rw [ty_tsubst_cons] at hRCy
  have hu2 : RCx.rel DSub.id u2 u2 :=
    (tmEqOk_quotRec_cong hA hR ⟨lC, hC'⟩ hf heq htr hx) hΦ hΓ2 (by rw [ty_eval_tsubst1]; exact hRCx)
  have hv2 : RCy.rel DSub.id v2 v2 :=
    (tmEqOk_quotRec_cong hA hR ⟨lC, hC'⟩ hf heq htr hy) hΦ hΓ2 (by rw [ty_eval_tsubst1]; exact hRCy)
  have hΦsh := faceSat_mono DSub.shift hΦ
  have hΓ2sh := ctxRel_res DSub.shift hΓ2
  have hQsh : SemTyAt S lQ
      (((Ty.quot A R).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
      (((Ty.quot A R).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
      ((QuotPer S RA RR).res DSub.shift) := by
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using semTyAt_dsubst DSub.shift hQ
  have hLineEq : ∀ (w : Tm (k + 1) 0),
      (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons w (TSub.dsubst DSub.shift σ2)) =
      C2'.dshift.tsubst1 w := fun w => by
    rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
  have hRR_id : QuotRelSem S lQ RA RR DSub.id R ρ σ2 σ2 := fun {_} χ {a01 a02 a11 a12} ha0 ha1 => by
    have hId : (RR.res DSub.id).at χ a01 a11 = RR.at χ a01 a11 := by
      ext m τ t1 t2; simp only [RelPer.at, RelPer.res, DSub.comp_id]
    rw [hId]; exact hRR χ (by rwa [CubPer.res_id] at ha0) (by rwa [CubPer.res_id] at ha1)
  have hRA_id : SemTyAt S lQ ((A.dsubst ρ).tsubst σ2) ((A.dsubst ρ).tsubst σ2) (RA.res DSub.id) := by
    rwa [CubPer.res_id]
  have hRAsh : SemTyAt S lQ
      ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
      ((A.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
      (RA.res (DSub.comp DSub.shift DSub.id)) := by
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst DSub.shift hRA_id
  have hRRsh : QuotRelSem S lQ RA RR (DSub.comp DSub.shift DSub.id) R (DSub.comp DSub.shift ρ)
      (TSub.dsubst DSub.shift σ2) (TSub.dsubst DSub.shift σ2) := quotRelSem_res hRR_id DSub.shift
  -- RLp & hhp2
  have hp_sh : ((QuotPer S RA RR).res DSub.shift).rel DSub.id (.papp p2.dshift (.var 0)) (.papp p2.dshift (.var 0)) := by
    have h0 := hp2_path.1 DSub.shift (.var 0)
    simpa only [CubPer.dshift, CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id, DSub.id_comp, Tm.dshift] using h0
  obtain ⟨RLp, hRLp⟩ := hC' hΦsh (ctxRel_snoc_ext hΓ2sh hQsh hp_sh)
  rw [hLineEq _] at hRLp
  have hRLpv := semTyAt_valid hRLp
  have hhp2_body : RLp.rel DSub.id
      (.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp p2.dshift (.var 0)))
      (.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp p2.dshift (.var 0))) := by
    have hp_sh' : QuotRel S RA RR (DSub.comp DSub.shift DSub.id) (.papp p2.dshift (.var 0)) (.papp p2.dshift (.var 0)) := by
      rw [CubPer.res_rel, DSub.id_comp] at hp_sh; rwa [DSub.comp_id]
    have hRLp' : SemTyAt S lC
        (((C.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.lift (TSub.dsubst DSub.shift σ2))).tsubst1 (.papp p2.dshift (.var 0)))
        (((C.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.lift (TSub.dsubst DSub.shift σ2))).tsubst1 (.papp p2.dshift (.var 0)))
        RLp := by
      simpa only [C2', Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using hRLp
    have hCall := quotRec_ind_ok hAv hRv hp_sh' hA hR ⟨lC, hC'⟩ hf heq htr (DSub.comp DSub.shift ρ)
      (TSub.dsubst DSub.shift σ2) (TSub.dsubst DSub.shift σ2) hΦsh hΓ2sh hRAsh hRRsh hRLp'
    simpa only [Ty.dshift, Tm.dshift, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
      Ty.dsubst_comp, Tm.dsubst_comp, TSub.dsubst_lift, C2', f2', eq2', tr2'] using hCall
  have hhp2 : (PathPPer RLp u2 v2).rel DSub.id hp2 hp2 := by
    refine plam_ok hRLpv (by rwa [DSub.lift_id]) ?_ ?_
    · have h0 := semTyAt_dsubst (DSub.single .zero) hRLp
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] at h0
      have hCall := quotRec_ind_ok hAv hRv hp0 hA hR ⟨lC, hC'⟩ hf heq htr ρ σ2 σ2 hΦ hΓ2 hRA_id hRR_id
        (by
          obtain ⟨R0, hR0⟩ := hC' hΦ (ctxRel_snoc_ext hΓ2 hQ hp0)
          rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
          have hE : R0 = RLp.res (DSub.single .zero) := semTyAt_unique_left hR0 h0
          subst R0; exact hR0)
      rw [CubPer.res_rel_id] at hCall
      rw [dsubExt_id, Tm.dsubst_id, quotRec_dshift_dsubst1]
      simpa only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp,
        DSub.single_shift, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] using hCall
    · have h0 := semTyAt_dsubst (DSub.single .one) hRLp
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] at h0
      have hCall := quotRec_ind_ok hAv hRv hp1 hA hR ⟨lC, hC'⟩ hf heq htr ρ σ2 σ2 hΦ hΓ2 hRA_id hRR_id
        (by
          obtain ⟨R1, hR1⟩ := hC' hΦ (ctxRel_snoc_ext hΓ2 hQ hp1)
          rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
          have hE : R1 = RLp.res (DSub.single .one) := semTyAt_unique_left hR1 h0
          subst R1; exact hR1)
      rw [CubPer.res_rel_id] at hCall
      rw [dsubExt_id, Tm.dsubst_id, quotRec_dshift_dsubst1]
      simpa only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp,
        DSub.single_shift, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] using hCall
  -- RLq & hhq2
  have hq_sh : ((QuotPer S RA RR).res DSub.shift).rel DSub.id (.papp q2.dshift (.var 0)) (.papp q2.dshift (.var 0)) := by
    have h0 := hq2_path.1 DSub.shift (.var 0)
    simpa only [CubPer.dshift, CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id, DSub.id_comp, Tm.dshift] using h0
  obtain ⟨RLq, hRLq⟩ := hC' hΦsh (ctxRel_snoc_ext hΓ2sh hQsh hq_sh)
  rw [hLineEq _] at hRLq
  have hRLqv := semTyAt_valid hRLq
  have hhq2_body : RLq.rel DSub.id
      (.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp q2.dshift (.var 0)))
      (.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp q2.dshift (.var 0))) := by
    have hq_sh' : QuotRel S RA RR (DSub.comp DSub.shift DSub.id) (.papp q2.dshift (.var 0)) (.papp q2.dshift (.var 0)) := by
      rw [CubPer.res_rel, DSub.id_comp] at hq_sh; rwa [DSub.comp_id]
    have hRLq' : SemTyAt S lC
        (((C.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.lift (TSub.dsubst DSub.shift σ2))).tsubst1 (.papp q2.dshift (.var 0)))
        (((C.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.lift (TSub.dsubst DSub.shift σ2))).tsubst1 (.papp q2.dshift (.var 0)))
        RLq := by
      simpa only [C2', Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using hRLq
    have hCall := quotRec_ind_ok hAv hRv hq_sh' hA hR ⟨lC, hC'⟩ hf heq htr (DSub.comp DSub.shift ρ)
      (TSub.dsubst DSub.shift σ2) (TSub.dsubst DSub.shift σ2) hΦsh hΓ2sh hRAsh hRRsh hRLq'
    simpa only [Ty.dshift, Tm.dshift, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
      Ty.dsubst_comp, Tm.dsubst_comp, TSub.dsubst_lift, C2', f2', eq2', tr2'] using hCall
  have hhq2 : (PathPPer RLq u2 v2).rel DSub.id hq2 hq2 := by
    refine plam_ok hRLqv (by rwa [DSub.lift_id]) ?_ ?_
    · have h0 := semTyAt_dsubst (DSub.single .zero) hRLq
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] at h0
      have hCall := quotRec_ind_ok hAv hRv hq0 hA hR ⟨lC, hC'⟩ hf heq htr ρ σ2 σ2 hΦ hΓ2 hRA_id hRR_id
        (by
          obtain ⟨R0, hR0⟩ := hC' hΦ (ctxRel_snoc_ext hΓ2 hQ hq0)
          rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
          have hE : R0 = RLq.res (DSub.single .zero) := semTyAt_unique_left hR0 h0
          subst R0; exact hR0)
      rw [CubPer.res_rel_id] at hCall
      rw [dsubExt_id, Tm.dsubst_id, quotRec_dshift_dsubst1]
      simpa only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp,
        DSub.single_shift, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] using hCall
    · have h0 := semTyAt_dsubst (DSub.single .one) hRLq
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
        Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] at h0
      have hCall := quotRec_ind_ok hAv hRv hq1 hA hR ⟨lC, hC'⟩ hf heq htr ρ σ2 σ2 hΦ hΓ2 hRA_id hRR_id
        (by
          obtain ⟨R1, hR1⟩ := hC' hΦ (ctxRel_snoc_ext hΓ2 hQ hq1)
          rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
          have hE : R1 = RLq.res (DSub.single .one) := semTyAt_unique_left hR1 h0
          subst R1; exact hR1)
      rw [CubPer.res_rel_id] at hCall
      rw [dsubExt_id, Tm.dsubst_id, quotRec_dshift_dsubst1]
      simpa only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp,
        DSub.single_shift, Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero] using hCall
  -- R_sq
  let sh2 : DSub (k + 2) k := DSub.comp DSub.shift DSub.shift
  have hQsh2 : SemTyAt S lQ
      (((Ty.quot A R).dsubst (DSub.comp sh2 ρ)).tsubst (TSub.dsubst sh2 σ2))
      (((Ty.quot A R).dsubst (DSub.comp sh2 ρ)).tsubst (TSub.dsubst sh2 σ2))
      ((QuotPer S RA RR).res sh2) := by
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using semTyAt_dsubst sh2 hQ
  have hTruncSh2 : ((QuotPer S RA RR).res sh2).rel DSub.id
      (.quotTrunc x2.dshift.dshift y2.dshift.dshift p2.dshift.dshift q2.dshift.dshift (.var 1) (.var 0))
      (.quotTrunc x2.dshift.dshift y2.dshift.dshift p2.dshift.dshift q2.dshift.dshift (.var 1) (.var 0)) := by
    rw [CubPer.res_rel, DSub.id_comp]
    have hDsh2 : ∀ (t : Tm k 0), t.dshift.dshift = t.dsubst sh2 := fun t => by
      simp only [Tm.dshift, Tm.dsubst_comp, sh2]
    simp only [hDsh2]
    exact quotTrunc_ok hAv hRv (.var 1) (.var 0) (hx2.res hAv hRv sh2) (hy2.res hAv hRv sh2)
      (fun τ s' => by rw [Tm.dsubst_comp]; have h0 := hp2_path.1 (DSub.comp τ sh2) s'; rw [CubPer.dshift, CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id] at h0; exact h0)
      (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp]; simpa only [Tm.dsubst, Dim.subst_zero, DSub.comp_id] using hp0.res hAv hRv (DSub.comp τ sh2))
      (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp]; simpa only [Tm.dsubst, Dim.subst_one, DSub.comp_id] using hp1.res hAv hRv (DSub.comp τ sh2))
      (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp]; simpa only [Tm.dsubst, Dim.subst_zero, DSub.comp_id] using hp0.res hAv hRv (DSub.comp τ sh2))
      (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp]; simpa only [Tm.dsubst, Dim.subst_one, DSub.comp_id] using hp1.res hAv hRv (DSub.comp τ sh2))
      (fun τ s' => by rw [Tm.dsubst_comp]; have h0 := hq2_path.1 (DSub.comp τ sh2) s'; rw [CubPer.dshift, CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id] at h0; exact h0)
      (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp]; simpa only [Tm.dsubst, Dim.subst_zero, DSub.comp_id] using hq0.res hAv hRv (DSub.comp τ sh2))
      (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp]; simpa only [Tm.dsubst, Dim.subst_one, DSub.comp_id] using hq1.res hAv hRv (DSub.comp τ sh2))
      (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp]; simpa only [Tm.dsubst, Dim.subst_zero, DSub.comp_id] using hq0.res hAv hRv (DSub.comp τ sh2))
      (fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp]; simpa only [Tm.dsubst, Dim.subst_one, DSub.comp_id] using hq1.res hAv hRv (DSub.comp τ sh2))
  obtain ⟨R_sq, hRSq⟩ := hC' (faceSat_mono sh2 hΦ) (ctxRel_snoc_ext (ctxRel_res sh2 hΓ2) hQsh2 hTruncSh2)
  have hSqEq : ∀ (w : Tm (k + 2) 0),
      (C.dsubst (DSub.comp sh2 ρ)).tsubst (tsubCons w (TSub.dsubst sh2 σ2)) =
      C2'.dshift.dshift.tsubst1 w := fun w => by
    simp only [C2', ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm,
      Ty.dsubst_comp, tsub_dsubst_comp_q, TSub.dsubst_lift, sh2, DSub.comp_assoc]
  rw [hSqEq _] at hRSq
  have hRSqv := semTyAt_valid hRSq
  have hRSq_rs : R_sq.res (dsubExt (DSub.single rk) sk) = RC := by
    have h0 := semTyAt_dsubst (dsubExt (DSub.single rk) sk) hRSq
    have hSh2 : DSub.comp (dsubExt (DSub.single rk) sk) (DSub.comp DSub.shift DSub.shift) = DSub.id := by
      rw [DSub.comp_assoc, dsubExt_comp_shift, DSub.single_shift]
    have h1 : dsubExt (DSub.single rk) sk (1 : Fin (k + 2)) = rk := by
      have h1' : (1 : Fin (k + 2)) = (0 : Fin (k + 1)).succ :=
        Fin.ext (by show 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega))
      rw [h1']; simp only [dsubExt, DSub.comp, DSub.lift, DSub.single, Fin.cases_succ, Fin.cases_zero,
        Dim.subst_comp, DSub.single_shift, Dim.subst_id]
    simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, hSh2, Ty.dsubst_id,
      Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Dim.subst_var, h1, dsubExt_zero] at h0
    have hRC2 := semTyAt_refl_right hRC
    simp only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] at hRC2
    exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
      (semTyAt_mono (Nat.le_max_right lC lR) hRC2)
  have hRSq_r0 : R_sq.res (DSub.lift (DSub.single .zero)) = RLp := by
    have h0 := semTyAt_dsubst (DSub.lift (DSub.single .zero)) hRSq
    have hSh2 : DSub.comp (DSub.lift (DSub.single (d := k) .zero)) (DSub.comp DSub.shift DSub.shift) = DSub.shift := rfl
    have h1 : DSub.lift (DSub.single .zero) (1 : Fin (k + 2)) = .zero := rfl
    have h0' : DSub.lift (DSub.single .zero) (0 : Fin (k + 2)) = .var 0 := rfl
    simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, hSh2,
      Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Dim.subst_var, h1, h0'] at h0
    have hR0 : ((QuotPer S RA RR).res DSub.shift).rel DSub.id
        (.quotTrunc x2.dshift y2.dshift p2.dshift q2.dshift .zero (.var 0)) (.papp p2.dshift (.var 0)) := by
      rw [CubPer.res_rel, DSub.id_comp]
      exact quotTrunc_r0_eq hAv hRv (by rwa [CubPer.res_rel, DSub.id_comp] at hp_sh)
    obtain ⟨Rm, hRm⟩ := hC' hΦsh (ctxRel_snoc_ext hΓ2sh hQsh hR0)
    rw [hLineEq _, hLineEq _] at hRm
    exact (semTyAt_unique_left hRm h0).symm.trans (semTyAt_unique_left (semTyAt_refl_right hRm) hRLp)
  have hRSq_r1 : R_sq.res (DSub.lift (DSub.single .one)) = RLq := by
    have h0 := semTyAt_dsubst (DSub.lift (DSub.single .one)) hRSq
    have hSh2 : DSub.comp (DSub.lift (DSub.single (d := k) .one)) (DSub.comp DSub.shift DSub.shift) = DSub.shift := rfl
    have h1 : DSub.lift (DSub.single .one) (1 : Fin (k + 2)) = .one := rfl
    have h0' : DSub.lift (DSub.single .one) (0 : Fin (k + 2)) = .var 0 := rfl
    simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, hSh2,
      Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Dim.subst_var, h1, h0'] at h0
    have hR1 : ((QuotPer S RA RR).res DSub.shift).rel DSub.id
        (.quotTrunc x2.dshift y2.dshift p2.dshift q2.dshift .one (.var 0)) (.papp q2.dshift (.var 0)) := by
      rw [CubPer.res_rel, DSub.id_comp]
      exact quotTrunc_r1_eq hAv hRv (by rwa [CubPer.res_rel, DSub.id_comp] at hq_sh)
    obtain ⟨Rm, hRm⟩ := hC' hΦsh (ctxRel_snoc_ext hΓ2sh hQsh hR1)
    rw [hLineEq _, hLineEq _] at hRm
    exact (semTyAt_unique_left hRm h0).symm.trans (semTyAt_unique_left (semTyAt_refl_right hRm) hRLq)
  obtain ⟨ltr, hTrTy⟩ := tyEqOk_quotSetTy hA hR ⟨lC, hC'⟩
  obtain ⟨Rtr, hRtr⟩ := hTrTy hΦ hΓ2
  have htr2 : Rtr.rel DSub.id tr2' tr2' := htr hΦ hΓ2 hRtr
  rw [quotSetTy_dsubst, quotSetTy_tsubst] at hRtr
  have hsq := quotSetTy_apply hRtr htr2 hQ hx2 hy2 hp2_path hq2_path hRCx hRCy hu2 hv2 hRLp hRLq hhp2 hhq2 hRSq
  let app8 := Tm.app (.app (.app (.app (.app (.app (.app (.app tr2' x2) y2) p2) q2) u2) v2) hp2) hq2
  have hsq_r : (PathPPer (R_sq.res (DSub.lift (DSub.single rk))) u2 v2).rel DSub.id
      (.papp app8 rk) (.papp app8 rk) := by
    have h0 := papp_ok hsq rk
    rw [dsubExt_id, ← CubPer.res_rel_id, pathPPer_res] at h0
    simpa only [Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id] using h0
  have hRed : RC.rel DSub.id (quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 rk sk)
      (quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 rk sk) := by
    have h0 := papp_ok hsq_r sk
    rw [dsubExt_id, CubPer.res_rel, dsub_single_comp_lift_single_q, ← CubPer.res_rel_id, hRSq_rs] at h0
    exact h0
  have hEq2 : RC.rel DSub.id (.quotRec C2' f2' eq2' tr2' (.quotTrunc x2 y2 p2 q2 rk sk))
      (quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 rk sk) := by
    refine hRCv.coh_exp_left hRed fun {p} τ => ?_
    cases hrt : rk.subst τ with
    | zero =>
      have hSub : DSub.comp τ (dsubExt (DSub.single rk) sk) =
          DSub.comp (dsubExt τ (sk.subst τ)) (DSub.lift (DSub.single .zero)) := by
        rw [dsubExt_comp, dsubExt, dsubExt, ← DSub.comp_assoc, DSub.lift_comp,
          dsub_comp_single_eq_q (r' := .zero) τ (by simpa only [Dim.subst_zero] using hrt)]
      have hP0 := papp_zero_eq hsq
      rw [← CubPer.res_rel_id, pathPPer_res, hRSq_r0] at hP0
      have hP0_red : RLp.rel (dsubExt τ (sk.subst τ))
          ((quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 rk sk).dsubst τ)
          (.papp (hp2.dsubst τ) (sk.subst τ)) := by
        change RLp.rel (dsubExt τ (sk.subst τ))
          (.papp (.papp (app8.dsubst τ) (rk.subst τ)) (sk.subst τ))
          (.papp (hp2.dsubst τ) (sk.subst τ))
        rw [hrt]
        have h0 := hP0.1 τ (sk.subst τ)
        simpa only [app8, Tm.dsubst, Dim.subst_zero, DSub.comp_id] using h0
      have hRec : RLp.rel (dsubExt τ (sk.subst τ))
          (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (p2.dsubst τ) (sk.subst τ)))
          (.papp (hp2.dsubst τ) (sk.subst τ)) := by
        have hBody : RLp.rel (dsubExt τ (sk.subst τ))
            (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (p2.dsubst τ) (sk.subst τ)))
            (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (p2.dsubst τ) (sk.subst τ))) := by
          have h0 := hRLpv.res (dsubExt τ (sk.subst τ)) hhp2_body
          simpa only [DSub.comp_id, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
            dsubExt_comp_shift, Dim.subst_var, dsubExt_zero] using h0
        have h1 : (RLp.res (dsubExt τ (sk.subst τ))).rel DSub.id
            (.papp (hp2.dsubst τ) (sk.subst τ))
            (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (p2.dsubst τ) (sk.subst τ))) := by
          refine (hRLpv.res_valid (dsubExt τ (sk.subst τ))).coh_exp_step_left
            (by rw [CubPer.res_rel_id]; exact hBody) fun θ => ?_
          have hEq1 : ((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp p2.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 (sk.subst τ) =
              .quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (p2.dsubst τ) (sk.subst τ)) := by
            have hS : DSub.comp (DSub.single (sk.subst τ)) (DSub.comp (DSub.lift τ) DSub.shift) = τ := by
              rw [DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
            simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp, hS,
              Dim.subst_var, DSub.lift, DSub.single, Fin.cases_zero]
          have hStep : Steps S ((Tm.papp (hp2.dsubst τ) (sk.subst τ)).dsubst θ)
              ((((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp p2.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 (sk.subst τ)).dsubst θ) := by
            rw [Tm.dsubst1_dsubst]
            exact Steps.single (.papp_plam _ _)
          rwa [hEq1] at hStep
        rw [CubPer.res_rel_id] at h1
        exact hRLpv.sym h1
      refine ⟨.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (p2.dsubst τ) (sk.subst τ)), ?_, ?_⟩
      · simp only [Tm.dsubst, hrt]; exact steps_quotRec (Steps.single (.quotTrunc_r0 _ _ _ _ _))
      · rw [DSub.comp_id, ← hRSq_rs, CubPer.res_rel, hSub, ← CubPer.res_rel, hRSq_r0]
        exact hRLpv.trans hRec (hRLpv.sym hP0_red)
    | one =>
      have hSub : DSub.comp τ (dsubExt (DSub.single rk) sk) =
          DSub.comp (dsubExt τ (sk.subst τ)) (DSub.lift (DSub.single .one)) := by
        rw [dsubExt_comp, dsubExt, dsubExt, ← DSub.comp_assoc, DSub.lift_comp,
          dsub_comp_single_eq_q (r' := .one) τ (by simpa only [Dim.subst_one] using hrt)]
      have hP1 := papp_one_eq hsq
      rw [← CubPer.res_rel_id, pathPPer_res, hRSq_r1] at hP1
      have hP1_red : RLq.rel (dsubExt τ (sk.subst τ))
          ((quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 rk sk).dsubst τ)
          (.papp (hq2.dsubst τ) (sk.subst τ)) := by
        change RLq.rel (dsubExt τ (sk.subst τ))
          (.papp (.papp (app8.dsubst τ) (rk.subst τ)) (sk.subst τ))
          (.papp (hq2.dsubst τ) (sk.subst τ))
        rw [hrt]
        have h0 := hP1.1 τ (sk.subst τ)
        simpa only [app8, Tm.dsubst, Dim.subst_one, DSub.comp_id] using h0
      have hRec : RLq.rel (dsubExt τ (sk.subst τ))
          (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (q2.dsubst τ) (sk.subst τ)))
          (.papp (hq2.dsubst τ) (sk.subst τ)) := by
        have hBody : RLq.rel (dsubExt τ (sk.subst τ))
            (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (q2.dsubst τ) (sk.subst τ)))
            (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (q2.dsubst τ) (sk.subst τ))) := by
          have h0 := hRLqv.res (dsubExt τ (sk.subst τ)) hhq2_body
          simpa only [DSub.comp_id, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
            dsubExt_comp_shift, Dim.subst_var, dsubExt_zero] using h0
        have h1 : (RLq.res (dsubExt τ (sk.subst τ))).rel DSub.id
            (.papp (hq2.dsubst τ) (sk.subst τ))
            (.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (q2.dsubst τ) (sk.subst τ))) := by
          refine (hRLqv.res_valid (dsubExt τ (sk.subst τ))).coh_exp_step_left
            (by rw [CubPer.res_rel_id]; exact hBody) fun θ => ?_
          have hEq1 : ((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp q2.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 (sk.subst τ) =
              .quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (q2.dsubst τ) (sk.subst τ)) := by
            have hS : DSub.comp (DSub.single (sk.subst τ)) (DSub.comp (DSub.lift τ) DSub.shift) = τ := by
              rw [DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
            simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp, hS,
              Dim.subst_var, DSub.lift, DSub.single, Fin.cases_zero]
          have hStep : Steps S ((Tm.papp (hq2.dsubst τ) (sk.subst τ)).dsubst θ)
              ((((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift (.papp q2.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 (sk.subst τ)).dsubst θ) := by
            rw [Tm.dsubst1_dsubst]
            exact Steps.single (.papp_plam _ _)
          rwa [hEq1] at hStep
        rw [CubPer.res_rel_id] at h1
        exact hRLqv.sym h1
      refine ⟨.quotRec (C2'.dsubst τ) (f2'.dsubst τ) (eq2'.dsubst τ) (tr2'.dsubst τ) (.papp (q2.dsubst τ) (sk.subst τ)), ?_, ?_⟩
      · simp only [Tm.dsubst, hrt]; exact steps_quotRec (Steps.single (.quotTrunc_r1 _ _ _ _ _))
      · rw [DSub.comp_id, ← hRSq_rs, CubPer.res_rel, hSub, ← CubPer.res_rel, hRSq_r1]
        exact hRLqv.trans hRec (hRLqv.sym hP1_red)
    | var i' =>
      cases hst : sk.subst τ with
      | zero =>
        have hSub : DSub.comp τ (dsubExt (DSub.single rk) sk) = DSub.comp τ (dsubExt (DSub.single rk) .zero) :=
          dsub_comp_single_ext_q τ rfl (by simpa only [Dim.subst_zero] using hst)
        have hS0 : R_sq.rel (DSub.comp τ (dsubExt (DSub.single rk) .zero))
            ((quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 rk sk).dsubst τ) (u2.dsubst τ) := by
          have h0 := papp_zero_eq hsq_r
          rw [CubPer.res_rel, dsub_single_comp_lift_single_q] at h0
          have h1 := hRSqv.res τ h0
          change R_sq.rel (DSub.comp τ (dsubExt (DSub.single rk) .zero))
            (.papp (.papp (app8.dsubst τ) (rk.subst τ)) (sk.subst τ)) (u2.dsubst τ)
          rw [hst]
          simpa only [Tm.dsubst, Dim.subst_zero] using h1
        refine ⟨u2.dsubst τ, ?_, ?_⟩
        · simp only [u2, Tm.dsubst, hrt, hst]; exact steps_quotRec (Steps.single (.quotTrunc_s0 _ _ _ _ i'))
        · rw [DSub.comp_id, ← hRSq_rs, CubPer.res_rel, hSub]; exact hRSqv.sym hS0
      | one =>
        have hSub : DSub.comp τ (dsubExt (DSub.single rk) sk) = DSub.comp τ (dsubExt (DSub.single rk) .one) :=
          dsub_comp_single_ext_q τ rfl (by simpa only [Dim.subst_one] using hst)
        have hS1 : R_sq.rel (DSub.comp τ (dsubExt (DSub.single rk) .one))
            ((quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 rk sk).dsubst τ) (v2.dsubst τ) := by
          have h0 := papp_one_eq hsq_r
          rw [CubPer.res_rel, dsub_single_comp_lift_single_q] at h0
          have h1 := hRSqv.res τ h0
          change R_sq.rel (DSub.comp τ (dsubExt (DSub.single rk) .one))
            (.papp (.papp (app8.dsubst τ) (rk.subst τ)) (sk.subst τ)) (v2.dsubst τ)
          rw [hst]
          simpa only [Tm.dsubst, Dim.subst_one] using h1
        refine ⟨v2.dsubst τ, ?_, ?_⟩
        · simp only [v2, Tm.dsubst, hrt, hst]; exact steps_quotRec (Steps.single (.quotTrunc_s1 _ _ _ _ i'))
        · rw [DSub.comp_id, ← hRSq_rs, CubPer.res_rel, hSub]; exact hRSqv.sym hS1
      | var j' =>
        refine ⟨(quotRecTruncReduct C2' f2' eq2' tr2' x2 y2 p2 q2 rk sk).dsubst τ, ?_, hRCv.res τ hRed⟩
        rw [quotRecTruncReduct_dsubst]; simp only [Tm.dsubst, hrt, hst]
        exact Steps.single (.quotRec_quotTrunc _ _ _ _ _ _ _ _ i' j')
  rw [quotRecTruncReduct_dsubst, quotRecTruncReduct_tsubst]
  exact hRCv.trans h12 hEq2

set_option maxHeartbeats 1200000 in
theorem tmEqOk_quotRec_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)}
    {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr : Tm d n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hR : TyOk S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hC : TyOk S Φ (.snoc Γ (.quot A R)) C)
    (hf : TermOk S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub))
    (heq : TermOk S Φ Γ eq (quotEqTy A R C f))
    (htr : TermOk S Φ Γ tr (quotSetTy A R C))
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.quot A.dshift R.dshift))
    (ha : TermOk S Φ Γ a (.quot A R))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) a (.quot A R)) :
    TmEqOk S Φ Γ (.quotRec C f eq tr (.fhcom (.quot A R) r r' φ t a))
      (quotRecFhcomReduct A R C f eq tr r r' φ t a) (C.tsubst1 (.fhcom (.quot A R) r r' φ t a)) := by
  have hFhcom : TermOk S Φ Γ (.fhcom (.quot A R) r r' φ t a) (.quot A R) :=
    tmEqOk_fhcom_cong rfl rfl (tyEqOk_quot hA hR) (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht ha hbd
  have hCong : TermOk S Φ Γ (.quotRec C f eq tr (.fhcom (.quot A R) r r' φ t a))
      (C.tsubst1 (.fhcom (.quot A R) r r' φ t a)) :=
    tmEqOk_quotRec_cong hA hR hC hf heq htr hFhcom
  obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ lR RC hRC
  have hRCv := semTyAt_valid hRC
  have h12 := hCong hΦ hΓ hRC
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_sem_of_tyOk hA hR hΦ hΓ2
  have hAv := semTyAt_valid hRA
  have hRv : RelPerValid S RA RR := fun {_ _ _ _} ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
  let A2' : Ty k 0 := (A.dsubst ρ).tsubst σ2
  let R2' : Ty k 2 := (R.dsubst ρ).tsubst (TSub.lift2 σ2)
  let C2' : Ty k 1 := (C.dsubst ρ).tsubst (TSub.lift σ2)
  let f2' : Tm k 1 := (f.dsubst ρ).tsubst (TSub.lift σ2)
  let eq2' : Tm k 0 := (eq.dsubst ρ).tsubst σ2
  let tr2' : Tm k 0 := (tr.dsubst ρ).tsubst σ2
  let t2 : Tm (k + 1) 0 := (t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  let a2 : Tm k 0 := (a.dsubst ρ).tsubst σ2
  let rk : Dim k := r.subst ρ
  let rk' : Dim k := r'.subst ρ
  let φk : Cof k := φ.dsubst ρ
  have ha2 : QuotRel S RA RR DSub.id a2 a2 := ha hΦ hΓ2 hQ
  have ht2 : ∀ {p : Nat} (τ : DSub p k) (s : Dim p), CofSat τ φk →
      QuotRel S RA RR (DSub.comp τ DSub.id) (t2.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) := by
    intro p τ s hτ
    have hΦ' : FaceSat (dsubExt (DSub.comp τ ρ) s) (φ.dshift :: Φ.dshift) := by
      refine faceSat_cons ?_ fun ψ hψ => ?_
      · rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]; rwa [cofSat_dsubst] at hτ
      · obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
        rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]
        exact faceSat_mono τ hΦ χ hχ
    have hΓ' : CtxRel S Γ.dshift (dsubExt (DSub.comp τ ρ) s) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) := by
      rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact ctxRel_res τ hΓ2
    have hQτ : SemTyAt S lQ
        (((Ty.quot A.dshift R.dshift).dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2))
        (((Ty.quot A.dshift R.dshift).dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2))
        ((QuotPer S RA RR).res τ) := by
      have h0 := semTyAt_dsubst τ hQ
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at h0
      simpa only [Ty.dsubst, Ty.tsubst, Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using h0
    have h0 := ht hΦ' hΓ' hQτ
    have hE : (t.dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2) = t2.dsubst (dsubExt τ s) := by
      rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, dsubExt_comp_lift]
      congr 1; funext x
      simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsub_dsubExt_comp_shift]
    rw [hE, CubPer.res_rel, DSub.id_comp] at h0
    rwa [DSub.comp_id]
  have hbd2 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      QuotRel S RA RR (DSub.comp τ DSub.id) ((t2.dsubst1 rk).dsubst τ) (a2.dsubst τ) := by
    intro p τ hτ
    have hQτ : SemTyAt S lQ
        (((Ty.quot A R).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        (((Ty.quot A R).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        ((QuotPer S RA RR).res τ) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using semTyAt_dsubst τ hQ
    have h0 := hbd (faceSat_cons (by rwa [cofSat_dsubst] at hτ) (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hQτ
    rw [CubPer.res_rel, DSub.id_comp] at h0
    have hE1 : ((t.dsubst1 r).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2) = (t2.dsubst1 rk).dsubst τ := by
      rw [tm_eval_dsubst1, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
        DSub.lift_comp, Dim.subst_comp]
      congr 1; congr 1; funext x
      simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.shift_lift]
    have hE2 : (a.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2) = a2.dsubst τ := by
      rw [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm]
    rw [hE1, hE2] at h0; rwa [DSub.comp_id]
  let fill2 : Tm (k + 1) 0 := fhcomFill (.quot A2' R2') rk φk t2 a2
  have hFill : QuotRel S RA RR (DSub.comp DSub.shift DSub.id) fill2 fill2 :=
    fhcomFill_quot_ok hAv hRv (fun _ => Iff.rfl) ht2 ha2 hbd2
  have hΦsh := faceSat_mono DSub.shift hΦ
  have hΓ2sh := ctxRel_res DSub.shift hΓ2
  have hQsh : SemTyAt S lQ
      (((Ty.quot A R).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
      (((Ty.quot A R).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
      ((QuotPer S RA RR).res DSub.shift) := by
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using semTyAt_dsubst DSub.shift hQ
  obtain ⟨RC_line, hC_line⟩ := hC' hΦsh (ctxRel_snoc_ext hΓ2sh hQsh
    (by rw [CubPer.res_rel, DSub.id_comp]; rwa [DSub.comp_id] at hFill))
  have hLineEq : ∀ (u : Tm (k + 1) 0),
      (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons u (TSub.dsubst DSub.shift σ2)) =
      C2'.dshift.tsubst1 u := fun u => by
    rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
  rw [hLineEq fill2] at hC_line
  have hRC_r' : RC_line.res (DSub.single rk') = RC := by
    have h0 := semTyAt_dsubst (DSub.single rk') hC_line
    simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
    rw [← Tm.dsubst1, fhcomFill_quot_dsubst1] at h0
    have hRC2 := semTyAt_refl_right hRC
    rw [ty_eval_tsubst1] at hRC2
    exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
      (semTyAt_mono (Nat.le_max_right lC lR) hRC2)
  have hRA_id : SemTyAt S lQ ((A.dsubst ρ).tsubst σ2) ((A.dsubst ρ).tsubst σ2) (RA.res DSub.id) := by rwa [CubPer.res_id]
  have hRR_id : QuotRelSem S lQ RA RR DSub.id R ρ σ2 σ2 := fun {_} χ {a01 a02 a11 a12} ha0 ha1 => by
    have hId : (RR.res DSub.id).at χ a01 a11 = RR.at χ a01 a11 := by
      ext m τ t1 t2; simp only [RelPer.at, RelPer.res, DSub.comp_id]
    rw [hId]; exact hRR χ (by rwa [CubPer.res_id] at ha0) (by rwa [CubPer.res_id] at ha1)
  have hTube : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      RC_line.rel (DSub.lift τ)
        ((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift t2).dsubst (DSub.lift τ))
        ((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift t2).dsubst (DSub.lift τ)) := by
    intro p τ hτ
    have hθ : QuotRel S RA RR (DSub.comp (DSub.comp DSub.shift τ) DSub.id)
        (t2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) := by
      simpa only [dsubExt_shift_var0_q] using ht2 (DSub.comp DSub.shift τ) (.var 0) (cofSat_mono DSub.shift τ φk hτ)
    have hLineτ : SemTyAt S lC
        ((C2'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill2.dsubst (DSub.lift τ)))
        ((C2'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill2.dsubst (DSub.lift τ)))
        (RC_line.res (DSub.lift τ)) := by
      simpa only [Ty.tsubst1_dsubst] using semTyAt_dsubst (DSub.lift τ) hC_line
    have hFill_t : QuotRel S RA RR (DSub.comp DSub.shift (DSub.comp τ DSub.id))
        (fill2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) :=
      fhcomFill_quot_face hAv hRv τ hτ (by rw [DSub.comp_assoc]; exact hθ) hbd2
    have hΦt := faceSat_mono (DSub.comp DSub.shift τ) hΦ
    have hΓt := ctxRel_res (DSub.comp DSub.shift τ) hΓ2
    have hRAt : SemTyAt S lQ
        ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
        ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
        (RA.res (DSub.comp (DSub.comp DSub.shift τ) DSub.id)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.comp DSub.shift τ) hRA_id
    have hRRt : QuotRelSem S lQ RA RR (DSub.comp (DSub.comp DSub.shift τ) DSub.id) R
        (DSub.comp (DSub.comp DSub.shift τ) ρ)
        (TSub.dsubst (DSub.comp DSub.shift τ) σ2) (TSub.dsubst (DSub.comp DSub.shift τ) σ2) :=
      quotRelSem_res hRR_id (DSub.comp DSub.shift τ)
    have hRQt : SemTyAt S lQ
        (((Ty.quot A R).dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
        (((Ty.quot A R).dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
        ((QuotPer S RA RR).res (DSub.comp (DSub.comp DSub.shift τ) DSub.id)) := by
      rw [quotPer_res]; exact semTyAt_quot hRAt hRRt
    have hC_eq : C2'.dshift.dsubst (DSub.lift τ) =
        (C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
          (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ2)) := by
      rw [Ty.dshift, Ty.tsubst_dsubst_comm, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, Ty.dsubst_comp,
        tsub_dsubst_comp_q, DSub.shift_lift, TSub.dsubst_lift]
    rw [hC_eq] at hLineτ
    obtain ⟨Rt, hRt⟩ := hC' hΦt (ctxRel_snoc_ext hΓt hRQt
      (by rw [CubPer.res_rel, DSub.id_comp, ← DSub.comp_assoc]; exact hFill_t))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRt
    have hEq1 : Rt = RC_line.res (DSub.lift τ) := semTyAt_unique_left hRt hLineτ
    subst Rt
    have hCall := quotRec_ind_ok hAv hRv hθ hA hR ⟨lC, hC'⟩ hf heq htr
      (DSub.comp (DSub.comp DSub.shift τ) ρ)
      (TSub.dsubst (DSub.comp DSub.shift τ) σ2) (TSub.dsubst (DSub.comp DSub.shift τ) σ2)
      hΦt hΓt hRAt hRRt (semTyAt_refl_right hRt)
    rw [CubPer.res_rel_id] at hCall
    simpa only [C2', f2', eq2', tr2', quotRec_dshift_dsubst_lift] using hCall
  have hCap : RC_line.rel (DSub.single rk) (.quotRec C2' f2' eq2' tr2' a2) (.quotRec C2' f2' eq2' tr2' a2) := by
    have hLine_r : SemTyAt S lC (C2'.tsubst1 (fill2.dsubst1 rk)) (C2'.tsubst1 (fill2.dsubst1 rk))
        (RC_line.res (DSub.single rk)) := by
      simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] using
        semTyAt_dsubst (DSub.single rk) hC_line
    obtain ⟨Ra, hRa⟩ := hC' hΦ (ctxRel_snoc_ext hΓ2 hQ
      (fhcomFill_quot_at_r (A := A2') (R := R2') (r := rk) (φ := φk) (t := t2) hAv hRv ha2))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa
    have hEq1 : Ra = RC_line.res (DSub.single rk) := semTyAt_unique_left hRa hLine_r
    subst Ra
    have hCall := quotRec_ind_ok hAv hRv ha2 hA hR ⟨lC, hC'⟩ hf heq htr ρ σ2 σ2 hΦ hΓ2 hRA_id hRR_id
      (semTyAt_refl_right hRa)
    simpa only [CubPer.res_rel_id] using hCall
  have hCompat : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      RC_line.rel (DSub.comp τ (DSub.single rk))
        (((Tm.quotRec C2'.dshift f2'.dshift eq2'.dshift tr2'.dshift t2).dsubst1 rk).dsubst τ)
        ((Tm.quotRec C2' f2' eq2' tr2' a2).dsubst τ) := by
    intro p τ hτ
    have hLine_rτ : SemTyAt S lC
        ((C2'.dsubst τ).tsubst1 ((fill2.dsubst1 rk).dsubst τ))
        ((C2'.dsubst τ).tsubst1 ((fill2.dsubst1 rk).dsubst τ))
        (RC_line.res (DSub.comp τ (DSub.single rk))) := by
      have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single rk)) hC_line
      simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
        DSub.single_shift, DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h0
    have hC2_eq : C2'.dsubst τ = (C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2)) := by
      simp only [C2', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
    rw [hC2_eq] at hLine_rτ
    have hΦτ := faceSat_mono τ hΦ
    have hΓ2τ := ctxRel_res τ hΓ2
    have hRA2τ : SemTyAt S lQ ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res (DSub.comp τ DSub.id)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ hRA_id
    have hRR2τ : QuotRelSem S lQ RA RR (DSub.comp τ DSub.id) R (DSub.comp τ ρ)
        (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) := quotRelSem_res hRR_id τ
    have hRQ2τ : SemTyAt S lQ
        (((Ty.quot A R).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        (((Ty.quot A R).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        ((QuotPer S RA RR).res (DSub.comp τ DSub.id)) := by rw [quotPer_res]; exact semTyAt_quot hRA2τ hRR2τ
    obtain ⟨Ra, hRa⟩ := hC' hΦτ (ctxRel_snoc_ext hΓ2τ hRQ2τ
      (by rw [CubPer.res_rel, DSub.id_comp]; exact (fhcomFill_quot_at_r (A := A2') (R := R2') (r := rk) (φ := φk) (t := t2) hAv hRv ha2).res hAv hRv τ))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa
    have hEq1 : Ra = RC_line.res (DSub.comp τ (DSub.single rk)) := semTyAt_unique_left hRa hLine_rτ
    subst Ra
    obtain ⟨Rta, hRta⟩ := hC' hΦτ (ctxRel_snoc_ext hΓ2τ hRQ2τ (by rw [CubPer.res_rel, DSub.id_comp]; exact hbd2 τ hτ))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRta
    have hEq2 : Rta = RC_line.res (DSub.comp τ (DSub.single rk)) := semTyAt_unique_right hRta (semTyAt_refl_right hRa)
    subst Rta
    have hCall := quotRec_ind_ok hAv hRv (hbd2 τ hτ) hA hR ⟨lC, hC'⟩ hf heq htr
      (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) hΦτ hΓ2τ hRA2τ hRR2τ hRta
    rw [CubPer.res_rel_id] at hCall
    simpa only [quotRec_dshift_dsubst1, C2', f2', eq2', tr2', quotRec_dsubst_eval] using hCall
  have hRed : RC_line.rel (DSub.single rk')
      (quotRecFhcomReduct A2' R2' C2' f2' eq2' tr2' rk rk' φk t2 a2)
      (quotRecFhcomReduct A2' R2' C2' f2' eq2' tr2' rk rk' φk t2 a2) :=
    KanTy.com hC_line (semTyAt_kanTy lC hC_line) rk rk' φk φk _ _ _ _ (fun _ => Iff.rfl) hTube hCap hCompat
  have hEq2 := quotRec_fhcom_step_left hC_line hRed hCap hTube hCompat
  rw [← CubPer.res_rel_id, hRC_r'] at hEq2
  rw [quotRecFhcomReduct_dsubst, quotRecFhcomReduct_tsubst]
  exact hRCv.trans h12 hEq2

end Feijoa.Model
