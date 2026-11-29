import Feijoa.Model.Presheaf

/-!
# Open-Dimension Operational Semantics & Cofibration Satisfaction (`Feijoa.Model.Step`)

Defines:
1. Cube satisfaction semantics (`CofSat`, `cofSatBool`, `cofEvalId`, `FaceSat`) and
   soundness of declarative Cartesian cofibration entailment (`cofEntails_models`),
   kept self-contained inside `Feijoa.Model` so `Model` stays independent of `Kernel`.
2. Deterministic open-dimension term-closed weak-head reduction
   `Step S : {d : Nat} → Tm d 0 → Tm d 0 → Prop` and type weak-head reduction
   `TyStep S : {d : Nat} → Ty d 0 → Ty d 0 → Prop` for full Fragment `F3`
   (unfolding both `defDecl` and `opaqueDecl` bodies under assumption-free signatures,
   plus `split`, `fhcom`, `com` across all 10 type formers including `comGlueReduct`
   and `comUReduct`, `cGlue`, `glueTm`, `unglue`, `El`, `lift`, and `Glue` face rules).
3. Mutual determinism (`step_det`, `tyStep_det`), confluence (`steps_det_nf`,
   `steps_expand_iff`, `tySteps_det_nf`, `tySteps_expand_iff`), signature monotonicity,
   evaluation-context congruences, and open-dimension canonical natural evaluation
   `EvalNatK`.

All proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Cube Cofibration Satisfaction (`CofSat`, `cofEvalId`, `FaceSat`) -/

/-- Satisfaction of a Cartesian cofibration `φ : Cof d` at a cube map `ρ : DSub k d`. -/
def CofSat {k d : Nat} (ρ : DSub k d) : Cof d → Prop
  | .ceq r s => r.subst ρ = s.subst ρ
  | .cor a b => CofSat ρ a ∨ CofSat ρ b
  | .cand a b => CofSat ρ a ∧ CofSat ρ b
  | .call a => CofSat (DSub.lift ρ) a

/-- Constructive boolean evaluator for `CofSat ρ φ` (uses `DecidableEq (Dim k)`). -/
def cofSatBool {k d : Nat} (ρ : DSub k d) : Cof d → Bool
  | .ceq r s => decide (r.subst ρ = s.subst ρ)
  | .cor a b => cofSatBool ρ a || cofSatBool ρ b
  | .cand a b => cofSatBool ρ a && cofSatBool ρ b
  | .call a => cofSatBool (DSub.lift ρ) a

theorem cofSatBool_iff {k d : Nat} (ρ : DSub k d) :
    ∀ (φ : Cof d), cofSatBool ρ φ = true ↔ CofSat ρ φ
  | .ceq r s => by simp [cofSatBool, CofSat]
  | .cor a b => by
      simp only [cofSatBool, CofSat, Bool.or_eq_true, cofSatBool_iff ρ a, cofSatBool_iff ρ b]
  | .cand a b => by
      simp only [cofSatBool, CofSat, Bool.and_eq_true, cofSatBool_iff ρ a, cofSatBool_iff ρ b]
  | .call a => by
      simp only [cofSatBool, CofSat, cofSatBool_iff (DSub.lift ρ) a]

/-- Constructive boolean evaluator for `CofSat DSub.id φ` at arbitrary dimension `d`. -/
def cofEvalId {d : Nat} (φ : Cof d) : Bool :=
  cofSatBool DSub.id φ

theorem cofEvalId_iff {d : Nat} (φ : Cof d) : cofEvalId φ = true ↔ CofSat DSub.id φ :=
  cofSatBool_iff DSub.id φ

theorem cofEvalId_false_iff {d : Nat} (φ : Cof d) : cofEvalId φ = false ↔ ¬ CofSat DSub.id φ := by
  rw [← cofEvalId_iff]; cases cofEvalId φ <;> simp

theorem cofSat_dsubst {m k d : Nat} (τ : DSub m k) (ρ : DSub k d) :
    ∀ (a : Cof d), CofSat τ (a.dsubst ρ) ↔ CofSat (DSub.comp τ ρ) a
  | .ceq r s => by simp [CofSat, Cof.dsubst, Dim.subst_comp]
  | .cor a b => by simp [CofSat, Cof.dsubst, cofSat_dsubst τ ρ a, cofSat_dsubst τ ρ b]
  | .cand a b => by simp [CofSat, Cof.dsubst, cofSat_dsubst τ ρ a, cofSat_dsubst τ ρ b]
  | .call a => by
      simp [CofSat, Cof.dsubst, cofSat_dsubst (DSub.lift τ) (DSub.lift ρ) a, DSub.lift_comp]

theorem cofEvalId_dsubst_iff {k d : Nat} (ρ : DSub k d) (φ : Cof d) :
    cofEvalId (φ.dsubst ρ) = true ↔ CofSat ρ φ := by
  rw [cofEvalId_iff, cofSat_dsubst, DSub.id_comp]

theorem cofEvalId_dsubst_false_iff {k d : Nat} (ρ : DSub k d) (φ : Cof d) :
    cofEvalId (φ.dsubst ρ) = false ↔ ¬ CofSat ρ φ := by
  rw [cofEvalId_false_iff, cofSat_dsubst, DSub.id_comp]

theorem cofSat_mono {m k d : Nat} (τ : DSub m k) (ρ : DSub k d) :
    ∀ (a : Cof d), CofSat ρ a → CofSat (DSub.comp τ ρ) a
  | .ceq r s, h => by
      simp only [CofSat] at h ⊢
      rw [← Dim.subst_comp, ← Dim.subst_comp, h]
  | .cor a b, h =>
      h.elim (fun ha => Or.inl (cofSat_mono τ ρ a ha))
             (fun hb => Or.inr (cofSat_mono τ ρ b hb))
  | .cand a b, h => ⟨cofSat_mono τ ρ a h.1, cofSat_mono τ ρ b h.2⟩
  | .call a, h => by
      simp only [CofSat] at h ⊢
      rw [← DSub.lift_comp]
      exact cofSat_mono (DSub.lift τ) (DSub.lift ρ) a h

theorem cofSat_id_mono {m d : Nat} (τ : DSub m d) {a : Cof d}
    (h : CofSat DSub.id a) : CofSat τ a := by
  have h1 := cofSat_mono τ DSub.id a h
  rwa [DSub.comp_id] at h1

/-- Cube map `ρ : DSub k d` satisfies every hypothesis in face context `Φ`. -/
def FaceSat {k d : Nat} (ρ : DSub k d) (Φ : FaceCtx d) : Prop :=
  ∀ φ ∈ Φ, CofSat ρ φ

theorem faceSat_nil {k d : Nat} (ρ : DSub k d) : FaceSat ρ ([] : FaceCtx d) :=
  fun _ h => nomatch h

theorem faceSat_mono {m k d : Nat} (τ : DSub m k) {ρ : DSub k d} {Φ : FaceCtx d}
    (h : FaceSat ρ Φ) : FaceSat (DSub.comp τ ρ) Φ :=
  fun φ hmem => cofSat_mono τ ρ φ (h φ hmem)

theorem faceSat_dshift {k d : Nat} {ρ : DSub k d} {Φ : FaceCtx d}
    (h : FaceSat ρ Φ) : FaceSat (DSub.lift ρ) Φ.dshift := by
  intro c hc
  rw [FaceCtx.dshift, List.mem_map] at hc
  rcases hc with ⟨y, hy, rfl⟩
  rw [Cof.dshift, cofSat_dsubst, DSub.shift_lift]
  exact cofSat_mono DSub.shift ρ y (h y hy)

theorem faceSat_cons {k d : Nat} {ρ : DSub k d} {φ : Cof d} {Φ : FaceCtx d}
    (hφ : CofSat ρ φ) (hΦ : FaceSat ρ Φ) : FaceSat ρ (φ :: Φ) := by
  intro c hc
  cases hc with
  | head => exact hφ
  | tail _ ht => exact hΦ c ht

theorem faceSat_dsubst_iff {k d1 d : Nat} (ρ : DSub k d1) (τ : DSub d1 d) (Φ : FaceCtx d) :
    FaceSat ρ (FaceCtx.dsubst τ Φ) ↔ FaceSat (DSub.comp ρ τ) Φ := by
  constructor
  · intro h φ hφ
    have hmem : φ.dsubst τ ∈ FaceCtx.dsubst τ Φ := List.mem_map.mpr ⟨φ, hφ, rfl⟩
    exact (cofSat_dsubst ρ τ φ).mp (h _ hmem)
  · intro h ψ hψ
    rcases List.mem_map.mp hψ with ⟨φ, hφ, rfl⟩
    exact (cofSat_dsubst ρ τ φ).mpr (h φ hφ)

theorem faceSat_dshift_iff {k d : Nat} (ρ : DSub k (d + 1)) (Φ : FaceCtx d) :
    FaceSat ρ Φ.dshift ↔ FaceSat (DSub.comp ρ DSub.shift) Φ :=
  faceSat_dsubst_iff ρ DSub.shift Φ

/-- Declarative Cartesian cofibration entailment is sound for `CofSat`. -/
theorem cofEntails_models {d : Nat} {Φ : FaceCtx d} {a : Cof d} (h : CofEntails Φ a) :
    ∀ {k : Nat} (ρ : DSub k d), FaceSat ρ Φ → CofSat ρ a := by
  induction h with
  | hyp hm => intro _ ρ hΦ; exact hΦ _ hm
  | or_l _ ih => intro _ ρ hΦ; exact Or.inl (ih ρ hΦ)
  | or_r _ ih => intro _ ρ hΦ; exact Or.inr (ih ρ hΦ)
  | or_elim _ _ _ ih1 ih2 ih3 =>
      intro _ ρ hΦ
      rcases ih3 ρ hΦ with ha | hb
      · exact ih1 ρ (faceSat_cons ha hΦ)
      · exact ih2 ρ (faceSat_cons hb hΦ)
  | and_intro _ _ ih1 ih2 => intro _ ρ hΦ; exact ⟨ih1 ρ hΦ, ih2 ρ hΦ⟩
  | and_elim _ _ ih1 ih2 =>
      intro _ ρ hΦ
      obtain ⟨ha, hb⟩ := ih1 ρ hΦ
      exact ih2 ρ (faceSat_cons hb (faceSat_cons ha hΦ))
  | all_intro _ ih =>
      intro _ ρ hΦ
      exact ih (DSub.lift ρ) (faceSat_dshift hΦ)
  | all_elim r _ ih =>
      intro _ ρ hΦ
      have hall := ih ρ hΦ
      rw [Cof.dsubst1, cofSat_dsubst, ← DSub.single_lift]
      exact cofSat_mono (DSub.single (r.subst ρ)) (DSub.lift ρ) _ hall
  | absurd _ ih =>
      intro _ ρ hΦ
      exact False.elim (by cases ih ρ hΦ)
  | refl _ => intro _ _ _; rfl
  | transport a r s _ _ ih1 ih2 =>
      intro _ ρ hΦ
      have heq : r.subst ρ = s.subst ρ := ih1 ρ hΦ
      have hr := ih2 ρ hΦ
      rw [Cof.dsubst1, cofSat_dsubst, ← DSub.single_lift] at hr ⊢
      rwa [← heq]
  | all_fresh r _ ih =>
      intro _ ρ hΦ
      rcases ih ρ hΦ with heq | ha
      · simp only [CofSat, Dim.subst, DSub.lift, Fin.cases_zero] at heq
        have hne : r.dshift.subst (DSub.lift ρ) ≠ .var 0 :=
          Dim.lift_subst_neq0 ρ (by cases r <;> rfl)
        exact absurd heq.symm hne
      · exact ha

theorem cofEq_models {d : Nat} {Φ : FaceCtx d} {a b : Cof d} (h : CofEq Φ a b)
    {k : Nat} (ρ : DSub k d) (hΦ : FaceSat ρ Φ) : CofSat ρ a ↔ CofSat ρ b :=
  ⟨fun ha => cofEntails_models h.1 ρ (faceSat_cons ha hΦ),
   fun hb => cofEntails_models h.2 ρ (faceSat_cons hb hΦ)⟩

theorem dsub00_eq_id (σ : DSub 0 0) : σ = DSub.id := by
  funext i; exact Fin.elim0 i

/-! ## 2. Open-Dimension Weak-Head Term & Type Reduction (`Step`, `TyStep`) -/

mutual
  /-- One-step deterministic weak-head reduction on open-dimension, term-closed `F3` terms
      (unfolding both transparent and opaque definitions in the semantic model). -/
  inductive Step (S : Sig) : {d : Nat} → Tm d 0 → Tm d 0 → Prop where
    | const_def {d : Nat} {c : DeclId} {ls : List Lvl} {A : Ty 0 0} {body : Tm 0 0} {u : Nat} :
        S.lookup c = some ⟨A, .defDecl body, u⟩ →
        ls.length = u →
        Step S (d := d) (.const c ls) (body.lsubst ls).closedShift
    | const_opaque {d : Nat} {c : DeclId} {ls : List Lvl} {A : Ty 0 0} {body : Tm 0 0} {u : Nat} :
        S.lookup c = some ⟨A, .opaqueDecl body, u⟩ →
        ls.length = u →
        Step S (d := d) (.const c ls) (body.lsubst ls).closedShift
    | ann {d : Nat} (t : Tm d 0) (A : Ty d 0) :
        Step S (.ann t A) t
    | boolRec_true {d : Nat} (C : Ty d 1) (u0 u1 : Tm d 0) :
        Step S (.boolRec C .true u0 u1) u0
    | boolRec_false {d : Nat} (C : Ty d 1) (u0 u1 : Tm d 0) :
        Step S (.boolRec C .false u0 u1) u1
    | natLit_zero {d : Nat} : Step S (d := d) (.natLit 0) .zero
    | natLit_succ {d : Nat} (k : Nat) : Step S (d := d) (.natLit (k + 1)) (.succ (.natLit k))
    | natRec_zero {d : Nat} (C : Ty d 1) (z : Tm d 0) (s : Tm d 2) :
        Step S (.natRec C z s .zero) z
    | natRec_succ {d : Nat} (C : Ty d 1) (z : Tm d 0) (s : Tm d 2) (t : Tm d 0) :
        Step S (.natRec C z s (.succ t)) (s.tsubst2 t (.natRec C z s t))
    | sumRec_inl {d : Nat} (C : Ty d 1) (u v : Tm d 1) (a : Tm d 0) :
        Step S (.sumRec C u v (.inl a)) (u.tsubst1 a)
    | sumRec_inr {d : Nat} (C : Ty d 1) (u v : Tm d 1) (b : Tm d 0) :
        Step S (.sumRec C u v (.inr b)) (v.tsubst1 b)
    | listRec_nil {d : Nat} (C : Ty d 1) (z : Tm d 0) (c : Tm d 3) :
        Step S (.listRec C z c .nil) z
    | listRec_cons {d : Nat} (C : Ty d 1) (z : Tm d 0) (c : Tm d 3) (h t : Tm d 0) :
        Step S (.listRec C z c (.cons h t)) (c.tsubst3 h t (.listRec C z c t))
    | loop_zero {d : Nat} : Step S (d := d) (.loop .zero) .base
    | loop_one {d : Nat} : Step S (d := d) (.loop .one) .base
    | s1Rec_base {d : Nat} (C : Ty d 1) (b : Tm d 0) (l : Tm (d + 1) 0) :
        Step S (.s1Rec C b l .base) b
    | s1Rec_loop {d : Nat} (C : Ty d 1) (b : Tm d 0) (l : Tm (d + 1) 0) (i : Fin d) :
        Step S (.s1Rec C b l (.loop (.var i))) (l.dsubst1 (.var i))
    | s1Rec_com {d : Nat} (C : Ty d 1) (b : Tm d 0) (l : Tm (d + 1) 0)
        (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (a : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.s1Rec C b l (.com .s1 r r' φ t a)) (s1RecFhcomReduct C b l r r' φ t a)
    | merid_zero {d : Nat} (a : Tm d 0) : Step S (.merid a .zero) .north
    | merid_one {d : Nat} (a : Tm d 0) : Step S (.merid a .one) .south
    | suspRec_north {d : Nat} (C : Ty d 1) (nTerm sTerm : Tm d 0) (m : Tm (d + 1) 1) :
        Step S (.suspRec C nTerm sTerm m .north) nTerm
    | suspRec_south {d : Nat} (C : Ty d 1) (nTerm sTerm : Tm d 0) (m : Tm (d + 1) 1) :
        Step S (.suspRec C nTerm sTerm m .south) sTerm
    | suspRec_merid {d : Nat} (C : Ty d 1) (nTerm sTerm : Tm d 0) (m : Tm (d + 1) 1)
        (a : Tm d 0) (i : Fin d) :
        Step S (.suspRec C nTerm sTerm m (.merid a (.var i))) ((m.dsubst1 (.var i)).tsubst1 a)
    | suspRec_fhcom {d : Nat} (A0 : Ty d 0) (C : Ty d 1) (nTerm sTerm : Tm d 0) (m : Tm (d + 1) 1)
        (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (a : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.suspRec C nTerm sTerm m (.fhcom (.susp A0) r r' φ t a))
          (suspRecFhcomReduct A0 C nTerm sTerm m r r' φ t a)
    | coeSusp_refl {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) (b : Tm d 0) :
        r = r' →
        Step S (.coeSusp A r r' b) b
    | coeSusp_north {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) :
        r ≠ r' →
        Step S (.coeSusp A r r' .north) .north
    | coeSusp_south {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) :
        r ≠ r' →
        Step S (.coeSusp A r r' .south) .south
    | coeSusp_merid {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) (a : Tm d 0) (i : Fin d) :
        r ≠ r' →
        Step S (.coeSusp A r r' (.merid a (.var i))) (.merid (Tm.coe A r r' a) (.var i))
    | coeSusp_fhcom {d : Nat} (A : Ty (d + 1) 0) (A0 : Ty d 0) (r r' s s' : Dim d)
        (ψ : Cof d) (v : Tm (d + 1) 0) (c : Tm d 0) :
        r ≠ r' → s ≠ s' → cofEvalId ψ = false →
        Step S (.coeSusp A r r' (.fhcom (.susp A0) s s' ψ v c))
          (coeSuspFhcomReduct A r r' s s' ψ v c)
    | squash_zero {d : Nat} (x y : Tm d 0) : Step S (.squash x y .zero) x
    | squash_one {d : Nat} (x y : Tm d 0) : Step S (.squash x y .one) y
    | truncRec_inTrunc {d : Nat} (C : Ty d 1) (f : Tm d 1) (sq a : Tm d 0) :
        Step S (.truncRec C f sq (.inTrunc a)) (f.tsubst1 a)
    | truncRec_squash {d : Nat} (C : Ty d 1) (f : Tm d 1) (sq x y : Tm d 0) (i : Fin d) :
        Step S (.truncRec C f sq (.squash x y (.var i)))
          (truncRecSquashReduct C f sq x y (.var i))
    | truncRec_fhcom {d : Nat} (A0 : Ty d 0) (C : Ty d 1) (f : Tm d 1) (sq : Tm d 0)
        (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (a : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.truncRec C f sq (.fhcom (.trunc A0) r r' φ t a))
          (truncRecFhcomReduct A0 C f sq r r' φ t a)
    | coeTrunc_refl {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) (b : Tm d 0) :
        r = r' →
        Step S (.coeTrunc A r r' b) b
    | coeTrunc_inTrunc {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) (a : Tm d 0) :
        r ≠ r' →
        Step S (.coeTrunc A r r' (.inTrunc a)) (.inTrunc (Tm.coe A r r' a))
    | coeTrunc_squash {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) (x y : Tm d 0) (i : Fin d) :
        r ≠ r' →
        Step S (.coeTrunc A r r' (.squash x y (.var i)))
          (.squash (.coeTrunc A r r' x) (.coeTrunc A r r' y) (.var i))
    | coeTrunc_fhcom {d : Nat} (A : Ty (d + 1) 0) (A0 : Ty d 0) (r r' s s' : Dim d)
        (ψ : Cof d) (v : Tm (d + 1) 0) (c : Tm d 0) :
        r ≠ r' → s ≠ s' → cofEvalId ψ = false →
        Step S (.coeTrunc A r r' (.fhcom (.trunc A0) s s' ψ v c))
          (coeTruncFhcomReduct A r r' s s' ψ v c)
    | idRec_idIn {d : Nat} (A : Ty d 0) (a0 : Tm d 0) (C : Ty d 2) (dTerm : Tm d 0)
        (φ : Cof d) (p : Tm d 0) :
        Step S (.idRec A a0 C dTerm (.idIn φ p)) (idRecIdInReduct A a0 C dTerm φ p)
    | idRec_fhcom {d : Nat} (A A0 : Ty d 0) (a0 x0 x1 : Tm d 0) (C : Ty d 2) (dTerm : Tm d 0)
        (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (a : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.idRec A a0 C dTerm (.fhcom (.id A0 x0 x1) r r' φ t a))
          (idRecFhcomReduct A a0 x1 C dTerm r r' φ t a)
    | coeId_refl {d : Nat} (A : Ty (d + 1) 0) (a0 a1 : Tm (d + 1) 0) (r r' : Dim d) (b : Tm d 0) :
        r = r' →
        Step S (.coeId A a0 a1 r r' b) b
    | coeId_idIn {d : Nat} (A : Ty (d + 1) 0) (a0 a1 : Tm (d + 1) 0) (r r' : Dim d)
        (φ : Cof d) (p : Tm d 0) :
        r ≠ r' →
        Step S (.coeId A a0 a1 r r' (.idIn φ p)) (coeIdIdInReduct A a0 a1 r r' φ p)
    | coeId_fhcom {d : Nat} (A : Ty (d + 1) 0) (a0 a1 : Tm (d + 1) 0)
        (A0 : Ty d 0) (x0 x1 : Tm d 0) (r r' s s' : Dim d)
        (ψ : Cof d) (v : Tm (d + 1) 0) (c : Tm d 0) :
        r ≠ r' → s ≠ s' → cofEvalId ψ = false →
        Step S (.coeId A a0 a1 r r' (.fhcom (.id A0 x0 x1) s s' ψ v c))
          (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c)
    | quotEq_zero {d : Nat} (a0 a1 rel : Tm d 0) :
        Step S (.quotEq a0 a1 rel .zero) (.quotIn a0)
    | quotEq_one {d : Nat} (a0 a1 rel : Tm d 0) :
        Step S (.quotEq a0 a1 rel .one) (.quotIn a1)
    | quotTrunc_r0 {d : Nat} (x y p q : Tm d 0) (s : Dim d) :
        Step S (.quotTrunc x y p q .zero s) (.papp p s)
    | quotTrunc_r1 {d : Nat} (x y p q : Tm d 0) (s : Dim d) :
        Step S (.quotTrunc x y p q .one s) (.papp q s)
    | quotTrunc_s0 {d : Nat} (x y p q : Tm d 0) (i : Fin d) :
        Step S (.quotTrunc x y p q (.var i) .zero) x
    | quotTrunc_s1 {d : Nat} (x y p q : Tm d 0) (i : Fin d) :
        Step S (.quotTrunc x y p q (.var i) .one) y
    | quotRec_quotIn {d : Nat} (C : Ty d 1) (f : Tm d 1) (eq tr a : Tm d 0) :
        Step S (.quotRec C f eq tr (.quotIn a)) (f.tsubst1 a)
    | quotRec_quotEq {d : Nat} (C : Ty d 1) (f : Tm d 1) (eq tr a0 a1 rel : Tm d 0) (i : Fin d) :
        Step S (.quotRec C f eq tr (.quotEq a0 a1 rel (.var i)))
          (quotRecEqReduct eq a0 a1 rel (.var i))
    | quotRec_quotTrunc {d : Nat} (C : Ty d 1) (f : Tm d 1) (eq tr x y p q : Tm d 0) (i j : Fin d) :
        Step S (.quotRec C f eq tr (.quotTrunc x y p q (.var i) (.var j)))
          (quotRecTruncReduct C f eq tr x y p q (.var i) (.var j))
    | quotRec_fhcom {d : Nat} (A0 : Ty d 0) (R0 : Ty d 2) (C : Ty d 1)
        (f : Tm d 1) (eq tr : Tm d 0) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (a : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.quotRec C f eq tr (.fhcom (.quot A0 R0) r r' φ t a))
          (quotRecFhcomReduct A0 R0 C f eq tr r r' φ t a)
    | coeQuot_refl {d : Nat} (A : Ty (d + 1) 0) (R : Ty (d + 1) 2) (r r' : Dim d) (b : Tm d 0) :
        r = r' →
        Step S (.coeQuot A R r r' b) b
    | coeQuot_quotIn {d : Nat} (A : Ty (d + 1) 0) (R : Ty (d + 1) 2) (r r' : Dim d) (a : Tm d 0) :
        r ≠ r' →
        Step S (.coeQuot A R r r' (.quotIn a)) (.quotIn (Tm.coe A r r' a))
    | coeQuot_quotEq {d : Nat} (A : Ty (d + 1) 0) (R : Ty (d + 1) 2) (r r' : Dim d)
        (a0 a1 rel : Tm d 0) (i : Fin d) :
        r ≠ r' →
        Step S (.coeQuot A R r r' (.quotEq a0 a1 rel (.var i)))
          (coeQuotEqReduct A R r r' a0 a1 rel (.var i))
    | coeQuot_quotTrunc {d : Nat} (A : Ty (d + 1) 0) (R : Ty (d + 1) 2) (r r' : Dim d)
        (x y p q : Tm d 0) (i j : Fin d) :
        r ≠ r' →
        Step S (.coeQuot A R r r' (.quotTrunc x y p q (.var i) (.var j)))
          (coeQuotTruncReduct A R r r' x y p q (.var i) (.var j))
    | coeQuot_fhcom {d : Nat} (A : Ty (d + 1) 0) (R : Ty (d + 1) 2)
        (A0 : Ty d 0) (R0 : Ty d 2) (r r' s s' : Dim d)
        (ψ : Cof d) (v : Tm (d + 1) 0) (c : Tm d 0) :
        r ≠ r' → s ≠ s' → cofEvalId ψ = false →
        Step S (.coeQuot A R r r' (.fhcom (.quot A0 R0) s s' ψ v c))
          (coeQuotFhcomReduct A R r r' s s' ψ v c)
    | glueP_zero {d : Nat} (f g c : Tm d 0) :
        Step S (.glueP f g c .zero) (.inlP (.app f c))
    | glueP_one {d : Nat} (f g c : Tm d 0) :
        Step S (.glueP f g c .one) (.inrP (.app g c))
    | pushoutRec_inlP {d : Nat} (M : Ty d 1) (fl fr : Tm d 1) (fg : Tm (d + 1) 1) (a : Tm d 0) :
        Step S (.pushoutRec M fl fr fg (.inlP a)) (fl.tsubst1 a)
    | pushoutRec_inrP {d : Nat} (M : Ty d 1) (fl fr : Tm d 1) (fg : Tm (d + 1) 1) (b : Tm d 0) :
        Step S (.pushoutRec M fl fr fg (.inrP b)) (fr.tsubst1 b)
    | pushoutRec_glueP {d : Nat} (M : Ty d 1) (fl fr : Tm d 1) (fg : Tm (d + 1) 1)
        (f g c : Tm d 0) (i : Fin d) :
        Step S (.pushoutRec M fl fr fg (.glueP f g c (.var i)))
          ((fg.dsubst1 (.var i)).tsubst1 c)
    | pushoutRec_fhcom {d : Nat} (A0 B0 C0 : Ty d 0) (f0 g0 : Tm d 0) (M : Ty d 1)
        (fl fr : Tm d 1) (fg : Tm (d + 1) 1) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (a : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.pushoutRec M fl fr fg (.fhcom (.pushout A0 B0 C0 f0 g0) r r' φ t a))
          (pushoutRecFhcomReduct A0 B0 C0 f0 g0 M fl fr fg r r' φ t a)
    | coePushout_refl {d : Nat} (A B C : Ty (d + 1) 0) (f g : Tm (d + 1) 0)
        (r r' : Dim d) (b : Tm d 0) :
        r = r' →
        Step S (.coePushout A B C f g r r' b) b
    | coePushout_inlP {d : Nat} (A B C : Ty (d + 1) 0) (f g : Tm (d + 1) 0)
        (r r' : Dim d) (a : Tm d 0) :
        r ≠ r' →
        Step S (.coePushout A B C f g r r' (.inlP a)) (.inlP (Tm.coe A r r' a))
    | coePushout_inrP {d : Nat} (A B C : Ty (d + 1) 0) (f g : Tm (d + 1) 0)
        (r r' : Dim d) (b0 : Tm d 0) :
        r ≠ r' →
        Step S (.coePushout A B C f g r r' (.inrP b0)) (.inrP (Tm.coe B r r' b0))
    | coePushout_glueP {d : Nat} (A B C : Ty (d + 1) 0) (f g : Tm (d + 1) 0)
        (r r' : Dim d) (f0 g0 c : Tm d 0) (i : Fin d) :
        r ≠ r' →
        Step S (.coePushout A B C f g r r' (.glueP f0 g0 c (.var i)))
          (coePushoutGlueReduct A B C f g r r' c (.var i))
    | coePushout_fhcom {d : Nat} (A B C : Ty (d + 1) 0) (f g : Tm (d + 1) 0)
        (A0 B0 C0 : Ty d 0) (f0 g0 : Tm d 0) (r r' s s' : Dim d)
        (ψ : Cof d) (v : Tm (d + 1) 0) (c : Tm d 0) :
        r ≠ r' → s ≠ s' → cofEvalId ψ = false →
        Step S (.coePushout A B C f g r r' (.fhcom (.pushout A0 B0 C0 f0 g0) s s' ψ v c))
          (coePushoutFhcomReduct A B C f g r r' s s' ψ v c)
    | app_lam {d : Nat} (A : Ty d 0) (t : Tm d 1) (u : Tm d 0) :
        Step S (.app (.lam A t) u) (t.tsubst1 u)
    | fst_pair {d : Nat} (t u : Tm d 0) :
        Step S (.fst (.pair t u)) t
    | snd_pair {d : Nat} (t u : Tm d 0) :
        Step S (.snd (.pair t u)) u
    | papp_plam {d : Nat} (t : Tm (d + 1) 0) (r : Dim d) :
        Step S (.papp (.plam t) r) (t.dsubst1 r)
    -- Partial system face reductions
    | split_l {d : Nat} (φ ψ : Cof d) (t u : Tm d 0) :
        cofEvalId φ = true →
        Step S (.split φ t ψ u) t
    | split_r {d : Nat} (φ ψ : Cof d) (t u : Tm d 0) :
        cofEvalId φ = false → cofEvalId ψ = true →
        Step S (.split φ t ψ u) u
    -- F3 Glue/cGlue face, unglue β, and unglue congruence
    | cGlue_face {d : Nat} (φ : Cof d) (t e b : Tm d 0) :
        cofEvalId φ = true →
        Step S (.cGlue φ t e b) t
    | glueTm_face {d : Nat} (φ : Cof d) (T : Ty d 0) (e : Tm d 0) (B : Ty d 0) (t a : Tm d 0) :
        cofEvalId φ = true →
        Step S (.glueTm φ T e B t a) t
    | unglue_face {d : Nat} (φ : Cof d) (e : Tm d 0) (B : Ty d 0) (g : Tm d 0) :
        cofEvalId φ = true →
        Step S (.unglue φ e B g) (.app (.fst e) g)
    | unglue_beta {d : Nat} (φ φ' : Cof d) (T' : Ty d 0) (e e' : Tm d 0) (B B' : Ty d 0)
        (t a : Tm d 0) :
        cofEvalId φ = false → cofEvalId φ' = false →
        Step S (.unglue φ e B (.glueTm φ' T' e' B' t a)) a
    | unglue_step {d : Nat} {φ : Cof d} {e : Tm d 0} {B : Ty d 0} {g g' : Tm d 0} :
        cofEvalId φ = false → Step S g g' →
        Step S (.unglue φ e B g) (.unglue φ e B g')
    -- Formal homogeneous composition: reduces to constant-line `com` on discrete/S1 heads;
    -- on parameterized HIT heads (`Susp`, `Trunc`, `Id`, `Quot`, `Pushout`), `fhcom` is canonical unless `r = r'` or `φ = true`.
    | fhcom_to_com {d : Nat} (A : Ty d 0) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0) :
        A.isDiscreteHead = true →
        Step S (.fhcom A r r' φ t b) (.com A.dshift r r' φ t b)
    | fhcom_susp_refl {d : Nat} (A : Ty d 0) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0) :
        r = r' →
        Step S (.fhcom (.susp A) r r' φ t b) b
    | fhcom_susp_face {d : Nat} (A : Ty d 0) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = true →
        Step S (.fhcom (.susp A) r r' φ t b) (t.dsubst1 r')
    | fhcom_trunc_refl {d : Nat} (A : Ty d 0) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0) :
        r = r' →
        Step S (.fhcom (.trunc A) r r' φ t b) b
    | fhcom_trunc_face {d : Nat} (A : Ty d 0) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = true →
        Step S (.fhcom (.trunc A) r r' φ t b) (t.dsubst1 r')
    | fhcom_id_refl {d : Nat} (A : Ty d 0) (a0 a1 : Tm d 0) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r = r' →
        Step S (.fhcom (.id A a0 a1) r r' φ t b) b
    | fhcom_id_face {d : Nat} (A : Ty d 0) (a0 a1 : Tm d 0) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = true →
        Step S (.fhcom (.id A a0 a1) r r' φ t b) (t.dsubst1 r')
    | fhcom_quot_refl {d : Nat} (A : Ty d 0) (R : Ty d 2) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r = r' →
        Step S (.fhcom (.quot A R) r r' φ t b) b
    | fhcom_quot_face {d : Nat} (A : Ty d 0) (R : Ty d 2) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = true →
        Step S (.fhcom (.quot A R) r r' φ t b) (t.dsubst1 r')
    | fhcom_pushout_refl {d : Nat} (A B C : Ty d 0) (f g : Tm d 0) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r = r' →
        Step S (.fhcom (.pushout A B C f g) r r' φ t b) b
    | fhcom_pushout_face {d : Nat} (A B C : Ty d 0) (f g : Tm d 0) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = true →
        Step S (.fhcom (.pushout A B C f g) r r' φ t b) (t.dsubst1 r')
    -- Dependent Kan composition (`com`) across all F3-F6b type formers
    | com_refl {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0) :
        r = r' →
        Step S (.com A r r' φ t b) b
    | com_face {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = true →
        Step S (.com A r r' φ t b) (t.dsubst1 r')
    | com_ty_step {d : Nat} {A A' : Ty (d + 1) 0} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) 0} {b : Tm d 0} :
        r ≠ r' → cofEvalId φ = false → TyStep S A A' →
        Step S (.com A r r' φ t b) (.com A' r r' φ t b)
    | com_unit {d : Nat} (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com .unit r r' φ t b) .tt
    | com_bool_true {d : Nat} (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com .bool r r' φ t .true) .true
    | com_bool_false {d : Nat} (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com .bool r r' φ t .false) .false
    | com_bool_step {d : Nat} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) 0} {b b' : Tm d 0} :
        r ≠ r' → cofEvalId φ = false → Step S b b' →
        Step S (.com .bool r r' φ t b) (.com .bool r r' φ t b')
    | com_nat_zero {d : Nat} (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com .nat r r' φ t .zero) .zero
    | com_nat_succ {d : Nat} (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b0 : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com .nat r r' φ t (.succ b0))
          (.succ (.com .nat r r' φ (.natRec .nat .zero (.var 1) t) b0))
    | com_nat_step {d : Nat} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) 0} {b b' : Tm d 0} :
        r ≠ r' → cofEvalId φ = false → Step S b b' →
        Step S (.com .nat r r' φ t b) (.com .nat r r' φ t b')
    | com_sum_inl {d : Nat} (A B : Ty (d + 1) 0) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b0 : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.sum A B) r r' φ t (.inl b0))
          (.inl (.com A r r' φ (.sumRec A.tshift (.var 0) .abort t) b0))
    | com_sum_inr {d : Nat} (A B : Ty (d + 1) 0) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b0 : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.sum A B) r r' φ t (.inr b0))
          (.inr (.com B r r' φ (.sumRec B.tshift .abort (.var 0) t) b0))
    | com_sum_step {d : Nat} {A B : Ty (d + 1) 0} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) 0} {b b' : Tm d 0} :
        r ≠ r' → cofEvalId φ = false → Step S b b' →
        Step S (.com (.sum A B) r r' φ t b) (.com (.sum A B) r r' φ t b')
    | com_list_nil {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.list A) r r' φ t .nil) .nil
    | com_list_cons {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (bh bt : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.list A) r r' φ t (.cons bh bt))
          (.cons (.com A r r' φ (.listRec A.tshift .abort (.var 2) t) bh)
                 (.com (.list A) r r' φ (.listRec (Ty.list A).tshift .nil (.var 1) t) bt))
    | com_list_step {d : Nat} {A : Ty (d + 1) 0} {r r' : Dim d} {φ : Cof d}
        {t : Tm (d + 1) 0} {b b' : Tm d 0} :
        r ≠ r' → cofEvalId φ = false → Step S b b' →
        Step S (.com (.list A) r r' φ t b) (.com (.list A) r r' φ t b')
    | com_pi {d : Nat} (A : Ty (d + 1) 0) (B : Ty (d + 1) 1) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b)
    | com_sigma {d : Nat} (A : Ty (d + 1) 0) (B : Ty (d + 1) 1) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b)
    | com_pathP {d : Nat} (A : Ty (d + 2) 0) (a0 a1 : Tm (d + 1) 0) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.pathP A a0 a1) r r' φ t b) (comPathPReduct A a0 a1 r r' φ t b)
    | com_u {d : Nat} (l : Lvl) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.u l) r r' φ t b) (comUReduct r r' φ t b)
    | com_glue {d : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) 0) (e : Tm (d + 1) 0) (B : Ty (d + 1) 0)
        (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = false → cofEvalId α = false →
        Step S (.com (.glue α T e B) r r' φ t b) (comGlueReduct α T e B r r' φ t b)
    | com_susp {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.susp A) r r' φ t b) (comSuspReduct A r r' φ t b)
    | com_trunc {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.trunc A) r r' φ t b) (comTruncReduct A r r' φ t b)
    | com_id {d : Nat} (A : Ty (d + 1) 0) (a0 a1 : Tm (d + 1) 0) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.id A a0 a1) r r' φ t b) (comIdReduct A a0 a1 r r' φ t b)
    | com_quot {d : Nat} (A : Ty (d + 1) 0) (R : Ty (d + 1) 2) (r r' : Dim d) (φ : Cof d)
        (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.quot A R) r r' φ t b) (comQuotReduct A R r r' φ t b)
    | com_pushout {d : Nat} (A B C : Ty (d + 1) 0) (f g : Tm (d + 1) 0)
        (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0) :
        r ≠ r' → cofEvalId φ = false →
        Step S (.com (.pushout A B C f g) r r' φ t b) (comPushoutReduct A B C f g r r' φ t b)
    -- Evaluation-context congruence steps
    | emptyRec_step {d : Nat} {C : Ty d 1} {t t' : Tm d 0} :
        Step S t t' → Step S (.emptyRec C t) (.emptyRec C t')
    | boolRec_step {d : Nat} {C : Ty d 1} {t t' u0 u1 : Tm d 0} :
        Step S t t' → Step S (.boolRec C t u0 u1) (.boolRec C t' u0 u1)
    | natRec_step {d : Nat} {C : Ty d 1} {z : Tm d 0} {s : Tm d 2} {t t' : Tm d 0} :
        Step S t t' → Step S (.natRec C z s t) (.natRec C z s t')
    | sumRec_step {d : Nat} {C : Ty d 1} {u v : Tm d 1} {t t' : Tm d 0} :
        Step S t t' → Step S (.sumRec C u v t) (.sumRec C u v t')
    | listRec_step {d : Nat} {C : Ty d 1} {z : Tm d 0} {c : Tm d 3} {xs xs' : Tm d 0} :
        Step S xs xs' → Step S (.listRec C z c xs) (.listRec C z c xs')
    | s1Rec_step {d : Nat} {C : Ty d 1} {b : Tm d 0} {l : Tm (d + 1) 0} {x x' : Tm d 0} :
        Step S x x' → Step S (.s1Rec C b l x) (.s1Rec C b l x')
    | suspRec_step {d : Nat} {C : Ty d 1} {nTerm sTerm : Tm d 0} {m : Tm (d + 1) 1} {x x' : Tm d 0} :
        Step S x x' → Step S (.suspRec C nTerm sTerm m x) (.suspRec C nTerm sTerm m x')
    | coeSusp_step {d : Nat} {A : Ty (d + 1) 0} {r r' : Dim d} {b b' : Tm d 0} :
        r ≠ r' → Step S b b' → Step S (.coeSusp A r r' b) (.coeSusp A r r' b')
    | truncRec_step {d : Nat} {C : Ty d 1} {f : Tm d 1} {sq : Tm d 0} {x x' : Tm d 0} :
        Step S x x' → Step S (.truncRec C f sq x) (.truncRec C f sq x')
    | coeTrunc_step {d : Nat} {A : Ty (d + 1) 0} {r r' : Dim d} {b b' : Tm d 0} :
        r ≠ r' → Step S b b' → Step S (.coeTrunc A r r' b) (.coeTrunc A r r' b')
    | idRec_step {d : Nat} {A : Ty d 0} {a0 : Tm d 0} {C : Ty d 2} {dTerm e e' : Tm d 0} :
        Step S e e' → Step S (.idRec A a0 C dTerm e) (.idRec A a0 C dTerm e')
    | coeId_step {d : Nat} {A : Ty (d + 1) 0} {a0 a1 : Tm (d + 1) 0} {r r' : Dim d} {b b' : Tm d 0} :
        r ≠ r' → Step S b b' → Step S (.coeId A a0 a1 r r' b) (.coeId A a0 a1 r r' b')
    | quotRec_step {d : Nat} {C : Ty d 1} {f : Tm d 1} {eq tr x x' : Tm d 0} :
        Step S x x' → Step S (.quotRec C f eq tr x) (.quotRec C f eq tr x')
    | coeQuot_step {d : Nat} {A : Ty (d + 1) 0} {R : Ty (d + 1) 2} {r r' : Dim d} {b b' : Tm d 0} :
        r ≠ r' → Step S b b' → Step S (.coeQuot A R r r' b) (.coeQuot A R r r' b')
    | pushoutRec_step {d : Nat} {M : Ty d 1} {fl fr : Tm d 1} {fg : Tm (d + 1) 1} {x x' : Tm d 0} :
        Step S x x' → Step S (.pushoutRec M fl fr fg x) (.pushoutRec M fl fr fg x')
    | coePushout_step {d : Nat} {A B C : Ty (d + 1) 0} {f g : Tm (d + 1) 0}
        {r r' : Dim d} {b b' : Tm d 0} :
        r ≠ r' → Step S b b' → Step S (.coePushout A B C f g r r' b) (.coePushout A B C f g r r' b')
    | app_step {d : Nat} {f f' u : Tm d 0} :
        Step S f f' → Step S (.app f u) (.app f' u)
    | fst_step {d : Nat} {p p' : Tm d 0} :
        Step S p p' → Step S (.fst p) (.fst p')
    | snd_step {d : Nat} {p p' : Tm d 0} :
        Step S p p' → Step S (.snd p) (.snd p')
    | papp_step {d : Nat} {p p' : Tm d 0} {r : Dim d} :
        Step S p p' → Step S (.papp p r) (.papp p' r)

  /-- One-step deterministic weak-head type reduction (`El` decoding + `Glue` face). -/
  inductive TyStep (S : Sig) : {d : Nat} → Ty d 0 → Ty d 0 → Prop where
    | el_cEmpty {d : Nat} (l : Lvl) : TyStep S (d := d) (.el (.cEmpty l)) .empty
    | el_cUnit {d : Nat} (l : Lvl) : TyStep S (d := d) (.el (.cUnit l)) .unit
    | el_cBool {d : Nat} (l : Lvl) : TyStep S (d := d) (.el (.cBool l)) .bool
    | el_cNat {d : Nat} (l : Lvl) : TyStep S (d := d) (.el (.cNat l)) .nat
    | el_cU {d : Nat} (l j : Lvl) : TyStep S (d := d) (.el (.cU l j)) (.u j)
    | el_cSum {d : Nat} (a b : Tm d 0) : TyStep S (.el (.cSum a b)) (.sum (.el a) (.el b))
    | el_cPi {d : Nat} (a : Tm d 0) (b : Tm d 1) : TyStep S (.el (.cPi a b)) (.pi (.el a) (.el b))
    | el_cSigma {d : Nat} (a : Tm d 0) (b : Tm d 1) :
        TyStep S (.el (.cSigma a b)) (.sigma (.el a) (.el b))
    | el_cPathP {d : Nat} (a : Tm (d + 1) 0) (a0 a1 : Tm d 0) :
        TyStep S (.el (.cPathP a a0 a1)) (.pathP (.el a) a0 a1)
    | el_cGlue {d : Nat} (φ : Cof d) (t e b : Tm d 0) :
        cofEvalId φ = false →
        TyStep S (.el (.cGlue φ t e b)) (.glue φ (.el t) e (.el b))
    | el_cList {d : Nat} (a : Tm d 0) : TyStep S (.el (.cList a)) (.list (.el a))
    | el_cS1 {d : Nat} (l : Lvl) : TyStep S (d := d) (.el (.cS1 l)) .s1
    | el_cSusp {d : Nat} (a : Tm d 0) : TyStep S (.el (.cSusp a)) (.susp (.el a))
    | el_cTrunc {d : Nat} (a : Tm d 0) : TyStep S (.el (.cTrunc a)) (.trunc (.el a))
    | el_cId {d : Nat} (a a0 a1 : Tm d 0) : TyStep S (.el (.cId a a0 a1)) (.id (.el a) a0 a1)
    | el_cQuot {d : Nat} (a : Tm d 0) (r : Tm d 2) : TyStep S (.el (.cQuot a r)) (.quot (.el a) (.el r))
    | el_cPushout {d : Nat} (a b c f g : Tm d 0) :
        TyStep S (.el (.cPushout a b c f g)) (.pushout (.el a) (.el b) (.el c) f g)
    | el_lift {d : Nat} (a : Tm d 0) : TyStep S (.el (.lift a)) (.el a)
    | el_step {d : Nat} {a a' : Tm d 0} : Step S a a' → TyStep S (.el a) (.el a')
    | glue_face {d : Nat} (φ : Cof d) (T : Ty d 0) (e : Tm d 0) (B : Ty d 0) :
        cofEvalId φ = true →
        TyStep S (.glue φ T e B) T
end

/-- Reflexive-transitive closure of `Step S`. -/
inductive Steps (S : Sig) : {d : Nat} → Tm d 0 → Tm d 0 → Prop where
  | refl {d : Nat} {t : Tm d 0} : Steps S t t
  | head {d : Nat} {t u v : Tm d 0} : Step S t u → Steps S u v → Steps S t v

/-- Reflexive-transitive closure of `TyStep S`. -/
inductive TySteps (S : Sig) : {d : Nat} → Ty d 0 → Ty d 0 → Prop where
  | refl {d : Nat} {A : Ty d 0} : TySteps S A A
  | head {d : Nat} {A B C : Ty d 0} : TyStep S A B → TySteps S B C → TySteps S A C

theorem Steps.single {S : Sig} {d : Nat} {t u : Tm d 0} (h : Step S t u) : Steps S t u :=
  .head h .refl

theorem Steps.trans {S : Sig} {d : Nat} {t u v : Tm d 0}
    (h1 : Steps S t u) (h2 : Steps S u v) : Steps S t v := by
  induction h1 with
  | refl => exact h2
  | head hs _ ih => exact .head hs (ih h2)

theorem TySteps.single {S : Sig} {d : Nat} {A B : Ty d 0} (h : TyStep S A B) : TySteps S A B :=
  .head h .refl

theorem TySteps.trans {S : Sig} {d : Nat} {A B C : Ty d 0}
    (h1 : TySteps S A B) (h2 : TySteps S B C) : TySteps S A C := by
  induction h1 with
  | refl => exact h2
  | head hs _ ih => exact .head hs (ih h2)

/-! ## 3. Deterministic Step Function, Canonical Normal Forms, Mutual Determinism & Confluence -/

private def stepConst (S : Sig) {d : Nat} (c : DeclId) (ls : List Lvl) : Option (Tm d 0) :=
  match S.lookup c with
  | some ⟨_, .defDecl body, u⟩ => if ls.length = u then some (body.lsubst ls).closedShift else none
  | some ⟨_, .opaqueDecl body, u⟩ => if ls.length = u then some (body.lsubst ls).closedShift else none
  | _ => none

private def stepLeaf {d : Nat} : TmLeaf → Option (Tm d 0)
  | .natLit 0 => some .zero
  | .natLit (n + 1) => some (.succ (.natLit n))
  | _ => none

private def stepUnOp {d : Nat} (op : TmUnOp) (t : Tm d 0) (st : Option (Tm d 0)) : Option (Tm d 0) :=
  match op with
  | .fst =>
      match st with
      | some t' => some (.fst t')
      | none => match t with | .binOp .pair a _ => some a | _ => none
  | .snd =>
      match st with
      | some t' => some (.snd t')
      | none => match t with | .binOp .pair _ b => some b | _ => none
  | _ => none

private def stepBinOp {d : Nat} (op : TmBinOp) (a b : Tm d 0) (sa : Option (Tm d 0)) : Option (Tm d 0) :=
  match op with
  | .app =>
      match sa with
      | some a' => some (.app a' b)
      | none => match a with | .lam _ body => some (body.tsubst1 b) | _ => none
  | _ => none

private def stepDim1 {d : Nat} (op : TmDim1Op) (t : Tm d 0) (r : Dim d) (st : Option (Tm d 0)) : Option (Tm d 0) :=
  match op with
  | .papp =>
      match st with
      | some t' => some (.papp t' r)
      | none => match t with | .plam body => some (body.dsubst1 r) | _ => none
  | .merid =>
      match r with
      | .zero => some .north
      | .one => some .south
      | .var _ => none

private def stepCoeHit {d : Nat} (C : Ty (d + 1) 0) (r r' : Dim d)
    (b : Tm d 0) (sb : Option (Tm d 0)) : Option (Tm d 0) :=
  if r = r' then some b
  else match sb with
    | some b' => some (.coeHit C r r' b')
    | none =>
        match C with
        | .unOp .susp A =>
            match b with
            | .leaf .north => some .north
            | .leaf .south => some .south
            | .dim1 .merid a (.var i) => some (.merid (Tm.coe A r r' a) (.var i))
            | .fhcom (.unOp .susp _) s s' ψ v c =>
                if s ≠ s' ∧ cofEvalId ψ = false then some (coeSuspFhcomReduct A r r' s s' ψ v c)
                else none
            | _ => none
        | .unOp .trunc A =>
            match b with
            | .unOp .inTrunc a => some (.inTrunc (Tm.coe A r r' a))
            | .squash x y (.var i) => some (.squash (.coeTrunc A r r' x) (.coeTrunc A r r' y) (.var i))
            | .fhcom (.unOp .trunc _) s s' ψ v c =>
                if s ≠ s' ∧ cofEvalId ψ = false then some (coeTruncFhcomReduct A r r' s s' ψ v c)
                else none
            | _ => none
        | .id A a0 a1 =>
            match b with
            | .idIn φ p => some (coeIdIdInReduct A a0 a1 r r' φ p)
            | .fhcom (.id _ _ _) s s' ψ v c =>
                if s ≠ s' ∧ cofEvalId ψ = false then some (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c)
                else none
            | _ => none
        | .quot A R =>
            match b with
            | .unOp .quotIn a => some (.quotIn (Tm.coe A r r' a))
            | .quotEq a0 a1 rel (.var i) => some (coeQuotEqReduct A R r r' a0 a1 rel (.var i))
            | .quotTrunc x y p q (.var i) (.var j) =>
                some (coeQuotTruncReduct A R r r' x y p q (.var i) (.var j))
            | .fhcom (.quot _ _) s s' ψ v c =>
                if s ≠ s' ∧ cofEvalId ψ = false then some (coeQuotFhcomReduct A R r r' s s' ψ v c)
                else none
            | _ => none
        | .pushout A B C0 f g =>
            match b with
            | .unOp .inlP a => some (.inlP (Tm.coe A r r' a))
            | .unOp .inrP b0 => some (.inrP (Tm.coe B r r' b0))
            | .glueP _ _ c (.var i) => some (coePushoutGlueReduct A B C0 f g r r' c (.var i))
            | .fhcom (.pushout _ _ _ _ _) s s' ψ v c =>
                if s ≠ s' ∧ cofEvalId ψ = false then
                  some (coePushoutFhcomReduct A B C0 f g r r' s s' ψ v c)
                else none
            | _ => none
        | _ => none

private def stepBoolRec {d : Nat} (C : Ty d 1) (t u0 u1 : Tm d 0) (st : Option (Tm d 0)) : Option (Tm d 0) :=
  match st with
  | some t' => some (.boolRec C t' u0 u1)
  | none =>
      match t with
      | .leaf .true => some u0
      | .leaf .false => some u1
      | _ => none

private def stepNatRec {d : Nat} (C : Ty d 1) (z : Tm d 0) (s : Tm d 2) (t : Tm d 0)
    (st : Option (Tm d 0)) : Option (Tm d 0) :=
  match st with
  | some t' => some (.natRec C z s t')
  | none =>
      match t with
      | .leaf .zero => some z
      | .unOp .succ t0 => some (s.tsubst2 t0 (.natRec C z s t0))
      | _ => none

private def stepSumRec {d : Nat} (C : Ty d 1) (u v : Tm d 1) (t : Tm d 0)
    (st : Option (Tm d 0)) : Option (Tm d 0) :=
  match st with
  | some t' => some (.sumRec C u v t')
  | none =>
      match t with
      | .unOp .inl a => some (u.tsubst1 a)
      | .unOp .inr b => some (v.tsubst1 b)
      | _ => none

private def stepSplit {d : Nat} (φ : Cof d) (t : Tm d 0) (ψ : Cof d) (u : Tm d 0) : Option (Tm d 0) :=
  if cofEvalId φ = true then some t
  else if cofEvalId ψ = true then some u
  else none

private def stepCom {d : Nat} (A : Ty (d + 1) 0) (r r' : Dim d) (φ : Cof d)
    (t : Tm (d + 1) 0) (b : Tm d 0) (sA : Option (Ty (d + 1) 0)) (sb : Option (Tm d 0)) : Option (Tm d 0) :=
  if r = r' then some b
  else if cofEvalId φ = true then some (t.dsubst1 r')
  else match sA with
    | some A' => some (.com A' r r' φ t b)
    | none =>
        match A with
        | .leaf .unit => some .tt
        | .leaf .bool =>
            match sb with
            | some b' => some (.com .bool r r' φ t b')
            | none =>
                match b with
                | .leaf .true => some .true
                | .leaf .false => some .false
                | _ => none
        | .leaf .nat =>
            match sb with
            | some b' => some (.com .nat r r' φ t b')
            | none =>
                match b with
                | .leaf .zero => some .zero
                | .unOp .succ b0 => some (.succ (.com .nat r r' φ (.natRec .nat .zero (.var 1) t) b0))
                | _ => none
        | .sum A0 B0 =>
            match sb with
            | some b' => some (.com (.sum A0 B0) r r' φ t b')
            | none =>
                match b with
                | .unOp .inl b0 => some (.inl (.com A0 r r' φ (.sumRec A0.tshift (.var 0) .abort t) b0))
                | .unOp .inr b0 => some (.inr (.com B0 r r' φ (.sumRec B0.tshift .abort (.var 0) t) b0))
                | _ => none
        | .unOp .list A0 =>
            match sb with
            | some b' => some (.com (.list A0) r r' φ t b')
            | none =>
                match b with
                | .leaf .nil => some .nil
                | .binOp .cons bh bt =>
                    some (.cons (.com A0 r r' φ (.listRec A0.tshift .abort (.var 2) t) bh)
                                (.com (.list A0) r r' φ (.listRec (Ty.list A0).tshift .nil (.var 1) t) bt))
                | _ => none
        | .binder .pi A0 B0 => some (comPiReduct A0 B0 r r' φ t b)
        | .binder .sigma A0 B0 => some (comSigmaReduct A0 B0 r r' φ t b)
        | .pathP A0 a0 a1 => some (comPathPReduct A0 a0 a1 r r' φ t b)
        | .leaf (.u _) => some (comUReduct r r' φ t b)
        | .glue α T e B =>
            if cofEvalId α = false then some (comGlueReduct α T e B r r' φ t b) else none
        | .unOp .susp A0 => some (comSuspReduct A0 r r' φ t b)
        | .unOp .trunc A0 => some (comTruncReduct A0 r r' φ t b)
        | .id A0 a0 a1 => some (comIdReduct A0 a0 a1 r r' φ t b)
        | .quot A0 R0 => some (comQuotReduct A0 R0 r r' φ t b)
        | .pushout A0 B0 C0 f0 g0 => some (comPushoutReduct A0 B0 C0 f0 g0 r r' φ t b)
        | _ => none

private def stepFhcom {d : Nat} (A : Ty d 0) (r r' : Dim d) (φ : Cof d)
    (t : Tm (d + 1) 0) (b : Tm d 0) : Option (Tm d 0) :=
  if A.isDiscreteHead = true then some (.com A.dshift r r' φ t b)
  else match A with
    | .unOp .susp _ | .unOp .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ =>
        if r = r' then some b
        else if cofEvalId φ = true then some (t.dsubst1 r')
        else none
    | _ => none

private def stepUnglue {d : Nat} (φ : Cof d) (e : Tm d 0) (B : Ty d 0)
    (g : Tm d 0) (sg : Option (Tm d 0)) : Option (Tm d 0) :=
  if cofEvalId φ = true then some (.app (.fst e) g)
  else match sg with
    | some g' => some (.unglue φ e B g')
    | none =>
        match g with
        | .glueTm φ' _ _ _ _ a => if cofEvalId φ' = false then some a else none
        | _ => none

private def stepListRec {d : Nat} (C : Ty d 1) (z : Tm d 0) (c : Tm d 3)
    (xs : Tm d 0) (sxs : Option (Tm d 0)) : Option (Tm d 0) :=
  match sxs with
  | some xs' => some (.listRec C z c xs')
  | none =>
      match xs with
      | .leaf .nil => some z
      | .binOp .cons h t => some (c.tsubst3 h t (.listRec C z c t))
      | _ => none

private def stepLoop {d : Nat} : Dim d → Option (Tm d 0)
  | .zero => some .base
  | .one => some .base
  | .var _ => none

private def stepS1Rec {d : Nat} (C : Ty d 1) (b : Tm d 0) (l : Tm (d + 1) 0)
    (x : Tm d 0) (sx : Option (Tm d 0)) : Option (Tm d 0) :=
  match sx with
  | some x' => some (.s1Rec C b l x')
  | none =>
      match x with
      | .leaf .base => some b
      | .loop (.var i) => some (l.dsubst1 (.var i))
      | .com (.leaf .s1) r r' φ t a =>
          if r ≠ r' ∧ cofEvalId φ = false then some (s1RecFhcomReduct C b l r r' φ t a)
          else none
      | _ => none

private def stepSuspRec {d : Nat} (C : Ty d 1) (nTerm sTerm : Tm d 0) (m : Tm (d + 1) 1)
    (x : Tm d 0) (sx : Option (Tm d 0)) : Option (Tm d 0) :=
  match sx with
  | some x' => some (.suspRec C nTerm sTerm m x')
  | none =>
      match x with
      | .leaf .north => some nTerm
      | .leaf .south => some sTerm
      | .dim1 .merid a (.var i) => some ((m.dsubst1 (.var i)).tsubst1 a)
      | .fhcom (.unOp .susp A0) r r' φ t a =>
          if r ≠ r' ∧ cofEvalId φ = false then some (suspRecFhcomReduct A0 C nTerm sTerm m r r' φ t a)
          else none
      | _ => none

private def stepSquash {d : Nat} (x y : Tm d 0) : Dim d → Option (Tm d 0)
  | .zero => some x
  | .one => some y
  | .var _ => none

private def stepTruncRec {d : Nat} (C : Ty d 1) (f : Tm d 1) (sq : Tm d 0)
    (x : Tm d 0) (sx : Option (Tm d 0)) : Option (Tm d 0) :=
  match sx with
  | some x' => some (.truncRec C f sq x')
  | none =>
      match x with
      | .unOp .inTrunc a => some (f.tsubst1 a)
      | .squash a b (.var i) => some (truncRecSquashReduct C f sq a b (.var i))
      | .fhcom (.unOp .trunc A0) r r' φ t a =>
          if r ≠ r' ∧ cofEvalId φ = false then some (truncRecFhcomReduct A0 C f sq r r' φ t a)
          else none
      | _ => none

private def stepIdRec {d : Nat} (A : Ty d 0) (a0 : Tm d 0) (C : Ty d 2) (dTerm : Tm d 0)
    (e : Tm d 0) (se : Option (Tm d 0)) : Option (Tm d 0) :=
  match se with
  | some e' => some (.idRec A a0 C dTerm e')
  | none =>
      match e with
      | .idIn φ p => some (idRecIdInReduct A a0 C dTerm φ p)
      | .fhcom (.id _ _ x1) r r' φ t a =>
          if r ≠ r' ∧ cofEvalId φ = false then some (idRecFhcomReduct A a0 x1 C dTerm r r' φ t a)
          else none
      | _ => none

private def stepTriDim1 {d : Nat} (op : TmTriDim1Op) (a b c : Tm d 0) : Dim d → Option (Tm d 0)
  | .zero =>
      match op with
      | .quotEq => some (.quotIn a)
      | .glueP => some (.inlP (.app a c))
  | .one =>
      match op with
      | .quotEq => some (.quotIn b)
      | .glueP => some (.inrP (.app b c))
  | .var _ => none

private def stepQuotTrunc {d : Nat} (x y p q : Tm d 0) (r s : Dim d) : Option (Tm d 0) :=
  match r with
  | .zero => some (.papp p s)
  | .one => some (.papp q s)
  | .var _ =>
      match s with
      | .zero => some x
      | .one => some y
      | .var _ => none

private def stepQuotRec {d : Nat} (C : Ty d 1) (f : Tm d 1) (eq tr : Tm d 0)
    (x : Tm d 0) (sx : Option (Tm d 0)) : Option (Tm d 0) :=
  match sx with
  | some x' => some (.quotRec C f eq tr x')
  | none =>
      match x with
      | .unOp .quotIn a => some (f.tsubst1 a)
      | .quotEq a0 a1 rel (.var i) => some (quotRecEqReduct eq a0 a1 rel (.var i))
      | .quotTrunc a b p q (.var i) (.var j) =>
          some (quotRecTruncReduct C f eq tr a b p q (.var i) (.var j))
      | .fhcom (.quot A0 R0) r r' φ t a =>
          if r ≠ r' ∧ cofEvalId φ = false then some (quotRecFhcomReduct A0 R0 C f eq tr r r' φ t a)
          else none
      | _ => none

private def stepPushoutRec {d : Nat} (M : Ty d 1) (fl fr : Tm d 1) (fg : Tm (d + 1) 1)
    (x : Tm d 0) (sx : Option (Tm d 0)) : Option (Tm d 0) :=
  match sx with
  | some x' => some (.pushoutRec M fl fr fg x')
  | none =>
      match x with
      | .unOp .inlP a => some (fl.tsubst1 a)
      | .unOp .inrP b => some (fr.tsubst1 b)
      | .glueP _ _ c (.var i) => some ((fg.dsubst1 (.var i)).tsubst1 c)
      | .fhcom (.pushout A0 B0 C0 f0 g0) r r' φ t a =>
          if r ≠ r' ∧ cofEvalId φ = false then
            some (pushoutRecFhcomReduct A0 B0 C0 f0 g0 M fl fr fg r r' φ t a)
          else none
      | _ => none

private def tyStepEl {d : Nat} (a : Tm d 0) (sa : Option (Tm d 0)) : Option (Ty d 0) :=
  match sa with
  | some a' => some (.el a')
  | none =>
      match a with
      | .leaf (.cEmpty _) => some .empty
      | .leaf (.cUnit _) => some .unit
      | .leaf (.cBool _) => some .bool
      | .leaf (.cNat _) => some .nat
      | .leaf (.cU _ j) => some (.u j)
      | .binOp .cSum x y => some (.sum (.el x) (.el y))
      | .cBinder .pi x y => some (.pi (.el x) (.el y))
      | .cBinder .sigma x y => some (.sigma (.el x) (.el y))
      | .cPathP x x0 x1 => some (.pathP (.el x) x0 x1)
      | .cGlue φ t e b =>
          if cofEvalId φ = false then some (.glue φ (.el t) e (.el b)) else none
      | .unOp .cList x => some (.list (.el x))
      | .leaf (.cS1 _) => some .s1
      | .unOp .cSusp x => some (.susp (.el x))
      | .unOp .cTrunc x => some (.trunc (.el x))
      | .cId x x0 x1 => some (.id (.el x) x0 x1)
      | .cQuot x r => some (.quot (.el x) (.el r))
      | .cPushout a b c f g => some (.pushout (.el a) (.el b) (.el c) f g)
      | .unOp .lift x => some (.el x)
      | _ => none

/- Pure structural single-step weak-head evaluators (`stepFn` / `tyStepFn`) whose graphs contain
   `Step` and `TyStep`. All nested pattern matches live in the non-recursive helpers above so
   Lean's `mkEqns` generates one flat equation per raw AST constructor. -/
mutual
  def stepFn (S : Sig) : {d : Nat} → Tm d 0 → Option (Tm d 0)
    | _, .var x => Fin.elim0 x
    | _, .const c ls => stepConst S c ls
    | _, .leaf k => stepLeaf k
    | _, .unOp op t => stepUnOp op t (stepFn S t)
    | _, .binOp op a b => stepBinOp op a b (stepFn S a)
    | _, .cBinder _ _ _ => none
    | _, .dim1 op t r => stepDim1 op t r (stepFn S t)
    | _, .triDim1 op a b c r => stepTriDim1 op a b c r
    | _, .coeHit C r r' b => stepCoeHit C r r' b (stepFn S b)
    | _, .emptyRec C t => (stepFn S t).map (.emptyRec C)
    | _, .boolRec C t u0 u1 => stepBoolRec C t u0 u1 (stepFn S t)
    | _, .natRec C z s t => stepNatRec C z s t (stepFn S t)
    | _, .sumRec C u v t => stepSumRec C u v t (stepFn S t)
    | _, .lam _ _ => none
    | _, .plam _ => none
    | _, .split φ t ψ u => stepSplit φ t ψ u
    | _, .com A r r' φ t b => stepCom A r r' φ t b (tyStepFn S A) (stepFn S b)
    | _, .fhcom A r r' φ t b => stepFhcom A r r' φ t b
    | _, .ann t _ => some t
    | _, .cPathP _ _ _ => none
    | _, .cGlue φ t _ _ => if cofEvalId φ = true then some t else none
    | _, .glueTm φ _ _ _ t _ => if cofEvalId φ = true then some t else none
    | _, .unglue φ e B g => stepUnglue φ e B g (stepFn S g)
    | _, .listRec C z c xs => stepListRec C z c xs (stepFn S xs)
    | _, .loop r => stepLoop r
    | _, .s1Rec C b l x => stepS1Rec C b l x (stepFn S x)
    | _, .suspRec C nTerm sTerm m x => stepSuspRec C nTerm sTerm m x (stepFn S x)
    | _, .squash x y r => stepSquash x y r
    | _, .truncRec C f sq x => stepTruncRec C f sq x (stepFn S x)
    | _, .idIn _ _ => none
    | _, .idRec A a0 C dTerm e => stepIdRec A a0 C dTerm e (stepFn S e)
    | _, .cId _ _ _ => none
    | _, .quotTrunc x y p q r s => stepQuotTrunc x y p q r s
    | _, .quotRec C f eq tr x => stepQuotRec C f eq tr x (stepFn S x)
    | _, .cQuot _ _ => none
    | _, .pushoutRec M fl fr fg x => stepPushoutRec M fl fr fg x (stepFn S x)
    | _, .cPushout _ _ _ _ _ => none

  def tyStepFn (S : Sig) : {d : Nat} → Ty d 0 → Option (Ty d 0)
    | _, .el a => tyStepEl a (stepFn S a)
    | _, .glue φ T _ _ => if cofEvalId φ = true then some T else none
    | _, _ => none
end

private theorem stepFn_com_s1_none {S : Sig} {d : Nat} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {a : Tm d 0} (hne : r ≠ r') (hφ : cofEvalId φ = false) :
    stepFn S (.com .s1 r r' φ t a) = none := by
  simp [stepFn, stepCom, tyStepFn, hne, hφ]

private theorem stepFn_fhcom_susp_none {S : Sig} {d : Nat} {A : Ty d 0} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {a : Tm d 0} (hne : r ≠ r') (hφ : cofEvalId φ = false) :
    stepFn S (.fhcom (.susp A) r r' φ t a) = none := by
  simp [stepFn, stepFhcom, Ty.isDiscreteHead, hne, hφ]

private theorem stepFn_fhcom_trunc_none {S : Sig} {d : Nat} {A : Ty d 0} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {a : Tm d 0} (hne : r ≠ r') (hφ : cofEvalId φ = false) :
    stepFn S (.fhcom (.trunc A) r r' φ t a) = none := by
  simp [stepFn, stepFhcom, Ty.isDiscreteHead, hne, hφ]

private theorem stepFn_fhcom_id_none {S : Sig} {d : Nat} {A : Ty d 0} {a0 a1 : Tm d 0}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) 0} {a : Tm d 0}
    (hne : r ≠ r') (hφ : cofEvalId φ = false) :
    stepFn S (.fhcom (.id A a0 a1) r r' φ t a) = none := by
  simp [stepFn, stepFhcom, Ty.isDiscreteHead, hne, hφ]

private theorem stepFn_fhcom_quot_none {S : Sig} {d : Nat} {A : Ty d 0} {R : Ty d 2}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) 0} {a : Tm d 0}
    (hne : r ≠ r') (hφ : cofEvalId φ = false) :
    stepFn S (.fhcom (.quot A R) r r' φ t a) = none := by
  simp [stepFn, stepFhcom, Ty.isDiscreteHead, hne, hφ]

private theorem stepFn_fhcom_pushout_none {S : Sig} {d : Nat} {A B C : Ty d 0} {f g : Tm d 0}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) 0} {a : Tm d 0}
    (hne : r ≠ r') (hφ : cofEvalId φ = false) :
    stepFn S (.fhcom (.pushout A B C f g) r r' φ t a) = none := by
  simp [stepFn, stepFhcom, Ty.isDiscreteHead, hne, hφ]

mutual
  theorem step_sound_fn {S : Sig} :
      ∀ {d : Nat} {t t' : Tm d 0}, Step S t t' → stepFn S t = some t'
    | _, _, _, .const_def hlu hlen => by simp [stepFn, stepConst, hlu, hlen]
    | _, _, _, .const_opaque hlu hlen => by simp [stepFn, stepConst, hlu, hlen]
    | _, _, _, .ann _ _ => by simp [stepFn]
    | _, _, _, .boolRec_true _ _ _ => by simp [stepFn, stepBoolRec, stepLeaf]
    | _, _, _, .boolRec_false _ _ _ => by simp [stepFn, stepBoolRec, stepLeaf]
    | _, _, _, .natLit_zero => by simp [stepFn, stepLeaf]
    | _, _, _, .natLit_succ _ => by simp [stepFn, stepLeaf]
    | _, _, _, .natRec_zero _ _ _ => by simp [stepFn, stepNatRec, stepLeaf]
    | _, _, _, .natRec_succ _ _ _ _ => by simp [stepFn, stepNatRec, stepUnOp]
    | _, _, _, .sumRec_inl _ _ _ _ => by simp [stepFn, stepSumRec, stepUnOp]
    | _, _, _, .sumRec_inr _ _ _ _ => by simp [stepFn, stepSumRec, stepUnOp]
    | _, _, _, .listRec_nil _ _ _ => by simp [stepFn, stepListRec, stepLeaf]
    | _, _, _, .listRec_cons _ _ _ _ _ => by simp [stepFn, stepListRec, stepBinOp]
    | _, _, _, .loop_zero => by simp [stepFn, stepLoop]
    | _, _, _, .loop_one => by simp [stepFn, stepLoop]
    | _, _, _, .s1Rec_base _ _ _ => by simp [stepFn, stepS1Rec, stepLeaf]
    | _, _, _, .s1Rec_loop _ _ _ _ => by simp [stepFn, stepS1Rec, stepLoop]
    | _, _, _, .s1Rec_com _ _ _ _ _ _ _ _ hne hφ => by
        simp [stepFn, stepS1Rec, stepFn_com_s1_none hne hφ, hne, hφ]
    | _, _, _, .merid_zero _ => by simp [stepFn, stepDim1]
    | _, _, _, .merid_one _ => by simp [stepFn, stepDim1]
    | _, _, _, .suspRec_north _ _ _ _ => by simp [stepFn, stepSuspRec, stepLeaf]
    | _, _, _, .suspRec_south _ _ _ _ => by simp [stepFn, stepSuspRec, stepLeaf]
    | _, _, _, .suspRec_merid _ _ _ _ _ _ => by simp [stepFn, stepSuspRec, stepDim1]
    | _, _, _, .suspRec_fhcom _ _ _ _ _ _ _ _ _ _ hne hφ => by
        simp [stepFn, stepSuspRec, stepFn_fhcom_susp_none hne hφ, hne, hφ]
    | _, _, _, .coeSusp_refl _ _ _ _ heq => by simp [stepFn, stepCoeHit, heq]
    | _, _, _, .coeSusp_north _ _ _ hne => by simp [stepFn, stepCoeHit, stepLeaf, hne]
    | _, _, _, .coeSusp_south _ _ _ hne => by simp [stepFn, stepCoeHit, stepLeaf, hne]
    | _, _, _, .coeSusp_merid _ _ _ _ _ hne => by simp [stepFn, stepCoeHit, stepDim1, hne]
    | _, _, _, .coeSusp_fhcom _ _ _ _ _ _ _ _ _ hne hs hψ => by
        simp [stepFn, stepCoeHit, stepFn_fhcom_susp_none hs hψ, hne, hs, hψ]
    | _, _, _, .squash_zero _ _ => by simp [stepFn, stepSquash]
    | _, _, _, .squash_one _ _ => by simp [stepFn, stepSquash]
    | _, _, _, .truncRec_inTrunc _ _ _ _ => by simp [stepFn, stepTruncRec, stepUnOp]
    | _, _, _, .truncRec_squash _ _ _ _ _ _ => by simp [stepFn, stepTruncRec, stepSquash]
    | _, _, _, .truncRec_fhcom _ _ _ _ _ _ _ _ _ hne hφ => by
        simp [stepFn, stepTruncRec, stepFn_fhcom_trunc_none hne hφ, hne, hφ]
    | _, _, _, .coeTrunc_refl _ _ _ _ heq => by simp [stepFn, stepCoeHit, heq]
    | _, _, _, .coeTrunc_inTrunc _ _ _ _ hne => by simp [stepFn, stepCoeHit, stepUnOp, hne]
    | _, _, _, .coeTrunc_squash _ _ _ _ _ _ hne => by simp [stepFn, stepCoeHit, stepSquash, hne]
    | _, _, _, .coeTrunc_fhcom _ _ _ _ _ _ _ _ _ hne hs hψ => by
        simp [stepFn, stepCoeHit, stepFn_fhcom_trunc_none hs hψ, hne, hs, hψ]
    | _, _, _, .idRec_idIn _ _ _ _ _ _ => by simp [stepFn, stepIdRec]
    | _, _, _, .idRec_fhcom _ _ _ _ _ _ _ _ _ _ _ _ hne hφ => by
        simp [stepFn, stepIdRec, stepFn_fhcom_id_none hne hφ, hne, hφ]
    | _, _, _, .coeId_refl _ _ _ _ _ _ heq => by simp [stepFn, stepCoeHit, heq]
    | _, _, _, .coeId_idIn _ _ _ _ _ _ _ hne => by simp [stepFn, stepCoeHit, hne]
    | _, _, _, .coeId_fhcom _ _ _ _ _ _ _ _ _ _ _ _ _ hne hs hψ => by
        simp [stepFn, stepCoeHit, stepFn_fhcom_id_none hs hψ, hne, hs, hψ]
    | _, _, _, .quotEq_zero _ _ _ => by simp [stepFn, stepTriDim1]
    | _, _, _, .quotEq_one _ _ _ => by simp [stepFn, stepTriDim1]
    | _, _, _, .quotTrunc_r0 _ _ _ _ _ => by simp [stepFn, stepQuotTrunc]
    | _, _, _, .quotTrunc_r1 _ _ _ _ _ => by simp [stepFn, stepQuotTrunc]
    | _, _, _, .quotTrunc_s0 _ _ _ _ _ => by simp [stepFn, stepQuotTrunc]
    | _, _, _, .quotTrunc_s1 _ _ _ _ _ => by simp [stepFn, stepQuotTrunc]
    | _, _, _, .quotRec_quotIn _ _ _ _ _ => by simp [stepFn, stepQuotRec, stepUnOp]
    | _, _, _, .quotRec_quotEq _ _ _ _ _ _ _ _ => by simp [stepFn, stepQuotRec, stepTriDim1]
    | _, _, _, .quotRec_quotTrunc _ _ _ _ _ _ _ _ _ _ => by simp [stepFn, stepQuotRec, stepQuotTrunc]
    | _, _, _, .quotRec_fhcom _ _ _ _ _ _ _ _ _ _ _ hne hφ => by
        simp [stepFn, stepQuotRec, stepFn_fhcom_quot_none hne hφ, hne, hφ]
    | _, _, _, .coeQuot_refl _ _ _ _ _ heq => by simp [stepFn, stepCoeHit, heq]
    | _, _, _, .coeQuot_quotIn _ _ _ _ _ hne => by simp [stepFn, stepCoeHit, stepUnOp, hne]
    | _, _, _, .coeQuot_quotEq _ _ _ _ _ _ _ _ hne => by simp [stepFn, stepCoeHit, stepTriDim1, hne]
    | _, _, _, .coeQuot_quotTrunc _ _ _ _ _ _ _ _ _ _ hne => by simp [stepFn, stepCoeHit, stepQuotTrunc, hne]
    | _, _, _, .coeQuot_fhcom _ _ _ _ _ _ _ _ _ _ _ hne hs hψ => by
        simp [stepFn, stepCoeHit, stepFn_fhcom_quot_none hs hψ, hne, hs, hψ]
    | _, _, _, .glueP_zero _ _ _ => by simp [stepFn, stepTriDim1]
    | _, _, _, .glueP_one _ _ _ => by simp [stepFn, stepTriDim1]
    | _, _, _, .pushoutRec_inlP _ _ _ _ _ => by simp [stepFn, stepPushoutRec, stepUnOp]
    | _, _, _, .pushoutRec_inrP _ _ _ _ _ => by simp [stepFn, stepPushoutRec, stepUnOp]
    | _, _, _, .pushoutRec_glueP _ _ _ _ _ _ _ _ => by simp [stepFn, stepPushoutRec, stepTriDim1]
    | _, _, _, .pushoutRec_fhcom _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne hφ => by
        simp [stepFn, stepPushoutRec, stepFn_fhcom_pushout_none hne hφ, hne, hφ]
    | _, _, _, .coePushout_refl _ _ _ _ _ _ _ _ heq => by simp [stepFn, stepCoeHit, heq]
    | _, _, _, .coePushout_inlP _ _ _ _ _ _ _ _ hne => by simp [stepFn, stepCoeHit, stepUnOp, hne]
    | _, _, _, .coePushout_inrP _ _ _ _ _ _ _ _ hne => by simp [stepFn, stepCoeHit, stepUnOp, hne]
    | _, _, _, .coePushout_glueP _ _ _ _ _ _ _ _ _ _ _ hne => by simp [stepFn, stepCoeHit, stepTriDim1, hne]
    | _, _, _, .coePushout_fhcom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne hs hψ => by
        simp [stepFn, stepCoeHit, stepFn_fhcom_pushout_none hs hψ, hne, hs, hψ]
    | _, _, _, .app_lam _ _ _ => by simp [stepFn, stepBinOp]
    | _, _, _, .fst_pair _ _ => by simp [stepFn, stepUnOp, stepBinOp]
    | _, _, _, .snd_pair _ _ => by simp [stepFn, stepUnOp, stepBinOp]
    | _, _, _, .papp_plam _ _ => by simp [stepFn, stepDim1]
    | _, _, _, .split_l _ _ _ _ hφ => by simp [stepFn, stepSplit, hφ]
    | _, _, _, .split_r _ _ _ _ hφ hψ => by simp [stepFn, stepSplit, hφ, hψ]
    | _, _, _, .cGlue_face _ _ _ _ hφ => by simp [stepFn, hφ]
    | _, _, _, .glueTm_face _ _ _ _ _ _ hφ => by simp [stepFn, hφ]
    | _, _, _, .unglue_face _ _ _ _ hφ => by simp [stepFn, stepUnglue, hφ]
    | _, _, _, .unglue_beta _ _ _ _ _ _ _ _ _ hφ hφ' => by simp [stepFn, stepUnglue, hφ, hφ']
    | _, _, _, .unglue_step hφ hs => by simp [stepFn, stepUnglue, hφ, step_sound_fn hs]
    | _, _, _, .fhcom_to_com _ _ _ _ _ _ hd => by simp [stepFn, stepFhcom, hd]
    | _, _, _, .fhcom_susp_refl _ _ _ _ _ _ heq => by simp [stepFn, stepFhcom, Ty.isDiscreteHead, heq]
    | _, _, _, .fhcom_susp_face _ _ _ _ _ _ hne hφ => by simp [stepFn, stepFhcom, Ty.isDiscreteHead, hne, hφ]
    | _, _, _, .fhcom_trunc_refl _ _ _ _ _ _ heq => by simp [stepFn, stepFhcom, Ty.isDiscreteHead, heq]
    | _, _, _, .fhcom_trunc_face _ _ _ _ _ _ hne hφ => by simp [stepFn, stepFhcom, Ty.isDiscreteHead, hne, hφ]
    | _, _, _, .fhcom_id_refl _ _ _ _ _ _ _ _ heq => by simp [stepFn, stepFhcom, Ty.isDiscreteHead, heq]
    | _, _, _, .fhcom_id_face _ _ _ _ _ _ _ _ hne hφ => by simp [stepFn, stepFhcom, Ty.isDiscreteHead, hne, hφ]
    | _, _, _, .fhcom_quot_refl _ _ _ _ _ _ _ heq => by simp [stepFn, stepFhcom, Ty.isDiscreteHead, heq]
    | _, _, _, .fhcom_quot_face _ _ _ _ _ _ _ hne hφ => by simp [stepFn, stepFhcom, Ty.isDiscreteHead, hne, hφ]
    | _, _, _, .fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ heq => by simp [stepFn, stepFhcom, Ty.isDiscreteHead, heq]
    | _, _, _, .fhcom_pushout_face _ _ _ _ _ _ _ _ _ _ hne hφ => by simp [stepFn, stepFhcom, Ty.isDiscreteHead, hne, hφ]
    | _, _, _, .com_refl _ _ _ _ _ _ heq => by simp [stepFn, stepCom, heq]
    | _, _, _, .com_face _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, hne, hφ]
    | _, _, _, .com_ty_step hne hφ hty => by simp [stepFn, stepCom, hne, hφ, tyStep_sound_fn hty]
    | _, _, _, .com_unit _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, hne, hφ]
    | _, _, _, .com_bool_true _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, stepLeaf, hne, hφ]
    | _, _, _, .com_bool_false _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, stepLeaf, hne, hφ]
    | _, _, _, .com_bool_step hne hφ hs => by simp [stepFn, stepCom, tyStepFn, hne, hφ, step_sound_fn hs]
    | _, _, _, .com_nat_zero _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, stepLeaf, hne, hφ]
    | _, _, _, .com_nat_succ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, stepUnOp, hne, hφ]
    | _, _, _, .com_nat_step hne hφ hs => by simp [stepFn, stepCom, tyStepFn, hne, hφ, step_sound_fn hs]
    | _, _, _, .com_sum_inl _ _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, stepUnOp, hne, hφ]
    | _, _, _, .com_sum_inr _ _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, stepUnOp, hne, hφ]
    | _, _, _, .com_sum_step hne hφ hs => by simp [stepFn, stepCom, tyStepFn, hne, hφ, step_sound_fn hs]
    | _, _, _, .com_list_nil _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, stepLeaf, hne, hφ]
    | _, _, _, .com_list_cons _ _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, stepBinOp, hne, hφ]
    | _, _, _, .com_list_step hne hφ hs => by simp [stepFn, stepCom, tyStepFn, hne, hφ, step_sound_fn hs]
    | _, _, _, .com_pi _ _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, hne, hφ]
    | _, _, _, .com_sigma _ _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, hne, hφ]
    | _, _, _, .com_pathP _ _ _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, hne, hφ]
    | _, _, _, .com_u _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, hne, hφ]
    | _, _, _, .com_glue _ _ _ _ _ _ _ _ _ hne hφ hα => by simp [stepFn, stepCom, tyStepFn, hne, hφ, hα]
    | _, _, _, .com_susp _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, hne, hφ]
    | _, _, _, .com_trunc _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, hne, hφ]
    | _, _, _, .com_id _ _ _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, hne, hφ]
    | _, _, _, .com_quot _ _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, hne, hφ]
    | _, _, _, .com_pushout _ _ _ _ _ _ _ _ _ _ hne hφ => by simp [stepFn, stepCom, tyStepFn, hne, hφ]
    | _, _, _, .emptyRec_step hs => by simp [stepFn, step_sound_fn hs]
    | _, _, _, .boolRec_step hs => by simp [stepFn, stepBoolRec, step_sound_fn hs]
    | _, _, _, .natRec_step hs => by simp [stepFn, stepNatRec, step_sound_fn hs]
    | _, _, _, .sumRec_step hs => by simp [stepFn, stepSumRec, step_sound_fn hs]
    | _, _, _, .listRec_step hs => by simp [stepFn, stepListRec, step_sound_fn hs]
    | _, _, _, .s1Rec_step hs => by simp [stepFn, stepS1Rec, step_sound_fn hs]
    | _, _, _, .suspRec_step hs => by simp [stepFn, stepSuspRec, step_sound_fn hs]
    | _, _, _, .coeSusp_step hne hs => by simp [stepFn, stepCoeHit, hne, step_sound_fn hs]
    | _, _, _, .truncRec_step hs => by simp [stepFn, stepTruncRec, step_sound_fn hs]
    | _, _, _, .coeTrunc_step hne hs => by simp [stepFn, stepCoeHit, hne, step_sound_fn hs]
    | _, _, _, .idRec_step hs => by simp [stepFn, stepIdRec, step_sound_fn hs]
    | _, _, _, .coeId_step hne hs => by simp [stepFn, stepCoeHit, hne, step_sound_fn hs]
    | _, _, _, .quotRec_step hs => by simp [stepFn, stepQuotRec, step_sound_fn hs]
    | _, _, _, .coeQuot_step hne hs => by simp [stepFn, stepCoeHit, hne, step_sound_fn hs]
    | _, _, _, .pushoutRec_step hs => by simp [stepFn, stepPushoutRec, step_sound_fn hs]
    | _, _, _, .coePushout_step hne hs => by simp [stepFn, stepCoeHit, hne, step_sound_fn hs]
    | _, _, _, .app_step hs => by simp [stepFn, stepBinOp, step_sound_fn hs]
    | _, _, _, .fst_step hs => by simp [stepFn, stepUnOp, step_sound_fn hs]
    | _, _, _, .snd_step hs => by simp [stepFn, stepUnOp, step_sound_fn hs]
    | _, _, _, .papp_step hs => by simp [stepFn, stepDim1, step_sound_fn hs]

  theorem tyStep_sound_fn {S : Sig} :
      ∀ {d : Nat} {A A' : Ty d 0}, TyStep S A A' → tyStepFn S A = some A'
    | _, _, _, .el_cEmpty _ => by simp [tyStepFn, tyStepEl, stepFn, stepLeaf]
    | _, _, _, .el_cUnit _ => by simp [tyStepFn, tyStepEl, stepFn, stepLeaf]
    | _, _, _, .el_cBool _ => by simp [tyStepFn, tyStepEl, stepFn, stepLeaf]
    | _, _, _, .el_cNat _ => by simp [tyStepFn, tyStepEl, stepFn, stepLeaf]
    | _, _, _, .el_cU _ _ => by simp [tyStepFn, tyStepEl, stepFn, stepLeaf]
    | _, _, _, .el_cSum _ _ => by simp [tyStepFn, tyStepEl, stepFn, stepBinOp]
    | _, _, _, .el_cPi _ _ => by simp [tyStepFn, tyStepEl, stepFn]
    | _, _, _, .el_cSigma _ _ => by simp [tyStepFn, tyStepEl, stepFn]
    | _, _, _, .el_cPathP _ _ _ => by simp [tyStepFn, tyStepEl, stepFn]
    | _, _, _, .el_cGlue _ _ _ _ hφ => by simp [tyStepFn, tyStepEl, stepFn, hφ]
    | _, _, _, .el_cList _ => by simp [tyStepFn, tyStepEl, stepFn, stepUnOp]
    | _, _, _, .el_cS1 _ => by simp [tyStepFn, tyStepEl, stepFn, stepLeaf]
    | _, _, _, .el_cSusp _ => by simp [tyStepFn, tyStepEl, stepFn, stepUnOp]
    | _, _, _, .el_cTrunc _ => by simp [tyStepFn, tyStepEl, stepFn, stepUnOp]
    | _, _, _, .el_cId _ _ _ => by simp [tyStepFn, tyStepEl, stepFn]
    | _, _, _, .el_cQuot _ _ => by simp [tyStepFn, tyStepEl, stepFn]
    | _, _, _, .el_cPushout _ _ _ _ _ => by simp [tyStepFn, tyStepEl, stepFn]
    | _, _, _, .el_lift _ => by simp [tyStepFn, tyStepEl, stepFn, stepUnOp]
    | _, _, _, .el_step hs => by simp [tyStepFn, tyStepEl, step_sound_fn hs]
    | _, _, _, .glue_face _ _ _ _ hφ => by simp [tyStepFn, hφ]
end

theorem step_det {S : Sig} {d : Nat} {t t1 t2 : Tm d 0}
    (h1 : Step S t t1) (h2 : Step S t t2) : t1 = t2 :=
  Option.some.inj ((step_sound_fn h1).symm.trans (step_sound_fn h2))

theorem tyStep_det {S : Sig} {d : Nat} {A A1 A2 : Ty d 0}
    (h1 : TyStep S A A1) (h2 : TyStep S A A2) : A1 = A2 :=
  Option.some.inj ((tyStep_sound_fn h1).symm.trans (tyStep_sound_fn h2))

private theorem not_step_of_fn_none {S : Sig} {d : Nat} {t : Tm d 0}
    (h : stepFn S t = none) (w : Tm d 0) : ¬ Step S t w :=
  fun hs => by rw [step_sound_fn hs] at h; cases h

private theorem not_tyStep_of_fn_none {S : Sig} {d : Nat} {A : Ty d 0}
    (h : tyStepFn S A = none) (W : Ty d 0) : ¬ TyStep S A W :=
  fun hs => by rw [tyStep_sound_fn hs] at h; cases h

theorem not_step_tt {S : Sig} {d : Nat} (w : Tm d 0) : ¬ Step S .tt w := not_step_of_fn_none (by simp [stepFn, stepLeaf]) w
theorem not_step_true {S : Sig} {d : Nat} (w : Tm d 0) : ¬ Step S .true w := not_step_of_fn_none (by simp [stepFn, stepLeaf]) w
theorem not_step_false {S : Sig} {d : Nat} (w : Tm d 0) : ¬ Step S .false w := not_step_of_fn_none (by simp [stepFn, stepLeaf]) w
theorem not_step_zero {S : Sig} {d : Nat} (w : Tm d 0) : ¬ Step S .zero w := not_step_of_fn_none (by simp [stepFn, stepLeaf]) w
theorem not_step_succ {S : Sig} {d : Nat} {t : Tm d 0} (w : Tm d 0) : ¬ Step S (.succ t) w := not_step_of_fn_none (by simp [stepFn, stepUnOp]) w
theorem not_step_inl {S : Sig} {d : Nat} {a : Tm d 0} (w : Tm d 0) : ¬ Step S (.inl a) w := not_step_of_fn_none (by simp [stepFn, stepUnOp]) w
theorem not_step_inr {S : Sig} {d : Nat} {b : Tm d 0} (w : Tm d 0) : ¬ Step S (.inr b) w := not_step_of_fn_none (by simp [stepFn, stepUnOp]) w
theorem not_step_nil {S : Sig} {d : Nat} (w : Tm d 0) : ¬ Step S .nil w := not_step_of_fn_none (by simp [stepFn, stepLeaf]) w
theorem not_step_cons {S : Sig} {d : Nat} {h t : Tm d 0} (w : Tm d 0) : ¬ Step S (.cons h t) w := not_step_of_fn_none (by simp [stepFn, stepBinOp]) w
theorem not_step_lam {S : Sig} {d : Nat} {A : Ty d 0} {t : Tm d 1} (w : Tm d 0) :
    ¬ Step S (.lam A t) w := not_step_of_fn_none (by simp [stepFn]) w
theorem not_step_pair {S : Sig} {d : Nat} {a b : Tm d 0} (w : Tm d 0) :
    ¬ Step S (.pair a b) w := not_step_of_fn_none (by simp [stepFn, stepBinOp]) w
theorem not_step_plam {S : Sig} {d : Nat} {t : Tm (d + 1) 0} (w : Tm d 0) :
    ¬ Step S (.plam t) w := not_step_of_fn_none (by simp [stepFn]) w
theorem not_step_glueTm {S : Sig} {d : Nat} {φ : Cof d} {T : Ty d 0} {e : Tm d 0} {B : Ty d 0}
    {t a : Tm d 0} (hφ : cofEvalId φ = false) (w : Tm d 0) :
    ¬ Step S (.glueTm φ T e B t a) w :=
  not_step_of_fn_none (by simp [stepFn, hφ]) w

theorem not_tyStep_empty {S : Sig} {d : Nat} (W : Ty d 0) : ¬ TyStep S .empty W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_tyStep_unit {S : Sig} {d : Nat} (W : Ty d 0) : ¬ TyStep S .unit W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_tyStep_bool {S : Sig} {d : Nat} (W : Ty d 0) : ¬ TyStep S .bool W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_tyStep_nat {S : Sig} {d : Nat} (W : Ty d 0) : ¬ TyStep S .nat W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_tyStep_u {S : Sig} {d : Nat} {l : Lvl} (W : Ty d 0) : ¬ TyStep S (.u l) W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_tyStep_sum {S : Sig} {d : Nat} {A B : Ty d 0} (W : Ty d 0) : ¬ TyStep S (.sum A B) W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_step_base {S : Sig} {d : Nat} (v : Tm d 0) : ¬ Step S (d := d) .base v := not_step_of_fn_none (by simp [stepFn, stepLeaf]) v
theorem not_step_loop_var {S : Sig} {d : Nat} {i : Fin d} (v : Tm d 0) : ¬ Step S (.loop (.var i)) v := not_step_of_fn_none (by simp [stepFn, stepLoop]) v
theorem not_step_com_s1 {S : Sig} {d : Nat} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {a : Tm d 0} (hne : r ≠ r') (hφ : cofEvalId φ = false) (v : Tm d 0) :
    ¬ Step S (.com .s1 r r' φ t a) v :=
  not_step_of_fn_none (stepFn_com_s1_none hne hφ) v
theorem not_tyStep_list {S : Sig} {d : Nat} {A : Ty d 0} (W : Ty d 0) : ¬ TyStep S (.list A) W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_tyStep_s1 {S : Sig} {d : Nat} (W : Ty d 0) : ¬ TyStep S (d := d) .s1 W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_tyStep_susp {S : Sig} {d : Nat} {A : Ty d 0} (W : Ty d 0) : ¬ TyStep S (.susp A) W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_step_north {S : Sig} {d : Nat} (v : Tm d 0) : ¬ Step S (d := d) .north v := not_step_of_fn_none (by simp [stepFn, stepLeaf]) v
theorem not_step_south {S : Sig} {d : Nat} (v : Tm d 0) : ¬ Step S (d := d) .south v := not_step_of_fn_none (by simp [stepFn, stepLeaf]) v
theorem not_step_merid_var {S : Sig} {d : Nat} {a : Tm d 0} {i : Fin d} (v : Tm d 0) :
    ¬ Step S (.merid a (.var i)) v := not_step_of_fn_none (by simp [stepFn, stepDim1]) v
theorem not_step_fhcom_susp {S : Sig} {d : Nat} {A : Ty d 0} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {a : Tm d 0} (hne : r ≠ r') (hφ : cofEvalId φ = false) (v : Tm d 0) :
    ¬ Step S (.fhcom (.susp A) r r' φ t a) v :=
  not_step_of_fn_none (stepFn_fhcom_susp_none hne hφ) v
theorem not_tyStep_trunc {S : Sig} {d : Nat} {A : Ty d 0} (W : Ty d 0) : ¬ TyStep S (.trunc A) W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_step_inTrunc {S : Sig} {d : Nat} {a : Tm d 0} (v : Tm d 0) : ¬ Step S (.inTrunc a) v := not_step_of_fn_none (by simp [stepFn, stepUnOp]) v
theorem not_step_squash_var {S : Sig} {d : Nat} {x y : Tm d 0} {i : Fin d} (v : Tm d 0) :
    ¬ Step S (.squash x y (.var i)) v := not_step_of_fn_none (by simp [stepFn, stepSquash]) v
theorem not_step_fhcom_trunc {S : Sig} {d : Nat} {A : Ty d 0} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {a : Tm d 0} (hne : r ≠ r') (hφ : cofEvalId φ = false) (v : Tm d 0) :
    ¬ Step S (.fhcom (.trunc A) r r' φ t a) v :=
  not_step_of_fn_none (stepFn_fhcom_trunc_none hne hφ) v
theorem not_tyStep_id {S : Sig} {d : Nat} {A : Ty d 0} {a0 a1 : Tm d 0} (W : Ty d 0) :
    ¬ TyStep S (.id A a0 a1) W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_step_idIn {S : Sig} {d : Nat} {φ : Cof d} {p : Tm d 0} (v : Tm d 0) :
    ¬ Step S (.idIn φ p) v := not_step_of_fn_none (by simp [stepFn]) v
theorem not_step_fhcom_id {S : Sig} {d : Nat} {A : Ty d 0} {a0 a1 : Tm d 0} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {a : Tm d 0} (hne : r ≠ r') (hφ : cofEvalId φ = false) (v : Tm d 0) :
    ¬ Step S (.fhcom (.id A a0 a1) r r' φ t a) v :=
  not_step_of_fn_none (stepFn_fhcom_id_none hne hφ) v
theorem not_tyStep_quot {S : Sig} {d : Nat} {A : Ty d 0} {R : Ty d 2} (W : Ty d 0) :
    ¬ TyStep S (.quot A R) W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_step_quotIn {S : Sig} {d : Nat} {a : Tm d 0} (v : Tm d 0) :
    ¬ Step S (.quotIn a) v := not_step_of_fn_none (by simp [stepFn, stepUnOp]) v
theorem not_step_quotEq_var {S : Sig} {d : Nat} {a0 a1 rel : Tm d 0} {i : Fin d} (v : Tm d 0) :
    ¬ Step S (.quotEq a0 a1 rel (.var i)) v := not_step_of_fn_none (by simp [stepFn, stepTriDim1]) v
theorem not_step_quotTrunc_var {S : Sig} {d : Nat} {x y p q : Tm d 0} {i j : Fin d} (v : Tm d 0) :
    ¬ Step S (.quotTrunc x y p q (.var i) (.var j)) v := not_step_of_fn_none (by simp [stepFn, stepQuotTrunc]) v
theorem not_step_fhcom_quot {S : Sig} {d : Nat} {A : Ty d 0} {R : Ty d 2} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {a : Tm d 0} (hne : r ≠ r') (hφ : cofEvalId φ = false) (v : Tm d 0) :
    ¬ Step S (.fhcom (.quot A R) r r' φ t a) v :=
  not_step_of_fn_none (stepFn_fhcom_quot_none hne hφ) v
theorem not_tyStep_pushout {S : Sig} {d : Nat} {A B C : Ty d 0} {f g : Tm d 0} (W : Ty d 0) :
    ¬ TyStep S (.pushout A B C f g) W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_step_inlP {S : Sig} {d : Nat} {a : Tm d 0} (v : Tm d 0) :
    ¬ Step S (.inlP a) v := not_step_of_fn_none (by simp [stepFn, stepUnOp]) v
theorem not_step_inrP {S : Sig} {d : Nat} {b : Tm d 0} (v : Tm d 0) :
    ¬ Step S (.inrP b) v := not_step_of_fn_none (by simp [stepFn, stepUnOp]) v
theorem not_step_glueP_var {S : Sig} {d : Nat} {f g c : Tm d 0} {i : Fin d} (v : Tm d 0) :
    ¬ Step S (.glueP f g c (.var i)) v := not_step_of_fn_none (by simp [stepFn, stepTriDim1]) v
theorem not_step_fhcom_pushout {S : Sig} {d : Nat} {A B C : Ty d 0} {f g : Tm d 0} {r r' : Dim d}
    {φ : Cof d} {t : Tm (d + 1) 0} {a : Tm d 0} (hne : r ≠ r') (hφ : cofEvalId φ = false) (v : Tm d 0) :
    ¬ Step S (.fhcom (.pushout A B C f g) r r' φ t a) v :=
  not_step_of_fn_none (stepFn_fhcom_pushout_none hne hφ) v
theorem not_tyStep_pi {S : Sig} {d : Nat} {A : Ty d 0} {B : Ty d 1} (W : Ty d 0) : ¬ TyStep S (.pi A B) W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_tyStep_sigma {S : Sig} {d : Nat} {A : Ty d 0} {B : Ty d 1} (W : Ty d 0) : ¬ TyStep S (.sigma A B) W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_tyStep_pathP {S : Sig} {d : Nat} {A : Ty (d + 1) 0} {a0 a1 : Tm d 0} (W : Ty d 0) :
    ¬ TyStep S (.pathP A a0 a1) W := not_tyStep_of_fn_none (by simp [tyStepFn]) W
theorem not_tyStep_glue {S : Sig} {d : Nat} {φ : Cof d} {T : Ty d 0} {e : Tm d 0} {B : Ty d 0}
    (hφ : cofEvalId φ = false) (W : Ty d 0) : ¬ TyStep S (.glue φ T e B) W :=
  not_tyStep_of_fn_none (by simp [tyStepFn, hφ]) W

theorem steps_linear {S : Sig} {d : Nat} {t u v : Tm d 0}
    (h1 : Steps S t u) (h2 : Steps S t v) : Steps S u v ∨ Steps S v u := by
  induction h1 generalizing v with
  | refl => exact Or.inl h2
  | head hs1 _ ih =>
      cases h2 with
      | refl => exact Or.inr (.head hs1 (by assumption))
      | head hs2 hrest2 =>
          have heq := step_det hs1 hs2
          subst heq
          exact ih hrest2

theorem steps_det_nf {S : Sig} {d : Nat} {t v1 v2 : Tm d 0}
    (h1 : Steps S t v1) (h2 : Steps S t v2)
    (hnf1 : ∀ w, ¬ Step S v1 w) (hnf2 : ∀ w, ¬ Step S v2 w) : v1 = v2 := by
  rcases steps_linear h1 h2 with h | h
  · cases h with
    | refl => rfl
    | head hs _ => exact False.elim (hnf1 _ hs)
  · cases h with
    | refl => rfl
    | head hs _ => exact False.elim (hnf2 _ hs)

theorem steps_expand_iff {S : Sig} {d : Nat} {t t' v : Tm d 0}
    (hstep : Steps S t t') (hnf : ∀ w, ¬ Step S v w) :
    Steps S t v ↔ Steps S t' v := by
  constructor
  · intro hv
    rcases steps_linear hstep hv with h | h
    · exact h
    · cases h with
      | refl => exact .refl
      | head hs _ => exact False.elim (hnf _ hs)
  · intro hv
    exact hstep.trans hv

theorem steps_nf_eq {S : Sig} {d : Nat} {v w : Tm d 0}
    (h : Steps S v w) (hnf : ∀ u, ¬ Step S v u) : v = w := by
  cases h with
  | refl => rfl
  | head hs _ => exact False.elim (hnf _ hs)

theorem tySteps_linear {S : Sig} {d : Nat} {A B C : Ty d 0}
    (h1 : TySteps S A B) (h2 : TySteps S A C) : TySteps S B C ∨ TySteps S C B := by
  induction h1 generalizing C with
  | refl => exact Or.inl h2
  | head hs1 _ ih =>
      cases h2 with
      | refl => exact Or.inr (.head hs1 (by assumption))
      | head hs2 hrest2 =>
          have heq := tyStep_det hs1 hs2
          subst heq
          exact ih hrest2

theorem tySteps_det_nf {S : Sig} {d : Nat} {A V1 V2 : Ty d 0}
    (h1 : TySteps S A V1) (h2 : TySteps S A V2)
    (hnf1 : ∀ W, ¬ TyStep S V1 W) (hnf2 : ∀ W, ¬ TyStep S V2 W) : V1 = V2 := by
  rcases tySteps_linear h1 h2 with h | h
  · cases h with
    | refl => rfl
    | head hs _ => exact False.elim (hnf1 _ hs)
  · cases h with
    | refl => rfl
    | head hs _ => exact False.elim (hnf2 _ hs)

theorem tySteps_expand_iff {S : Sig} {d : Nat} {A A' V : Ty d 0}
    (hstep : TySteps S A A') (hnf : ∀ W, ¬ TyStep S V W) :
    TySteps S A V ↔ TySteps S A' V := by
  constructor
  · intro hv
    rcases tySteps_linear hstep hv with h | h
    · exact h
    · cases h with
      | refl => exact .refl
      | head hs _ => exact False.elim (hnf _ hs)
  · intro hv
    exact hstep.trans hv

theorem tySteps_nf_eq {S : Sig} {d : Nat} {V W : Ty d 0}
    (h : TySteps S V W) (hnf : ∀ U, ¬ TyStep S V U) : V = W := by
  cases h with
  | refl => rfl
  | head hs _ => exact False.elim (hnf _ hs)

/-! ## 4. Signature Monotonicity & Multi-Step Evaluation-Context Congruences -/

mutual
  theorem step_sigPrefix {S S' : Sig} (hPre : SigPrefix S S') :
      ∀ {d : Nat} {t t' : Tm d 0}, Step S t t' → Step S' t t'
    | _, _, _, .const_def hlu hlen => .const_def (hPre _ _ hlu) hlen
    | _, _, _, .const_opaque hlu hlen => .const_opaque (hPre _ _ hlu) hlen
    | _, _, _, .ann _ _ => .ann _ _
    | _, _, _, .boolRec_true _ _ _ => .boolRec_true _ _ _
    | _, _, _, .boolRec_false _ _ _ => .boolRec_false _ _ _
    | _, _, _, .natLit_zero => .natLit_zero
    | _, _, _, .natLit_succ k => .natLit_succ k
    | _, _, _, .natRec_zero _ _ _ => .natRec_zero _ _ _
    | _, _, _, .natRec_succ _ _ _ _ => .natRec_succ _ _ _ _
    | _, _, _, .sumRec_inl _ _ _ _ => .sumRec_inl _ _ _ _
    | _, _, _, .sumRec_inr _ _ _ _ => .sumRec_inr _ _ _ _
    | _, _, _, .listRec_nil _ _ _ => .listRec_nil _ _ _
    | _, _, _, .listRec_cons _ _ _ _ _ => .listRec_cons _ _ _ _ _
    | _, _, _, .loop_zero => .loop_zero
    | _, _, _, .loop_one => .loop_one
    | _, _, _, .s1Rec_base _ _ _ => .s1Rec_base _ _ _
    | _, _, _, .s1Rec_loop _ _ _ _ => .s1Rec_loop _ _ _ _
    | _, _, _, .s1Rec_com _ _ _ _ _ _ _ _ hne hφ => .s1Rec_com _ _ _ _ _ _ _ _ hne hφ
    | _, _, _, .merid_zero _ => .merid_zero _
    | _, _, _, .merid_one _ => .merid_one _
    | _, _, _, .suspRec_north _ _ _ _ => .suspRec_north _ _ _ _
    | _, _, _, .suspRec_south _ _ _ _ => .suspRec_south _ _ _ _
    | _, _, _, .suspRec_merid _ _ _ _ _ _ => .suspRec_merid _ _ _ _ _ _
    | _, _, _, .suspRec_fhcom _ _ _ _ _ _ _ _ _ _ hne hφ => .suspRec_fhcom _ _ _ _ _ _ _ _ _ _ hne hφ
    | _, _, _, .coeSusp_refl _ _ _ _ heq => .coeSusp_refl _ _ _ _ heq
    | _, _, _, .coeSusp_north _ _ _ hne => .coeSusp_north _ _ _ hne
    | _, _, _, .coeSusp_south _ _ _ hne => .coeSusp_south _ _ _ hne
    | _, _, _, .coeSusp_merid _ _ _ _ _ hne => .coeSusp_merid _ _ _ _ _ hne
    | _, _, _, .coeSusp_fhcom _ _ _ _ _ _ _ _ _ hne hs hψ => .coeSusp_fhcom _ _ _ _ _ _ _ _ _ hne hs hψ
    | _, _, _, .squash_zero _ _ => .squash_zero _ _
    | _, _, _, .squash_one _ _ => .squash_one _ _
    | _, _, _, .truncRec_inTrunc _ _ _ _ => .truncRec_inTrunc _ _ _ _
    | _, _, _, .truncRec_squash _ _ _ _ _ _ => .truncRec_squash _ _ _ _ _ _
    | _, _, _, .truncRec_fhcom _ _ _ _ _ _ _ _ _ hne hφ => .truncRec_fhcom _ _ _ _ _ _ _ _ _ hne hφ
    | _, _, _, .coeTrunc_refl _ _ _ _ heq => .coeTrunc_refl _ _ _ _ heq
    | _, _, _, .coeTrunc_inTrunc _ _ _ _ hne => .coeTrunc_inTrunc _ _ _ _ hne
    | _, _, _, .coeTrunc_squash _ _ _ _ _ _ hne => .coeTrunc_squash _ _ _ _ _ _ hne
    | _, _, _, .coeTrunc_fhcom _ _ _ _ _ _ _ _ _ hne hs hψ => .coeTrunc_fhcom _ _ _ _ _ _ _ _ _ hne hs hψ
    | _, _, _, .idRec_idIn _ _ _ _ _ _ => .idRec_idIn _ _ _ _ _ _
    | _, _, _, .idRec_fhcom _ _ _ _ _ _ _ _ _ _ _ _ hne hφ => .idRec_fhcom _ _ _ _ _ _ _ _ _ _ _ _ hne hφ
    | _, _, _, .coeId_refl _ _ _ _ _ _ heq => .coeId_refl _ _ _ _ _ _ heq
    | _, _, _, .coeId_idIn _ _ _ _ _ _ _ hne => .coeId_idIn _ _ _ _ _ _ _ hne
    | _, _, _, .coeId_fhcom _ _ _ _ _ _ _ _ _ _ _ _ _ hne hs hψ => .coeId_fhcom _ _ _ _ _ _ _ _ _ _ _ _ _ hne hs hψ
    | _, _, _, .quotEq_zero _ _ _ => .quotEq_zero _ _ _
    | _, _, _, .quotEq_one _ _ _ => .quotEq_one _ _ _
    | _, _, _, .quotTrunc_r0 _ _ _ _ _ => .quotTrunc_r0 _ _ _ _ _
    | _, _, _, .quotTrunc_r1 _ _ _ _ _ => .quotTrunc_r1 _ _ _ _ _
    | _, _, _, .quotTrunc_s0 _ _ _ _ _ => .quotTrunc_s0 _ _ _ _ _
    | _, _, _, .quotTrunc_s1 _ _ _ _ _ => .quotTrunc_s1 _ _ _ _ _
    | _, _, _, .quotRec_quotIn _ _ _ _ _ => .quotRec_quotIn _ _ _ _ _
    | _, _, _, .quotRec_quotEq _ _ _ _ _ _ _ _ => .quotRec_quotEq _ _ _ _ _ _ _ _
    | _, _, _, .quotRec_quotTrunc _ _ _ _ _ _ _ _ _ _ => .quotRec_quotTrunc _ _ _ _ _ _ _ _ _ _
    | _, _, _, .quotRec_fhcom _ _ _ _ _ _ _ _ _ _ _ hne hφ => .quotRec_fhcom _ _ _ _ _ _ _ _ _ _ _ hne hφ
    | _, _, _, .coeQuot_refl _ _ _ _ _ heq => .coeQuot_refl _ _ _ _ _ heq
    | _, _, _, .coeQuot_quotIn _ _ _ _ _ hne => .coeQuot_quotIn _ _ _ _ _ hne
    | _, _, _, .coeQuot_quotEq _ _ _ _ _ _ _ _ hne => .coeQuot_quotEq _ _ _ _ _ _ _ _ hne
    | _, _, _, .coeQuot_quotTrunc _ _ _ _ _ _ _ _ _ _ hne => .coeQuot_quotTrunc _ _ _ _ _ _ _ _ _ _ hne
    | _, _, _, .coeQuot_fhcom _ _ _ _ _ _ _ _ _ _ _ hne hs hψ => .coeQuot_fhcom _ _ _ _ _ _ _ _ _ _ _ hne hs hψ
    | _, _, _, .glueP_zero _ _ _ => .glueP_zero _ _ _
    | _, _, _, .glueP_one _ _ _ => .glueP_one _ _ _
    | _, _, _, .pushoutRec_inlP _ _ _ _ _ => .pushoutRec_inlP _ _ _ _ _
    | _, _, _, .pushoutRec_inrP _ _ _ _ _ => .pushoutRec_inrP _ _ _ _ _
    | _, _, _, .pushoutRec_glueP _ _ _ _ _ _ _ _ => .pushoutRec_glueP _ _ _ _ _ _ _ _
    | _, _, _, .pushoutRec_fhcom _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne hφ =>
        .pushoutRec_fhcom _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne hφ
    | _, _, _, .coePushout_refl _ _ _ _ _ _ _ _ heq => .coePushout_refl _ _ _ _ _ _ _ _ heq
    | _, _, _, .coePushout_inlP _ _ _ _ _ _ _ _ hne => .coePushout_inlP _ _ _ _ _ _ _ _ hne
    | _, _, _, .coePushout_inrP _ _ _ _ _ _ _ _ hne => .coePushout_inrP _ _ _ _ _ _ _ _ hne
    | _, _, _, .coePushout_glueP _ _ _ _ _ _ _ _ _ _ _ hne => .coePushout_glueP _ _ _ _ _ _ _ _ _ _ _ hne
    | _, _, _, .coePushout_fhcom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne hs hψ =>
        .coePushout_fhcom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne hs hψ
    | _, _, _, .app_lam _ _ _ => .app_lam _ _ _
    | _, _, _, .fst_pair _ _ => .fst_pair _ _
    | _, _, _, .snd_pair _ _ => .snd_pair _ _
    | _, _, _, .papp_plam _ _ => .papp_plam _ _
    | _, _, _, .split_l _ _ _ _ hφ => .split_l _ _ _ _ hφ
    | _, _, _, .split_r _ _ _ _ hφ hψ => .split_r _ _ _ _ hφ hψ
    | _, _, _, .cGlue_face _ _ _ _ hφ => .cGlue_face _ _ _ _ hφ
    | _, _, _, .glueTm_face _ _ _ _ _ _ hφ => .glueTm_face _ _ _ _ _ _ hφ
    | _, _, _, .unglue_face _ _ _ _ hφ => .unglue_face _ _ _ _ hφ
    | _, _, _, .unglue_beta _ _ _ _ _ _ _ _ _ hφ hφ' => .unglue_beta _ _ _ _ _ _ _ _ _ hφ hφ'
    | _, _, _, .unglue_step hφ hs => .unglue_step hφ (step_sigPrefix hPre hs)
    | _, _, _, .fhcom_to_com _ _ _ _ _ _ hd => .fhcom_to_com _ _ _ _ _ _ hd
    | _, _, _, .fhcom_susp_refl _ _ _ _ _ _ heq => .fhcom_susp_refl _ _ _ _ _ _ heq
    | _, _, _, .fhcom_susp_face _ _ _ _ _ _ hne hφ => .fhcom_susp_face _ _ _ _ _ _ hne hφ
    | _, _, _, .fhcom_trunc_refl _ _ _ _ _ _ heq => .fhcom_trunc_refl _ _ _ _ _ _ heq
    | _, _, _, .fhcom_trunc_face _ _ _ _ _ _ hne hφ => .fhcom_trunc_face _ _ _ _ _ _ hne hφ
    | _, _, _, .fhcom_id_refl _ _ _ _ _ _ _ _ heq => .fhcom_id_refl _ _ _ _ _ _ _ _ heq
    | _, _, _, .fhcom_id_face _ _ _ _ _ _ _ _ hne hφ => .fhcom_id_face _ _ _ _ _ _ _ _ hne hφ
    | _, _, _, .fhcom_quot_refl _ _ _ _ _ _ _ heq => .fhcom_quot_refl _ _ _ _ _ _ _ heq
    | _, _, _, .fhcom_quot_face _ _ _ _ _ _ _ hne hφ => .fhcom_quot_face _ _ _ _ _ _ _ hne hφ
    | _, _, _, .fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ heq => .fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ heq
    | _, _, _, .fhcom_pushout_face _ _ _ _ _ _ _ _ _ _ hne hφ => .fhcom_pushout_face _ _ _ _ _ _ _ _ _ _ hne hφ
    | _, _, _, .com_refl _ _ _ _ _ _ heq => .com_refl _ _ _ _ _ _ heq
    | _, _, _, .com_face _ _ _ _ _ _ hne hφ => .com_face _ _ _ _ _ _ hne hφ
    | _, _, _, .com_ty_step hne hφ hty => .com_ty_step hne hφ (tyStep_sigPrefix hPre hty)
    | _, _, _, .com_unit _ _ _ _ _ hne hφ => .com_unit _ _ _ _ _ hne hφ
    | _, _, _, .com_bool_true _ _ _ _ hne hφ => .com_bool_true _ _ _ _ hne hφ
    | _, _, _, .com_bool_false _ _ _ _ hne hφ => .com_bool_false _ _ _ _ hne hφ
    | _, _, _, .com_bool_step hne hφ hs => .com_bool_step hne hφ (step_sigPrefix hPre hs)
    | _, _, _, .com_nat_zero _ _ _ _ hne hφ => .com_nat_zero _ _ _ _ hne hφ
    | _, _, _, .com_nat_succ _ _ _ _ _ hne hφ => .com_nat_succ _ _ _ _ _ hne hφ
    | _, _, _, .com_nat_step hne hφ hs => .com_nat_step hne hφ (step_sigPrefix hPre hs)
    | _, _, _, .com_sum_inl _ _ _ _ _ _ _ hne hφ => .com_sum_inl _ _ _ _ _ _ _ hne hφ
    | _, _, _, .com_sum_inr _ _ _ _ _ _ _ hne hφ => .com_sum_inr _ _ _ _ _ _ _ hne hφ
    | _, _, _, .com_sum_step hne hφ hs => .com_sum_step hne hφ (step_sigPrefix hPre hs)
    | _, _, _, .com_list_nil _ _ _ _ _ hne hφ => .com_list_nil _ _ _ _ _ hne hφ
    | _, _, _, .com_list_cons _ _ _ _ _ _ _ hne hφ => .com_list_cons _ _ _ _ _ _ _ hne hφ
    | _, _, _, .com_list_step hne hφ hs => .com_list_step hne hφ (step_sigPrefix hPre hs)
    | _, _, _, .com_pi _ _ _ _ _ _ _ hne hφ => .com_pi _ _ _ _ _ _ _ hne hφ
    | _, _, _, .com_sigma _ _ _ _ _ _ _ hne hφ => .com_sigma _ _ _ _ _ _ _ hne hφ
    | _, _, _, .com_pathP _ _ _ _ _ _ _ _ hne hφ => .com_pathP _ _ _ _ _ _ _ _ hne hφ
    | _, _, _, .com_u _ _ _ _ _ _ hne hφ => .com_u _ _ _ _ _ _ hne hφ
    | _, _, _, .com_glue _ _ _ _ _ _ _ _ _ hne hφ hα => .com_glue _ _ _ _ _ _ _ _ _ hne hφ hα
    | _, _, _, .com_susp _ _ _ _ _ _ hne hφ => .com_susp _ _ _ _ _ _ hne hφ
    | _, _, _, .com_trunc _ _ _ _ _ _ hne hφ => .com_trunc _ _ _ _ _ _ hne hφ
    | _, _, _, .com_id _ _ _ _ _ _ _ _ hne hφ => .com_id _ _ _ _ _ _ _ _ hne hφ
    | _, _, _, .com_quot _ _ _ _ _ _ _ hne hφ => .com_quot _ _ _ _ _ _ _ hne hφ
    | _, _, _, .com_pushout _ _ _ _ _ _ _ _ _ _ hne hφ => .com_pushout _ _ _ _ _ _ _ _ _ _ hne hφ
    | _, _, _, .emptyRec_step hs => .emptyRec_step (step_sigPrefix hPre hs)
    | _, _, _, .boolRec_step hs => .boolRec_step (step_sigPrefix hPre hs)
    | _, _, _, .natRec_step hs => .natRec_step (step_sigPrefix hPre hs)
    | _, _, _, .sumRec_step hs => .sumRec_step (step_sigPrefix hPre hs)
    | _, _, _, .listRec_step hs => .listRec_step (step_sigPrefix hPre hs)
    | _, _, _, .s1Rec_step hs => .s1Rec_step (step_sigPrefix hPre hs)
    | _, _, _, .suspRec_step hs => .suspRec_step (step_sigPrefix hPre hs)
    | _, _, _, .coeSusp_step hne hs => .coeSusp_step hne (step_sigPrefix hPre hs)
    | _, _, _, .truncRec_step hs => .truncRec_step (step_sigPrefix hPre hs)
    | _, _, _, .coeTrunc_step hne hs => .coeTrunc_step hne (step_sigPrefix hPre hs)
    | _, _, _, .idRec_step hs => .idRec_step (step_sigPrefix hPre hs)
    | _, _, _, .coeId_step hne hs => .coeId_step hne (step_sigPrefix hPre hs)
    | _, _, _, .quotRec_step hs => .quotRec_step (step_sigPrefix hPre hs)
    | _, _, _, .coeQuot_step hne hs => .coeQuot_step hne (step_sigPrefix hPre hs)
    | _, _, _, .pushoutRec_step hs => .pushoutRec_step (step_sigPrefix hPre hs)
    | _, _, _, .coePushout_step hne hs => .coePushout_step hne (step_sigPrefix hPre hs)
    | _, _, _, .app_step hs => .app_step (step_sigPrefix hPre hs)
    | _, _, _, .fst_step hs => .fst_step (step_sigPrefix hPre hs)
    | _, _, _, .snd_step hs => .snd_step (step_sigPrefix hPre hs)
    | _, _, _, .papp_step hs => .papp_step (step_sigPrefix hPre hs)

  theorem tyStep_sigPrefix {S S' : Sig} (hPre : SigPrefix S S') :
      ∀ {d : Nat} {A A' : Ty d 0}, TyStep S A A' → TyStep S' A A'
    | _, _, _, .el_cEmpty l => .el_cEmpty l
    | _, _, _, .el_cUnit l => .el_cUnit l
    | _, _, _, .el_cBool l => .el_cBool l
    | _, _, _, .el_cNat l => .el_cNat l
    | _, _, _, .el_cU l j => .el_cU l j
    | _, _, _, .el_cSum a b => .el_cSum a b
    | _, _, _, .el_cPi a b => .el_cPi a b
    | _, _, _, .el_cSigma a b => .el_cSigma a b
    | _, _, _, .el_cPathP a a0 a1 => .el_cPathP a a0 a1
    | _, _, _, .el_cGlue φ t e b hφ => .el_cGlue φ t e b hφ
    | _, _, _, .el_cList a => .el_cList a
    | _, _, _, .el_cS1 l => .el_cS1 l
    | _, _, _, .el_cSusp a => .el_cSusp a
    | _, _, _, .el_cTrunc a => .el_cTrunc a
    | _, _, _, .el_cId a a0 a1 => .el_cId a a0 a1
    | _, _, _, .el_cQuot a r => .el_cQuot a r
    | _, _, _, .el_cPushout a b c f g => .el_cPushout a b c f g
    | _, _, _, .el_lift a => .el_lift a
    | _, _, _, .el_step hs => .el_step (step_sigPrefix hPre hs)
    | _, _, _, .glue_face φ T e B hφ => .glue_face φ T e B hφ
end

theorem steps_sigPrefix {S S' : Sig} (hPre : SigPrefix S S') {d : Nat} {t t' : Tm d 0}
    (h : Steps S t t') : Steps S' t t' := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (step_sigPrefix hPre hs) ih

theorem tySteps_sigPrefix {S S' : Sig} (hPre : SigPrefix S S') {d : Nat} {A A' : Ty d 0}
    (h : TySteps S A A') : TySteps S' A A' := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (tyStep_sigPrefix hPre hs) ih

theorem steps_emptyRec {S : Sig} {d : Nat} {C : Ty d 1} {t t' : Tm d 0}
    (h : Steps S t t') : Steps S (.emptyRec C t) (.emptyRec C t') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.emptyRec_step hs) ih

theorem steps_boolRec {S : Sig} {d : Nat} {C : Ty d 1} {t t' u0 u1 : Tm d 0}
    (h : Steps S t t') : Steps S (.boolRec C t u0 u1) (.boolRec C t' u0 u1) := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.boolRec_step hs) ih

theorem steps_natRec {S : Sig} {d : Nat} {C : Ty d 1} {z : Tm d 0} {s : Tm d 2} {t t' : Tm d 0}
    (h : Steps S t t') : Steps S (.natRec C z s t) (.natRec C z s t') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.natRec_step hs) ih

theorem steps_sumRec {S : Sig} {d : Nat} {C : Ty d 1} {u v : Tm d 1} {t t' : Tm d 0}
    (h : Steps S t t') : Steps S (.sumRec C u v t) (.sumRec C u v t') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.sumRec_step hs) ih

theorem steps_listRec {S : Sig} {d : Nat} {C : Ty d 1} {z : Tm d 0} {c : Tm d 3} {xs xs' : Tm d 0}
    (h : Steps S xs xs') : Steps S (.listRec C z c xs) (.listRec C z c xs') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.listRec_step hs) ih

theorem steps_s1Rec {S : Sig} {d : Nat} {C : Ty d 1} {b : Tm d 0} {l : Tm (d + 1) 0} {x x' : Tm d 0}
    (h : Steps S x x') : Steps S (.s1Rec C b l x) (.s1Rec C b l x') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.s1Rec_step hs) ih

theorem steps_suspRec {S : Sig} {d : Nat} {C : Ty d 1} {nTerm sTerm : Tm d 0} {m : Tm (d + 1) 1} {x x' : Tm d 0}
    (h : Steps S x x') : Steps S (.suspRec C nTerm sTerm m x) (.suspRec C nTerm sTerm m x') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.suspRec_step hs) ih

theorem steps_coeSusp {S : Sig} {d : Nat} {A : Ty (d + 1) 0} {r r' : Dim d} {b b' : Tm d 0}
    (hne : r ≠ r') (h : Steps S b b') : Steps S (.coeSusp A r r' b) (.coeSusp A r r' b') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.coeSusp_step hne hs) ih

theorem steps_truncRec {S : Sig} {d : Nat} {C : Ty d 1} {f : Tm d 1} {sq : Tm d 0} {x x' : Tm d 0}
    (h : Steps S x x') : Steps S (.truncRec C f sq x) (.truncRec C f sq x') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.truncRec_step hs) ih

theorem steps_coeTrunc {S : Sig} {d : Nat} {A : Ty (d + 1) 0} {r r' : Dim d} {b b' : Tm d 0}
    (hne : r ≠ r') (h : Steps S b b') : Steps S (.coeTrunc A r r' b) (.coeTrunc A r r' b') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.coeTrunc_step hne hs) ih

theorem steps_idRec {S : Sig} {d : Nat} {A : Ty d 0} {a0 : Tm d 0} {C : Ty d 2} {dTerm e e' : Tm d 0}
    (h : Steps S e e') : Steps S (.idRec A a0 C dTerm e) (.idRec A a0 C dTerm e') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.idRec_step hs) ih

theorem steps_coeId {S : Sig} {d : Nat} {A : Ty (d + 1) 0} {a0 a1 : Tm (d + 1) 0}
    {r r' : Dim d} {b b' : Tm d 0} (hne : r ≠ r') (h : Steps S b b') :
    Steps S (.coeId A a0 a1 r r' b) (.coeId A a0 a1 r r' b') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.coeId_step hne hs) ih

theorem steps_quotRec {S : Sig} {d : Nat} {C : Ty d 1} {f : Tm d 1} {eq tr x x' : Tm d 0}
    (h : Steps S x x') : Steps S (.quotRec C f eq tr x) (.quotRec C f eq tr x') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.quotRec_step hs) ih

theorem steps_coeQuot {S : Sig} {d : Nat} {A : Ty (d + 1) 0} {R : Ty (d + 1) 2}
    {r r' : Dim d} {b b' : Tm d 0} (hne : r ≠ r') (h : Steps S b b') :
    Steps S (.coeQuot A R r r' b) (.coeQuot A R r r' b') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.coeQuot_step hne hs) ih

theorem steps_pushoutRec {S : Sig} {d : Nat} {M : Ty d 1}
    {fl fr : Tm d 1} {fg : Tm (d + 1) 1} {x x' : Tm d 0}
    (h : Steps S x x') : Steps S (.pushoutRec M fl fr fg x) (.pushoutRec M fl fr fg x') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.pushoutRec_step hs) ih

theorem steps_coePushout {S : Sig} {d : Nat} {A B C : Ty (d + 1) 0} {f g : Tm (d + 1) 0}
    {r r' : Dim d} {b b' : Tm d 0} (hne : r ≠ r') (h : Steps S b b') :
    Steps S (.coePushout A B C f g r r' b) (.coePushout A B C f g r r' b') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.coePushout_step hne hs) ih

theorem steps_app {S : Sig} {d : Nat} {f f' u : Tm d 0}
    (h : Steps S f f') : Steps S (.app f u) (.app f' u) := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.app_step hs) ih

theorem steps_fst {S : Sig} {d : Nat} {p p' : Tm d 0}
    (h : Steps S p p') : Steps S (.fst p) (.fst p') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.fst_step hs) ih

theorem steps_snd {S : Sig} {d : Nat} {p p' : Tm d 0}
    (h : Steps S p p') : Steps S (.snd p) (.snd p') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.snd_step hs) ih

theorem steps_papp {S : Sig} {d : Nat} {p p' : Tm d 0} {r : Dim d}
    (h : Steps S p p') : Steps S (.papp p r) (.papp p' r) := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.papp_step hs) ih

theorem steps_unglue {S : Sig} {d : Nat} {φ : Cof d} {e : Tm d 0} {B : Ty d 0} {g g' : Tm d 0}
    (hφ : cofEvalId φ = false) (h : Steps S g g') :
    Steps S (.unglue φ e B g) (.unglue φ e B g') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.unglue_step hφ hs) ih

theorem steps_com_ty {S : Sig} {d : Nat} {A A' : Ty (d + 1) 0} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {b : Tm d 0}
    (hne : r ≠ r') (hφ : cofEvalId φ = false) (h : TySteps S A A') :
    Steps S (.com A r r' φ t b) (.com A' r r' φ t b) := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.com_ty_step hne hφ hs) ih

theorem steps_com_bool {S : Sig} {d : Nat} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {b b' : Tm d 0}
    (hne : r ≠ r') (hφ : cofEvalId φ = false) (h : Steps S b b') :
    Steps S (.com .bool r r' φ t b) (.com .bool r r' φ t b') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.com_bool_step hne hφ hs) ih

theorem steps_com_nat {S : Sig} {d : Nat} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {b b' : Tm d 0}
    (hne : r ≠ r') (hφ : cofEvalId φ = false) (h : Steps S b b') :
    Steps S (.com .nat r r' φ t b) (.com .nat r r' φ t b') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.com_nat_step hne hφ hs) ih

theorem steps_com_sum {S : Sig} {d : Nat} {A B : Ty (d + 1) 0} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {b b' : Tm d 0}
    (hne : r ≠ r') (hφ : cofEvalId φ = false) (h : Steps S b b') :
    Steps S (.com (.sum A B) r r' φ t b) (.com (.sum A B) r r' φ t b') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.com_sum_step hne hφ hs) ih

theorem steps_com_list {S : Sig} {d : Nat} {A : Ty (d + 1) 0} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) 0} {b b' : Tm d 0}
    (hne : r ≠ r') (hφ : cofEvalId φ = false) (h : Steps S b b') :
    Steps S (.com (.list A) r r' φ t b) (.com (.list A) r r' φ t b') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.com_list_step hne hφ hs) ih

theorem tySteps_el {S : Sig} {d : Nat} {a a' : Tm d 0}
    (h : Steps S a a') : TySteps S (.el a) (.el a') := by
  induction h with | refl => exact .refl | head hs _ ih => exact .head (.el_step hs) ih

/-! ## 5. Open-Dimension Canonical Natural Evaluation (`EvalNatK`) -/

/-- Canonical numeral evaluation at arbitrary open dimension `d`. -/
def EvalNatK (S : Sig) : {d : Nat} → Tm d 0 → Nat → Prop
  | _, t, 0 => Steps S t .zero
  | _, t, n + 1 => ∃ u : Tm _ 0, Steps S t (.succ u) ∧ EvalNatK S u n

theorem evalNatK_det {S : Sig} {d : Nat} :
    ∀ {m n : Nat} {t : Tm d 0}, EvalNatK S t m → EvalNatK S t n → m = n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h0, ⟨_, hs, _⟩ => by
      cases steps_det_nf h0 hs not_step_zero not_step_succ
  | _ + 1, 0, _, ⟨_, hs, _⟩, h0 => by
      cases steps_det_nf hs h0 not_step_succ not_step_zero
  | m + 1, n + 1, _, ⟨u1, hs1, h1⟩, ⟨u2, hs2, h2⟩ => by
      have heq := steps_det_nf hs1 hs2 not_step_succ not_step_succ
      cases heq
      exact congrArg Nat.succ (evalNatK_det h1 h2)

theorem evalNatK_expand_iff {S : Sig} {d : Nat} {t t' : Tm d 0} (hs : Steps S t t') :
    ∀ {n : Nat}, EvalNatK S t n ↔ EvalNatK S t' n
  | 0 => steps_expand_iff hs not_step_zero
  | _ + 1 =>
      ⟨fun ⟨u, hu, hn⟩ => ⟨u, (steps_expand_iff hs not_step_succ).mp hu, hn⟩,
       fun ⟨u, hu, hn⟩ => ⟨u, hs.trans hu, hn⟩⟩

/-- Canonical list-length evaluation at arbitrary open dimension `d`. -/
def EvalListLen (S : Sig) : {d : Nat} → Tm d 0 → Nat → Prop
  | _, t, 0 => Steps S t .nil
  | _, t, n + 1 => ∃ h r : Tm _ 0, Steps S t (.cons h r) ∧ EvalListLen S r n

theorem evalListLen_det {S : Sig} {d : Nat} :
    ∀ {m n : Nat} {t : Tm d 0}, EvalListLen S t m → EvalListLen S t n → m = n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h0, ⟨_, _, hs, _⟩ => by
      cases steps_det_nf h0 hs not_step_nil not_step_cons
  | _ + 1, 0, _, ⟨_, _, hs, _⟩, h0 => by
      cases steps_det_nf hs h0 not_step_cons not_step_nil
  | m + 1, n + 1, _, ⟨_, r1, hs1, h1⟩, ⟨_, r2, hs2, h2⟩ => by
      have heq := steps_det_nf hs1 hs2 not_step_cons not_step_cons
      cases heq
      exact congrArg Nat.succ (evalListLen_det h1 h2)

end Feijoa.Model
