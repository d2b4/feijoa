import Feijoa.Model.Presheaf

/-!
# Closed 0-Dimensional Operational Semantics & Cofibration Satisfaction (`Feijoa.Model.Step`)

Defines:
1. Cube satisfaction semantics (`CofSat`, `cofSatBool`, `cofEval0`, `FaceSat`) and
   soundness of declarative Cartesian cofibration entailment (`cofEntails_models`),
   kept self-contained inside `Feijoa.Model` so `Model` stays independent of `Kernel`.
2. Deterministic 0-dimensional closed weak-head reduction `Step S : Tm 0 0 → Tm 0 0 → Prop`
   and its reflexive-transitive closure `Steps S` for Fragment `F2` (unfolding both
   `defDecl` and `opaqueDecl` bodies under assumption-free signatures, plus `split`,
   `com`, and `fhcom` reductions at dimension `0`).
3. Determinism (`step_det`), confluence (`steps_det_nf`, `steps_expand_iff`),
   signature monotonicity (`steps_sigPrefix`), and evaluation-context congruences.

All proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Cube Cofibration Satisfaction (`CofSat`, `cofEval0`, `FaceSat`) -/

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

/-- Boolean truth value of a 0-dimensional closed cofibration `φ : Cof 0`. -/
def cofEval0 (φ : Cof 0) : Bool :=
  cofSatBool DSub.id φ

theorem cofEval0_iff (φ : Cof 0) : cofEval0 φ = true ↔ CofSat DSub.id φ :=
  cofSatBool_iff DSub.id φ

theorem cofSat_dsubst {m k d : Nat} (τ : DSub m k) (ρ : DSub k d) :
    ∀ (a : Cof d), CofSat τ (a.dsubst ρ) ↔ CofSat (DSub.comp τ ρ) a
  | .ceq r s => by simp [CofSat, Cof.dsubst, Dim.subst_comp]
  | .cor a b => by simp [CofSat, Cof.dsubst, cofSat_dsubst τ ρ a, cofSat_dsubst τ ρ b]
  | .cand a b => by simp [CofSat, Cof.dsubst, cofSat_dsubst τ ρ a, cofSat_dsubst τ ρ b]
  | .call a => by
      simp [CofSat, Cof.dsubst, cofSat_dsubst (DSub.lift τ) (DSub.lift ρ) a, DSub.lift_comp]

theorem cofEval0_dsubst_iff {d : Nat} (ρ : DSub 0 d) (φ : Cof d) :
    cofEval0 (φ.dsubst ρ) = true ↔ CofSat ρ φ := by
  rw [cofEval0_iff, cofSat_dsubst, DSub.id_comp]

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

/-- Any 0-dimensional dimension expression is `.zero` or `.one`. -/
theorem dim0_cases (r : Dim 0) : r = .zero ∨ r = .one := by
  cases r with
  | zero => exact Or.inl rfl
  | one => exact Or.inr rfl
  | var i => exact Fin.elim0 i

/-- Any `DSub 0 1` is `DSub.single r` for `r = σ 0`. -/
theorem dsub01_eq_single (σ : DSub 0 1) : σ = DSub.single (σ 0) := by
  funext i
  refine Fin.cases rfl (fun j => Fin.elim0 j) i

/-- `DSub 0 0` is unique (`σ = DSub.id`). -/
theorem dsub00_eq_id (σ : DSub 0 0) : σ = DSub.id := by
  funext i; exact Fin.elim0 i

/-! ## 2. Closed 0-Dimensional Weak-Head Reduction (`Step`, `Steps`) -/

/-- One-step deterministic weak-head reduction on closed 0-dimensional `F2` terms
    (unfolding both transparent and opaque definitions in the semantic model). -/
inductive Step (S : Sig) : Tm 0 0 → Tm 0 0 → Prop where
  | const_def {c : DeclId} {A : Ty 0 0} {body : Tm 0 0} :
      S.lookup c = some ⟨A, .defDecl body⟩ →
      Step S (.const c) body
  | const_opaque {c : DeclId} {A : Ty 0 0} {body : Tm 0 0} :
      S.lookup c = some ⟨A, .opaqueDecl body⟩ →
      Step S (.const c) body
  | ann (t : Tm 0 0) (A : Ty 0 0) :
      Step S (.ann t A) t
  | boolRec_true (C : Ty 0 1) (u0 u1 : Tm 0 0) :
      Step S (.boolRec C .true u0 u1) u0
  | boolRec_false (C : Ty 0 1) (u0 u1 : Tm 0 0) :
      Step S (.boolRec C .false u0 u1) u1
  | natRec_zero (C : Ty 0 1) (z : Tm 0 0) (s : Tm 0 2) :
      Step S (.natRec C z s .zero) z
  | natRec_succ (C : Ty 0 1) (z : Tm 0 0) (s : Tm 0 2) (t : Tm 0 0) :
      Step S (.natRec C z s (.succ t)) (s.tsubst2 t (.natRec C z s t))
  | sumRec_inl (C : Ty 0 1) (u v : Tm 0 1) (a : Tm 0 0) :
      Step S (.sumRec C u v (.inl a)) (u.tsubst1 a)
  | sumRec_inr (C : Ty 0 1) (u v : Tm 0 1) (b : Tm 0 0) :
      Step S (.sumRec C u v (.inr b)) (v.tsubst1 b)
  | app_lam (A : Ty 0 0) (t : Tm 0 1) (u : Tm 0 0) :
      Step S (.app (.lam A t) u) (t.tsubst1 u)
  | fst_pair (t u : Tm 0 0) :
      Step S (.fst (.pair t u)) t
  | snd_pair (t u : Tm 0 0) :
      Step S (.snd (.pair t u)) u
  | papp_plam (t : Tm 1 0) (r : Dim 0) :
      Step S (.papp (.plam t) r) (t.dsubst1 r)
  -- Partial system reductions at d = 0
  | split_l (φ ψ : Cof 0) (t u : Tm 0 0) :
      cofEval0 φ = true →
      Step S (.split φ t ψ u) t
  | split_r (φ ψ : Cof 0) (t u : Tm 0 0) :
      cofEval0 φ = false → cofEval0 ψ = true →
      Step S (.split φ t ψ u) u
  -- Kan composition reductions at d = 0
  | com_refl (A : Ty 1 0) (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) :
      r = r' →
      Step S (.com A r r' φ t b) b
  | com_face (A : Ty 1 0) (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) :
      r ≠ r' → cofEval0 φ = true →
      Step S (.com A r r' φ t b) (t.dsubst1 r')
  | com_unit (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) :
      r ≠ r' → cofEval0 φ = false →
      Step S (.com .unit r r' φ t b) .tt
  | com_empty (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) :
      r ≠ r' → cofEval0 φ = false →
      Step S (.com .empty r r' φ t b) (.fhcom .empty r r' φ t b)
  | com_bool (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) :
      r ≠ r' → cofEval0 φ = false →
      Step S (.com .bool r r' φ t b) (.fhcom .bool r r' φ t b)
  | com_nat (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) :
      r ≠ r' → cofEval0 φ = false →
      Step S (.com .nat r r' φ t b) (.fhcom .nat r r' φ t b)
  | com_pi (A : Ty 1 0) (B : Ty 1 1) (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) :
      r ≠ r' → cofEval0 φ = false →
      Step S (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b)
  | com_sigma (A : Ty 1 0) (B : Ty 1 1) (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) :
      r ≠ r' → cofEval0 φ = false →
      Step S (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b)
  | com_pathP (A : Ty 2 0) (a0 a1 : Tm 1 0) (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) :
      r ≠ r' → cofEval0 φ = false →
      Step S (.com (.pathP A a0 a1) r r' φ t b) (comPathPReduct A a0 a1 r r' φ t b)
  | com_sum_inl (A B : Ty 1 0) (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b0 : Tm 0 0) :
      r ≠ r' → cofEval0 φ = false →
      Step S (.com (.sum A B) r r' φ t (.inl b0)) (.inl (.com A r r' φ .abort b0))
  | com_sum_inr (A B : Ty 1 0) (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b0 : Tm 0 0) :
      r ≠ r' → cofEval0 φ = false →
      Step S (.com (.sum A B) r r' φ t (.inr b0)) (.inr (.com B r r' φ .abort b0))
  | com_sum_step {A B : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b b' : Tm 0 0} :
      r ≠ r' → cofEval0 φ = false → Step S b b' →
      Step S (.com (.sum A B) r r' φ t b) (.com (.sum A B) r r' φ t b')
  -- Formal homogeneous composition reductions at d = 0
  | fhcom_refl (A : Ty 0 0) (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) :
      r = r' →
      Step S (.fhcom A r r' φ t b) b
  | fhcom_face (A : Ty 0 0) (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) :
      r ≠ r' → cofEval0 φ = true →
      Step S (.fhcom A r r' φ t b) (t.dsubst1 r')
  | fhcom_false (A : Ty 0 0) (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) :
      r ≠ r' → cofEval0 φ = false →
      Step S (.fhcom A r r' φ t b) b
  -- Evaluation-context congruence steps
  | emptyRec_step {C : Ty 0 1} {t t' : Tm 0 0} :
      Step S t t' → Step S (.emptyRec C t) (.emptyRec C t')
  | boolRec_step {C : Ty 0 1} {t t' u0 u1 : Tm 0 0} :
      Step S t t' → Step S (.boolRec C t u0 u1) (.boolRec C t' u0 u1)
  | natRec_step {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} {t t' : Tm 0 0} :
      Step S t t' → Step S (.natRec C z s t) (.natRec C z s t')
  | sumRec_step {C : Ty 0 1} {u v : Tm 0 1} {t t' : Tm 0 0} :
      Step S t t' → Step S (.sumRec C u v t) (.sumRec C u v t')
  | app_step {f f' u : Tm 0 0} :
      Step S f f' → Step S (.app f u) (.app f' u)
  | fst_step {p p' : Tm 0 0} :
      Step S p p' → Step S (.fst p) (.fst p')
  | snd_step {p p' : Tm 0 0} :
      Step S p p' → Step S (.snd p) (.snd p')
  | papp_step {p p' : Tm 0 0} {r : Dim 0} :
      Step S p p' → Step S (.papp p r) (.papp p' r)

/-- Reflexive-transitive closure of `Step S`. -/
inductive Steps (S : Sig) : Tm 0 0 → Tm 0 0 → Prop where
  | refl {t : Tm 0 0} : Steps S t t
  | head {t u v : Tm 0 0} : Step S t u → Steps S u v → Steps S t v

theorem Steps.single {S : Sig} {t u : Tm 0 0} (h : Step S t u) : Steps S t u :=
  .head h .refl

theorem Steps.trans {S : Sig} {t u v : Tm 0 0}
    (h1 : Steps S t u) (h2 : Steps S u v) : Steps S t v := by
  induction h1 with
  | refl => exact h2
  | head hs _ ih => exact .head hs (ih h2)

/-! ## 3. Normal Forms, Determinism & Confluence -/

theorem not_step_tt {S : Sig} (w : Tm 0 0) : ¬ Step S .tt w := by intro h; cases h
theorem not_step_true {S : Sig} (w : Tm 0 0) : ¬ Step S .true w := by intro h; cases h
theorem not_step_false {S : Sig} (w : Tm 0 0) : ¬ Step S .false w := by intro h; cases h
theorem not_step_zero {S : Sig} (w : Tm 0 0) : ¬ Step S .zero w := by intro h; cases h
theorem not_step_succ {S : Sig} {t : Tm 0 0} (w : Tm 0 0) : ¬ Step S (.succ t) w := by intro h; cases h
theorem not_step_inl {S : Sig} {a : Tm 0 0} (w : Tm 0 0) : ¬ Step S (.inl a) w := by intro h; cases h
theorem not_step_inr {S : Sig} {b : Tm 0 0} (w : Tm 0 0) : ¬ Step S (.inr b) w := by intro h; cases h

theorem step_det {S : Sig} {t t1 t2 : Tm 0 0}
    (h1 : Step S t t1) (h2 : Step S t t2) : t1 = t2 := by
  induction h1 generalizing t2 with
  | const_def hlu1 =>
      cases h2 with
      | const_def hlu2 => rw [hlu1] at hlu2; injection hlu2 with heq; cases heq; rfl
      | const_opaque hlu2 => rw [hlu1] at hlu2; injection hlu2 with heq; cases heq
  | const_opaque hlu1 =>
      cases h2 with
      | const_def hlu2 => rw [hlu1] at hlu2; injection hlu2 with heq; cases heq
      | const_opaque hlu2 => rw [hlu1] at hlu2; injection hlu2 with heq; cases heq; rfl
  | ann _ _ => cases h2; rfl
  | boolRec_true _ _ _ => cases h2 with | boolRec_true => rfl | boolRec_step h => cases h
  | boolRec_false _ _ _ => cases h2 with | boolRec_false => rfl | boolRec_step h => cases h
  | natRec_zero _ _ _ => cases h2 with | natRec_zero => rfl | natRec_step h => cases h
  | natRec_succ _ _ _ _ => cases h2 with | natRec_succ => rfl | natRec_step h => cases h
  | sumRec_inl _ _ _ _ => cases h2 with | sumRec_inl => rfl | sumRec_step h => cases h
  | sumRec_inr _ _ _ _ => cases h2 with | sumRec_inr => rfl | sumRec_step h => cases h
  | app_lam _ _ _ => cases h2 with | app_lam => rfl | app_step h => cases h
  | fst_pair _ _ => cases h2 with | fst_pair => rfl | fst_step h => cases h
  | snd_pair _ _ => cases h2 with | snd_pair => rfl | snd_step h => cases h
  | papp_plam _ _ => cases h2 with | papp_plam => rfl | papp_step h => cases h
  | split_l _ _ _ _ hφ =>
      cases h2 with
      | split_l => rfl
      | split_r _ _ _ _ hφ' _ => rw [hφ] at hφ'; cases hφ'
  | split_r _ _ _ _ hφ _ =>
      cases h2 with
      | split_l _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | split_r => rfl
  | com_refl _ _ _ _ _ _ heq =>
      cases h2 with
      | com_refl => rfl
      | com_face _ _ _ _ _ _ hne _ => exact absurd heq hne
      | com_unit _ _ _ _ _ hne _ => exact absurd heq hne
      | com_empty _ _ _ _ _ hne _ => exact absurd heq hne
      | com_bool _ _ _ _ _ hne _ => exact absurd heq hne
      | com_nat _ _ _ _ _ hne _ => exact absurd heq hne
      | com_pi _ _ _ _ _ _ _ hne _ => exact absurd heq hne
      | com_sigma _ _ _ _ _ _ _ hne _ => exact absurd heq hne
      | com_pathP _ _ _ _ _ _ _ _ hne _ => exact absurd heq hne
      | com_sum_inl _ _ _ _ _ _ _ hne _ => exact absurd heq hne
      | com_sum_inr _ _ _ _ _ _ _ hne _ => exact absurd heq hne
      | com_sum_step hne _ _ => exact absurd heq hne
  | com_face _ _ _ _ _ _ hne hφ =>
      cases h2 with
      | com_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | com_face => rfl
      | com_unit _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_empty _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_bool _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_nat _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_pi _ _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_sigma _ _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_pathP _ _ _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_sum_inl _ _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_sum_inr _ _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_sum_step _ hφ' _ => rw [hφ] at hφ'; cases hφ'
  | com_unit _ _ _ _ _ hne hφ =>
      cases h2 with
      | com_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | com_face _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_unit => rfl
  | com_empty _ _ _ _ _ hne hφ =>
      cases h2 with
      | com_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | com_face _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_empty => rfl
  | com_bool _ _ _ _ _ hne hφ =>
      cases h2 with
      | com_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | com_face _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_bool => rfl
  | com_nat _ _ _ _ _ hne hφ =>
      cases h2 with
      | com_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | com_face _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_nat => rfl
  | com_pi _ _ _ _ _ _ _ hne hφ =>
      cases h2 with
      | com_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | com_face _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_pi => rfl
  | com_sigma _ _ _ _ _ _ _ hne hφ =>
      cases h2 with
      | com_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | com_face _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_sigma => rfl
  | com_pathP _ _ _ _ _ _ _ _ hne hφ =>
      cases h2 with
      | com_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | com_face _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_pathP => rfl
  | com_sum_inl _ _ _ _ _ _ _ hne hφ =>
      cases h2 with
      | com_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | com_face _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_sum_inl => rfl
      | com_sum_step _ _ hs => cases hs
  | com_sum_inr _ _ _ _ _ _ _ hne hφ =>
      cases h2 with
      | com_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | com_face _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_sum_inr => rfl
      | com_sum_step _ _ hs => cases hs
  | com_sum_step hne hφ hs ih =>
      cases h2 with
      | com_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | com_face _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | com_sum_inl => cases hs
      | com_sum_inr => cases hs
      | com_sum_step _ _ hs' => rw [ih hs']
  | fhcom_refl _ _ _ _ _ _ heq =>
      cases h2 with
      | fhcom_refl => rfl
      | fhcom_face _ _ _ _ _ _ hne _ => exact absurd heq hne
      | fhcom_false _ _ _ _ _ _ hne _ => exact absurd heq hne
  | fhcom_face _ _ _ _ _ _ hne hφ =>
      cases h2 with
      | fhcom_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | fhcom_face => rfl
      | fhcom_false _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
  | fhcom_false _ _ _ _ _ _ hne hφ =>
      cases h2 with
      | fhcom_refl _ _ _ _ _ _ heq => exact absurd heq hne
      | fhcom_face _ _ _ _ _ _ _ hφ' => rw [hφ] at hφ'; cases hφ'
      | fhcom_false => rfl
  | emptyRec_step _ ih => cases h2 with | emptyRec_step h' => exact congrArg _ (ih h')
  | boolRec_step h ih =>
      cases h2 with
      | boolRec_true => cases h
      | boolRec_false => cases h
      | boolRec_step h' => rw [ih h']
  | natRec_step h ih =>
      cases h2 with
      | natRec_zero => cases h
      | natRec_succ => cases h
      | natRec_step h' => rw [ih h']
  | sumRec_step h ih =>
      cases h2 with
      | sumRec_inl => cases h
      | sumRec_inr => cases h
      | sumRec_step h' => rw [ih h']
  | app_step h ih =>
      cases h2 with
      | app_lam => cases h
      | app_step h' => rw [ih h']
  | fst_step h ih =>
      cases h2 with
      | fst_pair => cases h
      | fst_step h' => rw [ih h']
  | snd_step h ih =>
      cases h2 with
      | snd_pair => cases h
      | snd_step h' => rw [ih h']
  | papp_step h ih =>
      cases h2 with
      | papp_plam => cases h
      | papp_step h' => rw [ih h']

/-- Any two multi-step paths from `t` join: one is a prefix of the other. -/
theorem steps_linear {S : Sig} {t u v : Tm 0 0}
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

theorem steps_det_nf {S : Sig} {t v1 v2 : Tm 0 0}
    (h1 : Steps S t v1) (h2 : Steps S t v2)
    (hnf1 : ∀ w, ¬ Step S v1 w) (hnf2 : ∀ w, ¬ Step S v2 w) : v1 = v2 := by
  rcases steps_linear h1 h2 with h | h
  · cases h with
    | refl => rfl
    | head hs _ => exact False.elim (hnf1 _ hs)
  · cases h with
    | refl => rfl
    | head hs _ => exact False.elim (hnf2 _ hs)

theorem steps_expand_iff {S : Sig} {t t' v : Tm 0 0}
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

theorem steps_nf_eq {S : Sig} {v w : Tm 0 0}
    (h : Steps S v w) (hnf : ∀ u, ¬ Step S v u) : v = w := by
  cases h with
  | refl => rfl
  | head hs _ => exact False.elim (hnf _ hs)

/-! ## 4. Signature Monotonicity & Multi-Step Evaluation-Context Congruences -/

theorem step_sigPrefix {S S' : Sig} (hPre : SigPrefix S S') {t t' : Tm 0 0}
    (h : Step S t t') : Step S' t t' := by
  induction h with
  | const_def hlu => exact .const_def (hPre _ _ hlu)
  | const_opaque hlu => exact .const_opaque (hPre _ _ hlu)
  | ann _ _ => exact .ann _ _
  | boolRec_true _ _ _ => exact .boolRec_true _ _ _
  | boolRec_false _ _ _ => exact .boolRec_false _ _ _
  | natRec_zero _ _ _ => exact .natRec_zero _ _ _
  | natRec_succ _ _ _ _ => exact .natRec_succ _ _ _ _
  | sumRec_inl _ _ _ _ => exact .sumRec_inl _ _ _ _
  | sumRec_inr _ _ _ _ => exact .sumRec_inr _ _ _ _
  | app_lam _ _ _ => exact .app_lam _ _ _
  | fst_pair _ _ => exact .fst_pair _ _
  | snd_pair _ _ => exact .snd_pair _ _
  | papp_plam _ _ => exact .papp_plam _ _
  | split_l _ _ _ _ hφ => exact .split_l _ _ _ _ hφ
  | split_r _ _ _ _ hφ hψ => exact .split_r _ _ _ _ hφ hψ
  | com_refl _ _ _ _ _ _ heq => exact .com_refl _ _ _ _ _ _ heq
  | com_face _ _ _ _ _ _ hne hφ => exact .com_face _ _ _ _ _ _ hne hφ
  | com_unit _ _ _ _ _ hne hφ => exact .com_unit _ _ _ _ _ hne hφ
  | com_empty _ _ _ _ _ hne hφ => exact .com_empty _ _ _ _ _ hne hφ
  | com_bool _ _ _ _ _ hne hφ => exact .com_bool _ _ _ _ _ hne hφ
  | com_nat _ _ _ _ _ hne hφ => exact .com_nat _ _ _ _ _ hne hφ
  | com_pi _ _ _ _ _ _ _ hne hφ => exact .com_pi _ _ _ _ _ _ _ hne hφ
  | com_sigma _ _ _ _ _ _ _ hne hφ => exact .com_sigma _ _ _ _ _ _ _ hne hφ
  | com_pathP _ _ _ _ _ _ _ _ hne hφ => exact .com_pathP _ _ _ _ _ _ _ _ hne hφ
  | com_sum_inl _ _ _ _ _ _ _ hne hφ => exact .com_sum_inl _ _ _ _ _ _ _ hne hφ
  | com_sum_inr _ _ _ _ _ _ _ hne hφ => exact .com_sum_inr _ _ _ _ _ _ _ hne hφ
  | com_sum_step hne hφ _ ih => exact .com_sum_step hne hφ ih
  | fhcom_refl _ _ _ _ _ _ heq => exact .fhcom_refl _ _ _ _ _ _ heq
  | fhcom_face _ _ _ _ _ _ hne hφ => exact .fhcom_face _ _ _ _ _ _ hne hφ
  | fhcom_false _ _ _ _ _ _ hne hφ => exact .fhcom_false _ _ _ _ _ _ hne hφ
  | emptyRec_step _ ih => exact .emptyRec_step ih
  | boolRec_step _ ih => exact .boolRec_step ih
  | natRec_step _ ih => exact .natRec_step ih
  | sumRec_step _ ih => exact .sumRec_step ih
  | app_step _ ih => exact .app_step ih
  | fst_step _ ih => exact .fst_step ih
  | snd_step _ ih => exact .snd_step ih
  | papp_step _ ih => exact .papp_step ih

theorem steps_sigPrefix {S S' : Sig} (hPre : SigPrefix S S') {t t' : Tm 0 0}
    (h : Steps S t t') : Steps S' t t' := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (step_sigPrefix hPre hs) ih

theorem steps_emptyRec {S : Sig} {C : Ty 0 1} {t t' : Tm 0 0}
    (h : Steps S t t') : Steps S (.emptyRec C t) (.emptyRec C t') := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.emptyRec_step hs) ih

theorem steps_boolRec {S : Sig} {C : Ty 0 1} {t t' u0 u1 : Tm 0 0}
    (h : Steps S t t') : Steps S (.boolRec C t u0 u1) (.boolRec C t' u0 u1) := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.boolRec_step hs) ih

theorem steps_natRec {S : Sig} {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} {t t' : Tm 0 0}
    (h : Steps S t t') : Steps S (.natRec C z s t) (.natRec C z s t') := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.natRec_step hs) ih

theorem steps_sumRec {S : Sig} {C : Ty 0 1} {u v : Tm 0 1} {t t' : Tm 0 0}
    (h : Steps S t t') : Steps S (.sumRec C u v t) (.sumRec C u v t') := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.sumRec_step hs) ih

theorem steps_app {S : Sig} {f f' u : Tm 0 0}
    (h : Steps S f f') : Steps S (.app f u) (.app f' u) := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.app_step hs) ih

theorem steps_fst {S : Sig} {p p' : Tm 0 0}
    (h : Steps S p p') : Steps S (.fst p) (.fst p') := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.fst_step hs) ih

theorem steps_snd {S : Sig} {p p' : Tm 0 0}
    (h : Steps S p p') : Steps S (.snd p) (.snd p') := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.snd_step hs) ih

theorem steps_papp {S : Sig} {p p' : Tm 0 0} {r : Dim 0}
    (h : Steps S p p') : Steps S (.papp p r) (.papp p' r) := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.papp_step hs) ih

theorem steps_com_sum {S : Sig} {A B : Ty 1 0} {r r' : Dim 0} {φ : Cof 0}
    {t : Tm 1 0} {b b' : Tm 0 0}
    (hne : r ≠ r') (hφ : cofEval0 φ = false) (h : Steps S b b') :
    Steps S (.com (.sum A B) r r' φ t b) (.com (.sum A B) r r' φ t b') := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.com_sum_step hne hφ hs) ih

end Feijoa.Model
