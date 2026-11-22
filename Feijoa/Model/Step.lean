import Feijoa.Model.Presheaf

/-!
# Deterministic Weak-Head Operational Semantics (`Feijoa.Model.Step`)

Defines deterministic weak-head reduction `Step S` and its reflexive-transitive
closure `Steps S` for Fragment `F1` terms (unfolding both `defDecl` and
`opaqueDecl` bodies under assumption-free signatures).

Proves:
- Determinism (`step_det`) and normal-form confluence (`steps_det_nf`, `steps_expand_iff`).
- Exact stability under dimension substitution (`step_dsubst`, `steps_dsubst`) and
  signature extension (`step_sigPrefix`, `steps_sigPrefix`).
- Multi-step congruence in every evaluation context (`steps_boolRec`, `steps_natRec`,
  `steps_sumRec`, `steps_app`, `steps_fst`, `steps_snd`, `steps_papp`, `steps_emptyRec`).

All proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. One-Step and Multi-Step Weak-Head Reduction -/

/-- One-step deterministic weak-head reduction (unfolding both transparent
    and opaque definitions in the semantic model). -/
inductive Step (S : Sig) : {d n : Nat} → Tm d n → Tm d n → Prop where
  | const_def {d n : Nat} {c : DeclId} {A : Ty 0 0} {body : Tm 0 0} :
      S.lookup c = some ⟨A, .defDecl body⟩ →
      Step S (d := d) (n := n) (.const c) body.closedShift
  | const_opaque {d n : Nat} {c : DeclId} {A : Ty 0 0} {body : Tm 0 0} :
      S.lookup c = some ⟨A, .opaqueDecl body⟩ →
      Step S (d := d) (n := n) (.const c) body.closedShift
  | ann {d n : Nat} (t : Tm d n) (A : Ty d n) :
      Step S (.ann t A) t
  | boolRec_true {d n : Nat} (C : Ty d (n + 1)) (u0 u1 : Tm d n) :
      Step S (.boolRec C .true u0 u1) u0
  | boolRec_false {d n : Nat} (C : Ty d (n + 1)) (u0 u1 : Tm d n) :
      Step S (.boolRec C .false u0 u1) u1
  | natRec_zero {d n : Nat} (C : Ty d (n + 1)) (z : Tm d n) (s : Tm d (n + 2)) :
      Step S (.natRec C z s .zero) z
  | natRec_succ {d n : Nat} (C : Ty d (n + 1)) (z : Tm d n) (s : Tm d (n + 2)) (t : Tm d n) :
      Step S (.natRec C z s (.succ t)) (s.tsubst2 t (.natRec C z s t))
  | sumRec_inl {d n : Nat} (C : Ty d (n + 1)) (u v : Tm d (n + 1)) (a : Tm d n) :
      Step S (.sumRec C u v (.inl a)) (u.tsubst1 a)
  | sumRec_inr {d n : Nat} (C : Ty d (n + 1)) (u v : Tm d (n + 1)) (b : Tm d n) :
      Step S (.sumRec C u v (.inr b)) (v.tsubst1 b)
  | app_lam {d n : Nat} (A : Ty d n) (t : Tm d (n + 1)) (u : Tm d n) :
      Step S (.app (.lam A t) u) (t.tsubst1 u)
  | fst_pair {d n : Nat} (t u : Tm d n) :
      Step S (.fst (.pair t u)) t
  | snd_pair {d n : Nat} (t u : Tm d n) :
      Step S (.snd (.pair t u)) u
  | papp_plam {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) :
      Step S (.papp (.plam t) r) (t.dsubst1 r)
  | emptyRec_step {d n : Nat} {C : Ty d (n + 1)} {t t' : Tm d n} :
      Step S t t' → Step S (.emptyRec C t) (.emptyRec C t')
  | boolRec_step {d n : Nat} {C : Ty d (n + 1)} {t t' u0 u1 : Tm d n} :
      Step S t t' → Step S (.boolRec C t u0 u1) (.boolRec C t' u0 u1)
  | natRec_step {d n : Nat} {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)} {t t' : Tm d n} :
      Step S t t' → Step S (.natRec C z s t) (.natRec C z s t')
  | sumRec_step {d n : Nat} {C : Ty d (n + 1)} {u v : Tm d (n + 1)} {t t' : Tm d n} :
      Step S t t' → Step S (.sumRec C u v t) (.sumRec C u v t')
  | app_step {d n : Nat} {f f' u : Tm d n} :
      Step S f f' → Step S (.app f u) (.app f' u)
  | fst_step {d n : Nat} {p p' : Tm d n} :
      Step S p p' → Step S (.fst p) (.fst p')
  | snd_step {d n : Nat} {p p' : Tm d n} :
      Step S p p' → Step S (.snd p) (.snd p')
  | papp_step {d n : Nat} {p p' : Tm d n} {r : Dim d} :
      Step S p p' → Step S (.papp p r) (.papp p' r)

/-- Reflexive-transitive closure of `Step S`. -/
inductive Steps (S : Sig) : {d n : Nat} → Tm d n → Tm d n → Prop where
  | refl {d n : Nat} {t : Tm d n} : Steps S t t
  | head {d n : Nat} {t u v : Tm d n} : Step S t u → Steps S u v → Steps S t v

theorem Steps.single {S : Sig} {d n : Nat} {t u : Tm d n} (h : Step S t u) : Steps S t u :=
  .head h .refl

theorem Steps.trans {S : Sig} {d n : Nat} {t u v : Tm d n}
    (h1 : Steps S t u) (h2 : Steps S u v) : Steps S t v := by
  induction h1 with
  | refl => exact h2
  | head hs _ ih => exact .head hs (ih h2)

/-! ## 2. Normal Forms, Determinism & Confluence -/

theorem not_step_tt {S : Sig} {d n : Nat} (w : Tm d n) : ¬ Step S .tt w := by
  intro h; cases h

theorem not_step_true {S : Sig} {d n : Nat} (w : Tm d n) : ¬ Step S .true w := by
  intro h; cases h

theorem not_step_false {S : Sig} {d n : Nat} (w : Tm d n) : ¬ Step S .false w := by
  intro h; cases h

theorem not_step_zero {S : Sig} {d n : Nat} (w : Tm d n) : ¬ Step S .zero w := by
  intro h; cases h

theorem not_step_succ {S : Sig} {d n : Nat} {t : Tm d n} (w : Tm d n) :
    ¬ Step S (.succ t) w := by
  intro h; cases h

theorem not_step_inl {S : Sig} {d n : Nat} {a : Tm d n} (w : Tm d n) :
    ¬ Step S (.inl a) w := by
  intro h; cases h

theorem not_step_inr {S : Sig} {d n : Nat} {b : Tm d n} (w : Tm d n) :
    ¬ Step S (.inr b) w := by
  intro h; cases h

theorem step_det {S : Sig} {d n : Nat} {t t1 t2 : Tm d n}
    (h1 : Step S t t1) (h2 : Step S t t2) : t1 = t2 := by
  induction h1 generalizing t2 with
  | const_def hlu1 =>
      cases h2 with
      | const_def hlu2 =>
          rw [hlu1] at hlu2; injection hlu2 with heq; cases heq; rfl
      | const_opaque hlu2 =>
          rw [hlu1] at hlu2; injection hlu2 with heq; cases heq
  | const_opaque hlu1 =>
      cases h2 with
      | const_def hlu2 =>
          rw [hlu1] at hlu2; injection hlu2 with heq; cases heq
      | const_opaque hlu2 =>
          rw [hlu1] at hlu2; injection hlu2 with heq; cases heq; rfl
  | ann _ _ => cases h2; rfl
  | boolRec_true _ _ _ =>
      cases h2 with
      | boolRec_true => rfl
      | boolRec_step h => cases h
  | boolRec_false _ _ _ =>
      cases h2 with
      | boolRec_false => rfl
      | boolRec_step h => cases h
  | natRec_zero _ _ _ =>
      cases h2 with
      | natRec_zero => rfl
      | natRec_step h => cases h
  | natRec_succ _ _ _ _ =>
      cases h2 with
      | natRec_succ => rfl
      | natRec_step h => cases h
  | sumRec_inl _ _ _ _ =>
      cases h2 with
      | sumRec_inl => rfl
      | sumRec_step h => cases h
  | sumRec_inr _ _ _ _ =>
      cases h2 with
      | sumRec_inr => rfl
      | sumRec_step h => cases h
  | app_lam _ _ _ =>
      cases h2 with
      | app_lam => rfl
      | app_step h => cases h
  | fst_pair _ _ =>
      cases h2 with
      | fst_pair => rfl
      | fst_step h => cases h
  | snd_pair _ _ =>
      cases h2 with
      | snd_pair => rfl
      | snd_step h => cases h
  | papp_plam _ _ =>
      cases h2 with
      | papp_plam => rfl
      | papp_step h => cases h
  | emptyRec_step h ih =>
      cases h2 with | emptyRec_step h' => exact congrArg _ (ih h')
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
theorem steps_linear {S : Sig} {d n : Nat} {t u v : Tm d n}
    (h1 : Steps S t u) (h2 : Steps S t v) : Steps S u v ∨ Steps S v u := by
  induction h1 generalizing v with
  | refl => exact Or.inl h2
  | head hs1 hrest ih =>
      cases h2 with
      | refl => exact Or.inr (.head hs1 hrest)
      | head hs2 hrest2 =>
          have heq := step_det hs1 hs2
          subst heq
          exact ih hrest2

theorem steps_det_nf {S : Sig} {d n : Nat} {t v1 v2 : Tm d n}
    (h1 : Steps S t v1) (h2 : Steps S t v2)
    (hnf1 : ∀ w, ¬ Step S v1 w) (hnf2 : ∀ w, ¬ Step S v2 w) : v1 = v2 := by
  rcases steps_linear h1 h2 with h | h
  · cases h with
    | refl => rfl
    | head hs _ => exact False.elim (hnf1 _ hs)
  · cases h with
    | refl => rfl
    | head hs _ => exact False.elim (hnf2 _ hs)

theorem steps_expand_iff {S : Sig} {d n : Nat} {t t' v : Tm d n}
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

theorem steps_nf_eq {S : Sig} {d n : Nat} {v w : Tm d n}
    (h : Steps S v w) (hnf : ∀ u, ¬ Step S v u) : v = w := by
  cases h with
  | refl => rfl
  | head hs _ => exact False.elim (hnf _ hs)

/-! ## 3. Stability Under Dimension Substitution & Signature Extension -/

theorem step_dsubst {S : Sig} {k d n : Nat} (τ : DSub k d) {t t' : Tm d n}
    (h : Step S t t') : Step S (t.dsubst τ) (t'.dsubst τ) := by
  induction h with
  | const_def hlu =>
      rw [Tm.dsubst, Tm.closedShift_dsubst]; exact .const_def hlu
  | const_opaque hlu =>
      rw [Tm.dsubst, Tm.closedShift_dsubst]; exact .const_opaque hlu
  | ann t A => exact .ann (t.dsubst τ) (A.dsubst τ)
  | boolRec_true C u0 u1 => exact .boolRec_true _ _ _
  | boolRec_false C u0 u1 => exact .boolRec_false _ _ _
  | natRec_zero C z s => exact .natRec_zero _ _ _
  | natRec_succ C z s t =>
      rw [Tm.tsubst2_dsubst]; exact .natRec_succ _ _ _ _
  | sumRec_inl C u v a =>
      rw [Tm.tsubst1_dsubst]; exact .sumRec_inl _ _ _ _
  | sumRec_inr C u v b =>
      rw [Tm.tsubst1_dsubst]; exact .sumRec_inr _ _ _ _
  | app_lam A t u =>
      rw [Tm.tsubst1_dsubst]; exact .app_lam _ _ _
  | fst_pair t u => exact .fst_pair _ _
  | snd_pair t u => exact .snd_pair _ _
  | papp_plam t r =>
      rw [Tm.dsubst1_dsubst]; exact .papp_plam _ _
  | emptyRec_step _ ih => exact .emptyRec_step ih
  | boolRec_step _ ih => exact .boolRec_step ih
  | natRec_step _ ih => exact .natRec_step ih
  | sumRec_step _ ih => exact .sumRec_step ih
  | app_step _ ih => exact .app_step ih
  | fst_step _ ih => exact .fst_step ih
  | snd_step _ ih => exact .snd_step ih
  | papp_step _ ih => exact .papp_step ih

theorem steps_dsubst {S : Sig} {k d n : Nat} (τ : DSub k d) {t t' : Tm d n}
    (h : Steps S t t') : Steps S (t.dsubst τ) (t'.dsubst τ) := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (step_dsubst τ hs) ih

theorem step_sigPrefix {S S' : Sig} (hPre : SigPrefix S S') {d n : Nat} {t t' : Tm d n}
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
  | emptyRec_step _ ih => exact .emptyRec_step ih
  | boolRec_step _ ih => exact .boolRec_step ih
  | natRec_step _ ih => exact .natRec_step ih
  | sumRec_step _ ih => exact .sumRec_step ih
  | app_step _ ih => exact .app_step ih
  | fst_step _ ih => exact .fst_step ih
  | snd_step _ ih => exact .snd_step ih
  | papp_step _ ih => exact .papp_step ih

theorem steps_sigPrefix {S S' : Sig} (hPre : SigPrefix S S') {d n : Nat} {t t' : Tm d n}
    (h : Steps S t t') : Steps S' t t' := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (step_sigPrefix hPre hs) ih

/-! ## 4. Multi-Step Evaluation-Context Congruences -/

theorem steps_emptyRec {S : Sig} {d n : Nat} {C : Ty d (n + 1)} {t t' : Tm d n}
    (h : Steps S t t') : Steps S (.emptyRec C t) (.emptyRec C t') := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.emptyRec_step hs) ih

theorem steps_boolRec {S : Sig} {d n : Nat} {C : Ty d (n + 1)} {t t' u0 u1 : Tm d n}
    (h : Steps S t t') : Steps S (.boolRec C t u0 u1) (.boolRec C t' u0 u1) := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.boolRec_step hs) ih

theorem steps_natRec {S : Sig} {d n : Nat} {C : Ty d (n + 1)} {z : Tm d n}
    {s : Tm d (n + 2)} {t t' : Tm d n}
    (h : Steps S t t') : Steps S (.natRec C z s t) (.natRec C z s t') := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.natRec_step hs) ih

theorem steps_sumRec {S : Sig} {d n : Nat} {C : Ty d (n + 1)} {u v : Tm d (n + 1)}
    {t t' : Tm d n} (h : Steps S t t') : Steps S (.sumRec C u v t) (.sumRec C u v t') := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.sumRec_step hs) ih

theorem steps_app {S : Sig} {d n : Nat} {f f' u : Tm d n}
    (h : Steps S f f') : Steps S (.app f u) (.app f' u) := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.app_step hs) ih

theorem steps_fst {S : Sig} {d n : Nat} {p p' : Tm d n}
    (h : Steps S p p') : Steps S (.fst p) (.fst p') := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.fst_step hs) ih

theorem steps_snd {S : Sig} {d n : Nat} {p p' : Tm d n}
    (h : Steps S p p') : Steps S (.snd p) (.snd p') := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.snd_step hs) ih

theorem steps_papp {S : Sig} {d n : Nat} {p p' : Tm d n} {r : Dim d}
    (h : Steps S p p') : Steps S (.papp p r) (.papp p' r) := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact .head (.papp_step hs) ih

end Feijoa.Model
