import Feijoa.Model.Step

/-!
# Cube-Constant 0-Dimensional Cubical PER Model (`Feijoa.Model.CubicalPer`)

Constructs the Cartesian cubical partial equivalence relation (PER) semantics
for Fragment `F2` via 0-dimensional closed evaluation (`Step`/`Steps` on `Tm 0 0`)
lifted cube-constantly across all `k`-cubes `ρ : DSub k d` satisfying `FaceSat ρ Φ`:
- `tySize` (invariant under `dsubst`, `tsubst`) for clean termination of `ValRel` and `valRel_com0`.
- `NatRel` and `ValRel S A t1 t2`: 0-dimensional PERs for all 8 type formers
  (`Empty`, `Unit`, `Bool`, `Nat`, `Sum`, `Π`, `Σ`, `PathP`), with `PathP` enforcing
  endpoint agreement across `.zero` and `.one`.
- `ValEq` and `ValValid`: weak-head-expansion-closed PER properties.
- Face-indexed semantic judgments `CtxRel`, `CtxOk`, `TyOk`, `TyEqOk`, `TmEqOk`, `TermOk`,
  plus `TyStructOk` and `SubOk` stability under face weakening, dimension substitution,
  and parallel term substitution.
- Universal 0-dimensional Kan composition (`valRel_fhcom0`, `valRel_com0`) and
  unconditional reduct soundness (`valRel_comPiReduct0`, `valRel_comSigmaReduct0`,
  `valRel_comPathPReduct0`).

All proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Type Size (Invariant Under `dsubst` and `tsubst`) -/

def tySize {d n : Nat} : Ty d n → Nat
  | .empty | .unit | .bool | .nat | .u _ | .el _ | .glue _ _ _ _ => 1
  | .sum A B => tySize A + tySize B + 1
  | .pi A B => tySize A + tySize B + 1
  | .sigma A B => tySize A + tySize B + 1
  | .pathP A _ _ => tySize A + 1

@[simp] theorem tySize_dsubst {k d n : Nat} (σ : DSub k d) :
    (A : Ty d n) → tySize (A.dsubst σ) = tySize A
  | .empty | .unit | .bool | .nat | .u _ | .el _ | .glue _ _ _ _ => rfl
  | .sum A B => by simp only [Ty.dsubst, tySize, tySize_dsubst σ A, tySize_dsubst σ B]
  | .pi A B => by simp only [Ty.dsubst, tySize, tySize_dsubst σ A, tySize_dsubst σ B]
  | .sigma A B => by simp only [Ty.dsubst, tySize, tySize_dsubst σ A, tySize_dsubst σ B]
  | .pathP A _ _ => by simp only [Ty.dsubst, tySize, tySize_dsubst (DSub.lift σ) A]

@[simp] theorem tySize_tsubst {d m n : Nat} (γ : TSub d m n) :
    (A : Ty d n) → tySize (A.tsubst γ) = tySize A
  | .empty | .unit | .bool | .nat | .u _ | .el _ | .glue _ _ _ _ => rfl
  | .sum A B => by simp only [Ty.tsubst, tySize, tySize_tsubst γ A, tySize_tsubst γ B]
  | .pi A B => by simp only [Ty.tsubst, tySize, tySize_tsubst γ A, tySize_tsubst (TSub.lift γ) B]
  | .sigma A B => by simp only [Ty.tsubst, tySize, tySize_tsubst γ A, tySize_tsubst (TSub.lift γ) B]
  | .pathP A _ _ => by simp only [Ty.tsubst, tySize, tySize_tsubst (TSub.dshift γ) A]

/-! ## 2. 0-Dimensional Natural-Number PER (`NatRel`) & Value PER (`ValRel`) -/

inductive NatRel (S : Sig) : Tm 0 0 → Tm 0 0 → Prop where
  | zero {t1 t2 : Tm 0 0} : Steps S t1 .zero → Steps S t2 .zero → NatRel S t1 t2
  | succ {t1 t2 u1 u2 : Tm 0 0} :
      Steps S t1 (.succ u1) → Steps S t2 (.succ u2) →
      NatRel S u1 u2 → NatRel S t1 t2

theorem natRel_sym {S : Sig} {t1 t2 : Tm 0 0} (h : NatRel S t1 t2) : NatRel S t2 t1 := by
  induction h with
  | zero h1 h2 => exact .zero h2 h1
  | succ h1 h2 _ ih => exact .succ h2 h1 ih

theorem natRel_trans {S : Sig} {t1 t2 t3 : Tm 0 0}
    (h12 : NatRel S t1 t2) (h23 : NatRel S t2 t3) : NatRel S t1 t3 := by
  induction h12 generalizing t3 with
  | zero h1 h2 =>
      cases h23 with
      | zero _ h3 => exact .zero h1 h3
      | succ h2' _ _ => cases steps_det_nf h2 h2' not_step_zero not_step_succ
  | succ h1 h2 _ ih =>
      cases h23 with
      | zero h2' _ => cases steps_det_nf h2 h2' not_step_succ not_step_zero
      | succ h2' h3 hsub =>
          have heq := steps_det_nf h2 h2' not_step_succ not_step_succ
          cases heq
          exact .succ h1 h3 (ih hsub)

theorem natRel_exp {S : Sig} {t1 t1' t2 t2' : Tm 0 0}
    (hs1 : Steps S t1 t1') (hs2 : Steps S t2 t2') :
    NatRel S t1 t2 ↔ NatRel S t1' t2' := by
  constructor
  · intro h
    cases h with
    | zero h1 h2 =>
        exact .zero ((steps_expand_iff hs1 not_step_zero).mp h1)
          ((steps_expand_iff hs2 not_step_zero).mp h2)
    | succ h1 h2 hsub =>
        exact .succ ((steps_expand_iff hs1 not_step_succ).mp h1)
          ((steps_expand_iff hs2 not_step_succ).mp h2) hsub
  · intro h
    cases h with
    | zero h1 h2 => exact .zero (hs1.trans h1) (hs2.trans h2)
    | succ h1 h2 hsub => exact .succ (hs1.trans h1) (hs2.trans h2) hsub

/-- 0-dimensional closed PER interpretation of a closed type `A : Ty 0 0` on `Tm 0 0`. -/
def ValRel (S : Sig) : (A : Ty 0 0) → Tm 0 0 → Tm 0 0 → Prop
  | .empty, _, _ | .u _, _, _ | .el _, _, _ | .glue _ _ _ _, _, _ => False
  | .unit, t1, t2 => Steps S t1 .tt ∧ Steps S t2 .tt
  | .bool, t1, t2 =>
      (Steps S t1 .true ∧ Steps S t2 .true) ∨ (Steps S t1 .false ∧ Steps S t2 .false)
  | .nat, t1, t2 => NatRel S t1 t2
  | .sum A B, t1, t2 =>
      (∃ a1 a2, Steps S t1 (.inl a1) ∧ Steps S t2 (.inl a2) ∧ ValRel S A a1 a2) ∨
      (∃ b1 b2, Steps S t1 (.inr b1) ∧ Steps S t2 (.inr b2) ∧ ValRel S B b1 b2)
  | .pi A B, f1, f2 =>
      ∀ a1 a2 : Tm 0 0, ValRel S A a1 a2 →
        ValRel S (B.tsubst1 a1) (.app f1 a1) (.app f2 a2)
  | .sigma A B, p1, p2 =>
      ValRel S A (.fst p1) (.fst p2) ∧
      ValRel S (B.tsubst1 (.fst p1)) (.snd p1) (.snd p2)
  | .pathP A a0 a1, p1, p2 =>
      ValRel S (A.dsubst1 .zero) (.papp p1 .zero) (.papp p2 .zero) ∧
      ValRel S (A.dsubst1 .one) (.papp p1 .one) (.papp p2 .one) ∧
      ValRel S (A.dsubst1 .zero) (.papp p1 .zero) a0 ∧
      ValRel S (A.dsubst1 .one) (.papp p1 .one) a1 ∧
      ValRel S (A.dsubst1 .zero) (.papp p1 .zero) (.papp p1 .one)
termination_by A => tySize A
decreasing_by
  all_goals simp only [tySize, Ty.tsubst1, Ty.dsubst1, tySize_tsubst, tySize_dsubst]; omega

@[simp] theorem valRel_empty {S : Sig} (t1 t2 : Tm 0 0) :
    ValRel S .empty t1 t2 ↔ False := by rw [ValRel]

@[simp] theorem valRel_u {S : Sig} (l : Nat) (t1 t2 : Tm 0 0) :
    ValRel S (.u l) t1 t2 ↔ False := by rw [ValRel]

@[simp] theorem valRel_el {S : Sig} (c t1 t2 : Tm 0 0) :
    ValRel S (.el c) t1 t2 ↔ False := by rw [ValRel]

@[simp] theorem valRel_glue {S : Sig} (φ : Cof 0) (T : Ty 0 0) (w : Tm 0 0) (B : Ty 0 0)
    (t1 t2 : Tm 0 0) :
    ValRel S (.glue φ T w B) t1 t2 ↔ False := by rw [ValRel]

@[simp] theorem valRel_unit {S : Sig} (t1 t2 : Tm 0 0) :
    ValRel S .unit t1 t2 ↔ (Steps S t1 .tt ∧ Steps S t2 .tt) := by rw [ValRel]

@[simp] theorem valRel_bool {S : Sig} (t1 t2 : Tm 0 0) :
    ValRel S .bool t1 t2 ↔
      ((Steps S t1 .true ∧ Steps S t2 .true) ∨ (Steps S t1 .false ∧ Steps S t2 .false)) := by
  rw [ValRel]

@[simp] theorem valRel_nat {S : Sig} (t1 t2 : Tm 0 0) :
    ValRel S .nat t1 t2 ↔ NatRel S t1 t2 := by rw [ValRel]

@[simp] theorem valRel_sum {S : Sig} (A B : Ty 0 0) (t1 t2 : Tm 0 0) :
    ValRel S (.sum A B) t1 t2 ↔
      ((∃ a1 a2, Steps S t1 (.inl a1) ∧ Steps S t2 (.inl a2) ∧ ValRel S A a1 a2) ∨
       (∃ b1 b2, Steps S t1 (.inr b1) ∧ Steps S t2 (.inr b2) ∧ ValRel S B b1 b2)) := by
  rw [ValRel]

@[simp] theorem valRel_pi {S : Sig} (A : Ty 0 0) (B : Ty 0 1) (f1 f2 : Tm 0 0) :
    ValRel S (.pi A B) f1 f2 ↔
      (∀ a1 a2 : Tm 0 0, ValRel S A a1 a2 →
        ValRel S (B.tsubst1 a1) (.app f1 a1) (.app f2 a2)) := by
  rw [ValRel]

@[simp] theorem valRel_sigma {S : Sig} (A : Ty 0 0) (B : Ty 0 1) (p1 p2 : Tm 0 0) :
    ValRel S (.sigma A B) p1 p2 ↔
      (ValRel S A (.fst p1) (.fst p2) ∧ ValRel S (B.tsubst1 (.fst p1)) (.snd p1) (.snd p2)) := by
  rw [ValRel]

@[simp] theorem valRel_pathP {S : Sig} (A : Ty 1 0) (a0 a1 p1 p2 : Tm 0 0) :
    ValRel S (.pathP A a0 a1) p1 p2 ↔
      (ValRel S (A.dsubst1 .zero) (.papp p1 .zero) (.papp p2 .zero) ∧
       ValRel S (A.dsubst1 .one) (.papp p1 .one) (.papp p2 .one) ∧
       ValRel S (A.dsubst1 .zero) (.papp p1 .zero) a0 ∧
       ValRel S (A.dsubst1 .one) (.papp p1 .one) a1 ∧
       ValRel S (A.dsubst1 .zero) (.papp p1 .zero) (.papp p1 .one)) := by
  rw [ValRel]

/-! ## 3. 0-Dimensional Type Equality (`ValEq`) & PER Validity (`ValValid`) -/

/-- Semantic equality of closed 0-dimensional types. -/
def ValEq (S : Sig) (A B : Ty 0 0) : Prop :=
  ∀ t1 t2 : Tm 0 0, ValRel S A t1 t2 ↔ ValRel S B t1 t2

theorem ValEq.refl {S : Sig} (A : Ty 0 0) : ValEq S A A :=
  fun _ _ => Iff.rfl

theorem ValEq.sym {S : Sig} {A B : Ty 0 0} (h : ValEq S A B) : ValEq S B A :=
  fun t1 t2 => (h t1 t2).symm

theorem ValEq.trans {S : Sig} {A B C : Ty 0 0} (h1 : ValEq S A B) (h2 : ValEq S B C) :
    ValEq S A C :=
  fun t1 t2 => (h1 t1 t2).trans (h2 t1 t2)

/-- A closed type `A : Ty 0 0` denotes a weak-head-expansion-closed PER. -/
structure ValValid (S : Sig) (A : Ty 0 0) : Prop where
  sym : ∀ {t1 t2 : Tm 0 0}, ValRel S A t1 t2 → ValRel S A t2 t1
  trans : ∀ {t1 t2 t3 : Tm 0 0}, ValRel S A t1 t2 → ValRel S A t2 t3 → ValRel S A t1 t3
  exp : ∀ {t1 t1' t2 t2' : Tm 0 0}, Steps S t1 t1' → Steps S t2 t2' →
    (ValRel S A t1 t2 ↔ ValRel S A t1' t2')

theorem ValValid.refl_left {S : Sig} {A : Ty 0 0} (hA : ValValid S A)
    {t1 t2 : Tm 0 0} (h : ValRel S A t1 t2) : ValRel S A t1 t1 :=
  hA.trans h (hA.sym h)

theorem ValValid.refl_right {S : Sig} {A : Ty 0 0} (hA : ValValid S A)
    {t1 t2 : Tm 0 0} (h : ValRel S A t1 t2) : ValRel S A t2 t2 :=
  hA.trans (hA.sym h) h

theorem ValValid.of_eq {S : Sig} {A B : Ty 0 0} (hA : ValValid S A) (hEq : ValEq S A B) :
    ValValid S B where
  sym := fun h12 => (hEq _ _).mp (hA.sym ((hEq _ _).mpr h12))
  trans := fun h12 h23 => (hEq _ _).mp (hA.trans ((hEq _ _).mpr h12) ((hEq _ _).mpr h23))
  exp := fun hs1 hs2 => (hEq _ _).symm.trans ((hA.exp hs1 hs2).trans (hEq _ _))

/-! ## 4. `ValValid` Constructors for All 8 Type Formers -/

theorem valValid_empty {S : Sig} : ValValid S .empty where
  sym := fun h => False.elim ((valRel_empty _ _).mp h)
  trans := fun h _ => False.elim ((valRel_empty _ _).mp h)
  exp := fun _ _ => by simp only [valRel_empty]

theorem valValid_unit {S : Sig} : ValValid S .unit where
  sym := fun h => by simp only [valRel_unit] at h ⊢; exact ⟨h.2, h.1⟩
  trans := fun h12 h23 => by simp only [valRel_unit] at h12 h23 ⊢; exact ⟨h12.1, h23.2⟩
  exp := fun hs1 hs2 => by
    simp only [valRel_unit]
    exact and_congr (steps_expand_iff hs1 not_step_tt) (steps_expand_iff hs2 not_step_tt)

theorem valValid_bool {S : Sig} : ValValid S .bool where
  sym := fun h => by
    simp only [valRel_bool] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  trans := fun h12 h23 => by
    simp only [valRel_bool] at h12 h23 ⊢
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h23 with ⟨_, h3⟩ | ⟨h2', _⟩
      · exact Or.inl ⟨h1, h3⟩
      · cases steps_det_nf h2 h2' not_step_true not_step_false
    · rcases h23 with ⟨h2', _⟩ | ⟨_, h3⟩
      · cases steps_det_nf h2 h2' not_step_false not_step_true
      · exact Or.inr ⟨h1, h3⟩
  exp := fun hs1 hs2 => by
    simp only [valRel_bool]
    exact or_congr
      (and_congr (steps_expand_iff hs1 not_step_true) (steps_expand_iff hs2 not_step_true))
      (and_congr (steps_expand_iff hs1 not_step_false) (steps_expand_iff hs2 not_step_false))

theorem valValid_nat {S : Sig} : ValValid S .nat where
  sym := fun h => (valRel_nat _ _).mpr (natRel_sym ((valRel_nat _ _).mp h))
  trans := fun h12 h23 =>
    (valRel_nat _ _).mpr (natRel_trans ((valRel_nat _ _).mp h12) ((valRel_nat _ _).mp h23))
  exp := fun hs1 hs2 => by simp only [valRel_nat]; exact natRel_exp hs1 hs2

theorem valValid_sum {S : Sig} {A B : Ty 0 0} (hA : ValValid S A) (hB : ValValid S B) :
    ValValid S (.sum A B) where
  sym := fun h12 => by
    simp only [valRel_sum] at h12 ⊢
    rcases h12 with ⟨a1, a2, hs1, hs2, ha⟩ | ⟨b1, b2, hs1, hs2, hb⟩
    · exact Or.inl ⟨a2, a1, hs2, hs1, hA.sym ha⟩
    · exact Or.inr ⟨b2, b1, hs2, hs1, hB.sym hb⟩
  trans := fun h12 h23 => by
    simp only [valRel_sum] at h12 h23 ⊢
    rcases h12 with ⟨a1, a2, hs1, hs2, ha12⟩ | ⟨b1, b2, hs1, hs2, hb12⟩
    · rcases h23 with ⟨a2', a3, hs2', hs3, ha23⟩ | ⟨_, _, hs2', _, _⟩
      · have heq := steps_det_nf hs2 hs2' not_step_inl not_step_inl
        cases heq
        exact Or.inl ⟨a1, a3, hs1, hs3, hA.trans ha12 ha23⟩
      · cases steps_det_nf hs2 hs2' not_step_inl not_step_inr
    · rcases h23 with ⟨_, _, hs2', _, _⟩ | ⟨b2', b3, hs2', hs3, hb23⟩
      · cases steps_det_nf hs2 hs2' not_step_inr not_step_inl
      · have heq := steps_det_nf hs2 hs2' not_step_inr not_step_inr
        cases heq
        exact Or.inr ⟨b1, b3, hs1, hs3, hB.trans hb12 hb23⟩
  exp := fun hs1 hs2 => by
    simp only [valRel_sum]
    constructor
    · rintro (⟨a1, a2, h1, h2, ha⟩ | ⟨b1, b2, h1, h2, hb⟩)
      · exact Or.inl ⟨a1, a2, (steps_expand_iff hs1 not_step_inl).mp h1,
          (steps_expand_iff hs2 not_step_inl).mp h2, ha⟩
      · exact Or.inr ⟨b1, b2, (steps_expand_iff hs1 not_step_inr).mp h1,
          (steps_expand_iff hs2 not_step_inr).mp h2, hb⟩
    · rintro (⟨a1, a2, h1, h2, ha⟩ | ⟨b1, b2, h1, h2, hb⟩)
      · exact Or.inl ⟨a1, a2, hs1.trans h1, hs2.trans h2, ha⟩
      · exact Or.inr ⟨b1, b2, hs1.trans h1, hs2.trans h2, hb⟩

theorem valValid_pi {S : Sig} {A : Ty 0 0} {B : Ty 0 1}
    (hA : ValValid S A)
    (hB : ∀ {a1 a2 : Tm 0 0}, ValRel S A a1 a2 →
      ValValid S (B.tsubst1 a1) ∧ ValEq S (B.tsubst1 a1) (B.tsubst1 a2)) :
    ValValid S (.pi A B) where
  sym := fun h12 => by
    simp only [valRel_pi] at h12 ⊢
    intro a1 a2 ha
    have ⟨hBv, hBeq⟩ := hB ha
    exact hBv.sym ((hBeq _ _).mpr (h12 a2 a1 (hA.sym ha)))
  trans := fun h12 h23 => by
    simp only [valRel_pi] at h12 h23 ⊢
    intro a1 a2 ha
    have ⟨hBv, hBeq⟩ := hB ha
    exact hBv.trans (h12 a1 a2 ha) ((hBeq _ _).mpr (h23 a2 a2 (hA.refl_right ha)))
  exp := fun hs1 hs2 => by
    simp only [valRel_pi]
    constructor
    · intro h12 a1 a2 ha
      have ⟨hBv, _⟩ := hB ha
      exact (hBv.exp (steps_app hs1) (steps_app hs2)).mp (h12 a1 a2 ha)
    · intro h12 a1 a2 ha
      have ⟨hBv, _⟩ := hB ha
      exact (hBv.exp (steps_app hs1) (steps_app hs2)).mpr (h12 a1 a2 ha)

theorem valValid_sigma {S : Sig} {A : Ty 0 0} {B : Ty 0 1}
    (hA : ValValid S A)
    (hB : ∀ {a1 a2 : Tm 0 0}, ValRel S A a1 a2 →
      ValValid S (B.tsubst1 a1) ∧ ValEq S (B.tsubst1 a1) (B.tsubst1 a2)) :
    ValValid S (.sigma A B) where
  sym := fun h12 => by
    simp only [valRel_sigma] at h12 ⊢
    have ⟨hBv, hBeq⟩ := hB h12.1
    exact ⟨hA.sym h12.1, (hBeq _ _).mp (hBv.sym h12.2)⟩
  trans := fun h12 h23 => by
    simp only [valRel_sigma] at h12 h23 ⊢
    have ⟨hBv, hBeq⟩ := hB h12.1
    exact ⟨hA.trans h12.1 h23.1, hBv.trans h12.2 ((hBeq _ _).mpr h23.2)⟩
  exp := fun hs1 hs2 => by
    simp only [valRel_sigma]
    have hfst_iff := hA.exp (steps_fst hs1) (steps_fst hs2)
    constructor
    · rintro ⟨hf, hs⟩
      have hf' := hfst_iff.mp hf
      have hf11 : ValRel S A (.fst _) (.fst _) :=
        (hA.exp .refl (steps_fst hs1)).mp (hA.refl_left hf)
      have ⟨hBv, hBeq⟩ := hB hf11
      exact ⟨hf', (hBeq _ _).mp ((hBv.exp (steps_snd hs1) (steps_snd hs2)).mp hs)⟩
    · rintro ⟨hf', hs'⟩
      have hf := hfst_iff.mpr hf'
      have hf11 : ValRel S A (.fst _) (.fst _) :=
        (hA.exp .refl (steps_fst hs1)).mp (hA.refl_left hf)
      have ⟨hBv, hBeq⟩ := hB hf11
      exact ⟨hf, (hBv.exp (steps_snd hs1) (steps_snd hs2)).mpr ((hBeq _ _).mpr hs')⟩

theorem valValid_pathP {S : Sig} {A : Ty 1 0} {a0 a1 : Tm 0 0}
    (hA0 : ValValid S (A.dsubst1 .zero))
    (hA1 : ValValid S (A.dsubst1 .one))
    (hAeq : ValEq S (A.dsubst1 .zero) (A.dsubst1 .one)) :
    ValValid S (.pathP A a0 a1) where
  sym := fun h12 => by
    simp only [valRel_pathP] at h12 ⊢
    obtain ⟨h0, h1, ha0, ha1, h01⟩ := h12
    have h0' := hA0.sym h0
    have h1' := hA1.sym h1
    exact ⟨h0', h1', hA0.trans h0' ha0, hA1.trans h1' ha1,
      hA0.trans (hA0.trans h0' h01) ((hAeq _ _).mpr h1)⟩
  trans := fun h12 h23 => by
    simp only [valRel_pathP] at h12 h23 ⊢
    exact ⟨hA0.trans h12.1 h23.1, hA1.trans h12.2.1 h23.2.1,
      h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2⟩
  exp := fun hs1 hs2 => by
    simp only [valRel_pathP]
    exact and_congr (hA0.exp (steps_papp hs1) (steps_papp hs2))
      (and_congr (hA1.exp (steps_papp hs1) (steps_papp hs2))
        (and_congr (hA0.exp (steps_papp hs1) .refl)
          (and_congr (hA1.exp (steps_papp hs1) .refl)
            (hA0.exp (steps_papp hs1) (steps_papp hs1)))))

/-! ## 5. Vertex & Closing-Substitution Algebra Helpers -/

/-- Extend a 0-dimensional vertex `v : DSub 0 k` by one dimension coordinate `r0 : Dim 0`. -/
abbrev vExt {k : Nat} (v : DSub 0 k) (r0 : Dim 0) : DSub 0 (k + 1) :=
  DSub.comp (DSub.single r0) (DSub.lift v)

theorem vExt_comp_lift {k d : Nat} (v : DSub 0 k) (r0 : Dim 0) (ρ : DSub k d) :
    DSub.comp (vExt v r0) (DSub.lift ρ) = DSub.comp (DSub.single r0) (DSub.lift (DSub.comp v ρ)) := by
  rw [vExt, ← DSub.comp_assoc, DSub.lift_comp]

theorem vExt_comp_lift_shift {k d : Nat} (v : DSub 0 k) (r0 : Dim 0) (ρ : DSub k d) :
    DSub.comp (DSub.comp (vExt v r0) (DSub.lift ρ)) DSub.shift = DSub.comp v ρ := by
  rw [vExt_comp_lift, ← DSub.comp_assoc, DSub.shift_lift, DSub.comp_assoc,
    DSub.single_shift, DSub.id_comp]

theorem dsubst_vExt_lift {k d n : Nat} (A : Ty (d + 1) n) (v : DSub 0 k) (r0 : Dim 0) (ρ : DSub k d) :
    A.dsubst (DSub.comp (vExt v r0) (DSub.lift ρ)) = (A.dsubst (DSub.lift (DSub.comp v ρ))).dsubst1 r0 := by
  rw [vExt_comp_lift, ← Ty.dsubst_comp, Ty.dsubst1]

theorem tm_dsubst_vExt_lift {k d n : Nat} (t : Tm (d + 1) n) (v : DSub 0 k) (r0 : Dim 0) (ρ : DSub k d) :
    t.dsubst (DSub.comp (vExt v r0) (DSub.lift ρ)) = (t.dsubst (DSub.lift (DSub.comp v ρ))).dsubst1 r0 := by
  rw [vExt_comp_lift, ← Tm.dsubst_comp, Tm.dsubst1]

/-- Extend a substitution `σ : TSub d m n` with one term `u : Tm d m` at index `0`. -/
abbrev TSub.snoc {d m n : Nat} (σ : TSub d m n) (u : Tm d m) : TSub d m (n + 1) :=
  Fin.cases u σ

theorem tsub00_eq_id (σ : TSub 0 0 0) : σ = TSub.id := by
  funext x; exact Fin.elim0 x

theorem TSub.dsubst_snoc {k d m n : Nat} (g : DSub k d) (σ : TSub d m n) (u : Tm d m) :
    TSub.dsubst g (TSub.snoc σ u) = TSub.snoc (TSub.dsubst g σ) (u.dsubst g) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.dshift_snoc {d m n : Nat} (σ : TSub d m n) (u : Tm d m) :
    TSub.dshift (TSub.snoc σ u) = TSub.snoc (TSub.dshift σ) u.dshift :=
  TSub.dsubst_snoc DSub.shift σ u

theorem TSub.dsubst_dshift_0 {n : Nat} (σ : TSub 0 0 n) (r : Dim 0) :
    TSub.dsubst (DSub.single r) (TSub.dshift σ) = σ := by
  funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

theorem Ty.tsubst_lift_tsubst1 {d n : Nat} (B : Ty d (n + 1)) (ρ : DSub 0 d)
    (σ : TSub 0 0 n) (a : Tm 0 0) :
    ((B.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 a = (B.dsubst ρ).tsubst (TSub.snoc σ a) := by
  rw [Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
  have h : (fun y : Fin 0 => TSub.single a (TRen.shift y)) = TSub.id := by
    funext y; exact Fin.elim0 y
  rw [h, Tm.tsubst_id]

theorem Tm.tsubst_lift_tsubst1 {d n : Nat} (t : Tm d (n + 1)) (ρ : DSub 0 d)
    (σ : TSub 0 0 n) (a : Tm 0 0) :
    ((t.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 a = (t.dsubst ρ).tsubst (TSub.snoc σ a) := by
  rw [Tm.tsubst1, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
  have h : (fun y : Fin 0 => TSub.single a (TRen.shift y)) = TSub.id := by
    funext y; exact Fin.elim0 y
  rw [h, Tm.tsubst_id]

theorem Tm.tsubst_lift2_tsubst2 {d n : Nat} (s : Tm d (n + 2)) (ρ : DSub 0 d)
    (σ : TSub 0 0 n) (u1 u0 : Tm 0 0) :
    ((s.dsubst ρ).tsubst (TSub.lift2 σ)).tsubst2 u1 u0 =
      (s.dsubst ρ).tsubst (TSub.snoc (TSub.snoc σ u1) u0) := by
  rw [Tm.tsubst2, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun j => ?_) y
  simp only [TSub.comp, TSub.lift2, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
  have h : (fun z : Fin 0 => TSub.pair2 u1 u0 (TRen.shift (TRen.shift z))) = TSub.id := by
    funext z; exact Fin.elim0 z
  rw [h, Tm.tsubst_id]

theorem Ty.tsubst1_eval {d n : Nat} (B : Ty d (n + 1)) (u : Tm d n) (ρ : DSub 0 d)
    (σ : TSub 0 0 n) :
    ((B.tsubst1 u).dsubst ρ).tsubst σ =
      (B.dsubst ρ).tsubst (TSub.snoc σ ((u.dsubst ρ).tsubst σ)) := by
  rw [Ty.tsubst1, Ty.tsubst_dsubst_comm, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.comp, TSub.dsubst, TSub.single, Fin.cases_zero]

theorem Tm.tsubst1_eval {d n : Nat} (t : Tm d (n + 1)) (u : Tm d n) (ρ : DSub 0 d)
    (σ : TSub 0 0 n) :
    ((t.tsubst1 u).dsubst ρ).tsubst σ =
      (t.dsubst ρ).tsubst (TSub.snoc σ ((u.dsubst ρ).tsubst σ)) := by
  rw [Tm.tsubst1, Tm.tsubst_dsubst_comm, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.comp, TSub.dsubst, TSub.single, Fin.cases_zero]

theorem Ty.natStep_eval {d n : Nat} (C : Ty d (n + 1)) (ρ : DSub 0 d)
    (σ : TSub 0 0 n) (u ih : Tm 0 0) :
    ((C.tsubst TSub.natStep).dsubst ρ).tsubst (TSub.snoc (TSub.snoc σ u) ih) =
      (C.dsubst ρ).tsubst (TSub.snoc σ (.succ u)) := by
  rw [Ty.natStep_dsubst, Ty.tsubst_comp]
  congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem Ty.inlSub_eval {d n : Nat} (C : Ty d (n + 1)) (ρ : DSub 0 d)
    (σ : TSub 0 0 n) (a : Tm 0 0) :
    ((C.tsubst TSub.inlSub).dsubst ρ).tsubst (TSub.snoc σ a) =
      (C.dsubst ρ).tsubst (TSub.snoc σ (.inl a)) := by
  rw [Ty.inlSub_dsubst, Ty.tsubst_comp]
  congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem Ty.inrSub_eval {d n : Nat} (C : Ty d (n + 1)) (ρ : DSub 0 d)
    (σ : TSub 0 0 n) (b : Tm 0 0) :
    ((C.tsubst TSub.inrSub).dsubst ρ).tsubst (TSub.snoc σ b) =
      (C.dsubst ρ).tsubst (TSub.snoc σ (.inr b)) := by
  rw [Ty.inrSub_dsubst, Ty.tsubst_comp]
  congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem Ty.dsubst1_eval {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) (ρ : DSub 0 d)
    (σ : TSub 0 0 n) :
    ((A.dsubst1 r).dsubst ρ).tsubst σ =
      ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst1 (r.subst ρ) := by
  rw [Ty.dsubst1_dsubst, Ty.dsubst1_tsubst]

theorem Tm.dsubst1_eval {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) (ρ : DSub 0 d)
    (σ : TSub 0 0 n) :
    ((t.dsubst1 r).dsubst ρ).tsubst σ =
      ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst1 (r.subst ρ) := by
  rw [Tm.dsubst1_dsubst, Tm.dsubst1_tsubst]

/-! ## 6. Face-Indexed Semantic Contexts & Cube-Constant Judgments -/

/-- Related closing substitutions `σ1, σ2 : TSub 0 0 n` across two 0-dim points `ρ1, ρ2 : DSub 0 d`. -/
def CtxRel (S : Sig) : {d n : Nat} → Ctx d n → DSub 0 d → DSub 0 d → TSub 0 0 n → TSub 0 0 n → Prop
  | _, 0, .nil, _, _, _, _ => True
  | _, _ + 1, .snoc Γ A, ρ1, ρ2, σ1, σ2 =>
      CtxRel S Γ ρ1 ρ2 (fun j => σ1 j.succ) (fun j => σ2 j.succ) ∧
      ValRel S ((A.dsubst ρ1).tsubst (fun j => σ1 j.succ)) (σ1 0) (σ2 0)

theorem ctxRel_dsubst_iff {S : Sig} {d1 d : Nat} (τ : DSub d1 d) :
    ∀ {n : Nat} (Γ : Ctx d n) (ρ1 ρ2 : DSub 0 d1) (σ1 σ2 : TSub 0 0 n),
      CtxRel S (Γ.dsubst τ) ρ1 ρ2 σ1 σ2 ↔ CtxRel S Γ (DSub.comp ρ1 τ) (DSub.comp ρ2 τ) σ1 σ2
  | 0, .nil, _, _, _, _ => Iff.rfl
  | _ + 1, .snoc Γ A, ρ1, ρ2, σ1, σ2 => by
      simp only [Ctx.dsubst, CtxRel, Ty.dsubst_comp]
      exact and_congr (ctxRel_dsubst_iff τ Γ ρ1 ρ2 _ _) Iff.rfl

theorem ctxRel_dshift_vExt {S : Sig} {d n k : Nat} {Γ : Ctx d n}
    {ρ : DSub k d} {v1 v2 : DSub 0 k} (r1 r2 : Dim 0) {σ1 σ2 : TSub 0 0 n}
    (h : CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2) :
    CtxRel S Γ.dshift (DSub.comp (vExt v1 r1) (DSub.lift ρ))
      (DSub.comp (vExt v2 r2) (DSub.lift ρ)) σ1 σ2 := by
  rw [ctxRel_dsubst_iff, vExt_comp_lift_shift, vExt_comp_lift_shift]
  exact h

/-- Semantic well-formedness of a local context `Γ` under face context `Φ`. -/
structure CtxOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) : Prop where
  sym : ∀ {k : Nat} {ρ : DSub k d} {v1 v2 : DSub 0 k} {σ1 σ2 : TSub 0 0 n},
    FaceSat ρ Φ →
    CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2 →
    CtxRel S Γ (DSub.comp v2 ρ) (DSub.comp v1 ρ) σ2 σ1
  trans : ∀ {k : Nat} {ρ : DSub k d} {v1 v2 v3 : DSub 0 k} {σ1 σ2 σ3 : TSub 0 0 n},
    FaceSat ρ Φ →
    CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2 →
    CtxRel S Γ (DSub.comp v2 ρ) (DSub.comp v3 ρ) σ2 σ3 →
    CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v3 ρ) σ1 σ3
  lookup : ∀ {k : Nat} {ρ : DSub k d} {v1 v2 : DSub 0 k} {σ1 σ2 : TSub 0 0 n},
    FaceSat ρ Φ →
    CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2 →
    ∀ x : Fin n,
      ValRel S (((Γ.lookup x).dsubst (DSub.comp v1 ρ)).tsubst σ1) (σ1 x) (σ2 x)

theorem CtxOk.refl_left {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    (hΓ : CtxOk S Φ Γ) {ρ : DSub k d} (hρ : FaceSat ρ Φ)
    {v1 v2 : DSub 0 k} {σ1 σ2 : TSub 0 0 n}
    (h : CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2) :
    CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v1 ρ) σ1 σ1 :=
  hΓ.trans hρ h (hΓ.sym hρ h)

theorem CtxOk.refl_right {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    (hΓ : CtxOk S Φ Γ) {ρ : DSub k d} (hρ : FaceSat ρ Φ)
    {v1 v2 : DSub 0 k} {σ1 σ2 : TSub 0 0 n}
    (h : CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2) :
    CtxRel S Γ (DSub.comp v2 ρ) (DSub.comp v2 ρ) σ2 σ2 :=
  hΓ.trans hρ (hΓ.sym hρ h) h

/-- Semantic well-formedness of a type `A` in `(Φ, Γ)`. -/
def TyOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) : Prop :=
  ∀ {k : Nat} {ρ : DSub k d} {v1 v2 : DSub 0 k} {σ1 σ2 : TSub 0 0 n},
    FaceSat ρ Φ →
    CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2 →
    ValValid S ((A.dsubst (DSub.comp v1 ρ)).tsubst σ1) ∧
    ValEq S ((A.dsubst (DSub.comp v1 ρ)).tsubst σ1) ((A.dsubst (DSub.comp v2 ρ)).tsubst σ2)

/-- Semantic type equality `A ≡ B` in `(Φ, Γ)`. -/
def TyEqOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : Prop :=
  ∀ {k : Nat} {ρ : DSub k d} {v1 v2 : DSub 0 k} {σ1 σ2 : TSub 0 0 n},
    FaceSat ρ Φ →
    CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2 →
    ValEq S ((A.dsubst (DSub.comp v1 ρ)).tsubst σ1) ((B.dsubst (DSub.comp v2 ρ)).tsubst σ2)

/-- Semantic term equality `t ≡ u : A` in `(Φ, Γ)`. -/
def TmEqOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : Prop :=
  ∀ {k : Nat} {ρ : DSub k d} {v1 v2 : DSub 0 k} {σ1 σ2 : TSub 0 0 n},
    FaceSat ρ Φ →
    CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2 →
    ValRel S ((A.dsubst (DSub.comp v1 ρ)).tsubst σ1)
      ((t.dsubst (DSub.comp v1 ρ)).tsubst σ1)
      ((u.dsubst (DSub.comp v2 ρ)).tsubst σ2)

/-- Semantic typing `t : A` in `(Φ, Γ)` is reflexive semantic term equality `t ≡ t : A`. -/
abbrev TermOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) (A : Ty d n) : Prop :=
  TmEqOk S Φ Γ t t A

/-! ## 7. Context, Type, and Term Semantic Closure Lemmas -/

theorem ctxOk_nil {S : Sig} {d : Nat} {Φ : FaceCtx d} : CtxOk S Φ (d := d) .nil where
  sym := fun _ _ => trivial
  trans := fun _ _ _ => trivial
  lookup := fun _ _ x => Fin.elim0 x

theorem ctxOk_snoc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (hΓ : CtxOk S Φ Γ) (hA : TyOk S Φ Γ A) : CtxOk S Φ (.snoc Γ A) where
  sym := fun hρ ⟨h1, h2⟩ => by
    have ⟨hAv, hAeq⟩ := hA hρ h1
    exact ⟨hΓ.sym hρ h1, (hAeq _ _).mp (hAv.sym h2)⟩
  trans := fun hρ ⟨h1, ha12⟩ ⟨h2, ha23⟩ => by
    have ⟨hAv, hAeq⟩ := hA hρ h1
    exact ⟨hΓ.trans hρ h1 h2, hAv.trans ha12 ((hAeq _ _).mpr ha23)⟩
  lookup := fun hρ ⟨h1, h2⟩ x => by
    refine Fin.cases ?_ (fun j => ?_) x
    · change ValRel S ((A.tshift.dsubst _).tsubst _) _ _
      simp only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
      exact h2
    · change ValRel S (((Γ.lookup j).tshift.dsubst _).tsubst _) _ _
      simp only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
      exact hΓ.lookup hρ h1 j

theorem ctxOk_faceWeaken {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n}
    (himp : ∀ {k : Nat} (ρ : DSub k d), FaceSat ρ Ψ → FaceSat ρ Φ)
    (hΓ : CtxOk S Φ Γ) : CtxOk S Ψ Γ where
  sym := fun hρ h => hΓ.sym (himp _ hρ) h
  trans := fun hρ h1 h2 => hΓ.trans (himp _ hρ) h1 h2
  lookup := fun hρ h x => hΓ.lookup (himp _ hρ) h x

theorem ctxOk_dsubst {S : Sig} {d1 d n : Nat} {Φ1 : FaceCtx d1} {Φ : FaceCtx d}
    (τ : DSub d1 d) (hFace : ∀ {k : Nat} (ρ : DSub k d1), FaceSat ρ Φ1 → FaceSat (DSub.comp ρ τ) Φ)
    {Γ : Ctx d n} (hΓ : CtxOk S Φ Γ) : CtxOk S Φ1 (Γ.dsubst τ) where
  sym := fun hρ h => by
    rw [ctxRel_dsubst_iff] at h ⊢
    rw [← DSub.comp_assoc, ← DSub.comp_assoc] at h ⊢
    exact hΓ.sym (hFace _ hρ) h
  trans := fun hρ h12 h23 => by
    rw [ctxRel_dsubst_iff] at h12 h23 ⊢
    rw [← DSub.comp_assoc, ← DSub.comp_assoc] at h12 h23 ⊢
    exact hΓ.trans (hFace _ hρ) h12 h23
  lookup := fun hρ h x => by
    rw [ctxRel_dsubst_iff, ← DSub.comp_assoc, ← DSub.comp_assoc] at h
    rw [Ctx.lookup_dsubst, Ty.dsubst_comp, ← DSub.comp_assoc]
    exact hΓ.lookup (hFace _ hρ) h x

theorem ctxOk_dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    (hΓ : CtxOk S Φ Γ) : CtxOk S Φ.dshift Γ.dshift :=
  ctxOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ Φ).mp hρ) hΓ

theorem tyOk_faceWeaken {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (himp : ∀ {k : Nat} (ρ : DSub k d), FaceSat ρ Ψ → FaceSat ρ Φ)
    (hA : TyOk S Φ Γ A) : TyOk S Ψ Γ A :=
  fun hρ h => hA (himp _ hρ) h

theorem tyEqOk_faceWeaken {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (himp : ∀ {k : Nat} (ρ : DSub k d), FaceSat ρ Ψ → FaceSat ρ Φ)
    (h : TyEqOk S Φ Γ A B) : TyEqOk S Ψ Γ A B :=
  fun hρ hrel => h (himp _ hρ) hrel

theorem tmEqOk_faceWeaken {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n}
    (himp : ∀ {k : Nat} (ρ : DSub k d), FaceSat ρ Ψ → FaceSat ρ Φ)
    (h : TmEqOk S Φ Γ t u A) : TmEqOk S Ψ Γ t u A :=
  fun hρ hrel => h (himp _ hρ) hrel

theorem ctxRel_snoc_eq {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n}
    (hΓ : CtxOk S Φ Γ) (hAA' : TyEqOk S Φ Γ A A')
    {ρ : DSub k d} (hρ : FaceSat ρ Φ) {v1 v2 : DSub 0 k} {σ1 σ2 : TSub 0 0 (n + 1)} :
    CtxRel S (.snoc Γ A) (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2 ↔
    CtxRel S (.snoc Γ A') (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (hAA' hρ (hΓ.refl_left hρ h1) _ _).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (hAA' hρ (hΓ.refl_left hρ h1) _ _).mpr h2⟩

theorem tyOk_dsubst {S : Sig} {d1 d n : Nat} {Φ1 : FaceCtx d1} {Φ : FaceCtx d}
    (τ : DSub d1 d) (hFace : ∀ {k : Nat} (ρ : DSub k d1), FaceSat ρ Φ1 → FaceSat (DSub.comp ρ τ) Φ)
    {Γ : Ctx d n} {A : Ty d n} (hA : TyOk S Φ Γ A) :
    TyOk S Φ1 (Γ.dsubst τ) (A.dsubst τ) := by
  intro k ρ v1 v2 σ1 σ2 hρ h
  rw [ctxRel_dsubst_iff, ← DSub.comp_assoc, ← DSub.comp_assoc] at h
  rw [Ty.dsubst_comp, Ty.dsubst_comp, ← DSub.comp_assoc, ← DSub.comp_assoc]
  exact hA (hFace _ hρ) h

theorem tyOk_dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
    (hA : TyOk S Φ.dshift Γ.dshift A) (r : Dim d) : TyOk S Φ Γ (A.dsubst1 r) := by
  have h : TyOk S Φ (Γ.dshift.dsubst (DSub.single r)) (A.dsubst (DSub.single r)) :=
    tyOk_dsubst (Φ1 := Φ) (DSub.single r) (fun ρ hρ => by
      rw [faceSat_dshift_iff, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
      exact hρ) hA
  rw [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  exact h hρ hrel

theorem tyEqOk_refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (hA : TyOk S Φ Γ A) : TyEqOk S Φ Γ A A :=
  fun hρ h => (hA hρ h).2

theorem tyEqOk_sym {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hΓ : CtxOk S Φ Γ) (h : TyEqOk S Φ Γ A B) : TyEqOk S Φ Γ B A :=
  fun hρ hrel => (h hρ (hΓ.sym hρ hrel)).sym

theorem tyEqOk_trans {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n}
    (hΓ : CtxOk S Φ Γ) (h1 : TyEqOk S Φ Γ A B) (h2 : TyEqOk S Φ Γ B C) : TyEqOk S Φ Γ A C :=
  fun hρ hrel => (h1 hρ (hΓ.refl_left hρ hrel)).trans (h2 hρ hrel)

theorem tyEqOk_dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty (d + 1) n}
    (hAA' : TyEqOk S Φ.dshift Γ.dshift A A') (r : Dim d) :
    TyEqOk S Φ Γ (A.dsubst1 r) (A'.dsubst1 r) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hρ' : FaceSat (DSub.comp ρ (DSub.single r)) Φ.dshift := by
    rw [faceSat_dshift_iff, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
    exact hρ
  have h1 := hAA' (ρ := DSub.comp ρ (DSub.single r)) (v1 := v1) (v2 := v2) hρ' (by
    rw [ctxRel_dsubst_iff, ← DSub.comp_assoc, ← DSub.comp_assoc,
      ← DSub.comp_assoc, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
    exact hrel)
  simp only [Ty.dsubst1, Ty.dsubst_comp, ← DSub.comp_assoc] at h1 ⊢
  exact h1

theorem tmEqOk_sym {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (hΓ : CtxOk S Φ Γ) (hA : TyOk S Φ Γ A) (h : TmEqOk S Φ Γ t u A) : TmEqOk S Φ Γ u t A := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have ⟨hAv, hAeq⟩ := hA hρ hrel
  exact hAv.sym ((hAeq _ _).mpr (h hρ (hΓ.sym hρ hrel)))

theorem tmEqOk_trans {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u w : Tm d n} {A : Ty d n}
    (hΓ : CtxOk S Φ Γ) (hA : TyOk S Φ Γ A)
    (h1 : TmEqOk S Φ Γ t u A) (h2 : TmEqOk S Φ Γ u w A) : TmEqOk S Φ Γ t w A := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have ⟨hAv, _⟩ := hA hρ hrel
  exact hAv.trans (h1 hρ (hΓ.refl_left hρ hrel)) (h2 hρ hrel)

theorem tmEqOk_conv {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A B : Ty d n}
    (hΓ : CtxOk S Φ Γ) (ht : TmEqOk S Φ Γ t u A) (hAB : TyEqOk S Φ Γ A B) :
    TmEqOk S Φ Γ t u B := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  exact (hAB hρ (hΓ.refl_left hρ hrel) _ _).mp (ht hρ hrel)

theorem tmEqOk_refl_left {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n}
    (hΓ : CtxOk S Φ Γ) (hA : TyOk S Φ Γ A) (h : TmEqOk S Φ Γ t u A) :
    TermOk S Φ Γ t A :=
  tmEqOk_trans hΓ hA h (tmEqOk_sym hΓ hA h)

theorem tmEqOk_refl_right {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n}
    (hΓ : CtxOk S Φ Γ) (hA : TyOk S Φ Γ A) (h : TmEqOk S Φ Γ t u A) :
    TermOk S Φ Γ u A :=
  tmEqOk_trans hΓ hA (tmEqOk_sym hΓ hA h) h

theorem tmEqOk_dsubst {S : Sig} {d1 d n : Nat} {Φ1 : FaceCtx d1} {Φ : FaceCtx d}
    (τ : DSub d1 d) (hFace : ∀ {k : Nat} (ρ : DSub k d1), FaceSat ρ Φ1 → FaceSat (DSub.comp ρ τ) Φ)
    {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} (h : TmEqOk S Φ Γ t u A) :
    TmEqOk S Φ1 (Γ.dsubst τ) (t.dsubst τ) (u.dsubst τ) (A.dsubst τ) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  rw [ctxRel_dsubst_iff, ← DSub.comp_assoc, ← DSub.comp_assoc] at hrel
  rw [Ty.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc, ← DSub.comp_assoc]
  exact h (hFace _ hρ) hrel

theorem tmEqOk_dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : TmEqOk S Φ.dshift Γ.dshift t u A) (r : Dim d) :
    TmEqOk S Φ Γ (t.dsubst1 r) (u.dsubst1 r) (A.dsubst1 r) := by
  have h1 : TmEqOk S Φ (Γ.dshift.dsubst (DSub.single r))
      (t.dsubst (DSub.single r)) (u.dsubst (DSub.single r)) (A.dsubst (DSub.single r)) :=
    tmEqOk_dsubst (Φ1 := Φ) (DSub.single r) (fun ρ hρ => by
      rw [faceSat_dshift_iff, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
      exact hρ) h
  rw [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h1
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  exact h1 hρ hrel

/-! ## 8. Structural Type Well-Formedness (`TyStructOk`) & Parallel Substitution (`SubOk`) -/

/-- Structural semantic well-formedness of a type `A` in `(Φ, Γ)`. -/
def TyStructOk (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Prop
  | _, _, _, _, .empty => True
  | _, _, _, _, .unit => True
  | _, _, _, _, .bool => True
  | _, _, _, _, .nat => True
  | _, _, _, _, .u _ => True
  | _, _, _, _, .el _ => True
  | _, _, _, _, .glue _ _ _ _ => True
  | _, _, Φ, Γ, .sum A B => TyStructOk S Φ Γ A ∧ TyStructOk S Φ Γ B
  | _, _, Φ, Γ, .pi A B => TyStructOk S Φ Γ A ∧ TyStructOk S Φ (.snoc Γ A) B
  | _, _, Φ, Γ, .sigma A B => TyStructOk S Φ Γ A ∧ TyStructOk S Φ (.snoc Γ A) B
  | _, _, Φ, Γ, .pathP A a0 a1 =>
      TyStructOk S Φ.dshift Γ.dshift A ∧
      TermOk S Φ Γ a0 (A.dsubst1 .zero) ∧
      TermOk S Φ Γ a1 (A.dsubst1 .one)

/-- Semantic parallel substitution `γ : (Φ, Δ) → (Φ, Γ)`. -/
def SubOk (S : Sig) {d m n : Nat} (Φ : FaceCtx d) (Δ : Ctx d m) (Γ : Ctx d n) (γ : TSub d m n) : Prop :=
  ∀ {k : Nat} {ρ : DSub k d} {v1 v2 : DSub 0 k} {σ1 σ2 : TSub 0 0 m},
    FaceSat ρ Φ →
    CtxRel S Δ (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2 →
    CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v2 ρ)
      (TSub.comp σ1 (TSub.dsubst (DSub.comp v1 ρ) γ))
      (TSub.comp σ2 (TSub.dsubst (DSub.comp v2 ρ) γ))

/-- Pointwise equivalence of two contexts `Γ, Γ'` under face context `Φ`. -/
def CtxEqRel (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ Γ' : Ctx d n) : Prop :=
  ∀ {k : Nat} {ρ : DSub k d} {v1 v2 : DSub 0 k} {σ1 σ2 : TSub 0 0 n},
    FaceSat ρ Φ →
    (CtxRel S Γ (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2 ↔
     CtxRel S Γ' (DSub.comp v1 ρ) (DSub.comp v2 ρ) σ1 σ2)

theorem ctxEqRel_snoc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ Γ' : Ctx d n} {A A' : Ty d n}
    (hΓ : CtxOk S Φ Γ) (hEq : CtxEqRel S Φ Γ Γ') (hAA' : TyEqOk S Φ Γ A A') :
    CtxEqRel S Φ (.snoc Γ A) (.snoc Γ' A') := by
  intro k ρ v1 v2 σ1 σ2 hρ
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hEq hρ).mp h1, (hAA' hρ (hΓ.refl_left hρ h1) _ _).mp h2⟩
  · rintro ⟨h1, h2⟩
    have h1' := (hEq hρ).mpr h1
    exact ⟨h1', (hAA' hρ (hΓ.refl_left hρ h1') _ _).mpr h2⟩

theorem ctxEqRel_dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ Γ' : Ctx d n}
    (hEq : CtxEqRel S Φ Γ Γ') : CtxEqRel S Φ.dshift Γ.dshift Γ'.dshift := by
  intro k ρ v1 v2 σ1 σ2 hρ
  have hρ' : FaceSat (DSub.comp ρ DSub.shift) Φ := (faceSat_dshift_iff ρ Φ).mp hρ
  rw [ctxRel_dsubst_iff, ctxRel_dsubst_iff, ← DSub.comp_assoc, ← DSub.comp_assoc]
  exact hEq hρ'

theorem tmEqOk_ctxEq {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ Γ' : Ctx d n}
    {t u : Tm d n} {A : Ty d n}
    (hEq : CtxEqRel S Φ Γ Γ') (h : TmEqOk S Φ Γ t u A) : TmEqOk S Φ Γ' t u A :=
  fun hρ hrel => h hρ ((hEq hρ).mpr hrel)

theorem tyStructOk_sound {S : Sig} :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n},
      CtxOk S Φ Γ → TyStructOk S Φ Γ A → TyOk S Φ Γ A := by
  intro d n Φ Γ A hΓ h
  match A with
  | .empty => intro _ _ _ _ _ _ _ _; exact ⟨valValid_empty, ValEq.refl _⟩
  | .u _ =>
      intro _ _ _ _ _ _ _ _
      simp only [Ty.dsubst, Ty.tsubst]
      exact ⟨⟨fun h => False.elim ((valRel_u _ _ _).mp h),
              fun h _ => False.elim ((valRel_u _ _ _).mp h),
              fun _ _ => by simp only [valRel_u]⟩,
             ValEq.refl _⟩
  | .el _ =>
      intro _ _ _ _ _ _ _ _
      simp only [Ty.dsubst, Ty.tsubst]
      exact ⟨⟨fun h => False.elim ((valRel_el _ _ _).mp h),
              fun h _ => False.elim ((valRel_el _ _ _).mp h),
              fun _ _ => by simp only [valRel_el]⟩,
             fun _ _ => by simp only [valRel_el]⟩
  | .glue _ _ _ _ =>
      intro _ _ _ _ _ _ _ _
      simp only [Ty.dsubst, Ty.tsubst]
      exact ⟨⟨fun h => False.elim ((valRel_glue _ _ _ _ _ _).mp h),
              fun h _ => False.elim ((valRel_glue _ _ _ _ _ _).mp h),
              fun _ _ => by simp only [valRel_glue]⟩,
             fun _ _ => by simp only [valRel_glue]⟩
  | .unit => intro _ _ _ _ _ _ _ _; exact ⟨valValid_unit, ValEq.refl _⟩
  | .bool => intro _ _ _ _ _ _ _ _; exact ⟨valValid_bool, ValEq.refl _⟩
  | .nat => intro _ _ _ _ _ _ _ _; exact ⟨valValid_nat, ValEq.refl _⟩
  | .sum A B =>
      let ⟨hA, hB⟩ := h
      have hAOk : TyOk S Φ Γ A := tyStructOk_sound hΓ hA
      have hBOk : TyOk S Φ Γ B := tyStructOk_sound hΓ hB
      intro k ρ v1 v2 σ1 σ2 hρ hrel
      have ⟨hAv, hAeq⟩ := hAOk hρ hrel
      have ⟨hBv, hBeq⟩ := hBOk hρ hrel
      refine ⟨valValid_sum hAv hBv, fun t1 t2 => ?_⟩
      simp only [Ty.dsubst, Ty.tsubst, valRel_sum]
      exact or_congr
        (exists_congr fun a1 => exists_congr fun a2 =>
          and_congr Iff.rfl (and_congr Iff.rfl (hAeq a1 a2)))
        (exists_congr fun b1 => exists_congr fun b2 =>
          and_congr Iff.rfl (and_congr Iff.rfl (hBeq b1 b2)))
  | .pi A B =>
      let ⟨hA, hB⟩ := h
      have hAOk : TyOk S Φ Γ A := tyStructOk_sound hΓ hA
      have hBOk : TyOk S Φ (.snoc Γ A) B := tyStructOk_sound (ctxOk_snoc hΓ hAOk) hB
      intro k ρ v1 v2 σ1 σ2 hρ hrel
      have ⟨hAv, hAeq⟩ := hAOk hρ hrel
      have hBfam : ∀ {a1 a2 : Tm 0 0},
          ValRel S ((A.dsubst (DSub.comp v1 ρ)).tsubst σ1) a1 a2 →
          ValValid S (((B.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1)).tsubst1 a1) ∧
          ValEq S (((B.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1)).tsubst1 a1)
                  (((B.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1)).tsubst1 a2) := by
        intro a1 a2 ha
        rw [Ty.tsubst_lift_tsubst1, Ty.tsubst_lift_tsubst1]
        exact hBOk (v1 := v1) (v2 := v1)
          (σ1 := TSub.snoc σ1 a1) (σ2 := TSub.snoc σ1 a2) hρ ⟨hΓ.refl_left hρ hrel, ha⟩
      refine ⟨valValid_pi hAv hBfam, fun f1 f2 => ?_⟩
      simp only [Ty.dsubst, Ty.tsubst, valRel_pi]
      constructor
      · intro hf a1 a2 ha
        have ha1 := (hAeq a1 a2).mpr ha
        have hfa := hf a1 a2 ha1
        rw [Ty.tsubst_lift_tsubst1] at hfa ⊢
        have ⟨_, hBeq⟩ := hBOk (v1 := v1) (v2 := v2)
          (σ1 := TSub.snoc σ1 a1) (σ2 := TSub.snoc σ2 a1) hρ ⟨hrel, hAv.refl_left ha1⟩
        exact (hBeq _ _).mp hfa
      · intro hf a1 a2 ha
        have ha2 := (hAeq a1 a2).mp ha
        have hfa := hf a1 a2 ha2
        rw [Ty.tsubst_lift_tsubst1] at hfa ⊢
        have ⟨_, hBeq⟩ := hBOk (v1 := v1) (v2 := v2)
          (σ1 := TSub.snoc σ1 a1) (σ2 := TSub.snoc σ2 a1) hρ ⟨hrel, hAv.refl_left ha⟩
        exact (hBeq _ _).mpr hfa
  | .sigma A B =>
      let ⟨hA, hB⟩ := h
      have hAOk : TyOk S Φ Γ A := tyStructOk_sound hΓ hA
      have hBOk : TyOk S Φ (.snoc Γ A) B := tyStructOk_sound (ctxOk_snoc hΓ hAOk) hB
      intro k ρ v1 v2 σ1 σ2 hρ hrel
      have ⟨hAv, hAeq⟩ := hAOk hρ hrel
      have hBfam : ∀ {a1 a2 : Tm 0 0},
          ValRel S ((A.dsubst (DSub.comp v1 ρ)).tsubst σ1) a1 a2 →
          ValValid S (((B.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1)).tsubst1 a1) ∧
          ValEq S (((B.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1)).tsubst1 a1)
                  (((B.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1)).tsubst1 a2) := by
        intro a1 a2 ha
        rw [Ty.tsubst_lift_tsubst1, Ty.tsubst_lift_tsubst1]
        exact hBOk (v1 := v1) (v2 := v1)
          (σ1 := TSub.snoc σ1 a1) (σ2 := TSub.snoc σ1 a2) hρ ⟨hΓ.refl_left hρ hrel, ha⟩
      refine ⟨valValid_sigma hAv hBfam, fun p1 p2 => ?_⟩
      simp only [Ty.dsubst, Ty.tsubst, valRel_sigma]
      constructor
      · rintro ⟨hf, hs⟩
        refine ⟨(hAeq _ _).mp hf, ?_⟩
        rw [Ty.tsubst_lift_tsubst1] at hs ⊢
        have ⟨_, hBeq⟩ := hBOk (v1 := v1) (v2 := v2)
          (σ1 := TSub.snoc σ1 (.fst p1)) (σ2 := TSub.snoc σ2 (.fst p1)) hρ ⟨hrel, hAv.refl_left hf⟩
        exact (hBeq _ _).mp hs
      · rintro ⟨hf', hs'⟩
        have hf := (hAeq _ _).mpr hf'
        refine ⟨hf, ?_⟩
        rw [Ty.tsubst_lift_tsubst1] at hs' ⊢
        have ⟨_, hBeq⟩ := hBOk (v1 := v1) (v2 := v2)
          (σ1 := TSub.snoc σ1 (.fst p1)) (σ2 := TSub.snoc σ2 (.fst p1)) hρ ⟨hrel, hAv.refl_left hf⟩
        exact (hBeq _ _).mpr hs'
  | .pathP A a0 a1 =>
      let ⟨hA, ha0, ha1⟩ := h
      have hAOk : TyOk S Φ.dshift Γ.dshift A := tyStructOk_sound (ctxOk_dshift hΓ) hA
      intro k ρ v1 v2 σ1 σ2 hρ hrel
      have hρL : FaceSat (DSub.lift ρ) Φ.dshift := faceSat_dshift hρ
      have hrel11 := hΓ.refl_left hρ hrel
      have ⟨hA0v, hA01eq⟩ := hAOk (v1 := vExt v1 .zero) (v2 := vExt v1 .one) hρL
        (ctxRel_dshift_vExt .zero .one hrel11)
      have ⟨hA1v, _⟩ := hAOk (v1 := vExt v1 .one) (v2 := vExt v1 .one) hρL
        (ctxRel_dshift_vExt .one .one hrel11)
      have ⟨_, hA0eq⟩ := hAOk (v1 := vExt v1 .zero) (v2 := vExt v2 .zero) hρL
        (ctxRel_dshift_vExt .zero .zero hrel)
      have ⟨_, hA1eq⟩ := hAOk (v1 := vExt v1 .one) (v2 := vExt v2 .one) hρL
        (ctxRel_dshift_vExt .one .one hrel)
      simp only [dsubst_vExt_lift, Ty.dsubst1_tsubst] at hA0v hA1v hA01eq hA0eq hA1eq
      have ha0r := ha0 hρ hrel
      have ha1r := ha1 hρ hrel
      rw [Ty.dsubst1_eval] at ha0r ha1r
      refine ⟨valValid_pathP hA0v hA1v hA01eq, fun p1 p2 => ?_⟩
      simp only [Ty.dsubst, Ty.tsubst, valRel_pathP]
      refine and_congr (hA0eq _ _) (and_congr (hA1eq _ _) (and_congr ?_ (and_congr ?_ (hA0eq _ _))))
      · constructor
        · intro h0; exact (hA0eq _ _).mp (hA0v.trans h0 ha0r)
        · intro h0; exact hA0v.trans ((hA0eq _ _).mpr h0) (hA0v.sym ha0r)
      · constructor
        · intro h1; exact (hA1eq _ _).mp (hA1v.trans h1 ha1r)
        · intro h1; exact hA1v.trans ((hA1eq _ _).mpr h1) (hA1v.sym ha1r)

theorem tyStructOk_ctxEq {S : Sig} :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ Γ' : Ctx d n} {A : Ty d n},
      CtxOk S Φ Γ → CtxEqRel S Φ Γ Γ' → TyStructOk S Φ Γ A → TyStructOk S Φ Γ' A := by
  intro d n Φ Γ Γ' A hΓ hEq h
  match A with
  | .empty | .unit | .bool | .nat | .u _ | .el _ | .glue _ _ _ _ => trivial
  | .sum _ _ => exact ⟨tyStructOk_ctxEq hΓ hEq h.1, tyStructOk_ctxEq hΓ hEq h.2⟩
  | .pi A _ =>
      have hAOk : TyOk S Φ Γ A := tyStructOk_sound hΓ h.1
      exact ⟨tyStructOk_ctxEq hΓ hEq h.1,
        tyStructOk_ctxEq (ctxOk_snoc hΓ hAOk) (ctxEqRel_snoc hΓ hEq (tyEqOk_refl hAOk)) h.2⟩
  | .sigma A _ =>
      have hAOk : TyOk S Φ Γ A := tyStructOk_sound hΓ h.1
      exact ⟨tyStructOk_ctxEq hΓ hEq h.1,
        tyStructOk_ctxEq (ctxOk_snoc hΓ hAOk) (ctxEqRel_snoc hΓ hEq (tyEqOk_refl hAOk)) h.2⟩
  | .pathP _ _ _ =>
      exact ⟨tyStructOk_ctxEq (ctxOk_dshift hΓ) (ctxEqRel_dshift hEq) h.1,
        tmEqOk_ctxEq hEq h.2.1, tmEqOk_ctxEq hEq h.2.2⟩

theorem tyStructOk_faceWeaken {S : Sig} :
    ∀ {d n : Nat} {Φ Ψ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n},
      (∀ {k : Nat} (ρ : DSub k d), FaceSat ρ Ψ → FaceSat ρ Φ) →
      TyStructOk S Φ Γ A → TyStructOk S Ψ Γ A
  | _, _, _, _, _, .empty, _, _ | _, _, _, _, _, .unit, _, _
  | _, _, _, _, _, .bool, _, _ | _, _, _, _, _, .nat, _, _
  | _, _, _, _, _, .u _, _, _ | _, _, _, _, _, .el _, _, _
  | _, _, _, _, _, .glue _ _ _ _, _, _ => trivial
  | _, _, _, _, _, .sum _ _, himp, h =>
      ⟨tyStructOk_faceWeaken himp h.1, tyStructOk_faceWeaken himp h.2⟩
  | _, _, _, _, _, .pi _ _, himp, h =>
      ⟨tyStructOk_faceWeaken himp h.1, tyStructOk_faceWeaken himp h.2⟩
  | _, _, _, _, _, .sigma _ _, himp, h =>
      ⟨tyStructOk_faceWeaken himp h.1, tyStructOk_faceWeaken himp h.2⟩
  | _, _, Φ, Ψ, _, .pathP _ _ _, himp, h =>
      ⟨tyStructOk_faceWeaken (fun ρ hρ => by
        rw [faceSat_dshift_iff] at hρ ⊢
        exact himp _ hρ) h.1,
       tmEqOk_faceWeaken himp h.2.1, tmEqOk_faceWeaken himp h.2.2⟩

theorem tyStructOk_dsubst {S : Sig} :
    ∀ {d1 d n : Nat} {Φ1 : FaceCtx d1} {Φ : FaceCtx d} (τ : DSub d1 d),
      (∀ {k : Nat} (ρ : DSub k d1), FaceSat ρ Φ1 → FaceSat (DSub.comp ρ τ) Φ) →
      ∀ {Γ : Ctx d n} {A : Ty d n},
        TyStructOk S Φ Γ A → TyStructOk S Φ1 (Γ.dsubst τ) (A.dsubst τ)
  | _, _, _, _, _, _, _, _, .empty, _ | _, _, _, _, _, _, _, _, .unit, _
  | _, _, _, _, _, _, _, _, .bool, _ | _, _, _, _, _, _, _, _, .nat, _
  | _, _, _, _, _, _, _, _, .u _, _ | _, _, _, _, _, _, _, _, .el _, _
  | _, _, _, _, _, _, _, _, .glue _ _ _ _, _ => trivial
  | _, _, _, _, _, τ, hFace, _, .sum _ _, h =>
      ⟨tyStructOk_dsubst τ hFace h.1, tyStructOk_dsubst τ hFace h.2⟩
  | _, _, _, _, _, τ, hFace, _, .pi _ _, h =>
      ⟨tyStructOk_dsubst τ hFace h.1, tyStructOk_dsubst τ hFace h.2⟩
  | _, _, _, _, _, τ, hFace, _, .sigma _ _, h =>
      ⟨tyStructOk_dsubst τ hFace h.1, tyStructOk_dsubst τ hFace h.2⟩
  | _, _, _, Φ1, Φ, τ, hFace, Γ, .pathP A a0 a1, h => by
      let ⟨hA, ha0, ha1⟩ := h
      have hctx : (Γ.dsubst τ).dshift = Γ.dshift.dsubst (DSub.lift τ) := by
        simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
      have hFaceL : ∀ {k : Nat} (ρ : DSub k _),
          FaceSat ρ Φ1.dshift → FaceSat (DSub.comp ρ (DSub.lift τ)) Φ.dshift := by
        intro k ρ hρ
        rw [faceSat_dshift_iff] at hρ ⊢
        rw [← DSub.comp_assoc, DSub.shift_lift, DSub.comp_assoc]
        exact hFace _ hρ
      have ha0' : TermOk S Φ1 (Γ.dsubst τ) (a0.dsubst τ) ((A.dsubst1 .zero).dsubst τ) :=
        tmEqOk_dsubst τ hFace ha0
      have ha1' : TermOk S Φ1 (Γ.dsubst τ) (a1.dsubst τ) ((A.dsubst1 .one).dsubst τ) :=
        tmEqOk_dsubst τ hFace ha1
      rw [Ty.dsubst1_dsubst] at ha0' ha1'
      exact ⟨hctx ▸ tyStructOk_dsubst (DSub.lift τ) hFaceL hA, ha0', ha1'⟩

theorem tyStructOk_dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
    (hA : TyStructOk S Φ.dshift Γ.dshift A) (r : Dim d) : TyStructOk S Φ Γ (A.dsubst1 r) := by
  have h := tyStructOk_dsubst (Φ1 := Φ) (DSub.single r) (fun ρ hρ => by
    rw [faceSat_dshift_iff, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
    exact hρ) hA
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  exact h

theorem subOk_single {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {u : Tm d n}
    (hu : TermOk S Φ Γ u A) : SubOk S Φ Γ (.snoc Γ A) (TSub.single u) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hc : ∀ (ρ0 : DSub 0 d) (σ : TSub 0 0 n),
      TSub.comp σ (TSub.dsubst ρ0 (TSub.single u)) = TSub.snoc σ ((u.dsubst ρ0).tsubst σ) := by
    intro ρ0 σ; funext x; refine Fin.cases ?_ (fun _ => rfl) x
    simp only [TSub.comp, TSub.dsubst, TSub.single, Fin.cases_zero]
  rw [hc, hc]
  exact ⟨hrel, hu hρ hrel⟩

theorem subOk_lift {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m} {Γ : Ctx d n}
    {A : Ty d n} {γ : TSub d m n} (hSub : SubOk S Φ Δ Γ γ) :
    SubOk S Φ (.snoc Δ (A.tsubst γ)) (.snoc Γ A) (TSub.lift γ) := by
  intro k ρ v1 v2 σ1 σ2 hρ ⟨h1, h2⟩
  have hsub1 := hSub hρ h1
  have htl : ∀ (ρ0 : DSub 0 d) (σ : TSub 0 0 (m + 1)),
      (fun j : Fin n => TSub.comp σ (TSub.dsubst ρ0 (TSub.lift γ)) j.succ) =
      TSub.comp (fun j => σ j.succ) (TSub.dsubst ρ0 γ) := by
    intro ρ0 σ; funext j
    simp only [TSub.comp, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm,
      Tm.tsubst_tren, TRen.shift]
  have hhd : ∀ (ρ0 : DSub 0 d) (σ : TSub 0 0 (m + 1)),
      TSub.comp σ (TSub.dsubst ρ0 (TSub.lift γ)) 0 = σ 0 := fun _ _ => rfl
  refine ⟨?_, ?_⟩
  · rw [htl, htl]; exact hsub1
  · rw [htl, hhd, hhd]
    rw [Ty.tsubst_dsubst_comm, Ty.tsubst_comp] at h2
    exact h2

theorem subOk_dshift {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m} {Γ : Ctx d n}
    {γ : TSub d m n} (hSub : SubOk S Φ Δ Γ γ) :
    SubOk S Φ.dshift Δ.dshift Γ.dshift (TSub.dshift γ) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hρ' : FaceSat (DSub.comp ρ DSub.shift) Φ := (faceSat_dshift_iff ρ Φ).mp hρ
  rw [ctxRel_dsubst_iff, ← DSub.comp_assoc, ← DSub.comp_assoc] at hrel ⊢
  have hcomp : ∀ (ρ0 : DSub 0 (d + 1)),
      TSub.dsubst ρ0 (TSub.dshift γ) = TSub.dsubst (DSub.comp ρ0 DSub.shift) γ := by
    intro ρ0; funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp]
  rw [hcomp, hcomp, ← DSub.comp_assoc, ← DSub.comp_assoc]
  exact hSub hρ' hrel

theorem tmEqOk_tsubst {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m} {Γ : Ctx d n}
    {γ : TSub d m n} {t u : Tm d n} {A : Ty d n}
    (hSub : SubOk S Φ Δ Γ γ) (h : TmEqOk S Φ Γ t u A) :
    TmEqOk S Φ Δ (t.tsubst γ) (u.tsubst γ) (A.tsubst γ) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  rw [Ty.tsubst_dsubst_comm, Ty.tsubst_comp, Tm.tsubst_dsubst_comm, Tm.tsubst_comp,
      Tm.tsubst_dsubst_comm, Tm.tsubst_comp]
  exact h hρ (hSub hρ hrel)

theorem tyStructOk_tsubst {S : Sig} :
    ∀ {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m} {Γ : Ctx d n} {γ : TSub d m n} {A : Ty d n},
      SubOk S Φ Δ Γ γ → TyStructOk S Φ Γ A → TyStructOk S Φ Δ (A.tsubst γ)
  | _, _, _, _, _, _, _, .empty, _, _ | _, _, _, _, _, _, _, .unit, _, _
  | _, _, _, _, _, _, _, .bool, _, _ | _, _, _, _, _, _, _, .nat, _, _
  | _, _, _, _, _, _, _, .u _, _, _ | _, _, _, _, _, _, _, .el _, _, _
  | _, _, _, _, _, _, _, .glue _ _ _ _, _, _ => trivial
  | _, _, _, _, _, _, _, .sum _ _, hSub, h =>
      ⟨tyStructOk_tsubst hSub h.1, tyStructOk_tsubst hSub h.2⟩
  | _, _, _, _, _, _, _, .pi _ _, hSub, h =>
      ⟨tyStructOk_tsubst hSub h.1, tyStructOk_tsubst (subOk_lift hSub) h.2⟩
  | _, _, _, _, _, _, _, .sigma _ _, hSub, h =>
      ⟨tyStructOk_tsubst hSub h.1, tyStructOk_tsubst (subOk_lift hSub) h.2⟩
  | _, _, _, Φ, Δ, _, γ, .pathP A a0 a1, hSub, h => by
      let ⟨hA, ha0, ha1⟩ := h
      have ha0' : TermOk S Φ Δ (a0.tsubst γ) ((A.dsubst1 .zero).tsubst γ) := tmEqOk_tsubst hSub ha0
      have ha1' : TermOk S Φ Δ (a1.tsubst γ) ((A.dsubst1 .one).tsubst γ) := tmEqOk_tsubst hSub ha1
      rw [Ty.dsubst1_tsubst] at ha0' ha1'
      exact ⟨tyStructOk_tsubst (subOk_dshift hSub) hA, ha0', ha1'⟩

theorem tyStructOk_tsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {u : Tm d n}
    (hB : TyStructOk S Φ (.snoc Γ A) B) (hu : TermOk S Φ Γ u A) :
    TyStructOk S Φ Γ (B.tsubst1 u) :=
  tyStructOk_tsubst (subOk_single hu) hB

theorem tyStructOk_tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hB : TyStructOk S Φ Γ B) : TyStructOk S Φ (.snoc Γ A) B.tshift := by
  have hSub : SubOk S Φ (.snoc Γ A) Γ (TSub.ofRen TRen.shift) := by
    intro k ρ v1 v2 σ1 σ2 _ ⟨h1, _⟩
    have hc : ∀ (ρ0 : DSub 0 d) (σ : TSub 0 0 (n + 1)),
        TSub.comp σ (TSub.dsubst ρ0 (TSub.ofRen TRen.shift)) = (fun j => σ j.succ) :=
      fun _ _ => rfl
    rw [hc, hc]; exact h1
  have h := tyStructOk_tsubst hSub hB
  rw [Ty.tsubst_ofRen] at h
  exact h

theorem tyStructOk_closedShift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty 0 0}
    (hA : TyStructOk S [] .nil A) : TyStructOk S Φ Γ (A.closedShift (d := d) (n := n)) := by
  have h1 : TyStructOk S Φ (Ctx.nil (d := d)) (A.dsubst DSub.closed) :=
    tyStructOk_dsubst DSub.closed (fun _ _ => faceSat_nil _) hA
  have hSub : SubOk S Φ Γ (Ctx.nil (d := d)) (TSub.ofRen TRen.closed) := fun _ _ => trivial
  have h2 := tyStructOk_tsubst hSub h1
  rw [Ty.tsubst_ofRen] at h2
  exact h2

/-! ## 9. Line-of-Types Instantiation & Universal 0-Dimensional Kan Composition -/

/-- Specialize `TyStructOk S Φ.dshift Γ.dshift A` to a 1-dimensional closed line at `(v ∘ ρ, σ)`. -/
theorem tyStructOk_line {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
    (hA : TyStructOk S Φ.dshift Γ.dshift A)
    {ρ : DSub k d} (hρ : FaceSat ρ Φ) (v : DSub 0 k) {σ : TSub 0 0 n}
    (hσ : CtxRel S Γ (DSub.comp v ρ) (DSub.comp v ρ) σ σ) :
    TyStructOk S [] .nil ((A.dsubst (DSub.lift (DSub.comp v ρ))).tsubst (TSub.dshift σ)) := by
  have hFace : ∀ {m : Nat} (τ : DSub m 1),
      FaceSat τ [] → FaceSat (DSub.comp τ (DSub.lift (DSub.comp v ρ))) Φ.dshift := by
    intro m τ _
    exact faceSat_mono τ (faceSat_dshift (faceSat_mono v hρ))
  have h1 : TyStructOk S [] (Γ.dshift.dsubst (DSub.lift (DSub.comp v ρ)))
      (A.dsubst (DSub.lift (DSub.comp v ρ))) :=
    tyStructOk_dsubst (DSub.lift (DSub.comp v ρ)) hFace hA
  have hSub : SubOk S [] .nil (Γ.dshift.dsubst (DSub.lift (DSub.comp v ρ))) (TSub.dshift σ) := by
    intro m τ w1 w2 τ1 τ2 _ _
    rw [ctxRel_dsubst_iff, ctxRel_dsubst_iff]
    have hcomp : ∀ (w : DSub 0 m),
        DSub.comp (DSub.comp (DSub.comp w τ) (DSub.lift (DSub.comp v ρ))) DSub.shift = DSub.comp v ρ := by
      intro w
      rw [← DSub.comp_assoc, DSub.shift_lift, DSub.comp_assoc]
      have h0 : DSub.comp (DSub.comp w τ) DSub.shift = DSub.id := dsub00_eq_id _
      rw [h0, DSub.id_comp]
    have hts : ∀ (w : DSub 0 m) (τ0 : TSub 0 0 0),
        TSub.comp τ0 (TSub.dsubst (DSub.comp w τ) (TSub.dshift σ)) = σ := by
      intro w τ0
      funext x
      simp only [TSub.comp, TSub.dsubst, TSub.dshift, Tm.dsubst_comp]
      have h0 : DSub.comp (DSub.comp w τ) DSub.shift = DSub.id := dsub00_eq_id _
      rw [h0, Tm.dsubst_id, tsub00_eq_id τ0, Tm.tsubst_id]
    rw [hcomp w1, hcomp w2, hts w1 τ1, hts w2 τ2]
    exact hσ
  exact tyStructOk_tsubst hSub h1

/-- Every closed line `A : Ty 1 0` with `TyStructOk S [] .nil A` has valid, equal fibers at all `r1, r2 : Dim 0`. -/
theorem tyStructOk_line_valid {S : Sig} {A : Ty 1 0} (hA : TyStructOk S [] .nil A)
    (r1 r2 : Dim 0) :
    ValValid S (A.dsubst1 r1) ∧ ValEq S (A.dsubst1 r1) (A.dsubst1 r2) := by
  have hOk : TyOk S [] .nil A := tyStructOk_sound ctxOk_nil hA
  have h := hOk (k := 1) (ρ := DSub.id) (v1 := DSub.single r1) (v2 := DSub.single r2)
    (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial
  simp only [DSub.comp_id, Ty.tsubst_id] at h
  exact h

/-- Build `TermOk S [] .nil t A` for a closed 1-dim line `t : Tm 1 0` from its values at `r1, r2 : Dim 0`. -/
theorem termOk_of_line0 {S : Sig} {A : Ty 1 0} {t : Tm 1 0}
    (h : ∀ r1 r2 : Dim 0, ValRel S (A.dsubst1 r1) (t.dsubst1 r1) (t.dsubst1 r2)) :
    TermOk S [] .nil t A := by
  intro k ρ v1 v2 σ1 σ2 _ _
  rw [tsub00_eq_id σ1, tsub00_eq_id σ2, Ty.tsubst_id, Tm.tsubst_id, Tm.tsubst_id]
  rw [dsub01_eq_single (DSub.comp v1 ρ), dsub01_eq_single (DSub.comp v2 ρ)]
  exact h _ _

/-- Universal 0-dimensional `fhcom` identity: `.fhcom A r r' φ t b` is PER-equivalent to `b`. -/
theorem valRel_fhcom0 {S : Sig} {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0}
    {t : Tm 1 0} {b : Tm 0 0}
    (hAv : ValValid S A)
    (hb : ValRel S A b b)
    (htube : cofEval0 φ = true →
      ValRel S A (t.dsubst1 .zero) (t.dsubst1 .one) ∧ ValRel S A (t.dsubst1 r) b) :
    ValRel S A (.fhcom A r r' φ t b) b := by
  by_cases hrr : r = r'
  · exact (hAv.exp (Steps.single (.fhcom_refl A r r' φ t b hrr)) .refl).mpr hb
  · cases hφ : cofEval0 φ with
    | true =>
        obtain ⟨h01, hcap⟩ := htube hφ
        have htr'r : ValRel S A (t.dsubst1 r') (t.dsubst1 r) := by
          rcases dim0_cases r' with rfl | rfl <;> rcases dim0_cases r with rfl | rfl
          · exact hAv.refl_left h01
          · exact h01
          · exact hAv.sym h01
          · exact hAv.refl_right h01
        exact (hAv.exp (Steps.single (.fhcom_face A r r' φ t b hrr hφ)) .refl).mpr
          (hAv.trans htr'r hcap)
    | false =>
        exact (hAv.exp (Steps.single (.fhcom_false A r r' φ t b hrr hφ)) .refl).mpr hb

/-- Helper: `DSub.comp (DSub.lift (DSub.single r)) DSub.wk1 = DSub.id`. -/
private theorem dsub_lift_single_wk1 {d : Nat} (r : Dim d) :
    DSub.comp (DSub.lift (DSub.single r)) DSub.wk1 = DSub.id := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [DSub.comp, DSub.wk1, DSub.lift, DSub.single, Fin.cases_succ, Dim.subst, DSub.id]
  rfl

/-- Helper: `DSub.comp (DSub.lift (DSub.single r)) DSub.swap01 = DSub.single r.dshift` at `d = 0`. -/
private theorem dsub_lift_single_swap01 (r : Dim 0) :
    DSub.comp (DSub.lift (DSub.single r)) DSub.swap01 = DSub.single r.dshift := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
  · cases dim0_cases r with
    | inl h => subst h; rfl
    | inr h => subst h; rfl
  · rfl

/-- Helper: `(B.tsubst (TSub.replace0 back)).tsubst (TSub.dshift (TSub.single a)) = B.tsubst1 ...` at `n = 0`. -/
private theorem ty_replace0_single0 {d : Nat} (B : Ty (d + 1) 1) (back : Tm (d + 1) 1) (a : Tm d 0) :
    (B.tsubst (TSub.replace0 back)).tsubst (TSub.dshift (TSub.single a)) =
      B.tsubst1 (back.tsubst (TSub.dshift (TSub.single a))) := by
  rw [Ty.tsubst_comp, Ty.tsubst1]
  congr 1; funext x; refine Fin.cases rfl (fun j => Fin.elim0 j) x

/-- Helper: `(t.tshift.dsubst DSub.wk1).tsubst (TSub.dshift (TSub.single a)) = t.dsubst DSub.wk1` at `n = 0`. -/
private theorem ty_tshift_wk1_single0 (A : Ty 1 0) (a : Tm 0 0) :
    (A.tshift.dsubst DSub.wk1).tsubst (TSub.dshift (TSub.dshift (TSub.single a))) =
      A.dsubst DSub.wk1 := by
  rw [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
  have h : (fun x : Fin 0 => TSub.dshift (TSub.dshift (TSub.single a)) (TRen.shift x)) = TSub.id := by
    funext x; exact Fin.elim0 x
  rw [h, Ty.tsubst_id]

private theorem tm_tshift_single0 (t : Tm 1 0) (a : Tm 0 0) :
    t.tshift.tsubst (TSub.dshift (TSub.single a)) = t := by
  rw [Tm.tshift, Tm.tsubst_tren]
  have h : (fun x : Fin 0 => TSub.dshift (TSub.single a) (TRen.shift x)) = TSub.id := by
    funext x; exact Fin.elim0 x
  rw [h, Tm.tsubst_id]

private theorem tm_tshift_single0_0 (b : Tm 0 0) (a : Tm 0 0) :
    b.tshift.tsubst (TSub.single a) = b := by
  rw [Tm.tshift, Tm.tsubst_tren]
  have h : (fun x : Fin 0 => TSub.single a (TRen.shift x)) = TSub.id := by
    funext x; exact Fin.elim0 x
  rw [h, Tm.tsubst_id]

private theorem ty_tshift_single0_0 (A : Ty 1 0) (a : Tm 0 0) :
    A.tshift.tsubst (TSub.dshift (TSub.single a)) = A := by
  rw [Ty.tshift, Ty.tsubst_tren]
  have h : (fun x : Fin 0 => TSub.dshift (TSub.single a) (TRen.shift x)) = TSub.id := by
    funext x; exact Fin.elim0 x
  rw [h, Ty.tsubst_id]

private theorem dim_dshift_0 (r : Dim 0) : r.dshift.subst (DSub.single r') = r :=
  Dim.dsubst1_dshift r' r

private theorem cof_dshift_0 (φ : Cof 0) (s : Dim 0) : φ.dshift.dsubst1 s = φ :=
  Cof.dsubst1_dshift s φ

private theorem tm_dshift_0 (b : Tm 0 0) (s : Dim 0) : b.dshift.dsubst1 s = b :=
  Tm.dsubst1_dshift b s

private theorem comPathPReduct_papp_step {S : Sig} (A : Ty 2 0) (a0 a1 : Tm 1 0)
    (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) (s : Dim 0) :
    Step S (.papp (comPathPReduct A a0 a1 r r' φ t b) s)
      (.com (A.dsubst1 s.dshift) r r'
        (.cor φ (.cor (.ceq s .zero) (.ceq s .one)))
        (.split φ.dshift (.papp t s.dshift)
          (.cor (.ceq s.dshift .zero) (.ceq s.dshift .one))
          (.split (.ceq s.dshift .zero) a0 (.ceq s.dshift .one) a1))
        (.papp b s)) := by
  have h : Step S (.papp (comPathPReduct A a0 a1 r r' φ t b) s) _ := .papp_plam _ _
  have hφ2 : φ.dshift.dshift.dsubst (DSub.lift (DSub.single s)) = φ.dshift := by
    rw [Cof.dshift, Cof.dsubst_comp, DSub.shift_lift,
      Cof.dshift, Cof.dsubst_comp, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
  have hv1 : (Dim.var (d := 2) 1).subst (DSub.lift (DSub.single s)) = s.dshift := rfl
  have hv0 : (Dim.var (d := 1) 0).subst (DSub.single s) = s := rfl
  have h0s : (Dim.zero : Dim 2).subst (DSub.lift (DSub.single s)) = .zero := rfl
  have h1s : (Dim.one : Dim 2).subst (DSub.lift (DSub.single s)) = .one := rfl
  have h0s0 : (Dim.zero : Dim 1).subst (DSub.single s) = .zero := rfl
  have h1s0 : (Dim.one : Dim 1).subst (DSub.single s) = .one := rfl
  simp only [Tm.dsubst1, Tm.dsubst, Cof.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
    dsub_lift_single_swap01, dsub_lift_single_wk1, dim_dshift_0, cof_dshift_0,
    DSub.single_shift, Tm.dsubst_id, hφ2, hv1, hv0, h0s, h1s, h0s0, h1s0] at h
  exact h

private theorem comPathPReduct_papp_zero_face {S : Sig} (A : Ty 2 0) (a0 a1 : Tm 1 0)
    (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) (hrr : r ≠ r') :
    Steps S (.papp (comPathPReduct A a0 a1 r r' φ t b) .zero)
      (.split φ (.papp (t.dsubst1 r') .zero)
        (.cor (.ceq .zero .zero) (.ceq .zero .one))
        (.split (.ceq .zero .zero) (a0.dsubst1 r') (.ceq .zero .one) (a1.dsubst1 r'))) := by
  have h1 := comPathPReduct_papp_step (S := S) A a0 a1 r r' φ t b .zero
  have hφext : cofEval0 (.cor φ (.cor (.ceq .zero .zero) (.ceq .zero .one))) = true := by
    simp [cofEval0, cofSatBool]
  have h2 : Step S
      (.com (A.dsubst1 .zero) r r' (.cor φ (.cor (.ceq .zero .zero) (.ceq .zero .one)))
        (.split φ.dshift (.papp t .zero)
          (.cor (.ceq .zero .zero) (.ceq .zero .one))
          (.split (.ceq .zero .zero) a0 (.ceq .zero .one) a1))
        (.papp b .zero))
      ((Tm.split φ.dshift (.papp t .zero)
          (.cor (.ceq .zero .zero) (.ceq .zero .one))
          (.split (.ceq .zero .zero) a0 (.ceq .zero .one) a1)).dsubst1 r') :=
    .com_face _ r r' _ _ _ hrr hφext
  simp only [Tm.dsubst1, Tm.dsubst, Cof.dsubst, cof_dshift_0] at h2
  exact .head h1 (Steps.single h2)

private theorem comPathPReduct_papp_one_face {S : Sig} (A : Ty 2 0) (a0 a1 : Tm 1 0)
    (r r' : Dim 0) (φ : Cof 0) (t : Tm 1 0) (b : Tm 0 0) (hrr : r ≠ r') :
    Steps S (.papp (comPathPReduct A a0 a1 r r' φ t b) .one)
      (.split φ (.papp (t.dsubst1 r') .one)
        (.cor (.ceq .one .zero) (.ceq .one .one))
        (.split (.ceq .one .zero) (a0.dsubst1 r') (.ceq .one .one) (a1.dsubst1 r'))) := by
  have h1 := comPathPReduct_papp_step (S := S) A a0 a1 r r' φ t b .one
  have hφext : cofEval0 (.cor φ (.cor (.ceq .one .zero) (.ceq .one .one))) = true := by
    simp [cofEval0, cofSatBool]
  have h2 : Step S
      (.com (A.dsubst1 .one) r r' (.cor φ (.cor (.ceq .one .zero) (.ceq .one .one)))
        (.split φ.dshift (.papp t .one)
          (.cor (.ceq .one .zero) (.ceq .one .one))
          (.split (.ceq .one .zero) a0 (.ceq .one .one) a1))
        (.papp b .one))
      ((Tm.split φ.dshift (.papp t .one)
          (.cor (.ceq .one .zero) (.ceq .one .one))
          (.split (.ceq .one .zero) a0 (.ceq .one .one) a1)).dsubst1 r') :=
    .com_face _ r r' _ _ _ hrr hφext
  simp only [Tm.dsubst1, Tm.dsubst, Cof.dsubst, cof_dshift_0] at h2
  exact .head h1 (Steps.single h2)

/-- **Universal 0-dimensional Kan composition identity:**
    For any closed type line `A : Ty 1 0` with `TyStructOk S [] .nil A`, valid cap `b`,
    and compatible constant tube `t` when `φ` holds, `.com A r r' φ t b` is PER-related to `b`. -/
theorem valRel_com0 {S : Sig} (A : Ty 1 0) (hA : TyStructOk S [] .nil A)
    {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0}
    (hb : ValRel S (A.dsubst1 r) b b)
    (htube : cofEval0 φ = true →
      ValRel S (A.dsubst1 .zero) (t.dsubst1 .zero) (t.dsubst1 .one) ∧
      ValRel S (A.dsubst1 r) (t.dsubst1 r) b) :
    ValRel S (A.dsubst1 r') (.com A r r' φ t b) b := by
  have ⟨hAr'v, hAr'r⟩ := tyStructOk_line_valid hA r' r
  have ⟨hA0v, _⟩ := tyStructOk_line_valid hA .zero r
  have ⟨_, hA01⟩ := tyStructOk_line_valid hA .zero .one
  by_cases hrr : r = r'
  · subst hrr
    exact (hAr'v.exp (Steps.single (.com_refl A r r φ t b rfl)) .refl).mpr hb
  · cases hφ : cofEval0 φ with
    | true =>
        obtain ⟨h01, hcap⟩ := htube hφ
        have htr'r : ValRel S (A.dsubst1 r') (t.dsubst1 r') (t.dsubst1 r) := by
          rcases dim0_cases r' with rfl | rfl <;> rcases dim0_cases r with rfl | rfl
          · exact hA0v.refl_left h01
          · exact h01
          · exact (hA01 _ _).mp (hA0v.sym h01)
          · exact (hA01 _ _).mp (hA0v.refl_right h01)
        exact (hAr'v.exp (Steps.single (.com_face A r r' φ t b hrr hφ)) .refl).mpr
          (hAr'v.trans htr'r ((hAr'r _ _).mpr hcap))
    | false =>
        match A with
        | .empty => exact False.elim ((valRel_empty _ _).mp hb)
        | .u _ | .el _ | .glue _ _ _ _ =>
            simp only [Ty.dsubst1, Ty.dsubst] at hb
            rw [ValRel] at hb; exact False.elim hb
        | .unit =>
            have hst : Steps S (.com .unit r r' φ t b) .tt :=
              Steps.single (Step.com_unit r r' φ t b hrr hφ)
            exact (valValid_unit.exp hst .refl).mpr ((valRel_unit _ _).mpr ⟨.refl, ((valRel_unit _ _).mp hb).1⟩)
        | .bool =>
            have hst : Steps S (.com .bool r r' φ t b) b :=
              .head (.com_bool r r' φ t b hrr hφ) (Steps.single (.fhcom_false .bool r r' φ t b hrr hφ))
            exact (valValid_bool.exp hst .refl).mpr hb
        | .nat =>
            have hst : Steps S (.com .nat r r' φ t b) b :=
              .head (.com_nat r r' φ t b hrr hφ) (Steps.single (.fhcom_false .nat r r' φ t b hrr hφ))
            exact (valValid_nat.exp hst .refl).mpr hb
        | .sum A0 B0 =>
            let ⟨hA0S, hB0S⟩ := hA
            have hsum := (valRel_sum _ _ _ _).mp hb
            rcases hsum with ⟨b1, b2, hs1, hs2, hb12⟩ | ⟨b1, b2, hs1, hs2, hb12⟩
            · have heq := steps_det_nf hs1 hs2 not_step_inl not_step_inl
              cases heq
              have hstep : Steps S (.com (.sum A0 B0) r r' φ t b) (.inl (.com A0 r r' φ .abort b1)) :=
                (steps_com_sum hrr hφ hs1).trans (Steps.single (.com_sum_inl A0 B0 r r' φ t b1 hrr hφ))
              have hsub := valRel_com0 A0 hA0S (r := r) (r' := r') (φ := φ) (t := .abort) hb12
                (fun h => by rw [hφ] at h; cases h)
              exact (hAr'v.exp hstep .refl).mpr
                ((valRel_sum _ _ _ _).mpr (Or.inl ⟨.com A0 r r' φ .abort b1, b1, .refl, hs1, hsub⟩))
            · have heq := steps_det_nf hs1 hs2 not_step_inr not_step_inr
              cases heq
              have hstep : Steps S (.com (.sum A0 B0) r r' φ t b) (.inr (.com B0 r r' φ .abort b1)) :=
                (steps_com_sum hrr hφ hs1).trans (Steps.single (.com_sum_inr A0 B0 r r' φ t b1 hrr hφ))
              have hsub := valRel_com0 B0 hB0S (r := r) (r' := r') (φ := φ) (t := .abort) hb12
                (fun h => by rw [hφ] at h; cases h)
              exact (hAr'v.exp hstep .refl).mpr
                ((valRel_sum _ _ _ _).mpr (Or.inr ⟨.com B0 r r' φ .abort b1, b1, .refl, hs1, hsub⟩))
        | .pi A0 B0 =>
            let ⟨hA0S, hB0S⟩ := hA
            have hstep : Steps S (.com (.pi A0 B0) r r' φ t b) (comPiReduct A0 B0 r r' φ t b) :=
              Steps.single (Step.com_pi A0 B0 r r' φ t b hrr hφ)
            refine (hAr'v.exp hstep .refl).mpr ?_
            simp only [Ty.dsubst1, Ty.dsubst, valRel_pi]
            intro a1 a2 ha12
            have ⟨hA0r'v, _⟩ := tyStructOk_line_valid hA0S r' r
            have ha11 := hA0r'v.refl_left ha12
            let back1 : Tm 1 0 :=
              .com (A0.dsubst DSub.wk1) r'.dshift (.var 0) .cbot .abort a1.dshift
            have hback1_eval : ∀ s : Dim 0, back1.dsubst1 s = .com A0 r' s .cbot .abort a1 := by
              intro s
              simp only [back1, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Ty.dsubst_comp,
                dsub_lift_single_wk1, Ty.dsubst_id, dim_dshift_0, tm_dshift_0]
              rfl
            have hback1_rel : ∀ s : Dim 0, ValRel S (A0.dsubst1 s) (back1.dsubst1 s) a1 := by
              intro s
              rw [hback1_eval s]
              exact valRel_com0 A0 hA0S (r := r') (r' := s) (φ := .cbot) (t := .abort) ha11
                (fun h => by cases h)
            have hback1Ok : TermOk S [] .nil back1 A0 := by
              refine termOk_of_line0 fun s1 s2 => ?_
              have ⟨hAs1v, hAs12⟩ := tyStructOk_line_valid hA0S s1 s2
              exact hAs1v.trans (hback1_rel s1) (hAs1v.sym ((hAs12 _ _).mpr (hback1_rel s2)))
            have hBlineS : TyStructOk S [] .nil (B0.tsubst1 back1) :=
              tyStructOk_tsubst1 hB0S hback1Ok
            have hcap_a1 : ValRel S (A0.dsubst1 r) (back1.dsubst1 r) a2 := by
              have ⟨hA0rv, hA0rr'⟩ := tyStructOk_line_valid hA0S r r'
              exact hA0rv.trans (hback1_rel r) ((hA0rr' _ _).mpr ha12)
            have hbr := (valRel_pi _ _ _ _).mp hb
            have hcap12 : ValRel S ((B0.dsubst1 r).tsubst1 (back1.dsubst1 r))
                (.app b (back1.dsubst1 r)) (.app b a2) := hbr _ _ hcap_a1
            have ⟨hBline_rv, hBline_rr'⟩ := tyStructOk_line_valid hBlineS r r'
            have hBline_eval : ∀ s : Dim 0, (B0.tsubst1 back1).dsubst1 s =
                (B0.dsubst1 s).tsubst1 (back1.dsubst1 s) := fun s => Ty.tsubst1_dsubst _ _ _
            rw [← hBline_eval r] at hcap12
            have hcap11 := hBline_rv.refl_left hcap12
            have hcomB := valRel_com0 (B0.tsubst1 back1) hBlineS (r := r) (r' := r') (φ := φ)
              (t := .app t back1) hcap11 (fun h => by rw [hφ] at h; cases h)
            have hBfinal := hBline_rv.trans ((hBline_rr' _ _).mpr hcomB) hcap12
            have hB0Ok : TyOk S [] (.snoc .nil A0) B0 :=
              tyStructOk_sound (ctxOk_snoc ctxOk_nil (tyStructOk_sound ctxOk_nil hA0S)) hB0S
            have hBeq_a1 : ValEq S ((B0.dsubst1 r').tsubst1 (back1.dsubst1 r'))
                ((B0.dsubst1 r').tsubst1 a1) := by
              have h := hB0Ok (k := 1) (ρ := DSub.id)
                (v1 := DSub.single r') (v2 := DSub.single r')
                (σ1 := TSub.single (back1.dsubst1 r')) (σ2 := TSub.single a1) (faceSat_nil _)
                ⟨trivial, by
                  simp only [DSub.comp_id]
                  rw [tsub00_eq_id (fun j => TSub.single (back1.dsubst1 r') j.succ), Ty.tsubst_id]
                  exact hback1_rel r'⟩
              simp only [DSub.comp_id] at h
              exact h.2
            have hres : ValRel S ((B0.dsubst1 r').tsubst1 a1)
                (.com (B0.tsubst1 back1) r r' φ (.app t back1) (.app b (.com A0 r' r .cbot .abort a1)))
                (.app b a2) := by
              rw [← hback1_eval r]
              exact (hBeq_a1 _ _).mp ((hBline_eval r' ▸ (hBline_rr' _ _).mp hBfinal))
            have hBv_a1 : ValValid S ((B0.dsubst1 r').tsubst1 a1) :=
              ((tyStructOk_line_valid hBlineS r' r').1).of_eq (hBline_eval r' ▸ hBeq_a1)
            have happ_step : Steps S (.app (comPiReduct A0 B0 r r' φ t b) a1)
                (.com (B0.tsubst1 back1) r r' φ (.app t back1) (.app b (.com A0 r' r .cbot .abort a1))) := by
              have hs : Step S (.app (comPiReduct A0 B0 r r' φ t b) a1)
                  ((Tm.com (B0.tsubst (TSub.replace0
                      (Tm.coe (A0.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
                    r r' φ
                    (.app t.tshift (Tm.coe (A0.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
                    (.app b.tshift (Tm.coe A0.tshift r' r (.var 0)))).tsubst1 a1) := .app_lam _ _ _
              simp only [Tm.tsubst1, Tm.tsubst, Tm.coe, ty_replace0_single0, ty_tshift_wk1_single0,
                tm_tshift_single0, tm_tshift_single0_0, ty_tshift_single0_0] at hs
              exact Steps.single hs
            exact (hBv_a1.exp happ_step .refl).mpr hres
        | .sigma A0 B0 =>
            let ⟨hA0S, hB0S⟩ := hA
            have hstep : Steps S (.com (.sigma A0 B0) r r' φ t b) (comSigmaReduct A0 B0 r r' φ t b) :=
              Steps.single (Step.com_sigma A0 B0 r r' φ t b hrr hφ)
            refine (hAr'v.exp hstep .refl).mpr ?_
            simp only [Ty.dsubst1, Ty.dsubst, valRel_sigma]
            have hbf := ((valRel_sigma _ _ _ _).mp hb).1
            have hbs := ((valRel_sigma _ _ _ _).mp hb).2
            have hp1 := valRel_com0 A0 hA0S (r := r) (r' := r') (φ := φ) (t := .fst t)
              hbf (fun h => by rw [hφ] at h; cases h)
            let fstFill : Tm 1 0 :=
              .com (A0.dsubst DSub.wk1) r.dshift (.var 0) φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst b.dshift)
            have hfstFill_eval : ∀ s : Dim 0, fstFill.dsubst1 s = .com A0 r s φ (.fst t) (.fst b) := by
              intro s
              simp only [fstFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
                dsub_lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id, dim_dshift_0, cof_dshift_0,
                DSub.single_shift]
              rfl
            have hfstFill_rel : ∀ s : Dim 0, ValRel S (A0.dsubst1 s) (fstFill.dsubst1 s) (.fst b) := by
              intro s
              rw [hfstFill_eval s]
              exact valRel_com0 A0 hA0S (r := r) (r' := s) (φ := φ) (t := .fst t) hbf
                (fun h => by rw [hφ] at h; cases h)
            have hfstFillOk : TermOk S [] .nil fstFill A0 := by
              refine termOk_of_line0 fun s1 s2 => ?_
              have ⟨hAs1v, hAs12⟩ := tyStructOk_line_valid hA0S s1 s2
              exact hAs1v.trans (hfstFill_rel s1) (hAs1v.sym ((hAs12 _ _).mpr (hfstFill_rel s2)))
            have hBlineS : TyStructOk S [] .nil (B0.tsubst1 fstFill) :=
              tyStructOk_tsubst1 hB0S hfstFillOk
            have hBline_eval : ∀ s : Dim 0, (B0.tsubst1 fstFill).dsubst1 s =
                (B0.dsubst1 s).tsubst1 (fstFill.dsubst1 s) := fun s => Ty.tsubst1_dsubst _ _ _
            have hB0Ok : TyOk S [] (.snoc .nil A0) B0 :=
              tyStructOk_sound (ctxOk_snoc ctxOk_nil (tyStructOk_sound ctxOk_nil hA0S)) hB0S
            have hBeq_r : ValEq S ((B0.dsubst1 r).tsubst1 (fstFill.dsubst1 r))
                ((B0.dsubst1 r).tsubst1 (.fst b)) := by
              have h := hB0Ok (k := 1) (ρ := DSub.id)
                (v1 := DSub.single r) (v2 := DSub.single r)
                (σ1 := TSub.single (fstFill.dsubst1 r)) (σ2 := TSub.single (.fst b)) (faceSat_nil _)
                ⟨trivial, by
                  simp only [DSub.comp_id]
                  rw [tsub00_eq_id (fun j => TSub.single (fstFill.dsubst1 r) j.succ), Ty.tsubst_id]
                  exact hfstFill_rel r⟩
              simp only [DSub.comp_id] at h; exact h.2
            have hcapB : ValRel S ((B0.tsubst1 fstFill).dsubst1 r) (.snd b) (.snd b) := by
              rw [hBline_eval r]; exact (hBeq_r _ _).mpr hbs
            have hp2 := valRel_com0 (B0.tsubst1 fstFill) hBlineS (r := r) (r' := r') (φ := φ)
              (t := .snd t) hcapB (fun h => by rw [hφ] at h; cases h)
            have ⟨hA0r'v, _⟩ := tyStructOk_line_valid hA0S r' r
            have hfst_step : Steps S (.fst (comSigmaReduct A0 B0 r r' φ t b))
                (.com A0 r r' φ (.fst t) (.fst b)) := Steps.single (.fst_pair _ _)
            have hsnd_step : Steps S (.snd (comSigmaReduct A0 B0 r r' φ t b))
                (.com (B0.tsubst1 fstFill) r r' φ (.snd t) (.snd b)) := Steps.single (.snd_pair _ _)
            have hp1_full : ValRel S (A0.dsubst1 r') (.fst (comSigmaReduct A0 B0 r r' φ t b)) (.fst b) :=
              (hA0r'v.exp hfst_step .refl).mpr hp1
            have hBeq_p1 : ValEq S ((B0.dsubst1 r').tsubst1 (.fst (comSigmaReduct A0 B0 r r' φ t b)))
                ((B0.dsubst1 r').tsubst1 (fstFill.dsubst1 r')) := by
              have h1 : ValRel S (A0.dsubst1 r') (.fst (comSigmaReduct A0 B0 r r' φ t b))
                  (fstFill.dsubst1 r') :=
                hA0r'v.trans hp1_full (hA0r'v.sym (hfstFill_rel r'))
              have h := hB0Ok (k := 1) (ρ := DSub.id)
                (v1 := DSub.single r') (v2 := DSub.single r')
                (σ1 := TSub.single (.fst (comSigmaReduct A0 B0 r r' φ t b)))
                (σ2 := TSub.single (fstFill.dsubst1 r')) (faceSat_nil _)
                ⟨trivial, by
                  simp only [DSub.comp_id]
                  rw [tsub00_eq_id (fun j => TSub.single (.fst (comSigmaReduct A0 B0 r r' φ t b)) j.succ), Ty.tsubst_id]
                  exact h1⟩
              simp only [DSub.comp_id] at h; exact h.2
            have ⟨hBline_r'v, _⟩ := tyStructOk_line_valid hBlineS r' r'
            have hp2' : ValRel S ((B0.dsubst1 r').tsubst1 (.fst (comSigmaReduct A0 B0 r r' φ t b)))
                (.snd (comSigmaReduct A0 B0 r r' φ t b)) (.snd b) := by
              have h := (hBline_r'v.exp hsnd_step .refl).mpr hp2
              rw [hBline_eval r'] at h
              exact (hBeq_p1 _ _).mpr h
            exact ⟨hp1_full, hp2'⟩
        | .pathP A0 a0 a1 =>
            let ⟨hA0S, ha0Ok, ha1Ok⟩ := hA
            have hstep : Steps S (.com (.pathP A0 a0 a1) r r' φ t b) (comPathPReduct A0 a0 a1 r r' φ t b) :=
              Steps.single (Step.com_pathP A0 a0 a1 r r' φ t b hrr hφ)
            refine (hAr'v.exp hstep .refl).mpr ?_
            simp only [Ty.dsubst1, Ty.dsubst, valRel_pathP]
            have hbp := (valRel_pathP _ _ _ _ _).mp hb
            have hA0_0 := tyStructOk_dsubst1 (Φ := []) (Γ := .nil) hA0S .zero
            have hA0_1 := tyStructOk_dsubst1 (Φ := []) (Γ := .nil) hA0S .one
            have ⟨hA0_0r'v, hA0_0r'r⟩ := tyStructOk_line_valid hA0_0 r' r
            have ⟨hA0_1r'v, hA0_1r'r⟩ := tyStructOk_line_valid hA0_1 r' r
            have ha0_rr' : ValRel S ((A0.dsubst1 .zero).dsubst1 r) (a0.dsubst1 r) (a0.dsubst1 r') := by
              have h := ha0Ok (k := 1) (ρ := DSub.id)
                (v1 := DSub.single r) (v2 := DSub.single r') (σ1 := TSub.id) (σ2 := TSub.id)
                (faceSat_nil _) trivial
              simp only [DSub.comp_id, Ty.tsubst_id, Tm.tsubst_id] at h; exact h
            have ha1_rr' : ValRel S ((A0.dsubst1 .one).dsubst1 r) (a1.dsubst1 r) (a1.dsubst1 r') := by
              have h := ha1Ok (k := 1) (ρ := DSub.id)
                (v1 := DSub.single r) (v2 := DSub.single r') (σ1 := TSub.id) (σ2 := TSub.id)
                (faceSat_nil _) trivial
              simp only [DSub.comp_id, Ty.tsubst_id, Tm.tsubst_id] at h; exact h
            have hA0_eq0 : ∀ s : Dim 0, Ty.dsubst (DSub.single .zero) (A0.dsubst (DSub.lift (DSub.single s))) =
                (A0.dsubst1 .zero).dsubst1 s := fun s => (Ty.dsubst1_dsubst (DSub.single s) A0 .zero).symm
            have hA0_eq1 : ∀ s : Dim 0, Ty.dsubst (DSub.single .one) (A0.dsubst (DSub.lift (DSub.single s))) =
                (A0.dsubst1 .one).dsubst1 s := fun s => (Ty.dsubst1_dsubst (DSub.single s) A0 .one).symm
            -- Compute `.papp (comPathPReduct ...) .zero` →* `a0.dsubst1 r'`
            have hp0_steps : Steps S (.papp (comPathPReduct A0 a0 a1 r r' φ t b) .zero) (a0.dsubst1 r') :=
              (comPathPReduct_papp_zero_face A0 a0 a1 r r' φ t b hrr).trans
                (.head (.split_r _ _ _ _ hφ (by simp [cofEval0, cofSatBool]))
                  (Steps.single (.split_l _ _ _ _ (by simp [cofEval0, cofSatBool]))))
            -- Compute `.papp (comPathPReduct ...) .one` →* `a1.dsubst1 r'`
            have hp1_steps : Steps S (.papp (comPathPReduct A0 a0 a1 r r' φ t b) .one) (a1.dsubst1 r') :=
              (comPathPReduct_papp_one_face A0 a0 a1 r r' φ t b hrr).trans
                (.head (.split_r _ _ _ _ hφ (by simp [cofEval0, cofSatBool]))
                  (Steps.single (.split_r _ _ _ _ (by simp [cofEval0, cofSatBool]) (by simp [cofEval0, cofSatBool]))))
            have hba0 : ValRel S ((A0.dsubst1 .zero).dsubst1 r) (.papp b .zero) (a0.dsubst1 r) := by
              have h := hbp.2.2.1; rw [Ty.dsubst1, hA0_eq0 r] at h; exact h
            have hba1 : ValRel S ((A0.dsubst1 .one).dsubst1 r) (.papp b .one) (a1.dsubst1 r) := by
              have h := hbp.2.2.2.1; rw [Ty.dsubst1, hA0_eq1 r] at h; exact h
            have hb01 : ValRel S ((A0.dsubst1 .zero).dsubst1 r) (.papp b .zero) (.papp b .one) := by
              have h := hbp.2.2.2.2; rw [Ty.dsubst1, hA0_eq0 r] at h; exact h
            have hA0_0r_1r : ValEq S ((A0.dsubst1 .zero).dsubst1 r) ((A0.dsubst1 .one).dsubst1 r) := by
              have hOk : TyOk S [] .nil A0 := tyStructOk_sound ctxOk_nil hA0S
              have h := hOk (k := 2) (ρ := DSub.id)
                (v1 := vExt (DSub.single r) .zero) (v2 := vExt (DSub.single r) .one)
                (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial
              simp only [DSub.comp_id, Ty.tsubst_id] at h
              rw [vExt, ← Ty.dsubst_comp, ← Ty.dsubst_comp, hA0_eq0 r, hA0_eq1 r] at h
              exact h.2
            have ha0_b0 : ValRel S ((A0.dsubst1 .zero).dsubst1 r') (a0.dsubst1 r') (.papp b .zero) :=
              hA0_0r'v.sym ((hA0_0r'r _ _).mpr ((hA0_0r'v.of_eq hA0_0r'r).trans hba0 ha0_rr'))
            have ha1_b1 : ValRel S ((A0.dsubst1 .one).dsubst1 r') (a1.dsubst1 r') (.papp b .one) :=
              hA0_1r'v.sym ((hA0_1r'r _ _).mpr ((hA0_1r'v.of_eq hA0_1r'r).trans hba1 ha1_rr'))
            have ha0_a1 : ValRel S ((A0.dsubst1 .zero).dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r') := by
              have h1 := (hA0_0r'r _ _).mpr hb01
              have h2 := (hA0_0r'r _ _).mpr ((hA0_0r_1r _ _).mpr ((hA0_1r'r _ _).mp (hA0_1r'v.sym ha1_b1)))
              exact hA0_0r'v.trans (hA0_0r'v.trans ha0_b0 h1) h2
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [hA0_eq0 r']; exact (hA0_0r'v.exp hp0_steps .refl).mpr ha0_b0
            · rw [hA0_eq1 r']; exact (hA0_1r'v.exp hp1_steps .refl).mpr ha1_b1
            · rw [hA0_eq0 r']; exact (hA0_0r'v.exp hp0_steps .refl).mpr (hA0_0r'v.refl_left ha0_b0)
            · rw [hA0_eq1 r']; exact (hA0_1r'v.exp hp1_steps .refl).mpr (hA0_1r'v.refl_left ha1_b1)
            · rw [hA0_eq0 r']; exact (hA0_0r'v.exp hp0_steps hp1_steps).mpr ha0_a1
termination_by tySize A
decreasing_by
  all_goals
    simp only [tySize, Ty.tsubst1, tySize_tsubst]
    omega

/-- Unconditional 0-dimensional soundness of `comPiReduct` (for all `r, r', φ`). -/
theorem valRel_comPiReduct0 {S : Sig} {A : Ty 1 0} {B : Ty 1 1}
    (hAS : TyStructOk S [] .nil A) (hBS : TyStructOk S [] (.snoc .nil A) B)
    {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0}
    (hb : ValRel S ((Ty.pi A B).dsubst1 r) b b)
    (htube : cofEval0 φ = true →
      ValRel S ((Ty.pi A B).dsubst1 .zero) (t.dsubst1 .zero) (t.dsubst1 .one) ∧
      ValRel S ((Ty.pi A B).dsubst1 r) (t.dsubst1 r) b) :
    ValRel S ((Ty.pi A B).dsubst1 r') (comPiReduct A B r r' φ t b) b := by
  simp only [Ty.dsubst1, Ty.dsubst, valRel_pi]
  intro a1 a2 ha12
  have ⟨hA0r'v, _⟩ := tyStructOk_line_valid hAS r' r
  have ha11 := hA0r'v.refl_left ha12
  let back1 : Tm 1 0 :=
    .com (A.dsubst DSub.wk1) r'.dshift (.var 0) .cbot .abort a1.dshift
  have hback1_eval : ∀ s : Dim 0, back1.dsubst1 s = .com A r' s .cbot .abort a1 := by
    intro s
    simp only [back1, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Ty.dsubst_comp,
      dsub_lift_single_wk1, Ty.dsubst_id, dim_dshift_0, tm_dshift_0]
    rfl
  have hback1_rel : ∀ s : Dim 0, ValRel S (A.dsubst1 s) (back1.dsubst1 s) a1 := by
    intro s; rw [hback1_eval s]
    exact valRel_com0 A hAS (r := r') (r' := s) (φ := .cbot) (t := .abort) ha11
      (fun h => by cases h)
  have hback1Ok : TermOk S [] .nil back1 A := by
    refine termOk_of_line0 fun s1 s2 => ?_
    have ⟨hAs1v, hAs12⟩ := tyStructOk_line_valid hAS s1 s2
    exact hAs1v.trans (hback1_rel s1) (hAs1v.sym ((hAs12 _ _).mpr (hback1_rel s2)))
  have hBlineS : TyStructOk S [] .nil (B.tsubst1 back1) := tyStructOk_tsubst1 hBS hback1Ok
  have hBline_eval : ∀ s : Dim 0, (B.tsubst1 back1).dsubst1 s =
      (B.dsubst1 s).tsubst1 (back1.dsubst1 s) := fun s => Ty.tsubst1_dsubst _ _ _
  have hcap_a1 : ValRel S (A.dsubst1 r) (back1.dsubst1 r) a2 := by
    have ⟨hA0rv, hA0rr'⟩ := tyStructOk_line_valid hAS r r'
    exact hA0rv.trans (hback1_rel r) ((hA0rr' _ _).mpr ha12)
  have hbr := (valRel_pi _ _ _ _).mp hb
  have hcap12 : ValRel S ((B.dsubst1 r).tsubst1 (back1.dsubst1 r))
      (.app b (back1.dsubst1 r)) (.app b a2) := hbr _ _ hcap_a1
  have ⟨hBline_rv, hBline_rr'⟩ := tyStructOk_line_valid hBlineS r r'
  rw [← hBline_eval r] at hcap12
  have hcap11 := hBline_rv.refl_left hcap12
  have htubeB : cofEval0 φ = true →
      ValRel S ((B.tsubst1 back1).dsubst1 .zero) ((Tm.app t back1).dsubst1 .zero) ((Tm.app t back1).dsubst1 .one) ∧
      ValRel S ((B.tsubst1 back1).dsubst1 r) ((Tm.app t back1).dsubst1 r) (.app b (back1.dsubst1 r)) := by
    intro hφ
    obtain ⟨ht01, htcap⟩ := htube hφ
    have hback01 : ValRel S (A.dsubst1 .zero) (back1.dsubst1 .zero) (back1.dsubst1 .one) := by
      have ⟨hA00v, hA001⟩ := tyStructOk_line_valid hAS .zero .one
      exact hA00v.trans (hback1_rel .zero) (hA00v.sym ((hA001 _ _).mpr (hback1_rel .one)))
    have hbackrr : ValRel S (A.dsubst1 r) (back1.dsubst1 r) (back1.dsubst1 r) := by
      have ⟨hA0rv, _⟩ := tyStructOk_line_valid hAS r r
      exact hA0rv.refl_left (hback1_rel r)
    rw [hBline_eval .zero, hBline_eval r]
    exact ⟨((valRel_pi _ _ _ _).mp ht01) _ _ hback01, ((valRel_pi _ _ _ _).mp htcap) _ _ hbackrr⟩
  have hcomB := valRel_com0 (B.tsubst1 back1) hBlineS (r := r) (r' := r') (φ := φ)
    (t := .app t back1) hcap11 htubeB
  have hBfinal := hBline_rv.trans ((hBline_rr' _ _).mpr hcomB) hcap12
  have hBOk : TyOk S [] (.snoc .nil A) B :=
    tyStructOk_sound (ctxOk_snoc ctxOk_nil (tyStructOk_sound ctxOk_nil hAS)) hBS
  have hBeq_a1 : ValEq S ((B.dsubst1 r').tsubst1 (back1.dsubst1 r'))
      ((B.dsubst1 r').tsubst1 a1) := by
    have h := hBOk (k := 1) (ρ := DSub.id)
      (v1 := DSub.single r') (v2 := DSub.single r')
      (σ1 := TSub.single (back1.dsubst1 r')) (σ2 := TSub.single a1) (faceSat_nil _)
      ⟨trivial, by
        simp only [DSub.comp_id]
        rw [tsub00_eq_id (fun j => TSub.single (back1.dsubst1 r') j.succ), Ty.tsubst_id]
        exact hback1_rel r'⟩
    simp only [DSub.comp_id] at h; exact h.2
  have hres : ValRel S ((B.dsubst1 r').tsubst1 a1)
      (.com (B.tsubst1 back1) r r' φ (.app t back1) (.app b (.com A r' r .cbot .abort a1)))
      (.app b a2) := by
    rw [← hback1_eval r]
    exact (hBeq_a1 _ _).mp (hBline_eval r' ▸ (hBline_rr' _ _).mp hBfinal)
  have hBv_a1 : ValValid S ((B.dsubst1 r').tsubst1 a1) :=
    ((tyStructOk_line_valid hBlineS r' r').1).of_eq (hBline_eval r' ▸ hBeq_a1)
  have happ_step : Steps S (.app (comPiReduct A B r r' φ t b) a1)
      (.com (B.tsubst1 back1) r r' φ (.app t back1) (.app b (.com A r' r .cbot .abort a1))) := by
    have hs : Step S (.app (comPiReduct A B r r' φ t b) a1)
        ((Tm.com (B.tsubst (TSub.replace0
            (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
          r r' φ
          (.app t.tshift (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
          (.app b.tshift (Tm.coe A.tshift r' r (.var 0)))).tsubst1 a1) := .app_lam _ _ _
    simp only [Tm.tsubst1, Tm.tsubst, Tm.coe, ty_replace0_single0, ty_tshift_wk1_single0,
      tm_tshift_single0, tm_tshift_single0_0, ty_tshift_single0_0] at hs
    exact Steps.single hs
  exact (hBv_a1.exp happ_step .refl).mpr hres

/-- Unconditional 0-dimensional soundness of `comSigmaReduct` (for all `r, r', φ`). -/
theorem valRel_comSigmaReduct0 {S : Sig} {A : Ty 1 0} {B : Ty 1 1}
    (hAS : TyStructOk S [] .nil A) (hBS : TyStructOk S [] (.snoc .nil A) B)
    {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0}
    (hb : ValRel S ((Ty.sigma A B).dsubst1 r) b b)
    (htube : cofEval0 φ = true →
      ValRel S ((Ty.sigma A B).dsubst1 .zero) (t.dsubst1 .zero) (t.dsubst1 .one) ∧
      ValRel S ((Ty.sigma A B).dsubst1 r) (t.dsubst1 r) b) :
    ValRel S ((Ty.sigma A B).dsubst1 r') (comSigmaReduct A B r r' φ t b) b := by
  simp only [Ty.dsubst1, Ty.dsubst, valRel_sigma]
  have hbf := ((valRel_sigma _ _ _ _).mp hb).1
  have hbs := ((valRel_sigma _ _ _ _).mp hb).2
  have htubeA : cofEval0 φ = true →
      ValRel S (A.dsubst1 .zero) ((Tm.fst t).dsubst1 .zero) ((Tm.fst t).dsubst1 .one) ∧
      ValRel S (A.dsubst1 r) ((Tm.fst t).dsubst1 r) (.fst b) := by
    intro hφ
    obtain ⟨ht01, htcap⟩ := htube hφ
    exact ⟨((valRel_sigma _ _ _ _).mp ht01).1, ((valRel_sigma _ _ _ _).mp htcap).1⟩
  have hp1 := valRel_com0 A hAS (r := r) (r' := r') (φ := φ) (t := .fst t) hbf htubeA
  let fstFill : Tm 1 0 :=
    .com (A.dsubst DSub.wk1) r.dshift (.var 0) φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst b.dshift)
  have hfstFill_eval : ∀ s : Dim 0, fstFill.dsubst1 s = .com A r s φ (.fst t) (.fst b) := by
    intro s
    simp only [fstFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
      dsub_lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id, dim_dshift_0, cof_dshift_0,
      DSub.single_shift]
    rfl
  have hfstFill_rel : ∀ s : Dim 0, ValRel S (A.dsubst1 s) (fstFill.dsubst1 s) (.fst b) := by
    intro s; rw [hfstFill_eval s]
    exact valRel_com0 A hAS (r := r) (r' := s) (φ := φ) (t := .fst t) hbf htubeA
  have hfstFillOk : TermOk S [] .nil fstFill A := by
    refine termOk_of_line0 fun s1 s2 => ?_
    have ⟨hAs1v, hAs12⟩ := tyStructOk_line_valid hAS s1 s2
    exact hAs1v.trans (hfstFill_rel s1) (hAs1v.sym ((hAs12 _ _).mpr (hfstFill_rel s2)))
  have hBlineS : TyStructOk S [] .nil (B.tsubst1 fstFill) := tyStructOk_tsubst1 hBS hfstFillOk
  have hBline_eval : ∀ s : Dim 0, (B.tsubst1 fstFill).dsubst1 s =
      (B.dsubst1 s).tsubst1 (fstFill.dsubst1 s) := fun s => Ty.tsubst1_dsubst _ _ _
  have hBOk : TyOk S [] (.snoc .nil A) B :=
    tyStructOk_sound (ctxOk_snoc ctxOk_nil (tyStructOk_sound ctxOk_nil hAS)) hBS
  have hBeq_at : ∀ (s : Dim 0) (x1 x2 : Tm 0 0), ValRel S (A.dsubst1 s) x1 x2 →
      ValEq S ((B.dsubst1 s).tsubst1 x1) ((B.dsubst1 s).tsubst1 x2) := by
    intro s x1 x2 hx
    have h := hBOk (k := 1) (ρ := DSub.id)
      (v1 := DSub.single s) (v2 := DSub.single s)
      (σ1 := TSub.single x1) (σ2 := TSub.single x2) (faceSat_nil _)
      ⟨trivial, by
        simp only [DSub.comp_id]
        rw [tsub00_eq_id (fun j => TSub.single x1 j.succ), Ty.tsubst_id]
        exact hx⟩
    simp only [DSub.comp_id] at h; exact h.2
  have hcapB : ValRel S ((B.tsubst1 fstFill).dsubst1 r) (.snd b) (.snd b) := by
    rw [hBline_eval r]; exact (hBeq_at r _ _ (hfstFill_rel r) _ _).mpr hbs
  have htubeB : cofEval0 φ = true →
      ValRel S ((B.tsubst1 fstFill).dsubst1 .zero) ((Tm.snd t).dsubst1 .zero) ((Tm.snd t).dsubst1 .one) ∧
      ValRel S ((B.tsubst1 fstFill).dsubst1 r) ((Tm.snd t).dsubst1 r) (.snd b) := by
    intro hφ
    obtain ⟨ht01, htcap⟩ := htube hφ
    have hft0 : ValRel S (A.dsubst1 .zero) (fstFill.dsubst1 .zero) (.fst (t.dsubst1 .zero)) := by
      have ⟨hA0v, hA0r⟩ := tyStructOk_line_valid hAS .zero r
      have h1 := hfstFill_rel .zero
      have h2 := (hA0r _ _).mpr ((valRel_sigma _ _ _ _).mp htcap).1
      have ht0r : ValRel S (A.dsubst1 .zero) (.fst (t.dsubst1 .zero)) (.fst (t.dsubst1 r)) := by
        rcases dim0_cases r with rfl | rfl
        · exact hA0v.refl_left ((valRel_sigma _ _ _ _).mp ht01).1
        · exact ((valRel_sigma _ _ _ _).mp ht01).1
      exact hA0v.trans h1 (hA0v.sym (hA0v.trans ht0r h2))
    have hftr : ValRel S (A.dsubst1 r) (fstFill.dsubst1 r) (.fst (t.dsubst1 r)) := by
      have ⟨hArv, _⟩ := tyStructOk_line_valid hAS r r
      exact hArv.trans (hfstFill_rel r) (hArv.sym ((valRel_sigma _ _ _ _).mp htcap).1)
    rw [hBline_eval .zero, hBline_eval r]
    exact ⟨(hBeq_at .zero _ _ hft0 _ _).mpr ((valRel_sigma _ _ _ _).mp ht01).2,
           (hBeq_at r _ _ hftr _ _).mpr ((valRel_sigma _ _ _ _).mp htcap).2⟩
  have hp2 := valRel_com0 (B.tsubst1 fstFill) hBlineS (r := r) (r' := r') (φ := φ)
    (t := .snd t) hcapB htubeB
  have ⟨hA0r'v, _⟩ := tyStructOk_line_valid hAS r' r
  have hfst_step : Steps S (.fst (comSigmaReduct A B r r' φ t b))
      (.com A r r' φ (.fst t) (.fst b)) := Steps.single (.fst_pair _ _)
  have hsnd_step : Steps S (.snd (comSigmaReduct A B r r' φ t b))
      (.com (B.tsubst1 fstFill) r r' φ (.snd t) (.snd b)) := Steps.single (.snd_pair _ _)
  have hp1_full : ValRel S (A.dsubst1 r') (.fst (comSigmaReduct A B r r' φ t b)) (.fst b) :=
    (hA0r'v.exp hfst_step .refl).mpr hp1
  have hBeq_p1 := hBeq_at r' (.fst (comSigmaReduct A B r r' φ t b)) (fstFill.dsubst1 r')
    (hA0r'v.trans hp1_full (hA0r'v.sym (hfstFill_rel r')))
  have ⟨hBline_r'v, _⟩ := tyStructOk_line_valid hBlineS r' r'
  have hp2' : ValRel S ((B.dsubst1 r').tsubst1 (.fst (comSigmaReduct A B r r' φ t b)))
      (.snd (comSigmaReduct A B r r' φ t b)) (.snd b) := by
    have h := (hBline_r'v.exp hsnd_step .refl).mpr hp2
    rw [hBline_eval r'] at h
    exact (hBeq_p1 _ _).mpr h
  exact ⟨hp1_full, hp2'⟩

/-- Unconditional 0-dimensional soundness of `comPathPReduct` (for all `r, r', φ`). -/
theorem valRel_comPathPReduct0 {S : Sig} {A : Ty 2 0} {a0 a1 : Tm 1 0}
    (hAS : TyStructOk S [] .nil A)
    (ha0Ok : TermOk S [] .nil a0 (A.dsubst1 .zero))
    (ha1Ok : TermOk S [] .nil a1 (A.dsubst1 .one))
    {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0}
    (hb : ValRel S ((Ty.pathP A a0 a1).dsubst1 r) b b)
    (htube : cofEval0 φ = true →
      ValRel S ((Ty.pathP A a0 a1).dsubst1 .zero) (t.dsubst1 .zero) (t.dsubst1 .one) ∧
      ValRel S ((Ty.pathP A a0 a1).dsubst1 r) (t.dsubst1 r) b) :
    ValRel S ((Ty.pathP A a0 a1).dsubst1 r') (comPathPReduct A a0 a1 r r' φ t b) b := by
  simp only [Ty.dsubst1, Ty.dsubst, valRel_pathP]
  have hbp := (valRel_pathP _ _ _ _ _).mp hb
  have hA0 := tyStructOk_dsubst1 (Φ := []) (Γ := .nil) hAS .zero
  have hA1 := tyStructOk_dsubst1 (Φ := []) (Γ := .nil) hAS .one
  have ⟨hA0_r'v, hA0_r'r⟩ := tyStructOk_line_valid hA0 r' r
  have ⟨hA1_r'v, hA1_r'r⟩ := tyStructOk_line_valid hA1 r' r
  have ha0_rr' : ValRel S ((A.dsubst1 .zero).dsubst1 r) (a0.dsubst1 r) (a0.dsubst1 r') := by
    have h := ha0Ok (k := 1) (ρ := DSub.id)
      (v1 := DSub.single r) (v2 := DSub.single r') (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial
    simp only [DSub.comp_id, Ty.tsubst_id, Tm.tsubst_id] at h; exact h
  have ha1_rr' : ValRel S ((A.dsubst1 .one).dsubst1 r) (a1.dsubst1 r) (a1.dsubst1 r') := by
    have h := ha1Ok (k := 1) (ρ := DSub.id)
      (v1 := DSub.single r) (v2 := DSub.single r') (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial
    simp only [DSub.comp_id, Ty.tsubst_id, Tm.tsubst_id] at h; exact h
  have hA_eq0 : ∀ s : Dim 0, Ty.dsubst (DSub.single .zero) (A.dsubst (DSub.lift (DSub.single s))) =
      (A.dsubst1 .zero).dsubst1 s := fun s => (Ty.dsubst1_dsubst (DSub.single s) A .zero).symm
  have hA_eq1 : ∀ s : Dim 0, Ty.dsubst (DSub.single .one) (A.dsubst (DSub.lift (DSub.single s))) =
      (A.dsubst1 .one).dsubst1 s := fun s => (Ty.dsubst1_dsubst (DSub.single s) A .one).symm
  have hba0 : ValRel S ((A.dsubst1 .zero).dsubst1 r) (.papp b .zero) (a0.dsubst1 r) := by
    have h := hbp.2.2.1; rw [Ty.dsubst1, hA_eq0 r] at h; exact h
  have hba1 : ValRel S ((A.dsubst1 .one).dsubst1 r) (.papp b .one) (a1.dsubst1 r) := by
    have h := hbp.2.2.2.1; rw [Ty.dsubst1, hA_eq1 r] at h; exact h
  have hb01 : ValRel S ((A.dsubst1 .zero).dsubst1 r) (.papp b .zero) (.papp b .one) := by
    have h := hbp.2.2.2.2; rw [Ty.dsubst1, hA_eq0 r] at h; exact h
  have hA_0r_1r : ValEq S ((A.dsubst1 .zero).dsubst1 r) ((A.dsubst1 .one).dsubst1 r) := by
    have hOk : TyOk S [] .nil A := tyStructOk_sound ctxOk_nil hAS
    have h := hOk (k := 2) (ρ := DSub.id)
      (v1 := vExt (DSub.single r) .zero) (v2 := vExt (DSub.single r) .one)
      (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial
    simp only [DSub.comp_id, Ty.tsubst_id] at h
    rw [vExt, ← Ty.dsubst_comp, ← Ty.dsubst_comp, hA_eq0 r, hA_eq1 r] at h
    exact h.2
  have ha0_b0 : ValRel S ((A.dsubst1 .zero).dsubst1 r') (a0.dsubst1 r') (.papp b .zero) :=
    hA0_r'v.sym ((hA0_r'r _ _).mpr ((hA0_r'v.of_eq hA0_r'r).trans hba0 ha0_rr'))
  have ha1_b1 : ValRel S ((A.dsubst1 .one).dsubst1 r') (a1.dsubst1 r') (.papp b .one) :=
    hA1_r'v.sym ((hA1_r'r _ _).mpr ((hA1_r'v.of_eq hA1_r'r).trans hba1 ha1_rr'))
  -- Evaluate both endpoints of `comPathPReduct` for any `(r, r', φ)`
  have hp0_rel : ValRel S ((A.dsubst1 .zero).dsubst1 r')
      (.papp (comPathPReduct A a0 a1 r r' φ t b) .zero) (.papp b .zero) := by
    by_cases hrr : r = r'
    · have h1 := comPathPReduct_papp_step (S := S) A a0 a1 r r' φ t b .zero
      exact (hA0_r'v.exp (.head h1 (Steps.single (.com_refl _ r r' _ _ _ hrr))) .refl).mpr
        (hA0_r'v.refl_right ha0_b0)
    · have hf := comPathPReduct_papp_zero_face (S := S) A a0 a1 r r' φ t b hrr
      cases hφ : cofEval0 φ with
      | true =>
          have hsteps : Steps S (.papp (comPathPReduct A a0 a1 r r' φ t b) .zero) (.papp (t.dsubst1 r') .zero) :=
            hf.trans (Steps.single (.split_l _ _ _ _ hφ))
          obtain ⟨ht01, _⟩ := htube hφ
          have ht_r'0 : ValRel S ((A.dsubst1 .zero).dsubst1 r') (.papp (t.dsubst1 r') .zero) (a0.dsubst1 r') := by
            have ⟨hA0_0v, hA0_01⟩ := tyStructOk_line_valid hA0 .zero .one
            have htp := (valRel_pathP _ _ _ _ _).mp ht01
            rcases dim0_cases r' with rfl | rfl
            · have h := htp.2.2.1; rw [Ty.dsubst1, hA_eq0 .zero] at h; exact h
            · have htr1 : ValRel S ((A.dsubst1 .zero).dsubst1 .one) (.papp (t.dsubst1 .one) .zero) (.papp (t.dsubst1 .zero) .zero) :=
                (hA0_01 _ _).mp (hA0_0v.sym (by have h := htp.1; rw [Ty.dsubst1, hA_eq0 .zero] at h; exact h))
              have ht0a0 : ValRel S ((A.dsubst1 .zero).dsubst1 .zero) (.papp (t.dsubst1 .zero) .zero) (a0.dsubst1 .zero) := by
                have h := htp.2.2.1; rw [Ty.dsubst1, hA_eq0 .zero] at h; exact h
              have ha001 : ValRel S ((A.dsubst1 .zero).dsubst1 .zero) (a0.dsubst1 .zero) (a0.dsubst1 .one) := by
                have h := ha0Ok (k := 1) (ρ := DSub.id)
                  (v1 := DSub.single .zero) (v2 := DSub.single .one) (σ1 := TSub.id) (σ2 := TSub.id)
                  (faceSat_nil _) trivial
                simp only [DSub.comp_id, Ty.tsubst_id, Tm.tsubst_id] at h; exact h
              exact hA0_r'v.trans htr1 ((hA0_01 _ _).mp (hA0_0v.trans ht0a0 ha001))
          exact (hA0_r'v.exp hsteps .refl).mpr
            (hA0_r'v.trans ht_r'0 (hA0_r'v.trans (hA0_r'v.refl_left ha0_b0) ha0_b0))
      | false =>
          have hsteps : Steps S (.papp (comPathPReduct A a0 a1 r r' φ t b) .zero) (a0.dsubst1 r') :=
            hf.trans (.head (.split_r _ _ _ _ hφ (by simp [cofEval0, cofSatBool]))
              (Steps.single (.split_l _ _ _ _ (by simp [cofEval0, cofSatBool]))))
          exact (hA0_r'v.exp hsteps .refl).mpr ha0_b0
  have hp1_rel : ValRel S ((A.dsubst1 .one).dsubst1 r')
      (.papp (comPathPReduct A a0 a1 r r' φ t b) .one) (.papp b .one) := by
    by_cases hrr : r = r'
    · have h1 := comPathPReduct_papp_step (S := S) A a0 a1 r r' φ t b .one
      exact (hA1_r'v.exp (.head h1 (Steps.single (.com_refl _ r r' _ _ _ hrr))) .refl).mpr
        (hA1_r'v.refl_right ha1_b1)
    · have hf := comPathPReduct_papp_one_face (S := S) A a0 a1 r r' φ t b hrr
      cases hφ : cofEval0 φ with
      | true =>
          have hsteps : Steps S (.papp (comPathPReduct A a0 a1 r r' φ t b) .one) (.papp (t.dsubst1 r') .one) :=
            hf.trans (Steps.single (.split_l _ _ _ _ hφ))
          obtain ⟨ht01, _⟩ := htube hφ
          have ht_r'1 : ValRel S ((A.dsubst1 .one).dsubst1 r') (.papp (t.dsubst1 r') .one) (a1.dsubst1 r') := by
            have ⟨hA1_0v, hA1_01⟩ := tyStructOk_line_valid hA1 .zero .one
            have htp := (valRel_pathP _ _ _ _ _).mp ht01
            rcases dim0_cases r' with rfl | rfl
            · have h := htp.2.2.2.1; rw [Ty.dsubst1, hA_eq1 .zero] at h; exact h
            · have htr1 : ValRel S ((A.dsubst1 .one).dsubst1 .one) (.papp (t.dsubst1 .one) .one) (.papp (t.dsubst1 .zero) .one) :=
                (hA1_01 _ _).mp (hA1_0v.sym (by have h := htp.2.1; rw [Ty.dsubst1, hA_eq1 .zero] at h; exact h))
              have ht0a1 : ValRel S ((A.dsubst1 .one).dsubst1 .zero) (.papp (t.dsubst1 .zero) .one) (a1.dsubst1 .zero) := by
                have h := htp.2.2.2.1; rw [Ty.dsubst1, hA_eq1 .zero] at h; exact h
              have ha101 : ValRel S ((A.dsubst1 .one).dsubst1 .zero) (a1.dsubst1 .zero) (a1.dsubst1 .one) := by
                have h := ha1Ok (k := 1) (ρ := DSub.id)
                  (v1 := DSub.single .zero) (v2 := DSub.single .one) (σ1 := TSub.id) (σ2 := TSub.id)
                  (faceSat_nil _) trivial
                simp only [DSub.comp_id, Ty.tsubst_id, Tm.tsubst_id] at h; exact h
              exact hA1_r'v.trans htr1 ((hA1_01 _ _).mp (hA1_0v.trans ht0a1 ha101))
          exact (hA1_r'v.exp hsteps .refl).mpr
            (hA1_r'v.trans ht_r'1 (hA1_r'v.trans (hA1_r'v.refl_left ha1_b1) ha1_b1))
      | false =>
          have hsteps : Steps S (.papp (comPathPReduct A a0 a1 r r' φ t b) .one) (a1.dsubst1 r') :=
            hf.trans (.head (.split_r _ _ _ _ hφ (by simp [cofEval0, cofSatBool]))
              (Steps.single (.split_r _ _ _ _ (by simp [cofEval0, cofSatBool]) (by simp [cofEval0, cofSatBool]))))
          exact (hA1_r'v.exp hsteps .refl).mpr ha1_b1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hA_eq0 r']; exact hp0_rel
  · rw [hA_eq1 r']; exact hp1_rel
  · rw [hA_eq0 r']; exact hA0_r'v.trans hp0_rel (hA0_r'v.sym ha0_b0)
  · rw [hA_eq1 r']; exact hA1_r'v.trans hp1_rel (hA1_r'v.sym ha1_b1)
  · rw [hA_eq0 r']
    have h1 := (hA0_r'r _ _).mpr hb01
    have h2 := (hA0_r'r _ _).mpr ((hA_0r_1r _ _).mpr ((hA1_r'r _ _).mp (hA1_r'v.sym hp1_rel)))
    exact hA0_r'v.trans (hA0_r'v.trans hp0_rel h1) h2

end Feijoa.Model
