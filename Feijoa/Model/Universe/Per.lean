import Feijoa.Model.Step

/-!
# Open-Dimension Cartesian Cubical PER & Stratified Tarski Universes (`Feijoa.Model.Universe`)

Constructs the Mathlib-free, strictly constructive (`[propext, Quot.sound]`)
open-dimension Cartesian cubical PER model of all 10 Fragment `F3` type formers
(`Empty`, `Unit`, `Bool`, `Nat`, `U l`, `Sum`, `Π`, `Σ`, `PathP`, `Glue`).
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Constructive Decidability of `CofSat` & Cube-Indexed PERs (`CubPer`, `FamPer`) -/

instance instDecidableCofSat {k d : Nat} (ρ : DSub k d) (φ : Cof d) : Decidable (CofSat ρ φ) :=
  decidable_of_iff (cofSatBool ρ φ = true) (cofSatBool_iff ρ φ)

/-- A cube-indexed partial equivalence relation on open-dimension closed terms over cube `d`. -/
@[ext] structure CubPer (d : Nat) where
  rel : ∀ {k : Nat}, DSub k d → Tm k 0 → Tm k 0 → Prop

/-- A dependent family of term-indexed PERs over cube `d`. -/
@[ext] structure FamPer (d : Nat) where
  rel : ∀ {k : Nat}, DSub k d → Tm k 0 → Tm k 0 → Tm k 0 → Prop

/-- A binary relation family of term-indexed PERs over cube `d` (for `Quot A R`). -/
@[ext] structure RelPer (d : Nat) where
  rel : ∀ {k : Nat}, DSub k d → Tm k 0 → Tm k 0 → Tm k 0 → Tm k 0 → Prop

/-- Restrict a `CubPer d` along a cube morphism `σ : DSub k d`. -/
def CubPer.res {k d : Nat} (R : CubPer d) (σ : DSub k d) : CubPer k where
  rel {_} τ t1 t2 := R.rel (DSub.comp τ σ) t1 t2

/-- Shift a `CubPer d` under one fresh dimension binder (`R↑_dim`). -/
abbrev CubPer.dshift {d : Nat} (R : CubPer d) : CubPer (d + 1) :=
  R.res DSub.shift

/-- Restrict a `FamPer d` along a cube morphism `σ : DSub k d`. -/
def FamPer.res {k d : Nat} (RB : FamPer d) (σ : DSub k d) : FamPer k where
  rel {_} τ a t1 t2 := RB.rel (DSub.comp τ σ) a t1 t2

/-- Evaluate a `FamPer d` at a stage `ψ : DSub k d` and index term `a : Tm k 0`. -/
def FamPer.at {k d : Nat} (RB : FamPer d) (ψ : DSub k d) (a : Tm k 0) : CubPer k where
  rel {_} τ t1 t2 := RB.rel (DSub.comp τ ψ) (a.dsubst τ) t1 t2

/-- Restrict a `RelPer d` along a cube morphism `σ : DSub k d`. -/
def RelPer.res {k d : Nat} (RR : RelPer d) (σ : DSub k d) : RelPer k where
  rel {_} τ a0 a1 t1 t2 := RR.rel (DSub.comp τ σ) a0 a1 t1 t2

/-- Evaluate a `RelPer d` at a stage `ψ : DSub k d` and index terms `a0, a1 : Tm k 0`. -/
def RelPer.at {k d : Nat} (RR : RelPer d) (ψ : DSub k d) (a0 a1 : Tm k 0) : CubPer k where
  rel {_} τ t1 t2 := RR.rel (DSub.comp τ ψ) (a0.dsubst τ) (a1.dsubst τ) t1 t2

theorem CubPer.eq_of_iff {d : Nat} {R1 R2 : CubPer d}
    (h : ∀ {k : Nat} (ψ : DSub k d) (t1 t2 : Tm k 0), R1.rel ψ t1 t2 ↔ R2.rel ψ t1 t2) :
    R1 = R2 := by
  ext k ψ t1 t2; exact h ψ t1 t2

@[simp] theorem CubPer.res_rel {k d m : Nat} (R : CubPer d) (σ : DSub k d) (τ : DSub m k)
    (t1 t2 : Tm m 0) :
    (R.res σ).rel τ t1 t2 = R.rel (DSub.comp τ σ) t1 t2 := rfl

@[simp] theorem FamPer.res_rel {k d m : Nat} (RB : FamPer d) (σ : DSub k d) (τ : DSub m k)
    (a t1 t2 : Tm m 0) :
    (RB.res σ).rel τ a t1 t2 = RB.rel (DSub.comp τ σ) a t1 t2 := rfl

@[simp] theorem FamPer.at_rel {k d m : Nat} (RB : FamPer d) (ψ : DSub k d) (a : Tm k 0)
    (τ : DSub m k) (t1 t2 : Tm m 0) :
    (RB.at ψ a).rel τ t1 t2 = RB.rel (DSub.comp τ ψ) (a.dsubst τ) t1 t2 := rfl

@[simp] theorem RelPer.res_rel {k d m : Nat} (RR : RelPer d) (σ : DSub k d) (τ : DSub m k)
    (a0 a1 t1 t2 : Tm m 0) :
    (RR.res σ).rel τ a0 a1 t1 t2 = RR.rel (DSub.comp τ σ) a0 a1 t1 t2 := rfl

@[simp] theorem RelPer.at_rel {k d m : Nat} (RR : RelPer d) (ψ : DSub k d) (a0 a1 : Tm k 0)
    (τ : DSub m k) (t1 t2 : Tm m 0) :
    (RR.at ψ a0 a1).rel τ t1 t2 = RR.rel (DSub.comp τ ψ) (a0.dsubst τ) (a1.dsubst τ) t1 t2 := rfl

@[simp] theorem CubPer.res_id {d : Nat} (R : CubPer d) : R.res DSub.id = R := by
  ext k ψ t1 t2; simp only [CubPer.res_rel, DSub.comp_id]

@[simp] theorem CubPer.res_comp {m k d : Nat} (R : CubPer d) (τ : DSub m k) (σ : DSub k d) :
    (R.res σ).res τ = R.res (DSub.comp τ σ) := by
  ext p ρ t1 t2; simp only [CubPer.res_rel, DSub.comp_assoc]

@[simp] theorem FamPer.res_id {d : Nat} (RB : FamPer d) : RB.res DSub.id = RB := by
  ext k ψ a t1 t2; simp only [FamPer.res_rel, DSub.comp_id]

@[simp] theorem FamPer.res_comp {m k d : Nat} (RB : FamPer d) (τ : DSub m k) (σ : DSub k d) :
    (RB.res σ).res τ = RB.res (DSub.comp τ σ) := by
  ext p ρ a t1 t2; simp only [FamPer.res_rel, DSub.comp_assoc]

@[simp] theorem FamPer.at_res {m k d : Nat} (RB : FamPer d) (ψ : DSub k d) (a : Tm k 0)
    (σ : DSub m k) :
    (RB.at ψ a).res σ = RB.at (DSub.comp σ ψ) (a.dsubst σ) := by
  ext p τ t1 t2; simp only [CubPer.res_rel, FamPer.at_rel, DSub.comp_assoc, Tm.dsubst_comp]

@[simp] theorem FamPer.res_at {m k d : Nat} (RB : FamPer d) (σ : DSub k d) (τ : DSub m k)
    (a : Tm m 0) :
    (RB.res σ).at τ a = RB.at (DSub.comp τ σ) a := by
  ext p ρ t1 t2; simp only [FamPer.res_rel, FamPer.at_rel, DSub.comp_assoc]

@[simp] theorem RelPer.res_id {d : Nat} (RR : RelPer d) : RR.res DSub.id = RR := by
  ext k ψ a0 a1 t1 t2; simp only [RelPer.res_rel, DSub.comp_id]

@[simp] theorem RelPer.res_comp {m k d : Nat} (RR : RelPer d) (τ : DSub m k) (σ : DSub k d) :
    (RR.res σ).res τ = RR.res (DSub.comp τ σ) := by
  ext p ρ a0 a1 t1 t2; simp only [RelPer.res_rel, DSub.comp_assoc]

@[simp] theorem RelPer.at_res {m k d : Nat} (RR : RelPer d) (ψ : DSub k d) (a0 a1 : Tm k 0)
    (σ : DSub m k) :
    (RR.at ψ a0 a1).res σ = RR.at (DSub.comp σ ψ) (a0.dsubst σ) (a1.dsubst σ) := by
  ext p τ t1 t2; simp only [CubPer.res_rel, RelPer.at_rel, DSub.comp_assoc, Tm.dsubst_comp]

@[simp] theorem RelPer.res_at {m k d : Nat} (RR : RelPer d) (σ : DSub k d) (τ : DSub m k)
    (a0 a1 : Tm m 0) :
    (RR.res σ).at τ a0 a1 = RR.at (DSub.comp τ σ) a0 a1 := by
  ext p ρ t1 t2; simp only [RelPer.res_rel, RelPer.at_rel, DSub.comp_assoc]

@[simp] theorem CubPer.res_rel_id {k d : Nat} (R : CubPer d) (τ : DSub k d) (t1 t2 : Tm k 0) :
    (R.res τ).rel DSub.id t1 t2 = R.rel τ t1 t2 := by
  simp only [CubPer.res_rel, DSub.id_comp]

/-- Cube-map helper: extend `ψ : DSub k d` by `r : Dim k` at dimension `0`. -/
abbrev dsubExt {k d : Nat} (ψ : DSub k d) (r : Dim k) : DSub k (d + 1) :=
  DSub.comp (DSub.single r) (DSub.lift ψ)

theorem dsubExt_comp {m k d : Nat} (τ : DSub m k) (ψ : DSub k d) (r : Dim k) :
    DSub.comp τ (dsubExt ψ r) = dsubExt (DSub.comp τ ψ) (r.subst τ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [dsubExt, DSub.comp, DSub.single, DSub.lift]
  · simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp,
      DSub.comp_assoc, DSub.single_shift, DSub.id_comp, DSub.comp_id]

theorem dsubExt_shift {k d : Nat} (ψ : DSub k d) (r : Dim k) :
    DSub.comp (dsubExt ψ r) DSub.shift = ψ := by
  rw [dsubExt, ← DSub.comp_assoc, DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]

theorem dsubExt_id {d : Nat} (r : Dim d) : dsubExt DSub.id r = DSub.single r := by
  rw [dsubExt, DSub.lift_id, DSub.comp_id]

theorem dsubExt_comp_lift {m k d : Nat} (τ : DSub m k) (σ : DSub k d) (r : Dim m) :
    DSub.comp (dsubExt τ r) (DSub.lift σ) = dsubExt (DSub.comp τ σ) r := by
  rw [dsubExt, dsubExt, ← DSub.comp_assoc, DSub.lift_comp]

/-! ## 2. Valid Cubical PER Axioms (`PerValid`) -/

/-- A valid cubical PER is symmetric, transitive, closed under cube restriction,
    and closed under coherent head expansion relative to a target pair `(t1', t2')`. -/
structure PerValid (S : Sig) {d : Nat} (R : CubPer d) : Prop where
  sym : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}, R.rel ψ t1 t2 → R.rel ψ t2 t1
  trans : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 t3 : Tm k 0},
    R.rel ψ t1 t2 → R.rel ψ t2 t3 → R.rel ψ t1 t3
  res : ∀ {m k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} (τ : DSub m k),
    R.rel ψ t1 t2 → R.rel (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ)
  coh_exp : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 t1' t2' : Tm k 0},
    R.rel ψ t1' t2' →
    (∀ {m : Nat} (τ : DSub m k), ∃ u1 u2 : Tm m 0,
      Steps S (t1.dsubst τ) u1 ∧ Steps S (t2.dsubst τ) u2 ∧
      R.rel (DSub.comp τ ψ) u1 (t1'.dsubst τ) ∧
      R.rel (DSub.comp τ ψ) u2 (t2'.dsubst τ)) →
    R.rel ψ t1 t2

theorem PerValid.refl_left {S : Sig} {d : Nat} {R : CubPer d} (hR : PerValid S R)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} (h : R.rel ψ t1 t2) : R.rel ψ t1 t1 :=
  hR.trans h (hR.sym h)

theorem PerValid.refl_right {S : Sig} {d : Nat} {R : CubPer d} (hR : PerValid S R)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} (h : R.rel ψ t1 t2) : R.rel ψ t2 t2 :=
  hR.trans (hR.sym h) h

theorem PerValid.res_valid {S : Sig} {k d : Nat} {R : CubPer d} (hR : PerValid S R)
    (σ : DSub k d) : PerValid S (R.res σ) where
  sym h := hR.sym h
  trans h1 h2 := hR.trans h1 h2
  res τ h := by
    simp only [CubPer.res_rel, ← DSub.comp_assoc]
    exact hR.res τ h
  coh_exp h' hexp := by
    refine hR.coh_exp h' (fun τ => ?_)
    obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
    simp only [CubPer.res_rel, ← DSub.comp_assoc] at hr1 hr2
    exact ⟨u1, u2, hs1, hs2, hr1, hr2⟩

theorem PerValid.coh_exp_left {S : Sig} {d : Nat} {R : CubPer d} (hR : PerValid S R)
    {k : Nat} {ψ : DSub k d} {t1 t1' t2 : Tm k 0}
    (h' : R.rel ψ t1' t2)
    (hexp : ∀ {m : Nat} (τ : DSub m k), ∃ u1 : Tm m 0,
      Steps S (t1.dsubst τ) u1 ∧ R.rel (DSub.comp τ ψ) u1 (t1'.dsubst τ)) :
    R.rel ψ t1 t2 :=
  hR.coh_exp h' (fun τ => by
    obtain ⟨u1, hs1, hr1⟩ := hexp τ
    exact ⟨u1, t2.dsubst τ, hs1, .refl, hr1, hR.res τ (hR.refl_right h')⟩)

theorem PerValid.coh_exp_right {S : Sig} {d : Nat} {R : CubPer d} (hR : PerValid S R)
    {k : Nat} {ψ : DSub k d} {t1 t2 t2' : Tm k 0}
    (h' : R.rel ψ t1 t2')
    (hexp : ∀ {m : Nat} (τ : DSub m k), ∃ u2 : Tm m 0,
      Steps S (t2.dsubst τ) u2 ∧ R.rel (DSub.comp τ ψ) u2 (t2'.dsubst τ)) :
    R.rel ψ t1 t2 :=
  hR.sym (hR.coh_exp_left (hR.sym h') hexp)

theorem PerValid.coh_exp_step_left {S : Sig} {d : Nat} {R : CubPer d} (hR : PerValid S R)
    {k : Nat} {ψ : DSub k d} {t1 t1' t2 : Tm k 0}
    (h' : R.rel ψ t1' t2)
    (hstep : ∀ {m : Nat} (τ : DSub m k), Steps S (t1.dsubst τ) (t1'.dsubst τ)) :
    R.rel ψ t1 t2 :=
  hR.coh_exp_left h' (fun τ => ⟨t1'.dsubst τ, hstep τ, hR.res τ (hR.refl_left h')⟩)

theorem PerValid.coh_exp_step_right {S : Sig} {d : Nat} {R : CubPer d} (hR : PerValid S R)
    {k : Nat} {ψ : DSub k d} {t1 t2 t2' : Tm k 0}
    (h' : R.rel ψ t1 t2')
    (hstep : ∀ {m : Nat} (τ : DSub m k), Steps S (t2.dsubst τ) (t2'.dsubst τ)) :
    R.rel ψ t1 t2 :=
  hR.sym (hR.coh_exp_step_left (hR.sym h') hstep)

theorem PerValid.coh_exp_step_both {S : Sig} {d : Nat} {R : CubPer d} (hR : PerValid S R)
    {k : Nat} {ψ : DSub k d} {t1 t2 t1' t2' : Tm k 0}
    (h' : R.rel ψ t1' t2')
    (hs1 : ∀ {m : Nat} (τ : DSub m k), Steps S (t1.dsubst τ) (t1'.dsubst τ))
    (hs2 : ∀ {m : Nat} (τ : DSub m k), Steps S (t2.dsubst τ) (t2'.dsubst τ)) :
    R.rel ψ t1 t2 :=
  hR.coh_exp_step_left (hR.coh_exp_step_right h' hs2) hs1

/-! ## 3. Canonical Cubical PER Constructors for All 10 Type Formers -/

def EmptyPer {d : Nat} : CubPer d where
  rel _ _ _ := False

def UnitPer (S : Sig) {d : Nat} : CubPer d where
  rel {k} _ t1 t2 :=
    ∀ {m : Nat} (τ : DSub m k), Steps S (t1.dsubst τ) .tt ∧ Steps S (t2.dsubst τ) .tt

def BoolPer (S : Sig) {d : Nat} : CubPer d where
  rel {k} _ t1 t2 :=
    (∀ {m : Nat} (τ : DSub m k), Steps S (t1.dsubst τ) .true ∧ Steps S (t2.dsubst τ) .true) ∨
    (∀ {m : Nat} (τ : DSub m k), Steps S (t1.dsubst τ) .false ∧ Steps S (t2.dsubst τ) .false)

/-- Stratified inductive cubical PER for natural number `n`.
    At `n + 1`, the predecessor payloads `v1, v2` are themselves related in `NatPerN S n`
    (hence closed under all further cube restrictions, as required by `com_nat_succ` and `natRec_succ`). -/
def NatPerN (S : Sig) : Nat → {d : Nat} → CubPer d
  | 0, _ => CubPer.mk fun {k} _ t1 t2 =>
      ∀ {m : Nat} (τ : DSub m k), Steps S (t1.dsubst τ) .zero ∧ Steps S (t2.dsubst τ) .zero
  | n + 1, _ => CubPer.mk fun {k} _ t1 t2 =>
      ∀ {m : Nat} (τ : DSub m k), ∃ v1 v2 : Tm m 0,
        Steps S (t1.dsubst τ) (.succ v1) ∧ Steps S (t2.dsubst τ) (.succ v2) ∧
        (NatPerN S n (d := m)).rel DSub.id v1 v2

def NatPer (S : Sig) {d : Nat} : CubPer d where
  rel {_} ψ t1 t2 := ∃ n : Nat, (NatPerN S n).rel ψ t1 t2

def SumPer (S : Sig) {d : Nat} (RA RB : CubPer d) : CubPer d where
  rel {k} ψ t1 t2 :=
    (∃ a1 a2 : Tm k 0, RA.rel ψ a1 a2 ∧
      ∀ {m : Nat} (τ : DSub m k), ∃ v1 v2 : Tm m 0,
        Steps S (t1.dsubst τ) (.inl v1) ∧ Steps S (t2.dsubst τ) (.inl v2) ∧
        RA.rel (DSub.comp τ ψ) v1 (a1.dsubst τ) ∧
        RA.rel (DSub.comp τ ψ) v2 (a2.dsubst τ)) ∨
    (∃ b1 b2 : Tm k 0, RB.rel ψ b1 b2 ∧
      ∀ {m : Nat} (τ : DSub m k), ∃ v1 v2 : Tm m 0,
        Steps S (t1.dsubst τ) (.inr v1) ∧ Steps S (t2.dsubst τ) (.inr v2) ∧
        RB.rel (DSub.comp τ ψ) v1 (b1.dsubst τ) ∧
        RB.rel (DSub.comp τ ψ) v2 (b2.dsubst τ))

/-- Length-stratified inductive cubical PER for `List A` of length `n`. -/
def ListPerN (S : Sig) : Nat → {d : Nat} → CubPer d → CubPer d
  | 0, _, _ => CubPer.mk fun {k} _ t1 t2 =>
      ∀ {m : Nat} (τ : DSub m k), Steps S (t1.dsubst τ) .nil ∧ Steps S (t2.dsubst τ) .nil
  | n + 1, _, RA => CubPer.mk fun {k} ψ t1 t2 =>
      ∃ h1 h2 r1 r2 : Tm k 0,
        RA.rel ψ h1 h2 ∧
        (ListPerN S n RA).rel ψ r1 r2 ∧
        ∀ {m : Nat} (τ : DSub m k), ∃ vh1 vh2 vr1 vr2 : Tm m 0,
          Steps S (t1.dsubst τ) (.cons vh1 vr1) ∧ Steps S (t2.dsubst τ) (.cons vh2 vr2) ∧
          RA.rel (DSub.comp τ ψ) vh1 (h1.dsubst τ) ∧
          RA.rel (DSub.comp τ ψ) vh2 (h2.dsubst τ) ∧
          (ListPerN S n RA).rel (DSub.comp τ ψ) vr1 (r1.dsubst τ) ∧
          (ListPerN S n RA).rel (DSub.comp τ ψ) vr2 (r2.dsubst τ)

def ListPer (S : Sig) {d : Nat} (RA : CubPer d) : CubPer d where
  rel {_} ψ t1 t2 := ∃ n : Nat, (ListPerN S n RA).rel ψ t1 t2

mutual
  /-- Constructive inductive cubical PER for the circle HIT `S¹`.
      Includes canonical `base`, `loop i`, stuck homogeneous compositions `com S1`,
      coherent head expansion across all cube restrictions, symmetry, and transitivity. -/
  inductive S1Rel (S : Sig) : {k : Nat} → Tm k 0 → Tm k 0 → Prop where
    | base {k : Nat} : S1Rel S (k := k) .base .base
    | loop {k : Nat} (i : Fin k) : S1Rel S (.loop (.var i)) (.loop (.var i))
    | com {k : Nat} {r r' : Dim k} {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0} :
        r ≠ r' →
        cofEvalId φ1 = false →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
        (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
          S1Rel S (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s))) →
        S1Rel S a1 a2 →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          S1Rel S ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          S1Rel S ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ)) →
        S1Rel S (.com .s1 r r' φ1 t1 a1) (.com .s1 r r' φ2 t2 a2)
    | coh_exp {k : Nat} {t1 t2 t1' t2' : Tm k 0} :
        S1Rel S t1' t2' →
        (∀ {m : Nat} (τ : DSub m k), S1Exp S (t1.dsubst τ) (t2.dsubst τ) (t1'.dsubst τ) (t2'.dsubst τ)) →
        S1Rel S t1 t2
    | sym {k : Nat} {t1 t2 : Tm k 0} : S1Rel S t1 t2 → S1Rel S t2 t1
    | trans {k : Nat} {t1 t2 t3 : Tm k 0} : S1Rel S t1 t2 → S1Rel S t2 t3 → S1Rel S t1 t3

  inductive S1Exp (S : Sig) : {m : Nat} → Tm m 0 → Tm m 0 → Tm m 0 → Tm m 0 → Prop where
    | mk {m : Nat} {t1 t2 t1' t2' u1 u2 : Tm m 0} :
        Steps S t1 u1 → Steps S t2 u2 → S1Rel S u1 t1' → S1Rel S u2 t2' →
        S1Exp S t1 t2 t1' t2'
end

theorem S1Rel.ind {S : Sig} (P : ∀ {k : Nat}, Tm k 0 → Tm k 0 → Prop)
    (hbase : ∀ {k : Nat}, P (k := k) .base .base)
    (hloop : ∀ {k : Nat} (i : Fin k), P (.loop (.var i)) (.loop (.var i)))
    (hcom : ∀ {k : Nat} {r r' : Dim k} {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0},
      r ≠ r' → cofEvalId φ1 = false →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
        S1Rel S (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) ∧
        P (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s))) →
      S1Rel S a1 a2 → P a1 a2 →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        S1Rel S ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ) ∧
        P ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        S1Rel S ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ) ∧
        P ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ)) →
      P (.com .s1 r r' φ1 t1 a1) (.com .s1 r r' φ2 t2 a2))
    (hcoh : ∀ {k : Nat} {t1 t2 t1' t2' : Tm k 0},
      S1Rel S t1' t2' → P t1' t2' →
      (∀ {m : Nat} (τ : DSub m k), ∃ u1 u2 : Tm m 0,
        Steps S (t1.dsubst τ) u1 ∧ Steps S (t2.dsubst τ) u2 ∧
        S1Rel S u1 (t1'.dsubst τ) ∧ P u1 (t1'.dsubst τ) ∧
        S1Rel S u2 (t2'.dsubst τ) ∧ P u2 (t2'.dsubst τ)) →
      P t1 t2)
    (hsym : ∀ {k : Nat} {t1 t2 : Tm k 0}, S1Rel S t1 t2 → P t1 t2 → P t2 t1)
    (htrans : ∀ {k : Nat} {t1 t2 t3 : Tm k 0}, S1Rel S t1 t2 → S1Rel S t2 t3 → P t1 t2 → P t2 t3 → P t1 t3)
    {k : Nat} {t1 t2 : Tm k 0} (h : S1Rel S t1 t2) : P t1 t2 :=
  S1Rel.rec
    (motive_1 := fun t1 t2 _ => P t1 t2)
    (motive_2 := fun t1 t2 t1' t2' _ => ∃ u1 u2,
      Steps S t1 u1 ∧ Steps S t2 u2 ∧ S1Rel S u1 t1' ∧ P u1 t1' ∧ S1Rel S u2 t2' ∧ P u2 t2')
    hbase hloop
    (fun hne hφ1 hφ ht ha hbd1 hbd2 iht iha ihbd1 ihbd2 =>
      hcom hne hφ1 hφ (fun τ s hτ => ⟨ht τ s hτ, iht τ s hτ⟩) ha iha
        (fun τ hτ => ⟨hbd1 τ hτ, ihbd1 τ hτ⟩) (fun τ hτ => ⟨hbd2 τ hτ, ihbd2 τ hτ⟩))
    (fun h' _ ih' ihexp => hcoh h' ih' ihexp)
    (fun h ih => hsym h ih)
    (fun h1 h2 ih1 ih2 => htrans h1 h2 ih1 ih2)
    (fun hs1 hs2 hu1 hu2 ihu1 ihu2 => ⟨_, _, hs1, hs2, hu1, ihu1, hu2, ihu2⟩)
    h

def S1Per (S : Sig) {d : Nat} : CubPer d where
  rel {_} _ t1 t2 := S1Rel S t1 t2

mutual
  /-- Constructive inductive cubical PER for the parameterized suspension HIT `Susp A`
      over a cubical PER `RA : CubPer d`.
      Includes canonical `north`, `south`, `merid a i`, stuck `fhcom (Susp A) r r' φ t b`,
      coherent head expansion across all cube restrictions, symmetry, and transitivity. -/
  inductive SuspRel (S : Sig) {d : Nat} (RA : CubPer d) :
      {k : Nat} → DSub k d → Tm k 0 → Tm k 0 → Prop where
    | north {k : Nat} {ψ : DSub k d} : SuspRel S RA ψ .north .north
    | south {k : Nat} {ψ : DSub k d} : SuspRel S RA ψ .south .south
    | merid {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0} (i : Fin k) :
        RA.rel ψ a1 a2 →
        SuspRel S RA ψ (.merid a1 (.var i)) (.merid a2 (.var i))
    | fhcom {k : Nat} {ψ : DSub k d} {A1 A2 : Ty k 0} {r r' : Dim k}
        {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0} :
        r ≠ r' →
        cofEvalId φ1 = false →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
        (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
          SuspRel S RA (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s))) →
        SuspRel S RA ψ a1 a2 →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          SuspRel S RA (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          SuspRel S RA (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ)) →
        SuspRel S RA ψ (.fhcom (.susp A1) r r' φ1 t1 a1) (.fhcom (.susp A2) r r' φ2 t2 a2)
    | coh_exp {k : Nat} {ψ : DSub k d} {t1 t2 t1' t2' : Tm k 0} :
        SuspRel S RA ψ t1' t2' →
        (∀ {m : Nat} (τ : DSub m k),
          SuspExp S RA (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ) (t1'.dsubst τ) (t2'.dsubst τ)) →
        SuspRel S RA ψ t1 t2
    | sym {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} :
        SuspRel S RA ψ t1 t2 → SuspRel S RA ψ t2 t1
    | trans {k : Nat} {ψ : DSub k d} {t1 t2 t3 : Tm k 0} :
        SuspRel S RA ψ t1 t2 → SuspRel S RA ψ t2 t3 → SuspRel S RA ψ t1 t3

  inductive SuspExp (S : Sig) {d : Nat} (RA : CubPer d) :
      {m : Nat} → DSub m d → Tm m 0 → Tm m 0 → Tm m 0 → Tm m 0 → Prop where
    | mk {m : Nat} {ρ : DSub m d} {t1 t2 t1' t2' u1 u2 : Tm m 0} :
        Steps S t1 u1 → Steps S t2 u2 →
        SuspRel S RA ρ u1 t1' → SuspRel S RA ρ u2 t2' →
        SuspExp S RA ρ t1 t2 t1' t2'
end

theorem SuspRel.ind {S : Sig} {d : Nat} {RA : CubPer d}
    (P : ∀ {k : Nat}, DSub k d → Tm k 0 → Tm k 0 → Prop)
    (hnorth : ∀ {k : Nat} {ψ : DSub k d}, P ψ .north .north)
    (hsouth : ∀ {k : Nat} {ψ : DSub k d}, P ψ .south .south)
    (hmerid : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0} (i : Fin k),
      RA.rel ψ a1 a2 → P ψ (.merid a1 (.var i)) (.merid a2 (.var i)))
    (hfhcom : ∀ {k : Nat} {ψ : DSub k d} {A1 A2 : Ty k 0} {r r' : Dim k}
      {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0},
      r ≠ r' → cofEvalId φ1 = false →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
        SuspRel S RA (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) ∧
        P (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s))) →
      SuspRel S RA ψ a1 a2 → P ψ a1 a2 →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        SuspRel S RA (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ) ∧
        P (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        SuspRel S RA (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ) ∧
        P (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ)) →
      P ψ (.fhcom (.susp A1) r r' φ1 t1 a1) (.fhcom (.susp A2) r r' φ2 t2 a2))
    (hcoh : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 t1' t2' : Tm k 0},
      SuspRel S RA ψ t1' t2' → P ψ t1' t2' →
      (∀ {m : Nat} (τ : DSub m k), ∃ u1 u2 : Tm m 0,
        Steps S (t1.dsubst τ) u1 ∧ Steps S (t2.dsubst τ) u2 ∧
        SuspRel S RA (DSub.comp τ ψ) u1 (t1'.dsubst τ) ∧ P (DSub.comp τ ψ) u1 (t1'.dsubst τ) ∧
        SuspRel S RA (DSub.comp τ ψ) u2 (t2'.dsubst τ) ∧ P (DSub.comp τ ψ) u2 (t2'.dsubst τ)) →
      P ψ t1 t2)
    (hsym : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}, SuspRel S RA ψ t1 t2 → P ψ t1 t2 → P ψ t2 t1)
    (htrans : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 t3 : Tm k 0},
      SuspRel S RA ψ t1 t2 → SuspRel S RA ψ t2 t3 → P ψ t1 t2 → P ψ t2 t3 → P ψ t1 t3)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} (h : SuspRel S RA ψ t1 t2) : P ψ t1 t2 :=
  SuspRel.rec
    (motive_1 := fun ψ t1 t2 _ => P ψ t1 t2)
    (motive_2 := fun ρ t1 t2 t1' t2' _ => ∃ u1 u2,
      Steps S t1 u1 ∧ Steps S t2 u2 ∧
      SuspRel S RA ρ u1 t1' ∧ P ρ u1 t1' ∧ SuspRel S RA ρ u2 t2' ∧ P ρ u2 t2')
    hnorth hsouth hmerid
    (fun hne hφ1 hφ ht ha hbd1 hbd2 iht iha ihbd1 ihbd2 =>
      hfhcom hne hφ1 hφ (fun τ s hτ => ⟨ht τ s hτ, iht τ s hτ⟩) ha iha
        (fun τ hτ => ⟨hbd1 τ hτ, ihbd1 τ hτ⟩) (fun τ hτ => ⟨hbd2 τ hτ, ihbd2 τ hτ⟩))
    (fun h' _ ih' ihexp => hcoh h' ih' ihexp)
    (fun h ih => hsym h ih)
    (fun h1 h2 ih1 ih2 => htrans h1 h2 ih1 ih2)
    (fun hs1 hs2 hu1 hu2 ihu1 ihu2 => ⟨_, _, hs1, hs2, hu1, ihu1, hu2, ihu2⟩)
    h

def SuspPer (S : Sig) {d : Nat} (RA : CubPer d) : CubPer d where
  rel {_} ψ t1 t2 := SuspRel S RA ψ t1 t2

mutual
  /-- Constructive inductive cubical PER for the propositional truncation HIT `Trunc A`
      over a cubical PER `RA : CubPer d`.
      Includes canonical `inTrunc a`, `squash x y i`, stuck `fhcom (Trunc A) r r' φ t b`,
      coherent head expansion across all cube restrictions, symmetry, and transitivity. -/
  inductive TruncRel (S : Sig) {d : Nat} (RA : CubPer d) :
      {k : Nat} → DSub k d → Tm k 0 → Tm k 0 → Prop where
    | inTrunc {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0} :
        RA.rel ψ a1 a2 →
        TruncRel S RA ψ (.inTrunc a1) (.inTrunc a2)
    | squash {k : Nat} {ψ : DSub k d} {x1 x2 y1 y2 : Tm k 0} (i : Fin k) :
        TruncRel S RA ψ x1 x2 →
        TruncRel S RA ψ y1 y2 →
        TruncRel S RA ψ (.squash x1 y1 (.var i)) (.squash x2 y2 (.var i))
    | fhcom {k : Nat} {ψ : DSub k d} {A1 A2 : Ty k 0} {r r' : Dim k}
        {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0} :
        r ≠ r' →
        cofEvalId φ1 = false →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
        (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
          TruncRel S RA (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s))) →
        TruncRel S RA ψ a1 a2 →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          TruncRel S RA (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          TruncRel S RA (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ)) →
        TruncRel S RA ψ (.fhcom (.trunc A1) r r' φ1 t1 a1) (.fhcom (.trunc A2) r r' φ2 t2 a2)
    | coh_exp {k : Nat} {ψ : DSub k d} {t1 t2 t1' t2' : Tm k 0} :
        TruncRel S RA ψ t1' t2' →
        (∀ {m : Nat} (τ : DSub m k),
          TruncExp S RA (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ) (t1'.dsubst τ) (t2'.dsubst τ)) →
        TruncRel S RA ψ t1 t2
    | sym {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} :
        TruncRel S RA ψ t1 t2 → TruncRel S RA ψ t2 t1
    | trans {k : Nat} {ψ : DSub k d} {t1 t2 t3 : Tm k 0} :
        TruncRel S RA ψ t1 t2 → TruncRel S RA ψ t2 t3 → TruncRel S RA ψ t1 t3

  inductive TruncExp (S : Sig) {d : Nat} (RA : CubPer d) :
      {m : Nat} → DSub m d → Tm m 0 → Tm m 0 → Tm m 0 → Tm m 0 → Prop where
    | mk {m : Nat} {ρ : DSub m d} {t1 t2 t1' t2' u1 u2 : Tm m 0} :
        Steps S t1 u1 → Steps S t2 u2 →
        TruncRel S RA ρ u1 t1' → TruncRel S RA ρ u2 t2' →
        TruncExp S RA ρ t1 t2 t1' t2'
end

theorem TruncRel.ind {S : Sig} {d : Nat} {RA : CubPer d}
    (P : ∀ {k : Nat}, DSub k d → Tm k 0 → Tm k 0 → Prop)
    (hin : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0},
      RA.rel ψ a1 a2 → P ψ (.inTrunc a1) (.inTrunc a2))
    (hsquash : ∀ {k : Nat} {ψ : DSub k d} {x1 x2 y1 y2 : Tm k 0} (i : Fin k),
      TruncRel S RA ψ x1 x2 → P ψ x1 x2 →
      TruncRel S RA ψ y1 y2 → P ψ y1 y2 →
      P ψ (.squash x1 y1 (.var i)) (.squash x2 y2 (.var i)))
    (hfhcom : ∀ {k : Nat} {ψ : DSub k d} {A1 A2 : Ty k 0} {r r' : Dim k}
      {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0},
      r ≠ r' → cofEvalId φ1 = false →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
        TruncRel S RA (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) ∧
        P (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s))) →
      TruncRel S RA ψ a1 a2 → P ψ a1 a2 →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        TruncRel S RA (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ) ∧
        P (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        TruncRel S RA (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ) ∧
        P (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ)) →
      P ψ (.fhcom (.trunc A1) r r' φ1 t1 a1) (.fhcom (.trunc A2) r r' φ2 t2 a2))
    (hcoh : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 t1' t2' : Tm k 0},
      TruncRel S RA ψ t1' t2' → P ψ t1' t2' →
      (∀ {m : Nat} (τ : DSub m k), ∃ u1 u2 : Tm m 0,
        Steps S (t1.dsubst τ) u1 ∧ Steps S (t2.dsubst τ) u2 ∧
        TruncRel S RA (DSub.comp τ ψ) u1 (t1'.dsubst τ) ∧ P (DSub.comp τ ψ) u1 (t1'.dsubst τ) ∧
        TruncRel S RA (DSub.comp τ ψ) u2 (t2'.dsubst τ) ∧ P (DSub.comp τ ψ) u2 (t2'.dsubst τ)) →
      P ψ t1 t2)
    (hsym : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}, TruncRel S RA ψ t1 t2 → P ψ t1 t2 → P ψ t2 t1)
    (htrans : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 t3 : Tm k 0},
      TruncRel S RA ψ t1 t2 → TruncRel S RA ψ t2 t3 → P ψ t1 t2 → P ψ t2 t3 → P ψ t1 t3)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} (h : TruncRel S RA ψ t1 t2) : P ψ t1 t2 :=
  TruncRel.rec
    (motive_1 := fun ψ t1 t2 _ => P ψ t1 t2)
    (motive_2 := fun ρ t1 t2 t1' t2' _ => ∃ u1 u2,
      Steps S t1 u1 ∧ Steps S t2 u2 ∧
      TruncRel S RA ρ u1 t1' ∧ P ρ u1 t1' ∧ TruncRel S RA ρ u2 t2' ∧ P ρ u2 t2')
    hin
    (fun i hx hy ihx ihy => hsquash i hx ihx hy ihy)
    (fun hne hφ1 hφ ht ha hbd1 hbd2 iht iha ihbd1 ihbd2 =>
      hfhcom hne hφ1 hφ (fun τ s hτ => ⟨ht τ s hτ, iht τ s hτ⟩) ha iha
        (fun τ hτ => ⟨hbd1 τ hτ, ihbd1 τ hτ⟩) (fun τ hτ => ⟨hbd2 τ hτ, ihbd2 τ hτ⟩))
    (fun h' _ ih' ihexp => hcoh h' ih' ihexp)
    (fun h ih => hsym h ih)
    (fun h1 h2 ih1 ih2 => htrans h1 h2 ih1 ih2)
    (fun hs1 hs2 hu1 hu2 ihu1 ihu2 => ⟨_, _, hs1, hs2, hu1, ihu1, hu2, ihu2⟩)
    h

def TruncPer (S : Sig) {d : Nat} (RA : CubPer d) : CubPer d where
  rel {_} ψ t1 t2 := TruncRel S RA ψ t1 t2

def PiPer {d : Nat} (RA : CubPer d) (RB : FamPer d) : CubPer d where
  rel {k} ψ f1 f2 :=
    ∀ {m : Nat} (τ : DSub m k) (a1 a2 : Tm m 0),
      RA.rel (DSub.comp τ ψ) a1 a2 →
      RB.rel (DSub.comp τ ψ) a1 (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2)

def SigmaPer {d : Nat} (RA : CubPer d) (RB : FamPer d) : CubPer d where
  rel {_} ψ p1 p2 :=
    RA.rel ψ (.fst p1) (.fst p2) ∧
    RB.rel ψ (.fst p1) (.snd p1) (.snd p2)

def PathPPer {d : Nat} (RA : CubPer (d + 1)) (a0 a1 : Tm d 0) : CubPer d where
  rel {k} ψ p1 p2 :=
    (∀ {m : Nat} (τ : DSub m k) (r : Dim m),
      RA.rel (dsubExt (DSub.comp τ ψ) r) (.papp (p1.dsubst τ) r) (.papp (p2.dsubst τ) r)) ∧
    RA.rel (dsubExt ψ .zero) (.papp p1 .zero) (a0.dsubst ψ) ∧
    RA.rel (dsubExt ψ .one) (.papp p1 .one) (a1.dsubst ψ)

mutual
  /-- Constructive inductive cubical PER for Swan's Identity Type `Id A a0 a1`
      over a cubical PER `RA : CubPer d` with endpoints `a0, a1 : Tm d 0`.
      Includes canonical `idIn φ p` (carrying equivalent constancy cofibrations,
      underlying `PathP` relation, and constancy of `p` under `φ`),
      stuck `fhcom (Id A0 x0 x1) r r' φ t b` (carrying right-endpoint coherence
      `x1 ~ a1` for `idRec`), coherent head expansion across all cube restrictions,
      symmetry, and transitivity. -/
  inductive IdRel (S : Sig) {d : Nat} (RA : CubPer d) (a0 a1 : Tm d 0) :
      {k : Nat} → DSub k d → Tm k 0 → Tm k 0 → Prop where
    | idIn {k : Nat} {ψ : DSub k d} {φ1 φ2 : Cof k} {p1 p2 : Tm k 0} :
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
        (PathPPer RA.dshift a0 a1).rel ψ p1 p2 →
        (∀ {m : Nat} (τ : DSub m k) (r : Dim m), CofSat τ φ1 →
          RA.rel (DSub.comp τ ψ) (.papp (p1.dsubst τ) r) (a0.dsubst (DSub.comp τ ψ))) →
        IdRel S RA a0 a1 ψ (.idIn φ1 p1) (.idIn φ2 p2)
    | fhcom {k : Nat} {ψ : DSub k d} {A1 A2 : Ty k 0} {x01 x11 x02 x12 : Tm k 0}
        {r r' : Dim k} {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0} :
        r ≠ r' →
        cofEvalId φ1 = false →
        RA.rel ψ x11 (a1.dsubst ψ) →
        RA.rel ψ x12 (a1.dsubst ψ) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
        (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
          IdRel S RA a0 a1 (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s))) →
        IdRel S RA a0 a1 ψ b1 b2 →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          IdRel S RA a0 a1 (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          IdRel S RA a0 a1 (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (b2.dsubst τ)) →
        IdRel S RA a0 a1 ψ (.fhcom (.id A1 x01 x11) r r' φ1 t1 b1)
          (.fhcom (.id A2 x02 x12) r r' φ2 t2 b2)
    | coh_exp {k : Nat} {ψ : DSub k d} {t1 t2 t1' t2' : Tm k 0} :
        IdRel S RA a0 a1 ψ t1' t2' →
        (∀ {m : Nat} (τ : DSub m k),
          IdExp S RA a0 a1 (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ) (t1'.dsubst τ) (t2'.dsubst τ)) →
        IdRel S RA a0 a1 ψ t1 t2
    | sym {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} :
        IdRel S RA a0 a1 ψ t1 t2 → IdRel S RA a0 a1 ψ t2 t1
    | trans {k : Nat} {ψ : DSub k d} {t1 t2 t3 : Tm k 0} :
        IdRel S RA a0 a1 ψ t1 t2 → IdRel S RA a0 a1 ψ t2 t3 → IdRel S RA a0 a1 ψ t1 t3

  inductive IdExp (S : Sig) {d : Nat} (RA : CubPer d) (a0 a1 : Tm d 0) :
      {m : Nat} → DSub m d → Tm m 0 → Tm m 0 → Tm m 0 → Tm m 0 → Prop where
    | mk {m : Nat} {ρ : DSub m d} {t1 t2 t1' t2' u1 u2 : Tm m 0} :
        Steps S t1 u1 → Steps S t2 u2 →
        IdRel S RA a0 a1 ρ u1 t1' → IdRel S RA a0 a1 ρ u2 t2' →
        IdExp S RA a0 a1 ρ t1 t2 t1' t2'
end

theorem IdRel.ind {S : Sig} {d : Nat} {RA : CubPer d} {a0 a1 : Tm d 0}
    (P : ∀ {k : Nat}, DSub k d → Tm k 0 → Tm k 0 → Prop)
    (hidIn : ∀ {k : Nat} {ψ : DSub k d} {φ1 φ2 : Cof k} {p1 p2 : Tm k 0},
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
      (PathPPer RA.dshift a0 a1).rel ψ p1 p2 →
      (∀ {m : Nat} (τ : DSub m k) (r : Dim m), CofSat τ φ1 →
        RA.rel (DSub.comp τ ψ) (.papp (p1.dsubst τ) r) (a0.dsubst (DSub.comp τ ψ))) →
      P ψ (.idIn φ1 p1) (.idIn φ2 p2))
    (hfhcom : ∀ {k : Nat} {ψ : DSub k d} {A1 A2 : Ty k 0} {x01 x11 x02 x12 : Tm k 0}
      {r r' : Dim k} {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0},
      r ≠ r' → cofEvalId φ1 = false →
      RA.rel ψ x11 (a1.dsubst ψ) → RA.rel ψ x12 (a1.dsubst ψ) →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
        IdRel S RA a0 a1 (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) ∧
        P (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s))) →
      IdRel S RA a0 a1 ψ b1 b2 → P ψ b1 b2 →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        IdRel S RA a0 a1 (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ) ∧
        P (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        IdRel S RA a0 a1 (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (b2.dsubst τ) ∧
        P (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (b2.dsubst τ)) →
      P ψ (.fhcom (.id A1 x01 x11) r r' φ1 t1 b1) (.fhcom (.id A2 x02 x12) r r' φ2 t2 b2))
    (hcoh : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 t1' t2' : Tm k 0},
      IdRel S RA a0 a1 ψ t1' t2' → P ψ t1' t2' →
      (∀ {m : Nat} (τ : DSub m k), ∃ u1 u2 : Tm m 0,
        Steps S (t1.dsubst τ) u1 ∧ Steps S (t2.dsubst τ) u2 ∧
        IdRel S RA a0 a1 (DSub.comp τ ψ) u1 (t1'.dsubst τ) ∧ P (DSub.comp τ ψ) u1 (t1'.dsubst τ) ∧
        IdRel S RA a0 a1 (DSub.comp τ ψ) u2 (t2'.dsubst τ) ∧ P (DSub.comp τ ψ) u2 (t2'.dsubst τ)) →
      P ψ t1 t2)
    (hsym : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0},
      IdRel S RA a0 a1 ψ t1 t2 → P ψ t1 t2 → P ψ t2 t1)
    (htrans : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 t3 : Tm k 0},
      IdRel S RA a0 a1 ψ t1 t2 → IdRel S RA a0 a1 ψ t2 t3 →
      P ψ t1 t2 → P ψ t2 t3 → P ψ t1 t3)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} (h : IdRel S RA a0 a1 ψ t1 t2) : P ψ t1 t2 :=
  IdRel.rec
    (motive_1 := fun ψ t1 t2 _ => P ψ t1 t2)
    (motive_2 := fun ρ t1 t2 t1' t2' _ => ∃ u1 u2,
      Steps S t1 u1 ∧ Steps S t2 u2 ∧
      IdRel S RA a0 a1 ρ u1 t1' ∧ P ρ u1 t1' ∧ IdRel S RA a0 a1 ρ u2 t2' ∧ P ρ u2 t2')
    hidIn
    (fun hne hφ1 hx11 hx12 hφ ht hb hbd1 hbd2 iht ihb ihbd1 ihbd2 =>
      hfhcom hne hφ1 hx11 hx12 hφ (fun τ s hτ => ⟨ht τ s hτ, iht τ s hτ⟩) hb ihb
        (fun τ hτ => ⟨hbd1 τ hτ, ihbd1 τ hτ⟩) (fun τ hτ => ⟨hbd2 τ hτ, ihbd2 τ hτ⟩))
    (fun h' _ ih' ihexp => hcoh h' ih' ihexp)
    (fun h ih => hsym h ih)
    (fun h1 h2 ih1 ih2 => htrans h1 h2 ih1 ih2)
    (fun hs1 hs2 hu1 hu2 ihu1 ihu2 => ⟨_, _, hs1, hs2, hu1, ihu1, hu2, ihu2⟩)
    h

def IdPer (S : Sig) {d : Nat} (RA : CubPer d) (a0 a1 : Tm d 0) : CubPer d where
  rel {_} ψ t1 t2 := IdRel S RA a0 a1 ψ t1 t2

mutual
  /-- Constructive inductive cubical PER for set quotients `Quot A R` over a cubical PER `RA`
      and a binary relation family `RR : RelPer d`.
      Includes canonical `quotIn a`, `quotEq a0 a1 rel i`, `quotTrunc x y p q i j`,
      stuck `fhcom (Quot A R) r r' φ t b`, coherent head expansion, symmetry, and transitivity. -/
  inductive QuotRel (S : Sig) {d : Nat} (RA : CubPer d) (RR : RelPer d) :
      {k : Nat} → DSub k d → Tm k 0 → Tm k 0 → Prop where
    | quotIn {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0} :
        RA.rel ψ a1 a2 →
        QuotRel S RA RR ψ (.quotIn a1) (.quotIn a2)
    | quotEq {k : Nat} {ψ : DSub k d} {a01 a02 a11 a12 rel1 rel2 : Tm k 0} (i : Fin k) :
        RA.rel ψ a01 a02 →
        RA.rel ψ a11 a12 →
        RR.rel ψ a01 a11 rel1 rel2 →
        QuotRel S RA RR ψ (.quotEq a01 a11 rel1 (.var i)) (.quotEq a02 a12 rel2 (.var i))
    | quotTrunc {k : Nat} {ψ : DSub k d} {x1 x2 y1 y2 p1 p2 q1 q2 : Tm k 0} (i j : Fin k) :
        QuotRel S RA RR ψ x1 x2 →
        QuotRel S RA RR ψ y1 y2 →
        (∀ {m : Nat} (τ : DSub m k) (s : Dim m),
          QuotRel S RA RR (DSub.comp τ ψ) (.papp (p1.dsubst τ) s) (.papp (p2.dsubst τ) s)) →
        (∀ {m : Nat} (τ : DSub m k),
          QuotRel S RA RR (DSub.comp τ ψ) (.papp (p1.dsubst τ) .zero) (x1.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k),
          QuotRel S RA RR (DSub.comp τ ψ) (.papp (p1.dsubst τ) .one) (y1.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k),
          QuotRel S RA RR (DSub.comp τ ψ) (.papp (p2.dsubst τ) .zero) (x2.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k),
          QuotRel S RA RR (DSub.comp τ ψ) (.papp (p2.dsubst τ) .one) (y2.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k) (s : Dim m),
          QuotRel S RA RR (DSub.comp τ ψ) (.papp (q1.dsubst τ) s) (.papp (q2.dsubst τ) s)) →
        (∀ {m : Nat} (τ : DSub m k),
          QuotRel S RA RR (DSub.comp τ ψ) (.papp (q1.dsubst τ) .zero) (x1.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k),
          QuotRel S RA RR (DSub.comp τ ψ) (.papp (q1.dsubst τ) .one) (y1.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k),
          QuotRel S RA RR (DSub.comp τ ψ) (.papp (q2.dsubst τ) .zero) (x2.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k),
          QuotRel S RA RR (DSub.comp τ ψ) (.papp (q2.dsubst τ) .one) (y2.dsubst τ)) →
        QuotRel S RA RR ψ (.quotTrunc x1 y1 p1 q1 (.var i) (.var j))
          (.quotTrunc x2 y2 p2 q2 (.var i) (.var j))
    | fhcom {k : Nat} {ψ : DSub k d} {A1 A2 : Ty k 0} {R1 R2 : Ty k 2} {r r' : Dim k}
        {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0} :
        r ≠ r' →
        cofEvalId φ1 = false →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
        (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
          QuotRel S RA RR (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s))) →
        QuotRel S RA RR ψ a1 a2 →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          QuotRel S RA RR (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          QuotRel S RA RR (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ)) →
        QuotRel S RA RR ψ (.fhcom (.quot A1 R1) r r' φ1 t1 a1) (.fhcom (.quot A2 R2) r r' φ2 t2 a2)
    | coh_exp {k : Nat} {ψ : DSub k d} {t1 t2 t1' t2' : Tm k 0} :
        QuotRel S RA RR ψ t1' t2' →
        (∀ {m : Nat} (τ : DSub m k),
          QuotExp S RA RR (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ) (t1'.dsubst τ) (t2'.dsubst τ)) →
        QuotRel S RA RR ψ t1 t2
    | sym {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} :
        QuotRel S RA RR ψ t1 t2 → QuotRel S RA RR ψ t2 t1
    | trans {k : Nat} {ψ : DSub k d} {t1 t2 t3 : Tm k 0} :
        QuotRel S RA RR ψ t1 t2 → QuotRel S RA RR ψ t2 t3 → QuotRel S RA RR ψ t1 t3

  inductive QuotExp (S : Sig) {d : Nat} (RA : CubPer d) (RR : RelPer d) :
      {m : Nat} → DSub m d → Tm m 0 → Tm m 0 → Tm m 0 → Tm m 0 → Prop where
    | mk {m : Nat} {ρ : DSub m d} {t1 t2 t1' t2' u1 u2 : Tm m 0} :
        Steps S t1 u1 → Steps S t2 u2 →
        QuotRel S RA RR ρ u1 t1' → QuotRel S RA RR ρ u2 t2' →
        QuotExp S RA RR ρ t1 t2 t1' t2'
end

theorem QuotRel.ind {S : Sig} {d : Nat} {RA : CubPer d} {RR : RelPer d}
    (P : ∀ {k : Nat}, DSub k d → Tm k 0 → Tm k 0 → Prop)
    (hin : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0},
      RA.rel ψ a1 a2 → P ψ (.quotIn a1) (.quotIn a2))
    (heq : ∀ {k : Nat} {ψ : DSub k d} {a01 a02 a11 a12 rel1 rel2 : Tm k 0} (i : Fin k),
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 → RR.rel ψ a01 a11 rel1 rel2 →
      P ψ (.quotEq a01 a11 rel1 (.var i)) (.quotEq a02 a12 rel2 (.var i)))
    (htrunc : ∀ {k : Nat} {ψ : DSub k d} {x1 x2 y1 y2 p1 p2 q1 q2 : Tm k 0} (i j : Fin k),
      QuotRel S RA RR ψ x1 x2 → P ψ x1 x2 →
      QuotRel S RA RR ψ y1 y2 → P ψ y1 y2 →
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (p1.dsubst τ) s) (.papp (p2.dsubst τ) s) ∧
        P (DSub.comp τ ψ) (.papp (p1.dsubst τ) s) (.papp (p2.dsubst τ) s)) →
      (∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (p1.dsubst τ) .zero) (x1.dsubst τ) ∧
        P (DSub.comp τ ψ) (.papp (p1.dsubst τ) .zero) (x1.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (p1.dsubst τ) .one) (y1.dsubst τ) ∧
        P (DSub.comp τ ψ) (.papp (p1.dsubst τ) .one) (y1.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (p2.dsubst τ) .zero) (x2.dsubst τ) ∧
        P (DSub.comp τ ψ) (.papp (p2.dsubst τ) .zero) (x2.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (p2.dsubst τ) .one) (y2.dsubst τ) ∧
        P (DSub.comp τ ψ) (.papp (p2.dsubst τ) .one) (y2.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (q1.dsubst τ) s) (.papp (q2.dsubst τ) s) ∧
        P (DSub.comp τ ψ) (.papp (q1.dsubst τ) s) (.papp (q2.dsubst τ) s)) →
      (∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (q1.dsubst τ) .zero) (x1.dsubst τ) ∧
        P (DSub.comp τ ψ) (.papp (q1.dsubst τ) .zero) (x1.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (q1.dsubst τ) .one) (y1.dsubst τ) ∧
        P (DSub.comp τ ψ) (.papp (q1.dsubst τ) .one) (y1.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (q2.dsubst τ) .zero) (x2.dsubst τ) ∧
        P (DSub.comp τ ψ) (.papp (q2.dsubst τ) .zero) (x2.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k),
        QuotRel S RA RR (DSub.comp τ ψ) (.papp (q2.dsubst τ) .one) (y2.dsubst τ) ∧
        P (DSub.comp τ ψ) (.papp (q2.dsubst τ) .one) (y2.dsubst τ)) →
      P ψ (.quotTrunc x1 y1 p1 q1 (.var i) (.var j)) (.quotTrunc x2 y2 p2 q2 (.var i) (.var j)))
    (hfhcom : ∀ {k : Nat} {ψ : DSub k d} {A1 A2 : Ty k 0} {R1 R2 : Ty k 2} {r r' : Dim k}
      {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0},
      r ≠ r' → cofEvalId φ1 = false →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
        QuotRel S RA RR (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) ∧
        P (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s))) →
      QuotRel S RA RR ψ a1 a2 → P ψ a1 a2 →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        QuotRel S RA RR (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ) ∧
        P (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        QuotRel S RA RR (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ) ∧
        P (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ)) →
      P ψ (.fhcom (.quot A1 R1) r r' φ1 t1 a1) (.fhcom (.quot A2 R2) r r' φ2 t2 a2))
    (hcoh : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 t1' t2' : Tm k 0},
      QuotRel S RA RR ψ t1' t2' → P ψ t1' t2' →
      (∀ {m : Nat} (τ : DSub m k), ∃ u1 u2 : Tm m 0,
        Steps S (t1.dsubst τ) u1 ∧ Steps S (t2.dsubst τ) u2 ∧
        QuotRel S RA RR (DSub.comp τ ψ) u1 (t1'.dsubst τ) ∧ P (DSub.comp τ ψ) u1 (t1'.dsubst τ) ∧
        QuotRel S RA RR (DSub.comp τ ψ) u2 (t2'.dsubst τ) ∧ P (DSub.comp τ ψ) u2 (t2'.dsubst τ)) →
      P ψ t1 t2)
    (hsym : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0},
      QuotRel S RA RR ψ t1 t2 → P ψ t1 t2 → P ψ t2 t1)
    (htrans : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 t3 : Tm k 0},
      QuotRel S RA RR ψ t1 t2 → QuotRel S RA RR ψ t2 t3 →
      P ψ t1 t2 → P ψ t2 t3 → P ψ t1 t3)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} (h : QuotRel S RA RR ψ t1 t2) : P ψ t1 t2 :=
  QuotRel.rec
    (motive_1 := fun ψ t1 t2 _ => P ψ t1 t2)
    (motive_2 := fun ρ t1 t2 t1' t2' _ => ∃ u1 u2,
      Steps S t1 u1 ∧ Steps S t2 u2 ∧
      QuotRel S RA RR ρ u1 t1' ∧ P ρ u1 t1' ∧ QuotRel S RA RR ρ u2 t2' ∧ P ρ u2 t2')
    hin
    heq
    (fun i j hx hy hp hp10 hp11 hp20 hp21 hq hq10 hq11 hq20 hq21
        ihx ihy ihp ihp10 ihp11 ihp20 ihp21 ihq ihq10 ihq11 ihq20 ihq21 =>
      htrunc i j hx ihx hy ihy
        (fun τ s => ⟨hp τ s, ihp τ s⟩) (fun τ => ⟨hp10 τ, ihp10 τ⟩) (fun τ => ⟨hp11 τ, ihp11 τ⟩)
        (fun τ => ⟨hp20 τ, ihp20 τ⟩) (fun τ => ⟨hp21 τ, ihp21 τ⟩)
        (fun τ s => ⟨hq τ s, ihq τ s⟩) (fun τ => ⟨hq10 τ, ihq10 τ⟩) (fun τ => ⟨hq11 τ, ihq11 τ⟩)
        (fun τ => ⟨hq20 τ, ihq20 τ⟩) (fun τ => ⟨hq21 τ, ihq21 τ⟩))
    (fun hne hφ1 hφ ht ha hbd1 hbd2 iht iha ihbd1 ihbd2 =>
      hfhcom hne hφ1 hφ (fun τ s hτ => ⟨ht τ s hτ, iht τ s hτ⟩) ha iha
        (fun τ hτ => ⟨hbd1 τ hτ, ihbd1 τ hτ⟩) (fun τ hτ => ⟨hbd2 τ hτ, ihbd2 τ hτ⟩))
    (fun h' _ ih' ihexp => hcoh h' ih' ihexp)
    (fun h ih => hsym h ih)
    (fun h1 h2 ih1 ih2 => htrans h1 h2 ih1 ih2)
    (fun hs1 hs2 hu1 hu2 ihu1 ihu2 => ⟨_, _, hs1, hs2, hu1, ihu1, hu2, ihu2⟩)
    h

def QuotPer (S : Sig) {d : Nat} (RA : CubPer d) (RR : RelPer d) : CubPer d where
  rel {_} ψ t1 t2 := QuotRel S RA RR ψ t1 t2

abbrev ArrowPer {d : Nat} (RA RB : CubPer d) : CubPer d :=
  PiPer RA ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩

mutual
  /-- Constructive inductive cubical PER for the homotopy pushout HIT `Pushout A B C f g`
      over cubical PERs `RA, RB, RC : CubPer d` and span maps `f, g : Tm d 0`.
      Includes canonical `inlP a`, `inrP b`, `glueP f0 g0 c i` (with `f0 ~ f`, `g0 ~ g`),
      stuck `fhcom (Pushout A B C f g) r r' φ t b`, coherent head expansion across all
      cube restrictions, symmetry, and transitivity. -/
  inductive PushoutRel (S : Sig) {d : Nat} (RA RB RC : CubPer d) (f g : Tm d 0) :
      {k : Nat} → DSub k d → Tm k 0 → Tm k 0 → Prop where
    | inlP {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0} :
        RA.rel ψ a1 a2 →
        PushoutRel S RA RB RC f g ψ (.inlP a1) (.inlP a2)
    | inrP {k : Nat} {ψ : DSub k d} {b1 b2 : Tm k 0} :
        RB.rel ψ b1 b2 →
        PushoutRel S RA RB RC f g ψ (.inrP b1) (.inrP b2)
    | glueP {k : Nat} {ψ : DSub k d} {f1 f2 g1 g2 c1 c2 : Tm k 0} (i : Fin k) :
        (ArrowPer RC RA).rel ψ f1 (f.dsubst ψ) →
        (ArrowPer RC RA).rel ψ f2 (f.dsubst ψ) →
        (ArrowPer RC RB).rel ψ g1 (g.dsubst ψ) →
        (ArrowPer RC RB).rel ψ g2 (g.dsubst ψ) →
        RC.rel ψ c1 c2 →
        PushoutRel S RA RB RC f g ψ (.glueP f1 g1 c1 (.var i)) (.glueP f2 g2 c2 (.var i))
    | fhcom {k : Nat} {ψ : DSub k d} {A1 A2 B1 B2 C1 C2 : Ty k 0}
        {f1 f2 g1 g2 : Tm k 0} {r r' : Dim k}
        {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0} :
        r ≠ r' →
        cofEvalId φ1 = false →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
        (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
          PushoutRel S RA RB RC f g (DSub.comp τ ψ)
            (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s))) →
        PushoutRel S RA RB RC f g ψ a1 a2 →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          PushoutRel S RA RB RC f g (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          PushoutRel S RA RB RC f g (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ)) →
        PushoutRel S RA RB RC f g ψ
          (.fhcom (.pushout A1 B1 C1 f1 g1) r r' φ1 t1 a1)
          (.fhcom (.pushout A2 B2 C2 f2 g2) r r' φ2 t2 a2)
    | coh_exp {k : Nat} {ψ : DSub k d} {t1 t2 t1' t2' : Tm k 0} :
        PushoutRel S RA RB RC f g ψ t1' t2' →
        (∀ {m : Nat} (τ : DSub m k),
          PushoutExp S RA RB RC f g (DSub.comp τ ψ)
            (t1.dsubst τ) (t2.dsubst τ) (t1'.dsubst τ) (t2'.dsubst τ)) →
        PushoutRel S RA RB RC f g ψ t1 t2
    | sym {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} :
        PushoutRel S RA RB RC f g ψ t1 t2 → PushoutRel S RA RB RC f g ψ t2 t1
    | trans {k : Nat} {ψ : DSub k d} {t1 t2 t3 : Tm k 0} :
        PushoutRel S RA RB RC f g ψ t1 t2 →
        PushoutRel S RA RB RC f g ψ t2 t3 →
        PushoutRel S RA RB RC f g ψ t1 t3

  inductive PushoutExp (S : Sig) {d : Nat} (RA RB RC : CubPer d) (f g : Tm d 0) :
      {m : Nat} → DSub m d → Tm m 0 → Tm m 0 → Tm m 0 → Tm m 0 → Prop where
    | mk {m : Nat} {ρ : DSub m d} {t1 t2 t1' t2' u1 u2 : Tm m 0} :
        Steps S t1 u1 → Steps S t2 u2 →
        PushoutRel S RA RB RC f g ρ u1 t1' → PushoutRel S RA RB RC f g ρ u2 t2' →
        PushoutExp S RA RB RC f g ρ t1 t2 t1' t2'
end

theorem PushoutRel.ind {S : Sig} {d : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (P : ∀ {k : Nat}, DSub k d → Tm k 0 → Tm k 0 → Prop)
    (hinl : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0},
      RA.rel ψ a1 a2 → P ψ (.inlP a1) (.inlP a2))
    (hinr : ∀ {k : Nat} {ψ : DSub k d} {b1 b2 : Tm k 0},
      RB.rel ψ b1 b2 → P ψ (.inrP b1) (.inrP b2))
    (hglue : ∀ {k : Nat} {ψ : DSub k d} {f1 f2 g1 g2 c1 c2 : Tm k 0} (i : Fin k),
      (ArrowPer RC RA).rel ψ f1 (f.dsubst ψ) →
      (ArrowPer RC RA).rel ψ f2 (f.dsubst ψ) →
      (ArrowPer RC RB).rel ψ g1 (g.dsubst ψ) →
      (ArrowPer RC RB).rel ψ g2 (g.dsubst ψ) →
      RC.rel ψ c1 c2 →
      P ψ (.glueP f1 g1 c1 (.var i)) (.glueP f2 g2 c2 (.var i)))
    (hfhcom : ∀ {k : Nat} {ψ : DSub k d} {A1 A2 B1 B2 C1 C2 : Ty k 0}
      {f1 f2 g1 g2 : Tm k 0} {r r' : Dim k}
      {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0},
      r ≠ r' → cofEvalId φ1 = false →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
      (∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
        PushoutRel S RA RB RC f g (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) ∧
        P (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s))) →
      PushoutRel S RA RB RC f g ψ a1 a2 → P ψ a1 a2 →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        PushoutRel S RA RB RC f g (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ) ∧
        P (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        PushoutRel S RA RB RC f g (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ) ∧
        P (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ)) →
      P ψ (.fhcom (.pushout A1 B1 C1 f1 g1) r r' φ1 t1 a1)
          (.fhcom (.pushout A2 B2 C2 f2 g2) r r' φ2 t2 a2))
    (hcoh : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 t1' t2' : Tm k 0},
      PushoutRel S RA RB RC f g ψ t1' t2' → P ψ t1' t2' →
      (∀ {m : Nat} (τ : DSub m k), ∃ u1 u2 : Tm m 0,
        Steps S (t1.dsubst τ) u1 ∧ Steps S (t2.dsubst τ) u2 ∧
        PushoutRel S RA RB RC f g (DSub.comp τ ψ) u1 (t1'.dsubst τ) ∧ P (DSub.comp τ ψ) u1 (t1'.dsubst τ) ∧
        PushoutRel S RA RB RC f g (DSub.comp τ ψ) u2 (t2'.dsubst τ) ∧ P (DSub.comp τ ψ) u2 (t2'.dsubst τ)) →
      P ψ t1 t2)
    (hsym : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0},
      PushoutRel S RA RB RC f g ψ t1 t2 → P ψ t1 t2 → P ψ t2 t1)
    (htrans : ∀ {k : Nat} {ψ : DSub k d} {t1 t2 t3 : Tm k 0},
      PushoutRel S RA RB RC f g ψ t1 t2 → PushoutRel S RA RB RC f g ψ t2 t3 →
      P ψ t1 t2 → P ψ t2 t3 → P ψ t1 t3)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} (h : PushoutRel S RA RB RC f g ψ t1 t2) : P ψ t1 t2 :=
  PushoutRel.rec
    (motive_1 := fun ψ t1 t2 _ => P ψ t1 t2)
    (motive_2 := fun ρ t1 t2 t1' t2' _ => ∃ u1 u2,
      Steps S t1 u1 ∧ Steps S t2 u2 ∧
      PushoutRel S RA RB RC f g ρ u1 t1' ∧ P ρ u1 t1' ∧
      PushoutRel S RA RB RC f g ρ u2 t2' ∧ P ρ u2 t2')
    hinl hinr hglue
    (fun hne hφ1 hφ ht ha hbd1 hbd2 iht iha ihbd1 ihbd2 =>
      hfhcom hne hφ1 hφ (fun τ s hτ => ⟨ht τ s hτ, iht τ s hτ⟩) ha iha
        (fun τ hτ => ⟨hbd1 τ hτ, ihbd1 τ hτ⟩) (fun τ hτ => ⟨hbd2 τ hτ, ihbd2 τ hτ⟩))
    (fun h' _ ih' ihexp => hcoh h' ih' ihexp)
    (fun h ih => hsym h ih)
    (fun h1 h2 ih1 ih2 => htrans h1 h2 ih1 ih2)
    (fun hs1 hs2 hu1 hu2 ihu1 ihu2 => ⟨_, _, hs1, hs2, hu1, ihu1, hu2, ihu2⟩)
    h

def PushoutPer (S : Sig) {d : Nat} (RA RB RC : CubPer d) (f g : Tm d 0) : CubPer d where
  rel {_} ψ t1 t2 := PushoutRel S RA RB RC f g ψ t1 t2

/-! ### Contractible-Fiber Equivalence PERs (`HfiberPer`, `IsContrPer`, `IsEquivPer`, `EquivPer`) -/

def HfiberPer {d : Nat} (RT RB : CubPer d) (fn b : Tm d 0) : CubPer d :=
  SigmaPer RT ⟨fun {_} ψ x t1 t2 =>
    (PathPPer (RB.res ψ).dshift (.app (fn.dsubst ψ) x) (b.dsubst ψ)).rel DSub.id t1 t2⟩

def IsContrPer {d : Nat} (RC : CubPer d) : CubPer d :=
  SigmaPer RC ⟨fun {_} ψ c t1 t2 =>
    (PiPer (RC.res ψ) ⟨fun {_} τ x u1 u2 =>
      (PathPPer ((RC.res ψ).res τ).dshift (c.dsubst τ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2⟩

def IsEquivPer {d : Nat} (RT RB : CubPer d) (fn : Tm d 0) : CubPer d :=
  PiPer RB ⟨fun {_} ψ b t1 t2 =>
    (IsContrPer (HfiberPer (RT.res ψ) (RB.res ψ) (fn.dsubst ψ) b)).rel DSub.id t1 t2⟩

def EquivPer {d : Nat} (RT RB : CubPer d) : CubPer d :=
  SigmaPer (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩)
    ⟨fun {_} ψ fn t1 t2 => (IsEquivPer (RT.res ψ) (RB.res ψ) fn).rel DSub.id t1 t2⟩

/-- Negative-style cubical PER for `Glue φ T e B`:
    on `CofSat ψ φ`, coincides with `RT.rel ψ`; off `φ`, elements agree on every face satisfying `φ`
    in `RT` and their `unglue` projections agree in `RB` under every equivalent `(φ', e', B')`. -/
def GluePer {d : Nat} (φ : Cof d) (e : Tm d 0) (RT RB : CubPer d) : CubPer d where
  rel {k} ψ g1 g2 :=
    if CofSat ψ φ then
      RT.rel ψ g1 g2
    else
      (∀ {m : Nat} (τ : DSub m k), CofSat (DSub.comp τ ψ) φ →
        RT.rel (DSub.comp τ ψ) (g1.dsubst τ) (g2.dsubst τ)) ∧
      (∀ {m : Nat} (σ : DSub m k), ¬ CofSat (DSub.comp σ ψ) φ →
        ∀ (φ1 φ2 : Cof m) (e1 e2 : Tm m 0) (B1 B2 : Ty m 0),
          (∀ {p : Nat} (τ : DSub p m), CofSat τ φ1 ↔ CofSat (DSub.comp τ (DSub.comp σ ψ)) φ) →
          (∀ {p : Nat} (τ : DSub p m), CofSat τ φ2 ↔ CofSat (DSub.comp τ (DSub.comp σ ψ)) φ) →
          (∀ {p : Nat} (τ : DSub p m), CofSat (DSub.comp τ (DSub.comp σ ψ)) φ →
            (EquivPer (RT.res (DSub.comp τ (DSub.comp σ ψ))) (RB.res (DSub.comp τ (DSub.comp σ ψ)))).rel DSub.id
              (e1.dsubst τ) (e.dsubst (DSub.comp τ (DSub.comp σ ψ)))) →
          (∀ {p : Nat} (τ : DSub p m), CofSat (DSub.comp τ (DSub.comp σ ψ)) φ →
            (EquivPer (RT.res (DSub.comp τ (DSub.comp σ ψ))) (RB.res (DSub.comp τ (DSub.comp σ ψ)))).rel DSub.id
              (e2.dsubst τ) (e.dsubst (DSub.comp τ (DSub.comp σ ψ)))) →
          RB.rel (DSub.comp σ ψ) (.unglue φ1 e1 B1 (g1.dsubst σ)) (.unglue φ2 e2 B2 (g2.dsubst σ)))

/-! ### Restriction & Extensionality Equations for PER Constructors -/

theorem emptyPer_res {k d : Nat} (σ : DSub k d) : (EmptyPer (d := d)).res σ = EmptyPer := rfl
theorem unitPer_res {S : Sig} {k d : Nat} (σ : DSub k d) : (UnitPer S (d := d)).res σ = UnitPer S := rfl
theorem boolPer_res {S : Sig} {k d : Nat} (σ : DSub k d) : (BoolPer S (d := d)).res σ = BoolPer S := rfl
theorem natPerN_res {S : Sig} {n k d : Nat} (σ : DSub k d) :
    (NatPerN S n (d := d)).res σ = NatPerN S n := by
  cases n <;> rfl

theorem natPer_res {S : Sig} {k d : Nat} (σ : DSub k d) : (NatPer S (d := d)).res σ = NatPer S := by
  ext m τ t1 t2; simp only [CubPer.res_rel, NatPer]
  constructor <;> rintro ⟨n, h⟩ <;> exact ⟨n, by cases n <;> exact h⟩

theorem sumPer_res {S : Sig} {k d : Nat} (RA RB : CubPer d) (σ : DSub k d) :
    (SumPer S RA RB).res σ = SumPer S (RA.res σ) (RB.res σ) := by
  ext m ψ t1 t2
  simp only [CubPer.res_rel, SumPer, DSub.comp_assoc]

theorem listPerN_res {S : Sig} : ∀ (n : Nat) {k d : Nat} (RA : CubPer d) (σ : DSub k d),
    (ListPerN S n RA).res σ = ListPerN S n (RA.res σ)
  | 0, _, _, _, _ => rfl
  | n + 1, k, d, RA, σ => by
      ext m ψ t1 t2
      have ih := listPerN_res (S := S) n RA σ
      simp only [CubPer.res_rel, ListPerN, DSub.comp_assoc]
      have hih : ∀ {p : Nat} (ρ : DSub p k) (u1 u2 : Tm p 0),
          (ListPerN S n RA).rel (DSub.comp ρ σ) u1 u2 ↔ (ListPerN S n (RA.res σ)).rel ρ u1 u2 :=
        fun ρ u1 u2 => by rw [← ih]; rfl
      constructor
      · rintro ⟨h1, h2, r1, r2, hh, hr, hst⟩
        refine ⟨h1, h2, r1, r2, hh, (hih ψ r1 r2).mp hr, fun τ => ?_⟩
        obtain ⟨vh1, vh2, vr1, vr2, hs1, hs2, hvh1, hvh2, hvr1, hvr2⟩ := hst τ
        exact ⟨vh1, vh2, vr1, vr2, hs1, hs2, hvh1, hvh2, (hih _ _ _).mp hvr1, (hih _ _ _).mp hvr2⟩
      · rintro ⟨h1, h2, r1, r2, hh, hr, hst⟩
        refine ⟨h1, h2, r1, r2, hh, (hih ψ r1 r2).mpr hr, fun τ => ?_⟩
        obtain ⟨vh1, vh2, vr1, vr2, hs1, hs2, hvh1, hvh2, hvr1, hvr2⟩ := hst τ
        exact ⟨vh1, vh2, vr1, vr2, hs1, hs2, hvh1, hvh2, (hih _ _ _).mpr hvr1, (hih _ _ _).mpr hvr2⟩

theorem listPer_res {S : Sig} {k d : Nat} (RA : CubPer d) (σ : DSub k d) :
    (ListPer S RA).res σ = ListPer S (RA.res σ) := by
  ext m ψ t1 t2
  simp only [CubPer.res_rel, ListPer]
  constructor <;> rintro ⟨n, h⟩ <;> refine ⟨n, ?_⟩
  · rw [← listPerN_res n RA σ]; exact h
  · rw [← listPerN_res n RA σ] at h; exact h

theorem piPer_res {k d : Nat} (RA : CubPer d) (RB : FamPer d) (σ : DSub k d) :
    (PiPer RA RB).res σ = PiPer (RA.res σ) (RB.res σ) := by
  ext m ψ f1 f2
  simp only [CubPer.res_rel, FamPer.res_rel, PiPer, DSub.comp_assoc]

theorem sigmaPer_res {k d : Nat} (RA : CubPer d) (RB : FamPer d) (σ : DSub k d) :
    (SigmaPer RA RB).res σ = SigmaPer (RA.res σ) (RB.res σ) := by
  ext m ψ p1 p2
  simp only [CubPer.res_rel, FamPer.res_rel, SigmaPer]

theorem pathPPer_res {k d : Nat} (RA : CubPer (d + 1)) (a0 a1 : Tm d 0) (σ : DSub k d) :
    (PathPPer RA a0 a1).res σ =
      PathPPer (RA.res (DSub.lift σ)) (a0.dsubst σ) (a1.dsubst σ) := by
  ext m ψ p1 p2
  simp only [CubPer.res_rel, PathPPer, dsubExt_comp_lift, DSub.comp_assoc, Tm.dsubst_comp]

theorem pathPPer_eq_left {S : Sig} {d : Nat} {RA : CubPer (d + 1)} (hA : PerValid S RA)
    {a0 a0' a1 : Tm d 0}
    (h0 : RA.rel (DSub.single .zero) a0 a0') :
    PathPPer RA a0 a1 = PathPPer RA a0' a1 := by
  apply CubPer.eq_of_iff
  intro k ψ p1 p2
  have h0ψ : RA.rel (dsubExt ψ .zero) (a0.dsubst ψ) (a0'.dsubst ψ) := by
    have h := hA.res ψ h0
    rw [← dsubExt_id, dsubExt_comp, DSub.comp_id] at h
    exact h
  exact ⟨fun ⟨hp, hp0, hp1⟩ => ⟨hp, hA.trans hp0 h0ψ, hp1⟩,
         fun ⟨hp, hp0, hp1⟩ => ⟨hp, hA.trans hp0 (hA.sym h0ψ), hp1⟩⟩

theorem pathPPer_eq_right {S : Sig} {d : Nat} {RA : CubPer (d + 1)} (hA : PerValid S RA)
    {a0 a1 a1' : Tm d 0}
    (h1 : RA.rel (DSub.single .one) a1 a1') :
    PathPPer RA a0 a1 = PathPPer RA a0 a1' := by
  apply CubPer.eq_of_iff
  intro k ψ p1 p2
  have h1ψ : RA.rel (dsubExt ψ .one) (a1.dsubst ψ) (a1'.dsubst ψ) := by
    have h := hA.res ψ h1
    rw [← dsubExt_id, dsubExt_comp, DSub.comp_id] at h
    exact h
  exact ⟨fun ⟨hp, hp0, hp1⟩ => ⟨hp, hp0, hA.trans hp1 h1ψ⟩,
         fun ⟨hp, hp0, hp1⟩ => ⟨hp, hp0, hA.trans hp1 (hA.sym h1ψ)⟩⟩

theorem pathPPer_eq {S : Sig} {d : Nat} {RA : CubPer (d + 1)} (hA : PerValid S RA)
    {a0 a0' a1 a1' : Tm d 0}
    (h0 : RA.rel (DSub.single .zero) a0 a0') (h1 : RA.rel (DSub.single .one) a1 a1') :
    PathPPer RA a0 a1 = PathPPer RA a0' a1' :=
  (pathPPer_eq_left hA h0).trans (pathPPer_eq_right hA h1)

theorem pathPPer_dshift_res {k d : Nat} (RA : CubPer d) (a0 a1 : Tm d 0) (σ : DSub k d) :
    (PathPPer RA.dshift a0 a1).res σ = PathPPer (RA.res σ).dshift (a0.dsubst σ) (a1.dsubst σ) := by
  rw [pathPPer_res]
  congr 1
  simp only [CubPer.dshift, CubPer.res_comp, DSub.shift_lift]

theorem gluePer_res_true {k d : Nat} {φ : Cof d} {e : Tm d 0} {RT RB : CubPer d}
    {σ : DSub k d} (hφ : CofSat σ φ) :
    (GluePer φ e RT RB).res σ = RT.res σ := by
  ext m ψ g1 g2
  simp only [CubPer.res_rel, GluePer, cofSat_mono ψ σ φ hφ, ↓reduceIte]

theorem gluePer_res_false {k d : Nat} (φ : Cof d) (e : Tm d 0) (RT RB : CubPer d)
    (σ : DSub k d) :
    (GluePer φ e RT RB).res σ =
      GluePer (φ.dsubst σ) (e.dsubst σ) (RT.res σ) (RB.res σ) := by
  ext m ψ g1 g2
  simp only [CubPer.res_rel, GluePer, cofSat_dsubst, DSub.comp_assoc, Tm.dsubst_comp, CubPer.res_comp]

theorem hfiberPer_res {k d : Nat} (RT RB : CubPer d) (fn b : Tm d 0) (σ : DSub k d) :
    (HfiberPer RT RB fn b).res σ = HfiberPer (RT.res σ) (RB.res σ) (fn.dsubst σ) (b.dsubst σ) := by
  ext m ψ p1 p2
  simp only [CubPer.res_rel, HfiberPer, SigmaPer, PathPPer, CubPer.res_comp,
    DSub.comp_assoc, Tm.dsubst_comp, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]

theorem isContrPer_res {k d : Nat} (RC : CubPer d) (σ : DSub k d) :
    (IsContrPer RC).res σ = IsContrPer (RC.res σ) := by
  ext m ψ p1 p2
  simp only [CubPer.res_rel, IsContrPer, SigmaPer, PiPer, PathPPer, CubPer.res_comp,
    DSub.comp_assoc, Tm.dsubst_comp, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]

theorem isEquivPer_res {k d : Nat} (RT RB : CubPer d) (fn : Tm d 0) (σ : DSub k d) :
    (IsEquivPer RT RB fn).res σ = IsEquivPer (RT.res σ) (RB.res σ) (fn.dsubst σ) := by
  ext m ψ f1 f2
  simp only [CubPer.res_rel, IsEquivPer, PiPer, IsContrPer, SigmaPer, HfiberPer, PathPPer,
    CubPer.res_comp, DSub.comp_assoc, Tm.dsubst_comp, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]

theorem equivPer_res {k d : Nat} (RT RB : CubPer d) (σ : DSub k d) :
    (EquivPer RT RB).res σ = EquivPer (RT.res σ) (RB.res σ) := by
  ext m ψ e1 e2
  simp only [CubPer.res_rel, EquivPer, SigmaPer, PiPer, IsEquivPer, IsContrPer, HfiberPer, PathPPer,
    CubPer.res_comp, DSub.comp_assoc, Tm.dsubst_comp, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]

/-! ## 4. `PerValid` Proofs for Ground, Compound, `Glue`, and Equivalence PERs -/

theorem perValid_empty {S : Sig} {d : Nat} : PerValid S (EmptyPer (d := d)) where
  sym h := False.elim h
  trans h _ := False.elim h
  res _ h := False.elim h
  coh_exp h' _ := False.elim h'

theorem perValid_unit {S : Sig} {d : Nat} : PerValid S (UnitPer S (d := d)) where
  sym h := fun {_} τ => ⟨(h τ).2, (h τ).1⟩
  trans h12 h23 := fun {_} τ => ⟨(h12 τ).1, (h23 τ).2⟩
  res σ h := fun {_} τ => by
    rw [Tm.dsubst_comp, Tm.dsubst_comp]
    exact h (DSub.comp τ σ)
  coh_exp _ hexp := fun {_} τ => by
    obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
    have h1 := (hr1 DSub.id).1; rw [Tm.dsubst_id] at h1
    have h2 := (hr2 DSub.id).1; rw [Tm.dsubst_id] at h2
    exact ⟨hs1.trans h1, hs2.trans h2⟩

theorem perValid_bool {S : Sig} {d : Nat} : PerValid S (BoolPer S (d := d)) where
  sym h := h.elim (fun ht => Or.inl fun τ => ⟨(ht τ).2, (ht τ).1⟩)
                  (fun hf => Or.inr fun τ => ⟨(hf τ).2, (hf τ).1⟩)
  trans h12 h23 := by
    rcases h12 with ht12 | hf12
    · rcases h23 with ht23 | hf23
      · exact Or.inl fun τ => ⟨(ht12 τ).1, (ht23 τ).2⟩
      · cases steps_det_nf (ht12 DSub.id).2 (hf23 DSub.id).1 not_step_true not_step_false
    · rcases h23 with ht23 | hf23
      · cases steps_det_nf (hf12 DSub.id).2 (ht23 DSub.id).1 not_step_false not_step_true
      · exact Or.inr fun τ => ⟨(hf12 τ).1, (hf23 τ).2⟩
  res σ h := by
    rcases h with ht | hf
    · exact Or.inl fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp]; exact ht (DSub.comp τ σ)
    · exact Or.inr fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp]; exact hf (DSub.comp τ σ)
  coh_exp h' hexp := by
    rcases h' with ht' | hf'
    · refine Or.inl fun τ => ?_
      obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
      have ht1' := (ht' τ).1
      have ht2' := (ht' τ).2
      have hu1 : Steps S u1 .true := by
        rcases hr1 with h1t | h1f
        · have h := (h1t DSub.id).1; rwa [Tm.dsubst_id] at h
        · have h := (h1f DSub.id).2; rw [Tm.dsubst_id] at h
          cases steps_det_nf ht1' h not_step_true not_step_false
      have hu2 : Steps S u2 .true := by
        rcases hr2 with h2t | h2f
        · have h := (h2t DSub.id).1; rwa [Tm.dsubst_id] at h
        · have h := (h2f DSub.id).2; rw [Tm.dsubst_id] at h
          cases steps_det_nf ht2' h not_step_true not_step_false
      exact ⟨hs1.trans hu1, hs2.trans hu2⟩
    · refine Or.inr fun τ => ?_
      obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
      have hf1' := (hf' τ).1
      have hf2' := (hf' τ).2
      have hu1 : Steps S u1 .false := by
        rcases hr1 with h1t | h1f
        · have h := (h1t DSub.id).2; rw [Tm.dsubst_id] at h
          cases steps_det_nf hf1' h not_step_false not_step_true
        · have h := (h1f DSub.id).1; rwa [Tm.dsubst_id] at h
      have hu2 : Steps S u2 .false := by
        rcases hr2 with h2t | h2f
        · have h := (h2t DSub.id).2; rw [Tm.dsubst_id] at h
          cases steps_det_nf hf2' h not_step_false not_step_true
        · have h := (h2f DSub.id).1; rwa [Tm.dsubst_id] at h
      exact ⟨hs1.trans hu1, hs2.trans hu2⟩

theorem natPerN_evalNatK {S : Sig} : ∀ {n d k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0},
    (NatPerN S n).rel ψ t1 t2 → EvalNatK S t1 n ∧ EvalNatK S t2 n
  | 0, _, _, _, _, _, h => by
    have ⟨h1, h2⟩ := h DSub.id; rw [Tm.dsubst_id] at h1 h2
    exact ⟨h1, h2⟩
  | n + 1, _, _, _, _, _, h => by
    obtain ⟨v1, v2, hs1, hs2, hv⟩ := h DSub.id
    rw [Tm.dsubst_id] at hs1 hs2
    have ⟨ev1, ev2⟩ := natPerN_evalNatK hv
    exact ⟨⟨v1, hs1, ev1⟩, ⟨v2, hs2, ev2⟩⟩

theorem natPerN_det_mid {S : Sig} {n1 n2 d1 d2 k : Nat} {ψ1 : DSub k d1} {ψ2 : DSub k d2}
    {t1 t2 t3 : Tm k 0} (h1 : (NatPerN S n1).rel ψ1 t1 t2) (h2 : (NatPerN S n2).rel ψ2 t2 t3) :
    n1 = n2 :=
  evalNatK_det (natPerN_evalNatK h1).2 (natPerN_evalNatK h2).1

theorem natPerN_det_right {S : Sig} {n1 n2 d1 d2 k : Nat} {ψ1 : DSub k d1} {ψ2 : DSub k d2}
    {t1 t2 t3 : Tm k 0} (h1 : (NatPerN S n1).rel ψ1 t1 t2) (h2 : (NatPerN S n2).rel ψ2 t3 t2) :
    n1 = n2 :=
  evalNatK_det (natPerN_evalNatK h1).2 (natPerN_evalNatK h2).2

theorem natPerN_det_left {S : Sig} {n1 n2 d1 d2 k : Nat} {ψ1 : DSub k d1} {ψ2 : DSub k d2}
    {t1 t2 t3 : Tm k 0} (h1 : (NatPerN S n1).rel ψ1 t1 t2) (h2 : (NatPerN S n2).rel ψ2 t1 t3) :
    n1 = n2 :=
  evalNatK_det (natPerN_evalNatK h1).1 (natPerN_evalNatK h2).1

theorem perValid_natPerN {S : Sig} : ∀ (n : Nat) {d : Nat}, PerValid S (NatPerN S n (d := d))
  | 0, _ => {
      sym := fun h => fun τ => ⟨(h τ).2, (h τ).1⟩
      trans := fun h12 h23 => fun τ => ⟨(h12 τ).1, (h23 τ).2⟩
      res := fun σ h => fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp]; exact h (DSub.comp τ σ)
      coh_exp := fun _ hexp => fun τ => by
        obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
        have h1 := (hr1 DSub.id).1; have h2 := (hr2 DSub.id).1
        rw [Tm.dsubst_id] at h1 h2
        exact ⟨hs1.trans h1, hs2.trans h2⟩
    }
  | n + 1, _ => {
      sym := fun h => fun τ => by
        obtain ⟨v1, v2, hs1, hs2, hv⟩ := h τ
        exact ⟨v2, v1, hs2, hs1, (perValid_natPerN n).sym hv⟩
      trans := fun h12 h23 => fun τ => by
        obtain ⟨v1, v2, hs1, hs2, hv12⟩ := h12 τ
        obtain ⟨v2', v3, hs2', hs3, hv23⟩ := h23 τ
        cases steps_det_nf hs2 hs2' not_step_succ not_step_succ
        exact ⟨v1, v3, hs1, hs3, (perValid_natPerN n).trans hv12 hv23⟩
      res := fun σ h => fun τ => by
        rw [Tm.dsubst_comp, Tm.dsubst_comp]; exact h (DSub.comp τ σ)
      coh_exp := fun h' hexp => fun {m} τ => by
        obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
        obtain ⟨w1, w2, hsw1, hsw2, hw⟩ := h' τ
        obtain ⟨v1, w1', hsu1, hsw1', hv1⟩ := hr1 DSub.id
        obtain ⟨v2, w2', hsu2, hsw2', hv2⟩ := hr2 DSub.id
        rw [Tm.dsubst_id] at hsu1 hsw1' hsu2 hsw2'
        cases steps_det_nf hsw1 hsw1' not_step_succ not_step_succ
        cases steps_det_nf hsw2 hsw2' not_step_succ not_step_succ
        have hn := perValid_natPerN (S := S) n (d := m)
        exact ⟨v1, v2, hs1.trans hsu1, hs2.trans hsu2, hn.trans hv1 (hn.trans hw (hn.sym hv2))⟩
    }

theorem perValid_nat {S : Sig} {d : Nat} : PerValid S (NatPer S (d := d)) where
  sym := fun ⟨n, h⟩ => ⟨n, (perValid_natPerN n).sym h⟩
  trans := fun ⟨n1, h12⟩ ⟨n2, h23⟩ => by
    have heq := natPerN_det_mid h12 h23
    subst heq
    exact ⟨n1, (perValid_natPerN n1).trans h12 h23⟩
  res := fun σ ⟨n, h⟩ => ⟨n, (perValid_natPerN n).res σ h⟩
  coh_exp := fun ⟨n, h'⟩ hexp => by
    refine ⟨n, (perValid_natPerN n).coh_exp h' fun τ => ?_⟩
    obtain ⟨u1, u2, hs1, hs2, ⟨n1, hr1⟩, ⟨n2, hr2⟩⟩ := hexp τ
    have heq1 : n1 = n := natPerN_det_right hr1 (by simpa only [← natPerN_res τ] using (perValid_natPerN n).res τ ((perValid_natPerN n).refl_left h'))
    have heq2 : n2 = n := natPerN_det_right hr2 (by simpa only [← natPerN_res τ] using (perValid_natPerN n).res τ ((perValid_natPerN n).refl_right h'))
    subst heq1; subst heq2
    exact ⟨u1, u2, hs1, hs2, hr1, hr2⟩

theorem listPerN_evalListLen {S : Sig} :
    ∀ {n d k : Nat} {RA : CubPer d} {ψ : DSub k d} {t1 t2 : Tm k 0},
      (ListPerN S n RA).rel ψ t1 t2 → EvalListLen S t1 n ∧ EvalListLen S t2 n
  | 0, _, _, _, _, _, _, h => by
      have ⟨h1, h2⟩ := h DSub.id; rw [Tm.dsubst_id] at h1 h2
      exact ⟨h1, h2⟩
  | n + 1, _, _, _, _, _, _, ⟨_, _, _, _, _, _, hst⟩ => by
      obtain ⟨vh1, vh2, vr1, vr2, hs1, hs2, _, _, hvr1, hvr2⟩ := hst DSub.id
      rw [Tm.dsubst_id] at hs1 hs2
      have ev1 := (listPerN_evalListLen hvr1).1
      have ev2 := (listPerN_evalListLen hvr2).1
      exact ⟨⟨vh1, vr1, hs1, ev1⟩, ⟨vh2, vr2, hs2, ev2⟩⟩

theorem listPerN_det_mid {S : Sig} {n1 n2 d1 d2 k : Nat} {RA1 : CubPer d1} {RA2 : CubPer d2}
    {ψ1 : DSub k d1} {ψ2 : DSub k d2} {t1 t2 t3 : Tm k 0}
    (h1 : (ListPerN S n1 RA1).rel ψ1 t1 t2) (h2 : (ListPerN S n2 RA2).rel ψ2 t2 t3) :
    n1 = n2 :=
  evalListLen_det (listPerN_evalListLen h1).2 (listPerN_evalListLen h2).1

theorem listPerN_det_right {S : Sig} {n1 n2 d1 d2 k : Nat} {RA1 : CubPer d1} {RA2 : CubPer d2}
    {ψ1 : DSub k d1} {ψ2 : DSub k d2} {t1 t2 t3 : Tm k 0}
    (h1 : (ListPerN S n1 RA1).rel ψ1 t1 t2) (h2 : (ListPerN S n2 RA2).rel ψ2 t3 t2) :
    n1 = n2 :=
  evalListLen_det (listPerN_evalListLen h1).2 (listPerN_evalListLen h2).2

theorem perValid_listPerN {S : Sig} :
    ∀ (n : Nat) {d : Nat} {RA : CubPer d}, PerValid S RA → PerValid S (ListPerN S n RA)
  | 0, _, _, _ => {
      sym := fun h => fun τ => ⟨(h τ).2, (h τ).1⟩
      trans := fun h12 h23 => fun τ => ⟨(h12 τ).1, (h23 τ).2⟩
      res := fun σ h => fun τ => by rw [Tm.dsubst_comp, Tm.dsubst_comp]; exact h (DSub.comp τ σ)
      coh_exp := fun _ hexp => fun τ => by
        obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
        have h1 := (hr1 DSub.id).1; have h2 := (hr2 DSub.id).1
        rw [Tm.dsubst_id] at h1 h2
        exact ⟨hs1.trans h1, hs2.trans h2⟩
    }
  | n + 1, _, RA, hA =>
    let ih := perValid_listPerN n hA
    {
      sym := fun ⟨h1, h2, r1, r2, hh, hr, hst⟩ =>
        ⟨h2, h1, r2, r1, hA.sym hh, ih.sym hr, fun τ => by
          obtain ⟨vh1, vh2, vr1, vr2, hs1, hs2, hvh1, hvh2, hvr1, hvr2⟩ := hst τ
          exact ⟨vh2, vh1, vr2, vr1, hs2, hs1, hvh2, hvh1, hvr2, hvr1⟩⟩
      trans := fun ⟨h1, h2, r1, r2, hh12, hr12, hst12⟩ ⟨h2', h3, r2', r3, hh23, hr23, hst23⟩ => by
        obtain ⟨_, vh2, _, vr2, _, hs2, _, hvh2, _, hvr2⟩ := hst12 DSub.id
        obtain ⟨vh2', _, vr2', _, hs2', _, hvh2', _, hvr2', _⟩ := hst23 DSub.id
        cases steps_det_nf hs2 hs2' not_step_cons not_step_cons
        rw [DSub.id_comp, Tm.dsubst_id] at hvh2 hvh2' hvr2 hvr2'
        have hh2_eq := hA.trans (hA.sym hvh2) hvh2'
        have hr2_eq := ih.trans (ih.sym hvr2) hvr2'
        refine ⟨h1, h3, r1, r3, hA.trans hh12 (hA.trans hh2_eq hh23), ih.trans hr12 (ih.trans hr2_eq hr23), fun τ => ?_⟩
        obtain ⟨vh1, _, vr1, _, hs1, _, hvh1, _, hvr1, _⟩ := hst12 τ
        obtain ⟨_, vh3, _, vr3, _, hs3, _, hvh3, _, hvr3⟩ := hst23 τ
        exact ⟨vh1, vh3, vr1, vr3, hs1, hs3, hvh1, hvh3, hvr1, hvr3⟩
      res := fun σ ⟨h1, h2, r1, r2, hh, hr, hst⟩ => by
        refine ⟨h1.dsubst σ, h2.dsubst σ, r1.dsubst σ, r2.dsubst σ, hA.res σ hh, ih.res σ hr, fun τ => ?_⟩
        obtain ⟨vh1, vh2, vr1, vr2, hs1, hs2, hvh1, hvh2, hvr1, hvr2⟩ := hst (DSub.comp τ σ)
        rw [← Tm.dsubst_comp] at hs1 hs2
        rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at hvh1 hvh2 hvr1 hvr2
        exact ⟨vh1, vh2, vr1, vr2, hs1, hs2, hvh1, hvh2, hvr1, hvr2⟩
      coh_exp := fun ⟨h1', h2', r1', r2', hh', hr', hst'⟩ hexp => by
        refine ⟨h1', h2', r1', r2', hh', hr', fun τ => ?_⟩
        obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
        obtain ⟨wh1', wh2', wr1', wr2', hsw1', hsw2', hwh1', hwh2', hwr1', hwr2'⟩ := hst' τ
        obtain ⟨ch1, ch1', cr1, cr1', hch1, hcr1, hstc1⟩ := hr1
        obtain ⟨vh1, wh1'', vr1, wr1'', hsu1, hsw1'', hvh1c, hwh1c, hvr1c, hwr1c⟩ := hstc1 DSub.id
        rw [Tm.dsubst_id] at hsu1 hsw1''
        rw [DSub.id_comp, Tm.dsubst_id] at hvh1c hwh1c hvr1c hwr1c
        cases steps_det_nf hsw1' hsw1'' not_step_cons not_step_cons
        obtain ⟨ch2, ch2', cr2, cr2', hch2, hcr2, hstc2⟩ := hr2
        obtain ⟨vh2, wh2'', vr2, wr2'', hsu2, hsw2'', hvh2c, hwh2c, hvr2c, hwr2c⟩ := hstc2 DSub.id
        rw [Tm.dsubst_id] at hsu2 hsw2''
        rw [DSub.id_comp, Tm.dsubst_id] at hvh2c hwh2c hvr2c hwr2c
        cases steps_det_nf hsw2' hsw2'' not_step_cons not_step_cons
        exact ⟨vh1, vh2, vr1, vr2, hs1.trans hsu1, hs2.trans hsu2,
          hA.trans hvh1c (hA.trans hch1 (hA.trans (hA.sym hwh1c) hwh1')),
          hA.trans hvh2c (hA.trans hch2 (hA.trans (hA.sym hwh2c) hwh2')),
          ih.trans hvr1c (ih.trans hcr1 (ih.trans (ih.sym hwr1c) hwr1')),
          ih.trans hvr2c (ih.trans hcr2 (ih.trans (ih.sym hwr2c) hwr2'))⟩
    }


private theorem dsub_comp_single_ext {m k : Nat} (τ : DSub m k) (r : Dim k) :
    DSub.comp τ (DSub.single r) = dsubExt τ (r.subst τ) := by
  have h := dsubExt_comp τ DSub.id r
  simpa only [dsubExt_id, DSub.comp_id] using h

private theorem dsub_single_subst_lift {m k : Nat} (τ : DSub m k) (r : Dim k) :
    DSub.comp (DSub.single (r.subst τ)) (DSub.lift τ) = DSub.comp τ (DSub.single r) := by
  rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp, dsub_comp_single_ext]

theorem S1Rel.refl_left {S : Sig} {k : Nat} {t1 t2 : Tm k 0} (h : S1Rel S t1 t2) :
    S1Rel S t1 t1 := h.trans h.sym

theorem S1Rel.refl_right {S : Sig} {k : Nat} {t1 t2 : Tm k 0} (h : S1Rel S t1 t2) :
    S1Rel S t2 t2 := h.sym.trans h

theorem S1Rel.res {S : Sig} {k : Nat} {t1 t2 : Tm k 0} (h : S1Rel S t1 t2)
    {m : Nat} (τ : DSub m k) : S1Rel S (t1.dsubst τ) (t2.dsubst τ) := by
  revert m τ
  refine S1Rel.ind (fun {k} t1 t2 => ∀ {m : Nat} (τ : DSub m k), S1Rel S (t1.dsubst τ) (t2.dsubst τ))
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _; exact .base
  · intro _ i _ τ
    simp only [Tm.dsubst, Dim.subst]
    cases τ i with
    | zero =>
        exact .coh_exp .base fun _ => .mk (.single .loop_zero) (.single .loop_zero) .base .base
    | one =>
        exact .coh_exp .base fun _ => .mk (.single .loop_one) (.single .loop_one) .base .base
    | var j => exact .loop j
  · intro k r r' φ1 φ2 t1 t2 a1 a2 _ _ hφ ht _ iha hbd1 hbd2 m τ
    simp only [Tm.dsubst, Ty.dsubst]
    by_cases hrr : r.subst τ = r'.subst τ
    · refine .coh_exp (iha τ) fun {p} ρ => ?_
      have hrrρ : (r.subst τ).subst ρ = (r'.subst τ).subst ρ := congrArg (Dim.subst ρ) hrr
      exact .mk (.single (.com_refl _ _ _ _ _ _ hrrρ)) (.single (.com_refl _ _ _ _ _ _ hrrρ))
        (by simpa only [Tm.dsubst_comp] using (iha (DSub.comp ρ τ)).refl_left)
        (by simpa only [Tm.dsubst_comp] using (iha (DSub.comp ρ τ)).refl_right)
    · cases hφτ : cofEvalId (φ1.dsubst τ) with
      | true =>
          have hsat1 : CofSat τ φ1 := by
            have h0 := (cofSatBool_iff DSub.id (φ1.dsubst τ)).mp hφτ
            rwa [cofSat_dsubst, DSub.id_comp] at h0
          have ht12 : S1Rel S ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
            rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single_ext, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single_ext]
            exact (ht τ (r'.subst τ) hsat1).1
          refine .coh_exp ht12 fun {p} ρ => ?_
          have hsat1ρ : CofSat (DSub.comp ρ τ) φ1 := cofSat_mono ρ τ φ1 hsat1
          have hsat2ρ : CofSat (DSub.comp ρ τ) φ2 := (hφ (DSub.comp ρ τ)).mp hsat1ρ
          by_cases hrrρ : (r.subst τ).subst ρ = (r'.subst τ).subst ρ
          · have heqR : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
              simpa only [Dim.subst_comp] using hrrρ
            have h1eq : ((t1.dsubst1 r').dsubst τ).dsubst ρ = (t1.dsubst1 r).dsubst (DSub.comp ρ τ) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_comp_single_ext, ← heqR, ← dsub_comp_single_ext]
            have h2eq : ((t2.dsubst1 r').dsubst τ).dsubst ρ = (t2.dsubst1 r).dsubst (DSub.comp ρ τ) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_comp_single_ext, ← heqR, ← dsub_comp_single_ext]
            refine .mk (.single (.com_refl _ _ _ _ _ _ hrrρ)) (.single (.com_refl _ _ _ _ _ _ hrrρ)) ?_ ?_
            · rw [h1eq, Tm.dsubst_comp]; exact (hbd1 (DSub.comp ρ τ) hsat1ρ).1.sym
            · rw [h2eq, Tm.dsubst_comp]; exact (hbd2 (DSub.comp ρ τ) hsat1ρ).1.sym
          · have hc1 : cofEvalId ((φ1.dsubst τ).dsubst ρ) = true := by
              apply (cofSatBool_iff DSub.id _).mpr
              rw [cofSat_dsubst, cofSat_dsubst, DSub.id_comp]; exact hsat1ρ
            have hc2 : cofEvalId ((φ2.dsubst τ).dsubst ρ) = true := by
              apply (cofSatBool_iff DSub.id _).mpr
              rw [cofSat_dsubst, cofSat_dsubst, DSub.id_comp]; exact hsat2ρ
            have hs1_eq : ((t1.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)).dsubst1 ((r'.subst τ).subst ρ) =
                ((t1.dsubst1 r').dsubst τ).dsubst ρ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_single_subst_lift, ← DSub.comp_assoc, dsub_single_subst_lift]
            have hs2_eq : ((t2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)).dsubst1 ((r'.subst τ).subst ρ) =
                ((t2.dsubst1 r').dsubst τ).dsubst ρ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_single_subst_lift, ← DSub.comp_assoc, dsub_single_subst_lift]
            have htr : S1Rel S (((t1.dsubst1 r').dsubst τ).dsubst ρ) (((t2.dsubst1 r').dsubst τ).dsubst ρ) := by
              have h0 := (ht (DSub.comp ρ τ) (r'.subst (DSub.comp ρ τ)) hsat1ρ).1
              rw [← dsub_comp_single_ext] at h0
              simpa only [Tm.dsubst1, Tm.dsubst_comp, ← DSub.comp_assoc] using h0
            refine .mk ?_ ?_ htr.refl_left htr.refl_right
            · rw [← hs1_eq]; exact .single (.com_face _ _ _ _ _ _ hrrρ hc1)
            · rw [← hs2_eq]; exact .single (.com_face _ _ _ _ _ _ hrrρ hc2)
      | false =>
          refine .com hrr hφτ (fun ρ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
            (fun ρ s hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst_comp, Tm.dsubst_comp, dsubExt_comp_lift]
              exact (ht (DSub.comp ρ τ) s hρ).1)
            (iha τ)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
                ← DSub.comp_assoc, dsub_single_subst_lift, DSub.comp_assoc]
              simpa only [Tm.dsubst1, Tm.dsubst_comp] using (hbd1 (DSub.comp ρ τ) hρ).1)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
                ← DSub.comp_assoc, dsub_single_subst_lift, DSub.comp_assoc]
              simpa only [Tm.dsubst1, Tm.dsubst_comp] using (hbd2 (DSub.comp ρ τ) hρ).1)
  · intro k t1 t2 t1' t2' _ ih12' hexp m τ
    refine .coh_exp (ih12' τ) fun ρ => ?_
    obtain ⟨u1, u2, hs1, hs2, hu1, _, hu2, _⟩ := hexp (DSub.comp ρ τ)
    rw [← Tm.dsubst_comp] at hs1 hs2 hu1 hu2
    exact .mk hs1 hs2 hu1 hu2
  · intro _ _ _ _ ih _ τ; exact .sym (ih τ)
  · intro _ _ _ _ _ _ ih1 ih2 _ τ; exact .trans (ih1 τ) (ih2 τ)

theorem s1Per_res {S : Sig} {k d : Nat} (σ : DSub k d) : (S1Per S (d := d)).res σ = S1Per S := by
  ext m τ t1 t2; simp only [CubPer.res_rel, S1Per]

theorem perValid_s1 {S : Sig} {d : Nat} : PerValid S (S1Per S (d := d)) where
  sym h := h.sym
  trans h1 h2 := h1.trans h2
  res τ h := h.res τ
  coh_exp h' hexp := S1Rel.coh_exp h' fun τ =>
    let ⟨_, _, hs1, hs2, hu1, hu2⟩ := hexp τ
    .mk hs1 hs2 hu1 hu2

theorem SuspRel.refl_left {S : Sig} {d k : Nat} {RA : CubPer d} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : SuspRel S RA ψ t1 t2) : SuspRel S RA ψ t1 t1 := h.trans h.sym

theorem SuspRel.refl_right {S : Sig} {d k : Nat} {RA : CubPer d} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : SuspRel S RA ψ t1 t2) : SuspRel S RA ψ t2 t2 := h.sym.trans h

theorem SuspRel.res {S : Sig} {d : Nat} {RA : CubPer d} (hA : PerValid S RA)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} (h : SuspRel S RA ψ t1 t2)
    {m : Nat} (τ : DSub m k) : SuspRel S RA (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ) := by
  revert m τ
  refine SuspRel.ind
    (fun {k} ψ t1 t2 => ∀ {m : Nat} (τ : DSub m k), SuspRel S RA (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ _; exact .north
  · intro _ _ _ _; exact .south
  · intro _ ψ a1 a2 i ha _ τ
    simp only [Tm.dsubst, Dim.subst]
    cases τ i with
    | zero =>
        exact .coh_exp .north fun _ => .mk (.single (.merid_zero _)) (.single (.merid_zero _)) .north .north
    | one =>
        exact .coh_exp .south fun _ => .mk (.single (.merid_one _)) (.single (.merid_one _)) .south .south
    | var j => exact .merid j (hA.res τ ha)
  · intro k ψ A1 A2 r r' φ1 φ2 t1 t2 a1 a2 _ _ hφ ht _ iha hbd1 hbd2 m τ
    simp only [Tm.dsubst, Ty.dsubst]
    by_cases hrr : r.subst τ = r'.subst τ
    · refine .coh_exp (iha τ) fun {p} ρ => ?_
      have hrrρ : (r.subst τ).subst ρ = (r'.subst τ).subst ρ := congrArg (Dim.subst ρ) hrr
      have h1 := (iha (DSub.comp ρ τ)).refl_left
      have h2 := (iha (DSub.comp ρ τ)).refl_right
      rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
      exact .mk (.single (.fhcom_susp_refl _ _ _ _ _ _ hrrρ))
        (.single (.fhcom_susp_refl _ _ _ _ _ _ hrrρ)) h1 h2
    · cases hφτ : cofEvalId (φ1.dsubst τ) with
      | true =>
          have hsat1 : CofSat τ φ1 := by
            have h0 := (cofSatBool_iff DSub.id (φ1.dsubst τ)).mp hφτ
            rwa [cofSat_dsubst, DSub.id_comp] at h0
          have ht12 : SuspRel S RA (DSub.comp τ ψ) ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
            rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single_ext, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single_ext]
            exact (ht τ (r'.subst τ) hsat1).1
          refine .coh_exp ht12 fun {p} ρ => ?_
          have hsat1ρ : CofSat (DSub.comp ρ τ) φ1 := cofSat_mono ρ τ φ1 hsat1
          have hsat2ρ : CofSat (DSub.comp ρ τ) φ2 := (hφ (DSub.comp ρ τ)).mp hsat1ρ
          by_cases hrrρ : (r.subst τ).subst ρ = (r'.subst τ).subst ρ
          · have heqR : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
              simpa only [Dim.subst_comp] using hrrρ
            have h1eq : ((t1.dsubst1 r').dsubst τ).dsubst ρ = (t1.dsubst1 r).dsubst (DSub.comp ρ τ) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_comp_single_ext, ← heqR, ← dsub_comp_single_ext]
            have h2eq : ((t2.dsubst1 r').dsubst τ).dsubst ρ = (t2.dsubst1 r).dsubst (DSub.comp ρ τ) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_comp_single_ext, ← heqR, ← dsub_comp_single_ext]
            refine .mk (.single (.fhcom_susp_refl _ _ _ _ _ _ hrrρ))
              (.single (.fhcom_susp_refl _ _ _ _ _ _ hrrρ)) ?_ ?_
            · rw [h1eq, Tm.dsubst_comp, DSub.comp_assoc]; exact (hbd1 (DSub.comp ρ τ) hsat1ρ).1.sym
            · rw [h2eq, Tm.dsubst_comp, DSub.comp_assoc]; exact (hbd2 (DSub.comp ρ τ) hsat1ρ).1.sym
          · have hc1 : cofEvalId ((φ1.dsubst τ).dsubst ρ) = true := by
              apply (cofSatBool_iff DSub.id _).mpr
              rw [cofSat_dsubst, cofSat_dsubst, DSub.id_comp]; exact hsat1ρ
            have hc2 : cofEvalId ((φ2.dsubst τ).dsubst ρ) = true := by
              apply (cofSatBool_iff DSub.id _).mpr
              rw [cofSat_dsubst, cofSat_dsubst, DSub.id_comp]; exact hsat2ρ
            have hs1_eq : ((t1.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)).dsubst1 ((r'.subst τ).subst ρ) =
                ((t1.dsubst1 r').dsubst τ).dsubst ρ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_single_subst_lift, ← DSub.comp_assoc, dsub_single_subst_lift]
            have hs2_eq : ((t2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)).dsubst1 ((r'.subst τ).subst ρ) =
                ((t2.dsubst1 r').dsubst τ).dsubst ρ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_single_subst_lift, ← DSub.comp_assoc, dsub_single_subst_lift]
            have htr : SuspRel S RA (DSub.comp ρ (DSub.comp τ ψ))
                (((t1.dsubst1 r').dsubst τ).dsubst ρ) (((t2.dsubst1 r').dsubst τ).dsubst ρ) := by
              have h0 := (ht (DSub.comp ρ τ) (r'.subst (DSub.comp ρ τ)) hsat1ρ).1
              rw [← dsub_comp_single_ext, ← DSub.comp_assoc] at h0
              simpa only [Tm.dsubst1, Tm.dsubst_comp, ← DSub.comp_assoc] using h0
            refine .mk ?_ ?_ htr.refl_left htr.refl_right
            · rw [← hs1_eq]; exact .single (.fhcom_susp_face _ _ _ _ _ _ hrrρ hc1)
            · rw [← hs2_eq]; exact .single (.fhcom_susp_face _ _ _ _ _ _ hrrρ hc2)
      | false =>
          refine .fhcom hrr hφτ (fun ρ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
            (fun ρ s hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst_comp, Tm.dsubst_comp, dsubExt_comp_lift, DSub.comp_assoc]
              exact (ht (DSub.comp ρ τ) s hρ).1)
            (iha τ)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
                ← DSub.comp_assoc, dsub_single_subst_lift, DSub.comp_assoc, DSub.comp_assoc]
              simpa only [Tm.dsubst1, Tm.dsubst_comp] using (hbd1 (DSub.comp ρ τ) hρ).1)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
                ← DSub.comp_assoc, dsub_single_subst_lift, DSub.comp_assoc, DSub.comp_assoc]
              simpa only [Tm.dsubst1, Tm.dsubst_comp] using (hbd2 (DSub.comp ρ τ) hρ).1)
  · intro k ψ t1 t2 t1' t2' _ ih12' hexp m τ
    refine .coh_exp (ih12' τ) fun ρ => ?_
    obtain ⟨u1, u2, hs1, hs2, hu1, _, hu2, _⟩ := hexp (DSub.comp ρ τ)
    rw [← Tm.dsubst_comp] at hs1 hs2
    rw [← Tm.dsubst_comp, ← DSub.comp_assoc] at hu1 hu2
    exact .mk hs1 hs2 hu1 hu2
  · intro _ _ _ _ _ ih _ τ; exact .sym (ih τ)
  · intro _ _ _ _ _ _ _ ih1 ih2 _ τ; exact .trans (ih1 τ) (ih2 τ)

theorem suspPer_res {S : Sig} {k d : Nat} (RA : CubPer d) (σ : DSub k d) :
    (SuspPer S RA).res σ = SuspPer S (RA.res σ) := by
  ext m ψ t1 t2
  simp only [CubPer.res_rel, SuspPer]
  constructor
  · intro h
    have hgen : ∀ {p : Nat} {ρ : DSub p d} {u1 u2 : Tm p 0},
        SuspRel S RA ρ u1 u2 → ∀ (ψ' : DSub p k), ρ = DSub.comp ψ' σ →
        SuspRel S (RA.res σ) ψ' u1 u2 := by
      intro p ρ u1 u2 h0
      refine SuspRel.ind
        (fun {p} ρ u1 u2 => ∀ (ψ' : DSub p k), ρ = DSub.comp ψ' σ → SuspRel S (RA.res σ) ψ' u1 u2)
        (fun _ _ => .north)
        (fun _ _ => .south)
        (fun i ha ψ' hρ => by subst hρ; exact .merid i ha)
        (fun hne hφ1 hφ ht _ iha hbd1 hbd2 ψ' hρ => by
          subst hρ
          refine .fhcom hne hφ1 hφ
            (fun τ s hτ => (ht τ s hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (iha ψ' rfl)
            (fun τ hτ => (hbd1 τ hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ hτ => (hbd2 τ hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ)))
        (fun _ ih' hexp ψ' hρ => by
          subst hρ
          refine .coh_exp (ih' ψ' rfl) fun τ => ?_
          obtain ⟨w1, w2, hs1, hs2, _, ihw1, _, ihw2⟩ := hexp τ
          exact .mk hs1 hs2 (ihw1 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (ihw2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ)))
        (fun _ ih ψ' hρ => .sym (ih ψ' hρ))
        (fun _ _ ih1 ih2 ψ' hρ => .trans (ih1 ψ' hρ) (ih2 ψ' hρ))
        h0
    exact hgen h ψ rfl
  · intro h
    refine SuspRel.ind
      (fun {p} ψ' u1 u2 => SuspRel S RA (DSub.comp ψ' σ) u1 u2)
      .north .south
      (fun i ha => .merid i ha)
      (fun hne hφ1 hφ ht _ iha hbd1 hbd2 =>
        .fhcom hne hφ1 hφ
          (fun τ s hτ => by rw [DSub.comp_assoc]; exact (ht τ s hτ).2)
          iha
          (fun τ hτ => by rw [DSub.comp_assoc]; exact (hbd1 τ hτ).2)
          (fun τ hτ => by rw [DSub.comp_assoc]; exact (hbd2 τ hτ).2))
      (fun _ ih' hexp =>
        .coh_exp ih' fun τ => by
          obtain ⟨w1, w2, hs1, hs2, _, ihw1, _, ihw2⟩ := hexp τ
          rw [DSub.comp_assoc]
          exact .mk hs1 hs2 ihw1 ihw2)
      (fun _ ih => .sym ih)
      (fun _ _ ih1 ih2 => .trans ih1 ih2)
      h

theorem perValid_susp {S : Sig} {d : Nat} {RA : CubPer d} (hA : PerValid S RA) :
    PerValid S (SuspPer S RA) where
  sym h := h.sym
  trans h1 h2 := h1.trans h2
  res τ h := h.res hA τ
  coh_exp h' hexp := SuspRel.coh_exp h' fun τ =>
    let ⟨_, _, hs1, hs2, hu1, hu2⟩ := hexp τ
    .mk hs1 hs2 hu1 hu2

theorem TruncRel.refl_left {S : Sig} {d k : Nat} {RA : CubPer d} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : TruncRel S RA ψ t1 t2) : TruncRel S RA ψ t1 t1 := h.trans h.sym

theorem TruncRel.refl_right {S : Sig} {d k : Nat} {RA : CubPer d} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : TruncRel S RA ψ t1 t2) : TruncRel S RA ψ t2 t2 := h.sym.trans h

theorem TruncRel.res {S : Sig} {d : Nat} {RA : CubPer d} (hA : PerValid S RA)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} (h : TruncRel S RA ψ t1 t2)
    {m : Nat} (τ : DSub m k) : TruncRel S RA (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ) := by
  revert m τ
  refine TruncRel.ind
    (fun {k} ψ t1 t2 => ∀ {m : Nat} (τ : DSub m k), TruncRel S RA (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ))
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ ψ a1 a2 ha _ τ
    exact .inTrunc (hA.res τ ha)
  · intro _ ψ x1 x2 y1 y2 i _ ihx _ ihy _ τ
    simp only [Tm.dsubst, Dim.subst]
    cases τ i with
    | zero =>
        refine .coh_exp (ihx τ) fun ρ => ?_
        have h1 := (ihx (DSub.comp ρ τ)).refl_left
        have h2 := (ihx (DSub.comp ρ τ)).refl_right
        rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
        exact .mk (.single (.squash_zero _ _)) (.single (.squash_zero _ _)) h1 h2
    | one =>
        refine .coh_exp (ihy τ) fun ρ => ?_
        have h1 := (ihy (DSub.comp ρ τ)).refl_left
        have h2 := (ihy (DSub.comp ρ τ)).refl_right
        rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
        exact .mk (.single (.squash_one _ _)) (.single (.squash_one _ _)) h1 h2
    | var j => exact .squash j (ihx τ) (ihy τ)
  · intro k ψ A1 A2 r r' φ1 φ2 t1 t2 a1 a2 _ _ hφ ht _ iha hbd1 hbd2 m τ
    simp only [Tm.dsubst, Ty.dsubst]
    by_cases hrr : r.subst τ = r'.subst τ
    · refine .coh_exp (iha τ) fun {p} ρ => ?_
      have hrrρ : (r.subst τ).subst ρ = (r'.subst τ).subst ρ := congrArg (Dim.subst ρ) hrr
      have h1 := (iha (DSub.comp ρ τ)).refl_left
      have h2 := (iha (DSub.comp ρ τ)).refl_right
      rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
      exact .mk (.single (.fhcom_trunc_refl _ _ _ _ _ _ hrrρ))
        (.single (.fhcom_trunc_refl _ _ _ _ _ _ hrrρ)) h1 h2
    · cases hφτ : cofEvalId (φ1.dsubst τ) with
      | true =>
          have hsat1 : CofSat τ φ1 := by
            have h0 := (cofSatBool_iff DSub.id (φ1.dsubst τ)).mp hφτ
            rwa [cofSat_dsubst, DSub.id_comp] at h0
          have ht12 : TruncRel S RA (DSub.comp τ ψ) ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
            rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single_ext, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single_ext]
            exact (ht τ (r'.subst τ) hsat1).1
          refine .coh_exp ht12 fun {p} ρ => ?_
          have hsat1ρ : CofSat (DSub.comp ρ τ) φ1 := cofSat_mono ρ τ φ1 hsat1
          have hsat2ρ : CofSat (DSub.comp ρ τ) φ2 := (hφ (DSub.comp ρ τ)).mp hsat1ρ
          by_cases hrrρ : (r.subst τ).subst ρ = (r'.subst τ).subst ρ
          · have heqR : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
              simpa only [Dim.subst_comp] using hrrρ
            have h1eq : ((t1.dsubst1 r').dsubst τ).dsubst ρ = (t1.dsubst1 r).dsubst (DSub.comp ρ τ) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_comp_single_ext, ← heqR, ← dsub_comp_single_ext]
            have h2eq : ((t2.dsubst1 r').dsubst τ).dsubst ρ = (t2.dsubst1 r).dsubst (DSub.comp ρ τ) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_comp_single_ext, ← heqR, ← dsub_comp_single_ext]
            refine .mk (.single (.fhcom_trunc_refl _ _ _ _ _ _ hrrρ))
              (.single (.fhcom_trunc_refl _ _ _ _ _ _ hrrρ)) ?_ ?_
            · rw [h1eq, Tm.dsubst_comp, DSub.comp_assoc]; exact (hbd1 (DSub.comp ρ τ) hsat1ρ).1.sym
            · rw [h2eq, Tm.dsubst_comp, DSub.comp_assoc]; exact (hbd2 (DSub.comp ρ τ) hsat1ρ).1.sym
          · have hc1 : cofEvalId ((φ1.dsubst τ).dsubst ρ) = true := by
              apply (cofSatBool_iff DSub.id _).mpr
              rw [cofSat_dsubst, cofSat_dsubst, DSub.id_comp]; exact hsat1ρ
            have hc2 : cofEvalId ((φ2.dsubst τ).dsubst ρ) = true := by
              apply (cofSatBool_iff DSub.id _).mpr
              rw [cofSat_dsubst, cofSat_dsubst, DSub.id_comp]; exact hsat2ρ
            have hs1_eq : ((t1.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)).dsubst1 ((r'.subst τ).subst ρ) =
                ((t1.dsubst1 r').dsubst τ).dsubst ρ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_single_subst_lift, ← DSub.comp_assoc, dsub_single_subst_lift]
            have hs2_eq : ((t2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)).dsubst1 ((r'.subst τ).subst ρ) =
                ((t2.dsubst1 r').dsubst τ).dsubst ρ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_single_subst_lift, ← DSub.comp_assoc, dsub_single_subst_lift]
            have htr : TruncRel S RA (DSub.comp ρ (DSub.comp τ ψ))
                (((t1.dsubst1 r').dsubst τ).dsubst ρ) (((t2.dsubst1 r').dsubst τ).dsubst ρ) := by
              have h0 := (ht (DSub.comp ρ τ) (r'.subst (DSub.comp ρ τ)) hsat1ρ).1
              rw [← dsub_comp_single_ext, ← DSub.comp_assoc] at h0
              simpa only [Tm.dsubst1, Tm.dsubst_comp, ← DSub.comp_assoc] using h0
            refine .mk ?_ ?_ htr.refl_left htr.refl_right
            · rw [← hs1_eq]; exact .single (.fhcom_trunc_face _ _ _ _ _ _ hrrρ hc1)
            · rw [← hs2_eq]; exact .single (.fhcom_trunc_face _ _ _ _ _ _ hrrρ hc2)
      | false =>
          refine .fhcom hrr hφτ (fun ρ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
            (fun ρ s hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst_comp, Tm.dsubst_comp, dsubExt_comp_lift, DSub.comp_assoc]
              exact (ht (DSub.comp ρ τ) s hρ).1)
            (iha τ)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
                ← DSub.comp_assoc, dsub_single_subst_lift, DSub.comp_assoc, DSub.comp_assoc]
              simpa only [Tm.dsubst1, Tm.dsubst_comp] using (hbd1 (DSub.comp ρ τ) hρ).1)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
                ← DSub.comp_assoc, dsub_single_subst_lift, DSub.comp_assoc, DSub.comp_assoc]
              simpa only [Tm.dsubst1, Tm.dsubst_comp] using (hbd2 (DSub.comp ρ τ) hρ).1)
  · intro k ψ t1 t2 t1' t2' _ ih12' hexp m τ
    refine .coh_exp (ih12' τ) fun ρ => ?_
    obtain ⟨u1, u2, hs1, hs2, hu1, _, hu2, _⟩ := hexp (DSub.comp ρ τ)
    rw [← Tm.dsubst_comp] at hs1 hs2
    rw [← Tm.dsubst_comp, ← DSub.comp_assoc] at hu1 hu2
    exact .mk hs1 hs2 hu1 hu2
  · intro _ _ _ _ _ ih _ τ; exact .sym (ih τ)
  · intro _ _ _ _ _ _ _ ih1 ih2 _ τ; exact .trans (ih1 τ) (ih2 τ)

theorem truncPer_res {S : Sig} {k d : Nat} (RA : CubPer d) (σ : DSub k d) :
    (TruncPer S RA).res σ = TruncPer S (RA.res σ) := by
  ext m ψ t1 t2
  simp only [CubPer.res_rel, TruncPer]
  constructor
  · intro h
    have hgen : ∀ {p : Nat} {ρ : DSub p d} {u1 u2 : Tm p 0},
        TruncRel S RA ρ u1 u2 → ∀ (ψ' : DSub p k), ρ = DSub.comp ψ' σ →
        TruncRel S (RA.res σ) ψ' u1 u2 := by
      intro p ρ u1 u2 h0
      refine TruncRel.ind
        (fun {p} ρ u1 u2 => ∀ (ψ' : DSub p k), ρ = DSub.comp ψ' σ → TruncRel S (RA.res σ) ψ' u1 u2)
        (fun ha ψ' hρ => by subst hρ; exact .inTrunc ha)
        (fun i _ ihx _ ihy ψ' hρ => .squash i (ihx ψ' hρ) (ihy ψ' hρ))
        (fun hne hφ1 hφ ht _ iha hbd1 hbd2 ψ' hρ => by
          subst hρ
          refine .fhcom hne hφ1 hφ
            (fun τ s hτ => (ht τ s hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (iha ψ' rfl)
            (fun τ hτ => (hbd1 τ hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ hτ => (hbd2 τ hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ)))
        (fun _ ih' hexp ψ' hρ => by
          subst hρ
          refine .coh_exp (ih' ψ' rfl) fun τ => ?_
          obtain ⟨w1, w2, hs1, hs2, _, ihw1, _, ihw2⟩ := hexp τ
          exact .mk hs1 hs2 (ihw1 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (ihw2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ)))
        (fun _ ih ψ' hρ => .sym (ih ψ' hρ))
        (fun _ _ ih1 ih2 ψ' hρ => .trans (ih1 ψ' hρ) (ih2 ψ' hρ))
        h0
    exact hgen h ψ rfl
  · intro h
    refine TruncRel.ind
      (fun {p} ψ' u1 u2 => TruncRel S RA (DSub.comp ψ' σ) u1 u2)
      (fun ha => .inTrunc ha)
      (fun i _ ihx _ ihy => .squash i ihx ihy)
      (fun hne hφ1 hφ ht _ iha hbd1 hbd2 =>
        .fhcom hne hφ1 hφ
          (fun τ s hτ => by rw [DSub.comp_assoc]; exact (ht τ s hτ).2)
          iha
          (fun τ hτ => by rw [DSub.comp_assoc]; exact (hbd1 τ hτ).2)
          (fun τ hτ => by rw [DSub.comp_assoc]; exact (hbd2 τ hτ).2))
      (fun _ ih' hexp =>
        .coh_exp ih' fun τ => by
          obtain ⟨w1, w2, hs1, hs2, _, ihw1, _, ihw2⟩ := hexp τ
          rw [DSub.comp_assoc]
          exact .mk hs1 hs2 ihw1 ihw2)
      (fun _ ih => .sym ih)
      (fun _ _ ih1 ih2 => .trans ih1 ih2)
      h

theorem perValid_trunc {S : Sig} {d : Nat} {RA : CubPer d} (hA : PerValid S RA) :
    PerValid S (TruncPer S RA) where
  sym h := h.sym
  trans h1 h2 := h1.trans h2
  res τ h := h.res hA τ
  coh_exp h' hexp := TruncRel.coh_exp h' fun τ =>
    let ⟨_, _, hs1, hs2, hu1, hu2⟩ := hexp τ
    .mk hs1 hs2 hu1 hu2

theorem perValid_list {S : Sig} {d : Nat} {RA : CubPer d} (hA : PerValid S RA) :
    PerValid S (ListPer S RA) where
  sym := fun ⟨n, h⟩ => ⟨n, (perValid_listPerN n hA).sym h⟩
  trans := fun ⟨n1, h12⟩ ⟨n2, h23⟩ => by
    have heq := listPerN_det_mid h12 h23
    subst heq
    exact ⟨n1, (perValid_listPerN n1 hA).trans h12 h23⟩
  res := fun σ ⟨n, h⟩ => ⟨n, (perValid_listPerN n hA).res σ h⟩
  coh_exp := fun ⟨n, h'⟩ hexp => by
    refine ⟨n, (perValid_listPerN n hA).coh_exp h' fun τ => ?_⟩
    obtain ⟨u1, u2, hs1, hs2, ⟨n1, hr1⟩, ⟨n2, hr2⟩⟩ := hexp τ
    have heq1 : n1 = n := listPerN_det_right hr1 ((perValid_listPerN n hA).res τ ((perValid_listPerN n hA).refl_left h'))
    have heq2 : n2 = n := listPerN_det_right hr2 ((perValid_listPerN n hA).res τ ((perValid_listPerN n hA).refl_right h'))
    subst heq1; subst heq2
    exact ⟨u1, u2, hs1, hs2, hr1, hr2⟩

theorem perValid_sum {S : Sig} {d : Nat} {RA RB : CubPer d}
    (hA : PerValid S RA) (hB : PerValid S RB) : PerValid S (SumPer S RA RB) where
  sym h := by
    rcases h with ⟨a1, a2, ha, hst⟩ | ⟨b1, b2, hb, hst⟩
    · refine Or.inl ⟨a2, a1, hA.sym ha, fun τ => ?_⟩
      obtain ⟨v1, v2, hs1, hs2, hv1, hv2⟩ := hst τ
      exact ⟨v2, v1, hs2, hs1, hv2, hv1⟩
    · refine Or.inr ⟨b2, b1, hB.sym hb, fun τ => ?_⟩
      obtain ⟨v1, v2, hs1, hs2, hv1, hv2⟩ := hst τ
      exact ⟨v2, v1, hs2, hs1, hv2, hv1⟩
  trans h12 h23 := by
    rcases h12 with ⟨a1, a2, ha12, hst12⟩ | ⟨b1, b2, hb12, hst12⟩
    · rcases h23 with ⟨a2', a3, ha23, hst23⟩ | ⟨_, _, _, hst23⟩
      · obtain ⟨_, v2, _, hs2, _, hv2⟩ := hst12 DSub.id
        obtain ⟨v2', _, hs2', _, hv2', _⟩ := hst23 DSub.id
        cases steps_det_nf hs2 hs2' not_step_inl not_step_inl
        rw [DSub.id_comp, Tm.dsubst_id] at hv2 hv2'
        have ha2_eq := hA.trans (hA.sym hv2) hv2'
        refine Or.inl ⟨a1, a3, hA.trans ha12 (hA.trans ha2_eq ha23), fun τ => ?_⟩
        obtain ⟨v1, _, hs1, _, hv1, _⟩ := hst12 τ
        obtain ⟨_, v3, _, hs3, _, hv3⟩ := hst23 τ
        exact ⟨v1, v3, hs1, hs3, hv1, hv3⟩
      · obtain ⟨_, _, _, hs2, _, _⟩ := hst12 DSub.id
        obtain ⟨_, _, hs2', _, _, _⟩ := hst23 DSub.id
        cases steps_det_nf hs2 hs2' not_step_inl not_step_inr
    · rcases h23 with ⟨_, _, _, hst23⟩ | ⟨b2', b3, hb23, hst23⟩
      · obtain ⟨_, _, _, hs2, _, _⟩ := hst12 DSub.id
        obtain ⟨_, _, hs2', _, _, _⟩ := hst23 DSub.id
        cases steps_det_nf hs2 hs2' not_step_inr not_step_inl
      · obtain ⟨_, v2, _, hs2, _, hv2⟩ := hst12 DSub.id
        obtain ⟨v2', _, hs2', _, hv2', _⟩ := hst23 DSub.id
        cases steps_det_nf hs2 hs2' not_step_inr not_step_inr
        rw [DSub.id_comp, Tm.dsubst_id] at hv2 hv2'
        have hb2_eq := hB.trans (hB.sym hv2) hv2'
        refine Or.inr ⟨b1, b3, hB.trans hb12 (hB.trans hb2_eq hb23), fun τ => ?_⟩
        obtain ⟨v1, _, hs1, _, hv1, _⟩ := hst12 τ
        obtain ⟨_, v3, _, hs3, _, hv3⟩ := hst23 τ
        exact ⟨v1, v3, hs1, hs3, hv1, hv3⟩
  res σ h := by
    rcases h with ⟨a1, a2, ha, hst⟩ | ⟨b1, b2, hb, hst⟩
    · refine Or.inl ⟨a1.dsubst σ, a2.dsubst σ, hA.res σ ha, fun τ => ?_⟩
      obtain ⟨v1, v2, hs1, hs2, hv1, hv2⟩ := hst (DSub.comp τ σ)
      rw [← Tm.dsubst_comp] at hs1 hs2
      rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at hv1 hv2
      exact ⟨v1, v2, hs1, hs2, hv1, hv2⟩
    · refine Or.inr ⟨b1.dsubst σ, b2.dsubst σ, hB.res σ hb, fun τ => ?_⟩
      obtain ⟨v1, v2, hs1, hs2, hv1, hv2⟩ := hst (DSub.comp τ σ)
      rw [← Tm.dsubst_comp] at hs1 hs2
      rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at hv1 hv2
      exact ⟨v1, v2, hs1, hs2, hv1, hv2⟩
  coh_exp {k ψ t1 t2 t1' t2'} h' hexp := by
    rcases h' with ⟨a1', a2', ha', hst'⟩ | ⟨b1', b2', hb', hst'⟩
    · refine Or.inl ⟨a1', a2', ha', fun τ => ?_⟩
      obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
      obtain ⟨w1', w2', hsw1', hsw2', hw1', hw2'⟩ := hst' τ
      have hl1 : ∃ v1, Steps S u1 (.inl v1) ∧ RA.rel (DSub.comp τ ψ) v1 (a1'.dsubst τ) := by
        rcases hr1 with ⟨c1, c1', hc, hstc⟩ | ⟨_, _, _, hstc⟩
        · obtain ⟨v1, w1'', hsu1, hsw1'', hv1c, hwc'⟩ := hstc DSub.id
          rw [Tm.dsubst_id] at hsu1 hsw1''
          rw [DSub.id_comp, Tm.dsubst_id] at hv1c hwc'
          cases steps_det_nf hsw1' hsw1'' not_step_inl not_step_inl
          exact ⟨v1, hsu1, hA.trans hv1c (hA.trans hc (hA.trans (hA.sym hwc') hw1'))⟩
        · obtain ⟨_, w1'', _, hsw1'', _, _⟩ := hstc DSub.id
          rw [Tm.dsubst_id] at hsw1''
          cases steps_det_nf hsw1' hsw1'' not_step_inl not_step_inr
      have hl2 : ∃ v2, Steps S u2 (.inl v2) ∧ RA.rel (DSub.comp τ ψ) v2 (a2'.dsubst τ) := by
        rcases hr2 with ⟨c2, c2', hc, hstc⟩ | ⟨_, _, _, hstc⟩
        · obtain ⟨v2, w2'', hsu2, hsw2'', hv2c, hwc'⟩ := hstc DSub.id
          rw [Tm.dsubst_id] at hsu2 hsw2''
          rw [DSub.id_comp, Tm.dsubst_id] at hv2c hwc'
          cases steps_det_nf hsw2' hsw2'' not_step_inl not_step_inl
          exact ⟨v2, hsu2, hA.trans hv2c (hA.trans hc (hA.trans (hA.sym hwc') hw2'))⟩
        · obtain ⟨_, w2'', _, hsw2'', _, _⟩ := hstc DSub.id
          rw [Tm.dsubst_id] at hsw2''
          cases steps_det_nf hsw2' hsw2'' not_step_inl not_step_inr
      obtain ⟨v1, hsu1, hv1⟩ := hl1
      obtain ⟨v2, hsu2, hv2⟩ := hl2
      exact ⟨v1, v2, hs1.trans hsu1, hs2.trans hsu2, hv1, hv2⟩
    · refine Or.inr ⟨b1', b2', hb', fun τ => ?_⟩
      obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
      obtain ⟨w1', w2', hsw1', hsw2', hw1', hw2'⟩ := hst' τ
      have hl1 : ∃ v1, Steps S u1 (.inr v1) ∧ RB.rel (DSub.comp τ ψ) v1 (b1'.dsubst τ) := by
        rcases hr1 with ⟨_, _, _, hstc⟩ | ⟨c1, c1', hc, hstc⟩
        · obtain ⟨_, w1'', _, hsw1'', _, _⟩ := hstc DSub.id
          rw [Tm.dsubst_id] at hsw1''
          cases steps_det_nf hsw1' hsw1'' not_step_inr not_step_inl
        · obtain ⟨v1, w1'', hsu1, hsw1'', hv1c, hwc'⟩ := hstc DSub.id
          rw [Tm.dsubst_id] at hsu1 hsw1''
          rw [DSub.id_comp, Tm.dsubst_id] at hv1c hwc'
          cases steps_det_nf hsw1' hsw1'' not_step_inr not_step_inr
          exact ⟨v1, hsu1, hB.trans hv1c (hB.trans hc (hB.trans (hB.sym hwc') hw1'))⟩
      have hl2 : ∃ v2, Steps S u2 (.inr v2) ∧ RB.rel (DSub.comp τ ψ) v2 (b2'.dsubst τ) := by
        rcases hr2 with ⟨_, _, _, hstc⟩ | ⟨c2, c2', hc, hstc⟩
        · obtain ⟨_, w2'', _, hsw2'', _, _⟩ := hstc DSub.id
          rw [Tm.dsubst_id] at hsw2''
          cases steps_det_nf hsw2' hsw2'' not_step_inr not_step_inl
        · obtain ⟨v2, w2'', hsu2, hsw2'', hv2c, hwc'⟩ := hstc DSub.id
          rw [Tm.dsubst_id] at hsu2 hsw2''
          rw [DSub.id_comp, Tm.dsubst_id] at hv2c hwc'
          cases steps_det_nf hsw2' hsw2'' not_step_inr not_step_inr
          exact ⟨v2, hsu2, hB.trans hv2c (hB.trans hc (hB.trans (hB.sym hwc') hw2'))⟩
      obtain ⟨v1, hsu1, hv1⟩ := hl1
      obtain ⟨v2, hsu2, hv2⟩ := hl2
      exact ⟨v1, v2, hs1.trans hsu1, hs2.trans hsu2, hv1, hv2⟩

theorem perValid_pi {S : Sig} {d : Nat} {RA : CubPer d} {RB : FamPer d}
    (hA : PerValid S RA)
    (hBvalid : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1))
    (hBeq : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2) :
    PerValid S (PiPer RA RB) where
  sym {k ψ f1 f2} h {m} τ a1 a2 ha := by
    have hBv := hBvalid ha
    have hEq := hBeq ha
    have h1 := h τ a2 a1 (hA.sym ha)
    have h2 : (RB.at (DSub.comp τ ψ) a2).rel DSub.id (.app (f1.dsubst τ) a2) (.app (f2.dsubst τ) a1) := by
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h1
    rw [← hEq] at h2
    have h3 := hBv.sym h2
    simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h3
  trans {k ψ f1 f2 f3} h12 h23 {m} τ a1 a2 ha := by
    have hBv := hBvalid ha
    have hEq := hBeq ha
    have h1 : (RB.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h12 τ a1 a2 ha
    have h2 : (RB.at (DSub.comp τ ψ) a2).rel DSub.id (.app (f2.dsubst τ) a2) (.app (f3.dsubst τ) a2) := by
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h23 τ a2 a2 (hA.refl_right ha)
    rw [← hEq] at h2
    have h3 := hBv.trans h1 h2
    simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h3
  res {m k ψ f1 f2} σ h {p} τ a1 a2 ha := by
    rw [Tm.dsubst_comp, Tm.dsubst_comp]
    rw [DSub.comp_assoc] at ha ⊢
    exact h (DSub.comp τ σ) a1 a2 ha
  coh_exp {k ψ f1 f2 f1' f2'} h' hexp {m} τ a1 a2 ha := by
    have hBv := hBvalid ha
    have htarget : (RB.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1'.dsubst τ) a1) (.app (f2'.dsubst τ) a2) := by
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h' τ a1 a2 ha
    have hres : (RB.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
      refine hBv.coh_exp htarget (fun σ => ?_)
      obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp (DSub.comp σ τ)
      rw [← Tm.dsubst_comp] at hs1 hs2
      have haσ1 : RA.rel (DSub.comp (DSub.comp σ τ) ψ) (a1.dsubst σ) (a1.dsubst σ) := by
        rw [← DSub.comp_assoc]; exact hA.res σ (hA.refl_left ha)
      have haσ2 : RA.rel (DSub.comp (DSub.comp σ τ) ψ) (a2.dsubst σ) (a2.dsubst σ) := by
        rw [← DSub.comp_assoc]; exact hA.res σ (hA.refl_right ha)
      have h1 := hr1 DSub.id (a1.dsubst σ) (a1.dsubst σ) (by rw [DSub.id_comp]; exact haσ1)
      have h2 := hr2 DSub.id (a2.dsubst σ) (a2.dsubst σ) (by rw [DSub.id_comp]; exact haσ2)
      rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id, ← Tm.dsubst_comp] at h1 h2
      have haσ : RA.rel (DSub.comp (DSub.comp σ τ) ψ) (a1.dsubst σ) (a2.dsubst σ) := by
        rw [← DSub.comp_assoc]; exact hA.res σ ha
      have hEqσ := hBeq haσ
      have h2' : (RB.at (DSub.comp (DSub.comp σ τ) ψ) (a2.dsubst σ)).rel DSub.id
          (.app u2 (a2.dsubst σ)) (.app ((f2'.dsubst τ).dsubst σ) (a2.dsubst σ)) := by
        simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h2
      rw [← hEqσ] at h2'
      refine ⟨.app u1 (a1.dsubst σ), .app u2 (a2.dsubst σ),
        steps_app hs1, steps_app hs2, ?_, ?_⟩
      · simpa only [FamPer.at_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst] using h1
      · simpa only [FamPer.at_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst, DSub.id_comp, Tm.dsubst_id] using h2'
    simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hres

theorem perValid_arrow {S : Sig} {d : Nat} {RA RB : CubPer d}
    (hA : PerValid S RA) (hB : PerValid S RB) :
    PerValid S (PiPer RA ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩) := by
  refine perValid_pi hA (fun {k ψ a1 _} _ => ?_) (fun {k ψ a1 a2} _ => ?_)
  · have hEq : (FamPer.mk fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2).at ψ a1 = RB.res ψ := by
      ext m τ t1 t2; rfl
    rw [hEq]; exact hB.res_valid ψ
  · ext m τ t1 t2; rfl

theorem perValid_sigma {S : Sig} {d : Nat} {RA : CubPer d} {RB : FamPer d}
    (hA : PerValid S RA)
    (hBvalid : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1))
    (hBeq : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2) :
    PerValid S (SigmaPer RA RB) where
  sym {k ψ p1 p2} h := by
    have hBv := hBvalid h.1
    have hEq := hBeq h.1
    have hs : (RB.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h.2
    have hs' := hBv.sym hs
    rw [hEq] at hs'
    exact ⟨hA.sym h.1, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs'⟩
  trans {k ψ p1 p2 p3} h12 h23 := by
    have hBv := hBvalid h12.1
    have hEq := hBeq h12.1
    have hs1 : (RB.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h12.2
    have hs2 : (RB.at ψ (.fst p2)).rel DSub.id (.snd p2) (.snd p3) := by
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h23.2
    rw [← hEq] at hs2
    exact ⟨hA.trans h12.1 h23.1,
      by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hBv.trans hs1 hs2⟩
  res {m k ψ p1 p2} σ h := by
    have hBv := hBvalid h.1
    have hs : (RB.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h.2
    have hs' := hBv.res σ hs
    exact ⟨hA.res σ h.1, by simpa only [FamPer.at_rel, DSub.comp_id, Tm.dsubst] using hs'⟩
  coh_exp {k ψ p1 p2 p1' p2'} h' hexp := by
    have hfst : RA.rel ψ (.fst p1) (.fst p2) :=
      hA.coh_exp h'.1 (fun τ => by
        obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
        exact ⟨.fst u1, .fst u2, steps_fst hs1, steps_fst hs2, hr1.1, hr2.1⟩)
    have hfst1 : RA.rel ψ (.fst p1) (.fst p1') :=
      hA.coh_exp_left (hA.refl_left h'.1) (fun τ => by
        obtain ⟨u1, _, hs1, _, hr1, _⟩ := hexp τ
        exact ⟨.fst u1, steps_fst hs1, hr1.1⟩)
    have hBv := hBvalid hfst1
    have hEq := hBeq hfst1
    have htarget : (RB.at ψ (.fst p1)).rel DSub.id (.snd p1') (.snd p2') := by
      have ht : (RB.at ψ (.fst p1')).rel DSub.id (.snd p1') (.snd p2') := by
        simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h'.2
      rwa [← hEq] at ht
    have hsnd : (RB.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
      refine hBv.coh_exp htarget (fun τ => ?_)
      obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
      have h1 : (RB.at (DSub.comp τ ψ) (.fst u1)).rel DSub.id (.snd u1) (.snd (p1'.dsubst τ)) := by
        simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hr1.2
      have h2 : (RB.at (DSub.comp τ ψ) (.fst u2)).rel DSub.id (.snd u2) (.snd (p2'.dsubst τ)) := by
        simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hr2.2
      have hEq1 := hBeq hr1.1
      have hEq2 := hBeq hr2.1
      have hEq1' := hBeq (hA.res τ hfst1)
      have hEq2' := hBeq (hA.res τ h'.1)
      simp only [Tm.dsubst] at hEq1' hEq2'
      rw [hEq1, ← hEq1'] at h1
      rw [hEq2, ← hEq2', ← hEq1'] at h2
      refine ⟨.snd u1, .snd u2, steps_snd hs1, steps_snd hs2, ?_, ?_⟩
      · simpa only [FamPer.at_rel, DSub.id_comp, DSub.comp_id, Tm.dsubst_id, Tm.dsubst] using h1
      · simpa only [FamPer.at_rel, DSub.id_comp, DSub.comp_id, Tm.dsubst_id, Tm.dsubst] using h2
    exact ⟨hfst, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hsnd⟩

theorem perValid_pathP {S : Sig} {d : Nat} {RA : CubPer (d + 1)} {a0 a1 : Tm d 0}
    (hA : PerValid S RA) : PerValid S (PathPPer RA a0 a1) where
  sym {k ψ p1 p2} h := by
    obtain ⟨hp, h0, h1⟩ := h
    have hp0 := hp DSub.id .zero; rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at hp0
    have hp1 := hp DSub.id .one; rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at hp1
    exact ⟨fun τ r => hA.sym (hp τ r), hA.trans (hA.sym hp0) h0, hA.trans (hA.sym hp1) h1⟩
  trans h12 h23 :=
    ⟨fun τ r => hA.trans (h12.1 τ r) (h23.1 τ r), h12.2.1, h12.2.2⟩
  res {m k ψ p1 p2} σ h := by
    obtain ⟨hp, h0, h1⟩ := h
    refine ⟨fun τ r => ?_, ?_, ?_⟩
    · rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]
      exact hp (DSub.comp τ σ) r
    · have h0' := hA.res σ h0
      rw [dsubExt_comp] at h0'
      simpa only [Tm.dsubst, Dim.subst, Tm.dsubst_comp] using h0'
    · have h1' := hA.res σ h1
      rw [dsubExt_comp] at h1'
      simpa only [Tm.dsubst, Dim.subst, Tm.dsubst_comp] using h1'
  coh_exp {k ψ p1 p2 p1' p2'} h' hexp := by
    obtain ⟨hp', h0', h1'⟩ := h'
    have hall : ∀ {m : Nat} (τ : DSub m k) (r : Dim m),
        RA.rel (dsubExt (DSub.comp τ ψ) r) (.papp (p1.dsubst τ) r) (.papp (p2.dsubst τ) r) := by
      intro m τ r
      refine hA.coh_exp (hp' τ r) (fun σ => ?_)
      obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp (DSub.comp σ τ)
      rw [← Tm.dsubst_comp] at hs1 hs2
      have h1 := hr1.1 DSub.id (r.subst σ)
      have h2 := hr2.1 DSub.id (r.subst σ)
      rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id, ← Tm.dsubst_comp] at h1 h2
      rw [dsubExt_comp, DSub.comp_assoc]
      exact ⟨.papp u1 (r.subst σ), .papp u2 (r.subst σ),
        steps_papp hs1, steps_papp hs2, h1, h2⟩
    have h0 : RA.rel (dsubExt ψ .zero) (.papp p1 .zero) (a0.dsubst ψ) := by
      refine hA.coh_exp_left h0' (fun σ => ?_)
      obtain ⟨u1, _, hs1, _, hr1, _⟩ := hexp σ
      have h1 := hr1.1 DSub.id .zero
      rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h1
      rw [dsubExt_comp]
      exact ⟨.papp u1 .zero, steps_papp hs1, h1⟩
    have h1 : RA.rel (dsubExt ψ .one) (.papp p1 .one) (a1.dsubst ψ) := by
      refine hA.coh_exp_left h1' (fun σ => ?_)
      obtain ⟨u1, _, hs1, _, hr1, _⟩ := hexp σ
      have h1 := hr1.1 DSub.id .one
      rw [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h1
      rw [dsubExt_comp]
      exact ⟨.papp u1 .one, steps_papp hs1, h1⟩
    exact ⟨hall, h0, h1⟩

theorem IdRel.refl_left {S : Sig} {d k : Nat} {RA : CubPer d} {a0 a1 : Tm d 0}
    {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : IdRel S RA a0 a1 ψ t1 t2) : IdRel S RA a0 a1 ψ t1 t1 := h.trans h.sym

theorem IdRel.refl_right {S : Sig} {d k : Nat} {RA : CubPer d} {a0 a1 : Tm d 0}
    {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : IdRel S RA a0 a1 ψ t1 t2) : IdRel S RA a0 a1 ψ t2 t2 := h.sym.trans h

theorem IdRel.res {S : Sig} {d : Nat} {RA : CubPer d} (hA : PerValid S RA)
    {a0 a1 : Tm d 0} {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : IdRel S RA a0 a1 ψ t1 t2) {m : Nat} (τ : DSub m k) :
    IdRel S RA a0 a1 (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ) := by
  revert m τ
  refine IdRel.ind
    (fun {k} ψ t1 t2 => ∀ {m : Nat} (τ : DSub m k),
      IdRel S RA a0 a1 (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ))
    ?_ ?_ ?_ ?_ ?_ h
  · intro _ ψ φ1 φ2 p1 p2 hφ hp hconst _ τ
    have hPv : PerValid S (PathPPer RA.dshift a0 a1) := perValid_pathP (hA.res_valid DSub.shift)
    refine .idIn (fun ρ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
      (hPv.res τ hp) (fun ρ r hρ => ?_)
    rw [cofSat_dsubst] at hρ
    rw [Tm.dsubst_comp, DSub.comp_assoc]
    exact hconst (DSub.comp ρ τ) r hρ
  · intro k ψ A1 A2 x01 x11 x02 x12 r r' φ1 φ2 t1 t2 b1 b2 _ _ hx11 hx12 hφ ht _ ihb hbd1 hbd2 m τ
    simp only [Tm.dsubst, Ty.dsubst]
    by_cases hrr : r.subst τ = r'.subst τ
    · refine .coh_exp (ihb τ) fun {p} ρ => ?_
      have hrrρ : (r.subst τ).subst ρ = (r'.subst τ).subst ρ := congrArg (Dim.subst ρ) hrr
      have h1 := (ihb (DSub.comp ρ τ)).refl_left
      have h2 := (ihb (DSub.comp ρ τ)).refl_right
      rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
      exact .mk (.single (.fhcom_id_refl _ _ _ _ _ _ _ _ hrrρ))
        (.single (.fhcom_id_refl _ _ _ _ _ _ _ _ hrrρ)) h1 h2
    · cases hφτ : cofEvalId (φ1.dsubst τ) with
      | true =>
          have hsat1 : CofSat τ φ1 := by
            have h0 := (cofSatBool_iff DSub.id (φ1.dsubst τ)).mp hφτ
            rwa [cofSat_dsubst, DSub.id_comp] at h0
          have ht12 : IdRel S RA a0 a1 (DSub.comp τ ψ) ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
            rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single_ext, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single_ext]
            exact (ht τ (r'.subst τ) hsat1).1
          refine .coh_exp ht12 fun {p} ρ => ?_
          have hsat1ρ : CofSat (DSub.comp ρ τ) φ1 := cofSat_mono ρ τ φ1 hsat1
          have hsat2ρ : CofSat (DSub.comp ρ τ) φ2 := (hφ (DSub.comp ρ τ)).mp hsat1ρ
          by_cases hrrρ : (r.subst τ).subst ρ = (r'.subst τ).subst ρ
          · have heqR : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
              simpa only [Dim.subst_comp] using hrrρ
            have h1eq : ((t1.dsubst1 r').dsubst τ).dsubst ρ = (t1.dsubst1 r).dsubst (DSub.comp ρ τ) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_comp_single_ext, ← heqR, ← dsub_comp_single_ext]
            have h2eq : ((t2.dsubst1 r').dsubst τ).dsubst ρ = (t2.dsubst1 r).dsubst (DSub.comp ρ τ) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_comp_single_ext, ← heqR, ← dsub_comp_single_ext]
            refine .mk (.single (.fhcom_id_refl _ _ _ _ _ _ _ _ hrrρ))
              (.single (.fhcom_id_refl _ _ _ _ _ _ _ _ hrrρ)) ?_ ?_
            · rw [h1eq, Tm.dsubst_comp, DSub.comp_assoc]; exact (hbd1 (DSub.comp ρ τ) hsat1ρ).1.sym
            · rw [h2eq, Tm.dsubst_comp, DSub.comp_assoc]; exact (hbd2 (DSub.comp ρ τ) hsat1ρ).1.sym
          · have hc1 : cofEvalId ((φ1.dsubst τ).dsubst ρ) = true := by
              apply (cofSatBool_iff DSub.id _).mpr
              rw [cofSat_dsubst, cofSat_dsubst, DSub.id_comp]; exact hsat1ρ
            have hc2 : cofEvalId ((φ2.dsubst τ).dsubst ρ) = true := by
              apply (cofSatBool_iff DSub.id _).mpr
              rw [cofSat_dsubst, cofSat_dsubst, DSub.id_comp]; exact hsat2ρ
            have hs1_eq : ((t1.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)).dsubst1 ((r'.subst τ).subst ρ) =
                ((t1.dsubst1 r').dsubst τ).dsubst ρ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_single_subst_lift, ← DSub.comp_assoc, dsub_single_subst_lift]
            have hs2_eq : ((t2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)).dsubst1 ((r'.subst τ).subst ρ) =
                ((t2.dsubst1 r').dsubst τ).dsubst ρ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_single_subst_lift, ← DSub.comp_assoc, dsub_single_subst_lift]
            have htr : IdRel S RA a0 a1 (DSub.comp ρ (DSub.comp τ ψ))
                (((t1.dsubst1 r').dsubst τ).dsubst ρ) (((t2.dsubst1 r').dsubst τ).dsubst ρ) := by
              have h0 := (ht (DSub.comp ρ τ) (r'.subst (DSub.comp ρ τ)) hsat1ρ).1
              rw [← dsub_comp_single_ext, ← DSub.comp_assoc] at h0
              simpa only [Tm.dsubst1, Tm.dsubst_comp, ← DSub.comp_assoc] using h0
            refine .mk ?_ ?_ htr.refl_left htr.refl_right
            · rw [← hs1_eq]; exact .single (.fhcom_id_face _ _ _ _ _ _ _ _ hrrρ hc1)
            · rw [← hs2_eq]; exact .single (.fhcom_id_face _ _ _ _ _ _ _ _ hrrρ hc2)
      | false =>
          refine .fhcom hrr hφτ
            (by simpa only [Tm.dsubst_comp] using hA.res τ hx11)
            (by simpa only [Tm.dsubst_comp] using hA.res τ hx12)
            (fun ρ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
            (fun ρ s hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst_comp, Tm.dsubst_comp, dsubExt_comp_lift, DSub.comp_assoc]
              exact (ht (DSub.comp ρ τ) s hρ).1)
            (ihb τ)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
                ← DSub.comp_assoc, dsub_single_subst_lift, DSub.comp_assoc, DSub.comp_assoc]
              simpa only [Tm.dsubst1, Tm.dsubst_comp] using (hbd1 (DSub.comp ρ τ) hρ).1)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
                ← DSub.comp_assoc, dsub_single_subst_lift, DSub.comp_assoc, DSub.comp_assoc]
              simpa only [Tm.dsubst1, Tm.dsubst_comp] using (hbd2 (DSub.comp ρ τ) hρ).1)
  · intro k ψ t1 t2 t1' t2' _ ih12' hexp m τ
    refine .coh_exp (ih12' τ) fun ρ => ?_
    obtain ⟨u1, u2, hs1, hs2, hu1, _, hu2, _⟩ := hexp (DSub.comp ρ τ)
    rw [← Tm.dsubst_comp] at hs1 hs2
    rw [← Tm.dsubst_comp, ← DSub.comp_assoc] at hu1 hu2
    exact .mk hs1 hs2 hu1 hu2
  · intro _ _ _ _ _ ih _ τ; exact .sym (ih τ)
  · intro _ _ _ _ _ _ _ ih1 ih2 _ τ; exact .trans (ih1 τ) (ih2 τ)

theorem idPer_res {S : Sig} {k d : Nat} (RA : CubPer d) (a0 a1 : Tm d 0) (σ : DSub k d) :
    (IdPer S RA a0 a1).res σ = IdPer S (RA.res σ) (a0.dsubst σ) (a1.dsubst σ) := by
  ext m ψ t1 t2
  simp only [CubPer.res_rel, IdPer]
  constructor
  · intro h
    have hgen : ∀ {p : Nat} {ρ : DSub p d} {u1 u2 : Tm p 0},
        IdRel S RA a0 a1 ρ u1 u2 → ∀ (ψ' : DSub p k), ρ = DSub.comp ψ' σ →
        IdRel S (RA.res σ) (a0.dsubst σ) (a1.dsubst σ) ψ' u1 u2 := by
      intro p ρ u1 u2 h0
      refine IdRel.ind
        (fun {p} ρ u1 u2 => ∀ (ψ' : DSub p k), ρ = DSub.comp ψ' σ →
          IdRel S (RA.res σ) (a0.dsubst σ) (a1.dsubst σ) ψ' u1 u2)
        (fun {_ _ _ _ p1 p2} hφ hp hconst ψ' hρ => by
          subst hρ
          have hp' : (PathPPer (RA.res σ).dshift (a0.dsubst σ) (a1.dsubst σ)).rel ψ' p1 p2 := by
            rw [← pathPPer_dshift_res]; exact hp
          refine .idIn hφ hp' fun τ r hτ => ?_
          rw [CubPer.res_rel, Tm.dsubst_comp, ← DSub.comp_assoc]
          exact hconst τ r hτ)
        (fun hne hφ1 hx11 hx12 hφ ht _ ihb hbd1 hbd2 ψ' hρ => by
          subst hρ
          refine .fhcom hne hφ1
            (by rw [CubPer.res_rel, Tm.dsubst_comp]; exact hx11)
            (by rw [CubPer.res_rel, Tm.dsubst_comp]; exact hx12)
            hφ
            (fun τ s hτ => (ht τ s hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (ihb ψ' rfl)
            (fun τ hτ => (hbd1 τ hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ hτ => (hbd2 τ hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ)))
        (fun _ ih' hexp ψ' hρ => by
          subst hρ
          refine .coh_exp (ih' ψ' rfl) fun τ => ?_
          obtain ⟨w1, w2, hs1, hs2, _, ihw1, _, ihw2⟩ := hexp τ
          exact .mk hs1 hs2 (ihw1 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (ihw2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ)))
        (fun _ ih ψ' hρ => .sym (ih ψ' hρ))
        (fun _ _ ih1 ih2 ψ' hρ => .trans (ih1 ψ' hρ) (ih2 ψ' hρ))
        h0
    exact hgen h ψ rfl
  · intro h
    refine IdRel.ind
      (fun {p} ψ' u1 u2 => IdRel S RA a0 a1 (DSub.comp ψ' σ) u1 u2)
      (fun {_ ψ' _ _ p1 p2} hφ hp hconst => by
        have hp' : (PathPPer RA.dshift a0 a1).rel (DSub.comp ψ' σ) p1 p2 := by
          change ((PathPPer RA.dshift a0 a1).res σ).rel ψ' p1 p2
          rwa [pathPPer_dshift_res]
        refine .idIn hφ hp' fun τ r hτ => ?_
        have h0 := hconst τ r hτ
        rw [CubPer.res_rel, Tm.dsubst_comp, ← DSub.comp_assoc] at h0
        exact h0)
      (fun hne hφ1 hx11 hx12 hφ ht _ ihb hbd1 hbd2 =>
        .fhcom hne hφ1
          (by rw [CubPer.res_rel, Tm.dsubst_comp] at hx11; exact hx11)
          (by rw [CubPer.res_rel, Tm.dsubst_comp] at hx12; exact hx12)
          hφ
          (fun τ s hτ => by rw [DSub.comp_assoc]; exact (ht τ s hτ).2)
          ihb
          (fun τ hτ => by rw [DSub.comp_assoc]; exact (hbd1 τ hτ).2)
          (fun τ hτ => by rw [DSub.comp_assoc]; exact (hbd2 τ hτ).2))
      (fun _ ih' hexp =>
        .coh_exp ih' fun τ => by
          obtain ⟨w1, w2, hs1, hs2, _, ihw1, _, ihw2⟩ := hexp τ
          rw [DSub.comp_assoc]
          exact .mk hs1 hs2 ihw1 ihw2)
      (fun _ ih => .sym ih)
      (fun _ _ ih1 ih2 => .trans ih1 ih2)
      h

private theorem idRel_eq_endpoints {S : Sig} {d : Nat} {RA : CubPer d} (hA : PerValid S RA)
    {a0 b0 a1 b1 : Tm d 0}
    (h0 : RA.rel DSub.id a0 b0) (h1 : RA.rel DSub.id a1 b1)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : IdRel S RA a0 a1 ψ t1 t2) : IdRel S RA b0 b1 ψ t1 t2 := by
  have hPeq : PathPPer RA.dshift a0 a1 = PathPPer RA.dshift b0 b1 :=
    pathPPer_eq (hA.res_valid DSub.shift)
      (by simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift] using h0)
      (by simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift] using h1)
  refine IdRel.ind (fun {k} ψ u1 u2 => IdRel S RA b0 b1 ψ u1 u2)
    (fun hφ hp hconst => by
      rw [hPeq] at hp
      refine .idIn hφ hp fun τ r hτ => ?_
      exact hA.trans (hconst τ r hτ) (by simpa only [DSub.comp_id] using hA.res (DSub.comp τ _) h0))
    (fun hne hφ1 hx11 hx12 hφ ht _ ihb hbd1 hbd2 =>
      .fhcom hne hφ1
        (hA.trans hx11 (by simpa only [DSub.comp_id] using hA.res _ h1))
        (hA.trans hx12 (by simpa only [DSub.comp_id] using hA.res _ h1))
        hφ (fun τ s hτ => (ht τ s hτ).2) ihb
        (fun τ hτ => (hbd1 τ hτ).2) (fun τ hτ => (hbd2 τ hτ).2))
    (fun _ ih' hexp =>
      .coh_exp ih' fun τ => by
        obtain ⟨u1, u2, hs1, hs2, _, ihu1, _, ihu2⟩ := hexp τ
        exact .mk hs1 hs2 ihu1 ihu2)
    (fun _ ih => .sym ih)
    (fun _ _ ih1 ih2 => .trans ih1 ih2)
    h

theorem idPer_eq {S : Sig} {d : Nat} {RA : CubPer d} (hA : PerValid S RA)
    {a0 b0 a1 b1 : Tm d 0}
    (h0 : RA.rel DSub.id a0 b0) (h1 : RA.rel DSub.id a1 b1) :
    IdPer S RA a0 a1 = IdPer S RA b0 b1 := by
  apply CubPer.eq_of_iff
  intro k ψ t1 t2
  exact ⟨idRel_eq_endpoints hA h0 h1, idRel_eq_endpoints hA (hA.sym h0) (hA.sym h1)⟩

theorem perValid_id {S : Sig} {d : Nat} {RA : CubPer d} {a0 a1 : Tm d 0} (hA : PerValid S RA) :
    PerValid S (IdPer S RA a0 a1) where
  sym h := h.sym
  trans h1 h2 := h1.trans h2
  res τ h := h.res hA τ
  coh_exp h' hexp := IdRel.coh_exp h' fun τ =>
    let ⟨_, _, hs1, hs2, hu1, hu2⟩ := hexp τ
    .mk hs1 hs2 hu1 hu2

theorem QuotRel.refl_left {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : QuotRel S RA RR ψ t1 t2) : QuotRel S RA RR ψ t1 t1 := h.trans h.sym

theorem QuotRel.refl_right {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : QuotRel S RA RR ψ t1 t2) : QuotRel S RA RR ψ t2 t2 := h.sym.trans h

theorem QuotRel.res {S : Sig} {d : Nat} {RA : CubPer d} {RR : RelPer d}
    (hA : PerValid S RA)
    (hRvalid : ∀ {k : Nat} {ψ : DSub k d} {a0 a1 : Tm k 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} (h : QuotRel S RA RR ψ t1 t2)
    {m : Nat} (τ : DSub m k) :
    QuotRel S RA RR (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ) := by
  revert m τ
  refine QuotRel.ind
    (fun {k} ψ t1 t2 => ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ ψ a1 a2 ha _ τ
    exact .quotIn (hA.res τ ha)
  · intro _ ψ a01 a02 a11 a12 rel1 rel2 i ha0 ha1 hrel _ τ
    simp only [Tm.dsubst, Dim.subst]
    cases τ i with
    | zero =>
        refine .coh_exp (.quotIn (hA.res τ ha0)) fun ρ => ?_
        have h1 := QuotRel.quotIn (S := S) (RR := RR) (hA.refl_left (hA.res (DSub.comp ρ τ) ha0))
        have h2 := QuotRel.quotIn (S := S) (RR := RR) (hA.refl_right (hA.res (DSub.comp ρ τ) ha0))
        rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
        exact .mk (.single (.quotEq_zero _ _ _)) (.single (.quotEq_zero _ _ _)) h1 h2
    | one =>
        refine .coh_exp (.quotIn (hA.res τ ha1)) fun ρ => ?_
        have h1 := QuotRel.quotIn (S := S) (RR := RR) (hA.refl_left (hA.res (DSub.comp ρ τ) ha1))
        have h2 := QuotRel.quotIn (S := S) (RR := RR) (hA.refl_right (hA.res (DSub.comp ρ τ) ha1))
        rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
        exact .mk (.single (.quotEq_one _ _ _)) (.single (.quotEq_one _ _ _)) h1 h2
    | var j =>
        have hRv := hRvalid (hA.refl_left ha0) (hA.refl_left ha1)
        have hrel0 : (RR.at ψ a01 a11).rel DSub.id rel1 rel2 := by
          simpa only [RelPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hrel
        have hrelτ := hRv.res τ hrel0
        simp only [RelPer.at_rel, DSub.comp_id] at hrelτ
        exact .quotEq j (hA.res τ ha0) (hA.res τ ha1) hrelτ
  · intro k ψ x1 x2 y1 y2 p1 p2 q1 q2 i j _ ihx _ ihy hp hp10 hp11 hp20 hp21 hq hq10 hq11 hq20 hq21 m τ
    simp only [Tm.dsubst, Dim.subst]
    cases hti : τ i with
    | zero =>
        refine .coh_exp (hp τ (τ j)).1 fun ρ => ?_
        have h1 := (hp (DSub.comp ρ τ) ((τ j).subst ρ)).1.refl_left
        have h2 := (hp (DSub.comp ρ τ) ((τ j).subst ρ)).1.refl_right
        rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
        exact .mk (.single (.quotTrunc_r0 _ _ _ _ _)) (.single (.quotTrunc_r0 _ _ _ _ _)) h1 h2
    | one =>
        refine .coh_exp (hq τ (τ j)).1 fun ρ => ?_
        have h1 := (hq (DSub.comp ρ τ) ((τ j).subst ρ)).1.refl_left
        have h2 := (hq (DSub.comp ρ τ) ((τ j).subst ρ)).1.refl_right
        rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
        exact .mk (.single (.quotTrunc_r1 _ _ _ _ _)) (.single (.quotTrunc_r1 _ _ _ _ _)) h1 h2
    | var i' =>
        cases htj : τ j with
        | zero =>
            refine .coh_exp (ihx τ) fun ρ => ?_
            simp only [Tm.dsubst, Dim.subst]
            cases ρ i' with
            | zero =>
                have h1 := (hp10 (DSub.comp ρ τ)).1
                have h2 := (hp20 (DSub.comp ρ τ)).1
                rw [← DSub.comp_assoc, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at h1 h2
                exact .mk (.single (.quotTrunc_r0 _ _ _ _ _)) (.single (.quotTrunc_r0 _ _ _ _ _)) h1 h2
            | one =>
                have h1 := (hq10 (DSub.comp ρ τ)).1
                have h2 := (hq20 (DSub.comp ρ τ)).1
                rw [← DSub.comp_assoc, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at h1 h2
                exact .mk (.single (.quotTrunc_r1 _ _ _ _ _)) (.single (.quotTrunc_r1 _ _ _ _ _)) h1 h2
            | var i'' =>
                have h1 := (ihx (DSub.comp ρ τ)).refl_left
                have h2 := (ihx (DSub.comp ρ τ)).refl_right
                rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
                exact .mk (.single (.quotTrunc_s0 _ _ _ _ i'')) (.single (.quotTrunc_s0 _ _ _ _ i'')) h1 h2
        | one =>
            refine .coh_exp (ihy τ) fun ρ => ?_
            simp only [Tm.dsubst, Dim.subst]
            cases ρ i' with
            | zero =>
                have h1 := (hp11 (DSub.comp ρ τ)).1
                have h2 := (hp21 (DSub.comp ρ τ)).1
                rw [← DSub.comp_assoc, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at h1 h2
                exact .mk (.single (.quotTrunc_r0 _ _ _ _ _)) (.single (.quotTrunc_r0 _ _ _ _ _)) h1 h2
            | one =>
                have h1 := (hq11 (DSub.comp ρ τ)).1
                have h2 := (hq21 (DSub.comp ρ τ)).1
                rw [← DSub.comp_assoc, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at h1 h2
                exact .mk (.single (.quotTrunc_r1 _ _ _ _ _)) (.single (.quotTrunc_r1 _ _ _ _ _)) h1 h2
            | var i'' =>
                have h1 := (ihy (DSub.comp ρ τ)).refl_left
                have h2 := (ihy (DSub.comp ρ τ)).refl_right
                rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
                exact .mk (.single (.quotTrunc_s1 _ _ _ _ i'')) (.single (.quotTrunc_s1 _ _ _ _ i'')) h1 h2
        | var j' =>
            refine .quotTrunc i' j' (ihx τ) (ihy τ)
              (fun ρ s => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact (hp (DSub.comp ρ τ) s).1)
              (fun ρ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact (hp10 (DSub.comp ρ τ)).1)
              (fun ρ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact (hp11 (DSub.comp ρ τ)).1)
              (fun ρ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact (hp20 (DSub.comp ρ τ)).1)
              (fun ρ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact (hp21 (DSub.comp ρ τ)).1)
              (fun ρ s => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact (hq (DSub.comp ρ τ) s).1)
              (fun ρ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact (hq10 (DSub.comp ρ τ)).1)
              (fun ρ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact (hq11 (DSub.comp ρ τ)).1)
              (fun ρ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact (hq20 (DSub.comp ρ τ)).1)
              (fun ρ => by rw [Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc]; exact (hq21 (DSub.comp ρ τ)).1)
  · intro k ψ A1 A2 R1 R2 r r' φ1 φ2 t1 t2 a1 a2 _ _ hφ ht _ iha hbd1 hbd2 m τ
    simp only [Tm.dsubst, Ty.dsubst]
    by_cases hrr : r.subst τ = r'.subst τ
    · refine .coh_exp (iha τ) fun {p} ρ => ?_
      have hrrρ : (r.subst τ).subst ρ = (r'.subst τ).subst ρ := congrArg (Dim.subst ρ) hrr
      have h1 := (iha (DSub.comp ρ τ)).refl_left
      have h2 := (iha (DSub.comp ρ τ)).refl_right
      rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
      exact .mk (.single (.fhcom_quot_refl _ _ _ _ _ _ _ hrrρ))
        (.single (.fhcom_quot_refl _ _ _ _ _ _ _ hrrρ)) h1 h2
    · cases hφτ : cofEvalId (φ1.dsubst τ) with
      | true =>
          have hsat1 : CofSat τ φ1 := by
            have h0 := (cofSatBool_iff DSub.id (φ1.dsubst τ)).mp hφτ
            rwa [cofSat_dsubst, DSub.id_comp] at h0
          have ht12 : QuotRel S RA RR (DSub.comp τ ψ) ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
            rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single_ext, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single_ext]
            exact (ht τ (r'.subst τ) hsat1).1
          refine .coh_exp ht12 fun {p} ρ => ?_
          have hsat1ρ : CofSat (DSub.comp ρ τ) φ1 := cofSat_mono ρ τ φ1 hsat1
          have hsat2ρ : CofSat (DSub.comp ρ τ) φ2 := (hφ (DSub.comp ρ τ)).mp hsat1ρ
          by_cases hrrρ : (r.subst τ).subst ρ = (r'.subst τ).subst ρ
          · have heqR : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
              simpa only [Dim.subst_comp] using hrrρ
            have h1eq : ((t1.dsubst1 r').dsubst τ).dsubst ρ = (t1.dsubst1 r).dsubst (DSub.comp ρ τ) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_comp_single_ext, ← heqR, ← dsub_comp_single_ext]
            have h2eq : ((t2.dsubst1 r').dsubst τ).dsubst ρ = (t2.dsubst1 r).dsubst (DSub.comp ρ τ) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_comp_single_ext, ← heqR, ← dsub_comp_single_ext]
            refine .mk (.single (.fhcom_quot_refl _ _ _ _ _ _ _ hrrρ))
              (.single (.fhcom_quot_refl _ _ _ _ _ _ _ hrrρ)) ?_ ?_
            · rw [h1eq, Tm.dsubst_comp, DSub.comp_assoc]; exact (hbd1 (DSub.comp ρ τ) hsat1ρ).1.sym
            · rw [h2eq, Tm.dsubst_comp, DSub.comp_assoc]; exact (hbd2 (DSub.comp ρ τ) hsat1ρ).1.sym
          · have hc1 : cofEvalId ((φ1.dsubst τ).dsubst ρ) = true := by
              apply (cofSatBool_iff DSub.id _).mpr
              rw [cofSat_dsubst, cofSat_dsubst, DSub.id_comp]; exact hsat1ρ
            have hc2 : cofEvalId ((φ2.dsubst τ).dsubst ρ) = true := by
              apply (cofSatBool_iff DSub.id _).mpr
              rw [cofSat_dsubst, cofSat_dsubst, DSub.id_comp]; exact hsat2ρ
            have hs1_eq : ((t1.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)).dsubst1 ((r'.subst τ).subst ρ) =
                ((t1.dsubst1 r').dsubst τ).dsubst ρ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_single_subst_lift, ← DSub.comp_assoc, dsub_single_subst_lift]
            have hs2_eq : ((t2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)).dsubst1 ((r'.subst τ).subst ρ) =
                ((t2.dsubst1 r').dsubst τ).dsubst ρ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_single_subst_lift, ← DSub.comp_assoc, dsub_single_subst_lift]
            have htr : QuotRel S RA RR (DSub.comp ρ (DSub.comp τ ψ))
                (((t1.dsubst1 r').dsubst τ).dsubst ρ) (((t2.dsubst1 r').dsubst τ).dsubst ρ) := by
              have h0 := (ht (DSub.comp ρ τ) (r'.subst (DSub.comp ρ τ)) hsat1ρ).1
              rw [← dsub_comp_single_ext, ← DSub.comp_assoc] at h0
              simpa only [Tm.dsubst1, Tm.dsubst_comp, ← DSub.comp_assoc] using h0
            refine .mk ?_ ?_ htr.refl_left htr.refl_right
            · rw [← hs1_eq]; exact .single (.fhcom_quot_face _ _ _ _ _ _ _ hrrρ hc1)
            · rw [← hs2_eq]; exact .single (.fhcom_quot_face _ _ _ _ _ _ _ hrrρ hc2)
      | false =>
          refine .fhcom hrr hφτ (fun ρ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
            (fun ρ s hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst_comp, Tm.dsubst_comp, dsubExt_comp_lift, DSub.comp_assoc]
              exact (ht (DSub.comp ρ τ) s hρ).1)
            (iha τ)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
                ← DSub.comp_assoc, dsub_single_subst_lift, DSub.comp_assoc, DSub.comp_assoc]
              simpa only [Tm.dsubst1, Tm.dsubst_comp] using (hbd1 (DSub.comp ρ τ) hρ).1)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
                ← DSub.comp_assoc, dsub_single_subst_lift, DSub.comp_assoc, DSub.comp_assoc]
              simpa only [Tm.dsubst1, Tm.dsubst_comp] using (hbd2 (DSub.comp ρ τ) hρ).1)
  · intro k ψ t1 t2 t1' t2' _ ih12' hexp m τ
    refine .coh_exp (ih12' τ) fun ρ => ?_
    obtain ⟨u1, u2, hs1, hs2, hu1, _, hu2, _⟩ := hexp (DSub.comp ρ τ)
    rw [← Tm.dsubst_comp] at hs1 hs2
    rw [← Tm.dsubst_comp, ← DSub.comp_assoc] at hu1 hu2
    exact .mk hs1 hs2 hu1 hu2
  · intro _ _ _ _ _ ih _ τ; exact .sym (ih τ)
  · intro _ _ _ _ _ _ _ ih1 ih2 _ τ; exact .trans (ih1 τ) (ih2 τ)

theorem quotPer_res {S : Sig} {k d : Nat} (RA : CubPer d) (RR : RelPer d) (σ : DSub k d) :
    (QuotPer S RA RR).res σ = QuotPer S (RA.res σ) (RR.res σ) := by
  ext m ψ t1 t2
  simp only [CubPer.res_rel, QuotPer]
  constructor
  · intro h
    have hgen : ∀ {p : Nat} {ρ : DSub p d} {u1 u2 : Tm p 0},
        QuotRel S RA RR ρ u1 u2 → ∀ (ψ' : DSub p k), ρ = DSub.comp ψ' σ →
        QuotRel S (RA.res σ) (RR.res σ) ψ' u1 u2 := by
      intro p ρ u1 u2 h0
      refine QuotRel.ind
        (fun {p} ρ u1 u2 => ∀ (ψ' : DSub p k), ρ = DSub.comp ψ' σ → QuotRel S (RA.res σ) (RR.res σ) ψ' u1 u2)
        (fun ha ψ' hρ => by subst hρ; exact .quotIn ha)
        (fun i ha0 ha1 hrel ψ' hρ => by subst hρ; exact .quotEq i ha0 ha1 hrel)
        (fun i j _ ihx _ ihy hp hp10 hp11 hp20 hp21 hq hq10 hq11 hq20 hq21 ψ' hρ => by
          subst hρ
          refine .quotTrunc i j (ihx ψ' rfl) (ihy ψ' rfl)
            (fun τ s => (hp τ s).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ => (hp10 τ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ => (hp11 τ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ => (hp20 τ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ => (hp21 τ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ s => (hq τ s).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ => (hq10 τ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ => (hq11 τ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ => (hq20 τ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ => (hq21 τ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ)))
        (fun hne hφ1 hφ ht _ iha hbd1 hbd2 ψ' hρ => by
          subst hρ
          refine .fhcom hne hφ1 hφ
            (fun τ s hτ => (ht τ s hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (iha ψ' rfl)
            (fun τ hτ => (hbd1 τ hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ hτ => (hbd2 τ hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ)))
        (fun _ ih' hexp ψ' hρ => by
          subst hρ
          refine .coh_exp (ih' ψ' rfl) fun τ => ?_
          obtain ⟨w1, w2, hs1, hs2, _, ihw1, _, ihw2⟩ := hexp τ
          exact .mk hs1 hs2 (ihw1 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (ihw2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ)))
        (fun _ ih ψ' hρ => .sym (ih ψ' hρ))
        (fun _ _ ih1 ih2 ψ' hρ => .trans (ih1 ψ' hρ) (ih2 ψ' hρ))
        h0
    exact hgen h ψ rfl
  · intro h
    refine QuotRel.ind
      (fun {p} ψ' u1 u2 => QuotRel S RA RR (DSub.comp ψ' σ) u1 u2)
      (fun ha => .quotIn ha)
      (fun i ha0 ha1 hrel => .quotEq i ha0 ha1 hrel)
      (fun i j _ ihx _ ihy hp hp10 hp11 hp20 hp21 hq hq10 hq11 hq20 hq21 =>
        .quotTrunc i j ihx ihy
          (fun τ s => by rw [DSub.comp_assoc]; exact (hp τ s).2)
          (fun τ => by rw [DSub.comp_assoc]; exact (hp10 τ).2)
          (fun τ => by rw [DSub.comp_assoc]; exact (hp11 τ).2)
          (fun τ => by rw [DSub.comp_assoc]; exact (hp20 τ).2)
          (fun τ => by rw [DSub.comp_assoc]; exact (hp21 τ).2)
          (fun τ s => by rw [DSub.comp_assoc]; exact (hq τ s).2)
          (fun τ => by rw [DSub.comp_assoc]; exact (hq10 τ).2)
          (fun τ => by rw [DSub.comp_assoc]; exact (hq11 τ).2)
          (fun τ => by rw [DSub.comp_assoc]; exact (hq20 τ).2)
          (fun τ => by rw [DSub.comp_assoc]; exact (hq21 τ).2))
      (fun hne hφ1 hφ ht _ iha hbd1 hbd2 =>
        .fhcom hne hφ1 hφ
          (fun τ s hτ => by rw [DSub.comp_assoc]; exact (ht τ s hτ).2)
          iha
          (fun τ hτ => by rw [DSub.comp_assoc]; exact (hbd1 τ hτ).2)
          (fun τ hτ => by rw [DSub.comp_assoc]; exact (hbd2 τ hτ).2))
      (fun _ ih' hexp =>
        .coh_exp ih' fun τ => by
          obtain ⟨w1, w2, hs1, hs2, _, ihw1, _, ihw2⟩ := hexp τ
          rw [DSub.comp_assoc]
          exact .mk hs1 hs2 ihw1 ihw2)
      (fun _ ih => .sym ih)
      (fun _ _ ih1 ih2 => .trans ih1 ih2)
      h

theorem quotRel_ext {S : Sig} {d : Nat} {RA : CubPer d} {RR1 RR2 : RelPer d}
    (hA : PerValid S RA)
    (hR : ∀ {k : Nat} (ψ : DSub k d) {a0 a1 : Tm k 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → RR1.at ψ a0 a1 = RR2.at ψ a0 a1)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : QuotRel S RA RR1 ψ t1 t2) : QuotRel S RA RR2 ψ t1 t2 := by
  refine QuotRel.ind (fun {k} ψ u1 u2 => QuotRel S RA RR2 ψ u1 u2)
    (fun ha => .quotIn ha)
    (fun {k ψ a01 a02 a11 a12 rel1 rel2} i ha0 ha1 hrel => by
      have hEq := hR ψ (hA.refl_left ha0) (hA.refl_left ha1)
      have h0 : (RR1.at ψ a01 a11).rel DSub.id rel1 rel2 := by
        simpa only [RelPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hrel
      rw [hEq] at h0
      exact .quotEq i ha0 ha1 (by simpa only [RelPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0))
    (fun i j _ ihx _ ihy hp hp10 hp11 hp20 hp21 hq hq10 hq11 hq20 hq21 =>
      .quotTrunc i j ihx ihy
        (fun τ s => (hp τ s).2) (fun τ => (hp10 τ).2) (fun τ => (hp11 τ).2)
        (fun τ => (hp20 τ).2) (fun τ => (hp21 τ).2)
        (fun τ s => (hq τ s).2) (fun τ => (hq10 τ).2) (fun τ => (hq11 τ).2)
        (fun τ => (hq20 τ).2) (fun τ => (hq21 τ).2))
    (fun hne hφ1 hφ ht _ iha hbd1 hbd2 =>
      .fhcom hne hφ1 hφ (fun τ s hτ => (ht τ s hτ).2) iha
        (fun τ hτ => (hbd1 τ hτ).2) (fun τ hτ => (hbd2 τ hτ).2))
    (fun _ ih' hexp =>
      .coh_exp ih' fun τ => by
        obtain ⟨u1, u2, hs1, hs2, _, ihu1, _, ihu2⟩ := hexp τ
        exact .mk hs1 hs2 ihu1 ihu2)
    (fun _ ih => .sym ih)
    (fun _ _ ih1 ih2 => .trans ih1 ih2)
    h

theorem quotPer_ext {S : Sig} {d : Nat} {RA : CubPer d} {RR1 RR2 : RelPer d}
    (hA : PerValid S RA)
    (hR : ∀ {k : Nat} (ψ : DSub k d) {a0 a1 : Tm k 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → RR1.at ψ a0 a1 = RR2.at ψ a0 a1) :
    QuotPer S RA RR1 = QuotPer S RA RR2 := by
  apply CubPer.eq_of_iff
  intro k ψ t1 t2
  exact ⟨quotRel_ext hA hR, quotRel_ext hA (fun {_} ψ {_ _} ha0 ha1 => (hR ψ ha0 ha1).symm)⟩

theorem perValid_quot {S : Sig} {d : Nat} {RA : CubPer d} {RR : RelPer d}
    (hA : PerValid S RA)
    (hRvalid : ∀ {k : Nat} {ψ : DSub k d} {a0 a1 : Tm k 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1)) :
    PerValid S (QuotPer S RA RR) where
  sym h := h.sym
  trans h1 h2 := h1.trans h2
  res τ h := h.res hA hRvalid τ
  coh_exp h' hexp := QuotRel.coh_exp h' fun τ =>
    let ⟨_, _, hs1, hs2, hu1, hu2⟩ := hexp τ
    .mk hs1 hs2 hu1 hu2

theorem PushoutRel.refl_left {S : Sig} {d k : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    {ψ : DSub k d} {t1 t2 : Tm k 0} (h : PushoutRel S RA RB RC f g ψ t1 t2) :
    PushoutRel S RA RB RC f g ψ t1 t1 := h.trans h.sym

theorem PushoutRel.refl_right {S : Sig} {d k : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    {ψ : DSub k d} {t1 t2 : Tm k 0} (h : PushoutRel S RA RB RC f g ψ t1 t2) :
    PushoutRel S RA RB RC f g ψ t2 t2 := h.sym.trans h

theorem PushoutRel.res {S : Sig} {d : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hA : PerValid S RA) (hB : PerValid S RB) (hC : PerValid S RC)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0} (h : PushoutRel S RA RB RC f g ψ t1 t2)
    {m : Nat} (τ : DSub m k) :
    PushoutRel S RA RB RC f g (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ) := by
  have hCA : PerValid S (ArrowPer RC RA) := perValid_arrow hC hA
  have hCB : PerValid S (ArrowPer RC RB) := perValid_arrow hC hB
  revert m τ
  refine PushoutRel.ind
    (fun {k} ψ t1 t2 => ∀ {m : Nat} (τ : DSub m k),
      PushoutRel S RA RB RC f g (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ _ ha _ τ; exact .inlP (hA.res τ ha)
  · intro _ _ _ _ hb _ τ; exact .inrP (hB.res τ hb)
  · intro _ ψ f1 f2 g1 g2 c1 c2 i hf1 hf2 hg1 hg2 hc _ τ
    simp only [Tm.dsubst, Dim.subst]
    cases τ i with
    | zero =>
        have h12 : (ArrowPer RC RA).rel ψ f1 f2 := hCA.trans hf1 (hCA.sym hf2)
        have happ : RA.rel (DSub.comp τ ψ) (.app (f1.dsubst τ) (c1.dsubst τ))
            (.app (f2.dsubst τ) (c2.dsubst τ)) :=
          h12 τ (c1.dsubst τ) (c2.dsubst τ) (hC.res τ hc)
        refine .coh_exp (.inlP happ) fun ρ => ?_
        have h1 := hA.res ρ (hA.refl_left happ)
        have h2 := hA.res ρ (hA.refl_right happ)
        simp only [Tm.dsubst, DSub.comp_assoc] at h1 h2 ⊢
        exact .mk (.single (.glueP_zero _ _ _)) (.single (.glueP_zero _ _ _)) (.inlP h1) (.inlP h2)
    | one =>
        have h12 : (ArrowPer RC RB).rel ψ g1 g2 := hCB.trans hg1 (hCB.sym hg2)
        have happ : RB.rel (DSub.comp τ ψ) (.app (g1.dsubst τ) (c1.dsubst τ))
            (.app (g2.dsubst τ) (c2.dsubst τ)) :=
          h12 τ (c1.dsubst τ) (c2.dsubst τ) (hC.res τ hc)
        refine .coh_exp (.inrP happ) fun ρ => ?_
        have h1 := hB.res ρ (hB.refl_left happ)
        have h2 := hB.res ρ (hB.refl_right happ)
        simp only [Tm.dsubst, DSub.comp_assoc] at h1 h2 ⊢
        exact .mk (.single (.glueP_one _ _ _)) (.single (.glueP_one _ _ _)) (.inrP h1) (.inrP h2)
    | var j =>
        have hf1' : (ArrowPer RC RA).rel (DSub.comp τ ψ) (f1.dsubst τ) (f.dsubst (DSub.comp τ ψ)) := by
          rw [← Tm.dsubst_comp]; exact hCA.res τ hf1
        have hf2' : (ArrowPer RC RA).rel (DSub.comp τ ψ) (f2.dsubst τ) (f.dsubst (DSub.comp τ ψ)) := by
          rw [← Tm.dsubst_comp]; exact hCA.res τ hf2
        have hg1' : (ArrowPer RC RB).rel (DSub.comp τ ψ) (g1.dsubst τ) (g.dsubst (DSub.comp τ ψ)) := by
          rw [← Tm.dsubst_comp]; exact hCB.res τ hg1
        have hg2' : (ArrowPer RC RB).rel (DSub.comp τ ψ) (g2.dsubst τ) (g.dsubst (DSub.comp τ ψ)) := by
          rw [← Tm.dsubst_comp]; exact hCB.res τ hg2
        exact .glueP j hf1' hf2' hg1' hg2' (hC.res τ hc)
  · intro k ψ A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 r r' φ1 φ2 t1 t2 a1 a2 _ _ hφ ht _ iha hbd1 hbd2 m τ
    simp only [Tm.dsubst, Ty.dsubst]
    by_cases hrr : r.subst τ = r'.subst τ
    · refine .coh_exp (iha τ) fun {p} ρ => ?_
      have hrrρ : (r.subst τ).subst ρ = (r'.subst τ).subst ρ := congrArg (Dim.subst ρ) hrr
      have h1 := (iha (DSub.comp ρ τ)).refl_left
      have h2 := (iha (DSub.comp ρ τ)).refl_right
      rw [← DSub.comp_assoc, ← Tm.dsubst_comp] at h1 h2
      exact .mk (.single (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ hrrρ))
        (.single (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ hrrρ)) h1 h2
    · cases hφτ : cofEvalId (φ1.dsubst τ) with
      | true =>
          have hsat1 : CofSat τ φ1 := by
            have h0 := (cofSatBool_iff DSub.id (φ1.dsubst τ)).mp hφτ
            rwa [cofSat_dsubst, DSub.id_comp] at h0
          have ht12 : PushoutRel S RA RB RC f g (DSub.comp τ ψ)
              ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
            rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single_ext, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single_ext]
            exact (ht τ (r'.subst τ) hsat1).1
          refine .coh_exp ht12 fun {p} ρ => ?_
          have hsat1ρ : CofSat (DSub.comp ρ τ) φ1 := cofSat_mono ρ τ φ1 hsat1
          have hsat2ρ : CofSat (DSub.comp ρ τ) φ2 := (hφ (DSub.comp ρ τ)).mp hsat1ρ
          by_cases hrrρ : (r.subst τ).subst ρ = (r'.subst τ).subst ρ
          · have heqR : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
              simpa only [Dim.subst_comp] using hrrρ
            have h1eq : ((t1.dsubst1 r').dsubst τ).dsubst ρ = (t1.dsubst1 r).dsubst (DSub.comp ρ τ) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_comp_single_ext, ← heqR, ← dsub_comp_single_ext]
            have h2eq : ((t2.dsubst1 r').dsubst τ).dsubst ρ = (t2.dsubst1 r).dsubst (DSub.comp ρ τ) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_comp_single_ext, ← heqR, ← dsub_comp_single_ext]
            refine .mk (.single (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ hrrρ))
              (.single (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ hrrρ)) ?_ ?_
            · rw [h1eq, Tm.dsubst_comp, DSub.comp_assoc]; exact (hbd1 (DSub.comp ρ τ) hsat1ρ).1.sym
            · rw [h2eq, Tm.dsubst_comp, DSub.comp_assoc]; exact (hbd2 (DSub.comp ρ τ) hsat1ρ).1.sym
          · have hc1 : cofEvalId ((φ1.dsubst τ).dsubst ρ) = true := by
              apply (cofSatBool_iff DSub.id _).mpr
              rw [cofSat_dsubst, cofSat_dsubst, DSub.id_comp]; exact hsat1ρ
            have hc2 : cofEvalId ((φ2.dsubst τ).dsubst ρ) = true := by
              apply (cofSatBool_iff DSub.id _).mpr
              rw [cofSat_dsubst, cofSat_dsubst, DSub.id_comp]; exact hsat2ρ
            have hs1_eq : ((t1.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)).dsubst1 ((r'.subst τ).subst ρ) =
                ((t1.dsubst1 r').dsubst τ).dsubst ρ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_single_subst_lift, ← DSub.comp_assoc, dsub_single_subst_lift]
            have hs2_eq : ((t2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)).dsubst1 ((r'.subst τ).subst ρ) =
                ((t2.dsubst1 r').dsubst τ).dsubst ρ := by
              simp only [Tm.dsubst1, Tm.dsubst_comp]
              rw [DSub.comp_assoc, dsub_single_subst_lift, ← DSub.comp_assoc, dsub_single_subst_lift]
            have htr : PushoutRel S RA RB RC f g (DSub.comp ρ (DSub.comp τ ψ))
                (((t1.dsubst1 r').dsubst τ).dsubst ρ) (((t2.dsubst1 r').dsubst τ).dsubst ρ) := by
              have h0 := (ht (DSub.comp ρ τ) (r'.subst (DSub.comp ρ τ)) hsat1ρ).1
              rw [← dsub_comp_single_ext, ← DSub.comp_assoc] at h0
              simpa only [Tm.dsubst1, Tm.dsubst_comp, ← DSub.comp_assoc] using h0
            refine .mk ?_ ?_ htr.refl_left htr.refl_right
            · rw [← hs1_eq]; exact .single (.fhcom_pushout_face _ _ _ _ _ _ _ _ _ _ hrrρ hc1)
            · rw [← hs2_eq]; exact .single (.fhcom_pushout_face _ _ _ _ _ _ _ _ _ _ hrrρ hc2)
      | false =>
          refine .fhcom hrr hφτ (fun ρ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
            (fun ρ s hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst_comp, Tm.dsubst_comp, dsubExt_comp_lift, DSub.comp_assoc]
              exact (ht (DSub.comp ρ τ) s hρ).1)
            (iha τ)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
                ← DSub.comp_assoc, dsub_single_subst_lift, DSub.comp_assoc, DSub.comp_assoc]
              simpa only [Tm.dsubst1, Tm.dsubst_comp] using (hbd1 (DSub.comp ρ τ) hρ).1)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
                ← DSub.comp_assoc, dsub_single_subst_lift, DSub.comp_assoc, DSub.comp_assoc]
              simpa only [Tm.dsubst1, Tm.dsubst_comp] using (hbd2 (DSub.comp ρ τ) hρ).1)
  · intro k ψ t1 t2 t1' t2' _ ih12' hexp m τ
    refine .coh_exp (ih12' τ) fun ρ => ?_
    obtain ⟨u1, u2, hs1, hs2, hu1, _, hu2, _⟩ := hexp (DSub.comp ρ τ)
    rw [← Tm.dsubst_comp] at hs1 hs2
    rw [← Tm.dsubst_comp, ← DSub.comp_assoc] at hu1 hu2
    exact .mk hs1 hs2 hu1 hu2
  · intro _ _ _ _ _ ih _ τ; exact .sym (ih τ)
  · intro _ _ _ _ _ _ _ ih1 ih2 _ τ; exact .trans (ih1 τ) (ih2 τ)

theorem arrowPer_res {k d : Nat} (RA RB : CubPer d) (σ : DSub k d) :
    (ArrowPer RA RB).res σ = ArrowPer (RA.res σ) (RB.res σ) := by
  ext m ψ f1 f2
  simp only [CubPer.res_rel, ArrowPer, PiPer, DSub.comp_assoc]

theorem pushoutPer_res {S : Sig} {k d : Nat} (RA RB RC : CubPer d) (f g : Tm d 0) (σ : DSub k d) :
    (PushoutPer S RA RB RC f g).res σ =
      PushoutPer S (RA.res σ) (RB.res σ) (RC.res σ) (f.dsubst σ) (g.dsubst σ) := by
  ext m ψ t1 t2
  simp only [CubPer.res_rel, PushoutPer]
  constructor
  · intro h
    have hgen : ∀ {p : Nat} {ρ : DSub p d} {u1 u2 : Tm p 0},
        PushoutRel S RA RB RC f g ρ u1 u2 → ∀ (ψ' : DSub p k), ρ = DSub.comp ψ' σ →
        PushoutRel S (RA.res σ) (RB.res σ) (RC.res σ) (f.dsubst σ) (g.dsubst σ) ψ' u1 u2 := by
      intro p ρ u1 u2 h0
      refine PushoutRel.ind
        (fun {p} ρ u1 u2 => ∀ (ψ' : DSub p k), ρ = DSub.comp ψ' σ →
          PushoutRel S (RA.res σ) (RB.res σ) (RC.res σ) (f.dsubst σ) (g.dsubst σ) ψ' u1 u2)
        (fun ha ψ' hρ => by subst hρ; exact .inlP ha)
        (fun hb ψ' hρ => by subst hρ; exact .inrP hb)
        (fun {p ρ f1 f2 g1 g2 c1 c2} i hf1 hf2 hg1 hg2 hc ψ' hρ => by
          subst hρ
          have hf1' : (ArrowPer (RC.res σ) (RA.res σ)).rel ψ' f1 ((f.dsubst σ).dsubst ψ') := by
            rw [← arrowPer_res, CubPer.res_rel, Tm.dsubst_comp]; exact hf1
          have hf2' : (ArrowPer (RC.res σ) (RA.res σ)).rel ψ' f2 ((f.dsubst σ).dsubst ψ') := by
            rw [← arrowPer_res, CubPer.res_rel, Tm.dsubst_comp]; exact hf2
          have hg1' : (ArrowPer (RC.res σ) (RB.res σ)).rel ψ' g1 ((g.dsubst σ).dsubst ψ') := by
            rw [← arrowPer_res, CubPer.res_rel, Tm.dsubst_comp]; exact hg1
          have hg2' : (ArrowPer (RC.res σ) (RB.res σ)).rel ψ' g2 ((g.dsubst σ).dsubst ψ') := by
            rw [← arrowPer_res, CubPer.res_rel, Tm.dsubst_comp]; exact hg2
          exact .glueP i hf1' hf2' hg1' hg2' hc)
        (fun hne hφ1 hφ ht _ iha hbd1 hbd2 ψ' hρ => by
          subst hρ
          refine .fhcom hne hφ1 hφ
            (fun τ s hτ => (ht τ s hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (iha ψ' rfl)
            (fun τ hτ => (hbd1 τ hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (fun τ hτ => (hbd2 τ hτ).2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ)))
        (fun _ ih' hexp ψ' hρ => by
          subst hρ
          refine .coh_exp (ih' ψ' rfl) fun τ => ?_
          obtain ⟨w1, w2, hs1, hs2, _, ihw1, _, ihw2⟩ := hexp τ
          exact .mk hs1 hs2 (ihw1 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ))
            (ihw2 (DSub.comp τ ψ') (DSub.comp_assoc τ ψ' σ)))
        (fun _ ih ψ' hρ => .sym (ih ψ' hρ))
        (fun _ _ ih1 ih2 ψ' hρ => .trans (ih1 ψ' hρ) (ih2 ψ' hρ))
        h0
    exact hgen h ψ rfl
  · intro h
    refine PushoutRel.ind
      (fun {p} ψ' u1 u2 => PushoutRel S RA RB RC f g (DSub.comp ψ' σ) u1 u2)
      (fun ha => .inlP ha)
      (fun hb => .inrP hb)
      (fun i hf1 hf2 hg1 hg2 hc => by
        rw [← arrowPer_res, CubPer.res_rel, Tm.dsubst_comp] at hf1 hf2 hg1 hg2
        exact .glueP i hf1 hf2 hg1 hg2 hc)
      (fun hne hφ1 hφ ht _ iha hbd1 hbd2 =>
        .fhcom hne hφ1 hφ
          (fun τ s hτ => by rw [DSub.comp_assoc]; exact (ht τ s hτ).2)
          iha
          (fun τ hτ => by rw [DSub.comp_assoc]; exact (hbd1 τ hτ).2)
          (fun τ hτ => by rw [DSub.comp_assoc]; exact (hbd2 τ hτ).2))
      (fun _ ih' hexp =>
        .coh_exp ih' fun τ => by
          obtain ⟨w1, w2, hs1, hs2, _, ihw1, _, ihw2⟩ := hexp τ
          rw [DSub.comp_assoc]
          exact .mk hs1 hs2 ihw1 ihw2)
      (fun _ ih => .sym ih)
      (fun _ _ ih1 ih2 => .trans ih1 ih2)
      h

private theorem pushoutRel_eq_dir {S : Sig} {d : Nat} {RA RB RC : CubPer d} {f1 f2 g1 g2 : Tm d 0}
    (hA : PerValid S RA) (hB : PerValid S RB) (hC : PerValid S RC)
    (hf : (ArrowPer RC RA).rel DSub.id f1 f2)
    (hg : (ArrowPer RC RB).rel DSub.id g1 g2)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : PushoutRel S RA RB RC f1 g1 ψ t1 t2) :
    PushoutRel S RA RB RC f2 g2 ψ t1 t2 := by
  have hCA : PerValid S (ArrowPer RC RA) := perValid_arrow hC hA
  have hCB : PerValid S (ArrowPer RC RB) := perValid_arrow hC hB
  refine PushoutRel.ind
    (fun {k} ψ t1 t2 => PushoutRel S RA RB RC f2 g2 ψ t1 t2)
    (fun ha => .inlP ha)
    (fun hb => .inrP hb)
    (fun {k ψ f1' f2' g1' g2' c1 c2} i hf1' hf2' hg1' hg2' hc => by
      have hfψ : (ArrowPer RC RA).rel ψ (f1.dsubst ψ) (f2.dsubst ψ) := by
        have h0 : (ArrowPer RC RA).rel (DSub.comp ψ DSub.id) (f1.dsubst ψ) (f2.dsubst ψ) := hCA.res ψ hf
        rwa [DSub.comp_id] at h0
      have hgψ : (ArrowPer RC RB).rel ψ (g1.dsubst ψ) (g2.dsubst ψ) := by
        have h0 : (ArrowPer RC RB).rel (DSub.comp ψ DSub.id) (g1.dsubst ψ) (g2.dsubst ψ) := hCB.res ψ hg
        rwa [DSub.comp_id] at h0
      exact .glueP i (hCA.trans hf1' hfψ) (hCA.trans hf2' hfψ)
        (hCB.trans hg1' hgψ) (hCB.trans hg2' hgψ) hc)
    (fun hne hφ1 hφ ht _ iha hbd1 hbd2 =>
      .fhcom hne hφ1 hφ (fun τ s hτ => (ht τ s hτ).2) iha
        (fun τ hτ => (hbd1 τ hτ).2) (fun τ hτ => (hbd2 τ hτ).2))
    (fun _ ih' hexp =>
      .coh_exp ih' fun τ => by
        obtain ⟨u1, u2, hs1, hs2, _, ihu1, _, ihu2⟩ := hexp τ
        exact .mk hs1 hs2 ihu1 ihu2)
    (fun _ ih => .sym ih)
    (fun _ _ ih1 ih2 => .trans ih1 ih2)
    h

theorem pushoutPer_eq {S : Sig} {d : Nat} {RA RB RC : CubPer d} {f1 f2 g1 g2 : Tm d 0}
    (hA : PerValid S RA) (hB : PerValid S RB) (hC : PerValid S RC)
    (hf : (ArrowPer RC RA).rel DSub.id f1 f2)
    (hg : (ArrowPer RC RB).rel DSub.id g1 g2) :
    PushoutPer S RA RB RC f1 g1 = PushoutPer S RA RB RC f2 g2 := by
  have hCA : PerValid S (ArrowPer RC RA) := perValid_arrow hC hA
  have hCB : PerValid S (ArrowPer RC RB) := perValid_arrow hC hB
  apply CubPer.eq_of_iff
  intro k ψ t1 t2
  exact ⟨pushoutRel_eq_dir hA hB hC hf hg,
    pushoutRel_eq_dir hA hB hC (hCA.sym hf) (hCB.sym hg)⟩

theorem perValid_pushout {S : Sig} {d : Nat} {RA RB RC : CubPer d} {f g : Tm d 0}
    (hA : PerValid S RA) (hB : PerValid S RB) (hC : PerValid S RC) :
    PerValid S (PushoutPer S RA RB RC f g) where
  sym h := h.sym
  trans h1 h2 := h1.trans h2
  res τ h := h.res hA hB hC τ
  coh_exp h' hexp := PushoutRel.coh_exp h' fun τ =>
    let ⟨_, _, hs1, hs2, hu1, hu2⟩ := hexp τ
    .mk hs1 hs2 hu1 hu2

/-! ### `PerValid` for `HfiberPer`, `IsContrPer`, `IsEquivPer`, `EquivPer` -/

theorem perValid_hfiber {S : Sig} {d : Nat} {RT RB : CubPer d} {fn b : Tm d 0}
    (hT : PerValid S RT) (hB : PerValid S RB)
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id fn fn) :
    PerValid S (HfiberPer RT RB fn b) := by
  refine perValid_sigma hT (fun {k ψ a1 a2} ha => ?_) (fun {k ψ a1 a2} ha => ?_)
  · have hEq : (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app (fn.dsubst ψ) x) (b.dsubst ψ)).rel DSub.id t1 t2).at ψ a1 =
        PathPPer (RB.res ψ).dshift (.app (fn.dsubst ψ) a1) (b.dsubst ψ) := by
      ext m τ p1 p2
      simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
        Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
    rw [hEq]
    exact perValid_pathP ((hB.res_valid ψ).res_valid DSub.shift)
  · have hEq1 : (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app (fn.dsubst ψ) x) (b.dsubst ψ)).rel DSub.id t1 t2).at ψ a1 =
        PathPPer (RB.res ψ).dshift (.app (fn.dsubst ψ) a1) (b.dsubst ψ) := by
      ext m τ p1 p2
      simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
        Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
    have hEq2 : (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app (fn.dsubst ψ) x) (b.dsubst ψ)).rel DSub.id t1 t2).at ψ a2 =
        PathPPer (RB.res ψ).dshift (.app (fn.dsubst ψ) a2) (b.dsubst ψ) := by
      ext m τ p1 p2
      simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
        Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
    rw [hEq1, hEq2]
    have happ : RB.rel ψ (.app (fn.dsubst ψ) a1) (.app (fn.dsubst ψ) a2) := by
      have h := hfn ψ a1 a2 (by rwa [DSub.comp_id])
      rwa [DSub.comp_id] at h
    exact pathPPer_eq_left ((hB.res_valid ψ).res_valid DSub.shift)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using happ)

theorem perValid_isContr {S : Sig} {d : Nat} {RC : CubPer d} (hC : PerValid S RC) :
    PerValid S (IsContrPer RC) := by
  refine perValid_sigma hC (fun {k ψ c1 c2} hc => ?_) (fun {k ψ c1 c2} hc => ?_)
  · have hEq : (FamPer.mk fun {_} ψ c t1 t2 =>
        (PiPer (RC.res ψ) ⟨fun {_} τ x u1 u2 =>
          (PathPPer ((RC.res ψ).res τ).dshift (c.dsubst τ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at ψ c1 =
        PiPer (RC.res ψ) ⟨fun {_} τ x u1 u2 =>
          (PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x).rel DSub.id u1 u2⟩ := by
      ext m τ f1 f2
      simp only [FamPer.at_rel, PiPer, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
        Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
    rw [hEq]
    refine perValid_pi (hC.res_valid ψ) (fun {m τ x1 x2} hx => ?_) (fun {m τ x1 x2} hx => ?_)
    · have hEqP : (FamPer.mk fun {_} τ x u1 u2 =>
          (PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x).rel DSub.id u1 u2).at τ x1 =
          PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x1 := by
        ext p ρ u1 u2
        simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
          Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
      rw [hEqP]
      exact perValid_pathP (((hC.res_valid ψ).res_valid τ).res_valid DSub.shift)
    · have hEq1 : (FamPer.mk fun {_} τ x u1 u2 =>
          (PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x).rel DSub.id u1 u2).at τ x1 =
          PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x1 := by
        ext p ρ u1 u2
        simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
          Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
      have hEq2 : (FamPer.mk fun {_} τ x u1 u2 =>
          (PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x).rel DSub.id u1 u2).at τ x2 =
          PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x2 := by
        ext p ρ u1 u2
        simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
          Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
      rw [hEq1, hEq2]
      exact pathPPer_eq_right (((hC.res_valid ψ).res_valid τ).res_valid DSub.shift)
        (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hx)
  · have hEq1 : (FamPer.mk fun {_} ψ c t1 t2 =>
        (PiPer (RC.res ψ) ⟨fun {_} τ x u1 u2 =>
          (PathPPer ((RC.res ψ).res τ).dshift (c.dsubst τ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at ψ c1 =
        PiPer (RC.res ψ) ⟨fun {_} τ x u1 u2 =>
          (PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x).rel DSub.id u1 u2⟩ := by
      ext m τ f1 f2
      simp only [FamPer.at_rel, PiPer, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
        Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
    have hEq2 : (FamPer.mk fun {_} ψ c t1 t2 =>
        (PiPer (RC.res ψ) ⟨fun {_} τ x u1 u2 =>
          (PathPPer ((RC.res ψ).res τ).dshift (c.dsubst τ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at ψ c2 =
        PiPer (RC.res ψ) ⟨fun {_} τ x u1 u2 =>
          (PathPPer ((RC.res ψ).res τ).dshift (c2.dsubst τ) x).rel DSub.id u1 u2⟩ := by
      ext m τ f1 f2
      simp only [FamPer.at_rel, PiPer, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
        Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
    rw [hEq1, hEq2]
    apply CubPer.eq_of_iff
    intro m τ f1 f2
    have hcτ : ∀ {p : Nat} (ρ : DSub p m) (x : Tm p 0),
        PathPPer ((RC.res ψ).res (DSub.comp ρ τ)).dshift (c1.dsubst (DSub.comp ρ τ)) x =
        PathPPer ((RC.res ψ).res (DSub.comp ρ τ)).dshift (c2.dsubst (DSub.comp ρ τ)) x := by
      intro p ρ x
      exact pathPPer_eq_left (((hC.res_valid ψ).res_valid (DSub.comp ρ τ)).res_valid DSub.shift)
        (by
          have h := hC.res (DSub.comp ρ τ) hc
          simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_assoc] using h)
    simp only [PiPer]
    constructor <;> intro h p ρ x1 x2 hx
    · rw [← hcτ ρ x1]; exact h ρ x1 x2 hx
    · rw [hcτ ρ x1]; exact h ρ x1 x2 hx

theorem perValid_isEquiv {S : Sig} {d : Nat} {RT RB : CubPer d} {fn : Tm d 0}
    (hT : PerValid S RT) (hB : PerValid S RB)
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id fn fn) :
    PerValid S (IsEquivPer RT RB fn) := by
  have hAtEq : ∀ {k : Nat} (ψ : DSub k d) (b : Tm k 0),
      (FamPer.mk fun {_} ψ b t1 t2 =>
        (IsContrPer (HfiberPer (RT.res ψ) (RB.res ψ) (fn.dsubst ψ) b)).rel DSub.id t1 t2).at ψ b =
      IsContrPer (HfiberPer (RT.res ψ) (RB.res ψ) (fn.dsubst ψ) b) := by
    intro k ψ b
    ext m τ u1 u2
    rw [FamPer.at_rel, ← CubPer.res_rel_id, isContrPer_res, hfiberPer_res,
      CubPer.res_comp, CubPer.res_comp, Tm.dsubst_comp]
  refine perValid_pi hB (fun {k ψ b1 b2} hb => ?_) (fun {k ψ b1 b2} hb => ?_)
  · rw [hAtEq]
    refine perValid_isContr (perValid_hfiber (hT.res_valid ψ) (hB.res_valid ψ) ?_)
    intro m τ a1 a2 ha
    have h := hfn (DSub.comp τ ψ) a1 a2 (by
      simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
    simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h
  · rw [hAtEq, hAtEq]
    have hfib : HfiberPer (RT.res ψ) (RB.res ψ) (fn.dsubst ψ) b1 =
        HfiberPer (RT.res ψ) (RB.res ψ) (fn.dsubst ψ) b2 := by
      apply CubPer.eq_of_iff
      intro m τ p1 p2
      simp only [HfiberPer, SigmaPer]
      have hbτ : (RB.res ψ).rel τ (b1.dsubst τ) (b2.dsubst τ) := by
        simpa only [CubPer.res_rel] using hB.res τ hb
      have hpeq : ∀ x : Tm m 0,
          PathPPer ((RB.res ψ).res τ).dshift (.app ((fn.dsubst ψ).dsubst τ) x) (b1.dsubst τ) =
          PathPPer ((RB.res ψ).res τ).dshift (.app ((fn.dsubst ψ).dsubst τ) x) (b2.dsubst τ) := fun x =>
        pathPPer_eq_right (((hB.res_valid ψ).res_valid τ).res_valid DSub.shift)
          (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hbτ)
      constructor <;> rintro ⟨hf, hs⟩
      · exact ⟨hf, by rw [← hpeq (.fst p1)]; exact hs⟩
      · exact ⟨hf, by rw [hpeq (.fst p1)]; exact hs⟩
    rw [hfib]

theorem perValid_equiv {S : Sig} {d : Nat} {RT RB : CubPer d}
    (hT : PerValid S RT) (hB : PerValid S RB) : PerValid S (EquivPer RT RB) := by
  have hPi : PerValid S (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩) :=
    perValid_arrow hT hB
  have hAtEq : ∀ {k : Nat} (ψ : DSub k d) (f : Tm k 0),
      (FamPer.mk fun {_} ψ fn t1 t2 =>
        (IsEquivPer (RT.res ψ) (RB.res ψ) fn).rel DSub.id t1 t2).at ψ f =
      IsEquivPer (RT.res ψ) (RB.res ψ) f := by
    intro k ψ f
    ext m τ u1 u2
    rw [FamPer.at_rel, ← CubPer.res_rel_id, isEquivPer_res, CubPer.res_comp, CubPer.res_comp]
  refine perValid_sigma hPi (fun {k ψ f1 f2} hf => ?_) (fun {k ψ f1 f2} hf => ?_)
  · rw [hAtEq]
    refine perValid_isEquiv (hT.res_valid ψ) (hB.res_valid ψ) ?_
    intro m τ a1 a2 ha
    have h1' := hf τ a1 a1 (hT.refl_left (by simpa only [CubPer.res_rel, DSub.comp_id] using ha))
    have h2' := hf τ a2 a1 (hT.sym (by simpa only [CubPer.res_rel, DSub.comp_id] using ha))
    simpa only [CubPer.res_rel, DSub.comp_id] using hB.trans h1' (hB.sym h2')
  · rw [hAtEq, hAtEq]
    apply CubPer.eq_of_iff
    intro m τ e1 e2
    simp only [IsEquivPer, PiPer]
    have hfib : ∀ {p : Nat} (ρ : DSub p m) (b : Tm p 0),
        HfiberPer ((RT.res ψ).res (DSub.comp ρ τ)) ((RB.res ψ).res (DSub.comp ρ τ))
          (f1.dsubst (DSub.comp ρ τ)) b =
        HfiberPer ((RT.res ψ).res (DSub.comp ρ τ)) ((RB.res ψ).res (DSub.comp ρ τ))
          (f2.dsubst (DSub.comp ρ τ)) b := by
      intro p ρ b
      apply CubPer.eq_of_iff
      intro q σ p1 p2
      simp only [HfiberPer, SigmaPer]
      constructor <;> rintro ⟨hx, hs⟩
      · have hxr := ((hT.res_valid ψ).res_valid (DSub.comp ρ τ)).refl_left hx
        have hfapp : ((RB.res ψ).res (DSub.comp ρ τ)).rel σ
            (.app ((f1.dsubst (DSub.comp ρ τ)).dsubst σ) (.fst p1))
            (.app ((f2.dsubst (DSub.comp ρ τ)).dsubst σ) (.fst p1)) := by
          rw [Tm.dsubst_comp, Tm.dsubst_comp]
          have h := hf (DSub.comp σ (DSub.comp ρ τ)) (.fst p1) (.fst p1) (by
            simpa only [CubPer.res_rel, DSub.comp_assoc] using hxr)
          simpa only [CubPer.res_rel, DSub.comp_assoc] using h
        have hpeq := pathPPer_eq_left (a1 := b.dsubst σ)
          ((((hB.res_valid ψ).res_valid (DSub.comp ρ τ)).res_valid σ).res_valid DSub.shift)
          (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hfapp)
        exact ⟨hx, by rw [← hpeq]; exact hs⟩
      · have hxr := ((hT.res_valid ψ).res_valid (DSub.comp ρ τ)).refl_left hx
        have hfapp : ((RB.res ψ).res (DSub.comp ρ τ)).rel σ
            (.app ((f1.dsubst (DSub.comp ρ τ)).dsubst σ) (.fst p1))
            (.app ((f2.dsubst (DSub.comp ρ τ)).dsubst σ) (.fst p1)) := by
          rw [Tm.dsubst_comp, Tm.dsubst_comp]
          have h := hf (DSub.comp σ (DSub.comp ρ τ)) (.fst p1) (.fst p1) (by
            simpa only [CubPer.res_rel, DSub.comp_assoc] using hxr)
          simpa only [CubPer.res_rel, DSub.comp_assoc] using h
        have hpeq := pathPPer_eq_left (a1 := b.dsubst σ)
          ((((hB.res_valid ψ).res_valid (DSub.comp ρ τ)).res_valid σ).res_valid DSub.shift)
          (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hfapp)
        exact ⟨hx, by rw [hpeq]; exact hs⟩
    constructor <;> intro h p ρ b1 b2 hb
    · rw [← hfib ρ b1]; exact h ρ b1 b2 hb
    · rw [hfib ρ b1]; exact h ρ b1 b2 hb

theorem perValid_glue {S : Sig} {d : Nat} {φ : Cof d} {e : Tm d 0} {RT RB : CubPer d}
    (hT : ∀ {k : Nat} {ψ : DSub k d}, CofSat ψ φ → PerValid S (RT.res ψ))
    (hB : PerValid S RB)
    (he : ∀ {k : Nat} {ψ : DSub k d}, CofSat ψ φ →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e.dsubst ψ) (e.dsubst ψ)) :
    PerValid S (GluePer φ e RT RB) where
  sym {k ψ g1 g2} h := by
    simp only [GluePer] at h ⊢
    by_cases hφ : CofSat ψ φ
    · simp only [hφ, ↓reduceIte] at h ⊢
      have hTv := hT hφ
      have h' : (RT.res ψ).rel DSub.id g1 g2 := by simpa only [CubPer.res_rel, DSub.id_comp] using h
      simpa only [CubPer.res_rel, DSub.id_comp] using hTv.sym h'
    · simp only [hφ, ↓reduceIte] at h ⊢
      refine ⟨fun τ hτφ => ?_, fun σ hσφ φ1 φ2 e1 e2 B1 B2 hφ1 hφ2 he1 he2 =>
        hB.sym (h.2 σ hσφ φ2 φ1 e2 e1 B2 B1 hφ2 hφ1 he2 he1)⟩
      have hTv := hT hτφ
      have h' : (RT.res (DSub.comp τ ψ)).rel DSub.id (g1.dsubst τ) (g2.dsubst τ) := by
        simpa only [CubPer.res_rel, DSub.id_comp] using h.1 τ hτφ
      simpa only [CubPer.res_rel, DSub.id_comp] using hTv.sym h'
  trans {k ψ g1 g2 g3} h12 h23 := by
    simp only [GluePer] at h12 h23 ⊢
    by_cases hφ : CofSat ψ φ
    · simp only [hφ, ↓reduceIte] at h12 h23 ⊢
      have hTv := hT hφ
      have h1' : (RT.res ψ).rel DSub.id g1 g2 := by simpa only [CubPer.res_rel, DSub.id_comp] using h12
      have h2' : (RT.res ψ).rel DSub.id g2 g3 := by simpa only [CubPer.res_rel, DSub.id_comp] using h23
      simpa only [CubPer.res_rel, DSub.id_comp] using hTv.trans h1' h2'
    · simp only [hφ, ↓reduceIte] at h12 h23 ⊢
      refine ⟨fun τ hτφ => ?_, fun σ hσφ φ1 φ3 e1 e3 B1 B3 hφ1 hφ3 he1 he3 => ?_⟩
      · have hTv := hT hτφ
        have h1' : (RT.res (DSub.comp τ ψ)).rel DSub.id (g1.dsubst τ) (g2.dsubst τ) := by
          simpa only [CubPer.res_rel, DSub.id_comp] using h12.1 τ hτφ
        have h2' : (RT.res (DSub.comp τ ψ)).rel DSub.id (g2.dsubst τ) (g3.dsubst τ) := by
          simpa only [CubPer.res_rel, DSub.id_comp] using h23.1 τ hτφ
        simpa only [CubPer.res_rel, DSub.id_comp] using hTv.trans h1' h2'
      · have hmidφ : ∀ {p : Nat} (τ : DSub p _),
            CofSat τ (φ.dsubst (DSub.comp σ ψ)) ↔ CofSat (DSub.comp τ (DSub.comp σ ψ)) φ :=
          fun τ => cofSat_dsubst τ (DSub.comp σ ψ) φ
        have hmide : ∀ {p : Nat} (τ : DSub p _), CofSat (DSub.comp τ (DSub.comp σ ψ)) φ →
            (EquivPer (RT.res (DSub.comp τ (DSub.comp σ ψ))) (RB.res (DSub.comp τ (DSub.comp σ ψ)))).rel DSub.id
              ((e.dsubst (DSub.comp σ ψ)).dsubst τ) (e.dsubst (DSub.comp τ (DSub.comp σ ψ))) :=
          fun τ hτ => by rw [Tm.dsubst_comp]; exact he hτ
        exact hB.trans
          (h12.2 σ hσφ φ1 (φ.dsubst (DSub.comp σ ψ)) e1 (e.dsubst (DSub.comp σ ψ)) B1 .unit hφ1 hmidφ he1 hmide)
          (h23.2 σ hσφ (φ.dsubst (DSub.comp σ ψ)) φ3 (e.dsubst (DSub.comp σ ψ)) e3 .unit B3 hmidφ hφ3 hmide he3)
  res {m k ψ g1 g2} σ h := by
    simp only [GluePer] at h ⊢
    by_cases hφ : CofSat ψ φ
    · simp only [hφ, ↓reduceIte] at h
      have hσφ := cofSat_mono σ ψ φ hφ
      simp only [hσφ, ↓reduceIte]
      have hTv := hT hφ
      have h' : (RT.res ψ).rel DSub.id g1 g2 := by simpa only [CubPer.res_rel, DSub.id_comp] using h
      simpa only [CubPer.res_rel, DSub.comp_id] using hTv.res σ h'
    · simp only [hφ, ↓reduceIte] at h
      by_cases hσφ : CofSat (DSub.comp σ ψ) φ
      · simp only [hσφ, ↓reduceIte]; exact h.1 σ hσφ
      · simp only [hσφ, ↓reduceIte]
        refine ⟨fun τ hτφ => ?_, fun ρ hρφ φ1 φ2 e1 e2 B1 B2 hφ1 hφ2 he1 he2 => ?_⟩
        · rw [DSub.comp_assoc, Tm.dsubst_comp, Tm.dsubst_comp]
          exact h.1 (DSub.comp τ σ) (by rwa [← DSub.comp_assoc])
        · rw [DSub.comp_assoc, Tm.dsubst_comp, Tm.dsubst_comp]
          exact h.2 (DSub.comp ρ σ) (by rwa [← DSub.comp_assoc]) φ1 φ2 e1 e2 B1 B2
            (fun τ => by rw [← DSub.comp_assoc]; exact hφ1 τ)
            (fun τ => by rw [← DSub.comp_assoc]; exact hφ2 τ)
            (fun τ hτ => by rw [← DSub.comp_assoc] at hτ ⊢; exact he1 τ hτ)
            (fun τ hτ => by rw [← DSub.comp_assoc] at hτ ⊢; exact he2 τ hτ)
  coh_exp {k ψ g1 g2 g1' g2'} h' hexp := by
    simp only [GluePer] at h' ⊢
    by_cases hφ : CofSat ψ φ
    · simp only [hφ, ↓reduceIte] at h' ⊢
      have hTv := hT hφ
      have ht' : (RT.res ψ).rel DSub.id g1' g2' := by simpa only [CubPer.res_rel, DSub.id_comp] using h'
      have hr : (RT.res ψ).rel DSub.id g1 g2 := by
        refine hTv.coh_exp ht' (fun τ => ?_)
        obtain ⟨u1, u2, hs1, hs2, hr1, hr2⟩ := hexp τ
        have hτφ := cofSat_mono τ ψ φ hφ
        simp only [GluePer, hτφ, ↓reduceIte] at hr1 hr2
        exact ⟨u1, u2, hs1, hs2,
          by simpa only [CubPer.res_rel, DSub.comp_id] using hr1,
          by simpa only [CubPer.res_rel, DSub.comp_id] using hr2⟩
      simpa only [CubPer.res_rel, DSub.id_comp] using hr
    · simp only [hφ, ↓reduceIte] at h' ⊢
      have hFace : ∀ {m : Nat} (τ : DSub m k), CofSat (DSub.comp τ ψ) φ →
          RT.rel (DSub.comp τ ψ) (g1.dsubst τ) (g2.dsubst τ) ∧
          RT.rel (DSub.comp τ ψ) (g1.dsubst τ) (g1'.dsubst τ) ∧
          RT.rel (DSub.comp τ ψ) (g2.dsubst τ) (g2'.dsubst τ) := by
        intro m τ hτφ
        have hTv := hT hτφ
        have ht' : (RT.res (DSub.comp τ ψ)).rel DSub.id (g1'.dsubst τ) (g2'.dsubst τ) := by
          simpa only [CubPer.res_rel, DSub.id_comp] using h'.1 τ hτφ
        have hr1 : (RT.res (DSub.comp τ ψ)).rel DSub.id (g1.dsubst τ) (g1'.dsubst τ) := by
          refine hTv.coh_exp_left (hTv.refl_left ht') (fun ρ => ?_)
          obtain ⟨u1, _, hs1, _, hu1, _⟩ := hexp (DSub.comp ρ τ)
          have hρτφ : CofSat (DSub.comp (DSub.comp ρ τ) ψ) φ := by
            rw [← DSub.comp_assoc]; exact cofSat_mono ρ _ φ hτφ
          simp only [GluePer, hρτφ, ↓reduceIte] at hu1
          rw [← Tm.dsubst_comp] at hs1
          exact ⟨u1, hs1, by simpa only [CubPer.res_rel, DSub.comp_id, ← DSub.comp_assoc, Tm.dsubst_comp] using hu1⟩
        have hr2 : (RT.res (DSub.comp τ ψ)).rel DSub.id (g2.dsubst τ) (g2'.dsubst τ) := by
          refine hTv.coh_exp_left (hTv.refl_right ht') (fun ρ => ?_)
          obtain ⟨_, u2, _, hs2, _, hu2⟩ := hexp (DSub.comp ρ τ)
          have hρτφ : CofSat (DSub.comp (DSub.comp ρ τ) ψ) φ := by
            rw [← DSub.comp_assoc]; exact cofSat_mono ρ _ φ hτφ
          simp only [GluePer, hρτφ, ↓reduceIte] at hu2
          rw [← Tm.dsubst_comp] at hs2
          exact ⟨u2, hs2, by simpa only [CubPer.res_rel, DSub.comp_id, ← DSub.comp_assoc, Tm.dsubst_comp] using hu2⟩
        have hr12 := hTv.trans hr1 (hTv.trans ht' (hTv.sym hr2))
        simp only [CubPer.res_rel, DSub.id_comp] at hr1 hr2 hr12
        exact ⟨hr12, hr1, hr2⟩
      refine ⟨fun τ hτφ => (hFace τ hτφ).1, fun σ hσφ φ1 φ2 e1 e2 B1 B2 hφ1 hφ2 he1 he2 => ?_⟩
      refine hB.coh_exp (h'.2 σ hσφ φ1 φ2 e1 e2 B1 B2 hφ1 hφ2 he1 he2) fun τ => ?_
      by_cases hτφ : CofSat (DSub.comp τ (DSub.comp σ ψ)) φ
      · have hτφ1 := (hφ1 τ).mpr hτφ
        have hτφ2 := (hφ2 τ).mpr hτφ
        have ht1 := (cofEvalId_dsubst_iff τ φ1).mpr hτφ1
        have ht2 := (cofEvalId_dsubst_iff τ φ2).mpr hτφ2
        have hTv := hT hτφ
        have hEv := perValid_equiv hTv (hB.res_valid (DSub.comp τ (DSub.comp σ ψ)))
        have he1r := hEv.refl_left (he1 τ hτφ)
        have he2r := hEv.refl_left (he2 τ hτφ)
        have hfg := hFace (DSub.comp τ σ) (by rwa [← DSub.comp_assoc])
        simp only [← DSub.comp_assoc, ← Tm.dsubst_comp] at hfg
        have happ1 : RB.rel (DSub.comp τ (DSub.comp σ ψ))
            (.app (.fst (e1.dsubst τ)) ((g1.dsubst σ).dsubst τ))
            (.app (.fst (e1.dsubst τ)) ((g1'.dsubst σ).dsubst τ)) := by
          have h0 := he1r.1 DSub.id _ _ (by simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc] using hfg.2.1)
          simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
        have happ2 : RB.rel (DSub.comp τ (DSub.comp σ ψ))
            (.app (.fst (e2.dsubst τ)) ((g2.dsubst σ).dsubst τ))
            (.app (.fst (e2.dsubst τ)) ((g2'.dsubst σ).dsubst τ)) := by
          have h0 := he2r.1 DSub.id _ _ (by simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc] using hfg.2.2)
          simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
        have hstep1' : ∀ {p : Nat} (ρ : DSub p _),
            Steps S (((Tm.unglue φ1 e1 B1 (g1'.dsubst σ)).dsubst τ).dsubst ρ)
              ((Tm.app (.fst (e1.dsubst τ)) ((g1'.dsubst σ).dsubst τ)).dsubst ρ) := fun ρ => by
          have hρ1 : CofSat ρ (φ1.dsubst τ) := (cofSat_dsubst ρ τ φ1).mpr (cofSat_mono ρ τ φ1 hτφ1)
          exact Steps.single (Step.unglue_face _ _ _ _ ((cofEvalId_dsubst_iff ρ (φ1.dsubst τ)).mpr hρ1))
        have hstep2' : ∀ {p : Nat} (ρ : DSub p _),
            Steps S (((Tm.unglue φ2 e2 B2 (g2'.dsubst σ)).dsubst τ).dsubst ρ)
              ((Tm.app (.fst (e2.dsubst τ)) ((g2'.dsubst σ).dsubst τ)).dsubst ρ) := fun ρ => by
          have hρ2 : CofSat ρ (φ2.dsubst τ) := (cofSat_dsubst ρ τ φ2).mpr (cofSat_mono ρ τ φ2 hτφ2)
          exact Steps.single (Step.unglue_face _ _ _ _ ((cofEvalId_dsubst_iff ρ (φ2.dsubst τ)).mpr hρ2))
        exact ⟨.app (.fst (e1.dsubst τ)) ((g1.dsubst σ).dsubst τ),
          .app (.fst (e2.dsubst τ)) ((g2.dsubst σ).dsubst τ),
          Steps.single (Step.unglue_face _ _ _ _ ht1),
          Steps.single (Step.unglue_face _ _ _ _ ht2),
          hB.coh_exp_step_right happ1 hstep1',
          hB.coh_exp_step_right happ2 hstep2'⟩
      · have hf1 : cofEvalId (φ1.dsubst τ) = false :=
          (cofEvalId_dsubst_false_iff τ φ1).mpr (fun h => hτφ ((hφ1 τ).mp h))
        have hf2 : cofEvalId (φ2.dsubst τ) = false :=
          (cofEvalId_dsubst_false_iff τ φ2).mpr (fun h => hτφ ((hφ2 τ).mp h))
        obtain ⟨u1, u2, hs1, hs2, hu1, hu2⟩ := hexp (DSub.comp τ σ)
        have hτσφ : ¬ CofSat (DSub.comp (DSub.comp τ σ) ψ) φ := by rwa [← DSub.comp_assoc]
        simp only [GluePer, hτσφ, ↓reduceIte] at hu1 hu2
        rw [← Tm.dsubst_comp] at hs1 hs2
        have hd : ∀ {p : Nat} (ρ : DSub p _),
            DSub.comp ρ (DSub.comp DSub.id (DSub.comp (DSub.comp τ σ) ψ)) =
            DSub.comp (DSub.comp ρ τ) (DSub.comp σ ψ) := fun ρ => by
          simp only [DSub.id_comp, DSub.comp_assoc]
        have h1 := hu1.2 DSub.id (by rwa [DSub.id_comp]) (φ1.dsubst τ) (φ1.dsubst τ)
          (e1.dsubst τ) (e1.dsubst τ) (B1.dsubst τ) (B1.dsubst τ)
          (fun ρ => by rw [cofSat_dsubst, hd]; exact hφ1 (DSub.comp ρ τ))
          (fun ρ => by rw [cofSat_dsubst, hd]; exact hφ1 (DSub.comp ρ τ))
          (fun ρ hρ => by rw [hd] at hρ ⊢; rw [Tm.dsubst_comp]; exact he1 (DSub.comp ρ τ) hρ)
          (fun ρ hρ => by rw [hd] at hρ ⊢; rw [Tm.dsubst_comp]; exact he1 (DSub.comp ρ τ) hρ)
        have h2 := hu2.2 DSub.id (by rwa [DSub.id_comp]) (φ2.dsubst τ) (φ2.dsubst τ)
          (e2.dsubst τ) (e2.dsubst τ) (B2.dsubst τ) (B2.dsubst τ)
          (fun ρ => by rw [cofSat_dsubst, hd]; exact hφ2 (DSub.comp ρ τ))
          (fun ρ => by rw [cofSat_dsubst, hd]; exact hφ2 (DSub.comp ρ τ))
          (fun ρ hρ => by rw [hd] at hρ ⊢; rw [Tm.dsubst_comp]; exact he2 (DSub.comp ρ τ) hρ)
          (fun ρ hρ => by rw [hd] at hρ ⊢; rw [Tm.dsubst_comp]; exact he2 (DSub.comp ρ τ) hρ)
        simp only [DSub.id_comp, Tm.dsubst_id, ← Tm.dsubst_comp] at h1 h2
        rw [← DSub.comp_assoc] at h1 h2
        exact ⟨.unglue (φ1.dsubst τ) (e1.dsubst τ) (B1.dsubst τ) u1,
          .unglue (φ2.dsubst τ) (e2.dsubst τ) (B2.dsubst τ) u2,
          steps_unglue hf1 hs1, steps_unglue hf2 hs2, h1, h2⟩

theorem gluePer_eq {S : Sig} {d : Nat} {φ1 φ2 : Cof d} {e1 e2 : Tm d 0}
    {RT1 RT2 RB1 RB2 : CubPer d}
    (hT : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 → PerValid S (RT1.res ψ))
    (hB : PerValid S RB1)
    (hφ : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 ↔ CofSat ψ φ2)
    (hRT : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 → RT1.res ψ = RT2.res ψ)
    (hRB : RB1 = RB2)
    (he : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 →
      (EquivPer (RT1.res ψ) (RB1.res ψ)).rel DSub.id (e1.dsubst ψ) (e2.dsubst ψ)) :
    GluePer φ1 e1 RT1 RB1 = GluePer φ2 e2 RT2 RB2 := by
  subst hRB
  apply CubPer.eq_of_iff
  intro k ψ g1 g2
  have hRTpt : ∀ {m : Nat} (ρ : DSub m d), CofSat ρ φ1 →
      ∀ u1 u2, RT1.rel ρ u1 u2 ↔ RT2.rel ρ u1 u2 := by
    intro m ρ hρ u1 u2
    have h : (RT1.res ρ).rel DSub.id u1 u2 = (RT2.res ρ).rel DSub.id u1 u2 := by rw [hRT ρ hρ]
    simp only [CubPer.res_rel, DSub.id_comp] at h
    exact iff_of_eq h
  simp only [GluePer]
  by_cases hψ : CofSat ψ φ1
  · have hψ2 := (hφ ψ).mp hψ
    simp only [hψ, hψ2, ↓reduceIte]
    exact hRTpt ψ hψ g1 g2
  · have hψ2 : ¬ CofSat ψ φ2 := fun h => hψ ((hφ ψ).mpr h)
    simp only [hψ, hψ2, ↓reduceIte]
    constructor
    · rintro ⟨hF, hU⟩
      refine ⟨fun τ hτ2 => (hRTpt _ ((hφ _).mpr hτ2) _ _).mp (hF τ ((hφ _).mpr hτ2)),
        fun σ hσ2 φa φb ea eb Ba Bb hφa hφb hea heb => ?_⟩
      have hσ1 : ¬ CofSat (DSub.comp σ ψ) φ1 := fun h => hσ2 ((hφ _).mp h)
      refine hU σ hσ1 φa φb ea eb Ba Bb
        (fun τ => (hφa τ).trans (hφ _).symm)
        (fun τ => (hφb τ).trans (hφ _).symm)
        (fun τ hτ1 => ?_) (fun τ hτ1 => ?_)
      · have hEv := perValid_equiv (hT _ hτ1) (hB.res_valid (DSub.comp τ (DSub.comp σ ψ)))
        have h0 := hea τ ((hφ _).mp hτ1)
        rw [← hRT _ hτ1] at h0
        exact hEv.trans h0 (hEv.sym (he _ hτ1))
      · have hEv := perValid_equiv (hT _ hτ1) (hB.res_valid (DSub.comp τ (DSub.comp σ ψ)))
        have h0 := heb τ ((hφ _).mp hτ1)
        rw [← hRT _ hτ1] at h0
        exact hEv.trans h0 (hEv.sym (he _ hτ1))
    · rintro ⟨hF, hU⟩
      refine ⟨fun τ hτ1 => (hRTpt _ hτ1 _ _).mpr (hF τ ((hφ _).mp hτ1)),
        fun σ hσ1 φa φb ea eb Ba Bb hφa hφb hea heb => ?_⟩
      have hσ2 : ¬ CofSat (DSub.comp σ ψ) φ2 := fun h => hσ1 ((hφ _).mpr h)
      refine hU σ hσ2 φa φb ea eb Ba Bb
        (fun τ => (hφa τ).trans (hφ _))
        (fun τ => (hφb τ).trans (hφ _))
        (fun τ hτ2 => ?_) (fun τ hτ2 => ?_)
      · have hτ1 := (hφ _).mpr hτ2
        have hEv := perValid_equiv (hT _ hτ1) (hB.res_valid (DSub.comp τ (DSub.comp σ ψ)))
        have h0 := hEv.trans (hea τ hτ1) (he _ hτ1)
        rwa [hRT _ hτ1] at h0
      · have hτ1 := (hφ _).mpr hτ2
        have hEv := perValid_equiv (hT _ hτ1) (hB.res_valid (DSub.comp τ (DSub.comp σ ψ)))
        have h0 := hEv.trans (heb τ hτ1) (he _ hτ1)
        rwa [hRT _ hτ1] at h0


end Feijoa.Model
