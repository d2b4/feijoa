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

/-! ## 5. Stratified Canonical-Type Universe (`SemTyStep`, `SemTyAt`, `UnivPer`) -/

/-- Type-level semantic relation predicate for all universe levels strictly below `l`. -/
abbrev BelowPred (l : Nat) : Type :=
  ∀ {j : Nat}, j < l → ∀ {d : Nat}, Ty d 0 → Ty d 0 → CubPer d → Prop

/-- Semantic PER for codes in `U j` (`j < l`), parameterized by `Below`.
    Two codes `a1, a2 : Tm k 0` are equal in `U j` iff `El a1` and `El a2` denote
    the same semantic type at level `j`. -/
def UnivPerBelow {l : Nat} (Below : BelowPred l) (j : Nat) (hj : j < l) {d : Nat} : CubPer d where
  rel {_} _ a1 a2 := ∃ R : CubPer _, Below hj (.el a1) (.el a2) R

theorem univPerBelow_res {l : Nat} (Below : BelowPred l) (j : Nat) (hj : j < l)
    {k d : Nat} (σ : DSub k d) :
    (UnivPerBelow Below j hj).res σ = UnivPerBelow Below j hj := by
  ext m τ a1 a2; rfl

mutual
  /-- Unified open-dimension canonical-type semantic equality at level `l`, one step above `Below`.
      Every compound constructor carries top-level witness types at dimension `d` so that
      head reductions at all cube restrictions `ψ` are coherently equal to the restricted
      witnesses (preventing head drift even across empty-PER types like `Empty` vs `Unit → Empty`). -/
  inductive SemTyStep (S : Sig) {l : Nat} (Below : BelowPred l) :
      {d : Nat} → Ty d 0 → Ty d 0 → CubPer d → Prop where
    | empty {d : Nat} {T1 T2 : Ty d 0} :
        (∀ {k : Nat} (ψ : DSub k d),
          TySteps S (T1.dsubst ψ) .empty ∧ TySteps S (T2.dsubst ψ) .empty) →
        SemTyStep S Below T1 T2 EmptyPer
    | unit {d : Nat} {T1 T2 : Ty d 0} :
        (∀ {k : Nat} (ψ : DSub k d),
          TySteps S (T1.dsubst ψ) .unit ∧ TySteps S (T2.dsubst ψ) .unit) →
        SemTyStep S Below T1 T2 (UnitPer S)
    | bool {d : Nat} {T1 T2 : Ty d 0} :
        (∀ {k : Nat} (ψ : DSub k d),
          TySteps S (T1.dsubst ψ) .bool ∧ TySteps S (T2.dsubst ψ) .bool) →
        SemTyStep S Below T1 T2 (BoolPer S)
    | nat {d : Nat} {T1 T2 : Ty d 0} :
        (∀ {k : Nat} (ψ : DSub k d),
          TySteps S (T1.dsubst ψ) .nat ∧ TySteps S (T2.dsubst ψ) .nat) →
        SemTyStep S Below T1 T2 (NatPer S)
    | u {d : Nat} {T1 T2 : Ty d 0} (j : Nat) (hj : j < l) :
        (∀ {k : Nat} (ψ : DSub k d),
          (∃ j1 : Lvl, j1.eval0 = j ∧ TySteps S (T1.dsubst ψ) (.u j1)) ∧
          (∃ j2 : Lvl, j2.eval0 = j ∧ TySteps S (T2.dsubst ψ) (.u j2))) →
        SemTyStep S Below T1 T2 (UnivPerBelow Below j hj)
    | sum {d : Nat} {T1 T2 A10 B10 A20 B20 : Ty d 0} {RA RB : CubPer d} :
        TySteps S T1 (.sum A10 B10) →
        TySteps S T2 (.sum A20 B20) →
        SemTyStep S Below A10 A20 RA →
        SemTyStep S Below B10 B20 RB →
        (∀ {k : Nat} (ψ : DSub k d),
          SumBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (B10.dsubst ψ) (A20.dsubst ψ) (B20.dsubst ψ) (RA.res ψ) (RB.res ψ)) →
        SemTyStep S Below T1 T2 (SumPer S RA RB)
    | pi {d : Nat} {T1 T2 A10 A20 : Ty d 0} {B10 B20 : Ty d 1} {RA : CubPer d} {RB : FamPer d} :
        TySteps S T1 (.pi A10 B10) →
        TySteps S T2 (.pi A20 B20) →
        SemTyStep S Below A10 A20 RA →
        (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
          SemTyStep S Below ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) →
        (∀ {k : Nat} (ψ : DSub k d),
          PiBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ) (B10.dsubst ψ) (B20.dsubst ψ) (RA.res ψ) (RB.res ψ)) →
        SemTyStep S Below T1 T2 (PiPer RA RB)
    | sigma {d : Nat} {T1 T2 A10 A20 : Ty d 0} {B10 B20 : Ty d 1} {RA : CubPer d} {RB : FamPer d} :
        TySteps S T1 (.sigma A10 B10) →
        TySteps S T2 (.sigma A20 B20) →
        SemTyStep S Below A10 A20 RA →
        (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
          SemTyStep S Below ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) →
        (∀ {k : Nat} (ψ : DSub k d),
          SigmaBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ) (B10.dsubst ψ) (B20.dsubst ψ) (RA.res ψ) (RB.res ψ)) →
        SemTyStep S Below T1 T2 (SigmaPer RA RB)
    | pathP {d : Nat} {T1 T2 : Ty d 0} {A10 A20 : Ty (d + 1) 0} {a0 a1 a00 a10 b00 b10 : Tm d 0}
        {RA : CubPer (d + 1)} :
        TySteps S T1 (.pathP A10 a00 a10) →
        TySteps S T2 (.pathP A20 b00 b10) →
        SemTyStep S Below A10 A20 RA →
        RA.rel (DSub.single .zero) a00 a0 →
        RA.rel (DSub.single .zero) b00 a0 →
        RA.rel (DSub.single .one) a10 a1 →
        RA.rel (DSub.single .one) b10 a1 →
        (∀ {k : Nat} (ψ : DSub k d),
          PathPBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst (DSub.lift ψ)) (A20.dsubst (DSub.lift ψ))
            (a0.dsubst ψ) (a1.dsubst ψ) (RA.res (DSub.lift ψ))) →
        SemTyStep S Below T1 T2 (PathPPer RA a0 a1)
    | glue {d : Nat} {T1 T2 G10 G20 B10 B20 : Ty d 0} {φ φ10 φ20 : Cof d} {e e10 e20 : Tm d 0}
        {RT RB : CubPer d} :
        cofEvalId φ = false →
        cofEvalId φ10 = false →
        cofEvalId φ20 = false →
        TySteps S T1 (.glue φ10 G10 e10 B10) →
        TySteps S T2 (.glue φ20 G20 e20 B20) →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ10 ↔ CofSat ψ φ) →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ20 ↔ CofSat ψ φ) →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
          SemTyStep S Below (G10.dsubst ψ) (G20.dsubst ψ) (RT.res ψ)) →
        SemTyStep S Below B10 B20 RB →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
          (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e10.dsubst ψ) (e.dsubst ψ) ∧
          (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e20.dsubst ψ) (e.dsubst ψ)) →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
          SemTyStep S Below (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ)) →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
          SemTyStep S Below (T1.dsubst ψ) (G10.dsubst ψ) (RT.res ψ)) →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
          SemTyStep S Below (T2.dsubst ψ) (G20.dsubst ψ) (RT.res ψ)) →
        (∀ {k : Nat} (ψ : DSub k d), ¬ CofSat ψ φ →
          GlueBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (φ.dsubst ψ) (G10.dsubst ψ) (G20.dsubst ψ) (B10.dsubst ψ) (B20.dsubst ψ)
            (e.dsubst ψ) (RT.res ψ) (RB.res ψ)) →
        SemTyStep S Below T1 T2 (GluePer φ e RT RB)
    | list {d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d} :
        TySteps S T1 (.list A10) →
        TySteps S T2 (.list A20) →
        SemTyStep S Below A10 A20 RA →
        (∀ {k : Nat} (ψ : DSub k d),
          ListBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ) (RA.res ψ)) →
        SemTyStep S Below T1 T2 (ListPer S RA)
    | s1 {d : Nat} {T1 T2 : Ty d 0} :
        (∀ {k : Nat} (ψ : DSub k d),
          TySteps S (T1.dsubst ψ) .s1 ∧ TySteps S (T2.dsubst ψ) .s1) →
        SemTyStep S Below T1 T2 (S1Per S)
    | susp {d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d} :
        TySteps S T1 (.susp A10) →
        TySteps S T2 (.susp A20) →
        SemTyStep S Below A10 A20 RA →
        (∀ {k : Nat} (ψ : DSub k d),
          SuspBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ) (RA.res ψ)) →
        SemTyStep S Below T1 T2 (SuspPer S RA)
    | trunc {d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d} :
        TySteps S T1 (.trunc A10) →
        TySteps S T2 (.trunc A20) →
        SemTyStep S Below A10 A20 RA →
        (∀ {k : Nat} (ψ : DSub k d),
          TruncBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ) (RA.res ψ)) →
        SemTyStep S Below T1 T2 (TruncPer S RA)

  inductive SumBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → CubPer k → CubPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 B10 A20 B20 A1 B1 A2 B2 : Ty k 0} {RA RB : CubPer k} :
        TySteps S T1 (.sum A1 B1) → TySteps S T2 (.sum A2 B2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below B1 B10 RB →
        SemTyStep S Below A2 A20 RA → SemTyStep S Below B2 B20 RB →
        SumBranch S Below T1 T2 A10 B10 A20 B20 RA RB

  inductive PiBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 1 → Ty k 1 → CubPer k → FamPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 : Ty k 0} {B10 B20 B1 B2 : Ty k 1} {RA : CubPer k} {RB : FamPer k} :
        TySteps S T1 (.pi A1 B1) → TySteps S T2 (.pi A2 B2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA.rel τ a a →
          SemTyStep S Below ((B1.dsubst τ).tsubst1 a) ((B10.dsubst τ).tsubst1 a) (RB.at τ a)) →
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA.rel τ a a →
          SemTyStep S Below ((B2.dsubst τ).tsubst1 a) ((B20.dsubst τ).tsubst1 a) (RB.at τ a)) →
        PiBranch S Below T1 T2 A10 A20 B10 B20 RA RB

  inductive SigmaBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 1 → Ty k 1 → CubPer k → FamPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 : Ty k 0} {B10 B20 B1 B2 : Ty k 1} {RA : CubPer k} {RB : FamPer k} :
        TySteps S T1 (.sigma A1 B1) → TySteps S T2 (.sigma A2 B2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA.rel τ a a →
          SemTyStep S Below ((B1.dsubst τ).tsubst1 a) ((B10.dsubst τ).tsubst1 a) (RB.at τ a)) →
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA.rel τ a a →
          SemTyStep S Below ((B2.dsubst τ).tsubst1 a) ((B20.dsubst τ).tsubst1 a) (RB.at τ a)) →
        SigmaBranch S Below T1 T2 A10 A20 B10 B20 RA RB

  inductive PathPBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty (k + 1) 0 → Ty (k + 1) 0 → Tm k 0 → Tm k 0 → CubPer (k + 1) → Prop where
    | mk {k : Nat} {T1 T2 : Ty k 0} {A10 A20 A1 A2 : Ty (k + 1) 0} {a0 a1 a0' a1' b0' b1' : Tm k 0}
        {RA : CubPer (k + 1)} :
        TySteps S T1 (.pathP A1 a0' a1') → TySteps S T2 (.pathP A2 b0' b1') →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        RA.rel (DSub.single .zero) a0' a0 → RA.rel (DSub.single .zero) b0' a0 →
        RA.rel (DSub.single .one) a1' a1 → RA.rel (DSub.single .one) b1' a1 →
        PathPBranch S Below T1 T2 A10 A20 a0 a1 RA

  inductive GlueBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Cof k → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Tm k 0 →
      CubPer k → CubPer k → Prop where
    | mk {k : Nat} {T1 T2 G10 G20 B10 B20 G1 G2 B1 B2 : Ty k 0} {φ φ1 φ2 : Cof k}
        {e e1 e2 : Tm k 0} {RT RB : CubPer k} :
        cofEvalId φ1 = false → cofEvalId φ2 = false →
        TySteps S T1 (.glue φ1 G1 e1 B1) → TySteps S T2 (.glue φ2 G2 e2 B2) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ2 ↔ CofSat τ φ) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
          SemTyStep S Below (G1.dsubst τ) (G10.dsubst τ) (RT.res τ)) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
          SemTyStep S Below (G2.dsubst τ) (G20.dsubst τ) (RT.res τ)) →
        SemTyStep S Below B1 B10 RB → SemTyStep S Below B2 B20 RB →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
          (EquivPer (RT.res τ) (RB.res τ)).rel DSub.id (e1.dsubst τ) (e.dsubst τ) ∧
          (EquivPer (RT.res τ) (RB.res τ)).rel DSub.id (e2.dsubst τ) (e.dsubst τ)) →
        GlueBranch S Below T1 T2 φ G10 G20 B10 B20 e RT RB

  inductive ListBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → CubPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 : Ty k 0} {RA : CubPer k} :
        TySteps S T1 (.list A1) → TySteps S T2 (.list A2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        ListBranch S Below T1 T2 A10 A20 RA

  inductive SuspBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → CubPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 : Ty k 0} {RA : CubPer k} :
        TySteps S T1 (.susp A1) → TySteps S T2 (.susp A2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        SuspBranch S Below T1 T2 A10 A20 RA

  inductive TruncBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → CubPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 : Ty k 0} {RA : CubPer k} :
        TySteps S T1 (.trunc A1) → TySteps S T2 (.trunc A2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        TruncBranch S Below T1 T2 A10 A20 RA
end

/-- Unpacked structural induction principle on `SemTyStep`, hiding the auxiliary `*Branch` types. -/
theorem SemTyStep.ind {S : Sig} {l : Nat} {Below : BelowPred l}
    (P : ∀ {d : Nat}, Ty d 0 → Ty d 0 → CubPer d → Prop)
    (hempty : ∀ {d : Nat} {T1 T2 : Ty d 0},
      (∀ {k : Nat} (ψ : DSub k d),
        TySteps S (T1.dsubst ψ) .empty ∧ TySteps S (T2.dsubst ψ) .empty) →
      P T1 T2 EmptyPer)
    (hunit : ∀ {d : Nat} {T1 T2 : Ty d 0},
      (∀ {k : Nat} (ψ : DSub k d),
        TySteps S (T1.dsubst ψ) .unit ∧ TySteps S (T2.dsubst ψ) .unit) →
      P T1 T2 (UnitPer S))
    (hbool : ∀ {d : Nat} {T1 T2 : Ty d 0},
      (∀ {k : Nat} (ψ : DSub k d),
        TySteps S (T1.dsubst ψ) .bool ∧ TySteps S (T2.dsubst ψ) .bool) →
      P T1 T2 (BoolPer S))
    (hnat : ∀ {d : Nat} {T1 T2 : Ty d 0},
      (∀ {k : Nat} (ψ : DSub k d),
        TySteps S (T1.dsubst ψ) .nat ∧ TySteps S (T2.dsubst ψ) .nat) →
      P T1 T2 (NatPer S))
    (hu : ∀ {d : Nat} {T1 T2 : Ty d 0} (j : Nat) (hj : j < l),
      (∀ {k : Nat} (ψ : DSub k d),
        (∃ j1 : Lvl, j1.eval0 = j ∧ TySteps S (T1.dsubst ψ) (.u j1)) ∧
        (∃ j2 : Lvl, j2.eval0 = j ∧ TySteps S (T2.dsubst ψ) (.u j2))) →
      P T1 T2 (UnivPerBelow Below j hj))
    (hsum : ∀ {d : Nat} {T1 T2 A10 B10 A20 B20 : Ty d 0} {RA RB : CubPer d},
      TySteps S T1 (.sum A10 B10) → TySteps S T2 (.sum A20 B20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      SemTyStep S Below B10 B20 RB → P B10 B20 RB →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 B1 A2 B2,
        TySteps S (T1.dsubst ψ) (.sum A1 B1) ∧ TySteps S (T2.dsubst ψ) (.sum A2 B2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below B1 (B10.dsubst ψ) (RB.res ψ) ∧ P B1 (B10.dsubst ψ) (RB.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below B2 (B20.dsubst ψ) (RB.res ψ) ∧ P B2 (B20.dsubst ψ) (RB.res ψ)) →
      P T1 T2 (SumPer S RA RB))
    (hpi : ∀ {d : Nat} {T1 T2 A10 A20 : Ty d 0} {B10 B20 : Ty d 1} {RA : CubPer d} {RB : FamPer d},
      TySteps S T1 (.pi A10 B10) → TySteps S T2 (.pi A20 B20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
        SemTyStep S Below ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1) ∧
        P ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2 B1 B2,
        TySteps S (T1.dsubst ψ) (.pi A1 B1) ∧ TySteps S (T2.dsubst ψ) (.pi A2 B2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ) ∧
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
          SemTyStep S Below ((B1.dsubst τ).tsubst1 a) (((B10.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a) ∧
          P ((B1.dsubst τ).tsubst1 a) (((B10.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a)) ∧
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
          SemTyStep S Below ((B2.dsubst τ).tsubst1 a) (((B20.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a) ∧
          P ((B2.dsubst τ).tsubst1 a) (((B20.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a))) →
      P T1 T2 (PiPer RA RB))
    (hsigma : ∀ {d : Nat} {T1 T2 A10 A20 : Ty d 0} {B10 B20 : Ty d 1} {RA : CubPer d} {RB : FamPer d},
      TySteps S T1 (.sigma A10 B10) → TySteps S T2 (.sigma A20 B20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
        SemTyStep S Below ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1) ∧
        P ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2 B1 B2,
        TySteps S (T1.dsubst ψ) (.sigma A1 B1) ∧ TySteps S (T2.dsubst ψ) (.sigma A2 B2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ) ∧
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
          SemTyStep S Below ((B1.dsubst τ).tsubst1 a) (((B10.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a) ∧
          P ((B1.dsubst τ).tsubst1 a) (((B10.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a)) ∧
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
          SemTyStep S Below ((B2.dsubst τ).tsubst1 a) (((B20.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a) ∧
          P ((B2.dsubst τ).tsubst1 a) (((B20.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a))) →
      P T1 T2 (SigmaPer RA RB))
    (hpathP : ∀ {d : Nat} {T1 T2 : Ty d 0} {A10 A20 : Ty (d + 1) 0} {a0 a1 a00 a10 b00 b10 : Tm d 0}
        {RA : CubPer (d + 1)},
      TySteps S T1 (.pathP A10 a00 a10) → TySteps S T2 (.pathP A20 b00 b10) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      RA.rel (DSub.single .zero) a00 a0 → RA.rel (DSub.single .zero) b00 a0 →
      RA.rel (DSub.single .one) a10 a1 → RA.rel (DSub.single .one) b10 a1 →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2 a0' a1' b0' b1',
        TySteps S (T1.dsubst ψ) (.pathP A1 a0' a1') ∧
        TySteps S (T2.dsubst ψ) (.pathP A2 b0' b1') ∧
        SemTyStep S Below A1 (A10.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
        P A1 (A10.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
        SemTyStep S Below A2 (A20.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
        P A2 (A20.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
        (RA.res (DSub.lift ψ)).rel (DSub.single .zero) a0' (a0.dsubst ψ) ∧
        (RA.res (DSub.lift ψ)).rel (DSub.single .zero) b0' (a0.dsubst ψ) ∧
        (RA.res (DSub.lift ψ)).rel (DSub.single .one) a1' (a1.dsubst ψ) ∧
        (RA.res (DSub.lift ψ)).rel (DSub.single .one) b1' (a1.dsubst ψ)) →
      P T1 T2 (PathPPer RA a0 a1))
    (hglue : ∀ {d : Nat} {T1 T2 G10 G20 B10 B20 : Ty d 0} {φ φ10 φ20 : Cof d} {e e10 e20 : Tm d 0}
        {RT RB : CubPer d},
      cofEvalId φ = false → cofEvalId φ10 = false → cofEvalId φ20 = false →
      TySteps S T1 (.glue φ10 G10 e10 B10) → TySteps S T2 (.glue φ20 G20 e20 B20) →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ10 ↔ CofSat ψ φ) →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ20 ↔ CofSat ψ φ) →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
        SemTyStep S Below (G10.dsubst ψ) (G20.dsubst ψ) (RT.res ψ) ∧
        P (G10.dsubst ψ) (G20.dsubst ψ) (RT.res ψ)) →
      SemTyStep S Below B10 B20 RB → P B10 B20 RB →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
        (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e10.dsubst ψ) (e.dsubst ψ) ∧
        (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e20.dsubst ψ) (e.dsubst ψ)) →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
        SemTyStep S Below (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ) ∧
        P (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ)) →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
        SemTyStep S Below (T1.dsubst ψ) (G10.dsubst ψ) (RT.res ψ) ∧
        P (T1.dsubst ψ) (G10.dsubst ψ) (RT.res ψ)) →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
        SemTyStep S Below (T2.dsubst ψ) (G20.dsubst ψ) (RT.res ψ) ∧
        P (T2.dsubst ψ) (G20.dsubst ψ) (RT.res ψ)) →
      (∀ {k : Nat} (ψ : DSub k d), ¬ CofSat ψ φ →
        ∃ φ1 G1 e1 B1 φ2 G2 e2 B2,
          cofEvalId φ1 = false ∧ cofEvalId φ2 = false ∧
          TySteps S (T1.dsubst ψ) (.glue φ1 G1 e1 B1) ∧
          TySteps S (T2.dsubst ψ) (.glue φ2 G2 e2 B2) ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ (φ.dsubst ψ)) ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ φ2 ↔ CofSat τ (φ.dsubst ψ)) ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ψ) →
            SemTyStep S Below (G1.dsubst τ) ((G10.dsubst ψ).dsubst τ) ((RT.res ψ).res τ) ∧
            P (G1.dsubst τ) ((G10.dsubst ψ).dsubst τ) ((RT.res ψ).res τ)) ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ψ) →
            SemTyStep S Below (G2.dsubst τ) ((G20.dsubst ψ).dsubst τ) ((RT.res ψ).res τ) ∧
            P (G2.dsubst τ) ((G20.dsubst ψ).dsubst τ) ((RT.res ψ).res τ)) ∧
          SemTyStep S Below B1 (B10.dsubst ψ) (RB.res ψ) ∧ P B1 (B10.dsubst ψ) (RB.res ψ) ∧
          SemTyStep S Below B2 (B20.dsubst ψ) (RB.res ψ) ∧ P B2 (B20.dsubst ψ) (RB.res ψ) ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ψ) →
            (EquivPer ((RT.res ψ).res τ) ((RB.res ψ).res τ)).rel DSub.id
              (e1.dsubst τ) ((e.dsubst ψ).dsubst τ) ∧
            (EquivPer ((RT.res ψ).res τ) ((RB.res ψ).res τ)).rel DSub.id
              (e2.dsubst τ) ((e.dsubst ψ).dsubst τ))) →
      P T1 T2 (GluePer φ e RT RB))
    (hlist : ∀ {d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d},
      TySteps S T1 (.list A10) → TySteps S T2 (.list A20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2,
        TySteps S (T1.dsubst ψ) (.list A1) ∧ TySteps S (T2.dsubst ψ) (.list A2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ)) →
      P T1 T2 (ListPer S RA))
    (hs1 : ∀ {d : Nat} {T1 T2 : Ty d 0},
      (∀ {k : Nat} (ψ : DSub k d),
        TySteps S (T1.dsubst ψ) .s1 ∧ TySteps S (T2.dsubst ψ) .s1) →
      P T1 T2 (S1Per S))
    (hsusp : ∀ {d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d},
      TySteps S T1 (.susp A10) → TySteps S T2 (.susp A20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2,
        TySteps S (T1.dsubst ψ) (.susp A1) ∧ TySteps S (T2.dsubst ψ) (.susp A2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ)) →
      P T1 T2 (SuspPer S RA))
    (htrunc : ∀ {d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d},
      TySteps S T1 (.trunc A10) → TySteps S T2 (.trunc A20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2,
        TySteps S (T1.dsubst ψ) (.trunc A1) ∧ TySteps S (T2.dsubst ψ) (.trunc A2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ)) →
      P T1 T2 (TruncPer S RA))
    {d : Nat} {T1 T2 : Ty d 0} {R : CubPer d} (h : SemTyStep S Below T1 T2 R) :
    P T1 T2 R :=
  SemTyStep.rec
    (motive_1 := fun T1 T2 R _ => P T1 T2 R)
    (motive_2 := fun T1 T2 A10 B10 A20 B20 RA RB _ => ∃ A1 B1 A2 B2,
      TySteps S T1 (.sum A1 B1) ∧ TySteps S T2 (.sum A2 B2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below B1 B10 RB ∧ P B1 B10 RB ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA ∧
      SemTyStep S Below B2 B20 RB ∧ P B2 B20 RB)
    (motive_3 := fun T1 T2 A10 A20 B10 B20 RA RB _ => ∃ A1 A2 B1 B2,
      TySteps S T1 (.pi A1 B1) ∧ TySteps S T2 (.pi A2 B2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA ∧
      (∀ {m : Nat} (τ : DSub m _) {a : Tm m 0}, RA.rel τ a a →
        SemTyStep S Below ((B1.dsubst τ).tsubst1 a) ((B10.dsubst τ).tsubst1 a) (RB.at τ a) ∧
        P ((B1.dsubst τ).tsubst1 a) ((B10.dsubst τ).tsubst1 a) (RB.at τ a)) ∧
      (∀ {m : Nat} (τ : DSub m _) {a : Tm m 0}, RA.rel τ a a →
        SemTyStep S Below ((B2.dsubst τ).tsubst1 a) ((B20.dsubst τ).tsubst1 a) (RB.at τ a) ∧
        P ((B2.dsubst τ).tsubst1 a) ((B20.dsubst τ).tsubst1 a) (RB.at τ a)))
    (motive_4 := fun T1 T2 A10 A20 B10 B20 RA RB _ => ∃ A1 A2 B1 B2,
      TySteps S T1 (.sigma A1 B1) ∧ TySteps S T2 (.sigma A2 B2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA ∧
      (∀ {m : Nat} (τ : DSub m _) {a : Tm m 0}, RA.rel τ a a →
        SemTyStep S Below ((B1.dsubst τ).tsubst1 a) ((B10.dsubst τ).tsubst1 a) (RB.at τ a) ∧
        P ((B1.dsubst τ).tsubst1 a) ((B10.dsubst τ).tsubst1 a) (RB.at τ a)) ∧
      (∀ {m : Nat} (τ : DSub m _) {a : Tm m 0}, RA.rel τ a a →
        SemTyStep S Below ((B2.dsubst τ).tsubst1 a) ((B20.dsubst τ).tsubst1 a) (RB.at τ a) ∧
        P ((B2.dsubst τ).tsubst1 a) ((B20.dsubst τ).tsubst1 a) (RB.at τ a)))
    (motive_5 := fun T1 T2 A10 A20 a0 a1 RA _ => ∃ A1 A2 a0' a1' b0' b1',
      TySteps S T1 (.pathP A1 a0' a1') ∧ TySteps S T2 (.pathP A2 b0' b1') ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA ∧
      RA.rel (DSub.single .zero) a0' a0 ∧ RA.rel (DSub.single .zero) b0' a0 ∧
      RA.rel (DSub.single .one) a1' a1 ∧ RA.rel (DSub.single .one) b1' a1)
    (motive_6 := fun T1 T2 φ G10 G20 B10 B20 e RT RB _ => ∃ φ1 G1 e1 B1 φ2 G2 e2 B2,
      cofEvalId φ1 = false ∧ cofEvalId φ2 = false ∧
      TySteps S T1 (.glue φ1 G1 e1 B1) ∧ TySteps S T2 (.glue φ2 G2 e2 B2) ∧
      (∀ {m : Nat} (τ : DSub m _), CofSat τ φ1 ↔ CofSat τ φ) ∧
      (∀ {m : Nat} (τ : DSub m _), CofSat τ φ2 ↔ CofSat τ φ) ∧
      (∀ {m : Nat} (τ : DSub m _), CofSat τ φ →
        SemTyStep S Below (G1.dsubst τ) (G10.dsubst τ) (RT.res τ) ∧
        P (G1.dsubst τ) (G10.dsubst τ) (RT.res τ)) ∧
      (∀ {m : Nat} (τ : DSub m _), CofSat τ φ →
        SemTyStep S Below (G2.dsubst τ) (G20.dsubst τ) (RT.res τ) ∧
        P (G2.dsubst τ) (G20.dsubst τ) (RT.res τ)) ∧
      SemTyStep S Below B1 B10 RB ∧ P B1 B10 RB ∧
      SemTyStep S Below B2 B20 RB ∧ P B2 B20 RB ∧
      (∀ {m : Nat} (τ : DSub m _), CofSat τ φ →
        (EquivPer (RT.res τ) (RB.res τ)).rel DSub.id (e1.dsubst τ) (e.dsubst τ) ∧
        (EquivPer (RT.res τ) (RB.res τ)).rel DSub.id (e2.dsubst τ) (e.dsubst τ)))
    (motive_7 := fun T1 T2 A10 A20 RA _ => ∃ A1 A2,
      TySteps S T1 (.list A1) ∧ TySteps S T2 (.list A2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA)
    (motive_8 := fun T1 T2 A10 A20 RA _ => ∃ A1 A2,
      TySteps S T1 (.susp A1) ∧ TySteps S T2 (.susp A2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA)
    (motive_9 := fun T1 T2 A10 A20 RA _ => ∃ A1 A2,
      TySteps S T1 (.trunc A1) ∧ TySteps S T2 (.trunc A2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA)
    (fun h => hempty h)
    (fun h => hunit h)
    (fun h => hbool h)
    (fun h => hnat h)
    (fun j hj h => hu j hj h)
    (fun hs10 hs20 hA0 hB0 _ ihA0 ihB0 ihBr => hsum hs10 hs20 hA0 ihA0 hB0 ihB0 ihBr)
    (fun hs10 hs20 hA0 hB0 _ ihA0 ihB0 ihBr =>
      hpi hs10 hs20 hA0 ihA0 (fun {_} ψ {_ _} ha => ⟨hB0 ψ ha, ihB0 ψ ha⟩) ihBr)
    (fun hs10 hs20 hA0 hB0 _ ihA0 ihB0 ihBr =>
      hsigma hs10 hs20 hA0 ihA0 (fun {_} ψ {_ _} ha => ⟨hB0 ψ ha, ihB0 ψ ha⟩) ihBr)
    (fun hs10 hs20 hA0 ha00 hb00 ha10 hb10 _ ihA0 ihBr =>
      hpathP hs10 hs20 hA0 ihA0 ha00 hb00 ha10 hb10 ihBr)
    (fun hf hf10 hf20 hs10 hs20 hφ10 hφ20 hG0 hB0 he0 hF hF1 hF2 _ ihG0 ihB0 ihF ihF1 ihF2 ihBody =>
      hglue hf hf10 hf20 hs10 hs20 hφ10 hφ20 (fun ψ hψ => ⟨hG0 ψ hψ, ihG0 ψ hψ⟩) hB0 ihB0 he0
        (fun ψ hψ => ⟨hF ψ hψ, ihF ψ hψ⟩) (fun ψ hψ => ⟨hF1 ψ hψ, ihF1 ψ hψ⟩)
        (fun ψ hψ => ⟨hF2 ψ hψ, ihF2 ψ hψ⟩) ihBody)
    (fun hs10 hs20 hA0 _ ihA0 ihBr => hlist hs10 hs20 hA0 ihA0 ihBr)
    (fun h => hs1 h)
    (fun hs10 hs20 hA0 _ ihA0 ihBr => hsusp hs10 hs20 hA0 ihA0 ihBr)
    (fun hs10 hs20 hA0 _ ihA0 ihBr => htrunc hs10 hs20 hA0 ihA0 ihBr)
    (fun hs1 hs2 hA1 hB1 hA2 hB2 ihA1 ihB1 ihA2 ihB2 =>
      ⟨_, _, _, _, hs1, hs2, hA1, ihA1, hB1, ihB1, hA2, ihA2, hB2, ihB2⟩)
    (fun hs1 hs2 hA1 hA2 hB1 hB2 ihA1 ihA2 ihB1 ihB2 =>
      ⟨_, _, _, _, hs1, hs2, hA1, ihA1, hA2, ihA2,
        fun {_} τ {_} ha => ⟨hB1 τ ha, ihB1 τ ha⟩,
        fun {_} τ {_} ha => ⟨hB2 τ ha, ihB2 τ ha⟩⟩)
    (fun hs1 hs2 hA1 hA2 hB1 hB2 ihA1 ihA2 ihB1 ihB2 =>
      ⟨_, _, _, _, hs1, hs2, hA1, ihA1, hA2, ihA2,
        fun {_} τ {_} ha => ⟨hB1 τ ha, ihB1 τ ha⟩,
        fun {_} τ {_} ha => ⟨hB2 τ ha, ihB2 τ ha⟩⟩)
    (fun hs1 hs2 hA1 hA2 ha0 hb0 ha1 hb1 ihA1 ihA2 =>
      ⟨_, _, _, _, _, _, hs1, hs2, hA1, ihA1, hA2, ihA2, ha0, hb0, ha1, hb1⟩)
    (fun hf1 hf2 hs1 hs2 hφ1 hφ2 hG1 hG2 hB1 hB2 he ihG1 ihG2 ihB1 ihB2 =>
      ⟨_, _, _, _, _, _, _, _, hf1, hf2, hs1, hs2, hφ1, hφ2,
        fun τ hτ => ⟨hG1 τ hτ, ihG1 τ hτ⟩, fun τ hτ => ⟨hG2 τ hτ, ihG2 τ hτ⟩,
        hB1, ihB1, hB2, ihB2, he⟩)
    (fun hs1 hs2 hA1 hA2 ihA1 ihA2 => ⟨_, _, hs1, hs2, hA1, ihA1, hA2, ihA2⟩)
    (fun hs1 hs2 hA1 hA2 ihA1 ihA2 => ⟨_, _, hs1, hs2, hA1, ihA1, hA2, ihA2⟩)
    (fun hs1 hs2 hA1 hA2 ihA1 ihA2 => ⟨_, _, hs1, hs2, hA1, ihA1, hA2, ihA2⟩)
    h

/-- Structural recursion on `l : Nat` building the predicative universe hierarchy. -/
def SemTyBelow (S : Sig) : ∀ (l : Nat), BelowPred l
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | l + 1, j, _ =>
      if hlt : j < l then SemTyBelow S l hlt
      else SemTyStep S (SemTyBelow S l)

/-- Semantic type equality at universe level `l`. -/
abbrev SemTyAt (S : Sig) (l : Nat) {d : Nat} (T1 T2 : Ty d 0) (R : CubPer d) : Prop :=
  SemTyStep S (SemTyBelow S l) T1 T2 R

theorem semTyBelow_eq_at {S : Sig} {l j : Nat} (hj : j < l) :
    ∀ {d : Nat} (T1 T2 : Ty d 0) (R : CubPer d),
      SemTyBelow S l hj T1 T2 R ↔ SemTyAt S j T1 T2 R := by
  induction l with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ l ih =>
    intro d T1 T2 R
    simp only [SemTyBelow]
    split
    · rename_i hlt; exact ih hlt T1 T2 R
    · rename_i hge
      have heq : j = l := Nat.le_antisymm (Nat.lt_succ_iff.mp hj) (Nat.not_lt.mp hge)
      subst heq; rfl

/-- Semantic PER for the Tarski universe `U j`. -/
def UnivPer (S : Sig) (j : Nat) {d : Nat} : CubPer d where
  rel {_} _ a1 a2 := ∃ R : CubPer _, SemTyAt S j (.el a1) (.el a2) R

theorem univPerBelow_eq_univPer {S : Sig} {l j : Nat} (hj : j < l) {d : Nat} :
    UnivPerBelow (SemTyBelow S l) j hj (d := d) = UnivPer S j (d := d) := by
  ext k ψ a1 a2
  exact ⟨fun ⟨R, h⟩ => ⟨R, (semTyBelow_eq_at hj _ _ _).mp h⟩,
         fun ⟨R, h⟩ => ⟨R, (semTyBelow_eq_at hj _ _ _).mpr h⟩⟩

@[simp] theorem univPer_res {S : Sig} {j k d : Nat} (σ : DSub k d) :
    (UnivPer S j).res σ = UnivPer S j := by
  ext m τ a1 a2; rfl

/-! ## 6. Core Universe Properties (`PerValid`, Uniqueness, Symmetry, Transitivity, Restriction, Coherent Expansion) -/

/-- Inductive invariants carried across universe levels `j < l`. -/
structure BelowProps (S : Sig) {l : Nat} (Below : BelowPred l) : Prop where
  valid : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 : Ty d 0} {R : CubPer d},
    Below hj T1 T2 R → PerValid S R
  unique_left : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d},
    Below hj T1 T2 R1 → Below hj T1 T3 R2 → R1 = R2
  unique_right : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d},
    Below hj T1 T2 R1 → Below hj T3 T2 R2 → R1 = R2
  unique_mid : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d},
    Below hj T1 T2 R1 → Below hj T2 T3 R2 → R1 = R2
  sym : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 : Ty d 0} {R : CubPer d},
    Below hj T1 T2 R → Below hj T2 T1 R
  trans : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d},
    Below hj T1 T2 R1 → Below hj T2 T3 R2 → Below hj T1 T3 R1
  dsubst : ∀ {j : Nat} (hj : j < l) {k d : Nat} (σ : DSub k d) {T1 T2 : Ty d 0} {R : CubPer d},
    Below hj T1 T2 R → Below hj (T1.dsubst σ) (T2.dsubst σ) (R.res σ)
  coh_exp : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 T1' T2' : Ty d 0} {R' : CubPer d},
    Below hj T1' T2' R' →
    (∀ {k : Nat} (ψ : DSub k d), ∃ U1 U2 R1 R2,
      TySteps S (T1.dsubst ψ) U1 ∧ TySteps S (T2.dsubst ψ) U2 ∧
      Below hj U1 (T1'.dsubst ψ) R1 ∧ Below hj U2 (T2'.dsubst ψ) R2) →
    Below hj T1 T2 R'

theorem perValid_univBelow {S : Sig} {l : Nat} {Below : BelowPred l}
    (hBP : BelowProps S Below) (j : Nat) (hj : j < l) {d : Nat} :
    PerValid S (UnivPerBelow Below j hj (d := d)) where
  sym := fun ⟨R, h⟩ => ⟨R, hBP.sym hj h⟩
  trans := fun ⟨R1, h1⟩ ⟨R2, h2⟩ => ⟨R1, hBP.trans hj h1 h2⟩
  res := fun σ ⟨R, h⟩ => ⟨R.res σ, hBP.dsubst hj σ h⟩
  coh_exp := fun ⟨R', h'⟩ hexp => by
    refine ⟨R', hBP.coh_exp hj h' (fun ψ => ?_)⟩
    obtain ⟨u1, u2, hs1, hs2, ⟨R1, hr1⟩, ⟨R2, hr2⟩⟩ := hexp ψ
    exact ⟨.el u1, .el u2, R1, R2, tySteps_el hs1, tySteps_el hs2, hr1, hr2⟩

private theorem tySteps_det_nf_all_l {S : Sig} {d : Nat} {T T' U : Ty d 0}
    (V : ∀ {k : Nat}, Ty k 0) (h1 : TySteps S T U)
    (hall : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T.dsubst ψ) V ∧ TySteps S (T'.dsubst ψ) V)
    (hnf1 : ∀ W, ¬ TyStep S U W) (hnf2 : ∀ W : Ty d 0, ¬ TyStep S (@V d) W) : U = V := by
  have h0 := (hall DSub.id).1; rw [Ty.dsubst_id] at h0
  exact tySteps_det_nf h1 h0 hnf1 hnf2

private theorem tySteps_det_nf_all_r {S : Sig} {d : Nat} {T T' U : Ty d 0}
    (V : ∀ {k : Nat}, Ty k 0) (h2 : TySteps S T' U)
    (hall : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T.dsubst ψ) V ∧ TySteps S (T'.dsubst ψ) V)
    (hnf1 : ∀ W, ¬ TyStep S U W) (hnf2 : ∀ W : Ty d 0, ¬ TyStep S (@V d) W) : U = V := by
  have h0 := (hall DSub.id).2; rw [Ty.dsubst_id] at h0
  exact tySteps_det_nf h2 h0 hnf1 hnf2

private theorem tySteps_det_nf_u_l_contra {S : Sig} {d : Nat} {T T' U : Ty d 0} {j : Nat}
    (h1 : TySteps S T U)
    (hall : ∀ {k : Nat} (ψ : DSub k d),
      (∃ j1 : Lvl, j1.eval0 = j ∧ TySteps S (T.dsubst ψ) (.u j1)) ∧
      (∃ j2 : Lvl, j2.eval0 = j ∧ TySteps S (T'.dsubst ψ) (.u j2)))
    (hnf1 : ∀ W, ¬ TyStep S U W) (hnotu : ∀ l, U ≠ .u l) : False := by
  obtain ⟨j1, _, h0⟩ := (hall DSub.id).1; rw [Ty.dsubst_id] at h0
  exact hnotu j1 (tySteps_det_nf h1 h0 hnf1 not_tyStep_u)

private theorem tySteps_det_nf_u_r_contra {S : Sig} {d : Nat} {T T' U : Ty d 0} {j : Nat}
    (h2 : TySteps S T' U)
    (hall : ∀ {k : Nat} (ψ : DSub k d),
      (∃ j1 : Lvl, j1.eval0 = j ∧ TySteps S (T.dsubst ψ) (.u j1)) ∧
      (∃ j2 : Lvl, j2.eval0 = j ∧ TySteps S (T'.dsubst ψ) (.u j2)))
    (hnf1 : ∀ W, ¬ TyStep S U W) (hnotu : ∀ l, U ≠ .u l) : False := by
  obtain ⟨j2, _, h0⟩ := (hall DSub.id).2; rw [Ty.dsubst_id] at h0
  exact hnotu j2 (tySteps_det_nf h2 h0 hnf1 not_tyStep_u)

private theorem tySteps_det_nf_glue {S : Sig} {d : Nat} {T U G B : Ty d 0} {φ : Cof d} {e : Tm d 0}
    (h1 : TySteps S T U) (h2 : TySteps S T (.glue φ G e B))
    (hnf : ∀ W, ¬ TyStep S U W) (hf : cofEvalId φ = false) : U = .glue φ G e B :=
  tySteps_det_nf h1 h2 hnf (not_tyStep_glue hf)

local macro "sem_contra_l" h1:term:max hnf:term:max : tactic =>
  `(tactic| (
    first
    | (cases tySteps_det_nf_all_l (fun {_} => .empty) $h1 (by assumption) $hnf not_tyStep_empty; done)
    | (cases tySteps_det_nf_all_l (fun {_} => .unit) $h1 (by assumption) $hnf not_tyStep_unit; done)
    | (cases tySteps_det_nf_all_l (fun {_} => .bool) $h1 (by assumption) $hnf not_tyStep_bool; done)
    | (cases tySteps_det_nf_all_l (fun {_} => .nat) $h1 (by assumption) $hnf not_tyStep_nat; done)
    | (exfalso; apply tySteps_det_nf_u_l_contra $h1; assumption; exact $hnf; intro _ h; cases h; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_sum; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_pi; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_sigma; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_pathP; done)
    | (cases tySteps_det_nf_glue $h1 (by assumption) $hnf (by assumption); done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_list; done)
    | (cases tySteps_det_nf_all_l (fun {_} => .s1) $h1 (by assumption) $hnf not_tyStep_s1; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_susp; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_trunc; done)
  ))

local macro "sem_contra_r" h2:term:max hnf:term:max : tactic =>
  `(tactic| (
    first
    | (cases tySteps_det_nf_all_r (fun {_} => .empty) $h2 (by assumption) $hnf not_tyStep_empty; done)
    | (cases tySteps_det_nf_all_r (fun {_} => .unit) $h2 (by assumption) $hnf not_tyStep_unit; done)
    | (cases tySteps_det_nf_all_r (fun {_} => .bool) $h2 (by assumption) $hnf not_tyStep_bool; done)
    | (cases tySteps_det_nf_all_r (fun {_} => .nat) $h2 (by assumption) $hnf not_tyStep_nat; done)
    | (exfalso; apply tySteps_det_nf_u_r_contra $h2; assumption; exact $hnf; intro _ h; cases h; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_sum; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_pi; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_sigma; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_pathP; done)
    | (cases tySteps_det_nf_glue $h2 (by assumption) $hnf (by assumption); done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_list; done)
    | (cases tySteps_det_nf_all_r (fun {_} => .s1) $h2 (by assumption) $hnf not_tyStep_s1; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_susp; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_trunc; done)
  ))

/-- 6-part structural induction on `SemTyStep S Below`: proves validity, left/right/mid
    PER uniqueness, symmetry, and transitivity simultaneously. -/
theorem semTyStep_core {S : Sig} {l : Nat} {Below : BelowPred l}
    (hBP : BelowProps S Below) {d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}
    (h : SemTyStep S Below T1 T2 R) :
    PerValid S R ∧
    (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T1 T3 R2 → R = R2) ∧
    (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T3 T2 R2 → R = R2) ∧
    (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T2 T3 R2 → R = R2) ∧
    SemTyStep S Below T2 T1 R ∧
    (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T2 T3 R2 → SemTyStep S Below T1 T3 R) := by
  refine SemTyStep.ind
    (fun {d} T1 T2 R =>
      PerValid S R ∧
      (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T1 T3 R2 → R = R2) ∧
      (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T3 T2 R2 → R = R2) ∧
      (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T2 T3 R2 → R = R2) ∧
      SemTyStep S Below T2 T1 R ∧
      (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T2 T3 R2 → SemTyStep S Below T1 T3 R))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · -- empty
    intro d T1 T2 h
    have h1 := (h DSub.id).1; have h2 := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    refine ⟨perValid_empty, ?_, ?_, ?_, .empty fun ψ => ⟨(h ψ).2, (h ψ).1⟩, ?_⟩
    · intro T3 R2 h'; cases h' with
      | empty _ => rfl
      | _ => sem_contra_l h1 not_tyStep_empty
    · intro T3 R2 h'; cases h' with
      | empty _ => rfl
      | _ => sem_contra_r h2 not_tyStep_empty
    · intro T3 R2 h'; cases h' with
      | empty _ => rfl
      | _ => sem_contra_l h2 not_tyStep_empty
    · intro T3 R2 h'; cases h' with
      | empty h' => exact .empty fun ψ => ⟨(h ψ).1, (h' ψ).2⟩
      | _ => sem_contra_l h2 not_tyStep_empty
  · -- unit
    intro d T1 T2 h
    have h1 := (h DSub.id).1; have h2 := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    refine ⟨perValid_unit, ?_, ?_, ?_, .unit fun ψ => ⟨(h ψ).2, (h ψ).1⟩, ?_⟩
    · intro T3 R2 h'; cases h' with
      | unit _ => rfl
      | _ => sem_contra_l h1 not_tyStep_unit
    · intro T3 R2 h'; cases h' with
      | unit _ => rfl
      | _ => sem_contra_r h2 not_tyStep_unit
    · intro T3 R2 h'; cases h' with
      | unit _ => rfl
      | _ => sem_contra_l h2 not_tyStep_unit
    · intro T3 R2 h'; cases h' with
      | unit h' => exact .unit fun ψ => ⟨(h ψ).1, (h' ψ).2⟩
      | _ => sem_contra_l h2 not_tyStep_unit
  · -- bool
    intro d T1 T2 h
    have h1 := (h DSub.id).1; have h2 := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    refine ⟨perValid_bool, ?_, ?_, ?_, .bool fun ψ => ⟨(h ψ).2, (h ψ).1⟩, ?_⟩
    · intro T3 R2 h'; cases h' with
      | bool _ => rfl
      | _ => sem_contra_l h1 not_tyStep_bool
    · intro T3 R2 h'; cases h' with
      | bool _ => rfl
      | _ => sem_contra_r h2 not_tyStep_bool
    · intro T3 R2 h'; cases h' with
      | bool _ => rfl
      | _ => sem_contra_l h2 not_tyStep_bool
    · intro T3 R2 h'; cases h' with
      | bool h' => exact .bool fun ψ => ⟨(h ψ).1, (h' ψ).2⟩
      | _ => sem_contra_l h2 not_tyStep_bool
  · -- nat
    intro d T1 T2 h
    have h1 := (h DSub.id).1; have h2 := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    refine ⟨perValid_nat, ?_, ?_, ?_, .nat fun ψ => ⟨(h ψ).2, (h ψ).1⟩, ?_⟩
    · intro T3 R2 h'; cases h' with
      | nat _ => rfl
      | _ => sem_contra_l h1 not_tyStep_nat
    · intro T3 R2 h'; cases h' with
      | nat _ => rfl
      | _ => sem_contra_r h2 not_tyStep_nat
    · intro T3 R2 h'; cases h' with
      | nat _ => rfl
      | _ => sem_contra_l h2 not_tyStep_nat
    · intro T3 R2 h'; cases h' with
      | nat h' => exact .nat fun ψ => ⟨(h ψ).1, (h' ψ).2⟩
      | _ => sem_contra_l h2 not_tyStep_nat
  · -- u
    intro d T1 T2 j hj h
    obtain ⟨j1, hj1, h1⟩ := (h DSub.id).1
    obtain ⟨j2, hj2, h2⟩ := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    refine ⟨perValid_univBelow hBP j hj, ?_, ?_, ?_, .u j hj fun ψ => ⟨(h ψ).2, (h ψ).1⟩, ?_⟩
    · intro T3 R2 h'; cases h' with
      | u j' hj' h' =>
        obtain ⟨j1', hj1', h0⟩ := (h' DSub.id).1; rw [Ty.dsubst_id] at h0
        cases tySteps_det_nf h1 h0 not_tyStep_u not_tyStep_u
        have hEq : j = j' := hj1.symm.trans hj1'; subst hEq; rfl
      | _ => sem_contra_l h1 not_tyStep_u
    · intro T3 R2 h'; cases h' with
      | u j' hj' h' =>
        obtain ⟨j2', hj2', h0⟩ := (h' DSub.id).2; rw [Ty.dsubst_id] at h0
        cases tySteps_det_nf h2 h0 not_tyStep_u not_tyStep_u
        have hEq : j = j' := hj2.symm.trans hj2'; subst hEq; rfl
      | _ => sem_contra_r h2 not_tyStep_u
    · intro T3 R2 h'; cases h' with
      | u j' hj' h' =>
        obtain ⟨j1', hj1', h0⟩ := (h' DSub.id).1; rw [Ty.dsubst_id] at h0
        cases tySteps_det_nf h2 h0 not_tyStep_u not_tyStep_u
        have hEq : j = j' := hj2.symm.trans hj1'; subst hEq; rfl
      | _ => sem_contra_l h2 not_tyStep_u
    · intro T3 R2 h'; cases h' with
      | u j' hj' h' =>
        obtain ⟨j1', hj1', h0⟩ := (h' DSub.id).1; rw [Ty.dsubst_id] at h0
        cases tySteps_det_nf h2 h0 not_tyStep_u not_tyStep_u
        have hEq : j = j' := hj2.symm.trans hj1'; subst hEq
        exact .u j hj fun ψ => ⟨(h ψ).1, (h' ψ).2⟩
      | _ => sem_contra_l h2 not_tyStep_u
  · -- sum
    intro d T1 T2 A10 B10 A20 B20 RA RB hs10 hs20 _ ihA0 _ ihB0 hBr
    refine ⟨perValid_sum ihA0.1 ihB0.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | sum hs10' _ hA0' hB0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_sum not_tyStep_sum
        rw [ihA0.2.1 hA0', ihB0.2.1 hB0']
      | _ => sem_contra_l hs10 not_tyStep_sum
    · intro T3 R2 h'; cases h' with
      | sum _ hs20' hA0' hB0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_sum not_tyStep_sum
        rw [ihA0.2.2.1 hA0', ihB0.2.2.1 hB0']
      | _ => sem_contra_r hs20 not_tyStep_sum
    · intro T3 R2 h'; cases h' with
      | sum hs10' _ hA0' hB0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_sum not_tyStep_sum
        rw [ihA0.2.2.2.1 hA0', ihB0.2.2.2.1 hB0']
      | _ => sem_contra_l hs20 not_tyStep_sum
    · refine .sum hs20 hs10 ihA0.2.2.2.2.1 ihB0.2.2.2.2.1 fun ψ => ?_
      obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hB1, _, hA2, _, hB2, _⟩ := hBr ψ
      exact .mk hs2 hs1 hA2 hB2 hA1 hB1
    · intro T3 R2 h'; cases h' with
      | @sum _ _ _ _ _ _ _ RA2 RB2 hs20' hs30 hA0' hB0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_sum not_tyStep_sum
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        have eqB : RB = RB2 := ihB0.2.2.2.1 hB0'; subst eqB
        refine .sum hs10 hs30 (ihA0.2.2.2.2.2 hA0') (ihB0.2.2.2.2.2 hB0') fun ψ => ?_
        obtain ⟨_, _, _, _, hs1, _, hA1, _, hB1, _, _, _, _, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, _, hA3, hB3⟩ := hBr' ψ
        exact .mk hs1 hs3 hA1 hB1 hA3 hB3
      | _ => sem_contra_l hs20 not_tyStep_sum
  · -- pi
    intro d T1 T2 A10 A20 B10 B20 RA RB hs10 hs20 _ ihA0 hB0 hBr
    have hAv : PerValid S RA := ihA0.1
    have hBv : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1) :=
      fun ha => (hB0 _ ha).2.1
    have hBeq : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2 :=
      fun ha => (hB0 _ ha).2.2.2.1 (hB0 _ (hAv.refl_right ha)).1
    refine ⟨perValid_pi hAv hBv hBeq, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | @pi _ _ _ _ _ _ _ RA2 RB2 hs10' _ hA0' hB0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_pi not_tyStep_pi
        have eqA : RA = RA2 := ihA0.2.1 hA0'; subst eqA
        apply CubPer.eq_of_iff
        intro k ψ f1 f2; simp only [PiPer]
        constructor <;> intro hf m τ a1 a2 ha
        · have eqB := (hB0 (DSub.comp τ ψ) ha).2.2.1 (hB0' (DSub.comp τ ψ) ha)
          have h0 : (RB.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hf τ a1 a2 ha
          rw [eqB] at h0; simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
        · have eqB := (hB0 (DSub.comp τ ψ) ha).2.2.1 (hB0' (DSub.comp τ ψ) ha)
          have h0 : (RB2.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hf τ a1 a2 ha
          rw [← eqB] at h0; simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
      | _ => sem_contra_l hs10 not_tyStep_pi
    · intro T3 R2 h'; cases h' with
      | @pi _ _ _ _ _ _ _ RA2 RB2 _ hs20' hA0' hB0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_pi not_tyStep_pi
        have eqA : RA = RA2 := ihA0.2.2.1 hA0'; subst eqA
        apply CubPer.eq_of_iff
        intro k ψ f1 f2; simp only [PiPer]
        constructor <;> intro hf m τ a1 a2 ha
        · have eqB := (hB0 (DSub.comp τ ψ) ha).2.2.2.1 (hB0' (DSub.comp τ ψ) ha)
          have h0 : (RB.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hf τ a1 a2 ha
          rw [eqB] at h0; simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
        · have eqB := (hB0 (DSub.comp τ ψ) ha).2.2.2.1 (hB0' (DSub.comp τ ψ) ha)
          have h0 : (RB2.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hf τ a1 a2 ha
          rw [← eqB] at h0; simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
      | _ => sem_contra_r hs20 not_tyStep_pi
    · intro T3 R2 h'; cases h' with
      | @pi _ _ _ _ _ _ _ RA2 RB2 hs10' _ hA0' hB0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_pi not_tyStep_pi
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        apply CubPer.eq_of_iff
        intro k ψ f1 f2; simp only [PiPer]
        constructor <;> intro hf m τ a1 a2 ha
        · have eqB := (hB0 (DSub.comp τ ψ) (hAv.refl_left ha)).2.2.2.2.1 (hB0' (DSub.comp τ ψ) (hAv.refl_left ha))
          have h0 : (RB.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hf τ a1 a2 ha
          rw [eqB] at h0; simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
        · have eqB := (hB0 (DSub.comp τ ψ) (hAv.refl_left ha)).2.2.2.2.1 (hB0' (DSub.comp τ ψ) (hAv.refl_left ha))
          have h0 : (RB2.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hf τ a1 a2 ha
          rw [← eqB] at h0; simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
      | _ => sem_contra_l hs20 not_tyStep_pi
    · refine .pi hs20 hs10 ihA0.2.2.2.2.1 (fun {_} ψ {a1 a2} ha => ?_) (fun ψ => ?_)
      · rw [hBeq ha]; exact (hB0 ψ (hAv.sym ha)).2.2.2.2.2.1
      · obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hA2, _, hB1, hB2⟩ := hBr ψ
        exact .mk hs2 hs1 hA2 hA1 (fun {_} τ {_} ha => (hB2 τ ha).1) (fun {_} τ {_} ha => (hB1 τ ha).1)
    · intro T3 R2 h'; cases h' with
      | @pi _ _ _ _ _ _ _ RA2 RB2 hs20' hs30 hA0' hB0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_pi not_tyStep_pi
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        refine .pi hs10 hs30 (ihA0.2.2.2.2.2 hA0')
          (fun {_} ψ {_ _} ha => (hB0 ψ ha).2.2.2.2.2.2 (hB0' ψ (hAv.refl_right ha))) (fun ψ => ?_)
        obtain ⟨_, _, _, _, hs1, _, hA1, _, _, _, hB1, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3, _, hB3⟩ := hBr' ψ
        refine .mk hs1 hs3 hA1 hA3 (fun {_} τ {_} ha => (hB1 τ ha).1) (fun {_} τ {a} ha => ?_)
        have ha0 : RA.rel (DSub.comp τ ψ) a a := (CubPer.res_rel ..).mp ha
        have eqB : RB.at (DSub.comp τ ψ) a = RB2.at (DSub.comp τ ψ) a :=
          (hB0 (DSub.comp τ ψ) ha0).2.2.2.2.1 (hB0' (DSub.comp τ ψ) ha0)
        simpa only [FamPer.res_at, eqB] using hB3 τ ha
      | _ => sem_contra_l hs20 not_tyStep_pi
  · -- sigma
    intro d T1 T2 A10 A20 B10 B20 RA RB hs10 hs20 _ ihA0 hB0 hBr
    have hAv : PerValid S RA := ihA0.1
    have hBv : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1) :=
      fun ha => (hB0 _ ha).2.1
    have hBeq : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2 :=
      fun ha => (hB0 _ ha).2.2.2.1 (hB0 _ (hAv.refl_right ha)).1
    refine ⟨perValid_sigma hAv hBv hBeq, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | @sigma _ _ _ _ _ _ _ RA2 RB2 hs10' _ hA0' hB0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_sigma not_tyStep_sigma
        have eqA : RA = RA2 := ihA0.2.1 hA0'; subst eqA
        apply CubPer.eq_of_iff
        intro k ψ p1 p2; simp only [SigmaPer]
        constructor <;> rintro ⟨hf, hs⟩
        · have eqB := (hB0 ψ hf).2.2.1 (hB0' ψ hf)
          have h0 : (RB.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs
          rw [eqB] at h0; exact ⟨hf, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0⟩
        · have eqB := (hB0 ψ hf).2.2.1 (hB0' ψ hf)
          have h0 : (RB2.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs
          rw [← eqB] at h0; exact ⟨hf, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0⟩
      | _ => sem_contra_l hs10 not_tyStep_sigma
    · intro T3 R2 h'; cases h' with
      | @sigma _ _ _ _ _ _ _ RA2 RB2 _ hs20' hA0' hB0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_sigma not_tyStep_sigma
        have eqA : RA = RA2 := ihA0.2.2.1 hA0'; subst eqA
        apply CubPer.eq_of_iff
        intro k ψ p1 p2; simp only [SigmaPer]
        constructor <;> rintro ⟨hf, hs⟩
        · have eqB := (hB0 ψ hf).2.2.2.1 (hB0' ψ hf)
          have h0 : (RB.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs
          rw [eqB] at h0; exact ⟨hf, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0⟩
        · have eqB := (hB0 ψ hf).2.2.2.1 (hB0' ψ hf)
          have h0 : (RB2.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs
          rw [← eqB] at h0; exact ⟨hf, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0⟩
      | _ => sem_contra_r hs20 not_tyStep_sigma
    · intro T3 R2 h'; cases h' with
      | @sigma _ _ _ _ _ _ _ RA2 RB2 hs10' _ hA0' hB0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_sigma not_tyStep_sigma
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        apply CubPer.eq_of_iff
        intro k ψ p1 p2; simp only [SigmaPer]
        constructor <;> rintro ⟨hf, hs⟩
        · have eqB := (hB0 ψ (hAv.refl_left hf)).2.2.2.2.1 (hB0' ψ (hAv.refl_left hf))
          have h0 : (RB.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs
          rw [eqB] at h0; exact ⟨hf, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0⟩
        · have eqB := (hB0 ψ (hAv.refl_left hf)).2.2.2.2.1 (hB0' ψ (hAv.refl_left hf))
          have h0 : (RB2.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs
          rw [← eqB] at h0; exact ⟨hf, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0⟩
      | _ => sem_contra_l hs20 not_tyStep_sigma
    · refine .sigma hs20 hs10 ihA0.2.2.2.2.1 (fun {_} ψ {a1 a2} ha => ?_) (fun ψ => ?_)
      · rw [hBeq ha]; exact (hB0 ψ (hAv.sym ha)).2.2.2.2.2.1
      · obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hA2, _, hB1, hB2⟩ := hBr ψ
        exact .mk hs2 hs1 hA2 hA1 (fun {_} τ {_} ha => (hB2 τ ha).1) (fun {_} τ {_} ha => (hB1 τ ha).1)
    · intro T3 R2 h'; cases h' with
      | @sigma _ _ _ _ _ _ _ RA2 RB2 hs20' hs30 hA0' hB0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_sigma not_tyStep_sigma
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        refine .sigma hs10 hs30 (ihA0.2.2.2.2.2 hA0')
          (fun {_} ψ {_ _} ha => (hB0 ψ ha).2.2.2.2.2.2 (hB0' ψ (hAv.refl_right ha))) (fun ψ => ?_)
        obtain ⟨_, _, _, _, hs1, _, hA1, _, _, _, hB1, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3, _, hB3⟩ := hBr' ψ
        refine .mk hs1 hs3 hA1 hA3 (fun {_} τ {_} ha => (hB1 τ ha).1) (fun {_} τ {a} ha => ?_)
        have ha0 : RA.rel (DSub.comp τ ψ) a a := (CubPer.res_rel ..).mp ha
        have eqB : RB.at (DSub.comp τ ψ) a = RB2.at (DSub.comp τ ψ) a :=
          (hB0 (DSub.comp τ ψ) ha0).2.2.2.2.1 (hB0' (DSub.comp τ ψ) ha0)
        simpa only [FamPer.res_at, eqB] using hB3 τ ha
      | _ => sem_contra_l hs20 not_tyStep_sigma
  · -- pathP
    intro d T1 T2 A10 A20 a0 a1 a00 a10 b00 b10 RA hs10 hs20 _ ihA0 ha00 hb00 ha10 hb10 hBr
    have hAv : PerValid S RA := ihA0.1
    refine ⟨perValid_pathP hAv, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | @pathP _ _ _ _ _ c0 c1 _ _ _ _ RA2 hs10' _ hA0' ha0' _ ha1' _ _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_pathP not_tyStep_pathP
        have eqA : RA = RA2 := ihA0.2.1 hA0'; subst eqA
        exact pathPPer_eq hAv (hAv.trans (hAv.sym ha00) ha0') (hAv.trans (hAv.sym ha10) ha1')
      | _ => sem_contra_l hs10 not_tyStep_pathP
    · intro T3 R2 h'; cases h' with
      | @pathP _ _ _ _ _ c0 c1 _ _ _ _ RA2 _ hs20' hA0' _ hb0' _ hb1' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_pathP not_tyStep_pathP
        have eqA : RA = RA2 := ihA0.2.2.1 hA0'; subst eqA
        exact pathPPer_eq hAv (hAv.trans (hAv.sym hb00) hb0') (hAv.trans (hAv.sym hb10) hb1')
      | _ => sem_contra_r hs20 not_tyStep_pathP
    · intro T3 R2 h'; cases h' with
      | @pathP _ _ _ _ _ c0 c1 _ _ _ _ RA2 hs10' _ hA0' hb0' _ hb1' _ _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_pathP not_tyStep_pathP
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        exact pathPPer_eq hAv (hAv.trans (hAv.sym hb00) hb0') (hAv.trans (hAv.sym hb10) hb1')
      | _ => sem_contra_l hs20 not_tyStep_pathP
    · refine .pathP hs20 hs10 ihA0.2.2.2.2.1 hb00 ha00 hb10 ha10 fun ψ => ?_
      obtain ⟨_, _, _, _, _, _, hs1, hs2, hA1, _, hA2, _, ha0, hb0, ha1, hb1⟩ := hBr ψ
      exact .mk hs2 hs1 hA2 hA1 hb0 ha0 hb1 ha1
    · intro T3 R2 h'; cases h' with
      | @pathP _ _ _ _ _ c0 c1 _ _ _ _ RA2 hs20' hs30 hA0' hb0' hc0' hb1' hc1' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_pathP not_tyStep_pathP
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        have ha0c0 : RA.rel (DSub.single .zero) a0 c0 := hAv.trans (hAv.sym hb00) hb0'
        have ha1c1 : RA.rel (DSub.single .one) a1 c1 := hAv.trans (hAv.sym hb10) hb1'
        refine .pathP hs10 hs30 (ihA0.2.2.2.2.2 hA0')
          ha00 (hAv.trans hc0' (hAv.sym ha0c0)) ha10 (hAv.trans hc1' (hAv.sym ha1c1)) fun ψ => ?_
        obtain ⟨_, _, _, _, _, _, hs1, _, hA1, _, _, _, ha0, _, ha1, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3, _, hc0, _, hc1⟩ := hBr' ψ
        have h0ψ : (RA.res (DSub.lift ψ)).rel (DSub.single .zero) (c0.dsubst ψ) (a0.dsubst ψ) := by
          rw [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
          have h0 := hAv.res ψ (hAv.sym ha0c0)
          have hd : DSub.comp ψ (DSub.single .zero) = dsubExt ψ .zero := by
            have := dsubExt_comp ψ DSub.id .zero
            simpa only [dsubExt_id, DSub.comp_id, Dim.subst] using this
          rwa [hd] at h0
        have h1ψ : (RA.res (DSub.lift ψ)).rel (DSub.single .one) (c1.dsubst ψ) (a1.dsubst ψ) := by
          rw [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
          have h0 := hAv.res ψ (hAv.sym ha1c1)
          have hd : DSub.comp ψ (DSub.single .one) = dsubExt ψ .one := by
            have := dsubExt_comp ψ DSub.id .one
            simpa only [dsubExt_id, DSub.comp_id, Dim.subst] using this
          rwa [hd] at h0
        have hAvψ := hAv.res_valid (DSub.lift ψ)
        exact .mk hs1 hs3 hA1 hA3 ha0 (hAvψ.trans hc0 h0ψ) ha1 (hAvψ.trans hc1 h1ψ)
      | _ => sem_contra_l hs20 not_tyStep_pathP
  · -- glue
    intro d T1 T2 G10 G20 B10 B20 φ φ10 φ20 e e10 e20 RT RB
      hf hf10 hf20 hs10 hs20 hφ10 hφ20 hG0 _ ihB0 he0 hF hF1 hF2 hBody
    have hTv : ∀ {k : Nat} {ψ : DSub k d}, CofSat ψ φ → PerValid S (RT.res ψ) :=
      fun hψ => (hF _ hψ).2.1
    have hBv : PerValid S RB := ihB0.1
    have hee : ∀ {k : Nat} {ψ : DSub k d}, CofSat ψ φ →
        (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e.dsubst ψ) (e.dsubst ψ) := fun hψ =>
      (perValid_equiv (hTv hψ) (hBv.res_valid _)).refl_right (he0 _ hψ).1
    refine ⟨perValid_glue hTv hBv hee, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | @glue _ _ _ _ _ _ _ φ' _ _ e' _ _ RT2 RB2 _ hf10' _ hs10' _ hφ10' _ _ hB0' he0' hF' _ _ _ =>
        cases tySteps_det_nf hs10 hs10' (not_tyStep_glue hf10) (not_tyStep_glue hf10')
        have hφeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ ↔ CofSat ψ φ' := fun ψ =>
          (hφ10 ψ).symm.trans (hφ10' ψ)
        have hRTeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ → RT.res ψ = RT2.res ψ := fun ψ hψ =>
          (hF ψ hψ).2.2.1 (hF' ψ ((hφeq ψ).mp hψ))
        have eqB : RB = RB2 := ihB0.2.1 hB0'; subst eqB
        refine gluePer_eq (fun _ => hTv) hBv hφeq hRTeq rfl (fun ψ hψ => ?_)
        have h1e := (he0 ψ hψ).1
        have h2e := (he0' ψ ((hφeq ψ).mp hψ)).1
        rw [← hRTeq ψ hψ] at h2e
        have hEv := perValid_equiv (hTv hψ) (hBv.res_valid ψ)
        exact hEv.trans (hEv.sym h1e) h2e
      | _ => sem_contra_l hs10 (not_tyStep_glue hf10)
    · intro T3 R2 h'; cases h' with
      | @glue _ _ _ _ _ _ _ φ' _ _ e' _ _ RT2 RB2 _ _ hf20' _ hs20' _ hφ20' _ hB0' he0' hF' _ _ _ =>
        cases tySteps_det_nf hs20 hs20' (not_tyStep_glue hf20) (not_tyStep_glue hf20')
        have hφeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ ↔ CofSat ψ φ' := fun ψ =>
          (hφ20 ψ).symm.trans (hφ20' ψ)
        have hRTeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ → RT.res ψ = RT2.res ψ := fun ψ hψ =>
          (hF ψ hψ).2.2.2.1 (hF' ψ ((hφeq ψ).mp hψ))
        have eqB : RB = RB2 := ihB0.2.2.1 hB0'; subst eqB
        refine gluePer_eq (fun _ => hTv) hBv hφeq hRTeq rfl (fun ψ hψ => ?_)
        have h1e := (he0 ψ hψ).2
        have h2e := (he0' ψ ((hφeq ψ).mp hψ)).2
        rw [← hRTeq ψ hψ] at h2e
        have hEv := perValid_equiv (hTv hψ) (hBv.res_valid ψ)
        exact hEv.trans (hEv.sym h1e) h2e
      | _ => sem_contra_r hs20 (not_tyStep_glue hf20)
    · intro T3 R2 h'; cases h' with
      | @glue _ _ _ _ _ _ _ φ' _ _ e' _ _ RT2 RB2 _ hf10' _ hs10' _ hφ10' _ _ hB0' he0' hF' _ _ _ =>
        cases tySteps_det_nf hs20 hs10' (not_tyStep_glue hf20) (not_tyStep_glue hf10')
        have hφeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ ↔ CofSat ψ φ' := fun ψ =>
          (hφ20 ψ).symm.trans (hφ10' ψ)
        have hRTeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ → RT.res ψ = RT2.res ψ := fun ψ hψ =>
          (hF ψ hψ).2.2.2.2.1 (hF' ψ ((hφeq ψ).mp hψ))
        have eqB : RB = RB2 := ihB0.2.2.2.1 hB0'; subst eqB
        refine gluePer_eq (fun _ => hTv) hBv hφeq hRTeq rfl (fun ψ hψ => ?_)
        have h1e := (he0 ψ hψ).2
        have h2e := (he0' ψ ((hφeq ψ).mp hψ)).1
        rw [← hRTeq ψ hψ] at h2e
        have hEv := perValid_equiv (hTv hψ) (hBv.res_valid ψ)
        exact hEv.trans (hEv.sym h1e) h2e
      | _ => sem_contra_l hs20 (not_tyStep_glue hf20)
    · refine .glue hf hf20 hf10 hs20 hs10 hφ20 hφ10
        (fun ψ hψ => (hG0 ψ hψ).2.2.2.2.2.1) ihB0.2.2.2.2.1
        (fun ψ hψ => ⟨(he0 ψ hψ).2, (he0 ψ hψ).1⟩)
        (fun ψ hψ => (hF ψ hψ).2.2.2.2.2.1)
        (fun ψ hψ => (hF2 ψ hψ).1) (fun ψ hψ => (hF1 ψ hψ).1) (fun ψ hψ => ?_)
      obtain ⟨_, _, _, _, _, _, _, _, hf1, hf2, hs1, hs2, hφ1, hφ2, hG1, hG2, hB1, _, hB2, _, he⟩ :=
        hBody ψ hψ
      exact .mk hf2 hf1 hs2 hs1 hφ2 hφ1 (fun τ hτ => (hG2 τ hτ).1) (fun τ hτ => (hG1 τ hτ).1)
        hB2 hB1 (fun τ hτ => ⟨(he τ hτ).2, (he τ hτ).1⟩)
    · intro T3 R2 h'; cases h' with
      | @glue _ _ _ _ _ _ _ φ' _ _ e' _ _ RT2 RB2 _ hf20' hf30 hs20' hs30 hφ20' hφ30
          hG0' hB0' he0' hF' _ hF3' hBody' =>
        cases tySteps_det_nf hs20 hs20' (not_tyStep_glue hf20) (not_tyStep_glue hf20')
        have hφeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ ↔ CofSat ψ φ' := fun ψ =>
          (hφ20 ψ).symm.trans (hφ20' ψ)
        have hRTeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ → RT.res ψ = RT2.res ψ := fun ψ hψ =>
          (hF ψ hψ).2.2.2.2.1 (hF' ψ ((hφeq ψ).mp hψ))
        have eqB : RB = RB2 := ihB0.2.2.2.1 hB0'; subst eqB
        have heeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
            (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e'.dsubst ψ) (e.dsubst ψ) := fun ψ hψ => by
          have h1e := (he0 ψ hψ).2
          have h2e := (he0' ψ ((hφeq ψ).mp hψ)).1
          rw [← hRTeq ψ hψ] at h2e
          have hEv := perValid_equiv (hTv hψ) (hBv.res_valid ψ)
          exact hEv.trans (hEv.sym h2e) h1e
        refine .glue hf hf10 hf30 hs10 hs30 hφ10
          (fun ψ => (hφ30 ψ).trans (hφeq ψ).symm)
          (fun ψ hψ => (hG0 ψ hψ).2.2.2.2.2.2 (hG0' ψ ((hφeq ψ).mp hψ)))
          (ihB0.2.2.2.2.2 hB0')
          (fun ψ hψ => ⟨(he0 ψ hψ).1, by
            have h3 := (he0' ψ ((hφeq ψ).mp hψ)).2
            rw [← hRTeq ψ hψ] at h3
            exact (perValid_equiv (hTv hψ) (hBv.res_valid ψ)).trans h3 (heeq ψ hψ)⟩)
          (fun ψ hψ => (hF ψ hψ).2.2.2.2.2.2 (hF' ψ ((hφeq ψ).mp hψ)))
          (fun ψ hψ => (hF1 ψ hψ).1)
          (fun ψ hψ => by rw [hRTeq ψ hψ]; exact hF3' ψ ((hφeq ψ).mp hψ))
          (fun ψ hψ => ?_)
        have hψ' : ¬ CofSat ψ φ' := fun h0 => hψ ((hφeq ψ).mpr h0)
        obtain ⟨_, _, _, _, _, _, _, _, hf1, _, hs1, _, hφ1, _, hG1, _, hB1, _, _, _, he⟩ := hBody ψ hψ
        obtain ⟨_, hf3, _, hs3, _, hφ3, _, hG3, _, hB3, he''⟩ := hBody' ψ hψ'
        refine .mk hf1 hf3 hs1 hs3 hφ1
          (fun τ => (hφ3 τ).trans (by rw [cofSat_dsubst, cofSat_dsubst]; exact (hφeq _).symm))
          (fun τ hτ => (hG1 τ hτ).1)
          (fun τ hτ => by
            have hτ0 : CofSat (DSub.comp τ ψ) φ := (cofSat_dsubst τ ψ φ).mp hτ
            have hτ' : CofSat τ (φ'.dsubst ψ) := (cofSat_dsubst τ ψ φ').mpr ((hφeq _).mp hτ0)
            have h3 := hG3 τ hτ'
            rwa [CubPer.res_comp, ← hRTeq _ hτ0, ← CubPer.res_comp] at h3)
          hB1 hB3 (fun τ hτ => ⟨(he τ hτ).1, ?_⟩)
        have hτ0 : CofSat (DSub.comp τ ψ) φ := (cofSat_dsubst τ ψ φ).mp hτ
        have hτ' : CofSat τ (φ'.dsubst ψ) := (cofSat_dsubst τ ψ φ').mpr ((hφeq _).mp hτ0)
        have h3 := (he'' τ hτ').2
        rw [CubPer.res_comp, CubPer.res_comp, Tm.dsubst_comp, ← hRTeq (DSub.comp τ ψ) hτ0] at h3
        rw [CubPer.res_comp, CubPer.res_comp, Tm.dsubst_comp]
        exact (perValid_equiv (hTv hτ0) (hBv.res_valid _)).trans h3 (heeq (DSub.comp τ ψ) hτ0)
      | _ => sem_contra_l hs20 (not_tyStep_glue hf20)
  · -- list
    intro d T1 T2 A10 A20 RA hs10 hs20 _ ihA0 hBr
    refine ⟨perValid_list ihA0.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | list hs10' _ hA0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_list not_tyStep_list
        rw [ihA0.2.1 hA0']
      | _ => sem_contra_l hs10 not_tyStep_list
    · intro T3 R2 h'; cases h' with
      | list _ hs20' hA0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_list not_tyStep_list
        rw [ihA0.2.2.1 hA0']
      | _ => sem_contra_r hs20 not_tyStep_list
    · intro T3 R2 h'; cases h' with
      | list hs10' _ hA0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_list not_tyStep_list
        rw [ihA0.2.2.2.1 hA0']
      | _ => sem_contra_l hs20 not_tyStep_list
    · refine .list hs20 hs10 ihA0.2.2.2.2.1 fun ψ => ?_
      obtain ⟨_, _, hs1, hs2, hA1, _, hA2, _⟩ := hBr ψ
      exact .mk hs2 hs1 hA2 hA1
    · intro T3 R2 h'; cases h' with
      | @list _ _ _ _ _ RA2 hs20' hs30 hA0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_list not_tyStep_list
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        refine .list hs10 hs30 (ihA0.2.2.2.2.2 hA0') fun ψ => ?_
        obtain ⟨_, _, hs1, _, hA1, _, _, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3⟩ := hBr' ψ
        exact .mk hs1 hs3 hA1 hA3
      | _ => sem_contra_l hs20 not_tyStep_list
  · -- s1
    intro d T1 T2 h
    have h1 := (h DSub.id).1; have h2 := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    refine ⟨perValid_s1, ?_, ?_, ?_, .s1 fun ψ => ⟨(h ψ).2, (h ψ).1⟩, ?_⟩
    · intro T3 R2 h'; cases h' with
      | s1 _ => rfl
      | _ => sem_contra_l h1 not_tyStep_s1
    · intro T3 R2 h'; cases h' with
      | s1 _ => rfl
      | _ => sem_contra_r h2 not_tyStep_s1
    · intro T3 R2 h'; cases h' with
      | s1 _ => rfl
      | _ => sem_contra_l h2 not_tyStep_s1
    · intro T3 R2 h'; cases h' with
      | s1 h' => exact .s1 fun ψ => ⟨(h ψ).1, (h' ψ).2⟩
      | _ => sem_contra_l h2 not_tyStep_s1
  · -- susp
    intro d T1 T2 A10 A20 RA hs10 hs20 _ ihA0 hBr
    refine ⟨perValid_susp ihA0.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | susp hs10' _ hA0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_susp not_tyStep_susp
        rw [ihA0.2.1 hA0']
      | _ => sem_contra_l hs10 not_tyStep_susp
    · intro T3 R2 h'; cases h' with
      | susp _ hs20' hA0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_susp not_tyStep_susp
        rw [ihA0.2.2.1 hA0']
      | _ => sem_contra_r hs20 not_tyStep_susp
    · intro T3 R2 h'; cases h' with
      | susp hs10' _ hA0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_susp not_tyStep_susp
        rw [ihA0.2.2.2.1 hA0']
      | _ => sem_contra_l hs20 not_tyStep_susp
    · refine .susp hs20 hs10 ihA0.2.2.2.2.1 fun ψ => ?_
      obtain ⟨_, _, hs1, hs2, hA1, _, hA2, _⟩ := hBr ψ
      exact .mk hs2 hs1 hA2 hA1
    · intro T3 R2 h'; cases h' with
      | @susp _ _ _ _ _ RA2 hs20' hs30 hA0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_susp not_tyStep_susp
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        refine .susp hs10 hs30 (ihA0.2.2.2.2.2 hA0') fun ψ => ?_
        obtain ⟨_, _, hs1, _, hA1, _, _, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3⟩ := hBr' ψ
        exact .mk hs1 hs3 hA1 hA3
      | _ => sem_contra_l hs20 not_tyStep_susp
  · -- trunc
    intro d T1 T2 A10 A20 RA hs10 hs20 _ ihA0 hBr
    refine ⟨perValid_trunc ihA0.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | trunc hs10' _ hA0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_trunc not_tyStep_trunc
        rw [ihA0.2.1 hA0']
      | _ => sem_contra_l hs10 not_tyStep_trunc
    · intro T3 R2 h'; cases h' with
      | trunc _ hs20' hA0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_trunc not_tyStep_trunc
        rw [ihA0.2.2.1 hA0']
      | _ => sem_contra_r hs20 not_tyStep_trunc
    · intro T3 R2 h'; cases h' with
      | trunc hs10' _ hA0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_trunc not_tyStep_trunc
        rw [ihA0.2.2.2.1 hA0']
      | _ => sem_contra_l hs20 not_tyStep_trunc
    · refine .trunc hs20 hs10 ihA0.2.2.2.2.1 fun ψ => ?_
      obtain ⟨_, _, hs1, hs2, hA1, _, hA2, _⟩ := hBr ψ
      exact .mk hs2 hs1 hA2 hA1
    · intro T3 R2 h'; cases h' with
      | @trunc _ _ _ _ _ RA2 hs20' hs30 hA0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_trunc not_tyStep_trunc
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        refine .trunc hs10 hs30 (ihA0.2.2.2.2.2 hA0') fun ψ => ?_
        obtain ⟨_, _, hs1, _, hA1, _, _, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3⟩ := hBr' ψ
        exact .mk hs1 hs3 hA1 hA3
      | _ => sem_contra_l hs20 not_tyStep_trunc

/-- Cube restriction closure of `SemTyStep`, preserving top-level normal-form witness coherence. -/
theorem semTyStep_dsubst {S : Sig} {l : Nat} {Below : BelowPred l}
    (hBP : BelowProps S Below) {k d : Nat} (σ : DSub k d)
    {T1 T2 : Ty d 0} {R : CubPer d} (h : SemTyStep S Below T1 T2 R) :
    SemTyStep S Below (T1.dsubst σ) (T2.dsubst σ) (R.res σ) := by
  have sym : ∀ {m} {X Y : Ty m 0} {RX}, SemTyStep S Below X Y RX → SemTyStep S Below Y X RX :=
    fun x => (semTyStep_core hBP x).2.2.2.2.1
  have trans : ∀ {m} {X Y Z : Ty m 0} {RX RY},
      SemTyStep S Below X Y RX → SemTyStep S Below Y Z RY → SemTyStep S Below X Z RX :=
    fun x y => (semTyStep_core hBP x).2.2.2.2.2 y
  revert k σ
  refine SemTyStep.ind
    (fun {d} T1 T2 R => ∀ {k : Nat} (σ : DSub k d), SemTyStep S Below (T1.dsubst σ) (T2.dsubst σ) (R.res σ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ h _ σ; rw [emptyPer_res]; exact .empty fun τ => by rw [Ty.dsubst_comp, Ty.dsubst_comp]; exact h (DSub.comp τ σ)
  · intro _ _ _ h _ σ; rw [unitPer_res]; exact .unit fun τ => by rw [Ty.dsubst_comp, Ty.dsubst_comp]; exact h (DSub.comp τ σ)
  · intro _ _ _ h _ σ; rw [boolPer_res]; exact .bool fun τ => by rw [Ty.dsubst_comp, Ty.dsubst_comp]; exact h (DSub.comp τ σ)
  · intro _ _ _ h _ σ; rw [natPer_res]; exact .nat fun τ => by rw [Ty.dsubst_comp, Ty.dsubst_comp]; exact h (DSub.comp τ σ)
  · intro _ _ _ j hj h _ σ; rw [univPerBelow_res]; exact .u j hj fun τ => by simp only [Ty.dsubst_comp]; exact h (DSub.comp τ σ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ ihA0 _ ihB0 hBr _ σ
    rw [sumPer_res]
    obtain ⟨_, _, _, _, hs1σ, hs2σ, hA1σ, ihA1σ, hB1σ, ihB1σ, hA2σ, ihA2σ, hB2σ, ihB2σ⟩ := hBr σ
    refine .sum hs1σ hs2σ
      (trans (trans hA1σ (ihA0 σ)) (sym hA2σ))
      (trans (trans hB1σ (ihB0 σ)) (sym hB2σ)) fun τ => ?_
    obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hB1, _, hA2, _, hB2, _⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hs1 hs2 hA1 hB1 hA2 hB2
    exact .mk hs1 hs2
      (trans hA1 (sym (ihA1σ τ))) (trans hB1 (sym (ihB1σ τ)))
      (trans hA2 (sym (ihA2σ τ))) (trans hB2 (sym (ihB2σ τ)))
  · intro _ _ _ _ _ _ _ RA _ _ _ hA0 ihA0 hB0 hBr _ σ
    have hAv : PerValid S RA := (semTyStep_core hBP hA0).1
    rw [piPer_res]
    obtain ⟨_, _, _, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ, hB1σ, hB2σ⟩ := hBr σ
    refine .pi hs1σ hs2σ
      (trans (trans hA1σ (ihA0 σ)) (sym hA2σ))
      (fun {_} τ {a1 a2} ha => by
        have ha0 := (CubPer.res_rel ..).mp ha
        have h1 := (hB1σ τ (by rw [CubPer.res_rel]; exact hAv.refl_left ha0)).1
        have h0 := (hB0 (DSub.comp τ σ) ha0).1
        have h2 := (hB2σ τ (by rw [CubPer.res_rel]; exact hAv.refl_right ha0)).1
        rw [Ty.dsubst_comp, FamPer.res_at] at h1 h2
        rw [FamPer.res_at]
        exact trans (trans h1 h0) (sym h2))
      fun τ => ?_
    obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hA2, _, hB1, hB2⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp, ← FamPer.res_comp] at hs1 hs2 hA1 hA2 hB1 hB2
    refine .mk hs1 hs2 (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))
      (fun {_} ρ {a} ha => ?_) (fun {_} ρ {a} ha => ?_)
    · have h1 := (hB1 ρ ha).1
      have ha' : (RA.res σ).rel (DSub.comp ρ τ) a a := by
        simpa only [CubPer.res_rel] using ha
      have hσ := (hB1σ (DSub.comp ρ τ) ha').1
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at hσ
      exact trans h1 (sym hσ)
    · have h2 := (hB2 ρ ha).1
      have ha' : (RA.res σ).rel (DSub.comp ρ τ) a a := by
        simpa only [CubPer.res_rel] using ha
      have hσ := (hB2σ (DSub.comp ρ τ) ha').1
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at hσ
      exact trans h2 (sym hσ)
  · intro _ _ _ _ _ _ _ RA _ _ _ hA0 ihA0 hB0 hBr _ σ
    have hAv : PerValid S RA := (semTyStep_core hBP hA0).1
    rw [sigmaPer_res]
    obtain ⟨_, _, _, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ, hB1σ, hB2σ⟩ := hBr σ
    refine .sigma hs1σ hs2σ
      (trans (trans hA1σ (ihA0 σ)) (sym hA2σ))
      (fun {_} τ {a1 a2} ha => by
        have ha0 := (CubPer.res_rel ..).mp ha
        have h1 := (hB1σ τ (by rw [CubPer.res_rel]; exact hAv.refl_left ha0)).1
        have h0 := (hB0 (DSub.comp τ σ) ha0).1
        have h2 := (hB2σ τ (by rw [CubPer.res_rel]; exact hAv.refl_right ha0)).1
        rw [Ty.dsubst_comp, FamPer.res_at] at h1 h2
        rw [FamPer.res_at]
        exact trans (trans h1 h0) (sym h2))
      fun τ => ?_
    obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hA2, _, hB1, hB2⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp, ← FamPer.res_comp] at hs1 hs2 hA1 hA2 hB1 hB2
    refine .mk hs1 hs2 (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))
      (fun {_} ρ {a} ha => ?_) (fun {_} ρ {a} ha => ?_)
    · have h1 := (hB1 ρ ha).1
      have ha' : (RA.res σ).rel (DSub.comp ρ τ) a a := by
        simpa only [CubPer.res_rel] using ha
      have hσ := (hB1σ (DSub.comp ρ τ) ha').1
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at hσ
      exact trans h1 (sym hσ)
    · have h2 := (hB2 ρ ha).1
      have ha' : (RA.res σ).rel (DSub.comp ρ τ) a a := by
        simpa only [CubPer.res_rel] using ha
      have hσ := (hB2σ (DSub.comp ρ τ) ha').1
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at hσ
      exact trans h2 (sym hσ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihA0 _ _ _ _ hBr _ σ
    rw [pathPPer_res]
    obtain ⟨_, _, _, _, _, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ, ha0σ, hb0σ, ha1σ, hb1σ⟩ := hBr σ
    refine .pathP hs1σ hs2σ
      (trans (trans hA1σ (ihA0 (DSub.lift σ))) (sym hA2σ)) ha0σ hb0σ ha1σ hb1σ fun τ => ?_
    obtain ⟨_, _, _, _, _, _, hs1, hs2, hA1, _, hA2, _, ha0, hb0, ha1, hb1⟩ := hBr (DSub.comp τ σ)
    simp only [← DSub.lift_comp, ← Ty.dsubst_comp, ← Tm.dsubst_comp, ← CubPer.res_comp] at hs1 hs2 hA1 hA2 ha0 hb0 ha1 hb1
    exact .mk hs1 hs2 (trans hA1 (sym (ihA1σ (DSub.lift τ)))) (trans hA2 (sym (ihA2σ (DSub.lift τ))))
      ha0 hb0 ha1 hb1
  · intro _ _ _ _ _ _ _ φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hG0 _ ihB0 _ hF hF1 hF2 hBody _ σ
    by_cases hσφ : CofSat σ φ
    · rw [gluePer_res_true hσφ]; exact (hF σ hσφ).1
    · have hfσ : cofEvalId (Cof.dsubst σ φ) = false := (cofEvalId_dsubst_false_iff σ φ).mpr hσφ
      rw [gluePer_res_false]
      obtain ⟨_, _, _, _, _, _, _, _, hf1σ, hf2σ, hs1σ, hs2σ, hφ1σ, hφ2σ,
        hG1σ, hG2σ, hB1σ, ihB1σ, hB2σ, ihB2σ, heσ⟩ := hBody σ hσφ
      refine .glue hfσ hf1σ hf2σ hs1σ hs2σ hφ1σ hφ2σ
        (fun τ hτ => by
          have h0 := (hG0 (DSub.comp τ σ) ((cofSat_dsubst ..).mp hτ)).1
          rw [← Ty.dsubst_comp, ← Ty.dsubst_comp, ← CubPer.res_comp] at h0
          exact trans (trans (hG1σ τ hτ).1 h0) (sym (hG2σ τ hτ).1))
        (trans (trans hB1σ (ihB0 σ)) (sym hB2σ))
        heσ
        (fun τ hτ => by
          rw [cofSat_dsubst] at hτ
          simpa only [Ty.dsubst_comp, CubPer.res_comp] using (hF (DSub.comp τ σ) hτ).1)
        (fun τ hτ => by
          have h1 := (hF1 (DSub.comp τ σ) ((cofSat_dsubst ..).mp hτ)).1
          rw [← Ty.dsubst_comp, ← Ty.dsubst_comp, ← CubPer.res_comp] at h1
          exact trans h1 (sym (hG1σ τ hτ).1))
        (fun τ hτ => by
          have h2 := (hF2 (DSub.comp τ σ) ((cofSat_dsubst ..).mp hτ)).1
          rw [← Ty.dsubst_comp, ← Ty.dsubst_comp, ← CubPer.res_comp] at h2
          exact trans h2 (sym (hG2σ τ hτ).1))
        fun τ hτ => ?_
      have hτ0 : ¬ CofSat (DSub.comp τ σ) φ := by rwa [cofSat_dsubst] at hτ
      obtain ⟨_, _, _, _, _, _, _, _, hf1, hf2, hs1, hs2, hφ1, hφ2, hG1, hG2, hB1, _, hB2, _, he⟩ :=
        hBody (DSub.comp τ σ) hτ0
      simp only [← Ty.dsubst_comp, ← Cof.dsubst_comp, ← Tm.dsubst_comp, ← CubPer.res_comp]
        at hs1 hs2 hφ1 hφ2 hG1 hG2 hB1 hB2 he
      refine .mk hf1 hf2 hs1 hs2 hφ1 hφ2
        (fun ρ hρ => by
          have h1 := (hG1 ρ hρ).1
          have hρ' : CofSat (DSub.comp ρ τ) (Cof.dsubst σ φ) := by rwa [cofSat_dsubst] at hρ
          have hσ := (hG1σ (DSub.comp ρ τ) hρ').1
          simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hσ
          exact trans h1 (sym hσ))
        (fun ρ hρ => by
          have h2 := (hG2 ρ hρ).1
          have hρ' : CofSat (DSub.comp ρ τ) (Cof.dsubst σ φ) := by rwa [cofSat_dsubst] at hρ
          have hσ := (hG2σ (DSub.comp ρ τ) hρ').1
          simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hσ
          exact trans h2 (sym hσ))
        (trans hB1 (sym (ihB1σ τ))) (trans hB2 (sym (ihB2σ τ))) he

  · intro _ _ _ _ _ _ _ _ _ ihA0 hBr _ σ
    rw [listPer_res]
    obtain ⟨_, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ⟩ := hBr σ
    refine .list hs1σ hs2σ (trans (trans hA1σ (ihA0 σ)) (sym hA2σ)) fun τ => ?_
    obtain ⟨_, _, hs1, hs2, hA1, _, hA2, _⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hs1 hs2 hA1 hA2
    exact .mk hs1 hs2 (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))
  · intro _ _ _ h _ σ; rw [s1Per_res]; exact .s1 fun τ => by rw [Ty.dsubst_comp, Ty.dsubst_comp]; exact h (DSub.comp τ σ)
  · intro _ _ _ _ _ _ _ _ _ ihA0 hBr _ σ
    rw [suspPer_res]
    obtain ⟨_, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ⟩ := hBr σ
    refine .susp hs1σ hs2σ (trans (trans hA1σ (ihA0 σ)) (sym hA2σ)) fun τ => ?_
    obtain ⟨_, _, hs1, hs2, hA1, _, hA2, _⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hs1 hs2 hA1 hA2
    exact .mk hs1 hs2 (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))
  · intro _ _ _ _ _ _ _ _ _ ihA0 hBr _ σ
    rw [truncPer_res]
    obtain ⟨_, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ⟩ := hBr σ
    refine .trunc hs1σ hs2σ (trans (trans hA1σ (ihA0 σ)) (sym hA2σ)) fun τ => ?_
    obtain ⟨_, _, hs1, hs2, hA1, _, hA2, _⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hs1 hs2 hA1 hA2
    exact .mk hs1 hs2 (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))

/-- Coherent head expansion closure for `SemTyStep S Below`, by structural induction on the target `h'`. -/
theorem semTyStep_coh_exp {S : Sig} {l : Nat} {Below : BelowPred l}
    (hBP : BelowProps S Below) {d : Nat} {T1 T2 T1' T2' : Ty d 0} {R' : CubPer d}
    (h' : SemTyStep S Below T1' T2' R')
    (hexp : ∀ {k : Nat} (ψ : DSub k d), ∃ U1 U2 R1 R2,
      TySteps S (T1.dsubst ψ) U1 ∧ TySteps S (T2.dsubst ψ) U2 ∧
      SemTyStep S Below U1 (T1'.dsubst ψ) R1 ∧ SemTyStep S Below U2 (T2'.dsubst ψ) R2) :
    SemTyStep S Below T1 T2 R' := by
  have sym : ∀ {m} {X Y : Ty m 0} {RX}, SemTyStep S Below X Y RX → SemTyStep S Below Y X RX :=
    fun x => (semTyStep_core hBP x).2.2.2.2.1
  have trans : ∀ {m} {X Y Z : Ty m 0} {RX RY},
      SemTyStep S Below X Y RX → SemTyStep S Below Y Z RY → SemTyStep S Below X Z RX :=
    fun x y => (semTyStep_core hBP x).2.2.2.2.2 y
  have dsubst : ∀ {m k} (σ : DSub m k) {X Y : Ty k 0} {RX},
      SemTyStep S Below X Y RX → SemTyStep S Below (X.dsubst σ) (Y.dsubst σ) (RX.res σ) :=
    fun {_ _} σ {_ _ _} x => semTyStep_dsubst hBP σ x
  revert T1 T2
  refine SemTyStep.ind
    (fun {d} T1' T2' R' => ∀ {T1 T2 : Ty d 0},
      (∀ {k : Nat} (ψ : DSub k d), ∃ U1 U2 R1 R2,
        TySteps S (T1.dsubst ψ) U1 ∧ TySteps S (T2.dsubst ψ) U2 ∧
        SemTyStep S Below U1 (T1'.dsubst ψ) R1 ∧ SemTyStep S Below U2 (T2'.dsubst ψ) R2) →
      SemTyStep S Below T1 T2 R')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h'
  · -- empty
    intro d T1' T2' h T1 T2 hexp
    refine .empty fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    have ⟨ht1, ht2⟩ := h ψ
    have hu1 : TySteps S U1 .empty := by
      cases h1 with
      | empty h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht1 not_tyStep_empty
    have hu2 : TySteps S U2 .empty := by
      cases h2 with
      | empty h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht2 not_tyStep_empty
    exact ⟨hs1.trans hu1, hs2.trans hu2⟩
  · -- unit
    intro d T1' T2' h T1 T2 hexp
    refine .unit fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    have ⟨ht1, ht2⟩ := h ψ
    have hu1 : TySteps S U1 .unit := by
      cases h1 with
      | unit h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht1 not_tyStep_unit
    have hu2 : TySteps S U2 .unit := by
      cases h2 with
      | unit h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht2 not_tyStep_unit
    exact ⟨hs1.trans hu1, hs2.trans hu2⟩
  · -- bool
    intro d T1' T2' h T1 T2 hexp
    refine .bool fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    have ⟨ht1, ht2⟩ := h ψ
    have hu1 : TySteps S U1 .bool := by
      cases h1 with
      | bool h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht1 not_tyStep_bool
    have hu2 : TySteps S U2 .bool := by
      cases h2 with
      | bool h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht2 not_tyStep_bool
    exact ⟨hs1.trans hu1, hs2.trans hu2⟩
  · -- nat
    intro d T1' T2' h T1 T2 hexp
    refine .nat fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    have ⟨ht1, ht2⟩ := h ψ
    have hu1 : TySteps S U1 .nat := by
      cases h1 with
      | nat h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht1 not_tyStep_nat
    have hu2 : TySteps S U2 .nat := by
      cases h2 with
      | nat h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht2 not_tyStep_nat
    exact ⟨hs1.trans hu1, hs2.trans hu2⟩
  · -- u
    intro d T1' T2' j hj h T1 T2 hexp
    refine .u j hj fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨⟨j1', hj1', ht1⟩, ⟨j2', hj2', ht2⟩⟩ := h ψ
    have hu1 : ∃ j1 : Lvl, j1.eval0 = j ∧ TySteps S U1 (.u j1) := by
      cases h1 with
      | u j' _ h' =>
        obtain ⟨j1, hj1, h0⟩ := (h' DSub.id).1
        obtain ⟨j1'', hj1'', h0'⟩ := (h' DSub.id).2
        rw [Ty.dsubst_id] at h0 h0'
        cases tySteps_det_nf ht1 h0' not_tyStep_u not_tyStep_u
        exact ⟨j1, hj1.trans (hj1''.symm.trans hj1'), h0⟩
      | _ => sem_contra_r ht1 not_tyStep_u
    have hu2 : ∃ j2 : Lvl, j2.eval0 = j ∧ TySteps S U2 (.u j2) := by
      cases h2 with
      | u j' _ h' =>
        obtain ⟨j2, hj2, h0⟩ := (h' DSub.id).1
        obtain ⟨j2'', hj2'', h0'⟩ := (h' DSub.id).2
        rw [Ty.dsubst_id] at h0 h0'
        cases tySteps_det_nf ht2 h0' not_tyStep_u not_tyStep_u
        exact ⟨j2, hj2.trans (hj2''.symm.trans hj2'), h0⟩
      | _ => sem_contra_r ht2 not_tyStep_u
    obtain ⟨j1, hj1, hsu1⟩ := hu1
    obtain ⟨j2, hj2, hsu2⟩ := hu2
    exact ⟨⟨j1, hj1, hs1.trans hsu1⟩, ⟨j2, hj2, hs2.trans hsu2⟩⟩
  · -- sum
    intro d T1' T2' A10' B10' A20' B20' RA RB hs10' hs20' hA0' _ hB0' _ hBr' T1 T2 hexp
    have hstep : ∀ {k : Nat} {U V A' B' : Ty k 0} {RA' RB' RU : CubPer k},
        TySteps S V (.sum A' B') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') → (∃ Y, SemTyStep S Below B' Y RB') →
        ∃ A B, TySteps S U (.sum A B) ∧ SemTyStep S Below A A' RA' ∧ SemTyStep S Below B B' RB' := by
      intro k U V A' B' RA' RB' RU hv huv ⟨X, hAX⟩ ⟨Y, hBY⟩
      cases huv with
      | sum hu hv' hA hB _ =>
        cases tySteps_det_nf hv hv' not_tyStep_sum not_tyStep_sum
        have eqA := (semTyStep_core hBP hA).2.2.2.1 hAX
        have eqB := (semTyStep_core hBP hB).2.2.2.1 hBY
        rw [eqA] at hA; rw [eqB] at hB
        exact ⟨_, _, hu, hA, hB⟩
      | _ => sem_contra_r hv not_tyStep_sum
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, B10, hu10, hA10, hB10⟩ := hstep hs10' h10 ⟨_, hA0'⟩ ⟨_, hB0'⟩
    obtain ⟨A20, B20, hu20, hA20, hB20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩ ⟨_, sym hB0'⟩
    refine .sum (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20)) (trans (trans hB10 hB0') (sym hB20)) fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', B1', A2', B2', ht1, ht2, hA1', _, hB1', _, hA2', _, hB2', _⟩ := hBr' ψ
    obtain ⟨A1, B1, hu1, hA1, hB1⟩ := hstep ht1 h1 ⟨_, hA1'⟩ ⟨_, hB1'⟩
    obtain ⟨A2, B2, hu2, hA2, hB2⟩ := hstep ht2 h2 ⟨_, hA2'⟩ ⟨_, hB2'⟩
    exact .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hB1 hB1') (sym (dsubst ψ hB10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
      (trans (trans hB2 hB2') (sym (dsubst ψ hB20)))
  · -- pi
    intro d T1' T2' A10' A20' B10' B20' RA RB hs10' hs20' hA0' _ hB0' hBr' T1 T2 hexp
    have hAv : PerValid S RA := (semTyStep_core hBP hA0').1
    have hstep : ∀ {k : Nat} {U V A' : Ty k 0} {B' : Ty k 1} {RA' : CubPer k} {RB' : FamPer k} {RU : CubPer k},
        TySteps S V (.pi A' B') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA'.rel τ a a →
          ∃ Y, SemTyStep S Below ((B'.dsubst τ).tsubst1 a) Y (RB'.at τ a)) →
        ∃ A B, TySteps S U (.pi A B) ∧ SemTyStep S Below A A' RA' ∧
          (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA'.rel τ a a →
            SemTyStep S Below ((B.dsubst τ).tsubst1 a) ((B'.dsubst τ).tsubst1 a) (RB'.at τ a)) := by
      intro k U V A' B' RA' RB' RU hv huv ⟨X, hAX⟩ hBY
      cases huv with
      | @pi _ _ _ _ _ _ _ RA1 RB1 hu hv' hA hB _ =>
        cases tySteps_det_nf hv hv' not_tyStep_pi not_tyStep_pi
        have eqA : RA1 = RA' := (semTyStep_core hBP hA).2.2.2.1 hAX
        subst eqA
        refine ⟨_, _, hu, hA, fun {_} τ {a} ha => ?_⟩
        obtain ⟨Y, hY⟩ := hBY τ ha
        have h1b := hB τ ha
        have eqB := (semTyStep_core hBP h1b).2.2.2.1 hY
        rwa [eqB] at h1b
      | _ => sem_contra_r hv not_tyStep_pi
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, B10, hu10, hA10, hB10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
      (fun {_} τ {_} ha => ⟨_, (hB0' τ ha).1⟩)
    obtain ⟨A20, B20, hu20, hA20, hB20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
      (fun {_} τ {_} ha => ⟨_, sym (hB0' τ ha).1⟩)
    refine .pi (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20))
      (fun {_} ψ {a1 a2} ha =>
        trans (trans (hB10 ψ (hAv.refl_left ha)) (hB0' ψ ha).1) (sym (hB20 ψ (hAv.refl_right ha))))
      fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', B1', B2', ht1, ht2, hA1', _, hA2', _, hB1', hB2'⟩ := hBr' ψ
    obtain ⟨A1, B1, hu1, hA1, hB1⟩ := hstep ht1 h1 ⟨_, hA1'⟩ (fun {_} τ {_} ha => ⟨_, (hB1' τ ha).1⟩)
    obtain ⟨A2, B2, hu2, hA2, hB2⟩ := hstep ht2 h2 ⟨_, hA2'⟩ (fun {_} τ {_} ha => ⟨_, (hB2' τ ha).1⟩)
    refine .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
      (fun {_} τ {a} ha => ?_) (fun {_} τ {a} ha => ?_)
    · have ha0 : RA.rel (DSub.comp τ ψ) a a := (CubPer.res_rel ..).mp ha
      have h0 := hB10 (DSub.comp τ ψ) ha0
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at h0
      exact trans (trans (hB1 τ ha) (hB1' τ ha).1) (sym h0)
    · have ha0 : RA.rel (DSub.comp τ ψ) a a := (CubPer.res_rel ..).mp ha
      have h0 := hB20 (DSub.comp τ ψ) ha0
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at h0
      exact trans (trans (hB2 τ ha) (hB2' τ ha).1) (sym h0)
  · -- sigma
    intro d T1' T2' A10' A20' B10' B20' RA RB hs10' hs20' hA0' _ hB0' hBr' T1 T2 hexp
    have hAv : PerValid S RA := (semTyStep_core hBP hA0').1
    have hstep : ∀ {k : Nat} {U V A' : Ty k 0} {B' : Ty k 1} {RA' : CubPer k} {RB' : FamPer k} {RU : CubPer k},
        TySteps S V (.sigma A' B') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA'.rel τ a a →
          ∃ Y, SemTyStep S Below ((B'.dsubst τ).tsubst1 a) Y (RB'.at τ a)) →
        ∃ A B, TySteps S U (.sigma A B) ∧ SemTyStep S Below A A' RA' ∧
          (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA'.rel τ a a →
            SemTyStep S Below ((B.dsubst τ).tsubst1 a) ((B'.dsubst τ).tsubst1 a) (RB'.at τ a)) := by
      intro k U V A' B' RA' RB' RU hv huv ⟨X, hAX⟩ hBY
      cases huv with
      | @sigma _ _ _ _ _ _ _ RA1 RB1 hu hv' hA hB _ =>
        cases tySteps_det_nf hv hv' not_tyStep_sigma not_tyStep_sigma
        have eqA : RA1 = RA' := (semTyStep_core hBP hA).2.2.2.1 hAX
        subst eqA
        refine ⟨_, _, hu, hA, fun {_} τ {a} ha => ?_⟩
        obtain ⟨Y, hY⟩ := hBY τ ha
        have h1b := hB τ ha
        have eqB := (semTyStep_core hBP h1b).2.2.2.1 hY
        rwa [eqB] at h1b
      | _ => sem_contra_r hv not_tyStep_sigma
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, B10, hu10, hA10, hB10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
      (fun {_} τ {_} ha => ⟨_, (hB0' τ ha).1⟩)
    obtain ⟨A20, B20, hu20, hA20, hB20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
      (fun {_} τ {_} ha => ⟨_, sym (hB0' τ ha).1⟩)
    refine .sigma (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20))
      (fun {_} ψ {a1 a2} ha =>
        trans (trans (hB10 ψ (hAv.refl_left ha)) (hB0' ψ ha).1) (sym (hB20 ψ (hAv.refl_right ha))))
      fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', B1', B2', ht1, ht2, hA1', _, hA2', _, hB1', hB2'⟩ := hBr' ψ
    obtain ⟨A1, B1, hu1, hA1, hB1⟩ := hstep ht1 h1 ⟨_, hA1'⟩ (fun {_} τ {_} ha => ⟨_, (hB1' τ ha).1⟩)
    obtain ⟨A2, B2, hu2, hA2, hB2⟩ := hstep ht2 h2 ⟨_, hA2'⟩ (fun {_} τ {_} ha => ⟨_, (hB2' τ ha).1⟩)
    refine .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
      (fun {_} τ {a} ha => ?_) (fun {_} τ {a} ha => ?_)
    · have ha0 : RA.rel (DSub.comp τ ψ) a a := (CubPer.res_rel ..).mp ha
      have h0 := hB10 (DSub.comp τ ψ) ha0
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at h0
      exact trans (trans (hB1 τ ha) (hB1' τ ha).1) (sym h0)
    · have ha0 : RA.rel (DSub.comp τ ψ) a a := (CubPer.res_rel ..).mp ha
      have h0 := hB20 (DSub.comp τ ψ) ha0
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at h0
      exact trans (trans (hB2 τ ha) (hB2' τ ha).1) (sym h0)
  · -- pathP
    intro d T1' T2' A10' A20' a0 a1 a00' a10' b00' b10' RA hs10' hs20' hA0' _ ha00' hb00' ha10' hb10' hBr' T1 T2 hexp
    have hAv : PerValid S RA := (semTyStep_core hBP hA0').1
    have hstep : ∀ {k : Nat} {U V : Ty k 0} {A' : Ty (k + 1) 0} {u0' u1' : Tm k 0}
        {RA' : CubPer (k + 1)} {RU : CubPer k},
        TySteps S V (.pathP A' u0' u1') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        ∃ A u0 u1, TySteps S U (.pathP A u0 u1) ∧ SemTyStep S Below A A' RA' ∧
          RA'.rel (DSub.single .zero) u0 u0' ∧ RA'.rel (DSub.single .one) u1 u1' := by
      intro k U V A' u0' u1' RA' RU hv huv ⟨X, hAX⟩
      cases huv with
      | @pathP _ _ _ _ _ _ _ _ _ _ _ RA1 hu hv' hA hp0 h''0 hp1 h''1 _ =>
        cases tySteps_det_nf hv hv' not_tyStep_pathP not_tyStep_pathP
        have eqA : RA1 = RA' := (semTyStep_core hBP hA).2.2.2.1 hAX
        subst eqA
        have hAv' := (semTyStep_core hBP hA).1
        exact ⟨_, _, _, hu, hA, hAv'.trans hp0 (hAv'.sym h''0), hAv'.trans hp1 (hAv'.sym h''1)⟩
      | _ => sem_contra_r hv not_tyStep_pathP
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, a00, a10, hu10, hA10, ha00, ha10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
    obtain ⟨A20, b00, b10, hu20, hA20, hb00, hb10⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
    refine .pathP (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20))
      (hAv.trans ha00 ha00') (hAv.trans hb00 hb00')
      (hAv.trans ha10 ha10') (hAv.trans hb10 hb10') fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', a0', a1', b0', b1', ht1, ht2, hA1', _, hA2', _, ha0', hb0', ha1', hb1'⟩ := hBr' ψ
    obtain ⟨A1, a0p, a1p, hu1, hA1, ha0p, ha1p⟩ := hstep ht1 h1 ⟨_, hA1'⟩
    obtain ⟨A2, b0p, b1p, hu2, hA2, hb0p, hb1p⟩ := hstep ht2 h2 ⟨_, hA2'⟩
    have hAvψ := hAv.res_valid (DSub.lift ψ)
    exact .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst (DSub.lift ψ) hA10)))
      (trans (trans hA2 hA2') (sym (dsubst (DSub.lift ψ) hA20)))
      (hAvψ.trans ha0p ha0') (hAvψ.trans hb0p hb0')
      (hAvψ.trans ha1p ha1') (hAvψ.trans hb1p hb1')
  · -- glue
    intro d T1' T2' G10' G20' B10' B20' φ φ10' φ20' e e10' e20' RT RB
      hf hf10' hf20' hs10' hs20' hφ10' hφ20' hG0' hB0' _ he0' hF' hF1' hF2' hBody' T1 T2 hexp
    have hTv : ∀ {k : Nat} {ψ : DSub k d}, CofSat ψ φ → PerValid S (RT.res ψ) :=
      fun hψ => (semTyStep_core hBP (hF' _ hψ).1).1
    have hBv : PerValid S RB := (semTyStep_core hBP hB0').1
    have hstep : ∀ {k : Nat} {U V G' B' : Ty k 0} {φ' φv : Cof k} {ev e' : Tm k 0}
        {RT' RB' RU : CubPer k},
        cofEvalId φv = false →
        TySteps S V (.glue φv G' ev B') →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φv ↔ CofSat τ φ') →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ' → ∃ X, SemTyStep S Below (G'.dsubst τ) X (RT'.res τ)) →
        (∃ Y, SemTyStep S Below B' Y RB') →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ' →
          (EquivPer (RT'.res τ) (RB'.res τ)).rel DSub.id (ev.dsubst τ) (e'.dsubst τ)) →
        SemTyStep S Below U V RU →
        ∃ φu Gu eu Bu, cofEvalId φu = false ∧ TySteps S U (.glue φu Gu eu Bu) ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ φu ↔ CofSat τ φ') ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ φ' →
            SemTyStep S Below (Gu.dsubst τ) (G'.dsubst τ) (RT'.res τ)) ∧
          SemTyStep S Below Bu B' RB' ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ φ' →
            (EquivPer (RT'.res τ) (RB'.res τ)).rel DSub.id (eu.dsubst τ) (e'.dsubst τ)) := by
      intro k U V G' B' φ' φv ev e' RT' RB' RU hfv hv hφv hGX ⟨Y, hBY⟩ hev huv
      cases huv with
      | @glue _ _ _ _ _ _ _ φa _ _ ea _ _ RTa RBa _ hfa1 hfa2 hu hv' hφa1 hφa2 hGa hBa hea _ _ _ _ =>
        cases tySteps_det_nf hv hv' (not_tyStep_glue hfv) (not_tyStep_glue hfa2)
        have hφa : ∀ {m : Nat} (τ : DSub m k), CofSat τ φa ↔ CofSat τ φ' := fun τ =>
          (hφa2 τ).symm.trans (hφv τ)
        have eqB : RBa = RB' := (semTyStep_core hBP hBa).2.2.2.1 hBY
        subst eqB
        have hBv' := (semTyStep_core hBP hBa).1
        refine ⟨_, _, _, _, hfa1, hu, fun τ => (hφa1 τ).trans (hφa τ),
          fun τ hτ => ?_, hBa, fun τ hτ => ?_⟩
        · obtain ⟨X, hX⟩ := hGX τ hτ
          have h0 := hGa τ ((hφa τ).mpr hτ)
          have eqT := (semTyStep_core hBP h0).2.2.2.1 hX
          rwa [eqT] at h0
        · obtain ⟨X, hX⟩ := hGX τ hτ
          have h0 := hGa τ ((hφa τ).mpr hτ)
          have eqT := (semTyStep_core hBP h0).2.2.2.1 hX
          have ⟨he1a, he2a⟩ := hea τ ((hφa τ).mpr hτ)
          rw [eqT] at he1a he2a
          have hTvτ : PerValid S (RT'.res τ) := (semTyStep_core hBP hX).1
          have hEv := perValid_equiv hTvτ (hBv'.res_valid τ)
          exact hEv.trans he1a (hEv.trans (hEv.sym he2a) (hev τ hτ))
      | _ => sem_contra_r hv (not_tyStep_glue hfv)
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨φ10, G10, e10, B10, hf10, hu10, hφ10, hG10, hB10, he10⟩ :=
      hstep hf10' hs10' hφ10' (fun ψ hψ => ⟨_, (hG0' ψ hψ).1⟩) ⟨_, hB0'⟩ (fun ψ hψ => (he0' ψ hψ).1) h10
    obtain ⟨φ20, G20, e20, B20, hf20, hu20, hφ20, hG20, hB20, he20⟩ :=
      hstep hf20' hs20' hφ20' (fun ψ hψ => ⟨_, sym (hG0' ψ hψ).1⟩) ⟨_, sym hB0'⟩ (fun ψ hψ => (he0' ψ hψ).2) h20
    refine .glue hf hf10 hf20 (hs1u0.trans hu10) (hs2u0.trans hu20) hφ10 hφ20
      (fun ψ hψ => trans (trans (hG10 ψ hψ) (hG0' ψ hψ).1) (sym (hG20 ψ hψ)))
      (trans (trans hB10 hB0') (sym hB20))
      (fun ψ hψ => ⟨he10 ψ hψ, he20 ψ hψ⟩)
      (fun ψ hψ => (hF' ψ hψ).2 fun τ => by
        obtain ⟨U1, U2, R1, R2, hs1, hs2, h1, h2⟩ := hexp (DSub.comp τ ψ)
        rw [← Ty.dsubst_comp] at hs1 hs2 h1 h2
        exact ⟨U1, U2, R1, R2, hs1, hs2, h1, h2⟩)
      (fun ψ hψ => (hF1' ψ hψ).2 fun τ => by
        obtain ⟨U1, _, R1, _, hs1, _, h1, _⟩ := hexp (DSub.comp τ ψ)
        rw [← Ty.dsubst_comp] at hs1 h1
        have hτφ := cofSat_mono τ ψ φ hψ
        have hg := hG10 (DSub.comp τ ψ) hτφ
        rw [← Ty.dsubst_comp, ← Ty.dsubst_comp] at hg
        exact ⟨U1, (G10.dsubst ψ).dsubst τ, R1, _, hs1, .refl, h1, hg⟩)
      (fun ψ hψ => (hF2' ψ hψ).2 fun τ => by
        obtain ⟨_, U2, _, R2, _, hs2, _, h2⟩ := hexp (DSub.comp τ ψ)
        rw [← Ty.dsubst_comp] at hs2 h2
        have hτφ := cofSat_mono τ ψ φ hψ
        have hg := hG20 (DSub.comp τ ψ) hτφ
        rw [← Ty.dsubst_comp, ← Ty.dsubst_comp] at hg
        exact ⟨U2, (G20.dsubst ψ).dsubst τ, R2, _, hs2, .refl, h2, hg⟩)
      fun ψ hψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨φ1', G1', e1', B1', φ2', G2', e2', B2', hf1', hf2', ht1, ht2,
      hφ1', hφ2', hG1', hG2', hB1', _, hB2', _, he'⟩ := hBody' ψ hψ
    obtain ⟨φ1, G1, e1, B1, hf1, hu1, hφ1, hG1, hB1, he1⟩ :=
      hstep hf1' ht1 hφ1' (fun τ hτ => ⟨_, (hG1' τ hτ).1⟩) ⟨_, hB1'⟩ (fun τ hτ => (he' τ hτ).1) h1
    obtain ⟨φ2, G2, e2, B2, hf2, hu2, hφ2, hG2, hB2, he2⟩ :=
      hstep hf2' ht2 hφ2' (fun τ hτ => ⟨_, (hG2' τ hτ).1⟩) ⟨_, hB2'⟩ (fun τ hτ => (he' τ hτ).2) h2
    refine .mk hf1 hf2 (hs1.trans hu1) (hs2.trans hu2) hφ1 hφ2
      (fun τ hτ => by
        have hg := hG10 (DSub.comp τ ψ) ((cofSat_dsubst ..).mp hτ)
        simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hg
        exact trans (trans (hG1 τ hτ) (hG1' τ hτ).1) (sym hg))
      (fun τ hτ => by
        have hg := hG20 (DSub.comp τ ψ) ((cofSat_dsubst ..).mp hτ)
        simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hg
        exact trans (trans (hG2 τ hτ) (hG2' τ hτ).1) (sym hg))
      (trans (trans hB1 hB1') (sym (dsubst ψ hB10)))
      (trans (trans hB2 hB2') (sym (dsubst ψ hB20)))
      (fun τ hτ => ⟨he1 τ hτ, he2 τ hτ⟩)

  · -- list
    intro d T1' T2' A10' A20' RA hs10' hs20' hA0' _ hBr' T1 T2 hexp
    have hstep : ∀ {k : Nat} {U V A' : Ty k 0} {RA' RU : CubPer k},
        TySteps S V (.list A') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        ∃ A, TySteps S U (.list A) ∧ SemTyStep S Below A A' RA' := by
      intro k U V A' RA' RU hv huv ⟨X, hAX⟩
      cases huv with
      | list hu hv' hA _ =>
        cases tySteps_det_nf hv hv' not_tyStep_list not_tyStep_list
        have eqA := (semTyStep_core hBP hA).2.2.2.1 hAX
        rw [eqA] at hA
        exact ⟨_, hu, hA⟩
      | _ => sem_contra_r hv not_tyStep_list
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, hu10, hA10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
    obtain ⟨A20, hu20, hA20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
    refine .list (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20)) fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', ht1, ht2, hA1', _, hA2', _⟩ := hBr' ψ
    obtain ⟨A1, hu1, hA1⟩ := hstep ht1 h1 ⟨_, hA1'⟩
    obtain ⟨A2, hu2, hA2⟩ := hstep ht2 h2 ⟨_, hA2'⟩
    exact .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
  · -- s1
    intro d T1' T2' h T1 T2 hexp
    refine .s1 fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    have ⟨ht1, ht2⟩ := h ψ
    have hu1 : TySteps S U1 .s1 := by
      cases h1 with
      | s1 h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht1 not_tyStep_s1
    have hu2 : TySteps S U2 .s1 := by
      cases h2 with
      | s1 h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht2 not_tyStep_s1
    exact ⟨hs1.trans hu1, hs2.trans hu2⟩
  · -- susp
    intro d T1' T2' A10' A20' RA hs10' hs20' hA0' _ hBr' T1 T2 hexp
    have hstep : ∀ {k : Nat} {U V A' : Ty k 0} {RA' RU : CubPer k},
        TySteps S V (.susp A') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        ∃ A, TySteps S U (.susp A) ∧ SemTyStep S Below A A' RA' := by
      intro k U V A' RA' RU hv huv ⟨X, hAX⟩
      cases huv with
      | susp hu hv' hA _ =>
        cases tySteps_det_nf hv hv' not_tyStep_susp not_tyStep_susp
        have eqA := (semTyStep_core hBP hA).2.2.2.1 hAX
        rw [eqA] at hA
        exact ⟨_, hu, hA⟩
      | _ => sem_contra_r hv not_tyStep_susp
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, hu10, hA10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
    obtain ⟨A20, hu20, hA20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
    refine .susp (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20)) fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', ht1, ht2, hA1', _, hA2', _⟩ := hBr' ψ
    obtain ⟨A1, hu1, hA1⟩ := hstep ht1 h1 ⟨_, hA1'⟩
    obtain ⟨A2, hu2, hA2⟩ := hstep ht2 h2 ⟨_, hA2'⟩
    exact .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
  · -- trunc
    intro d T1' T2' A10' A20' RA hs10' hs20' hA0' _ hBr' T1 T2 hexp
    have hstep : ∀ {k : Nat} {U V A' : Ty k 0} {RA' RU : CubPer k},
        TySteps S V (.trunc A') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        ∃ A, TySteps S U (.trunc A) ∧ SemTyStep S Below A A' RA' := by
      intro k U V A' RA' RU hv huv ⟨X, hAX⟩
      cases huv with
      | trunc hu hv' hA _ =>
        cases tySteps_det_nf hv hv' not_tyStep_trunc not_tyStep_trunc
        have eqA := (semTyStep_core hBP hA).2.2.2.1 hAX
        rw [eqA] at hA
        exact ⟨_, hu, hA⟩
      | _ => sem_contra_r hv not_tyStep_trunc
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, hu10, hA10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
    obtain ⟨A20, hu20, hA20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
    refine .trunc (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20)) fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', ht1, ht2, hA1', _, hA2', _⟩ := hBr' ψ
    obtain ⟨A1, hu1, hA1⟩ := hstep ht1 h1 ⟨_, hA1'⟩
    obtain ⟨A2, hu2, hA2⟩ := hstep ht2 h2 ⟨_, hA2'⟩
    exact .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))

theorem semTyBelow_props (S : Sig) (l : Nat) : BelowProps S (SemTyBelow S l) := by
  induction l with
  | zero =>
    exact {
      valid := fun hj => absurd hj (Nat.not_lt_zero _)
      unique_left := fun hj => absurd hj (Nat.not_lt_zero _)
      unique_right := fun hj => absurd hj (Nat.not_lt_zero _)
      unique_mid := fun hj => absurd hj (Nat.not_lt_zero _)
      sym := fun hj => absurd hj (Nat.not_lt_zero _)
      trans := fun hj => absurd hj (Nat.not_lt_zero _)
      dsubst := fun hj => absurd hj (Nat.not_lt_zero _)
      coh_exp := fun hj => absurd hj (Nat.not_lt_zero _)
    }
  | succ l ih =>
    refine {
      valid := fun {j} hj {d T1 T2 R} h => ?_
      unique_left := fun {j} hj {d T1 T2 T3 R1 R2} h1 h2 => ?_
      unique_right := fun {j} hj {d T1 T2 T3 R1 R2} h1 h2 => ?_
      unique_mid := fun {j} hj {d T1 T2 T3 R1 R2} h1 h2 => ?_
      sym := fun {j} hj {d T1 T2 R} h => ?_
      trans := fun {j} hj {d T1 T2 T3 R1 R2} h1 h2 => ?_
      dsubst := fun {j} hj {k d} σ {T1 T2 R} h => ?_
      coh_exp := fun {j} hj {d T1 T2 T1' T2' R'} h' hexp => ?_
    }
    · simp only [SemTyBelow] at h; split at h
      · exact ih.valid _ h
      · exact (semTyStep_core ih h).1
    · simp only [SemTyBelow] at h1 h2; split at h1
      · rename_i hlt; simp only [hlt, ↓reduceDIte] at h2; exact ih.unique_left hlt h1 h2
      · rename_i hge; simp only [hge, ↓reduceDIte] at h2; exact (semTyStep_core ih h1).2.1 h2
    · simp only [SemTyBelow] at h1 h2; split at h1
      · rename_i hlt; simp only [hlt, ↓reduceDIte] at h2; exact ih.unique_right hlt h1 h2
      · rename_i hge; simp only [hge, ↓reduceDIte] at h2; exact (semTyStep_core ih h1).2.2.1 h2
    · simp only [SemTyBelow] at h1 h2; split at h1
      · rename_i hlt; simp only [hlt, ↓reduceDIte] at h2; exact ih.unique_mid hlt h1 h2
      · rename_i hge; simp only [hge, ↓reduceDIte] at h2; exact (semTyStep_core ih h1).2.2.2.1 h2
    · simp only [SemTyBelow] at h ⊢; split at h
      · rename_i hlt; simp only [hlt, ↓reduceDIte]; exact ih.sym hlt h
      · rename_i hge; simp only [hge, ↓reduceDIte]; exact (semTyStep_core ih h).2.2.2.2.1
    · simp only [SemTyBelow] at h1 h2 ⊢; split at h1
      · rename_i hlt; simp only [hlt, ↓reduceDIte] at h2 ⊢; exact ih.trans hlt h1 h2
      · rename_i hge; simp only [hge, ↓reduceDIte] at h2 ⊢; exact (semTyStep_core ih h1).2.2.2.2.2 h2
    · simp only [SemTyBelow] at h ⊢; split at h
      · rename_i hlt; simp only [hlt, ↓reduceDIte]; exact ih.dsubst hlt σ h
      · rename_i hge; simp only [hge, ↓reduceDIte]; exact semTyStep_dsubst ih σ h
    · simp only [SemTyBelow] at h' hexp ⊢
      by_cases hlt : j < l
      · simp only [hlt, ↓reduceDIte] at h' hexp ⊢; exact ih.coh_exp hlt h' hexp
      · simp only [hlt, ↓reduceDIte] at h' hexp ⊢; exact semTyStep_coh_exp ih h' hexp

/-! ### Top-level `SemTyAt` Properties -/

theorem semTyAt_valid {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l T1 T2 R) : PerValid S R :=
  (semTyStep_core (semTyBelow_props S l) h).1

theorem semTyAt_unique_left {S : Sig} {l d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d}
    (h1 : SemTyAt S l T1 T2 R1) (h2 : SemTyAt S l T1 T3 R2) : R1 = R2 :=
  (semTyStep_core (semTyBelow_props S l) h1).2.1 h2

theorem semTyAt_unique_right {S : Sig} {l d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d}
    (h1 : SemTyAt S l T1 T2 R1) (h2 : SemTyAt S l T3 T2 R2) : R1 = R2 :=
  (semTyStep_core (semTyBelow_props S l) h1).2.2.1 h2

theorem semTyAt_unique_mid {S : Sig} {l d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d}
    (h1 : SemTyAt S l T1 T2 R1) (h2 : SemTyAt S l T2 T3 R2) : R1 = R2 :=
  (semTyStep_core (semTyBelow_props S l) h1).2.2.2.1 h2

theorem semTyAt_sym {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l T1 T2 R) : SemTyAt S l T2 T1 R :=
  (semTyStep_core (semTyBelow_props S l) h).2.2.2.2.1

theorem semTyAt_trans {S : Sig} {l d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d}
    (h1 : SemTyAt S l T1 T2 R1) (h2 : SemTyAt S l T2 T3 R2) : SemTyAt S l T1 T3 R1 :=
  (semTyStep_core (semTyBelow_props S l) h1).2.2.2.2.2 h2

theorem semTyAt_refl_left {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l T1 T2 R) : SemTyAt S l T1 T1 R :=
  semTyAt_trans h (semTyAt_sym h)

theorem semTyAt_refl_right {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l T1 T2 R) : SemTyAt S l T2 T2 R :=
  semTyAt_trans (semTyAt_sym h) h

theorem semTyAt_dsubst {S : Sig} {l k d : Nat} (σ : DSub k d)
    {T1 T2 : Ty d 0} {R : CubPer d} (h : SemTyAt S l T1 T2 R) :
    SemTyAt S l (T1.dsubst σ) (T2.dsubst σ) (R.res σ) :=
  semTyStep_dsubst (semTyBelow_props S l) σ h

theorem semTyAt_coh_exp {S : Sig} {l d : Nat} {T1 T2 T1' T2' : Ty d 0} {R' : CubPer d}
    (h' : SemTyAt S l T1' T2' R')
    (hexp : ∀ {k : Nat} (ψ : DSub k d), ∃ U1 U2 R1 R2,
      TySteps S (T1.dsubst ψ) U1 ∧ TySteps S (T2.dsubst ψ) U2 ∧
      SemTyAt S l U1 (T1'.dsubst ψ) R1 ∧ SemTyAt S l U2 (T2'.dsubst ψ) R2) :
    SemTyAt S l T1 T2 R' :=
  semTyStep_coh_exp (semTyBelow_props S l) h' hexp

theorem semTyAt_coh_exp_left {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}
    (h2 : SemTyAt S l T2 T2 R)
    (hexp : ∀ {k : Nat} (ψ : DSub k d), ∃ U1 R1,
      TySteps S (T1.dsubst ψ) U1 ∧ SemTyAt S l U1 (T2.dsubst ψ) R1) :
    SemTyAt S l T1 T2 R := by
  refine semTyAt_coh_exp h2 (fun ψ => ?_)
  obtain ⟨U1, R1, hs1, h1⟩ := hexp ψ
  exact ⟨U1, T2.dsubst ψ, R1, R.res ψ, hs1, .refl, h1, semTyAt_dsubst ψ h2⟩

theorem perValid_univ {S : Sig} {j d : Nat} : PerValid S (UnivPer S j (d := d)) := by
  rw [← univPerBelow_eq_univPer (Nat.lt_succ_self j)]
  exact perValid_univBelow (semTyBelow_props S (j + 1)) j (Nat.lt_succ_self j)

/-- Level cumulativity: `SemTyAt S l1` embeds into `SemTyAt S l2` for `l1 ≤ l2`. -/
theorem semTyAt_mono {S : Sig} {l1 l2 : Nat} (hle : l1 ≤ l2) {d : Nat}
    {T1 T2 : Ty d 0} {R : CubPer d} (h : SemTyAt S l1 T1 T2 R) :
    SemTyAt S l2 T1 T2 R := by
  refine SemTyStep.ind (fun T1 T2 R => SemTyAt S l2 T1 T2 R)
    (fun h => .empty h) (fun h => .unit h) (fun h => .bool h) (fun h => .nat h)
    (fun {d'} T1 T2 j hj h => by
      have hj2 : j < l2 := Nat.lt_of_lt_of_le hj hle
      have heq : UnivPerBelow (SemTyBelow S l1) j hj (d := d') =
          UnivPerBelow (SemTyBelow S l2) j hj2 (d := d') := by
        rw [univPerBelow_eq_univPer hj, univPerBelow_eq_univPer hj2]
      rw [heq]; exact .u j hj2 h)
    (fun hs10 hs20 _ ihA0 _ ihB0 hBr => .sum hs10 hs20 ihA0 ihB0 fun ψ => by
      obtain ⟨_, _, _, _, hs1, hs2, _, ihA1, _, ihB1, _, ihA2, _, ihB2⟩ := hBr ψ
      exact .mk hs1 hs2 ihA1 ihB1 ihA2 ihB2)
    (fun hs10 hs20 _ ihA0 hB0 hBr =>
      .pi hs10 hs20 ihA0 (fun {_} ψ {_ _} ha => (hB0 ψ ha).2) fun ψ => by
        obtain ⟨_, _, _, _, hs1, hs2, _, ihA1, _, ihA2, hB1, hB2⟩ := hBr ψ
        exact .mk hs1 hs2 ihA1 ihA2
          (fun {_} τ {_} ha => (hB1 τ ha).2) (fun {_} τ {_} ha => (hB2 τ ha).2))
    (fun hs10 hs20 _ ihA0 hB0 hBr =>
      .sigma hs10 hs20 ihA0 (fun {_} ψ {_ _} ha => (hB0 ψ ha).2) fun ψ => by
        obtain ⟨_, _, _, _, hs1, hs2, _, ihA1, _, ihA2, hB1, hB2⟩ := hBr ψ
        exact .mk hs1 hs2 ihA1 ihA2
          (fun {_} τ {_} ha => (hB1 τ ha).2) (fun {_} τ {_} ha => (hB2 τ ha).2))
    (fun hs10 hs20 _ ihA0 ha00 hb00 ha10 hb10 hBr =>
      .pathP hs10 hs20 ihA0 ha00 hb00 ha10 hb10 fun ψ => by
        obtain ⟨_, _, _, _, _, _, hs1, hs2, _, ihA1, _, ihA2, ha0, hb0, ha1, hb1⟩ := hBr ψ
        exact .mk hs1 hs2 ihA1 ihA2 ha0 hb0 ha1 hb1)
    (fun hf hf10 hf20 hs10 hs20 hφ10 hφ20 hG0 _ ihB0 he0 hF hF1 hF2 hBody =>
      .glue hf hf10 hf20 hs10 hs20 hφ10 hφ20
        (fun ψ hψ => (hG0 ψ hψ).2) ihB0 he0
        (fun ψ hψ => (hF ψ hψ).2) (fun ψ hψ => (hF1 ψ hψ).2) (fun ψ hψ => (hF2 ψ hψ).2)
        fun ψ hψ => by
          obtain ⟨_, _, _, _, _, _, _, _, hf1, hf2, hs1, hs2, hφ1, hφ2,
            hG1, hG2, _, ihB1, _, ihB2, he⟩ := hBody ψ hψ
          exact .mk hf1 hf2 hs1 hs2 hφ1 hφ2
            (fun τ hτ => (hG1 τ hτ).2) (fun τ hτ => (hG2 τ hτ).2) ihB1 ihB2 he)
    (fun hs10 hs20 _ ihA0 hBr => .list hs10 hs20 ihA0 fun ψ => by
      obtain ⟨_, _, hs1, hs2, _, ihA1, _, ihA2⟩ := hBr ψ
      exact .mk hs1 hs2 ihA1 ihA2)
    (fun h => .s1 h)
    (fun hs10 hs20 _ ihA0 hBr => .susp hs10 hs20 ihA0 fun ψ => by
      obtain ⟨_, _, hs1, hs2, _, ihA1, _, ihA2⟩ := hBr ψ
      exact .mk hs1 hs2 ihA1 ihA2)
    (fun hs10 hs20 _ ihA0 hBr => .trunc hs10 hs20 ihA0 fun ψ => by
      obtain ⟨_, _, hs1, hs2, _, ihA1, _, ihA2⟩ := hBr ψ
      exact .mk hs1 hs2 ihA1 ihA2)
    h

/-- Constructive PER extraction for a semantic type `A` at level `l` (no `Classical.choice`). -/
def ElPer (S : Sig) (l : Nat) {d : Nat} (A : Ty d 0) : CubPer d where
  rel {_} ψ t1 t2 := ∃ R : CubPer d, SemTyAt S l A A R ∧ R.rel ψ t1 t2

theorem elPer_eq {S : Sig} {l d : Nat} {A B : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l A B R) : ElPer S l A = R := by
  have hAA := semTyAt_refl_left h
  ext k ψ t1 t2
  exact ⟨fun ⟨R', hR', ht⟩ => by rw [semTyAt_unique_left hAA hR']; exact ht,
         fun ht => ⟨R, hAA, ht⟩⟩

theorem semTyAt_elPer {S : Sig} {l d : Nat} {A B : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l A B R) : SemTyAt S l A B (ElPer S l A) := by
  rwa [elPer_eq h]

theorem elPer_res {S : Sig} {l k d : Nat} (σ : DSub k d) {A : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l A A R) :
    (ElPer S l A).res σ = ElPer S l (A.dsubst σ) := by
  rw [elPer_eq h, elPer_eq (semTyAt_dsubst σ h)]

/-! ### Semantic Type Formation Rules (`SemTyAt`) -/

theorem semTyAt_empty {S : Sig} {l d : Nat} :
    SemTyAt S l (.empty : Ty d 0) .empty EmptyPer :=
  .empty fun _ => ⟨.refl, .refl⟩

theorem semTyAt_unit {S : Sig} {l d : Nat} :
    SemTyAt S l (.unit : Ty d 0) .unit (UnitPer S) :=
  .unit fun _ => ⟨.refl, .refl⟩

theorem semTyAt_bool {S : Sig} {l d : Nat} :
    SemTyAt S l (.bool : Ty d 0) .bool (BoolPer S) :=
  .bool fun _ => ⟨.refl, .refl⟩

theorem semTyAt_nat {S : Sig} {l d : Nat} :
    SemTyAt S l (.nat : Ty d 0) .nat (NatPer S) :=
  .nat fun _ => ⟨.refl, .refl⟩

theorem semTyAt_s1 {S : Sig} {l d : Nat} :
    SemTyAt S l (.s1 : Ty d 0) .s1 (S1Per S) :=
  .s1 fun _ => ⟨.refl, .refl⟩

theorem semTyAt_u_eq {S : Sig} {l d : Nat} {j1 j2 : Lvl}
    (heq : j1.eval0 = j2.eval0) (hj : j1.eval0 < l) :
    SemTyAt S l (.u j1 : Ty d 0) (.u j2) (UnivPer S j1.eval0) := by
  rw [← univPerBelow_eq_univPer hj]
  exact .u j1.eval0 hj fun _ => ⟨⟨j1, rfl, .refl⟩, ⟨j2, heq.symm, .refl⟩⟩

theorem semTyAt_u {S : Sig} {l d : Nat} {j : Lvl} (hj : j.eval0 < l) :
    SemTyAt S l (.u j : Ty d 0) (.u j) (UnivPer S j.eval0) :=
  semTyAt_u_eq rfl hj

theorem semTyAt_sum {S : Sig} {l d : Nat} {A1 A2 B1 B2 : Ty d 0} {RA RB : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) (hB : SemTyAt S l B1 B2 RB) :
    SemTyAt S l (.sum A1 B1) (.sum A2 B2) (SumPer S RA RB) :=
  .sum .refl .refl hA hB fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA)) (semTyAt_dsubst ψ (semTyAt_refl_left hB))
      (semTyAt_dsubst ψ (semTyAt_refl_right hA)) (semTyAt_dsubst ψ (semTyAt_refl_right hB))

theorem semTyAt_list {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) :
    SemTyAt S l (.list A1) (.list A2) (ListPer S RA) :=
  .list .refl .refl hA fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA))
      (semTyAt_dsubst ψ (semTyAt_refl_right hA))

theorem semTyAt_susp {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) :
    SemTyAt S l (.susp A1) (.susp A2) (SuspPer S RA) :=
  .susp .refl .refl hA fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA))
      (semTyAt_dsubst ψ (semTyAt_refl_right hA))

theorem semTyAt_trunc {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) :
    SemTyAt S l (.trunc A1) (.trunc A2) (TruncPer S RA) :=
  .trunc .refl .refl hA fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA))
      (semTyAt_dsubst ψ (semTyAt_refl_right hA))

theorem semTyAt_pi {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {B1 B2 : Ty d 1}
    {RA : CubPer d} {RB : FamPer d}
    (hA : SemTyAt S l A1 A2 RA)
    (hB : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B1.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) :
    SemTyAt S l (.pi A1 B1) (.pi A2 B2) (PiPer RA RB) :=
  .pi .refl .refl hA hB fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA)) (semTyAt_dsubst ψ (semTyAt_refl_right hA))
      (fun {_} τ {a} ha => by
        rw [CubPer.res_rel] at ha
        simpa only [Ty.dsubst_comp, FamPer.res_at] using semTyAt_refl_left (hB (DSub.comp τ ψ) ha))
      (fun {_} τ {a} ha => by
        rw [CubPer.res_rel] at ha
        simpa only [Ty.dsubst_comp, FamPer.res_at] using semTyAt_refl_right (hB (DSub.comp τ ψ) ha))

theorem semTyAt_sigma {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {B1 B2 : Ty d 1}
    {RA : CubPer d} {RB : FamPer d}
    (hA : SemTyAt S l A1 A2 RA)
    (hB : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B1.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) :
    SemTyAt S l (.sigma A1 B1) (.sigma A2 B2) (SigmaPer RA RB) :=
  .sigma .refl .refl hA hB fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA)) (semTyAt_dsubst ψ (semTyAt_refl_right hA))
      (fun {_} τ {a} ha => by
        rw [CubPer.res_rel] at ha
        simpa only [Ty.dsubst_comp, FamPer.res_at] using semTyAt_refl_left (hB (DSub.comp τ ψ) ha))
      (fun {_} τ {a} ha => by
        rw [CubPer.res_rel] at ha
        simpa only [Ty.dsubst_comp, FamPer.res_at] using semTyAt_refl_right (hB (DSub.comp τ ψ) ha))

theorem semTyAt_pathP {S : Sig} {l d : Nat} {A1 A2 : Ty (d + 1) 0} {a0 a1 b0 b1 : Tm d 0}
    {RA : CubPer (d + 1)}
    (hA : SemTyAt S l A1 A2 RA)
    (h0 : RA.rel (DSub.single .zero) a0 b0)
    (h1 : RA.rel (DSub.single .one) a1 b1) :
    SemTyAt S l (.pathP A1 a0 a1) (.pathP A2 b0 b1) (PathPPer RA a0 a1) := by
  have hAv := semTyAt_valid hA
  refine .pathP .refl .refl hA (hAv.refl_left h0) (hAv.sym h0) (hAv.refl_left h1) (hAv.sym h1) fun ψ => ?_
  have hd0 : DSub.comp ψ (DSub.single .zero) = dsubExt ψ .zero := by
    have := dsubExt_comp ψ DSub.id .zero
    simpa only [dsubExt_id, DSub.comp_id, Dim.subst] using this
  have hd1 : DSub.comp ψ (DSub.single .one) = dsubExt ψ .one := by
    have := dsubExt_comp ψ DSub.id .one
    simpa only [dsubExt_id, DSub.comp_id, Dim.subst] using this
  have h0ψ : (RA.res (DSub.lift ψ)).rel (DSub.single .zero) (a0.dsubst ψ) (b0.dsubst ψ) := by
    rw [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
    have hr := hAv.res ψ h0; rwa [hd0] at hr
  have h1ψ : (RA.res (DSub.lift ψ)).rel (DSub.single .one) (a1.dsubst ψ) (b1.dsubst ψ) := by
    rw [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
    have hr := hAv.res ψ h1; rwa [hd1] at hr
  have hAvψ := hAv.res_valid (DSub.lift ψ)
  exact .mk .refl .refl
    (semTyAt_dsubst (DSub.lift ψ) (semTyAt_refl_left hA))
    (semTyAt_dsubst (DSub.lift ψ) (semTyAt_refl_right hA))
    (hAvψ.refl_left h0ψ) (hAvψ.sym h0ψ) (hAvψ.refl_left h1ψ) (hAvψ.sym h1ψ)

theorem semTyAt_glue_face {S : Sig} {l d : Nat} {φ : Cof d} {G B : Ty d 0} {e : Tm d 0}
    {RT : CubPer d} (hφ : CofSat DSub.id φ) (hG : SemTyAt S l G G RT) :
    SemTyAt S l (.glue φ G e B) G RT := by
  refine semTyAt_coh_exp_left hG fun ψ => ?_
  have hψ : CofSat ψ φ := by simpa only [DSub.comp_id] using cofSat_mono ψ DSub.id φ hφ
  have ht : cofEvalId (φ.dsubst ψ) = true := (cofEvalId_dsubst_iff ψ φ).mpr hψ
  exact ⟨G.dsubst ψ, RT.res ψ, TySteps.head (TyStep.glue_face _ _ _ _ ht) .refl, semTyAt_dsubst ψ hG⟩

theorem semTyAt_glue {S : Sig} {l d : Nat} {φ1 φ2 : Cof d} {G1 G2 B1 B2 : Ty d 0}
    {e1 e2 : Tm d 0} {RT RB : CubPer d}
    (hφ : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 ↔ CofSat ψ φ2)
    (hG : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 → SemTyAt S l (G1.dsubst ψ) (G2.dsubst ψ) (RT.res ψ))
    (hB : SemTyAt S l B1 B2 RB)
    (he : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e1.dsubst ψ) (e2.dsubst ψ)) :
    SemTyAt S l (.glue φ1 G1 e1 B1) (.glue φ2 G2 e2 B2) (GluePer φ1 e1 RT RB) := by
  have hBv := semTyAt_valid hB
  by_cases h0 : CofSat DSub.id φ1
  · have hEq : GluePer φ1 e1 RT RB = RT := by
      have h := gluePer_res_true (e := e1) (RT := RT) (RB := RB) h0
      rwa [CubPer.res_id, CubPer.res_id] at h
    rw [hEq]
    have hG0 : SemTyAt S l G1 G2 RT := by
      simpa only [Ty.dsubst_id, CubPer.res_id] using hG DSub.id h0
    refine semTyAt_coh_exp hG0 fun ψ => ?_
    have hψ : CofSat ψ φ1 := by simpa only [DSub.comp_id] using cofSat_mono ψ DSub.id φ1 h0
    have hψ2 := (hφ ψ).mp hψ
    have ht1 := (cofEvalId_dsubst_iff ψ φ1).mpr hψ
    have ht2 := (cofEvalId_dsubst_iff ψ φ2).mpr hψ2
    exact ⟨G1.dsubst ψ, G2.dsubst ψ, RT.res ψ, RT.res ψ,
      TySteps.head (TyStep.glue_face _ _ _ _ ht1) .refl,
      TySteps.head (TyStep.glue_face _ _ _ _ ht2) .refl,
      semTyAt_refl_left (hG ψ hψ), semTyAt_refl_right (hG ψ hψ)⟩
  · have hf0 : cofEvalId φ1 = false := (cofEvalId_false_iff _).mpr h0
    have hf02 : cofEvalId φ2 = false := (cofEvalId_false_iff _).mpr (fun h => h0 ((hφ DSub.id).mpr h))
    refine .glue hf0 hf0 hf02 .refl .refl (fun _ => Iff.rfl) (fun ψ => (hφ ψ).symm)
      hG hB (fun ψ hψ => by
        have hEv := perValid_equiv (semTyAt_valid (hG ψ hψ)) (hBv.res_valid ψ)
        exact ⟨hEv.refl_left (he ψ hψ), hEv.sym (he ψ hψ)⟩)
      (fun ψ hψ => semTyAt_coh_exp (hG ψ hψ) fun τ => by
        have hτφ1 := cofSat_mono τ ψ φ1 hψ
        have hτφ2 := (hφ _).mp hτφ1
        have ht1 := (cofEvalId_dsubst_iff (DSub.comp τ ψ) φ1).mpr hτφ1
        have ht2 := (cofEvalId_dsubst_iff (DSub.comp τ ψ) φ2).mpr hτφ2
        rw [← Cof.dsubst_comp] at ht1 ht2
        exact ⟨(G1.dsubst ψ).dsubst τ, (G2.dsubst ψ).dsubst τ,
          (RT.res ψ).res τ, (RT.res ψ).res τ,
          TySteps.head (TyStep.glue_face _ _ _ _ ht1) .refl,
          TySteps.head (TyStep.glue_face _ _ _ _ ht2) .refl,
          semTyAt_dsubst τ (semTyAt_refl_left (hG ψ hψ)),
          semTyAt_dsubst τ (semTyAt_refl_right (hG ψ hψ))⟩)
      (fun ψ hψ => semTyAt_glue_face ((cofSat_dsubst DSub.id ψ φ1).mpr (by simpa only [DSub.id_comp] using hψ))
        (semTyAt_refl_left (hG ψ hψ)))
      (fun ψ hψ => semTyAt_glue_face ((cofSat_dsubst DSub.id ψ φ2).mpr (by simpa only [DSub.id_comp] using (hφ ψ).mp hψ))
        (semTyAt_refl_right (hG ψ hψ)))
      (fun ψ hψ => ?_)
    have hψ2 : ¬ CofSat ψ φ2 := fun h => hψ ((hφ ψ).mpr h)
    have hf1 : cofEvalId (φ1.dsubst ψ) = false := (cofEvalId_dsubst_false_iff ψ φ1).mpr hψ
    have hf2 : cofEvalId (φ2.dsubst ψ) = false := (cofEvalId_dsubst_false_iff ψ φ2).mpr hψ2
    refine .mk hf1 hf2 .refl .refl (fun _ => Iff.rfl)
      (fun τ => by rw [cofSat_dsubst, cofSat_dsubst]; exact (hφ _).symm)
      (fun τ hτ => by
        rw [cofSat_dsubst] at hτ
        simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_refl_left (hG (DSub.comp τ ψ) hτ))
      (fun τ hτ => by
        rw [cofSat_dsubst] at hτ
        simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_refl_right (hG (DSub.comp τ ψ) hτ))
      (semTyAt_dsubst ψ (semTyAt_refl_left hB)) (semTyAt_dsubst ψ (semTyAt_refl_right hB))
      (fun τ hτ => ?_)
    rw [cofSat_dsubst] at hτ
    have hEv := perValid_equiv (semTyAt_valid (hG (DSub.comp τ ψ) hτ)) (hBv.res_valid (DSub.comp τ ψ))
    have heτ := he (DSub.comp τ ψ) hτ
    rw [CubPer.res_comp, CubPer.res_comp, Tm.dsubst_comp, Tm.dsubst_comp]
    exact ⟨hEv.refl_left heτ, hEv.sym heτ⟩

/-! ## 7. Structural Type-Former Injectivity & Universe Disjointness -/

theorem semTyAt_sum_inj {S : Sig} {l d : Nat} {A1 B1 A2 B2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l (.sum A1 B1) (.sum A2 B2) R) :
    ∃ RA RB : CubPer d, SemTyAt S l A1 A2 RA ∧ SemTyAt S l B1 B2 RB ∧ R = SumPer S RA RB := by
  cases h with
  | sum hs10 hs20 hA0 hB0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_sum
    cases tySteps_nf_eq hs20 not_tyStep_sum
    exact ⟨_, _, hA0, hB0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_sum

theorem semTyAt_list_inj {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l (.list A1) (.list A2) R) :
    ∃ RA : CubPer d, SemTyAt S l A1 A2 RA ∧ R = ListPer S RA := by
  cases h with
  | list hs10 hs20 hA0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_list
    cases tySteps_nf_eq hs20 not_tyStep_list
    exact ⟨_, hA0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_list

theorem semTyAt_susp_inj {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l (.susp A1) (.susp A2) R) :
    ∃ RA : CubPer d, SemTyAt S l A1 A2 RA ∧ R = SuspPer S RA := by
  cases h with
  | susp hs10 hs20 hA0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_susp
    cases tySteps_nf_eq hs20 not_tyStep_susp
    exact ⟨_, hA0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_susp

theorem semTyAt_trunc_inj {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l (.trunc A1) (.trunc A2) R) :
    ∃ RA : CubPer d, SemTyAt S l A1 A2 RA ∧ R = TruncPer S RA := by
  cases h with
  | trunc hs10 hs20 hA0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_trunc
    cases tySteps_nf_eq hs20 not_tyStep_trunc
    exact ⟨_, hA0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_trunc

theorem semTyAt_pi_inj {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {B1 B2 : Ty d 1} {R : CubPer d}
    (h : SemTyAt S l (.pi A1 B1) (.pi A2 B2) R) :
    ∃ (RA : CubPer d) (RB : FamPer d),
      SemTyAt S l A1 A2 RA ∧
      (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
        SemTyAt S l ((B1.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) ∧
      R = PiPer RA RB := by
  cases h with
  | pi hs10 hs20 hA0 hB0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_pi
    cases tySteps_nf_eq hs20 not_tyStep_pi
    exact ⟨_, _, hA0, hB0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_pi

theorem semTyAt_sigma_inj {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {B1 B2 : Ty d 1} {R : CubPer d}
    (h : SemTyAt S l (.sigma A1 B1) (.sigma A2 B2) R) :
    ∃ (RA : CubPer d) (RB : FamPer d),
      SemTyAt S l A1 A2 RA ∧
      (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
        SemTyAt S l ((B1.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) ∧
      R = SigmaPer RA RB := by
  cases h with
  | sigma hs10 hs20 hA0 hB0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_sigma
    cases tySteps_nf_eq hs20 not_tyStep_sigma
    exact ⟨_, _, hA0, hB0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_sigma

theorem semTyAt_pathP_inj {S : Sig} {l d : Nat} {A1 A2 : Ty (d + 1) 0} {a0 a1 b0 b1 : Tm d 0}
    {R : CubPer d} (h : SemTyAt S l (.pathP A1 a0 a1) (.pathP A2 b0 b1) R) :
    ∃ RA : CubPer (d + 1),
      SemTyAt S l A1 A2 RA ∧
      RA.rel (DSub.single .zero) a0 b0 ∧
      RA.rel (DSub.single .one) a1 b1 ∧
      R = PathPPer RA a0 a1 := by
  cases h with
  | @pathP _ _ _ _ _ c0 c1 _ _ _ _ RA hs10 hs20 hA0 ha0 hb0 ha1 hb1 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_pathP
    cases tySteps_nf_eq hs20 not_tyStep_pathP
    have hAv := semTyAt_valid hA0
    exact ⟨RA, hA0, hAv.trans ha0 (hAv.sym hb0), hAv.trans ha1 (hAv.sym hb1),
      pathPPer_eq hAv (hAv.sym ha0) (hAv.sym ha1)⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_pathP

theorem semTyAt_u_inj {S : Sig} {l d : Nat} {j1 j2 : Lvl} {R : CubPer d}
    (h : SemTyAt S l (.u j1) (.u j2) R) :
    j1.eval0 = j2.eval0 ∧ j1.eval0 < l ∧ R = UnivPer S j1.eval0 := by
  cases h with
  | u j hj h =>
    obtain ⟨j1', hj1', h1⟩ := (h DSub.id).1
    obtain ⟨j2', hj2', h2⟩ := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    cases tySteps_nf_eq h1 not_tyStep_u
    cases tySteps_nf_eq h2 not_tyStep_u
    subst hj1'
    exact ⟨hj2'.symm, hj, univPerBelow_eq_univPer hj⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_u

/-! ## 8. Semantic Type Formers for Equivalences (`hfiber`, `isContr`, `isEquivTy`, `equivTy`) -/

private theorem ty_tshift_dsubst_tsubst1 {k d : Nat} (ψ : DSub k d) (A : Ty d 0) (u : Tm k 0) :
    (A.tshift.dsubst ψ).tsubst1 u = A.dsubst ψ := by
  rw [Ty.tshift, Ty.dsubst_tren_comm, ← Ty.tshift, Ty.tsubst1_tshift]

private theorem tm_tshift_dsubst_tsubst1 {k d : Nat} (ψ : DSub k d) (t : Tm d 0) (u : Tm k 0) :
    (t.tshift.dsubst ψ).tsubst1 u = t.dsubst ψ := by
  rw [Tm.tshift, Tm.dsubst_tren_comm, ← Tm.tshift, Tm.tsubst1_tshift]

private theorem tsub_dshift_lift {d m n : Nat} (γ : TSub d m n) :
    TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
  funext x
  refine Fin.cases ?_ (fun y => ?_) x
  · rfl
  · simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]

private theorem ty_dshift_tshift_tsubst1 {k d : Nat} (ψ : DSub k d) (A : Ty d 0) (u : Tm k 0) :
    (A.dshift.tshift.dsubst (DSub.lift ψ)).tsubst (TSub.dshift (TSub.single u)) = (A.dsubst ψ).dshift := by
  rw [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
  have h0 : (fun x : Fin 0 => TSub.dshift (TSub.single u) (TRen.shift x)) = TSub.id := by
    funext x; exact Fin.elim0 x
  rw [h0, Ty.tsubst_id, ← Ty.dshift_dsubst]

theorem semTyAt_hfiber {S : Sig} {l d : Nat} {T1 T2 B1 B2 : Ty d 0} {fn1 fn2 b1 b2 : Tm d 0}
    {RT RB : CubPer d}
    (hT : SemTyAt S l T1 T2 RT) (hB : SemTyAt S l B1 B2 RB)
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id fn1 fn2)
    (hb : RB.rel DSub.id b1 b2) :
    SemTyAt S l (hfiber T1 B1 fn1 b1) (hfiber T2 B2 fn2 b2) (HfiberPer RT RB fn1 b1) := by
  have hBv := semTyAt_valid hB
  refine semTyAt_sigma hT (fun {k} ψ {a1 a2} ha => ?_)
  have hAt : (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app (fn1.dsubst ψ) x) (b1.dsubst ψ)).rel DSub.id t1 t2).at ψ a1 =
      PathPPer (RB.res ψ).dshift (.app (fn1.dsubst ψ) a1) (b1.dsubst ψ) := by
    ext m τ p1 p2
    simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
  rw [hAt]
  have hsub : ∀ (B : Ty d 0) (fn b : Tm d 0) (a : Tm k 0),
      ((Ty.pathP B.dshift.tshift (.app fn.tshift (.var 0)) b.tshift).dsubst ψ).tsubst1 a =
      .pathP (B.dsubst ψ).dshift (.app (fn.dsubst ψ) a) (b.dsubst ψ) := by
    intro B fn b a
    simp only [Ty.dsubst, Tm.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst, TSub.single, Fin.cases_zero]
    rw [ty_dshift_tshift_tsubst1, ← Tm.tsubst1, ← Tm.tsubst1,
      tm_tshift_dsubst_tsubst1, tm_tshift_dsubst_tsubst1]
  rw [hsub B1 fn1 b1 a1, hsub B2 fn2 b2 a2]
  have happ : RB.rel ψ (.app (fn1.dsubst ψ) a1) (.app (fn2.dsubst ψ) a2) := by
    have h := hfn ψ a1 a2 (by rwa [DSub.comp_id])
    rwa [DSub.comp_id] at h
  have hbψ : RB.rel ψ (b1.dsubst ψ) (b2.dsubst ψ) := by
    simpa only [DSub.comp_id] using hBv.res ψ hb
  exact semTyAt_pathP (semTyAt_dsubst DSub.shift (semTyAt_dsubst ψ hB))
    (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using happ)
    (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hbψ)

theorem semTyAt_isContr {S : Sig} {l d : Nat} {C1 C2 : Ty d 0} {RC : CubPer d}
    (hC : SemTyAt S l C1 C2 RC) :
    SemTyAt S l (isContr C1) (isContr C2) (IsContrPer RC) := by
  have hCv := semTyAt_valid hC
  refine semTyAt_sigma hC (fun {k} ψ {c1 c2} hc => ?_)
  have hAt : (FamPer.mk fun {_} ψ c t1 t2 =>
        (PiPer (RC.res ψ) ⟨fun {_} τ x u1 u2 =>
          (PathPPer ((RC.res ψ).res τ).dshift (c.dsubst τ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at ψ c1 =
      PiPer (RC.res ψ) ⟨fun {_} τ x u1 u2 =>
        (PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x).rel DSub.id u1 u2⟩ := by
    ext m τ f1 f2
    simp only [FamPer.at_rel, PiPer, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
  rw [hAt]
  have hsub : ∀ (C : Ty d 0) (c : Tm k 0),
      ((Ty.pi C.tshift (.pathP C.dshift.tshift.tshift (.var 1) (.var 0))).dsubst ψ).tsubst1 c =
      .pi (C.dsubst ψ) (.pathP (C.dsubst ψ).dshift.tshift c.tshift (.var 0)) := by
    intro C c
    simp only [Ty.dsubst, Tm.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst]
    congr 1
    · rw [← Ty.tsubst1, ty_tshift_dsubst_tsubst1]
    · congr 1
      rw [tsub_dshift_lift, Ty.tshift, Ty.dsubst_tren_comm, ← Ty.tshift,
        ← Ty.tshift_tsubst, ty_dshift_tshift_tsubst1]
  rw [hsub C1 c1, hsub C2 c2]
  refine semTyAt_pi (semTyAt_dsubst ψ hC) (fun {m} τ {x1 x2} hx => ?_)
  have hAtP : (FamPer.mk fun {_} τ x u1 u2 =>
        (PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x).rel DSub.id u1 u2).at τ x1 =
      PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x1 := by
    ext p ρ u1 u2
    simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
  rw [hAtP]
  have hsubP : ∀ (C : Ty k 0) (c : Tm k 0) (x : Tm m 0),
      ((Ty.pathP C.dshift.tshift c.tshift (.var 0)).dsubst τ).tsubst1 x =
      .pathP (C.dsubst τ).dshift (c.dsubst τ) x := by
    intro C c x
    simp only [Ty.dsubst, Tm.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst, TSub.single, Fin.cases_zero]
    rw [ty_dshift_tshift_tsubst1, ← Tm.tsubst1, tm_tshift_dsubst_tsubst1]
  rw [hsubP (C1.dsubst ψ) c1 x1, hsubP (C2.dsubst ψ) c2 x2]
  have hcτ : ((RC.res ψ).res τ).dshift.rel (DSub.single .zero) (c1.dsubst τ) (c2.dsubst τ) := by
    simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hCv.res τ hc
  have hxτ : ((RC.res ψ).res τ).dshift.rel (DSub.single .one) x1 x2 := by
    simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hx
  exact semTyAt_pathP (semTyAt_dsubst DSub.shift (semTyAt_dsubst τ (semTyAt_dsubst ψ hC))) hcτ hxτ

theorem semTyAt_isEquivTy {S : Sig} {l d : Nat} {T1 T2 B1 B2 : Ty d 0} {fn1 fn2 : Tm d 0}
    {RT RB : CubPer d}
    (hT : SemTyAt S l T1 T2 RT) (hB : SemTyAt S l B1 B2 RB)
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id fn1 fn2) :
    SemTyAt S l (isEquivTy T1 B1 fn1) (isEquivTy T2 B2 fn2) (IsEquivPer RT RB fn1) := by
  refine semTyAt_pi hB (fun {k} ψ {b1 b2} hb => ?_)
  have hAt : (FamPer.mk fun {_} ψ b t1 t2 =>
        (IsContrPer (HfiberPer (RT.res ψ) (RB.res ψ) (fn1.dsubst ψ) b)).rel DSub.id t1 t2).at ψ b1 =
      IsContrPer (HfiberPer (RT.res ψ) (RB.res ψ) (fn1.dsubst ψ) b1) := by
    ext m τ u1 u2
    rw [FamPer.at_rel, ← CubPer.res_rel_id, isContrPer_res, hfiberPer_res,
      CubPer.res_comp, CubPer.res_comp, Tm.dsubst_comp]
  rw [hAt]
  have hsub : ∀ (T B : Ty d 0) (fn : Tm d 0) (b : Tm k 0),
      ((isContr (hfiber T.tshift B.tshift fn.tshift (.var 0))).dsubst ψ).tsubst1 b =
      isContr (hfiber (T.dsubst ψ) (B.dsubst ψ) (fn.dsubst ψ) b) := by
    intro T B fn b
    simp only [isContr_dsubst, hfiber_dsubst, Tm.dsubst,
      Ty.tsubst1, isContr_tsubst, hfiber_tsubst, Tm.tsubst, TSub.single, Fin.cases_zero]
    rw [← Ty.tsubst1, ← Ty.tsubst1, ← Tm.tsubst1,
      ty_tshift_dsubst_tsubst1, ty_tshift_dsubst_tsubst1, tm_tshift_dsubst_tsubst1]
  rw [hsub T1 B1 fn1 b1, hsub T2 B2 fn2 b2]
  refine semTyAt_isContr (semTyAt_hfiber (semTyAt_dsubst ψ hT) (semTyAt_dsubst ψ hB) ?_ ?_)
  · intro m τ a1 a2 ha
    have h := hfn (DSub.comp τ ψ) a1 a2 (by
      simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
    simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h
  · simpa only [CubPer.res_rel, DSub.id_comp] using hb

theorem semTyAt_equivTy {S : Sig} {l d : Nat} {T1 T2 B1 B2 : Ty d 0} {RT RB : CubPer d}
    (hT : SemTyAt S l T1 T2 RT) (hB : SemTyAt S l B1 B2 RB) :
    SemTyAt S l (equivTy T1 B1) (equivTy T2 B2) (EquivPer RT RB) := by
  have hPi : SemTyAt S l (.pi T1 B1.tshift) (.pi T2 B2.tshift)
      (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩) := by
    refine semTyAt_pi hT (fun {k} ψ {a1 a2} _ => ?_)
    have hAt : (FamPer.mk fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2).at ψ a1 = RB.res ψ := by
      ext m τ u1 u2; rfl
    rw [hAt, ty_tshift_dsubst_tsubst1, ty_tshift_dsubst_tsubst1]
    exact semTyAt_dsubst ψ hB
  refine semTyAt_sigma hPi (fun {k} ψ {f1 f2} hf => ?_)
  have hAt : (FamPer.mk fun {_} ψ fn t1 t2 =>
        (IsEquivPer (RT.res ψ) (RB.res ψ) fn).rel DSub.id t1 t2).at ψ f1 =
      IsEquivPer (RT.res ψ) (RB.res ψ) f1 := by
    ext m τ u1 u2
    rw [FamPer.at_rel, ← CubPer.res_rel_id, isEquivPer_res, CubPer.res_comp, CubPer.res_comp]
  rw [hAt]
  have hsub : ∀ (T B : Ty d 0) (f : Tm k 0),
      ((isEquivTy T.tshift B.tshift (.var 0)).dsubst ψ).tsubst1 f =
      isEquivTy (T.dsubst ψ) (B.dsubst ψ) f := by
    intro T B f
    simp only [isEquivTy_dsubst, Tm.dsubst,
      Ty.tsubst1, isEquivTy_tsubst, Tm.tsubst, TSub.single, Fin.cases_zero]
    rw [← Ty.tsubst1, ← Ty.tsubst1, ty_tshift_dsubst_tsubst1, ty_tshift_dsubst_tsubst1]
  rw [hsub T1 B1 f1, hsub T2 B2 f2]
  refine semTyAt_isEquivTy (semTyAt_dsubst ψ hT) (semTyAt_dsubst ψ hB) ?_
  intro m τ a1 a2 ha
  have h := hf τ a1 a2 (by simpa only [CubPer.res_rel, DSub.comp_id] using ha)
  simpa only [CubPer.res_rel, DSub.comp_id] using h

end Feijoa.Model
