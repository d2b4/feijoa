import Feijoa.Model.Step

/-!
# Cartesian Cubical PER Model (`Feijoa.Model.CubicalPer`)

Constructs the Cartesian cubical partial equivalence relation (PER) semantics
over open-dimension, term-closed `F1` terms `Tm k 0`:
- `Ty.size` (invariant under `dsubst`, `tren`, `tsubst`) for clean termination of `TyRel`.
- `NatRel` and `TyRel S A t1 t2`: cubical PERs for all 8 `F1` type formers
  (`Empty`, `Unit`, `Bool`, `Nat`, `Sum`, Kripke `Π`, `Σ`, `PathP`).
- `TyEqRel` and `TyValid`: cube-monotone, weak-head-expansion-closed PER properties.
- Semantic judgments `CtxRel`, `CtxOk`, `TyOk`, `TyEqOk`, `TmEqOk`, `TermOk`
  plus closure under dimension substitution, context extension, context conversion,
  and substitution algebra helpers for `Interp.lean`.

All proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Type Size (Invariant Under `dsubst`, `tren`, `tsubst`) -/

def tySize {d n : Nat} : Ty d n → Nat
  | .empty | .unit | .bool | .nat => 1
  | .sum A B => tySize A + tySize B + 1
  | .pi A B => tySize A + tySize B + 1
  | .sigma A B => tySize A + tySize B + 1
  | .pathP A _ _ => tySize A + 1

@[simp] theorem tySize_dsubst {k d n : Nat} (σ : DSub k d) :
    (A : Ty d n) → tySize (A.dsubst σ) = tySize A
  | .empty | .unit | .bool | .nat => rfl
  | .sum A B => by simp only [Ty.dsubst, tySize, tySize_dsubst σ A, tySize_dsubst σ B]
  | .pi A B => by simp only [Ty.dsubst, tySize, tySize_dsubst σ A, tySize_dsubst σ B]
  | .sigma A B => by simp only [Ty.dsubst, tySize, tySize_dsubst σ A, tySize_dsubst σ B]
  | .pathP A _ _ => by simp only [Ty.dsubst, tySize, tySize_dsubst (DSub.lift σ) A]

@[simp] theorem tySize_tsubst {d m n : Nat} (γ : TSub d m n) :
    (A : Ty d n) → tySize (A.tsubst γ) = tySize A
  | .empty | .unit | .bool | .nat => rfl
  | .sum A B => by simp only [Ty.tsubst, tySize, tySize_tsubst γ A, tySize_tsubst γ B]
  | .pi A B => by simp only [Ty.tsubst, tySize, tySize_tsubst γ A, tySize_tsubst (TSub.lift γ) B]
  | .sigma A B => by simp only [Ty.tsubst, tySize, tySize_tsubst γ A, tySize_tsubst (TSub.lift γ) B]
  | .pathP A _ _ => by simp only [Ty.tsubst, tySize, tySize_tsubst (TSub.dshift γ) A]

/-! ## 2. Natural-Number PER (`NatRel`) and Type PER (`TyRel`) -/

inductive NatRel (S : Sig) (k : Nat) : Tm k 0 → Tm k 0 → Prop where
  | zero {t1 t2 : Tm k 0} : Steps S t1 .zero → Steps S t2 .zero → NatRel S k t1 t2
  | succ {t1 t2 u1 u2 : Tm k 0} :
      Steps S t1 (.succ u1) → Steps S t2 (.succ u2) →
      NatRel S k u1 u2 → NatRel S k t1 t2

theorem natRel_sym {S : Sig} {k : Nat} {t1 t2 : Tm k 0}
    (h : NatRel S k t1 t2) : NatRel S k t2 t1 := by
  induction h with
  | zero h1 h2 => exact .zero h2 h1
  | succ h1 h2 _ ih => exact .succ h2 h1 ih

theorem natRel_trans {S : Sig} {k : Nat} {t1 t2 t3 : Tm k 0}
    (h12 : NatRel S k t1 t2) (h23 : NatRel S k t2 t3) : NatRel S k t1 t3 := by
  induction h12 generalizing t3 with
  | zero h1 h2 =>
      cases h23 with
      | zero _ h3 => exact .zero h1 h3
      | succ h2' _ _ =>
          have h := steps_det_nf h2 h2' not_step_zero not_step_succ
          cases h
  | succ h1 h2 _ ih =>
      cases h23 with
      | zero h2' _ =>
          have h := steps_det_nf h2 h2' not_step_succ not_step_zero
          cases h
      | succ h2' h3 hsub =>
          have h := steps_det_nf h2 h2' not_step_succ not_step_succ
          cases h
          exact .succ h1 h3 (ih hsub)

theorem natRel_dsubst {S : Sig} {m k : Nat} (g : DSub m k) {t1 t2 : Tm k 0}
    (h : NatRel S k t1 t2) : NatRel S m (t1.dsubst g) (t2.dsubst g) := by
  induction h with
  | zero h1 h2 => exact .zero (steps_dsubst g h1) (steps_dsubst g h2)
  | succ h1 h2 _ ih => exact .succ (steps_dsubst g h1) (steps_dsubst g h2) ih

theorem natRel_exp {S : Sig} {k : Nat} {t1 t1' t2 t2' : Tm k 0}
    (hs1 : Steps S t1 t1') (hs2 : Steps S t2 t2') :
    NatRel S k t1 t2 ↔ NatRel S k t1' t2' := by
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

/-- Cubical PER interpretation of a term-closed type `A : Ty k 0` on `Tm k 0`. -/
def TyRel (S : Sig) : {k : Nat} → (A : Ty k 0) → Tm k 0 → Tm k 0 → Prop
  | _, .empty, _, _ => False
  | _, .unit, t1, t2 => Steps S t1 .tt ∧ Steps S t2 .tt
  | _, .bool, t1, t2 =>
      (Steps S t1 .true ∧ Steps S t2 .true) ∨ (Steps S t1 .false ∧ Steps S t2 .false)
  | k, .nat, t1, t2 => NatRel S k t1 t2
  | _, .sum A B, t1, t2 =>
      (∃ a1 a2, Steps S t1 (.inl a1) ∧ Steps S t2 (.inl a2) ∧ TyRel S A a1 a2) ∨
      (∃ b1 b2, Steps S t1 (.inr b1) ∧ Steps S t2 (.inr b2) ∧ TyRel S B b1 b2)
  | _, .pi A B, f1, f2 =>
      ∀ {m : Nat} (h : DSub m _) (a1 a2 : Tm m 0),
        TyRel S (A.dsubst h) a1 a2 →
        TyRel S ((B.dsubst h).tsubst1 a1) (.app (f1.dsubst h) a1) (.app (f2.dsubst h) a2)
  | _, .sigma A B, p1, p2 =>
      TyRel S A (.fst p1) (.fst p2) ∧
      TyRel S (B.tsubst1 (.fst p1)) (.snd p1) (.snd p2)
  | _, .pathP A a0 a1, p1, p2 =>
      TyRel S A (.papp p1.dshift (.var 0)) (.papp p2.dshift (.var 0)) ∧
      TyRel S (A.dsubst1 .zero) (.papp p1 .zero) a0 ∧
      TyRel S (A.dsubst1 .one) (.papp p1 .one) a1
termination_by _ A => tySize A
decreasing_by
  all_goals simp only [tySize, Ty.tsubst1, Ty.dsubst1, tySize_tsubst, tySize_dsubst]; omega

@[simp] theorem tyRel_empty {S : Sig} {k : Nat} (t1 t2 : Tm k 0) :
    TyRel S .empty t1 t2 ↔ False := by rw [TyRel]

@[simp] theorem tyRel_unit {S : Sig} {k : Nat} (t1 t2 : Tm k 0) :
    TyRel S .unit t1 t2 ↔ (Steps S t1 .tt ∧ Steps S t2 .tt) := by rw [TyRel]

@[simp] theorem tyRel_bool {S : Sig} {k : Nat} (t1 t2 : Tm k 0) :
    TyRel S .bool t1 t2 ↔
      ((Steps S t1 .true ∧ Steps S t2 .true) ∨ (Steps S t1 .false ∧ Steps S t2 .false)) := by
  rw [TyRel]

@[simp] theorem tyRel_nat {S : Sig} {k : Nat} (t1 t2 : Tm k 0) :
    TyRel S .nat t1 t2 ↔ NatRel S k t1 t2 := by rw [TyRel]

@[simp] theorem tyRel_sum {S : Sig} {k : Nat} (A B : Ty k 0) (t1 t2 : Tm k 0) :
    TyRel S (.sum A B) t1 t2 ↔
      ((∃ a1 a2, Steps S t1 (.inl a1) ∧ Steps S t2 (.inl a2) ∧ TyRel S A a1 a2) ∨
       (∃ b1 b2, Steps S t1 (.inr b1) ∧ Steps S t2 (.inr b2) ∧ TyRel S B b1 b2)) := by
  rw [TyRel]

@[simp] theorem tyRel_pi {S : Sig} {k : Nat} (A : Ty k 0) (B : Ty k 1) (f1 f2 : Tm k 0) :
    TyRel S (.pi A B) f1 f2 ↔
      (∀ {m : Nat} (h : DSub m k) (a1 a2 : Tm m 0),
        TyRel S (A.dsubst h) a1 a2 →
        TyRel S ((B.dsubst h).tsubst1 a1) (.app (f1.dsubst h) a1) (.app (f2.dsubst h) a2)) := by
  rw [TyRel]

@[simp] theorem tyRel_sigma {S : Sig} {k : Nat} (A : Ty k 0) (B : Ty k 1) (p1 p2 : Tm k 0) :
    TyRel S (.sigma A B) p1 p2 ↔
      (TyRel S A (.fst p1) (.fst p2) ∧ TyRel S (B.tsubst1 (.fst p1)) (.snd p1) (.snd p2)) := by
  rw [TyRel]

@[simp] theorem tyRel_pathP {S : Sig} {k : Nat} (A : Ty (k + 1) 0) (a0 a1 p1 p2 : Tm k 0) :
    TyRel S (.pathP A a0 a1) p1 p2 ↔
      (TyRel S A (.papp p1.dshift (.var 0)) (.papp p2.dshift (.var 0)) ∧
       TyRel S (A.dsubst1 .zero) (.papp p1 .zero) a0 ∧
       TyRel S (A.dsubst1 .one) (.papp p1 .one) a1) := by
  rw [TyRel]

/-! ## 3. Kripke Type Equality (`TyEqRel`) & Type PER Validity (`TyValid`) -/

/-- Kripke semantic equality of term-closed types across all future cube stages. -/
structure TyEqRel (S : Sig) {k : Nat} (A B : Ty k 0) : Prop where
  iff : ∀ {m : Nat} (h : DSub m k) (t1 t2 : Tm m 0),
    TyRel S (A.dsubst h) t1 t2 ↔ TyRel S (B.dsubst h) t1 t2

theorem TyEqRel.refl {S : Sig} {k : Nat} (A : Ty k 0) : TyEqRel S A A :=
  ⟨fun _ _ _ => Iff.rfl⟩

theorem TyEqRel.sym {S : Sig} {k : Nat} {A B : Ty k 0} (h : TyEqRel S A B) : TyEqRel S B A :=
  ⟨fun f t1 t2 => (h.iff f t1 t2).symm⟩

theorem TyEqRel.trans {S : Sig} {k : Nat} {A B C : Ty k 0}
    (h1 : TyEqRel S A B) (h2 : TyEqRel S B C) : TyEqRel S A C :=
  ⟨fun f t1 t2 => (h1.iff f t1 t2).trans (h2.iff f t1 t2)⟩

theorem TyEqRel.dsubst {S : Sig} {m k : Nat} (g : DSub m k) {A B : Ty k 0}
    (h : TyEqRel S A B) : TyEqRel S (A.dsubst g) (B.dsubst g) :=
  ⟨fun f t1 t2 => by
    rw [Ty.dsubst_comp, Ty.dsubst_comp]
    exact h.iff (DSub.comp f g) t1 t2⟩

theorem TyEqRel.iff0 {S : Sig} {k : Nat} {A B : Ty k 0}
    (h : TyEqRel S A B) (t1 t2 : Tm k 0) : TyRel S A t1 t2 ↔ TyRel S B t1 t2 := by
  have h0 := h.iff DSub.id t1 t2
  rw [Ty.dsubst_id, Ty.dsubst_id] at h0
  exact h0

/-- A term-closed type `A : Ty k 0` denotes a cube-monotone, weak-head-expansion-closed PER. -/
structure TyValid (S : Sig) {k : Nat} (A : Ty k 0) : Prop where
  sym : ∀ {m : Nat} (h : DSub m k) {t1 t2 : Tm m 0},
    TyRel S (A.dsubst h) t1 t2 → TyRel S (A.dsubst h) t2 t1
  trans : ∀ {m : Nat} (h : DSub m k) {t1 t2 t3 : Tm m 0},
    TyRel S (A.dsubst h) t1 t2 → TyRel S (A.dsubst h) t2 t3 → TyRel S (A.dsubst h) t1 t3
  act : ∀ {m p : Nat} (g : DSub p m) (h : DSub m k) {t1 t2 : Tm m 0},
    TyRel S (A.dsubst h) t1 t2 →
    TyRel S (A.dsubst (DSub.comp g h)) (t1.dsubst g) (t2.dsubst g)
  exp : ∀ {m : Nat} (h : DSub m k) {t1 t1' t2 t2' : Tm m 0},
    Steps S t1 t1' → Steps S t2 t2' →
    (TyRel S (A.dsubst h) t1 t2 ↔ TyRel S (A.dsubst h) t1' t2')

theorem TyValid.sym0 {S : Sig} {k : Nat} {A : Ty k 0} (hA : TyValid S A)
    {t1 t2 : Tm k 0} (h : TyRel S A t1 t2) : TyRel S A t2 t1 := by
  rw [← Ty.dsubst_id A] at h ⊢; exact hA.sym DSub.id h

theorem TyValid.trans0 {S : Sig} {k : Nat} {A : Ty k 0} (hA : TyValid S A)
    {t1 t2 t3 : Tm k 0} (h12 : TyRel S A t1 t2) (h23 : TyRel S A t2 t3) : TyRel S A t1 t3 := by
  rw [← Ty.dsubst_id A] at h12 h23 ⊢; exact hA.trans DSub.id h12 h23

theorem TyValid.refl_left0 {S : Sig} {k : Nat} {A : Ty k 0} (hA : TyValid S A)
    {t1 t2 : Tm k 0} (h : TyRel S A t1 t2) : TyRel S A t1 t1 :=
  hA.trans0 h (hA.sym0 h)

theorem TyValid.refl_right0 {S : Sig} {k : Nat} {A : Ty k 0} (hA : TyValid S A)
    {t1 t2 : Tm k 0} (h : TyRel S A t1 t2) : TyRel S A t2 t2 :=
  hA.trans0 (hA.sym0 h) h

theorem TyValid.act0 {S : Sig} {m k : Nat} {A : Ty k 0} (hA : TyValid S A)
    (g : DSub m k) {t1 t2 : Tm k 0} (h : TyRel S A t1 t2) :
    TyRel S (A.dsubst g) (t1.dsubst g) (t2.dsubst g) := by
  rw [← Ty.dsubst_id A] at h
  have h1 := hA.act g DSub.id h
  rw [DSub.comp_id] at h1
  exact h1

theorem TyValid.exp0 {S : Sig} {k : Nat} {A : Ty k 0} (hA : TyValid S A)
    {t1 t1' t2 t2' : Tm k 0} (hs1 : Steps S t1 t1') (hs2 : Steps S t2 t2') :
    TyRel S A t1 t2 ↔ TyRel S A t1' t2' := by
  have h := hA.exp DSub.id hs1 hs2
  rw [Ty.dsubst_id] at h
  exact h

theorem TyValid.dsubst {S : Sig} {m k : Nat} (g : DSub m k) {A : Ty k 0}
    (hA : TyValid S A) : TyValid S (A.dsubst g) where
  sym := by intro _ h _ _ h12; rw [Ty.dsubst_comp] at h12 ⊢; exact hA.sym (DSub.comp h g) h12
  trans := by intro _ h _ _ _ h12 h23; rw [Ty.dsubst_comp] at h12 h23 ⊢; exact hA.trans (DSub.comp h g) h12 h23
  act := by
    intro _ _ g' h _ _ h12
    rw [Ty.dsubst_comp] at h12 ⊢
    rw [← DSub.comp_assoc]
    exact hA.act g' (DSub.comp h g) h12
  exp := by intro _ h _ _ _ _ hs1 hs2; rw [Ty.dsubst_comp]; exact hA.exp (DSub.comp h g) hs1 hs2

theorem TyValid.of_eq {S : Sig} {k : Nat} {A B : Ty k 0}
    (hA : TyValid S A) (hEq : TyEqRel S A B) : TyValid S B where
  sym := by intro _ h _ _ h12; exact (hEq.iff h _ _).mp (hA.sym h ((hEq.iff h _ _).mpr h12))
  trans := by intro _ h _ _ _ h12 h23; exact (hEq.iff h _ _).mp (hA.trans h ((hEq.iff h _ _).mpr h12) ((hEq.iff h _ _).mpr h23))
  act := by intro _ _ g h _ _ h12; exact (hEq.iff (DSub.comp g h) _ _).mp (hA.act g h ((hEq.iff h _ _).mpr h12))
  exp := by intro _ h _ _ _ _ hs1 hs2; exact (hEq.iff h _ _).symm.trans ((hA.exp h hs1 hs2).trans (hEq.iff h _ _))

/-! ## 4. `TyValid` Constructors for All 8 `F1` Type Formers -/

theorem tyValid_empty {S : Sig} {k : Nat} : TyValid S (k := k) .empty where
  sym := by intro _ _ _ _ h; simp only [Ty.dsubst, tyRel_empty] at h
  trans := by intro _ _ _ _ _ h _; simp only [Ty.dsubst, tyRel_empty] at h
  act := by intro _ _ _ _ _ _ h; simp only [Ty.dsubst, tyRel_empty] at h
  exp := by intro _ _ _ _ _ _ _ _; simp only [Ty.dsubst, tyRel_empty]

theorem tyValid_unit {S : Sig} {k : Nat} : TyValid S (k := k) .unit where
  sym := by intro _ _ _ _ h; simp only [Ty.dsubst, tyRel_unit] at h ⊢; exact ⟨h.2, h.1⟩
  trans := by intro _ _ _ _ _ h12 h23; simp only [Ty.dsubst, tyRel_unit] at h12 h23 ⊢; exact ⟨h12.1, h23.2⟩
  act := by
    intro _ _ g _ _ _ h
    simp only [Ty.dsubst, tyRel_unit] at h ⊢
    exact ⟨steps_dsubst g h.1, steps_dsubst g h.2⟩
  exp := by
    intro _ _ _ _ _ _ hs1 hs2
    simp only [Ty.dsubst, tyRel_unit]
    exact and_congr (steps_expand_iff hs1 not_step_tt) (steps_expand_iff hs2 not_step_tt)

theorem tyValid_bool {S : Sig} {k : Nat} : TyValid S (k := k) .bool where
  sym := by
    intro _ _ _ _ h
    simp only [Ty.dsubst, tyRel_bool] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  trans := by
    intro _ _ _ _ _ h12 h23
    simp only [Ty.dsubst, tyRel_bool] at h12 h23 ⊢
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h23 with ⟨_, h3⟩ | ⟨h2', _⟩
      · exact Or.inl ⟨h1, h3⟩
      · cases steps_det_nf h2 h2' not_step_true not_step_false
    · rcases h23 with ⟨h2', _⟩ | ⟨_, h3⟩
      · cases steps_det_nf h2 h2' not_step_false not_step_true
      · exact Or.inr ⟨h1, h3⟩
  act := by
    intro _ _ g _ _ _ h
    simp only [Ty.dsubst, tyRel_bool] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨steps_dsubst g h1, steps_dsubst g h2⟩
    · exact Or.inr ⟨steps_dsubst g h1, steps_dsubst g h2⟩
  exp := by
    intro _ _ _ _ _ _ hs1 hs2
    simp only [Ty.dsubst, tyRel_bool]
    exact or_congr
      (and_congr (steps_expand_iff hs1 not_step_true) (steps_expand_iff hs2 not_step_true))
      (and_congr (steps_expand_iff hs1 not_step_false) (steps_expand_iff hs2 not_step_false))

theorem tyValid_nat {S : Sig} {k : Nat} : TyValid S (k := k) .nat where
  sym := by intro _ _ _ _ h; simp only [Ty.dsubst, tyRel_nat] at h ⊢; exact natRel_sym h
  trans := by intro _ _ _ _ _ h12 h23; simp only [Ty.dsubst, tyRel_nat] at h12 h23 ⊢; exact natRel_trans h12 h23
  act := by intro _ _ g _ _ _ h; simp only [Ty.dsubst, tyRel_nat] at h ⊢; exact natRel_dsubst g h
  exp := by intro _ _ _ _ _ _ hs1 hs2; simp only [Ty.dsubst, tyRel_nat]; exact natRel_exp hs1 hs2

theorem tyValid_sum {S : Sig} {k : Nat} {A B : Ty k 0}
    (hA : TyValid S A) (hB : TyValid S B) : TyValid S (.sum A B) where
  sym := by
    intro _ h _ _ h12
    simp only [Ty.dsubst, tyRel_sum] at h12 ⊢
    rcases h12 with ⟨a1, a2, hs1, hs2, ha⟩ | ⟨b1, b2, hs1, hs2, hb⟩
    · exact Or.inl ⟨a2, a1, hs2, hs1, hA.sym h ha⟩
    · exact Or.inr ⟨b2, b1, hs2, hs1, hB.sym h hb⟩
  trans := by
    intro _ h _ _ _ h12 h23
    simp only [Ty.dsubst, tyRel_sum] at h12 h23 ⊢
    rcases h12 with ⟨a1, a2, hs1, hs2, ha12⟩ | ⟨b1, b2, hs1, hs2, hb12⟩
    · rcases h23 with ⟨a2', a3, hs2', hs3, ha23⟩ | ⟨b2', _, hs2', _, _⟩
      · have heq := steps_det_nf hs2 hs2' not_step_inl not_step_inl
        cases heq
        exact Or.inl ⟨a1, a3, hs1, hs3, hA.trans h ha12 ha23⟩
      · cases steps_det_nf hs2 hs2' not_step_inl not_step_inr
    · rcases h23 with ⟨a2', _, hs2', _, _⟩ | ⟨b2', b3, hs2', hs3, hb23⟩
      · cases steps_det_nf hs2 hs2' not_step_inr not_step_inl
      · have heq := steps_det_nf hs2 hs2' not_step_inr not_step_inr
        cases heq
        exact Or.inr ⟨b1, b3, hs1, hs3, hB.trans h hb12 hb23⟩
  act := by
    intro _ _ g h _ _ h12
    simp only [Ty.dsubst, tyRel_sum] at h12 ⊢
    rcases h12 with ⟨a1, a2, hs1, hs2, ha⟩ | ⟨b1, b2, hs1, hs2, hb⟩
    · exact Or.inl ⟨a1.dsubst g, a2.dsubst g, steps_dsubst g hs1, steps_dsubst g hs2, hA.act g h ha⟩
    · exact Or.inr ⟨b1.dsubst g, b2.dsubst g, steps_dsubst g hs1, steps_dsubst g hs2, hB.act g h hb⟩
  exp := by
    intro _ h _ _ _ _ hs1 hs2
    simp only [Ty.dsubst, tyRel_sum]
    constructor
    · rintro (⟨a1, a2, h1, h2, ha⟩ | ⟨b1, b2, h1, h2, hb⟩)
      · exact Or.inl ⟨a1, a2, (steps_expand_iff hs1 not_step_inl).mp h1,
          (steps_expand_iff hs2 not_step_inl).mp h2, ha⟩
      · exact Or.inr ⟨b1, b2, (steps_expand_iff hs1 not_step_inr).mp h1,
          (steps_expand_iff hs2 not_step_inr).mp h2, hb⟩
    · rintro (⟨a1, a2, h1, h2, ha⟩ | ⟨b1, b2, h1, h2, hb⟩)
      · exact Or.inl ⟨a1, a2, hs1.trans h1, hs2.trans h2, ha⟩
      · exact Or.inr ⟨b1, b2, hs1.trans h1, hs2.trans h2, hb⟩

theorem tyValid_pi {S : Sig} {k : Nat} {A : Ty k 0} {B : Ty k 1}
    (hA : TyValid S A)
    (hB : ∀ {m : Nat} (h : DSub m k) {a1 a2 : Tm m 0},
      TyRel S (A.dsubst h) a1 a2 →
      TyValid S ((B.dsubst h).tsubst1 a1) ∧
      TyEqRel S ((B.dsubst h).tsubst1 a1) ((B.dsubst h).tsubst1 a2)) :
    TyValid S (.pi A B) where
  sym := by
    intro _ h _ _ h12
    simp only [Ty.dsubst, tyRel_pi] at h12 ⊢
    intro p g a1 a2 ha
    rw [Ty.dsubst_comp] at ha
    have ha' := hA.sym (DSub.comp g h) ha
    have h21 := h12 g a2 a1 (by rw [Ty.dsubst_comp]; exact ha')
    rw [Ty.dsubst_comp] at h21 ⊢
    have ⟨hBv, hBeq⟩ := hB (DSub.comp g h) ha
    exact hBv.sym0 ((hBeq.iff0 _ _).mpr h21)
  trans := by
    intro _ h _ _ _ h12 h23
    simp only [Ty.dsubst, tyRel_pi] at h12 h23 ⊢
    intro p g a1 a2 ha
    rw [Ty.dsubst_comp] at ha
    have ha22 := hA.trans (DSub.comp g h) (hA.sym (DSub.comp g h) ha) ha
    have hf12 := h12 g a1 a2 (by rw [Ty.dsubst_comp]; exact ha)
    have hf23 := h23 g a2 a2 (by rw [Ty.dsubst_comp]; exact ha22)
    rw [Ty.dsubst_comp] at hf12 hf23 ⊢
    have ⟨hBv, hBeq⟩ := hB (DSub.comp g h) ha
    exact hBv.trans0 hf12 ((hBeq.iff0 _ _).mpr hf23)
  act := by
    intro _ _ g h _ _ h12
    simp only [Ty.dsubst, tyRel_pi] at h12 ⊢
    intro q f a1 a2 ha
    rw [Ty.dsubst_comp, DSub.comp_assoc] at ha
    have hf := h12 (DSub.comp f g) a1 a2 (by rw [Ty.dsubst_comp]; exact ha)
    rw [Ty.dsubst_comp, DSub.comp_assoc, Tm.dsubst_comp, Tm.dsubst_comp]
    rw [Ty.dsubst_comp] at hf
    exact hf
  exp := by
    intro _ h _ _ _ _ hs1 hs2
    simp only [Ty.dsubst, tyRel_pi]
    constructor
    · intro h12 p g a1 a2 ha
      rw [Ty.dsubst_comp] at ha ⊢
      have ⟨hBv, _⟩ := hB (DSub.comp g h) ha
      have hf := h12 g a1 a2 (by rw [Ty.dsubst_comp]; exact ha)
      rw [Ty.dsubst_comp] at hf
      exact (hBv.exp0 (steps_app (steps_dsubst g hs1)) (steps_app (steps_dsubst g hs2))).mp hf
    · intro h12 p g a1 a2 ha
      rw [Ty.dsubst_comp] at ha ⊢
      have ⟨hBv, _⟩ := hB (DSub.comp g h) ha
      have hf := h12 g a1 a2 (by rw [Ty.dsubst_comp]; exact ha)
      rw [Ty.dsubst_comp] at hf
      exact (hBv.exp0 (steps_app (steps_dsubst g hs1)) (steps_app (steps_dsubst g hs2))).mpr hf

theorem tyValid_sigma {S : Sig} {k : Nat} {A : Ty k 0} {B : Ty k 1}
    (hA : TyValid S A)
    (hB : ∀ {m : Nat} (h : DSub m k) {a1 a2 : Tm m 0},
      TyRel S (A.dsubst h) a1 a2 →
      TyValid S ((B.dsubst h).tsubst1 a1) ∧
      TyEqRel S ((B.dsubst h).tsubst1 a1) ((B.dsubst h).tsubst1 a2)) :
    TyValid S (.sigma A B) where
  sym := by
    intro _ h _ _ h12
    simp only [Ty.dsubst, tyRel_sigma] at h12 ⊢
    have ⟨hBv, hBeq⟩ := hB h h12.1
    exact ⟨hA.sym h h12.1, (hBeq.iff0 _ _).mp (hBv.sym0 h12.2)⟩
  trans := by
    intro _ h _ _ _ h12 h23
    simp only [Ty.dsubst, tyRel_sigma] at h12 h23 ⊢
    have ⟨hBv, hBeq⟩ := hB h h12.1
    exact ⟨hA.trans h h12.1 h23.1, hBv.trans0 h12.2 ((hBeq.iff0 _ _).mpr h23.2)⟩
  act := by
    intro _ _ g h _ _ h12
    simp only [Ty.dsubst, tyRel_sigma] at h12 ⊢
    have ⟨hBv, _⟩ := hB h h12.1
    refine ⟨?_, ?_⟩
    · exact hA.act g h h12.1
    · have hsnd := hBv.act0 g h12.2
      rw [Ty.tsubst1_dsubst, Ty.dsubst_comp] at hsnd
      exact hsnd
  exp := by
    intro _ h _ _ _ _ hs1 hs2
    simp only [Ty.dsubst, tyRel_sigma]
    have hfst_iff := hA.exp h (steps_fst hs1) (steps_fst hs2)
    constructor
    · rintro ⟨hf, hs⟩
      have hf' := hfst_iff.mp hf
      have hf11 := hA.trans h hf (hA.sym h hf)
      have hf11' : TyRel S (A.dsubst h) (.fst _) (.fst _) :=
        (hA.exp h .refl (steps_fst hs1)).mp hf11
      have ⟨hBv, hBeq⟩ := hB h hf11'
      exact ⟨hf', (hBeq.iff0 _ _).mp ((hBv.exp0 (steps_snd hs1) (steps_snd hs2)).mp hs)⟩
    · rintro ⟨hf', hs'⟩
      have hf := hfst_iff.mpr hf'
      have hf11 := hA.trans h hf (hA.sym h hf)
      have hf11' : TyRel S (A.dsubst h) (.fst _) (.fst _) :=
        (hA.exp h .refl (steps_fst hs1)).mp hf11
      have ⟨hBv, hBeq⟩ := hB h hf11'
      exact ⟨hf, (hBv.exp0 (steps_snd hs1) (steps_snd hs2)).mpr ((hBeq.iff0 _ _).mpr hs')⟩

theorem tyValid_pathP {S : Sig} {k : Nat} {A : Ty (k + 1) 0} {a0 a1 : Tm k 0}
    (hA : TyValid S A) : TyValid S (.pathP A a0 a1) where
  sym := by
    intro _ h _ _ h12
    simp only [Ty.dsubst, tyRel_pathP] at h12 ⊢
    obtain ⟨hp, h0, h1⟩ := h12
    have h0eq : (A.dsubst (DSub.lift h)).dsubst1 .zero = A.dsubst (DSub.comp (DSub.single .zero) (DSub.lift h)) := by
      rw [Ty.dsubst1, Ty.dsubst_comp]
    have h1eq : (A.dsubst (DSub.lift h)).dsubst1 .one = A.dsubst (DSub.comp (DSub.single .one) (DSub.lift h)) := by
      rw [Ty.dsubst1, Ty.dsubst_comp]
    have hp0 := hA.act (DSub.single .zero) (DSub.lift h) hp
    simp only [Tm.dsubst, Tm.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero] at hp0
    have hp1 := hA.act (DSub.single .one) (DSub.lift h) hp
    simp only [Tm.dsubst, Tm.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero] at hp1
    refine ⟨hA.sym (DSub.lift h) hp, ?_, ?_⟩
    · rw [h0eq] at h0 ⊢
      exact hA.trans _ (hA.sym _ hp0) h0
    · rw [h1eq] at h1 ⊢
      exact hA.trans _ (hA.sym _ hp1) h1
  trans := by
    intro _ h _ _ _ h12 h23
    simp only [Ty.dsubst, tyRel_pathP] at h12 h23 ⊢
    exact ⟨hA.trans (DSub.lift h) h12.1 h23.1, h12.2.1, h12.2.2⟩
  act := by
    intro _ _ g h t1 _ h12
    simp only [Ty.dsubst, tyRel_pathP] at h12 ⊢
    obtain ⟨hp, h0, h1⟩ := h12
    refine ⟨?_, ?_, ?_⟩
    · have hpg := hA.act (DSub.lift g) (DSub.lift h) hp
      rw [DSub.lift_comp] at hpg
      simp only [Tm.dsubst, ← Tm.dshift_dsubst, Dim.subst, DSub.lift, Fin.cases_zero] at hpg
      exact hpg
    · have h0' : TyRel S (A.dsubst (DSub.comp (DSub.single .zero) (DSub.lift h)))
          (.papp t1 .zero) (a0.dsubst h) := by
        rw [← Ty.dsubst_comp, ← Ty.dsubst1]; exact h0
      have h0g := hA.act g (DSub.comp (DSub.single .zero) (DSub.lift h)) h0'
      rw [Tm.dsubst_comp] at h0g
      have hcomp : DSub.comp g (DSub.comp (DSub.single .zero) (DSub.lift h)) =
          DSub.comp (DSub.single .zero) (DSub.lift (DSub.comp g h)) := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        simp only [DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp,
          DSub.comp_assoc, DSub.single_shift, DSub.id_comp, Dim.subst_id]
      rw [hcomp, ← Ty.dsubst_comp, ← Ty.dsubst1] at h0g
      exact h0g
    · have h1' : TyRel S (A.dsubst (DSub.comp (DSub.single .one) (DSub.lift h)))
          (.papp t1 .one) (a1.dsubst h) := by
        rw [← Ty.dsubst_comp, ← Ty.dsubst1]; exact h1
      have h1g := hA.act g (DSub.comp (DSub.single .one) (DSub.lift h)) h1'
      rw [Tm.dsubst_comp] at h1g
      have hcomp : DSub.comp g (DSub.comp (DSub.single .one) (DSub.lift h)) =
          DSub.comp (DSub.single .one) (DSub.lift (DSub.comp g h)) := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        simp only [DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp,
          DSub.comp_assoc, DSub.single_shift, DSub.id_comp, Dim.subst_id]
      rw [hcomp, ← Ty.dsubst_comp, ← Ty.dsubst1] at h1g
      exact h1g
  exp := by
    intro _ h _ _ _ _ hs1 hs2
    simp only [Ty.dsubst, tyRel_pathP]
    have h0eq : (A.dsubst (DSub.lift h)).dsubst1 .zero = A.dsubst (DSub.comp (DSub.single .zero) (DSub.lift h)) := by
      rw [Ty.dsubst1, Ty.dsubst_comp]
    have h1eq : (A.dsubst (DSub.lift h)).dsubst1 .one = A.dsubst (DSub.comp (DSub.single .one) (DSub.lift h)) := by
      rw [Ty.dsubst1, Ty.dsubst_comp]
    refine and_congr (hA.exp (DSub.lift h) (steps_papp (steps_dsubst DSub.shift hs1))
      (steps_papp (steps_dsubst DSub.shift hs2))) (and_congr ?_ ?_)
    · rw [h0eq]; exact hA.exp _ (steps_papp hs1) .refl
    · rw [h1eq]; exact hA.exp _ (steps_papp hs1) .refl

/-! ## 5. Substitution Algebra Helpers for Closing Substitutions (`TSub k 0 n`) -/

/-- Extend a substitution `σ : TSub d m n` with one term `u : Tm d m` at index `0`. -/
abbrev TSub.snoc {d m n : Nat} (σ : TSub d m n) (u : Tm d m) : TSub d m (n + 1) :=
  Fin.cases u σ

theorem TSub.dsubst_snoc {k d m n : Nat} (g : DSub k d) (σ : TSub d m n) (u : Tm d m) :
    TSub.dsubst g (TSub.snoc σ u) = TSub.snoc (TSub.dsubst g σ) (u.dsubst g) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.dshift_snoc {d m n : Nat} (σ : TSub d m n) (u : Tm d m) :
    TSub.dshift (TSub.snoc σ u) = TSub.snoc (TSub.dshift σ) u.dshift :=
  TSub.dsubst_snoc DSub.shift σ u

theorem TSub.comp_single_snoc {d m n : Nat} (σ : TSub d m n) (u : Tm d n) :
    TSub.comp σ (TSub.single u) = TSub.snoc σ (u.tsubst σ) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.comp_pair2_snoc {d m n : Nat} (σ : TSub d m n) (u1 u0 : Tm d n) :
    TSub.comp σ (TSub.pair2 u1 u0) = TSub.snoc (TSub.snoc σ (u1.tsubst σ)) (u0.tsubst σ) := by
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun _ => rfl) y

theorem TSub.comp_snoc_lift {d p m n : Nat} (σ : TSub d p n) (a : Tm d p) (γ : TSub d n m) :
    TSub.comp (TSub.snoc σ a) (TSub.lift γ) = TSub.snoc (TSub.comp σ γ) a := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
  rfl

theorem TSub.comp_snoc_single {d m n : Nat} (σ : TSub d m n) (a : Tm d m) :
    TSub.comp (TSub.snoc σ a) (TSub.single (.var 0)) = TSub.snoc (TSub.snoc σ a) a := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem Ty.tsubst_lift_tsubst1 {d k n : Nat} (B : Ty d (n + 1)) (ρ : DSub k d)
    (σ : TSub k 0 n) (a : Tm k 0) :
    ((B.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 a = (B.dsubst ρ).tsubst (TSub.snoc σ a) := by
  rw [Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
  have h : (fun y : Fin 0 => TSub.single a (TRen.shift y)) = TSub.id := by
    funext y; exact Fin.elim0 y
  rw [h, Tm.tsubst_id]

theorem Tm.tsubst_lift_tsubst1 {d k n : Nat} (t : Tm d (n + 1)) (ρ : DSub k d)
    (σ : TSub k 0 n) (a : Tm k 0) :
    ((t.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 a = (t.dsubst ρ).tsubst (TSub.snoc σ a) := by
  rw [Tm.tsubst1, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
  have h : (fun y : Fin 0 => TSub.single a (TRen.shift y)) = TSub.id := by
    funext y; exact Fin.elim0 y
  rw [h, Tm.tsubst_id]

theorem Tm.tsubst_lift2_tsubst2 {d k n : Nat} (s : Tm d (n + 2)) (ρ : DSub k d)
    (σ : TSub k 0 n) (u1 u0 : Tm k 0) :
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

theorem Ty.tsubst1_eval {d k n : Nat} (B : Ty d (n + 1)) (u : Tm d n) (ρ : DSub k d)
    (σ : TSub k 0 n) :
    ((B.tsubst1 u).dsubst ρ).tsubst σ =
      (B.dsubst ρ).tsubst (TSub.snoc σ ((u.dsubst ρ).tsubst σ)) := by
  rw [Ty.tsubst1, Ty.tsubst_dsubst_comm, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.comp, TSub.dsubst, TSub.single, Fin.cases_zero]

theorem Tm.tsubst1_eval {d k n : Nat} (t : Tm d (n + 1)) (u : Tm d n) (ρ : DSub k d)
    (σ : TSub k 0 n) :
    ((t.tsubst1 u).dsubst ρ).tsubst σ =
      (t.dsubst ρ).tsubst (TSub.snoc σ ((u.dsubst ρ).tsubst σ)) := by
  rw [Tm.tsubst1, Tm.tsubst_dsubst_comm, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.comp, TSub.dsubst, TSub.single, Fin.cases_zero]

theorem Ty.natStep_eval {d k n : Nat} (C : Ty d (n + 1)) (ρ : DSub k d)
    (σ : TSub k 0 n) (u ih : Tm k 0) :
    ((C.tsubst TSub.natStep).dsubst ρ).tsubst (TSub.snoc (TSub.snoc σ u) ih) =
      (C.dsubst ρ).tsubst (TSub.snoc σ (.succ u)) := by
  rw [Ty.natStep_dsubst, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun _ => rfl) x

theorem Ty.inlSub_eval {d k n : Nat} (C : Ty d (n + 1)) (ρ : DSub k d)
    (σ : TSub k 0 n) (a : Tm k 0) :
    ((C.tsubst TSub.inlSub).dsubst ρ).tsubst (TSub.snoc σ a) =
      (C.dsubst ρ).tsubst (TSub.snoc σ (.inl a)) := by
  rw [Ty.inlSub_dsubst, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun _ => rfl) x

theorem Ty.inrSub_eval {d k n : Nat} (C : Ty d (n + 1)) (ρ : DSub k d)
    (σ : TSub k 0 n) (b : Tm k 0) :
    ((C.tsubst TSub.inrSub).dsubst ρ).tsubst (TSub.snoc σ b) =
      (C.dsubst ρ).tsubst (TSub.snoc σ (.inr b)) := by
  rw [Ty.inrSub_dsubst, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun _ => rfl) x

theorem Ty.dsubst1_eval {d k n : Nat} (A : Ty (d + 1) n) (r : Dim d) (ρ : DSub k d)
    (σ : TSub k 0 n) :
    ((A.dsubst1 r).dsubst ρ).tsubst σ =
      ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst1 (r.subst ρ) := by
  rw [Ty.dsubst1_dsubst, Ty.dsubst1_tsubst]

theorem Tm.dsubst1_eval {d k n : Nat} (t : Tm (d + 1) n) (r : Dim d) (ρ : DSub k d)
    (σ : TSub k 0 n) :
    ((t.dsubst1 r).dsubst ρ).tsubst σ =
      ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst1 (r.subst ρ) := by
  rw [Tm.dsubst1_dsubst, Tm.dsubst1_tsubst]

/-! ## 6. Semantic Contexts & Semantic Judgments (`CtxRel`, `CtxOk`, `TyOk`, `TyEqOk`, `TmEqOk`) -/

/-- Related term-closing substitutions `σ1, σ2 : TSub k 0 n` for `Γ : Ctx d n` at cube `ρ`. -/
def CtxRel (S : Sig) : {d n k : Nat} → Ctx d n → DSub k d → TSub k 0 n → TSub k 0 n → Prop
  | _, 0, _, .nil, _, _, _ => True
  | _, _ + 1, _, .snoc Γ A, ρ, σ1, σ2 =>
      CtxRel S Γ ρ (fun j => σ1 j.succ) (fun j => σ2 j.succ) ∧
      TyRel S ((A.dsubst ρ).tsubst (fun j => σ1 j.succ)) (σ1 0) (σ2 0)

theorem ctxRel_dsubst_iff {S : Sig} {d1 d k : Nat} (τ : DSub d1 d) :
    ∀ {n : Nat} (Γ : Ctx d n) (ρ : DSub k d1) (σ1 σ2 : TSub k 0 n),
      CtxRel S (Γ.dsubst τ) ρ σ1 σ2 ↔ CtxRel S Γ (DSub.comp ρ τ) σ1 σ2
  | 0, .nil, _, _, _ => Iff.rfl
  | _ + 1, .snoc Γ A, ρ, σ1, σ2 => by
      simp only [Ctx.dsubst, CtxRel, Ty.dsubst_comp]
      exact and_congr (ctxRel_dsubst_iff τ Γ ρ _ _) Iff.rfl

/-- Cube-monotone PER properties of a context `Γ`. -/
structure CtxOk (S : Sig) {d n : Nat} (Γ : Ctx d n) : Prop where
  sym : ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
    CtxRel S Γ ρ σ1 σ2 → CtxRel S Γ ρ σ2 σ1
  trans : ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 σ3 : TSub k 0 n},
    CtxRel S Γ ρ σ1 σ2 → CtxRel S Γ ρ σ2 σ3 → CtxRel S Γ ρ σ1 σ3
  act : ∀ {m k : Nat} (g : DSub m k) {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
    CtxRel S Γ ρ σ1 σ2 → CtxRel S Γ (DSub.comp g ρ) (TSub.dsubst g σ1) (TSub.dsubst g σ2)
  lookup : ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
    CtxRel S Γ ρ σ1 σ2 → ∀ x : Fin n,
      TyRel S (((Γ.lookup x).dsubst ρ).tsubst σ1) (σ1 x) (σ2 x)

theorem CtxOk.refl_left {S : Sig} {d n k : Nat} {Γ : Ctx d n} (hΓ : CtxOk S Γ)
    {ρ : DSub k d} {σ1 σ2 : TSub k 0 n} (h : CtxRel S Γ ρ σ1 σ2) : CtxRel S Γ ρ σ1 σ1 :=
  hΓ.trans h (hΓ.sym h)

theorem CtxOk.refl_right {S : Sig} {d n k : Nat} {Γ : Ctx d n} (hΓ : CtxOk S Γ)
    {ρ : DSub k d} {σ1 σ2 : TSub k 0 n} (h : CtxRel S Γ ρ σ1 σ2) : CtxRel S Γ ρ σ2 σ2 :=
  hΓ.trans (hΓ.sym h) h

/-- Semantic well-formedness of a type `A` in `Γ`. -/
def TyOk (S : Sig) {d n : Nat} (Γ : Ctx d n) (A : Ty d n) : Prop :=
  ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
    CtxRel S Γ ρ σ1 σ2 →
    TyValid S ((A.dsubst ρ).tsubst σ1) ∧
    TyEqRel S ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2)

/-- Semantic type equality `A ≡ B` in `Γ`. -/
def TyEqOk (S : Sig) {d n : Nat} (Γ : Ctx d n) (A B : Ty d n) : Prop :=
  ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
    CtxRel S Γ ρ σ1 σ2 →
    TyEqRel S ((A.dsubst ρ).tsubst σ1) ((B.dsubst ρ).tsubst σ2)

/-- Semantic term equality `t ≡ u : A` in `Γ`. -/
def TmEqOk (S : Sig) {d n : Nat} (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : Prop :=
  ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
    CtxRel S Γ ρ σ1 σ2 →
    TyRel S ((A.dsubst ρ).tsubst σ1) ((t.dsubst ρ).tsubst σ1) ((u.dsubst ρ).tsubst σ2)

/-- Semantic typing `t : A` in `Γ` is reflexive semantic term equality `t ≡ t : A`. -/
abbrev TermOk (S : Sig) {d n : Nat} (Γ : Ctx d n) (t : Tm d n) (A : Ty d n) : Prop :=
  TmEqOk S Γ t t A

/-! ## 7. Context, Type, and Term Semantic Closure Lemmas -/

theorem ctxOk_nil {S : Sig} {d : Nat} : CtxOk S (d := d) .nil where
  sym := by intro _ _ _ _ _; trivial
  trans := by intro _ _ _ _ _ _ _; trivial
  act := by intro _ _ _ _ _ _ _; trivial
  lookup := by intro _ _ _ _ _ x; exact Fin.elim0 x

theorem ctxOk_snoc {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n}
    (hΓ : CtxOk S Γ) (hA : TyOk S Γ A) : CtxOk S (.snoc Γ A) where
  sym := by
    intro _ _ _ _ h
    obtain ⟨h1, h2⟩ := h
    have ⟨hAv, hAeq⟩ := hA h1
    exact ⟨hΓ.sym h1, (hAeq.iff0 _ _).mp (hAv.sym0 h2)⟩
  trans := by
    intro _ _ _ _ _ h12 h23
    obtain ⟨h1, ha12⟩ := h12
    obtain ⟨h2, ha23⟩ := h23
    have ⟨hAv, hAeq⟩ := hA h1
    exact ⟨hΓ.trans h1 h2, hAv.trans0 ha12 ((hAeq.iff0 _ _).mpr ha23)⟩
  act := by
    intro _ _ g _ _ _ h
    obtain ⟨h1, h2⟩ := h
    have ⟨hAv, _⟩ := hA h1
    refine ⟨hΓ.act g h1, ?_⟩
    have h2' := hAv.act0 g h2
    rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at h2'
    exact h2'
  lookup := by
    intro _ ρ σ1 σ2 h x
    obtain ⟨h1, h2⟩ := h
    refine Fin.cases ?_ (fun j => ?_) x
    · change TyRel S ((A.tshift.dsubst ρ).tsubst σ1) (σ1 0) (σ2 0)
      simp only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
      exact h2
    · change TyRel S (((Γ.lookup j).tshift.dsubst ρ).tsubst σ1) (σ1 j.succ) (σ2 j.succ)
      simp only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
      exact hΓ.lookup h1 j

theorem ctxOk_dsubst {S : Sig} {d1 d n : Nat} (τ : DSub d1 d) {Γ : Ctx d n}
    (hΓ : CtxOk S Γ) : CtxOk S (Γ.dsubst τ) where
  sym := by intro _ _ _ _ h; exact (ctxRel_dsubst_iff τ Γ _ _ _).mpr (hΓ.sym ((ctxRel_dsubst_iff τ Γ _ _ _).mp h))
  trans := by
    intro _ _ _ _ _ h12 h23
    exact (ctxRel_dsubst_iff τ Γ _ _ _).mpr
      (hΓ.trans ((ctxRel_dsubst_iff τ Γ _ _ _).mp h12) ((ctxRel_dsubst_iff τ Γ _ _ _).mp h23))
  act := by
    intro _ _ g _ _ _ h
    rw [ctxRel_dsubst_iff, ← DSub.comp_assoc]
    exact hΓ.act g ((ctxRel_dsubst_iff τ Γ _ _ _).mp h)
  lookup := by
    intro _ _ _ _ h x
    rw [Ctx.lookup_dsubst, Ty.dsubst_comp]
    exact hΓ.lookup ((ctxRel_dsubst_iff τ Γ _ _ _).mp h) x

theorem ctxRel_dshift_lift {S : Sig} {d n k : Nat} {Γ : Ctx d n} (hΓ : CtxOk S Γ)
    {ρ : DSub k d} {σ1 σ2 : TSub k 0 n} (h : CtxRel S Γ ρ σ1 σ2) :
    CtxRel S Γ.dshift (DSub.lift ρ) (TSub.dshift σ1) (TSub.dshift σ2) := by
  rw [ctxRel_dsubst_iff, DSub.shift_lift]
  exact hΓ.act DSub.shift h

theorem ctxRel_dshift_ext {S : Sig} {d n k : Nat} {Γ : Ctx d n}
    {ρ : DSub k d} {σ1 σ2 : TSub k 0 n} (r : Dim k) (h : CtxRel S Γ ρ σ1 σ2) :
    CtxRel S Γ.dshift (DSub.comp (DSub.single r) (DSub.lift ρ)) σ1 σ2 := by
  rw [ctxRel_dsubst_iff, ← DSub.comp_assoc, DSub.shift_lift, DSub.comp_assoc,
    DSub.single_shift, DSub.id_comp]
  exact h

theorem ctxRel_snoc_eq {S : Sig} {d n k : Nat} {Γ : Ctx d n} {A A' : Ty d n}
    (hΓ : CtxOk S Γ) (hAA' : TyEqOk S Γ A A')
    {ρ : DSub k d} {σ1 σ2 : TSub k 0 (n + 1)} :
    CtxRel S (.snoc Γ A) ρ σ1 σ2 ↔ CtxRel S (.snoc Γ A') ρ σ1 σ2 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, ((hAA' (hΓ.refl_left h1)).iff0 _ _).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, ((hAA' (hΓ.refl_left h1)).iff0 _ _).mpr h2⟩

theorem tyOk_ctxConv {S : Sig} {d n : Nat} {Γ : Ctx d n} {A A' : Ty d n} {B : Ty d (n + 1)}
    (hΓ : CtxOk S Γ) (hAA' : TyEqOk S Γ A A') (hB : TyOk S (.snoc Γ A) B) :
    TyOk S (.snoc Γ A') B :=
  fun h => hB ((ctxRel_snoc_eq hΓ hAA').mpr h)

theorem tmEqOk_ctxConv {S : Sig} {d n : Nat} {Γ : Ctx d n} {A A' : Ty d n}
    {t u : Tm d (n + 1)} {B : Ty d (n + 1)}
    (hΓ : CtxOk S Γ) (hAA' : TyEqOk S Γ A A') (ht : TmEqOk S (.snoc Γ A) t u B) :
    TmEqOk S (.snoc Γ A') t u B :=
  fun h => ht ((ctxRel_snoc_eq hΓ hAA').mpr h)

theorem tyOk_dsubst {S : Sig} {d1 d n : Nat} (τ : DSub d1 d) {Γ : Ctx d n} {A : Ty d n}
    (hA : TyOk S Γ A) : TyOk S (Γ.dsubst τ) (A.dsubst τ) := by
  intro k ρ σ1 σ2 h
  rw [Ty.dsubst_comp]
  exact hA ((ctxRel_dsubst_iff τ Γ ρ σ1 σ2).mp h)

theorem tyOk_dsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty (d + 1) n}
    (hA : TyOk S Γ.dshift A) (r : Dim d) : TyOk S Γ (A.dsubst1 r) := by
  have h : TyOk S (Γ.dshift.dsubst (DSub.single r)) (A.dsubst1 r) := tyOk_dsubst (DSub.single r) hA
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  exact fun {k} {ρ} {σ1} {σ2} hrel => h hrel

theorem tyOk_tsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n}
    {B : Ty d (n + 1)} {u : Tm d n}
    (hB : TyOk S (.snoc Γ A) B) (hu : TermOk S Γ u A) :
    TyOk S Γ (B.tsubst1 u) := by
  intro k ρ σ1 σ2 h
  rw [Ty.tsubst1_eval, Ty.tsubst1_eval]
  exact hB ⟨h, hu h⟩

theorem tyOk_tshift {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n}
    (hB : TyOk S Γ B) : TyOk S (.snoc Γ A) B.tshift := by
  intro k ρ σ1 σ2 h
  simp only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
  exact hB h.1

theorem tyOk_closedShift {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty 0 0}
    (hA : TyOk S .nil A) : TyOk S Γ (A.closedShift (d := d) (n := n)) := by
  intro k ρ σ1 σ2 _
  rw [Ty.closedShift_dsubst, Ty.closedShift_tsubst, Ty.closedShift_tsubst]
  have h := hA (k := k) (ρ := DSub.closed) (σ1 := Fin.elim0) (σ2 := Fin.elim0) trivial
  have hcl : A.closedShift (d := k) (n := 0) = (A.dsubst DSub.closed).tsubst Fin.elim0 := by
    rw [Ty.closedShift, ← Ty.tsubst_ofRen]
    congr 1; funext x; exact Fin.elim0 x
  rw [hcl]
  exact h

theorem tyOk_lookup {S : Sig} {d : Nat} :
    ∀ {n : Nat} {Γ : Ctx d n}, (∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
      CtxRel S Γ ρ σ1 σ2 → ∀ x : Fin n,
        TyValid S (((Γ.lookup x).dsubst ρ).tsubst σ1) ∧
        TyEqRel S (((Γ.lookup x).dsubst ρ).tsubst σ1) (((Γ.lookup x).dsubst ρ).tsubst σ2)) →
      ∀ x : Fin n, TyOk S Γ (Γ.lookup x)
  | _, _, h, x => fun hrel => h hrel x

theorem tyOk_natStep {S : Sig} {d n : Nat} {Γ : Ctx d n} {C : Ty d (n + 1)}
    (hC : TyOk S (.snoc Γ .nat) C) : TyOk S (.snoc (.snoc Γ .nat) C) (C.tsubst TSub.natStep) := by
  intro k ρ σ1 σ2 h
  obtain ⟨⟨hΓ, hn⟩, _⟩ := h
  have h1 : ((C.tsubst TSub.natStep).dsubst ρ).tsubst σ1 =
      (C.dsubst ρ).tsubst (TSub.snoc (fun j => σ1 j.succ.succ) (.succ (σ1 1))) := by
    rw [Ty.natStep_dsubst, Ty.tsubst_comp]
    congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  have h2 : ((C.tsubst TSub.natStep).dsubst ρ).tsubst σ2 =
      (C.dsubst ρ).tsubst (TSub.snoc (fun j => σ2 j.succ.succ) (.succ (σ2 1))) := by
    rw [Ty.natStep_dsubst, Ty.tsubst_comp]
    congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  rw [h1, h2]
  exact hC ⟨hΓ, (tyRel_nat _ _).mpr (.succ .refl .refl ((tyRel_nat _ _).mp hn))⟩

theorem tyOk_inlSub {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} {C : Ty d (n + 1)}
    (hC : TyOk S (.snoc Γ (.sum A B)) C) : TyOk S (.snoc Γ A) (C.tsubst TSub.inlSub) := by
  intro k ρ σ1 σ2 ⟨hΓ, ha⟩
  have h1 : ((C.tsubst TSub.inlSub).dsubst ρ).tsubst σ1 =
      (C.dsubst ρ).tsubst (TSub.snoc (fun j => σ1 j.succ) (.inl (σ1 0))) := by
    rw [Ty.inlSub_dsubst, Ty.tsubst_comp]
    congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  have h2 : ((C.tsubst TSub.inlSub).dsubst ρ).tsubst σ2 =
      (C.dsubst ρ).tsubst (TSub.snoc (fun j => σ2 j.succ) (.inl (σ2 0))) := by
    rw [Ty.inlSub_dsubst, Ty.tsubst_comp]
    congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  rw [h1, h2]
  exact hC ⟨hΓ, (tyRel_sum _ _ _ _).mpr (Or.inl ⟨σ1 0, σ2 0, .refl, .refl, ha⟩)⟩

theorem tyOk_inrSub {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} {C : Ty d (n + 1)}
    (hC : TyOk S (.snoc Γ (.sum A B)) C) : TyOk S (.snoc Γ B) (C.tsubst TSub.inrSub) := by
  intro k ρ σ1 σ2 ⟨hΓ, hb⟩
  have h1 : ((C.tsubst TSub.inrSub).dsubst ρ).tsubst σ1 =
      (C.dsubst ρ).tsubst (TSub.snoc (fun j => σ1 j.succ) (.inr (σ1 0))) := by
    rw [Ty.inrSub_dsubst, Ty.tsubst_comp]
    congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  have h2 : ((C.tsubst TSub.inrSub).dsubst ρ).tsubst σ2 =
      (C.dsubst ρ).tsubst (TSub.snoc (fun j => σ2 j.succ) (.inr (σ2 0))) := by
    rw [Ty.inrSub_dsubst, Ty.tsubst_comp]
    congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  rw [h1, h2]
  exact hC ⟨hΓ, (tyRel_sum _ _ _ _).mpr (Or.inr ⟨σ1 0, σ2 0, .refl, .refl, hb⟩)⟩

theorem tyEqOk_refl {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n}
    (hA : TyOk S Γ A) : TyEqOk S Γ A A :=
  fun h => (hA h).2

theorem tyEqOk_sym {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n}
    (hΓ : CtxOk S Γ) (h : TyEqOk S Γ A B) : TyEqOk S Γ B A :=
  fun hrel => (h (hΓ.sym hrel)).sym

theorem tyEqOk_trans {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B C : Ty d n}
    (hΓ : CtxOk S Γ) (h1 : TyEqOk S Γ A B) (h2 : TyEqOk S Γ B C) : TyEqOk S Γ A C :=
  fun hrel => (h1 (hΓ.refl_left hrel)).trans (h2 hrel)

theorem tmEqOk_sym {S : Sig} {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (hΓ : CtxOk S Γ) (hA : TyOk S Γ A) (h : TmEqOk S Γ t u A) : TmEqOk S Γ u t A := by
  intro k ρ σ1 σ2 hrel
  have ⟨hAv, hAeq⟩ := hA hrel
  exact hAv.sym0 ((hAeq.iff0 _ _).mpr (h (hΓ.sym hrel)))

theorem tmEqOk_trans {S : Sig} {d n : Nat} {Γ : Ctx d n} {t u w : Tm d n} {A : Ty d n}
    (hΓ : CtxOk S Γ) (hA : TyOk S Γ A)
    (h1 : TmEqOk S Γ t u A) (h2 : TmEqOk S Γ u w A) : TmEqOk S Γ t w A := by
  intro k ρ σ1 σ2 hrel
  have ⟨hAv, _⟩ := hA hrel
  exact hAv.trans0 (h1 (hΓ.refl_left hrel)) (h2 hrel)

theorem tmEqOk_conv {S : Sig} {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A B : Ty d n}
    (hΓ : CtxOk S Γ) (ht : TmEqOk S Γ t u A) (hAB : TyEqOk S Γ A B) : TmEqOk S Γ t u B := by
  intro k ρ σ1 σ2 hrel
  exact ((hAB (hΓ.refl_left hrel)).iff0 _ _).mp (ht hrel)

theorem tmEqOk_refl_left {S : Sig} {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (hΓ : CtxOk S Γ) (hA : TyOk S Γ A) (h : TmEqOk S Γ t u A) : TermOk S Γ t A :=
  tmEqOk_trans hΓ hA h (tmEqOk_sym hΓ hA h)

theorem tmEqOk_refl_right {S : Sig} {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (hΓ : CtxOk S Γ) (hA : TyOk S Γ A) (h : TmEqOk S Γ t u A) : TermOk S Γ u A :=
  tmEqOk_trans hΓ hA (tmEqOk_sym hΓ hA h) h

theorem tmEqOk_dsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {t u : Tm (d + 1) n}
    {A : Ty (d + 1) n} (h : TmEqOk S Γ.dshift t u A) (r : Dim d) :
    TmEqOk S Γ (t.dsubst1 r) (u.dsubst1 r) (A.dsubst1 r) := by
  intro k ρ σ1 σ2 hrel
  have h1 := h (ctxRel_dshift_ext (r.subst ρ) hrel)
  simp only [Ty.dsubst1, Tm.dsubst1, Ty.dsubst_comp, Tm.dsubst_comp, DSub.single_lift] at h1 ⊢
  exact h1

theorem tmEqOk_dsubst {S : Sig} {d1 d n : Nat} (τ : DSub d1 d) {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (h : TmEqOk S Γ t u A) :
    TmEqOk S (Γ.dsubst τ) (t.dsubst τ) (u.dsubst τ) (A.dsubst τ) := by
  intro k ρ σ1 σ2 hrel
  rw [Ty.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp]
  exact h ((ctxRel_dsubst_iff τ Γ ρ σ1 σ2).mp hrel)

/-! ## 8. Structural Type Well-Formedness (`TyStructOk`) & Parallel Substitution (`SubOk`) -/

/-- Structural semantic well-formedness of a type `A` in `Γ`, supporting direct
    projection of sub-types (e.g. `A, B` from `.pi A B`, `.sigma A B`, `.pathP A a0 a1`). -/
def TyStructOk (S : Sig) : {d n : Nat} → Ctx d n → Ty d n → Prop
  | _, _, _, .empty => True
  | _, _, _, .unit => True
  | _, _, _, .bool => True
  | _, _, _, .nat => True
  | _, _, Γ, .sum A B => TyStructOk S Γ A ∧ TyStructOk S Γ B
  | _, _, Γ, .pi A B => TyStructOk S Γ A ∧ TyStructOk S (.snoc Γ A) B
  | _, _, Γ, .sigma A B => TyStructOk S Γ A ∧ TyStructOk S (.snoc Γ A) B
  | _, _, Γ, .pathP A a0 a1 =>
      TyStructOk S Γ.dshift A ∧
      TermOk S Γ a0 (A.dsubst1 .zero) ∧
      TermOk S Γ a1 (A.dsubst1 .one)

/-- Semantic parallel substitution `γ : Δ → Γ`. -/
def SubOk (S : Sig) {d m n : Nat} (Δ : Ctx d m) (Γ : Ctx d n) (γ : TSub d m n) : Prop :=
  ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 m},
    CtxRel S Δ ρ σ1 σ2 →
    CtxRel S Γ ρ (TSub.comp σ1 (TSub.dsubst ρ γ)) (TSub.comp σ2 (TSub.dsubst ρ γ))

/-- Pointwise equivalence of two contexts `Γ, Γ'` of the same shape. -/
def CtxEqRel (S : Sig) {d n : Nat} (Γ Γ' : Ctx d n) : Prop :=
  ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
    CtxRel S Γ ρ σ1 σ2 ↔ CtxRel S Γ' ρ σ1 σ2

theorem ctxEqRel_snoc {S : Sig} {d n : Nat} {Γ Γ' : Ctx d n} {A A' : Ty d n}
    (hΓ : CtxOk S Γ) (hEq : CtxEqRel S Γ Γ') (hAA' : TyEqOk S Γ A A') :
    CtxEqRel S (.snoc Γ A) (.snoc Γ' A') := by
  intro k ρ σ1 σ2
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hEq).mp h1, ((hAA' (hΓ.refl_left h1)).iff0 _ _).mp h2⟩
  · rintro ⟨h1, h2⟩
    have h1' := hEq.mpr h1
    exact ⟨h1', ((hAA' (hΓ.refl_left h1')).iff0 _ _).mpr h2⟩

theorem ctxEqRel_dsubst {S : Sig} {d1 d n : Nat} (τ : DSub d1 d) {Γ Γ' : Ctx d n}
    (hEq : CtxEqRel S Γ Γ') : CtxEqRel S (Γ.dsubst τ) (Γ'.dsubst τ) := by
  intro k ρ σ1 σ2
  rw [ctxRel_dsubst_iff, ctxRel_dsubst_iff]
  exact hEq

theorem tmEqOk_ctxEq {S : Sig} {d n : Nat} {Γ Γ' : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (hEq : CtxEqRel S Γ Γ') (h : TmEqOk S Γ t u A) : TmEqOk S Γ' t u A :=
  fun hrel => h (hEq.mpr hrel)

theorem tyOk_ctxEq {S : Sig} {d n : Nat} {Γ Γ' : Ctx d n} {A : Ty d n}
    (hEq : CtxEqRel S Γ Γ') (h : TyOk S Γ A) : TyOk S Γ' A :=
  fun hrel => h (hEq.mpr hrel)

theorem tyStructOk_sound {S : Sig} :
    ∀ {d n : Nat} {Γ : Ctx d n} {A : Ty d n}, CtxOk S Γ → TyStructOk S Γ A → TyOk S Γ A := by
  intro d n Γ A hΓ h
  match A with
  | .empty => intro k ρ σ1 σ2 _; exact ⟨tyValid_empty, TyEqRel.refl _⟩
  | .unit => intro k ρ σ1 σ2 _; exact ⟨tyValid_unit, TyEqRel.refl _⟩
  | .bool => intro k ρ σ1 σ2 _; exact ⟨tyValid_bool, TyEqRel.refl _⟩
  | .nat => intro k ρ σ1 σ2 _; exact ⟨tyValid_nat, TyEqRel.refl _⟩
  | .sum A B =>
      let ⟨hA, hB⟩ := h
      have hAOk : TyOk S Γ A := tyStructOk_sound hΓ hA
      have hBOk : TyOk S Γ B := tyStructOk_sound hΓ hB
      intro k ρ σ1 σ2 hrel
      have ⟨hAv, hAeq⟩ := hAOk hrel
      have ⟨hBv, hBeq⟩ := hBOk hrel
      refine ⟨tyValid_sum hAv hBv, ⟨fun g t1 t2 => ?_⟩⟩
      simp only [Ty.dsubst, Ty.tsubst, tyRel_sum]
      exact or_congr
        (exists_congr fun a1 => exists_congr fun a2 =>
          and_congr Iff.rfl (and_congr Iff.rfl (hAeq.iff g a1 a2)))
        (exists_congr fun b1 => exists_congr fun b2 =>
          and_congr Iff.rfl (and_congr Iff.rfl (hBeq.iff g b1 b2)))
  | .pi A B =>
      let ⟨hA, hB⟩ := h
      have hAOk : TyOk S Γ A := tyStructOk_sound hΓ hA
      have hBOk : TyOk S (.snoc Γ A) B := tyStructOk_sound (ctxOk_snoc hΓ hAOk) hB
      intro k ρ σ1 σ2 hrel
      have ⟨hAv, hAeq⟩ := hAOk hrel
      have hBfam : ∀ {m : Nat} (g : DSub m k) {a1 a2 : Tm m 0},
          TyRel S (((A.dsubst ρ).tsubst σ1).dsubst g) a1 a2 →
          TyValid S ((((B.dsubst ρ).tsubst (TSub.lift σ1)).dsubst g).tsubst1 a1) ∧
          TyEqRel S ((((B.dsubst ρ).tsubst (TSub.lift σ1)).dsubst g).tsubst1 a1)
                    ((((B.dsubst ρ).tsubst (TSub.lift σ1)).dsubst g).tsubst1 a2) := by
        intro m g a1 a2 ha
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at ha
        have hΓg := hΓ.act g (hΓ.refl_left hrel)
        have hres := hBOk (k := m) (ρ := DSub.comp g ρ)
          (σ1 := TSub.snoc (TSub.dsubst g σ1) a1) (σ2 := TSub.snoc (TSub.dsubst g σ1) a2)
          ⟨hΓg, ha⟩
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift, Ty.tsubst_lift_tsubst1,
            Ty.tsubst_lift_tsubst1]
        exact hres
      refine ⟨tyValid_pi hAv hBfam, ⟨fun g f1 f2 => ?_⟩⟩
      simp only [Ty.dsubst, Ty.tsubst, tyRel_pi]
      constructor
      · intro hf p q a1 a2 ha
        rw [Ty.dsubst_comp] at ha
        have ha1 : TyRel S (((A.dsubst ρ).tsubst σ1).dsubst (DSub.comp q g)) a1 a2 :=
          (hAeq.iff (DSub.comp q g) a1 a2).mpr ha
        have hfa := hf q a1 a2 (by rw [Ty.dsubst_comp]; exact ha1)
        rw [Ty.dsubst_comp, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift,
            Ty.tsubst_lift_tsubst1] at hfa ⊢
        have ha11 : TyRel S ((A.dsubst (DSub.comp (DSub.comp q g) ρ)).tsubst
            (TSub.dsubst (DSub.comp q g) σ1)) a1 a1 := by
          rw [← Ty.dsubst_comp, ← Ty.tsubst_dsubst_comm]
          exact (hAv.dsubst (DSub.comp q g)).refl_left0 ha1
        have ⟨_, hBeq⟩ := hBOk (k := p) (ρ := DSub.comp (DSub.comp q g) ρ)
          (σ1 := TSub.snoc (TSub.dsubst (DSub.comp q g) σ1) a1)
          (σ2 := TSub.snoc (TSub.dsubst (DSub.comp q g) σ2) a1)
          ⟨hΓ.act (DSub.comp q g) hrel, ha11⟩
        exact (hBeq.iff0 _ _).mp hfa
      · intro hf p q a1 a2 ha
        rw [Ty.dsubst_comp] at ha
        have ha2 : TyRel S (((A.dsubst ρ).tsubst σ2).dsubst (DSub.comp q g)) a1 a2 :=
          (hAeq.iff (DSub.comp q g) a1 a2).mp ha
        have hfa := hf q a1 a2 (by rw [Ty.dsubst_comp]; exact ha2)
        rw [Ty.dsubst_comp, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift,
            Ty.tsubst_lift_tsubst1] at hfa ⊢
        have ha11 : TyRel S ((A.dsubst (DSub.comp (DSub.comp q g) ρ)).tsubst
            (TSub.dsubst (DSub.comp q g) σ1)) a1 a1 := by
          rw [← Ty.dsubst_comp, ← Ty.tsubst_dsubst_comm]
          exact (hAv.dsubst (DSub.comp q g)).refl_left0 ha
        have ⟨_, hBeq⟩ := hBOk (k := p) (ρ := DSub.comp (DSub.comp q g) ρ)
          (σ1 := TSub.snoc (TSub.dsubst (DSub.comp q g) σ1) a1)
          (σ2 := TSub.snoc (TSub.dsubst (DSub.comp q g) σ2) a1)
          ⟨hΓ.act (DSub.comp q g) hrel, ha11⟩
        exact (hBeq.iff0 _ _).mpr hfa
  | .sigma A B =>
      let ⟨hA, hB⟩ := h
      have hAOk : TyOk S Γ A := tyStructOk_sound hΓ hA
      have hBOk : TyOk S (.snoc Γ A) B := tyStructOk_sound (ctxOk_snoc hΓ hAOk) hB
      intro k ρ σ1 σ2 hrel
      have ⟨hAv, hAeq⟩ := hAOk hrel
      have hBfam : ∀ {m : Nat} (g : DSub m k) {a1 a2 : Tm m 0},
          TyRel S (((A.dsubst ρ).tsubst σ1).dsubst g) a1 a2 →
          TyValid S ((((B.dsubst ρ).tsubst (TSub.lift σ1)).dsubst g).tsubst1 a1) ∧
          TyEqRel S ((((B.dsubst ρ).tsubst (TSub.lift σ1)).dsubst g).tsubst1 a1)
                    ((((B.dsubst ρ).tsubst (TSub.lift σ1)).dsubst g).tsubst1 a2) := by
        intro m g a1 a2 ha
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at ha
        have hres := hBOk (k := m) (ρ := DSub.comp g ρ)
          (σ1 := TSub.snoc (TSub.dsubst g σ1) a1) (σ2 := TSub.snoc (TSub.dsubst g σ1) a2)
          ⟨hΓ.act g (hΓ.refl_left hrel), ha⟩
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift, Ty.tsubst_lift_tsubst1,
            Ty.tsubst_lift_tsubst1]
        exact hres
      refine ⟨tyValid_sigma hAv hBfam, ⟨fun g p1 p2 => ?_⟩⟩
      simp only [Ty.dsubst, Ty.tsubst, tyRel_sigma]
      have hΓg := hΓ.act g hrel
      constructor
      · rintro ⟨hf, hs⟩
        refine ⟨(hAeq.iff g (.fst p1) (.fst p2)).mp hf, ?_⟩
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift, Ty.tsubst_lift_tsubst1] at hs ⊢
        have hf11 : TyRel S ((A.dsubst (DSub.comp g ρ)).tsubst (TSub.dsubst g σ1)) (.fst p1) (.fst p1) := by
          rw [← Ty.dsubst_comp, ← Ty.tsubst_dsubst_comm]
          exact (hAv.dsubst g).refl_left0 hf
        have ⟨_, hBeq⟩ := hBOk (k := _) (ρ := DSub.comp g ρ)
          (σ1 := TSub.snoc (TSub.dsubst g σ1) (.fst p1))
          (σ2 := TSub.snoc (TSub.dsubst g σ2) (.fst p1))
          ⟨hΓg, hf11⟩
        exact (hBeq.iff0 _ _).mp hs
      · rintro ⟨hf', hs'⟩
        have hf := (hAeq.iff g (.fst p1) (.fst p2)).mpr hf'
        refine ⟨hf, ?_⟩
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift, Ty.tsubst_lift_tsubst1] at hs' ⊢
        have hf11 : TyRel S ((A.dsubst (DSub.comp g ρ)).tsubst (TSub.dsubst g σ1)) (.fst p1) (.fst p1) := by
          rw [← Ty.dsubst_comp, ← Ty.tsubst_dsubst_comm]
          exact (hAv.dsubst g).refl_left0 hf
        have ⟨_, hBeq⟩ := hBOk (k := _) (ρ := DSub.comp g ρ)
          (σ1 := TSub.snoc (TSub.dsubst g σ1) (.fst p1))
          (σ2 := TSub.snoc (TSub.dsubst g σ2) (.fst p1))
          ⟨hΓg, hf11⟩
        exact (hBeq.iff0 _ _).mpr hs'
  | .pathP A a0 a1 =>
      let ⟨hA, ha0, ha1⟩ := h
      have hAOk : TyOk S Γ.dshift A := tyStructOk_sound (ctxOk_dsubst DSub.shift hΓ) hA
      intro k ρ σ1 σ2 hrel
      have ⟨hAv, hAeq⟩ := hAOk (ctxRel_dshift_lift hΓ hrel)
      have ha0_rel := ha0 hrel
      have ha1_rel := ha1 hrel
      rw [Ty.dsubst1_eval] at ha0_rel ha1_rel
      refine ⟨tyValid_pathP hAv, ⟨fun g p1 p2 => ?_⟩⟩
      simp only [Ty.dsubst, Ty.tsubst, tyRel_pathP]
      have h0eq : ∀ (T : Ty (k + 1) 0), (T.dsubst (DSub.lift g)).dsubst1 .zero =
          (T.dsubst1 .zero).dsubst g := fun T => (Ty.dsubst1_dsubst g T .zero).symm
      have h1eq : ∀ (T : Ty (k + 1) 0), (T.dsubst (DSub.lift g)).dsubst1 .one =
          (T.dsubst1 .one).dsubst g := fun T => (Ty.dsubst1_dsubst g T .one).symm
      have ha0g := (hAv.dsubst (DSub.single .zero)).act0 g ha0_rel
      have ha1g := (hAv.dsubst (DSub.single .one)).act0 g ha1_rel
      refine and_congr (hAeq.iff (DSub.lift g) _ _) (and_congr ?_ ?_)
      · rw [h0eq, h0eq]
        have h0iff : ∀ t1 t2, TyRel S ((((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)).dsubst1 .zero).dsubst g) t1 t2 ↔
            TyRel S ((((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst1 .zero).dsubst g) t1 t2 := by
          intro t1 t2
          rw [Ty.dsubst1, Ty.dsubst1, Ty.dsubst_comp, Ty.dsubst_comp]
          exact hAeq.iff (DSub.comp g (DSub.single .zero)) t1 t2
        constructor
        · intro h0
          have ht := (hAv.dsubst (DSub.single .zero)).trans g h0 ha0g
          exact (h0iff _ _).mp ht
        · intro h0
          have h0' := (h0iff _ _).mpr h0
          exact (hAv.dsubst (DSub.single .zero)).trans g h0'
            ((hAv.dsubst (DSub.single .zero)).sym g ha0g)
      · rw [h1eq, h1eq]
        have h1iff : ∀ t1 t2, TyRel S ((((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)).dsubst1 .one).dsubst g) t1 t2 ↔
            TyRel S ((((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst1 .one).dsubst g) t1 t2 := by
          intro t1 t2
          rw [Ty.dsubst1, Ty.dsubst1, Ty.dsubst_comp, Ty.dsubst_comp]
          exact hAeq.iff (DSub.comp g (DSub.single .one)) t1 t2
        constructor
        · intro h1
          have ht := (hAv.dsubst (DSub.single .one)).trans g h1 ha1g
          exact (h1iff _ _).mp ht
        · intro h1
          have h1' := (h1iff _ _).mpr h1
          exact (hAv.dsubst (DSub.single .one)).trans g h1'
            ((hAv.dsubst (DSub.single .one)).sym g ha1g)

theorem tyStructOk_ctxEq {S : Sig} :
    ∀ {d n : Nat} {Γ Γ' : Ctx d n} {A : Ty d n},
      CtxOk S Γ → CtxEqRel S Γ Γ' → TyStructOk S Γ A → TyStructOk S Γ' A := by
  intro d n Γ Γ' A hΓ hEq h
  match A with
  | .empty | .unit | .bool | .nat => trivial
  | .sum _ _ =>
      let ⟨hA, hB⟩ := h
      exact ⟨tyStructOk_ctxEq hΓ hEq hA, tyStructOk_ctxEq hΓ hEq hB⟩
  | .pi A _ =>
      let ⟨hA, hB⟩ := h
      have hAOk : TyOk S Γ A := tyStructOk_sound hΓ hA
      exact ⟨tyStructOk_ctxEq hΓ hEq hA,
        tyStructOk_ctxEq (ctxOk_snoc hΓ hAOk) (ctxEqRel_snoc hΓ hEq (tyEqOk_refl hAOk)) hB⟩
  | .sigma A _ =>
      let ⟨hA, hB⟩ := h
      have hAOk : TyOk S Γ A := tyStructOk_sound hΓ hA
      exact ⟨tyStructOk_ctxEq hΓ hEq hA,
        tyStructOk_ctxEq (ctxOk_snoc hΓ hAOk) (ctxEqRel_snoc hΓ hEq (tyEqOk_refl hAOk)) hB⟩
  | .pathP _ _ _ =>
      let ⟨hA, ha0, ha1⟩ := h
      exact ⟨tyStructOk_ctxEq (ctxOk_dsubst DSub.shift hΓ) (ctxEqRel_dsubst DSub.shift hEq) hA,
        tmEqOk_ctxEq hEq ha0, tmEqOk_ctxEq hEq ha1⟩

theorem tyStructOk_dsubst {S : Sig} :
    ∀ {d1 d n : Nat} (τ : DSub d1 d) {Γ : Ctx d n} {A : Ty d n},
      TyStructOk S Γ A → TyStructOk S (Γ.dsubst τ) (A.dsubst τ)
  | _, _, _, _, _, .empty, _ | _, _, _, _, _, .unit, _
  | _, _, _, _, _, .bool, _ | _, _, _, _, _, .nat, _ => trivial
  | _, _, _, τ, _, .sum _ _, h =>
      let ⟨hA, hB⟩ := h; ⟨tyStructOk_dsubst τ hA, tyStructOk_dsubst τ hB⟩
  | _, _, _, τ, _, .pi _ _, h =>
      let ⟨hA, hB⟩ := h; ⟨tyStructOk_dsubst τ hA, tyStructOk_dsubst τ hB⟩
  | _, _, _, τ, _, .sigma _ _, h =>
      let ⟨hA, hB⟩ := h; ⟨tyStructOk_dsubst τ hA, tyStructOk_dsubst τ hB⟩
  | _, _, _, τ, Γ, .pathP A a0 a1, h => by
      let ⟨hA, ha0, ha1⟩ := h
      have hctx : (Γ.dsubst τ).dshift = Γ.dshift.dsubst (DSub.lift τ) := by
        simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
      have ha0' : TermOk S (Γ.dsubst τ) (a0.dsubst τ) ((A.dsubst1 .zero).dsubst τ) :=
        tmEqOk_dsubst τ ha0
      have ha1' : TermOk S (Γ.dsubst τ) (a1.dsubst τ) ((A.dsubst1 .one).dsubst τ) :=
        tmEqOk_dsubst τ ha1
      rw [Ty.dsubst1_dsubst] at ha0' ha1'
      exact ⟨hctx ▸ tyStructOk_dsubst (DSub.lift τ) hA, ha0', ha1'⟩

theorem tyStructOk_dsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty (d + 1) n}
    (hA : TyStructOk S Γ.dshift A) (r : Dim d) : TyStructOk S Γ (A.dsubst1 r) := by
  have h := tyStructOk_dsubst (DSub.single r) hA
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  exact h

theorem subOk_single {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {u : Tm d n}
    (hu : TermOk S Γ u A) : SubOk S Γ (.snoc Γ A) (TSub.single u) := by
  intro k ρ σ1 σ2 hrel
  have hc : ∀ σ : TSub k 0 n, TSub.comp σ (TSub.dsubst ρ (TSub.single u)) =
      TSub.snoc σ ((u.dsubst ρ).tsubst σ) := by
    intro σ; funext x; refine Fin.cases ?_ (fun _ => rfl) x
    simp only [TSub.comp, TSub.dsubst, TSub.single, Fin.cases_zero]
  rw [hc, hc]
  exact ⟨hrel, hu hrel⟩

theorem subOk_lift {S : Sig} {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n}
    {A : Ty d n} {γ : TSub d m n} (hSub : SubOk S Δ Γ γ) :
    SubOk S (.snoc Δ (A.tsubst γ)) (.snoc Γ A) (TSub.lift γ) := by
  intro k ρ σ1 σ2 ⟨h1, h2⟩
  have hsub1 := hSub h1
  have htl : ∀ σ : TSub k 0 (m + 1),
      (fun j : Fin n => TSub.comp σ (TSub.dsubst ρ (TSub.lift γ)) j.succ) =
      TSub.comp (fun j => σ j.succ) (TSub.dsubst ρ γ) := by
    intro σ; funext j
    simp only [TSub.comp, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm,
      Tm.tsubst_tren, TRen.shift]
  have hhd : ∀ σ : TSub k 0 (m + 1), TSub.comp σ (TSub.dsubst ρ (TSub.lift γ)) 0 = σ 0 :=
    fun _ => rfl
  refine ⟨?_, ?_⟩
  · rw [htl, htl]; exact hsub1
  · rw [htl, hhd, hhd]
    rw [Ty.tsubst_dsubst_comm, Ty.tsubst_comp] at h2
    exact h2

theorem subOk_dshift {S : Sig} {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n}
    {γ : TSub d m n} (hSub : SubOk S Δ Γ γ) :
    SubOk S Δ.dshift Γ.dshift (TSub.dshift γ) := by
  intro k ρ σ1 σ2 hrel
  rw [ctxRel_dsubst_iff] at hrel ⊢
  have hcomp : TSub.dsubst ρ (TSub.dshift γ) = TSub.dsubst (DSub.comp ρ DSub.shift) γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp]
  rw [hcomp]
  exact hSub hrel

theorem tmEqOk_tsubst {S : Sig} {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n}
    {γ : TSub d m n} {t u : Tm d n} {A : Ty d n}
    (hSub : SubOk S Δ Γ γ) (h : TmEqOk S Γ t u A) :
    TmEqOk S Δ (t.tsubst γ) (u.tsubst γ) (A.tsubst γ) := by
  intro k ρ σ1 σ2 hrel
  rw [Ty.tsubst_dsubst_comm, Ty.tsubst_comp, Tm.tsubst_dsubst_comm, Tm.tsubst_comp,
      Tm.tsubst_dsubst_comm, Tm.tsubst_comp]
  exact h (hSub hrel)

theorem tyStructOk_tsubst {S : Sig} :
    ∀ {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n} {γ : TSub d m n} {A : Ty d n},
      SubOk S Δ Γ γ → TyStructOk S Γ A → TyStructOk S Δ (A.tsubst γ)
  | _, _, _, _, _, _, .empty, _, _ | _, _, _, _, _, _, .unit, _, _
  | _, _, _, _, _, _, .bool, _, _ | _, _, _, _, _, _, .nat, _, _ => trivial
  | _, _, _, _, _, _, .sum _ _, hSub, h =>
      let ⟨hA, hB⟩ := h; ⟨tyStructOk_tsubst hSub hA, tyStructOk_tsubst hSub hB⟩
  | _, _, _, _, _, _, .pi _ _, hSub, h =>
      let ⟨hA, hB⟩ := h; ⟨tyStructOk_tsubst hSub hA, tyStructOk_tsubst (subOk_lift hSub) hB⟩
  | _, _, _, _, _, _, .sigma _ _, hSub, h =>
      let ⟨hA, hB⟩ := h; ⟨tyStructOk_tsubst hSub hA, tyStructOk_tsubst (subOk_lift hSub) hB⟩
  | _, _, _, _, _, _, .pathP A a0 a1, hSub, h => by
      let ⟨hA, ha0, ha1⟩ := h
      have ha0' : TermOk S _ (a0.tsubst _) ((A.dsubst1 .zero).tsubst _) := tmEqOk_tsubst hSub ha0
      have ha1' : TermOk S _ (a1.tsubst _) ((A.dsubst1 .one).tsubst _) := tmEqOk_tsubst hSub ha1
      rw [Ty.dsubst1_tsubst] at ha0' ha1'
      exact ⟨tyStructOk_tsubst (subOk_dshift hSub) hA, ha0', ha1'⟩

theorem tyStructOk_tsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n}
    {B : Ty d (n + 1)} {u : Tm d n}
    (hB : TyStructOk S (.snoc Γ A) B) (hu : TermOk S Γ u A) :
    TyStructOk S Γ (B.tsubst1 u) :=
  tyStructOk_tsubst (subOk_single hu) hB

theorem tyStructOk_tshift {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n}
    (hB : TyStructOk S Γ B) : TyStructOk S (.snoc Γ A) B.tshift := by
  have hSub : SubOk S (.snoc Γ A) Γ (TSub.ofRen TRen.shift) := by
    intro k ρ σ1 σ2 ⟨h1, _⟩
    have hc : ∀ σ : TSub k 0 (n + 1),
        TSub.comp σ (TSub.dsubst ρ (TSub.ofRen TRen.shift)) = (fun j => σ j.succ) :=
      fun _ => rfl
    rw [hc, hc]; exact h1
  have h := tyStructOk_tsubst hSub hB
  rw [Ty.tsubst_ofRen] at h
  exact h

theorem tyStructOk_closedShift {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty 0 0}
    (hA : TyStructOk S .nil A) : TyStructOk S Γ (A.closedShift (d := d) (n := n)) := by
  have h1 : TyStructOk S (Ctx.nil (d := d)) (A.dsubst DSub.closed) := tyStructOk_dsubst DSub.closed hA
  have hSub : SubOk S Γ (Ctx.nil (d := d)) (TSub.ofRen TRen.closed) := fun _ => trivial
  have h2 := tyStructOk_tsubst hSub h1
  rw [Ty.tsubst_ofRen] at h2
  exact h2

end Feijoa.Model
