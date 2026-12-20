module

public import Feijoa.Syntax.Dim

@[expose] public section

/-!
# Cartesian Cofibration Syntax & Substitution Algebra (`Feijoa.Syntax.Cof`)

Well-scoped Cartesian cofibrations `Cof d` (`=, ∨, ∧, ∀`, with `⊥ := 0 = 1`,
`⊤ := 0 = 0`), face contexts `FaceCtx d := List (Cof d)`, dimension lowering
helpers (`Dim.isVar0`, `Dim.down0`), and their substitution laws (ADR-08).

All definitions and proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Syntax

/-! ## 1. Additional Dimension Helpers (`dsubst1`, `isVar0`, `down0`) -/

/-- Substitute `r` for the innermost bound dimension `0` in a dimension expression. -/
abbrev Dim.dsubst1 {d : Nat} (s : Dim (d + 1)) (r : Dim d) : Dim d :=
  s.subst (DSub.single r)

theorem Dim.dsubst1_dshift {d : Nat} (r s : Dim d) : s.dshift.dsubst1 r = s :=
  Dim.subst_single_dshift r s

theorem Dim.dshift_inj {d : Nat} {r s : Dim d} (h : r.dshift = s.dshift) : r = s := by
  have h1 := congrArg (fun u => u.dsubst1 .zero) h
  simpa [Dim.dsubst1_dshift] using h1

/-- Check whether `r : Dim (d + 1)` is the innermost bound dimension `var 0`. -/
def Dim.isVar0 {d : Nat} : Dim (d + 1) → Bool
  | .var i => Fin.cases true (fun _ => false) i
  | _ => false

/-- Lower a dimension `Dim (d + 1)` that does not equal `var 0` down to `Dim d`. -/
def Dim.down0 {d : Nat} : Dim (d + 1) → Option (Dim d)
  | .zero => some .zero
  | .one => some .one
  | .var i => Fin.cases none (fun j => some (.var j)) i

theorem Dim.isVar0_eq_true {d : Nat} {r : Dim (d + 1)} (h : r.isVar0 = true) : r = .var 0 := by
  cases r with
  | zero => simp [Dim.isVar0] at h
  | one => simp [Dim.isVar0] at h
  | var i =>
      refine Fin.cases (fun _ => rfl) (fun j hj => ?_) i h
      simp [Dim.isVar0] at hj

theorem Dim.down0_of_not_var0 {d : Nat} {r : Dim (d + 1)} (h : r.isVar0 = false) :
    ∃ r' : Dim d, r.down0 = some r' ∧ r'.dshift = r := by
  cases r with
  | zero => exact ⟨.zero, rfl, rfl⟩
  | one => exact ⟨.one, rfl, rfl⟩
  | var i =>
      refine Fin.cases (fun h0 => ?_) (fun j _ => ⟨.var j, rfl, rfl⟩) i h
      simp [Dim.isVar0] at h0

theorem Dim.dshift_down0 {d : Nat} {r : Dim (d + 1)} {r' : Dim d} (h : r.down0 = some r') :
    r'.dshift = r := by
  cases r with
  | zero => simp [Dim.down0] at h; subst h; rfl
  | one => simp [Dim.down0] at h; subst h; rfl
  | var i =>
      refine Fin.cases (fun h0 => ?_) (fun j hj => ?_) i h
      · simp [Dim.down0] at h0
      · simp [Dim.down0] at hj; subst hj; rfl

theorem Dim.lift_subst_neq0 {k d : Nat} (σ : DSub k d) {r : Dim (d + 1)} (h : r.isVar0 = false) :
    r.subst (DSub.lift σ) ≠ .var 0 := by
  obtain ⟨r', _, rfl⟩ := Dim.down0_of_not_var0 h
  rw [Dim.dshift_subst]
  cases r'.subst σ with
  | zero => intro heq; cases heq
  | one => intro heq; cases heq
  | var j => intro heq; cases heq

/-! ## 2. Well-Scoped Cartesian Cofibrations (`=, ∨, ∧, ∀`) -/

/-- Well-scoped Cartesian cofibrations over `d` dimension variables. -/
inductive Cof : Nat → Type where
  | ceq (r s : Dim d) : Cof d
  | cor (a b : Cof d) : Cof d
  | cand (a b : Cof d) : Cof d
  | call (a : Cof (d + 1)) : Cof d
  deriving DecidableEq, Repr

/-- False cofibration `⊥ := (0 = 1)`. -/
abbrev Cof.cbot {d : Nat} : Cof d := .ceq .zero .one

/-- True cofibration `⊤ := (0 = 0)`. -/
abbrev Cof.ctop {d : Nat} : Cof d := .ceq .zero .zero

/-- Apply a parallel dimension substitution to a cofibration. -/
def Cof.dsubst {k d : Nat} (σ : DSub k d) : Cof d → Cof k
  | .ceq r s => .ceq (r.subst σ) (s.subst σ)
  | .cor a b => .cor (a.dsubst σ) (b.dsubst σ)
  | .cand a b => .cand (a.dsubst σ) (b.dsubst σ)
  | .call a => .call (a.dsubst (DSub.lift σ))

/-- Shift a cofibration under one fresh dimension binder. -/
abbrev Cof.dshift {d : Nat} (a : Cof d) : Cof (d + 1) :=
  a.dsubst DSub.shift

/-- Substitute `r` for the innermost bound dimension `0` in a cofibration. -/
abbrev Cof.dsubst1 {d : Nat} (r : Dim d) (a : Cof (d + 1)) : Cof d :=
  a.dsubst (DSub.single r)

/-- Face context: finite list of cofibration hypotheses in dimension scope `d`. -/
abbrev FaceCtx (d : Nat) := List (Cof d)

/-- Shift every cofibration in a face context under one fresh dimension binder. -/
def FaceCtx.dshift {d : Nat} (Φ : FaceCtx d) : FaceCtx (d + 1) :=
  Φ.map Cof.dshift

/-- Apply a parallel dimension substitution to every cofibration in a face context. -/
def FaceCtx.dsubst {k d : Nat} (σ : DSub k d) (Φ : FaceCtx d) : FaceCtx k :=
  Φ.map (Cof.dsubst σ)

/-- Substitute `r` for the innermost bound dimension `0` across a face context. -/
abbrev FaceCtx.dsubst1 {d : Nat} (r : Dim d) (Φ : FaceCtx (d + 1)) : FaceCtx d :=
  Φ.dsubst (DSub.single r)

/-! ## 3. Cofibration & Face-Context Substitution Laws -/

@[simp] theorem Cof.dsubst_id {d : Nat} : ∀ (a : Cof d), a.dsubst DSub.id = a
  | .ceq r s => by simp [Cof.dsubst, Dim.subst_id]
  | .cor a b => by simp [Cof.dsubst, Cof.dsubst_id a, Cof.dsubst_id b]
  | .cand a b => by simp [Cof.dsubst, Cof.dsubst_id a, Cof.dsubst_id b]
  | .call a => by simp [Cof.dsubst, DSub.lift_id, Cof.dsubst_id a]

theorem Cof.dsubst_comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) :
    ∀ (a : Cof d), (a.dsubst σ).dsubst τ = a.dsubst (DSub.comp τ σ)
  | .ceq r s => by simp [Cof.dsubst, Dim.subst_comp]
  | .cor a b => by simp [Cof.dsubst, Cof.dsubst_comp τ σ a, Cof.dsubst_comp τ σ b]
  | .cand a b => by simp [Cof.dsubst, Cof.dsubst_comp τ σ a, Cof.dsubst_comp τ σ b]
  | .call a => by simp [Cof.dsubst, DSub.lift_comp, Cof.dsubst_comp (DSub.lift τ) (DSub.lift σ) a]

theorem Cof.dsubst1_dshift {d : Nat} (r : Dim d) (a : Cof d) : (a.dshift).dsubst1 r = a := by
  rw [Cof.dsubst1, Cof.dshift, Cof.dsubst_comp, DSub.single_shift, Cof.dsubst_id]

theorem Cof.dsubst_dsubst1 {k d : Nat} (σ : DSub k d) (r : Dim d) (a : Cof (d + 1)) :
    (a.dsubst1 r).dsubst σ = (a.dsubst (DSub.lift σ)).dsubst1 (r.subst σ) := by
  simp only [Cof.dsubst1, Cof.dsubst_comp, DSub.single_lift]

theorem Cof.dsubst_dshift {k d : Nat} (σ : DSub k d) (a : Cof d) :
    (a.dshift).dsubst (DSub.lift σ) = (a.dsubst σ).dshift := by
  simp only [Cof.dshift, Cof.dsubst_comp, DSub.shift_lift]

@[simp] theorem FaceCtx.dsubst_nil {k d : Nat} (σ : DSub k d) :
    FaceCtx.dsubst σ ([] : FaceCtx d) = [] := rfl

@[simp] theorem FaceCtx.dshift_nil {d : Nat} :
    FaceCtx.dshift ([] : FaceCtx d) = [] := rfl

@[simp] theorem FaceCtx.dsubst_cons {k d : Nat} (σ : DSub k d) (φ : Cof d) (Φ : FaceCtx d) :
    FaceCtx.dsubst σ (φ :: Φ) = φ.dsubst σ :: Φ.dsubst σ := rfl

@[simp] theorem FaceCtx.dshift_cons {d : Nat} (φ : Cof d) (Φ : FaceCtx d) :
    FaceCtx.dshift (φ :: Φ) = φ.dshift :: Φ.dshift := rfl

theorem FaceCtx.dsubst_id {d : Nat} (Φ : FaceCtx d) : Φ.dsubst DSub.id = Φ := by
  unfold FaceCtx.dsubst
  induction Φ with
  | nil => rfl
  | cons φ rest ih => simp [Cof.dsubst_id, ih]

theorem FaceCtx.dsubst_comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) (Φ : FaceCtx d) :
    (Φ.dsubst σ).dsubst τ = Φ.dsubst (DSub.comp τ σ) := by
  unfold FaceCtx.dsubst
  simp only [List.map_map]
  congr 1; funext φ; exact Cof.dsubst_comp τ σ φ

theorem FaceCtx.dshift_dsubst {k d : Nat} (σ : DSub k d) (Φ : FaceCtx d) :
    Φ.dshift.dsubst (DSub.lift σ) = (Φ.dsubst σ).dshift := by
  unfold FaceCtx.dshift FaceCtx.dsubst
  simp only [List.map_map]
  congr 1; funext φ; exact Cof.dsubst_dshift σ φ

theorem FaceCtx.dsubst1_dshift {d : Nat} (r : Dim d) (Φ : FaceCtx d) :
    Φ.dshift.dsubst1 r = Φ := by
  rw [FaceCtx.dsubst1, FaceCtx.dshift, FaceCtx.dsubst, List.map_map]
  have h : (Cof.dsubst (DSub.single r) ∘ Cof.dshift) = id := by
    funext φ; exact Cof.dsubst1_dshift r φ
  rw [h, List.map_id]

end Feijoa.Syntax
