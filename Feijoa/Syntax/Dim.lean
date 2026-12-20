module



@[expose] public section

/-!
# Cartesian Cubical Dimensions (`Feijoa.Syntax.Dim`)

Well-scoped Cartesian dimension expressions `Dim d` (indexed by `Fin d`),
dimension substitutions `DSub k d := Fin d → Dim k` (including weakening,
exchange, endpoints `0`/`1`, and diagonals), and their algebraic laws.
-/

namespace Feijoa.Syntax

/-- Cartesian dimension expressions in a context of `d` dimension variables. -/
inductive Dim (d : Nat) where
  | zero
  | one
  | var (i : Fin d)
  deriving DecidableEq, Repr

/-- Parallel dimension substitution `σ : Ψ_k → Ψ_d` (mapping each of `d`
    dimension variables to a dimension in scope `k`). -/
abbrev DSub (k d : Nat) := Fin d → Dim k

/-- Apply a dimension substitution `σ` to a dimension expression. -/
def Dim.subst {k d : Nat} (σ : DSub k d) : Dim d → Dim k
  | .zero => .zero
  | .one => .one
  | .var i => σ i

namespace DSub

/-- Identity dimension substitution. -/
def id {d : Nat} : DSub d d := Dim.var

/-- Composition `(τ ∘ σ)(i) := (σ i).subst τ`. -/
def comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) : DSub m d :=
  fun i => (σ i).subst τ

/-- Weakening by one fresh innermost dimension (`i ↦ i + 1`). -/
def shift {d : Nat} : DSub (d + 1) d :=
  fun i => .var i.succ

/-- Lift a dimension substitution under one dimension binder. -/
def lift {k d : Nat} (σ : DSub k d) : DSub (k + 1) (d + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).subst shift)

/-- Substitute `r` for the innermost dimension `0` and lower older ones. -/
def single {d : Nat} (r : Dim d) : DSub d (d + 1) :=
  Fin.cases r Dim.var

/-- Substitute `r` for dimension `1`, keeping innermost `0` intact. -/
def insert1 {d : Nat} (r : Dim d) : DSub (d + 1) (d + 2) :=
  Fin.cases (.var 0) (Fin.cases (r.subst shift) (fun i => .var i.succ))

/-- Insert an unused fresh dimension at index 1 (`0 ↦ 0`, `i + 1 ↦ i + 2`). -/
def wk1 {d : Nat} : DSub (d + 2) (d + 1) :=
  Fin.cases (.var 0) (fun i => .var i.succ.succ)

/-- Swap the two innermost dimensions `0` and `1`. -/
def swap01 {d : Nat} : DSub (d + 2) (d + 2) :=
  Fin.cases (.var 1) (Fin.cases (.var 0) (fun i => .var i.succ.succ))

/-- Diagonal mapping the two innermost dimensions `0` and `1` to `0`. -/
def diag0 {d : Nat} : DSub (d + 1) (d + 2) :=
  Fin.cases (.var 0) (Fin.cases (.var 0) (fun i => .var i.succ))

/-- Unique dimension substitution from the empty dimension context `0` to `d`. -/
def closed {d : Nat} : DSub d 0 := Fin.elim0

end DSub

/-- Shift a dimension expression under one fresh dimension binder. -/
abbrev Dim.dshift {d : Nat} (r : Dim d) : Dim (d + 1) :=
  r.subst DSub.shift

/-! ## Dimension Substitution Laws -/

@[simp] theorem Dim.subst_zero {k d : Nat} (σ : DSub k d) :
    Dim.subst σ .zero = .zero := rfl

@[simp] theorem Dim.subst_one {k d : Nat} (σ : DSub k d) :
    Dim.subst σ .one = .one := rfl

@[simp] theorem Dim.subst_var {k d : Nat} (σ : DSub k d) (i : Fin d) :
    Dim.subst σ (.var i) = σ i := rfl

@[simp] theorem Dim.subst_id {d : Nat} : (r : Dim d) → r.subst DSub.id = r
  | .zero => rfl
  | .one => rfl
  | .var _ => rfl

theorem Dim.subst_comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) :
    (r : Dim d) → (r.subst σ).subst τ = r.subst (DSub.comp τ σ)
  | .zero => rfl
  | .one => rfl
  | .var _ => rfl

namespace DSub

theorem id_comp {k d : Nat} (σ : DSub k d) : comp id σ = σ := by
  funext i; exact Dim.subst_id (σ i)

theorem comp_id {k d : Nat} (σ : DSub k d) : comp σ id = σ := rfl

theorem comp_assoc {p m k d : Nat} (ρ : DSub p m) (τ : DSub m k) (σ : DSub k d) :
    comp ρ (comp τ σ) = comp (comp ρ τ) σ := by
  funext i; exact Dim.subst_comp ρ τ (σ i)

theorem lift_id {d : Nat} : lift (id (d := d)) = id := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i

theorem shift_lift {k d : Nat} (σ : DSub k d) :
    comp (lift σ) shift = comp shift σ := rfl

theorem lift_comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) :
    comp (lift τ) (lift σ) = lift (comp τ σ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [comp, lift, Fin.cases_succ, Dim.subst_comp, shift_lift]

theorem single_lift {k d : Nat} (σ : DSub k d) (r : Dim d) :
    comp (single (r.subst σ)) (lift σ) = comp σ (single r) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [comp, lift, single, Fin.cases_succ, Dim.subst_comp]
  have h : comp (single (r.subst σ)) shift = id := by
    funext x; rfl
  rw [h, Dim.subst_id]; rfl

theorem single_shift {d : Nat} (r : Dim d) :
    comp (single r) shift = id := by
  funext i; rfl

theorem comp_closed {k d : Nat} (σ : DSub k d) :
    comp σ closed = closed := by
  funext i; exact Fin.elim0 i

theorem lift_wk1 {k d : Nat} (σ : DSub k d) :
    comp (lift (lift σ)) wk1 = comp wk1 (lift σ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [comp, wk1, lift, Fin.cases_succ, Dim.subst]
  cases σ j <;> rfl

theorem lift_swap01 {k d : Nat} (σ : DSub k d) :
    comp (lift (lift σ)) swap01 = comp swap01 (lift (lift σ)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun m => ?_) j
  simp only [comp, swap01, lift, Fin.cases_succ, Dim.subst]
  cases σ m <;> rfl

theorem lift_single_wk1 {d : Nat} (r : Dim d) :
    comp (lift (single r)) wk1 = id := by
  funext i
  refine Fin.cases rfl (fun j => rfl) i

theorem single_dshift_wk1 {d : Nat} (r : Dim d) :
    comp (single r.dshift) wk1 = comp shift (single r) := by
  funext i
  refine Fin.cases rfl (fun j => rfl) i

theorem single_var0_wk1 {d : Nat} :
    comp (single (.var 0)) (wk1 (d := d)) = id := by
  funext i
  refine Fin.cases rfl (fun j => rfl) i

end DSub

theorem Dim.dshift_subst {k d : Nat} (σ : DSub k d) (r : Dim d) :
    r.dshift.subst (DSub.lift σ) = (r.subst σ).dshift := by
  rw [Dim.subst_comp, DSub.shift_lift, ← Dim.subst_comp]

theorem Dim.subst_single_dshift {d : Nat} (r s : Dim d) :
    s.dshift.subst (DSub.single r) = s := by
  rw [Dim.subst_comp, DSub.single_shift, Dim.subst_id]

end Feijoa.Syntax
