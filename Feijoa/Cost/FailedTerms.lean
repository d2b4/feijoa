import Feijoa.Cost.Steps
import Feijoa.Extract.Residualize.LowerDefs

/-!
# How many steps looking up a failed term takes (`Feijoa.Cost.FailedTerms`)

The extractor remembers the terms that it could not translate, and looks up each term before it tries it
(`docs/design/extraction.md`, "Deeply nested programs"). These are bounds on the functions that a lookup
runs, counted as in `Feijoa.Cost.Steps`:

- `{Ty,Tm}.fold_steps_le`: a hash or a set of free variables takes at most `5 * size` steps, where
  what the `Fold` does at one node counts as one step;
- `Tm.shape_steps_le`: the number that is compared before the hash takes at most `3 * k + 2` steps, where `k`
  is the most nodes that it may read. `shapeDigit` uses 64, so this does not grow with the term;
- `{Ty,Tm}.renumber_steps_le`: numbering the variables again takes at most `(w + 3) * size` steps, where
  `w` bounds the steps for one variable;
- `placeIn_steps_le`: finding the new number of a variable takes at most one step for each entry of the list, and one more;
- `FailedTerms.add_steps_le`, `FailedTerms.find?_steps_le`: adding or finding a term follows one path in
  the tree, so its steps are bounded by the height of the tree, however many terms it has;
- `Ctx.lookupFastAux_steps_le`: looking up the type of a variable takes one shift and at most one step for
  each entry of the context;
- `usedFrom_steps_le`: finding the variables that a term needs, with those in their types, takes at most
  `3 * widest + n + 3` steps for each of the `n` variables, where `widest` is the cost of the largest type;
- `ExtractErr.reason_steps_le`: finding why a term failed takes one step for each function that the error
  went through, and one more;
- `Tm.waits_steps_le`, `Tm.callee?_steps_le`, `Tm.args_steps_le`: at most `size` steps.

A set of variables is one number with a binary digit for each variable in scope, and an operation on it counts
as one step, though it takes the machine one word for every 64 variables.

The size of a term counts a part that the term shares once for each place where it is used. So these bounds
do not rule out a lookup that is slow for a term that is small in memory (#698).

How many terms are looked up is not bounded here (#690).
-/

namespace Feijoa.Extract

/-- Written by hand, like the two below, because a `Fold` carries functions, whose steps nobody can count
    here. Each counts as one step. -/
def Fold.var.steps (_ : Fold) (_ _ : Nat) : Nat := 1
def Fold.tag.steps (_ : Fold) (_ : Nat) : Nat := 1
def Fold.add.steps (_ : Fold) (_ _ : Nat) : Nat := 1

end Feijoa.Extract

namespace Feijoa.Syntax

/-! ## One pass over a term -/

count_steps TyLeaf.ctorIdx TmLeaf.ctorIdx TyUnOp.ctorIdx TmUnOp.ctorIdx BinderKind.ctorIdx TmBinOp.ctorIdx
  TmDim1Op.ctorIdx TmTriDim1Op.ctorIdx Fin.ofNat

count_steps Tm.fold Tm.renumber

local macro "fold_node" : tactic => `(tactic|
  (intros; unfold_steps
   simp only [Ty.size, Tm.size, Extract.Fold.var.steps, Extract.Fold.tag.steps, Extract.Fold.add.steps,
     TyLeaf.ctorIdx.steps, TmLeaf.ctorIdx.steps, TyUnOp.ctorIdx.steps, TmUnOp.ctorIdx.steps,
     BinderKind.ctorIdx.steps, TmBinOp.ctorIdx.steps, TmDim1Op.ctorIdx.steps, TmTriDim1Op.ctorIdx.steps]
   use_bounds []; omega))

/-- Computing a number from a type takes at most five steps for each node. -/
theorem Ty.fold_steps_le (F : Extract.Fold) {d n : Nat} (A : Ty d n) :
    ∀ k : Nat, fold.steps F k A + 1 ≤ 5 * A.size := by
  induction A using Ty.rec (motive_2 := fun {d n} t => ∀ k : Nat, Tm.fold.steps F k t + 1 ≤ 5 * t.size)
  each_node fold_node

/-- Computing a number from a term takes at most five steps for each node. -/
theorem Tm.fold_steps_le (F : Extract.Fold) {d n : Nat} (k : Nat) (t : Tm d n) :
    fold.steps F k t ≤ 5 * t.size := by
  suffices h : ∀ k, fold.steps F k t + 1 ≤ 5 * t.size from Nat.le_of_succ_le (h k)
  induction t using Tm.rec (motive_1 := fun {d n} A => ∀ k : Nat, Ty.fold.steps F k A + 1 ≤ 5 * A.size)
  each_node fold_node

local macro "renumber_node" : tactic => `(tactic|
  (intros; unfold_steps; simp only [Ty.size, Tm.size, Nat.mul_add, Fin.ofNat.steps]
   (repeat' split) <;> use_bounds [] <;> omega))

/-- Numbering the variables of a type again takes at most `w + 3` steps for each node, if the number of
    one variable takes at most `w`. -/
theorem Ty.renumber_steps_le {ρ ρ_steps : Nat → Nat} {w : Nat} (hw : ∀ x, ρ_steps x ≤ w) {d n : Nat}
    (A : Ty d n) : ∀ k m : Nat, renumber.steps ρ ρ_steps k (m := m) A + w + 2 ≤ (w + 3) * A.size := by
  induction A using Ty.rec (motive_2 := fun {d n} t =>
    ∀ k m : Nat, Tm.renumber.steps ρ ρ_steps k (m := m) t ≤ (w + 3) * t.size)
  case var x k m => have := hw (x - k); renumber_node
  each_node renumber_node

/-- Numbering the variables of a term again takes at most `w + 3` steps for each node, if the number of
    one variable takes at most `w`. -/
theorem Tm.renumber_steps_le {ρ ρ_steps : Nat → Nat} {w : Nat} (hw : ∀ x, ρ_steps x ≤ w) {d n : Nat}
    (k m : Nat) (t : Tm d n) : renumber.steps ρ ρ_steps k (m := m) t ≤ (w + 3) * t.size := by
  have h := Ty.renumber_steps_le (ρ := ρ) hw (.el t) k m
  revert h; unfold_steps; simp only [Ty.size, Nat.mul_add]; omega

/-! ## The function and the arguments of a call -/

count_steps Tm.ctorIdx Tm.shape Tm.waits Tm.callee? Tm.args

local macro "head_node" : tactic => `(tactic|
  first | exact True.intro | (unfold_steps; simp only [Tm.size]; use_bounds []; omega))

/-- The number for the head of a call and the kinds of its arguments is found in at most `3 * k + 2` steps, however large
    the term is. -/
theorem Tm.shape_steps_le : ∀ (k : Nat) {d n : Nat} (t : Tm d n), shape.steps k t ≤ 3 * k + 2 := by
  have hc : ∀ {d n : Nat} (t : Tm d n), ctorIdx.steps t ≤ 1 := by intro d n t; cases t <;> exact Nat.le_refl _
  intro k
  induction k with
  | zero => intro d n t; cases t <;> (try rename_i op _ _; cases op) <;> (unfold_steps; use_bounds [hc]; omega)
  | succ k ih =>
      intro d n t
      cases t
      case binOp op _ _ => cases op <;> (unfold_steps; use_bounds [hc, ih]; omega)
      all_goals (unfold_steps; (try simp only [TmUnOp.ctorIdx.steps]); use_bounds [hc, ih]; omega)

/-- Whether a term waits for a variable is found in at most one step for each node. -/
theorem Tm.waits_steps_le {d n : Nat} (t : Tm d n) : waits.steps t ≤ t.size := by
  induction t using Tm.rec (motive_1 := fun {_ _} _ => True)
  each_node head_node

/-- The function of a call is found in at most one step for each node. -/
theorem Tm.callee?_steps_le {d n : Nat} (t : Tm d n) : callee?.steps t ≤ t.size := by
  induction t using Tm.rec (motive_1 := fun {_ _} _ => True)
  each_node head_node

/-- The arguments of a call are found in at most one step for each node. -/
theorem Tm.args_steps_le {d n : Nat} (t : Tm d n) : args.steps t ≤ t.size := by
  induction t using Tm.rec (motive_1 := fun {_ _} _ => True)
  each_node head_node

/-! ## The variables that a term needs -/

count_steps Ctx.lookupFastAux Ctx.lookupFast

/-- What the largest type in the context costs to shift. -/
def Ctx.widest {d n : Nat} : Ctx d n → Nat
  | .nil => 0
  | .snoc Γ A => max Γ.widest (4 * A.size + 3 * A.cofSize)

/-- Looking up a type takes at most the steps of one shift, and one for each entry of the context. -/
theorem Ctx.lookupFastAux_steps_le {d n m : Nat} (Γ : Ctx d m) :
    ∀ (shift : Nat) (hm : m + shift = n) (k : Nat) (hk : k < m),
      lookupFastAux.steps shift hm Γ k hk ≤ Γ.widest + m := by
  induction Γ with
  | nil => intro _ _ _ hk; omega
  | snoc Γ A ih =>
      intro shift hm k hk
      cases k <;> unfold_steps <;> simp only [widest] <;> use_bounds [Ty.shiftDT_steps_le, ih] <;> omega

theorem Ctx.lookupFast_size_le {d n : Nat} (Γ : Ctx d n) (x : Fin n) :
    4 * (Γ.lookupFast x).size ≤ Γ.widest := by
  suffices h : ∀ {m : Nat} (Γ : Ctx d m) (shift : Nat) (hm : m + shift = n) (k : Nat) (hk : k < m),
      4 * (lookupFastAux shift hm Γ k hk).size ≤ Γ.widest from h Γ 0 _ x.val x.isLt
  intro m Γ
  induction Γ with
  | nil => intro _ _ _ hk; omega
  | snoc Γ A ih =>
      intro shift hm k hk
      cases k with
      | zero => simp only [widest, lookupFastAux, Ty.shiftDT_size_eq]; omega
      | succ k => have := ih (shift + 1) (by omega) k (by omega); simp only [widest, lookupFastAux]; omega

end Feijoa.Syntax

namespace Feijoa.Extract
open Feijoa.Syntax

/-! ## The tree of failed terms -/

count_steps placeIn FailedTerms.add FailedTerms.find?

/-- Finding a variable takes at most one step for each entry, and one more. -/
theorem placeIn_steps_le {n : Nat} (x : Nat) (l : List (Fin n)) : placeIn.steps x l ≤ l.length + 1 := by
  induction l <;> (unfold_steps; simp only [List.length]; (repeat' split) <;> use_bounds [] <;> omega)

/-- The length of the longest path. -/
def FailedTerms.height : FailedTerms → Nat
  | .none => 0
  | .node _ even odd => max even.height odd.height + 1

/-- Adding a term takes at most three steps for each level of the tree, and one more. -/
theorem FailedTerms.add_steps_le (f : FailedTerm) (t : FailedTerms) :
    ∀ k, add.steps f t k ≤ 3 * t.height + 1 := by
  induction t <;> (intros; unfold_steps; simp only [height]
                   (repeat' split) <;> use_bounds [] <;> omega)

/-- Finding a term takes at most `w + 3` steps for each level of the tree, and one more, if comparing with
    one term takes at most `w`. -/
theorem FailedTerms.find?_steps_le {p : FailedTerm → Bool} {p_steps : FailedTerm → Nat} {w : Nat}
    (hw : ∀ g, p_steps g ≤ w) (t : FailedTerms) :
    ∀ k, find?.steps p p_steps t k ≤ (w + 3) * t.height + 1 := by
  induction t with
  | none => intros; unfold_steps; omega
  | node g even odd iheven ihodd =>
      intro k
      have := hw g; have := iheven (k / 2); have := ihodd (k / 2)
      have := Nat.mul_le_mul_left (w + 3) (Nat.le_max_left even.height odd.height)
      have := Nat.mul_le_mul_left (w + 3) (Nat.le_max_right even.height odd.height)
      unfold_steps; simp only [height, Nat.mul_add]
      (repeat' split) <;> omega

/-! ## Why a term failed -/

count_steps ExtractErr.reason

/-- How many functions the error went through. -/
def ExtractErr.depth : ExtractErr → Nat
  | .after _ e => e.depth + 1
  | _ => 0

/-- The reason of an error is found in at most one step for each function that it went through, and one more. -/
theorem ExtractErr.reason_steps_le (e : ExtractErr) : reason.steps e ≤ e.depth + 1 := by
  induction e <;> (unfold_steps; simp only [depth]; use_bounds []; omega)

/-! ## The variables that a term needs, continued -/

count_steps freeVars usedFrom

/-- The variables that a term needs, with those in their types, are found in at most `3 * Γ.widest + n + 3`
    steps for each of the `k` variables looked at. -/
theorem usedFrom_steps_le {n : Nat} (Γ : Ctx 0 n) (k : Nat) :
    ∀ x used : Nat, usedFrom.steps Γ k x used ≤ k * (3 * Γ.widest + n + 3) + 1 := by
  induction k with
  | zero => intros; unfold_steps; omega
  | succ k ih =>
      intro x used
      unfold_steps
      rw [Nat.succ_mul]
      have := ih (x + 1) (used / 2)
      (repeat' split) <;> try omega
      next h _ =>
        have := ih (x + 1) ((used ||| ((Γ.lookupFast ⟨x, h⟩).fold freeVars 0 >>> x)) / 2)
        have := Γ.lookupFastAux_steps_le 0 (Nat.add_zero n) x h
        have := Γ.lookupFast_size_le ⟨x, h⟩
        have := Ty.fold_steps_le freeVars (Γ.lookupFast ⟨x, h⟩) 0
        have : freeVars.steps = 1 := rfl
        unfold Ctx.lookupFast.steps
        dsimp only
        omega

end Feijoa.Extract
