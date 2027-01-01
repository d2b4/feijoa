import Feijoa.Cost.Lists
import Feijoa.Cost.Size

/-!
# How many steps shifting and substitution take (`Feijoa.Cost.Steps`)

`count_steps f` writes `f.steps`, which counts the calls that `f` makes, from the definition of `f`
(`tools/CountSteps.lean`). The bounds below are about these counts, so a second pass over a field, or a
shift at every binder, makes a proof here fail:

- `{Ty,Tm}.shiftDT_steps_le`: a shift takes at most `4 * size + 3 * cofSize` steps;
- `{Ty,Tm}.tsubstFastAt_steps_le`: a term substitution takes at most `size * (s.weight + 3)`, where
  `s.weight` bounds a shift of any one term that `s` puts in;
- `{Ty,Tm}.dsubstFastAt_steps_le`: a dimension substitution takes at most `13 * size + 9 * cofSize`,
  where looking up a dimension in a general `DSub` counts as one step.
-/

namespace Feijoa.Syntax

/-- Cases on every operator of a goal about one node, then `t` on each. -/
scoped macro "each_node" t:tacticSeq : tactic => `(tactic| all_goals first
  | ($t)
  | (rename TyLeaf => o; cases o <;> ($t))
  | (rename TmLeaf => o; cases o <;> ($t))
  | (rename TyUnOp => o; cases o <;> ($t))
  | (rename TmUnOp => o; cases o <;> ($t))
  | (rename BinderKind => o; cases o <;> ($t))
  | (rename TmBinOp => o; cases o <;> ($t))
  | (rename TmDim1Op => o; cases o <;> ($t))
  | (rename TmTriDim1Op => o; cases o <;> ($t))
  | ($t))

/-! ## Shifting -/

count_steps Dim.dshiftAt Cof.dshiftAt Tm.shiftDT

theorem Dim.dshiftAt_steps {d d' : Nat} (dc dd : Nat) (hd : d + dd ≤ d') (r : Dim d) :
    dshiftAt.steps dc dd hd r = 1 := by
  cases r <;> rfl

theorem Cof.dshiftAt_steps_le {d d' : Nat} (dc dd : Nat) (hd : d + dd ≤ d') (φ : Cof d) :
    dshiftAt.steps dc dd hd φ ≤ 3 * φ.size := by
  induction φ generalizing d' dc <;>
    (unfold_steps; simp only [size]; use_bounds [Dim.dshiftAt_steps]; omega)

local macro "shift_node" : tactic => `(tactic|
  (intros; unfold_steps; simp only [Ty.size, Tm.size, Ty.cofSize, Tm.cofSize]
   use_bounds [Dim.dshiftAt_steps, Cof.dshiftAt_steps_le]; omega))

/-- Shifting a type takes at most four steps for each node, and three for each cofibration node. -/
theorem Ty.shiftDT_steps_le {d n : Nat} (A : Ty d n) :
    ∀ {d' n' : Nat} (dc dd : Nat) (hd : d + dd ≤ d') (tc td : Nat) (hn : n + td ≤ n'),
      shiftDT.steps dc dd hd tc td hn A + 3 ≤ 4 * A.size + 3 * A.cofSize := by
  induction A using Ty.rec (motive_2 := fun {d n} t =>
    ∀ {d' n' : Nat} (dc dd : Nat) (hd : d + dd ≤ d') (tc td : Nat) (hn : n + td ≤ n'),
      Tm.shiftDT.steps dc dd hd tc td hn t ≤ 4 * t.size + 3 * t.cofSize)
  each_node shift_node

/-- Shifting a term takes at most four steps for each node, and three for each cofibration node. -/
theorem Tm.shiftDT_steps_le {d n d' n' : Nat} (dc dd : Nat) (hd : d + dd ≤ d') (tc td : Nat)
    (hn : n + td ≤ n') (t : Tm d n) :
    shiftDT.steps dc dd hd tc td hn t ≤ 4 * t.size + 3 * t.cofSize := by
  have h := Ty.shiftDT_steps_le (.el t) dc dd hd tc td hn
  revert h; unfold_steps; simp only [Ty.size, Ty.cofSize]; omega

/-! ## Term substitution -/

count_steps rankFrom rankFast

theorem rankFrom_steps_le : ∀ x acc w r b : Nat, rankFrom.steps acc w r b x ≤ x + 1
  | 0, _, _, _, _ => by unfold_steps; omega
  | x + 1, _, _, 0, _ => by unfold_steps; use_bounds [rankFrom_steps_le]; omega
  | x + 1, _, _, _ + 1, _ => by unfold_steps; use_bounds [rankFrom_steps_le]; omega

theorem rankFast_steps_le (b x : Nat) : rankFast.steps b x ≤ x + 2 := by
  unfold_steps; use_bounds [rankFrom_steps_le]; omega

count_steps shiftTerm FastTSub.applyVar Tm.tsubstFastAt

theorem shiftTerm_steps_le {d0 m0 d : Nat} (dd td : Nat) (hd : d0 + dd = d) (u : Tm d0 m0) :
    shiftTerm.steps dd td hd u ≤ 4 * u.size + 3 * u.cofSize + 1 := by
  unfold shiftTerm.steps
  split
  · split
    · omega
    · use_bounds [Tm.shiftDT_steps_le]; omega
  · use_bounds [Tm.shiftDT_steps_le]; omega

/-- A bound on the steps of finding and shifting any one term that `s` puts in place of a variable. -/
def FastTSub.weight {d m n : Nat} : FastTSub d m n → Nat
  | .single u | .replace0 u | .head _ u => 4 * u.size + 3 * u.cofSize
  | .pair2 u1 u0 => max (4 * u1.size + 3 * u1.cofSize) (4 * u0.size + 3 * u0.cofSize)
  | .pair3 u2 u1 u0 =>
      max (4 * u2.size + 3 * u2.cofSize)
        (max (4 * u1.size + 3 * u1.cofSize) (4 * u0.size + 3 * u0.cofSize))
  | .pick (n := n) _ => n
  | .spine args _ => (args.toList.map fun u => 4 * u.size + 3 * u.cofSize).foldr max 0
  | _ => 0

private theorem le_foldr_max {a : Nat} : ∀ {l : List Nat}, a ∈ l → a ≤ l.foldr max 0
  | _ :: _, .head _ => Nat.le_max_left _ _
  | _ :: _, .tail _ h => Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

private theorem le_weight_spine {d m : Nat} (args : Array (Tm d m)) (i : Nat) (h : i < args.size) :
    4 * args[i].size + 3 * args[i].cofSize ≤
      (args.toList.map fun u => 4 * u.size + 3 * u.cofSize).foldr max 0 :=
  le_foldr_max (List.mem_map.2 ⟨_, Array.getElem_mem_toList h, rfl⟩)

/-- A variable costs at most one shift, however many binders the substitution has crossed. -/
theorem FastTSub.applyVar_steps_le {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : n0 + td = n) (x : Fin n) :
    applyVar.steps s dd td hd hn x ≤ s.weight + 2 := by
  unfold applyVar.steps
  split
  · omega
  · split <;> simp only [weight]
    case h_12 =>
      have h1 := rankFast_steps_le ‹Nat› (x.val - td)
      have := x.isLt
      omega
    case h_13 =>
      rename Array _ => args
      split
      · exact Nat.succ_le_succ
          (Nat.le_trans (shiftTerm_steps_le ..) (Nat.succ_le_succ (le_weight_spine args _ _)))
      · omega
    all_goals (repeat' split) <;> use_bounds [shiftTerm_steps_le] <;> omega

local macro "tsubst_node" : tactic => `(tactic|
  (intros; unfold_steps; simp only [Ty.size, Tm.size, Nat.mul_add]
   use_bounds [FastTSub.applyVar_steps_le]; omega))

/-- Substituting in a type takes at most `s.weight + 3` steps for each node. -/
theorem Ty.tsubstFastAt_steps_le {d n : Nat} (A : Ty d n) :
    ∀ {d0 m0 n0 : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n),
      tsubstFastAt.steps s dd td hd hn A + s.weight + 2 ≤ (s.weight + 3) * A.size := by
  induction A using Ty.rec (motive_2 := fun {d n} t =>
    ∀ {d0 m0 n0 : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n),
      Tm.tsubstFastAt.steps s dd td hd hn t ≤ (s.weight + 3) * t.size)
  each_node tsubst_node

/-- Substituting in a term takes at most `s.weight + 3` steps for each node. -/
theorem Tm.tsubstFastAt_steps_le {d n d0 m0 n0 : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : n0 + td = n) (t : Tm d n) :
    tsubstFastAt.steps s dd td hd hn t ≤ (s.weight + 3) * t.size := by
  have h := Ty.tsubstFastAt_steps_le (.el t) s dd td hd hn
  revert h; unfold_steps; simp only [Ty.size, Nat.mul_add]; omega

/-! ## Dimension substitution -/

count_steps shiftDim

theorem shiftDim_steps_le {k0 : Nat} (dd : Nat) (r : Dim k0) : shiftDim.steps dd r ≤ 2 := by
  cases dd <;> unfold_steps <;> use_bounds [Dim.dshiftAt_steps] <;> omega

/-- Written by hand, because `FastDSub.fn` carries a function, whose steps nobody can count here. One
    call of `applyDim` counts as three steps: itself, and the two that `shiftDim` takes at most. What the
    carried function does is not counted. -/
def FastDSub.applyDim.steps {k0 d0 d : Nat} (_ : FastDSub k0 d0) (dd : Nat) (_ : d0 + dd = d)
    (_ : Fin d) : Nat := 3

count_steps Dim.dsubstFastAt Cof.dsubstFastAt Tm.dsubstFastAt

theorem Dim.dsubstFastAt_steps_le {k0 d0 d : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
    (r : Dim d) : dsubstFastAt.steps s dd hd r ≤ 4 := by
  cases r <;> unfold_steps <;> simp only [FastDSub.applyDim.steps, Nat.zero_add] <;> omega

theorem Cof.dsubstFastAt_steps_le {d : Nat} (φ : Cof d) :
    ∀ {k0 d0 : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d),
      dsubstFastAt.steps s dd hd φ ≤ 9 * φ.size := by
  induction φ <;>
    (intros; unfold_steps; simp only [size]; use_bounds [Dim.dsubstFastAt_steps_le]; omega)

local macro "dsubst_node" : tactic => `(tactic|
  (intros; unfold_steps; simp only [Ty.size, Tm.size, Ty.cofSize, Tm.cofSize]
   use_bounds [Dim.dsubstFastAt_steps_le, Cof.dsubstFastAt_steps_le]; omega))

/-- A dimension substitution in a type takes at most 13 steps for each node, and nine for each
    cofibration node. -/
theorem Ty.dsubstFastAt_steps_le {d n : Nat} (A : Ty d n) :
    ∀ {k0 d0 : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d),
      dsubstFastAt.steps s dd hd A + 12 ≤ 13 * A.size + 9 * A.cofSize := by
  induction A using Ty.rec (motive_2 := fun {d n} t =>
    ∀ {k0 d0 : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d),
      Tm.dsubstFastAt.steps s dd hd t ≤ 13 * t.size + 9 * t.cofSize)
  each_node dsubst_node

/-- A dimension substitution in a term takes at most 13 steps for each node, and nine for each
    cofibration node. -/
theorem Tm.dsubstFastAt_steps_le {d n k0 d0 : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
    (t : Tm d n) : dsubstFastAt.steps s dd hd t ≤ 13 * t.size + 9 * t.cofSize := by
  have h := Ty.dsubstFastAt_steps_le (.el t) s dd hd
  revert h; unfold_steps; simp only [Ty.size, Ty.cofSize]; omega

end Feijoa.Syntax
