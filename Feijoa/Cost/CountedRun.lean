import CountSteps
import Feijoa.Extract.CoreIR.Steps

/-!
# How many steps the step counter takes itself (`Feijoa.Cost.CountedRun`)

`feijoa extract --run --steps` runs the user's program with `IRExpr.evalSteps`, so no bound in the size of
the program exists. These are bounds on the functions around it, counted as in `Feijoa.Cost.Steps`:

- `EnvC.get_steps_le`: reading a variable takes at most one step for each variable in scope;
- `natPowLoopC_steps_le`: a power takes at most two steps more than the exponent's binary logarithm;
- `natFoldLoopC_steps_le`, `listFoldLoopC_steps_le`: a loop takes one step for each turn beside the turn's
  own, and one more;
- `DataTy.toCounted_steps_le`, `DataTy.ofCounted_steps_le`: passing the arguments in and the result out
  takes at most two steps for each constructor and number in them;
- `IRTy.counted_steps_le`: at most one step for each node of the type.

The other loops of `CoreIR/Steps.lean` keep functions in a pair or a list, for programs whose recursive
result is a function or is not always used. `count_steps` can't see what a call of such a function costs.
-/

namespace Feijoa.Extract

count_steps IRTy.counted EnvC.get natPowLoopC natFoldLoopC listFoldLoopC

theorem IRTy.counted_steps_le (A : IRTy) : counted.steps A ≤ sizeOf A := by
  induction A <;> (unfold_steps; simp only [IRTy.unit.sizeOf_spec, IRTy.bool.sizeOf_spec, IRTy.nat.sizeOf_spec,
    IRTy.pair.sizeOf_spec, IRTy.sum.sizeOf_spec, IRTy.list.sizeOf_spec, IRTy.arr.sizeOf_spec]; use_bounds []; omega)

theorem EnvC.get_steps_le {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) (ρ : EnvC Γ) :
    get.steps m ρ ≤ Γ.length := by
  induction m with
  | here => unfold_steps; simp only [List.length]; omega
  | there m ih => unfold_steps; simp only [List.length]; use_bounds []; omega

theorem natPowLoopC_steps_le (fuel a n c : Nat) : natPowLoopC.steps fuel a n c ≤ Nat.log2 n + 2 := by
  suffices h : natPowLoopC.steps fuel a n c ≤ if n = 0 then 1 else Nat.log2 n + 2 by split at h <;> omega
  induction fuel generalizing n c with
  | zero => unfold_steps; split <;> omega
  | succ fuel ih =>
      unfold_steps
      by_cases h : n = 0
      · simp [h]
      · have := ih (n / 2) c
        rw [Nat.log2_def]
        simp only [h, ite_false] at this ⊢
        split at this <;> split <;> omega

/-- `w` bounds the steps of one turn. -/
theorem natFoldLoopC_steps_le {α : Type} {s : Nat → α → Counted α} {s_steps : Nat → α → Nat → Nat} {w : Nat}
    (hw : ∀ i acc c, s_steps i acc c ≤ w) (rem k : Nat) (acc : α) (c : Nat) :
    natFoldLoopC.steps s s_steps rem k acc c ≤ rem * (w + 1) + 1 := by
  induction rem generalizing k acc c with
  | zero => unfold_steps; omega
  | succ rem ih =>
      unfold_steps
      have := hw k acc (c + 1)
      use_bounds []
      rw [Nat.succ_mul]; omega

/-- `w` bounds the steps of one turn. -/
theorem listFoldLoopC_steps_le {α β : Type} {f : α → List α → β → Counted β}
    {f_steps : α → List α → β → Nat → Nat} {w : Nat} (hw : ∀ h t acc c, f_steps h t acc c ≤ w)
    (l : List (α × List α)) (acc : β) (c : Nat) :
    listFoldLoopC.steps f f_steps l acc c ≤ l.length * (w + 1) + 1 := by
  induction l generalizing acc c with
  | nil => unfold_steps; simp only [List.length]; omega
  | cons x l ih =>
      unfold_steps
      have := hw x.1 x.2 acc (c + 1)
      use_bounds []
      rw [List.length_cons, Nat.succ_mul]; omega

/-! ## The arguments and the result -/

count_steps List.map DataTy.toCounted DataTy.ofCounted

/-- The number of constructors and numbers in a value. -/
def DataTy.valueSize : (D : DataTy) → HostTy D → Nat
  | .unit, _ | .bool, _ | .nat, _ => 1
  | .pair A B, (a, b) => A.valueSize a + B.valueSize b + 1
  | .sum A _, .inl a => A.valueSize a + 1
  | .sum _ B, .inr b => B.valueSize b + 1
  | .list A, l => (l.map fun a => A.valueSize a + 1).sum + 1

theorem map_steps_le {α β : Type} {f : α → β} {f_steps size : α → Nat} (h : ∀ a, f_steps a ≤ 2 * size a)
    (l : List α) : List.map.steps f f_steps l ≤ 2 * (l.map fun a => size a + 1).sum + 1 := by
  induction l with
  | nil => unfold_steps; omega
  | cons a l ih =>
      unfold_steps
      have := h a
      use_bounds []
      simp only [List.map_cons, List.sum_cons]; omega

theorem DataTy.toCounted_steps_le (D : DataTy) (v : HostTy D) : toCounted.steps D v ≤ 2 * D.valueSize v := by
  induction D with
  | unit | bool | nat => unfold_steps; simp only [valueSize]; omega
  | pair A B iA iB => unfold_steps; simp only [valueSize]; use_bounds []; omega
  | sum A B iA iB => cases v <;> (unfold_steps; simp only [valueSize]; use_bounds []; omega)
  | list A iA =>
      have := map_steps_le (f := A.toCounted) (f_steps := fun a => toCounted.steps A a) iA v
      unfold_steps; simp only [valueSize]; omega

/-- In the size of the result, which is the value passed out. -/
theorem DataTy.ofCounted_steps_le (D : DataTy) (v : D.toIR.denoteC) :
    ofCounted.steps D v ≤ 2 * D.valueSize (D.ofCounted v) := by
  induction D with
  | unit | bool | nat => unfold_steps; simp only [valueSize]; omega
  | pair A B iA iB => unfold_steps; simp only [valueSize, ofCounted]; use_bounds []; omega
  | sum A B iA iB => cases v <;> (unfold_steps; simp only [valueSize, ofCounted]; use_bounds []; omega)
  | list A iA =>
      have := map_steps_le (f := A.ofCounted) (f_steps := fun a => ofCounted.steps A a) iA v
      unfold_steps; simp only [valueSize, ofCounted, List.map_map, Function.comp_def]; omega

end Feijoa.Extract
