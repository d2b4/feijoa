import Feijoa.Cost.Lists
import Feijoa.Cost.Steps
import Feijoa.Extract.Residualize.EntryDefs

/-!
# How many steps it takes to see what a program leaves out (`Feijoa.Cost.LeftOut`)

The extractor asks each type whether a program keeps its values (`docs/design/extraction.md`, "Types and proofs by
recursion are left out"). Each question takes a number of steps that is linear in the size of the type, term or shape,
counted as in `Feijoa.Cost.Steps`:

- `isShaped_steps_le`: at most `10 * size` steps for the whole question, with the functions that it asks about a
  code (`isVarHeaded_steps_le`, `isRecHeaded_steps_le`, `proofForm_steps_le`, `isProofCode_steps_le`,
  `finIndex?_steps_le`);
- `isNormTy_steps_le`: at most `20 * size` steps to see that a type is already in its normal form;
- `isFixedLine_steps_le`: at most `10 * size` steps to see that a transport along a type line keeps the value;
- `isTypeVar_steps_le`, `holdsType_steps_le`: at most `size` steps;
- `EShape.isUnit_steps_le`, `EShape.hasProof_steps_le`, `EShape.hasFin_steps_le`, `EShape.hasErased_steps_le`,
  `EShape.hasErasedInput_steps_le`: at most as many steps as the shape has nodes, to see that its values are the unit
  value, or that it has a part `proof` or `fin`, or a part that a program leaves out;
- `EShape.agrees_steps_le`: comparing two shapes takes at most one step more than they have nodes together;
- `dflt_steps_le`: the value for code that never runs takes at most one step for each node of its type.
-/

namespace Feijoa.Extract

open Feijoa.Syntax

private theorem isSome_steps {α : Type u} (o : Option α) : Option.isSome.steps o = 1 := rfl
private theorem isNone_steps {α : Type u} (o : Option α) : Option.isNone.steps o = 1 := rfl

count_steps isVarHeaded ProofForm.and ProofForm.pair proofForm isDroppedCode isKeptCode isProofCode isRecHeaded Tm.isVar0 uLvl?
  cEmptyLvl? cUnitLvl? finStepLvl? finLvls? finIndex?
  isShaped isNormTy isTypeVar isFixedLine holdsType EShape.isUnit EShape.hasProof EShape.agrees EShape.hasFin EShape.hasErased
  EShape.hasErasedInput dflt

/-- Takes both branches of each `&&` and `||`, then `omega`. -/
local macro "both_branches" : tactic => `(tactic|
  (try simp only [Bool.cond_eq_ite]
   (repeat' split) <;> omega))

local macro "head_node" : tactic => `(tactic|
  first | exact True.intro | (unfold_steps; simp only [Tm.size]; use_bounds []; omega))

theorem isVarHeaded_steps_le {d n : Nat} (t : Tm d n) : isVarHeaded.steps t ≤ t.size := by
  induction t using Tm.rec (motive_1 := fun {_ _} _ => True)
  each_node head_node

theorem isRecHeaded_steps_le {d n : Nat} (t : Tm d n) : isRecHeaded.steps t ≤ t.size := by
  induction t using Tm.rec (motive_1 := fun {_ _} _ => True)
  each_node head_node

theorem proofForm_steps_le {d n : Nat} (t : Tm d n) : ∀ (keep : Bool) (k : Nat), proofForm.steps keep k t ≤ 3 * t.size := by
  induction t using Tm.rec (motive_1 := fun {_ _} _ => True)
  each_node first
    | exact True.intro
    | (intro keep k; unfold_steps; simp only [Tm.size, ProofForm.and.steps, ProofForm.pair.steps]; use_bounds [isVarHeaded_steps_le]; try simp only [Tm.size] at *
       both_branches)

theorem _root_.Feijoa.Syntax.Tm.size_pos {d n : Nat} (t : Tm d n) : 0 < t.size := by
  cases t <;> exact Nat.succ_pos _

theorem isKeptCode_steps_le {d n : Nat} (t : Tm d n) : isKeptCode.steps t ≤ 8 * t.size := by
  unfold isKeptCode.steps isDroppedCode.steps
  have := t.size_pos
  use_bounds [proofForm_steps_le]
  both_branches

theorem isProofCode_steps_le {d n : Nat} (t : Tm d n) : isProofCode.steps t ≤ 8 * t.size := by
  unfold isProofCode.steps isDroppedCode.steps
  have := t.size_pos
  use_bounds [proofForm_steps_le]
  both_branches

/-- Whether a type is `Fin i` is seen from a fixed number of nodes. -/
theorem finIndex?_steps_le {d n : Nat} (A : Ty d n) : finIndex?.steps A ≤ 8 := by
  have hu : ∀ {m : Nat} (C : Ty d m), uLvl?.steps C ≤ 1 := fun _ => Nat.le_refl 1
  have hz : ∀ {m : Nat} (z : Tm d m), cEmptyLvl?.steps z ≤ 1 := fun _ => Nat.le_refl 1
  have h1 : ∀ {m : Nat} (z : Tm d m), cUnitLvl?.steps z ≤ 1 := fun _ => Nat.le_refl 1
  have hv : ∀ {m : Nat} (z : Tm d m), Tm.isVar0.steps z ≤ 1 := fun z => by
    unfold Tm.isVar0.steps; (repeat' split) <;> omega
  have hs : ∀ {m : Nat} (s : Tm d m), finStepLvl?.steps s ≤ 3 := fun s => by
    unfold finStepLvl?.steps; (repeat' split) <;> use_bounds [] <;> omega
  unfold finIndex?.steps; split
  · unfold finLvls?.steps Option.map.steps; dsimp only; (repeat' split) <;> use_bounds [] <;> omega
  · omega

theorem isShaped_steps_le {d n : Nat} (A : Ty d n) : isShaped.steps A ≤ 10 * A.size := by
  induction A using Ty.rec (motive_2 := fun {_ _} _ => True)
  each_node first
    | exact True.intro
    | (unfold_steps; simp only [Ty.size]; try simp only [isSome_steps]
       use_bounds [isVarHeaded_steps_le, isRecHeaded_steps_le, isProofCode_steps_le, finIndex?_steps_le]; both_branches)

theorem isNormTy_steps_le (fin : Bool) {d n : Nat} (A : Ty d n) : isNormTy.steps fin A ≤ 20 * A.size := by
  induction A using Ty.rec (motive_2 := fun {_ _} _ => True)
  each_node first
    | exact True.intro
    | (unfold_steps; try simp only [isSome_steps, isNone_steps]
       use_bounds [isShaped_steps_le, finIndex?_steps_le]; simp only [Ty.size] at *; both_branches)

theorem isTypeVar_steps_le {d n : Nat} (t : Tm d n) : isTypeVar.steps t ≤ t.size := by
  induction t using Tm.rec (motive_1 := fun {_ _} _ => True)
  each_node head_node

theorem isFixedLine_steps_le {d n : Nat} (A : Ty d n) : isFixedLine.steps A ≤ 10 * A.size := by
  induction A using Ty.rec (motive_2 := fun {_ _} _ => True)
  each_node first
    | exact True.intro
    | (unfold_steps; simp only [Ty.size]; try simp only [isSome_steps]
       use_bounds [isTypeVar_steps_le, isRecHeaded_steps_le, isProofCode_steps_le, finIndex?_steps_le]; both_branches)

theorem holdsType_steps_le {d n : Nat} (A : Ty d n) : holdsType.steps A ≤ A.size := by
  induction A using Ty.rec (motive_2 := fun {_ _} _ => True)
  each_node first | exact True.intro | (unfold_steps; simp only [Ty.size]; use_bounds []; both_branches)

theorem EShape.isUnit_steps_le (s : EShape) : isUnit.steps s ≤ s.size := by
  induction s <;> unfold_steps <;> simp only [size] <;> use_bounds [] <;> omega

theorem EShape.hasProof_steps_le (s : EShape) : hasProof.steps s ≤ s.size := by
  induction s <;> unfold_steps <;> simp only [size] <;> use_bounds [] <;> both_branches

theorem EShape.agrees_steps_le (s : EShape) :
    ∀ (inPart : Bool) (s' : EShape), agrees.steps inPart s s' ≤ s.size + s'.size + 1 := by
  induction s <;> intro inPart s' <;> cases s' <;> unfold_steps <;> use_bounds [isUnit_steps_le] <;>
    simp only [size] at * <;> both_branches

theorem EShape.hasFin_steps_le (s : EShape) : hasFin.steps s ≤ s.size := by
  induction s <;> unfold_steps <;> simp only [size] <;> use_bounds [] <;> both_branches

theorem EShape.hasErased_steps_le (s : EShape) : hasErased.steps s ≤ s.size := by
  induction s <;> unfold_steps <;> simp only [size] <;> use_bounds [] <;> both_branches

theorem EShape.hasErasedInput_steps_le (s : EShape) : hasErasedInput.steps s ≤ s.size := by
  induction s <;> unfold_steps <;> simp only [size] <;> use_bounds [hasErased_steps_le] <;> both_branches

/-- The number of nodes of a run-time type. -/
def IRTy.size : IRTy → Nat
  | .unit | .bool | .nat => 1
  | .list A => A.size + 1
  | .pair A B | .sum A B | .arr A B => A.size + B.size + 1

theorem dflt_steps_le (T : IRTy) : ∀ {Γ : List IRTy}, dflt.steps (Γ := Γ) T ≤ T.size := by
  induction T <;> intro Γ <;> unfold_steps <;> simp only [IRTy.size] <;> use_bounds [] <;> both_branches

end Feijoa.Extract
