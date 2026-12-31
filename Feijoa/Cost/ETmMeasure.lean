import Feijoa.Frontend.Surface.ElabIR.Ops
import Feijoa.Frontend.Surface.Validate.Size

/-!
# `ETm` Node Measure & Structural Substitution /Occurs-Check Bounds (`Feijoa.Cost.ETmMeasure`)

Proves structural invariants of `ETm.size` and `ETm.occursMeta` over `ETm.{tshift,dshift,tsubst1}`
using `@ETm.rec` so every 52-constructor traversal proof stays ~10–35 lines (issue #141):
- `occursMeta_tshift`, `occursMeta_dshift`, `occursMeta_tsubst1`
- `size_tshift`, `size_dshift`, `size_tsubst1_le`

Depends only on `Feijoa.Frontend.Surface.ElabIR.Ops` and `Validate/Size.lean`, allowing `FeijoaCost` to
compile in parallel with `Zonk`, `Emit`, `Unify`, and `Elab`.
-/

namespace Feijoa.Frontend.Surface

theorem occursMeta_tshift (id : Nat) (t : ETm) :
    ∀ (c k : Nat), (t.tshift c k).occursMeta id = t.occursMeta id := by
  apply @ETm.rec
    (motive_1 := fun t => ∀ (c k : Nat), (t.tshift c k).occursMeta id = t.occursMeta id)
    (motive_2 := fun ts => ∀ (c k : Nat),
      ETm.occursMetaList (ETm.tshiftList ts c k) id = ETm.occursMetaList ts id) <;>
  · intros
    dsimp only [ETm.tshift, ETm.tshiftList, ETm.occursMeta, ETm.occursMetaList]
    try simp only [*]

theorem occursMeta_dshift (id : Nat) (t : ETm) :
    ∀ (c k : Nat), (t.dshift c k).occursMeta id = t.occursMeta id := by
  apply @ETm.rec
    (motive_1 := fun t => ∀ (c k : Nat), (t.dshift c k).occursMeta id = t.occursMeta id)
    (motive_2 := fun ts => ∀ (c k : Nat),
      ETm.occursMetaList (ETm.dshiftList ts c k) id = ETm.occursMetaList ts id) <;>
  · intros
    dsimp only [ETm.dshift, ETm.dshiftList, ETm.occursMeta, ETm.occursMetaList]
    try simp only [*]

private def SubstNoMeta (id : Nat) (t : ETm) : Prop :=
  ∀ (c : Nat) (val : ETm), t.occursMeta id = false → val.occursMeta id = false →
    (t.tsubst1 c val).occursMeta id = false

private def SubstNoMetaList (id : Nat) (ts : List ETm) : Prop :=
  ∀ (c : Nat) (val : ETm), ETm.occursMetaList ts id = false → val.occursMeta id = false →
    ETm.occursMetaList (ETm.tsubst1List ts c val) id = false

theorem occursMeta_tsubst1 (id : Nat) (t : ETm) (c : Nat) (val : ETm)
    (ht : t.occursMeta id = false) (hv : val.occursMeta id = false) :
    (t.tsubst1 c val).occursMeta id = false := by
  revert c val ht hv
  change SubstNoMeta id t
  apply @ETm.rec (motive_1 := SubstNoMeta id) (motive_2 := SubstNoMetaList id)
  case lvar =>
    intro idx c val _ hv
    dsimp only [ETm.tsubst1]
    split
    · exact hv
    · split <;> rfl
  all_goals
    intros
    dsimp only [SubstNoMeta, SubstNoMetaList] at *
    intro c val ht hv
    dsimp only [ETm.occursMeta, ETm.occursMetaList] at ht
    try simp only [Bool.or_eq_false_iff] at ht
    dsimp only [ETm.tsubst1, ETm.tsubst1List, ETm.occursMeta, ETm.occursMetaList]
    try simp only [occursMeta_tshift, occursMeta_dshift, Bool.or_false, *]

theorem size_tshift (t : ETm) :
    ∀ (c k : Nat), (t.tshift c k).size = t.size := by
  apply @ETm.rec
    (motive_1 := fun t => ∀ (c k : Nat), (t.tshift c k).size = t.size)
    (motive_2 := fun ts => ∀ (c k : Nat), ETm.sizeList (ETm.tshiftList ts c k) = ETm.sizeList ts) <;>
  · intros
    dsimp only [ETm.tshift, ETm.tshiftList, ETm.size, ETm.sizeList]
    try simp only [*]

theorem size_dshift (t : ETm) :
    ∀ (c k : Nat), (t.dshift c k).size = t.size := by
  apply @ETm.rec
    (motive_1 := fun t => ∀ (c k : Nat), (t.dshift c k).size = t.size)
    (motive_2 := fun ts => ∀ (c k : Nat), ETm.sizeList (ETm.dshiftList ts c k) = ETm.sizeList ts) <;>
  · intros
    dsimp only [ETm.dshift, ETm.dshiftList, ETm.size, ETm.sizeList]
    try simp only [*]

private def SubSizeOk (u : ETm) : Prop :=
  ∀ (c : Nat) (val : ETm), (u.tsubst1 c val).size ≤ u.size + u.countVar c * val.size

private def SubSizeListOk (ts : List ETm) : Prop :=
  ∀ (c : Nat) (val : ETm), ETm.sizeList (ETm.tsubst1List ts c val) ≤
    ETm.sizeList ts + ETm.countVarList ts c * val.size

private theorem pullLeft {u val : ETm} {c rest k : Nat} (hu : SubSizeOk u)
    (h : rest + (u.size + u.countVar c * val.size) ≤ k) :
    (u.tsubst1 c val).size + rest ≤ k := by
  have h1 := Nat.add_le_add_right (hu c val) rest
  omega

theorem size_tsubst1_le (t : ETm) (c : Nat) (val : ETm) :
    (t.tsubst1 c val).size ≤ t.size + t.countVar c * val.size := by
  revert c val
  change SubSizeOk t
  apply @ETm.rec (motive_1 := SubSizeOk) (motive_2 := SubSizeListOk)
  case lvar =>
    intro idx c val
    dsimp only [ETm.tsubst1, ETm.countVar]
    cases (idx == c) with
    | true => simp only [↓reduceIte, ETm.size, Nat.one_mul]; omega
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
        split <;> simp only [ETm.size, Nat.le_refl]
  case nil =>
    intro c val
    dsimp only [ETm.tsubst1List, ETm.sizeList, ETm.countVarList]
    omega
  case cons =>
    intro u us ihu ihus c val
    have h1 := ihu c val
    have h2 := ihus c val
    dsimp only [ETm.tsubst1List, ETm.sizeList, ETm.countVarList]
    simp only [Nat.add_mul]
    omega
  case emeta =>
    intro mid ds ts ihts c val
    have h1 := ihts c val
    dsimp only [ETm.tsubst1, ETm.size, ETm.countVar]
    omega
  all_goals
    intros
    unfold SubSizeOk
    intro c val
    dsimp only [ETm.tsubst1, ETm.size, ETm.countVar]
    try simp only [Nat.add_assoc]
    repeat (with_reducible apply pullLeft (by assumption); try simp only [Nat.add_assoc])
    try simp only [size_tshift]
    try simp only [size_dshift]
    try simp only [Nat.add_mul]
    omega

end Feijoa.Frontend.Surface
