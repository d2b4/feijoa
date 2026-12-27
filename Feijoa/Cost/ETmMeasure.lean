import Feijoa.Frontend.Surface.ElabIR.Ops

/-!
# `ETm` Node Measure & Structural Substitution /Occurs-Check Bounds (`Feijoa.Cost.ETmMeasure`)

Defines `ETm.size` / `ETm.sizeList` and proves structural invariants over `ETm.{tshift,dshift,tsubst1}`
using `@ETm.rec` so every 52-constructor traversal proof stays ~10–35 lines (issue #141):
- `occursMeta_tshift`, `occursMeta_dshift`, `occursMeta_tsubst1`
- `size_tshift`, `size_dshift`, `size_tsubst1_le`

Depends only on `Feijoa.Frontend.Surface.ElabIR.Ops`, allowing `FeijoaCost` to compile in parallel with
`Zonk`, `Emit`, `Unify`, and `Elab`.
-/

namespace Feijoa.Frontend.Surface

mutual
  /-- The total node count of a list of terms. -/
  def ETm.sizeList (ts : List ETm) : Nat :=
    match ts with
    | [] => 0
    | t :: ts' => t.size + ETm.sizeList ts'
  termination_by structural ts

  /-- The number of `ETm` nodes in a term. Levels, dimensions, cofibrations and names count
      nothing; a variable is one node. -/
  def ETm.size (t : ETm) : Nat :=
    match t with
    | .leaf _ => 1
    | .unOp _ a => a.size + 1
    | .binOp _ a b => a.size + b.size + 1
    | .lvar _ => 1
    | .loop _ => 1
    | .merid a _ => a.size + 1
    | .squash x y _ => x.size + y.size + 1
    | .pi _ _ A B => A.size + B.size + 1
    | .sigma _ A B => A.size + B.size + 1
    | .pathP _ A a0 a1 => A.size + a0.size + a1.size + 1
    | .cPi _ a b => a.size + b.size + 1
    | .cSigma _ a b => a.size + b.size + 1
    | .cPathP _ a a0 a1 => a.size + a0.size + a1.size + 1
    | .id A a0 a1 => A.size + a0.size + a1.size + 1
    | .cId a a0 a1 => a.size + a0.size + a1.size + 1
    | .idIn _ p => p.size + 1
    | .quot A _ _ R => A.size + R.size + 1
    | .cQuot a _ _ r => a.size + r.size + 1
    | .quotEq a0 a1 rel _ => a0.size + a1.size + rel.size + 1
    | .quotTrunc x y p q _ _ => x.size + y.size + p.size + q.size + 1
    | .pushout A B C f g => A.size + B.size + C.size + f.size + g.size + 1
    | .cPushout a b c f g => a.size + b.size + c.size + f.size + g.size + 1
    | .glueP f g c _ => f.size + g.size + c.size + 1
    | .lam _ A body => A.size + body.size + 1
    | .plam _ body => body.size + 1
    | .papp p _ => p.size + 1
    | .split _ t _ u => t.size + u.size + 1
    | .glue _ T e B => T.size + e.size + B.size + 1
    | .cGlue _ t e b => t.size + e.size + b.size + 1
    | .glueTm _ T e t B a => T.size + e.size + t.size + B.size + a.size + 1
    | .unglue _ e B g => e.size + B.size + g.size + 1
    | .com _ A _ _ _ _ t b => A.size + t.size + b.size + 1
    | .fhcom A _ _ _ _ t b => A.size + t.size + b.size + 1
    | .coe _ A _ _ b => A.size + b.size + 1
    | .coeSusp _ A _ _ b => A.size + b.size + 1
    | .coeTrunc _ A _ _ b => A.size + b.size + 1
    | .coeId _ A a0 a1 _ _ b => A.size + a0.size + a1.size + b.size + 1
    | .coeQuot _ A _ _ R _ _ b => A.size + R.size + b.size + 1
    | .coePushout _ A B C f g _ _ b => A.size + B.size + C.size + f.size + g.size + b.size + 1
    | .hcom A _ _ _ _ t b => A.size + t.size + b.size + 1
    | .emptyRec _ C t => C.size + t.size + 1
    | .boolRec _ C t u0 u1 => C.size + t.size + u0.size + u1.size + 1
    | .natRec _ C z _ _ s t => C.size + z.size + s.size + t.size + 1
    | .sumRec _ C _ u _ v t => C.size + u.size + v.size + t.size + 1
    | .listRec _ C z _ _ _ c xs => C.size + z.size + c.size + xs.size + 1
    | .s1Rec _ C b _ l sc => C.size + b.size + l.size + sc.size + 1
    | .suspRec _ C nT sT _ _ m sc => C.size + nT.size + sT.size + m.size + sc.size + 1
    | .truncRec _ C _ f sq sc => C.size + f.size + sq.size + sc.size + 1
    | .idRec _ _ C A a0 d e => C.size + A.size + a0.size + d.size + e.size + 1
    | .quotRec _ C _ f eq tr sc => C.size + f.size + eq.size + tr.size + sc.size + 1
    | .pushoutRec _ M _ fl _ fr _ _ fg sc => M.size + fl.size + fr.size + fg.size + sc.size + 1
    | .emeta _ _ ts => ETm.sizeList ts + 1
  termination_by structural t
end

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
