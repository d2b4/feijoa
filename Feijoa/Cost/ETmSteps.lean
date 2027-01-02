import Feijoa.Cost.ETmMeasure
import Feijoa.Cost.Lists

/-!
# The steps of substitution in the elaborator's terms (`Feijoa.Cost.ETmSteps`)

- `ETm.tshift_steps_le`, `ETm.dshift_steps_le`: a shift is linear.
- `ETm.tsubst1_steps_le`: putting `val` in the place of a variable of `t` takes at most
  `t.weight * (11 * val.weight + 6)` steps, because the value is shifted at each binder.
- `ETm.closeLets_steps_le` (#721): the `let`s that were kept are found and closed in one pass.

The elaborator's terms are small enough to write out, so the bounds are in the size written out
(`docs/design/checker-cost.md`, "The rule"). `ETm.size` leaves cofibrations out, which a shift visits, so the
bounds use `ETm.weight`.
-/

namespace Feijoa.Frontend.Surface
/-- The number of nodes of a cofibration. -/
def ECof.size : ECof → Nat
  | .eq _ _ => 1
  | .or a b => a.size + b.size + 1
  | .and a b => a.size + b.size + 1
  | .all a => a.size + 1
mutual
  /-- The weight of a list of terms. -/
  def ETm.weightList (ts : List ETm) : Nat :=
    match ts with
    | [] => 0
    | t :: ts' => t.weight + ETm.weightList ts'
  termination_by structural ts
  /-- `ETm.size` with the nodes of the cofibrations, and the dimensions that a metavariable is applied to. -/
  def ETm.weight (t : ETm) : Nat :=
    match t with
    | .leaf _ => 1
    | .unOp _ a => a.weight + 1
    | .binOp _ a b => a.weight + b.weight + 1
    | .lvar _ => 1
    | .loop _ => 1
    | .squash x y _ => x.weight + y.weight + 1
    | .pi _ _ A B => A.weight + B.weight + 1
    | .sigma _ A B => A.weight + B.weight + 1
    | .pathP _ A a0 a1 => A.weight + a0.weight + a1.weight + 1
    | .cPi _ a b => a.weight + b.weight + 1
    | .cSigma _ a b => a.weight + b.weight + 1
    | .cPathP _ a a0 a1 => a.weight + a0.weight + a1.weight + 1
    | .id A a0 a1 => A.weight + a0.weight + a1.weight + 1
    | .cId a a0 a1 => a.weight + a0.weight + a1.weight + 1
    | .idIn φ p => φ.size + p.weight + 1
    | .quot A _ _ R => A.weight + R.weight + 1
    | .cQuot a _ _ r => a.weight + r.weight + 1
    | .quotEq a0 a1 rel _ => a0.weight + a1.weight + rel.weight + 1
    | .quotTrunc x y p q _ _ => x.weight + y.weight + p.weight + q.weight + 1
    | .pushout A B C f g => A.weight + B.weight + C.weight + f.weight + g.weight + 1
    | .cPushout a b cp f g => a.weight + b.weight + cp.weight + f.weight + g.weight + 1
    | .glueP f g cp _ => f.weight + g.weight + cp.weight + 1
    | .lam _ A b => A.weight + b.weight + 1
    | .plam _ b => b.weight + 1
    | .papp p _ => p.weight + 1
    | .split φ a ψ b => φ.size + a.weight + ψ.size + b.weight + 1
    | .glue φ T e B => φ.size + T.weight + e.weight + B.weight + 1
    | .cGlue φ a e b => φ.size + a.weight + e.weight + b.weight + 1
    | .glueTm φ T e u B a => φ.size + T.weight + e.weight + u.weight + B.weight + a.weight + 1
    | .unglue φ e B g => φ.size + e.weight + B.weight + g.weight + 1
    | .com _ A _ _ φ _ u b => A.weight + φ.size + u.weight + b.weight + 1
    | .fhcom A _ _ φ _ u b => A.weight + φ.size + u.weight + b.weight + 1
    | .coe _ A _ _ b => A.weight + b.weight + 1
    | .coeTrunc _ A _ _ b => A.weight + b.weight + 1
    | .coeId _ A a0 a1 _ _ b => A.weight + a0.weight + a1.weight + b.weight + 1
    | .coeQuot _ A _ _ R _ _ b => A.weight + R.weight + b.weight + 1
    | .coePushout _ A B C f g _ _ b => A.weight + B.weight + C.weight + f.weight + g.weight + b.weight + 1
    | .hcom A _ _ φ _ u b => A.weight + φ.size + u.weight + b.weight + 1
    | .emptyRec _ C u => C.weight + u.weight + 1
    | .boolRec _ C u u0 u1 => C.weight + u.weight + u0.weight + u1.weight + 1
    | .natRec _ C z _ _ s u => C.weight + z.weight + s.weight + u.weight + 1
    | .sumRec _ C _ u0 _ v u => C.weight + u0.weight + v.weight + u.weight + 1
    | .listRec _ C z _ _ _ col xs => C.weight + z.weight + col.weight + xs.weight + 1
    | .s1Rec _ C b _ l sc => C.weight + b.weight + l.weight + sc.weight + 1
    | .truncRec _ C _ f sq sc => C.weight + f.weight + sq.weight + sc.weight + 1
    | .idRec _ _ C A a0 d e => C.weight + A.weight + a0.weight + d.weight + e.weight + 1
    | .quotRec _ C _ f eq tr sc => C.weight + f.weight + eq.weight + tr.weight + sc.weight + 1
    | .pushoutRec _ M _ fl _ fr _ _ fg sc => M.weight + fl.weight + fr.weight + fg.weight + sc.weight + 1
    | .emeta _ ds ts => ds.length + ETm.weightList ts + 1
  termination_by structural t
end

/-! ## Shifting and substitution -/

count_steps EDim.shift ECof.dshift ETm.tshift ETm.dshift ETm.tsubst1
theorem ECof.size_dshift (φ : ECof) (c k : Nat) : (φ.dshift c k).size = φ.size := by
  induction φ generalizing c <;> simp only [ECof.dshift, ECof.size, *]

theorem EDim.shift_steps (r : EDim) (c k : Nat) : EDim.shift.steps r c k = 1 := by cases r <;> rfl

theorem ECof.dshift_steps_le (φ : ECof) (c k : Nat) : ECof.dshift.steps φ c k ≤ 3 * φ.size := by
  induction φ generalizing c <;>
    (unfold_steps; simp only [ECof.size]; use_bounds [EDim.shift_steps]; omega)

theorem ETm.weight_tshift (t : ETm) : ∀ (c k : Nat), (t.tshift c k).weight = t.weight := by
  apply @ETm.rec
    (motive_1 := fun t => ∀ (c k : Nat), (t.tshift c k).weight = t.weight)
    (motive_2 := fun ts => ∀ (c k : Nat), ETm.weightList (ETm.tshiftList ts c k) = ETm.weightList ts) <;>
  · intros
    dsimp only [ETm.tshift, ETm.tshiftList, ETm.weight, ETm.weightList]
    try simp only [*]

theorem ETm.weight_dshift (t : ETm) : ∀ (c k : Nat), (t.dshift c k).weight = t.weight := by
  apply @ETm.rec
    (motive_1 := fun t => ∀ (c k : Nat), (t.dshift c k).weight = t.weight)
    (motive_2 := fun ts => ∀ (c k : Nat), ETm.weightList (ETm.dshiftList ts c k) = ETm.weightList ts) <;>
  · intros
    dsimp only [ETm.dshift, ETm.dshiftList, ETm.weight, ETm.weightList]
    try simp only [List.length_map, ECof.size_dshift, *]

theorem EDim.map_shift_steps (c k : Nat) (ds : List EDim) :
    List.map.steps (fun x => x.shift c k) (fun x => EDim.shift.steps x c k) ds = 2 * ds.length + 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => unfold_steps; rw [ih, List.length_cons]; dsimp only; rw [EDim.shift_steps]; omega

/-- Shifting the variables takes at most three steps for each node. -/
theorem ETm.tshift_steps_le (t : ETm) : ∀ (c k : Nat), tshift.steps t c k + 1 ≤ 3 * t.weight := by
  apply @ETm.rec (motive_1 := fun t => ∀ (c k : Nat), tshift.steps t c k + 1 ≤ 3 * t.weight)
    (motive_2 := fun ts => ∀ (c k : Nat), tshiftList.steps ts c k ≤ 3 * ETm.weightList ts + 1) <;>
  · intros
    unfold_steps
    simp only [ETm.weight, ETm.weightList]
    use_bounds []
    omega

theorem ETm.tshiftList_steps_le : ∀ (ts : List ETm) (c k : Nat), tshiftList.steps ts c k ≤ 3 * ETm.weightList ts + 1
  | [], _, _ => by unfold_steps; omega
  | t :: ts, c, k => by
      have h1 := tshift_steps_le t c k
      have h2 := tshiftList_steps_le ts c k
      unfold_steps
      simp only [ETm.weightList]
      omega

/-- Shifting the dimensions takes at most four steps for each node. -/
theorem ETm.dshift_steps_le (t : ETm) : ∀ (c k : Nat), dshift.steps t c k + 1 ≤ 4 * t.weight := by
  apply @ETm.rec (motive_1 := fun t => ∀ (c k : Nat), dshift.steps t c k + 1 ≤ 4 * t.weight)
    (motive_2 := fun ts => ∀ (c k : Nat), dshiftList.steps ts c k ≤ 4 * ETm.weightList ts + 1) <;>
  · intros
    unfold_steps
    simp only [ETm.weight, ETm.weightList]
    use_bounds [EDim.shift_steps, ECof.dshift_steps_le, EDim.map_shift_steps]
    omega

theorem ETm.dshiftList_steps_le : ∀ (ts : List ETm) (c k : Nat), dshiftList.steps ts c k ≤ 4 * ETm.weightList ts + 1
  | [], _, _ => by unfold_steps; omega
  | t :: ts, c, k => by
      have h1 := dshift_steps_le t c k
      have h2 := dshiftList_steps_le ts c k
      unfold_steps
      simp only [ETm.weightList]
      omega

/-- Substituting for a variable takes, at each node, at most three shifts of the value. -/
theorem ETm.tsubst1_steps_le (t : ETm) (c : Nat) (val : ETm) :
    tsubst1.steps t c val + 1 ≤ t.weight * (11 * val.weight + 6) := by
  revert c val
  apply @ETm.rec
    (motive_1 := fun t => ∀ (c : Nat) (val : ETm), tsubst1.steps t c val + 1 ≤ t.weight * (11 * val.weight + 6))
    (motive_2 := fun ts => ∀ (c : Nat) (val : ETm),
      tsubst1List.steps ts c val ≤ ETm.weightList ts * (11 * val.weight + 6) + 1) <;>
  · intros
    unfold_steps
    simp only [ETm.weight, ETm.weightList, Nat.add_mul, Nat.one_mul]
    use_bounds [ETm.tshift_steps_le, ETm.dshift_steps_le]
    try simp only [ETm.weight_tshift, ETm.weight_dshift] at *
    omega

theorem ETm.tsubst1List_steps_le : ∀ (ts : List ETm) (c : Nat) (val : ETm), tsubst1List.steps ts c val ≤ ETm.weightList ts * (11 * val.weight + 6) + 1
  | [], _, _ => by unfold_steps; omega
  | t :: ts, c, val => by
      have h1 := tsubst1_steps_le t c val
      have h2 := tsubst1List_steps_le ts c val
      unfold_steps
      simp only [ETm.weightList, Nat.add_mul]
      omega

/-! ## The `let`s that were kept (issue #721) -/

count_steps Feijoa.Frontend.nameEq openLetName closeLet ETm.closeLets

/-- Comparing two names stops at the end of the second at the latest. -/
theorem _root_.Feijoa.Frontend.nameEq_steps_le : ∀ x y : Name, nameEq.steps x y ≤ y.length + 1
  | [], [] => Nat.le_refl _
  | [], _ :: _ => by unfold_steps; omega
  | _ :: _, [] => Nat.le_refl _
  | c :: x, d :: y => by
      have := nameEq_steps_le x y
      unfold_steps
      rw [List.length_cons]
      split <;> omega

/-- The parts of a term of core. -/
def ETm.kids : ETm → List ETm
  | .leaf _ | .lvar _ | .loop _ => []
  | .unOp _ a | .plam _ a | .papp a _ | .idIn _ a => [a]
  | .binOp _ a b | .squash a b _ | .pi _ _ a b | .sigma _ a b | .cPi _ a b | .cSigma _ a b | .quot a _ _ b
  | .cQuot a _ _ b | .lam _ a b | .split _ a _ b | .coe _ a _ _ b | .coeTrunc _ a _ _ b | .emptyRec _ a b => [a, b]
  | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .quotEq a b c _ | .glueP a b c _ | .glue _ a b c
  | .cGlue _ a b c | .unglue _ a b c | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c
  | .coeQuot _ a _ _ b _ _ c => [a, b, c]
  | .quotTrunc a b c d _ _ | .coeId _ a b c _ _ d | .natRec _ a b _ _ c d | .sumRec _ a _ b _ c d
  | .listRec _ a b _ _ _ c d | .s1Rec _ a b _ c d | .truncRec _ a _ b c d => [a, b, c, d]
  | .boolRec _ a d b c => [a, b, c, d]
  | .pushout a b c d e | .cPushout a b c d e | .glueTm _ a b c d e | .idRec _ _ a b c d e | .quotRec _ a _ b c d e
  | .pushoutRec _ a _ b _ c _ _ d e => [a, b, c, d, e]
  | .coePushout _ a b c d e _ _ f => [a, b, c, d, e, f]
  | .emeta _ _ ts => ts

/-- `u` is `t` or a part of it. -/
inductive ETm.Within : ETm → ETm → Prop
  | refl (t : ETm) : Within t t
  | kid {u k t : ETm} (hk : k ∈ t.kids) (h : Within u k) : Within u t

theorem closeLet_steps_le {M : Nat} (op : EBinOp) (f v : ETm) (hf : f.weight ≤ M) (hv : v.weight ≤ M) :
    closeLet.steps op f v ≤ M * (22 * M + 17) + 18 := by
  unfold closeLet.steps
  split
  · rename_i A b _ nm _ _
    simp only [ETm.weight] at hf
    have h1 := nameEq_steps_le nm (openLetName true)
    have h2 := nameEq_steps_le nm (openLetName false)
    have h3 := ETm.tsubst1_steps_le b 0 (.binOp .ann v A)
    have h4 := ETm.tsubst1_steps_le b 0 v
    simp only [ETm.weight] at h3
    have h5 := Nat.mul_le_mul (show b.weight ≤ M by omega)
      (show 11 * (v.weight + A.weight + 1) + 6 ≤ 22 * M + 17 by omega)
    have h6 := Nat.mul_le_mul (show b.weight ≤ M by omega) (show 11 * v.weight + 6 ≤ 22 * M + 17 by omega)
    rw [show (openLetName true).length = 6 from rfl] at h1
    rw [show (openLetName false).length = 5 from rfl] at h2
    have h7 : openLetName.steps true = 1 := rfl
    have h8 : openLetName.steps false = 1 := rfl
    repeat' split
    all_goals omega
  · omega

/-- Closing the `let`s that were kept visits each node once. At a `let` it puts a value into a body, and `M` bounds
    the parts of the result, so that takes at most about `22 * M ^ 2` steps. -/
theorem ETm.closeLets_steps_le {M : Nat} (t : ETm) (hM : ∀ u, ETm.Within u t → u.closeLets.weight ≤ M) :
    closeLets.steps t + 1 ≤ t.size * (M * (22 * M + 17) + 21) := by
  revert hM
  have hc := @closeLet_steps_le M
  generalize M * (22 * M + 17) = K at *
  apply @ETm.rec
    (motive_1 := fun t => (∀ u, ETm.Within u t → u.closeLets.weight ≤ M) →
      closeLets.steps t + 1 ≤ t.size * (K + 21))
    (motive_2 := fun ts => (∀ k ∈ ts, ∀ u, ETm.Within u k → u.closeLets.weight ≤ M) →
      closeLetsList.steps ts ≤ ETm.sizeList ts * (K + 21) + 1)
  case nil =>
    intro _
    unfold_steps
    omega
  case emeta =>
    intro _ _ ts h1 h
    have h1 := h1 fun k hk u hu => h u (.kid hk hu)
    unfold_steps
    simp only [ETm.size, Nat.add_mul, Nat.one_mul]
    omega
  case cons =>
    intro t ts h1 h2 h
    have h1 := h1 (h t (.head _))
    have h2 := h2 fun k hk => h k (.tail _ hk)
    unfold_steps
    simp only [ETm.sizeList, Nat.add_mul]
    omega
  case binOp =>
    intro op a b h1 h2 h
    have ha := fun u hu => h u (.kid (k := a) (by simp only [kids, List.mem_cons, true_or]) hu)
    have hb := fun u hu => h u (.kid (k := b) (by simp only [kids, List.mem_cons, true_or, or_true]) hu)
    have h1 := h1 ha
    have h2 := h2 hb
    have h3 := hc op a.closeLets b.closeLets (ha a (.refl _)) (hb b (.refl _))
    unfold_steps
    simp only [ETm.size, Nat.add_mul, Nat.one_mul]
    omega
  all_goals
    intros
    rename_i h
    have h' := fun k hk u hu => h u (.kid (k := k) hk hu)
    simp only [kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
      implies_true] at h'
    try simp +contextual only [h', implies_true, true_implies] at *
    unfold_steps
    simp only [ETm.size, Nat.add_mul, Nat.one_mul]
    omega

theorem ETm.closeLetsList_steps_le {M : Nat} : ∀ (ts : List ETm),
    (∀ t ∈ ts, ∀ u, ETm.Within u t → u.closeLets.weight ≤ M) →
      closeLetsList.steps ts ≤ ETm.sizeList ts * (M * (22 * M + 17) + 21) + 1
  | [], _ => by unfold_steps; omega
  | t :: ts, h => by
      have h1 := closeLets_steps_le t (h t (.head _))
      have h2 := closeLetsList_steps_le ts fun k hk => h k (.tail _ hk)
      unfold_steps
      simp only [ETm.sizeList, Nat.add_mul]
      omega

end Feijoa.Frontend.Surface
