import Feijoa.Cost.LeftOut
import Feijoa.Extract.Residualize.Recast

/-!
# What it costs to get from one form of a value to another (`Feijoa.Cost.Recast`)

Where a value has one form and its user wants another, the extractor asks `EShape.recast` for the program that converts
it (`docs/design/extraction.md`, "One type in two forms").

- `EShape.recast_loopFree` is about the program: a conversion has no loop and calls no function, so to run it takes a
  number of steps that depends on the two shapes only, and it is at most linear in their size. A conversion of a whole
  list inside a loop made programs a thousand times slower, and this rules it out.
- `EShape.recast_steps_le` is about the extractor: finding the conversion takes a number of steps that is at most
  quadratic in the size of the two shapes. It is quadratic because the shapes are compared again at each level.
-/

namespace Feijoa.Extract

count_steps Option.getD IRTy.same EShape.toIR EShape.size EShape.unitValue EShape.sigParts EShape.fstOf EShape.sndOf
  EShape.pairOf SomeExpr.at Recast.part Recast.itemTy Recast.item Recast.sum Recast.sigma EShape.recast

theorem EShape.size_pos (s : EShape) : 0 < s.size := by cases s <;> exact Nat.succ_pos _

theorem EShape.toIR_pair {s1 s2 : EShape} {T1 T2 : IRTy} (h : (EShape.sigB s1 s2).toIR = some (.pair T1 T2)) :
    s1.toIR = some T1 ∧ s2.toIR = some T2 := by
  simp only [toIR] at h
  split at h
  · next h1 h2 => cases h; exact ⟨h1, h2⟩
  · cases h

theorem EShape.toIR_steps_le (s : EShape) : toIR.steps s ≤ 3 * s.size := by
  induction s <;> unfold_steps <;> simp only [size] <;> use_bounds [] <;> first
    | omega
    | (unfold Option.getD.steps; (repeat' split) <;> omega)

theorem EShape.size_steps_le (s : EShape) : size.steps s ≤ s.size := by
  induction s <;> unfold_steps <;> simp only [size] <;> use_bounds [] <;> omega

theorem EShape.unitValue_steps_le (s : EShape) : ∀ (Γ : List IRTy), unitValue.steps Γ s ≤ 4 * s.size := by
  induction s <;> intro Γ <;> unfold_steps <;> simp only [size] <;> use_bounds [toIR_steps_le] <;> (repeat' split) <;>
    (try use_bounds []) <;> omega

theorem IRTy.same_steps_le (A : IRTy) : ∀ B, same.steps A B ≤ B.size := by
  induction A <;> intro B <;> cases B <;> unfold_steps <;> simp only [IRTy.size] <;> use_bounds [] <;> (repeat' split) <;>
    omega

theorem EShape.itemTy_size_le (s : EShape) : (Recast.itemTy s).size ≤ s.size := by
  unfold Recast.itemTy
  induction s with
  | erased | unit | proof | bool | nat | fin => exact Nat.le_refl _
  | list s ih => exact Nat.succ_le_succ ih
  | sum s1 s2 ih1 ih2 => exact Nat.succ_le_succ (Nat.add_le_add ih1 ih2)
  | sigL s ih | sigR s ih | piDrop s ih => exact Nat.le_succ_of_le ih
  | sigB s1 s2 ih1 ih2 | piKeep s1 s2 ih1 ih2 =>
      simp only [toIR, size]
      cases h1 : s1.toIR <;> cases h2 : s2.toIR <;>
        simp only [h1, h2, Option.getD_some, Option.getD_none, IRTy.size] at * <;> omega

theorem EShape.toIR_size_le {s : EShape} {T : IRTy} (h : s.toIR = some T) : T.size ≤ s.size := by
  have := s.itemTy_size_le
  simpa only [Recast.itemTy, h, Option.getD_some] using this

theorem itemTy_steps_le (s : EShape) : Recast.itemTy.steps s ≤ 3 * s.size + 2 := by
  unfold Recast.itemTy.steps Option.getD.steps
  use_bounds [EShape.toIR_steps_le]
  (repeat' split) <;> omega

theorem SomeExpr.at_steps_le {Γ : List IRTy} (T : IRTy) (e : SomeExpr Γ) : SomeExpr.at.steps T e ≤ T.size + 1 := by
  obtain ⟨T', e⟩ := e
  exact Nat.succ_le_succ (T'.same_steps_le T)

/-- `r` takes at most `m` steps for each node of the two shapes. -/
def Recast.StepsLe (m : Nat) (r : EShape → EShape → IRTy → List IRTy → Nat) : Prop :=
  ∀ (s s' : EShape) {T : IRTy}, s.toIR = some T → ∀ Γ, r s s' T Γ ≤ m * s.size + m * s'.size

namespace Recast

variable {m : Nat} (r : Recast) {r_steps : EShape → EShape → IRTy → List IRTy → Nat} (hr : StepsLe m r_steps)

include hr

theorem part_steps_le {s s' : EShape} {Γ : List IRTy} {e : Option (SomeExpr Γ)}
    (he : ∀ T e0, e = some ⟨T, e0⟩ → s.toIR.isSome = true → s.toIR = some T) :
    part.steps r r_steps s s' e ≤ m * s.size + m * s'.size + 3 * s.size + 4 * s'.size + 1 := by
  unfold part.steps
  use_bounds [EShape.toIR_steps_le, EShape.unitValue_steps_le]
  split
  · omega
  · omega
  · next h => have := hr _ s' (he _ _ rfl (by simp only [h, Option.isSome_some])) Γ; omega

theorem item_steps_le (s s' : EShape) (Γ : List IRTy) :
    item.steps r r_steps s s' (itemTy s) Γ ≤ m * s.size + m * s'.size + 3 * s.size + 11 * s'.size + 4 := by
  unfold item.steps
  have h0 := s'.itemTy_size_le
  have h1 := itemTy_steps_le s'
  have h2 := fun Δ (e : SomeExpr Δ) => SomeExpr.at_steps_le (itemTy s') e
  use_bounds [EShape.toIR_steps_le, EShape.unitValue_steps_le]
  split
  · have := h2 (itemTy s :: Γ) ⟨.unit, .unitLit⟩; omega
  · split
    · split
      · omega
      · have := h2 _ ‹_›; omega
    · next T h =>
        have h3 := hr _ s' (show s.toIR = some (itemTy s) by simp only [itemTy, h, Option.getD_some]) Γ
        split
        · omega
        · have := h2 _ ‹_›; omega

theorem sum_steps_le (s1 s2 s' : EShape) {T : IRTy} (hT : (EShape.sum s1 s2).toIR = some T) (Γ : List IRTy) :
    sum.steps r r_steps s1 s2 s' T Γ ≤ (m + 64) * (EShape.sum s1 s2).size + (m + 64) * s'.size := by
  cases hT
  unfold sum.steps
  simp only [EShape.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
  cases s' with
  | sum s1' s2' =>
      have h1 := item_steps_le r hr s1 s1' (.sum (itemTy s1) (itemTy s2) :: Γ)
      have h2 := item_steps_le r hr s2 s2' (.sum (itemTy s1) (itemTy s2) :: Γ)
      have h3 := itemTy_steps_le s1'
      have h4 := itemTy_steps_le s2'
      simp only [EShape.size, Nat.mul_add, Nat.mul_one]
      simp only [itemTy] at h1 h2 h3 h4 ⊢
      generalize r.item s1 s1' _ _ = o1
      generalize r.item s2 s2' _ _ = o2
      cases o1 <;> cases o2 <;> dsimp only <;> omega
  | _ => dsimp only; omega

theorem sigma_steps_le (s s' : EShape) {T : IRTy} (hT : s.toIR = some T) (Γ : List IRTy) :
    sigma.steps r r_steps s s' T Γ ≤ (m + 64) * s.size + (m + 64) * s'.size := by
  unfold sigma.steps
  have hs {s s1 s2 : EShape} (h : s.sigParts = some (s1, s2)) :
      m * s1.size + m * s2.size ≤ m * s.size ∧ s1.size + s2.size ≤ s.size + 1 := by
    cases s <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    all_goals
      obtain ⟨rfl, rfl⟩ := h
      simp only [EShape.size, Nat.mul_add, Nat.mul_one]
      constructor <;> omega
  simp only [Nat.add_mul]
  have := s.size_pos
  simp only [EShape.sigParts.steps, EShape.fstOf.steps, EShape.sndOf.steps, EShape.pairOf.steps]
  split
  · next s1 s2 s1' s2' hp hp' =>
      have h1 := part_steps_le r hr (s := s1) (s' := s1') (e := s.fstOf ⟨T, .var (Γ := T :: Γ) .here⟩) fun T1 e1 he _ => by
        cases s <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
        all_goals obtain ⟨rfl, rfl⟩ := hp
        · cases he; exact hT
        · cases he
        · cases T <;> cases he
          exact (EShape.toIR_pair hT).1
      have h2 := part_steps_le r hr (s := s2) (s' := s2') (e := s.sndOf ⟨T, .var (Γ := T :: Γ) .here⟩) fun T1 e1 he _ => by
        cases s <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
        all_goals obtain ⟨rfl, rfl⟩ := hp
        · cases he
        · cases he; exact hT
        · cases T <;> cases he
          exact (EShape.toIR_pair hT).2
      have := hs hp
      have := hs hp'
      omega
  · omega

end Recast

theorem EShape.recast_steps_le_fuel : ∀ fuel, Recast.StepsLe (66 * fuel + 2) (EShape.recast.steps fuel)
  | 0 => by
      intro s s' T hT Γ
      have := s.size_pos
      unfold_steps; omega
  | fuel + 1 => by
      intro s s' T hT Γ
      have ih := EShape.recast_steps_le_fuel fuel
      have key {x : Nat} (hx : x ≤ (66 * fuel + 2 + 64) * s.size + (66 * fuel + 2 + 64) * s'.size) :
          EShape.agrees.steps false s s' + x + 1 ≤ (66 * (fuel + 1) + 2) * s.size + (66 * (fuel + 1) + 2) * s'.size := by
        have h (a : Nat) : (66 * (fuel + 1) + 2) * a = (66 * fuel + 2 + 64) * a + 2 * a := by
          rw [← Nat.add_mul]; exact congrArg (· * a) (by omega)
        have h1 := s.agrees_steps_le false s'
        have h2 := s'.size_pos
        have h3 := s.size_pos
        rw [h, h]; omega
      unfold_steps
      split
      · exact key (Nat.zero_le _)
      · split
        · exact key (Recast.sum_steps_le (EShape.recast fuel) ih _ _ s' hT Γ)
        · exact key (Recast.sigma_steps_le (EShape.recast fuel) ih s s' hT Γ)

/-- With the fuel that `LowerRes.retype` gives, the steps are at most quadratic in the sizes of the shapes. -/
theorem EShape.recast_steps_le (s s' : EShape) {T : IRTy} (hT : s.toIR = some T) (Γ : List IRTy) :
    recast.steps s.size s s' T Γ ≤ (66 * s.size + 2) * (s.size + s'.size) := by
  rw [Nat.mul_add]; exact EShape.recast_steps_le_fuel s.size s s' hT Γ

/-! ## The conversion itself -/

/-- The number of nodes of an expression without loops and calls, or `none` if it has one. Such an expression runs each
    of its nodes at most once. -/
def IRExpr.loopFree : {Γ : List IRTy} → {A : IRTy} → IRExpr Γ A → Option Nat
  | _, _, .var _ | _, _, .unitLit | _, _, .bLit _ | _, _, .nLit _ | _, _, .nil => some 1
  | _, _, .succ e | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e | _, _, .lam e => do some ((← e.loopFree) + 1)
  | _, _, .pair a b | _, _, .cons a b | _, _, .letIn a b => do some ((← a.loopFree) + (← b.loopFree) + 1)
  | _, _, .sumCase a b c | _, _, .ite a b c | _, _, .natCase a b c | _, _, .listCase a b c => do
      some ((← a.loopFree) + (← b.loopFree) + (← c.loopFree) + 1)
  | _, _, .natOp _ _ _ | _, _, .natFold _ _ _ | _, _, .natFoldFun _ _ _ | _, _, .natFoldStop _ _ _
  | _, _, .listFold _ _ _ | _, _, .listFoldFun _ _ _ | _, _, .listFoldStop _ _ _ | _, _, .app _ _ => none

/-- The expression has no loop and no call, and at most `k` nodes. -/
def IRExpr.LoopFree {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (k : Nat) : Prop := ∃ n, e.loopFree = some n ∧ n ≤ k

theorem EShape.unitValue_loopFree (s : EShape) :
    ∀ {Γ : List IRTy} {T : IRTy} {e : IRExpr Γ T}, s.unitValue Γ = some ⟨T, e⟩ → e.LoopFree s.size := by
  induction s with
  | unit | proof => intro Γ T e h; cases h; exact ⟨1, rfl, Nat.le_refl _⟩
  | sigL s ih | sigR s ih | piDrop s ih =>
      intro Γ T e h
      obtain ⟨n, h1, h2⟩ := ih h
      exact ⟨n, h1, Nat.le_succ_of_le h2⟩
  | sigB s1 s2 ih1 ih2 =>
      intro Γ T e h
      unfold unitValue at h
      split at h
      · next h1 h2 =>
          cases h
          obtain ⟨n1, e1, l1⟩ := ih1 h1
          obtain ⟨n2, e2, l2⟩ := ih2 h2
          exact ⟨n1 + n2 + 1, by simp only [IRExpr.loopFree, e1, e2]; rfl, by simp only [size]; omega⟩
      · cases h
  | piKeep s1 s2 _ ih2 =>
      intro Γ T e h
      unfold unitValue at h
      split at h
      · cases h
      · split at h
        · next h2 =>
            cases h
            obtain ⟨n2, e2, l2⟩ := ih2 h2
            exact ⟨n2 + 1, by simp only [IRExpr.loopFree, e2]; rfl, by simp only [size]; omega⟩
        · cases h
  | _ => intro Γ T e h; cases h

theorem SomeExpr.at_loopFree {Γ : List IRTy} {T T' : IRTy} {e : IRExpr Γ T'} {c : IRExpr Γ T} {k : Nat}
    (h : SomeExpr.at T ⟨T', e⟩ = some c) (he : e.LoopFree k) : c.LoopFree k := by
  unfold SomeExpr.at at h
  dsimp only at h
  generalize T'.same T = o at h
  cases o with
  | none => cases h
  | some p => obtain ⟨rfl⟩ := p; cases h; exact he

/-- Each conversion that `r` finds is free of loops, and at most linear in the two shapes. -/
def Recast.LoopFree (r : Recast) : Prop :=
  ∀ {s s' : EShape} {T : IRTy} {Γ : List IRTy} {T' : IRTy} {c : IRExpr (T :: Γ) T'},
    r s s' T Γ = some ⟨T', c⟩ → c.LoopFree (8 * (s.size + s'.size))

namespace Recast

variable {r : Recast} (hr : r.LoopFree)

include hr

theorem part_loopFree {s s' : EShape} {Γ : List IRTy} {o : Option (SomeExpr Γ)}
    (ho : ∀ T0 e0, o = some ⟨T0, e0⟩ → e0.LoopFree 2) {T : IRTy} {e : IRExpr Γ T}
    (h : r.part s s' o = some ⟨T, e⟩) : e.LoopFree (8 * (s.size + s'.size) + 3) := by
  unfold part at h
  split at h
  · obtain ⟨n, h1, h2⟩ := s'.unitValue_loopFree h
    exact ⟨n, h1, by omega⟩
  · cases h
  · split at h
    · cases h
    · next hc =>
        cases h
        obtain ⟨n1, e1, l1⟩ := ho _ _ rfl
        obtain ⟨n2, e2, l2⟩ := hr hc
        exact ⟨n1 + n2 + 1, by simp only [IRExpr.loopFree, e1, e2]; rfl, by omega⟩

theorem item_loopFree {s s' : EShape} {T : IRTy} {Γ : List IRTy} {c : IRExpr (T :: Γ) (itemTy s')}
    (h : r.item s s' T Γ = some c) : c.LoopFree (8 * (s.size + s'.size)) := by
  have hp := s.size_pos
  unfold item at h
  split at h
  · exact SomeExpr.at_loopFree h ⟨1, rfl, by omega⟩
  · split at h
    · split at h
      · cases h
      · next hu =>
          obtain ⟨n, h1, h2⟩ := s'.unitValue_loopFree hu
          exact SomeExpr.at_loopFree h ⟨n, h1, by omega⟩
    · split at h
      · cases h
      · next hc => exact SomeExpr.at_loopFree h (hr hc)

theorem sum_loopFree {s1 s2 s' : EShape} {T : IRTy} {Γ : List IRTy} {T' : IRTy} {c : IRExpr (T :: Γ) T'}
    (h : r.sum s1 s2 s' T Γ = some ⟨T', c⟩) : c.LoopFree (8 * ((EShape.sum s1 s2).size + s'.size)) := by
  unfold sum at h
  split at h
  · split at h
    · next h1 h2 =>
        cases h
        obtain ⟨n1, e1, l1⟩ := item_loopFree hr h1
        obtain ⟨n2, e2, l2⟩ := item_loopFree hr h2
        refine ⟨n1 + 1 + (n2 + 1) + 1 + 1, by simp only [IRExpr.loopFree, e1, e2]; rfl, ?_⟩
        simp only [EShape.size]; omega
    · cases h
  · cases h

theorem sigma_loopFree {s s' : EShape} {T : IRTy} {Γ : List IRTy} {T' : IRTy} {c : IRExpr (T :: Γ) T'}
    (h : r.sigma s s' T Γ = some ⟨T', c⟩) : c.LoopFree (8 * (s.size + s'.size)) := by
  have hs {s s1 s2 : EShape} (h : s.sigParts = some (s1, s2)) : s1.size + s2.size ≤ s.size ∧
      ∀ {T : IRTy} {Γ : List IRTy}, (∀ T0 e0, s.fstOf (Γ := T :: Γ) ⟨T, .var .here⟩ = some ⟨T0, e0⟩ → e0.LoopFree 2) ∧
        ∀ T0 e0, s.sndOf (Γ := T :: Γ) ⟨T, .var .here⟩ = some ⟨T0, e0⟩ → e0.LoopFree 2 := by
    cases s <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    all_goals
      obtain ⟨rfl, rfl⟩ := h
      simp only [EShape.size]
      refine ⟨by omega, fun {T Γ} => ⟨fun T0 e0 h0 => ?_, fun T0 e0 h0 => ?_⟩⟩
    all_goals first
      | (cases h0; exact ⟨1, rfl, by omega⟩)
      | (cases T <;> cases h0; exact ⟨2, rfl, Nat.le_refl _⟩)
      | cases h0
  unfold sigma at h
  split at h
  · next s1 s2 s1' s2' hp hp' =>
      obtain ⟨l1, ho⟩ := hs hp
      have h1 := fun T1 e1 => part_loopFree (T := T1) (e := e1) hr (s := s1) (s' := s1') (ho (T := T) (Γ := Γ)).1
      have h2 := fun T1 e1 => part_loopFree (T := T1) (e := e1) hr (s := s2) (s' := s2') (ho (T := T) (Γ := Γ)).2
      generalize r.part s1 s1' (s.fstOf ⟨T, .var .here⟩) = o1 at h h1
      generalize r.part s2 s2' (s.sndOf ⟨T, .var .here⟩) = o2 at h h2
      cases s' <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp'
      · obtain ⟨rfl, rfl⟩ := hp'
        obtain ⟨n, e, l⟩ := h1 _ _ h
        exact ⟨n, e, by simp only [EShape.size] at *; omega⟩
      · obtain ⟨rfl, rfl⟩ := hp'
        obtain ⟨n, e, l⟩ := h2 _ _ h
        exact ⟨n, e, by simp only [EShape.size] at *; omega⟩
      · obtain ⟨rfl, rfl⟩ := hp'
        cases o1 with
        | none => cases h
        | some o1 =>
            cases o2 with
            | none => cases h
            | some o2 =>
                cases h
                obtain ⟨n1, e1, l1'⟩ := h1 _ _ rfl
                obtain ⟨n2, e2, l2'⟩ := h2 _ _ rfl
                exact ⟨n1 + n2 + 1, by simp only [IRExpr.loopFree, e1, e2]; rfl, by simp only [EShape.size] at *; omega⟩
  · cases h

end Recast

/-- A conversion has no loop and no call, and its size is at most linear in the two shapes. -/
theorem EShape.recast_loopFree : ∀ (fuel : Nat), (EShape.recast fuel).LoopFree
  | 0 => fun h => nomatch h
  | fuel + 1 => by
      have ih : (EShape.recast fuel).LoopFree := EShape.recast_loopFree fuel
      rename_i s _ _ _ _ _
      intro h
      unfold EShape.recast at h
      split at h
      · cases h
        have := s.size_pos
        exact ⟨1, rfl, by omega⟩
      · split at h
        · exact Recast.sum_loopFree ih h
        · exact Recast.sigma_loopFree ih h

end Feijoa.Extract
