import Feijoa.Cost.LeftOut
import Feijoa.Extract.Residualize.Recast

/-!
# How many steps it takes to get from one form of a value to another (`Feijoa.Cost.Recast`)

Where a value has one form and a function wants another, the extractor asks `EShape.recast` for the program that converts
them (`docs/design/extraction.md`, "One type in two forms"). Finding it takes a number of steps that is at most
quadratic in the size of the two shapes (`EShape.recast_steps_le`). It is quadratic because the shapes are compared again at
each level.
-/

namespace Feijoa.Extract

count_steps Option.getD IRTy.same EShape.toIR EShape.size EShape.unitValue EShape.sigParts EShape.fstOf EShape.sndOf
  EShape.pairOf SomeExpr.at appOf Recast.part Recast.itemTy Recast.item Recast.sum Recast.list Recast.call Recast.pi
  Recast.sigma EShape.recast

theorem EShape.size_pos (s : EShape) : 0 < s.size := by cases s <;> exact Nat.succ_pos _

theorem EShape.toIR_pair {s1 s2 : EShape} {T1 T2 : IRTy} (h : (EShape.sigB s1 s2).toIR = some (.pair T1 T2)) :
    s1.toIR = some T1 ∧ s2.toIR = some T2 := by
  simp only [toIR] at h
  split at h
  · next h1 h2 => cases h; exact ⟨h1, h2⟩
  · cases h

theorem EShape.toIR_arr {s1 s2 : EShape} {T : IRTy} (h : (EShape.piKeep s1 s2).toIR = some T) :
    ∃ T1 T2, T = .arr T1 T2 ∧ s1.toIR = some T1 ∧ s2.toIR = some T2 := by
  simp only [toIR] at h
  split at h
  · next T1 T2 h1 h2 => cases h; exact ⟨T1, T2, rfl, h1, h2⟩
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
  | erased | unit | bool | nat => exact Nat.le_refl _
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

theorem list_steps_le (s1 s' : EShape) {T : IRTy} (hT : (EShape.list s1).toIR = some T) (Γ : List IRTy) :
    list.steps r r_steps s1 s' T Γ ≤ (m + 64) * (EShape.list s1).size + (m + 64) * s'.size := by
  cases hT
  unfold list.steps
  simp only [EShape.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
  cases s' with
  | list s1' =>
      have h1 := item_steps_le r hr s1 s1' (.list (itemTy s1') :: .list (itemTy s1) :: itemTy s1 :: .list (itemTy s1) :: Γ)
      have h3 := itemTy_steps_le s1'
      simp only [EShape.size, Nat.mul_add, Nat.mul_one]
      simp only [itemTy] at h1 h3 ⊢
      generalize r.item s1 s1' _ _ = o1
      cases o1 <;> dsimp only <;> omega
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

theorem pi_steps_le (arg : Option EShape) (s s2 s' : EShape)
    (hs : s = match arg with | none => .piDrop s2 | some s1 => .piKeep s1 s2) {T : IRTy} (hT : s.toIR = some T)
    (Γ : List IRTy) : pi.steps r r_steps arg s2 s' T Γ ≤ (m + 64) * s.size + (m + 64) * s'.size := by
  -- the function at an argument: its steps, and the type of the result
  have h1 : ∀ {Δ : List IRTy} (f : IRExpr Δ T) (u : EShape → Option (SomeExpr Δ)) (u_steps : EShape → Nat) (k : Nat),
      (∀ s1, u_steps s1 ≤ (m + 4) * s1.size + k) →
      call.steps arg ⟨T, f⟩ u u_steps + m * s2.size + 11 * s2.size ≤ (m + 11) * s.size + k ∧
        ∀ T2 e2, call arg ⟨T, f⟩ u = some ⟨T2, e2⟩ → s2.toIR.isSome = true → s2.toIR = some T2 := by
    intro Δ f u u_steps k hu
    subst hs
    cases arg with
    | none =>
        refine ⟨?_, fun T2 e2 he _ => by cases he; exact hT⟩
        simp only [call.steps, EShape.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
    | some s1 =>
        obtain ⟨T1, T2, rfl, hT1, hT2⟩ := EShape.toIR_arr hT
        have h1 := EShape.toIR_size_le hT1
        have h2 := hu s1
        constructor
        · simp only [call.steps, EShape.size, Nat.mul_add, Nat.add_mul, Nat.mul_one] at h2 ⊢
          split
          · omega
          · have := SomeExpr.at_steps_le T1 ‹_›
            simp only [appOf.steps]; omega
        · intro T3 e3 he _
          simp only [call] at he
          split at he
          · cases he
          · simp only [appOf] at he
            split at he
            · cases he; exact hT2
            · cases he
  unfold pi.steps
  have hp := s.size_pos
  cases s' with
  | piDrop s2' =>
      obtain ⟨h2, h3⟩ := h1 (Δ := T :: Γ) (.var .here) (fun s1 => s1.unitValue (T :: Γ))
        (fun s1 => EShape.unitValue.steps (T :: Γ) s1) 0 fun s1 => by
          have := s1.unitValue_steps_le (T :: Γ)
          simp only [Nat.add_mul]; omega
      have h4 := part_steps_le r hr (s' := s2') h3
      simp only [EShape.size, Nat.mul_add, Nat.add_mul, Nat.mul_one] at h2 h4 ⊢
      omega
  | piKeep s1' s2' =>
      dsimp only
      have h5 := s1'.toIR_steps_le
      split
      · simp only [EShape.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
      · next T1' hT1' =>
          obtain ⟨h2, h3⟩ := h1 (Δ := T1' :: T :: Γ) (.var (.there .here)) (fun s1 => r s1' s1 T1' (T :: Γ))
            (fun s1 => r_steps s1' s1 T1' (T :: Γ)) (m * s1'.size) fun s1 => by
              have := hr _ s1 hT1' (T :: Γ)
              simp only [Nat.add_mul]; omega
          have h4 := part_steps_le r hr (s' := s2') h3
          simp only [EShape.size, Nat.mul_add, Nat.add_mul, Nat.mul_one] at h2 h4 ⊢
          omega
  | _ => dsimp only; simp only [EShape.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega

end Recast

theorem EShape.recast_steps_le_fuel : ∀ fuel, Recast.StepsLe (65 * fuel + 1) (EShape.recast.steps fuel)
  | 0 => by
      intro s s' T hT Γ
      have := s.size_pos
      unfold_steps; omega
  | fuel + 1 => by
      intro s s' T hT Γ
      have ih := EShape.recast_steps_le_fuel fuel
      have key {x : Nat} (hx : x ≤ (65 * fuel + 1 + 64) * s.size + (65 * fuel + 1 + 64) * s'.size) :
          EShape.agrees.steps false s s' + x + 1 ≤ (65 * (fuel + 1) + 1) * s.size + (65 * (fuel + 1) + 1) * s'.size := by
        have h (a : Nat) : (65 * (fuel + 1) + 1) * a = (65 * fuel + 1 + 64) * a + a := by
          rw [← Nat.succ_mul]; exact congrArg (· * a) (by omega)
        have h1 := s.agrees_steps_le false s'
        have h2 := s'.size_pos
        rw [h, h]; omega
      unfold_steps
      split
      · exact key (Nat.zero_le _)
      · split
        · exact key (Recast.sum_steps_le (EShape.recast fuel) ih _ _ s' hT Γ)
        · exact key (Recast.list_steps_le (EShape.recast fuel) ih _ s' hT Γ)
        · exact key (Recast.pi_steps_le (EShape.recast fuel) ih none _ _ s' rfl hT Γ)
        · exact key (Recast.pi_steps_le (EShape.recast fuel) ih (some _) _ _ s' rfl hT Γ)
        · exact key (Recast.sigma_steps_le (EShape.recast fuel) ih s s' hT Γ)

/-- With the fuel that `LowerRes.retype` gives, the steps are at most quadratic in the sizes of the shapes. -/
theorem EShape.recast_steps_le (s s' : EShape) {T : IRTy} (hT : s.toIR = some T) (Γ : List IRTy) :
    recast.steps s.size s s' T Γ ≤ (65 * s.size + 1) * (s.size + s'.size) := by
  rw [Nat.mul_add]; exact EShape.recast_steps_le_fuel s.size s s' hT Γ

end Feijoa.Extract
