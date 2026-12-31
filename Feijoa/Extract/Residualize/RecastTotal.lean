import Feijoa.Extract.Residualize.LowerDefs
import Feijoa.Extract.Residualize.Reshape

/-!
# When the conversion between two forms refuses

`LowerRes.retype` refuses a program only if two ways to write one type differ in the data that they keep
(`LowerRes.retype_total`). If they differ only in which proofs hold a unit value, it finds the conversion.
-/

namespace Feijoa.Extract

open Feijoa.Syntax

/-- Every value of the shape is made of unit values, or left out. -/
def EShape.isProof : EShape → Bool
  | .erased | .unit => true
  | .sigL s | .sigR s | .piDrop s | .piKeep _ s => s.isProof
  | .sigB s1 s2 => s1.isProof && s2.isProof
  | .bool | .nat | .sum _ _ | .list _ => false

/-- A pair or a function keeps the parts that its shape says it keeps. `eraseShape` gives only such shapes. -/
def EShape.wf : EShape → Bool
  | .erased | .unit | .bool | .nat => true
  | .sum s1 s2 => s1.wf && s2.wf
  | .list s => s.wf
  | .sigL s | .sigR s | .piDrop s => s.wf && s.toIR.isSome
  | .sigB s1 s2 | .piKeep s1 s2 => s1.wf && s2.wf && s1.toIR.isSome && s2.toIR.isSome

/-- The shapes of the argument and the result of a function. -/
def EShape.piParts : EShape → Option (EShape × EShape)
  | .piDrop s2 => some (.erased, s2)
  | .piKeep s1 s2 => some (s1, s2)
  | _ => none

/-- The two shapes keep the same data, and may differ in which proofs hold a unit value. -/
inductive EShape.Like : EShape → EShape → Prop
  | unit : Like .unit .unit
  | bool : Like .bool .bool
  | nat : Like .nat .nat
  | left {s : EShape} : s.isProof = true → Like .erased s
  | right {s : EShape} : s.isProof = true → Like s .erased
  | sum {s1 s2 s1' s2' : EShape} : Like s1 s1' → Like s2 s2' → Like (.sum s1 s2) (.sum s1' s2')
  | list {s s' : EShape} : Like s s' → Like (.list s) (.list s')
  | sigma {s s' s1 s2 s1' s2' : EShape} : s.sigParts = some (s1, s2) → s'.sigParts = some (s1', s2') →
      Like s1 s1' → Like s2 s2' → Like s s'
  | pi {s s' s1 s2 s1' s2' : EShape} : s.piParts = some (s1, s2) → s'.piParts = some (s1', s2') →
      Like s1 s1' → Like s2 s2' → Like s s'

theorem EShape.unitValue_total : ∀ {s : EShape}, s.wf = true → s.isProof = true → ∀ {T : IRTy}, s.toIR = some T →
    ∀ Γ, ∃ e, s.unitValue Γ = some ⟨T, e⟩ := by
  intro s
  induction s with
  | erased => intro _ _ T hT; cases hT
  | bool | nat | sum _ _ | list _ => intro _ hp; cases hp
  | unit => intro _ _ T hT Γ; cases hT; exact ⟨_, rfl⟩
  | sigL s ih | sigR s ih | piDrop s ih =>
      intro hw hp T hT Γ
      simp only [wf, Bool.and_eq_true] at hw
      exact ih hw.1 hp hT Γ
  | sigB s1 s2 ih1 ih2 =>
      intro hw hp T hT Γ
      simp only [wf, isProof, Bool.and_eq_true] at hw hp
      obtain ⟨⟨⟨hw1, hw2⟩, h1⟩, h2⟩ := hw
      obtain ⟨T1, h1⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨T2, h2⟩ := Option.isSome_iff_exists.mp h2
      simp only [toIR, h1, h2, Option.some.injEq] at hT
      subst hT
      obtain ⟨e1, he1⟩ := ih1 hw1 hp.1 h1 Γ
      obtain ⟨e2, he2⟩ := ih2 hw2 hp.2 h2 Γ
      exact ⟨_, by simp only [unitValue, he1, he2]; rfl⟩
  | piKeep s1 s2 _ ih2 =>
      intro hw hp T hT Γ
      simp only [wf, isProof, Bool.and_eq_true] at hw hp
      obtain ⟨⟨⟨_, hw2⟩, h1⟩, h2⟩ := hw
      obtain ⟨T1, h1⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨T2, h2⟩ := Option.isSome_iff_exists.mp h2
      simp only [toIR, h1, h2, Option.some.injEq] at hT
      subst hT
      obtain ⟨e2, he2⟩ := ih2 hw2 hp h2 (T1 :: Γ)
      exact ⟨_, by simp only [unitValue, h1, he2]; rfl⟩

/-- The conversion from `s` to `s'` exists, with `r` for it. -/
def Recast.TotalAt (r : Recast) (s s' : EShape) : Prop :=
  s.wf = true → s'.wf = true → ∀ {T T' : IRTy}, s.toIR = some T → s'.toIR = some T' →
    ∀ Γ, ∃ c, r s s' T Γ = some ⟨T', c⟩

theorem IRTy.same_self (A : IRTy) : A.same A = some ⟨rfl⟩ := by
  induction A <;> simp only [same, *]

theorem SomeExpr.at_self {Γ : List IRTy} {T : IRTy} (e : IRExpr Γ T) : SomeExpr.at T ⟨T, e⟩ = some e := by
  simp only [SomeExpr.at, IRTy.same_self]

theorem EShape.Like.isProof {s : EShape} (h : EShape.Like s .erased ∨ EShape.Like .erased s) : s.isProof = true := by
  rcases h with h | h <;> cases h <;> first | rfl | assumption | contradiction

theorem EShape.toIR_none {s : EShape} (hw : s.wf = true) (h : s.toIR = none) : s = .erased := by
  cases s <;> simp only [toIR, reduceCtorEq] at h <;> try rfl
  all_goals simp only [wf, Bool.and_eq_true] at hw
  all_goals first
    | (rw [h] at hw; exact absurd hw.2 (by decide))
    | (obtain ⟨⟨_, h1⟩, h2⟩ := hw
       obtain ⟨T1, h1⟩ := Option.isSome_iff_exists.mp h1
       obtain ⟨T2, h2⟩ := Option.isSome_iff_exists.mp h2
       simp only [h1, h2, reduceCtorEq] at h)

namespace Recast

variable {r : Recast}

theorem part_total {s s' : EShape} (hr : r.TotalAt s s') (hl : EShape.Like s s') (hw : s.wf = true) (hw' : s'.wf = true)
    {T' : IRTy} (hT' : s'.toIR = some T') {Γ : List IRTy} {e : Option (SomeExpr Γ)}
    (he : ∀ T, s.toIR = some T → ∃ e0, e = some ⟨T, e0⟩) : ∃ c, r.part s s' e = some ⟨T', c⟩ := by
  unfold part
  cases hT : s.toIR with
  | none =>
      cases EShape.toIR_none hw hT
      exact EShape.unitValue_total hw' (EShape.Like.isProof (.inr hl)) hT' Γ
  | some T =>
      obtain ⟨e0, rfl⟩ := he T hT
      obtain ⟨c, hc⟩ := hr hw hw' hT hT' Γ
      exact ⟨_, by simp only [hc]; rfl⟩

theorem item_total {s s' : EShape} (hr : r.TotalAt s s') (hl : EShape.Like s s') (hw : s.wf = true) (hw' : s'.wf = true)
    (Γ : List IRTy) : ∃ c, r.item s s' (itemTy s) Γ = some c := by
  unfold item
  cases hT' : s'.toIR with
  | none =>
      have h : itemTy s' = .unit := by simp only [itemTy, hT', Option.getD_none]
      rw [h]; exact ⟨_, SomeExpr.at_self _⟩
  | some T' =>
      have h : itemTy s' = T' := by simp only [itemTy, hT', Option.getD_some]
      rw [h]
      cases hT : s.toIR with
      | none =>
          cases EShape.toIR_none hw hT
          obtain ⟨c, hc⟩ := EShape.unitValue_total hw' (EShape.Like.isProof (.inr hl)) hT' (itemTy .erased :: Γ)
          exact ⟨_, by simp only [hc]; exact SomeExpr.at_self _⟩
      | some T =>
          have h : itemTy s = T := by simp only [itemTy, hT, Option.getD_some]
          rw [h]
          obtain ⟨c, hc⟩ := hr hw hw' hT hT' Γ
          exact ⟨_, by simp only [hc]; exact SomeExpr.at_self _⟩

end Recast

theorem EShape.Like.symm {s s' : EShape} (h : EShape.Like s s') : EShape.Like s' s := by
  induction h with
  | unit => exact .unit
  | bool => exact .bool
  | nat => exact .nat
  | left h => exact .right h
  | right h => exact .left h
  | sum _ _ ih1 ih2 => exact .sum ih1 ih2
  | list _ ih => exact .list ih
  | sigma h h' _ _ ih1 ih2 => exact .sigma h' h ih1 ih2
  | pi h h' _ _ ih1 ih2 => exact .pi h' h ih1 ih2

private theorem sigParts_wf {s s1 s2 : EShape} (h : s.sigParts = some (s1, s2)) (hw : s.wf = true) :
    s1.wf = true ∧ s2.wf = true := by
  cases s <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    simp only [EShape.wf, Bool.and_eq_true] at hw
  · exact ⟨hw.1, rfl⟩
  · exact ⟨rfl, hw.1⟩
  · exact hw.1.1

private theorem sigParts_size {s s1 s2 : EShape} (h : s.sigParts = some (s1, s2)) :
    s1.size < s.size ∧ s2.size < s.size := by
  have pos (s : EShape) : 0 < s.size := by cases s <;> exact Nat.succ_pos _
  cases s <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    simp only [EShape.size]
    have := pos ‹EShape›
    constructor <;> omega

private theorem piParts_wf {s s1 s2 : EShape} (h : s.piParts = some (s1, s2)) (hw : s.wf = true) :
    s1.wf = true ∧ s2.wf = true := by
  cases s <;> simp only [EShape.piParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    simp only [EShape.wf, Bool.and_eq_true] at hw
  · exact ⟨rfl, hw.1⟩
  · exact hw.1.1

private theorem piParts_size {s s1 s2 : EShape} (h : s.piParts = some (s1, s2)) :
    s1.size < s.size ∧ s2.size < s.size := by
  have pos (s : EShape) : 0 < s.size := by cases s <;> exact Nat.succ_pos _
  cases s <;> simp only [EShape.piParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    simp only [EShape.size]
    have := pos ‹EShape›
    constructor <;> omega

namespace Recast

variable {r : Recast}

theorem sigma_total {s s' s1 s2 s1' s2' : EShape} (h : s.sigParts = some (s1, s2)) (h' : s'.sigParts = some (s1', s2'))
    (hr1 : r.TotalAt s1 s1') (hr2 : r.TotalAt s2 s2') (hl1 : EShape.Like s1 s1') (hl2 : EShape.Like s2 s2') :
    TotalAt r.sigma s s' := by
  intro hw hw' T T' hT hT' Γ
  obtain ⟨hw1, hw2⟩ := sigParts_wf h hw
  obtain ⟨hw1', hw2'⟩ := sigParts_wf h' hw'
  have h1 : ∀ T1', s1'.toIR = some T1' → ∃ c, r.part s1 s1' (s.fstOf ⟨T, .var (Γ := T :: Γ) .here⟩) = some ⟨T1', c⟩ := by
    intro T1' hT1'
    refine part_total hr1 hl1 hw1 hw1' hT1' fun T1 hT1 => ?_
    cases s <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    all_goals obtain ⟨rfl, rfl⟩ := h
    · simp only [EShape.toIR] at hT
      cases hT1.symm.trans hT; exact ⟨_, rfl⟩
    · cases hT1
    · simp only [EShape.wf, Bool.and_eq_true] at hw
      obtain ⟨T2, hT2⟩ := Option.isSome_iff_exists.mp hw.2
      simp only [EShape.toIR, hT1, hT2, Option.some.injEq] at hT
      subst hT; exact ⟨_, rfl⟩
  have h2 : ∀ T2', s2'.toIR = some T2' → ∃ c, r.part s2 s2' (s.sndOf ⟨T, .var (Γ := T :: Γ) .here⟩) = some ⟨T2', c⟩ := by
    intro T2' hT2'
    refine part_total hr2 hl2 hw2 hw2' hT2' fun T2 hT2 => ?_
    cases s <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    all_goals obtain ⟨rfl, rfl⟩ := h
    · cases hT2
    · simp only [EShape.toIR] at hT
      cases hT2.symm.trans hT; exact ⟨_, rfl⟩
    · simp only [EShape.wf, Bool.and_eq_true] at hw
      obtain ⟨T1, hT1⟩ := Option.isSome_iff_exists.mp hw.1.2
      simp only [EShape.toIR, hT1, hT2, Option.some.injEq] at hT
      subst hT; exact ⟨_, rfl⟩
  simp only [sigma, h, h']
  cases s' <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h'
  all_goals obtain ⟨rfl, rfl⟩ := h'
  · exact h1 T' hT'
  · exact h2 T' hT'
  · simp only [EShape.wf, Bool.and_eq_true] at hw'
    obtain ⟨T1, hT1⟩ := Option.isSome_iff_exists.mp hw'.1.2
    obtain ⟨T2, hT2⟩ := Option.isSome_iff_exists.mp hw'.2
    simp only [EShape.toIR, hT1, hT2, Option.some.injEq] at hT'
    subst hT'
    obtain ⟨c1, h1⟩ := h1 T1 hT1
    obtain ⟨c2, h2⟩ := h2 T2 hT2
    exact ⟨_, by rw [h1, h2]; rfl⟩

theorem sum_total {s1 s2 s1' s2' : EShape} (hr1 : r.TotalAt s1 s1') (hr2 : r.TotalAt s2 s2')
    (hl1 : EShape.Like s1 s1') (hl2 : EShape.Like s2 s2') :
    TotalAt (fun _ => r.sum s1 s2) (.sum s1 s2) (.sum s1' s2') := by
  intro hw hw' T T' hT hT' Γ
  simp only [EShape.wf, Bool.and_eq_true] at hw hw'
  cases hT; cases hT'
  obtain ⟨c1, h1⟩ := item_total hr1 hl1 hw.1 hw'.1 (.sum (itemTy s1) (itemTy s2) :: Γ)
  obtain ⟨c2, h2⟩ := item_total hr2 hl2 hw.2 hw'.2 (.sum (itemTy s1) (itemTy s2) :: Γ)
  simp only [itemTy] at h1 h2
  exact ⟨_, by simp only [sum, itemTy, h1, h2]; rfl⟩

theorem list_total {s s' : EShape} (hr : r.TotalAt s s') (hl : EShape.Like s s') :
    TotalAt (fun _ => r.list s) (.list s) (.list s') := by
  intro hw hw' T T' hT hT' Γ
  cases hT; cases hT'
  obtain ⟨c, h⟩ := item_total hr hl hw hw' (.list (itemTy s') :: .list (itemTy s) :: itemTy s :: .list (itemTy s) :: Γ)
  simp only [itemTy] at h
  exact ⟨_, by simp only [list, itemTy, h]; rfl⟩

theorem pi_total {s s' s1 s2 s1' s2' : EShape} (h : s.piParts = some (s1, s2)) (h' : s'.piParts = some (s1', s2'))
    (hr1 : r.TotalAt s1' s1) (hr2 : r.TotalAt s2 s2') (hl1 : EShape.Like s1 s1') (hl2 : EShape.Like s2 s2') :
    TotalAt (fun _ => r.pi (if s1 = .erased then none else some s1) s2) s s' := by
  intro hw hw' T T' hT hT' Γ
  obtain ⟨hw1, hw2⟩ := piParts_wf h hw
  obtain ⟨hw1', hw2'⟩ := piParts_wf h' hw'
  -- the function at an argument
  have hcall : ∀ {Δ : List IRTy} (f : IRExpr Δ T) (g : EShape → Option (SomeExpr Δ)),
      (∀ T1, s1.toIR = some T1 → ∃ e, g s1 = some ⟨T1, e⟩) →
      ∀ T2, s2.toIR = some T2 → ∃ e, call (if s1 = .erased then none else some s1) ⟨T, f⟩ g = some ⟨T2, e⟩ := by
    intro Δ f g hg T2 hT2
    cases s <;> simp only [EShape.piParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    all_goals obtain ⟨rfl, rfl⟩ := h
    · simp only [EShape.toIR] at hT
      cases hT2.symm.trans hT; exact ⟨_, rfl⟩
    · simp only [EShape.wf, Bool.and_eq_true] at hw
      obtain ⟨T1, hT1⟩ := Option.isSome_iff_exists.mp hw.1.2
      simp only [EShape.toIR, hT1, hT2, Option.some.injEq] at hT
      subst hT
      have hne : ∀ {s : EShape}, s.toIR = some T1 → ¬ s = .erased := fun h h0 => by rw [h0] at h; cases h
      obtain ⟨u, hu⟩ := hg T1 hT1
      exact ⟨_, by simp only [hne hT1, ↓reduceIte, call, hu, appOf, SomeExpr.at_self]; rfl⟩
  cases s' <;> simp only [EShape.piParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h'
  all_goals obtain ⟨rfl, rfl⟩ := h'
  · exact part_total hr2 hl2 hw2 hw2' hT' (hcall _ _ fun T1 hT1 =>
      EShape.unitValue_total hw1 (EShape.Like.isProof (.inl hl1)) hT1 _)
  · simp only [EShape.wf, Bool.and_eq_true] at hw'
    obtain ⟨T1', hT1'⟩ := Option.isSome_iff_exists.mp hw'.1.2
    obtain ⟨T2', hT2'⟩ := Option.isSome_iff_exists.mp hw'.2
    simp only [EShape.toIR, hT1', hT2', Option.some.injEq] at hT'
    subst hT'
    obtain ⟨c, hc⟩ := part_total hr2 hl2 hw2 hw2' hT2' (hcall (Δ := T1' :: T :: Γ) (.var (.there .here))
      (fun s1 => r _ s1 T1' (T :: Γ)) fun T1 hT1 => hr1 hw1' hw1 hT1' hT1 _)
    exact ⟨_, by simp only [pi, hT1', hc]; rfl⟩

end Recast

theorem EShape.recast_succ_total {fuel : Nat} {s s' : EShape} (h : Recast.TotalAt (fun s s' T Γ =>
    match s with
    | .sum s1 s2 => (EShape.recast fuel).sum s1 s2 s' T Γ
    | .list s1 => (EShape.recast fuel).list s1 s' T Γ
    | .piDrop s2 => (EShape.recast fuel).pi none s2 s' T Γ
    | .piKeep s1 s2 => (EShape.recast fuel).pi (some s1) s2 s' T Γ
    | s => (EShape.recast fuel).sigma s s' T Γ) s s') : (EShape.recast (fuel + 1)).TotalAt s s' := by
  intro hw hw' T T' hT hT' Γ
  unfold EShape.recast
  split
  · next ha =>
      cases hT.symm.trans (((EShape.agrees_toIR ha).2 rfl).trans hT')
      exact ⟨_, rfl⟩
  · exact h hw hw' hT hT' Γ

/-- Two shapes that keep the same data can be converted, in both directions. -/
theorem EShape.recast_total {s s' : EShape} (h : EShape.Like s s') : ∀ {fuel : Nat}, min s.size s'.size ≤ fuel →
    (EShape.recast fuel).TotalAt s s' ∧ (EShape.recast fuel).TotalAt s' s := by
  -- the step, for shapes whose parts have been done
  have step {s s' : EShape} {fuel : Nat} (hf : min s.size s'.size ≤ fuel) (h0 : 0 < s.size) (h0' : 0 < s'.size)
      (h : ∀ k, min s.size s'.size ≤ k + 1 → (EShape.recast (k + 1)).TotalAt s s') : (EShape.recast fuel).TotalAt s s' := by
    cases fuel with
    | zero => exact absurd hf (by omega)
    | succ k => exact h k hf
  have leaf {s : EShape} (hs : s.agrees false s = true) (h0 : 0 < s.size) {fuel : Nat} (hf : min s.size s.size ≤ fuel) :
      (EShape.recast fuel).TotalAt s s := step hf h0 h0 fun k _ => by
    intro _ _ T T' hT hT' Γ
    cases hT.symm.trans hT'
    exact ⟨_, by unfold EShape.recast; simp only [hs, ↓reduceIte]; rfl⟩
  induction h with
  | unit => exact fun hf => ⟨leaf (s := .unit) rfl Nat.zero_lt_one hf, leaf (s := .unit) rfl Nat.zero_lt_one hf⟩
  | bool => exact fun hf => ⟨leaf (s := .bool) rfl Nat.zero_lt_one hf, leaf (s := .bool) rfl Nat.zero_lt_one hf⟩
  | nat => exact fun hf => ⟨leaf (s := .nat) rfl Nat.zero_lt_one hf, leaf (s := .nat) rfl Nat.zero_lt_one hf⟩
  | left _ | right _ => exact fun _ => ⟨(fun _ _ _ _ hT hT' => by first | cases hT | cases hT'),
      (fun _ _ _ _ hT hT' => by first | cases hT | cases hT')⟩
  | sum h1 h2 ih1 ih2 =>
      intro fuel hf
      refine ⟨step hf (Nat.succ_pos _) (Nat.succ_pos _) fun k hk => ?_,
        step (Nat.min_comm _ _ ▸ hf) (Nat.succ_pos _) (Nat.succ_pos _) fun k hk => ?_⟩
      all_goals
        simp only [EShape.size] at hk
      · exact recast_succ_total (Recast.sum_total (ih1 (by omega)).1 (ih2 (by omega)).1 h1 h2)
      · exact recast_succ_total (Recast.sum_total (ih1 (by omega)).2 (ih2 (by omega)).2 h1.symm h2.symm)
  | list h ih =>
      intro fuel hf
      refine ⟨step hf (Nat.succ_pos _) (Nat.succ_pos _) fun k hk => ?_,
        step (Nat.min_comm _ _ ▸ hf) (Nat.succ_pos _) (Nat.succ_pos _) fun k hk => ?_⟩
      all_goals
        simp only [EShape.size] at hk
      · exact recast_succ_total (Recast.list_total (ih (by omega)).1 h)
      · exact recast_succ_total (Recast.list_total (ih (by omega)).2 h.symm)
  | sigma hp hp' h1 h2 ih1 ih2 =>
      intro fuel hf
      have hd := sigParts_size hp
      have hd' := sigParts_size hp'
      have key {s s' s1 s2 : EShape} (hp : s.sigParts = some (s1, s2)) {k : Nat}
          (h : Recast.TotalAt (EShape.recast k).sigma s s') : (EShape.recast (k + 1)).TotalAt s s' := by
        refine recast_succ_total ?_
        cases s <;> first | exact h | cases hp
      refine ⟨step hf (by omega) (by omega) fun k hk => key hp ?_,
        step (Nat.min_comm _ _ ▸ hf) (by omega) (by omega) fun k hk => key hp' ?_⟩
      · exact Recast.sigma_total hp hp' (ih1 (by omega)).1 (ih2 (by omega)).1 h1 h2
      · exact Recast.sigma_total hp' hp (ih1 (by omega)).2 (ih2 (by omega)).2 h1.symm h2.symm
  | pi hp hp' h1 h2 ih1 ih2 =>
      intro fuel hf
      have hd := piParts_size hp
      have hd' := piParts_size hp'
      have key {s s' s1 s2 : EShape} (hp : s.piParts = some (s1, s2)) {k : Nat}
          (h : Recast.TotalAt (fun _ => (EShape.recast k).pi (if s1 = .erased then none else some s1) s2) s s') :
          (EShape.recast (k + 1)).TotalAt s s' := by
        refine recast_succ_total ?_
        cases s <;> simp only [EShape.piParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
        all_goals obtain ⟨rfl, rfl⟩ := hp
        · exact h
        · intro hw
          have h := h hw
          simp only [EShape.wf, Bool.and_eq_true] at hw
          have hne : ∀ {s : EShape}, s.toIR.isSome = true → ¬ s = .erased := fun h h0 => by rw [h0] at h; cases h
          simp only [hne hw.1.2, ↓reduceIte] at h
          exact h
      refine ⟨step hf (by omega) (by omega) fun k hk => key hp ?_,
        step (Nat.min_comm _ _ ▸ hf) (by omega) (by omega) fun k hk => key hp' ?_⟩
      · exact Recast.pi_total hp hp' (ih1 (by omega)).2 (ih2 (by omega)).1 h1 h2
      · exact Recast.pi_total hp' hp (ih1 (by omega)).1 (ih2 (by omega)).2 h1.symm h2.symm

theorem eraseShape_wf {d n : Nat} : ∀ (A : Ty d n), (eraseShape A).wf = true
  | .empty | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _
  | .pushout _ _ _ _ _ | .unit | .bool | .nat => rfl
  | .sum A B => by simp only [eraseShape, EShape.wf, eraseShape_wf A, eraseShape_wf B, Bool.and_self]
  | .list A => eraseShape_wf A
  | .sigma A B | .pi A B => by
      have h1 := eraseShape_wf A
      have h2 := eraseShape_wf B
      have k {s : EShape} (hs : s.wf = true) (hne : ¬ s = .erased) : s.toIR.isSome = true := by
        cases h : s.toIR with
        | none => exact absurd (EShape.toIR_none hs h) hne
        | some _ => rfl
      by_cases e1 : eraseShape A = .erased <;> by_cases e2 : eraseShape B = .erased <;>
        simp only [eraseShape, e1, e2, ↓reduceIte, EShape.wf, h1, h2, k h1, k h2, not_false_eq_true, Bool.and_self]

/-- `LowerRes.retype` finds the result at `D` if `D` keeps the same data as the result's own type. So a program is
    refused there only if the two types, which are equal, differ in more than their proofs. -/
theorem LowerRes.retype_total {n : Nat} {irΓ : List IRTy} {D : Ty 0 n} {res : LowerRes n irΓ}
    (hT : res.irTy = eraseTyOpt res.ty) (h : EShape.Like (eraseShape res.ty) (eraseShape D)) :
    ∃ out, res.retype D = .ok out := by
  unfold LowerRes.retype
  split
  · exact ⟨_, rfl⟩
  · next hne =>
      split
      · next ha =>
          have : res.irTy = eraseTyOpt D := hT.trans ((EShape.agrees_toIR ha).2 rfl)
          exact ⟨_, by simp only [this, ↓reduceDIte]; rfl⟩
      · have hw := eraseShape_wf D
        cases hD : (eraseShape D).toIR with
        | none => exact absurd (EShape.toIR_none hw hD) hne
        | some T =>
            obtain ⟨c, hc⟩ := Recast.part_total (EShape.recast_total h (Nat.min_le_left _ _)).1 h (eraseShape_wf res.ty) hw hD
              (e := res.someExpr) fun T1 hT1 => by
                obtain ⟨rty, rir, rex⟩ := res
                cases rex with
                | erased => cases hT.trans hT1
                | kept e => cases hT.trans hT1; exact ⟨_, rfl⟩
            exact ⟨_, by simp only [hc, eraseTyOpt, hD, ↓reduceIte]; rfl⟩

end Feijoa.Extract
