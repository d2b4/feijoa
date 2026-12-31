import Feijoa.Cost.Steps
import Feijoa.Extract.CoreIR.Demand

/-!
# What the pass that places values pays for (`Feijoa.Cost.Demand`, issue #631)

`IRExpr.optDemand` gives each value of an extracted program its place in one walk. The bound on its steps
(`IRExpr.optDemand_steps_le` in `Feijoa.Cost.DemandVisits`) is an argument of paying ahead. This file has what it rests on:
- the sets of variables that the walk carries, which are written as the binary digits of numbers;
- what the parts of a node can still reach (`Places.due`): the weight of the values that wait and are used there;
- the sweep at a node chooses values so that these parts together reach no more than the node did (`Places.sweep_spec` and
  what follows it);
- one visit of a node, without the visits below it, takes a number of steps that depends only on the depth.

`docs/design/extraction-placement.md` has the algorithm.
-/

namespace Feijoa.Extract

/-! ## Sets as binary digits -/

theorem orIf_zero (u : Nat) : orIf 0 u = 0 := rfl

theorem or_half (a b : Nat) : (a ||| b) / 2 = a / 2 ||| b / 2 := Nat.or_div_two

theorem or_bit (a b : Nat) : (a ||| b) % 2 = 1 ↔ a % 2 = 1 ∨ b % 2 = 1 := Nat.or_mod_two_eq_one

theorem or_mod (a b : Nat) : a % 2 ≤ (a ||| b) % 2 ∧ b % 2 ≤ (a ||| b) % 2 ∧ (a ||| b) % 2 ≤ a % 2 + b % 2 := by
  have h := or_bit a b
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have : ¬(a ||| b) % 2 = 1 := fun hc => by rcases h.mp hc with h | h <;> omega
    clear h; refine ⟨?_, ?_, ?_⟩ <;> omega
  · have := h.mpr (.inr hb); clear h; refine ⟨?_, ?_, ?_⟩ <;> omega
  · have := h.mpr (.inl ha); clear h; refine ⟨?_, ?_, ?_⟩ <;> omega
  · have := h.mpr (.inl ha); clear h; refine ⟨?_, ?_, ?_⟩ <;> omega

theorem orIf_or (a b u : Nat) : orIf (a ||| b) u = orIf a u ||| orIf b u := by
  unfold orIf
  have h := or_bit a b
  rw [or_half]
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;>
    simp only [ha, hb, h, or_true, or_false, ite_true, ite_false]
  · apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]
    cases (a / 2).testBit i <;> cases (b / 2).testBit i <;> cases u.testBit i <;> rfl
  · ac_rfl
  · ac_rfl

theorem shiftRight_one (S : Nat) : S >>> 1 = S / 2 := rfl

/-! ## What the parts of a program can still reach -/

/-- The weight of a program: its nodes, each with what one visit costs and what it can lead to. -/
def IRExpr.weight {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 5
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => e.weight + 5
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => a.weight + b.weight + 5
  | .ite a b c | .natCase a b c | .natFold a b c | .natFoldFun a b c | .sumCase a b c | .listCase a b c
  | .listFold a b c | .listFoldFun a b c | .natFoldStop a b c | .listFoldStop a b c => a.weight + b.weight + c.weight + 5

namespace Places

/-- The variables in `S`, or used by a value that waits and that they reach, which already stand for something: two for each
    variable of the new program, and one for each expression that may be copied. -/
def known {Γ Δ : List IRTy} : (S : Nat) → Places Γ Δ → Nat
  | _, .nil => 0
  | S, .here _ ρ => 2 * (S % 2) + ρ.known (S / 2)
  | S, .copy _ ρ => S % 2 + ρ.known (S / 2)
  | S, .absent ρ => ρ.known (S / 2)
  | S, .wait _ _ _ us _ ρ => ρ.known (orIf S us)

/-- The weight of the values that wait and that `S` reaches. -/
def due {Γ Δ : List IRTy} : (S : Nat) → Places Γ Δ → Nat
  | _, .nil => 0
  | S, .here _ ρ | S, .copy _ ρ | S, .absent ρ => ρ.due (S / 2)
  | S, .wait e _ _ us _ ρ => (S % 2) * (e.weight + 1) + ρ.due (orIf S us)

theorem known_zero {Γ Δ : List IRTy} (ρ : Places Γ Δ) : ρ.known 0 = 0 := by
  induction ρ <;> simp_all only [known, orIf_zero, Nat.zero_div, Nat.zero_mod]

theorem due_zero {Γ Δ : List IRTy} (ρ : Places Γ Δ) : ρ.due 0 = 0 := by
  induction ρ <;> simp_all only [due, orIf_zero, Nat.zero_div, Nat.zero_mod, Nat.zero_mul]

theorem known_or_le {Γ Δ : List IRTy} (ρ : Places Γ Δ) : ∀ a b, ρ.known (a ||| b) ≤ ρ.known a + ρ.known b := by
  induction ρ with
  | nil => intros; exact Nat.zero_le _
  | here m ρ ih =>
      intro a b; have := ih (a / 2) (b / 2); have := or_mod a b
      simp only [known, or_half]; omega
  | copy e ρ ih =>
      intro a b; have := ih (a / 2) (b / 2); have := or_mod a b
      simp only [known, or_half]; omega
  | absent ρ ih => intro a b; have := ih (a / 2) (b / 2); simp only [known, or_half]; omega
  | wait e u w us su ρ ih => intro a b; have := ih (orIf a us) (orIf b us); simp only [known, orIf_or]; omega

theorem due_le_or {Γ Δ : List IRTy} (ρ : Places Γ Δ) : ∀ a b, ρ.due a ≤ ρ.due (a ||| b) := by
  induction ρ with
  | nil => intros; exact Nat.zero_le _
  | wait e u w us su ρ ih =>
      intro a b; have h := ih (orIf a us) (orIf b us); have := or_mod a b
      simp only [due, orIf_or]
      refine Nat.add_le_add (Nat.mul_le_mul_right _ ?_) h
      omega
  | here m ρ ih => intro a b; simp only [due, or_half]; exact ih _ _
  | copy m ρ ih => intro a b; simp only [due, or_half]; exact ih _ _
  | absent ρ ih => intro a b; simp only [due, or_half]; exact ih _ _

theorem known_shift {Γ Δ : List IRTy} {X : IRTy} (ρ : Places Γ Δ) : ∀ S, (ρ.shift (X := X)).known S = ρ.known S := by
  induction ρ with
  | nil => intro; rfl
  | _ => intro S; simp only [shift, known, *]

theorem due_shift {Γ Δ : List IRTy} {X : IRTy} (ρ : Places Γ Δ) : ∀ S, (ρ.shift (X := X)).due S = ρ.due S := by
  induction ρ with
  | nil => intro; rfl
  | _ => intro S; simp only [shift, due, *]

theorem shiftLeft_succ_mod (S n : Nat) : (S <<< (n + 1)) % 2 = 0 := by rw [Nat.shiftLeft_succ]; omega
theorem shiftLeft_succ_half (S n : Nat) : (S <<< (n + 1)) / 2 = S <<< n := by rw [Nat.shiftLeft_succ]; omega
theorem orIf_shiftLeft (S n u : Nat) : orIf (S <<< (n + 1)) u = S <<< n := by
  unfold orIf; rw [shiftLeft_succ_mod, shiftLeft_succ_half]; rfl

theorem known_drop {Γ Γ' Δ : List IRTy} (w : Skip Γ Γ') (S : Nat) :
    ∀ ρ : Places Γ Δ, (ρ.drop w).known S = ρ.known (S <<< w.count) := by
  induction w with
  | stay => intro ρ; rfl
  | next w ih =>
      intro ρ
      cases ρ <;> simp only [drop, tail, ih, Skip.count, known, shiftLeft_succ_mod, shiftLeft_succ_half, orIf_shiftLeft,
        Nat.mul_zero, Nat.zero_add]

theorem due_drop {Γ Γ' Δ : List IRTy} (w : Skip Γ Γ') (S : Nat) :
    ∀ ρ : Places Γ Δ, (ρ.drop w).due S = ρ.due (S <<< w.count) := by
  induction w with
  | stay => intro ρ; rfl
  | next w ih =>
      intro ρ
      cases ρ <;> simp only [drop, tail, ih, Skip.count, due, shiftLeft_succ_mod, shiftLeft_succ_half, orIf_shiftLeft,
        Nat.zero_mul, Nat.zero_add]

theorem known_lift {Γ Δ : List IRTy} {X : IRTy} (ρ : Places Γ Δ) (S : Nat) :
    ρ.known (S >>> 1) ≤ (ρ.lift (X := X)).known S := by
  simp only [lift, known, known_shift, shiftRight_one]; omega

theorem due_lift {Γ Δ : List IRTy} {X : IRTy} (ρ : Places Γ Δ) (S : Nat) :
    (ρ.lift (X := X)).due S = ρ.due (S >>> 1) := by
  simp only [lift, due, due_shift, shiftRight_one]

end Places

/-! ## The sweep -/

/-- What the parts, and the values that are placed at the node, use. -/
def Sweep.all (s : Sweep) : Nat := s.s1 ||| s.s2 ||| s.s3 ||| s.b1 ||| s.b2 ||| s.l

/-- No value gets its place. -/
def Places.Quiet {Γ Δ : List IRTy} (s : Sweep) : Places Γ Δ → Prop
  | .nil => True
  | .here _ ρ | .absent ρ => ρ.Quiet s.half
  | .copy _ ρ => ρ.Quiet s.half
  | .wait _ _ _ used sure ρ => s.choose false = .pass ∧ ρ.Quiet (s.pass used sure)

/-- The value of variable `j` is the last one that gets its place. -/
def Places.Last {Γ Δ : List IRTy} (s : Sweep) (now : Bool) : Nat → Places Γ Δ → Prop
  | 0, .copy _ ρ => s.choose true = .now ∧ now = true ∧ ρ.Quiet s.half
  | 0, .wait _ _ _ used _ ρ =>
      (s.choose false = .now ∧ now = true ∧ ρ.Quiet (s.half.computed used)) ∨
        (s.choose false = .later ∧ now = false ∧ ρ.Quiet (s.half.called used))
  | j + 1, .here _ ρ | j + 1, .absent ρ | j + 1, .copy _ ρ => ρ.Last s.half now j
  | j + 1, .wait _ _ _ used sure ρ =>
      match s.choose false with
      | .pass => ρ.Last (s.pass used sure) now j
      | .now => ρ.Last (s.half.computed used) now j
      | .later => ρ.Last (s.half.called used) now j
  | _, _ => False

/-- How many of the parts use variable `0`, and how many of the values that are placed at the node. -/
def Sweep.ones (s : Sweep) : Nat :=
  s.s1 % 2 + s.s2 % 2 + s.s3 % 2 + s.b1 % 2 + s.b2 % 2 + (s.g1 % 2 + s.g2 % 2 + s.f1 % 2 + s.f2 % 2)

theorem Sweep.choose_pass {s : Sweep} (h : s.choose false = .pass) : s.l % 2 = 0 ∧ s.ones ≤ 1 := by
  unfold choose at h
  simp only [bit, Bool.false_eq_true, ite_false] at h
  unfold ones
  (repeat' split at h) <;> first | (cases h; done) | (constructor <;> omega)

theorem Sweep.choose_unused {s : Sweep} {copy : Bool} (h : s.ones = 0) (hl : s.l % 2 = 0) : s.choose copy = .pass := by
  unfold ones at h
  have h1 : s.s1 % 2 = 0 := by omega
  have h2 : s.s2 % 2 = 0 := by omega
  have h3 : s.s3 % 2 = 0 := by omega
  have h4 : s.b1 % 2 = 0 := by omega
  have h5 : s.b2 % 2 = 0 := by omega
  have h6 : s.g1 % 2 = 0 := by omega
  have h7 : s.g2 % 2 = 0 := by omega
  have h8 : s.f1 % 2 = 0 := by omega
  have h9 : s.f2 % 2 = 0 := by omega
  unfold choose
  simp only [bit, h1, h2, h3, h4, h5, h6, h7, h8, h9, hl]
  rfl

theorem Sweep.left_iff {s : Sweep} : s.left = 0 ↔ s.s1 = 0 ∧ s.s2 = 0 ∧ s.s3 = 0 ∧ s.b1 = 0 ∧ s.b2 = 0 ∧ s.l = 0 ∧
    s.g1 = 0 ∧ s.g2 = 0 ∧ s.f1 = 0 ∧ s.f2 = 0 := by
  have both : ∀ {a b : Nat}, a ||| b = 0 → a = 0 ∧ b = 0 := fun {a b} h =>
    ⟨Nat.le_zero.mp (h ▸ Nat.left_le_or), Nat.le_zero.mp (h ▸ Nat.right_le_or)⟩
  constructor
  · intro h
    obtain ⟨h, h10⟩ := both h
    obtain ⟨h, h9⟩ := both h; obtain ⟨h, h8⟩ := both h; obtain ⟨h, h7⟩ := both h; obtain ⟨h, h6⟩ := both h
    obtain ⟨h, h5⟩ := both h; obtain ⟨h, h4⟩ := both h; obtain ⟨h, h3⟩ := both h; obtain ⟨h1, h2⟩ := both h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    unfold left; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; rfl

/-- Where no part uses a variable, no value gets its place. -/
theorem Places.quiet_of_left {Γ Δ : List IRTy} (ρ : Places Γ Δ) : ∀ {s : Sweep}, s.left = 0 → ρ.Quiet s := by
  induction ρ with
  | nil => exact fun _ => trivial
  | here _ _ ih | absent _ ih | copy _ _ ih =>
      intro s h
      refine ih (Sweep.left_iff.mpr ?_)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := Sweep.left_iff.mp h
      simp only [Sweep.half, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Nat.zero_div, and_self]
  | wait _ _ _ us su _ ih =>
      intro s h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := Sweep.left_iff.mp h
      refine ⟨Sweep.choose_unused (by unfold Sweep.ones; omega) (by omega), ih (Sweep.left_iff.mpr ?_)⟩
      simp only [Sweep.pass, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, orIf_zero, Nat.zero_div, and_self, true_and]; rfl

private theorem Places.after {Γ Δ : List IRTy} {ρ : Places Γ Δ} {s : Sweep} {i : Nat} {best : Option (Nat × Bool)}
    {P : Nat → Bool → Prop} (h : ∃ j now, ρ.sweep s (i + 1) best = some (i + 1 + j, now) ∧ ρ.Last s now j)
    (hP : ∀ j now, ρ.Last s now j → P (j + 1) now) :
    ∃ j now, ρ.sweep s (i + 1) best = some (i + j, now) ∧ P j now := by
  obtain ⟨j, now, h1, h2⟩ := h
  exact ⟨j + 1, now, by rw [h1, Nat.add_assoc, Nat.add_comm 1 j], hP j now h2⟩

theorem Places.sweep_spec {Γ Δ : List IRTy} (ρ : Places Γ Δ) : ∀ (s : Sweep) (i : Nat) (best : Option (Nat × Bool)),
    (ρ.sweep s i best = best ∧ ρ.Quiet s) ∨ ∃ j now, ρ.sweep s i best = some (i + j, now) ∧ ρ.Last s now j := by
  induction ρ with
  | nil => intro s i best; exact .inl ⟨rfl, trivial⟩
  | here m ρ ih | absent ρ ih =>
      intro s i best
      unfold sweep
      split
      · next h => exact .inl ⟨rfl, quiet_of_left _ h⟩
      · exact (ih s.half (i + 1) best).imp (fun h => h) fun h => after h fun _ _ h => h
  | copy e ρ ih =>
      intro s i best
      unfold sweep
      split
      · next hc =>
          rcases ih s.half (i + 1) (some (i, true)) with ⟨h1, h2⟩ | h
          · exact .inr ⟨0, true, h1, hc, rfl, h2⟩
          · exact .inr (after h fun _ _ h => h)
      · exact (ih s.half (i + 1) best).imp (fun h => h) fun h => after h fun _ _ h => h
  | wait e u w us su ρ ih =>
      intro s i best
      unfold sweep
      split
      · next hc =>
          rcases ih (s.pass us su) (i + 1) best with ⟨h1, h2⟩ | h
          · exact .inl ⟨h1, hc, h2⟩
          · exact .inr (after h fun _ _ h => by simp only [Last, hc]; exact h)
      · next hc =>
          rcases ih (s.half.computed us) (i + 1) (some (i, true)) with ⟨h1, h2⟩ | h
          · exact .inr ⟨0, true, h1, .inl ⟨hc, rfl, h2⟩⟩
          · exact .inr (after h fun _ _ h => by simp only [Last, hc]; exact h)
      · next hc =>
          rcases ih (s.half.called us) (i + 1) (some (i, false)) with ⟨h1, h2⟩ | h
          · exact .inr ⟨0, false, h1, .inr ⟨hc, rfl, h2⟩⟩
          · exact .inr (after h fun _ _ h => by simp only [Last, hc]; exact h)

/-- If no value gets its place, each value that waits goes to one part at most. -/
theorem Places.Quiet.due_le {Γ Δ : List IRTy} {ρ : Places Γ Δ} : ∀ {s : Sweep}, ρ.Quiet s →
    s.g1 = 0 → s.g2 = 0 → s.f1 = 0 → s.f2 = 0 →
    ρ.due s.s1 + ρ.due s.s2 + ρ.due s.s3 + ρ.due s.b1 + ρ.due s.b2 + ρ.due s.l ≤ ρ.due s.all := by
  induction ρ with
  | nil => intros; exact Nat.zero_le _
  | wait e u w us su ρ ih =>
      intro s h hg hg2 hf hf2
      obtain ⟨hl, hc⟩ := Sweep.choose_pass h.1
      have := ih h.2 (by simp only [Sweep.pass, hg, orIf_zero]) (by simp only [Sweep.pass, hg, hg2]; rfl)
        (by simp only [Sweep.pass, hf, orIf_zero]) (by simp only [Sweep.pass, hf, hf2]; rfl)
      have hl' : orIf s.l us = s.l / 2 := by unfold orIf; rw [hl]; rfl
      have ha : (s.pass us su).all = orIf s.all us := by simp only [Sweep.all, Sweep.pass, orIf_or, hl']
      rw [ha] at this
      simp only [Sweep.pass] at this
      have h1 : s.s1 % 2 + s.s2 % 2 + s.s3 % 2 + s.b1 % 2 + s.b2 % 2 + s.l % 2 ≤ s.all % 2 := by
        have := or_mod s.s1 s.s2; have := or_mod (s.s1 ||| s.s2) s.s3; have := or_mod (s.s1 ||| s.s2 ||| s.s3) s.b1
        have := or_mod (s.s1 ||| s.s2 ||| s.s3 ||| s.b1) s.b2
        have := or_mod (s.s1 ||| s.s2 ||| s.s3 ||| s.b1 ||| s.b2) s.l
        unfold Sweep.ones at hc; unfold Sweep.all; omega
      have h2 := Nat.mul_le_mul_right (e.weight + 1) h1
      simp only [Nat.add_mul] at h2
      simp only [due, hl']
      omega
  | here m ρ ih =>
      intro s h hg hg2 hf hf2
      have := ih h (by simp only [Sweep.half, hg]) (by simp only [Sweep.half, hg2]) (by simp only [Sweep.half, hf])
        (by simp only [Sweep.half, hf2])
      simpa only [due, Sweep.half, Sweep.all, or_half] using this
  | copy m ρ ih =>
      intro s h hg hg2 hf hf2
      have := ih h (by simp only [Sweep.half, hg]) (by simp only [Sweep.half, hg2]) (by simp only [Sweep.half, hf])
        (by simp only [Sweep.half, hf2])
      simpa only [due, Sweep.half, Sweep.all, or_half] using this
  | absent ρ ih =>
      intro s h hg hg2 hf hf2
      have := ih h (by simp only [Sweep.half, hg]) (by simp only [Sweep.half, hg2]) (by simp only [Sweep.half, hf])
        (by simp only [Sweep.half, hf2])
      simpa only [due, Sweep.half, Sweep.all, or_half] using this

/-- Bit `j` of a set, as a number. -/
def dig (n j : Nat) : Nat := (n.testBit j).toNat

theorem dig_zero (n : Nat) : dig n 0 = n % 2 := by
  unfold dig; rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl

theorem dig_half (n j : Nat) : dig (n / 2) j = dig n (j + 1) := by unfold dig; rw [Nat.testBit_succ]

theorem dig_le (n j : Nat) : dig n j ≤ 1 := Bool.toNat_le _

theorem dig_or (a b j : Nat) : dig (a ||| b) j = max (dig a j) (dig b j) := by
  unfold dig; rw [Nat.testBit_or]; cases a.testBit j <;> cases b.testBit j <;> rfl

theorem dig_and (a b j : Nat) : dig (a &&& b) j = min (dig a j) (dig b j) := by
  unfold dig; rw [Nat.testBit_and]; cases a.testBit j <;> cases b.testBit j <;> rfl

theorem dig_orIf (n u j : Nat) : dig (orIf n u) j = max (dig n (j + 1)) (min (n % 2) (dig u j)) := by
  have := dig_le u j
  unfold orIf; split
  · next h => rw [dig_or, dig_half, h]; congr 1; omega
  · next h => rw [dig_half, Nat.mod_two_ne_one.mp h]; omega

theorem dig_twice (a b u j : Nat) : dig (twice a b u) j = max (dig b (j + 1)) (min (a % 2) (min (dig a (j + 1)) (dig u j))) := by
  have := dig_le u j; have := dig_le a (j + 1)
  unfold twice; split
  · next h => rw [dig_or, dig_and, dig_half, dig_half, h]; congr 1; omega
  · next h => rw [dig_half, Nat.mod_two_ne_one.mp h]; omega

/-- What `orIf` and `twice` do to one bit, as bounds: a proof about ten sets then needs no case for each. -/
theorem orIf_bounds (n u j : Nat) : dig n (j + 1) ≤ dig (orIf n u) j ∧ dig (orIf n u) j ≤ dig n (j + 1) + n % 2 ∧
    n % 2 + dig u j ≤ dig (orIf n u) j + 1 ∧ dig (orIf n u) j ≤ dig n (j + 1) + dig u j ∧ dig (orIf n u) j ≤ 1 := by
  have := dig_le u j; have := dig_le n (j + 1)
  rw [dig_orIf]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem twice_bounds (a b u j : Nat) : dig b (j + 1) ≤ dig (twice a b u) j ∧ dig (twice a b u) j ≤ dig b (j + 1) + dig a (j + 1) ∧
    a % 2 + dig a (j + 1) + dig u j ≤ dig (twice a b u) j + 2 ∧ dig (twice a b u) j ≤ 1 := by
  have := dig_le u j; have := dig_le a (j + 1); have := dig_le b (j + 1)
  rw [dig_twice]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem or_bounds (a u j : Nat) : dig a j ≤ dig (a ||| u) j ∧ dig u j ≤ dig (a ||| u) j ∧ dig (a ||| u) j ≤ dig a j + dig u j ∧
    dig (a ||| u) j ≤ 1 := by
  have := dig_le u j; have := dig_le a j
  rw [dig_or]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem or_and_bounds (a b u j : Nat) : dig b j ≤ dig (b ||| (a &&& u)) j ∧ dig a j + dig u j ≤ dig (b ||| (a &&& u)) j + 1 ∧
    dig (b ||| (a &&& u)) j ≤ dig b j + dig a j ∧ dig (b ||| (a &&& u)) j ≤ dig b j + dig u j ∧ dig (b ||| (a &&& u)) j ≤ 1 := by
  have := dig_le u j; have := dig_le a j; have := dig_le b j
  rw [dig_or, dig_and]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- How many parts use variable `j`, and how many of the values that are placed at the node. -/
def Sweep.count (s : Sweep) (j : Nat) : Nat :=
  dig s.s1 j + dig s.s2 j + dig s.s3 j + dig s.b1 j + dig s.b2 j + (dig s.g1 j + dig s.g2 j + dig s.f1 j + dig s.f2 j)

/-- What is left of the node uses `R`, and the value that got its place uses `I`. What both use, `s` counts twice. -/
structure Sweep.Split (s : Sweep) (now : Bool) (R I : Nat) : Prop where
  rest : ∀ j, dig R j ≤ s.count j + dig s.l j
  own : ∀ j, dig I j ≤ if now then dig s.g1 j else dig s.f1 j
  both : ∀ j, dig R j + dig I j ≤ max 1 (s.count j) + dig s.l j
  twoG : ∀ j, dig s.g2 j ≤ dig s.g1 j
  twoF : ∀ j, dig s.f2 j ≤ dig s.f1 j

theorem Sweep.Split.half {s : Sweep} {now : Bool} {R I : Nat} (h : s.Split now R I) : s.half.Split now (R / 2) (I / 2) := by
  constructor <;> intro j <;> simp only [Sweep.count, Sweep.half, dig_half]
  · exact h.rest (j + 1)
  · exact h.own (j + 1)
  · exact h.both (j + 1)
  · exact h.twoG (j + 1)
  · exact h.twoF (j + 1)

/-- The sum of nine sets after a step of the walk, from the sums before it. -/
theorem Sweep.pass_sums (s : Sweep) (u y j : Nat) (g0 : s.g2 % 2 ≤ s.g1 % 2) (f0 : s.f2 % 2 ≤ s.f1 % 2) (ho : s.ones ≤ 1) :
    s.count (j + 1) ≤ (s.pass u y).count j ∧
    s.ones + dig u j ≤ (s.pass u y).count j + 1 ∧
    s.ones + dig s.g1 (j + 1) + dig u j ≤ (s.pass u y).count j + 1 ∧
    s.ones + dig s.f1 (j + 1) + dig u j ≤ (s.pass u y).count j + 1 := by
  have t1 := orIf_bounds s.s1 u j; have t2 := orIf_bounds s.s2 u j; have t3 := orIf_bounds s.s3 u j
  have t4 := orIf_bounds s.b1 u j; have t5 := orIf_bounds s.b2 u j; have t6 := orIf_bounds s.g1 u j
  have t7 := orIf_bounds s.f1 u j; have t8 := twice_bounds s.g1 s.g2 u j; have t9 := twice_bounds s.f1 s.f2 u j
  unfold Sweep.ones at *
  simp only [Sweep.count, Sweep.pass]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := t1.1; have := t2.1; have := t3.1; have := t4.1; have := t5.1; have := t6.1; have := t7.1; have := t8.1; have := t9.1
    clear t1 t2 t3 t4 t5 t6 t7 t8 t9 ho g0 f0; omega
  all_goals
    have := dig_le u j
    have := t1.2.2.1; have := t2.2.2.1; have := t3.2.2.1; have := t4.2.2.1; have := t5.2.2.1; have := t6.2.2.1; have := t7.2.2.1
    have h6 := t6.1; have h7 := t7.1; have h8 := t8.2.2.1; have h9 := t9.2.2.1
    clear t1 t2 t3 t4 t5 t6 t7 t8 t9
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (dig_le u j) with hu | hu <;> omega

theorem Sweep.pass_two (s : Sweep) (u y j : Nat) (hx : 1 ≤ s.count (j + 1)) :
    s.g1 % 2 + dig u j ≤ (s.pass u y).count j ∧ s.f1 % 2 + dig u j ≤ (s.pass u y).count j := by
  have hu := dig_le u j
  have t1 := orIf_bounds s.s1 u j; have t2 := orIf_bounds s.s2 u j; have t3 := orIf_bounds s.s3 u j
  have t4 := orIf_bounds s.b1 u j; have t5 := orIf_bounds s.b2 u j; have t6 := orIf_bounds s.g1 u j
  have t7 := orIf_bounds s.f1 u j; have t8 := twice_bounds s.g1 s.g2 u j; have t9 := twice_bounds s.f1 s.f2 u j
  simp only [Sweep.count, Sweep.pass] at hx ⊢
  have := t1.1; have := t2.1; have := t3.1; have := t4.1; have := t5.1; have := t6.1; have := t7.1; have := t8.1; have := t9.1
  constructor
  · have h6 := t6.2.2.1; have h8 := t8.2.2.1
    clear t1 t2 t3 t4 t5 t6 t7 t8 t9
    omega
  · have h7 := t7.2.2.1; have h9 := t9.2.2.1
    clear t1 t2 t3 t4 t5 t6 t7 t8 t9
    omega

theorem Sweep.pass_le (s : Sweep) (u y j : Nat) : (s.pass u y).count j ≤ 9 ∧
    (s.pass u y).count j ≤ 2 * s.count (j + 1) + s.ones ∧ (s.pass u y).count j ≤ 2 * s.count (j + 1) + 9 * dig u j := by
  have t1 := orIf_bounds s.s1 u j; have t2 := orIf_bounds s.s2 u j; have t3 := orIf_bounds s.s3 u j
  have t4 := orIf_bounds s.b1 u j; have t5 := orIf_bounds s.b2 u j; have t6 := orIf_bounds s.g1 u j
  have t7 := orIf_bounds s.f1 u j; have t8 := twice_bounds s.g1 s.g2 u j; have t9 := twice_bounds s.f1 s.f2 u j
  unfold Sweep.ones
  simp only [Sweep.count, Sweep.pass]
  refine ⟨?_, ?_, ?_⟩
  · have := t1.2.2.2.2; have := t2.2.2.2.2; have := t3.2.2.2.2; have := t4.2.2.2.2; have := t5.2.2.2.2; have := t6.2.2.2.2
    have := t7.2.2.2.2; have := t8.2.2.2; have := t9.2.2.2
    clear t1 t2 t3 t4 t5 t6 t7 t8 t9
    omega
  · have := t1.2.1; have := t2.2.1; have := t3.2.1; have := t4.2.1; have := t5.2.1; have := t6.2.1; have := t7.2.1
    have := t8.2.1; have := t9.2.1
    clear t1 t2 t3 t4 t5 t6 t7 t8 t9
    omega
  · have := t1.2.2.2.1; have := t2.2.2.2.1; have := t3.2.2.2.1; have := t4.2.2.2.1; have := t5.2.2.2.1; have := t6.2.2.2.1
    have := t7.2.2.2.1; have := t8.2.1; have := t9.2.1
    clear t1 t2 t3 t4 t5 t6 t7 t8 t9
    omega

theorem Sweep.pass_twice (s : Sweep) (u y j : Nat) :
    (dig s.g2 (j + 1) ≤ dig s.g1 (j + 1) → dig (s.pass u y).g2 j ≤ dig (s.pass u y).g1 j) ∧
    (dig s.f2 (j + 1) ≤ dig s.f1 (j + 1) → dig (s.pass u y).f2 j ≤ dig (s.pass u y).f1 j) := by
  have t6 := orIf_bounds s.g1 u j
  have t7 := orIf_bounds s.f1 u j; have t8 := twice_bounds s.g1 s.g2 u j; have t9 := twice_bounds s.f1 s.f2 u j
  simp only [Sweep.pass]
  constructor
  · intro h; clear t7 t9; omega
  · intro h; clear t6 t8; omega

theorem Sweep.Split.pass {s : Sweep} {now : Bool} {R I u y : Nat} (h : s.Split now R I) (hc : s.choose false = .pass) :
    (s.pass u y).Split now (orIf R u) (orIf I u) := by
  obtain ⟨hl, ho⟩ := Sweep.choose_pass hc
  have r0 := h.rest 0; have o0 := h.own 0; have b0 := h.both 0; have g0 := h.twoG 0; have f0 := h.twoF 0
  simp only [dig_zero] at r0 o0 b0 g0 f0
  have c0 : s.count 0 = s.ones := by simp only [Sweep.count, Sweep.ones, dig_zero]
  rw [c0] at r0 b0
  have hlj : ∀ j, dig (s.pass u y).l j = dig s.l (j + 1) := fun j => dig_half ..
  constructor <;> intro j <;> have r1 := h.rest (j + 1) <;> have o1 := h.own (j + 1) <;> have b1 := h.both (j + 1) <;>
    have tr := orIf_bounds R u j <;> have ti := orIf_bounds I u j <;> have hu := dig_le u j <;>
    have P := s.pass_sums u y j g0 f0 ho <;> have Q := s.pass_twice u y j <;> have T := s.pass_two u y j <;>
    (try rw [hlj])
  · clear T Q b1 b0 o1 o0; omega
  · have t6 := orIf_bounds s.g1 u j; have t7 := orIf_bounds s.f1 u j
    clear P Q T r1 b1 r0 b0
    simp only [Sweep.pass]
    cases now <;> simp only [ite_true, ite_false, Bool.false_eq_true] at o0 o1 ⊢ <;> omega
  · clear Q
    rw [Nat.max_eq_left ho] at b0
    rcases Nat.eq_zero_or_pos (s.count (j + 1)) with hx | hx
    · rw [hx, show max 1 0 = 1 from rfl] at b1
      obtain ⟨P1, P2, P3, P4⟩ := P
      clear T; cases now <;> simp only [ite_true, ite_false, Bool.false_eq_true] at o0 o1 <;> omega
    · have T := T hx
      rw [Nat.max_eq_right hx] at b1
      obtain ⟨P1, P2, P3, P4⟩ := P
      cases now <;> simp only [ite_true, ite_false, Bool.false_eq_true] at o0 o1 <;> omega
  · exact Q.1 (h.twoG _)
  · exact Q.2 (h.twoF _)

theorem Places.Quiet.due_split {Γ Δ : List IRTy} {now : Bool} {ρ : Places Γ Δ} : ∀ {s : Sweep} {R I : Nat}, ρ.Quiet s →
    s.Split now R I → ρ.due R + ρ.due I ≤ ρ.due (R ||| I) := by
  induction ρ with
  | nil => intros; exact Nat.zero_le _
  | wait e u w us su ρ ih =>
      intro s R I h hs
      have h1 := ih h.2 (hs.pass h.1)
      have h2 : R % 2 + I % 2 ≤ (R ||| I) % 2 := by
        obtain ⟨hl, hc⟩ := Sweep.choose_pass h.1
        have := hs.both 0; have := or_mod R I
        simp only [Sweep.count, dig_zero] at *
        unfold Sweep.ones at hc
        omega
      have h3 := Nat.mul_le_mul_right (e.weight + 1) h2
      rw [Nat.add_mul] at h3
      rw [← orIf_or] at h1
      simp only [due]
      omega
  | here m ρ ih => intro s R I h hs; simp only [due, or_half]; exact ih h hs.half
  | copy m ρ ih => intro s R I h hs; simp only [due, or_half]; exact ih h hs.half
  | absent ρ ih => intro s R I h hs; simp only [due, or_half]; exact ih h hs.half

/-- The sets of the sweep have the variables in `S`, and no others. -/
structure Sweep.Covers (s : Sweep) (S : Nat) : Prop where
  le : ∀ j, dig S j ≤ s.count j + dig s.l j
  ge : ∀ j, s.count j + dig s.l j ≤ 10 * dig S j
  twoG : ∀ j, dig s.g2 j ≤ dig s.g1 j
  twoF : ∀ j, dig s.f2 j ≤ dig s.f1 j

theorem Sweep.Covers.half {s : Sweep} {S : Nat} (h : s.Covers S) : s.half.Covers (S / 2) := by
  constructor <;> intro j <;> simp only [Sweep.count, Sweep.half, dig_half]
  · exact h.le (j + 1)
  · exact h.ge (j + 1)
  · exact h.twoG (j + 1)
  · exact h.twoF (j + 1)

theorem Sweep.Covers.used {s : Sweep} {S : Nat} (h : s.Covers S) {copy : Bool} (hc : s.choose copy ≠ .pass) : S % 2 = 1 := by
  have := h.ge 0
  simp only [Sweep.count, dig_zero] at this
  rcases Nat.mod_two_eq_zero_or_one S with h0 | h0
  · rw [h0] at this
    exact absurd (Sweep.choose_unused (by unfold Sweep.ones; omega) (by omega)) hc
  · exact h0

theorem Sweep.Covers.pass {s : Sweep} {S u y : Nat} (h : s.Covers S) (hc : s.choose false = .pass) :
    (s.pass u y).Covers (orIf S u) := by
  obtain ⟨hl, ho⟩ := Sweep.choose_pass hc
  have r0 := h.le 0; have o0 := h.ge 0; have g0 := h.twoG 0; have f0 := h.twoF 0
  simp only [dig_zero] at r0 o0 g0 f0
  have c0 : s.count 0 = s.ones := by simp only [Sweep.count, Sweep.ones, dig_zero]
  rw [c0] at r0 o0
  have hlj : ∀ j, dig (s.pass u y).l j = dig s.l (j + 1) := fun j => dig_half ..
  constructor <;> intro j <;> have r1 := h.le (j + 1) <;> have o1 := h.ge (j + 1) <;>
    have tr := orIf_bounds S u j <;> have hu := dig_le u j <;> have hl1 := dig_le s.l (j + 1) <;>
    have P := s.pass_sums u y j g0 f0 ho <;> have Q := s.pass_twice u y j <;> have T := s.pass_le u y j <;>
    (try rw [hlj])
  · clear T Q o1 o0; omega
  · clear P Q; omega
  · exact Q.1 (h.twoG _)
  · exact Q.2 (h.twoF _)

theorem Sweep.count_le (s : Sweep) (j : Nat) : s.count j ≤ 9 := by
  have := dig_le s.s1 j; have := dig_le s.s2 j; have := dig_le s.s3 j; have := dig_le s.b1 j; have := dig_le s.b2 j
  have := dig_le s.g1 j; have := dig_le s.g2 j; have := dig_le s.f1 j; have := dig_le s.f2 j
  unfold Sweep.count; omega

theorem Sweep.computed_sums (s : Sweep) (u j : Nat) : s.count j ≤ (s.computed u).count j ∧
    dig u j ≤ (s.computed u).count j ∧ (1 ≤ s.count j → dig u j + 1 ≤ (s.computed u).count j) ∧
    (s.computed u).count j ≤ 2 * s.count j + 9 * dig u j ∧ dig u j ≤ dig (s.computed u).g1 j ∧
    (dig s.g2 j ≤ dig s.g1 j → dig (s.computed u).g2 j ≤ dig (s.computed u).g1 j) := by
  have t1 := or_bounds s.g1 u j; have t2 := or_and_bounds s.g1 s.g2 u j; have := dig_le u j
  simp only [Sweep.count, Sweep.computed]
  refine ⟨?_, ?_, ?_, ?_, t1.2.1, ?_⟩ <;> omega

theorem Sweep.Covers.computed {s : Sweep} {S : Nat} (h : s.Covers S) (u : Nat) : (s.computed u).Covers (S ||| u) := by
  constructor <;> intro j <;> have r1 := h.le j <;> have o1 := h.ge j <;> have P := s.computed_sums u j <;>
    have C := (s.computed u).count_le j <;> have t := or_bounds S u j <;> have hu := dig_le u j <;> have hl := dig_le s.l j <;>
    (try rw [show (s.computed u).l = s.l from rfl])
  · clear hl; have := P.1; have := P.2.1; clear P; omega
  · have P4 := P.2.2.2.1; clear P
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp t.2.2.2 with hz | hz <;> omega
  · exact P.2.2.2.2.2 (h.twoG j)
  · exact h.twoF j

theorem Sweep.Covers.split_computed {s : Sweep} {S : Nat} (h : s.Covers S) (u : Nat) : (s.computed u).Split true S u := by
  have C := h.computed u
  refine ⟨?_, ?_, ?_, C.twoG, C.twoF⟩ <;> intro j <;> have r1 := h.le j <;> have P := s.computed_sums u j <;>
    have hu := dig_le u j <;> have hs := dig_le S j <;> (try rw [show (s.computed u).l = s.l from rfl])
  · have := P.1; clear P; omega
  · exact P.2.2.2.2.1
  · rcases Nat.eq_zero_or_pos (s.count j) with hx | hx
    · have := P.1; have := P.2.1; clear P; omega
    · have := P.1; have := P.2.2.1 hx; clear P; omega

theorem Sweep.called_sums (s : Sweep) (u j : Nat) : s.count j ≤ (s.called u).count j ∧
    dig u j ≤ (s.called u).count j ∧ (1 ≤ s.count j → dig u j + 1 ≤ (s.called u).count j) ∧
    (s.called u).count j ≤ 2 * s.count j + 9 * dig u j ∧ dig u j ≤ dig (s.called u).f1 j ∧
    (dig s.f2 j ≤ dig s.f1 j → dig (s.called u).f2 j ≤ dig (s.called u).f1 j) := by
  have t1 := or_bounds s.f1 u j; have t2 := or_and_bounds s.f1 s.f2 u j; have := dig_le u j
  simp only [Sweep.count, Sweep.called]
  refine ⟨?_, ?_, ?_, ?_, t1.2.1, ?_⟩ <;> omega

theorem Sweep.Covers.called {s : Sweep} {S : Nat} (h : s.Covers S) (u : Nat) : (s.called u).Covers (S ||| u) := by
  constructor <;> intro j <;> have r1 := h.le j <;> have o1 := h.ge j <;> have P := s.called_sums u j <;>
    have C := (s.called u).count_le j <;> have t := or_bounds S u j <;> have hu := dig_le u j <;> have hl := dig_le s.l j <;>
    (try rw [show (s.called u).l = s.l from rfl])
  · clear hl; have := P.1; have := P.2.1; clear P; omega
  · have P4 := P.2.2.2.1; clear P
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp t.2.2.2 with hz | hz <;> omega
  · exact h.twoG j
  · exact P.2.2.2.2.2 (h.twoF j)

theorem Sweep.Covers.split_called {s : Sweep} {S : Nat} (h : s.Covers S) (u : Nat) : (s.called u).Split false S u := by
  have C := h.called u
  refine ⟨?_, ?_, ?_, C.twoG, C.twoF⟩ <;> intro j <;> have r1 := h.le j <;> have P := s.called_sums u j <;>
    have hu := dig_le u j <;> have hs := dig_le S j <;> (try rw [show (s.called u).l = s.l from rfl])
  · have := P.1; clear P; omega
  · exact P.2.2.2.2.1
  · rcases Nat.eq_zero_or_pos (s.count j) with hx | hx
    · have := P.1; have := P.2.1; clear P; omega
    · have := P.1; have := P.2.2.1 hx; clear P; omega

/-! ## A value that gets its place -/

/-- How deep a program is, where a part below `n` new variables counts as `n` deeper. -/
def IRExpr.height {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 1
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => e.height + 1
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => max a.height b.height + 1
  | .ite a b c | .natCase a b c | .sumCase a b c | .natFoldStop a b c => max (max a.height b.height) c.height + 1
  | .listCase a b c | .natFold a b c | .listFoldStop a b c => max (max a.height b.height) c.height + 2
  | .natFoldFun a b c | .listFold a b c => max (max a.height b.height) c.height + 3
  | .listFoldFun a b c => max (max a.height b.height) c.height + 4

/-- An expression without binders and at most `n` deep. -/
def IRExpr.tiny {Γ : List IRTy} {A : IRTy} : Nat → IRExpr Γ A → Prop
  | _, .var _ | _, .unitLit | _, .bLit _ | _, .nLit _ | _, .nil => True
  | n + 1, .succ e | n + 1, .fst e | n + 1, .snd e | n + 1, .inl e | n + 1, .inr e => e.tiny n
  | n + 1, .natOp _ a b | n + 1, .pair a b | n + 1, .cons a b | n + 1, .app a b => a.tiny n ∧ b.tiny n
  | _, _ => False

theorem IRExpr.tiny_rename {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ {Δ : List IRTy} (r : IRRen Δ Γ) (n : Nat), e.tiny n →
    (e.rename r).tiny n := by
  induction e <;> intro Δ r n h <;> cases n <;> simp_all only [tiny, IRExpr.rename, and_self]

theorem tiny_weaken {Γ : List IRTy} {A X : IRTy} {e : IRExpr Γ A} {n : Nat} (h : e.tiny n) : (e.weaken1 (B := X)).tiny n :=
  e.tiny_rename _ n h

namespace Places

/-- What the pass keeps: each value that waits comes with what it uses, its scope and depth stay below `H`, and only small
    expressions are copied. -/
def Fit (H : Nat) {Γ Δ : List IRTy} : Places Γ Δ → Prop
  | .nil => True
  | .here _ ρ | .absent ρ => ρ.Fit H
  | .copy e ρ => e.tiny 2 ∧ ρ.Fit H
  | .wait (Γ' := Γ') e u w used _ ρ =>
      (u = e.usesIn [] ∧ used = u.used <<< w.count ∧ Γ'.length + e.height ≤ H) ∧ ρ.Fit H

theorem Fit.shift {H : Nat} {Γ Δ : List IRTy} {X : IRTy} {ρ : Places Γ Δ} (h : ρ.Fit H) : (ρ.shift (X := X)).Fit H := by
  induction ρ with
  | nil => trivial
  | here m ρ ih => exact ih h
  | absent ρ ih => exact ih h
  | copy e ρ ih => exact ⟨tiny_weaken h.1, ih h.2⟩
  | wait e u w us su ρ ih => exact ⟨h.1, ih h.2⟩

theorem Fit.tail {H : Nat} {Γ Δ : List IRTy} {X : IRTy} {ρ : Places (X :: Γ) Δ} (h : ρ.Fit H) : ρ.tail.Fit H := by
  cases ρ <;> first | exact h | exact h.2

theorem Fit.drop {H : Nat} {Γ Γ' Δ : List IRTy} (w : Skip Γ Γ') : ∀ {ρ : Places Γ Δ}, ρ.Fit H → (ρ.drop w).Fit H := by
  induction w with
  | stay => exact fun h => h
  | next w ih => exact fun h => ih h.tail

/-- A value that gets its place uses up its weight, and one more variable is known where the rest goes on. -/
def Pick.Pays (H : Nat) {Γ Δ : List IRTy} (S known due : Nat) : Pick Γ Δ → Prop
  | .val (Γ' := Γ') e u ρ' ρ | .fn (Γ' := Γ') e u ρ' ρ =>
      (u = e.usesIn [] ∧ Γ'.length + e.height ≤ H ∧ ρ'.Fit H ∧ ρ.Fit H) ∧
        ρ'.due u.used + ρ.due S + (e.weight + 1) ≤ due ∧ known + 1 ≤ ρ'.known u.used + ρ.known S
  | .small _ ρ => ρ.Fit H ∧ ρ.due S ≤ due ∧ known + 1 ≤ ρ.known S

theorem pick_pays {H : Nat} {Γ Δ : List IRTy} {now : Bool} {ρ : Places Γ Δ} : ∀ {s : Sweep} {S i : Nat}, ρ.Last s now i →
    s.Covers S → ρ.Fit H → ∃ p, ρ.pick now i = some p ∧ p.Pays H S (ρ.known S) (ρ.due S) := by
  induction ρ with
  | nil => intro s S i h; cases i <;> exact h.elim
  | here m ρ ih =>
      intro s S i h hs hf
      cases i with
      | zero => exact h.elim
      | succ i =>
          obtain ⟨p, hp, hp2⟩ := ih h hs.half hf
          refine ⟨_, by unfold pick; rw [hp]; rfl, ?_⟩
          cases p with
          | small e ρ₁ => exact ⟨hp2.1, hp2.2.1, by have := hp2.2.2; simp only [known]; omega⟩
          | val e u ρ' ρ₁ => exact ⟨hp2.1, hp2.2.1, by have := hp2.2.2; simp only [known]; omega⟩
          | fn e u ρ' ρ₁ => exact ⟨hp2.1, hp2.2.1, by have := hp2.2.2; simp only [known]; omega⟩
  | absent ρ ih =>
      intro s S i h hs hf
      cases i with
      | zero => exact h.elim
      | succ i =>
          obtain ⟨p, hp, hp2⟩ := ih h hs.half hf
          refine ⟨_, by unfold pick; rw [hp]; rfl, ?_⟩
          cases p with
          | small e ρ₁ => exact hp2
          | val e u ρ' ρ₁ => exact hp2
          | fn e u ρ' ρ₁ => exact hp2
  | copy e ρ ih =>
      intro s S i h hs hf
      cases i with
      | zero =>
          have h1 := hs.used (by rw [h.1]; intro h; cases h)
          exact ⟨_, rfl, hf.2.shift, by simp only [due, due_shift]; exact Nat.le_refl _,
            by simp only [known, known_shift]; omega⟩
      | succ i =>
          obtain ⟨p, hp, hp2⟩ := ih h hs.half hf.2
          refine ⟨_, by unfold pick; rw [hp]; rfl, ?_⟩
          cases p with
          | small e ρ₁ => exact ⟨⟨tiny_weaken hf.1, hp2.1⟩, hp2.2.1, by have := hp2.2.2; simp only [known]; omega⟩
          | val e u ρ' ρ₁ =>
              exact ⟨⟨hp2.1.1, hp2.1.2.1, hp2.1.2.2.1, tiny_weaken hf.1, hp2.1.2.2.2⟩, hp2.2.1,
                by have := hp2.2.2; simp only [known]; omega⟩
          | fn e u ρ' ρ₁ =>
              exact ⟨⟨hp2.1.1, hp2.1.2.1, hp2.1.2.2.1, tiny_weaken hf.1, hp2.1.2.2.2⟩, hp2.2.1,
                by have := hp2.2.2; simp only [known]; omega⟩
  | wait e u w us su ρ ih =>
      intro s S i h hs hf
      cases i with
      | zero =>
          have h1 := hs.used (copy := false)
            (by rcases h with h | h <;> rw [h.1] <;> intro h <;> cases h)
          have hS : orIf S us = S / 2 ||| us := by unfold orIf; rw [h1]; rfl
          have hk := ρ.known_or_le (S / 2) us
          rcases h with ⟨_, rfl, h⟩ | ⟨_, rfl, h⟩
          · have hd := h.due_split (hs.half.split_computed us)
            refine ⟨_, rfl, ⟨hf.1.1, hf.1.2.2, hf.2.drop w, hf.2.shift⟩, ?_, ?_⟩ <;>
              simp only [known, due, known_shift, due_shift, known_drop, due_drop, ← hf.1.2.1, hS, h1] <;> omega
          · have hd := h.due_split (hs.half.split_called us)
            refine ⟨_, rfl, ⟨hf.1.1, hf.1.2.2, hf.2.drop w, ⟨trivial, trivial⟩, hf.2.shift⟩, ?_, ?_⟩ <;>
              simp only [known, due, known_shift, due_shift, known_drop, due_drop, ← hf.1.2.1, hS, h1] <;> omega
      | succ i =>
          have H : ∃ p, ρ.pick now i = some p ∧ p.Pays H (orIf S us) (ρ.known (orIf S us)) (ρ.due (orIf S us)) := by
            unfold Last at h
            split at h
            · next hc => exact ih h (hs.pass hc) hf.2
            · next hc =>
                have h1 := hs.used (copy := false) (by rw [hc]; intro h; cases h)
                have hS : orIf S us = S / 2 ||| us := by unfold orIf; rw [h1]; rfl
                rw [hS]; exact ih h (hs.half.computed us) hf.2
            · next hc =>
                have h1 := hs.used (copy := false) (by rw [hc]; intro h; cases h)
                have hS : orIf S us = S / 2 ||| us := by unfold orIf; rw [h1]; rfl
                rw [hS]; exact ih h (hs.half.called us) hf.2
          obtain ⟨p, hp, hp2⟩ := H
          refine ⟨_, by unfold pick; rw [hp]; rfl, ?_⟩
          cases p with
          | small e ρ₁ => exact ⟨⟨hf.1, hp2.1⟩, Nat.add_le_add_left hp2.2.1 _, hp2.2.2⟩
          | val e u ρ' ρ₁ =>
              exact ⟨⟨hp2.1.1, hp2.1.2.1, hp2.1.2.2.1, hf.1, hp2.1.2.2.2⟩, by have := hp2.2.1; simp only [due]; omega, hp2.2.2⟩
          | fn e u ρ' ρ₁ =>
              exact ⟨⟨hp2.1.1, hp2.1.2.1, hp2.1.2.2.1, hf.1, hp2.1.2.2.2⟩, by have := hp2.2.1; simp only [due]; omega, hp2.2.2⟩

end Places

/-! ## What a program needs -/

/-- How many variables a set has. -/
def pop (n : Nat) : Nat := if n = 0 then 0 else n % 2 + pop (n / 2)

theorem pop_step (n : Nat) : pop n = n % 2 + pop (n / 2) := by
  rw [pop]; split
  · next h => subst h; rw [pop]; rfl
  · rfl

theorem pop_or_le (a : Nat) : ∀ b, pop (a ||| b) ≤ pop a + pop b := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
      intro b
      by_cases h : a = 0
      · rw [h, Nat.zero_or]; exact Nat.le_add_left _ _
      · have := ih (a / 2) (by omega) (b / 2); have := or_mod a b
        rw [pop_step (a ||| b), pop_step a, pop_step b, or_half]; omega

theorem pop_shiftRight_le (n m : Nat) : pop (n >>> m) ≤ pop n := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => have := pop_step (n >>> m); rw [Nat.shiftRight_succ]; omega

theorem pop_shiftLeft (n m : Nat) : pop (n <<< m) = pop n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pop_step, Places.shiftLeft_succ_mod, Places.shiftLeft_succ_half, ih, Nat.zero_add]

theorem pop_one (i : Nat) : pop (1 <<< i) = 1 := by rw [pop_shiftLeft, pop_step, show 1 / 2 = 0 from rfl, pop]; rfl

/-- The nodes that `Uses.stops` can look at. -/
def Uses.spine : Uses → Nat
  | .node _ _ (.bind _) _ b _ => b.spine + 1
  | .node _ _ (.branch ..) _ b c => b.spine + c.spine + 1
  | _ => 1

/-- Twice the number of variables that an argument uses. -/
def UseItem.load : UseItem → Nat
  | .arg u _ => 2 * pop u.used
  | _ => 0

def loads : List UseItem → Nat
  | [] => 0
  | i :: st => i.load + loads st

/-- The number of arguments. -/
def args : List UseItem → Nat
  | [] => 0
  | .arg _ _ :: st => args st + 1
  | _ :: st => args st

theorem loads_zero : ∀ {st : List UseItem}, args st = 0 → loads st = 0
  | [], _ => rfl
  | .fst :: st, h => by have := loads_zero (st := st) h; simp only [loads, UseItem.load, this]
  | .snd :: st, h => by have := loads_zero (st := st) h; simp only [loads, UseItem.load, this]

theorem args_under (k : Nat) (st : List UseItem) : args (st.map (·.under k)) = args st := by
  induction st with
  | nil => rfl
  | cons i st ih => cases i <;> first | exact ih | exact congrArg (· + 1) ih

theorem loads_under (k : Nat) (st : List UseItem) : loads (st.map (·.under k)) = loads st := by
  induction st with
  | nil => rfl
  | cons i st ih => rw [List.map_cons, loads, loads, ih]; cases i <;> rfl

theorem orIf_eq (S u : Nat) : S >>> 1 ||| (if S.testBit 0 then u else 0) = orIf S u := by
  unfold orIf; rw [Nat.testBit_zero]
  by_cases h : S % 2 = 1 <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Nat.or_zero] <;> rfl

theorem Uses.used_bind (n : Nat) (a b : Uses) : (Uses.bind n a b).used = orIf b.used (a.used <<< n) := orIf_eq ..

theorem pop_orIf_le (S u : Nat) : pop (orIf S u) ≤ pop S + pop u := by
  have := pop_or_le (S / 2) u; have := pop_step S
  unfold orIf; split <;> omega

/-- A program weighs at least twice the number of its variables, and more than the nodes that decide whether a fold can stop. -/
theorem IRExpr.usesIn_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ st : List UseItem, args st ≤ e.takes →
    2 * pop (e.usesIn st).used + (e.usesIn st).spine + 1 ≤ e.weight + loads st := by
  have flat : ∀ (a b c : Uses) (wa wb wc : Nat) (st : List UseItem), 2 * pop a.used ≤ wa → 2 * pop b.used ≤ wb →
      2 * pop c.used ≤ wc → 2 * pop (Uses.flat a b c).used + (Uses.flat a b c).spine + 1 ≤ wa + wb + wc + 5 + loads st := by
    intro a b c wa wb wc st ha hb hc
    have h1 := pop_or_le (a.used ||| b.used) c.used; have h2 := pop_or_le a.used b.used
    show 2 * pop (a.used ||| b.used ||| c.used) + 1 + 1 ≤ _
    omega
  have loop : ∀ (m : Nat) (a b c : Uses) (wa wb wc : Nat) (st : List UseItem), 2 * pop a.used ≤ wa → 2 * pop b.used ≤ wb →
      2 * pop c.used ≤ wc → 2 * pop (Uses.loop m a b c).used + (Uses.loop m a b c).spine + 1 ≤ wa + wb + wc + 5 + loads st := by
    intro m a b c wa wb wc st ha hb hc
    have h1 := pop_or_le (a.used ||| b.used >>> m) c.used; have h2 := pop_or_le a.used (b.used >>> m)
    have h3 := pop_shiftRight_le b.used m
    show 2 * pop (a.used ||| b.used >>> m ||| c.used) + 1 + 1 ≤ _
    omega
  have branch : ∀ (m n : Nat) (on : Option Nat) (a b c : Uses) (wa wb wc : Nat) (st : List UseItem), 2 * pop a.used ≤ wa →
      2 * pop b.used + b.spine + 1 ≤ wb → 2 * pop c.used + c.spine + 1 ≤ wc →
      2 * pop (Uses.branch m n on a b c).used + (Uses.branch m n on a b c).spine + 1 ≤ wa + wb + wc + 5 + loads st := by
    intro m n on a b c wa wb wc st ha hb hc
    have h1 := pop_or_le (a.used ||| b.used >>> m) (c.used >>> n); have h2 := pop_or_le a.used (b.used >>> m)
    have h3 := pop_shiftRight_le b.used m; have h4 := pop_shiftRight_le c.used n
    show 2 * pop (a.used ||| b.used >>> m ||| c.used >>> n) + (b.spine + c.spine + 1) + 1 ≤ _
    omega
  have zero : 2 * pop Uses.none.used ≤ 0 := by show 2 * pop 0 ≤ 0; rw [pop]; exact Nat.le_refl _
  have own : ∀ {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A}, (∀ st : List UseItem, args st ≤ e.takes →
      2 * pop (e.usesIn st).used + (e.usesIn st).spine + 1 ≤ e.weight + loads st) → 2 * pop (e.usesIn []).used ≤ e.weight := by
    intro Γ A e h; have := h [] (Nat.zero_le _); simp only [loads] at this; omega
  have through : ∀ {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A} (k : Nat) {st : List UseItem}, (∀ st : List UseItem, args st ≤ e.takes →
      2 * pop (e.usesIn st).used + (e.usesIn st).spine + 1 ≤ e.weight + loads st) → args st ≤ 0 →
      2 * pop (e.usesIn (st.map (·.under k))).used + (e.usesIn (st.map (·.under k))).spine + 1 ≤ e.weight := by
    intro Γ A e k st h h0
    have := h (st.map (·.under k)) (by rw [args_under]; omega)
    rw [loads_under, loads_zero (Nat.le_zero.mp h0)] at this; exact this
  have through0 : ∀ {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A} {st : List UseItem}, (∀ st : List UseItem, args st ≤ e.takes →
      2 * pop (e.usesIn st).used + (e.usesIn st).spine + 1 ≤ e.weight + loads st) → args st ≤ 0 →
      2 * pop (e.usesIn st).used + (e.usesIn st).spine + 1 ≤ e.weight := by
    intro Γ A e st h h0
    have := h st (by omega)
    rw [loads_zero (Nat.le_zero.mp h0)] at this; exact this
  induction e with
  | var m => intro st _; show 2 * pop (1 <<< m.idx) + 1 + 1 ≤ 5 + _; rw [pop_one]; omega
  | unitLit | bLit | nLit | nil => intro st _; exact flat _ _ _ 0 0 0 st zero zero zero
  | succ e ih | inl e ih | inr e ih => intro st _; exact flat _ _ _ _ 0 0 st (own ih) zero zero
  | fst e ih => intro st h; have := ih (.fst :: st) (Nat.le_trans h (Nat.zero_le _)); simp only [usesIn, weight, loads, UseItem.load] at *; omega
  | snd e ih => intro st h; have := ih (.snd :: st) (Nat.le_trans h (Nat.zero_le _)); simp only [usesIn, weight, loads, UseItem.load] at *; omega
  | natOp o a b iha ihb | cons a b iha ihb => intro st _; exact flat _ _ _ _ _ 0 st (own iha) (own ihb) zero
  | pair a b iha ihb =>
      intro st h
      unfold usesIn
      split
      · next st => have := iha st (Nat.le_trans h (Nat.zero_le _)); simp only [weight, loads, UseItem.load] at *; omega
      · next st => have := ihb st (Nat.le_trans h (Nat.zero_le _)); simp only [weight, loads, UseItem.load] at *; omega
      · exact flat _ _ _ _ _ 0 st (own iha) (own ihb) zero
  | app f a ihf iha =>
      intro st h
      unfold usesIn
      split
      · exact flat _ _ _ _ _ 0 st (own ihf) (own iha) zero
      · next h0 =>
          have h1 := ihf (.arg (a.usesIn []) 0 :: st) (by simp only [takes, args] at *; omega)
          have h2 := own iha
          simp only [weight, loads, UseItem.load] at *; omega
  | ite c t e ihc iht ihe => intro st h; exact branch 0 0 _ _ _ _ _ _ _ st (own ihc) (through0 iht h) (through0 ihe h)
  | natCase z s n ihz ihs ihn =>
      intro st h; have := branch 0 1 n.varIdx? _ _ _ _ _ _ st (own ihn) (through0 ihz h) (through 1 ihs h)
      simp only [usesIn, weight] at *; omega
  | sumCase u v s ihu ihv ihs =>
      intro st h; have := branch 1 1 none _ _ _ _ _ _ st (own ihs) (through 1 ihu h) (through 1 ihv h)
      simp only [usesIn, weight] at *; omega
  | listCase z c xs ihz ihc ihxs =>
      intro st h; have := branch 0 2 xs.varIdx? _ _ _ _ _ _ st (own ihxs) (through0 ihz h) (through 2 ihc h)
      simp only [usesIn, weight] at *; omega
  | natFold z s n ihz ihs ihn => intro st _; have := loop 2 _ _ _ _ _ _ st (own ihn) (own ihs) (own ihz); simp only [usesIn, weight] at *; omega
  | natFoldFun z s n ihz ihs ihn => intro st _; have := loop 3 _ _ _ _ _ _ st (own ihn) (own ihs) (own ihz); simp only [usesIn, weight] at *; omega
  | natFoldStop z s n ihz ihs ihn => intro st _; have := loop 1 _ _ _ _ _ _ st (own ihn) (own ihs) (own ihz); simp only [usesIn, weight] at *; omega
  | listFold z s n ihz ihs ihn => intro st _; have := loop 3 _ _ _ _ _ _ st (own ihn) (own ihs) (own ihz); simp only [usesIn, weight] at *; omega
  | listFoldFun z s n ihz ihs ihn => intro st _; have := loop 4 _ _ _ _ _ _ st (own ihn) (own ihs) (own ihz); simp only [usesIn, weight] at *; omega
  | listFoldStop z s n ihz ihs ihn => intro st _; have := loop 2 _ _ _ _ _ _ st (own ihn) (own ihs) (own ihz); simp only [usesIn, weight] at *; omega
  | lam b ih =>
      intro st h
      unfold usesIn
      split
      · next u n st =>
          have h1 := ih (st.map (·.under 1)) (by rw [args_under]; simp only [takes, args] at h; omega)
          have h2 := pop_orIf_le (b.usesIn (st.map (·.under 1))).used (u.used <<< n)
          rw [pop_shiftLeft] at h2; rw [loads_under] at h1
          rw [Uses.used_bind]
          show 2 * pop _ + ((b.usesIn (st.map (·.under 1))).spine + 1) + 1 ≤ b.weight + 5 + (2 * pop u.used + loads st)
          omega
      · have h1 := own ih; have h2 := pop_shiftRight_le (b.usesIn []).used 1
        show 2 * pop ((b.usesIn []).used >>> 1) + 1 + 1 ≤ b.weight + 5 + loads st
        omega
  | letIn a b iha ihb =>
      intro st h
      have h1 := ihb (st.map (·.under 1)) (by rw [args_under]; exact h)
      have h2 := pop_orIf_le (b.usesIn (st.map (·.under 1))).used ((a.usesIn []).used <<< 0)
      have h3 := own iha
      rw [pop_shiftLeft] at h2; rw [loads_under] at h1
      show 2 * pop (Uses.bind 0 _ _).used + ((b.usesIn (st.map (·.under 1))).spine + 1) + 1 ≤ a.weight + b.weight + 5 + loads st
      rw [Uses.used_bind]
      omega

/-! ## The steps of the parts of the pass -/

count_steps optBind optMap IRRen.lift IRExpr.rename IRExpr.weaken1
count_steps Uses.used Uses.sure Uses.a Uses.b Uses.c
count_steps Uses.var Uses.flat Uses.bind Uses.branch Uses.loop Uses.fn
count_steps IRExpr.takes IRMem.idx IRExpr.varIdx? UseItem.under
count_steps IRExpr.usesIn
count_steps notVar orIf Uses.stops Skip.count Places.shift Places.lift Places.id Places.tail Places.drop Places.find Places.give
count_steps Places.reaches Places.Pick.map
count_steps Places.pick
count_steps bit Sweep.choose Sweep.half twice Sweep.computed Sweep.called Sweep.pass Sweep.left Places.sweep Uses.toSweep
count_steps Then.under Then.close Then.stop? IRExpr.small? IRExpr.var? Places.bind IRExpr.lamBody? IRExpr.listFoldFun? Uses.isFn
count_steps IRExpr.build
count_steps IRExpr.goOn IRExpr.settle Places.splits IRExpr.node
count_steps IRExpr.place IRExpr.nodes IRExpr.placeAll IRExpr.optDemand

theorem IRExpr.rename_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ {Δ : List IRTy} (r : IRRen Δ Γ)
    (rs : ∀ {A : IRTy}, IRMem Γ A → Nat), (∀ {A : IRTy} (m : IRMem Γ A), rs m = 0) → ∀ n, e.tiny n →
    rename.steps r rs e + 1 ≤ 3 * 2 ^ n := by
  induction e with
  | var m => intro Δ r rs h n ht; have := Nat.two_pow_pos n; unfold_steps; simp only [h]; omega
  | unitLit | bLit | nLit | nil => intro Δ r rs h n ht; have := Nat.two_pow_pos n; unfold_steps; omega
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih =>
      intro Δ r rs h n ht
      cases n with
      | zero => exact ht.elim
      | succ n => have := ih r (fun {A} a => rs a) h n ht; unfold_steps; simp only [Nat.pow_succ]; omega
  | natOp o a b iha ihb | pair a b iha ihb | cons a b iha ihb | app a b iha ihb =>
      intro Δ r rs h n ht
      cases n with
      | zero => exact ht.elim
      | succ n =>
          have := iha r (fun {A} a => rs a) h n ht.1; have := ihb r (fun {A} a => rs a) h n ht.2
          unfold_steps; simp only [Nat.pow_succ]; omega
  | _ => intro Δ r rs h n ht; cases n <;> exact ht.elim

theorem IRExpr.weaken1_steps_le {Γ : List IRTy} {A X : IRTy} (e : IRExpr Γ A) (h : e.tiny 2) :
    weaken1.steps (B := X) e ≤ 12 := by
  have := e.rename_steps_le (Δ := X :: Γ) (fun m => .there m) (fun _ => 0) (fun _ => rfl) 2 h
  unfold_steps; omega

namespace Places

theorem shift_steps_le {H : Nat} {Γ Δ : List IRTy} {X : IRTy} (ρ : Places Γ Δ) (h : ρ.Fit H) :
    shift.steps (X := X) ρ ≤ 29 * Γ.length + 1 := by
  induction ρ with
  | nil => unfold_steps; omega
  | here m ρ ih => have := ih h; unfold_steps; simp only [List.length_cons]; omega
  | absent ρ ih => have := ih h; unfold_steps; simp only [List.length_cons]; omega
  | wait e u w us su ρ ih => have := ih h.2; unfold_steps; simp only [List.length_cons]; omega
  | copy e ρ ih => have := ih h.2; have := e.weaken1_steps_le (X := X) h.1; unfold_steps; simp only [List.length_cons]; omega

theorem id_fit : ∀ (Γ : List IRTy), (id : Places Γ Γ).Fit 0
  | [] => trivial
  | _ :: Γ => (id_fit Γ).shift

/-- The start of the walk. A program has no variables there, so this is one step for `optDemand`. -/
theorem id_steps_le : ∀ (Γ : List IRTy), id.steps (Γ := Γ) ≤ 29 * (Γ.length * Γ.length) + 3 * Γ.length + 1
  | [] => Nat.le_refl _
  | X :: Γ => by
      have := id_steps_le Γ
      have := (id : Places Γ Γ).shift_steps_le (X := X) (id_fit Γ)
      have : lift.steps (X := X) (id : Places Γ Γ) = shift.steps (X := X) (id : Places Γ Γ) + 1 := rfl
      unfold_steps
      simp only [List.length_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

theorem tail_steps {Γ Δ : List IRTy} {X : IRTy} (ρ : Places (X :: Γ) Δ) : tail.steps ρ = 1 := by cases ρ <;> rfl

theorem drop_steps {Γ Γ' Δ : List IRTy} (w : Skip Γ Γ') : ∀ (ρ : Places Γ Δ), drop.steps w ρ = 2 * w.count + 1 := by
  induction w with
  | stay => intro ρ; rfl
  | next w ih => intro ρ; unfold_steps; simp only [tail_steps, ih, Skip.count]; omega

theorem _root_.Feijoa.Extract.Skip.count_le {Γ Γ' : List IRTy} (w : Skip Γ Γ') : w.count + Γ'.length = Γ.length := by
  induction w with
  | stay => exact Nat.zero_add _
  | next w ih => simp only [Skip.count, List.length_cons]; omega

theorem find_steps_le {Γ Δ : List IRTy} {A : IRTy} (m : IRMem Γ A) : ∀ (ρ : Places Γ Δ), find.steps m ρ ≤ 2 * Γ.length + 2 := by
  induction m with
  | here =>
      intro ρ; cases ρ with
      | wait e u w us su ρ => unfold_steps; have := w.count_le; simp only [drop_steps, List.length_cons]; omega
      | _ => unfold_steps; omega
  | there m ih => intro ρ; have := ih ρ.tail; unfold_steps; simp only [tail_steps, List.length_cons]; omega

theorem give_steps_le {Γ Δ : List IRTy} {A : IRTy} (r : IRMem Γ A) (m : IRMem Δ A) : ∀ (ρ : Places Γ Δ),
    give.steps r m ρ ≤ Γ.length := by
  induction r with
  | here => intro ρ; cases ρ <;> unfold_steps <;> simp only [List.length_cons] <;> omega
  | there r ih => intro ρ; cases ρ <;> (next ρ => have := ih m ρ; unfold_steps; simp only [List.length_cons]; omega)

theorem reaches_steps_le {Γ Δ : List IRTy} (ρ : Places Γ Δ) : ∀ (used r : Nat), reaches.steps used r ρ ≤ 2 * Γ.length + 1 := by
  induction ρ with
  | nil => intro u r; cases r <;> unfold_steps <;> omega
  | _ =>
      intro u r
      cases r with
      | zero => unfold_steps; omega
      | succ r =>
          next ρ ih =>
            unfold_steps; simp only [List.length_cons, show ∀ a b, orIf.steps a b = 1 from fun _ _ => rfl]; use_bounds [ih]; omega

theorem _root_.Feijoa.Extract.Sweep.choose_steps_le (s : Sweep) (copy : Bool) : Sweep.choose.steps s copy ≤ 16 := by
  have : ∀ n, bit.steps n = 1 := fun _ => rfl
  unfold_steps
  simp only [this]
  (repeat' split) <;> first | omega | (cases decide (bit s.y1 = 1) <;> decide)

theorem sweep_steps_le {Γ Δ : List IRTy} (ρ : Places Γ Δ) : ∀ (s : Sweep) (i : Nat) (best : Option (Nat × Bool)),
    sweep.steps s i best ρ ≤ 30 * Γ.length + 1 := by
  induction ρ with
  | nil => intros; unfold_steps; omega
  | _ =>
      intro s i best
      next ρ ih =>
        unfold_steps; simp only [List.length_cons]
        have := s.choose_steps_le true; have := s.choose_steps_le false
        simp only [show ∀ s, Sweep.left.steps s = 1 from fun _ => rfl, show ∀ s, Sweep.half.steps s = 1 from fun _ => rfl, show ∀ s u, Sweep.computed.steps s u = 1 from fun _ _ => rfl,
          show ∀ s u, Sweep.called.steps s u = 1 from fun _ _ => rfl, show ∀ s u v, Sweep.pass.steps s u v = 12 from fun _ _ _ => rfl]
        (repeat' split) <;> (use_bounds [ih]; omega)

theorem _root_.Feijoa.Extract.Uses.toSweep_steps_le (u : Uses) : Uses.toSweep.steps u ≤ 8 := by
  cases u with
  | none => unfold_steps; omega
  | node _ _ s a b c => cases s <;> unfold_steps <;>
      (try simp only [show ∀ u, Uses.used.steps u = 1 from fun u => by cases u <;> rfl,
        show ∀ u, Uses.sure.steps u = 1 from fun u => by cases u <;> rfl]) <;> omega

theorem map_steps_le {α β : Type} (f : α → β) (fs : α → Nat) (c : Nat) (h : ∀ a, fs a ≤ c) (o : Option α) :
    Option.map.steps f fs o ≤ c + 1 := by
  cases o with
  | none => unfold_steps; omega
  | some a => have := h a; unfold_steps; omega

theorem pickMap_steps_le {Γ Γ₂ Δ : List IRTy} (f : {Y : IRTy} → Places Γ (Y :: Δ) → Places Γ₂ (Y :: Δ))
    (fs : {Y : IRTy} → Places Γ (Y :: Δ) → Nat) (c : Nat) (h : ∀ {Y : IRTy} (ρ : Places Γ (Y :: Δ)), fs ρ ≤ c) (p : Pick Γ Δ) :
    Pick.map.steps f fs p ≤ c + 1 := by
  cases p <;> unfold_steps <;> exact Nat.succ_le_succ (h _)

theorem pick_steps_le {H : Nat} {Γ Δ : List IRTy} (now : Bool) (ρ : Places Γ Δ) : ∀ (i : Nat), ρ.Fit H →
    pick.steps now i ρ ≤ 32 * Γ.length + 1 := by
  induction ρ with
  | nil => intro i _; cases i <;> (unfold_steps; omega)
  | here m ρ ih =>
      intro i h
      cases i with
      | zero => unfold_steps; omega
      | succ i =>
          have := ih i h; unfold_steps; simp only [List.length_cons]
          refine Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left (map_steps_le _ _ 1 (fun p => ?_) _) _)) (by omega)
          exact pickMap_steps_le _ _ 0 (fun _ => Nat.le_refl _) p
  | absent ρ ih =>
      intro i h
      cases i with
      | zero => unfold_steps; omega
      | succ i =>
          have := ih i h; unfold_steps; simp only [List.length_cons]
          refine Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left (map_steps_le _ _ 1 (fun p => ?_) _) _)) (by omega)
          exact pickMap_steps_le _ _ 0 (fun _ => Nat.le_refl _) p
  | copy e ρ ih =>
      intro i h
      cases i with
      | zero => have := fun X => ρ.shift_steps_le (X := X) h.2; unfold_steps; simp only [List.length_cons]; use_bounds []; omega
      | succ i =>
          have := ih i h.2; unfold_steps; simp only [List.length_cons]
          refine Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left (map_steps_le _ _ 13 (fun p => ?_) _) _)) (by omega)
          exact pickMap_steps_le _ _ 12 (fun _ => e.weaken1_steps_le h.1) p
  | @wait Γ Γ' Δ A e u w us su ρ ih =>
      intro i h
      cases i with
      | zero =>
          have := @shift_steps_le H; have := w.count_le
          unfold_steps; simp only [List.length_cons, drop_steps]
          have h1 := ρ.shift_steps_le (X := A) h.2; have h2 := ρ.shift_steps_le (X := .arr .unit A) h.2
          split <;> omega
      | succ i =>
          have := ih i h.2; unfold_steps; simp only [List.length_cons]
          refine Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left (map_steps_le _ _ 1 (fun p => ?_) _) _)) (by omega)
          exact pickMap_steps_le _ _ 0 (fun _ => Nat.le_refl _) p

end Places

theorem Uses.stops_steps_le (u : Uses) : ∀ i rs, stops.steps i rs u ≤ 8 * u.spine := by
  have hu : ∀ u, used.steps u = 1 := fun u => by cases u <;> rfl
  have hn : ∀ o i, notVar.steps o i = 1 := fun o i => by cases o <;> rfl
  induction u with
  | none => intro i rs; unfold_steps; simp only [spine]; omega
  | node us su sh a b c iha ihb ihc =>
      intro i rs
      cases sh <;> unfold_steps <;> simp only [spine] <;> try simp only [hu, hn]
      case bind n => have := ihb (i + 1) (2 * rs + if a.used <<< n &&& rs = 0 then 0 else 1); split <;> omega
      case branch m n on =>
        have := ihb (i + m) (rs <<< m); have := ihc (i + n) (rs <<< n)
        (repeat' split) <;> first
          | omega
          | (cases notVar on i <;> cases stops (i + m) (rs <<< m) b <;>
              simp only [Bool.cond_true, Bool.cond_false, Bool.and_true, Bool.and_false] <;> omega)
      all_goals omega

theorem IRMem.idx_steps_le {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) : idx.steps m ≤ Γ.length := by
  induction m with
  | here => unfold_steps; simp only [List.length_cons]; omega
  | there m ih => unfold_steps; simp only [List.length_cons]; omega

theorem IRExpr.takes_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : takes.steps e ≤ e.height := by
  induction e <;> unfold_steps <;> simp only [height] <;> omega

namespace Then

def length {Γ : List IRTy} {A C : IRTy} : Then Γ A C → Nat
  | .done => 0
  | .fst k | .snd k | .arg _ _ k => k.length + 1
  | .stop _ => 1

theorem under_steps_le {Γ : List IRTy} {A C X : IRTy} (k : Then Γ A C) : under.steps (X := X) k ≤ k.length + 1 := by
  induction k <;> unfold_steps <;> simp only [length] <;> omega

theorem close_steps_le {Γ Δ : List IRTy} {A C : IRTy} (k : Then Γ A C) : ∀ e : IRExpr Δ A, close.steps k e ≤ k.length + 1 := by
  induction k with
  | fst k ih => intro e; have := ih (.fst e); unfold_steps; simp only [length]; omega
  | snd k ih => intro e; have := ih (.snd e); unfold_steps; simp only [length]; omega
  | _ => intro e; unfold_steps; omega

theorem stop_steps_le {Γ : List IRTy} {A C : IRTy} (k : Then Γ A C) : stop?.steps k ≤ k.length + 1 := by
  induction k with
  | fst k ih | snd k ih => unfold_steps; simp only [length]; (repeat' split) <;> omega
  | _ => unfold_steps; omega

end Then

theorem optBind_steps_le {α β : Type} (o : Option α) (f : α → Option β) (fs : α → Nat) (c : Nat) (h : ∀ a, o = some a → fs a ≤ c) :
    optBind.steps o f fs ≤ c + 1 := by
  cases o with
  | none => unfold_steps; omega
  | some a => have := h a rfl; unfold_steps; omega

theorem optMap_steps_le {α β : Type} (f : α → β) (fs : α → Nat) (o : Option α) (c : Nat) (h : ∀ a, fs a ≤ c) :
    optMap.steps f fs o ≤ c + 1 := by
  cases o with
  | none => unfold_steps; omega
  | some a => have := h a; unfold_steps; omega

theorem IRExpr.small_steps_le {Γ Δ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ (ρ : Places Γ Δ) (n : Nat),
    small?.steps ρ n e + 4 ≤ (2 * Γ.length + 9) * 2 ^ n := by
  have h0 : ∀ n k, k ≤ k * 2 ^ n := fun n k => Nat.le_mul_of_pos_right k (Nat.two_pow_pos n)
  have opt : ∀ {α β : Type} (f : α → β) (o : Option α), optMap.steps f (fun _ => 0) o ≤ 1 :=
    fun f o => optMap_steps_le f _ o 0 fun _ => Nat.le_refl _
  induction e with
  | @var Γ A m =>
      intro ρ n; have := h0 n (2 * Γ.length + 9); have := Places.find_steps_le m ρ
      cases n <;> (unfold_steps; (repeat' split) <;> omega)
  | @succ Γ e ih | @fst Γ _ _ e ih | @snd Γ _ _ e ih | @inl Γ _ _ e ih | @inr Γ _ _ e ih =>
      intro ρ n; have := h0 n (2 * Γ.length + 9)
      cases n with
      | zero => unfold_steps; omega
      | succ n => have := ih ρ n; unfold_steps; use_bounds [opt]; rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
  | @natOp Γ _ a b iha ihb | @pair Γ _ _ a b iha ihb | @cons Γ _ a b iha ihb =>
      intro ρ n; have := h0 n (2 * Γ.length + 9)
      cases n with
      | zero => unfold_steps; omega
      | succ n =>
          have h1 := iha ρ n; have h2 := ihb ρ n; unfold_steps; rw [Nat.pow_succ, ← Nat.mul_assoc]
          refine Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_succ (Nat.add_le_add_left
            (optBind_steps_le _ _ _ (small?.steps ρ n b + 1) fun a _ => Nat.add_le_add_left (opt _ _) _) _)) 4) ?_
          omega
  | @bLit Γ | @unitLit Γ | @nLit Γ | @nil Γ | @ite Γ | @natCase Γ | @natFold Γ | @natFoldFun Γ | @sumCase Γ | @listCase Γ | @listFold Γ
  | @listFoldFun Γ | @natFoldStop Γ | @listFoldStop Γ | @lam Γ | @app Γ | @letIn Γ =>
      intro ρ n; have := h0 n (2 * Γ.length + 9); cases n <;> (unfold_steps; omega)

theorem Skip.count_steps {Γ Γ' : List IRTy} (w : Skip Γ Γ') : count.steps w = w.count + 1 := by
  induction w with
  | stay => rfl
  | next w ih => unfold_steps; simp only [Skip.count, ih]

theorem Places.bind_steps_le {Γ Γ' Δ : List IRTy} {A : IRTy} (ρ : Places Γ Δ) (e : IRExpr Γ' A) (u : Uses) (w : Skip Γ Γ') :
    bind.steps ρ e u w ≤ 20 * Γ.length + 60 := by
  have h1 := e.small_steps_le (ρ.drop w) 2
  have h2 := w.count_le
  have h3 := optMap_steps_le (fun m => (ρ.drop w).find m) (fun m => drop.steps w ρ + find.steps m (ρ.drop w)) e.var?
    (4 * Γ.length + 3) (fun m => by have := find_steps_le m (ρ.drop w); rw [drop_steps]; omega)
  have h4 : IRExpr.var?.steps e = 1 := by cases e <;> rfl
  have h5 : Uses.used.steps u = 1 := by cases u <;> rfl
  have h6 : Uses.sure.steps u = 1 := by cases u <;> rfl
  have h7 := w.count_steps
  unfold_steps
  simp only [drop_steps] at h3 ⊢
  (repeat' split) <;> omega

/-! ## What the parts of a node pay for -/

theorem dig_none (j : Nat) : dig 0 j = 0 := by unfold dig; rw [Nat.zero_testBit]; rfl

theorem Uses.flat_covers (a b c : Uses) : (Uses.flat a b c).toSweep.Covers (Uses.flat a b c).used := by
  constructor <;> intro j <;> simp only [flat, toSweep, used, Sweep.count, dig_none, dig_or, Nat.le_refl] <;> omega

theorem Uses.branch_covers (m n : Nat) (on : Option Nat) (a b c : Uses) :
    (Uses.branch m n on a b c).toSweep.Covers (Uses.branch m n on a b c).used := by
  constructor <;> intro j <;> simp only [branch, toSweep, used, Sweep.count, dig_none, dig_or, Nat.le_refl] <;> omega

theorem Uses.loop_covers (m : Nat) (a b c : Uses) : (Uses.loop m a b c).toSweep.Covers (Uses.loop m a b c).used := by
  constructor <;> intro j <;> simp only [loop, toSweep, used, Sweep.count, dig_none, dig_or, Nat.le_refl] <;> omega

theorem Uses.fn_covers (a : Uses) : (Uses.fn a).toSweep.Covers (Uses.fn a).used := by
  constructor <;> intro j <;> simp only [fn, toSweep, used, Sweep.count, dig_none, Nat.le_refl] <;> omega

namespace Places

theorem Quiet.flat {Γ Δ : List IRTy} {ρ : Places Γ Δ} {a b c : Uses} (h : ρ.Quiet (Uses.flat a b c).toSweep) :
    ρ.due a.used + ρ.due b.used + ρ.due c.used ≤ ρ.due (Uses.flat a b c).used ∧
      ρ.known (Uses.flat a b c).used ≤ ρ.known a.used + ρ.known b.used + ρ.known c.used := by
  have h1 := h.due_le rfl rfl rfl rfl
  have h2 := ρ.known_or_le (a.used ||| b.used) c.used; have h3 := ρ.known_or_le a.used b.used
  simp only [Uses.flat, Uses.toSweep, Uses.used, Sweep.all, Nat.or_zero, due_zero] at h1 h2 h3 ⊢
  constructor <;> omega

theorem Quiet.branch {Γ Δ : List IRTy} {ρ : Places Γ Δ} {m n : Nat} {on : Option Nat} {a b c : Uses}
    (h : ρ.Quiet (Uses.branch m n on a b c).toSweep) :
    ρ.due a.used + ρ.due (b.used >>> m) + ρ.due (c.used >>> n) ≤ ρ.due (Uses.branch m n on a b c).used ∧
      ρ.known (Uses.branch m n on a b c).used ≤ ρ.known a.used + ρ.known (b.used >>> m) + ρ.known (c.used >>> n) := by
  have h1 := h.due_le rfl rfl rfl rfl
  have h2 := ρ.known_or_le (a.used ||| b.used >>> m) (c.used >>> n); have h3 := ρ.known_or_le a.used (b.used >>> m)
  simp only [Uses.branch, Uses.toSweep, Uses.used, Sweep.all, Nat.or_zero, due_zero] at h1 h2 h3 ⊢
  constructor <;> omega

theorem Quiet.loop {Γ Δ : List IRTy} {ρ : Places Γ Δ} {m : Nat} {a b c : Uses} (h : ρ.Quiet (Uses.loop m a b c).toSweep) :
    ρ.due a.used + ρ.due (b.used >>> m) + ρ.due c.used ≤ ρ.due (Uses.loop m a b c).used ∧
      ρ.known (Uses.loop m a b c).used ≤ ρ.known a.used + ρ.known (b.used >>> m) + ρ.known c.used := by
  have h1 := h.due_le rfl rfl rfl rfl
  have h2 := ρ.known_or_le (a.used ||| b.used >>> m) c.used; have h3 := ρ.known_or_le a.used (b.used >>> m)
  have h4 : a.used ||| c.used ||| b.used >>> m = a.used ||| b.used >>> m ||| c.used := by ac_rfl
  simp only [Uses.loop, Uses.toSweep, Uses.used, Sweep.all, Nat.or_zero, due_zero] at h1 h2 h3 h4 ⊢
  rw [h4] at h1
  constructor <;> omega

theorem known_le {H : Nat} {Γ Δ : List IRTy} {ρ : Places Γ Δ} (h : ρ.Fit H) : ∀ S, ρ.known S ≤ 2 * pop S + ρ.due S := by
  induction ρ with
  | nil => intros; exact Nat.zero_le _
  | here m ρ ih => intro S; have := ih h (S / 2); rw [pop_step]; simp only [known, due]; omega
  | absent ρ ih => intro S; have := ih h (S / 2); rw [pop_step]; simp only [known, due]; omega
  | copy e ρ ih => intro S; have := ih h.2 (S / 2); rw [pop_step]; simp only [known, due]; omega
  | wait e u w us su ρ ih =>
      intro S
      have h1 := ih h.2 (orIf S us); have h2 := pop_step S
      have h3 := e.usesIn_le [] (Nat.zero_le _); rw [← h.1.1] at h3
      have h4 := pop_or_le (S / 2) us
      have h5 : pop us = pop u.used := by rw [h.1.2.1, pop_shiftLeft]
      simp only [known, due]
      unfold orIf at h1 ⊢
      rcases Nat.mod_two_eq_zero_or_one S with h0 | h0 <;> simp only [h0, ite_true, ite_false, Nat.zero_ne_one, loads] at * <;> omega

end Places

/-! ## What a variable stands for -/

theorem optMap_some {α β : Type} {f : α → β} {o : Option α} {b : β} (h : optMap f o = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

theorem optBind_some {α β : Type} {f : α → Option β} {o : Option α} {b : β} (h : optBind o f = some b) :
    ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

namespace Places

/-- What a found value brings with it. -/
def Found.Pays (H : Nat) {Δ : List IRTy} {A : IRTy} (known due : Nat) : Found Δ A → Prop
  | .here _ => known = 2
  | .copy e => known = 1 ∧ e.tiny 2
  | .wait (Γ := Γ') e u ρ' => u = e.usesIn [] ∧ Γ'.length + e.height ≤ H ∧ ρ'.Fit H ∧ e.weight + 1 + ρ'.due u.used ≤ due ∧
      known ≤ ρ'.known u.used
  | .absent => known = 0

theorem find_pays {H : Nat} {Γ Δ : List IRTy} {A : IRTy} (m : IRMem Γ A) : ∀ {ρ : Places Γ Δ}, ρ.Fit H →
    (ρ.find m).Pays H (ρ.known (1 <<< m.idx)) (ρ.due (1 <<< m.idx)) := by
  induction m with
  | here =>
      intro ρ h
      cases ρ with
      | here m ρ => simp only [find, Found.Pays, IRMem.idx, Nat.shiftLeft_zero, known, show 1 % 2 = 1 from rfl, show 1 / 2 = 0 from rfl, known_zero]
      | copy e ρ =>
          refine ⟨?_, h.1⟩
          simp only [IRMem.idx, Nat.shiftLeft_zero, known, show 1 % 2 = 1 from rfl, show 1 / 2 = 0 from rfl, known_zero]
      | absent ρ => simp only [find, Found.Pays, IRMem.idx, Nat.shiftLeft_zero, known, show 1 / 2 = 0 from rfl, known_zero]
      | wait e u w us su ρ =>
          have h1 : orIf 1 us = us := Nat.zero_or us
          refine ⟨h.1.1, h.1.2.2, h.2.drop w, ?_, ?_⟩
          · rw [due_drop, ← h.1.2.1]; show _ ≤ 1 * (e.weight + 1) + ρ.due (orIf 1 us); rw [h1]; omega
          · rw [known_drop, ← h.1.2.1]; show ρ.known (orIf 1 us) ≤ _; rw [h1]; exact Nat.le_refl _
  | there m ih =>
      intro ρ h
      have hk : ρ.known (1 <<< (m.idx + 1)) = ρ.tail.known (1 <<< m.idx) := by
        cases ρ <;> simp only [known, tail, shiftLeft_succ_mod, shiftLeft_succ_half, orIf_shiftLeft, Nat.mul_zero, Nat.zero_add]
      have hd : ρ.due (1 <<< (m.idx + 1)) = ρ.tail.due (1 <<< m.idx) := by
        cases ρ <;> simp only [due, tail, shiftLeft_succ_mod, shiftLeft_succ_half, orIf_shiftLeft, Nat.zero_mul, Nat.zero_add]
      show (ρ.tail.find m).Pays H (ρ.known (1 <<< (m.idx + 1))) (ρ.due (1 <<< (m.idx + 1)))
      rw [hk, hd]; exact ih h.tail

theorem find_here {Γ Δ : List IRTy} {A : IRTy} (m : IRMem Γ A) : ∀ {ρ : Places Γ Δ} {m' : IRMem Δ A}, ρ.find m = .here m' →
    ρ.known (1 <<< m.idx) = 2 := by
  induction m with
  | here =>
      intro ρ m' h
      cases ρ with
      | here m ρ => simp only [IRMem.idx, Nat.shiftLeft_zero, known, show 1 % 2 = 1 from rfl, show 1 / 2 = 0 from rfl, known_zero]
      | _ => cases h
  | there m ih =>
      intro ρ m' h
      have hk : ρ.known (1 <<< (m.idx + 1)) = ρ.tail.known (1 <<< m.idx) := by
        cases ρ <;> simp only [known, tail, shiftLeft_succ_mod, shiftLeft_succ_half, orIf_shiftLeft, Nat.mul_zero, Nat.zero_add]
      exact hk.trans (ih h)

end Places

theorem IRExpr.small_tiny {Γ Δ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ {ρ : Places Γ Δ} {n : Nat} {e' : IRExpr Δ A},
    e.small? ρ n = some e' → e'.tiny n ∧ ∀ st, ρ.known (e.usesIn st).used ≤ e.weight := by
  have none : ∀ {Γ : List IRTy} (ρ : Places Γ Δ), ρ.known (Uses.flat .none .none .none).used = 0 := fun ρ => ρ.known_zero
  have one : ∀ {Γ : List IRTy} (ρ : Places Γ Δ) (a : Uses), ρ.known (Uses.flat a .none .none).used = ρ.known a.used := by
    intro Γ ρ a; show ρ.known (a.used ||| 0 ||| 0) = _; rw [Nat.or_zero, Nat.or_zero]
  have two : ∀ {Γ : List IRTy} (ρ : Places Γ Δ) (a b : Uses), ρ.known (Uses.flat a b .none).used ≤ ρ.known a.used + ρ.known b.used := by
    intro Γ ρ a b; show ρ.known (a.used ||| b.used ||| 0) ≤ _; rw [Nat.or_zero]; exact ρ.known_or_le _ _
  induction e with
  | var m =>
      intro ρ n e' h
      have hp : ∃ m', ρ.find m = .here m' ∧ e' = .var m' := by
        cases n <;> (unfold small? at h; split at h; exact ⟨_, ‹_›, (Option.some.inj h).symm⟩; cases h)
      obtain ⟨m', h1, rfl⟩ := hp
      refine ⟨by cases n <;> trivial, fun st => ?_⟩
      exact Nat.le_trans (Nat.le_of_eq (Places.find_here m h1)) (show 2 ≤ 5 by decide)
  | unitLit | bLit | nLit | nil =>
      intro ρ n e' h
      cases n <;> (unfold small? at h; cases h; exact ⟨trivial, fun st => Nat.le_trans (Nat.le_of_eq (none ρ)) (Nat.zero_le _)⟩)
  | succ e ih | inl e ih | inr e ih =>
      intro ρ n e' h
      cases n with
      | zero => cases h
      | succ n =>
          obtain ⟨a, h1, rfl⟩ := optMap_some h
          exact ⟨(ih h1).1, fun st => Nat.le_trans (Nat.le_of_eq (one ρ _)) (Nat.le_trans ((ih h1).2 []) (Nat.le_add_right _ _))⟩
  | fst e ih | snd e ih =>
      intro ρ n e' h
      cases n with
      | zero => cases h
      | succ n =>
          obtain ⟨a, h1, rfl⟩ := optMap_some h
          exact ⟨(ih h1).1, fun st => Nat.le_trans ((ih h1).2 _) (Nat.le_add_right _ _)⟩
  | natOp o a b iha ihb | cons a b iha ihb =>
      intro ρ n e' h
      cases n with
      | zero => cases h
      | succ n =>
          obtain ⟨a', h1, h⟩ := optBind_some h; obtain ⟨b', h2, rfl⟩ := optMap_some h
          refine ⟨⟨(iha h1).1, (ihb h2).1⟩, fun st => ?_⟩
          have := two ρ (a.usesIn []) (b.usesIn []); have := (iha h1).2 []; have := (ihb h2).2 []
          simp only [usesIn, weight]; omega
  | pair a b iha ihb =>
      intro ρ n e' h
      cases n with
      | zero => cases h
      | succ n =>
          obtain ⟨a', h1, h⟩ := optBind_some h; obtain ⟨b', h2, rfl⟩ := optMap_some h
          refine ⟨⟨(iha h1).1, (ihb h2).1⟩, fun st => ?_⟩
          have := two ρ (a.usesIn []) (b.usesIn []); have := (iha h1).2; have := (ihb h2).2
          unfold usesIn; simp only [weight]
          split
          · next st => have := (iha h1).2 st; omega
          · next st => have := (ihb h2).2 st; omega
          · have := (iha h1).2 []; have := (ihb h2).2 []; omega
  | _ => intro ρ n e' h; cases n <;> cases h

namespace Places

theorem bind_pays {H : Nat} {Γ Γ' Δ : List IRTy} {A : IRTy} {ρ : Places Γ Δ} (h : ρ.Fit H) (e : IRExpr Γ' A) (w : Skip Γ Γ')
    (hH : Γ'.length + e.height ≤ H) (S : Nat) :
    (ρ.bind e (e.usesIn []) w).Fit H ∧ (ρ.bind e (e.usesIn []) w).due S + ρ.known (orIf S ((e.usesIn []).used <<< w.count)) ≤
      ρ.due (orIf S ((e.usesIn []).used <<< w.count)) + e.weight + 1 + (ρ.bind e (e.usesIn []) w).known S := by
  have hd : ρ.due (S / 2) ≤ ρ.due (orIf S ((e.usesIn []).used <<< w.count)) := by
    unfold orIf; split
    · exact due_le_or ..
    · exact Nat.le_refl _
  have hk : ∀ k, ρ.known ((e.usesIn []).used <<< w.count) ≤ k → ρ.known (orIf S ((e.usesIn []).used <<< w.count)) ≤
      ρ.known (S / 2) + (S % 2) * k := by
    intro k hk
    unfold orIf; split
    · next h => rw [h]; have := ρ.known_or_le (S / 2) ((e.usesIn []).used <<< w.count); omega
    · omega
  have var : ∀ {m : IRMem Γ' A}, e.var? = some m → ρ.known ((e.usesIn []).used <<< w.count) = (ρ.drop w).known (1 <<< m.idx) := by
    intro m hm; rw [← known_drop]; cases e <;> cases hm; rfl
  unfold bind
  split
  · next m hm =>
      obtain ⟨m', h1, h2⟩ := optMap_some hm
      have := find_pays m' (h.drop w); rw [h2] at this
      have := hk 2 (Nat.le_of_eq (by rw [var h1]; exact this))
      refine ⟨h, ?_⟩; simp only [known, due]; omega
  · next e' hm =>
      obtain ⟨m', h1, h2⟩ := optMap_some hm
      have := find_pays m' (h.drop w); rw [h2] at this
      have h3 := hk 1 (Nat.le_of_eq (by rw [var h1]; exact this.1))
      refine ⟨⟨this.2, h⟩, ?_⟩; simp only [known, due]; omega
  · split
    · next e' he =>
        obtain ⟨h1, h2⟩ := e.small_tiny he
        have h3 := hk e.weight (by have := h2 []; rw [known_drop] at this; exact this)
        refine ⟨⟨h1, h⟩, ?_⟩; simp only [known, due]
        rcases Nat.mod_two_eq_zero_or_one S with h0 | h0 <;> rw [h0] at h3 ⊢ <;> omega
    · refine ⟨⟨⟨rfl, rfl, hH⟩, h⟩, ?_⟩; simp only [known, due]
      rcases Nat.mod_two_eq_zero_or_one S with h0 | h0 <;> rw [h0] <;> omega

end Places

end Feijoa.Extract
