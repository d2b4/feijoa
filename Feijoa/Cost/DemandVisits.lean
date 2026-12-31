import Feijoa.Cost.Demand

/-!
# The steps of the pass that places values (`Feijoa.Cost.DemandVisits`, issue #631)

`IRExpr.place_bounded` bounds the walk from any node by what the program below it weighs and what the values that it can
reach weigh. `IRExpr.optDemand_steps_le` follows for a whole program: at most a constant times its depth times its size.
-/

namespace Feijoa.Extract

namespace Then

/-- `k` as `usesIn` sees it. -/
def items {Γ : List IRTy} {A C : IRTy} : Then Γ A C → List UseItem
  | .done | .stop _ => []
  | .fst k => .fst :: k.items
  | .snd k => .snd :: k.items
  | .arg a w k => .arg (a.usesIn []) w.count :: k.items

/-- The weight of the arguments. -/
def weight {Γ : List IRTy} {A C : IRTy} : Then Γ A C → Nat
  | .done | .stop _ => 0
  | .fst k | .snd k => k.weight
  | .arg a _ k => a.weight + k.weight

/-- One if `k` ends the step of a fold. -/
def ends {Γ : List IRTy} {A C : IRTy} : Then Γ A C → Nat
  | .done => 0
  | .stop _ => 1
  | .fst k | .snd k | .arg _ _ k => k.ends

def Fit (H : Nat) {Γ : List IRTy} {A C : IRTy} : Then Γ A C → Prop
  | .done | .stop _ => True
  | .fst k | .snd k => k.Fit H
  | .arg (Γ' := Γ') a _ k => Γ'.length + a.height ≤ H ∧ k.Fit H

theorem under_spec {H : Nat} {Γ : List IRTy} {A C X : IRTy} (k : Then Γ A C) :
    (k.under (X := X)).items = k.items.map (·.under 1) ∧ (k.under (X := X)).weight = k.weight ∧ (k.under (X := X)).ends = k.ends ∧
      (k.under (X := X)).length = k.length ∧ (k.Fit H → (k.under (X := X)).Fit H) := by
  induction k with
  | done | stop => exact ⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩
  | fst k ih => exact ⟨congrArg (List.cons UseItem.fst) ih.1, ih.2.1, ih.2.2.1, congrArg (· + 1) ih.2.2.2.1, ih.2.2.2.2⟩
  | snd k ih => exact ⟨congrArg (List.cons UseItem.snd) ih.1, ih.2.1, ih.2.2.1, congrArg (· + 1) ih.2.2.2.1, ih.2.2.2.2⟩
  | arg a w k ih =>
      exact ⟨congrArg (List.cons (UseItem.arg (a.usesIn []) (w.count + 1))) ih.1, congrArg (a.weight + ·) ih.2.1, ih.2.2.1,
        congrArg (· + 1) ih.2.2.2.1, fun h => ⟨h.1, ih.2.2.2.2 h.2⟩⟩

theorem weight_zero {Γ : List IRTy} {A C : IRTy} (k : Then Γ A C) (h : args k.items = 0) : k.weight = 0 := by
  induction k with
  | done | stop => rfl
  | fst k ih | snd k ih => exact ih h
  | arg a w k => cases h

theorem ends_le {Γ : List IRTy} {A C : IRTy} (k : Then Γ A C) : k.ends ≤ 1 := by
  induction k <;> first | exact Nat.zero_le _ | exact Nat.le_refl _ | assumption

end Then

/-- `ρ₁` is `ρ` below `j` more variables. -/
structure Places.Over {Γ Δ Γ₁ Δ₁ : List IRTy} (ρ : Places Γ Δ) (j : Nat) (ρ₁ : Places Γ₁ Δ₁) : Prop where
  length : Γ₁.length = Γ.length + j
  fit : ∀ {H}, ρ.Fit H → ρ₁.Fit H
  known : ∀ U, ρ.known (U >>> j) ≤ ρ₁.known U
  due : ∀ U, ρ₁.due U = ρ.due (U >>> j)

namespace Places

theorem Over.same {Γ Δ : List IRTy} (ρ : Places Γ Δ) : ρ.Over 0 ρ := ⟨rfl, fun h => h, fun _ => Nat.le_refl _, fun _ => rfl⟩

theorem Over.lift {Γ Δ Γ₁ Δ₁ : List IRTy} {X : IRTy} {ρ : Places Γ Δ} {j : Nat} {ρ₁ : Places Γ₁ Δ₁} (h : ρ.Over j ρ₁) :
    ρ.Over (j + 1) (ρ₁.lift (X := X)) := by
  have hs : ∀ U, U >>> (j + 1) = (U >>> 1) >>> j := fun U => by rw [← Nat.shiftRight_add, Nat.add_comm]
  exact ⟨by rw [List.length_cons, h.length, Nat.add_assoc], fun hf => (h.fit hf).shift,
    fun U => by rw [hs]; exact Nat.le_trans (h.known _) (known_lift ..), fun U => by rw [hs, due_lift, h.due]⟩

theorem Over.absent {Γ Δ Γ₁ Δ₁ : List IRTy} {X : IRTy} {ρ : Places Γ Δ} {j : Nat} {ρ₁ : Places Γ₁ Δ₁} (h : ρ.Over j ρ₁) :
    ρ.Over (j + 1) (.absent (A := X) ρ₁) := by
  have hs : ∀ U, U >>> (j + 1) = (U >>> 1) >>> j := fun U => by rw [← Nat.shiftRight_add, Nat.add_comm]
  exact ⟨by rw [List.length_cons, h.length, Nat.add_assoc], fun hf => h.fit hf,
    fun U => by rw [hs]; exact h.known _, fun U => by rw [hs]; exact h.due _⟩

end Places

/-- What the counts of `Rec` are. -/
abbrev RecSteps : Type := {Γ Δ : List IRTy} → {A C : IRTy} → Places Γ Δ → Uses → IRExpr Γ A → Then Γ A C → Nat

/-- The pass pays for its steps with the weight of what is left to translate: `M` steps for each unit. -/
def Bounded (H M : Nat) (gs : RecSteps) : Prop :=
  ∀ {Γ Δ : List IRTy} {A C : IRTy} (ρ : Places Γ Δ) (e : IRExpr Γ A) (k : Then Γ A C), ρ.Fit H → Γ.length + e.height ≤ H →
    k.length + e.height ≤ H + 1 → k.Fit H → args k.items ≤ e.takes →
    gs ρ (e.usesIn k.items) e k + M * ρ.known (e.usesIn k.items).used + M * (e.usesIn k.items).spine ≤
      M * e.weight + M * k.weight + M * ρ.due (e.usesIn k.items).used + M * k.ends

section
variable {H M : Nat} {gs : RecSteps} (hg : Bounded H M gs) {Γ Δ Γ₁ Δ₁ : List IRTy} {ρ : Places Γ Δ} {ρ₁ : Places Γ₁ Δ₁} {j : Nat}
include hg

theorem Bounded.part {A C : IRTy} {e : IRExpr Γ₁ A} {k : Then Γ₁ A C} (ho : ρ.Over j ρ₁) (hf : ρ.Fit H)
    (h : Γ.length + (e.height + j) ≤ H) (hl : k.length + e.height ≤ H + 1) (hk : k.Fit H) (ha : args k.items ≤ e.takes) :
    gs ρ₁ (e.usesIn k.items) e k + M * ρ.known ((e.usesIn k.items).used >>> j) + M * (e.usesIn k.items).spine ≤
      M * e.weight + M * k.weight + M * ρ.due ((e.usesIn k.items).used >>> j) + M * k.ends := by
  have h1 := hg ρ₁ e k (ho.fit hf) (by rw [ho.length]; omega) hl hk ha
  have h2 := Nat.mul_le_mul_left M (ho.known (e.usesIn k.items).used)
  rw [ho.due] at h1; dsimp only at h1; omega

/-- A part whose value nothing is done with. -/
theorem Bounded.alone {A : IRTy} {e : IRExpr Γ₁ A} (ho : ρ.Over j ρ₁) (hf : ρ.Fit H) (h : Γ.length + (e.height + j) ≤ H) :
    gs ρ₁ (e.usesIn []) e .done + M * ρ.known ((e.usesIn []).used >>> j) + M * (e.usesIn []).spine ≤
      M * e.weight + M * ρ.due ((e.usesIn []).used >>> j) := by
  have := hg.part (k := .done) (e := e) ho hf h (by show 0 + _ ≤ _; omega) trivial (Nat.zero_le _)
  exact this

/-- The step of a fold that can stop. -/
theorem Bounded.stops {A : IRTy} {e : IRExpr (A :: Γ₁) A} {ρ₁ : Places (A :: Γ₁) Δ₁} (ho : ρ.Over j ρ₁) (hf : ρ.Fit H)
    (h : Γ.length + (e.height + j) ≤ H) :
    gs ρ₁ (e.usesIn []) e (.stop .here) + M * ρ.known ((e.usesIn []).used >>> j) + M * (e.usesIn []).spine ≤
      M * e.weight + M * ρ.due ((e.usesIn []).used >>> j) + M := by
  have := hg.part (k := .stop .here) (e := e) ho hf h (by show 1 + _ ≤ _; omega) trivial (Nat.zero_le _)
  simp only [Then.weight, Then.ends, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at this; exact this

/-- A branch that goes on with `k`. -/
theorem Bounded.branch {A C : IRTy} {e : IRExpr Γ A} {k : Then Γ A C} (hf : ρ.Fit H) (h : Γ.length + e.height ≤ H)
    (hl : k.length + e.height ≤ H + 1) (hk : k.Fit H) (ha : args k.items = 0) :
    gs ρ (e.usesIn k.items) e k + M * ρ.known ((e.usesIn k.items).used >>> 0) + M * (e.usesIn k.items).spine ≤
      M * e.weight + M * ρ.due ((e.usesIn k.items).used >>> 0) + M * k.ends := by
  have := hg.part (k := k) (e := e) (.same ρ) hf h hl hk (by omega)
  rw [k.weight_zero ha, Nat.mul_zero, Nat.add_zero] at this; exact this

theorem Bounded.branch1 {A C X : IRTy} {e : IRExpr (X :: Γ) A} {k : Then Γ A C} (hf : ρ.Fit H)
    (h : Γ.length + (e.height + 1) ≤ H) (hl : k.length + e.height ≤ H + 1) (hk : k.Fit H) (ha : args k.items = 0) :
    gs (ρ.lift (X := X)) (e.usesIn (k.items.map (·.under 1))) e k.under +
        M * ρ.known ((e.usesIn (k.items.map (·.under 1))).used >>> 1) + M * (e.usesIn (k.items.map (·.under 1))).spine ≤
      M * e.weight + M * ρ.due ((e.usesIn (k.items.map (·.under 1))).used >>> 1) + M * k.ends := by
  have hu := k.under_spec (H := H) (X := X)
  have := hg.part (k := k.under) (e := e) ((Places.Over.same ρ).lift (X := X)) hf h (by omega) (hu.2.2.2.2 hk)
    (by rw [hu.1, args_under]; omega)
  rw [hu.1, hu.2.1, hu.2.2.1, k.weight_zero ha, Nat.mul_zero, Nat.add_zero] at this; exact this

theorem Bounded.branch2 {A C X Y : IRTy} {e : IRExpr (X :: Y :: Γ) A} {k : Then Γ A C} (hf : ρ.Fit H)
    (h : Γ.length + (e.height + 2) ≤ H) (hl : k.length + e.height ≤ H + 1) (hk : k.Fit H) (ha : args k.items = 0) :
    gs ((ρ.lift (X := Y)).lift (X := X)) (e.usesIn (k.items.map (·.under 2))) e k.under.under +
        M * ρ.known ((e.usesIn (k.items.map (·.under 2))).used >>> 2) + M * (e.usesIn (k.items.map (·.under 2))).spine ≤
      M * e.weight + M * ρ.due ((e.usesIn (k.items.map (·.under 2))).used >>> 2) + M * k.ends := by
  have hu := k.under_spec (H := H) (X := Y); have hv := (k.under (X := Y)).under_spec (H := H) (X := X)
  have h2 : ((k.under (X := Y)).under (X := X)).items = k.items.map (·.under 2) := by
    rw [hv.1, hu.1, List.map_map]; congr 1; funext i; cases i <;> rfl
  have := hg.part (k := k.under.under) (e := e) (((Places.Over.same ρ).lift (X := Y)).lift (X := X)) hf h (by omega)
    (hv.2.2.2.2 (hu.2.2.2.2 hk)) (by rw [h2, args_under]; omega)
  rw [h2, hv.2.1, hu.2.1, hv.2.2.1, hu.2.2.1, k.weight_zero ha, Nat.mul_zero, Nat.add_zero] at this; exact this

end

/-! ## A node where no value gets its place -/

/-- What `IRExpr.place` leaves to `IRExpr.node`. -/
def IRExpr.Plain {Γ : List IRTy} {A : IRTy} (st : List UseItem) : IRExpr Γ A → Prop
  | .fst _ | .snd _ | .letIn .. => False
  | .pair .. | .lam _ => st = []
  | .app f _ => f.takes = 0
  | _ => True

theorem seq1 {α β : Type} {o : Option α} {f : α → Option β} {t : α → Nat} (T : Nat) (h : ∀ a, t a ≤ T) (x : Nat) :
    x + optBind.steps o f t ≤ x + T + 1 := by
  have := optBind_steps_le o f t T fun a _ => h a
  omega

theorem seq2 {α β γ : Type} {o : Option α} {f : α → Option γ} {o₂ : Option β} {f₂ : α → β → Option γ} {t : α → β → Nat} (T : Nat)
    (h : ∀ a b, t a b ≤ T) (x y : Nat) : x + optBind.steps o f (fun a => y + optBind.steps o₂ (f₂ a) (t a)) ≤ x + y + T + 2 := by
  have := seq1 (o := o) (f := f) (y + T + 1) (fun a => seq1 (o := o₂) (f := f₂ a) T (h a) y) x
  omega

theorem seq3 {α β γ δ : Type} {o : Option α} {f : α → Option δ} {o₂ : Option β} {f₂ : α → β → Option δ} {o₃ : Option γ}
    {f₃ : α → β → γ → Option δ} {t : α → β → γ → Nat} (T : Nat) (h : ∀ a b c, t a b c ≤ T) (x y z : Nat) :
    x + optBind.steps o f (fun a => y + optBind.steps o₂ (f₂ a) (fun b => z + optBind.steps o₃ (f₃ a b) (t a b))) ≤
      x + y + z + T + 3 := by
  have := seq1 (o := o) (f := f) (y + z + T + 2) (fun a => seq2 (o := o₂) (f := f₂ a) (o₂ := o₃) (f₂ := f₃ a) T (h a) y z) x
  omega

/-- What a node with parts that are all computed can spend. -/
theorem Places.Quiet.pay_flat {M : Nat} {Γ Δ : List IRTy} {ρ : Places Γ Δ} {a b c : Uses} (hq : ρ.Quiet (Uses.flat a b c).toSweep)
    {g₁ g₂ g₃ s₁ s₂ s₃ w₁ w₂ w₃ S W X Y : Nat} (h₁ : g₁ + M * ρ.known (a.used >>> 0) + M * s₁ ≤ M * w₁ + M * ρ.due (a.used >>> 0))
    (h₂ : g₂ + M * ρ.known (b.used >>> 0) + M * s₂ ≤ M * w₂ + M * ρ.due (b.used >>> 0))
    (h₃ : g₃ + M * ρ.known (c.used >>> 0) + M * s₃ ≤ M * w₃ + M * ρ.due (c.used >>> 0))
    (hS : S ≤ g₁ + g₂ + g₃ + 2 * M) (hW : w₁ + w₂ + w₃ + 5 ≤ W) :
    S + M * ρ.known (Uses.flat a b c).used + M * (Uses.flat a b c).spine + M ≤
      M * W + X + M * ρ.due (Uses.flat a b c).used + Y := by
  have q1 := Nat.mul_le_mul_left M hq.flat.1; have q2 := Nat.mul_le_mul_left M hq.flat.2
  have q3 := Nat.mul_le_mul_left M hW
  simp only [Nat.shiftRight_zero, Nat.mul_add] at h₁ h₂ h₃ q1 q2 q3
  show _ + _ + M * 1 + _ ≤ _
  omega

/-- What a node that decides between two parts can spend. -/
theorem Places.Quiet.pay_branch {M : Nat} {Γ Δ : List IRTy} {ρ : Places Γ Δ} {m n : Nat} {on : Option Nat} {a b c : Uses}
    (hq : ρ.Quiet (Uses.branch m n on a b c).toSweep) {g₁ g₂ g₃ s₁ w₁ w₂ w₃ S W X E : Nat}
    (h₁ : g₁ + M * ρ.known (a.used >>> 0) + M * s₁ ≤ M * w₁ + M * ρ.due (a.used >>> 0))
    (h₂ : g₂ + M * ρ.known (b.used >>> m) + M * b.spine ≤ M * w₂ + M * ρ.due (b.used >>> m) + M * E)
    (h₃ : g₃ + M * ρ.known (c.used >>> n) + M * c.spine ≤ M * w₃ + M * ρ.due (c.used >>> n) + M * E) (hE : E ≤ 1)
    (hS : S ≤ g₁ + g₂ + g₃ + M) (hW : w₁ + w₂ + w₃ + 5 ≤ W) :
    S + M * ρ.known (Uses.branch m n on a b c).used + M * (Uses.branch m n on a b c).spine + M ≤
      M * W + X + M * ρ.due (Uses.branch m n on a b c).used + M * E := by
  have q1 := Nat.mul_le_mul_left M hq.branch.1; have q2 := Nat.mul_le_mul_left M hq.branch.2
  have q3 := Nat.mul_le_mul_left M hW; have q4 := Nat.mul_le_mul_left M hE
  show _ + _ + M * (b.spine + c.spine + 1) + _ ≤ _
  simp only [Nat.shiftRight_zero, Nat.mul_add] at h₁ q1 q2 q3 q4 ⊢
  omega

/-- What a fold can spend. -/
theorem Places.Quiet.pay_loop {M : Nat} {Γ Δ : List IRTy} {ρ : Places Γ Δ} {m : Nat} {a b c : Uses}
    (hq : ρ.Quiet (Uses.loop m a b c).toSweep) {g₁ g₂ g₃ s₁ s₃ w₁ w₂ w₃ S W X Y : Nat}
    (h₁ : g₁ + M * ρ.known (a.used >>> 0) + M * s₁ ≤ M * w₁ + M * ρ.due (a.used >>> 0))
    (h₂ : g₂ + M * ρ.known (b.used >>> m) + M * b.spine ≤ M * w₂ + M * ρ.due (b.used >>> m) + M)
    (h₃ : g₃ + M * ρ.known (c.used >>> 0) + M * s₃ ≤ M * w₃ + M * ρ.due (c.used >>> 0))
    (hS : S ≤ g₁ + g₂ + g₃ + M + M * b.spine) (hW : w₁ + w₂ + w₃ + 5 ≤ W) :
    S + M * ρ.known (Uses.loop m a b c).used + M * (Uses.loop m a b c).spine + M ≤
      M * W + X + M * ρ.due (Uses.loop m a b c).used + Y := by
  have q1 := Nat.mul_le_mul_left M hq.loop.1; have q2 := Nat.mul_le_mul_left M hq.loop.2
  have q3 := Nat.mul_le_mul_left M hW
  simp only [Nat.shiftRight_zero, Nat.mul_add] at h₁ h₃ q1 q2 q3
  show _ + _ + M * 1 + _ ≤ _
  omega

theorem listFoldFun_steps {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ B) (c : IRExpr (B :: .list A :: A :: Γ) B)
    (xs : IRExpr Γ (.list A)) : IRExpr.listFoldFun?.steps z c xs ≤ 2 := by
  cases B with
  | arr A' B => have : IRExpr.lamBody?.steps c ≤ 1 := by cases c <;> exact Nat.le_refl _
                unfold_steps; omega
  | _ => unfold_steps; omega

theorem IRExpr.build_le {H M : Nat} (hM : 200 * (H + 1) ≤ M) {go : Rec} {gs : RecSteps} (hg : Bounded H M gs) {Γ Δ : List IRTy} {A C : IRTy}
    (ρ : Places Γ Δ) (e : IRExpr Γ A) (k : Then Γ A C) (hf : ρ.Fit H) (h : Γ.length + e.height ≤ H)
    (hl : k.length + e.height ≤ H + 1) (hk : k.Fit H) (ha : args k.items ≤ e.takes) (hq : ρ.Quiet (e.usesIn k.items).toSweep)
    (hp : e.Plain k.items) :
    build.steps go gs ρ (e.usesIn k.items) e k + M * ρ.known (e.usesIn k.items).used + M * (e.usesIn k.items).spine + M ≤
      M * e.weight + M * k.weight + M * ρ.due (e.usesIn k.items).used + M * k.ends := by
  have hc : ∀ e : IRExpr Δ A, Then.close.steps k e ≤ k.length + 1 := k.close_steps_le
  have ua : ∀ u, Uses.a.steps u = 1 := fun u => by cases u <;> rfl
  have ub : ∀ u, Uses.b.steps u = 1 := fun u => by cases u <;> rfl
  have uc : ∀ u, Uses.c.steps u = 1 := fun u => by cases u <;> rfl
  have o0 := Places.Over.same ρ
  have lifts : ∀ {Γ₁ Δ₁ : List IRTy} {ρ₁ : Places Γ₁ Δ₁} {j : Nat} (X : IRTy), ρ.Over j ρ₁ → Γ.length + j ≤ H →
      Places.lift.steps (X := X) ρ₁ ≤ 29 * H + 2 := by
    intro Γ₁ Δ₁ ρ₁ j X ho hj; have := ρ₁.shift_steps_le (X := X) (ho.fit hf); rw [ho.length] at this; unfold_steps; omega
  have hu : ∀ X, Then.under.steps (X := X) k ≤ k.length + 1 := fun X => k.under_steps_le
  have hv : ∀ X Y, Then.under.steps (X := X) (k.under (X := Y)) ≤ k.length + 1 := fun X Y => by
    have := (k.under (X := Y)).under_steps_le (X := X); rw [(k.under_spec (H := H)).2.2.2.1] at this; exact this
  have he := k.ends_le
  have h0 : 0 + M * ρ.known (Uses.none.used >>> 0) + M * 0 ≤ M * 0 + M * ρ.due (Uses.none.used >>> 0) := by
    show 0 + M * ρ.known 0 + _ ≤ _; rw [ρ.known_zero]; omega
  cases e with
  | unitLit =>
      refine Places.Quiet.pay_flat (a := .none) (b := .none) (c := .none) hq h0 h0 h0 ?_ (by simp only [weight]; omega)
      unfold_steps; have := hc; use_bounds [hc]; omega
  | bLit b =>
      refine Places.Quiet.pay_flat (a := .none) (b := .none) (c := .none) hq h0 h0 h0 ?_ (by simp only [weight]; omega)
      unfold_steps; have := hc; use_bounds [hc]; omega
  | nLit n =>
      refine Places.Quiet.pay_flat (a := .none) (b := .none) (c := .none) hq h0 h0 h0 ?_ (by simp only [weight]; omega)
      unfold_steps; have := hc; use_bounds [hc]; omega
  | nil =>
      refine Places.Quiet.pay_flat (a := .none) (b := .none) (c := .none) hq h0 h0 h0 ?_ (by simp only [weight]; omega)
      unfold_steps; have := hc; use_bounds [hc]; omega
  | var m =>
      have h1 := Places.find_steps_le m ρ; have h2 := Places.find_pays m hf
      simp only [height] at h hl
      show _ + M * ρ.known (1 <<< m.idx) + M * 1 + _ ≤ M * 5 + _ + M * ρ.due (1 <<< m.idx) + _
      unfold_steps
      generalize ρ.find m = x at h2 ⊢
      cases x with
      | here m' => have := hc (.var m'); have := Nat.le_of_eq (congrArg (M * ·) (show _ = 2 from h2)); dsimp only at *; omega
      | copy e => have := hc e; have := Nat.le_of_eq (congrArg (M * ·) h2.1); dsimp only at *; omega
      | absent => have := Nat.le_of_eq (congrArg (M * ·) (show _ = 0 from h2)); dsimp only at *; omega
      | wait e u ρ' =>
          obtain ⟨rfl, h3, h4, h5, h6⟩ := h2
          have h7 := hg.alone (e := e) (.same ρ') h4 (by omega)
          have h5 := Nat.mul_le_mul_left M h5; have h6 := Nat.mul_le_mul_left M h6
          simp only [Nat.mul_add, Nat.shiftRight_zero] at h5 h7
          dsimp only at h7 ⊢
          refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.succ_le_succ
            (Nat.add_le_add_left (seq1 (k.length + 1) (fun a => hc a) _) _)) _) _) _) ?_
          omega
  | succ e =>
      simp only [height] at h hl
      have h1 := hg.alone (e := e) o0 hf (by omega)
      refine Places.Quiet.pay_flat hq h1 h0 h0 ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua]
      refine Nat.le_trans (Nat.succ_le_succ (seq1 (k.length + 1) (fun _ => hc _) _)) ?_
      show (1 + gs ρ (e.usesIn []) e .done) + (k.length + 1) + 1 + 1 ≤ _
      omega
  | inl e =>
      simp only [height] at h hl
      have h1 := hg.alone (e := e) o0 hf (by omega)
      refine Places.Quiet.pay_flat hq h1 h0 h0 ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua]
      refine Nat.le_trans (Nat.succ_le_succ (seq1 (k.length + 1) (fun _ => hc _) _)) ?_
      show (1 + gs ρ (e.usesIn []) e .done) + (k.length + 1) + 1 + 1 ≤ _
      omega
  | inr e =>
      simp only [height] at h hl
      have h1 := hg.alone (e := e) o0 hf (by omega)
      refine Places.Quiet.pay_flat hq h1 h0 h0 ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua]
      refine Nat.le_trans (Nat.succ_le_succ (seq1 (k.length + 1) (fun _ => hc _) _)) ?_
      show (1 + gs ρ (e.usesIn []) e .done) + (k.length + 1) + 1 + 1 ≤ _
      omega
  | natOp o a b =>
      simp only [height] at h hl
      have h1 := hg.alone (e := a) o0 hf (by omega)
      have h2 := hg.alone (e := b) o0 hf (by omega)
      refine Places.Quiet.pay_flat hq h1 h2 h0 ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua, ub]
      refine Nat.le_trans (Nat.succ_le_succ (seq2 (k.length + 1) (fun _ _ => hc _) _ _)) ?_
      show (1 + gs ρ (a.usesIn []) a .done) + (1 + gs ρ (b.usesIn []) b .done) + (k.length + 1) + 2 + 1 ≤ _
      omega
  | cons a b =>
      simp only [height] at h hl
      have h1 := hg.alone (e := a) o0 hf (by omega)
      have h2 := hg.alone (e := b) o0 hf (by omega)
      refine Places.Quiet.pay_flat hq h1 h2 h0 ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua, ub]
      refine Nat.le_trans (Nat.succ_le_succ (seq2 (k.length + 1) (fun _ _ => hc _) _ _)) ?_
      show (1 + gs ρ (a.usesIn []) a .done) + (1 + gs ρ (b.usesIn []) b .done) + (k.length + 1) + 2 + 1 ≤ _
      omega
  | pair a b =>
      simp only [height] at h hl
      have hw : (a.pair b).usesIn k.items = Uses.flat (a.usesIn []) (b.usesIn []) .none := by
        rw [show k.items = [] from hp]; rfl
      rw [hw] at hq ⊢
      have h1 := hg.alone (e := a) o0 hf (by omega)
      have h2 := hg.alone (e := b) o0 hf (by omega)
      refine Places.Quiet.pay_flat hq h1 h2 h0 ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua, ub]
      refine Nat.le_trans (Nat.succ_le_succ (seq2 (k.length + 1) (fun _ _ => hc _) _ _)) ?_
      show (1 + gs ρ (a.usesIn []) a .done) + (1 + gs ρ (b.usesIn []) b .done) + (k.length + 1) + 2 + 1 ≤ _
      omega
  | app f a =>
      simp only [height] at h hl
      have hw : (IRExpr.app f a).usesIn k.items = Uses.flat (f.usesIn []) (a.usesIn []) .none := by
        show (if f.takes = 0 then _ else _) = _; rw [ite_eq_left (show f.takes = 0 from hp)]
      rw [hw] at hq ⊢
      have h1 := hg.alone (e := f) o0 hf (by omega)
      have h2 := hg.alone (e := a) o0 hf (by omega)
      refine Places.Quiet.pay_flat hq h1 h2 h0 ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua, ub]
      refine Nat.le_trans (Nat.succ_le_succ (seq2 (k.length + 1) (fun _ _ => hc _) _ _)) ?_
      show (1 + gs ρ (f.usesIn []) f .done) + (1 + gs ρ (a.usesIn []) a .done) + (k.length + 1) + 2 + 1 ≤ _
      omega
  | ite c t e =>
      simp only [height] at h hl
      have ha' := hg.alone (e := c) o0 hf (by omega)
      have hb := hg.branch (e := t) (k := k) hf (by omega) (by omega) hk (Nat.le_zero.mp ha)
      have hc := hg.branch (e := e) (k := k) hf (by omega) (by omega) hk (Nat.le_zero.mp ha)
      refine Places.Quiet.pay_branch hq ha' hb hc he ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua, ub, uc]
      refine Nat.le_trans (Nat.succ_le_succ (seq3 0 (fun _ _ _ => Nat.le_refl _) _ _ _)) ?_
      show (1 + gs ρ (c.usesIn []) c .done) + (1 + gs ρ (t.usesIn k.items) t k) + (1 + gs ρ (e.usesIn k.items) e k) + 0 + 3 + 1 ≤ _
      omega
  | natCase z s n =>
      simp only [height] at h hl
      have hb := hg.branch (e := z) (k := k) hf (by omega) (by omega) hk (Nat.le_zero.mp ha)
      have hc := hg.branch1 (e := s) (k := k) hf (by omega) (by omega) hk (Nat.le_zero.mp ha)
      have ha' := hg.alone (e := n) o0 hf (by omega)
      refine Places.Quiet.pay_branch hq ha' hb hc he ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua, ub, uc]
      refine Nat.le_trans (Nat.succ_le_succ (seq3 0 (fun _ _ _ => Nat.le_refl _) _ _ _)) ?_
      show (1 + gs ρ (z.usesIn k.items) z k) + (Places.lift.steps ρ + 1 + Then.under.steps k +
          gs ρ.lift (s.usesIn (k.items.map (·.under 1))) s k.under) + (1 + gs ρ (n.usesIn []) n .done) + 0 + 3 + 1 ≤ _
      have := fun X => lifts X o0 (by omega)
      use_bounds [hu]; omega
  | sumCase l r s =>
      simp only [height] at h hl
      have hb := hg.branch1 (e := l) (k := k) hf (by omega) (by omega) hk (Nat.le_zero.mp ha)
      have hc := hg.branch1 (e := r) (k := k) hf (by omega) (by omega) hk (Nat.le_zero.mp ha)
      have ha' := hg.alone (e := s) o0 hf (by omega)
      refine Places.Quiet.pay_branch hq ha' hb hc he ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua, ub, uc]
      refine Nat.le_trans (Nat.succ_le_succ (seq3 0 (fun _ _ _ => Nat.le_refl _) _ _ _)) ?_
      show (Places.lift.steps ρ + 1 + Then.under.steps k +
          gs ρ.lift (l.usesIn (k.items.map (·.under 1))) l k.under) + (Places.lift.steps ρ + 1 + Then.under.steps k +
          gs ρ.lift (r.usesIn (k.items.map (·.under 1))) r k.under) + (1 + gs ρ (s.usesIn []) s .done) + 0 + 3 + 1 ≤ _
      have := fun X => lifts X o0 (by omega)
      use_bounds [hu]; omega
  | listCase z c xs =>
      simp only [height] at h hl
      have hb := hg.branch (e := z) (k := k) hf (by omega) (by omega) hk (Nat.le_zero.mp ha)
      have hc := hg.branch2 (e := c) (k := k) hf (by omega) (by omega) hk (Nat.le_zero.mp ha)
      have ha' := hg.alone (e := xs) o0 hf (by omega)
      refine Places.Quiet.pay_branch hq ha' hb hc he ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua, ub, uc]
      refine Nat.le_trans (Nat.succ_le_succ (seq3 0 (fun _ _ _ => Nat.le_refl _) _ _ _)) ?_
      show (1 + gs ρ (z.usesIn k.items) z k) + (Places.lift.steps ρ + Places.lift.steps ρ.lift + 1 +
          (Then.under.steps k + Then.under.steps k.under) +
          gs ρ.lift.lift (c.usesIn (k.items.map (·.under 2))) c k.under.under) + (1 + gs ρ (xs.usesIn []) xs .done) + 0 + 3 + 1 ≤ _
      have := fun X => lifts X o0 (by omega); have := fun X Y => lifts X (o0.lift (X := Y)) (by omega)
      use_bounds [hu, hv]; omega
  | natFoldFun z s n =>
      simp only [height] at h hl
      have ha := hg.alone (e := n) o0 hf (by omega); have hz := hg.alone (e := z) o0 hf (by omega)
      have hb := hg.alone (e := s) (((o0.lift).lift).lift) hf (by omega)
      refine Places.Quiet.pay_loop hq ha (Nat.le_trans hb (Nat.le_add_right _ M)) hz ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua, ub, uc]
      have l0 := fun X => lifts X o0 (by omega)
      have l1 := fun X Y => lifts X (o0.lift (X := Y)) (by omega)
      have l2 := fun X Y Z => lifts X ((o0.lift (X := Z)).lift (X := Y)) (by omega)
      refine Nat.le_trans (Nat.succ_le_succ (seq3 (k.length + 1) (fun _ _ _ => hc _) _ _ _)) ?_
      show (1 + gs ρ (z.usesIn []) z .done) + (Places.lift.steps ρ + Places.lift.steps ρ.lift +
          Places.lift.steps ρ.lift.lift + 1 + gs ρ.lift.lift.lift (s.usesIn []) s .done) + (1 +
          gs ρ (n.usesIn []) n .done) + (k.length + 1) + 3 + 1 ≤ _
      use_bounds []; omega
  | natFoldStop z s n =>
      simp only [height] at h hl
      have ha := hg.alone (e := n) o0 hf (by omega); have hz := hg.alone (e := z) o0 hf (by omega)
      have hb := hg.alone (e := s) (o0.lift) hf (by omega)
      refine Places.Quiet.pay_loop hq ha (Nat.le_trans hb (Nat.le_add_right _ M)) hz ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua, ub, uc]
      have l0 := fun X => lifts X o0 (by omega)
      refine Nat.le_trans (Nat.succ_le_succ (seq3 (k.length + 1) (fun _ _ _ => hc _) _ _ _)) ?_
      show (1 + gs ρ (z.usesIn []) z .done) + (Places.lift.steps ρ + 1 + gs ρ.lift (s.usesIn []) s .done) + (1 +
          gs ρ (n.usesIn []) n .done) + (k.length + 1) + 3 + 1 ≤ _
      use_bounds []; omega
  | listFoldFun z c xs =>
      simp only [height] at h hl
      have ha := hg.alone (e := xs) o0 hf (by omega); have hz := hg.alone (e := z) o0 hf (by omega)
      have hb := hg.alone (e := c) ((((o0.lift).lift).lift).lift) hf (by omega)
      refine Places.Quiet.pay_loop hq ha (Nat.le_trans hb (Nat.le_add_right _ M)) hz ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua, ub, uc]
      have l0 := fun X => lifts X o0 (by omega)
      have l1 := fun X Y => lifts X (o0.lift (X := Y)) (by omega)
      have l2 := fun X Y Z => lifts X ((o0.lift (X := Z)).lift (X := Y)) (by omega)
      have l3 := fun X Y Z W => lifts X (((o0.lift (X := W)).lift (X := Z)).lift (X := Y)) (by omega)
      refine Nat.le_trans (Nat.succ_le_succ (seq3 (k.length + 1) (fun _ _ _ => hc _) _ _ _)) ?_
      show (1 + gs ρ (z.usesIn []) z .done) + (Places.lift.steps ρ + Places.lift.steps ρ.lift +
          Places.lift.steps ρ.lift.lift + Places.lift.steps ρ.lift.lift.lift + 1 +
          gs ρ.lift.lift.lift.lift (c.usesIn []) c .done) + (1 + gs ρ (xs.usesIn []) xs .done) + (k.length + 1) + 3 + 1 ≤ _
      use_bounds []; omega
  | listFoldStop z c xs =>
      simp only [height] at h hl
      have ha := hg.alone (e := xs) o0 hf (by omega); have hz := hg.alone (e := z) o0 hf (by omega)
      have hb := hg.alone (e := c) ((o0.lift).lift) hf (by omega)
      refine Places.Quiet.pay_loop hq ha (Nat.le_trans hb (Nat.le_add_right _ M)) hz ?_ (by simp only [weight]; omega)
      unfold_steps
      simp only [ua, ub, uc]
      have l0 := fun X => lifts X o0 (by omega)
      have l1 := fun X Y => lifts X (o0.lift (X := Y)) (by omega)
      refine Nat.le_trans (Nat.succ_le_succ (seq3 (k.length + 1) (fun _ _ _ => hc _) _ _ _)) ?_
      show (1 + gs ρ (z.usesIn []) z .done) + (Places.lift.steps ρ + Places.lift.steps ρ.lift + 1 +
          gs ρ.lift.lift (c.usesIn []) c .done) + (1 + gs ρ (xs.usesIn []) xs .done) + (k.length + 1) + 3 + 1 ≤ _
      use_bounds []; omega
  | natFold z s n =>
      simp only [height] at h hl
      have ha := hg.alone (e := n) o0 hf (by omega); have hz := hg.alone (e := z) o0 hf (by omega)
      have hst := (s.usesIn []).stops_steps_le 1 1
      have hsp := Nat.mul_le_mul_right (s.usesIn []).spine (show 8 ≤ M by omega)
      have l0 := fun X => lifts X o0 (by omega)
      have l1 := fun X Y => lifts X (o0.lift (X := Y)) (by omega)
      by_cases hs : (s.usesIn []).stops 1 1 = true
      · have hb := hg.stops (e := s) (o0.lift (X := .nat)).absent hf (by omega)
        refine Places.Quiet.pay_loop hq ha hb hz ?_ (by simp only [weight]; omega)
        unfold_steps
        simp only [ua, ub, uc]
        refine Nat.le_trans (Nat.succ_le_succ (seq2 (1 + Uses.stops.steps 1 1 (s.usesIn []) + (Places.lift.steps (X := .nat) ρ + 1 +
          gs (.absent ρ.lift) (s.usesIn []) s (.stop .here) + (k.length + 1) + 1)) (fun _ _ => ?_) _ _)) ?_
        · show 1 + Uses.stops.steps 1 1 (s.usesIn []) + (if (s.usesIn []).stops 1 1 = true then _ else _) ≤ _
          rw [ite_eq_left hs]
          exact Nat.add_le_add_left (seq1 (k.length + 1) (fun _ => hc _) _) _
        · show (1 + gs ρ (z.usesIn []) z .done) + (1 + gs ρ (n.usesIn []) n .done) + _ + 2 + 1 ≤ _
          use_bounds []; omega
      · have hb := hg.alone (e := s) ((o0.lift (X := .nat)).lift (X := A)) hf (by omega)
        refine Places.Quiet.pay_loop hq ha (Nat.le_trans hb (Nat.le_add_right _ M)) hz ?_ (by simp only [weight]; omega)
        unfold_steps
        simp only [ua, ub, uc]
        refine Nat.le_trans (Nat.succ_le_succ (seq2 (1 + Uses.stops.steps 1 1 (s.usesIn []) + (Places.lift.steps (X := .nat) ρ +
          Places.lift.steps (X := A) (ρ.lift (X := .nat)) + 1 + gs ρ.lift.lift (s.usesIn []) s .done + (k.length + 1) + 1))
          (fun _ _ => ?_) _ _)) ?_
        · show 1 + Uses.stops.steps 1 1 (s.usesIn []) + (if (s.usesIn []).stops 1 1 = true then _ else _) ≤ _
          rw [ite_eq_right hs]
          exact Nat.add_le_add_left (seq1 (k.length + 1) (fun _ => hc _) _) _
        · show (1 + gs ρ (z.usesIn []) z .done) + (1 + gs ρ (n.usesIn []) n .done) + _ + 2 + 1 ≤ _
          use_bounds []; omega
  | listFold z c xs =>
      rename_i Y
      simp only [height] at h hl
      have ha := hg.alone (e := xs) o0 hf (by omega); have hz := hg.alone (e := z) o0 hf (by omega)
      have hst := (c.usesIn []).stops_steps_le 1 1
      have hsp := Nat.mul_le_mul_right (c.usesIn []).spine (show 8 ≤ M by omega)
      have hP : 1 + Uses.isFn.steps (c.usesIn []) + (bif !(c.usesIn []).isFn then 1 + Uses.stops.steps 1 1 (c.usesIn []) else 0) ≤
          3 + Uses.stops.steps 1 1 (c.usesIn []) := by
        have : Uses.isFn.steps (c.usesIn []) = 1 := rfl
        cases (c.usesIn []).isFn <;> simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] <;> omega
      have l0 := fun X => lifts X o0 (by omega)
      have l1 := fun X Y => lifts X (o0.lift (X := Y)) (by omega)
      have l2 := fun X Y Z => lifts X ((o0.lift (X := Z)).lift (X := Y)) (by omega)
      by_cases hs : (!(c.usesIn []).isFn && (c.usesIn []).stops 1 1) = true
      · have hb := hg.stops (e := c) ((o0.lift (X := Y)).lift (X := .list Y)).absent hf (by omega)
        refine Places.Quiet.pay_loop hq ha hb hz ?_ (by simp only [weight]; omega)
        unfold_steps
        simp only [ua, ub, uc]
        refine Nat.le_trans (Nat.succ_le_succ (seq2 (3 + Uses.stops.steps 1 1 (c.usesIn []) + (Places.lift.steps (X := Y) ρ +
          Places.lift.steps (X := .list Y) (ρ.lift (X := Y)) + 1 +
            gs (.absent (A := A) ((ρ.lift (X := Y)).lift (X := .list Y))) (c.usesIn []) c (.stop .here) + (k.length + 1) + 1))
          (fun _ _ => ?_) _ _)) ?_
        · refine Nat.add_le_add hP ?_
          show (if (!(c.usesIn []).isFn && (c.usesIn []).stops 1 1) = true then _ else _) ≤ _
          rw [ite_eq_left hs]
          exact seq1 (k.length + 1) (fun _ => hc _) _
        · show (1 + gs ρ (z.usesIn []) z .done) + (1 + gs ρ (xs.usesIn []) xs .done) + _ + 2 + 1 ≤ _
          use_bounds []; omega
      · have hb := hg.alone (e := c) (((o0.lift (X := Y)).lift (X := .list Y)).lift (X := A)) hf (by omega)
        refine Places.Quiet.pay_loop hq ha (Nat.le_trans hb (Nat.le_add_right _ M)) hz ?_ (by simp only [weight]; omega)
        unfold_steps
        simp only [ua, ub, uc]
        refine Nat.le_trans (Nat.succ_le_succ (seq2 (3 + Uses.stops.steps 1 1 (c.usesIn []) + (Places.lift.steps (X := Y) ρ +
          Places.lift.steps (X := .list Y) (ρ.lift (X := Y)) +
            Places.lift.steps (X := A) ((ρ.lift (X := Y)).lift (X := .list Y)) + 1 +
            gs (((ρ.lift (X := Y)).lift (X := .list Y)).lift (X := A)) (c.usesIn []) c .done +
          (2 + (k.length + 1)) + 1)) (fun _ _ => ?_) _ _)) ?_
        · refine Nat.add_le_add hP ?_
          show (if (!(c.usesIn []).isFn && (c.usesIn []).stops 1 1) = true then _ else _) ≤ _
          rw [ite_eq_right hs]
          exact seq1 (2 + (k.length + 1)) (fun _ => Nat.add_le_add (listFoldFun_steps ..) (hc _)) _
        · show (1 + gs ρ (z.usesIn []) z .done) + (1 + gs ρ (xs.usesIn []) xs .done) + _ + 2 + 1 ≤ _
          use_bounds []; omega
  | lam b =>
      simp only [height] at h hl
      have hw : (IRExpr.lam b).usesIn k.items = Uses.fn (b.usesIn []) := by rw [show k.items = [] from hp]; rfl
      rw [hw] at hq ⊢
      have h1 := hg.alone (e := b) (o0.lift) hf (by omega)
      simp only [Nat.zero_add] at h1
      have q1 : ρ.due ((b.usesIn []).used >>> 1) ≤ ρ.due (Uses.fn (b.usesIn [])).used := Nat.le_refl _
      have l0 := fun X => lifts X o0 (by omega)
      show _ + M * ρ.known ((b.usesIn []).used >>> 1) + M * 1 + _ ≤ M * (b.weight + 5) + _ + M * ρ.due ((b.usesIn []).used >>> 1) + _
      unfold_steps
      simp only [ua, Nat.mul_add]
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.succ_le_succ (seq1 (k.length + 1) (fun _ => hc _) _)) _) _) _) ?_
      show Places.lift.steps ρ + 1 + gs ρ.lift (b.usesIn []) b .done + _ + 1 + 1 + _ + _ + _ ≤ _
      use_bounds []; omega
  | fst | snd | letIn => exact hp.elim

/-! ## One visit -/

/-- The sweep gives a value its place only if the sets of `u` have the variables that `u` uses. -/
def Uses.Fair (u : Uses) : Prop :=
  ∀ {Γ Δ : List IRTy} (ρ : Places Γ Δ) (now : Bool) (i : Nat), ρ.Last u.toSweep now i → u.toSweep.Covers u.used

theorem Places.last_none {Γ Δ : List IRTy} (ρ : Places Γ Δ) : ∀ (now : Bool) (i : Nat), ¬ρ.Last {} now i := by
  induction ρ with
  | nil => intro now i h; cases i <;> exact h
  | here m ρ ih | absent ρ ih =>
      intro now i h
      cases i with
      | zero => exact h
      | succ i => exact ih now i h
  | copy e ρ ih =>
      intro now i h
      cases i with
      | zero => cases h.1
      | succ i => exact ih now i h
  | wait e u w us su ρ ih =>
      intro now i h
      cases i with
      | zero => rcases h with h | h <;> cases h.1
      | succ i => exact ih now i h

theorem Uses.var_fair (i : Nat) : (Uses.var i).Fair := fun ρ now j h => (ρ.last_none now j h).elim

theorem Then.stop_spec {H : Nat} {Γ : List IRTy} {A C : IRTy} (k : Then Γ A C) : match k.stop? with
    | none => True
    | some s => s.k.items = k.items ∧ s.k.weight = k.weight ∧ s.k.ends = 0 ∧ k.ends = 1 ∧ s.k.length ≤ k.length ∧
        (k.Fit H → s.k.Fit H) := by
  induction k with
  | done | arg => trivial
  | stop r => exact ⟨rfl, rfl, rfl, rfl, Nat.zero_le _, fun _ => trivial⟩
  | fst k ih | snd k ih =>
      unfold stop?
      generalize k.stop? = x at ih
      cases x with
      | none => trivial
      | some s => exact ⟨congrArg (List.cons _) ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, Nat.succ_le_succ ih.2.2.2.2.1, ih.2.2.2.2.2⟩

theorem Places.give_spec {H : Nat} {Γ Δ : List IRTy} {A : IRTy} (r : IRMem Γ A) (m : IRMem Δ A) : ∀ (ρ : Places Γ Δ),
    (ρ.Fit H → (ρ.give r m).Fit H) ∧ (∀ S, ρ.known S ≤ (ρ.give r m).known S) ∧ ∀ S, (ρ.give r m).due S = ρ.due S := by
  induction r with
  | here =>
      intro ρ
      cases ρ with
      | absent ρ => exact ⟨fun h => h, fun S => Nat.le_add_left _ _, fun _ => rfl⟩
      | _ => exact ⟨fun h => h, fun _ => Nat.le_refl _, fun _ => rfl⟩
  | there r ih =>
      intro ρ
      cases ρ with
      | here n ρ => exact ⟨(ih m ρ).1, fun S => Nat.add_le_add_left ((ih m ρ).2.1 _) _, fun S => (ih m ρ).2.2 _⟩
      | absent ρ => exact ⟨(ih m ρ).1, fun S => (ih m ρ).2.1 _, fun S => (ih m ρ).2.2 _⟩
      | copy e ρ => exact ⟨fun h => ⟨h.1, (ih m ρ).1 h.2⟩, fun S => Nat.add_le_add_left ((ih m ρ).2.1 _) _, fun S => (ih m ρ).2.2 _⟩
      | wait e u w us su ρ =>
          exact ⟨fun h => ⟨h.1, (ih m ρ).1 h.2⟩, fun S => (ih m ρ).2.1 _, fun S => congrArg (_ + ·) ((ih m ρ).2.2 _)⟩

theorem Places.splits_steps_le {Γ Δ : List IRTy} (ρ : Places Γ Δ) (u : Uses) (r : Nat) : splits.steps ρ u r ≤ 40 * Γ.length + 20 := by
  have hu : ∀ u, Uses.used.steps u = 1 := fun u => by cases u <;> rfl
  cases u with
  | none => unfold_steps; omega
  | node us su sh a b c =>
      have h1 := ρ.sweep_steps_le (Uses.node us su sh a b c).toSweep 0 none
      have h2 := (Uses.node us su sh a b c).toSweep_steps_le
      have h3 := ρ.reaches_steps_le a.used r
      cases sh with
      | branch m n on =>
          unfold_steps
          simp only [hu]
          cases ρ.reaches a.used r <;> simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false]
          · generalize ρ.sweep (Uses.node us su (.branch m n on) a b c).toSweep 0 none = x
            cases x with
            | none => dsimp only; omega
            | some x =>
                have h4 := ρ.reaches_steps_le (1 <<< x.1) r
                dsimp only
                cases decide (x.1 < r) <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
          · omega
      | _ => unfold_steps; omega

section
variable {H M : Nat} (hM : 200 * (H + 1) ≤ M) {go : Rec} {gs : RecSteps} (hg : Bounded H M gs) {Γ Δ : List IRTy} {A C : IRTy}
  (ρ : Places Γ Δ) (e : IRExpr Γ A) (k : Then Γ A C) (hf : ρ.Fit H) (h : Γ.length + e.height ≤ H)
  (hl : k.length + e.height ≤ H + 1) (hk : k.Fit H) (ha : args k.items ≤ e.takes) (hc : (e.usesIn k.items).Fair)
  (hp : e.Plain k.items)
include hM hg hf h hl hk ha hc hp

theorem IRExpr.settle_le : settle.steps go gs ρ (e.usesIn k.items) e k + M * ρ.known (e.usesIn k.items).used +
      M * (e.usesIn k.items).spine + M ≤
    M * e.weight + M * k.weight + M * ρ.due (e.usesIn k.items).used + M * k.ends + (100 * H + 20) := by
  have hs := ρ.sweep_steps_le (e.usesIn k.items).toSweep 0 none
  have ht := (e.usesIn k.items).toSweep_steps_le
  have hu : ∀ {α β : Type} (o : Option α) (f : α → Option β), optBind.steps o f (fun _ => 0) ≤ 1 := fun o f =>
    optBind_steps_le o f _ 0 fun _ _ => Nat.le_refl _
  unfold_steps
  rcases ρ.sweep_spec (e.usesIn k.items).toSweep 0 none with ⟨h1, h2⟩ | ⟨i, now, h1, h2⟩ <;> rw [h1] <;> dsimp only
  · have := IRExpr.build_le hM (go := go) hg ρ e k hf h hl hk ha h2 hp
    show Uses.toSweep.steps _ + Places.sweep.steps _ 0 none ρ + build.steps go gs ρ (e.usesIn k.items) e k + 1 + _ + _ + _ ≤ _
    omega
  · rw [Nat.zero_add] at h1 ⊢
    obtain ⟨p, h3, h4⟩ := ρ.pick_pays h2 (hc ρ now i h2) hf
    have hq := ρ.pick_steps_le now i hf
    rw [h3]
    cases p with
    | small v ρ₁ =>
        have h5 := hg ρ₁ e k h4.1 h hl hk ha
        have h6 := Nat.mul_le_mul_left M h4.2.1; have h7 := Nat.mul_le_mul_left M h4.2.2
        rw [Nat.mul_add] at h7
        dsimp only at h5 ⊢
        refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.succ_le_succ
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (hu _ _) _) _) _)) _) _) _) ?_
        omega
    | val v uv ρ' ρ₁ =>
        obtain ⟨⟨rfl, h9, h10, h11⟩, h6, h7⟩ := h4
        have h5 := hg ρ₁ e k h11 h hl hk ha
        have h12 := hg.alone (e := v) (.same ρ') h10 h9
        have h6 := Nat.mul_le_mul_left M h6; have h7 := Nat.mul_le_mul_left M h7
        simp only [Nat.mul_add, Nat.shiftRight_zero] at h6 h7 h12
        dsimp only at h5 h12 ⊢
        refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.succ_le_succ
          (Nat.add_le_add_left (Nat.add_le_add_left (seq2 0 (fun _ _ => Nat.le_refl _) _ _) _) _)) _) _) _) ?_
        omega
    | fn v uv ρ' ρ₁ =>
        obtain ⟨⟨rfl, h9, h10, h11⟩, h6, h7⟩ := h4
        have h5 := hg ρ₁ e k h11 h hl hk ha
        have h12 := hg.alone (e := v) (.same (ρ'.shift (X := .unit))) h10.shift h9
        have h13 := ρ'.shift_steps_le (X := .unit) h10
        have h6 := Nat.mul_le_mul_left M h6; have h7 := Nat.mul_le_mul_left M h7
        simp only [Nat.mul_add, Nat.shiftRight_zero, Places.due_shift, Places.known_shift] at h6 h7 h12
        dsimp only at h5 h12 ⊢
        refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.succ_le_succ
          (Nat.add_le_add_left (Nat.add_le_add_left (seq2 0 (fun _ _ => Nat.le_refl _) _ _) _) _)) _) _) _) ?_
        omega

/-- The end of `IRExpr.node`: what one visit costs beyond its share. -/
theorem IRExpr.node_le : node.steps go gs ρ (e.usesIn k.items) e k + M * ρ.known (e.usesIn k.items).used +
      M * (e.usesIn k.items).spine + M ≤
    M * e.weight + M * k.weight + M * ρ.due (e.usesIn k.items).used + M * k.ends + (170 * H + 60) := by
  have hS := IRExpr.settle_le hM (go := go) hg ρ e k hf h hl hk ha hc hp
  have hst := k.stop_steps_le
  have hsp := k.stop_spec (H := H)
  have hu : ∀ u, Uses.used.steps u = 1 := fun u => by cases u <;> rfl
  have hm : ∀ {α β : Type} (f : α → β) (o : Option α), optMap.steps f (fun _ => 0) o ≤ 1 := fun f o =>
    optMap_steps_le f _ o 0 fun _ => Nat.le_refl _
  unfold_steps
  generalize k.stop? = x at hsp
  cases x with
  | none =>
      show _ + settle.steps go gs ρ (e.usesIn k.items) e k + 1 + _ + _ + _ ≤ _
      omega
  | some x =>
      obtain ⟨B, r, k', hC⟩ := x
      subst hC
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hsp
      dsimp only at i1 i2 i3 i5 i6 ⊢
      have hr := ρ.reaches_steps_le (e.usesIn k.items).used r.idx
      have hx := r.idx_steps_le
      simp only [hu]
      split
      · split
        · have hq : Places.splits.steps ρ (e.usesIn k.items) r.idx ≤ 40 * Γ.length + 20 := ρ.splits_steps_le ..
          show _ + (_ + (_ + settle.steps go gs ρ (e.usesIn k.items) e k)) + 1 + _ + _ + _ ≤ _
          omega
        · have hq : Places.splits.steps ρ (e.usesIn k.items) r.idx ≤ 40 * Γ.length + 20 := ρ.splits_steps_le ..
          have hG : goOn.steps go gs ρ (e.usesIn k.items) e r k' + M * ρ.known (e.usesIn k.items).used +
              M * (e.usesIn k.items).spine ≤ M * e.weight + M * k.weight + M * ρ.due (e.usesIn k.items).used + (30 * H + 4) := by
            have g1 := Places.give_spec (H := H) r (.here : IRMem (B :: Δ) B) (ρ.shift (X := B))
            have g2 := hg ((ρ.shift (X := B)).give r .here) e k' (g1.1 hf.shift) h (by omega) (i6 hk) (by rw [i1]; exact ha)
            have g3 := Nat.mul_le_mul_left M (g1.2.1 (e.usesIn k.items).used)
            have g4 := ρ.shift_steps_le (X := B) hf
            have g5 := Places.give_steps_le r (.here : IRMem (B :: Δ) B) (ρ.shift (X := B))
            rw [i1, i2, i3, g1.2.2, Places.due_shift] at g2
            rw [Places.known_shift] at g3
            unfold_steps
            refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.succ_le_succ (seq1 0 (fun _ => Nat.le_refl _) _)) _) _) ?_
            dsimp only at g2 ⊢
            omega
          have := hm (α := IRExpr Δ B.step) (β := IRExpr Δ B.step) (fun x => x) (goOn go ρ (e.usesIn k.items) e r k')
          show _ + (_ + (_ + (goOn.steps go gs ρ (e.usesIn k.items) e r k' + optMap.steps _ (fun _ => 0) _))) + 1 + _ + _ + _ ≤ _
          rw [i4]
          refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.succ_le_succ
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (hm _ _) _) _) _) _)) _) _) _) ?_
          omega
      · have g2 := hg ρ e k' hf h (by omega) (i6 hk) (by rw [i1]; exact ha)
        rw [i1, i2, i3] at g2
        rw [i4]
        dsimp only at g2
        show _ + (_ + (gs ρ (e.usesIn k.items) e k' + optMap.steps _ (fun _ => 0) _)) + 1 + _ + _ + _ ≤ _
        refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.succ_le_succ
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (hm _ _) _) _) _)) _) _) _) ?_
        omega

end

/-! ## The whole walk -/

theorem Then.loads_le {Γ : List IRTy} {A C : IRTy} (k : Then Γ A C) : loads k.items ≤ k.weight := by
  induction k with
  | done | stop => exact Nat.le_refl _
  | fst k ih | snd k ih => exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) ih
  | arg a w k ih =>
      have := a.usesIn_le [] (Nat.zero_le _)
      simp only [items, weight, loads, UseItem.load] at *; omega

theorem IRExpr.usesIn_fair {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (st : List UseItem) (hp : e.Plain st) :
    (e.usesIn st).Fair := by
  cases e with
  | var m => exact Uses.var_fair _
  | fst | snd | letIn => exact hp.elim
  | ite | natCase | sumCase | listCase => exact fun _ _ _ _ => Uses.branch_covers ..
  | natFold | natFoldFun | natFoldStop | listFold | listFoldFun | listFoldStop => exact fun _ _ _ _ => Uses.loop_covers ..
  | pair a b => cases show st = [] from hp; exact fun _ _ _ _ => Uses.flat_covers ..
  | lam b => cases show st = [] from hp; exact fun _ _ _ _ => Uses.fn_covers ..
  | app f a =>
      have hw : (IRExpr.app f a).usesIn st = Uses.flat (f.usesIn []) (a.usesIn []) .none := by
        show (if f.takes = 0 then _ else _) = _; rw [ite_eq_left (show f.takes = 0 from hp)]
      rw [hw]; intro Γ Δ ρ now i h; exact Uses.flat_covers ..
  | _ => exact fun _ _ _ _ => Uses.flat_covers ..

/-- The pass takes at most `M` steps for each unit of weight, whatever its budget is. -/
theorem IRExpr.place_bounded {H M : Nat} (hM : 200 * (H + 1) ≤ M) (n : Nat) : Bounded H M (place.steps n) := by
  induction n with
  | zero =>
      intro Γ Δ A C ρ e k hf h hl hk ha
      have h1 := e.usesIn_le k.items ha
      have h2 := ρ.known_le hf (e.usesIn k.items).used
      have h3 := Nat.mul_le_mul_left M (show ρ.known (e.usesIn k.items).used + (e.usesIn k.items).spine + 1 ≤
        e.weight + k.weight + ρ.due (e.usesIn k.items).used by have := k.loads_le; omega)
      simp only [Nat.mul_add] at h3
      unfold_steps; dsimp only; omega
  | succ n ih =>
      intro Γ Δ A C ρ e k hf h hl hk ha
      have node : e.Plain k.items → node.steps (place n) (place.steps n) ρ (e.usesIn k.items) e k + 1 +
          M * ρ.known (e.usesIn k.items).used + M * (e.usesIn k.items).spine ≤
          M * e.weight + M * k.weight + M * ρ.due (e.usesIn k.items).used + M * k.ends := by
        intro hp
        have := IRExpr.node_le hM (go := place n) ih ρ e k hf h hl hk ha (e.usesIn_fair _ hp) hp
        omega
      have under := fun X => k.under_steps_le (X := X)
      have spec := fun X => k.under_spec (H := H) (X := X)
      -- `b` below one more variable, which stands for `a`.
      have bind : ∀ {Γ' : List IRTy} {X A' C' : IRTy} (a : IRExpr Γ' X) (w : Skip Γ Γ') (b : IRExpr (X :: Γ) A') (k : Then Γ A' C'),
          Γ'.length + a.height ≤ H → Γ.length + 1 + b.height ≤ H → k.length + b.height ≤ H + 1 → k.Fit H → args k.items ≤ b.takes →
          Places.bind.steps ρ a (a.usesIn []) w + Then.under.steps (X := X) k +
            place.steps n (ρ.bind a (a.usesIn []) w) (b.usesIn (k.items.map (·.under 1))) b k.under + 3 +
            M * ρ.known (Uses.bind w.count (a.usesIn []) (b.usesIn (k.items.map (·.under 1)))).used +
            M * ((b.usesIn (k.items.map (·.under 1))).spine + 1) ≤
          M * (b.weight + 5) + M * (a.weight + k.weight) +
            M * ρ.due (Uses.bind w.count (a.usesIn []) (b.usesIn (k.items.map (·.under 1)))).used + M * k.ends := by
        intro Γ' X A' C' a w b k h1 h2 h3 h4 h5
        have s1 := k.under_spec (H := H) (X := X)
        have s2 := k.under_steps_le (X := X)
        have s3 := ρ.bind_steps_le a (a.usesIn []) w
        have b1 := Places.bind_pays hf a w h1 (b.usesIn (k.items.map (·.under 1))).used
        have b2 := ih (ρ.bind a (a.usesIn []) w) b k.under b1.1 h2 (by omega) (s1.2.2.2.2 h4) (by rw [s1.1, args_under]; exact h5)
        have b3 := Nat.mul_le_mul_left M b1.2
        rw [s1.1, s1.2.1, s1.2.2.1] at b2
        rw [Uses.used_bind]
        simp only [Nat.mul_add] at b3 ⊢
        dsimp only at b2
        omega
      have ua : ∀ u, Uses.a.steps u = 1 := fun u => by cases u <;> rfl
      have ub : ∀ u, Uses.b.steps u = 1 := fun u => by cases u <;> rfl
      cases e with
      | letIn a b =>
          simp only [height, takes] at h hl ha
          have := bind a .stay b k (by omega) (by omega) (by omega) hk ha
          have hw : (IRExpr.letIn a b).weight = a.weight + b.weight + 5 := rfl
          simp only [hw, Nat.mul_add] at this ⊢
          show Uses.a.steps _ + Places.bind.steps ρ a (a.usesIn []) .stay + Uses.b.steps _ + Then.under.steps k +
            place.steps n (ρ.bind a (a.usesIn []) .stay) (b.usesIn (k.items.map (·.under 1))) b k.under + 1 +
            M * ρ.known (Uses.bind 0 (a.usesIn []) (b.usesIn (k.items.map (·.under 1)))).used + M * ((b.usesIn _).spine + 1) ≤
            _ + _ + M * ρ.due (Uses.bind 0 (a.usesIn []) (b.usesIn (k.items.map (·.under 1)))).used + _
          simp only [ua, ub, Nat.mul_add]
          dsimp only [Skip.count] at this
          omega
      | fst p =>
          simp only [height, takes] at h hl ha
          have := ih ρ p (.fst k) hf (by omega) (by show k.length + 1 + _ ≤ _; omega) hk (Nat.le_trans ha (Nat.zero_le _))
          show place.steps n ρ (p.usesIn (.fst :: k.items)) p (.fst k) + 1 + M * ρ.known (p.usesIn (.fst :: k.items)).used +
            M * (p.usesIn (.fst :: k.items)).spine ≤ M * (p.weight + 5) + _ + M * ρ.due (p.usesIn (.fst :: k.items)).used + _
          simp only [Then.items, Then.weight, Then.ends] at this
          rw [Nat.mul_add]; omega
      | snd p =>
          simp only [height, takes] at h hl ha
          have := ih ρ p (.snd k) hf (by omega) (by show k.length + 1 + _ ≤ _; omega) hk (Nat.le_trans ha (Nat.zero_le _))
          show place.steps n ρ (p.usesIn (.snd :: k.items)) p (.snd k) + 1 + M * ρ.known (p.usesIn (.snd :: k.items)).used +
            M * (p.usesIn (.snd :: k.items)).spine ≤ M * (p.weight + 5) + _ + M * ρ.due (p.usesIn (.snd :: k.items)).used + _
          simp only [Then.items, Then.weight, Then.ends] at this
          rw [Nat.mul_add]; omega
      | pair a b =>
          simp only [height, takes] at h hl ha
          cases k with
          | fst k =>
              have := ih ρ a k hf (by omega) (by simp only [Then.length] at hl; omega) hk (Nat.le_trans ha (Nat.zero_le _))
              show place.steps n ρ (a.usesIn k.items) a k + 1 + M * ρ.known (a.usesIn k.items).used +
                M * (a.usesIn k.items).spine ≤ M * (a.weight + b.weight + 5) + M * k.weight + M * ρ.due (a.usesIn k.items).used + M * k.ends
              dsimp only at this; simp only [Nat.mul_add]; omega
          | snd k =>
              have := ih ρ b k hf (by omega) (by simp only [Then.length] at hl; omega) hk (Nat.le_trans ha (Nat.zero_le _))
              show place.steps n ρ (b.usesIn k.items) b k + 1 + M * ρ.known (b.usesIn k.items).used +
                M * (b.usesIn k.items).spine ≤ M * (a.weight + b.weight + 5) + M * k.weight + M * ρ.due (b.usesIn k.items).used + M * k.ends
              dsimp only at this; simp only [Nat.mul_add]; omega
          | done => exact node rfl
          | stop r => exact node rfl
      | lam b =>
          simp only [height, takes] at h hl ha
          cases k with
          | arg a w k =>
              have := bind a w b k hk.1 (by omega) (by simp only [Then.length] at hl; omega) hk.2 (Nat.le_of_succ_le_succ ha)
              show Uses.a.steps _ + Places.bind.steps ρ a (a.usesIn []) w + Uses.b.steps _ + Then.under.steps k +
                place.steps n (ρ.bind a (a.usesIn []) w) (b.usesIn (k.items.map (·.under 1))) b k.under + 1 +
                M * ρ.known (Uses.bind w.count (a.usesIn []) (b.usesIn (k.items.map (·.under 1)))).used + M * ((b.usesIn _).spine + 1) ≤
                M * (b.weight + 5) + M * (a.weight + k.weight) +
                  M * ρ.due (Uses.bind w.count (a.usesIn []) (b.usesIn (k.items.map (·.under 1)))).used + M * k.ends
              rw [ua, ub]; omega
          | done => exact node rfl
          | stop r => exact node rfl
      | app f a =>
          have ht := f.takes_steps_le
          by_cases h0 : f.takes = 0
          · have := IRExpr.node_le hM (go := place n) ih ρ (.app f a) k hf h hl hk ha ((IRExpr.app f a).usesIn_fair _ h0) h0
            simp only [height] at h
            show takes.steps f + (if f.takes = 0 then
              IRExpr.node.steps (place n) (place.steps n) ρ ((IRExpr.app f a).usesIn k.items) (.app f a) k else _) + 1 + _ + _ ≤ _
            rw [ite_eq_left h0]
            omega
          · simp only [height, takes] at h hl ha
            have hw : (IRExpr.app f a).usesIn k.items = f.usesIn (.arg (a.usesIn []) 0 :: k.items) := by
              show (if f.takes = 0 then _ else _) = _; rw [ite_eq_right h0]
            rw [hw]
            have := ih ρ f (.arg a .stay k) hf (by omega) (by show k.length + 1 + _ ≤ _; omega) ⟨by omega, hk⟩
              (by show args k.items + 1 ≤ _; omega)
            show takes.steps f + (if f.takes = 0 then _ else place.steps n ρ (f.usesIn (.arg (a.usesIn []) 0 :: k.items)) f (.arg a .stay k)) +
              1 + _ + _ ≤ M * (f.weight + a.weight + 5) + _ + _ + _
            rw [ite_eq_right h0]
            simp only [Then.items, Then.weight, Then.ends, Skip.count, Nat.mul_add] at this ⊢
            omega
      | _ => exact node trivial

/-! ## The pass on a whole program -/

theorem IRExpr.height_pos {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : 1 ≤ e.height := by
  cases e <;> exact Nat.le_add_left _ _

theorem IRExpr.weight_eq {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.weight = 5 * e.nodes := by
  induction e <;> simp only [weight, nodes, *] <;> omega

theorem IRExpr.nodes_steps {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : nodes.steps e = e.nodes := by
  induction e <;> unfold_steps <;> simp only [nodes, *] <;> omega

theorem map_steps {α β : Type} (f : α → β) (fs : α → Nat) (hs : ∀ a, fs a = 1) (l : List α) : List.map.steps f fs l = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => unfold_steps; rw [ih, hs, List.length_cons]; omega

theorem IRExpr.usesIn_steps_le {H : Nat} {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ st : List UseItem,
    st.length + e.height ≤ H + 1 → Γ.length + e.height ≤ H → usesIn.steps e st ≤ (10 * H + 30) * e.nodes := by
  have hu : ∀ k st, List.map.steps (fun x => UseItem.under k x) (fun x => UseItem.under.steps k x) st = 2 * st.length + 1 :=
    fun k st => map_steps _ _ (fun i => by cases i <;> rfl) st
  have lu : ∀ k (st : List UseItem), (st.map (·.under k)).length = st.length := fun k st => List.length_map _
  have us : ∀ u, Uses.used.steps u = 1 := fun u => by cases u <;> rfl
  have ss : ∀ u, Uses.sure.steps u = 1 := fun u => by cases u <;> rfl
  have hf : ∀ a b c, Uses.flat.steps a b c ≤ 8 := fun a b c => by unfold_steps; simp only [us, ss]; omega
  have hb : ∀ k a b, Uses.bind.steps k a b ≤ 8 := fun k a b => by unfold_steps; simp only [us, ss]; (repeat' split) <;> omega
  have hr : ∀ m n on a b c, Uses.branch.steps m n on a b c ≤ 8 := fun m n on a b c => by unfold_steps; simp only [us, ss]; omega
  have hl : ∀ m a b c, Uses.loop.steps m a b c ≤ 8 := fun m a b c => by unfold_steps; simp only [us, ss]; omega
  have hn : ∀ a, Uses.fn.steps a ≤ 8 := fun a => by unfold_steps; simp only [us]; omega
  have hx : ∀ {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), varIdx?.steps e ≤ Γ.length + 1 := fun e => by
    cases e with
    | var m => have := m.idx_steps_le; unfold_steps; omega
    | _ => unfold_steps; omega
  induction e with
  | var m =>
      intro st h1 h2; have := m.idx_steps_le; have : Uses.var.steps m.idx = 1 := rfl
      simp only [height] at h1 h2; unfold_steps; simp only [nodes]; omega
  | unitLit | bLit | nLit | nil => intro st h1 h2; have := hf .none .none .none; unfold_steps; simp only [nodes]; omega
  | succ e ih | inl e ih | inr e ih =>
      intro st h1 h2; simp only [height] at h1 h2
      have := ih [] (by simp only [List.length_nil]; omega) (by omega)
      unfold_steps; simp only [nodes, Nat.mul_add]; use_bounds [hf]; omega
  | fst e ih | snd e ih =>
      intro st h1 h2; simp only [height] at h1 h2
      unfold_steps; simp only [nodes, Nat.mul_add]
      refine Nat.le_trans (Nat.succ_le_succ (ih _ (by simp only [List.length_cons]; omega) (by omega))) (by omega)
  | natOp o a b iha ihb | cons a b iha ihb =>
      intro st h1 h2; simp only [height] at h1 h2
      have := iha [] (by simp only [List.length_nil]; omega) (by omega); have := ihb [] (by simp only [List.length_nil]; omega) (by omega)
      unfold_steps; simp only [nodes, Nat.mul_add]; use_bounds [hf]; omega
  | pair a b iha ihb =>
      intro st h1 h2; simp only [height] at h1 h2
      have := iha [] (by simp only [List.length_nil]; omega) (by omega); have := ihb [] (by simp only [List.length_nil]; omega) (by omega)
      unfold_steps; simp only [nodes, Nat.mul_add]
      split
      · next st => have := iha st (by simp only [List.length_cons] at h1; omega) (by omega); omega
      · next st => have := ihb st (by simp only [List.length_cons] at h1; omega) (by omega); omega
      · use_bounds [hf]; omega
  | app f a ihf iha =>
      intro st h1 h2; simp only [height] at h1 h2
      have := iha [] (by simp only [List.length_nil]; omega) (by omega); have := ihf [] (by simp only [List.length_nil]; omega) (by omega)
      have := ihf (.arg (a.usesIn []) 0 :: st) (by simp only [List.length_cons]; omega) (by omega)
      have := f.takes_steps_le
      unfold_steps; simp only [nodes, Nat.mul_add]
      split <;> (use_bounds [hf]; omega)
  | ite c t e ihc iht ihe =>
      intro st h1 h2; simp only [height] at h1 h2
      have := ihc [] (by simp only [List.length_nil]; omega) (by omega); have := iht st (by omega) (by omega)
      have := ihe st (by omega) (by omega)
      unfold_steps; simp only [nodes, Nat.mul_add]; use_bounds [hr]; omega
  | natCase z s n ihz ihs ihn =>
      intro st h1 h2; simp only [height] at h1 h2
      have := ihn [] (by simp only [List.length_nil]; omega) (by omega); have := ihz st (by omega) (by omega)
      have := ihs (st.map (·.under 1)) (by rw [lu]; omega) (by simp only [List.length_cons]; omega)
      unfold_steps; simp only [nodes, Nat.mul_add, hu]; use_bounds [hr, hx]; omega
  | sumCase u v s ihu ihv ihs =>
      intro st h1 h2; simp only [height] at h1 h2
      have := ihs [] (by simp only [List.length_nil]; omega) (by omega)
      have := ihu (st.map (·.under 1)) (by rw [lu]; omega) (by simp only [List.length_cons]; omega)
      have := ihv (st.map (·.under 1)) (by rw [lu]; omega) (by simp only [List.length_cons]; omega)
      unfold_steps; simp only [nodes, Nat.mul_add, hu]; use_bounds [hr]; omega
  | listCase z c xs ihz ihc ihxs =>
      intro st h1 h2; simp only [height] at h1 h2
      have := ihxs [] (by simp only [List.length_nil]; omega) (by omega); have := ihz st (by omega) (by omega)
      have := ihc (st.map (·.under 2)) (by rw [lu]; omega) (by simp only [List.length_cons]; omega)
      unfold_steps; simp only [nodes, Nat.mul_add, hu]; use_bounds [hr, hx]; omega
  | natFold z s n ihz ihs ihn | natFoldFun z s n ihz ihs ihn | natFoldStop z s n ihz ihs ihn | listFold z s n ihz ihs ihn
  | listFoldFun z s n ihz ihs ihn | listFoldStop z s n ihz ihs ihn =>
      intro st h1 h2; simp only [height] at h1 h2
      have := ihz [] (by simp only [List.length_nil]; omega) (by omega); have := ihn [] (by simp only [List.length_nil]; omega) (by omega)
      have := ihs [] (by simp only [List.length_nil]; omega) (by simp only [List.length_cons]; omega)
      unfold_steps; simp only [nodes, Nat.mul_add]; use_bounds [hl]; omega
  | lam b ih =>
      intro st h1 h2; simp only [height] at h1 h2
      have := ih [] (by simp only [List.length_nil]; omega) (by simp only [List.length_cons]; omega)
      unfold_steps; simp only [nodes, Nat.mul_add]
      split
      · next u n st =>
          simp only [List.length_cons] at h1
          have := ih (st.map (·.under 1)) (by rw [lu]; omega) (by simp only [List.length_cons]; omega)
          simp only [hu]; use_bounds [hb]; omega
      · use_bounds [hn]; omega
  | letIn a b iha ihb =>
      intro st h1 h2; simp only [height] at h1 h2
      have := iha [] (by simp only [List.length_nil]; omega) (by omega)
      have := ihb (st.map (·.under 1)) (by rw [lu]; omega) (by simp only [List.length_cons]; omega)
      unfold_steps; simp only [nodes, Nat.mul_add, hu]; use_bounds [hb]; omega

theorem IRExpr.height_le_nodes {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.height ≤ 5 * e.nodes := by
  induction e <;> simp only [height, nodes] <;> omega

/-- The walk through a closed program takes at most `1000 * (height + 1)` steps for each node, whatever its budget is. -/
theorem IRExpr.placeAll_steps_le {A : IRTy} (e : IRExpr [] A) (n : Nat) :
    place.steps n (.id : Places [] []) (e.usesIn []) e .done ≤ 1000 * ((e.height + 1) * e.nodes) := by
  have h1 := place_bounded (H := e.height) (Nat.le_refl _) n (.id : Places [] []) e .done trivial
    (by show 0 + _ ≤ _; omega) (by show 0 + _ ≤ _; omega) trivial (Nat.zero_le _)
  have h4 : place.steps n (.id : Places [] []) (e.usesIn []) e .done ≤ 200 * (e.height + 1) * (5 * e.nodes) := by
    rw [← e.weight_eq]
    simp only [Then.items, Then.weight, Then.ends, Places.id, Places.due] at h1 ⊢
    omega
  rw [Nat.mul_mul_mul_comm] at h4; exact h4

/-- For a closed program the pass takes at most `1100 * (height + 1)` steps for each node. -/
theorem IRExpr.optDemand_steps_le {A : IRTy} (e : IRExpr [] A) : optDemand.steps e ≤ 1100 * (e.height + 1) * e.nodes := by
  have h2 := e.usesIn_steps_le (H := e.height) [] (by show 0 + _ ≤ _; omega) (by show 0 + _ ≤ _; omega)
  have h3 : 1 ≤ e.nodes := by cases e <;> exact Nat.le_add_left _ _
  have h4 := e.placeAll_steps_le (1100 * ((5 * e.nodes + 1) * e.nodes))
  have h5 : Places.id.steps (Γ := []) = 1 := rfl
  have h7 : placeAll.steps e = nodes.steps e + (Places.id.steps (Γ := []) + usesIn.steps e [] +
    place.steps (1100 * ((5 * e.nodes + 1) * e.nodes)) (.id : Places [] []) (e.usesIn []) e .done) + 1 := by unfold placeAll.steps; rfl
  unfold_steps
  rw [e.nodes_steps, h5] at h7
  rw [h7]
  have h6 : e.nodes ≤ (e.height + 1) * e.nodes := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [Nat.add_mul] at h2
  rw [Nat.mul_assoc]
  rw [Nat.mul_assoc] at h2
  have h8 : (e.height + 1) * e.nodes = e.height * e.nodes + e.nodes := Nat.succ_mul _ _
  rw [h8] at h4 ⊢
  omega

end Feijoa.Extract
