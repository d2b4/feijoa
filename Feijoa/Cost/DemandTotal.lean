import Feijoa.Cost.DemandVisits

/-!
# The pass that places values always gives a program (`Feijoa.Cost.DemandTotal`, issue #631)

`IRExpr.optDemand` keeps the program as it was if its walk `IRExpr.place` gives nothing. That would be correct and slow,
and nobody would notice. `IRExpr.placeAll_isSome` proves that it does not happen:
- the budget is larger than the number of steps that the walk takes (`IRExpr.place_bounded`), so it is not used up;
- the recursive result of a fold that can stop is never asked for where it is not known (`Places.Clear`).
-/

namespace Feijoa.Extract

/-- The number of a variable one binder further out. -/
def down : Option Nat → Option Nat
  | some (r + 1) => some r
  | _ => none

theorem down_up (x : Option Nat) : down (x.map (· + 1)) = x := by cases x <;> rfl

namespace Places

/-- The variables in `S`, with the values that they use, do not need a recursive result that is not known. Only variable `x`
    may be such a result. -/
def Clear {Γ Δ : List IRTy} : (x : Option Nat) → (S : Nat) → Places Γ Δ → Prop
  | _, _, .nil => True
  | x, S, .here _ ρ | x, S, .copy _ ρ => ρ.Clear (down x) (S / 2)
  | x, S, .wait e u w us _ ρ => (u = e.usesIn [] ∧ us = u.used <<< w.count) ∧ ρ.Clear (down x) (orIf S us)
  | x, S, .absent ρ => (S % 2 = 1 → x = some 0) ∧ ρ.Clear (down x) (S / 2)

theorem Clear.or {Γ Δ : List IRTy} {ρ : Places Γ Δ} : ∀ {x : Option Nat} {a b : Nat}, ρ.Clear x a → ρ.Clear x b →
    ρ.Clear x (a ||| b) := by
  induction ρ with
  | nil => intros; trivial
  | here _ _ ih | copy _ _ ih => intro x a b ha hb; show Clear (down x) ((a ||| b) / 2) _; rw [or_half]; exact ih (a := a / 2) (b := b / 2) ha hb
  | wait _ _ _ _ _ _ ih => intro x a b ha hb; refine ⟨ha.1, ?_⟩; rw [orIf_or]; exact ih ha.2 hb.2
  | absent _ ih =>
      intro x a b ha hb
      refine ⟨fun h => ((or_bit a b).mp h).elim ha.1 hb.1, ?_⟩
      rw [or_half]; exact ih ha.2 hb.2

theorem Clear.left {Γ Δ : List IRTy} {ρ : Places Γ Δ} : ∀ {x : Option Nat} {a b : Nat}, ρ.Clear x (a ||| b) → ρ.Clear x a := by
  induction ρ with
  | nil => intros; trivial
  | here _ _ ih | copy _ _ ih => intro x a b h; have h : Clear (down x) ((a ||| b) / 2) _ := h; rw [or_half] at h; exact ih (a := a / 2) h
  | wait _ _ _ _ _ _ ih => intro x a b h; refine ⟨h.1, ?_⟩; have h := h.2; rw [orIf_or] at h; exact ih h
  | absent _ ih =>
      intro x a b h
      refine ⟨fun h1 => h.1 ((or_bit a b).mpr (.inl h1)), ?_⟩
      have h := h.2; rw [or_half] at h; exact ih h

theorem Clear.right {Γ Δ : List IRTy} {ρ : Places Γ Δ} {x : Option Nat} {a b : Nat} (h : ρ.Clear x (a ||| b)) : ρ.Clear x b := by
  rw [Nat.or_comm] at h; exact h.left

theorem Clear.zero {Γ Δ : List IRTy} {ρ : Places Γ Δ} {x : Option Nat} {S : Nat} (h : ρ.Clear x S) : ρ.Clear x 0 := by
  rw [← Nat.zero_or S] at h; exact h.left

theorem Clear.shift {Γ Δ : List IRTy} {X : IRTy} {ρ : Places Γ Δ} : ∀ {x : Option Nat} {S : Nat}, ρ.Clear x S →
    (ρ.shift (X := X)).Clear x S := by
  induction ρ with
  | nil => intros; trivial
  | here _ _ ih | copy _ _ ih => intro x S h; exact ih (x := down x) (S := S / 2) h
  | wait _ _ _ _ _ _ ih | absent _ ih => intro x S h; exact ⟨h.1, ih h.2⟩

theorem Clear.up {Γ Δ : List IRTy} {X : IRTy} {ρ : Places Γ Δ} {x : Option Nat} {S : Nat} (h : ρ.Clear x (S / 2)) :
    (ρ.lift (X := X)).Clear (x.map (· + 1)) S := by
  show (ρ.shift (X := X)).Clear (down (x.map (· + 1))) (S / 2)
  rw [down_up]; exact h.shift

theorem Clear.drop {Γ Γ' Δ : List IRTy} (w : Skip Γ Γ') : ∀ {ρ : Places Γ Δ} {S : Nat}, ρ.Clear none (S <<< w.count) →
    (ρ.drop w).Clear none S := by
  induction w with
  | stay => intro ρ S h; exact h
  | next w ih =>
      intro ρ S h
      show (ρ.tail.drop w).Clear none S
      refine ih ?_
      have h1 := shiftLeft_succ_half S w.count
      cases ρ with
      | here _ ρ | copy _ ρ => rw [← h1]; exact h
      | absent ρ => rw [← h1]; exact h.2
      | wait e u v us su ρ => rw [← orIf_shiftLeft S w.count us]; exact h.2

theorem Clear.reaches {Γ Δ : List IRTy} {ρ : Places Γ Δ} : ∀ {r S : Nat}, ρ.Clear (some r) S → ρ.reaches S r = false →
    ρ.Clear none S := by
  induction ρ with
  | nil => intros; trivial
  | here _ _ ih | copy _ _ ih =>
      intro r S h hr
      cases r with
      | zero => exact h
      | succ r => exact ih (S := S / 2) h hr
  | wait _ _ _ _ _ _ ih =>
      intro r S h hr
      cases r with
      | zero => exact h
      | succ r => exact ⟨h.1, ih h.2 hr⟩
  | absent _ ih =>
      intro r S h hr
      cases r with
      | zero => exact ⟨fun h1 => (by simp only [Places.reaches, h1] at hr; cases hr), h.2⟩
      | succ r => exact ⟨fun h1 => (nomatch h.1 h1), ih h.2 hr⟩

theorem Clear.give {Γ Δ : List IRTy} {A : IRTy} (r : IRMem Γ A) (m : IRMem Δ A) : ∀ {ρ : Places Γ Δ} {S : Nat},
    ρ.Clear (some r.idx) S → (ρ.give r m).Clear none S := by
  induction r with
  | here => intro ρ S h; cases ρ <;> first | exact h | exact h.2
  | there r ih =>
      intro ρ S h
      cases ρ with
      | here _ ρ | copy _ ρ => exact ih m (S := S / 2) h
      | wait _ _ _ _ _ ρ => exact ⟨h.1, ih m h.2⟩
      | absent ρ => exact ⟨fun h1 => (nomatch h.1 h1), ih m h.2⟩

theorem Clear.find {Γ Δ : List IRTy} {A : IRTy} (m : IRMem Γ A) : ∀ {ρ : Places Γ Δ}, ρ.Clear none (1 <<< m.idx) →
    match ρ.find m with
    | .here _ | .copy _ => True
    | .wait e u ρ' => u = e.usesIn [] ∧ ρ'.Clear none u.used
    | .absent => False := by
  induction m with
  | here =>
      intro ρ h
      cases ρ with
      | here | copy => trivial
      | absent ρ => cases h.1 rfl
      | wait e u w us su ρ =>
          refine ⟨h.1.1, Clear.drop w ?_⟩
          have h5 : orIf (1 <<< 0) us = 0 ||| us := ite_eq_left rfl
          have h6 : ρ.Clear none (orIf (1 <<< 0) us) := h.2
          rw [← h.1.2]; rw [h5] at h6; exact h6.right
  | there m ih =>
      intro ρ h
      have h1 : (1 <<< (m.idx + 1)) / 2 = 1 <<< m.idx := shiftLeft_succ_half ..
      cases ρ with
      | here _ ρ | copy _ ρ => exact ih (ρ := ρ) (by rw [← h1]; exact h)
      | absent ρ => exact ih (ρ := ρ) (by rw [← h1]; exact h.2)
      | wait e u w us su ρ => exact ih (ρ := ρ) (by rw [← orIf_shiftLeft 1 m.idx us]; exact h.2)

theorem Clear.half {Γ Δ : List IRTy} {ρ : Places Γ Δ} {x : Option Nat} {S u : Nat} (h : ρ.Clear x (orIf S u)) :
    ρ.Clear x (S / 2) := by
  unfold orIf at h; split at h
  · exact h.left
  · exact h

theorem Clear.bind {Γ Γ' Δ : List IRTy} {A : IRTy} {ρ : Places Γ Δ} (e : IRExpr Γ' A) (w : Skip Γ Γ') {x : Option Nat} {S : Nat}
    (h : ρ.Clear x (orIf S ((e.usesIn []).used <<< w.count))) :
    (ρ.bind e (e.usesIn []) w).Clear (x.map (· + 1)) S := by
  have h1 := h.half
  unfold Places.bind
  split
  · show ρ.Clear _ _; rw [down_up]; exact h1
  · show ρ.Clear _ _; rw [down_up]; exact h1
  · split
    · show ρ.Clear _ _; rw [down_up]; exact h1
    · exact ⟨⟨rfl, rfl⟩, by rw [down_up]; exact h⟩

/-- What is left when the value of the variable `i` gets its place. -/
def Pick.Clears {Γ Δ : List IRTy} (x : Option Nat) (S i : Nat) (ρ₀ : Places Γ Δ) : Pick Γ Δ → Prop
  | .val e u ρ' ρ | .fn e u ρ' ρ =>
      u = e.usesIn [] ∧ ((∀ r, x = some r → i < r → ρ₀.reaches (1 <<< i) r = false) → ρ'.Clear none u.used) ∧ ρ.Clear x S
  | .small _ ρ => ρ.Clear x S

theorem Clear.value {Γ Δ : List IRTy} {ρ : Places Γ Δ} {x : Option Nat} {us : Nat} (h : ρ.Clear (down x) us)
    (hr : ∀ r, x = some (r + 1) → ρ.reaches us r = false) : ρ.Clear none us := by
  match x, h, hr with
  | none, h, _ | some 0, h, _ => exact h
  | some (r + 1), h, hr => exact h.reaches (hr r rfl)

theorem Clear.pick {Γ Δ : List IRTy} {now : Bool} {ρ : Places Γ Δ} : ∀ {s : Sweep} {S i : Nat} {x : Option Nat},
    ρ.Last s now i → s.Covers S → ρ.Clear x S → ∃ p, ρ.pick now i = some p ∧ p.Clears x S i ρ := by
  -- A value further out does not depend on what stands for variable `0`.
  have out : ∀ {Γ Δ : List IRTy} {X : IRTy} {ρ : Places Γ Δ} (ρ₂ : Places (X :: Γ) Δ) {x : Option Nat} {i : Nat} {P : Prop},
      (∀ r, ρ₂.reaches (1 <<< (i + 1)) (r + 1) = ρ.reaches (1 <<< i) r) →
      ((∀ r, down x = some r → i < r → ρ.reaches (1 <<< i) r = false) → P) →
      (∀ r, x = some r → i + 1 < r → ρ₂.reaches (1 <<< (i + 1)) r = false) → P := by
    intro Γ Δ X ρ ρ₂ x i P h1 h2 h3
    refine h2 fun r hr hi => ?_
    match x, hr with
    | some (r + 1), rfl => rw [← h1]; exact h3 _ rfl (Nat.succ_lt_succ hi)
  have h2 : ∀ i, (1 <<< (i + 1)) / 2 = 1 <<< i := fun i => shiftLeft_succ_half ..
  induction ρ with
  | nil => intro s S i x h; cases i <;> exact h.elim
  | here m ρ ih =>
      intro s S i x h hs hc
      cases i with
      | zero => exact h.elim
      | succ i =>
          obtain ⟨p, hp, hp2⟩ := ih h hs.half (x := down x) hc
          refine ⟨_, by unfold Places.pick; rw [hp]; rfl, ?_⟩
          cases p with
          | small e ρ₁ => exact hp2
          | val e u ρ' ρ₁ | fn e u ρ' ρ₁ =>
              exact ⟨hp2.1, out (.here m ρ) (fun r => by show ρ.reaches _ r = _; rw [h2]) hp2.2.1, hp2.2.2⟩
  | absent ρ ih =>
      intro s S i x h hs hc
      cases i with
      | zero => exact h.elim
      | succ i =>
          obtain ⟨p, hp, hp2⟩ := ih h hs.half hc.2
          refine ⟨_, by unfold Places.pick; rw [hp]; rfl, ?_⟩
          cases p with
          | small e ρ₁ => exact ⟨hc.1, hp2⟩
          | val e u ρ' ρ₁ | fn e u ρ' ρ₁ =>
              exact ⟨hp2.1, out (.absent ρ) (fun r => by show ρ.reaches _ r = _; rw [h2]) hp2.2.1, hc.1, hp2.2.2⟩
  | copy e ρ ih =>
      intro s S i x h hs hc
      cases i with
      | zero => exact ⟨_, rfl, Clear.shift (ρ := ρ) (x := down x) (S := S / 2) hc⟩
      | succ i =>
          obtain ⟨p, hp, hp2⟩ := ih h hs.half (x := down x) hc
          refine ⟨_, by unfold Places.pick; rw [hp]; rfl, ?_⟩
          cases p with
          | small e ρ₁ => exact hp2
          | val e' u ρ' ρ₁ | fn e' u ρ' ρ₁ =>
              exact ⟨hp2.1, out (.copy e ρ) (fun r => by show ρ.reaches _ r = _; rw [h2]) hp2.2.1, hp2.2.2⟩
  | wait e u w us su ρ ih =>
      intro s S i x h hs hc
      cases i with
      | zero =>
          have h1 := hs.used (copy := false)
            (by rcases h with h | h <;> rw [h.1] <;> intro h <;> cases h)
          have hS : orIf S us = S / 2 ||| us := by unfold orIf; rw [h1]; rfl
          have h3 := hc.2; rw [hS] at h3
          have h4 : (∀ r, x = some r → 0 < r → (Places.wait e u w us su ρ).reaches (1 <<< 0) r = false) →
              (ρ.drop w).Clear none u.used := fun hr => by
            refine Clear.drop w ?_
            rw [← hc.1.2]
            refine Clear.value h3.right fun r hx => ?_
            have := hr (r + 1) hx (Nat.succ_pos r)
            have h5 : orIf (1 <<< 0) us = us := Nat.zero_or us
            rw [← h5]; exact this
          rcases h with ⟨_, rfl, h⟩ | ⟨_, rfl, h⟩
          · exact ⟨_, rfl, hc.1.1, h4, h3.left.shift⟩
          · exact ⟨_, rfl, hc.1.1, h4, h3.left.shift⟩
      | succ i =>
          have H : ∃ p, ρ.pick now i = some p ∧ p.Clears (down x) (orIf S us) i ρ := by
            unfold Last at h
            split at h
            · next hc' => exact ih h (hs.pass hc') hc.2
            · next hc' =>
                have h1 := hs.used (copy := false) (by rw [hc']; intro h; cases h)
                have hS : orIf S us = S / 2 ||| us := by unfold orIf; rw [h1]; rfl
                have h3 := hc.2; rw [hS] at h3 ⊢; exact ih h (hs.half.computed us) h3
            · next hc' =>
                have h1 := hs.used (copy := false) (by rw [hc']; intro h; cases h)
                have hS : orIf S us = S / 2 ||| us := by unfold orIf; rw [h1]; rfl
                have h3 := hc.2; rw [hS] at h3 ⊢; exact ih h (hs.half.called us) h3
          obtain ⟨p, hp, hp2⟩ := H
          refine ⟨_, by unfold Places.pick; rw [hp]; rfl, ?_⟩
          cases p with
          | small e ρ₁ => exact ⟨hc.1, hp2⟩
          | val e' u' ρ' ρ₁ | fn e' u' ρ' ρ₁ =>
              exact ⟨hp2.1, out (.wait e u w us su ρ) (fun r => by show ρ.reaches (orIf _ us) r = _; rw [orIf_shiftLeft]) hp2.2.1,
                hc.1, hp2.2.2⟩

end Places

theorem Places.splits_value {Γ Δ : List IRTy} {ρ : Places Γ Δ} {u : Uses} {r i : Nat} {now : Bool} (h : ρ.splits u r = true)
    (hs : ρ.sweep u.toSweep 0 none = some (i, now)) (hi : i < r) : ρ.reaches (1 <<< i) r = false := by
  cases u with
  | none => cases h
  | node us su sh a b c =>
      cases sh with
      | branch m n on =>
          unfold splits at h
          dsimp only at h
          rw [hs] at h; dsimp only at h
          rw [decide_eq_true hi] at h
          generalize ρ.reaches a.used r = x at h
          generalize ρ.reaches (1 <<< i) r = y at h ⊢
          cases x <;> cases y <;> first | rfl | cases h
      | _ => cases h

/-- The recursive result that `k` ends with, if it ends the step of a fold. -/
def Then.end? {Γ : List IRTy} {A C : IRTy} : Then Γ A C → Option Nat
  | .done => none
  | .stop r => some r.idx
  | .fst k | .snd k | .arg _ _ k => k.end?

theorem Then.end_under {Γ : List IRTy} {A C X : IRTy} (k : Then Γ A C) : (k.under (X := X)).end? = k.end?.map (· + 1) := by
  induction k <;> first | rfl | assumption

theorem Then.stop_end {Γ : List IRTy} {A C : IRTy} (k : Then Γ A C) : args k.items = 0 → match k.stop? with
    | none => k.end? = none
    | some s => s.k.end? = none ∧ k.end? = some s.r.idx := by
  induction k with
  | done => exact fun _ => rfl
  | arg => intro h; cases h
  | stop r => exact fun _ => ⟨rfl, rfl⟩
  | fst k ih | snd k ih =>
      intro h
      have ih := ih h
      unfold stop?
      generalize k.stop? = x at ih
      cases x <;> exact ih

theorem Then.close_some {Γ Δ : List IRTy} {A C : IRTy} (k : Then Γ A C) (ha : args k.items = 0) (he : k.end? = none) :
    ∀ e : IRExpr Δ A, ∃ x, k.close e = some x := by
  induction k with
  | done => exact fun e => ⟨e, rfl⟩
  | fst k ih => exact fun e => ih ha he (.fst e)
  | snd k ih => exact fun e => ih ha he (.snd e)
  | arg => cases ha
  | stop => cases he

/-- The walk gives a program, if it takes fewer than `n` steps. -/
def Total (n : Nat) (go : Rec) (gs : RecSteps) : Prop :=
  ∀ {Γ Δ : List IRTy} {A C : IRTy} (ρ : Places Γ Δ) (e : IRExpr Γ A) (k : Then Γ A C), args k.items ≤ e.takes →
    ρ.Clear k.end? (e.usesIn k.items).used → gs ρ (e.usesIn k.items) e k < n → ∃ x, go ρ (e.usesIn k.items) e k = some x

theorem some1 {α β : Type} {o : Option α} {f : α → Option β} {t : α → Nat} {x n : Nat} (h : x + optBind.steps o f t < n)
    (h1 : x < n → ∃ a, o = some a) (hf : ∀ a, t a < n → ∃ b, f a = some b) : ∃ b, optBind o f = some b := by
  obtain ⟨a, rfl⟩ := h1 (by omega)
  have h : x + (t a + 1) < n := h
  exact hf a (by omega)

theorem some2 {α β γ : Type} {o : Option α} {f : α → Option γ} {o₂ : Option β} {f₂ : α → β → Option γ} {t : α → β → Nat}
    {x y n : Nat} (h : x + optBind.steps o f (fun a => y + optBind.steps o₂ (f₂ a) (t a)) < n)
    (h1 : x < n → ∃ a, o = some a) (h2 : y < n → ∃ b, o₂ = some b) (hf : ∀ a b, t a b < n → ∃ c, f₂ a b = some c) :
    ∃ c, optBind o (fun a => optBind o₂ (f₂ a)) = some c := by
  obtain ⟨a, rfl⟩ := h1 (by omega)
  have h : x + (y + optBind.steps o₂ (f₂ a) (t a) + 1) < n := h
  exact some1 (f := f₂ a) (t := t a) (by omega) h2 (hf a)

theorem some3 {α β γ δ : Type} {o : Option α} {f : α → Option δ} {o₂ : Option β} {f₂ : α → β → Option δ} {o₃ : Option γ}
    {f₃ : α → β → γ → Option δ} {t : α → β → γ → Nat} {x y z n : Nat}
    (h : x + optBind.steps o f (fun a => y + optBind.steps o₂ (f₂ a) (fun b => z + optBind.steps o₃ (f₃ a b) (t a b))) < n)
    (h1 : x < n → ∃ a, o = some a) (h2 : y < n → ∃ b, o₂ = some b) (h3 : z < n → ∃ c, o₃ = some c)
    (hf : ∀ a b c, t a b c < n → ∃ d, f₃ a b c = some d) :
    ∃ d, optBind o (fun a => optBind o₂ (fun b => optBind o₃ (f₃ a b))) = some d := by
  obtain ⟨a, rfl⟩ := h1 (by omega)
  have h : x + (y + optBind.steps o₂ (f₂ a) (fun b => z + optBind.steps o₃ (f₃ a b) (t a b)) + 1) < n := h
  exact some2 (t := t a) (f := f₂ a) (by omega) h2 h3 (hf a)

section
variable {n₀ : Nat} {go : Rec} {gs : RecSteps} (hg : Total n₀ go gs) {Γ Δ : List IRTy} {A C : IRTy} (ρ : Places Γ Δ)
include hg

theorem Total.alone (e : IRExpr Γ A) (hc : ρ.Clear none (e.usesIn []).used) (h : gs ρ (e.usesIn []) e .done < n₀) :
    ∃ x, go ρ (e.usesIn []) e .done = some x := hg ρ e .done (Nat.zero_le _) hc h

theorem Total.stops {X : IRTy} {Γ₁ Δ₁ : List IRTy} (ρ : Places (X :: Γ₁) Δ₁) (e : IRExpr (X :: Γ₁) X)
    (hc : ρ.Clear (some 0) (e.usesIn []).used) (h : gs ρ (e.usesIn []) e (.stop .here) < n₀) :
    ∃ x, go ρ (e.usesIn []) e (.stop .here) = some x := hg ρ e (.stop .here) (Nat.zero_le _) hc h

theorem Total.at (e : IRExpr Γ A) (k : Then Γ A C) (ha : args k.items ≤ e.takes) (hc : ρ.Clear k.end? (e.usesIn k.items).used)
    (h : gs ρ (e.usesIn k.items) e k < n₀) : ∃ x, go ρ (e.usesIn k.items) e k = some x := hg ρ e k ha hc h

variable (e : IRExpr Γ A) (k : Then Γ A C) (ha : args k.items ≤ e.takes) (hc : ρ.Clear k.end? (e.usesIn k.items).used)
  (hp : e.Plain k.items)
include ha hc hp

theorem IRExpr.build_total (hx : ∀ r, k.end? = some r → ρ.splits (e.usesIn k.items) r = true)
    (h : build.steps go gs ρ (e.usesIn k.items) e k < n₀) : ∃ x, e.build go ρ (e.usesIn k.items) k = some x := by
  -- Where the node does not decide between branches, `k` does not end the step of a fold.
  have flat : (∀ r, ρ.splits (e.usesIn k.items) r = false) → k.end? = none := fun hf => by
    cases hk : k.end? with
    | none => rfl
    | some r => exact nomatch (hf r).symm.trans (hx r hk)
  have close : (∀ r, ρ.splits (e.usesIn k.items) r = false) → e.takes = 0 → ∀ e : IRExpr Δ A, ∃ x, k.close e = some x :=
    fun hf h0 => k.close_some (by omega) (flat hf)
  -- What the node decides on does not use the recursive result.
  have cond : ∀ {S : Nat} {P : Nat → Bool}, ρ.Clear k.end? S → (∀ r, k.end? = some r → (!ρ.reaches S r && P r) = true) →
      ρ.Clear none S := by
    intro S P h1 h2
    cases hk : k.end? with
    | none => rw [hk] at h1; exact h1
    | some r =>
        rw [hk] at h1
        have := h2 r hk
        refine h1.reaches ?_
        generalize ρ.reaches S r = b at this
        cases b with
        | false => rfl
        | true => cases this
  have under : ∀ {X A : IRTy} {k : Then Γ A C} (e : IRExpr (X :: Γ) A), args k.items ≤ 0 →
      ρ.Clear k.end? ((e.usesIn (k.items.map (·.under 1))).used >>> 1) →
      gs (ρ.lift (X := X)) (e.usesIn (k.items.map (·.under 1))) e k.under < n₀ →
      ∃ x, go (ρ.lift (X := X)) (e.usesIn (k.items.map (·.under 1))) e k.under = some x := by
    intro X A k e h1 h2 h3
    have hu := (k.under_spec (H := 0) (X := X)).1
    have := hg (ρ.lift (X := X)) e k.under (by rw [hu, args_under]; omega) (by rw [k.end_under, hu]; exact h2.up)
    rw [hu] at this; exact this h3
  have under2 : ∀ {X Y A : IRTy} {k : Then Γ A C} (e : IRExpr (X :: Y :: Γ) A), args k.items ≤ 0 →
      ρ.Clear k.end? ((e.usesIn (k.items.map (·.under 2))).used >>> 2) →
      gs ((ρ.lift (X := Y)).lift (X := X)) (e.usesIn (k.items.map (·.under 2))) e k.under.under < n₀ →
      ∃ x, go ((ρ.lift (X := Y)).lift (X := X)) (e.usesIn (k.items.map (·.under 2))) e k.under.under = some x := by
    intro X Y A k e h1 h2 h3
    have hu := (k.under_spec (H := 0) (X := Y)).1
    have hv := ((k.under (X := Y)).under_spec (H := 0) (X := X)).1
    have h4 : ((k.under (X := Y)).under (X := X)).items = k.items.map (·.under 2) := by
      rw [hv, hu, List.map_map]; congr 1; funext i; cases i <;> rfl
    have := hg ((ρ.lift (X := Y)).lift (X := X)) e k.under.under (by rw [h4, args_under]; omega)
      (by rw [Then.end_under, Then.end_under, h4]; exact h2.up.up)
    rw [h4] at this; exact this h3
  cases e with
  | unitLit | bLit | nLit | nil => exact close (fun _ => rfl) rfl _
  | var m =>
      have hk := flat fun _ => rfl
      rw [hk] at hc
      have hf := Places.Clear.find m hc
      revert h
      show IRExpr.build.steps go gs ρ _ (.var m) k < n₀ → ∃ x, IRExpr.build go ρ _ (.var m) k = some x
      unfold build build.steps
      dsimp only
      generalize ρ.find m = f at hf
      intro h
      cases f with
      | here m | copy e => exact close (fun _ => rfl) rfl _
      | absent => exact hf.elim
      | wait e u ρ' =>
          obtain ⟨rfl, hf⟩ := hf
          dsimp only at h ⊢
          exact some1 (x := gs ρ' (e.usesIn []) e .done) (t := fun a => Then.close.steps k a) (by omega) (hg.alone ρ' e hf)
            fun a _ => close (fun _ => rfl) rfl a
  | succ e | inl e | inr e =>
      have hk := flat fun _ => rfl
      rw [hk] at hc
      have h1 : ρ.Clear none (e.usesIn []).used := hc.left.left
      exact some1 (x := 1 + gs ρ (e.usesIn []) e .done) (Nat.lt_of_succ_lt h) (fun h => hg.alone ρ e h1 (by omega))
        fun _ _ => close (fun _ => rfl) rfl _
  | natOp o a b =>
      have hk := flat fun _ => rfl
      rw [hk] at hc
      exact some2 (x := 1 + gs ρ (a.usesIn []) a .done) (y := 1 + gs ρ (b.usesIn []) b .done) (Nat.lt_of_succ_lt h)
        (fun h => hg.alone ρ a hc.left.left (by omega)) (fun h => hg.alone ρ b hc.left.right (by omega))
        fun _ _ _ => close (fun _ => rfl) rfl _
  | cons a b =>
      have hk := flat fun _ => rfl
      rw [hk] at hc
      exact some2 (x := 1 + gs ρ (a.usesIn []) a .done) (y := 1 + gs ρ (b.usesIn []) b .done) (Nat.lt_of_succ_lt h)
        (fun h => hg.alone ρ a hc.left.left (by omega)) (fun h => hg.alone ρ b hc.left.right (by omega))
        fun _ _ _ => close (fun _ => rfl) rfl _
  | pair a b =>
      have hw : (IRExpr.pair a b).usesIn k.items = Uses.flat (a.usesIn []) (b.usesIn []) .none := by
        rw [show k.items = [] from hp]; rfl
      rw [hw] at hc h flat close ⊢
      have hk := flat fun _ => rfl
      rw [hk] at hc
      exact some2 (x := 1 + gs ρ (a.usesIn []) a .done) (y := 1 + gs ρ (b.usesIn []) b .done) (Nat.lt_of_succ_lt h)
        (fun h => hg.alone ρ a hc.left.left (by omega)) (fun h => hg.alone ρ b hc.left.right (by omega))
        fun _ _ _ => close (fun _ => rfl) rfl _
  | app a b =>
      have h0 : a.takes = 0 := hp
      have hw : (IRExpr.app a b).usesIn k.items = Uses.flat (a.usesIn []) (b.usesIn []) .none := by
        show (if a.takes = 0 then _ else _) = _; rw [ite_eq_left h0]
      rw [hw] at hc h flat close ⊢
      have hk := flat fun _ => rfl
      rw [hk] at hc
      exact some2 (x := 1 + gs ρ (a.usesIn []) a .done) (y := 1 + gs ρ (b.usesIn []) b .done) (Nat.lt_of_succ_lt h)
        (fun h => hg.alone ρ a hc.left.left (by omega)) (fun h => hg.alone ρ b hc.left.right (by omega))
        fun _ _ _ => close (fun _ => rfl) (by show a.takes - 1 = 0; omega) _
  | ite c t e =>
      have h1 := cond hc.left.left fun r hr => by have := hx r hr; exact this
      exact some3 (x := 1 + gs ρ (c.usesIn []) c .done) (y := 1 + gs ρ (t.usesIn k.items) t k)
        (z := 1 + gs ρ (e.usesIn k.items) e k) (Nat.lt_of_succ_lt h) (fun h => hg.alone ρ c h1 (by omega))
        (fun h => hg.at ρ t k (Nat.le_trans ha (Nat.zero_le _)) hc.left.right (by omega))
        (fun h => hg.at ρ e k (Nat.le_trans ha (Nat.zero_le _)) hc.right (by omega)) fun _ _ _ _ => ⟨_, rfl⟩
  | natCase z s n =>
      have h1 := cond hc.left.left fun r hr => by have := hx r hr; exact this
      exact some3 (x := 1 + gs ρ (z.usesIn k.items) z k)
        (y := Places.lift.steps ρ + 1 + Then.under.steps k + gs ρ.lift (s.usesIn (k.items.map (·.under 1))) s k.under)
        (z := 1 + gs ρ (n.usesIn []) n .done) (Nat.lt_of_succ_lt h)
        (fun h => hg.at ρ z k (Nat.le_trans ha (Nat.zero_le _)) hc.left.right (by omega))
        (fun h => under s (Nat.le_trans ha (Nat.zero_le _)) hc.right (by omega))
        (fun h => hg.alone ρ n h1 (by omega)) fun _ _ _ _ => ⟨_, rfl⟩
  | sumCase l r s =>
      have h1 := cond hc.left.left fun r hr => by have := hx r hr; exact this
      exact some3 (x := Places.lift.steps ρ + 1 + Then.under.steps k + gs ρ.lift (l.usesIn (k.items.map (·.under 1))) l k.under)
        (y := Places.lift.steps ρ + 1 + Then.under.steps k + gs ρ.lift (r.usesIn (k.items.map (·.under 1))) r k.under)
        (z := 1 + gs ρ (s.usesIn []) s .done) (Nat.lt_of_succ_lt h)
        (fun h => under l (Nat.le_trans ha (Nat.zero_le _)) hc.left.right (by omega))
        (fun h => under r (Nat.le_trans ha (Nat.zero_le _)) hc.right (by omega))
        (fun h => hg.alone ρ s h1 (by omega)) fun _ _ _ _ => ⟨_, rfl⟩
  | listCase z c xs =>
      have h1 := cond hc.left.left fun r hr => by have := hx r hr; exact this
      exact some3 (x := 1 + gs ρ (z.usesIn k.items) z k)
        (y := Places.lift.steps ρ + Places.lift.steps ρ.lift + 1 + (Then.under.steps k + Then.under.steps k.under) +
          gs ρ.lift.lift (c.usesIn (k.items.map (·.under 2))) c k.under.under)
        (z := 1 + gs ρ (xs.usesIn []) xs .done) (Nat.lt_of_succ_lt h)
        (fun h => hg.at ρ z k (Nat.le_trans ha (Nat.zero_le _)) hc.left.right (by omega))
        (fun h => under2 c (Nat.le_trans ha (Nat.zero_le _)) hc.right (by omega))
        (fun h => hg.alone ρ xs h1 (by omega)) fun _ _ _ _ => ⟨_, rfl⟩
  | natFoldFun z s n =>
      have hk := flat fun _ => rfl
      rw [hk] at hc
      exact some3 (x := 1 + gs ρ (z.usesIn []) z .done)
        (y := Places.lift.steps ρ + Places.lift.steps ρ.lift + Places.lift.steps ρ.lift.lift + 1 +
          gs ρ.lift.lift.lift (s.usesIn []) s .done)
        (z := 1 + gs ρ (n.usesIn []) n .done) (Nat.lt_of_succ_lt h) (fun h => hg.alone ρ z hc.right (by omega))
        (fun h => hg.alone _ s (.up (x := none) (.up (x := none) (.up (x := none) hc.left.right))) (by omega))
        (fun h => hg.alone ρ n hc.left.left (by omega)) fun _ _ _ _ => close (fun _ => rfl) rfl _
  | natFoldStop z s n =>
      have hk := flat fun _ => rfl
      rw [hk] at hc
      exact some3 (x := 1 + gs ρ (z.usesIn []) z .done)
        (y := Places.lift.steps ρ + 1 + gs ρ.lift (s.usesIn []) s .done)
        (z := 1 + gs ρ (n.usesIn []) n .done) (Nat.lt_of_succ_lt h) (fun h => hg.alone ρ z hc.right (by omega))
        (fun h => hg.alone _ s (.up (x := none) hc.left.right) (by omega))
        (fun h => hg.alone ρ n hc.left.left (by omega)) fun _ _ _ _ => close (fun _ => rfl) rfl _
  | listFoldFun z c xs =>
      have hk := flat fun _ => rfl
      rw [hk] at hc
      exact some3 (x := 1 + gs ρ (z.usesIn []) z .done)
        (y := Places.lift.steps ρ + Places.lift.steps ρ.lift + Places.lift.steps ρ.lift.lift +
          Places.lift.steps ρ.lift.lift.lift + 1 + gs ρ.lift.lift.lift.lift (c.usesIn []) c .done)
        (z := 1 + gs ρ (xs.usesIn []) xs .done) (Nat.lt_of_succ_lt h) (fun h => hg.alone ρ z hc.right (by omega))
        (fun h => hg.alone _ c (.up (x := none) (.up (x := none) (.up (x := none) (.up (x := none) hc.left.right)))) (by omega))
        (fun h => hg.alone ρ xs hc.left.left (by omega)) fun _ _ _ _ => close (fun _ => rfl) rfl _
  | listFoldStop z c xs =>
      have hk := flat fun _ => rfl
      rw [hk] at hc
      exact some3 (x := 1 + gs ρ (z.usesIn []) z .done)
        (y := Places.lift.steps ρ + Places.lift.steps ρ.lift + 1 + gs ρ.lift.lift (c.usesIn []) c .done)
        (z := 1 + gs ρ (xs.usesIn []) xs .done) (Nat.lt_of_succ_lt h) (fun h => hg.alone ρ z hc.right (by omega))
        (fun h => hg.alone _ c (.up (x := none) (.up (x := none) hc.left.right)) (by omega))
        (fun h => hg.alone ρ xs hc.left.left (by omega)) fun _ _ _ _ => close (fun _ => rfl) rfl _
  | lam b =>
      have hw : (IRExpr.lam b).usesIn k.items = Uses.fn (b.usesIn []) := by rw [show k.items = [] from hp]; rfl
      rw [hw] at hc h flat
      have hk := flat fun _ => rfl
      rw [hk] at hc
      rw [hw]
      exact some1 (x := Places.lift.steps ρ + 1 + gs ρ.lift (b.usesIn []) b .done) (Nat.lt_of_succ_lt h)
        (fun h => hg.alone _ b (.up (x := none) hc) (by omega))
        fun _ _ => k.close_some (by rw [show k.items = [] from hp]; rfl) hk _
  | fst | snd | letIn => exact hp.elim
  | natFold z s n =>
      have hk := flat fun _ => rfl
      rw [hk] at hc
      refine some2 (x := 1 + gs ρ (z.usesIn []) z .done) (y := 1 + gs ρ (n.usesIn []) n .done) (Nat.lt_of_succ_lt h)
        (fun h => hg.alone ρ z hc.right (by omega)) (fun h => hg.alone ρ n hc.left.left (by omega)) fun z' n' h => ?_
      by_cases hs : (s.usesIn []).stops 1 1 = true
      · have h : 1 + Uses.stops.steps 1 1 (s.usesIn []) + (if (s.usesIn []).stops 1 1 = true then _ else _) < n₀ := h
        rw [ite_eq_left hs] at h
        show ∃ x, (if (s.usesIn []).stops 1 1 = true then _ else _) = some x
        rw [ite_eq_left hs]
        have h : _ + (Places.lift.steps (X := .nat) ρ + 1 + gs (.absent ρ.lift) (s.usesIn []) s (.stop .here) +
            optBind.steps _ _ _) < n₀ := h
        exact some1 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)
          (fun h => hg.stops _ s ⟨fun _ => rfl, .up (x := none) hc.left.right⟩ (by omega))
          fun _ _ => close (fun _ => rfl) rfl _
      · have h : 1 + Uses.stops.steps 1 1 (s.usesIn []) + (if (s.usesIn []).stops 1 1 = true then _ else _) < n₀ := h
        rw [ite_eq_right hs] at h
        show ∃ x, (if (s.usesIn []).stops 1 1 = true then _ else _) = some x
        rw [ite_eq_right hs]
        have h : _ + (Places.lift.steps (X := .nat) ρ + Places.lift.steps (X := A) (ρ.lift (X := .nat)) + 1 +
            gs ρ.lift.lift (s.usesIn []) s .done +
            optBind.steps _ _ _) < n₀ := h
        exact some1 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)
          (fun h => hg.alone _ s (.up (x := none) (.up (x := none) hc.left.right)) (by omega))
          fun _ _ => close (fun _ => rfl) rfl _
  | listFold z c xs =>
      rename_i Y
      have hk := flat fun _ => rfl
      rw [hk] at hc
      refine some2 (x := 1 + gs ρ (z.usesIn []) z .done) (y := 1 + gs ρ (xs.usesIn []) xs .done) (Nat.lt_of_succ_lt h)
        (fun h => hg.alone ρ z hc.right (by omega)) (fun h => hg.alone ρ xs hc.left.left (by omega)) fun z' xs' h => ?_
      by_cases hs : (!(c.usesIn []).isFn && (c.usesIn []).stops 1 1) = true
      · have h : _ + (if (!(c.usesIn []).isFn && (c.usesIn []).stops 1 1) = true then _ else _) < n₀ := h
        rw [ite_eq_left hs] at h
        show ∃ x, (if (!(c.usesIn []).isFn && (c.usesIn []).stops 1 1) = true then _ else _) = some x
        rw [ite_eq_left hs]
        have h : _ + (Places.lift.steps (X := Y) ρ + Places.lift.steps (X := .list Y) (ρ.lift (X := Y)) + 1 +
            gs (.absent (A := A) ((ρ.lift (X := Y)).lift (X := .list Y))) (c.usesIn []) c (.stop .here) +
            optBind.steps _ _ _) < n₀ := h
        exact some1 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)
          (fun h => hg.stops _ c ⟨fun _ => rfl, .up (x := none) (.up (x := none) hc.left.right)⟩
            (by omega))
          fun _ _ => close (fun _ => rfl) rfl _
      · have h : _ + (if (!(c.usesIn []).isFn && (c.usesIn []).stops 1 1) = true then _ else _) < n₀ := h
        rw [ite_eq_right hs] at h
        show ∃ x, (if (!(c.usesIn []).isFn && (c.usesIn []).stops 1 1) = true then _ else _) = some x
        rw [ite_eq_right hs]
        have h : _ + (Places.lift.steps (X := Y) ρ + Places.lift.steps (X := .list Y) (ρ.lift (X := Y)) +
            Places.lift.steps (X := A) ((ρ.lift (X := Y)).lift (X := .list Y)) + 1 +
            gs (((ρ.lift (X := Y)).lift (X := .list Y)).lift (X := A)) (c.usesIn []) c .done +
            optBind.steps _ _ _) < n₀ := h
        exact some1 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)
          (fun h => hg.alone _ c (.up (x := none) (.up (x := none) (.up (x := none) hc.left.right))) (by omega))
          fun _ _ => close (fun _ => rfl) rfl _

theorem IRExpr.settle_total (hf : (e.usesIn k.items).Fair) (hx : ∀ r, k.end? = some r → ρ.splits (e.usesIn k.items) r = true)
    (h : settle.steps go gs ρ (e.usesIn k.items) e k < n₀) : ∃ x, e.settle go ρ (e.usesIn k.items) k = some x := by
  revert h
  unfold settle settle.steps
  rcases ρ.sweep_spec (e.usesIn k.items).toSweep 0 none with ⟨h1, h2⟩ | ⟨i, now, h1, h2⟩
  · rw [h1]; dsimp only; intro h
    exact IRExpr.build_total hg ρ e k ha hc hp hx (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_succ_lt h))
  · rw [Nat.zero_add] at h1
    obtain ⟨p, h3, h4⟩ := hc.pick h2 (hf ρ now i h2)
    have h5 : ∀ r, k.end? = some r → i < r → ρ.reaches (1 <<< i) r = false := fun r hr => Places.splits_value (hx r hr) h1
    have last : ∀ {a b x n : Nat}, a + (b + x) + 1 < n → x < n := by omega
    rw [h1]; dsimp only; rw [h3]
    cases p with
    | small v ρ₁ =>
        dsimp only; intro h
        exact some1 (x := gs ρ₁ (e.usesIn k.items) e k) (t := fun _ => 0) (last h) (hg.at ρ₁ e k ha h4) fun _ _ => ⟨_, rfl⟩
    | val v uv ρ' ρ₁ =>
        obtain ⟨rfl, h6, h7⟩ := h4
        dsimp only; intro h
        exact some2 (x := gs ρ' (v.usesIn []) v .done) (y := gs ρ₁ (e.usesIn k.items) e k) (t := fun _ _ => 0) (last h)
          (hg.alone ρ' v (h6 h5)) (hg.at ρ₁ e k ha h7) fun _ _ _ => ⟨_, rfl⟩
    | fn v uv ρ' ρ₁ =>
        obtain ⟨rfl, h6, h7⟩ := h4
        dsimp only; intro h
        exact some2 (x := Places.shift.steps (X := .unit) ρ' + gs ρ'.shift (v.usesIn []) v .done) (y := gs ρ₁ (e.usesIn k.items) e k)
          (t := fun _ _ => 0) (last h)
          (fun h => hg.alone _ v (h6 h5).shift (by omega)) (hg.at ρ₁ e k ha h7) fun _ _ _ => ⟨_, rfl⟩

theorem IRExpr.node_total (hf : (e.usesIn k.items).Fair) (h : node.steps go gs ρ (e.usesIn k.items) e k < n₀) :
    ∃ x, e.node go ρ (e.usesIn k.items) k = some x := by
  have h0 : args k.items = 0 := by
    cases e with
    | lam b => rw [show k.items = [] from hp]; rfl
    | app f a => have h1 : f.takes = 0 := hp; have h2 : args k.items ≤ f.takes - 1 := ha; omega
    | letIn => exact hp.elim
    | _ => exact Nat.le_zero.mp ha
  have hs := k.stop_end h0
  have l3 : ∀ {a b c x n : Nat}, a + (b + (c + x)) + 1 < n → x < n := by omega
  have l4 : ∀ {a b c x y n : Nat}, a + (b + (c + (x + y))) + 1 < n → x < n := by omega
  have l5 : ∀ {a b x y n : Nat}, a + (b + (x + y)) + 1 < n → x < n := by omega
  have hi := k.stop_spec (H := 0)
  revert h
  unfold node node.steps
  generalize k.stop? = x at hs hi
  cases x with
  | none =>
      dsimp only at hs ⊢; intro h
      exact IRExpr.settle_total hg ρ e k ha hc hp hf (fun r hr => by rw [hs] at hr; cases hr)
        (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_succ_lt h))
  | some x =>
      obtain ⟨B, r, k', hC⟩ := x
      subst hC
      obtain ⟨h1, h2⟩ := hs
      have h3 : k'.items = k.items := hi.1
      have hm : ∀ {α β : Type} {f : α → β} {o : Option α}, (∃ x, o = some x) → ∃ x, optMap f o = some x := by
        rintro α β f o ⟨x, rfl⟩; exact ⟨_, rfl⟩
      dsimp only at h1 h2 ⊢
      rw [h2] at hc
      cases hr : ρ.reaches (e.usesIn k.items).used r.idx with
      | true =>
          simp only [↓reduceIte]
          cases hq : ρ.splits (e.usesIn k.items) r.idx with
          | true =>
              simp only [↓reduceIte]; intro h
              exact IRExpr.settle_total hg ρ e k ha (by rw [h2]; exact hc) hp hf
                (fun r' hr' => by rw [h2] at hr'; cases hr'; exact hq) (l3 h)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]; intro h
              refine hm ?_
              have h4 := Places.Clear.give r (.here : IRMem (B :: Δ) B) (hc.shift (X := B))
              have h5 := hg.at ((ρ.shift (X := B)).give r .here) e k' (by rw [h3]; exact ha) (by rw [h1, h3]; exact h4)
              rw [h3] at h5
              have h6 : goOn.steps go gs ρ (e.usesIn k.items) e r k' < n₀ := l4 h
              exact some1 (t := fun _ => 0) (Nat.lt_of_succ_lt h6) (fun h => h5 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h))
                fun x _ => by split <;> exact ⟨_, rfl⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; intro h
          have h5 := hg.at ρ e k' (by rw [h3]; exact ha) (by rw [h1, h3]; exact hc.reaches hr)
          rw [h3] at h5
          exact hm (h5 (l5 h))

end

/-- Where the walk takes fewer steps than its budget, it gives a program. -/
theorem IRExpr.place_total (n : Nat) : Total n (place n) (place.steps n) := by
  induction n with
  | zero => intro Γ Δ A C ρ e k ha hc h; cases h
  | succ n ih =>
      intro Γ Δ A C ρ e k ha hc h
      have node : e.Plain k.items → node.steps (place n) (place.steps n) ρ (e.usesIn k.items) e k < n →
          ∃ x, e.node (place n) ρ (e.usesIn k.items) k = some x :=
        fun hp h => IRExpr.node_total ih ρ e k ha hc hp (e.usesIn_fair _ hp) h
      have bind : ∀ {Γ' : List IRTy} {X A' C' : IRTy} (a : IRExpr Γ' X) (w : Skip Γ Γ') (b : IRExpr (X :: Γ) A') (k : Then Γ A' C'),
          args k.items ≤ b.takes →
          ρ.Clear k.end? (Uses.bind w.count (a.usesIn []) (b.usesIn (k.items.map (·.under 1)))).used →
          place.steps n (ρ.bind a (a.usesIn []) w) (b.usesIn (k.items.map (·.under 1))) b k.under < n →
          ∃ x, place n (ρ.bind a (a.usesIn []) w) (b.usesIn (k.items.map (·.under 1))) b k.under = some x := by
        intro Γ' X A' C' a w b k h1 h2 h3
        have hu := (k.under_spec (H := 0) (X := X)).1
        rw [Uses.used_bind] at h2
        have := ih (ρ.bind a (a.usesIn []) w) b k.under (by rw [hu, args_under]; exact h1)
          (by rw [k.end_under, hu]; exact h2.bind a w)
        rw [hu] at this; exact this h3
      have lt : ∀ {x y : Nat}, x + y + 1 < n + 1 → y < n := by omega
      cases e with
      | letIn a b => exact bind a .stay b k ha hc (lt h)
      | fst p => exact ih ρ p (.fst k) (Nat.le_trans ha (Nat.zero_le _)) hc (Nat.lt_of_succ_lt_succ h)
      | snd p => exact ih ρ p (.snd k) (Nat.le_trans ha (Nat.zero_le _)) hc (Nat.lt_of_succ_lt_succ h)
      | pair a b =>
          cases k with
          | fst k => exact ih ρ a k (Nat.le_trans ha (Nat.zero_le _)) hc (Nat.lt_of_succ_lt_succ h)
          | snd k => exact ih ρ b k (Nat.le_trans ha (Nat.zero_le _)) hc (Nat.lt_of_succ_lt_succ h)
          | done => exact node rfl (Nat.lt_of_succ_lt_succ h)
          | stop r => exact node rfl (Nat.lt_of_succ_lt_succ h)
      | lam b =>
          cases k with
          | arg a w k => exact bind a w b k (Nat.le_of_succ_le_succ ha) hc (lt h)
          | done => exact node rfl (Nat.lt_of_succ_lt_succ h)
          | stop r => exact node rfl (Nat.lt_of_succ_lt_succ h)
      | app f a =>
          by_cases h0 : f.takes = 0
          · have h : takes.steps f + (if f.takes = 0 then
              IRExpr.node.steps (place n) (place.steps n) ρ ((IRExpr.app f a).usesIn k.items) (.app f a) k else _) + 1 < n + 1 := h
            rw [ite_eq_left h0] at h
            show ∃ x, (if f.takes = 0 then _ else _) = some x
            rw [ite_eq_left h0]
            exact node h0 (lt h)
          · have hw : (IRExpr.app f a).usesIn k.items = f.usesIn (.arg (a.usesIn []) 0 :: k.items) := by
              show (if f.takes = 0 then _ else _) = _; rw [ite_eq_right h0]
            rw [hw] at hc h ⊢
            have h : takes.steps f + (if f.takes = 0 then _ else
              place.steps n ρ (f.usesIn (.arg (a.usesIn []) 0 :: k.items)) f (.arg a .stay k)) + 1 < n + 1 := h
            rw [ite_eq_right h0] at h
            show ∃ x, (if f.takes = 0 then _ else place n ρ (f.usesIn (.arg (a.usesIn []) 0 :: k.items)) f (.arg a .stay k)) = some x
            rw [ite_eq_right h0]
            exact ih ρ f (.arg a .stay k) (by have h1 : args k.items ≤ f.takes - 1 := ha; show args k.items + 1 ≤ _; omega) hc (lt h)
      | _ => exact node trivial (Nat.lt_of_succ_lt_succ h)

/-- The walk through a closed program always gives a program, so `optDemand` never leaves one as it was. -/
theorem IRExpr.placeAll_isSome {A : IRTy} (e : IRExpr [] A) : e.placeAll.isSome = true := by
  have h1 : 1 ≤ e.nodes := by cases e <;> exact Nat.le_add_left _ _
  have h2 := e.placeAll_steps_le (1100 * ((5 * e.nodes + 1) * e.nodes))
  have h3 : (e.height + 1) * e.nodes ≤ (5 * e.nodes + 1) * e.nodes := Nat.mul_le_mul_right _ (Nat.succ_le_succ e.height_le_nodes)
  have h4 : 1 ≤ (5 * e.nodes + 1) * e.nodes := Nat.mul_pos (Nat.succ_pos _) h1
  obtain ⟨x, hx⟩ := IRExpr.place_total _ (.id : Places [] []) e .done (Nat.zero_le _) trivial
    (show place.steps (1100 * ((5 * e.nodes + 1) * e.nodes)) (.id : Places [] []) (e.usesIn []) e .done <
      1100 * ((5 * e.nodes + 1) * e.nodes) by
        generalize place.steps _ _ _ e _ = m at h2 ⊢
        exact Nat.lt_of_le_of_lt h2 (by omega))
  show (e.place (1100 * ((5 * e.nodes + 1) * e.nodes)) .id (e.usesIn []) .done).isSome = true
  rw [show e.place _ .id (e.usesIn []) .done = _ from hx]; rfl

end Feijoa.Extract
