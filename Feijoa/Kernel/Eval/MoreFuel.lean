import Feijoa.Kernel.Eval.LitWay

/-!
# Two runs, the second with more fuel (`Feijoa.Kernel.Eval.MoreFuel`)

Conversion and the checker decide the same with more fuel, with closed forms for numbers, and with the
evaluator that shares. They also decide the same with the evaluator that does not share, but only with
enough fuel, and how much depends on the terms. `MoreFuel` covers both, so that `Conv/Mono.lean` and
`Complete.lean` go through each function once.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

variable {c₁ c₂ : GlueCmp} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}

/-! ## 1. The literal evaluator with the other evaluator of terms -/

/-- `c₁` and `c₂` differ at most in the evaluator of terms. -/
structure GlueCmp.SameButHead (c₁ c₂ : GlueCmp) : Prop where
  glue : c₁.glue = c₂.glue
  lit : c₁.lit = c₂.lit

/-- What the evaluator of literals `ev₁` decides, `ev₂` decides in the same way with enough fuel. -/
private def LitEv (ev₁ : Nat → Tm d n → LitResult) (ev₂ : Nat → Nat → Tm d n → LitResult) : Prop :=
  ∀ b t, OutcomeEv (ev₁ b t) fun F => ev₂ F b t

private theorem litIter_succ (ev : Nat → Tm d n → LitResult) (s : Tm d (n + 2)) (k i r b : Nat) :
    litIter ev s (k + 1) i r (b + 1) = (ev b (s.tsubst2Fast (.natLit i) (.natLit r))).bind fun
      | none => .ok none
      | some p => litIter ev s k (i + 1) p.1 p.2 := by
  rw [litIter]
  cases ev b (s.tsubst2Fast (.natLit i) (.natLit r)) with
  | ok o => cases o <;> rfl
  | _ => rfl

section
variable {ev₁ : Nat → Tm d n → LitResult} {ev₂ : Nat → Nat → Tm d n → LitResult} (hev : LitEv ev₁ ev₂)
include hev

private theorem litIter_ev (s : Tm d (n + 2)) :
    ∀ k i r b, OutcomeEv (litIter ev₁ s k i r b) fun F => litIter (ev₂ F) s k i r b
  | 0, _, _, _ => .refl _
  | _ + 1, _, _, 0 => .outOfFuel _ _
  | k + 1, i, r, b + 1 => by
      have h := (hev b (s.tsubst2Fast (.natLit i) (.natLit r))).bind (f₁ := fun
        | none => .ok none
        | some p => litIter ev₁ s k (i + 1) p.1 p.2) (f₂ := fun F => fun
        | none => .ok none
        | some p => litIter (ev₂ F) s k (i + 1) p.1 p.2) fun
        | none => .refl _
        | some p => litIter_ev s k (i + 1) p.1 p.2
      simp only [litIter_succ]
      exact h

private theorem litRec_ev (hl : c₁.lit = c₂.lit) (z : Tm d n) (s : Tm d (n + 2)) (cnt b : Nat) :
    OutcomeEv (litRec (cmp := c₁) S ev₁ z s cnt b) fun F => litRec (cmp := c₂) S (ev₂ F) z s cnt b := by
  unfold litRec
  rw [hl]
  refine .ite ((hev _ _).map _) ?_
  split
  · exact hev _ _
  · refine .ite (hev _ _) ?_
    have hiter (k : Nat) : OutcomeEv (litRecIter ev₁ z s k b) fun F => litRecIter (ev₂ F) z s k b := (hev _ _).bind fun
      | none => .refl _
      | some _ => litIter_ev hev s _ _ _ _
    split
    · exact hiter _
    · exact hiter _
    · exact (hev _ _).bind fun
        | none => .refl _
        | some _ => (hev _ _).bind fun
            | none => .refl _
            | some _ => .refl _

private theorem litStep_ev (hc : GlueCmp.SameButHead c₁ c₂) (f : Nat) :
    LitEv (litStep (cmp := c₁) f S Φ Γ ev₁) fun F => litStep (cmp := c₂) F S Φ Γ (ev₂ F) := by
  intro b t
  have : GlueCmp.SameGlue c₁ c₂ := ⟨hc.glue⟩
  have key : OutcomeEv
      (match litCall? (cmp := c₁) S (peelSucc 0 t).2 with
        | some v => .ok (some (v, b))
        | none => litHead (cmp := c₁) f S Φ Γ ev₁ b (peelSucc 0 t).2)
      fun F => match litCall? (cmp := c₂) S (peelSucc 0 t).2 with
        | some v => .ok (some (v, b))
        | none => litHead (cmp := c₂) F S Φ Γ (ev₂ F) b (peelSucc 0 t).2 := by
    rw [litCall?_way hc.lit]
    split
    · exact .refl _
    · unfold litHead
      split
      · exact .refl _
      · exact .refl _
      · exact (hev _ _).bind fun
          | none => .refl _
          | some _ => litRec_ev hev hc.lit _ _ _ _
      · split
        · exact .ite (hev _ _) (.refl _)
        · exact .refl _
      · exact hev _ _
      · refine (headTm_ev f true S Φ Γ _).bind fun _ => ?_
        split
        · exact hev _ _
        · exact .refl _
      · refine (headTm_ev f true S Φ Γ _).bind fun _ => ?_
        split
        · exact .refl _
        · exact .refl _
        · exact (hev _ _).map _
        · exact .refl _
  unfold litStep
  exact .ite key (key.map _)

end

private theorem litAll_ev (hc : GlueCmp.SameButHead c₁ c₂) :
    ∀ f, LitEv (litAll (cmp := c₁) S Φ Γ f) fun F => litAll (cmp := c₂) S Φ Γ F
  | 0 => fun _ _ => .outOfFuel _ _
  | f + 1 => fun b t => .pred (litStep_ev (litAll_ev hc f) hc f b t)

/-- `evalNatLit` decides the same with the other evaluator of terms and enough fuel. -/
theorem evalNatLit_ev (hc : GlueCmp.SameButHead c₁ c₂) (f : Nat) (t : Tm d n) :
    OutcomeEv (evalNatLit (cmp := c₁) f S Φ Γ t) fun F => evalNatLit (cmp := c₂) F S Φ Γ t := by
  have ⟨F, h⟩ := litAll_ev (S := S) (Φ := Φ) (Γ := Γ) hc f (litBudget f) t
  refine ⟨F + f, fun F' hF => ?_⟩
  have h := h F' (Nat.le_trans (Nat.le_add_right F f) hF)
  have hb := litAll_mono (cmp := c₂) S Φ Γ (Nat.le_refl F') t
    (Nat.mul_le_mul_right 1024 (Nat.le_trans (Nat.le_add_left f F) hF))
  unfold evalNatLit
  unfold litBudget at h ⊢
  dsimp only at h ⊢
  cases e : litAll (cmp := c₁) S Φ Γ f (f * 1024) t with
  | outOfFuel _ => trivial
  | error _ => rw [h.error_eq e] at hb; rw [hb]; exact .refl _
  | ok o =>
      rw [h.ok_eq e] at hb
      cases o with
      | none => rw [hb]; exact .refl _
      | some p => have ⟨_, _, hb⟩ := hb; rw [hb]; exact .refl _

/-! ## 2. More fuel -/

/-- Runs with `c₂` and the fuel `f₂ F`, for large `F`, decide what a run with `c₁` and the fuel `f₁`
    decides: `c₂` accepts at least what `c₁` accepts and has as much fuel, or they differ at most in the
    evaluator and there is as much fuel as one likes. -/
def MoreFuel (c₁ c₂ : GlueCmp) (f₁ : Nat) (f₂ : Nat → Nat) : Prop :=
  (GlueCmp.Le c₁ c₂ ∧ ∃ F, ∀ F', F ≤ F' → f₁ ≤ f₂ F') ∨
  (GlueCmp.SameButHead c₁ c₂ ∧ ∀ k, ∃ F, ∀ F', F ≤ F' → k ≤ f₂ F')

namespace MoreFuel
variable {f₁ : Nat} {f₂ : Nat → Nat}

theorem of_le [hc : GlueCmp.Le c₁ c₂] {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) : MoreFuel c₁ c₂ f₁ fun _ => f₂ :=
  .inl ⟨hc, 0, fun _ _ => hle⟩

theorem of_same (hc : GlueCmp.SameButHead c₁ c₂) (f₁ : Nat) : MoreFuel c₁ c₂ f₁ id :=
  .inr ⟨hc, fun k => ⟨k, fun _ h => h⟩⟩

theorem glue (h : MoreFuel c₁ c₂ f₁ f₂) : c₁.glue = c₂.glue := h.elim (·.1.glue) (·.1.glue)

theorem le (h : MoreFuel c₁ c₂ f₁ f₂) : ∃ F, ∀ F', F ≤ F' → f₁ ≤ f₂ F' := h.elim (·.2) (·.2 f₁)

/-- The second run has a level of fuel to spend if the first one has. -/
theorem exists_succ (h : MoreFuel c₁ c₂ (f₁ + 1) f₂) :
    MoreFuel c₁ c₂ f₁ (fun F => f₂ F - 1) ∧ ∃ F, ∀ F', F ≤ F' → f₂ F' = f₂ F' - 1 + 1 := by
  refine ⟨?_, ?_⟩
  · rcases h with ⟨hc, F, h⟩ | ⟨hc, h⟩
    · exact .inl ⟨hc, F, fun F' hF => Nat.le_sub_one_of_lt (h F' hF)⟩
    · refine .inr ⟨hc, fun k => ?_⟩
      have ⟨F, h⟩ := h (k + 1)
      exact ⟨F, fun F' hF => Nat.le_sub_one_of_lt (h F' hF)⟩
  · have ⟨F, h⟩ := h.le
    exact ⟨F, fun F' hF => (Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le f₁)) (h F' hF))).symm⟩

/-- `exists_succ`, to spend that level. -/
theorem succ {α : Type} (h : MoreFuel c₁ c₂ (f₁ + 1) f₂) {o : CheckOutcome α} {g : Nat → Nat → CheckOutcome α}
    (hg : OutcomeEv o fun F => g F (f₂ F - 1 + 1)) : OutcomeEv o fun F => g F (f₂ F) := by
  have ⟨F₀, e⟩ := h.exists_succ.2
  have ⟨F, hg⟩ := hg
  refine ⟨F₀ + F, fun F' hF => ?_⟩
  have := hg F' (Nat.le_trans (Nat.le_add_left F F₀) hF)
  dsimp only at this ⊢
  rwa [← e F' (Nat.le_trans (Nat.le_add_right F₀ F) hF)] at this

theorem succ' (h : MoreFuel c₁ c₂ (f₁ + 1) f₂) : MoreFuel c₁ c₂ (f₁ + 1) fun F => f₂ F - 1 + 1 := by
  rcases h with ⟨hc, F, h⟩ | ⟨hc, h⟩
  · exact .inl ⟨hc, F, fun F' hF => Nat.le_trans (h F' hF) (Nat.le_add_of_sub_le (Nat.le_refl _))⟩
  · refine .inr ⟨hc, fun k => ?_⟩
    have ⟨F, h⟩ := h k
    exact ⟨F, fun F' hF => Nat.le_trans (h F' hF) (Nat.le_add_of_sub_le (Nat.le_refl _))⟩

theorem headTm (h : MoreFuel c₁ c₂ f₁ f₂) (u : Bool) (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeEv (headTm (cmp := c₁) f₁ u S Φ Γ t) fun F => headTm (cmp := c₂) (f₂ F) u S Φ Γ t := by
  rcases h with ⟨hc, F, h⟩ | ⟨hc, h⟩
  · exact ⟨F, fun F' hF => headTm_le (h F' hF) u S Φ Γ t⟩
  · have : GlueCmp.SameGlue c₁ c₂ := ⟨hc.glue⟩
    have ⟨k, hk⟩ := headTm_ev (c₁ := c₁) (c₂ := c₂) f₁ u S Φ Γ t
    have ⟨F, h⟩ := h k
    exact ⟨F, fun F' hF => hk _ (h F' hF)⟩

theorem headTy (h : MoreFuel c₁ c₂ f₁ f₂) (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    OutcomeEv (headTy (cmp := c₁) f₁ S Φ Γ A) fun F => headTy (cmp := c₂) (f₂ F) S Φ Γ A := by
  rcases h with ⟨hc, F, h⟩ | ⟨hc, h⟩
  · exact ⟨F, fun F' hF => headTy_le (h F' hF) S Φ Γ A⟩
  · have : GlueCmp.SameGlue c₁ c₂ := ⟨hc.glue⟩
    have ⟨k, hk⟩ := headTy_ev (c₁ := c₁) (c₂ := c₂) f₁ S Φ Γ A
    have ⟨F, h⟩ := h k
    exact ⟨F, fun F' hF => hk _ (h F' hF)⟩

theorem evalNatLit (h : MoreFuel c₁ c₂ f₁ f₂) (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeEv (evalNatLit (cmp := c₁) f₁ S Φ Γ t) fun F => evalNatLit (cmp := c₂) (f₂ F) S Φ Γ t := by
  rcases h with ⟨hc, F, h⟩ | ⟨hc, h⟩
  · exact ⟨F, fun F' hF => evalNatLit_le (h F' hF) S Φ Γ t⟩
  · have ⟨k, hk⟩ := evalNatLit_ev (S := S) (Φ := Φ) (Γ := Γ) hc f₁ t
    have ⟨F, h⟩ := h k
    exact ⟨F, fun F' hF => hk _ (h F' hF)⟩

end MoreFuel

end Feijoa.Kernel
