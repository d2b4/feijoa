import Feijoa.Kernel.Eval.Mono
import Feijoa.Kernel.Eval.Shared.Eval

/-!
# More fuel changes no answer of the shared evaluator

`Shared.whnfTm_mono` and `Shared.whnfTy_mono`: an answer stays the same with more fuel (ADR-36). That
does not follow from `EvalSound.lean`: there, an answer of this evaluator is an answer of
`Kernel.whnfTm` with some larger fuel, so it need not be found again before that fuel is reached. The
proof compares two runs step by step. Until one of them runs out of fuel, both have the same table.
-/

namespace Feijoa.Kernel.Shared

open Feijoa.Syntax

section
variable {d n : Nat}

/-- `r₂` is `r₁`, unless `r₁` ran out of fuel. -/
def ResLe (r₁ r₂ : Res d n) : Prop := (∃ s, r₁ = .outOfFuel s) ∨ r₁ = r₂

theorem ResLe.refl (r : Res d n) : ResLe r r := .inr rfl

theorem ResLe.bind {r₁ r₂ : Res d n} {f₁ f₂ : Val d n → Table d n → Res d n} (hr : ResLe r₁ r₂)
    (hf : ∀ v h, ResLe (f₁ v h) (f₂ v h)) : ResLe (r₁.bind f₁) (r₂.bind f₂) := by
  rcases hr with ⟨s, rfl⟩ | rfl
  · exact .inl ⟨s, rfl⟩
  · cases r₁ with
    | ok v h => exact hf v h
    | retry l => exact .refl _
    | outOfFuel s => exact .refl _

theorem rule_le (h : Table d n) {r₁ r₂ : Unit → CheckOutcome (Tm d n)} (hr : OutcomeLe (r₁ ()) (r₂ ())) :
    ResLe (rule h r₁) (rule h r₂) := by
  unfold rule
  split
  · cases e : r₁ () with
    | ok t => rw [hr.ok_eq e]; exact .refl _
    | error t => rw [hr.error_eq e]; exact .refl _
    | outOfFuel s => exact .inl ⟨s, rfl⟩
  · exact .refl _

theorem attempt_le {ev₁ ev₂ : Nat → Table d n → Res d n} (hev : ∀ k h, ResLe (ev₁ k h) (ev₂ k h)) :
    ∀ tries want, OutcomeLe (attempt ev₁ tries want) (attempt ev₂ tries want)
  | 0, want => by
      unfold attempt
      rcases hev 0 (.empty want) with ⟨s, h⟩ | h <;> rw [h]
      · trivial
      · exact .refl _
  | tries + 1, want => by
      have ih := attempt_le hev tries
      unfold attempt
      rcases hev 1 (.empty want) with ⟨s, h⟩ | h <;> rw [h]
      · trivial
      · split
        · dsimp only; exact .ite (.refl _) (ih _)
        · exact ih _
        · trivial

variable {ev₁ ev₂ : Ev d n} (hev : ∀ u s rs h, ResLe (ev₁ u s rs h) (ev₂ u s rs h)) (S : Sig)
include hev

theorem unfold_le (c : DeclId) (ls : List Lvl) (rs : List (Root d n)) (h : Table d n) :
    ResLe (unfold ev₁ S c ls rs h) (unfold ev₂ S c ls rs h) := by
  unfold unfold
  repeat' split
  all_goals first | exact .refl _ | exact (hev _ _ _ _).bind fun _ _ => .refl _

theorem finish_le (u : Bool) (v : Val d n) (rs : List (Root d n)) (h : Table d n) :
    ResLe (finish ev₁ S u v rs h) (finish ev₂ S u v rs h) := by
  unfold finish
  split
  · exact unfold_le hev S _ _ _ _
  · exact .refl _

theorem force_le (u : Bool) (x : Arg d n) (rs : List (Root d n)) (h : Table d n) :
    ResLe (force ev₁ S u x rs h) (force ev₂ S u x rs h) := by
  unfold force
  repeat' split
  all_goals first
    | exact .refl _
    | exact finish_le hev S _ _ _ _
    | exact (hev _ _ _ _).bind fun _ _ => finish_le hev S _ _ _ _

theorem run_le (u : Bool) {k : Nat} (t : Tm d (n + k)) (ρ : Env d n k) (rs : List (Root d n))
    (h : Table d n) : ResLe (run ev₁ S u t ρ rs h) (run ev₂ S u t ρ rs h) := by
  unfold run
  repeat' split
  all_goals first | exact .refl _ | exact force_le hev S _ _ _ _ | exact hev _ _ _ _

theorem apply_le (u : Bool) (v : Val d n) (xs : List (Arg d n)) (rs : List (Root d n)) (h : Table d n) :
    ResLe (apply ev₁ S u v xs rs h) (apply ev₂ S u v xs rs h) := by
  unfold apply
  dsimp only
  repeat' split
  all_goals first | exact .refl _ | exact run_le hev S _ _ _ _ _ | exact hev _ _ _ _

theorem spine_le : ∀ (f : Nat) (u : Bool) (c : Clo d n) (xs : List (Arg d n)) (rs : List (Root d n))
    (h : Table d n), ResLe (spine ev₁ S f u c xs rs h) (spine ev₂ S f u c xs rs h) := by
  intro f
  induction f with
  | zero =>
      intro u c xs rs h
      unfold spine
      exact (run_le hev S _ _ _ _ _).bind fun _ _ => apply_le hev S _ _ _ _ _
  | succ f ih =>
      intro u c xs rs h
      unfold spine
      dsimp only
      split
      · exact ((ih _ _ _ _ _).bind fun _ _ => finish_le hev S _ _ _ _).bind
          fun _ _ => apply_le hev S _ _ _ _ _
      · exact (run_le hev S _ _ _ _ _).bind fun _ _ => apply_le hev S _ _ _ _ _

theorem elim_le {slow₁ slow₂ : Tm d n → Tm d n → CheckOutcome (Tm d n)}
    (hs : ∀ t x, OutcomeLe (slow₁ t x) (slow₂ t x)) (u : Bool) (c : Clo d n) (v : Val d n)
    (rs : List (Root d n)) (h : Table d n) :
    ResLe (elim ev₁ S slow₁ u c v rs h) (elim ev₂ S slow₂ u c v rs h) := by
  unfold elim
  dsimp only
  repeat' split
  all_goals first
    | exact rule_le _ (hs _ _)
    | exact run_le hev S _ _ _ _ _
    | exact force_le hev S _ _ _ _

theorem step_le {slow₁ slow₂ : Tm d n → CheckOutcome (Tm d n)} (hs : ∀ t, OutcomeLe (slow₁ t) (slow₂ t))
    {slowE₁ slowE₂ : Tm d n → Tm d n → CheckOutcome (Tm d n)}
    (hsE : ∀ t x, OutcomeLe (slowE₁ t x) (slowE₂ t x)) (u : Bool) (s : Code d n) (rs : List (Root d n))
    (h : Table d n) : ResLe (step ev₁ S slow₁ slowE₁ u s rs h) (step ev₂ S slow₂ slowE₂ u s rs h) := by
  unfold step
  dsimp only
  repeat' split
  all_goals first
    | exact .refl _
    | exact rule_le _ (hs _)
    | exact spine_le hev S _ _ _ _ _ _
    | exact run_le hev S _ _ _ _ _
    | exact finish_le hev S _ _ _ _
    | exact (force_le hev S _ _ _ _).bind fun _ _ => elim_le hev S hsE _ _ _ _ _
    | exact (run_le hev S _ _ _ _ _).bind fun _ _ => elim_le hev S hsE _ _ _ _ _

end

section
variable {c₁ c₂ : GlueCmp}

/-- The evaluators with fuel `f'` decide what they decide with fuel `f`, in the same way. -/
structure Mono (c₁ c₂ : GlueCmp) (f f' : Nat) : Prop where
  ty : ∀ (tries : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
    OutcomeLe (evalTy (cmp := c₁) tries f S Φ Γ A) (evalTy (cmp := c₂) tries f' S Φ Γ A)
  tm : ∀ {d n : Nat} (cx : Cx d n) (u : Bool) (s : Code d n) (rs : List (Root d n)) (h : Table d n),
    ResLe (eval (cmp := c₁) f cx u s rs h) (eval (cmp := c₂) f' cx u s rs h)

theorem nested_le {f f' : Nat} (hf : Mono c₁ c₂ f f') (tries : Nat) (u : Bool) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (if isNormal t then .ok t
        else attempt (fun tries h => eval (cmp := c₁) f ⟨tries, S, Φ, Γ⟩ u (.clo (.of (k := 0) t .nil)) [] h)
          tries .leaf)
      (if isNormal t then .ok t
        else attempt (fun tries h => eval (cmp := c₂) f' ⟨tries, S, Φ, Γ⟩ u (.clo (.of (k := 0) t .nil)) [] h)
          tries .leaf) :=
  .ite (.refl _) (attempt_le (fun _ h => hf.tm _ u _ _ h) _ _)

theorem mono [GlueCmp.SameGlue c₁ c₂] : ∀ {f f' : Nat}, f ≤ f' → Mono c₁ c₂ f f'
  | 0, _, _ => ⟨fun _ _ _ _ _ _ _ => by rw [evalTy.eq_1 (cmp := c₁)]; trivial,
      fun _ _ _ _ _ => by rw [eval.eq_1 (cmp := c₁)]; exact .inl ⟨_, rfl⟩⟩
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | f + 1, f' + 1, hf => by
    have hf := Nat.le_of_succ_le_succ hf
    have ih : Mono c₁ c₂ f f' := mono hf
    refine ⟨fun tries S _ _ Φ Γ A => ?_, fun cx u s rs h => ?_⟩
    · rw [evalTy.eq_2 (cmp := c₁), evalTy.eq_2 (cmp := c₂)]
      exact (stepTy_ev (fun Φ Γ A => (ih.ty tries S Φ Γ A).ev)
        (fun u _ _ Φ Γ t => (nested_le ih tries u S Φ Γ t).ev) Φ Γ A).le
    · rw [eval.eq_2 (cmp := c₁), eval.eq_2 (cmp := c₂)]
      refine step_le (fun _ _ _ _ => ih.tm cx _ _ _ _) cx.S (fun t => ?_) (fun t x => ?_) u s rs _
      · exact (stepTm_ev (c₁ := c₁) (c₂ := c₂) (f₂ := fun _ => f') ⟨0, fun _ _ => hf⟩
          (fun Φ Γ A => (ih.ty cx.tries cx.S Φ Γ A).ev)
          (fun u _ _ Φ Γ t => (nested_le ih cx.tries u cx.S Φ Γ t).ev) u cx.S cx.Φ cx.Γ t).le
      · exact (elimTm_ev (fun Φ Γ A => (ih.ty cx.tries cx.S Φ Γ A).ev)
          (fun u _ _ Φ Γ t => (nested_le ih cx.tries u cx.S Φ Γ t).ev) u cx.S cx.Φ cx.Γ t x).le

end

section
variable {d n : Nat} {S : Sig} {Φ : FaceCtx d} {Γ : Ctx d n} {f f' : Nat} {u : Bool}

/-- As `whnfTm_mono`, for two ways of evaluating that compare annotations alike. -/
theorem whnfTm_le {c₁ c₂ : GlueCmp} [GlueCmp.SameGlue c₁ c₂] (hf : f ≤ f') (t : Tm d n) :
    OutcomeLe (Shared.whnfTm (cmp := c₁) f u S Φ Γ t) (Shared.whnfTm (cmp := c₂) f' u S Φ Γ t) :=
  nested_le (mono hf) 3 u S Φ Γ t

theorem whnfTy_le {c₁ c₂ : GlueCmp} [GlueCmp.SameGlue c₁ c₂] (hf : f ≤ f') (A : Ty d n) :
    OutcomeLe (Shared.whnfTy (cmp := c₁) f S Φ Γ A) (Shared.whnfTy (cmp := c₂) f' S Φ Γ A) :=
  (mono hf).ty 3 S Φ Γ A

end

section
variable [cmp : GlueCmp] {d n : Nat} {S : Sig} {Φ : FaceCtx d} {Γ : Ctx d n} {f f' : Nat} {u : Bool}

/-- More fuel changes no answer. -/
theorem whnfTm_mono (hf : f ≤ f') (t : Tm d n) :
    OutcomeLe (Shared.whnfTm f u S Φ Γ t) (Shared.whnfTm f' u S Φ Γ t) := whnfTm_le hf t

/-- More fuel changes no answer. -/
theorem whnfTy_mono (hf : f ≤ f') (A : Ty d n) :
    OutcomeLe (Shared.whnfTy f S Φ Γ A) (Shared.whnfTy f' S Φ Γ A) := whnfTy_le hf A

end

end Feijoa.Kernel.Shared
