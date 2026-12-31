import Feijoa.Kernel.Eval.NoError
import Feijoa.Kernel.Eval.Shared.StepSound

/-!
# The shared evaluator agrees with `whnfTm`

Every answer of `Shared.whnfTm` is the answer of `Kernel.whnfTm` for enough fuel
(`Shared.whnfTm_ok`), and every answer of `Kernel.whnfTm` is the answer of `Shared.whnfTm` with the same
fuel (`Shared.whnfTm_of_ok`). The same holds for types (ADR-36).

The files before this one, in the order in which they build on each other:

* `Meaning.lean`: which term each part of the table stands for.
* `TableSound.lean`: when a table is right (`Table.Ok`), and that adding cells and values keeps it right.
* `ReadSound.lean`: reading back gives the term that a part stands for.
* `CollectSound.lean`: a collection keeps the table right and the cells that waiting steps need.
* `ForceSound.lean`, `CallSound.lean`, `ElimSound.lean`, `StepSound.lean`: arguments and definitions,
  calls, eliminators, and one whole step.
-/

namespace Feijoa.Kernel.Shared

open Feijoa.Syntax
open CheckOutcome (NoError)

variable [cmp : GlueCmp]

section
variable {d n : Nat} {S : Sig} {Φ : FaceCtx d} {Γ : Ctx d n} {f : Nat} {u : Bool} {t : Tm d n}

variable (S Φ Γ f u t) in
/-- `o` is what an evaluation of `t` with the fuel `f` may give. -/
structure Right (o : CheckOutcome (Tm d n)) : Prop where
  sound : ∀ r, o = .ok r → Evals S Φ Γ u t r
  complete : (∀ r, o ≠ .ok r) → NoAns S Φ Γ f u t
  noError : o.NoError

theorem Right.ev {o : CheckOutcome (Tm d n)} (h : Right S Φ Γ f u t o) :
    OutcomeEv o fun F => Kernel.whnfTm F u S Φ Γ t := by
  cases o with
  | ok r =>
      have ⟨F, hF⟩ := h.sound r rfl
      exact ⟨F, fun _ hle => whnfTm_mono_ok hle hF⟩
  | error e => exact absurd rfl (h.noError e)
  | outOfFuel s => exact .outOfFuel _ _

theorem Right.le {o : CheckOutcome (Tm d n)} (h : Right S Φ Γ f u t o) :
    OutcomeLe (Kernel.whnfTm f u S Φ Γ t) o := by
  cases hr : Kernel.whnfTm f u S Φ Γ t with
  | ok r =>
      cases o with
      | ok r' => exact congrArg _ (Evals.unique (h.sound r' rfl) ⟨f, hr⟩)
      | error e => exact absurd rfl (h.noError e)
      | outOfFuel s => exact absurd hr (h.complete (fun _ h => nomatch h) r)
  | error e => exact absurd hr (whnfTm_noError f u S Φ Γ t e)
  | outOfFuel s => trivial

theorem Right.of_ev {o : CheckOutcome (Tm d n)} (h₁ : OutcomeEv o fun F => Kernel.whnfTm F u S Φ Γ t)
    (h₂ : OutcomeLe (Kernel.whnfTm f u S Φ Γ t) o) :
    (∀ r, o = .ok r → Evals S Φ Γ u t r) ∧ ((∀ r, o ≠ .ok r) → NoAns S Φ Γ f u t) :=
  ⟨fun _ h => have ⟨F, hF⟩ := h₁; ⟨F, (hF F (Nat.le_refl F)).ok_eq h⟩, fun h r hr => h r (h₂.ok_eq hr)⟩

theorem empty_good (full : Bool) (want : Tree Unit) (τ : Nat → Tm d n) :
    Good S Φ Γ full (.empty want) τ :=
  ⟨⟨fun a _ _ _ _ h => (by cases a <;> cases h), fun _ _ h => nomatch h⟩, rfl⟩

theorem attempt_right {ev : Nat → Table d n → Res d n} (τ : Nat → Tm d n)
    (hev : ∀ tries want, Post S Φ Γ (tries == 0) (RootRefs (d := d) (n := n) []) (.empty want) τ (Evals S Φ Γ u t)
      (NoAns S Φ Γ f u t) (ev tries (.empty want))) :
    ∀ tries want, Right S Φ Γ f u t (attempt ev tries want) := by
  have fuel : ∀ s, NoAns S Φ Γ f u t → Right S Φ Γ f u t (.outOfFuel s) := fun s h =>
    { sound := fun _ h => (nomatch h), complete := fun _ => h, noError := NoError.outOfFuel s }
  intro tries
  induction tries with
  | zero =>
      intro want
      have x := hev 0 want
      unfold attempt
      split
      · rename_i v h e
        rw [e] at x
        obtain ⟨τ', g, _, _, hl, he⟩ := x
        have r := g.ok.val hl
        have hm := r.full rfl g.none
        dsimp only
        rw [hm]
        exact ⟨fun _ h => by cases h; exact (r.right hm).2 ▸ he, fun h => absurd rfl (h _), NoError.ok _⟩
      · rename_i e; rw [e] at x; cases x
      · rename_i e; rw [e] at x; exact fuel _ x
  | succ tries ih =>
      intro want
      have x := hev 1 want
      unfold attempt
      split
      · rename_i v h e
        rw [e] at x
        obtain ⟨τ', g, _, _, hl, he⟩ := x
        have r := g.ok.val hl
        dsimp only
        split
        · rename_i hm
          have hm := List.isEmpty_iff.mp hm
          exact ⟨fun _ h => by cases h; exact (r.right hm).2 ▸ he, fun h => absurd rfl (h _), NoError.ok _⟩
        · exact ih _
      · exact ih _
      · rename_i e; rw [e] at x; exact fuel _ x

end

omit cmp in
theorem _root_.Feijoa.Kernel.OutcomeEv.pred {α : Type} {o : CheckOutcome α} {g : Nat → CheckOutcome α}
    (h : OutcomeEv o fun F => g (F + 1)) : OutcomeEv o g :=
  have ⟨F, h⟩ := h
  ⟨F + 1, fun F' hF => by
    obtain ⟨F', rfl⟩ := Nat.exists_eq_add_of_le hF
    have := h (F + F') (Nat.le_add_right _ _)
    rw [show F + 1 + F' = F + F' + 1 from Nat.succ_add F F']
    exact this⟩

/-- The evaluation of a term inside another one, as `evalTy` and `eval` call it. -/
theorem nested_right {f : Nat} (hev : ∀ {d n : Nat} (cx : Cx d n),
      EvOk cx.S cx.Φ cx.Γ (cx.tries == 0) f fun u s rs h => eval f cx u s rs h)
    (tries : Nat) (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    Right S Φ Γ f u t (if isNormal t then .ok t
      else attempt (fun tries h => eval f ⟨tries, S, Φ, Γ⟩ u (.clo (.of (k := 0) t .nil)) [] h) tries .leaf) := by
  split
  · rename_i h
    exact ⟨fun _ e => by cases e; exact ⟨1, whnfTm_isNormal h 0 u⟩, fun h => absurd rfl (h _), NoError.ok _⟩
  · refine attempt_right (fun _ => t) (fun tries want => ?_) _ _
    have := hev ⟨tries, S, Φ, Γ⟩ u (.clo (.of (k := 0) t .nil)) [] (.empty want) (fun _ => t)
      (empty_good _ _ _) (fun x _ h => Nat.not_lt_zero _ h)
      (fun _ h => h.elim) (fun _ ⟨_, h, _⟩ => nomatch h)
    rw [show (Code.clo (.of (k := 0) t .nil)).den (fun _ => t) = t from den_nil _ t] at this
    exact this

/-- Both evaluators agree, with the fuel `f` on the side of the shared one. -/
structure Agree (f : Nat) : Prop where
  ty : ∀ (tries : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
    OutcomeEv (evalTy tries f S Φ Γ A) (fun F => Kernel.whnfTy F S Φ Γ A) ∧
      OutcomeLe (Kernel.whnfTy f S Φ Γ A) (evalTy tries f S Φ Γ A)
  tm : ∀ {d n : Nat} (cx : Cx d n),
    EvOk cx.S cx.Φ cx.Γ (cx.tries == 0) f fun u s rs h => eval f cx u s rs h

theorem agree : ∀ f, Agree f
  | 0 => by
    refine ⟨fun tries S _ _ Φ Γ A => ?_, fun cx u s rs h τ _ _ _ _ => ?_⟩
    · rw [evalTy, Kernel.whnfTy]; exact ⟨.outOfFuel _ _, trivial⟩
    · dsimp only; rw [eval]; exact fun r h => nomatch h
  | f + 1 => by
    have ih := agree f
    refine ⟨fun tries S _ _ Φ Γ A => ?_, fun cx u s rs h τ g hs hsl hl => ?_⟩
    · rw [evalTy]
      constructor
      · apply OutcomeEv.pred
        simp only [Kernel.whnfTy]
        exact stepTy_ev (fun Φ Γ A => (ih.ty tries S Φ Γ A).1)
          (fun u _ _ Φ Γ t => (nested_right ih.tm tries u S Φ Γ t).ev) Φ Γ A
      · rw [Kernel.whnfTy]
        exact (stepTy_ev (fun Φ Γ A => (ih.ty tries S Φ Γ A).2.ev)
          (fun u _ _ Φ Γ t => (nested_right ih.tm tries u S Φ Γ t).le.ev) Φ Γ A).le
    · dsimp only
      rw [eval]
      have tidy : (h.tidy (cx.tries == 0) s rs).Ok cx.S cx.Φ cx.Γ (cx.tries == 0) τ ∧
          Keep (RootRefs (.code s :: rs)) h τ (h.tidy (cx.tries == 0) s rs) τ ∧
          (h.tidy (cx.tries == 0) s rs).missing = h.missing := by
        unfold Table.tidy
        split
        · exact g.ok.collect _ fun a ha => (rootRefs_cons.mp ha).elim (hsl a) (hl a)
        · exact ⟨g.ok, .refl, rfl⟩
      have ⟨ok, k, hm⟩ := tidy
      refine Post.before (k.weaken fun a ha => rootRefs_cons.mpr (.inr ha)) ?_
      refine step_post (ih.tm cx) u (fun t => ?_) (fun t x => ?_) s rs _ τ ⟨ok, hm.trans g.none⟩ hs
        (fun a ha => (k a (rootRefs_cons.mpr (.inl ha)) (hsl a ha)).1)
        (fun a ha => (k a (rootRefs_cons.mpr (.inr ha)) (hl a ha)).1)
      · apply Right.of_ev
        · apply OutcomeEv.pred
          simp only [Kernel.whnfTm]
          exact stepTm_ev ⟨f, fun _ h => h⟩ (fun Φ Γ A => (ih.ty cx.tries cx.S Φ Γ A).1)
            (fun u _ _ Φ Γ t => (nested_right ih.tm cx.tries u cx.S Φ Γ t).ev) u cx.S cx.Φ cx.Γ t
        · rw [Kernel.whnfTm]
          exact (stepTm_ev (f₂ := fun _ => f) ⟨0, fun _ _ => Nat.le_refl f⟩
            (fun Φ Γ A => (ih.ty cx.tries cx.S Φ Γ A).2.ev)
            (fun u _ _ Φ Γ t => (nested_right ih.tm cx.tries u cx.S Φ Γ t).le.ev) u cx.S cx.Φ cx.Γ t).le
      · constructor
        · intro r hr
          have ⟨F, hF⟩ := elimTm_ev (fun Φ Γ A => (ih.ty cx.tries cx.S Φ Γ A).1)
            (fun u _ _ Φ Γ t => (nested_right ih.tm cx.tries u cx.S Φ Γ t).ev) u cx.S cx.Φ cx.Γ t x
          exact ⟨F, (hF F (Nat.le_refl F)).ok_eq hr⟩
        · intro hno r hr
          exact hno r ((elimTm_ev (fun Φ Γ A => (ih.ty cx.tries cx.S Φ Γ A).2.ev)
            (fun u _ _ Φ Γ t => (nested_right ih.tm cx.tries u cx.S Φ Γ t).le.ev) u cx.S cx.Φ cx.Γ t x).le.ok_eq hr)

section
variable {d n : Nat} {S : Sig} {Φ : FaceCtx d} {Γ : Ctx d n} {f : Nat} {u : Bool}

theorem whnfTm_right (t : Tm d n) : Right S Φ Γ f u t (Shared.whnfTm f u S Φ Γ t) :=
  nested_right (agree f).tm 3 u S Φ Γ t

/-- Every answer is an answer of `Kernel.whnfTm`. -/
theorem whnfTm_ok {t r : Tm d n} (h : Shared.whnfTm f u S Φ Γ t = .ok r) :
    ∃ F, Kernel.whnfTm F u S Φ Γ t = .ok r := (whnfTm_right t).sound r h

/-- Every answer of `Kernel.whnfTm` is found, with the same fuel. -/
theorem whnfTm_of_ok {t r : Tm d n} (h : Kernel.whnfTm f u S Φ Γ t = .ok r) :
    Shared.whnfTm f u S Φ Γ t = .ok r := (whnfTm_right t).le.ok_eq h

/-- Every answer is an answer of `Kernel.whnfTy`. -/
theorem whnfTy_ok {A B : Ty d n} (h : Shared.whnfTy f S Φ Γ A = .ok B) :
    ∃ F, Kernel.whnfTy F S Φ Γ A = .ok B :=
  have ⟨F, hF⟩ := ((agree f).ty 3 S Φ Γ A).1
  ⟨F, (hF F (Nat.le_refl F)).ok_eq h⟩

/-- Every answer of `Kernel.whnfTy` is found, with the same fuel. -/
theorem whnfTy_of_ok {A B : Ty d n} (h : Kernel.whnfTy f S Φ Γ A = .ok B) :
    Shared.whnfTy f S Φ Γ A = .ok B := ((agree f).ty 3 S Φ Γ A).2.ok_eq h

end

end Feijoa.Kernel.Shared
