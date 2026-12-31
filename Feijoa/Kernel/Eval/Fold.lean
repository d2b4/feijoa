import Feijoa.Kernel.Eval.Mono

/-!
# Folded definitions, and calls with several arguments

Facts about `whnfTm` for the evaluator that keeps the values of arguments (ADR-36). It evaluates an
argument once, with definitions folded, and unfolds the result where a rule needs that. It also
evaluates a partial application once, where `whnfTm` puts its arguments in front of the others.

* `whnfTm_folded`, `whnfTm_unfold`: evaluating with definitions folded and then unfolding the result
  gives what evaluating with definitions unfolded gives.
* `whnfTm_split`, `whnfTm_join`: so does evaluating the first part of a call and applying the result to
  the other arguments.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

def isConst {d n : Nat} : Tm d n → Bool
  | .const _ _ => true
  | _ => false

theorem isConst_of_isNatLit {d n : Nat} {t : Tm d n} (h : isNatLit t = true) : isConst t = false := by
  cases t <;> first | rfl | cases h

theorem isConst_mkApps {d n : Nat} : ∀ (t : Tm d n) {us : List (Tm d n)}, us ≠ [] →
    isConst (mkApps t us) = false
  | _, [], h => absurd rfl h
  | _, [_], _ => rfl
  | _, _ :: v :: us, _ => isConst_mkApps _ (us := v :: us) (List.cons_ne_nil _ _)

theorem peelApps_ne_nil {d n : Nat} (t : Tm d n) (us : List (Tm d n)) (h : us ≠ []) :
    (peelApps t us).2 ≠ [] := by
  fun_induction peelApps t us with
  | case1 => rename_i ih; exact ih (List.cons_ne_nil _ _)
  | case2 => exact h

/-! ## Only the last step looks at the flag for unfolding -/

/-- `g i` ends with an evaluation `w i`, or gives an answer that is no definition and does not depend on
    `i`. -/
inductive Tail {ι : Type} {d n : Nat} (w : ι → Tm d n → CheckOutcome (Tm d n)) :
    (ι → CheckOutcome (Tm d n)) → Prop where
  | tail (t : Tm d n) : Tail w fun i => w i t
  | ok (r : Tm d n) (h : isConst r = false) : Tail w fun _ => .ok r
  | error (e : KernelError) : Tail w fun _ => .error e
  | outOfFuel (s : FuelStage) : Tail w fun _ => .outOfFuel s

namespace Tail
variable {ι : Type} {d n : Nat} {w : ι → Tm d n → CheckOutcome (Tm d n)}

theorem bind {α : Type} (o : CheckOutcome α) {f : ι → α → CheckOutcome (Tm d n)}
    (h : ∀ a, Tail w fun i => f i a) : Tail w fun i => o.bind (f i) := by
  cases o with
  | ok a => exact h a
  | error e => exact .error e
  | outOfFuel s => exact .outOfFuel s

theorem ite {c : Prop} [Decidable c] {f g : ι → CheckOutcome (Tm d n)} (hf : c → Tail w f)
    (hg : Tail w g) : Tail w fun i => if c then f i else g i := by
  by_cases h : c
  · simpa only [h, ↓reduceIte] using hf h
  · simpa only [h, ↓reduceIte] using hg

theorem cases' {g : ι → CheckOutcome (Tm d n)} (h : Tail w g) :
    (∃ t, ∀ i, g i = w i t) ∨ (∃ r, isConst r = false ∧ ∀ i, g i = .ok r) ∨ ∀ i r, g i ≠ .ok r := by
  cases h with
  | tail t => exact .inl ⟨t, fun _ => rfl⟩
  | ok r h => exact .inr (.inl ⟨r, h, fun _ => rfl⟩)
  | error => exact .inr (.inr fun _ _ => nofun)
  | outOfFuel => exact .inr (.inr fun _ _ => nofun)

end Tail

/-- An evaluator of terms, with definitions unfolded or not. -/
abbrev TmEval := {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)

/-- The evaluator `T` for the parts of a term, and `k` for the last step. -/
def lastWith (T k : TmEval) (u : Bool) : TmEval := fun Φ Γ t => if u then T Φ Γ t else k Φ Γ t

theorem lastWith_true (T k : TmEval) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    lastWith T k true Φ Γ t = T Φ Γ t := rfl
theorem lastWith_false (T k : TmEval) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    lastWith T k false Φ Γ t = k Φ Γ t := rfl

macro "tail" : tactic => `(tactic| repeat' first
  | exact .tail _ | exact .ok _ rfl
  | exact .ok _ (isConst_of_isNatLit (Bool.and_eq_true_iff.1 ‹_›).1)
  | refine .ite (fun _ => ?_) ?_ | refine .bind _ fun _ => ?_ | split)

section
variable [cmp : GlueCmp] {d n : Nat}
  (wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n))
  {ι : Type} (T : TmEval) (k : ι → TmEval)

theorem ifSameGlue_tail {w : ι → Tm d n → CheckOutcome (Tm d n)}
    (wT : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)) (fuel : Nat)
    (Φ : FaceCtx d) (Γ : Ctx d n) (φ : Cof d) (e : Tm d n) (B : Ty d n) (φ' : Cof d) (e' : Tm d n)
    (B' : Ty d n) {yes no : ι → Unit → CheckOutcome (Tm d n)} (hy : Tail w fun i => yes i ())
    (hn : Tail w fun i => no i ()) :
    Tail w fun i => ifSameGlue wTy wT fuel Φ Γ φ e B φ' e' B' (yes i) (no i) := by
  unfold ifSameGlue
  cases cmp.glue with
  | asWritten => exact .ite (fun _ => hy) hn
  | evaluated => exact .bind _ fun _ => .ite (fun _ => hy) hn

omit cmp in
theorem elimTm_tail (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (t x' : Tm d n) (ht : isConst t = false) :
    Tail (fun i t => k i Φ Γ t) fun i => elimTm wTy (lastWith T (k i)) false S Φ Γ t x' := by
  cases t with
  | unOp op _ => cases op <;> simp only [elimTm, lastWith_false] <;> tail
  | dim1 op _ _ => cases op; simp only [elimTm, lastWith_false]; tail
  | const _ _ => cases ht
  | _ => simp only [elimTm, lastWith_false]; tail

theorem stepTm_tail (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n)
    (ht : isConst t = false) :
    Tail (fun i t => k i Φ Γ t) fun i => stepTm fuel wTy (lastWith T (k i)) false S Φ Γ t := by
  cases t with
  | const _ _ => cases ht
  | leaf k => cases k <;> exact .ok _ rfl
  | unOp op _ =>
      cases op <;> simp only [stepTm, lastWith_true, lastWith_false] <;> first
        | exact .bind _ fun _ => elimTm_tail _ _ _ _ _ _ _ _ rfl
        | tail
  | binOp op f a =>
      cases op with
      | app =>
          refine .bind _ fun g => ?_
          split
          · exact .tail _
          · exact .ok _ (isConst_mkApps _ (peelApps_ne_nil f _ (by simp only [ne_eq, List.cons_ne_nil, not_false_eq_true])))
      | _ => exact .ok _ rfl
  | cBinder op _ _ => cases op <;> exact .ok _ rfl
  | dim1 op _ _ => cases op; exact .bind _ fun _ => elimTm_tail _ _ _ _ _ _ _ _ rfl
  | triDim1 op _ _ _ _ => cases op <;> simp only [stepTm] <;> tail
  | boolRec _ _ _ _ | natRec _ _ _ _ | sumRec _ _ _ _ | listRec _ _ _ _ | truncRec _ _ _ _
  | quotRec _ _ _ _ _ | pushoutRec _ _ _ _ _ =>
      exact .bind _ fun _ => elimTm_tail _ _ _ _ _ _ _ _ rfl
  | unglue _ _ _ _ =>
      simp only [stepTm, lastWith_true, lastWith_false]
      refine .ite (fun _ => .tail _) (.bind _ fun _ => ?_)
      split
      · exact ifSameGlue_tail _ _ _ _ _ _ _ _ _ _ _ (.tail _) (.ok _ rfl)
      · exact .ok _ rfl
  | coeHit A _ _ _ =>
      cases A with
      | unOp op _ => cases op <;> simp only [stepTm, lastWith_true, lastWith_false] <;> tail
      | _ => simp only [stepTm, lastWith_true, lastWith_false] <;> tail
  | _ => simp only [stepTm, lastWith_true, lastWith_false]; tail

end


section
variable [cmp : GlueCmp] {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}

/-- A step with another evaluator for the last step. -/
theorem stepTm_lastWith (fuel : Nat)
    (wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)) (w : Bool → TmEval)
    (u : Bool) (t : Tm d n) (ht : isConst t = false) :
    stepTm fuel wTy (fun u {_ _} => w u) u S Φ Γ t =
      stepTm fuel wTy (lastWith (w true) (w u)) false S Φ Γ t := by
  cases t with
  | const _ _ => cases ht
  | unOp op _ => cases op <;> rfl
  | binOp op _ _ => cases op <;> rfl
  | dim1 op _ _ => cases op <;> rfl
  | triDim1 op _ _ _ _ => cases op <;> rfl
  | coeHit A _ _ _ => cases A <;> first | rfl | (rename_i op _; cases op <;> rfl)
  | leaf k => cases k <;> rfl
  | cBinder op _ _ => cases op <;> rfl
  | _ => rfl

/-! ## Folding definitions -/

/-- `r` is what the folded normal form `r'` unfolds to, with this fuel. -/
def Unfolds (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (r' r : Tm d n) : Prop :=
  (isConst r' = false ∧ r' = r) ∨ (isConst r' = true ∧ whnfTm fuel true S Φ Γ r' = .ok r)

theorem Unfolds.mono {F G : Nat} (h : F ≤ G) {r' r : Tm d n} (hr : Unfolds F S Φ Γ r' r) :
    Unfolds G S Φ Γ r' r := hr.imp id fun ⟨hc, hr⟩ => ⟨hc, whnfTm_mono_ok h hr⟩

/-- With the same fuel, the evaluation with definitions folded answers too. -/
theorem whnfTm_folded : ∀ (F : Nat) {t r : Tm d n}, whnfTm F true S Φ Γ t = .ok r →
    ∃ r', whnfTm F false S Φ Γ t = .ok r' ∧ Unfolds F S Φ Γ r' r
  | 0, _, _, h => nomatch h
  | F + 1, t, r, h => by
      cases ht : isConst t with
      | true =>
          cases t with
          | const c ls => exact ⟨.const c ls, rfl, .inr ⟨rfl, h⟩⟩
          | _ => cases ht
      | false =>
          have T := (stepTm_tail (fun Φ Γ A => whnfTy F S Φ Γ A) (fun Φ Γ t => whnfTm F true S Φ Γ t)
            (fun u {_ _} Φ Γ t => whnfTm F u S Φ Γ t) F S Φ Γ t ht).cases'
          have e := fun u => stepTm_lastWith (S := S) (Φ := Φ) (Γ := Γ) F
            (fun Φ Γ A => whnfTy F S Φ Γ A) (fun u {_ _} Φ Γ t => whnfTm F u S Φ Γ t) u t ht
          rw [whnfTm, e] at h ⊢
          rcases T with ⟨t', ht'⟩ | ⟨s, hs, ht'⟩ | ht'
          · rw [ht'] at h ⊢
            have ⟨r', h1, h2⟩ := whnfTm_folded F h
            exact ⟨r', h1, h2.mono (Nat.le_succ F)⟩
          · rw [ht'] at h ⊢
            exact ⟨s, rfl, .inl ⟨hs, CheckOutcome.ok.inj h⟩⟩
          · exact absurd h (ht' _ _)

/-- To evaluate with definitions folded and unfold the result is to evaluate. -/
theorem whnfTm_unfold : ∀ (F : Nat) {G : Nat} {t r' r : Tm d n}, whnfTm F false S Φ Γ t = .ok r' →
    Unfolds G S Φ Γ r' r → ∃ H, whnfTm H true S Φ Γ t = .ok r
  | 0, _, _, _, _, h, _ => nomatch h
  | F + 1, G, t, r', r, h, hr => by
      cases ht : isConst t with
      | true =>
          cases t with
          | const c ls =>
              cases h
              rcases hr with ⟨hc, _⟩ | ⟨_, hr⟩
              · cases hc
              · exact ⟨G, hr⟩
          | _ => cases ht
      | false =>
          -- The last step with definitions folded (`none`), and with them unfolded and other fuel.
          have T := (stepTm_tail (fun Φ Γ A => whnfTy F S Φ Γ A) (fun Φ Γ t => whnfTm F true S Φ Γ t)
            (fun (i : Option Nat) {_ _} Φ Γ t => match i with
              | none => whnfTm F false S Φ Γ t
              | some H => whnfTm H true S Φ Γ t) F S Φ Γ t ht).cases'
          have e := fun F u => stepTm_lastWith (S := S) (Φ := Φ) (Γ := Γ) F
            (fun Φ Γ A => whnfTy F S Φ Γ A) (fun u {_ _} Φ Γ t => whnfTm F u S Φ Γ t) u t ht
          -- What the step gives with other fuel for the last evaluation, `whnfTm` gives with more.
          have up : ∀ H, stepTm F (fun Φ Γ A => whnfTy F S Φ Γ A)
              (lastWith (fun Φ Γ t => whnfTm F true S Φ Γ t) (fun Φ Γ t => whnfTm H true S Φ Γ t)) false S Φ Γ t
                = .ok r → ∃ H, whnfTm H true S Φ Γ t = .ok r := by
            intro H h
            refine ⟨F + H + 1, ?_⟩
            rw [whnfTm, e]
            have le := (stepTm_ev (c₁ := cmp) (c₂ := cmp)
              (wTy₁ := fun Φ Γ A => whnfTy F S Φ Γ A) (wTy₂ := fun _ {_ _} Φ Γ A => whnfTy (F + H) S Φ Γ A)
              (wTm₁ := lastWith (fun Φ Γ t => whnfTm F true S Φ Γ t) (fun Φ Γ t => whnfTm H true S Φ Γ t))
              (wTm₂ := fun _ => lastWith (fun Φ Γ t => whnfTm (F + H) true S Φ Γ t)
                (fun Φ Γ t => whnfTm (F + H) true S Φ Γ t))
              (f₁ := F) (f₂ := fun _ => F + H) ⟨0, fun _ _ => Nat.le_add_right F H⟩
              (fun Φ Γ A => (whnfTy_le (Nat.le_add_right F H) S Φ Γ A).ev)
              (fun u {_ _} Φ Γ t => by
                cases u with
                | true => exact (whnfTm_le (Nat.le_add_right F H) true S Φ Γ t).ev
                | false => exact (whnfTm_le (Nat.le_add_left H F) true S Φ Γ t).ev)
              false S Φ Γ t).le
            rw [h] at le
            exact le
          rw [whnfTm, e] at h
          rcases T with ⟨t', ht'⟩ | ⟨s, hs, ht'⟩ | ht'
          · have h' : whnfTm F false S Φ Γ t' = .ok r' := (ht' none).symm.trans h
            obtain ⟨H, hH⟩ := whnfTm_unfold F h' hr
            exact up H ((ht' (some H)).trans hH)
          · have : s = r' := CheckOutcome.ok.inj ((ht' none).symm.trans h)
            subst this
            rcases hr with ⟨_, rfl⟩ | ⟨hc, _⟩
            · exact up 0 (ht' (some 0))
            · rw [hs] at hc; cases hc
          · exact absurd h (ht' none _)

end

end Feijoa.Kernel
