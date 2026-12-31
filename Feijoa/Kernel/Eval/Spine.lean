import Feijoa.Kernel.Eval.Fold
import Feijoa.Syntax.FastSubst.Sound
import Feijoa.Syntax.SubstLaws

/-!
# Calls with several arguments

A fact about `whnfTm` for the evaluator that keeps the values of arguments (ADR-36). That one evaluates
a partial application once and applies the value to the other arguments. `whnfTm` puts the arguments of
the partial application in front of the others. `whnfTm_split` and `whnfTm_join` say that this gives the
same.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

def isLam {d n : Nat} : Tm d n → Bool
  | .lam _ _ => true
  | _ => false
def isApp {d n : Nat} : Tm d n → Bool
  | .app _ _ => true
  | _ => false

section
variable {d n : Nat}

theorem mkApps_append : ∀ (t : Tm d n) (us vs : List (Tm d n)),
    mkApps t (us ++ vs) = mkApps (mkApps t us) vs
  | _, [], _ => rfl
  | t, u :: us, vs => mkApps_append (.app t u) us vs

theorem peelApps_append (t : Tm d n) (us vs : List (Tm d n)) :
    peelApps t (us ++ vs) = ((peelApps t us).1, (peelApps t us).2 ++ vs) := by
  fun_induction peelApps t us with
  | case1 => rename_i ih; simpa only [peelApps, List.cons_append] using ih vs
  | case2 =>
      rename_i t us h
      cases t with
      | binOp op f u =>
          cases op with
          | app => exact absurd rfl (h f u)
          | _ => rfl
      | _ => rfl

theorem peelApps_mkApps : ∀ (t : Tm d n) (us vs : List (Tm d n)),
    peelApps (mkApps t us) vs = peelApps t (us ++ vs)
  | _, [], _ => rfl
  | t, u :: us, vs => peelApps_mkApps (.app t u) us vs

theorem isApp_peelApps (t : Tm d n) (us : List (Tm d n)) : isApp (peelApps t us).1 = false := by
  fun_induction peelApps t us with
  | case1 => rename_i ih; exact ih
  | case2 =>
      rename_i t us h
      cases t with
      | binOp op f u =>
          cases op with
          | app => exact absurd rfl (h f u)
          | _ => rfl
      | _ => rfl

theorem peelApps_of_not_app {t : Tm d n} (h : isApp t = false) (us : List (Tm d n)) :
    peelApps t us = (t, us) := by
  cases t with
  | binOp op _ _ => cases op <;> first | rfl | cases h
  | _ => rfl

theorem isLam_mkApps : ∀ (t : Tm d n) {us : List (Tm d n)}, us ≠ [] → isLam (mkApps t us) = false
  | _, [], h => absurd rfl h
  | _, [_], _ => rfl
  | _, _ :: v :: us, _ => isLam_mkApps _ (us := v :: us) (List.cons_ne_nil _ _)

/-- `t` applied to `us`, with `λ`s and arguments put together for as long as there is a `λ`. -/
def betaApps : Tm d n → List (Tm d n) → Tm d n
  | .lam _ b, u :: us => betaApps (b.tsubst1 u) us
  | t, us => mkApps t us

/-- The same for the `λ`s that `t` has before the arguments are put in. This is what `whnfTm` does in
    one step. -/
def betaSpine : {k : Nat} → Tm d (n + k) → TSub d n (n + k) → List (Tm d n) → Tm d n × List (Tm d n)
  | k, .lam _ b, σ, u :: us => betaSpine (k := k + 1) b (TSub.comp (TSub.single u) (TSub.lift σ)) us
  | _, t, σ, us => (t.tsubst σ, us)

theorem betaSpine_not_lam {k : Nat} {t : Tm d (n + k)} (h : isLam t = false) (σ : TSub d n (n + k))
    (us : List (Tm d n)) : betaSpine t σ us = (t.tsubst σ, us) := by
  cases t <;> first | (cases us <;> rfl) | cases h

theorem betaApps_betaSpine : ∀ (us : List (Tm d n)) {k : Nat} (t : Tm d (n + k)) (σ : TSub d n (n + k)),
    betaApps (betaSpine t σ us).1 (betaSpine t σ us).2 = betaApps (t.tsubst σ) us
  | [], k, t, σ => by cases t <;> rfl
  | u :: us, k, t, σ => by
      cases t with
      | lam A b =>
          simp only [betaSpine, Tm.tsubst, betaApps]
          rw [betaApps_betaSpine us]
          simp only [Tm.tsubst1, Tm.tsubst_comp]
      | _ => rfl

theorem betaSpine_append (vs : List (Tm d n)) : ∀ (us : List (Tm d n)) {k : Nat} (t : Tm d (n + k))
    (σ : TSub d n (n + k)),
    betaSpine t σ (us ++ vs) = ((betaSpine t σ us).1, (betaSpine t σ us).2 ++ vs) ∨
      ((betaSpine t σ us).2 = [] ∧ isLam (betaSpine t σ us).1 = true ∧
        betaApps (betaSpine t σ (us ++ vs)).1 (betaSpine t σ (us ++ vs)).2 =
          betaApps (betaSpine t σ us).1 vs)
  | [], k, t, σ => by
      cases t with
      | lam A b =>
          exact .inr ⟨rfl, rfl, betaApps_betaSpine vs (.lam A b) σ⟩
      | _ => exact .inl (by rw [betaSpine_not_lam rfl, betaSpine_not_lam rfl])
  | u :: us, k, t, σ => by
      cases t with
      | lam A b => exact betaSpine_append vs us (k := k + 1) b _
      | _ => exact .inl rfl

theorem betaSpineStep_eq : ∀ (us : List (Tm d n)) {k : Nat} (t : Tm d (n + k)) (acc : Array (Tm d n))
    (hlen : acc.size = k),
    betaSpineStep t acc hlen us =
      if k = 0 ∧ (isLam t = false ∨ us = []) then none
      else some (betaSpine t (TSub.spine acc hlen) us)
  | [], 0, t, acc, hlen => by simp only [betaSpineStep, or_true, and_self, ↓reduceIte]
  | [], k + 1, t, acc, hlen => by
      have : betaSpine t (TSub.spine acc hlen) [] = (t.tsubst (TSub.spine acc hlen), []) := by
        cases t <;> rfl
      simp only [betaSpineStep, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, false_and, ↓reduceIte,
        Tm.tsubstFast_eq, FastTSub.toTSub, this]
  | u :: us, k, t, acc, hlen => by
      cases t with
      | lam A b =>
          simp only [betaSpineStep]
          rw [betaSpineStep_eq us (k := k + 1)]
          simp only [Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, false_and, ↓reduceIte, isLam,
            reduceCtorEq, or_self, Bool.true_eq_false, betaSpine, TSub.spine_push]
      | _ =>
          cases k with
          | zero => simp only [betaSpineStep, isLam, true_or, and_self, ↓reduceIte]
          | succ k =>
              simp only [betaSpineStep, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, false_and,
                ↓reduceIte, Tm.tsubstFast_eq, FastTSub.toTSub]
              rfl

theorem mkApps_isApp : ∀ (t : Tm d n) {us : List (Tm d n)}, us ≠ [] →
    ∃ f u, mkApps t us = .app f u
  | _, [], h => absurd rfl h
  | t, [u], _ => ⟨t, u, rfl⟩
  | _, _ :: v :: us, _ => mkApps_isApp _ (us := v :: us) (List.cons_ne_nil _ _)

theorem isLam_not_app {t : Tm d n} (h : isLam t = true) : isApp t = false := by
  cases t <;> first | rfl | cases h

theorem betaApps_not_lam {t : Tm d n} (h : isLam t = false) (us : List (Tm d n)) :
    betaApps t us = mkApps t us := by
  cases t <;> first | (cases us <;> rfl) | cases h

theorem betaApps_nil (t : Tm d n) : betaApps t [] = t := by cases t <;> rfl

theorem betaApps_betaSpine0 (v : Tm d n) (us : List (Tm d n)) :
    betaApps (betaSpine (k := 0) v TSub.id us).1 (betaSpine (k := 0) v TSub.id us).2 = betaApps v us := by
  have := betaApps_betaSpine us (k := 0) v TSub.id
  rwa [Tm.tsubst_id] at this

end

section
variable [cmp : GlueCmp] {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}

/-- What `whnfTm` does with the value `v` of the head of a call. -/
def applySpine (F : Nat) (u : Bool) (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (v : Tm d n)
    (us : List (Tm d n)) : CheckOutcome (Tm d n) :=
  if isLam v then whnfTm F u S Φ Γ (mkApps (betaSpine (k := 0) v TSub.id us).1 (betaSpine (k := 0) v TSub.id us).2)
  else .ok (mkApps v us)

/-- The same with all `λ`s that have an argument. -/
def applyAll (F : Nat) (u : Bool) (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (v : Tm d n)
    (us : List (Tm d n)) : CheckOutcome (Tm d n) :=
  if isLam v then whnfTm F u S Φ Γ (betaApps v us) else .ok (mkApps v us)

theorem whnfTm_mkApps (F : Nat) (u : Bool) (t : Tm d n) {us : List (Tm d n)} (h : us ≠ []) :
    whnfTm (F + 1) u S Φ Γ (mkApps t us) =
      (whnfTm F true S Φ Γ (peelApps t us).1).bind fun v => applySpine F u S Φ Γ v (peelApps t us).2 := by
  obtain ⟨f, a, e⟩ := mkApps_isApp t h
  have e' : peelApps f [a] = peelApps t us := by
    have := peelApps_mkApps t us []
    rw [e, List.append_nil] at this
    exact this
  have hne := peelApps_ne_nil t us h
  rw [e, whnfTm]
  simp only [stepTm, e']
  congr 1
  funext v
  rw [betaSpineStep_eq]
  simp only [hne, or_false, applySpine, TSub.spine_empty]
  cases isLam v <;> rfl

theorem whnfTm_lam_ok {F : Nat} {u : Bool} {t : Tm d n} (h : isLam t = true) :
    whnfTm (F + 1) u S Φ Γ t = .ok t := by
  cases t <;> first | rfl | cases h

/-- To put in all arguments at once takes no more fuel. -/
theorem whnfTm_betaApps : ∀ {F : Nat} {u : Bool} {t r : Tm d n} (us : List (Tm d n)),
    whnfTm F u S Φ Γ (mkApps t us) = .ok r → whnfTm F u S Φ Γ (betaApps t us) = .ok r
  | 0, _, _, _, _, h => nomatch h
  | F + 1, u, t, r, us, h => by
      cases ht : isLam t with
      | false => rwa [betaApps_not_lam ht]
      | true =>
          by_cases hus : us = []
          · subst hus; rwa [betaApps_nil]
          · rw [whnfTm_mkApps F u t hus, peelApps_of_not_app (isLam_not_app ht)] at h
            cases F with
            | zero => cases h
            | succ F =>
                rw [whnfTm_lam_ok ht] at h
                simp only [CheckOutcome.bind, applySpine, ht, ↓reduceIte] at h
                have := whnfTm_betaApps _ h
                rw [betaApps_betaSpine0] at this
                exact whnfTm_mono_ok (Nat.le_succ _) this

theorem whnfTm_of_betaApps {u : Bool} {r : Tm d n} : ∀ (N : Nat) {F : Nat} {t : Tm d n}
    {us : List (Tm d n)}, us.length ≤ N →
    whnfTm F u S Φ Γ (betaApps t us) = .ok r → ∃ G, whnfTm G u S Φ Γ (mkApps t us) = .ok r
  | N, F, t, [], _, h => ⟨F, by rwa [betaApps_nil] at h⟩
  | N + 1, F, t, a :: us, hN, h => by
      cases ht : isLam t with
      | false => exact ⟨F, by rwa [betaApps_not_lam ht] at h⟩
      | true =>
          have hlen : (betaSpine (k := 0) t TSub.id (a :: us)).2.length ≤ N := by
            cases t with
            | lam A b =>
                have len : ∀ (us : List (Tm d n)) {k : Nat} (t : Tm d (n + k)) (σ : TSub d n (n + k)),
                    (betaSpine t σ us).2.length ≤ us.length := by
                  intro us
                  induction us with
                  | nil => intro k t σ; cases t <;> exact Nat.le_refl _
                  | cons a us ih =>
                      intro k t σ
                      cases t with
                      | lam A b => exact Nat.le_succ_of_le (ih (k := k + 1) b _)
                      | _ => exact Nat.le_refl _
                exact Nat.le_trans (len us (k := 1) b _) (Nat.le_of_succ_le_succ hN)
            | _ => cases ht
          rw [← betaApps_betaSpine0] at h
          obtain ⟨G, hG⟩ := whnfTm_of_betaApps N hlen h
          refine ⟨G + 2, ?_⟩
          rw [whnfTm_mkApps (G + 1) u t (List.cons_ne_nil _ _), peelApps_of_not_app (isLam_not_app ht),
            whnfTm_lam_ok ht]
          simp only [CheckOutcome.bind, applySpine, ht, ↓reduceIte]
          exact whnfTm_mono_ok (Nat.le_succ _) hG

theorem applyAll_of_applySpine {F : Nat} {u : Bool} {v r : Tm d n} {us : List (Tm d n)}
    (h : applySpine F u S Φ Γ v us = .ok r) : applyAll F u S Φ Γ v us = .ok r := by
  cases hv : isLam v with
  | false => simpa only [applyAll, applySpine, hv, Bool.false_eq_true, ↓reduceIte] using h
  | true =>
      simp only [applyAll, applySpine, hv, ↓reduceIte] at h ⊢
      have := whnfTm_betaApps _ h
      rwa [betaApps_betaSpine0] at this

theorem applySpine_of_applyAll {F : Nat} {u : Bool} {v r : Tm d n} {us : List (Tm d n)}
    (h : applyAll F u S Φ Γ v us = .ok r) : ∃ G, applySpine G u S Φ Γ v us = .ok r := by
  cases hv : isLam v with
  | false => exact ⟨0, by simpa only [applyAll, applySpine, hv, Bool.false_eq_true, ↓reduceIte] using h⟩
  | true =>
      simp only [applyAll, applySpine, hv, ↓reduceIte] at h ⊢
      rw [← betaApps_betaSpine0] at h
      exact whnfTm_of_betaApps _ (Nat.le_refl _) h

theorem applyAll_mono {F G : Nat} (hle : F ≤ G) {u : Bool} {v r : Tm d n} {us : List (Tm d n)}
    (h : applyAll F u S Φ Γ v us = .ok r) : applyAll G u S Φ Γ v us = .ok r := by
  unfold applyAll at h ⊢
  by_cases hv : isLam v = true
  · simp only [hv, ↓reduceIte] at h ⊢
    exact whnfTm_mono_ok hle h
  · simpa only [hv, Bool.false_eq_true, ↓reduceIte] using h

theorem applySpine_mono {F G : Nat} (hle : F ≤ G) {u : Bool} {v r : Tm d n} {us : List (Tm d n)}
    (h : applySpine F u S Φ Γ v us = .ok r) : applySpine G u S Φ Γ v us = .ok r := by
  unfold applySpine at h ⊢
  by_cases hv : isLam v = true
  · simp only [hv, ↓reduceIte] at h ⊢
    exact whnfTm_mono_ok hle h
  · simpa only [hv, Bool.false_eq_true, ↓reduceIte] using h

/-- If a call has a normal form, then so has its first part, and the call goes on from there. All that
    with the same fuel. -/
theorem whnfTm_split : ∀ {F : Nat} {u : Bool} {t r : Tm d n} {us : List (Tm d n)}, us ≠ [] →
    whnfTm (F + 1) u S Φ Γ (mkApps t us) = .ok r →
    ∃ v, whnfTm (F + 1) true S Φ Γ t = .ok v ∧ (isApp t = false → whnfTm F true S Φ Γ t = .ok v) ∧
      applyAll F u S Φ Γ v us = .ok r
  | F, u, t, r, us, hus, h => by
      cases ht : isApp t with
      | false =>
          rw [whnfTm_mkApps F u t hus, peelApps_of_not_app ht] at h
          obtain ⟨v, hv, h⟩ := CheckOutcome.bind_ok h
          exact ⟨v, whnfTm_mono_ok (Nat.le_succ F) hv, fun _ => hv, applyAll_of_applySpine h⟩
      | true =>
          -- `t` is `f` applied to `as`.
          have e := mkApps_peelApps t []
          have hf := isApp_peelApps t []
          generalize (peelApps t []).1 = f at e hf
          generalize (peelApps t []).2 = as at e
          simp only [mkApps] at e
          subst e
          have has : as ≠ [] := by
            intro e; subst e; simp only [mkApps] at ht; rw [ht] at hf; cases hf
          rw [← mkApps_append, whnfTm_mkApps F u f (List.append_ne_nil_of_right_ne_nil _ hus),
            peelApps_of_not_app hf] at h
          obtain ⟨w, hw, h⟩ := CheckOutcome.bind_ok h
          simp only at h
          cases hl : isLam w with
          | false =>
              refine ⟨mkApps w as, ?_, nofun, ?_⟩
              · rw [whnfTm_mkApps F true f has, peelApps_of_not_app hf, hw]
                simp only [CheckOutcome.bind, applySpine, hl, Bool.false_eq_true, ↓reduceIte]
              · simpa only [applyAll, applySpine, hl, Bool.false_eq_true, ↓reduceIte, isLam_mkApps w has,
                  mkApps_append] using h
          | true =>
              have step : ∀ {v}, whnfTm F true S Φ Γ (mkApps (betaSpine (k := 0) w TSub.id as).1
                  (betaSpine (k := 0) w TSub.id as).2) = .ok v →
                  whnfTm (F + 1) true S Φ Γ (mkApps f as) = .ok v := by
                intro v hv
                rw [whnfTm_mkApps F true f has, peelApps_of_not_app hf, hw]
                simpa only [CheckOutcome.bind, applySpine, hl, ↓reduceIte] using hv
              simp only [applySpine, hl, ↓reduceIte] at h
              cases F with
              | zero => cases hw
              | succ F =>
                  rcases betaSpine_append us as (k := 0) w TSub.id with e | ⟨e1, e2, e3⟩
                  · rw [e, mkApps_append] at h
                    obtain ⟨v, h1, _, h2⟩ := whnfTm_split hus h
                    exact ⟨v, step h1, nofun, applyAll_mono (Nat.le_succ F) h2⟩
                  · refine ⟨(betaSpine (k := 0) w TSub.id as).1, step ?_, nofun, ?_⟩
                    · rw [e1]; exact whnfTm_lam_ok e2
                    · have := whnfTm_betaApps _ h
                      rw [e3] at this
                      simpa only [applyAll, e2, ↓reduceIte] using this

/-- The converse of `whnfTm_split`. -/
theorem whnfTm_join : ∀ {G F : Nat} {u : Bool} {t v r : Tm d n} {us : List (Tm d n)}, us ≠ [] →
    whnfTm G true S Φ Γ t = .ok v → applyAll F u S Φ Γ v us = .ok r →
    ∃ H, whnfTm H u S Φ Γ (mkApps t us) = .ok r
  | 0, _, _, _, _, _, _, _, h, _ => nomatch h
  | G + 1, F, u, t, v, r, us, hus, h, hr => by
      cases ht : isApp t with
      | false =>
          obtain ⟨H, hH⟩ := applySpine_of_applyAll hr
          refine ⟨G + 1 + H + 1, ?_⟩
          rw [whnfTm_mkApps _ u t hus, peelApps_of_not_app ht,
            whnfTm_mono_ok (Nat.le_add_right (G + 1) H) h]
          exact applySpine_mono (Nat.le_add_left H (G + 1)) hH
      | true =>
          have e := mkApps_peelApps t []
          have hf := isApp_peelApps t []
          generalize (peelApps t []).1 = f at e hf
          generalize (peelApps t []).2 = as at e
          simp only [mkApps] at e
          subst e
          have has : as ≠ [] := by
            intro e; subst e; simp only [mkApps] at ht; rw [ht] at hf; cases hf
          rw [whnfTm_mkApps G true f has, peelApps_of_not_app hf] at h
          obtain ⟨w, hw, h⟩ := CheckOutcome.bind_ok h
          simp only at h
          -- It is enough to go on from the value of `f` with all arguments.
          have done : ∀ {H}, applySpine H u S Φ Γ w (as ++ us) = .ok r →
              ∃ H, whnfTm H u S Φ Γ (mkApps (mkApps f as) us) = .ok r := by
            intro H hH
            refine ⟨G + H + 1, ?_⟩
            rw [← mkApps_append, whnfTm_mkApps _ u f (List.append_ne_nil_of_right_ne_nil _ hus),
              peelApps_of_not_app hf, whnfTm_mono_ok (Nat.le_add_right G H) hw]
            exact applySpine_mono (Nat.le_add_left H G) hH
          cases hl : isLam w with
          | false =>
              simp only [applySpine, hl, Bool.false_eq_true, ↓reduceIte, CheckOutcome.ok.injEq] at h
              subst h
              simp only [applyAll, isLam_mkApps w has, Bool.false_eq_true, ↓reduceIte, ← mkApps_append] at hr
              exact done (H := 0) (by simpa only [applySpine, hl, Bool.false_eq_true, ↓reduceIte] using hr)
          | true =>
              simp only [applySpine, hl, ↓reduceIte] at h
              obtain ⟨H, hH⟩ := whnfTm_join hus h hr
              rcases betaSpine_append us as (k := 0) w TSub.id with e | ⟨e1, e2, e3⟩
              · refine done (H := H) ?_
                simpa only [applySpine, hl, ↓reduceIte, e, mkApps_append] using hH
              · rw [e1] at hH
                simp only [mkApps] at hH
                have := whnfTm_betaApps _ hH
                rw [← e3] at this
                obtain ⟨H', hH'⟩ := whnfTm_of_betaApps _ (Nat.le_refl _) this
                exact done (H := H') (by simpa only [applySpine, hl, ↓reduceIte] using hH')

end

end Feijoa.Kernel
