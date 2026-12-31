import Feijoa.Kernel.Eval.Shared.ElimSound

/-!
# One step gives the right value

`step_post`: if the evaluator that a step calls agrees with `whnfTm` for the fuel `f`, then the step
(ADR-36) agrees with it for `f + 1`.
-/

namespace Feijoa.Kernel.Shared

open Feijoa.Syntax

variable [cmp : GlueCmp] {d n : Nat}

section
omit cmp

theorem setScrut_self {t p : Tm d n} (h : scrut? t = some p) : setScrut p t = t := by
  cases t <;> first
    | (cases h; rfl)
    | (rename_i op _; cases op <;> first | (cases h; rfl) | cases h)
    | (rename_i op _ _; cases op <;> first | (cases h; rfl) | cases h)
    | cases h

theorem scrut_setScrut {t p : Tm d n} (h : scrut? t = some p) (q : Tm d n) :
    scrut? (setScrut q t) = some q ∧ ∀ q', setScrut q' (setScrut q t) = setScrut q' t := by
  cases t <;> first
    | (cases h; exact ⟨rfl, fun _ => rfl⟩)
    | (rename_i op _; cases op <;> first | (cases h; exact ⟨rfl, fun _ => rfl⟩) | cases h)
    | (rename_i op _ _; cases op <;> first | (cases h; exact ⟨rfl, fun _ => rfl⟩) | cases h)
    | cases h

theorem setScrut_tsubst {m : Nat} {t p : Tm d n} (h : scrut? t = some p) (q : Tm d n) (γ : TSub d m n) :
    (setScrut q t).tsubst γ = setScrut (q.tsubst γ) (t.tsubst γ) := by
  cases t <;> first
    | (cases h; rfl)
    | (rename_i op _; cases op <;> first | (cases h; rfl) | cases h)
    | (rename_i op _ _; cases op <;> first | (cases h; rfl) | cases h)
    | cases h

theorem used_scrut {t p : Tm d n} (h : scrut? t = some p) {l k i : Nat} :
    ((p.used l k).testBit i = true → (t.used l k).testBit i = true) ∧
      (((setScrut .tt t).used l k).testBit i = true → (t.used l k).testBit i = true) := by
  cases t with
  | unOp op => cases op <;> first | (cases h; exact ⟨fun h => h, fun h => absurd h (by
      simp only [setScrut, Tm.used, Nat.zero_testBit, Bool.false_eq_true, not_false_eq_true])⟩) | cases h
  | dim1 op => cases op <;> first | (cases h; exact ⟨fun h => h, fun h => absurd h (by
      simp only [setScrut, Tm.used, Nat.zero_testBit, Bool.false_eq_true, not_false_eq_true])⟩) | cases h
  | boolRec | natRec | sumRec | listRec | truncRec | quotRec | pushoutRec =>
      cases h
      simp only [setScrut, Tm.used, Nat.testBit_or, Bool.or_eq_true, Nat.zero_testBit, Bool.or_false]
      constructor
      · intro h; simp only [h, or_true, true_or]
      · intro h; first | exact .inl h | (rcases h with (h | h) | h <;> simp only [h, or_true, true_or])
  | _ => cases h
end

variable {S : Sig} {Φ : FaceCtx d} {Γ : Ctx d n} {full : Bool}

theorem elimAt_setScrut {t p : Tm d n} (h : scrut? t = some p) (q x : Tm d n) (F : Nat) (u : Bool) :
    elimAt S Φ Γ F u (setScrut q t) x = elimAt S Φ Γ F u t x := by
  cases t <;> first
    | (cases h; rfl)
    | (rename_i op _; cases op <;> first | (cases h; rfl) | cases h)
    | (rename_i op _ _; cases op <;> first | (cases h; rfl) | cases h)
    | cases h

theorem whnfTm_scrut {t p : Tm d n} (h : scrut? t = some p) (F : Nat) (u : Bool) :
    Kernel.whnfTm (F + 1) u S Φ Γ t =
      (Kernel.whnfTm F true S Φ Γ p).bind (elimAt S Φ Γ F u t) := by
  rw [Kernel.whnfTm]
  cases t <;> first
    | (cases h; rfl)
    | (rename_i op _; cases op <;> first | (cases h; rfl) | cases h)
    | (rename_i op _ _; cases op <;> first | (cases h; rfl) | cases h)
    | cases h

theorem elimAt_mono {F G : Nat} (h : F ≤ G) {u : Bool} {t x r : Tm d n}
    (e : elimAt S Φ Γ F u t x = .ok r) : elimAt S Φ Γ G u t x = .ok r :=
  (elimTm_ev (fun Φ Γ A => (whnfTy_le h S Φ Γ A).ev) (fun u {_ _} Φ Γ t => (whnfTm_le h u S Φ Γ t).ev)
    u S Φ Γ t x).le.ok_eq e

section
variable {f : Nat} {ev : Ev d n} (hev : EvOk S Φ Γ full f ev)
include hev

theorem scrut_post {slow : Tm d n → Tm d n → CheckOutcome (Tm d n)} (u : Bool)
    (hslow : ∀ t x, (∀ r, slow t x = .ok r → ∃ F, elimAt S Φ Γ F u t x = .ok r) ∧
      ((∀ r, slow t x ≠ .ok r) → ∀ r, elimAt S Φ Γ f u t x ≠ .ok r))
    {c : Clo d n} {rs : List (Root d n)} {h : Table d n} {τ : Nat → Tm d n}
    (hs : scrut? c.t = some .tt) (hc : ∀ a, c.Refs a → h.Live a) (hl : ∀ a, RootRefs rs a → h.Live a)
    {t p : Tm d n} (ht : scrut? t = some p) (hct : c.den τ = setScrut .tt t) {r : Res d n}
    (x : Post S Φ Γ full (RootRefs (.code (.clo c) :: rs)) h τ (Evals S Φ Γ true p) (NoAns S Φ Γ f true p) r) :
    Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u t) (NoAns S Φ Γ (f + 1) u t)
      (r.bind fun v h => elim ev S slow u c v rs h) := by
  refine x.bind (fun a ha => rootRefs_cons.mpr (.inr ha)) (fun hno r hr => ?_) ?_
  · rw [whnfTm_scrut ht] at hr
    obtain ⟨w, hw, _⟩ := CheckOutcome.bind_ok hr
    exact hno w hw
  · intro v h' τ' g' k v1 v2 ⟨G, hG⟩
    have kc : ∀ a, c.Refs a → h'.Live a ∧ τ' a = τ a := fun a ha =>
      k a (rootRefs_cons.mpr (.inl ha)) (hc a ha)
    have := elim_post hev u hslow (c := c) (v := v) (rs := rs) g' hs (fun a ha => (kc a ha).1) v2
      fun a ha => (k a (rootRefs_cons.mpr (.inr ha)) (hl a ha)).1
    rw [c.den_congr fun a ha => (kc a ha).2, hct] at this
    refine this.imp ?_ ?_
    · rintro r ⟨F, hF⟩
      rw [elimAt_setScrut ht] at hF
      refine ⟨G + F + 1, ?_⟩
      rw [whnfTm_scrut ht, whnfTm_mono_ok (Nat.le_add_right G F) hG]
      exact elimAt_mono (Nat.le_add_left F G) hF
    · intro hno r hr
      rw [whnfTm_scrut ht] at hr
      obtain ⟨w, hw, hr⟩ := CheckOutcome.bind_ok hr
      cases Evals.unique ⟨G, hG⟩ ⟨_, hw⟩
      exact hno r (by rw [elimAt_setScrut ht]; exact hr)

theorem step_post {slow : Tm d n → CheckOutcome (Tm d n)}
    {slowElim : Tm d n → Tm d n → CheckOutcome (Tm d n)} (u : Bool)
    (hslow : ∀ t, (∀ r, slow t = .ok r → Evals S Φ Γ u t r) ∧
      ((∀ r, slow t ≠ .ok r) → NoAns S Φ Γ (f + 1) u t))
    (hslowE : ∀ t x, (∀ r, slowElim t x = .ok r → ∃ F, elimAt S Φ Γ F u t x = .ok r) ∧
      ((∀ r, slowElim t x ≠ .ok r) → ∀ r, elimAt S Φ Γ f u t x ≠ .ok r))
    (s : Code d n) (rs : List (Root d n)) (h : Table d n) (τ : Nat → Tm d n)
    (g : Good S Φ Γ full h τ) (hs : s.Ok) (hsl : ∀ a, s.Refs a → h.Live a)
    (hl : ∀ a, RootRefs rs a → h.Live a) :
    Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (s.den τ)) (NoAns S Φ Γ (f + 1) u (s.den τ))
      (step ev S slow slowElim u s rs h) := by
  have bound : ∀ s, below (fun a => (τ a).size) s h.cells.size < h.cells.size + 1 := fun s =>
    Nat.lt_succ_of_le (below_le _ _ _)
  cases s with
  | app c xs =>
      exact spine_post hev _ u c xs rs h τ g (fun a ha => hsl a (.inl ha))
        (fun x hx a ha => hsl a (.inr ⟨x, hx, ha⟩)) hl (.inr hs) (bound _)
  | elim c p =>
      have hs' := scrut_tsubst hs (c.ρ.sub τ)
      have ⟨h1, h2⟩ := scrut_setScrut hs' (p.den τ)
      refine scrut_post hev u hslowE hs (fun a ha => hsl a (.inl ha)) hl h1 ?_ ?_
      · exact ((h2 _).trans (setScrut_self hs')).symm
      · refine (force_post hev true p g (fun a ha => hsl a (.inr ha)) fun a ha => ?_).imp (fun _ h => h)
          fun hno => hno.elim (fun hno => hno.mono (Nat.le_succ f)) And.right
        exact (rootRefs_cons.mp ha).elim (fun ha => hsl a (.inl ha)) (hl a)
  | clo c =>
      obtain ⟨t, ρ, need, hn⟩ := c
      rename_i k
      -- The rule on terms.
      have slowly : Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (t.tsubst (ρ.sub τ)))
          (NoAns S Φ Γ (f + 1) u (t.tsubst (ρ.sub τ)))
          (rule (h.clo ⟨t, ρ, need, hn⟩).2 fun _ => slow (h.clo ⟨t, ρ, need, hn⟩).1) := by
        have r := g.ok.clo (c := ⟨t, ρ, need, hn⟩) hsl
        refine Post.before r.same.ext.keep (rule_post r.ok (r.missing_full g.none) fun hm => ?_)
        rw [(r.right hm).2]
        exact hslow _
      have normal : ∀ {v : Val d n} {h' : Table d n}, isNormal (t.tsubst (ρ.sub τ)) = true →
          (∃ τ', Good S Φ Γ full h' τ' ∧ Ext h τ h' τ' ∧ v.Ok ∧ (∀ a, v.Refs a → h'.Live a) ∧
            v.den τ' = t.tsubst (ρ.sub τ)) →
          Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (t.tsubst (ρ.sub τ)))
            (NoAns S Φ Γ (f + 1) u (t.tsubst (ρ.sub τ))) (.ok v h') :=
        fun hno ⟨τ', g', k', v1, v2, hd⟩ => ⟨τ', g', k'.keep, v1, v2, by
          rw [hd]; exact ⟨1, whnfTm_isNormal hno 0 u⟩⟩
      have scrutinee : ∀ {p : Tm d (n + k)}, scrut? t = some p →
          Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (t.tsubst (ρ.sub τ)))
            (NoAns S Φ Γ (f + 1) u (t.tsubst (ρ.sub τ)))
            ((run ev S true p ρ (.code (.clo (.of (setScrut .tt t) ρ)) :: rs) h).bind fun v h =>
              elim ev S slowElim u (.of (setScrut .tt t) ρ) v rs h) := by
        intro p hp
        have hc : ∀ a, (Clo.of (setScrut .tt t) ρ).Refs a → h.Live a := fun a ha =>
          hsl a (Env.refs_mono (fun i hi => (used_scrut hp).2 hi) ha)
        refine scrut_post hev u hslowE (scrut_setScrut hp .tt).1 hc hl (scrut_tsubst hp _)
          (setScrut_tsubst hp .tt _) (run_post hev true p ρ g (fun a ha =>
            hsl a (Env.refs_mono (fun i hi => (used_scrut hp).1 hi) ha)) fun a ha => ?_)
        exact (rootRefs_cons.mp ha).elim (hc a) (hl a)
      have call : isApp t = true → Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (t.tsubst (ρ.sub τ)))
          (NoAns S Φ Γ (f + 1) u (t.tsubst (ρ.sub τ)))
          (spine ev S (h.cells.size + 1) u ⟨t, ρ, need, hn⟩ [] rs h) := fun ha =>
        spine_post hev _ u ⟨t, ρ, need, hn⟩ [] rs h τ g hsl (fun _ h => nomatch h) hl (.inl ha) (bound _)
      have one : ∀ (op : TmUnOp) (a : Tm d (n + k)), t = .unOp op a → isCon1 op = true →
          Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (t.tsubst (ρ.sub τ)))
            (NoAns S Φ Γ (f + 1) u (t.tsubst (ρ.sub τ))) (.ok (.con1 op (h.delay a ρ).1) (h.delay a ρ).2) := by
        intro op a e hop
        obtain ⟨τ', o, k', m, e', l⟩ := g.ok.delay a ρ fun b hb => hsl b (by subst e; exact hb)
        subst e
        refine normal ?_ ⟨τ', ⟨o, m.trans g.none⟩, k', trivial, l, congrArg _ e'⟩
        simp only [Tm.tsubst, isNormal, hop, Bool.true_or]
      have two : ∀ (op : TmBinOp) (a b : Tm d (n + k)), t = .binOp op a b → isCon2 op = true →
          Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (t.tsubst (ρ.sub τ)))
            (NoAns S Φ Γ (f + 1) u (t.tsubst (ρ.sub τ)))
            (.ok (.con2 op (h.delay a ρ).1 ((h.delay a ρ).2.delay b ρ).1) ((h.delay a ρ).2.delay b ρ).2) := by
        intro op a b e hop
        have ha : ∀ c, (Clo.of a ρ).Refs c → h.Live c := fun c hc => hsl c (by
          subst e
          exact Env.refs_mono (fun i (hi : (a.used 0 k).testBit i = true) => by
            simp only [Tm.used, Nat.testBit_or, hi, Bool.true_or]) hc)
        have hb : ∀ c, (Clo.of b ρ).Refs c → h.Live c := fun c hc => hsl c (by
          subst e
          exact Env.refs_mono (fun i (hi : (b.used 0 k).testBit i = true) => by
            simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true]) hc)
        obtain ⟨τ₁, o₁, k₁, m₁, e₁, l₁⟩ := g.ok.delay a ρ ha
        obtain ⟨τ₂, o₂, k₂, m₂, e₂, l₂⟩ := o₁.delay b ρ fun c hc => (k₁ c trivial (hb c hc)).1
        subst e
        refine normal ?_ ⟨τ₂, ⟨o₂, m₂.trans (m₁.trans g.none)⟩, k₁.trans k₂, trivial, ?_, ?_⟩
        · simp only [Tm.tsubst, isNormal, hop, Bool.true_or]
        · rintro x (hx | hx)
          · exact (k₂ x trivial (l₁ x hx)).1
          · exact l₂ x hx
        · refine congr (congrArg _ ((Arg.den_congr _ fun x hx => (k₂ x trivial (l₁ x hx)).2).trans e₁)) ?_
          exact e₂.trans ((Clo.of b ρ).den_congr fun c hc => (k₁ c trivial (hb c hc)).2)
      show Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (t.tsubst (ρ.sub τ)))
        (NoAns S Φ Γ (f + 1) u (t.tsubst (ρ.sub τ))) _
      cases t with
      | var x =>
          have hx : ¬ x.val < k := hs x rfl
          have hk : x.val - k < n := by have : x.val < n + k := x.isLt; omega
          simp only [step, run, hx, ↓reduceDIte]
          rw [Tm.tsubst, show ρ.sub τ x = .var ⟨x.val - k, hk⟩ from ρ.sub_ge τ x.val hx x.isLt hk]
          exact ⟨τ, g, .refl, rfl, fun _ h => h.elim, 1, rfl⟩
      | const c ls =>
          exact finish_post hev u (v := .tm (.const c ls)) g hl rfl (fun _ h => h.elim) ⟨1, rfl⟩
      | leaf l => exact normal rfl ⟨τ, g, .refl, rfl, fun _ h => h.elim, rfl⟩
      | ann e A =>
          exact (run_post hev u e ρ g (fun a ha => hsl a (Env.refs_mono
            (fun i (hi : (e.used 0 k).testBit i = true) => by
              simp only [Tm.used, Nat.testBit_or, hi, Bool.true_or]) ha)) hl).imp
              (fun r ⟨F, hF⟩ => ⟨F + 1, hF⟩) fun hno => hno
      | lam A b => exact normal rfl ⟨τ, g, .refl, .inl rfl, hsl, rfl⟩
      | plam b => exact normal rfl ⟨τ, g, .refl, .inr ⟨_, rfl⟩, hsl, rfl⟩
      | unOp op a =>
          cases op <;> first | exact scrutinee rfl | exact one _ a rfl rfl | exact slowly
      | binOp op a b =>
          cases op <;> first | exact call rfl | exact two _ a b rfl rfl | exact slowly
      | dim1 op a r => cases op <;> first | exact scrutinee rfl | exact slowly
      | boolRec | natRec | sumRec | listRec | truncRec | quotRec | pushoutRec => exact scrutinee rfl
      | _ => exact slowly

end

end Feijoa.Kernel.Shared
