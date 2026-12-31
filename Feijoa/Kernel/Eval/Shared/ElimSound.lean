import Feijoa.Kernel.Eval.Shared.CallSound

/-!
# Eliminators give the right values

The proofs for `elim`, the part of the evaluator (ADR-36) that goes on with an eliminator when its
scrutinee has a value.
-/

namespace Feijoa.Kernel.Shared

open Feijoa.Syntax

variable [cmp : GlueCmp] {d n : Nat}

/-- `elimTm` with `whnfTy` and `whnfTm` for the fuel `F`. -/
def elimAt (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (F : Nat) (u : Bool) (t x : Tm d n) :
    CheckOutcome (Tm d n) :=
  elimTm (fun Φ Γ A => Kernel.whnfTy F S Φ Γ A) (fun u {_ _} Φ Γ t => Kernel.whnfTm F u S Φ Γ t) u S Φ Γ t x

/-! ## Substitutions of several arguments -/

section
omit cmp

theorem consSub_zero {k : Nat} (t : Tm d n) (σ : TSub d n (n + k)) (h : 0 < n + (k + 1)) :
    consSub t σ ⟨0, h⟩ = t := rfl
theorem consSub_succ {k : Nat} (t : Tm d n) (σ : TSub d n (n + k)) (i : Fin (n + k)) :
    consSub t σ i.succ = σ i := rfl

theorem tsubst1_lift {k : Nat} (t : Tm d (n + k + 1)) (σ : TSub d n (n + k)) (x : Tm d n) :
    (t.tsubst (TSub.lift σ)).tsubst1Fast x = t.tsubst (consSub x σ) := by
  rw [Tm.tsubst1Fast_eq, Tm.tsubst1, Tm.tsubst_comp, ← consSub_eq]

theorem tsubst2_lift {k : Nat} (t : Tm d (n + k + 2)) (σ : TSub d n (n + k)) (x y : Tm d n) :
    (t.tsubst (TSub.lift2 σ)).tsubst2Fast x y =
      t.tsubst (consSub (k := k + 1) y (consSub (k := k) x σ)) := by
  rw [Tm.tsubst2Fast_eq, Tm.tsubst2, Tm.tsubst_comp]
  congr 1
  funext i
  refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i
  simp only [TSub.comp, TSub.lift2, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
  exact Tm.tsubst_id _

theorem tsubst3_lift {k : Nat} (t : Tm d (n + k + 3)) (σ : TSub d n (n + k)) (x y z : Tm d n) :
    (t.tsubst (TSub.lift3 σ)).tsubst3Fast x y z =
      t.tsubst (consSub (k := k + 2) z (consSub (k := k + 1) y (consSub (k := k) x σ))) := by
  rw [Tm.tsubst3Fast_eq, Tm.tsubst3, Tm.tsubst_comp]
  congr 1
  funext i
  refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i) i
  simp only [TSub.comp, TSub.lift3, TSub.lift2, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
  exact Tm.tsubst_id _
end

variable {S : Sig} {Φ : FaceCtx d} {Γ : Ctx d n} {full : Bool}

/-! ## Eliminators -/

section
variable {f : Nat} {ev : Ev d n} (hev : EvOk S Φ Γ full f ev)
include hev

theorem elim_post {slow : Tm d n → Tm d n → CheckOutcome (Tm d n)} (u : Bool)
    (hslow : ∀ t x, (∀ r, slow t x = .ok r → ∃ F, elimAt S Φ Γ F u t x = .ok r) ∧
      ((∀ r, slow t x ≠ .ok r) → ∀ r, elimAt S Φ Γ f u t x ≠ .ok r))
    {c : Clo d n} {v : Val d n} {rs : List (Root d n)} {h : Table d n} {τ : Nat → Tm d n}
    (g : Good S Φ Γ full h τ) (hs : scrut? c.t = some .tt) (hc : ∀ a, c.Refs a → h.Live a)
    (hvl : ∀ a, v.Refs a → h.Live a) (hl : ∀ a, RootRefs rs a → h.Live a) :
    Post S Φ Γ full (RootRefs rs) h τ (fun r => ∃ F, elimAt S Φ Γ F u (c.den τ) (v.den τ) = .ok r)
      (∀ r, elimAt S Φ Γ f u (c.den τ) (v.den τ) ≠ .ok r) (elim ev S slow u c v rs h) := by
  unfold elim
  dsimp only
  -- The rule on terms.
  have slowly : Post S Φ Γ full (RootRefs rs) h τ
      (fun r => ∃ F, elimAt S Φ Γ F u (c.den τ) (v.den τ) = .ok r)
      (∀ r, elimAt S Φ Γ f u (c.den τ) (v.den τ) ≠ .ok r)
      (rule ((h.val v).2.clo c).2 fun _ => slow ((h.val v).2.clo c).1 (h.val v).1) := by
    have r₁ := g.ok.val hvl
    have r₂ := r₁.ok.clo fun a ha => (r₁.same.live a).2 (hc a ha)
    refine Post.before (r₁.same.trans r₂.same).ext.keep (rule_post r₂.ok ?_ fun hm => ?_)
    · intro hm
      cases full with
      | false => rfl
      | true => exact absurd (r₂.full rfl (r₁.full rfl g.none)) hm
    · have ⟨m₁, q₂⟩ := r₂.right hm
      have ⟨_, q₁⟩ := r₁.right m₁
      rw [← q₁, ← q₂]
      exact hslow _ _
  obtain ⟨t, ρ, need, hn⟩ := c
  rename_i k
  -- What a branch reads, the eliminator reads.
  have sub : ∀ {need' : Nat}, (∀ i, need'.testBit i = true → (t.used 0 k).testBit i = true) →
      ∀ a, ρ.Refs need' a → h.Live a := fun hb a ha => hc a (Env.refs_mono hb ha)
  have branch : ∀ (s : Tm d (n + k)), (∀ i, (s.used 0 k).testBit i = true → (t.used 0 k).testBit i = true) →
      Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (s.tsubst (ρ.sub τ)))
        (NoAns S Φ Γ f u (s.tsubst (ρ.sub τ))) (run ev S u s ρ rs h) := fun s hb =>
    run_post hev u s ρ g (sub hb) hl
  have branch1 : ∀ (s : Tm d (n + k + 1)) (x : Arg d n), (∀ a, x.Refs a → h.Live a) →
      (∀ i, (s.used 1 k).testBit i = true → (t.used 0 k).testBit i = true) →
      Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u ((s.tsubst (TSub.lift (ρ.sub τ))).tsubst1Fast (x.den τ)))
        (NoAns S Φ Γ f u ((s.tsubst (TSub.lift (ρ.sub τ))).tsubst1Fast (x.den τ)))
        (run ev S u (k := k + 1) s (ρ.cons x) rs h) := fun s x hx hb => by
    rw [tsubst1_lift]
    exact run_post hev u (k := k + 1) s (ρ.cons x) g (fun a ha =>
      (Env.refs_cons (l := 0) ha).elim (hx a) (sub hb a)) hl
  have arg : ∀ (x : Arg d n), (∀ a, x.Refs a → h.Live a) →
      Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (x.den τ)) (NoAns S Φ Γ f u (x.den τ))
        (force ev S u x rs h) := fun x hx =>
    (force_post hev u x g hx hl).imp (fun _ h => h) fun hno =>
      hno.elim (fun hno => hno.mono (Nat.le_succ f)) And.right
  cases t with
  | unOp op p =>
      cases op with
      | fst =>
          dsimp only
          split
          · exact arg _ fun a ha => hvl a (.inl ha)
          · exact slowly
      | snd =>
          dsimp only
          split
          · exact arg _ fun a ha => hvl a (.inr ha)
          · exact slowly
      | _ => cases hs
  | dim1 op p r =>
      cases op with
      | papp =>
          dsimp only
          split
          · rename_i k' b ρ' need' hn'
            have := run_post hev u (b.dsubst1Fast r) ρ' g (fun a ha => hvl a (by
              have ha : ρ'.Refs ((b.dsubst1Fast r).used 0 k') a := ha
              show ρ'.Refs (b.used 0 k') a
              rw [Tm.dsubst1Fast_eq, Tm.dsubst1] at ha
              rwa [Tm.used_dsubst] at ha)) hl
            have e : (b.dsubst1Fast r).tsubst (ρ'.sub τ) = (b.tsubst (TSub.dshift (ρ'.sub τ))).dsubst1Fast r := by
              rw [Tm.dsubst1Fast_eq, Tm.dsubst1Fast_eq, Tm.dsubst1_tsubst]
            rw [e] at this
            exact this
          · exact slowly
  | boolRec C p t f =>
      dsimp only
      split
      · exact branch t fun i hi => by
          simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true, Bool.true_or]
      · exact branch f fun i hi => by simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true]
      · exact slowly
  | natRec C z s p =>
      have succ : ∀ (x : Arg d n), (∀ a, x.Refs a → h.Live a) →
          Post S Φ Γ full (RootRefs rs) h τ
            (Evals S Φ Γ u (((s.tsubst (TSub.lift2 (ρ.sub τ))).tsubst2Fast (x.den τ)
              (setScrut (x.den τ) ((Clo.mk (.natRec C z s p) ρ need hn).den τ)))))
            (NoAns S Φ Γ f u (((s.tsubst (TSub.lift2 (ρ.sub τ))).tsubst2Fast (x.den τ)
              (setScrut (x.den τ) ((Clo.mk (.natRec C z s p) ρ need hn).den τ)))))
            (run ev S u (k := k + 2) s
              ((ρ.cons x).cons (h.alloc (.code (.elim ⟨.natRec C z s p, ρ, need, hn⟩ x)) none).1) rs
              (h.alloc (.code (.elim ⟨.natRec C z s p, ρ, need, hn⟩ x)) none).2) := by
        intro x hx
        obtain ⟨τ', o, k', m, e, l⟩ := g.ok.alloc_code (s := .elim ⟨.natRec C z s p, ρ, need, hn⟩ x) hs
          fun a ha => ha.elim (hc a) (hx a)
        have hs' : ∀ a, ρ.Refs (s.used 2 k) a → h.Live a := sub fun i hi => by
          simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true, Bool.true_or]
        have := run_post hev u (k := k + 2) s ((ρ.cons x).cons _) (rs := rs) ⟨o, m.trans g.none⟩ (fun a ha => by
          rcases Env.refs_cons (l := 0) ha with ha | ha
          · exact l a ha
          · rcases Env.refs_cons (k := k) (l := 0 + 1) (t := s) ha with ha | ha
            · exact (k' a trivial (hx a ha)).1
            · exact (k' a trivial (hs' a ha)).1) fun a ha => (k' a trivial (hl a ha)).1
        have he : s.tsubst (((ρ.cons x).cons (h.alloc (.code (.elim ⟨.natRec C z s p, ρ, need, hn⟩ x)) none).1).sub τ') =
            (s.tsubst (TSub.lift2 (ρ.sub τ))).tsubst2Fast (x.den τ)
              (setScrut (x.den τ) ((Clo.mk (.natRec C z s p) ρ need hn).den τ)) := by
          rw [tsubst2_lift]
          refine Tm.tsubst_congr_used s 0 (k + 2) ?_
          intro i hi
          revert hi
          refine Fin.cases (fun _ => e) (fun i => Fin.cases (fun _ => ?_) (fun i hi => ?_) i) i
          · exact x.den_congr fun a ha => (k' a trivial (hx a ha)).2
          · refine (ρ.sub_congr (s.used 2 k) fun a ha => (k' a trivial (hs' a ha)).2) i fun h1 h2 => ?_
            have := hi (Nat.zero_le _) (by simp only [Fin.val_succ]; omega)
            simp only [Fin.val_succ, Nat.sub_zero] at this
            rw [Nat.testBit_succ, Nat.testBit_succ, Tm.used_half, Tm.used_half] at this
            exact this
        rw [he] at this
        exact this.before k'.keep
      dsimp only
      split
      · exact branch z fun i hi => by simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true, Bool.true_or]
      · exact branch z fun i hi => by simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true, Bool.true_or]
      · exact succ (.atom (.natLit _) rfl) nofun
      · exact succ _ hvl
      · exact slowly
  | sumRec C a b p =>
      dsimp only
      split
      · exact branch1 a _ hvl fun i hi => by simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true, Bool.true_or]
      · exact branch1 b _ hvl fun i hi => by simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true, Bool.true_or]
      · exact slowly
  | listRec C z s p =>
      dsimp only
      split
      · exact branch z fun i hi => by simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true, Bool.true_or]
      · rename_i x xs
        have hx : ∀ a, x.Refs a → h.Live a := fun a ha => hvl a (.inl ha)
        have hxs : ∀ a, xs.Refs a → h.Live a := fun a ha => hvl a (.inr ha)
        obtain ⟨τ', o, k', m, e, l⟩ := g.ok.alloc_code (s := .elim ⟨.listRec C z s p, ρ, need, hn⟩ xs) hs
          fun a ha => ha.elim (hc a) (hxs a)
        have hs' : ∀ a, ρ.Refs (s.used 3 k) a → h.Live a := sub fun i hi => by
          simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true, Bool.true_or]
        have := run_post hev u (k := k + 3) s (((ρ.cons x).cons xs).cons _) (rs := rs) ⟨o, m.trans g.none⟩
          (fun a ha => by
            rcases Env.refs_cons (l := 0) ha with ha | ha
            · exact l a ha
            · rcases Env.refs_cons (k := k + 1) (l := 0 + 1) (t := s) ha with ha | ha
              · exact (k' a trivial (hxs a ha)).1
              · rcases Env.refs_cons (k := k) (l := 0 + 1 + 1) (t := s) ha with ha | ha
                · exact (k' a trivial (hx a ha)).1
                · exact (k' a trivial (hs' a ha)).1) fun a ha => (k' a trivial (hl a ha)).1
        have he : s.tsubst ((((ρ.cons x).cons xs).cons
              (h.alloc (.code (.elim ⟨.listRec C z s p, ρ, need, hn⟩ xs)) none).1).sub τ') =
            (s.tsubst (TSub.lift3 (ρ.sub τ))).tsubst3Fast (x.den τ) (xs.den τ)
              (setScrut (xs.den τ) ((Clo.mk (.listRec C z s p) ρ need hn).den τ)) := by
          rw [tsubst3_lift]
          refine Tm.tsubst_congr_used s 0 (k + 3) ?_
          intro i hi
          revert hi
          refine Fin.cases (fun _ => e) (fun i => Fin.cases (fun _ => ?_) (fun i =>
            Fin.cases (fun _ => ?_) (fun i hi => ?_) i) i) i
          · exact xs.den_congr fun a ha => (k' a trivial (hxs a ha)).2
          · exact x.den_congr fun a ha => (k' a trivial (hx a ha)).2
          · refine (ρ.sub_congr (s.used 3 k) fun a ha => (k' a trivial (hs' a ha)).2) i fun h1 h2 => ?_
            have := hi (Nat.zero_le _) (by simp only [Fin.val_succ]; omega)
            simp only [Fin.val_succ, Nat.sub_zero] at this
            rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Tm.used_half, Tm.used_half,
              Tm.used_half] at this
            exact this
        rw [he] at this
        exact this.before k'.keep
      · exact slowly
  | truncRec C s q p =>
      dsimp only
      split
      · exact branch1 s _ hvl fun i hi => by simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true, Bool.true_or]
      · exact slowly
  | quotRec C s q r p =>
      dsimp only
      split
      · exact branch1 s _ hvl fun i hi => by simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true, Bool.true_or]
      · exact slowly
  | pushoutRec C a b q p =>
      dsimp only
      split
      · exact branch1 a _ hvl fun i hi => by simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true, Bool.true_or]
      · exact branch1 b _ hvl fun i hi => by simp only [Tm.used, Nat.testBit_or, hi, Bool.or_true, Bool.true_or]
      · exact slowly
  | _ => cases hs

end

end Feijoa.Kernel.Shared
