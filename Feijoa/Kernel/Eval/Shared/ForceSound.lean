import Feijoa.Kernel.Eval.Shared.Eval
import Feijoa.Kernel.Eval.Shared.ReadSound
import Feijoa.Kernel.Eval.Shared.CollectSound

/-!
# Evaluating arguments gives the right values

The proofs for the parts of the evaluator (ADR-36) that take an argument or a definition from the
table: `force`, `run`, `unfold`, and `rule`, which applies a rule that works on terms.

`Post` says what is proved about each part. If it gives a value, that is the value that `whnfTm` gives
with some fuel, and the waiting steps still have what they need. If it runs out of fuel, so does
`whnfTm` with the same fuel. If it asks for another try, a collection dropped a source.
-/

namespace Feijoa.Kernel.Shared

open Feijoa.Syntax

variable [cmp : GlueCmp] {d n : Nat}

/-- `whnfTm` has no answer with the fuel `f`. -/
def NoAns (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (f : Nat) (u : Bool) (t : Tm d n) : Prop :=
  ∀ r, Kernel.whnfTm f u S Φ Γ t ≠ .ok r

/-- A table that is right, with no source missing. -/
structure Good (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (full : Bool) (h : Table d n) (τ : Nat → Tm d n) :
    Prop where
  ok : h.Ok S Φ Γ full τ
  none : h.missing = []

/-- What a part of the evaluator gives that starts in the table `h`. `P` are the cells to keep, `E`
    holds for a value, and `N` if the fuel does not reach. -/
def Post (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (full : Bool) (P : Nat → Prop) (h : Table d n)
    (τ : Nat → Tm d n) (E : Tm d n → Prop) (N : Prop) : Res d n → Prop
  | .ok v h' => ∃ τ', Good S Φ Γ full h' τ' ∧ Keep P h τ h' τ' ∧ v.Ok ∧ (∀ a, v.Refs a → h'.Live a) ∧
      E (v.den τ')
  | .retry _ => full = false
  | .outOfFuel _ => N

/-- `ev` is an evaluator that agrees with `whnfTm` for the fuel `f`. -/
def EvOk (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (full : Bool) (f : Nat) (ev : Ev d n) : Prop :=
  ∀ u s rs h τ, Good S Φ Γ full h τ → s.Ok → (∀ a, s.Refs a → h.Live a) →
    (∀ a, RootRefs rs a → h.Live a) →
    Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (s.den τ)) (NoAns S Φ Γ f u (s.den τ)) (ev u s rs h)

variable {S : Sig} {Φ : FaceCtx d} {Γ : Ctx d n} {full : Bool}

theorem NoAns.mono {f g : Nat} (h : f ≤ g) {u : Bool} {t : Tm d n} (hn : NoAns S Φ Γ g u t) :
    NoAns S Φ Γ f u t := fun r hr => hn r (whnfTm_mono_ok h hr)

theorem NoAns.of_folded {f : Nat} {u : Bool} {t : Tm d n} (hn : NoAns S Φ Γ f false t) :
    NoAns S Φ Γ f u t := by
  cases u with
  | false => exact hn
  | true => exact fun r hr => have ⟨r', h, _⟩ := whnfTm_folded f hr; hn r' h

section
variable {P P' : Nat → Prop} {h h' : Table d n} {τ τ' : Nat → Tm d n} {E E' : Tm d n → Prop} {N N' : Prop}

theorem Post.imp {r : Res d n} (x : Post S Φ Γ full P h τ E N r) (hE : ∀ t, E t → E' t) (hN : N → N') :
    Post S Φ Γ full P h τ E' N' r := by
  cases r with
  | ok v h' => have ⟨τ', g, k, v1, v2, e⟩ := x; exact ⟨τ', g, k, v1, v2, hE _ e⟩
  | retry => exact x
  | outOfFuel => exact hN x

theorem Post.before {r : Res d n} (k : Keep P h τ h' τ') (x : Post S Φ Γ full P h' τ' E N r) :
    Post S Φ Γ full P h τ E N r := by
  cases r with
  | ok v h' => have ⟨τ', g, k', v1, v2, e⟩ := x; exact ⟨τ', g, k.trans k', v1, v2, e⟩
  | retry => exact x
  | outOfFuel => exact x

theorem Post.bind {r : Res d n} {f : Val d n → Table d n → Res d n} (x : Post S Φ Γ full P h τ E N r)
    (hP : ∀ a, P' a → P a) (hN : N → N')
    (y : ∀ v h' τ', Good S Φ Γ full h' τ' → Keep P h τ h' τ' → v.Ok → (∀ a, v.Refs a → h'.Live a) →
      E (v.den τ') → Post S Φ Γ full P' h' τ' E' N' (f v h')) :
    Post S Φ Γ full P' h τ E' N' (r.bind f) := by
  cases r with
  | ok v h' =>
      have ⟨τ', g, k, v1, v2, e⟩ := x
      exact Post.before (k.weaken hP) (y v h' τ' g k v1 v2 e)
  | retry => exact x
  | outOfFuel => exact hN x
end

omit cmp in
theorem rootRefs_cons {r : Root d n} {rs : List (Root d n)} {a : Nat} :
    RootRefs (r :: rs) a ↔ r.Refs a ∨ RootRefs rs a := by
  constructor
  · rintro ⟨x, hx, ha⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl ha
    · exact .inr ⟨x, hx, ha⟩
  · rintro (ha | ⟨x, hx, ha⟩)
    · exact ⟨r, List.mem_cons_self .., ha⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, ha⟩

/-! ## Rules on terms -/

omit cmp in
theorem den_nil (τ : Nat → Tm d n) (t : Tm d n) : (Clo.of (k := 0) t .nil).den τ = t := Tm.tsubst_id t

omit cmp in
theorem isLam_isConst {t : Tm d n} (h : isLam t = true ∨ ∃ b, t = .plam b) : isConst t = false := by
  rcases h with h | ⟨b, rfl⟩
  · cases t <;> first | rfl | cases h
  · rfl

theorem ofTm_good {h : Table d n} {τ : Nat → Tm d n} (g : Good S Φ Γ full h τ) (t : Tm d n) :
    ∃ τ', Good S Φ Γ full (Val.ofTm t h).2 τ' ∧ Ext h τ (Val.ofTm t h).2 τ' ∧ (Val.ofTm t h).1.Ok ∧
      (∀ a, (Val.ofTm t h).1.Refs a → (Val.ofTm t h).2.Live a) ∧ (Val.ofTm t h).1.den τ' = t := by
  have part : ∀ {h : Table d n} {τ : Nat → Tm d n}, Good S Φ Γ full h τ → ∀ a : Tm d n,
      Added S Φ Γ full h τ (h.delay (k := 0) a .nil) a := fun g a => by
    have := g.ok.delay (k := 0) a .nil fun _ h => h.elim
    rwa [show a.tsubst (Env.sub _ (.nil : Env d n 0)) = a from Tm.tsubst_id a] at this
  unfold Val.ofTm
  split
  · exact ⟨τ, g, .refl, .inl rfl, fun _ h => h.elim, den_nil τ _⟩
  · exact ⟨τ, g, .refl, .inr ⟨_, rfl⟩, fun _ h => h.elim, den_nil τ _⟩
  · rename_i op a
    split
    · obtain ⟨τ', o, k, m, e, l⟩ := part g a
      exact ⟨τ', ⟨o, m.trans g.none⟩, k, trivial, l, congrArg _ e⟩
    · exact ⟨τ, g, .refl, rfl, fun _ h => h.elim, rfl⟩
  · rename_i op a b
    split
    · obtain ⟨τ₁, o₁, k₁, m₁, e₁, l₁⟩ := part g a
      obtain ⟨τ₂, o₂, k₂, m₂, e₂, l₂⟩ := part ⟨o₁, m₁.trans g.none⟩ b
      refine ⟨τ₂, ⟨o₂, m₂.trans (m₁.trans g.none)⟩, k₁.trans k₂, trivial, ?_, ?_⟩
      · rintro x (hx | hx)
        · exact (k₂ x trivial (l₁ x hx)).1
        · exact l₂ x hx
      · exact congr (congrArg _ ((Arg.den_congr _ fun x hx => (k₂ x trivial (l₁ x hx)).2).trans e₁)) e₂
    · exact ⟨τ, g, .refl, rfl, fun _ h => h.elim, rfl⟩
  · rename_i h1 _ _ _
    refine ⟨τ, g, .refl, ?_, fun _ h => h.elim, rfl⟩
    show isLam t = false
    cases t <;> first | rfl | exact (h1 _ _ rfl).elim

theorem rule_post {P : Nat → Prop} {h : Table d n} {τ : Nat → Tm d n} {E : Tm d n → Prop} {N : Prop}
    (ok : h.Ok S Φ Γ full τ) (hf : h.missing ≠ [] → full = false) {r : Unit → CheckOutcome (Tm d n)}
    (hr : h.missing = [] → (∀ t, r () = .ok t → E t) ∧ ((∀ t, r () ≠ .ok t) → N)) :
    Post S Φ Γ full P h τ E N (rule h r) := by
  unfold rule
  split
  · rename_i hm
    have ⟨hE, hN⟩ := hr hm
    split
    · rename_i t e
      obtain ⟨τ', g, k, v1, v2, hd⟩ := ofTm_good ⟨ok, hm⟩ t
      exact ⟨τ', g, k.keep, v1, v2, (congrArg E hd).mpr (hE t e)⟩
    · rename_i e; exact hN fun t h => by rw [e] at h; cases h
    · rename_i e; exact hN fun t h => by rw [e] at h; cases h
  · rename_i hm; exact hf hm

theorem Reads.missing_full {α : Type} {h : Table d n} {τ : Nat → Tm d n} {r : α × Table d n} {Q : α → Prop}
    (x : Reads S Φ Γ full τ h r Q) (hm : h.missing = []) : r.2.missing ≠ [] → full = false := fun h => by
  cases full with
  | false => rfl
  | true => exact absurd (x.full rfl hm) h

/-! ## Definitions -/

section
variable {f : Nat} {ev : Ev d n} (hev : EvOk S Φ Γ full f ev)
include hev

theorem unfold_post (c : DeclId) (ls : List Lvl) {rs : List (Root d n)} {h : Table d n} {τ : Nat → Tm d n}
    (g : Good S Φ Γ full h τ) (hl : ∀ a, RootRefs rs a → h.Live a) :
    Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ true (.const c ls)) (NoAns S Φ Γ (f + 1) true (.const c ls))
      (unfold ev S c ls rs h) := by
  unfold unfold
  split
  · rename_i v e
    have ⟨h1, h2, h3⟩ := g.ok.getDef e
    exact ⟨τ, g, .refl, h1, h3, h2⟩
  · have stuck : (∀ F, Kernel.whnfTm (F + 1) true S Φ Γ (.const c ls) = .ok (.const c ls)) →
        Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ true (.const c ls))
          (NoAns S Φ Γ (f + 1) true (.const c ls)) (.ok (.tm (.const c ls)) h) := fun e =>
      ⟨τ, g, .refl, rfl, fun _ h => h.elim, 1, e 0⟩
    split
    · rename_i ty body k e
      split
      · rename_i hk
        have step : ∀ F, Kernel.whnfTm (F + 1) true S Φ Γ (.const c ls) =
            Kernel.whnfTm F true S Φ Γ (body.lsubst ls).closedShiftFast := fun F => by
          rw [Kernel.whnfTm]; simp only [stepTm, e, hk, ↓reduceIte]
        have hv : ∀ x, (body.lsubst ls).closedShiftFast (d := d) (n := n) = .var x → ¬ x.val < 0 :=
          fun _ _ => Nat.not_lt_zero _
        have := hev true (.clo (.of (k := 0) (body.lsubst ls).closedShiftFast .nil)) rs h τ g hv
          (fun _ h => h.elim) hl
        simp only [Code.den, den_nil] at this
        refine this.bind (fun _ h => h) (fun hn r hr => hn r (by rwa [step] at hr)) ?_
        intro v h' τ' g' k v1 v2 ⟨F, hF⟩
        have hE : Evals S Φ Γ true (.const c ls) (v.den τ') := ⟨F + 1, (step F).trans hF⟩
        exact ⟨τ', ⟨g'.ok.setDef c ls v1 hE v2, g'.none⟩, .refl, v1, v2, hE⟩
      · rename_i hk
        refine stuck fun F => ?_
        rw [Kernel.whnfTm]; simp only [stepTm, e, hk, ↓reduceIte]
    · rename_i hc
      refine stuck fun F => ?_
      rw [Kernel.whnfTm]
      simp only [stepTm, ↓reduceIte]

theorem finish_post (u : Bool) {v : Val d n} {t : Tm d n} {rs : List (Root d n)} {h : Table d n}
    {τ : Nat → Tm d n} (g : Good S Φ Γ full h τ) (hl : ∀ a, RootRefs rs a → h.Live a) (hv : v.Ok)
    (hvl : ∀ a, v.Refs a → h.Live a) (he : Evals S Φ Γ false t (v.den τ)) :
    Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u t) (NoAns S Φ Γ (f + 1) u t) (finish ev S u v rs h) := by
  obtain ⟨F, hF⟩ := he
  unfold finish
  split
  · rename_i c ls
    refine (unfold_post hev c ls g hl).imp ?_ ?_
    · rintro r ⟨G, hG⟩
      exact whnfTm_unfold F hF (.inr ⟨rfl, hG⟩)
    · intro hn r hr
      obtain ⟨r', h1, h2⟩ := whnfTm_folded _ hr
      cases Evals.unique ⟨F, hF⟩ ⟨_, h1⟩
      rcases h2 with ⟨h2, _⟩ | ⟨_, h2⟩
      · cases h2
      · exact hn r h2
  · rename_i hc
    refine ⟨τ, g, .refl, hv, hvl, ?_⟩
    cases u with
    | false => exact ⟨F, hF⟩
    | true =>
        have : isConst (v.den τ) = false := by
          cases v with
          | clo c =>
              have : isLam (c.den τ) = true ∨ ∃ b, c.den τ = .plam b := by
                rcases hv with h | ⟨b, h⟩
                · refine .inl ?_
                  rw [Clo.den, isLam_tsubst ?_ _]
                  · exact h
                  · cases e : c.t <;> first | rfl | (rw [e] at h; cases h)
                · exact .inr ⟨_, by rw [Clo.den, h]; rfl⟩
              exact isLam_isConst this
          | con1 => rfl
          | con2 => rfl
          | tm t => cases t <;> first | rfl | exact (hc _ _ rfl rfl).elim
        exact whnfTm_unfold F (G := 0) hF (.inl ⟨this, rfl⟩)

/-! ## Arguments -/

omit cmp hev in
/-- The argument is a cell that is not evaluated yet. -/
def Waiting (h : Table d n) (x : Arg d n) : Prop :=
  ∃ a s tm id, x = .ref a ∧ h.cells[a]? = some (.mk (.code s) none tm id)

theorem force_post (u : Bool) (x : Arg d n) {rs : List (Root d n)} {h : Table d n} {τ : Nat → Tm d n}
    (g : Good S Φ Γ full h τ) (hx : ∀ a, x.Refs a → h.Live a) (hl : ∀ a, RootRefs rs a → h.Live a) :
    Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (x.den τ))
      (NoAns S Φ Γ (f + 1) u (x.den τ) ∨ Waiting h x ∧ NoAns S Φ Γ f u (x.den τ)) (force ev S u x rs h) := by
  cases x with
  | atom t ht =>
      refine (finish_post hev u (v := .tm t) (t := t) g hl ?_ (fun _ h => h.elim) ⟨1, ?_⟩).imp
        (fun _ h => h) .inl
      · show isLam t = false
        cases t <;> first | rfl | cases ht
      · cases t with
        | leaf k => cases k <;> rfl
        | _ => first | rfl | cases ht
  | ref a =>
      obtain ⟨src, val, tm, id, e⟩ := hx a rfl
      have hc := g.ok.cells a _ _ _ _ e
      cases val with
      | some v =>
          have ⟨h1, h2, h3⟩ := hc.val v rfl
          simp only [force, e]
          exact (finish_post hev u g hl h1 h3 h2).imp (fun _ h => h) .inl
      | none =>
          cases src with
          | same => obtain ⟨_, h, _⟩ := hc.same rfl; cases h
          | gone => simp only [force, e]; exact (hc.gone rfl).1
          | code s =>
              have ⟨h1, h2, h3⟩ := hc.code s rfl
              simp only [force, e]
              have x := hev false s (.upd a :: rs) h τ g h1.ok h3 fun b hb => by
                rcases rootRefs_cons.mp hb with rfl | hb
                · exact hx _ rfl
                · exact hl b hb
              rw [h2] at x
              refine x.bind (fun b hb => rootRefs_cons.mpr (.inr hb))
                (fun hn => .inr ⟨⟨a, s, tm, id, rfl, e⟩, hn.of_folded⟩) ?_
              intro v h' τ' g' k v1 v2 he
              have ka := k a (rootRefs_cons.mpr (.inl rfl)) (hx a rfl)
              have kr : ∀ b, RootRefs rs b → h'.Live b := fun b hb =>
                (k b (rootRefs_cons.mpr (.inr hb)) (hl b hb)).1
              rw [← ka.2] at he
              have ok' := g'.ok.setVal a v1 he v2
              have live := h'.live_setVal a v
              have := finish_post hev u (rs := rs) ⟨ok', g'.none⟩ (fun b hb => (live b).2 (kr b hb)) v1
                (fun b hb => (live b).2 (v2 b hb)) he
              rw [ka.2] at this
              exact Post.before (h' := h'.setVal a v) (τ' := τ') (fun b _ hb => ⟨(live b).2 hb, rfl⟩)
                (this.imp (fun _ h => h) .inl)

theorem run_post (u : Bool) {k : Nat} (t : Tm d (n + k)) (ρ : Env d n k) {rs : List (Root d n)}
    {h : Table d n} {τ : Nat → Tm d n} (g : Good S Φ Γ full h τ)
    (ht : ∀ a, (Clo.of t ρ).Refs a → h.Live a) (hl : ∀ a, RootRefs rs a → h.Live a) :
    Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (t.tsubst (ρ.sub τ))) (NoAns S Φ Γ f u (t.tsubst (ρ.sub τ)))
      (run ev S u t ρ rs h) := by
  unfold run
  split
  · rename_i x
    split
    · rename_i hx
      rw [Tm.tsubst, show ρ.sub τ x = (ρ.get x.val hx).den τ from ρ.sub_lt τ x.val hx x.isLt]
      refine (force_post hev u _ g (fun a ha => ht a (ρ.refs_get _ _ hx ?_ ha)) hl).imp (fun _ h => h) ?_
      · simp only [Clo.of, Tm.used, Nat.zero_le, Nat.zero_add, hx, and_self, ↓reduceIte, Nat.sub_zero,
          Nat.one_shiftLeft, Nat.testBit_two_pow_self]
      · rintro (hn | ⟨_, hn⟩)
        · exact hn.mono (Nat.le_succ f)
        · exact hn
    · rename_i hx
      rw [Tm.tsubst, show ρ.sub τ x = .var ⟨x.val - k, by omega⟩ from ρ.sub_ge τ x.val hx x.isLt (by omega)]
      exact ⟨τ, g, .refl, rfl, fun _ h => h.elim, 1, rfl⟩
  · rename_i hv
    exact hev u (.clo (.of t ρ)) rs h τ g (fun x hx => (hv x hx).elim) ht hl

end

end Feijoa.Kernel.Shared
