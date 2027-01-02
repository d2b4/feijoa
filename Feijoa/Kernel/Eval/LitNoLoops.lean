import Feijoa.Kernel.Eval.LitArith
import Feijoa.Syntax.SameSubst

/-!
# The closed forms of before lose nothing (`Feijoa.Kernel.Eval.LitNoLoops`)

Until 2027-01 the checker computed the arguments of a subtraction or a division with `NoLoops.litArith`, which
knows no values of variables. `litCall?_noLoops`: `litArith` finds each number that it found. So a comparison that
was accepted is accepted (`Feijoa.Kernel.convTm_le`).

The proof follows both on one term. `NoLoops.litArith` has the numerals in the term itself, and `litArith` has the
values of the variables beside it (`Puts`).
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

variable {S : Sig} {d m n : Nat}

/-- `σ` puts numerals or variables in. -/
private def Small (σ : TSub d m n) : Prop := ∀ x, (∃ k, σ x = .natLit k) ∨ ∃ y, σ x = .var y

private theorem Small.lift {σ : TSub d m n} (h : Small σ) : Small (TSub.lift σ) := by
  refine Fin.cases (.inr ⟨0, rfl⟩) fun x => ?_
  rcases h x with ⟨k, h⟩ | ⟨y, h⟩
  · exact .inl ⟨k, congrArg Tm.tshift h⟩
  · exact .inr ⟨y.succ, congrArg Tm.tshift h⟩

/-- For each variable whose value is known, `σ` puts its numeral in, and for each other a variable. -/
private def Puts (ρ : NatEnv n) (σ : TSub d m n) : Prop :=
  ∀ x, (∃ k, ρ x = some k ∧ σ x = .natLit k) ∨ ∃ y, σ x = .var y

private theorem Puts.small {ρ : NatEnv n} {σ : TSub d m n} (h : Puts ρ σ) : Small σ := fun x =>
  (h x).imp (fun ⟨k, _, h⟩ => ⟨k, h⟩) id

private def pushLit (σ : TSub d m n) (k : Nat) : TSub d m (n + 1) := Fin.cases (.natLit k) σ

private theorem Puts.push {ρ : NatEnv n} {σ : TSub d m n} (h : Puts ρ σ) (k : Nat) : Puts (ρ.push k) (pushLit σ k) :=
  Fin.cases (.inl ⟨k, rfl, rfl⟩) h

/-! ## Shapes of terms under such a substitution -/

private theorem binOp_inv {σ : TSub d m n} (h : Small σ) {t : Tm d n} {op a b} (e : t.tsubst σ = .binOp op a b) :
    ∃ a' b', t = .binOp op a' b' ∧ a'.tsubst σ = a ∧ b'.tsubst σ = b := by
  cases t with
  | var x => rcases h x with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h.symm.trans e
  | binOp op' a' b' => cases e; exact ⟨a', b', rfl, rfl, rfl⟩
  | _ => cases e

private theorem unOp_inv {σ : TSub d m n} (h : Small σ) {t : Tm d n} {op a} (e : t.tsubst σ = .unOp op a) :
    ∃ a', t = .unOp op a' ∧ a'.tsubst σ = a := by
  cases t with
  | var x => rcases h x with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h.symm.trans e
  | unOp op' a' => cases e; exact ⟨a', rfl, rfl⟩
  | _ => cases e

private theorem const_inv {σ : TSub d m n} (h : Small σ) {t : Tm d n} {c ls} (e : t.tsubst σ = .const c ls) :
    t = .const c ls := by
  cases t with
  | var x => rcases h x with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h.symm.trans e
  | const _ _ => cases e; rfl
  | _ => cases e

private theorem var0_inv {σ : TSub d m n} (h : Small σ) {t : Tm d (n + 2)} (e : t.tsubst (TSub.lift2 σ) = .var 0) :
    t = .var 0 := by
  cases t with
  | var x =>
      revert e
      refine Fin.cases (fun _ => rfl) (fun x => Fin.cases (fun e => by cases e) (fun x e => ?_) x) x
      change (σ x).tshift.tshift = _ at e
      rcases h x with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at e <;> cases e
  | _ => cases e

/-! ## What is recognized in a term, and in the term with the numerals -/

private theorem succ_var0_iff {σ : TSub d m n} (h : Small σ) {s : Tm d (n + 2)} :
    s.tsubst (TSub.lift2 σ) = .succ (.var 0) ↔ s = .succ (.var 0) := by
  constructor
  · intro e
    obtain ⟨u, rfl, hu⟩ := unOp_inv h.lift.lift e
    exact congrArg Tm.succ (var0_inv h hu)
  · rintro rfl; rfl

private theorem subArg?_tsubst {σ : TSub d m n} (h : Small σ) (f : Tm d n) :
    subArg? S (f.tsubst σ) = (subArg? S f).map (Tm.tsubst σ) := by
  cases e : subArg? S f with
  | some x => exact subArg_tsubst σ e
  | none =>
      cases e' : subArg? S (f.tsubst σ) with
      | none => rfl
      | some x =>
          obtain ⟨c, ls, hf, hc⟩ := subArg_spec e'
          obtain ⟨g, a, rfl, hg, _⟩ := binOp_inv h hf
          cases const_inv h hg
          simp only [subArg?, hc, Tm.beqFast_eq, decide_true, ↓reduceIte] at e
          cases e

private theorem divModArgs?_tsubst {σ : TSub d m n} (h : Small σ) (p : Tm d n) :
    divModArgs? S (p.tsubst σ) = (divModArgs? S p).map fun p =>
      (p.1.tsubst σ, p.2.1.tsubst σ, p.2.2.1.tsubst σ, p.2.2.2.tsubst σ) := by
  cases e : divModArgs? S p with
  | some x => obtain ⟨x, y, q, u⟩ := x; exact divModArgs_tsubst σ e
  | none =>
      cases e' : divModArgs? S (p.tsubst σ) with
      | none => rfl
      | some x =>
          obtain ⟨x, y, q, u⟩ := x
          obtain ⟨c, ls, hf, hc⟩ := divModArgs_spec e'
          obtain ⟨g, a, rfl, hg, _⟩ := binOp_inv h hf
          obtain ⟨g, a, rfl, hg, _⟩ := binOp_inv h hg
          obtain ⟨g, a, rfl, hg, _⟩ := binOp_inv h hg
          obtain ⟨g, a, rfl, hg, _⟩ := binOp_inv h hg
          cases const_inv h hg
          simp only [divModArgs?, hc, Tm.beqFast_eq, decide_true, ↓reduceIte] at e
          cases e

private theorem litStepOp?_tsubst {σ : TSub d m n} (h : Small σ) (s : Tm d (n + 2)) :
    litStepOp? S (s.tsubst (TSub.lift2 σ)) = (litStepOp? S s).map fun p => (p.1, p.2.tsubst σ) := by
  cases e : litStepOp? S s with
  | some p => obtain ⟨op, a⟩ := p; exact litStepOp_tsubst σ e
  | none =>
      cases e' : litStepOp? S (s.tsubst (TSub.lift2 σ)) with
      | none => rfl
      | some p =>
          obtain ⟨op, a⟩ := p
          obtain ⟨c, ls, hc, hs⟩ := litStepOp_spec e'
          obtain ⟨g, x, rfl, hg, hx⟩ := binOp_inv h.lift.lift hs
          obtain ⟨g, a', rfl, hg, ha⟩ := binOp_inv h.lift.lift hg
          cases const_inv h.lift.lift hg
          cases var0_inv h hx
          -- The number does not read the two variables, since with them replaced it is `a` in any case.
          have hu (u v : Tm d m) : a'.tsubst (TSub.comp (TSub.pair2 u v) (TSub.lift2 σ)) = a := by
            rw [← Tm.tsubst_comp]; exact (congrArg _ ha).trans <| tsubst2_shift2 a u v
          have ha' := Tm.tshift2_of_same (s := a') (fun h => by cases h) (fun h => by cases h)
            ((hu .zero .zero).trans (hu .tt .tt).symm) .zero .zero
          have hl : litStepOp? S (.app (.app (.const c ls) a') (.var 0)) = (unshift2? a').map (op, ·) := by
            change (match litOp? S c ls with
              | some op => (unshift2? a').map (op, ·)
              | none => none) = _
            rw [hc]
          rw [hl, ← ha', unshift2_tshift2] at e
          cases e

private theorem unshift1_tshift (t : Tm d n) : unshift1? t.tshift = some t := by
  unfold unshift1?
  dsimp only
  unfold_fast
  have h : t.tshift.tsubst (TSub.single .zero) = t := Tm.tsubst1_tshift t .zero
  rw [h, Tm.beqFast_eq]
  simp only [decide_true, ↓reduceIte]

/-! ## The numbers that are found -/

/-- What `o` gives, `o'` gives with as many steps left. -/
private def Gives (o o' : Option (Nat × Nat)) : Prop := ∀ v b, o = some (v, b) → ∃ b', b ≤ b' ∧ o' = some (v, b')

private theorem Gives.none {o : Option (Nat × Nat)} : Gives .none o := fun _ _ h => by cases h

private theorem Gives.some {v b b' : Nat} (h : b ≤ b') : Gives (.some (v, b)) (.some (v, b')) :=
  fun _ _ e => by cases e; exact ⟨b', h, rfl⟩

private theorem Gives.pay {v c b b' : Nat} (h : b ≤ b') : Gives (arithPay v c b) (arithPay v c b') := by
  unfold arithPay
  split
  · rw [ite_eq_left (by omega)]; exact .some (by omega)
  · exact .none

private theorem Gives.and_then {o o' : Option (Nat × Nat)} {k k' : Nat → Nat → Option (Nat × Nat)} (h : Gives o o')
    (hk : ∀ v b b', b ≤ b' → Gives (k v b) (k' v b')) : Gives (arithThen o k) (arithThen o' k') := by
  cases o with
  | none => exact .none
  | some p =>
      obtain ⟨b', hb, e⟩ := h p.1 p.2 rfl
      rw [e]; exact hk _ _ _ hb

/-- `ev` finds with the values of the variables what `ev₀` finds in the term with the numerals. -/
private def Finds (ev₀ : {n : Nat} → Nat → Nat → Tm d n → Option (Nat × Nat)) (ev : ArithEval d) : Prop :=
  ∀ {m n : Nat} {ρ : NatEnv n} {σ : TSub d m n}, Puts ρ σ → ∀ (w : Nat) {b b' : Nat}, b ≤ b' → ∀ t : Tm d n,
    Gives (ev₀ w b (t.tsubst σ)) (ev w b' ρ t)

section
variable {ev₀ : {n : Nat} → Nat → Nat → Tm d n → Option (Nat × Nat)} {ev : ArithEval d} (hev : Finds ev₀ ev)
  {ρ : NatEnv n} {σ : TSub d m n} (hσ : Puts ρ σ)
include hev hσ

private theorem Gives.cond {c : Prop} [Decidable c] (w : Nat) (t : Tm d n) {b b' : Nat} (hb : b ≤ b')
    {k k' : Nat → Nat → Option (Nat × Nat)} (hk : ∀ v b b', b ≤ b' → Gives (k v b) (k' v b')) :
    Gives (arithIf c (ev₀ w) (t.tsubst σ) b k) (arithIf c (ev w · ρ) t b' k') := by
  unfold arithIf
  split
  · exact (hev hσ w hb t).and_then hk
  · exact hk _ _ _ hb

private theorem litArithDivMod_finds (p : Tm d n) (fst : Bool) (w : Nat) {b b' : Nat} (hb : b ≤ b') :
    Gives (NoLoops.litArithDivMod S ev₀ (p.tsubst σ) fst w b) (litArithDivMod S ev ρ p fst w b') := by
  unfold NoLoops.litArithDivMod litArithDivMod
  rw [divModArgs?_tsubst hσ.small]
  cases divModArgs? S p with
  | none => exact .none
  | some p =>
      obtain ⟨x, y, q, u⟩ := p
      refine (hev hσ w hb x).and_then fun xv _ _ hb => ?_
      refine Gives.cond hev hσ _ u hb fun uv _ _ hb => ?_
      refine Gives.cond hev hσ _ y hb fun yv _ _ hb => ?_
      exact Gives.cond hev hσ _ q hb fun qv _ _ hb => .some hb

private theorem litArithRec_finds (z : Tm d n) (s : Tm d (n + 2)) (m₀ : Tm d m) (w cnt : Nat) {b b' : Nat}
    (hb : b ≤ b') : Gives (NoLoops.litArithRec S (ev₀ w) (z.tsubst σ) (s.tsubst (TSub.lift2 σ)) m₀ w cnt b)
      (litArithRec S ev ρ z s w cnt b') := by
  cases cnt with
  | zero => exact hev hσ w hb z
  | succ k =>
      simp only [NoLoops.litArithRec, litArithRec, succ_var0_iff hσ.small, litStepOp?_tsubst hσ.small]
      split
      · exact (hev hσ w hb z).and_then fun _ _ _ hb => .pay hb
      · cases litStepOp? S s with
        | some p =>
            refine (hev hσ w hb z).and_then fun _ _ _ hb => (hev hσ w hb p.2).and_then fun _ _ _ hb => ?_
            split
            · rename_i h; rw [ite_eq_left ⟨h.1, Nat.le_trans h.2 hb⟩]; exact .some (by omega)
            · exact .none
        | none =>
            dsimp only [Option.map]
            unfold_fast
            split
            · rename_i h
              -- The step gives the same for two results of the recursion, so it does not read the result.
              have e := h.2
              rw [Tm.tsubst_comp, Tm.tsubst_comp] at e
              have hs := Tm.tshift_of_same (s := s) (fun h => by cases h) e .zero
              rw [← hs, unshift1_tshift]
              have h1 := hev (hσ.push k) w hb (s.tsubst1 .zero)
              have e1 : (s.tsubst1 .zero).tshift.tsubst (TSub.comp (TSub.pair2 (.natLit k) (.natLit 0)) (TSub.lift2 σ)) =
                  (s.tsubst1 .zero).tsubst (pushLit σ k) := by
                rw [Tm.tshift, Tm.tsubst_tren]
                refine congrArg (Tm.tsubst · _) (funext (Fin.cases rfl fun x => ?_))
                exact tsubst2_shift2 (σ x) _ _
              rw [Tm.tsubst_comp, e1]
              exact h1
            · exact .none

private theorem litArithStep_finds (w : Nat) {b b' : Nat} (hb : b ≤ b') (t : Tm d n) :
    Gives (NoLoops.litArithStep S ev₀ w b (t.tsubst σ)) (litArithStep S ev w b' ρ t) := by
  have hc (body : Tm 0 0) : Gives (ev₀ w b (body.closedShiftFast : Tm d m)) (ev w b' ρ body.closedShiftFast) := by
    have h := hev hσ w hb body.closedShift
    rwa [Tm.closedShift_tsubst, ← Tm.closedShiftFast_eq, ← Tm.closedShiftFast_eq] at h
  cases t with
  | var x =>
      rcases hσ x with ⟨k, hk, e⟩ | ⟨y, e⟩
      · change Gives (NoLoops.litArithStep S ev₀ w b (σ x)) ((ρ x).bind _)
        rw [e, hk]; exact .pay hb
      · change Gives (NoLoops.litArithStep S ev₀ w b (σ x)) _
        rw [e]; exact .none
  | leaf a => cases a <;> first | exact .none | exact .pay hb | exact .some hb
  | unOp op t =>
      cases op <;> first
        | exact .none
        | exact litArithDivMod_finds hev hσ t true w hb
        | exact litArithDivMod_finds hev hσ t false w hb
        | exact (hev hσ w hb t).and_then fun _ _ _ hb => .some hb
  | ann e _ => exact hev hσ w hb e
  | const c ls =>
      simp only [Tm.tsubst, NoLoops.litArithStep, litArithStep]
      cases constBody? S c ls <;> first | exact .none | exact hc _
  | natRec C z s t =>
      cases C with
      | leaf a =>
          cases a <;> first
            | exact .none
            | exact (hev hσ w hb t).and_then fun cnt _ _ hb => litArithRec_finds hev hσ z s _ w cnt hb
      | _ => exact .none
  | binOp op f y =>
      cases op with
      | app =>
          simp only [Tm.tsubst, NoLoops.litArithStep, litArithStep, subArg?_tsubst hσ.small]
          cases subArg? S f with
          | some x =>
              refine (hev hσ w hb x).and_then fun xv _ _ hb => ?_
              split
              · exact .some hb
              · exact (hev hσ w hb y).and_then fun _ _ _ hb => .some hb
          | none =>
              dsimp only [Option.map]
              split
              · rename_i hf
                obtain ⟨g, x, rfl, hg, rfl⟩ := binOp_inv hσ.small hf
                cases const_inv hσ.small hg
                dsimp only
                cases constBody? S _ _ with
                | none => exact .none
                | some body =>
                    have e : (body.closedShiftFast : Tm d m) = (body.closedShiftFast : Tm d n).tsubst σ := by
                      rw [Tm.closedShiftFast_eq, Tm.closedShiftFast_eq, Tm.closedShift_tsubst]
                    dsimp only
                    rw [e]
                    cases (body.closedShiftFast : Tm d n) with
                    | var x =>
                        change Gives (match σ x with | .lam .nat (.lam .nat t) => _ | _ => .none) _
                        rcases hσ.small x with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact .none
                    | lam A t => cases A with
                      | leaf a => cases a with
                        | nat => cases t with
                          | var x =>
                              change Gives (match Tm.lam .nat (TSub.lift σ x) with | .lam .nat (.lam .nat t) => _ | _ => .none) _
                              rcases hσ.small.lift x with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact .none
                          | lam A t => cases A with
                            | leaf a => cases a with
                              | nat =>
                                  dsimp only [Tm.tsubst, Ty.tsubst]
                                  unfold_fast
                                  have h := hev hσ w hb (t.tsubst2 x y)
                                  rw [Tm.tsubst2_tsubst] at h
                                  exact h
                              | _ => exact .none
                            | _ => exact .none
                          | _ => exact .none
                        | _ => exact .none
                      | _ => exact .none
                    | _ => exact .none
              · exact .none
      | _ => exact .none
  | _ => exact .none

end

private theorem litArith_finds (S : Sig) : ∀ g : Nat, Finds (NoLoops.litArith S (d := d) g) (litArith S g)
  | 0 => fun _ _ _ _ _ _ => .none
  | g + 1 => fun hσ w {b b'} hb t => by
      cases b with
      | zero => exact .none
      | succ b =>
          cases b' with
          | zero => cases hb
          | succ b' => exact litArithStep_finds (litArith_finds S g) hσ w (Nat.le_of_succ_le_succ hb) t

/-- **`litArith` finds each number that the evaluator before it found.** -/
theorem litCall?_noLoops (g : GlueWay) (h : HeadWay) (S : Sig) (t : Tm d n) {v : Nat}
    (e : litCall? (cmp := ⟨g, .noLoops, h⟩) S t = some v) : litCall? (cmp := ⟨g, .closed, h⟩) S t = some v := by
  simp only [litCall?] at e ⊢
  split at e
  · rename_i hc
    rw [ite_eq_left hc]
    obtain ⟨⟨v, b⟩, e1, rfl⟩ := Option.map_eq_some_iff.mp e
    have h := litArith_finds S arithDepth (ρ := .unknown) (σ := .id) (fun x => .inr ⟨x, rfl⟩) litDigits
      (b := NoLoops.arithSteps) (b' := arithSteps) (by decide) t
    rw [Tm.tsubst_id] at h
    obtain ⟨b', _, e⟩ := h v b e1
    rw [e]; rfl
  · cases e

/-- **What a closed form finds is the value of the call.** -/
theorem litCall_arith [cmp : GlueCmp] {t : Tm d n} {v : Nat} (h : litCall? S t = some v) : Arith S t v := by
  have key (g w) (h : litCall? (cmp := ⟨g, .closed, w⟩) S t = some v) : Arith S t v := by
    simp only [litCall?] at h
    split at h
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact litArith_arith _ hr
    · cases h
  obtain ⟨g, l, w⟩ := cmp
  cases l with
  | unrolled => cases h
  | noLoops => exact key g w (litCall?_noLoops g w S t h)
  | closed => exact key g w h

end Feijoa.Kernel
