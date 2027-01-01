import Feijoa.Kernel.Eval.LitPrim
import Feijoa.Kernel.Eval.Mono

/-!
# The Definitions Compute What `litArith` Computes (`Feijoa.Kernel.Eval.LitArith`)

`litArith` finds the value of a term built from arithmetic without unfolding a recursion. This file
proves that the value is right in two ways:

- `Arith.sound`: the term equals the numeral, by the typing and equality rules.
- `Arith.whnf`: the normalizer, which unfolds the definitions, goes to the same value. Its result is
  that numeral, or a successor of a term with the value one less.

The second is what makes the closed forms a pure gain: the evaluator without them can only stop with
the same number, or run out of fuel (`litAll_arith` in `Feijoa.Kernel.Eval.Lit`).

All proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Terms with an arithmetic value -/

/-- The recursion inside `sub`. -/
abbrev subRec {d n : Nat} (x : Tm d n) : Tm d n :=
  .natRec (.pi .nat .nat) (.lam .nat .zero) subStep x

/-- What `sub (succ x) y` unfolds to. -/
abbrev subMatch {d n : Nat} (x y : Tm d n) : Tm d n :=
  .natRec .nat (.succ x) (.app (subRec x).tshift.tshift (.var 1)) y

/-- `ArithE S ρ t v`: the arithmetic term `t` has the value `v`, if each variable `x` has the value `ρ x`.
    The first group of rules is what `litArith` follows. The last two are the terms that `sub` goes
    through when it is unfolded. -/
inductive ArithE (S : Sig) {d : Nat} : {n : Nat} → NatEnv n → Tm d n → Nat → Prop where
  | var {n : Nat} {ρ : NatEnv n} {x : Fin n} {v : Nat} : ρ x = some v → ArithE S ρ (.var x) v
  | natLit {n : Nat} {ρ : NatEnv n} (k : Nat) : ArithE S ρ (.natLit k) k
  | zero {n : Nat} {ρ : NatEnv n} : ArithE S ρ .zero 0
  | succ {n : Nat} {ρ : NatEnv n} {t : Tm d n} {v : Nat} : ArithE S ρ t v → ArithE S ρ (.succ t) (v + 1)
  | ann {n : Nat} {ρ : NatEnv n} {e : Tm d n} {A : Ty d n} {v : Nat} :
      ArithE S ρ e v → ArithE S ρ (.ann e A) v
  | const {n : Nat} {ρ : NatEnv n} {c : DeclId} {ls : List Lvl} {b : Tm 0 0} {v : Nat} :
      constBody? S c ls = some b → ArithE S ρ b.closedShift v → ArithE S ρ (.const c ls) v
  | call1 {n : Nat} {ρ : NatEnv n} {c : DeclId} {ls : List Lvl} {b : Tm 0 0} {t : Tm d (n + 1)}
      {x : Tm d n} {v : Nat} :
      constBody? S c ls = some b → b.closedShift = (.lam .nat t : Tm d n) →
      ArithE S ρ (t.tsubst1 x) v → ArithE S ρ (.app (.const c ls) x) v
  | call2 {n : Nat} {ρ : NatEnv n} {c : DeclId} {ls : List Lvl} {b : Tm 0 0} {t : Tm d (n + 2)}
      {x y : Tm d n} {v : Nat} :
      constBody? S c ls = some b → b.closedShift = (.lam .nat (.lam .nat t) : Tm d n) →
      ArithE S ρ (t.tsubst2 x y) v → ArithE S ρ (.app (.app (.const c ls) x) y) v
  | recZero {n : Nat} {ρ : NatEnv n} {z m : Tm d n} {s : Tm d (n + 2)} {r : Nat} :
      ArithE S ρ m 0 → ArithE S ρ z r → ArithE S ρ (.natRec .nat z s m) r
  | recSucc {n : Nat} {ρ : NatEnv n} {z m : Tm d n} {r k : Nat} :
      ArithE S ρ m k → ArithE S ρ z r → ArithE S ρ (.natRec .nat z (.succ (.var 0)) m) (r + k)
  | recOp {n : Nat} {ρ : NatEnv n} {z m a : Tm d n} {s : Tm d (n + 2)} {op : LitOp} {r k av : Nat} :
      litStepOp? S s = some (op, a) → ArithE S ρ m k → ArithE S ρ z r → ArithE S ρ a av →
      ArithE S ρ (.natRec .nat z s m) (op.iter av k r)
  | recConst {n : Nat} {ρ : NatEnv n} {z m : Tm d n} {t : Tm d (n + 1)} {k v : Nat} :
      ArithE S ρ m (k + 1) → ArithE S (ρ.push k) t v → ArithE S ρ (.natRec .nat z t.tshift m) v
  | recIter {n : Nat} {ρ : NatEnv n} {z m : Tm d n} {s : Tm d (n + 2)} {k : Nat} (g : Nat → Nat) :
      ArithE S ρ m k → ArithE S ρ z (g 0) →
      (∀ i, i < k → ArithE S ((ρ.push i).push (g i)) s (g (i + 1))) →
      ArithE S ρ (.natRec .nat z s m) (g k)
  | sub {n : Nat} {ρ : NatEnv n} {f x y : Tm d n} {xv yv : Nat} :
      subArg? S f = some x → ArithE S ρ x xv → (xv ≠ 0 → ArithE S ρ y yv) →
      ArithE S ρ (.app f y) (xv - yv)
  | divModFst {n : Nat} {ρ : NatEnv n} {p x y q u : Tm d n} {xv yv qv uv : Nat} :
      divModArgs? S p = some (x, y, q, u) → ArithE S ρ x xv → (xv ≠ 0 → ArithE S ρ u uv) →
      (uv + 1 < xv → ArithE S ρ y yv) → ArithE S ρ q qv → ArithE S ρ (.fst p) (divModQuot xv yv qv uv)
  | divModSnd {n : Nat} {ρ : NatEnv n} {p x y q u : Tm d n} {xv yv uv : Nat} :
      divModArgs? S p = some (x, y, q, u) → ArithE S ρ x xv → ArithE S ρ u uv →
      (uv < xv → ArithE S ρ y yv) → ArithE S ρ (.snd p) (divModRest xv yv uv)
  | subRec {n : Nat} {ρ : NatEnv n} {x y : Tm d n} {xv yv : Nat} :
      ArithE S ρ x xv → (xv ≠ 0 → ArithE S ρ y yv) → ArithE S ρ (.app (subRec x) y) (xv - yv)
  | subMatch {n : Nat} {ρ : NatEnv n} {x y : Tm d n} {xv yv : Nat} :
      ArithE S ρ x xv → ArithE S ρ y yv → ArithE S ρ (subMatch x y) (xv + 1 - yv)

/-- `Arith S t v`: the arithmetic term `t` has the value `v`, whatever its variables stand for. -/
abbrev Arith (S : Sig) {d n : Nat} (t : Tm d n) (v : Nat) : Prop := ArithE S .unknown t v

section LitArith

variable {S : Sig} {d n : Nat}

theorem arithThen_some {o : Option (Nat × Nat)} {k : Nat → Nat → Option (Nat × Nat)} {r : Nat × Nat}
    (h : arithThen o k = some r) : ∃ v b, o = some (v, b) ∧ k v b = some r := by
  match o, h with
  | some (v, b), h => exact ⟨v, b, rfl, h⟩

theorem arithIter_some {step : Nat → Nat → Nat → Option (Nat × Nat)} : ∀ {k i r b : Nat} {o : Nat × Nat},
    arithIter step k i r b = some o → ∃ g : Nat → Nat, g 0 = r ∧ g k = o.1 ∧
      ∀ j, j < k → ∃ b o, step (i + j) (g j) b = some o ∧ o.1 = g (j + 1)
  | 0, _, r, _, _, h => by cases h; exact ⟨fun _ => r, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, i, r, b, o, h => by
      obtain ⟨v, b1, h1, h⟩ := arithThen_some h
      obtain ⟨g, h0, hk, hg⟩ := arithIter_some h
      refine ⟨fun j => j.casesOn r g, rfl, hk, fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨b, _, h1, h0.symm⟩
      | succ j =>
          obtain ⟨b, o, hb, ho⟩ := hg j (by omega)
          exact ⟨b, o, by rw [← hb, show i + (j + 1) = i + 1 + j by omega], ho⟩

theorem unshift1_spec {s : Tm d (n + 1)} {t : Tm d n} (h : unshift1? s = some t) : s = t.tshift := by
  unfold unshift1? at h
  dsimp only at h
  split at h
  · rename_i heq; cases h
    rw [Tm.tshiftFast_eq] at heq
    exact (eq_of_beqFast heq).symm
  · cases h

/-- What `litArith` finds at one level is right. -/
def EvalArith (S : Sig) {d : Nat} (ev : ArithEval d) : Prop :=
  ∀ {w b n : Nat} {ρ : NatEnv n} {t : Tm d n} {r : Nat × Nat}, ev w b ρ t = some r → ArithE S ρ t r.1

private theorem litArithRec_arith {ev : ArithEval d} (hev : EvalArith S ev) {ρ : NatEnv n}
    {z m : Tm d n} {s : Tm d (n + 2)} {w cnt b : Nat} {r : Nat × Nat} (hm : ArithE S ρ m cnt)
    (h : litArithRec S ev ρ z s w cnt b = some r) : ArithE S ρ (.natRec .nat z s m) r.1 := by
  unfold litArithRec at h
  split at h
  · exact .recZero hm (hev h)
  · rename_i k
    split at h
    · rename_i hs
      subst hs
      obtain ⟨zv, b1, hz, h⟩ := arithThen_some h
      unfold arithPay at h
      split at h
      · cases h; exact .recSucc hm (hev hz)
      · cases h
    · split at h
      · rename_i op a hop
        obtain ⟨zv, b1, hz, h⟩ := arithThen_some h
        obtain ⟨av, b2, ha, h⟩ := arithThen_some h
        split at h
        · cases h; exact .recOp hop hm (hev hz) (hev ha)
        · cases h
      · split at h
        · rename_i t ht
          rw [unshift1_spec ht]
          exact .recConst hm (hev h)
        · obtain ⟨zv, b1, hz, h⟩ := arithThen_some h
          obtain ⟨g, h0, hk, hg⟩ := arithIter_some h
          rw [← hk]
          refine .recIter g hm (h0 ▸ hev hz) fun i hi => ?_
          obtain ⟨b, o, hb, ho⟩ := hg i hi
          rw [Nat.zero_add] at hb
          exact ho ▸ hev hb

theorem arithIf_some {c : Prop} [Decidable c] {ρ : NatEnv n} {ev : Nat → Tm d n → Option (Nat × Nat)}
    (hev : ∀ {b t r}, ev b t = some r → ArithE S ρ t r.1) {t : Tm d n} {b : Nat}
    {k : Nat → Nat → Option (Nat × Nat)} {r : Nat × Nat} (h : arithIf c ev t b k = some r) :
    ∃ v b, (c → ArithE S ρ t v) ∧ k v b = some r := by
  unfold arithIf at h
  split at h
  · obtain ⟨v, b, ht, h⟩ := arithThen_some h
    exact ⟨v, b, fun _ => hev ht, h⟩
  · rename_i hc
    exact ⟨0, b, fun h => absurd h hc, h⟩

private theorem litArithDivMod_arith {ev : ArithEval d} (hev : EvalArith S ev) {ρ : NatEnv n}
    {p : Tm d n} {fst : Bool} {w b : Nat} {r : Nat × Nat}
    (h : litArithDivMod S ev ρ p fst w b = some r) :
    ∃ x y q u xv yv qv uv, divModArgs? S p = some (x, y, q, u) ∧ ArithE S ρ x xv ∧
      (xv ≠ 0 ∨ fst = false → ArithE S ρ u uv) ∧
      (uv < xv ∧ (uv + 1 < xv ∨ fst = false) → ArithE S ρ y yv) ∧ (fst = true → ArithE S ρ q qv) ∧
      r.1 = if fst then divModQuot xv yv qv uv else divModRest xv yv uv := by
  unfold litArithDivMod at h
  split at h
  · rename_i x y q u hp
    obtain ⟨xv, _, hx, h⟩ := arithThen_some h
    obtain ⟨uv, _, hu, h⟩ := arithIf_some (fun h => hev h) h
    obtain ⟨yv, _, hy, h⟩ := arithIf_some (fun h => hev h) h
    obtain ⟨qv, _, hq, h⟩ := arithIf_some (fun h => hev h) h
    cases h
    exact ⟨x, y, q, u, xv, yv, qv, uv, hp, hev hx, hu, hy, hq, rfl⟩
  · cases h

private theorem litArithStep_arith {ev : ArithEval d} (hev : EvalArith S ev) {w b : Nat} {ρ : NatEnv n}
    {t : Tm d n} {r : Nat × Nat} (h : litArithStep S ev w b ρ t = some r) : ArithE S ρ t r.1 := by
  unfold litArithStep at h
  split at h
  · obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
    unfold arithPay at h
    split at h
    · cases h; exact .var hk
    · cases h
  · unfold arithPay at h
    split at h
    · cases h; exact .natLit _
    · cases h
  · cases h; exact .zero
  · obtain ⟨v, _, ht, h⟩ := arithThen_some h
    cases h; exact .succ (hev ht)
  · exact .ann (hev h)
  · split at h
    · rename_i hc
      rw [Tm.closedShiftFast_eq] at h
      exact .const hc (hev h)
    · cases h
  · obtain ⟨cnt, _, hm, h⟩ := arithThen_some h
    exact litArithRec_arith hev (hev hm) h
  · rename_i f y
    split at h
    · rename_i x hx
      obtain ⟨xv, _, hxv, h⟩ := arithThen_some h
      split at h
      · rename_i h0
        cases h
        have := ArithE.sub (yv := 0) (y := y) hx (hev hxv) (fun hne => absurd h0 hne)
        rwa [h0] at this
      · obtain ⟨yv, _, hyv, h⟩ := arithThen_some h
        cases h
        exact .sub hx (hev hxv) (fun _ => hev hyv)
    · split at h
      · split at h
        · rename_i hc
          split at h
          · rename_i t hb
            rw [Tm.closedShiftFast_eq] at hb
            unfold_fast at h
            exact .call1 hc hb (hev h)
          · cases h
        · cases h
      · split at h
        · rename_i hc
          split at h
          · rename_i t hb
            rw [Tm.closedShiftFast_eq] at hb
            unfold_fast at h
            exact .call2 hc hb (hev h)
          · cases h
        · cases h
      · cases h
  · obtain ⟨_, _, _, _, _, _, _, _, hp, hx, hu, hy, hq, hr⟩ := litArithDivMod_arith hev h
    rw [hr]
    exact .divModFst hp hx (fun h0 => hu (.inl h0)) (fun h0 => hy ⟨by omega, .inl h0⟩) (hq rfl)
  · obtain ⟨_, _, _, _, _, _, _, _, hp, hx, hu, hy, _, hr⟩ := litArithDivMod_arith hev h
    rw [hr]
    exact .divModSnd hp hx (hu (.inr rfl)) (fun h0 => hy ⟨h0, .inr rfl⟩)
  · cases h

theorem litArith_arith : ∀ g : Nat, EvalArith S (litArith S (d := d) g)
  | 0 => fun h => by cases h
  | g + 1 => by
      rename_i w b n ρ t r
      intro h
      cases b with
      | zero => cases h
      | succ b => exact litArithStep_arith (ev := litArith S g) (litArith_arith g) h

theorem litCall_arith [cmp : GlueCmp] {t : Tm d n} {v : Nat} (h : litCall? S t = some v) :
    Arith S t v := by
  unfold litCall? at h
  split at h
  · cases h
  · split at h
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact litArith_arith _ hr
    · cases h

/-! ## 2. The value is right by the rules -/

/-- Subtraction inside its definition, from the values of both arguments. -/
private theorem subRec_sound (hSig : SigWf S) {Φ : FaceCtx d} {Γ : Ctx d n} {x y : Tm d n}
    {xv yv : Nat} (h : HasType S Φ Γ (.app (subRec x) y) .nat)
    (hx : TmEq S Φ Γ x (.natLit xv) .nat) (hy : xv ≠ 0 → TmEq S Φ Γ y (.natLit yv) .nat) :
    TmEq S Φ Γ (.app (subRec x) y) (.natLit (xv - yv)) .nat := by
  have h1 := app_fun_step hSig h fun hF => natRec_scrut_any hSig hF hx
  exact h1.trans (natRec_sub_sound hSig xv (h1.hasTypes hSig).2 hy)

private theorem subRec_args (hSig : SigWf S) {Φ : FaceCtx d} {Γ : Ctx d n} {x y : Tm d n}
    (h : HasType S Φ Γ (.app (subRec x) y) .nat) : HasType S Φ Γ x .nat ∧ HasType S Φ Γ y .nat := by
  obtain ⟨A, B, hF, hy, _⟩ := h.inv_app hSig
  obtain ⟨_, _, _, hx, hT⟩ := hF.inv_natRec hSig
  have hT : TyEq S Φ Γ (.pi .nat .nat) (.pi A B) := hT
  exact ⟨hx, .conv hy (hT.pi_inj hSig).1.sym⟩

theorem subMatch_step (x u v : Tm d n) :
    (Tm.app (subRec x).tshift.tshift (.var 1) : Tm d (n + 2)).tsubst2 u v = .app (subRec x) u := by
  change Tm.app ((subRec x).tshift.tshift.tsubst2 _ _) _ = _
  rw [tsubst2_shift2]; rfl

theorem unshift2_tshift2 (a : Tm d n) : unshift2? a.tshift.tshift = some a := by
  unfold unshift2?
  dsimp only
  unfold_fast
  have h : a.tshift.tshift.tsubst (TSub.pair2 .zero .zero) = a := tsubst2_shift2 a .zero .zero
  rw [h, Tm.beqFast_eq]
  simp only [decide_true, ↓reduceIte]

/-! ### Substitution -/

theorem subArg_tsubst {m : Nat} (σ : TSub d m n) {f x : Tm d n} (h : subArg? S f = some x) :
    subArg? S (f.tsubst σ) = some (x.tsubst σ) := by
  obtain ⟨c, ls, rfl, hc⟩ := subArg_spec h
  simp only [Tm.tsubst, subArg?, hc, Tm.beqFast_eq, decide_true, ↓reduceIte]

theorem divModArgs_tsubst {m : Nat} (σ : TSub d m n) {p x y q u : Tm d n}
    (h : divModArgs? S p = some (x, y, q, u)) :
    divModArgs? S (p.tsubst σ) = some (x.tsubst σ, y.tsubst σ, q.tsubst σ, u.tsubst σ) := by
  obtain ⟨c, ls, rfl, hc⟩ := divModArgs_spec h
  simp only [Tm.tsubst, divModArgs?, hc, Tm.beqFast_eq, decide_true, ↓reduceIte]

theorem litStepOp_tsubst {m : Nat} (σ : TSub d m n) {s : Tm d (n + 2)} {op : LitOp} {a : Tm d n}
    (h : litStepOp? S s = some (op, a)) :
    litStepOp? S (s.tsubst (TSub.lift2 σ)) = some (op, a.tsubst σ) := by
  obtain ⟨c, ls, hc, rfl⟩ := litStepOp_spec h
  have h0 : (Tm.app (.app (.const c ls) a.tshift.tshift) (.var 0) : Tm d (n + 2)).tsubst (TSub.lift2 σ) =
      .app (.app (.const c ls) (a.tsubst σ).tshift.tshift) (.var 0) := by
    simp only [Tm.tsubst, tshift2_tsubst_lift2]; rfl
  rw [h0]
  change (match litOp? S c ls with
    | some op => (unshift2? (a.tsubst σ).tshift.tshift).map (op, ·)
    | none => none) = _
  rw [hc, unshift2_tshift2]
  rfl

theorem subRec_tsubst {m : Nat} (σ : TSub d m n) (x : Tm d n) :
    (subRec x).tsubst σ = subRec (x.tsubst σ) := rfl

theorem subMatch_tsubst {m : Nat} (σ : TSub d m n) (x y : Tm d n) :
    (subMatch x y).tsubst σ = subMatch (x.tsubst σ) (y.tsubst σ) := by
  change Tm.natRec .nat (.succ (x.tsubst σ))
    (.app ((subRec x).tshift.tshift.tsubst (TSub.lift2 σ)) (.var 1)) (y.tsubst σ) = _
  rw [tshift2_tsubst_lift2]; rfl

/-- A term keeps its value if its variables are replaced by terms that have the values of the variables.
    `G` says which replacements are meant. -/
private theorem ArithE.tsubst_of {G : ∀ {n m : Nat}, NatEnv n → NatEnv m → TSub d m n → Prop}
    (hvar : ∀ {n m : Nat} {ρ : NatEnv n} {ρ' : NatEnv m} {σ : TSub d m n}, G ρ ρ' σ →
      ∀ x v, ρ x = some v → ArithE S ρ' (σ x) v)
    (hlift : ∀ {n m : Nat} {ρ : NatEnv n} {ρ' : NatEnv m} {σ : TSub d m n}, G ρ ρ' σ →
      ∀ k, G (ρ.push k) (ρ'.push k) (TSub.lift σ))
    {ρ : NatEnv n} {t : Tm d n} {v : Nat} (h : ArithE S ρ t v) :
    ∀ {m : Nat} {ρ' : NatEnv m} {σ : TSub d m n}, G ρ ρ' σ → ArithE S ρ' (t.tsubst σ) v := by
  induction h with
  | var hx => exact fun hG => hvar hG _ _ hx
  | natLit k => exact fun _ => .natLit k
  | zero => exact fun _ => .zero
  | succ _ ih => exact fun hG => .succ (ih hG)
  | ann _ ih => exact fun hG => .ann (ih hG)
  | const hc _ ih =>
      intro m ρ' σ hG
      have h := ih hG
      rw [Tm.closedShift_tsubst] at h
      exact .const hc h
  | call1 hc hb _ ih =>
      intro m ρ' σ hG
      have h := ih hG
      rw [Tm.tsubst1_tsubst] at h
      have hb' := congrArg (Tm.tsubst σ) hb
      rw [Tm.closedShift_tsubst] at hb'
      exact .call1 hc hb' h
  | call2 hc hb _ ih =>
      intro m ρ' σ hG
      have h := ih hG
      rw [Tm.tsubst2_tsubst] at h
      have hb' := congrArg (Tm.tsubst σ) hb
      rw [Tm.closedShift_tsubst] at hb'
      exact .call2 hc hb' h
  | recZero _ _ ihm ihz => exact fun hG => .recZero (ihm hG) (ihz hG)
  | recSucc _ _ ihm ihz => exact fun hG => .recSucc (ihm hG) (ihz hG)
  | recOp hop _ _ _ ihm ihz iha =>
      exact fun hG => .recOp (litStepOp_tsubst _ hop) (ihm hG) (ihz hG) (iha hG)
  | @recConst _ _ z _ _ _ _ _ _ ihm iht =>
      intro m ρ' σ hG
      have h := ArithE.recConst (S := S) (z := z.tsubst σ) (ihm hG) (iht (hlift hG _))
      rw [Tm.tshift_tsubst] at h
      exact h
  | recIter g _ _ _ ihm ihz ihs =>
      exact fun hG => .recIter g (ihm hG) (ihz hG) fun i hi => ihs i hi (hlift (hlift hG _) _)
  | sub hf _ _ ihx ihy => exact fun hG => .sub (subArg_tsubst _ hf) (ihx hG) (fun h0 => ihy h0 hG)
  | divModFst hp _ _ _ _ ihx ihu ihy ihq =>
      exact fun hG => .divModFst (divModArgs_tsubst _ hp) (ihx hG) (fun h0 => ihu h0 hG)
        (fun h0 => ihy h0 hG) (ihq hG)
  | divModSnd hp _ _ _ ihx ihu ihy =>
      exact fun hG => .divModSnd (divModArgs_tsubst _ hp) (ihx hG) (ihu hG) (fun h0 => ihy h0 hG)
  | subRec _ _ ihx ihy => exact fun hG => .subRec (ihx hG) (fun h0 => ihy h0 hG)
  | subMatch _ _ ihx ihy =>
      intro m ρ' σ hG
      rw [subMatch_tsubst]
      exact .subMatch (ihx hG) (ihy hG)

theorem ArithE.tshift {ρ : NatEnv n} {t : Tm d n} {v : Nat} (h : ArithE S ρ t v) (k : Nat) :
    ArithE S (ρ.push k) t.tshift v := by
  have := h.tsubst_of (S := S) (m := n + 1) (ρ' := ρ.push k) (σ := TSub.ofRen TRen.shift)
    (G := @fun n m ρ ρ' σ => ∀ x v, ρ x = some v → ∃ y, σ x = .var y ∧ ρ' y = some v)
    (fun hG x v hx => by
      obtain ⟨y, hy, hv⟩ := hG x v hx
      rw [hy]; exact .var hv)
    (fun hG k x => by
      refine Fin.cases (fun v hv => ⟨0, rfl, hv⟩) (fun x v hv => ?_) x
      obtain ⟨y, hy, hv⟩ := hG x v hv
      exact ⟨y.succ, by change (Tm.tren TRen.shift _) = _; rw [hy]; rfl, hv⟩)
    (fun x v hx => ⟨x.succ, rfl, hx⟩)
  rwa [Tm.tsubst_ofRen] at this

/-- **A term keeps its value if its variables are replaced by terms with their values.** -/
theorem ArithE.tsubst {m : Nat} {ρ : NatEnv n} {ρ' : NatEnv m} {σ : TSub d m n} {t : Tm d n} {v : Nat}
    (h : ArithE S ρ t v) (hσ : ∀ x v, ρ x = some v → ArithE S ρ' (σ x) v) :
    ArithE S ρ' (t.tsubst σ) v :=
  h.tsubst_of (G := @fun n m ρ ρ' σ => ∀ x v, ρ x = some v → ArithE S ρ' (σ x) v)
    (fun hG => hG)
    (fun hG k x => by
      refine Fin.cases (fun v hv => ?_) (fun x v hv => (hG x v hv).tshift k) x
      exact .var hv)
    hσ

/-- One variable with a value replaced by a term with that value. -/
theorem ArithE.tsubst1 {ρ : NatEnv n} {t : Tm d (n + 1)} {u : Tm d n} {k v : Nat}
    (h : ArithE S (ρ.push k) t v) (hu : ArithE S ρ u k) : ArithE S ρ (t.tsubst1 u) v :=
  h.tsubst fun x => by
    refine Fin.cases (fun v hv => ?_) (fun x v hv => .var hv) x
    cases hv; exact hu

/-- The same for the two variables of a step. -/
theorem ArithE.tsubst2 {ρ : NatEnv n} {t : Tm d (n + 2)} {u w : Tm d n} {k r v : Nat}
    (h : ArithE S ((ρ.push k).push r) t v) (hu : ArithE S ρ u k) (hw : ArithE S ρ w r) :
    ArithE S ρ (t.tsubst2 u w) v :=
  h.tsubst fun x => by
    refine Fin.cases (fun v hv => ?_) (fun x => Fin.cases (fun v hv => ?_) (fun x v hv => .var hv) x) x
    · cases hv; exact hw
    · cases hv; exact hu

/-! ### Soundness -/

theorem tshift_tsubst2 (t : Tm d (n + 1)) (u w : Tm d n) : t.tshift.tsubst2 u w = t.tsubst1 u := by
  simp only [Tm.tshift, Tm.tsubst2, Tm.tsubst1, Tm.tsubst_tren]; rfl

/-- **An arithmetic term equals its value,** if its variables are replaced by terms equal to theirs. -/
theorem ArithE.sound (hSig : SigWf S) {ρ : NatEnv n} {t : Tm d n} {v : Nat} (h : ArithE S ρ t v) :
    ∀ {m : Nat} {Φ : FaceCtx d} {Γ : Ctx d m} {σ : TSub d m n},
      (∀ x v, ρ x = some v → TmEq S Φ Γ (σ x) (.natLit v) .nat) → HasType S Φ Γ (t.tsubst σ) .nat →
      TmEq S Φ Γ (t.tsubst σ) (.natLit v) .nat := by
  induction h with
  | var hx => exact fun hσ _ => hσ _ _ hx
  | natLit k => exact fun _ ht => .refl ht
  | zero => exact fun _ ht => (TmEq.natLit_zero ht.ctxWf).sym
  | succ _ ih =>
      exact fun hσ ht =>
        (TmEq.succ_cong (ih hσ (ht.inv_succ hSig).1)).trans (TmEq.natLit_succ _ ht.ctxWf).sym
  | ann _ ih =>
      intro m Φ Γ σ hσ ht
      obtain ⟨hA, he, hTyEq⟩ := ht.inv_ann hSig
      have hstep := TmEq.conv (.ann_beta hA he) hTyEq
      exact hstep.trans (ih hσ (hstep.hasTypes hSig).2)
  | const hc _ ih =>
      intro m Φ Γ σ hσ ht
      have hstep := constBody_delta hSig hc ht
      have ih := ih hσ
      rw [Tm.closedShift_tsubst] at ih
      exact hstep.trans (ih (hstep.hasTypes hSig).2)
  | call1 hc hb _ ih =>
      intro m Φ Γ σ hσ ht
      have hb' := congrArg (Tm.tsubst σ) hb
      rw [Tm.closedShift_tsubst] at hb'
      have ih := ih hσ
      rw [Tm.tsubst1_tsubst] at ih
      have h1 := app_fun_step hSig ht fun hF => constBody_delta hSig hc hF
      rw [hb'] at h1
      have h2 := h1.trans (app_lam_step hSig (h1.hasTypes hSig).2).2
      exact h2.trans (ih (h2.hasTypes hSig).2)
  | call2 hc hb _ ih =>
      intro m Φ Γ σ hσ ht
      have hb' := congrArg (Tm.tsubst σ) hb
      rw [Tm.closedShift_tsubst] at hb'
      have ih := ih hσ
      rw [Tm.tsubst2_tsubst] at ih
      obtain ⟨_, _, hstep⟩ := const2_step hSig hc hb' ht
      exact hstep.trans (ih (hstep.hasTypes hSig).2)
  | recZero _ _ ihm ihz =>
      intro m Φ Γ σ hσ ht
      obtain ⟨hC, hz, hs, hm, _⟩ := ht.inv_natRec hSig
      obtain ⟨_, _, h1⟩ := natRec_scrut hSig ht (ihm hσ hm)
      exact h1.trans ((natRec_lit_zero hSig (h1.hasTypes hSig).2).trans (ihz hσ hz))
  | @recSucc _ _ z m r k _ _ ihm ihz =>
      intro m Φ Γ σ hσ ht
      obtain ⟨hC, hz, hs, hm, _⟩ := ht.inv_natRec hSig
      obtain ⟨_, _, h1⟩ := natRec_scrut hSig ht (ihm hσ hm)
      exact h1.trans (natRec_values (g := fun i => r + i) hz hs (ihz hσ hz) k
        (fun i _ => (TmEq.natLit_succ (r + i) ht.ctxWf).sym))
  | recOp hop _ _ _ ihm ihz iha =>
      intro m Φ Γ σ hσ ht
      obtain ⟨hC, hz, hs, hm, _⟩ := ht.inv_natRec hSig
      obtain ⟨_, _, h1⟩ := natRec_scrut hSig ht (ihm hσ hm)
      have hop' := litStepOp_tsubst σ hop
      exact h1.trans (natRec_litOp_sound hSig hop' hz hs (ihz hσ hz)
        (iha hσ (litStepOp_hasType hSig hop' ht.ctxWf hs)) _)
  | @recConst _ _ z m t k v _ _ ihm iht =>
      intro m' Φ Γ σ hσ ht
      obtain ⟨hC, hz, hs, hm, _⟩ := ht.inv_natRec hSig
      obtain ⟨_, _, h1⟩ := natRec_scrut hSig ht (ihm hσ hm)
      have hstep := h1.trans (natRec_lit_succ hSig (h1.hasTypes hSig).2).2
      have h2 : t.tshift.tsubst (TSub.lift2 σ) = (t.tsubst (TSub.lift σ)).tshift :=
        (Tm.tshift_tsubst (TSub.lift σ) t).symm
      change TmEq S Φ Γ (.natRec .nat (z.tsubst σ) (t.tshift.tsubst (TSub.lift2 σ)) (m.tsubst σ)) _ _
      rw [h2] at hstep ⊢
      rw [tshift_tsubst2, Tm.tsubst1, Tm.tsubst_comp] at hstep
      refine hstep.trans (iht (fun x => ?_) (hstep.hasTypes hSig).2)
      refine Fin.cases (fun v hv => ?_) (fun x v hv => ?_) x
      · cases hv; exact .refl (.natLit k ht.ctxWf)
      · change TmEq S Φ Γ ((σ x).tshift.tsubst1 (.natLit k)) _ _
        rw [Tm.tsubst1_tshift]; exact hσ x v hv
  | @recIter _ _ z m s k g _ _ _ ihm ihz ihs =>
      intro m' Φ Γ σ hσ ht
      obtain ⟨hC, hz, hs, hm, _⟩ := ht.inv_natRec hSig
      obtain ⟨_, _, h1⟩ := natRec_scrut hSig ht (ihm hσ hm)
      refine h1.trans (natRec_values (g := g) hz hs (ihz hσ hz) k (fun i hi => ?_))
      have hty := HasType.tsubst2 (C := .nat) ht.ctxWf hs (.natLit i ht.ctxWf) (.natLit (g i) ht.ctxWf)
      rw [Tm.tsubst2, Tm.tsubst_comp] at hty ⊢
      refine ihs i hi (fun x => ?_) hty
      refine Fin.cases (fun v hv => ?_) (fun x => Fin.cases (fun v hv => ?_) (fun x v hv => ?_) x) x
      · cases hv; exact .refl (.natLit _ ht.ctxWf)
      · cases hv; exact .refl (.natLit _ ht.ctxWf)
      · change TmEq S Φ Γ ((σ x).tshift.tshift.tsubst2 (.natLit i) (.natLit (g i))) _ _
        rw [tsubst2_shift2]; exact hσ x v hv
  | sub hf _ _ ihx ihy =>
      intro m Φ Γ σ hσ ht
      obtain ⟨hx, hy, hval⟩ := subArg_sound hSig (subArg_tsubst σ hf) ht
      exact hval (ihx hσ hx) (fun h0 => ihy h0 hσ hy)
  | divModFst hp _ _ _ _ ihx ihu ihy ihq =>
      intro m Φ Γ σ hσ ht
      have hp := divModArgs_tsubst σ hp
      obtain ⟨_, _, hP, _⟩ := ht.inv_fst hSig
      obtain ⟨hx, hy, hq, hu, _, _⟩ := divModArgs_sound hSig hp hP
      exact divMod_fst_sound hSig hp ht (ihx hσ hx) (fun h0 => ihu h0 hσ hu) (fun h0 => ihy h0 hσ hy)
        (ihq hσ hq)
  | divModSnd hp _ _ _ ihx ihu ihy =>
      intro m Φ Γ σ hσ ht
      have hp := divModArgs_tsubst σ hp
      obtain ⟨_, _, hP, _⟩ := ht.inv_snd hSig
      obtain ⟨hx, hy, hq, hu, _, _⟩ := divModArgs_sound hSig hp hP
      exact divMod_snd_sound hSig hp ht (ihx hσ hx) (ihu hσ hu) (fun h0 => ihy h0 hσ hy)
  | subRec _ _ ihx ihy =>
      intro m Φ Γ σ hσ ht
      obtain ⟨hx, hy⟩ := subRec_args hSig ht
      exact subRec_sound hSig ht (ihx hσ hx) (fun h0 => ihy h0 hσ hy)
  | @subMatch _ _ x y xv yv _ _ ihx ihy =>
      intro m Φ Γ σ hσ ht
      rw [subMatch_tsubst] at ht ⊢
      obtain ⟨hC, hz, hs, hy, _⟩ := ht.inv_natRec hSig
      obtain ⟨_, _, h1⟩ := natRec_scrut hSig ht (ihy hσ hy)
      have hx := ihx hσ (hz.inv_succ hSig).1
      refine h1.trans ?_
      cases yv with
      | zero =>
          exact (natRec_lit_zero hSig (h1.hasTypes hSig).2).trans
            ((TmEq.succ_cong hx).trans (TmEq.natLit_succ xv ht.ctxWf).sym)
      | succ yv =>
          have h2 := (natRec_lit_succ hSig (h1.hasTypes hSig).2).2
          rw [subMatch_step] at h2
          rw [Nat.add_sub_add_right]
          exact h2.trans (subRec_sound hSig (h2.hasTypes hSig).2 hx
            (fun _ => .refl (.natLit yv ht.ctxWf)))

theorem Arith.sound (hSig : SigWf S) {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {v : Nat}
    (h : Arith S t v) (ht : HasType S Φ Γ t .nat) : TmEq S Φ Γ t (.natLit v) .nat := by
  have := ArithE.sound hSig (σ := TSub.id) h (Φ := Φ) (Γ := Γ) nofun
  rw [Tm.tsubst_id] at this
  exact this ht

/-- A recognized operation on two arithmetic terms. -/
theorem Arith.litOp {c : DeclId} {ls : List Lvl} {op : LitOp} (hc : litOp? S c ls = some op)
    {a b : Tm d n} {av bv : Nat} (ha : Arith S a av) (hb : Arith S b bv) :
    Arith S (.app (.app (.const c ls) a) b) (op.eval av bv) := by
  unfold litOp? at hc
  split at hc
  · rename_i h1
    cases hc
    refine .call2 (t := .natRec .nat (.var 0) (.succ (.var 0)) (.var 1)) (isAddConst_spec h1) rfl ?_
    change Arith S (.natRec .nat b (.succ (.var 0)) a) (av + bv)
    rw [Nat.add_comm av bv]
    exact .recSucc ha hb
  · split at hc
    · rename_i h1
      cases hc
      obtain ⟨c', ls', hbody, hadd⟩ := isMulConst_spec h1
      refine .call2 (t := .natRec .nat .zero (.app (.app (.const c' ls') (.var 2)) (.var 0)) (.var 1))
        hbody rfl ?_
      have hop : litStepOp? S (.app (.app (.const c' ls') b.tshift.tshift) (.var 0)) =
          some (.add, b) := by
        change (match litOp? S c' ls' with
          | some op => (unshift2? b.tshift.tshift).map (op, ·)
          | none => none) = _
        have hadd' : litOp? S c' ls' = some .add := by simp only [litOp?, hadd, ↓reduceIte]
        rw [hadd', unshift2_tshift2]
        rfl
      change Arith S (.natRec .nat .zero (.app (.app (.const c' ls') b.tshift.tshift) (.var 0)) a)
        (av * bv)
      have := ArithE.recOp hop ha .zero hb
      rwa [show LitOp.iter .add bv av 0 = av * bv by
        simp only [LitOp.iter, Nat.zero_add, Nat.mul_comm]] at this
    · cases hc

/-! ## 3. The normalizer goes to the value -/

/-- `o` ran out of fuel, or its result satisfies `P`. -/
def OkOr {α : Type} (P : α → Prop) : CheckOutcome α → Prop
  | .ok a => P a
  | .outOfFuel _ => True
  | .error _ => False

theorem OkOr.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {o : CheckOutcome α}
    {k : α → CheckOutcome β} (h : OkOr P o) (hk : ∀ a, P a → OkOr Q (k a)) : OkOr Q (o.bind k) := by
  cases o with
  | ok a => exact hk a h
  | outOfFuel _ => trivial
  | error _ => exact h

theorem OkOr.imp {α : Type} {P Q : α → Prop} {o : CheckOutcome α} (h : OkOr P o)
    (hpq : ∀ a, P a → Q a) : OkOr Q o := by
  cases o with
  | ok a => exact hpq a h
  | outOfFuel _ => trivial
  | error _ => exact h

/-- A weak-head normal form with the arithmetic value `v`. -/
inductive ArithNf (S : Sig) : Nat → Tm d n → Prop where
  | natLit (k : Nat) : ArithNf S k (.natLit k)
  | zero : ArithNf S 0 .zero
  | succ {u : Tm d n} {w : Nat} : Arith S u w → ArithNf S (w + 1) (.succ u)

theorem ArithNf.canon_zero {t : Tm d n} (h : ArithNf S 0 t) : natCanon t = .zero := by
  generalize hv : 0 = v at h
  cases h with
  | natLit k => subst hv; rfl
  | zero => rfl
  | succ _ => cases hv

theorem ArithNf.canon_succ {t : Tm d n} {w : Nat} (h : ArithNf S (w + 1) t) :
    ∃ u, natCanon t = .succ u ∧ Arith S u w := by
  generalize hv : w + 1 = v at h
  cases h with
  | natLit k => subst hv; exact ⟨_, rfl, .natLit w⟩
  | zero => cases hv
  | succ hu => cases hv; exact ⟨_, rfl, hu⟩

/-- A weak-head normal form that is a pair, whose first part (`fst`) or second is a number. -/
inductive ArithPair (S : Sig) (fst : Bool) (v w : Nat) : Tm d n → Prop where
  | pair {a b : Tm d n} : (fst = true → Arith S a v) → (fst = false → Arith S b w) →
      ArithPair S fst v w (.pair a b)

/-- The recursion inside `nat_div_mod`. -/
abbrev divModRec {d n : Nat} (x : Tm d n) : Tm d n := .natRec divModTy divModBase divModStep x

/-- What a call of `nat_div_mod` at a successor unfolds to. -/
abbrev divModMatch {d n : Nat} (x y q u : Tm d n) : Tm d n :=
  .natRec natPairTy (.app (.app (.app (divModRec x) y) (.succ q)) y)
    (.app (.app (.app (divModRec x).tshift.tshift y.tshift.tshift) q.tshift.tshift) (.var 1)) u

theorem subStep_shape (k R y : Tm d n) :
    ((Tm.natRec .nat (.succ (.var 2)) (.app (.var 3) (.var 1)) (.var 0) :
      Tm d (n + 3)).tsubst (TSub.lift (TSub.pair2 k R))).tsubst1 y =
      .natRec .nat (.succ k) (.app R.tshift.tshift (.var 1)) y := by
  change Tm.natRec .nat (.succ (k.tshift.tsubst (TSub.single y)))
    (.app (R.tshift.tshift.tshift.tsubst (TSub.lift2 (TSub.single y))) (.var 1)) y = _
  rw [tshift3_lift2_single, show k.tshift.tsubst (TSub.single y) = k from Tm.tsubst1_tshift k y]

variable [cmp : GlueCmp] {Φ : FaceCtx d} {Γ : Ctx d n}

theorem whnfTm_constBody {c : DeclId} {ls : List Lvl} {b : Tm 0 0} (h : constBody? S c ls = some b)
    (f : Nat) : whnfTm (f + 1) true S Φ Γ (.const c ls) = whnfTm f true S Φ Γ b.closedShift := by
  obtain ⟨A, body, u, hlu, hlen, rfl⟩ := constBody_spec h
  simp only [whnfTm, stepTm, ↓reduceIte, hlu, hlen, Tm.closedShiftFast_eq]

/-- The normalizer at a recursion, from its result at the scrutinee. -/
theorem whnfTm_natRec_okOr {P : Tm d n → Prop} {C : Ty d (n + 1)} {z m : Tm d n} {s : Tm d (n + 2)}
    {k f : Nat} (hm : OkOr (ArithNf S k) (whnfTm f true S Φ Γ m))
    (h0 : k = 0 → OkOr P (whnfTm f true S Φ Γ z))
    (h1 : ∀ u w, k = w + 1 → Arith S u w →
      OkOr P (whnfTm f true S Φ Γ (s.tsubst2 u (.natRec C z s u)))) :
    OkOr P (whnfTm (f + 1) true S Φ Γ (.natRec C z s m)) := by
  simp only [whnfTm, stepTm]
  refine hm.bind fun m' hm' => ?_
  simp only [elimTm]
  cases k with
  | zero => rw [hm'.canon_zero]; exact h0 rfl
  | succ w =>
      obtain ⟨u, hu, hw⟩ := hm'.canon_succ
      rw [hu]
      unfold_fast
      exact h1 u w rfl hw

/-- The normalizer at a call of a function of one argument that a head normalizes to. -/
theorem whnfTm_app_okOr {P : Tm d n → Prop} {hd y : Tm d n} {f : Nat}
    (hpeel : peelApps hd [y] = (hd, [y]))
    (hhd : OkOr (fun t => ∃ A b, t = .lam A b ∧ OkOr P (whnfTm f true S Φ Γ (b.tsubst1 y)))
      (whnfTm f true S Φ Γ hd)) :
    OkOr P (whnfTm (f + 1) true S Φ Γ (.app hd y)) := by
  simp only [whnfTm, stepTm, hpeel]
  refine hhd.bind fun t ht => ?_
  obtain ⟨A, b, rfl, hb⟩ := ht
  simp only [betaSpineStep, mkApps, Tm.tsubstFast_eq, FastTSub.toTSub]
  have hs : TSub.spine (#[].push y) (by simp) = TSub.single y := TSub.spine_single y
  rw [hs]
  exact hb

/-- The recursion inside `sub`, normalized: a function that goes to the difference. -/
theorem whnfTm_subRec_lam {f : Nat}
    (ih : ∀ g, g < f → ∀ {t : Tm d n} {v : Nat}, Arith S t v →
      OkOr (ArithNf S v) (whnfTm g true S Φ Γ t))
    {x y : Tm d n} {xv yv : Nat} (hx : Arith S x xv) (hy : xv ≠ 0 → Arith S y yv) :
    OkOr (fun t => ∃ A b, t = .lam A b ∧ Arith S (b.tsubst1 y) (xv - yv))
      (whnfTm f true S Φ Γ (subRec x)) := by
  cases f with
  | zero => trivial
  | succ g =>
      refine whnfTm_natRec_okOr (ih g (Nat.lt_succ_self g) hx) (fun h0 => ?_) (fun u w hw hu => ?_)
      · cases g with
        | zero => trivial
        | succ g =>
            refine ⟨_, _, rfl, ?_⟩
            subst h0
            rw [Nat.zero_sub]
            exact .zero
      · cases g with
        | zero => trivial
        | succ g =>
            refine ⟨_, _, rfl, ?_⟩
            have hshape := subStep_shape u (subRec u) y
            rw [hshape, hw]
            exact .subMatch hu (hy (by omega))

/-- Subtraction inside its definition. -/
theorem whnfTm_subRec {f : Nat}
    (ih : ∀ g, g ≤ f → ∀ {t : Tm d n} {v : Nat}, Arith S t v →
      OkOr (ArithNf S v) (whnfTm g true S Φ Γ t))
    {x y : Tm d n} {xv yv : Nat} (hx : Arith S x xv) (hy : xv ≠ 0 → Arith S y yv) :
    OkOr (ArithNf S (xv - yv)) (whnfTm (f + 1) true S Φ Γ (.app (subRec x) y)) := by
  refine whnfTm_app_okOr rfl ?_
  refine (whnfTm_subRec_lam (fun g hg => ih g (Nat.le_of_lt hg)) hx hy).imp fun t ht => ?_
  obtain ⟨A, b, rfl, h⟩ := ht
  exact ⟨A, b, rfl, ih f (Nat.le_refl f) h⟩

omit cmp in
/-- The three arguments of a call substituted at once, or one after the other. -/
theorem tsubst_spine3 (b : Tm d (n + 3)) (y q u : Tm d n) :
    b.tsubst (TSub.spine (k := 3) #[y, q, u] rfl) =
      ((b.tsubst (TSub.lift (TSub.lift (TSub.single y)))).tsubst (TSub.lift (TSub.single q))).tsubst1
        u := by
  have h1 := Tm.tsubst_spine_push (k := 2) #[y, q] rfl u b
  have h2 : TSub.spine (d := d) (m := n) (k := 2) #[y, q] rfl =
      TSub.comp (TSub.single q) (TSub.lift (TSub.single y)) := by
    have := TSub.spine_push (k := 1) #[y] rfl q
    rw [TSub.spine_single] at this
    exact this.symm
  refine h1.symm.trans ?_
  rw [h2, ← TSub.lift_comp, ← Tm.tsubst_comp]

/-- Division with remainder inside its definition. -/
theorem whnfTm_divModRec {f : Nat} {fst : Bool}
    (ih : ∀ g, g ≤ f → ∀ {t : Tm d n} {v : Nat}, Arith S t v →
      OkOr (ArithNf S v) (whnfTm g true S Φ Γ t))
    (ihd : ∀ g, g < f → ∀ {x y q u : Tm d n} {xv yv qv uv : Nat}, Arith S x xv →
      (uv < xv → uv + 1 < xv ∨ fst = false → Arith S y yv) → (fst = true → Arith S q qv) →
      (xv ≠ 0 ∨ fst = false → Arith S u uv) → OkOr (ArithPair S fst (divModQuot xv yv qv uv) (divModRest xv yv uv))
        (whnfTm g true S Φ Γ (.app (.app (.app (divModRec x) y) q) u)))
    {x y q u : Tm d n} {xv yv qv uv : Nat} (hx : Arith S x xv)
    (hy : uv < xv → uv + 1 < xv ∨ fst = false → Arith S y yv) (hq : fst = true → Arith S q qv)
    (hu : xv ≠ 0 ∨ fst = false → Arith S u uv) :
    OkOr (ArithPair S fst (divModQuot xv yv qv uv) (divModRest xv yv uv))
      (whnfTm (f + 1) true S Φ Γ (.app (.app (.app (divModRec x) y) q) u)) := by
  have hpeel : peelApps (Tm.app (.app (divModRec x) y) q) [u] = (divModRec x, [y, q, u]) := rfl
  simp only [whnfTm, stepTm, hpeel]
  have key : OkOr (fun t => ∃ A B C b, t = .lam A (.lam B (.lam C b)) ∧
      OkOr (ArithPair S fst (divModQuot xv yv qv uv) (divModRest xv yv uv)) (whnfTm f true S Φ Γ
        (((b.tsubst (TSub.lift (TSub.lift (TSub.single y)))).tsubst (TSub.lift (TSub.single q))).tsubst1
          u))) (whnfTm f true S Φ Γ (divModRec x)) := by
    cases f with
    | zero => trivial
    | succ g =>
        refine whnfTm_natRec_okOr (ih g (Nat.le_succ g) hx) (fun h0 => ?_) (fun x' w hw hx' => ?_)
        · cases g with
          | zero => trivial
          | succ g =>
              refine ⟨_, _, _, _, rfl, ?_⟩
              subst h0
              have e1 : (q.tshift).tsubst (TSub.single u) = q := Tm.tsubst1_tshift q u
              have hb : ((((Tm.pair (.var 1) (.var 0) : Tm d (n + 3)).tsubst
                  (TSub.lift (TSub.lift (TSub.single y)))).tsubst (TSub.lift (TSub.single q))).tsubst1
                  u) = .pair q u := by
                change Tm.pair (q.tshift.tsubst (TSub.single u)) u = _
                rw [e1]
              rw [hb]
              refine .pair (fun h1 => ?_) (fun h1 => ?_)
              · simpa [divModQuot] using hq h1
              · simpa [divModRest] using hu (.inr h1)
        · cases g with
          | zero => trivial
          | succ g =>
              refine ⟨_, _, _, _, rfl, ?_⟩
              have hshape := divModStep_shape x' (divModRec x') y q u
              rw [hshape, hw]
              refine whnfTm_natRec_okOr (ih _ (by omega) (hu (.inl (by omega)))) (fun h0 => ?_)
                (fun u' v hv hu' => ?_)
              · subst h0
                rw [divModQuot_zero, divModRest_zero]
                exact ihd _ (by omega) hx' (fun _ _ => hy (by omega) (.inl (by omega)))
                  (fun h1 => .succ (hq h1)) (fun h1 => hy (by omega) (h1.imp (by omega) id))
              · subst hv
                rw [divModQuot_succ, divModRest_succ]
                have hsub : (Tm.app (.app (.app (divModRec x').tshift.tshift y.tshift.tshift)
                    q.tshift.tshift) (.var 1) : Tm d (n + 2)).tsubst2 u'
                    (divModMatch x' y q u') = .app (.app (.app (divModRec x') y) q) u' := by
                  change Tm.app (.app (.app ((divModRec x').tshift.tshift.tsubst2 _ _)
                    (y.tshift.tshift.tsubst2 _ _)) (q.tshift.tshift.tsubst2 _ _)) _ = _
                  rw [tsubst2_shift2, tsubst2_shift2, tsubst2_shift2]; rfl
                rw [hsub]
                exact ihd _ (by omega) hx' (fun h1 h2 => hy (by omega) (h2.imp (by omega) id)) hq
                  (fun _ => hu')
  refine key.bind fun t ht => ?_
  obtain ⟨A, B, C, b, rfl, hb⟩ := ht
  simp only [betaSpineStep, mkApps, Tm.tsubstFast_eq, FastTSub.toTSub]
  rw [← tsubst_spine3] at hb
  exact hb

/-- `Arith.whnf`, and the same for division with remainder inside its definition. -/
theorem whnfTm_arith_all : ∀ f : Nat,
    (∀ {t : Tm d n} {v : Nat}, Arith S t v → OkOr (ArithNf S v) (whnfTm f true S Φ Γ t)) ∧
    (∀ {fst : Bool} {x y q u : Tm d n} {xv yv qv uv : Nat}, Arith S x xv →
      (uv < xv → uv + 1 < xv ∨ fst = false → Arith S y yv) → (fst = true → Arith S q qv) →
      (xv ≠ 0 ∨ fst = false → Arith S u uv) → OkOr (ArithPair S fst (divModQuot xv yv qv uv) (divModRest xv yv uv))
        (whnfTm f true S Φ Γ (.app (.app (.app (divModRec x) y) q) u))) := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f IH =>
  cases f with
  | zero => exact ⟨fun _ => trivial, fun _ _ _ _ => trivial⟩
  | succ f =>
    have ih : ∀ g, g ≤ f → ∀ {t : Tm d n} {v : Nat}, Arith S t v →
        OkOr (ArithNf S v) (whnfTm g true S Φ Γ t) := fun g hg => (IH g (by omega)).1
    have ihd : ∀ g, g ≤ f → ∀ {fst : Bool} {x y q u : Tm d n} {xv yv qv uv : Nat}, Arith S x xv →
        (uv < xv → uv + 1 < xv ∨ fst = false → Arith S y yv) → (fst = true → Arith S q qv) →
        (xv ≠ 0 ∨ fst = false → Arith S u uv) →
        OkOr (ArithPair S fst (divModQuot xv yv qv uv) (divModRest xv yv uv))
          (whnfTm g true S Φ Γ (.app (.app (.app (divModRec x) y) q) u)) :=
      fun g hg => (IH g (by omega)).2
    have hp : ∀ {fst : Bool} {p x y q u : Tm d n} {xv yv qv uv : Nat},
        divModArgs? S p = some (x, y, q, u) → Arith S x xv →
        (uv < xv → uv + 1 < xv ∨ fst = false → Arith S y yv) → (fst = true → Arith S q qv) →
        (xv ≠ 0 ∨ fst = false → Arith S u uv) →
        OkOr (ArithPair S fst (divModQuot xv yv qv uv) (divModRest xv yv uv))
          (whnfTm f true S Φ Γ p) := by
      intro fst p x y q u xv yv qv uv hp hx hy hq hu
      obtain ⟨c, ls, rfl, hc⟩ := divModArgs_spec hp
      cases f with
      | zero => trivial
      | succ f =>
          have hpeel : peelApps (Tm.app (.app (.app (.const c ls) x) y) q) [u] =
              (.const c ls, [x, y, q, u]) := rfl
          simp only [whnfTm, stepTm, hpeel]
          cases f with
          | zero => trivial
          | succ f =>
              rw [whnfTm_constBody hc]
              cases f with
              | zero => trivial
              | succ f =>
                  have hs : TSub.spine (#[].push x) (by simp) = TSub.single x := TSub.spine_single x
                  have hb : whnfTm (f + 1) true S Φ Γ (divModBody.closedShift : Tm d n) =
                      .ok divModBody := rfl
                  rw [hb]
                  simp only [divModBody, CheckOutcome.bind, betaSpineStep, mkApps, Tm.tsubstFast_eq,
                    FastTSub.toTSub, hs]
                  exact ihd _ (by omega) hx hy hq hu
    refine ⟨fun h => ?_, fun hx hy hq hu =>
      whnfTm_divModRec ih (fun g hg => ihd g (by omega)) hx hy hq hu⟩
    cases h with
    | var hx => cases hx
    | natLit _ => exact .natLit _
    | zero => exact .zero
    | succ h => exact .succ h
    | ann h => simp only [whnfTm, stepTm]; exact ih f (Nat.le_refl f) h
    | const hc h => rw [whnfTm_constBody hc]; exact ih f (Nat.le_refl f) h
    | call1 hc hb h =>
        refine whnfTm_app_okOr rfl ?_
        cases f with
        | zero => trivial
        | succ f =>
            rw [whnfTm_constBody hc, hb]
            cases f with
            | zero => trivial
            | succ f => exact ⟨_, _, rfl, ih _ (Nat.le_refl _) h⟩
    | @call2 _ _ c ls b t x y v hc hb h =>
        have hpeel : peelApps (Tm.app (.const c ls) x) [y] = (.const c ls, [x, y]) := rfl
        simp only [whnfTm, stepTm, hpeel]
        cases f with
        | zero => trivial
        | succ f =>
            rw [whnfTm_constBody hc, hb]
            cases f with
            | zero => trivial
            | succ f =>
                have hs : TSub.spine (#[].push x) (by simp) = TSub.single x := TSub.spine_single x
                have hw : whnfTm (f + 1) true S Φ Γ (.lam .nat (.lam .nat t) : Tm d n) =
                    .ok (.lam .nat (.lam .nat t)) := rfl
                have hsub := Tm.tsubst_spine_push (k := 1) #[x] rfl y t
                rw [TSub.spine_single, tsubst_lift_single] at hsub
                rw [hw]
                simp only [CheckOutcome.bind, betaSpineStep, mkApps, Tm.tsubstFast_eq, FastTSub.toTSub]
                rw [hsub] at h
                exact ih _ (Nat.le_refl _) h
    | recZero hm hz =>
        exact whnfTm_natRec_okOr (ih f (Nat.le_refl f) hm) (fun _ => ih f (Nat.le_refl f) hz)
          (fun _ _ hw _ => by cases hw)
    | @recSucc _ _ z m r k hm hz =>
        refine whnfTm_natRec_okOr (ih f (Nat.le_refl f) hm) (fun h0 => ?_) (fun u w hw hu => ?_)
        · subst h0; exact ih f (Nat.le_refl f) hz
        · subst hw; exact ih f (Nat.le_refl f) (.succ (.recSucc hu hz))
    | @recOp _ _ z m a s op r k av hop hm hz ha =>
        refine whnfTm_natRec_okOr (ih f (Nat.le_refl f) hm) (fun h0 => ?_) (fun u w hw hu => ?_)
        · subst h0; rw [LitOp.iter_zero]; exact ih f (Nat.le_refl f) hz
        · subst hw
          have hrec := ArithE.recOp hop hu hz ha
          obtain ⟨c, ls, hc, rfl⟩ := litStepOp_spec hop
          rw [litStepOp_tsubst2, LitOp.iter_succ]
          exact ih f (Nat.le_refl f) (.litOp hc ha hrec)
    | recConst hm ht =>
        refine whnfTm_natRec_okOr (ih f (Nat.le_refl f) hm) (fun h0 => by cases h0) (fun u w hw hu => ?_)
        cases hw
        rw [tshift_tsubst2]
        exact ih f (Nat.le_refl f) (ht.tsubst1 hu)
    | recIter g hm hz hs =>
        refine whnfTm_natRec_okOr (ih f (Nat.le_refl f) hm) (fun h0 => ?_) (fun u w hw hu => ?_)
        · subst h0; exact ih f (Nat.le_refl f) hz
        · subst hw
          exact ih f (Nat.le_refl f)
            ((hs w (Nat.lt_succ_self w)).tsubst2 hu (.recIter g hu hz fun i hi => hs i (by omega)))
    | @sub _ _ fn x y xv yv hf hx hy =>
        obtain ⟨c, ls, rfl, hc⟩ := subArg_spec hf
        have hpeel : peelApps (Tm.app (.const c ls) x) [y] = (.const c ls, [x, y]) := rfl
        simp only [whnfTm, stepTm, hpeel]
        cases f with
        | zero => trivial
        | succ f =>
            rw [whnfTm_constBody hc]
            cases f with
            | zero => trivial
            | succ f =>
                have hs : TSub.spine (#[].push x) (by simp) = TSub.single x := TSub.spine_single x
                have hb : whnfTm (f + 1) true S Φ Γ (subBody.closedShift : Tm d n) =
                    .ok subBody := rfl
                rw [hb]
                simp only [subBody, CheckOutcome.bind, betaSpineStep, mkApps, Tm.tsubstFast_eq,
                  FastTSub.toTSub, hs]
                exact ih _ (Nat.le_refl _) (.subRec hx hy)
    | divModFst h hx hu hy hq =>
        simp only [whnfTm, stepTm]
        refine (hp (fst := true) h hx (fun _ h1 => hy (h1.resolve_right nofun)) (fun _ => hq)
          (fun h1 => hu (h1.resolve_right nofun))).bind fun t ht => ?_
        cases ht with
        | pair ha _ => exact ih f (Nat.le_refl f) (ha rfl)
    | divModSnd h hx hu hy =>
        simp only [whnfTm, stepTm]
        refine (hp (fst := false) (qv := 0) h hx (fun h1 _ => hy h1) nofun (fun _ => hu)).bind
          fun t ht => ?_
        cases ht with
        | pair _ hb => exact ih f (Nat.le_refl f) (hb rfl)
    | subRec hx hy => exact whnfTm_subRec ih hx hy
    | @subMatch _ _ x y xv yv hx hy =>
        refine whnfTm_natRec_okOr (ih f (Nat.le_refl f) hy) (fun h0 => ?_) (fun u w hw hu => ?_)
        · subst h0; exact ih f (Nat.le_refl f) (.succ hx)
        · subst hw
          rw [subMatch_step, Nat.add_sub_add_right]
          exact ih f (Nat.le_refl f) (.subRec hx (fun _ => hu))

/-- **The normalizer goes to the value of an arithmetic term.** -/
theorem Arith.whnf {t : Tm d n} {v : Nat} (h : Arith S t v) (f : Nat) :
    OkOr (ArithNf S v) (whnfTm f true S Φ Γ t) := (whnfTm_arith_all f).1 h

/-- The normalizer at a constant that is a function of two numbers, with one argument. -/
theorem whnfTm_const2_okOr {c : DeclId} {ls : List Lvl} {b : Tm 0 0} {t : Tm d (n + 2)}
    (hc : constBody? S c ls = some b) (hb : b.closedShift = (.lam .nat (.lam .nat t) : Tm d n))
    (x : Tm d n) (f : Nat) :
    OkOr (fun r => r = .lam .nat (t.tsubst (TSub.lift (TSub.single x))))
      (whnfTm f true S Φ Γ (.app (.const c ls) x)) := by
  cases f with
  | zero => trivial
  | succ f =>
      refine whnfTm_app_okOr rfl ?_
      cases f with
      | zero => trivial
      | succ f =>
          rw [whnfTm_constBody hc, hb]
          cases f with
          | zero => trivial
          | succ f => exact ⟨_, _, rfl, rfl⟩

/-- Truncated subtraction with one argument, normalized. -/
theorem whnfTm_subArg_lam {fn x y : Tm d n} {xv yv : Nat} (hf : subArg? S fn = some x)
    (hx : Arith S x xv) (hy : xv ≠ 0 → Arith S y yv) (f : Nat) :
    OkOr (fun t => ∃ A b, t = .lam A b ∧ Arith S (b.tsubst1 y) (xv - yv))
      (whnfTm f true S Φ Γ fn) := by
  obtain ⟨c, ls, rfl, hc⟩ := subArg_spec hf
  cases f with
  | zero => trivial
  | succ f =>
      refine whnfTm_app_okOr rfl ?_
      cases f with
      | zero => trivial
      | succ f =>
          rw [whnfTm_constBody hc]
          cases f with
          | zero => trivial
          | succ f =>
              exact ⟨_, _, rfl, whnfTm_subRec_lam (f := f + 2) (fun g _ _ _ h => h.whnf g) hx hy⟩

end LitArith

end Feijoa.Kernel
