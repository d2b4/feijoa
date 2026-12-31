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

/-- `Arith S t v`: the arithmetic term `t` has the value `v`. The first group of rules is what
    `litArith` follows. The last two are the terms that `sub` goes through when it is unfolded. -/
inductive Arith (S : Sig) {d n : Nat} : Tm d n → Nat → Prop where
  | natLit (k : Nat) : Arith S (.natLit k) k
  | zero : Arith S .zero 0
  | succ {t : Tm d n} {v : Nat} : Arith S t v → Arith S (.succ t) (v + 1)
  | ann {e : Tm d n} {A : Ty d n} {v : Nat} : Arith S e v → Arith S (.ann e A) v
  | const {c : DeclId} {ls : List Lvl} {b : Tm 0 0} {v : Nat} :
      constBody? S c ls = some b → Arith S b.closedShift v → Arith S (.const c ls) v
  | call2 {c : DeclId} {ls : List Lvl} {b : Tm 0 0} {t : Tm d (n + 2)} {x y : Tm d n} {v : Nat} :
      constBody? S c ls = some b → b.closedShift = (.lam .nat (.lam .nat t) : Tm d n) →
      Arith S (t.tsubst2 x y) v → Arith S (.app (.app (.const c ls) x) y) v
  | recZero {z m : Tm d n} {s : Tm d (n + 2)} {r : Nat} :
      Arith S m 0 → Arith S z r → Arith S (.natRec .nat z s m) r
  | recSucc {z m : Tm d n} {r k : Nat} :
      Arith S m k → Arith S z r → Arith S (.natRec .nat z (.succ (.var 0)) m) (r + k)
  | recOp {z m a : Tm d n} {s : Tm d (n + 2)} {op : LitOp} {r k av : Nat} :
      litStepOp? S s = some (op, a) → Arith S m k → Arith S z r → Arith S a av →
      Arith S (.natRec .nat z s m) (op.iter av k r)
  | recLit {z : Tm d n} {s : Tm d (n + 2)} {k v : Nat} :
      s.tsubst2 (.natLit k) (.natRec .nat z s (.natLit k)) = s.tsubst2 (.natLit k) (.natLit 0) →
      Arith S (s.tsubst2 (.natLit k) (.natLit 0)) v →
      Arith S (.natRec .nat z s (.natLit (k + 1))) v
  | sub {f x y : Tm d n} {xv yv : Nat} :
      subArg? S f = some x → Arith S x xv → (xv ≠ 0 → Arith S y yv) →
      Arith S (.app f y) (xv - yv)
  | divModFst {p x y q u : Tm d n} {xv yv qv uv : Nat} :
      divModArgs? S p = some (x, y, q, u) → Arith S x xv → (xv ≠ 0 → Arith S u uv) →
      (uv + 1 < xv → Arith S y yv) → Arith S q qv → Arith S (.fst p) (divModQuot xv yv qv uv)
  | divModSnd {p x y q u : Tm d n} {xv yv uv : Nat} :
      divModArgs? S p = some (x, y, q, u) → Arith S x xv → Arith S u uv →
      (uv < xv → Arith S y yv) → Arith S (.snd p) (divModRest xv yv uv)
  | subRec {x y : Tm d n} {xv yv : Nat} :
      Arith S x xv → (xv ≠ 0 → Arith S y yv) → Arith S (.app (subRec x) y) (xv - yv)
  | subMatch {x y : Tm d n} {xv yv : Nat} :
      Arith S x xv → Arith S y yv → Arith S (subMatch x y) (xv + 1 - yv)

section LitArith

variable {S : Sig} {d n : Nat}

theorem arithThen_some {o : Option (Nat × Nat)} {k : Nat → Nat → Option (Nat × Nat)} {r : Nat × Nat}
    (h : arithThen o k = some r) : ∃ v b, o = some (v, b) ∧ k v b = some r := by
  obtain ⟨p, ho, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨p.1, p.2, ho, h⟩

private theorem litArithRec_arith {ev : Nat → Tm d n → Option (Nat × Nat)}
    (hev : ∀ {b t r}, ev b t = some r → Arith S t r.1) {z m : Tm d n} {s : Tm d (n + 2)}
    {w cnt b : Nat} {r : Nat × Nat} (hm : Arith S m cnt)
    (h : litArithRec S ev z s m w cnt b = some r) : Arith S (.natRec .nat z s m) r.1 := by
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
      · dsimp only at h
        split at h
        · rename_i hc
          obtain ⟨rfl, hc⟩ := hc
          unfold_fast at hc h
          exact .recLit hc (hev h)
        · cases h

theorem arithIf_some {c : Prop} [Decidable c] {ev : Nat → Tm d n → Option (Nat × Nat)}
    (hev : ∀ {b t r}, ev b t = some r → Arith S t r.1) {t : Tm d n} {b : Nat}
    {k : Nat → Nat → Option (Nat × Nat)} {r : Nat × Nat} (h : arithIf c ev t b k = some r) :
    ∃ v b, (c → Arith S t v) ∧ k v b = some r := by
  unfold arithIf at h
  split at h
  · obtain ⟨v, b, ht, h⟩ := arithThen_some h
    exact ⟨v, b, fun _ => hev ht, h⟩
  · rename_i hc
    exact ⟨0, b, fun h => absurd h hc, h⟩

private theorem litArithDivMod_arith {ev : Nat → Nat → Tm d n → Option (Nat × Nat)}
    (hev : ∀ {w b t r}, ev w b t = some r → Arith S t r.1) {p : Tm d n} {fst : Bool} {w b : Nat}
    {r : Nat × Nat} (h : litArithDivMod S ev p fst w b = some r) :
    ∃ x y q u xv yv qv uv, divModArgs? S p = some (x, y, q, u) ∧ Arith S x xv ∧
      (xv ≠ 0 ∨ fst = false → Arith S u uv) ∧
      (uv < xv ∧ (uv + 1 < xv ∨ fst = false) → Arith S y yv) ∧ (fst = true → Arith S q qv) ∧
      r.1 = if fst then divModQuot xv yv qv uv else divModRest xv yv uv := by
  unfold litArithDivMod at h
  split at h
  · rename_i x y q u hp
    obtain ⟨xv, _, hx, h⟩ := arithThen_some h
    obtain ⟨uv, _, hu, h⟩ := arithIf_some hev h
    obtain ⟨yv, _, hy, h⟩ := arithIf_some hev h
    obtain ⟨qv, _, hq, h⟩ := arithIf_some hev h
    cases h
    exact ⟨x, y, q, u, xv, yv, qv, uv, hp, hev hx, hu, hy, hq, rfl⟩
  · cases h

private theorem litArithStep_arith {ev : Nat → Nat → Tm d n → Option (Nat × Nat)}
    (hev : ∀ {w b t r}, ev w b t = some r → Arith S t r.1) {w b : Nat} {t : Tm d n} {r : Nat × Nat}
    (h : litArithStep S ev w b t = some r) : Arith S t r.1 := by
  unfold litArithStep at h
  split at h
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
        have := Arith.sub (yv := 0) (y := y) hx (hev hxv) (fun hne => absurd h0 hne)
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

theorem litArith_arith : ∀ {g w b : Nat} {t : Tm d n} {r : Nat × Nat},
    litArith S g w b t = some r → Arith S t r.1
  | 0, _, _, _, _, h => by cases h
  | _ + 1, _, 0, _, _, h => by cases h
  | _ + 1, _, _ + 1, _, _, h => litArithStep_arith (ev := litArith S _) (fun h => litArith_arith h) h

theorem litCall_arith [cmp : GlueCmp] {t : Tm d n} {v : Nat} (h : litCall? S t = some v) :
    Arith S t v := by
  unfold litCall? at h
  split at h
  · cases h
  · split at h
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact litArith_arith hr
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

/-- **An arithmetic term equals its value.** -/
theorem Arith.sound (hSig : SigWf S) {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {v : Nat}
    (h : Arith S t v) : HasType S Φ Γ t .nat → TmEq S Φ Γ t (.natLit v) .nat := by
  induction h with
  | natLit k => exact fun ht => .refl ht
  | zero => exact fun ht => (TmEq.natLit_zero ht.ctxWf).sym
  | succ _ ih =>
      exact fun ht => (TmEq.succ_cong (ih (ht.inv_succ hSig).1)).trans (TmEq.natLit_succ _ ht.ctxWf).sym
  | ann _ ih =>
      intro ht
      obtain ⟨hA, he, hTyEq⟩ := ht.inv_ann hSig
      have hstep := TmEq.conv (.ann_beta hA he) hTyEq
      exact hstep.trans (ih (hstep.hasTypes hSig).2)
  | const hc _ ih =>
      intro ht
      have hstep := constBody_delta hSig hc ht
      exact hstep.trans (ih (hstep.hasTypes hSig).2)
  | call2 hc hb _ ih =>
      intro ht
      obtain ⟨_, _, hstep⟩ := const2_step hSig hc hb ht
      exact hstep.trans (ih (hstep.hasTypes hSig).2)
  | recZero _ _ ihm ihz =>
      intro ht
      obtain ⟨hC, hz, hs, hm, _⟩ := ht.inv_natRec hSig
      obtain ⟨_, _, h1⟩ := natRec_scrut hSig ht (ihm hm)
      exact h1.trans ((natRec_lit_zero hSig (h1.hasTypes hSig).2).trans (ihz hz))
  | @recSucc z m r k _ _ ihm ihz =>
      intro ht
      obtain ⟨hC, hz, hs, hm, _⟩ := ht.inv_natRec hSig
      obtain ⟨_, _, h1⟩ := natRec_scrut hSig ht (ihm hm)
      exact h1.trans (natRec_values (g := fun i => r + i) hz hs (ihz hz)
        (fun i => (TmEq.natLit_succ (r + i) ht.ctxWf).sym) k)
  | recOp hop _ _ _ ihm ihz iha =>
      intro ht
      obtain ⟨hC, hz, hs, hm, _⟩ := ht.inv_natRec hSig
      obtain ⟨_, _, h1⟩ := natRec_scrut hSig ht (ihm hm)
      exact h1.trans (natRec_litOp_sound hSig hop hz hs (ihz hz)
        (iha (litStepOp_hasType hSig hop ht.ctxWf hs)) _)
  | recLit hc _ ih =>
      intro ht
      have hstep := (natRec_lit_succ hSig ht).2
      rw [hc] at hstep
      exact hstep.trans (ih (hstep.hasTypes hSig).2)
  | sub hf _ _ ihx ihy =>
      intro ht
      obtain ⟨hx, hy, hval⟩ := subArg_sound hSig hf ht
      exact hval (ihx hx) (fun h0 => ihy h0 hy)
  | divModFst hp _ _ _ _ ihx ihu ihy ihq =>
      intro ht
      obtain ⟨_, _, hP, _⟩ := ht.inv_fst hSig
      obtain ⟨hx, hy, hq, hu, _, _⟩ := divModArgs_sound hSig hp hP
      exact divMod_fst_sound hSig hp ht (ihx hx) (fun h0 => ihu h0 hu) (fun h0 => ihy h0 hy) (ihq hq)
  | divModSnd hp _ _ _ ihx ihu ihy =>
      intro ht
      obtain ⟨_, _, hP, _⟩ := ht.inv_snd hSig
      obtain ⟨hx, hy, hq, hu, _, _⟩ := divModArgs_sound hSig hp hP
      exact divMod_snd_sound hSig hp ht (ihx hx) (ihu hu) (fun h0 => ihy h0 hy)
  | subRec _ _ ihx ihy =>
      intro ht
      obtain ⟨hx, hy⟩ := subRec_args hSig ht
      exact subRec_sound hSig ht (ihx hx) (fun h0 => ihy h0 hy)
  | @subMatch x y xv yv _ _ ihx ihy =>
      intro ht
      obtain ⟨hC, hz, hs, hy, _⟩ := ht.inv_natRec hSig
      obtain ⟨_, _, h1⟩ := natRec_scrut hSig ht (ihy hy)
      have hx := ihx (hz.inv_succ hSig).1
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

theorem unshift2_tshift2 (a : Tm d n) : unshift2? a.tshift.tshift = some a := by
  unfold unshift2?
  dsimp only
  unfold_fast
  have h : a.tshift.tshift.tsubst (TSub.pair2 .zero .zero) = a := tsubst2_shift2 a .zero .zero
  rw [h, Tm.beqFast_eq]
  simp only [decide_true, ↓reduceIte]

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
      have := Arith.recOp hop ha .zero hb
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
    | natLit _ => exact .natLit _
    | zero => exact .zero
    | succ h => exact .succ h
    | ann h => simp only [whnfTm, stepTm]; exact ih f (Nat.le_refl f) h
    | const hc h => rw [whnfTm_constBody hc]; exact ih f (Nat.le_refl f) h
    | @call2 c ls b t x y v hc hb h =>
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
    | @recSucc z m r k hm hz =>
        refine whnfTm_natRec_okOr (ih f (Nat.le_refl f) hm) (fun h0 => ?_) (fun u w hw hu => ?_)
        · subst h0; exact ih f (Nat.le_refl f) hz
        · subst hw; exact ih f (Nat.le_refl f) (.succ (.recSucc hu hz))
    | @recOp z m a s op r k av hop hm hz ha =>
        refine whnfTm_natRec_okOr (ih f (Nat.le_refl f) hm) (fun h0 => ?_) (fun u w hw hu => ?_)
        · subst h0; rw [LitOp.iter_zero]; exact ih f (Nat.le_refl f) hz
        · subst hw
          have hrec := Arith.recOp hop hu hz ha
          obtain ⟨c, ls, hc, rfl⟩ := litStepOp_spec hop
          rw [litStepOp_tsubst2, LitOp.iter_succ]
          exact ih f (Nat.le_refl f) (.litOp hc ha hrec)
    | @recLit z s k v hc h =>
        simp only [whnfTm, stepTm]
        cases f with
        | zero => trivial
        | succ f =>
            have h := ih _ (Nat.le_refl _) h
            simp only [whnfTm, stepTm, elimTm, CheckOutcome.bind, natCanon] at h ⊢
            unfold_fast at h ⊢
            rw [Tm.tsubst2] at hc
            rw [hc]
            exact h
    | @sub fn x y xv yv hf hx hy =>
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
    | @subMatch x y xv yv hx hy =>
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
