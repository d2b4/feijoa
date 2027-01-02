import Feijoa.Kernel.Eval.Lit
import Feijoa.Kernel.Eval.LitUnique

/-!
# The Closed Forms Lose Nothing (`Feijoa.Kernel.Eval.LitWay`)

The literal evaluator can compute arithmetic by its definitions, one step at a time (`LitWay.unrolled`),
or by closed forms (`LitWay.closed`), which is what `checkDecl` uses. `LitWay.noLoops` is between the two: it is
what `checkDecl` used before. This file proves that each way finds what the ways before it find, with the same fuel:

- `litAll_arith`: in each way, the evaluator reports the value of an arithmetic term (`Arith`) or runs out of fuel
  or budget. It never reports another number and never gives up. This rests on `ArithE.unique`.
- `litIter_litOp`: steps that apply an operation to a fixed number go to the closed form of the steps,
  and take at least the budget that the closed form is charged.
- `evalNatLit_le`: so an answer of the evaluator in one way is its answer in each later way.

All proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

section LitWay

variable {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}

/-! ## 1. The budget only shrinks -/

/-- `ev` leaves at most the budget that it was given. -/
def LitSpends (ev : Nat → Tm d n → LitResult) : Prop :=
  ∀ {b : Nat} {t : Tm d n} {v b' : Nat}, ev b t = .ok (some (v, b')) → b' ≤ b

private theorem litAdd_ok {j : Nat} {o : LitResult} {v b' : Nat}
    (h : litAdd j o = .ok (some (v, b'))) : ∃ w, o = .ok (some (w, b')) := by
  obtain ⟨o', ho, hm⟩ := CheckOutcome.map_ok h
  cases o' with
  | none => cases hm
  | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      exact ⟨p.1, by rw [ho, ← hm.2]⟩

private theorem litIter_spends {ev : Nat → Tm d n → LitResult} (hev : LitSpends ev)
    {s : Tm d (n + 2)} : ∀ {k i r b v b' : Nat}, litIter ev s k i r b = .ok (some (v, b')) → b' ≤ b
  | 0, _, _, _, _, _, h => by cases h; exact Nat.le_refl _
  | _ + 1, _, _, 0, _, _, h => by cases h
  | k + 1, i, r, b + 1, _, _, h => by
      simp only [litIter] at h
      split at h
      · rename_i hstep
        have h1 := hev hstep
        have h2 := litIter_spends hev h
        omega
      all_goals cases h

private theorem litRec_spends [cmp : GlueCmp] {ev : Nat → Tm d n → LitResult} (hev : LitSpends ev)
    {z : Tm d n} {s : Tm d (n + 2)} {cnt b v b' : Nat}
    (h : litRec S ev z s cnt b = .ok (some (v, b'))) : b' ≤ b := by
  unfold litRec at h
  split at h
  · obtain ⟨_, h⟩ := litAdd_ok h; exact hev h
  · split at h
    · exact hev h
    · dsimp only at h
      split at h
      · exact hev h
      · split at h
        · obtain ⟨o, hz, h⟩ := CheckOutcome.bind_ok h
          cases o with
          | none => cases h
          | some p => exact Nat.le_trans (litIter_spends hev h) (hev hz)
        · obtain ⟨o, hz, h⟩ := CheckOutcome.bind_ok h
          cases o with
          | none => cases h
          | some p => exact Nat.le_trans (litIter_spends hev h) (hev hz)
        · obtain ⟨_, _, hz, h⟩ := litThen_ok h
          obtain ⟨_, _, ha, h⟩ := litThen_ok h
          have h1 := hev hz
          have h2 := hev ha
          split at h
          · cases h; omega
          · cases h

private theorem litHead_spends [cmp : GlueCmp] {ev : Nat → Tm d n → LitResult} (hev : LitSpends ev)
    (f : Nat) : LitSpends (litHead f S Φ Γ ev) := by
  intro b t v b' h
  unfold litHead at h
  split at h
  · cases h; exact Nat.le_refl _
  · cases h; exact Nat.le_refl _
  · obtain ⟨o, hm, h⟩ := CheckOutcome.bind_ok h
    cases o with
    | none => cases h
    | some p => exact Nat.le_trans (litRec_spends hev h) (hev hm)
  · split at h
    · split at h
      · exact hev h
      · cases h
    · cases h
  · exact hev h
  · obtain ⟨_, _, h⟩ := CheckOutcome.bind_ok h
    split at h
    · exact hev h
    · cases h
  · obtain ⟨_, _, h⟩ := CheckOutcome.bind_ok h
    split at h
    · cases h; exact Nat.le_refl _
    · cases h; exact Nat.le_refl _
    · obtain ⟨_, h⟩ := litAdd_ok h; exact hev h
    · cases h

theorem litAll_spends [cmp : GlueCmp] : ∀ (f : Nat) {b : Nat} {t : Tm d n} {v b' : Nat},
    litAll S Φ Γ f b t = .ok (some (v, b')) → b' ≤ b
  | 0, _, _, _, _, h => by cases h
  | f + 1, b, t, v, b', h => by
      simp only [litAll, litStep] at h
      have key : ∀ {t : Tm d n} {v b' : Nat}, (match litCall? S t with
          | some v => .ok (some (v, b))
          | none => litHead f S Φ Γ (litAll S Φ Γ f) b t) = CheckOutcome.ok (some (v, b')) →
          b' ≤ b := by
        intro t v b' h
        split at h
        · cases h; exact Nat.le_refl _
        · exact litHead_spends (litAll_spends f) f h
      split at h
      · exact key h
      · obtain ⟨_, h⟩ := litAdd_ok h; exact key h

/-! ## 2. Arithmetic terms -/

/-- `o` ran out of fuel or budget, or it is the value `v` with at least `c` of the budget `b` spent. -/
abbrev LitIs (v b c : Nat) (o : LitResult) : Prop :=
  OkOr (fun r => ∃ b', r = some (v, b') ∧ b' + c ≤ b) o

theorem LitIs.add {v b c : Nat} {o : LitResult} (j : Nat) (h : LitIs v b c o) :
    LitIs (v + j) b c (litAdd j o) := by
  cases o with
  | outOfFuel _ => trivial
  | error _ => exact h
  | ok o => obtain ⟨b', rfl, hb⟩ := h; exact ⟨b', rfl, hb⟩

theorem LitIs.bind {v b c w e : Nat} {o : LitResult} {k : Option (Nat × Nat) → LitResult}
    (h : LitIs v b c o) (hk : ∀ b', b' + c ≤ b → LitIs w b' e (k (some (v, b')))) :
    LitIs w b (c + e) (o.bind k) := by
  refine OkOr.bind h fun r hr => ?_
  obtain ⟨b', rfl, hb⟩ := hr
  have h2 := hk b' hb
  revert h2
  cases k (some (v, b')) with
  | outOfFuel _ => exact id
  | error _ => exact id
  | ok o => rintro ⟨b'', rfl, hb'⟩; exact ⟨b'', rfl, by omega⟩

theorem LitIs.weaken {v b b₂ c e : Nat} {o : LitResult} (h : LitIs v b c o) (hb : b ≤ b₂)
    (he : e ≤ c) : LitIs v b₂ e o := by
  cases o with
  | outOfFuel _ => trivial
  | error _ => exact h
  | ok o => obtain ⟨b', rfl, hb'⟩ := h; exact ⟨b', rfl, by omega⟩

/-- An evaluator that reports the values of arithmetic terms. -/
def LitArithOk (S : Sig) (ev : Nat → Tm d n → LitResult) : Prop :=
  ∀ (b : Nat) {t : Tm d n} {v : Nat}, Arith S t v → LitIs v b 0 (ev b t)

/-- Steps that apply an operation to an arithmetic term go to the closed form, one unit of the budget
    for each at least. -/
theorem litIter_arith {ev : Nat → Tm d n → LitResult} (hev : LitArithOk S ev) {c : DeclId}
    {ls : List Lvl} {op : LitOp} (hc : litOp? S c ls = some op) {a : Tm d n} {av : Nat}
    (ha : Arith S a av) : ∀ (k i r b : Nat),
      LitIs (op.iter av k r) b k
        (litIter ev (.app (.app (.const c ls) a.tshift.tshift) (.var 0)) k i r b)
  | 0, _, r, b => ⟨b, by rw [LitOp.iter_zero], Nat.le_refl b⟩
  | _ + 1, _, _, 0 => trivial
  | k + 1, i, r, b + 1 => by
      have h1 := hev b (ArithE.litOp hc ha (.natLit r))
      simp only [litIter, Tm.tsubst2Fast_eq]
      rw [litStepOp_tsubst2]
      revert h1
      cases ev b (.app (.app (.const c ls) a) (.natLit r)) with
      | outOfFuel _ => exact fun _ => trivial
      | error _ => exact False.elim
      | ok o =>
          rintro ⟨b', rfl, hb⟩
          have h2 := litIter_arith hev hc ha k (i + 1) (op.eval av r) b'
          rw [LitOp.iter_shift] at h2
          dsimp only
          revert h2
          cases litIter ev (.app (.app (.const c ls) a.tshift.tshift) (.var 0)) k (i + 1)
            (op.eval av r) b' with
          | outOfFuel _ => exact id
          | error _ => exact id
          | ok o => rintro ⟨b'', rfl, hb'⟩; exact ⟨b'', rfl, by omega⟩

private theorem litStepOp_not_add {c : DeclId} {ls : List Lvl} {a : Tm d (n + 2)} :
    (peelSucc 0 (Tm.app (.app (.const c ls) a) (.var 0) : Tm d (n + 2))).2 ≠ .var 0 := by
  intro h; cases h

private theorem litStepOp_uses {c : DeclId} {ls : List Lvl} {a z : Tm d n} {s : Tm d (n + 2)}
    {k : Nat} :
    (Tm.app (.app (.const c ls) a.tshift.tshift) (.var 0) : Tm d (n + 2)).tsubst2 (.natLit k)
      (.natRec .nat z s (.natLit k)) ≠
    (Tm.app (.app (.const c ls) a.tshift.tshift) (.var 0) : Tm d (n + 2)).tsubst2 (.natLit k)
      (.natLit 0) := by
  rw [litStepOp_tsubst2, litStepOp_tsubst2]
  intro h; cases h

private theorem succIter_uses {z : Tm d n} {s : Tm d (n + 2)} {u w : Tm d n} :
    ∀ c : Nat, (succIter c (.var 0) : Tm d (n + 2)).tsubst2 u (.natRec .nat z s w) ≠
      (succIter c (.var 0) : Tm d (n + 2)).tsubst2 u (.natLit 0)
  | 0 => fun h => by cases h
  | c + 1 => fun h => by
      rw [Tm.tsubst2, Tm.tsubst2, succIter, Tm.tsubst, Tm.tsubst] at h
      injection h with _ _ _ h
      exact succIter_uses c h

section Arithmetic

variable [cmp : GlueCmp]

/-- What holds of every answer of `whnfTm` holds of the answers of `headTm`. -/
theorem headTm_okOr {P : Tm d n → Prop} {t : Tm d n} {u : Bool} (h : ∀ f, OkOr P (whnfTm f u S Φ Γ t))
    (f : Nat) : OkOr P (headTm f u S Φ Γ t) := by
  cases e : headTm f u S Φ Γ t with
  | ok r => have ⟨F, hF⟩ := headTm_ok e; have := h F; rw [hF] at this; exact this
  | error s => exact headTm_noError t s e
  | outOfFuel _ => trivial

/-- A recursion that applies an operation, over a numeral. -/
theorem litRec_op {ev : Nat → Tm d n → LitResult} (hlit : cmp.lit = .unrolled)
    (hev : LitArithOk S ev) {c : DeclId} {ls : List Lvl} {op : LitOp}
    (hc : litOp? S c ls = some op) {z a : Tm d n} {r av : Nat} (hz : Arith S z r)
    (ha : Arith S a av) (k b : Nat) :
    LitIs (op.iter av k r) b k
      (litRec S ev z (.app (.app (.const c ls) a.tshift.tshift) (.var 0)) k b) := by
  unfold litRec
  rw [ite_eq_right litStepOp_not_add]
  cases k with
  | zero => rw [LitOp.iter_zero]; exact hev b hz
  | succ k =>
      dsimp only
      unfold_fast
      have hne := litStepOp_uses (c := c) (ls := ls) (a := a) (z := z)
        (s := .app (.app (.const c ls) a.tshift.tshift) (.var 0)) (k := k)
      rw [Tm.tsubst2, Tm.tsubst2] at hne
      rw [ite_eq_right hne, hlit]
      have := (hev b hz).bind (k := fun
        | none => .ok none
        | some (r0, b1) => litIter ev (.app (.app (.const c ls) a.tshift.tshift) (.var 0)) (k + 1) 0
            r0 b1) (fun b' _ => litIter_arith hev hc ha (k + 1) 0 r b')
      rw [Nat.zero_add] at this
      exact this

omit cmp in
private theorem succIter_arith {ρ : NatEnv n} : ∀ {i : Nat} {t : Tm d n} {v : Nat},
    ArithE S ρ (succIter i t) v → ∃ w, v = w + i ∧ ArithE S ρ t w
  | 0, _, v, h => ⟨v, rfl, h⟩
  | i + 1, t, v, h => by
      cases h with
      | succ h =>
          obtain ⟨w, rfl, hw⟩ := succIter_arith h
          exact ⟨w, by omega, hw⟩

omit cmp in
/-- A step that is iterated goes through the values of the recursion. -/
private theorem litIter_values {ev : Nat → Tm d n → LitResult} (hev : LitArithOk S ev)
    {s : Tm d (n + 2)} {g : Nat → Nat} : ∀ (k i b : Nat),
      (∀ j, j < i + k → Arith S (s.tsubst2 (.natLit j) (.natLit (g j))) (g (j + 1))) →
      LitIs (g (i + k)) b 0 (litIter ev s k i (g i) b)
  | 0, _, b, _ => ⟨b, rfl, Nat.le_refl b⟩
  | _ + 1, _, 0, _ => trivial
  | k + 1, i, b + 1, hs => by
      have h1 := hev b (hs i (by omega))
      simp only [litIter, Tm.tsubst2Fast_eq]
      revert h1
      cases ev b (s.tsubst2 (.natLit i) (.natLit (g i))) with
      | outOfFuel _ => exact fun _ => trivial
      | error _ => exact False.elim
      | ok o =>
          rintro ⟨b', rfl, hb⟩
          have h2 := litIter_values hev k (i + 1) b' fun j hj => hs j (by omega)
          rw [show i + 1 + k = i + (k + 1) by omega] at h2
          exact h2.weaken (by omega) (Nat.zero_le _)

omit cmp in
/-- The values of a recursion whose step adds `c`. -/
private theorem succIter_values {ρ : NatEnv n} {c k : Nat} {g : Nat → Nat}
    (hs : ∀ i, i < k → ArithE S ((ρ.push i).push (g i)) (succIter c (.var 0) : Tm d (n + 2)) (g (i + 1))) :
    ∀ i, i ≤ k → g i = g 0 + c * i
  | 0, _ => rfl
  | i + 1, h => by
      obtain ⟨w, hw, hv⟩ := succIter_arith (hs i h)
      cases hv with
      | var hv =>
          cases hv
          rw [hw, succIter_values hs i (by omega), Nat.mul_succ, Nat.add_assoc]

/-- The steps of a recursion, one by one or in closed form, go to its last value. -/
private theorem litRec_steps {ev : Nat → Tm d n → LitResult} (hev : LitArithOk S ev) {z : Tm d n}
    {s : Tm d (n + 2)} {g : Nat → Nat} {k : Nat} (b : Nat) (hz : Arith S z (g 0))
    (hs : ∀ i, i < k + 1 → ArithE S ((NatEnv.unknown.push i).push (g i)) s (g (i + 1))) :
    LitIs (g (k + 1)) b 0 (match cmp.lit, litStepOp? S s with
      | .unrolled, _ | _, none => litRecIter ev z s (k + 1) b
      | _, some (op, a) => litOpIter ev op z a (k + 1) b) := by
  have hiter : LitIs (g (k + 1)) b 0 (litRecIter ev z s (k + 1) b) := by
    have := (hev b hz).bind (e := 0) (k := fun
      | none => .ok none
      | some (r0, b1) => litIter ev s (k + 1) 0 r0 b1) (v := g 0) (w := g (0 + (k + 1)))
      (fun b' _ => litIter_values hev (k + 1) 0 b' fun j hj =>
        (hs j (by omega)).tsubst2 (.natLit j) (.natLit (g j)))
    rw [Nat.zero_add] at this
    exact this
  have hop : ∀ op a, litStepOp? S s = some (op, a) → LitIs (g (k + 1)) b 0 (litOpIter ev op z a (k + 1) b) := by
    intro op a hop
    obtain ⟨⟨av, ha⟩, hg⟩ := recOp_inv hop rfl fun i hi => hs i (Nat.lt_succ_of_le hi)
    rw [hg av fun _ h => ha.unique h]
    refine (hev b hz).bind (c := 0) (e := 0) fun b1 _ => (hev b1 ha).bind (c := 0) (e := 0) fun b2 _ => ?_
    dsimp only
    split
    · exact ⟨_, rfl, Nat.sub_le _ _⟩
    · trivial
  cases cmp.lit <;> cases e : litStepOp? S s <;> first | exact hiter | exact hop _ _ e

/-- One level of the evaluator at an arithmetic term. -/
theorem litHead_arith (f : Nat) {ev : Nat → Tm d n → LitResult}
    (hev : LitArithOk S ev) (b : Nat) {t : Tm d n} {v : Nat} (h : Arith S t v) :
    LitIs v b 0 (litHead f S Φ Γ ev b t) := by
  -- A recursion over a scrutinee with the value `k`.
  have hrec : ∀ {z m : Tm d n} {s : Tm d (n + 2)} {k v : Nat}, Arith S m k →
      (∀ b, LitIs v b 0 (litRec S ev z s k b)) →
      LitIs v b 0 (litHead f S Φ Γ ev b (.natRec .nat z s m)) := by
    intro z m s k v hm hk
    exact (hev b hm).bind (k := fun
      | none => .ok none
      | some (cnt, b1) => litRec S ev z s cnt b1) (fun b' _ => hk b')
  -- A function that normalizes to a λ.
  have happ : ∀ {fn y : Tm d n} {v : Nat},
      OkOr (fun t => ∃ A b, t = .lam A b ∧ Arith S (b.tsubst1 y) v) (headTm f true S Φ Γ fn) →
      LitIs v b 0 (litHead f S Φ Γ ev b (.app fn y)) := by
    intro fn y v hfn
    refine OkOr.bind hfn fun t ht => ?_
    obtain ⟨A, body, rfl, hb⟩ := ht
    dsimp only
    unfold_fast
    exact hev b hb
  -- Any other term: the evaluator normalizes it.
  have hnf : ∀ {t : Tm d n} {v : Nat}, Arith S t v → LitIs v b 0
      ((headTm f true S Φ Γ t).bind fun
        | .natLit k => .ok (some (k, b))
        | .zero => .ok (some (0, b))
        | .succ u => litAdd 1 (ev b u)
        | _ => .ok none) := by
    intro t v h
    refine OkOr.bind (headTm_okOr h.whnf f) fun t ht => ?_
    cases ht with
    | natLit k => exact ⟨b, rfl, Nat.le_refl b⟩
    | zero => exact ⟨b, rfl, Nat.le_refl b⟩
    | succ hu => exact (hev b hu).add 1
  -- A recursion through the values `g`.
  have hiter : ∀ {z m : Tm d n} {s : Tm d (n + 2)} {k : Nat} {g : Nat → Nat}, Arith S m k → Arith S z (g 0) →
      (∀ i, i < k → ArithE S ((NatEnv.unknown.push i).push (g i)) s (g (i + 1))) →
      LitIs (g k) b 0 (litHead f S Φ Γ ev b (.natRec .nat z s m)) := by
    intro z m s k g hm hz hs
    refine hrec hm fun b => ?_
    unfold litRec
    split
    · rename_i hadd
      obtain ⟨i, _, hi⟩ := peelSucc_spec 0 s
      rw [hadd] at hi
      subst hi
      rw [succIter_values hs k (Nat.le_refl k), show (peelSucc 0 (succIter i (.var 0) : Tm d (n + 2))).1 = i by omega]
      exact (hev b hz).add (i * k)
    · cases k with
      | zero => exact hev b hz
      | succ k =>
          dsimp only
          unfold_fast
          split
          · rename_i hc
            have h1 := (hs k (Nat.lt_succ_self k)).tsubst2 (.natLit k)
              (.recIter g (.natLit k) hz fun i hi => hs i (by omega))
            rw [Tm.tsubst2, hc] at h1
            exact hev b h1
          · exact litRec_steps hev b hz hs
  cases h with
  | natLit k => exact ⟨b, rfl, Nat.le_refl b⟩
  | zero => exact ⟨b, rfl, Nat.le_refl b⟩
  | succ h => exact hnf (.succ h)
  | ann h => exact hev b h
  | const hc h =>
      obtain ⟨A, body, u, hlu, hlen, rfl⟩ := constBody_spec hc
      simp only [litHead, hlu, hlen, ↓reduceIte, Tm.closedShiftFast_eq]
      exact hev b h
  | var hx => cases hx
  | call1 hc hb h =>
      refine happ (headTm_okOr (fun f => ?_) f)
      cases f with
      | zero => trivial
      | succ f =>
          rw [whnfTm_constBody hc, hb]
          cases f with
          | zero => trivial
          | succ f => exact ⟨_, _, rfl, h⟩
  | call2 hc hb h =>
      refine happ ((headTm_okOr (whnfTm_const2_okOr hc hb _) f).imp fun t ht => ?_)
      subst ht
      exact ⟨_, _, rfl, by rw [tsubst_lift_single]; exact h⟩
  | @recZero _ _ z m s r hm hz =>
      refine hrec hm fun b => ?_
      unfold litRec
      split
      · rw [Nat.mul_zero]; exact (hev b hz).add 0
      · exact hev b hz
  | @recSucc _ _ z m r k hm hz =>
      refine hrec hm fun b => ?_
      unfold litRec
      have hadd : (peelSucc 0 (Tm.succ (.var 0) : Tm d (n + 2))).2 = .var 0 := rfl
      rw [ite_eq_left hadd, show r + k = r + 1 * k by rw [Nat.one_mul]]
      exact (hev b hz).add (1 * k)
  | @recOp _ _ _ _ _ _ op r k av hop hm hz ha =>
      exact hiter (g := fun i => op.iter av i r) hm ((op.iter_zero av r).symm ▸ hz) fun i _ => recOp_steps hop ha r i
  | @recConst _ _ z m t k v hm ht =>
      refine hrec hm fun b => ?_
      have hc : ∀ w, t.tshift.tsubst2 (.natLit k) w = t.tsubst1 (.natLit k) := tshift_tsubst2 t _
      unfold litRec
      split
      · rename_i hadd
        obtain ⟨i, _, hi⟩ := peelSucc_spec 0 t.tshift
        rw [hadd] at hi
        exact absurd (by rw [hi, hc, hc]) (succIter_uses (z := z) (s := t.tshift) (u := .natLit k) (w := .natLit k) i)
      · dsimp only
        unfold_fast
        simp only [Tm.tsubst2] at hc
        rw [hc, hc, ite_eq_left rfl]
        exact hev b (ht.tsubst1 (.natLit k))
  | recIter g hm hz hs => exact hiter hm hz hs
  | sub hf hx hy => exact happ (headTm_okOr (whnfTm_subArg_lam hf hx hy) f)
  | divModFst hp hx hu hy hq => exact hnf (.divModFst hp hx hu hy hq)
  | divModSnd hp hx hu hy => exact hnf (.divModSnd hp hx hu hy)
  | subRec hx hy => exact happ (headTm_okOr (fun _ => whnfTm_subRec_lam (fun g _ _ _ h => h.whnf g) hx hy) f)
  | @subMatch _ _ x y xv yv hx hy =>
      refine hrec hy fun b => ?_
      unfold litRec
      have hne : (peelSucc 0 (Tm.app (subRec x).tshift.tshift (.var 1) : Tm d (n + 2))).2 ≠
          .var 0 := by intro h; cases h
      rw [ite_eq_right hne]
      cases yv with
      | zero => exact hev b (.succ hx)
      | succ w =>
          dsimp only
          unfold_fast
          have h1 := fun v : Tm d n => subMatch_step x (.natLit w) v
          simp only [Tm.tsubst2] at h1
          rw [h1, h1, ite_eq_left rfl, Nat.add_sub_add_right]
          exact hev b (.subRec hx (fun _ => .natLit w))

/-- **The evaluator goes to the value of an arithmetic term**, whichever way it computes numbers. -/
theorem litAll_arith : ∀ f : Nat, LitArithOk S (litAll S Φ Γ f)
  | 0 => fun _ _ _ _ => trivial
  | f + 1 => @fun b t v h => by
      obtain ⟨i, hi, ht⟩ := peelSucc_spec 0 t
      rw [← ht] at h
      obtain ⟨w, rfl, hw⟩ := succIter_arith h
      have hcall : LitIs w b 0 (match litCall? S (peelSucc 0 t).2 with
          | some v => .ok (some (v, b))
          | none => litHead f S Φ Γ (litAll S Φ Γ f) b (peelSucc 0 t).2) := by
        cases hc : litCall? S (peelSucc 0 t).2 with
        | some v => rw [hw.unique (litCall_arith hc)]; exact ⟨b, rfl, Nat.le_refl b⟩
        | none => exact litHead_arith (Φ := Φ) (Γ := Γ) f (litAll_arith f) b hw
      simp only [litAll, litStep]
      rw [hi, Nat.zero_add]
      split
      · rename_i h0; subst h0; exact hcall
      · exact hcall.add i

end Arithmetic

/-! ## 3. Recognized steps, with and without closed forms -/

theorem LitLe.value {o₁ o₂ : LitResult} {v b : Nat} (h : LitLe o₁ o₂) (h₁ : o₁ = .ok (some (v, b))) :
    ∃ b', b ≤ b' ∧ o₂ = .ok (some (v, b')) := by subst h₁; exact h

/-- What one step of an operation leaves, and what evaluating the operation's fixed number `a`
    leaves: the same outcome, and the value of the step from the value of `a`. -/
def StepLe (op : LitOp) (r e : Nat) (o oa : LitResult) : Prop :=
  match o with
  | .outOfFuel _ => True
  | .error err => oa = .error err
  | .ok none => oa = .ok none
  | .ok (some (v, b')) => ∃ av b'', oa = .ok (some (av, b'')) ∧ v = op.eval av r ∧
      b' + op.weight av ≤ b'' + e

variable {c₁ c₂ : GlueCmp}

/-- One step that applies a recognized operation, without closed forms, evaluates the fixed number. -/
theorem litAll_step (hlit : c₁.lit = .unrolled) {ev₂ : Nat → Tm d n → LitResult} {f : Nat}
    (hev : ∀ g, g ≤ f → LitMono (litAll (cmp := c₁) S Φ Γ g) ev₂) {c : DeclId} {ls : List Lvl}
    {op : LitOp} (hc : litOp? S c ls = some op) (a : Tm d n) (r : Nat) {b b₂ : Nat} (hb : b ≤ b₂) :
    StepLe op r 1 (litAll (cmp := c₁) S Φ Γ f b (.app (.app (.const c ls) a) (.natLit r))) (ev₂ b₂ a) := by
  cases f with
  | zero => trivial
  | succ f =>
  have hcall : ∀ t : Tm d n, litCall? (cmp := c₁) S t = none := fun t => by unfold litCall?; rw [hlit]
  -- The recursion that the operation unfolds to, over the value of `a`.
  have hrec : ∀ {z : Tm d n} {s : Tm d (n + 2)},
      (∀ g cnt b, g < f → LitIs (op.eval cnt r) b (op.weight cnt - 1)
        (litRec (cmp := c₁) S (litAll (cmp := c₁) S Φ Γ g) z s cnt b)) →
      StepLe op r 1 (litAll (cmp := c₁) S Φ Γ f b (.natRec .nat z s a)) (ev₂ b₂ a) := by
    intro z s hs
    cases f with
    | zero => trivial
    | succ g =>
        have h0 : litAll (cmp := c₁) S Φ Γ (g + 1) b (.natRec .nat z s a) =
            (litAll (cmp := c₁) S Φ Γ g b a).bind fun
              | none => .ok none
              | some (cnt, b1) => litRec (cmp := c₁) S (litAll (cmp := c₁) S Φ Γ g) z s cnt b1 := by
          have : (peelSucc 0 (Tm.natRec .nat z s a)) = (0, .natRec .nat z s a) := rfl
          simp only [litAll, litStep, this, ↓reduceIte, hcall]
          rfl
        rw [h0]
        have ha := hev g (by omega) a hb
        revert ha
        cases litAll (cmp := c₁) S Φ Γ g b a with
        | outOfFuel _ => exact fun _ => trivial
        | error e => exact id
        | ok o =>
            cases o with
            | none => exact id
            | some p =>
                obtain ⟨cnt, b1⟩ := p
                rintro ⟨b'', hb'', h2⟩
                have h3 := hs g cnt b1 (Nat.lt_succ_self g)
                simp only [CheckOutcome.bind]
                revert h3
                cases litRec (cmp := c₁) S (litAll (cmp := c₁) S Φ Γ g) z s cnt b1 with
                | outOfFuel _ => exact fun _ => trivial
                | error _ => exact False.elim
                | ok o =>
                    rintro ⟨b', rfl, hb'⟩
                    have hw : 1 ≤ op.weight cnt := by cases op <;> simp [LitOp.weight]
                    exact ⟨cnt, b'', h2, rfl, by omega⟩
  -- The call unfolds to that recursion.
  have hunf : ∀ {b0 : Tm 0 0} {t : Tm d (n + 2)}, constBody? S c ls = some b0 →
      b0.closedShift = (.lam .nat (.lam .nat t) : Tm d n) →
      StepLe op r 1 (litAll (cmp := c₁) S Φ Γ f b (t.tsubst2 a (.natLit r))) (ev₂ b₂ a) →
      StepLe op r 1 (litAll (cmp := c₁) S Φ Γ (f + 1) b (.app (.app (.const c ls) a) (.natLit r)))
        (ev₂ b₂ a) := by
    intro b0 t hb0 hbs h
    have h0 : litAll (cmp := c₁) S Φ Γ (f + 1) b (.app (.app (.const c ls) a) (.natLit r)) =
        (headTm (cmp := c₁) f true S Φ Γ (.app (.const c ls) a)).bind fun
          | .lam _ body => litAll (cmp := c₁) S Φ Γ f b (body.tsubst1Fast (.natLit r))
          | _ => .ok none := by
      have : (peelSucc 0 (Tm.app (.app (.const c ls) a) (.natLit r) : Tm d n)) =
          (0, .app (.app (.const c ls) a) (.natLit r)) := rfl
      simp only [litAll, litStep, this, ↓reduceIte, hcall]
      rfl
    rw [h0]
    have hw := headTm_okOr (cmp := c₁) (whnfTm_const2_okOr (cmp := c₁) (Φ := Φ) (Γ := Γ) hb0 hbs a) f
    revert hw
    cases headTm (cmp := c₁) f true S Φ Γ (.app (.const c ls) a) with
    | outOfFuel _ => exact fun _ => trivial
    | error _ => exact False.elim
    | ok t' =>
        intro ht
        simp only [OkOr] at ht
        subst ht
        simp only [CheckOutcome.bind]
        unfold_fast
        have := tsubst_lift_single t a (.natLit r)
        rw [Tm.tsubst1] at this
        rw [this]
        exact h
  have hc0 := hc
  unfold litOp? at hc
  split at hc
  · rename_i h1
    cases hc
    refine hunf (t := .natRec .nat (.var 0) (.succ (.var 0)) (.var 1)) (isAddConst_spec h1) rfl ?_
    refine hrec (z := .natLit r) (s := .succ (.var 0)) fun g cnt b _ => ?_
    have hadd : (peelSucc 0 (Tm.succ (.var 0) : Tm d (n + 2))).2 = .var 0 := rfl
    unfold litRec
    rw [ite_eq_left hadd, show LitOp.eval .add cnt r = r + 1 * cnt by
      simp only [LitOp.eval, Nat.one_mul, Nat.add_comm]]
    exact (litAll_arith (cmp := c₁) g b (.natLit r)).add (1 * cnt)
  · split at hc
    · rename_i h1
      cases hc
      obtain ⟨c', ls', hbody, hadd⟩ := isMulConst_spec h1
      refine hunf (t := .natRec .nat .zero (.app (.app (.const c' ls') (.var 2)) (.var 0)) (.var 1))
        hbody rfl ?_
      have hadd' : litOp? S c' ls' = some .add := by simp only [litOp?, hadd, ↓reduceIte]
      refine hrec (z := .zero) (s := .app (.app (.const c' ls') (Tm.natLit r).tshift.tshift) (.var 0))
        fun g cnt b _ => ?_
      have := litRec_op (cmp := c₁) hlit (fun b _ _ h => litAll_arith (Φ := Φ) (Γ := Γ) g b h) hadd'
        (z := .zero) .zero (.natLit r) cnt b
      rw [show LitOp.eval .mul cnt r = LitOp.iter .add r cnt 0 by
        simp only [LitOp.eval, LitOp.iter, Nat.zero_add, Nat.mul_comm]]
      exact this
    · cases hc

/-- As `StepLe`, for `k` steps from `r`. -/
def IterLe (op : LitOp) (k r : Nat) (o oa : LitResult) : Prop :=
  match o with
  | .outOfFuel _ => True
  | .error err => oa = .error err
  | .ok none => oa = .ok none
  | .ok (some (v, b')) => ∃ av b'', oa = .ok (some (av, b'')) ∧ v = op.iter av k r ∧
      b' + k * op.weight av ≤ b'' + 1

/-- Steps that apply an operation to a fixed number go to the closed form of the steps, and take at
    least the budget that the closed form is charged. -/
theorem litIter_litOp {ev₁ ev₂ : Nat → Tm d n → LitResult} {c : DeclId} {ls : List Lvl} {op : LitOp}
    {a : Tm d n}
    (hstep : ∀ (r : Nat) {b b₂ : Nat}, b ≤ b₂ →
      StepLe op r 1 (ev₁ b (.app (.app (.const c ls) a) (.natLit r))) (ev₂ b₂ a))
    (hspend : LitSpends ev₂) (hself : LitMono ev₂ ev₂) :
    ∀ (k i r b b₂ : Nat), b ≤ b₂ + 1 → IterLe op (k + 1) r
      (litIter ev₁ (.app (.app (.const c ls) a.tshift.tshift) (.var 0)) (k + 1) i r b) (ev₂ b₂ a) := by
  intro k
  induction k with
  | zero =>
      intro i r b b₂ hb
      cases b with
      | zero => trivial
      | succ b =>
        have h1 := hstep r (Nat.le_of_succ_le_succ hb)
        rw [litIter, Tm.tsubst2Fast_eq, litStepOp_tsubst2]
        revert h1
        cases ev₁ b (.app (.app (.const c ls) a) (.natLit r)) with
        | outOfFuel _ => exact fun _ => trivial
        | error _ => exact id
        | ok o =>
          cases o with
          | none => exact id
          | some p =>
            obtain ⟨v1, b1⟩ := p
            rintro ⟨av, b'', h2, rfl, hw⟩
            dsimp only
            exact ⟨av, b'', h2, by rw [LitOp.iter_succ, LitOp.iter_zero], by omega⟩
  | succ k ih =>
      intro i r b b₂ hb
      cases b with
      | zero => trivial
      | succ b =>
        have h1 := hstep r (Nat.le_of_succ_le_succ hb)
        rw [litIter, Tm.tsubst2Fast_eq, litStepOp_tsubst2]
        revert h1
        cases ev₁ b (.app (.app (.const c ls) a) (.natLit r)) with
        | outOfFuel _ => exact fun _ => trivial
        | error _ => exact id
        | ok o =>
          cases o with
          | none => exact id
          | some p =>
            obtain ⟨v1, b1⟩ := p
            rintro ⟨av, b'', h2, rfl, hw⟩
            dsimp only
            cases b1 with
            | zero => trivial
            | succ b1 =>
              have ih := ih (i + 1) (op.eval av r) (b1 + 1) b1
                (Nat.le_refl _)
              have hpos : 1 ≤ op.weight av := by cases op <;> simp [LitOp.weight]
              have hle : b1 ≤ b₂ := by have := hspend h2; omega
              have hm := hself a hle
              revert ih
              cases litIter ev₁ (.app (.app (.const c ls) a.tshift.tshift) (.var 0)) (k + 1) (i + 1)
                (op.eval av r) (b1 + 1) with
              | outOfFuel _ => exact fun _ => trivial
              | error _ =>
                  intro h; simp only [IterLe] at h
                  rw [h, h2] at hm; cases hm
              | ok o =>
                cases o with
                | none =>
                    intro h; simp only [IterLe] at h
                    rw [h, h2] at hm; cases hm
                | some p =>
                    obtain ⟨v, be⟩ := p
                    rintro ⟨av', b3, h3, rfl, hw'⟩
                    obtain ⟨b4, _, h4⟩ := hm.value h3
                    rw [h2] at h4
                    cases h4
                    have := hspend h3
                    refine ⟨av, b'', h2, LitOp.iter_shift op av (k + 1) r, ?_⟩
                    rw [Nat.succ_mul (k + 1)]
                    omega

/-- A recursion into `Nat` over a numeral, with closed forms and without. -/
theorem litRec_closed (h₁ : c₁.lit = .unrolled) (h₂ : c₂.lit ≠ .unrolled)
    {ev₂ : Nat → Tm d n → LitResult} {f : Nat}
    (hev : ∀ g, g ≤ f → LitMono (litAll (cmp := c₁) S Φ Γ g) ev₂)
    (hspend : LitSpends ev₂) (hself : LitMono ev₂ ev₂) (z : Tm d n) (s : Tm d (n + 2)) (cnt : Nat)
    {b₁ b₂ : Nat} (hb : b₁ ≤ b₂) :
    LitLe (litRec (cmp := c₁) S (litAll (cmp := c₁) S Φ Γ f) z s cnt b₁)
      (litRec (cmp := c₂) S ev₂ z s cnt b₂) := by
  have hf : LitMono (litAll (cmp := c₁) S Φ Γ f) ev₂ := hev f (Nat.le_refl f)
  unfold litRec
  by_cases hadd : (peelSucc 0 s).2 = .var 0
  · simp only [hadd, ↓reduceIte]; exact LitLe.add _ (hf z hb)
  · simp only [hadd, ↓reduceIte]
    cases cnt with
    | zero => exact hf z hb
    | succ k =>
        dsimp only
        unfold_fast
        by_cases hind : s.tsubst2 (.natLit k) (.natRec .nat z s (.natLit k)) =
            s.tsubst2 (.natLit k) (.natLit 0)
        · simp only [hind, ↓reduceIte]; exact hf _ hb
        · simp only [hind, ↓reduceIte, h₁]
          cases hop : litStepOp? S s with
          | none =>
              cases c₂.lit <;> exact litRecIter_mono hf z s (k + 1) hb
          | some p =>
              obtain ⟨op, a⟩ := p
              suffices h : LitLe (litRecIter (litAll (cmp := c₁) S Φ Γ f) z s (k + 1) b₁)
                  (litOpIter ev₂ op z a (k + 1) b₂) by
                cases e : c₂.lit <;> first | exact absurd e h₂ | exact h
              obtain ⟨c, ls, hc, rfl⟩ := litStepOp_spec hop
              have hz := hf z hb
              simp only [litRecIter, litOpIter, litThen]
              revert hz
              cases litAll (cmp := c₁) S Φ Γ f b₁ z with
              | outOfFuel _ => exact fun _ => trivial
              | error _ => intro h; simp only [LitLe] at h; rw [h]; rfl
              | ok o =>
                cases o with
                | none => intro h; simp only [LitLe] at h; rw [h]; rfl
                | some p =>
                  obtain ⟨r0, d1⟩ := p
                  rintro ⟨d2, hd, h⟩
                  rw [h]
                  simp only [CheckOutcome.bind]
                  have hit := litIter_litOp (ev₁ := litAll (cmp := c₁) S Φ Γ f) (ev₂ := ev₂)
                    (fun r _ _ hb => litAll_step h₁ hev hc a r hb) hspend hself k 0 r0 d1 d2 (by omega)
                  revert hit
                  cases litIter (litAll (cmp := c₁) S Φ Γ f)
                    (.app (.app (.const c ls) a.tshift.tshift) (.var 0)) (k + 1) 0 r0 d1 with
                  | outOfFuel _ => exact fun _ => trivial
                  | error _ => intro h; simp only [IterLe] at h; rw [h]; rfl
                  | ok o =>
                    cases o with
                    | none => intro h; simp only [IterLe] at h; rw [h]; rfl
                    | some p =>
                      obtain ⟨v, be⟩ := p
                      rintro ⟨av, b'', h, rfl, hw⟩
                      rw [h]
                      have hcost : op.cost av (k + 1) r0 ≤ (k + 1) * op.weight av - 1 := by
                        unfold LitOp.cost; split
                        · exact Nat.min_le_left _ _
                        · exact Nat.le_refl _
                      have hpos : 1 ≤ (k + 1) * op.weight av :=
                        Nat.mul_pos (Nat.succ_pos k) (by cases op <;> simp [LitOp.weight])
                      revert hw hcost hpos
                      generalize (k + 1) * op.weight av = w
                      intro hw hcost hpos
                      dsimp only
                      have hle : op.cost av (k + 1) r0 ≤ b'' := by omega
                      rw [ite_eq_left hle]
                      exact ⟨b'' - op.cost av (k + 1) r0, by omega, rfl⟩

/-- Recursions and calls depend on the way of evaluating only by how they compute with numbers. -/
private theorem litRec_way (hl : c₁.lit = .unrolled ↔ c₂.lit = .unrolled) (ev : Nat → Tm d n → LitResult) (z : Tm d n)
    (s : Tm d (n + 2)) (cnt b : Nat) :
    litRec (cmp := c₁) S ev z s cnt b = litRec (cmp := c₂) S ev z s cnt b := by
  unfold litRec
  revert hl
  cases c₁.lit <;> cases c₂.lit <;> intro hl <;> first
    | rfl
    | (cases litStepOp? S s <;> rfl)
    | (have h := hl.mp rfl; cases h)
    | (have h := hl.mpr rfl; cases h)

theorem litCall?_way (hl : c₁.lit = c₂.lit) (t : Tm d n) :
    litCall? (cmp := c₁) S t = litCall? (cmp := c₂) S t := by
  unfold litCall?; rw [hl]

/-- Where the later way finds a number and the earlier none, the earlier goes to the same number. -/
private theorem litHead_call {f : Nat} {t : Tm d n} {v b₁ b₂ : Nat} (hb : b₁ ≤ b₂)
    (hv : litCall? (cmp := c₂) S t = some v) :
    LitLe (litHead (cmp := c₁) f S Φ Γ (litAll (cmp := c₁) S Φ Γ f) b₁ t) (.ok (some (v, b₂))) := by
  have h := litHead_arith (cmp := c₁) (Φ := Φ) (Γ := Γ) f
    (litAll_arith (cmp := c₁) (Φ := Φ) (Γ := Γ) f) b₁ (litCall_arith (cmp := c₂) hv)
  revert h
  cases litHead (cmp := c₁) f S Φ Γ (litAll (cmp := c₁) S Φ Γ f) b₁ t with
  | outOfFuel _ => exact fun _ => trivial
  | error _ => exact False.elim
  | ok o => rintro ⟨b', rfl, hb'⟩; exact ⟨_, by omega, rfl⟩

private theorem litAll_closed (hg : GlueCmp.Le c₁ c₂) (h₁ : c₁.lit = .unrolled)
    (h₂ : c₂.lit ≠ .unrolled) : ∀ (f g f₂ : Nat), g ≤ f → g ≤ f₂ →
      LitMono (litAll (cmp := c₁) S Φ Γ g) (litAll (cmp := c₂) S Φ Γ f₂)
  | _, 0, _, _, _ => fun _ _ => trivial
  | 0, _ + 1, _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | _, _ + 1, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | f + 1, g + 1, f₂ + 1, hf, hle => by
      have ih : ∀ g', g' ≤ g → LitMono (litAll (cmp := c₁) S Φ Γ g') (litAll (cmp := c₂) S Φ Γ f₂) :=
        fun g' hg' => litAll_closed hg h₁ h₂ f g' f₂ (by omega) (by omega)
      exact litStep_le (Nat.le_of_succ_le_succ hle) S Φ Γ (ih g (Nat.le_refl g))
        (fun z s cnt _ _ hb => litRec_closed h₁ h₂ ih (fun h => litAll_spends (cmp := c₂) f₂ h)
          (litAll_mono (cmp := c₂) S Φ Γ (Nat.le_refl f₂)) z s cnt hb)
        (fun t _ _ hb => .inr ⟨by unfold litCall?; rw [h₁], fun _ hv => litHead_call hb hv⟩)

/-- The closed forms find what `LitWay.noLoops` finds. -/
private theorem litAll_noLoops (hg : GlueCmp.Le c₁ c₂) (h₁ : c₁.lit = .noLoops) (h₂ : c₂.lit = .closed) :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ → LitMono (litAll (cmp := c₁) S Φ Γ f₁) (litAll (cmp := c₂) S Φ Γ f₂)
  | 0, _, _ => fun _ _ => trivial
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hle => by
      have ih : LitMono (litAll (cmp := c₁) S Φ Γ f₁) (litAll (cmp := c₂) S Φ Γ f₂) :=
        litAll_noLoops hg h₁ h₂ (Nat.le_of_succ_le_succ hle)
      refine litStep_le (Nat.le_of_succ_le_succ hle) S Φ Γ ih (fun z s cnt b₁ b₂ hb => ?_) (fun t b₁ b₂ hb => ?_)
      · rw [litRec_way (c₁ := c₁) (c₂ := c₂) (by rw [h₁, h₂]; exact ⟨nofun, nofun⟩)]
        exact litRec_mono (cmp := c₂) S ih z s cnt hb
      · cases e : litCall? (cmp := c₁) S t with
        | none => exact .inr ⟨rfl, fun _ hv => litHead_call hb hv⟩
        | some v =>
            obtain ⟨g₁, _, w₁⟩ := c₁
            obtain ⟨g₂, _, w₂⟩ := c₂
            cases h₁; cases h₂
            exact .inl (litCall?_noLoops g₁ w₁ S t e).symm

/-! ## 4. The evaluator -/

/-- Two ways that compute with numbers alike: `litAll_mono` for them. -/
private theorem litAll_sameLit [GlueCmp.HeadLe c₁ c₂] (hl : c₁.lit = c₂.lit) : ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
    LitMono (litAll (cmp := c₁) S Φ Γ f₁) (litAll (cmp := c₂) S Φ Γ f₂)
  | 0, _, _ => fun _ _ => trivial
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hle => by
      have : GlueCmp.Le c₁ c₂ := { lit := hl ▸ Nat.le_refl _ }
      have ih : LitMono (litAll (cmp := c₁) S Φ Γ f₁) (litAll (cmp := c₂) S Φ Γ f₂) :=
        litAll_sameLit hl (Nat.le_of_succ_le_succ hle)
      refine litStep_le (Nat.le_of_succ_le_succ hle) S Φ Γ ih (fun z s cnt b₁ b₂ hb => ?_)
        (fun t _ _ _ => .inl (litCall?_way hl t))
      rw [litRec_way (c₁ := c₁) (c₂ := c₂) (by rw [hl])]
      exact litRec_mono (cmp := c₂) S ih z s cnt hb

/-- More fuel does not change an answer of the evaluator, and a later way of computing numbers does not either. -/
theorem litAll_le [hc : GlueCmp.Le c₁ c₂] {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) :
    LitMono (litAll (cmp := c₁) S Φ Γ f₁) (litAll (cmp := c₂) S Φ Γ f₂) := by
  intro b₁ b₂ t hb
  have hl := hc.lit
  cases h₁ : c₁.lit <;> cases h₂ : c₂.lit <;> rw [h₁, h₂] at hl
  · exact litAll_sameLit (h₁.trans h₂.symm) hle t hb
  · exact litAll_closed hc h₁ (by rw [h₂]; nofun) f₁ f₁ f₂ (Nat.le_refl _) hle t hb
  · exact litAll_closed hc h₁ (by rw [h₂]; nofun) f₁ f₁ f₂ (Nat.le_refl _) hle t hb
  · exact absurd hl (by decide)
  · exact litAll_sameLit (h₁.trans h₂.symm) hle t hb
  · exact litAll_noLoops hc h₁ h₂ hle t hb
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact litAll_sameLit (h₁.trans h₂.symm) hle t hb

/-- **The closed forms lose nothing:** an answer of literal evaluation without them, or with those of
    `LitWay.noLoops`, is its answer with them, with the same fuel or more. -/
theorem evalNatLit_le [GlueCmp.Le c₁ c₂] {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (evalNatLit (cmp := c₁) f₁ S Φ Γ t) (evalNatLit (cmp := c₂) f₂ S Φ Γ t) := by
  unfold evalNatLit litBudget
  have h := litAll_le (c₁ := c₁) (c₂ := c₂) (S := S) (Φ := Φ) (Γ := Γ) hle t
    (Nat.mul_le_mul_right 1024 hle)
  revert h
  cases litAll (cmp := c₁) S Φ Γ f₁ (f₁ * 1024) t with
  | outOfFuel _ => intro _; trivial
  | error e => intro h; simp only [LitLe] at h; rw [h]; exact OutcomeLe.refl _
  | ok o =>
      cases o with
      | none => intro h; simp only [LitLe] at h; rw [h]; exact OutcomeLe.refl _
      | some p =>
          obtain ⟨v, b⟩ := p
          intro h
          obtain ⟨b', _, h⟩ := h
          rw [h]; exact OutcomeLe.refl _

end LitWay

/-- `evalNatLit_le` for the two ways of computing with numbers. -/
theorem evalNatLit_closed (g : GlueWay) (w : HeadWay) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (evalNatLit (cmp := ⟨g, .unrolled, w⟩) f₁ S Φ Γ t)
      (evalNatLit (cmp := ⟨g, .closed, w⟩) f₂ S Φ Γ t) :=
  evalNatLit_le hle S Φ Γ t

/-- `evalNatLit_le` for the closed forms of before and those of now. -/
theorem evalNatLit_noLoops (g : GlueWay) (w : HeadWay) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (evalNatLit (cmp := ⟨g, .noLoops, w⟩) f₁ S Φ Γ t)
      (evalNatLit (cmp := ⟨g, .closed, w⟩) f₂ S Φ Γ t) :=
  evalNatLit_le hle S Φ Γ t

end Feijoa.Kernel
