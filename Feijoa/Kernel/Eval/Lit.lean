import Feijoa.Kernel.Eval.Sound
import Feijoa.Kernel.Eval.Mono

/-!
# Verified Literal Evaluation (`Feijoa.Kernel.Eval.Lit`, `M10.0n`)

`evalNatLit` computes the value of a `Nat` term as a numeral when the term is built from
literals, `zero`, `succ`, and `natRec` with the constant motive `Nat` (design note
`docs/design/numerals.md` §6.2). `natRec Nat z s m` over a value `n` is computed by iteration:
`r₀ = value of z`, `r_{i+1} = value of s[natLit i, natLit r_i]`. The iteration substitutes
the numeral for the recursive call, so the depth of the computation is the nesting of
definitions, not the size of a number. Each iteration costs one unit of a step budget; other
terms are put in weak-head normal form with `whnfTm` and examined once more.

- `evalNatLit_sound`: a reported value is the term's value, `t ≡ natLit r : Nat`.
- `evalNatLit_mono`: more fuel never changes a decided answer (`OutcomeLe`). Exhausting the
  fuel or the budget is `.outOfFuel`, never a different answer.

All definitions and proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. The evaluator -/

/-- `succ` applied `j` times. -/
def succIter {d n : Nat} : Nat → Tm d n → Tm d n
  | 0, t => t
  | j + 1, t => .succ (succIter j t)

/-- Count leading syntactic `succ`s onto `j`: `peelSucc j (succ^i t) = (j + i, t)` with `t` not
    a `succ`. Structural, so a hand-written unary numeral costs no fuel. -/
def peelSucc {d n : Nat} (j : Nat) : Tm d n → Nat × Tm d n
  | .succ t => peelSucc (j + 1) t
  | t => (j, t)

/-- Result of the evaluator: `some (value, budget left)`, or `none` when the term is not computed
    by the evaluator (a neutral, or a recursion whose motive is not `Nat`). -/
abbrev LitResult := CheckOutcome (Option (Nat × Nat))

/-- Iterate `r ↦ ev (s[natLit i, natLit r])` `k` times from index `i`, one budget unit a step.
    Tail-recursive, so a long iteration uses constant stack. -/
def litIter {d n : Nat} (ev : Nat → Tm d n → LitResult) (s : Tm d (n + 2)) :
    Nat → Nat → Nat → Nat → LitResult
  | 0, _, r, b => .ok (some (r, b))
  | _ + 1, _, _, 0 => .outOfFuel .whnf
  | k + 1, i, r, b + 1 =>
      match ev b (s.tsubst2Fast (.natLit i) (.natLit r)) with
      | .ok (some (r', b')) => litIter ev s k (i + 1) r' b'
      | .ok none => .ok none
      | .error e => .error e
      | .outOfFuel st => .outOfFuel st

/-- `natRec Nat z s` over the value `cnt`: evaluate `z`, then iterate the step `cnt` times. -/
def litRecIter {d n : Nat} (ev : Nat → Tm d n → LitResult) (z : Tm d n) (s : Tm d (n + 2))
    (cnt b : Nat) : LitResult :=
  (ev b z).bind fun
    | none => .ok none
    | some (r0, b1) => litIter ev s cnt 0 r0 b1

/-- Add `j` to a reported value. -/
def litAdd (j : Nat) (o : LitResult) : LitResult :=
  o.map (Option.map fun p => (p.1 + j, p.2))

/-- `natRec Nat z s` over the value `cnt` (design note §6.2). A step `succ^c ih` adds `c` per unit,
    so the value is `z + c * cnt` with no iteration (`add` is such a recursion). A step that
    ignores its recursive result (`match` without recursion) is evaluated once: substituting the
    recursive call or `0` for it gives the same term. Any other step is iterated. -/
def litRec {d n : Nat} (ev : Nat → Tm d n → LitResult) (z : Tm d n) (s : Tm d (n + 2))
    (cnt b : Nat) : LitResult :=
  if (peelSucc 0 s).2 = .var 0 then litAdd ((peelSucc 0 s).1 * cnt) (ev b z)
  else
    match cnt with
    | 0 => ev b z
    | k + 1 =>
        let body0 := s.tsubst2Fast (.natLit k) (.natLit 0)
        if s.tsubst2Fast (.natLit k) (.natRec .nat z s (.natLit k)) = body0 then ev b body0
        else litRecIter ev z s (k + 1) b

/-- The evaluator on a term with no leading `succ`, given the evaluator `ev` one fuel level down.
    A constant, an annotation, or an application whose head reduces to a λ takes one head step and
    is evaluated again by `ev`. A `natRec` with motive `Nat` that a definition unfolds to therefore
    reaches `litRec`, where `whnfTm` would unroll it lazily, one fuel level per step. -/
def litHead (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (ev : Nat → Tm d n → LitResult) (b : Nat) : Tm d n → LitResult
  | .natLit k => .ok (some (k, b))
  | .zero => .ok (some (0, b))
  | .natRec .nat z s m =>
      (ev b m).bind fun
        | none => .ok none
        | some (cnt, b1) => litRec ev z s cnt b1
  | .const c ls =>
      match S.lookup c with
      | some ⟨_, .defDecl body, u⟩ =>
          if ls.length = u then ev b (body.lsubst ls).closedShiftFast else .ok none
      | _ => .ok none
  | .ann e _ => ev b e
  | .app f a =>
      (whnfTm fuel true S Φ Γ f).bind fun
        | .lam _ body => ev b (body.tsubst1Fast a)
        | _ => .ok none
  | t =>
      (whnfTm fuel true S Φ Γ t).bind fun
        | .natLit k => .ok (some (k, b))
        | .zero => .ok (some (0, b))
        | .succ u => litAdd 1 (ev b u)
        | _ => .ok none

/-- One fuel level of the evaluator: count the leading `succ`s, then evaluate the rest. -/
def litStep (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (ev : Nat → Tm d n → LitResult) (b : Nat) (t : Tm d n) : LitResult :=
  let p := peelSucc 0 t
  if p.1 = 0 then litHead fuel S Φ Γ ev b p.2 else litAdd p.1 (litHead fuel S Φ Γ ev b p.2)

/-- The evaluator with `fuel` levels and step budget `b`. -/
def litAll (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) : Nat → Nat → Tm d n → LitResult
  | 0 => fun _ _ => .outOfFuel .whnf
  | fuel + 1 => litStep fuel S Φ Γ (litAll S Φ Γ fuel)

/-- Step budget of one literal evaluation at fuel `fuel` (design note §6.2). -/
def litBudget (fuel : Nat) : Nat := fuel * 1024

/-- Fuel-bounded literal evaluation: `some r` when `t` computes to the numeral `r`. -/
def evalNatLit (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    CheckOutcome (Option Nat) :=
  (litAll S Φ Γ fuel (litBudget fuel) t).map (Option.map Prod.fst)

/-! ## 2. Soundness -/

/-- An evaluator is sound when every value it reports is the term's value. -/
def LitSound (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (ev : Nat → Tm d n → LitResult) : Prop :=
  ∀ {b : Nat} {t : Tm d n} {r b' : Nat}, HasType S Φ Γ t .nat →
    ev b t = .ok (some (r, b')) → TmEq S Φ Γ t (.natLit r) .nat

theorem succIter_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    ∀ (i : Nat) {t : Tm d n}, HasType S Φ Γ (succIter i t) .nat →
      HasType S Φ Γ t .nat ∧ ∀ {v : Nat}, TmEq S Φ Γ t (.natLit v) .nat →
        TmEq S Φ Γ (succIter i t) (.natLit (v + i)) .nat
  | 0, _, ht => ⟨ht, fun hv => hv⟩
  | i + 1, t, ht => by
      have hi := (ht.inv_succ hSig).1
      obtain ⟨hbase, hval⟩ := succIter_sound hSig i hi
      refine ⟨hbase, fun {v} hv => ?_⟩
      have hΓ := ht.ctxWf
      exact (TmEq.succ_cong (hval hv)).trans (TmEq.natLit_succ (v + i) hΓ).sym

theorem peelSucc_spec {d n : Nat} (j : Nat) (t : Tm d n) :
    ∃ i, (peelSucc j t).1 = j + i ∧ succIter i (peelSucc j t).2 = t := by
  induction j, t using peelSucc.induct with
  | case1 _ _ j t ih =>
      obtain ⟨i, h1, h2⟩ := ih
      refine ⟨i + 1, ?_, ?_⟩
      · rw [peelSucc, h1]; omega
      · rw [peelSucc]; simp only [succIter]; rw [h2]
  | case2 _ _ j t hne =>
      refine ⟨0, ?_, ?_⟩
      · rw [peelSucc.eq_2 _ _ hne]; rfl
      · rw [peelSucc.eq_2 _ _ hne]; rfl

theorem litIter_sound {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {ev : Nat → Tm d n → LitResult} (hev : LitSound S Φ Γ ev)
    {z : Tm d n} {s : Tm d (n + 2)}
    (hz : HasType S Φ Γ z .nat) (hs : HasType S Φ (.snoc (.snoc Γ .nat) .nat) s .nat) :
    ∀ (k i r b r' b' : Nat), TmEq S Φ Γ (.natRec .nat z s (.natLit i)) (.natLit r) .nat →
      litIter ev s k i r b = .ok (some (r', b')) →
      TmEq S Φ Γ (.natRec .nat z s (.natLit (i + k))) (.natLit r') .nat
  | 0, i, r, b, r', b', hinv, h => by
      simp only [litIter, CheckOutcome.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa using hinv
  | _ + 1, _, _, 0, _, _, _, h => by simp only [litIter] at h; cases h
  | k + 1, i, r, b + 1, r', b', hinv, h => by
      have hΓ := hz.ctxWf
      have hC : TyWf S Φ (.snoc Γ .nat) .nat := .nat (.snoc hΓ (.nat hΓ))
      have hi : HasType S Φ Γ (.natLit i) .nat := .natLit i hΓ
      have hR : HasType S Φ Γ (.natRec .nat z s (.natLit i)) .nat := .natRec hC hz hs hi
      have hbody : HasType S Φ Γ (s.tsubst2 (.natLit i) (.natLit r)) .nat :=
        HasType.tsubst2 (C := .nat) hΓ hs hi (.natLit r hΓ)
      simp only [litIter, Tm.tsubst2Fast_eq] at h
      split at h
      · rename_i r1 b1 hstep
        -- natRec Nat z s (i+1) ≡ natRec Nat z s (succ i) ≡ s[i, natRec Nat z s i] ≡ s[i, r] ≡ r1
        have h1 : TmEq S Φ Γ (.natRec .nat z s (.natLit (i + 1))) (.natRec .nat z s (.succ (.natLit i))) .nat :=
          .natRec_cong hC (.refl hC) (.refl hz) (.refl hs) (.natLit_succ i hΓ)
        have h2 : TmEq S Φ Γ (.natRec .nat z s (.succ (.natLit i)))
            (s.tsubst2 (.natLit i) (.natRec .nat z s (.natLit i))) .nat :=
          .natRec_succ hC hz hs hi
        have h3 : TmEq S Φ Γ (s.tsubst2 (.natLit i) (.natRec .nat z s (.natLit i)))
            (s.tsubst2 (.natLit i) (.natLit r)) .nat :=
          hs.tsubst_cong hΓ (SubValid.pair2 (B := .nat) hΓ hi hR)
            (SubEq.pair2 (B := .nat) hΓ (.refl hi) hinv)
        have h4 : TmEq S Φ Γ (s.tsubst2 (.natLit i) (.natLit r)) (.natLit r1) .nat := hev hbody hstep
        have hnext := h1.trans (h2.trans (h3.trans h4))
        have := litIter_sound hev hz hs k (i + 1) r1 b1 r' b' hnext h
        rwa [show i + 1 + k = i + (k + 1) by omega] at this
      · cases h
      · cases h
      · cases h

theorem litRecIter_sound {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {ev : Nat → Tm d n → LitResult} (hev : LitSound S Φ Γ ev) {z : Tm d n} {s : Tm d (n + 2)}
    (hC : TyWf S Φ (.snoc Γ .nat) .nat)
    (hz : HasType S Φ Γ z .nat) (hs : HasType S Φ (.snoc (.snoc Γ .nat) .nat) s .nat)
    {cnt b r b' : Nat} (h : litRecIter ev z s cnt b = .ok (some (r, b'))) :
    TmEq S Φ Γ (.natRec .nat z s (.natLit cnt)) (.natLit r) .nat := by
  have hΓ := hz.ctxWf
  unfold litRecIter at h
  obtain ⟨o2, hz_ok, h⟩ := CheckOutcome.bind_ok h
  cases o2 with
  | none => cases h
  | some p2 =>
      obtain ⟨r0, b2⟩ := p2
      -- natRec Nat z s 0 ≡ natRec Nat z s zero ≡ z ≡ r0
      have h0 : TmEq S Φ Γ (.natRec .nat z s (.natLit 0)) (.natLit r0) .nat :=
        ((TmEq.natRec_cong hC (.refl hC) (.refl hz) (.refl hs) (.natLit_zero hΓ)).trans
          (TmEq.natRec_zero hC hz hs)).trans (hev hz hz_ok)
      have hloop := litIter_sound hev hz hs cnt 0 r0 b2 r b' h0 h
      rwa [Nat.zero_add] at hloop

theorem succIter_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (c : Nat) (t : Tm d n), (succIter c t).tsubst γ = succIter c (t.tsubst γ)
  | 0, _ => rfl
  | c + 1, t => by simp only [succIter, Tm.tsubst, succIter_tsubst γ c t]

/-- An additive recursion has a closed form: `natRec Nat z (succ^c ih) cnt ≡ z + c * cnt`. -/
theorem natRec_succIter_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d}
    {Γ : Ctx d n} {z : Tm d n} {r0 c : Nat} (hz : HasType S Φ Γ z .nat)
    (hzv : TmEq S Φ Γ z (.natLit r0) .nat)
    (hs : HasType S Φ (.snoc (.snoc Γ .nat) .nat) (succIter c (.var 0)) .nat) :
    ∀ cnt : Nat, TmEq S Φ Γ (.natRec .nat z (succIter c (.var 0)) (.natLit cnt))
      (.natLit (r0 + c * cnt)) .nat
  | 0 => by
      have hΓ := hz.ctxWf
      have hC : TyWf S Φ (.snoc Γ .nat) .nat := .nat (.snoc hΓ (.nat hΓ))
      have h0 : TmEq S Φ Γ (.natRec .nat z (succIter c (.var 0)) (.natLit 0)) (.natLit r0) .nat :=
        ((TmEq.natRec_cong hC (.refl hC) (.refl hz) (.refl hs) (.natLit_zero hΓ)).trans
          (TmEq.natRec_zero hC hz hs)).trans hzv
      simpa using h0
  | cnt + 1 => by
      have hΓ := hz.ctxWf
      have hC : TyWf S Φ (.snoc Γ .nat) .nat := .nat (.snoc hΓ (.nat hΓ))
      have hk : HasType S Φ Γ (.natLit cnt) .nat := .natLit cnt hΓ
      -- natRec (cnt+1) ≡ natRec (succ cnt) ≡ succ^c (natRec cnt) ≡ succ^c (r0 + c * cnt)
      have h1 : TmEq S Φ Γ (.natRec .nat z (succIter c (.var 0)) (.natLit (cnt + 1)))
          (.natRec .nat z (succIter c (.var 0)) (.succ (.natLit cnt))) .nat :=
        .natRec_cong hC (.refl hC) (.refl hz) (.refl hs) (.natLit_succ cnt hΓ)
      have h2 : TmEq S Φ Γ (.natRec .nat z (succIter c (.var 0)) (.succ (.natLit cnt)))
          ((succIter c (.var 0)).tsubst2 (.natLit cnt)
            (.natRec .nat z (succIter c (.var 0)) (.natLit cnt))) .nat :=
        .natRec_succ hC hz hs hk
      have hsub : (succIter c (.var 0)).tsubst2 (.natLit cnt)
            (.natRec .nat z (succIter c (.var 0)) (.natLit cnt)) =
          succIter c (.natRec .nat z (succIter c (.var 0)) (.natLit cnt)) := by
        simp only [Tm.tsubst2, succIter_tsubst]; rfl
      rw [hsub] at h2
      obtain ⟨_, hval⟩ := succIter_sound hSig c (h2.hasTypes hSig).2
      have h3 := hval (natRec_succIter_sound hSig hz hzv hs cnt)
      rw [show r0 + c * (cnt + 1) = r0 + c * cnt + c by rw [Nat.mul_succ]; omega]
      exact h1.trans (h2.trans h3)

theorem litRec_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {ev : Nat → Tm d n → LitResult} (hev : LitSound S Φ Γ ev) {z : Tm d n} {s : Tm d (n + 2)}
    (hC : TyWf S Φ (.snoc Γ .nat) .nat)
    (hz : HasType S Φ Γ z .nat) (hs : HasType S Φ (.snoc (.snoc Γ .nat) .nat) s .nat)
    {cnt b r b' : Nat} (h : litRec ev z s cnt b = .ok (some (r, b'))) :
    TmEq S Φ Γ (.natRec .nat z s (.natLit cnt)) (.natLit r) .nat := by
  have hΓ := hz.ctxWf
  unfold litRec at h
  by_cases hadd : (peelSucc 0 s).2 = .var 0
  · simp only [hadd, ↓reduceIte, litAdd] at h
    obtain ⟨o, hz_ok, hmap⟩ := CheckOutcome.map_ok h
    cases o with
    | none => cases hmap
    | some p =>
        obtain ⟨r0, b2⟩ := p
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
        obtain ⟨rfl, -⟩ := hmap
        obtain ⟨i, hi1, hi2⟩ := peelSucc_spec 0 s
        rw [hadd] at hi2
        rw [hi1, Nat.zero_add]
        subst hi2
        exact natRec_succIter_sound hSig hz (hev hz hz_ok) hs cnt
  · simp only [hadd, ↓reduceIte] at h
    cases cnt with
    | zero =>
        -- natRec Nat z s 0 ≡ natRec Nat z s zero ≡ z
        exact ((TmEq.natRec_cong hC (.refl hC) (.refl hz) (.refl hs) (.natLit_zero hΓ)).trans
          (TmEq.natRec_zero hC hz hs)).trans (hev hz h)
    | succ k =>
        dsimp only at h
        simp only [Tm.tsubst2Fast_eq] at h
        split at h
        · rename_i hind
          -- natRec (k+1) ≡ natRec (succ k) ≡ s[k, natRec k], which is s[k, 0] as a term
          have hk : HasType S Φ Γ (.natLit k) .nat := .natLit k hΓ
          have h1 : TmEq S Φ Γ (.natRec .nat z s (.natLit (k + 1)))
              (.natRec .nat z s (.succ (.natLit k))) .nat :=
            .natRec_cong hC (.refl hC) (.refl hz) (.refl hs) (.natLit_succ k hΓ)
          have h2 : TmEq S Φ Γ (.natRec .nat z s (.succ (.natLit k)))
              (s.tsubst2 (.natLit k) (.natRec .nat z s (.natLit k))) .nat :=
            .natRec_succ hC hz hs hk
          rw [hind] at h2
          have hbody : HasType S Φ Γ (s.tsubst2 (.natLit k) (.natLit 0)) .nat :=
            HasType.tsubst2 (C := .nat) hΓ hs hk (.natLit 0 hΓ)
          exact h1.trans (h2.trans (hev hbody h))
        · exact litRecIter_sound hev hC hz hs h

theorem litHead_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat} {Φ : FaceCtx d}
    {Γ : Ctx d n} {ev : Nat → Tm d n → LitResult} (hev : LitSound S Φ Γ ev) :
    LitSound S Φ Γ (litHead fuel S Φ Γ ev) := by
  intro b t r b' ht h
  have hΓ := ht.ctxWf
  unfold litHead at h
  split at h
  · cases h; exact .refl ht
  · cases h; exact (TmEq.natLit_zero hΓ).sym
  · rename_i z s m
    obtain ⟨hC, hz, hs, hm, _⟩ := ht.inv_natRec hSig
    have hz' : HasType S Φ Γ z .nat := hz
    have hs' : HasType S Φ (.snoc (.snoc Γ .nat) .nat) s .nat := hs
    have hcong : ∀ {c : Nat}, TmEq S Φ Γ m (.natLit c) .nat →
        TmEq S Φ Γ (.natRec .nat z s m) (.natRec .nat z s (.natLit c)) .nat :=
      fun hmc => .natRec_cong hC (.refl hC) (.refl hz') (.refl hs') hmc
    obtain ⟨o1, hm_ok, h⟩ := CheckOutcome.bind_ok h
    cases o1 with
    | none => cases h
    | some p1 =>
        obtain ⟨cnt, b1⟩ := p1
        exact (hcong (hev hm hm_ok)).trans (litRec_sound hSig hev hC hz' hs' h)
  · rename_i c ls
    obtain ⟨decl, hc, hlen, hTyEq⟩ := ht.inv_const hSig
    rw [hc] at h
    cases decl with
    | mk A kind u =>
        cases kind with
        | defDecl body =>
            simp only [hlen, ↓reduceIte, Tm.closedShiftFast_eq] at h
            have hstep : TmEq S Φ Γ (.const c ls) (body.lsubst ls).closedShift .nat :=
              .conv (.const_delta hΓ hc hlen) hTyEq
            exact hstep.trans (hev (hstep.hasTypes hSig).2 h)
        | opaqueDecl _ => cases h
        | axiomDecl => cases h
  · rename_i e A
    obtain ⟨hA, he, hTyEq⟩ := ht.inv_ann hSig
    have hstep : TmEq S Φ Γ (.ann e A) e .nat := .conv (.ann_beta hA he) hTyEq
    exact hstep.trans (hev (hstep.hasTypes hSig).2 h)
  · rename_i f a
    obtain ⟨f', hf_ok, h⟩ := CheckOutcome.bind_ok h
    obtain ⟨A, B, hf, ha, hTyEq⟩ := ht.inv_app hSig
    obtain ⟨hfEq, hf'⟩ := whnfTm_sound hSig fuel true hf hf_ok
    have hCong : TmEq S Φ Γ (.app f a) (.app f' a) .nat := .conv (.app_cong hfEq (.refl ha)) hTyEq
    split at h
    · rename_i A' body
      rw [Tm.tsubst1Fast_eq] at h
      obtain ⟨B', hA', hbody, hPiEq⟩ := hf'.inv_lam hSig
      obtain ⟨hA'A, hB'B⟩ := hPiEq.pi_inj hSig
      have ha' : HasType S Φ Γ a A' := .conv ha hA'A.sym
      have hBeta : TmEq S Φ Γ (.app (.lam A' body) a) (body.tsubst1 a) (B'.tsubst1 a) :=
        .pi_beta hA' hbody ha'
      have hBConv : TyEq S Φ Γ (B'.tsubst1 a) .nat := (hB'B.tsubst1 hΓ ha').trans hTyEq
      have hstep : TmEq S Φ Γ (.app f a) (body.tsubst1 a) .nat := hCong.trans (.conv hBeta hBConv)
      exact hstep.trans (hev (hstep.hasTypes hSig).2 h)
    · cases h
  · obtain ⟨t1, ht1_ok, h⟩ := CheckOutcome.bind_ok h
    obtain ⟨ht1Eq, ht1⟩ := whnfTm_sound hSig fuel true ht ht1_ok
    split at h
    · cases h; exact ht1Eq
    · cases h; exact ht1Eq.trans (TmEq.natLit_zero hΓ).sym
    · rename_i u
      obtain ⟨o, hu_ok, hmap⟩ := CheckOutcome.map_ok h
      cases o with
      | none => cases hmap
      | some p =>
          obtain ⟨v, bv⟩ := p
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
          obtain ⟨rfl, -⟩ := hmap
          have hu := (ht1.inv_succ hSig).1
          exact ht1Eq.trans ((TmEq.succ_cong (hev hu hu_ok)).trans (TmEq.natLit_succ v hΓ).sym)
    · cases h

theorem litStep_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat} {Φ : FaceCtx d}
    {Γ : Ctx d n} {ev : Nat → Tm d n → LitResult} (hev : LitSound S Φ Γ ev) :
    LitSound S Φ Γ (litStep fuel S Φ Γ ev) := by
  intro b t r b' ht h
  obtain ⟨i, hi1, hi2⟩ := peelSucc_spec 0 t
  unfold litStep at h
  dsimp only at h
  split at h
  · rename_i h0
    rw [hi1, Nat.zero_add] at h0
    subst h0
    simp only [succIter] at hi2
    rw [hi2] at h
    exact litHead_sound hSig fuel hev ht h
  unfold litAdd at h
  obtain ⟨o, hhead, hmap⟩ := CheckOutcome.map_ok h
  cases o with
  | none => cases hmap
  | some p =>
      obtain ⟨v, bv⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      obtain ⟨rfl, -⟩ := hmap
      rw [← hi2] at ht
      obtain ⟨hbase, hval⟩ := succIter_sound hSig i ht
      have hv := litHead_sound hSig fuel hev hbase hhead
      have := hval hv
      rw [hi2] at this
      rwa [hi1, Nat.zero_add]

theorem litAll_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    ∀ fuel : Nat, LitSound S Φ Γ (litAll S Φ Γ fuel)
  | 0 => fun _ h => by cases h
  | fuel + 1 => litStep_sound hSig fuel (litAll_sound hSig fuel)

/-- **Literal evaluation is sound:** a reported value `r` is the value of `t` (`M10.0n`). -/
theorem evalNatLit_sound {S : Sig} (hSig : SigWf S) {fuel : Nat} {d n : Nat} {Φ : FaceCtx d}
    {Γ : Ctx d n} {t : Tm d n} {r : Nat} (ht : HasType S Φ Γ t .nat)
    (h : evalNatLit fuel S Φ Γ t = .ok (some r)) : TmEq S Φ Γ t (.natLit r) .nat := by
  unfold evalNatLit at h
  obtain ⟨o, ho, hmap⟩ := CheckOutcome.map_ok h
  cases o with
  | none => cases hmap
  | some p =>
      obtain ⟨v, bv⟩ := p
      simp only [Option.map_some, Option.some.injEq] at hmap
      subst hmap
      exact litAll_sound hSig fuel ht ho

/-! ## 3. Fuel monotonicity -/

/-- `o₂` refines `o₁`: the same decided answer, with at least as much budget left. -/
def LitLe : LitResult → LitResult → Prop
  | .outOfFuel _, _ => True
  | .ok none, o₂ => o₂ = .ok none
  | .ok (some (v, b)), o₂ => ∃ b', b ≤ b' ∧ o₂ = .ok (some (v, b'))
  | .error e, o₂ => o₂ = .error e

/-- `ev₂` refines `ev₁` at every term, given at least as much budget. -/
def LitMono {d n : Nat} (ev₁ ev₂ : Nat → Tm d n → LitResult) : Prop :=
  ∀ {b₁ b₂ : Nat} (t : Tm d n), b₁ ≤ b₂ → LitLe (ev₁ b₁ t) (ev₂ b₂ t)

theorem LitLe.add (j : Nat) {o₁ o₂ : LitResult} (h : LitLe o₁ o₂) :
    LitLe (litAdd j o₁) (litAdd j o₂) := by
  unfold litAdd
  cases o₁ with
  | outOfFuel _ => trivial
  | error e => simp only [LitLe] at h; subst h; rfl
  | ok o =>
      cases o with
      | none => simp only [LitLe] at h; subst h; rfl
      | some p =>
          obtain ⟨v, b⟩ := p
          obtain ⟨b', hle, rfl⟩ := h
          exact ⟨b', hle, rfl⟩

theorem litIter_mono {d n : Nat} {ev₁ ev₂ : Nat → Tm d n → LitResult} (hev : LitMono ev₁ ev₂)
    (s : Tm d (n + 2)) :
    ∀ (k i r b₁ b₂ : Nat), b₁ ≤ b₂ → LitLe (litIter ev₁ s k i r b₁) (litIter ev₂ s k i r b₂)
  | 0, _, _, _, _, hle => ⟨_, hle, rfl⟩
  | _ + 1, _, _, 0, _, _ => trivial
  | k + 1, i, r, b₁ + 1, b₂, hle => by
      obtain ⟨b₂, rfl⟩ : ∃ c, b₂ = c + 1 := ⟨b₂ - 1, by omega⟩
      have h := hev (s.tsubst2 (.natLit i) (.natLit r)) (Nat.le_of_succ_le_succ hle)
      simp only [litIter, Tm.tsubst2Fast_eq]
      revert h
      cases ev₁ b₁ (s.tsubst2 (.natLit i) (.natLit r)) with
      | outOfFuel _ => intro _; trivial
      | error e => intro h; simp only [LitLe] at h; rw [h]; rfl
      | ok o =>
          cases o with
          | none => intro h; simp only [LitLe] at h; rw [h]; rfl
          | some p =>
              obtain ⟨r1, c1⟩ := p
              intro h
              obtain ⟨c2, hc, h⟩ := h
              rw [h]
              exact litIter_mono hev s k (i + 1) r1 c1 c2 hc

theorem litRecIter_mono {d n : Nat} {ev₁ ev₂ : Nat → Tm d n → LitResult} (hev : LitMono ev₁ ev₂)
    (z : Tm d n) (s : Tm d (n + 2)) (cnt : Nat) {b₁ b₂ : Nat} (hb : b₁ ≤ b₂) :
    LitLe (litRecIter ev₁ z s cnt b₁) (litRecIter ev₂ z s cnt b₂) := by
  unfold litRecIter
  have hz := hev z hb
  revert hz
  cases ev₁ b₁ z with
  | outOfFuel _ => intro _; trivial
  | error e => intro h; simp only [LitLe] at h; rw [h]; rfl
  | ok o =>
      cases o with
      | none => intro h; simp only [LitLe] at h; rw [h]; rfl
      | some p =>
          obtain ⟨r0, d1⟩ := p
          intro h
          obtain ⟨d2, hd, h⟩ := h
          rw [h]
          exact litIter_mono hev s cnt 0 r0 d1 d2 hd

theorem litRec_mono {d n : Nat} {ev₁ ev₂ : Nat → Tm d n → LitResult} (hev : LitMono ev₁ ev₂)
    (z : Tm d n) (s : Tm d (n + 2)) (cnt : Nat) {b₁ b₂ : Nat} (hb : b₁ ≤ b₂) :
    LitLe (litRec ev₁ z s cnt b₁) (litRec ev₂ z s cnt b₂) := by
  unfold litRec
  by_cases hadd : (peelSucc 0 s).2 = .var 0
  · simp only [hadd, ↓reduceIte]; exact LitLe.add _ (hev z hb)
  · simp only [hadd, ↓reduceIte]
    cases cnt with
    | zero => exact hev z hb
    | succ k =>
        dsimp only
        simp only [Tm.tsubst2Fast_eq]
        by_cases hind : s.tsubst2 (.natLit k) (.natRec .nat z s (.natLit k)) =
            s.tsubst2 (.natLit k) (.natLit 0)
        · simp only [hind, ↓reduceIte]; exact hev _ hb
        · simp only [hind, ↓reduceIte]; exact litRecIter_mono hev z s (k + 1) hb

theorem litHead_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat} (Φ : FaceCtx d)
    (Γ : Ctx d n) {ev₁ ev₂ : Nat → Tm d n → LitResult} (hev : LitMono ev₁ ev₂) :
    LitMono (litHead f₁ S Φ Γ ev₁) (litHead f₂ S Φ Γ ev₂) := by
  intro b₁ b₂ t hb
  unfold litHead
  split
  · exact ⟨_, hb, rfl⟩
  · exact ⟨_, hb, rfl⟩
  · rename_i z s m
    have hm := hev m hb
    revert hm
    cases ev₁ b₁ m with
    | outOfFuel _ => intro _; trivial
    | error e => intro h; simp only [LitLe] at h; rw [h]; rfl
    | ok o =>
        cases o with
        | none => intro h; simp only [LitLe] at h; rw [h]; rfl
        | some p =>
            obtain ⟨cnt, c1⟩ := p
            intro h
            obtain ⟨c2, hc, h⟩ := h
            rw [h]
            exact litRec_mono hev z s cnt hc
  · rename_i c ls
    cases S.lookup c with
    | none => rfl
    | some e =>
        obtain ⟨A, kind, u⟩ := e
        cases kind with
        | defDecl body =>
            dsimp only
            split
            · exact hev _ hb
            · rfl
        | opaqueDecl _ => rfl
        | axiomDecl => rfl
  · exact hev _ hb
  · rename_i f a
    have hw := whnfTm_mono hle true S Φ Γ f
    revert hw
    cases whnfTm f₁ true S Φ Γ f with
    | outOfFuel _ => intro _; trivial
    | error e => intro h; simp only [OutcomeLe] at h; rw [h]; rfl
    | ok f' =>
        intro h
        simp only [OutcomeLe] at h
        rw [h]
        simp only [CheckOutcome.bind]
        split
        · exact hev _ hb
        · rfl
  · have hw := whnfTm_mono hle true S Φ Γ t
    revert hw
    cases whnfTm f₁ true S Φ Γ t with
    | outOfFuel _ => intro _; trivial
    | error e => intro h; simp only [OutcomeLe] at h; rw [h]; rfl
    | ok t1 =>
        intro h
        simp only [OutcomeLe] at h
        rw [h]
        simp only [CheckOutcome.bind]
        split
        · exact ⟨_, hb, rfl⟩
        · exact ⟨_, hb, rfl⟩
        · rename_i u; exact LitLe.add 1 (hev u hb)
        · rfl

theorem litStep_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat} (Φ : FaceCtx d)
    (Γ : Ctx d n) {ev₁ ev₂ : Nat → Tm d n → LitResult} (hev : LitMono ev₁ ev₂) :
    LitMono (litStep f₁ S Φ Γ ev₁) (litStep f₂ S Φ Γ ev₂) := fun t hb => by
  unfold litStep
  dsimp only
  by_cases h0 : (peelSucc 0 t).1 = 0
  · simp only [h0, ↓reduceIte]; exact litHead_mono hle S Φ Γ hev _ hb
  · simp only [h0, ↓reduceIte]; exact LitLe.add _ (litHead_mono hle S Φ Γ hev _ hb)

theorem litAll_mono (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ → LitMono (litAll S Φ Γ f₁) (litAll S Φ Γ f₂)
  | 0, _, _ => fun _ _ => trivial
  | _ + 1, 0, hle => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, hle =>
      litStep_mono (Nat.le_of_succ_le_succ hle) S Φ Γ (litAll_mono S Φ Γ (Nat.le_of_succ_le_succ hle))

/-- **Literal evaluation is fuel-monotone** (`M10.0n`). -/
theorem evalNatLit_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat} (Φ : FaceCtx d)
    (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (evalNatLit f₁ S Φ Γ t) (evalNatLit f₂ S Φ Γ t) := by
  unfold evalNatLit litBudget
  have h := litAll_mono S Φ Γ hle t (Nat.mul_le_mul_right 1024 hle)
  revert h
  cases litAll S Φ Γ f₁ (f₁ * 1024) t with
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

end Feijoa.Kernel
