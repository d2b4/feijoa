import Feijoa.Kernel.Eval.LitBase
import Feijoa.Kernel.Eval.Sound

/-!
# Arithmetic Recognized by Its Definition: Soundness (`Feijoa.Kernel.Eval.LitPrim`)

The literal evaluator computes additions, multiplications, truncated subtractions and divisions
with the host's arithmetic (`LitOp`, `subArg?`, `divModArgs?` in `Feijoa.Kernel.Eval.LitBase`).
This file proves from the typing and equality rules that each value is the one the definition
computes to:

- `litOp_sound`: a constant recognized as `op`, applied to two numbers, is `op` of them.
- `natRec_litOp_sound`: a recursion whose step applies `op` to a fixed number and its result.
- `subArg_sound` and `divModArgs_sound`: truncated subtraction, quotient and rest.

All proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

variable {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}

/-! ## 1. Constants and β-steps -/

theorem constBody_spec {c : DeclId} {ls : List Lvl} {b : Tm 0 0} (h : constBody? S c ls = some b) :
    ∃ A body u, S.lookup c = some ⟨A, .defDecl body, u⟩ ∧ ls.length = u ∧ body.lsubst ls = b := by
  unfold constBody? at h
  split at h
  · rename_i A body u hc
    split at h
    · rename_i hl; cases h; exact ⟨A, body, u, hc, hl, rfl⟩
    · cases h
  · cases h

/-- A constant equals its body at any type it has. -/
theorem constBody_delta (hSig : SigWf S) {c : DeclId} {ls : List Lvl} {b : Tm 0 0} {T : Ty d n}
    (h : constBody? S c ls = some b) (ht : HasType S Φ Γ (.const c ls) T) :
    TmEq S Φ Γ (.const c ls) b.closedShift T := by
  obtain ⟨A, body, u, hc, hl, rfl⟩ := constBody_spec h
  obtain ⟨decl, hc', _, hTy⟩ := ht.inv_const hSig
  rw [hc] at hc'
  cases hc'
  exact .conv (.const_delta ht.ctxWf hc hl) hTy

/-- β at any type of the application. -/
theorem app_lam_step (hSig : SigWf S) {A : Ty d n} {t : Tm d (n + 1)} {a : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.app (.lam A t) a) T) :
    HasType S Φ Γ a A ∧ TmEq S Φ Γ (.app (.lam A t) a) (t.tsubst1 a) T := by
  obtain ⟨A', B, hf, ha, hT⟩ := h.inv_app hSig
  obtain ⟨B', hA, ht, hPi⟩ := hf.inv_lam hSig
  obtain ⟨hAA, hBB⟩ := hPi.pi_inj hSig
  have ha' : HasType S Φ Γ a A := .conv ha hAA.sym
  exact ⟨ha', .conv (.pi_beta hA ht ha') ((hBB.tsubst1 h.ctxWf ha').trans hT)⟩

/-- A function replaced by an equal one, at any type of the application. -/
theorem app_fun_step (hSig : SigWf S) {f f' a : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.app f a) T)
    (hf : ∀ {F : Ty d n}, HasType S Φ Γ f F → TmEq S Φ Γ f f' F) :
    TmEq S Φ Γ (.app f a) (.app f' a) T := by
  obtain ⟨A, B, hF, ha, hT⟩ := h.inv_app hSig
  exact .conv (.app_cong (hf hF) (.refl ha)) hT

theorem tsubst_lift_single (t : Tm d (n + 2)) (a b : Tm d n) :
    (t.tsubst (TSub.lift (TSub.single a))).tsubst1 b = t.tsubst2 a b := by
  rw [Tm.tsubst1, Tm.tsubst2, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases ?_ (fun _ => rfl) y
  simp only [TSub.comp, TSub.lift, Fin.cases_succ]
  exact Tm.tsubst1_tshift a b

/-- A constant that is a function of two numbers, applied to two terms. -/
theorem const2_step (hSig : SigWf S) {c : DeclId} {ls : List Lvl} {b : Tm 0 0} {t : Tm d (n + 2)}
    (hc : constBody? S c ls = some b) (hb : b.closedShift = (.lam .nat (.lam .nat t) : Tm d n))
    {a a' : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.app (.app (.const c ls) a) a') T) :
    HasType S Φ Γ a .nat ∧ HasType S Φ Γ a' .nat ∧
      TmEq S Φ Γ (.app (.app (.const c ls) a) a') (t.tsubst2 a a') T := by
  have h1 : TmEq S Φ Γ (.app (.app (.const c ls) a) a') (.app (.app (.lam .nat (.lam .nat t)) a) a')
      T := app_fun_step hSig h fun hF => app_fun_step hSig hF fun hG => hb ▸ constBody_delta hSig hc hG
  have ha : HasType S Φ Γ a .nat := by
    obtain ⟨_, _, hF, _, _⟩ := (h1.hasTypes hSig).2.inv_app hSig
    exact (app_lam_step hSig hF).1
  have h2 := app_fun_step hSig (h1.hasTypes hSig).2 fun hF => (app_lam_step hSig hF).2
  have h3 := app_lam_step hSig (h2.hasTypes hSig).2
  refine ⟨ha, h3.1, h1.trans (h2.trans ?_)⟩
  rw [← tsubst_lift_single]
  exact h3.2

/-! ## 2. Recursions into `Nat` -/

/-- A recursion into `Nat` over a numeral has the value `g cnt` when `g` follows its steps. -/
theorem natRec_values {z : Tm d n} {s : Tm d (n + 2)} {g : Nat → Nat}
    (hz : HasType S Φ Γ z .nat) (hs : HasType S Φ (.snoc (.snoc Γ .nat) .nat) s .nat)
    (h0 : TmEq S Φ Γ z (.natLit (g 0)) .nat) : ∀ cnt : Nat,
    (∀ i, i < cnt → TmEq S Φ Γ (s.tsubst2 (.natLit i) (.natLit (g i))) (.natLit (g (i + 1))) .nat) →
      TmEq S Φ Γ (.natRec .nat z s (.natLit cnt)) (.natLit (g cnt)) .nat
  | 0, _ => by
      have hΓ := hz.ctxWf
      have hC : TyWf S Φ (.snoc Γ .nat) .nat := .nat (.snoc hΓ (.nat hΓ))
      exact ((TmEq.natRec_cong hC (.refl hC) (.refl hz) (.refl hs) (.natLit_zero hΓ)).trans
        (TmEq.natRec_zero hC hz hs)).trans h0
  | cnt + 1, hstep => by
      have hΓ := hz.ctxWf
      have hC : TyWf S Φ (.snoc Γ .nat) .nat := .nat (.snoc hΓ (.nat hΓ))
      have hk : HasType S Φ Γ (.natLit cnt) .nat := .natLit cnt hΓ
      have hR : HasType S Φ Γ (.natRec .nat z s (.natLit cnt)) .nat := .natRec hC hz hs hk
      have h1 : TmEq S Φ Γ (.natRec .nat z s (.natLit (cnt + 1)))
          (.natRec .nat z s (.succ (.natLit cnt))) .nat :=
        .natRec_cong hC (.refl hC) (.refl hz) (.refl hs) (.natLit_succ cnt hΓ)
      have h2 : TmEq S Φ Γ (.natRec .nat z s (.succ (.natLit cnt)))
          (s.tsubst2 (.natLit cnt) (.natRec .nat z s (.natLit cnt))) .nat :=
        .natRec_succ hC hz hs hk
      have h3 : TmEq S Φ Γ (s.tsubst2 (.natLit cnt) (.natRec .nat z s (.natLit cnt)))
          (s.tsubst2 (.natLit cnt) (.natLit (g cnt))) .nat :=
        hs.tsubst_cong hΓ (SubValid.pair2 (B := .nat) hΓ hk hR)
          (SubEq.pair2 (B := .nat) hΓ (.refl hk) (natRec_values hz hs h0 cnt fun i hi => hstep i (by omega)))
      exact h1.trans (h2.trans (h3.trans (hstep cnt (Nat.lt_succ_self cnt))))

/-- The value of an operation at two numbers. -/
def LitOp.eval : LitOp → Nat → Nat → Nat
  | .add, x, y => x + y
  | .mul, x, y => x * y

/-- The scrutinee of a recursion into `Nat` replaced by its value. -/
theorem natRec_scrut (hSig : SigWf S) {z m : Tm d n} {s : Tm d (n + 2)} {x : Nat}
    (h : HasType S Φ Γ (.natRec .nat z s m) .nat) (hm : TmEq S Φ Γ m (.natLit x) .nat) :
    HasType S Φ Γ z .nat ∧ HasType S Φ (.snoc (.snoc Γ .nat) .nat) s .nat ∧
      TmEq S Φ Γ (.natRec .nat z s m) (.natRec .nat z s (.natLit x)) .nat := by
  obtain ⟨hC, hz, hs, _, _⟩ := h.inv_natRec hSig
  exact ⟨hz, hs, .natRec_cong hC (.refl hC) (.refl hz) (.refl hs) hm⟩

theorem eq_of_beqFast {a b : Tm d n} (h : a.beqFast b = true) : a = b :=
  of_decide_eq_true (a.beqFast_eq b ▸ h)

theorem isAddConst_spec {c : DeclId} {ls : List Lvl} (h : isAddConst S c ls = true) :
    constBody? S c ls = some addBody := by
  unfold isAddConst at h
  split at h
  · rename_i b hb; rw [hb, eq_of_beqFast h]
  · cases h

theorem addConst_sound (hSig : SigWf S) {c : DeclId} {ls : List Lvl} (hc : isAddConst S c ls = true)
    {a b : Tm d n} {x y : Nat} (h : HasType S Φ Γ (.app (.app (.const c ls) a) b) .nat)
    (ha : TmEq S Φ Γ a (.natLit x) .nat) (hb : TmEq S Φ Γ b (.natLit y) .nat) :
    TmEq S Φ Γ (.app (.app (.const c ls) a) b) (.natLit (x + y)) .nat := by
  have hΓ := h.ctxWf
  have hbody := isAddConst_spec hc
  obtain ⟨_, _, h1⟩ := const2_step hSig hbody (t := .natRec .nat (.var 0) (.succ (.var 0)) (.var 1))
    rfl h
  have h1' : TmEq S Φ Γ (.app (.app (.const c ls) a) b) (.natRec .nat b (.succ (.var 0)) a) .nat := h1
  obtain ⟨hz, hs, h2⟩ := natRec_scrut hSig (h1'.hasTypes hSig).2 ha
  refine h1'.trans (h2.trans ?_)
  rw [Nat.add_comm x y]
  exact natRec_values (g := fun i => y + i) hz hs hb x
    (fun i _ => (TmEq.natLit_succ (y + i) hΓ).sym)

theorem tsubst2_shift2 (a u v : Tm d n) : a.tshift.tshift.tsubst2 u v = a := by
  rw [← tsubst_lift_single, ← Tm.tshift_tsubst, Tm.tsubst1_tshift]
  exact Tm.tsubst1_tshift a u

theorem tshift3_lift2_single (a u : Tm d n) :
    a.tshift.tshift.tshift.tsubst (TSub.lift2 (TSub.single u)) = a.tshift.tshift := by
  have h : TSub.lift2 (TSub.single u) = TSub.lift (TSub.lift (TSub.single u)) := rfl
  rw [h, ← Tm.tshift_tsubst, ← Tm.tshift_tsubst]
  exact congrArg (fun t => Tm.tshift (Tm.tshift t)) (Tm.tsubst1_tshift a u)

theorem isMulConst_spec {c : DeclId} {ls : List Lvl} (h : isMulConst S c ls = true) :
    ∃ c' ls', constBody? S c ls = some (mulBody c' ls') ∧ isAddConst S c' ls' = true := by
  unfold isMulConst at h
  split at h
  · rename_i b hb
    split at h
    · rename_i c' ls' _ _ _
      rw [Bool.and_eq_true] at h
      exact ⟨c', ls', by rw [hb, eq_of_beqFast h.1], h.2⟩
    · cases h
  · cases h

/-- The step of a recognized recursion at its index and result. -/
theorem litStepOp_tsubst2 (c : DeclId) (ls : List Lvl) (a u v : Tm d n) :
    (Tm.app (.app (.const c ls) a.tshift.tshift) (.var 0) : Tm d (n + 2)).tsubst2 u v =
      .app (.app (.const c ls) a) v := by
  change Tm.app (.app (.const c ls) (a.tshift.tshift.tsubst2 _ _)) _ = _
  rw [tsubst2_shift2]; rfl

theorem mulConst_sound (hSig : SigWf S) {c : DeclId} {ls : List Lvl} (hc : isMulConst S c ls = true)
    {a b : Tm d n} {x y : Nat} (h : HasType S Φ Γ (.app (.app (.const c ls) a) b) .nat)
    (ha : TmEq S Φ Γ a (.natLit x) .nat) (hb : TmEq S Φ Γ b (.natLit y) .nat) :
    TmEq S Φ Γ (.app (.app (.const c ls) a) b) (.natLit (x * y)) .nat := by
  have hΓ := h.ctxWf
  obtain ⟨c', ls', hbody, hadd⟩ := isMulConst_spec hc
  obtain ⟨_, _, h1⟩ := const2_step hSig hbody
    (t := .natRec .nat .zero (.app (.app (.const c' ls') (.var 2)) (.var 0)) (.var 1)) rfl h
  have h1' : TmEq S Φ Γ (.app (.app (.const c ls) a) b)
      (.natRec .nat .zero (.app (.app (.const c' ls') b.tshift.tshift) (.var 0)) a) .nat := h1
  obtain ⟨hz, hs, h2⟩ := natRec_scrut hSig (h1'.hasTypes hSig).2 ha
  refine h1'.trans (h2.trans ?_)
  rw [Nat.mul_comm x y]
  refine natRec_values (g := fun i => y * i) hz hs (TmEq.natLit_zero hΓ).sym x (fun i _ => ?_)
  have hty := HasType.tsubst2 (C := .nat) hΓ hs (.natLit i hΓ) (.natLit (y * i) hΓ)
  rw [litStepOp_tsubst2] at hty ⊢
  have := addConst_sound hSig hadd hty hb (.refl (.natLit _ hΓ))
  rwa [show y + y * i = y * (i + 1) by rw [Nat.mul_succ, Nat.add_comm]] at this

/-- **A recognized constant computes its operation.** -/
theorem litOp_sound (hSig : SigWf S) {c : DeclId} {ls : List Lvl} {op : LitOp}
    (hc : litOp? S c ls = some op)
    {a b : Tm d n} {x y : Nat} (h : HasType S Φ Γ (.app (.app (.const c ls) a) b) .nat)
    (ha : TmEq S Φ Γ a (.natLit x) .nat) (hb : TmEq S Φ Γ b (.natLit y) .nat) :
    TmEq S Φ Γ (.app (.app (.const c ls) a) b) (.natLit (op.eval x y)) .nat := by
  unfold litOp? at hc
  split at hc
  · rename_i h1; cases hc; exact addConst_sound hSig h1 h ha hb
  · split at hc
    · rename_i h1; cases hc; exact mulConst_sound hSig h1 h ha hb
    · cases hc

theorem natPow_eq (a n : Nat) : natPow a n = a ^ n := by
  have h : ∀ k : Nat, (a ^ k) ^ (n / k) * a ^ (n % k) = a ^ n := fun k => by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  unfold natPow
  split
  · rfl
  · exact h powSplit

theorem LitOp.iter_zero (op : LitOp) (a r : Nat) : op.iter a 0 r = r := by
  cases op <;> simp [LitOp.iter, natPow_eq]

theorem LitOp.iter_succ (op : LitOp) (a i r : Nat) :
    op.iter a (i + 1) r = op.eval a (op.iter a i r) := by
  cases op
  · simp only [LitOp.iter, LitOp.eval, Nat.mul_succ]; omega
  · simp only [LitOp.iter, LitOp.eval, natPow_eq, Nat.pow_succ]
    rw [Nat.mul_comm a, Nat.mul_assoc]

theorem LitOp.iter_shift (op : LitOp) (a k r : Nat) :
    op.iter a k (op.eval a r) = op.iter a (k + 1) r := by
  cases op
  · simp only [LitOp.iter, LitOp.eval, Nat.mul_succ]; omega
  · simp only [LitOp.iter, LitOp.eval, natPow_eq, Nat.pow_succ]
    rw [Nat.mul_comm a r, Nat.mul_assoc, Nat.mul_comm a]

theorem unshift2_spec {s : Tm d (n + 2)} {a : Tm d n} (h : unshift2? s = some a) :
    s = a.tshift.tshift := by
  unfold unshift2? at h
  dsimp only at h
  split at h
  · rename_i heq; cases h
    rw [Tm.tshiftFast_eq, Tm.tshiftFast_eq] at heq
    exact (eq_of_beqFast heq).symm
  · cases h

theorem litStepOp_spec {s : Tm d (n + 2)} {op : LitOp} {a : Tm d n}
    (h : litStepOp? S s = some (op, a)) :
    ∃ c ls, litOp? S c ls = some op ∧ s = .app (.app (.const c ls) a.tshift.tshift) (.var 0) := by
  unfold litStepOp? at h
  split at h
  · rename_i c ls a'
    split at h
    · rename_i op' hop
      obtain ⟨a0, ha0, heq⟩ := Option.map_eq_some_iff.mp h
      cases heq
      exact ⟨c, ls, hop, by rw [unshift2_spec ha0]; rfl⟩
    · cases h
  · cases h

/-- The fixed number of a recognized step is a number. -/
theorem litStepOp_hasType (hSig : SigWf S) {s : Tm d (n + 2)} {op : LitOp} {a : Tm d n}
    (h : litStepOp? S s = some (op, a)) (hΓ : CtxWf S Φ Γ)
    (hs : HasType S Φ (.snoc (.snoc Γ .nat) .nat) s .nat) : HasType S Φ Γ a .nat := by
  obtain ⟨c, ls, hop, rfl⟩ := litStepOp_spec h
  have hty := HasType.tsubst2 (C := .nat) hΓ hs (.natLit 0 hΓ) (.natLit 0 hΓ)
  have hargs : ∀ {a b : Tm d n}, HasType S Φ Γ (.app (.app (.const c ls) a) b) .nat →
      HasType S Φ Γ a .nat ∧ HasType S Φ Γ b .nat := by
    intro a b hab
    unfold litOp? at hop
    split at hop
    · rename_i h1
      have := const2_step hSig (isAddConst_spec h1)
        (t := .natRec .nat (.var 0) (.succ (.var 0)) (.var 1)) rfl hab
      exact ⟨this.1, this.2.1⟩
    · split at hop
      · rename_i h1
        obtain ⟨c', ls', hbody, _⟩ := isMulConst_spec h1
        have := const2_step hSig hbody
          (t := .natRec .nat .zero (.app (.app (.const c' ls') (.var 2)) (.var 0)) (.var 1))
          rfl hab
        exact ⟨this.1, this.2.1⟩
      · cases hop
  rw [litStepOp_tsubst2] at hty
  exact (hargs hty).1

/-- **A recursion that applies `op` to a fixed number and its result has a closed form.** -/
theorem natRec_litOp_sound (hSig : SigWf S) {z a : Tm d n} {s : Tm d (n + 2)} {op : LitOp}
    {r x : Nat} (h : litStepOp? S s = some (op, a))
    (hz : HasType S Φ Γ z .nat) (hs : HasType S Φ (.snoc (.snoc Γ .nat) .nat) s .nat)
    (hzv : TmEq S Φ Γ z (.natLit r) .nat) (ha : TmEq S Φ Γ a (.natLit x) .nat) (cnt : Nat) :
    TmEq S Φ Γ (.natRec .nat z s (.natLit cnt)) (.natLit (op.iter x cnt r)) .nat := by
  have hΓ := hz.ctxWf
  obtain ⟨c, ls, hop, rfl⟩ := litStepOp_spec h
  refine natRec_values (g := fun i => op.iter x i r) hz hs ?_ cnt (fun i _ => ?_)
  · simp only [LitOp.iter_zero]; exact hzv
  have hty := HasType.tsubst2 (C := .nat) hΓ hs (.natLit i hΓ) (.natLit (op.iter x i r) hΓ)
  simp only [LitOp.iter_succ]
  rw [litStepOp_tsubst2] at hty ⊢
  exact litOp_sound hSig hop hty ha (.refl (.natLit _ hΓ))

/-! ## 3. Recursions into a function: subtraction, and division with remainder -/

/-- One step of a recursion over a numeral, at any type it has. -/
theorem natRec_lit_succ (hSig : SigWf S) {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)}
    {k : Nat} {T : Ty d n} (h : HasType S Φ Γ (.natRec C z s (.natLit (k + 1))) T) :
    HasType S Φ Γ (.natRec C z s (.natLit k)) (C.tsubst1 (.natLit k)) ∧
      TmEq S Φ Γ (.natRec C z s (.natLit (k + 1)))
        (s.tsubst2 (.natLit k) (.natRec C z s (.natLit k))) T := by
  have hΓ := h.ctxWf
  obtain ⟨hC, hz, hs, _, hT⟩ := h.inv_natRec hSig
  have hk : HasType S Φ Γ (.natLit k) .nat := .natLit k hΓ
  have h1 : TmEq S Φ Γ (.natRec C z s (.natLit (k + 1))) (.natRec C z s (.succ (.natLit k)))
      (C.tsubst1 (.natLit (k + 1))) :=
    .natRec_cong hC (.refl hC) (.refl hz) (.refl hs) (.natLit_succ k hΓ)
  have h1' := TmEq.conv h1 hT
  obtain ⟨_, _, _, _, hT'⟩ := (h1'.hasTypes hSig).2.inv_natRec hSig
  exact ⟨.natRec hC hz hs hk, h1'.trans (.conv (.natRec_succ hC hz hs hk) hT')⟩

/-- A recursion over `0` is its base case, at any type it has. -/
theorem natRec_lit_zero (hSig : SigWf S) {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)}
    {T : Ty d n} (h : HasType S Φ Γ (.natRec C z s (.natLit 0)) T) :
    TmEq S Φ Γ (.natRec C z s (.natLit 0)) z T := by
  have hΓ := h.ctxWf
  obtain ⟨hC, hz, hs, _, hT⟩ := h.inv_natRec hSig
  have h1 : TmEq S Φ Γ (.natRec C z s (.natLit 0)) (.natRec C z s .zero)
      (C.tsubst1 (.natLit 0)) :=
    .natRec_cong hC (.refl hC) (.refl hz) (.refl hs) (.natLit_zero hΓ)
  have h1' := TmEq.conv h1 hT
  obtain ⟨_, _, _, _, hT'⟩ := (h1'.hasTypes hSig).2.inv_natRec hSig
  exact h1'.trans (.conv (.natRec_zero hC hz hs) hT')

/-- The scrutinee of a recursion replaced by its value, at any type it has. -/
theorem natRec_scrut_any (hSig : SigWf S) {C : Ty d (n + 1)} {z m : Tm d n} {s : Tm d (n + 2)}
    {x : Nat} {T : Ty d n} (h : HasType S Φ Γ (.natRec C z s m) T)
    (hm : TmEq S Φ Γ m (.natLit x) .nat) :
    TmEq S Φ Γ (.natRec C z s m) (.natRec C z s (.natLit x)) T := by
  obtain ⟨hC, hz, hs, _, hT⟩ := h.inv_natRec hSig
  exact .conv (.natRec_cong hC (.refl hC) (.refl hz) (.refl hs) hm) hT

/-- Truncated subtraction of a numeral. The second argument matters only below a successor. -/
theorem natRec_sub_sound (hSig : SigWf S) :
    ∀ (x : Nat) {b : Tm d n} {y : Nat},
      HasType S Φ Γ (.app (.natRec (.pi .nat .nat) (.lam .nat .zero) subStep (.natLit x)) b) .nat →
      (x ≠ 0 → TmEq S Φ Γ b (.natLit y) .nat) →
      TmEq S Φ Γ (.app (.natRec (.pi .nat .nat) (.lam .nat .zero) subStep (.natLit x)) b)
        (.natLit (x - y)) .nat
  | 0, b, y, h, _ => by
      have h1 := app_fun_step hSig h fun hF => natRec_lit_zero hSig hF
      have h2 := (app_lam_step hSig (h1.hasTypes hSig).2).2
      rw [Nat.zero_sub]
      exact h1.trans (h2.trans (TmEq.natLit_zero h.ctxWf).sym)
  | x + 1, b, y, h, hb => by
      have hΓ := h.ctxWf
      have hb := hb (Nat.succ_ne_zero x)
      obtain ⟨_, _, hF, _, _⟩ := h.inv_app hSig
      have hR := (natRec_lit_succ hSig hF).1
      have hx : HasType S Φ Γ (.natLit x) .nat := .natLit x hΓ
      generalize hRdef : (Tm.natRec (.pi .nat .nat) (.lam .nat .zero) subStep (.natLit x) : Tm d n)
        = R at hR
      have hR : HasType S Φ Γ R (.pi .nat .nat) := hR
      have h1 := app_fun_step hSig h fun hF => (natRec_lit_succ hSig hF).2
      rw [hRdef] at h1
      have h2 := (app_lam_step hSig (h1.hasTypes hSig).2).2
      have h12 := h1.trans h2
      have hshape : ((Tm.natRec .nat (.succ (.var 2)) (.app (.var 3) (.var 1)) (.var 0) :
          Tm d (n + 3)).tsubst (TSub.lift (TSub.pair2 (.natLit x) R))).tsubst1 b =
          .natRec .nat (.succ (.natLit x)) (.app R.tshift.tshift (.var 1)) b := by
        change Tm.natRec .nat (.succ (.natLit x))
          (.app (R.tshift.tshift.tshift.tsubst (TSub.lift2 (TSub.single b))) (.var 1)) b = _
        rw [tshift3_lift2_single]
      have h12' : TmEq S Φ Γ _ (.natRec .nat (.succ (.natLit x))
          (.app R.tshift.tshift (.var 1)) b) .nat := hshape ▸ h12
      obtain ⟨_, _, h3⟩ := natRec_scrut hSig (h12'.hasTypes hSig).2 hb
      refine h12'.trans (h3.trans ?_)
      cases y with
      | zero =>
          exact (natRec_lit_zero hSig (h3.hasTypes hSig).2).trans (TmEq.natLit_succ x hΓ).sym
      | succ y =>
          have h4 := (natRec_lit_succ hSig (h3.hasTypes hSig).2).2
          have hsub : ∀ v : Tm d n, (Tm.app R.tshift.tshift (.var 1) : Tm d (n + 2)).tsubst2
              (.natLit y) v = .app R (.natLit y) := by
            intro v
            change Tm.app (R.tshift.tshift.tsubst2 _ _) _ = _
            rw [tsubst2_shift2]; rfl
          rw [hsub] at h4
          rw [Nat.succ_sub_succ]
          have hy : HasType S Φ Γ (.natLit y) .nat := .natLit y hΓ
          have := natRec_sub_sound hSig x (b := .natLit y) (y := y)
            (hRdef ▸ (h4.hasTypes hSig).2) (fun _ => .refl hy)
          rw [hRdef] at this
          exact h4.trans this

theorem subArg_spec {f a : Tm d n} (h : subArg? S f = some a) :
    ∃ c ls, f = .app (.const c ls) a ∧ constBody? S c ls = some subBody := by
  unfold subArg? at h
  split at h
  · rename_i c ls a'
    split at h
    · rename_i b hb
      split at h
      · rename_i heq; cases h; exact ⟨c, ls, rfl, by rw [hb, eq_of_beqFast heq]⟩
      · cases h
    · cases h
  · cases h

/-- **Truncated subtraction.** -/
theorem subArg_sound (hSig : SigWf S) {f a b : Tm d n} {x y : Nat} (hf : subArg? S f = some a)
    (h : HasType S Φ Γ (.app f b) .nat) :
    HasType S Φ Γ a .nat ∧ HasType S Φ Γ b .nat ∧
      (TmEq S Φ Γ a (.natLit x) .nat → (x ≠ 0 → TmEq S Φ Γ b (.natLit y) .nat) →
        TmEq S Φ Γ (.app f b) (.natLit (x - y)) .nat) := by
  obtain ⟨c, ls, rfl, hbody⟩ := subArg_spec hf
  have h1 : TmEq S Φ Γ (.app (.app (.const c ls) a) b) (.app (.app subBody a) b) .nat :=
    app_fun_step hSig h fun hF => app_fun_step hSig hF fun hG => constBody_delta hSig hbody hG
  have ha : HasType S Φ Γ a .nat := by
    obtain ⟨_, _, hF, _, _⟩ := (h1.hasTypes hSig).2.inv_app hSig
    exact (app_lam_step hSig hF).1
  have h2 : TmEq S Φ Γ (.app (.app subBody a) b)
      (.app (.natRec (.pi .nat .nat) (.lam .nat .zero) subStep a) b) .nat :=
    app_fun_step hSig (h1.hasTypes hSig).2 fun hF => (app_lam_step hSig hF).2
  have hb : HasType S Φ Γ b .nat := by
    obtain ⟨A, B, hF, hb, _⟩ := (h2.hasTypes hSig).2.inv_app hSig
    obtain ⟨_, _, _, _, hT⟩ := hF.inv_natRec hSig
    have hT : TyEq S Φ Γ (.pi .nat .nat) (.pi A B) := hT
    exact .conv hb (hT.pi_inj hSig).1.sym
  refine ⟨ha, hb, fun hax hby => h1.trans (h2.trans ?_)⟩
  have h3 := app_fun_step hSig (h2.hasTypes hSig).2 fun hF => natRec_scrut_any hSig hF hax
  exact h3.trans (natRec_sub_sound hSig x (h3.hasTypes hSig).2 hby)

/-- β for a function of three arguments. -/
theorem app_lam3_step (hSig : SigWf S) {A B C : Ty d _} {t : Tm d (n + 3)} {a b c : Tm d n}
    {T : Ty d n} (h : HasType S Φ Γ (.app (.app (.app (.lam A (.lam B (.lam C t))) a) b) c) T) :
    TmEq S Φ Γ (.app (.app (.app (.lam A (.lam B (.lam C t))) a) b) c)
      (((t.tsubst (TSub.lift (TSub.lift (TSub.single a)))).tsubst
        (TSub.lift (TSub.single b))).tsubst1 c) T := by
  have h1 := app_fun_step hSig h fun hF => app_fun_step hSig hF fun hG => (app_lam_step hSig hG).2
  have h2 := app_fun_step hSig (h1.hasTypes hSig).2 fun hF => (app_lam_step hSig hF).2
  exact h1.trans (h2.trans (app_lam_step hSig (h2.hasTypes hSig).2).2)

/-- A function applied to three arguments replaced by an equal one. -/
theorem app3_fun_step (hSig : SigWf S) {f f' a b c : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.app (.app (.app f a) b) c) T)
    (hf : ∀ {F : Ty d n}, HasType S Φ Γ f F → TmEq S Φ Γ f f' F) :
    TmEq S Φ Γ (.app (.app (.app f a) b) c) (.app (.app (.app f' a) b) c) T :=
  app_fun_step hSig h fun hF => app_fun_step hSig hF fun hG => app_fun_step hSig hG hf

theorem divModQuot_zero (x y q : Nat) : divModQuot (x + 1) y q 0 = divModQuot x y (q + 1) y := by
  unfold divModQuot
  rw [ite_eq_right (by omega), show x + 1 - 0 - 1 = x by omega]
  split
  · rename_i h; rw [Nat.div_eq_of_lt (by omega)]
  · rename_i h
    have hx : x = (x - y - 1) + (y + 1) := by omega
    have : x / (y + 1) = (x - y - 1) / (y + 1) + 1 := by
      conv => lhs; rw [hx]
      exact Nat.add_div_right _ (Nat.succ_pos y)
    omega

theorem divModRest_zero (x y : Nat) : divModRest (x + 1) y 0 = divModRest x y y := by
  unfold divModRest
  rw [ite_eq_right (by omega), show x + 1 - 0 - 1 = x by omega]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rename_i h
    have hx : x = (x - y - 1) + (y + 1) := by omega
    have : x % (y + 1) = (x - y - 1) % (y + 1) := by
      conv => lhs; rw [hx]
      exact Nat.add_mod_right _ _
    rw [this]

theorem divModQuot_succ (x y q u : Nat) : divModQuot (x + 1) y q (u + 1) = divModQuot x y q u := by
  unfold divModQuot
  simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]

theorem divModRest_succ (x y u : Nat) : divModRest (x + 1) y (u + 1) = divModRest x y u := by
  unfold divModRest
  simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]

theorem tshift2_tsubst_lift2 {m k : Nat} (γ : TSub d m k) (t : Tm d k) :
    t.tshift.tshift.tsubst (TSub.lift2 γ) = (t.tsubst γ).tshift.tshift := by
  rw [show TSub.lift2 γ = TSub.lift (TSub.lift γ) from rfl, ← Tm.tshift_tsubst, ← Tm.tshift_tsubst]

/-- The step of division with remainder at its arguments: a case distinction on the last one. -/
theorem divModStep_shape (k R y q u : Tm d n) :
    ((((Tm.natRec natPairTy
      (.app (.app (.app (.var 3) (.var 2)) (.succ (.var 1))) (.var 2))
      (.app (.app (.app (.var 5) (.var 4)) (.var 3)) (.var 1))
      (.var 0) : Tm d (n + 5)).tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.pair2 k R))))).tsubst
        (TSub.lift (TSub.lift (TSub.single y)))).tsubst (TSub.lift (TSub.single q))).tsubst1 u =
      .natRec natPairTy (.app (.app (.app R y) (.succ q)) y)
        (.app (.app (.app R.tshift.tshift y.tshift.tshift) q.tshift.tshift) (.var 1)) u := by
  have e1 : ∀ t : Tm d n, t.tshift.tsubst (TSub.single u) = t := fun t => Tm.tsubst1_tshift t u
  have e2 : ∀ t : Tm d n, t.tshift.tshift.tsubst (TSub.lift (TSub.single q)) = t.tshift := fun t => by
    rw [← Tm.tshift_tsubst]; exact congrArg Tm.tshift (Tm.tsubst1_tshift t q)
  have e3 : ∀ t : Tm d n, t.tshift.tshift.tshift.tsubst (TSub.lift (TSub.lift (TSub.single y))) =
      t.tshift.tshift := fun t => tshift3_lift2_single t y
  change Tm.natRec natPairTy
    (.app (.app (.app (((R.tshift.tshift.tshift.tsubst _).tsubst _).tsubst _)
      ((y.tshift.tshift.tsubst _).tsubst _)) (.succ (q.tshift.tsubst _)))
      ((y.tshift.tshift.tsubst _).tsubst _))
    (.app (.app (.app (((R.tshift.tshift.tshift.tshift.tshift.tsubst (TSub.lift2 _)).tsubst
      (TSub.lift2 _)).tsubst (TSub.lift2 _))
      ((y.tshift.tshift.tshift.tshift.tsubst (TSub.lift2 _)).tsubst (TSub.lift2 _)))
      (q.tshift.tshift.tshift.tsubst (TSub.lift2 _))) (.var 1)) u = _
  simp only [tshift2_tsubst_lift2, e1, e2, e3]

/-- Division with remainder of a numeral, as a pair. Its first part (`fst`) or its second is the numeral
    in question. The other arguments matter only where the definition uses them for that part. -/
theorem natRec_divMod_sound (hSig : SigWf S) (fst : Bool) :
    ∀ (x : Nat) {y q u : Tm d n} {yv qv uv : Nat},
      HasType S Φ Γ (.app (.app (.app (.natRec divModTy divModBase divModStep (.natLit x)) y) q) u)
        natPairTy →
      HasType S Φ Γ y .nat → HasType S Φ Γ q .nat →
      (uv < x → (uv + 1 < x ∨ fst = false) → TmEq S Φ Γ y (.natLit yv) .nat) →
      (fst = true → TmEq S Φ Γ q (.natLit qv) .nat) →
      (x ≠ 0 ∨ fst = false → TmEq S Φ Γ u (.natLit uv) .nat) →
      ∃ a b, TmEq S Φ Γ
          (.app (.app (.app (.natRec divModTy divModBase divModStep (.natLit x)) y) q) u) (.pair a b)
          natPairTy ∧
        (fst = true → TmEq S Φ Γ a (.natLit (divModQuot x yv qv uv)) .nat) ∧
        (fst = false → TmEq S Φ Γ b (.natLit (divModRest x yv uv)) .nat)
  | 0, y, q, u, yv, qv, uv, h, _, _, _, hqv, huv => by
      have h1 := app3_fun_step hSig h fun hF => natRec_lit_zero hSig hF
      have h2 := app_lam3_step hSig (h1.hasTypes hSig).2
      have e1 : (q.tshift).tsubst (TSub.single u) = q := Tm.tsubst1_tshift q u
      have hb : ((((Tm.pair (.var 1) (.var 0) : Tm d (n + 3)).tsubst
          (TSub.lift (TSub.lift (TSub.single y)))).tsubst (TSub.lift (TSub.single q))).tsubst1 u) =
          .pair q u := by
        change Tm.pair (q.tshift.tsubst (TSub.single u)) u = _
        rw [e1]
      rw [hb] at h2
      refine ⟨q, u, h1.trans h2, fun hf => ?_, fun hf => ?_⟩
      · rw [show divModQuot 0 yv qv uv = qv by simp [divModQuot]]; exact hqv hf
      · rw [show divModRest 0 yv uv = uv by simp [divModRest]]; exact huv (.inr hf)
  | x + 1, y, q, u, yv, qv, uv, h, hy, hq, hyv, hqv, huv => by
      have hΓ := h.ctxWf
      have h1 := app3_fun_step hSig h fun hF => (natRec_lit_succ hSig hF).2
      have h2 := app_lam3_step hSig (h1.hasTypes hSig).2
      rw [divModStep_shape] at h2
      have h12 := h1.trans h2
      have h3 := natRec_scrut_any hSig (h12.hasTypes hSig).2 (huv (.inl (Nat.succ_ne_zero x)))
      have h13 := h12.trans h3
      cases uv with
      | zero =>
          have h4 := h13.trans (natRec_lit_zero hSig (h3.hasTypes hSig).2)
          obtain ⟨a, b, hab, ha, hb⟩ := natRec_divMod_sound hSig fst x (yv := yv) (qv := qv + 1)
            (uv := yv) (h4.hasTypes hSig).2 hy (.succ hq)
            (fun h5 _ => hyv (by omega) (.inl (by omega)))
            (fun hf => (TmEq.succ_cong (hqv hf)).trans (TmEq.natLit_succ qv hΓ).sym)
            (fun h5 => hyv (by omega) (h5.imp (fun h5 => by omega) id))
          rw [divModQuot_zero, divModRest_zero]
          exact ⟨a, b, h4.trans hab, ha, hb⟩
      | succ uv =>
          have h4 := (natRec_lit_succ hSig (h13.hasTypes hSig).2).2
          have hsub : ∀ (R v : Tm d n), (Tm.app (.app (.app R.tshift.tshift y.tshift.tshift)
              q.tshift.tshift) (.var 1) : Tm d (n + 2)).tsubst2 (.natLit uv) v =
                .app (.app (.app R y) q) (.natLit uv) := by
            intro R v
            change Tm.app (.app (.app (R.tshift.tshift.tsubst2 _ _) (y.tshift.tshift.tsubst2 _ _))
              (q.tshift.tshift.tsubst2 _ _)) _ = _
            rw [tsubst2_shift2, tsubst2_shift2, tsubst2_shift2]; rfl
          rw [hsub] at h4
          have h5 := h13.trans h4
          obtain ⟨a, b, hab, ha, hb⟩ := natRec_divMod_sound hSig fst x (yv := yv) (qv := qv)
            (uv := uv) (h5.hasTypes hSig).2 hy hq
            (fun h6 h7 => hyv (by omega) (h7.imp (fun h7 => by omega) id)) hqv
            (fun _ => .refl (.natLit uv hΓ))
          rw [divModQuot_succ, divModRest_succ]
          exact ⟨a, b, h5.trans hab, ha, hb⟩

theorem divModArgs_spec {p x y q u : Tm d n} (h : divModArgs? S p = some (x, y, q, u)) :
    ∃ c ls, p = .app (.app (.app (.app (.const c ls) x) y) q) u ∧
      constBody? S c ls = some divModBody := by
  unfold divModArgs? at h
  split at h
  · rename_i c ls _ _ _ _
    split at h
    · rename_i b hb
      split at h
      · rename_i heq; cases h; exact ⟨c, ls, rfl, by rw [hb, eq_of_beqFast heq]⟩
      · cases h
    · cases h
  · cases h

/-- The parts of a pair of two numbers are numbers. -/
theorem natPair_parts (hSig : SigWf S) {a b : Tm d n} (h : HasType S Φ Γ (.pair a b) natPairTy) :
    HasType S Φ Γ a .nat ∧ HasType S Φ Γ b .nat := by
  obtain ⟨A, B, _, _, ha, hb, hT⟩ := h.inv_pair hSig
  have ha' : HasType S Φ Γ a .nat := .conv ha (.sigma_inj_dom hT)
  exact ⟨ha', .conv hb (.sigma_inj_cod hT ha)⟩

/-- **Division with remainder:** the arguments are numbers, the call has a pair type, and it is a pair
    whose first part is the quotient, or whose second part is the rest. -/
theorem divModArgs_sound (hSig : SigWf S) {p x y q u : Tm d n} {T : Ty d n}
    (hp : divModArgs? S p = some (x, y, q, u)) (h : HasType S Φ Γ p T) :
    HasType S Φ Γ x .nat ∧ HasType S Φ Γ y .nat ∧ HasType S Φ Γ q .nat ∧ HasType S Φ Γ u .nat ∧
      TyEq S Φ Γ natPairTy T ∧
      ∀ (fst : Bool) {xv yv qv uv : Nat}, TmEq S Φ Γ x (.natLit xv) .nat →
        (uv < xv → (uv + 1 < xv ∨ fst = false) → TmEq S Φ Γ y (.natLit yv) .nat) →
        (fst = true → TmEq S Φ Γ q (.natLit qv) .nat) →
        (xv ≠ 0 ∨ fst = false → TmEq S Φ Γ u (.natLit uv) .nat) →
        ∃ a b, TmEq S Φ Γ p (.pair a b) natPairTy ∧
          (fst = true → TmEq S Φ Γ a (.natLit (divModQuot xv yv qv uv)) .nat) ∧
          (fst = false → TmEq S Φ Γ b (.natLit (divModRest xv yv uv)) .nat) := by
  obtain ⟨c, ls, rfl, hbody⟩ := divModArgs_spec hp
  have hΓ := h.ctxWf
  have h1 := app3_fun_step hSig h fun hF =>
    app_fun_step hSig hF fun hG => constBody_delta hSig hbody hG
  have hx : HasType S Φ Γ x .nat := by
    obtain ⟨_, _, hF, _, _⟩ := (h1.hasTypes hSig).2.inv_app hSig
    obtain ⟨_, _, hF, _, _⟩ := hF.inv_app hSig
    obtain ⟨_, _, hF, _, _⟩ := hF.inv_app hSig
    exact (app_lam_step hSig hF).1
  have h2 := app3_fun_step hSig (h1.hasTypes hSig).2 fun hF => (app_lam_step hSig hF).2
  have h12 : TmEq S Φ Γ _ (.app (.app (.app (.natRec divModTy divModBase divModStep x) y) q) u) T :=
    h1.trans h2
  obtain ⟨A3, B3, hF3, hu, hT3⟩ := (h12.hasTypes hSig).2.inv_app hSig
  obtain ⟨A2, B2, hF2, hq, hT2⟩ := hF3.inv_app hSig
  obtain ⟨A1, B1, hF1, hy, hT1⟩ := hF2.inv_app hSig
  obtain ⟨hC, hz, hs, _, hT0⟩ := hF1.inv_natRec hSig
  have hT0 : TyEq S Φ Γ divModTy (.pi A1 B1) := hT0
  obtain ⟨e1, f1⟩ := hT0.pi_inj hSig
  have hy' : HasType S Φ Γ y .nat := .conv hy e1.sym
  have hT1' : TyEq S Φ Γ (.pi .nat (.pi .nat natPairTy)) (.pi A2 B2) :=
    (f1.tsubst1 hΓ hy').trans hT1
  obtain ⟨e2, f2⟩ := hT1'.pi_inj hSig
  have hq' : HasType S Φ Γ q .nat := .conv hq e2.sym
  have hT2' : TyEq S Φ Γ (.pi .nat natPairTy) (.pi A3 B3) := (f2.tsubst1 hΓ hq').trans hT2
  obtain ⟨e3, f3⟩ := hT2'.pi_inj hSig
  have hu' : HasType S Φ Γ u .nat := .conv hu e3.sym
  have hT : TyEq S Φ Γ natPairTy T := (f3.tsubst1 hΓ hu').trans hT3
  refine ⟨hx, hy', hq', hu', hT, fun fst _ _ _ _ hxv hyv hqv huv => ?_⟩
  have hR : HasType S Φ Γ (.natRec divModTy divModBase divModStep x) divModTy := .conv hF1 hT0.sym
  have h3 := app3_fun_step hSig ((h12.conv hT.sym).hasTypes hSig).2 fun hF =>
    natRec_scrut_any hSig hF hxv
  obtain ⟨a, b, hab, ha, hb⟩ :=
    natRec_divMod_sound hSig fst _ (h3.hasTypes hSig).2 hy' hq' hyv hqv huv
  exact ⟨a, b, (h12.conv hT.sym).trans (h3.trans hab), ha, hb⟩

theorem divMod_fst_sound (hSig : SigWf S) {p x y q u : Tm d n} {xv yv qv uv : Nat}
    (hp : divModArgs? S p = some (x, y, q, u)) (h : HasType S Φ Γ (.fst p) .nat)
    (hx : TmEq S Φ Γ x (.natLit xv) .nat) (hu : xv ≠ 0 → TmEq S Φ Γ u (.natLit uv) .nat)
    (hy : uv + 1 < xv → TmEq S Φ Γ y (.natLit yv) .nat) (hq : TmEq S Φ Γ q (.natLit qv) .nat) :
    TmEq S Φ Γ (.fst p) (.natLit (divModQuot xv yv qv uv)) .nat := by
  have hΓ := h.ctxWf
  obtain ⟨_, _, hP, _⟩ := h.inv_fst hSig
  obtain ⟨_, _, _, _, _, hval⟩ := divModArgs_sound hSig hp hP
  obtain ⟨a, b, hab, ha, _⟩ := hval true (yv := yv) hx (fun _ h1 => hy (h1.resolve_right nofun))
    (fun _ => hq) (fun h1 => hu (h1.resolve_right nofun))
  obtain ⟨ha', hb'⟩ := natPair_parts hSig (hab.hasTypes hSig).2
  exact ((TmEq.fst_cong hab).trans
    (.sigma_fst_beta (B := .nat) (.nat hΓ) (.nat (.snoc hΓ (.nat hΓ))) ha' hb')).trans (ha rfl)

theorem divMod_snd_sound (hSig : SigWf S) {p x y q u : Tm d n} {xv yv uv : Nat}
    (hp : divModArgs? S p = some (x, y, q, u)) (h : HasType S Φ Γ (.snd p) .nat)
    (hx : TmEq S Φ Γ x (.natLit xv) .nat) (hu : TmEq S Φ Γ u (.natLit uv) .nat)
    (hy : uv < xv → TmEq S Φ Γ y (.natLit yv) .nat) :
    TmEq S Φ Γ (.snd p) (.natLit (divModRest xv yv uv)) .nat := by
  have hΓ := h.ctxWf
  obtain ⟨_, _, hP, _⟩ := h.inv_snd hSig
  obtain ⟨_, _, _, _, _, hval⟩ := divModArgs_sound hSig hp hP
  obtain ⟨a, b, hab, _, hb⟩ := hval false (yv := yv) (qv := 0) hx (fun h1 _ => hy h1) nofun
    (fun _ => hu)
  obtain ⟨ha', hb'⟩ := natPair_parts hSig (hab.hasTypes hSig).2
  exact ((TmEq.snd_cong hab).trans
    (.sigma_snd_beta (B := .nat) (.nat hΓ) (.nat (.snoc hΓ (.nat hΓ))) ha' hb')).trans (hb rfl)

end Feijoa.Kernel
