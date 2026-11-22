import Feijoa.Experiments.UAExtractCore

/-!
# PoC 6 — Stage 1 Static Cubical Residualizer, `CoreIR`, Unbounded `extract_sound`, and Self-Certifying Lean Emission

Imports the well-scoped `F3` syntax, exact Angiuli et al. §2.8/§2.9/§2.11 `com`/`Glue`/`ua`
combinators, and `TyEq`/`TmEq` substitution stability from `UAExtractCore.lean`.

Proves end-to-end extraction soundness (`[propext, Quot.sound]`, zero `Classical.choice`,
zero `sorry`, zero `partial`) for:
- **Case A (`negByUA`):** `Bool → Bool` via `coe` along `ua negEquiv`.
- **Case B1 (`binSuccByUA`):** `BinNat → BinNat` via `coe` in `Π` along `ua natBinEquiv`
  (forward `0 → 1` and backward `1 → 0` `Glue` coercion).
- **Case B2 (`natAddViaUA`):** `Nat → Nat → Nat` via `coe` in `Π → Π` along `ua binNatEquiv`,
  both `letIn`-shared (ANF) and unshared inline variants to measure exact AST size ratios.
- **Case C (`dynUA`):** dynamic universe path `if flag then ua idEquiv else ua negEquiv`
  in both `strict` mode (clean `.liveCubicalOp .comStuckOnBoolRec` diagnostic) and
  `liftBool` mode (clean residualization to pure `CoreIR`).
- **Negative test (`neg_dynNatUA`):** dynamic universe path driven by unbounded `natRec`
  (rejected with `.liveCubicalOp .comStuckOnNatRec` in both modes).
-/

namespace Feijoa.Experiments.UAExtract

open Feijoa.Experiments.CubicalCof

/-! ## 4. Host Binary Arithmetic, Typed `CoreIR`, `ValRel`, and `coe_const_*` Bridge Lemmas -/

inductive PosHost where
  | xH
  | xO (p : PosHost)
  | xI (p : PosHost)
  deriving DecidableEq, Repr

inductive BinNatHost where
  | bzero
  | bpos (p : PosHost)
  deriving DecidableEq, Repr

def posSuccHost : PosHost → PosHost
  | .xH => .xO .xH
  | .xO p => .xI p
  | .xI p => .xO (posSuccHost p)

def posAddCarryHost : PosHost → Bool → PosHost → PosHost
  | .xH, c, q => if c then posSuccHost (posSuccHost q) else posSuccHost q
  | .xO p, c, .xH => if c then .xO (posSuccHost p) else .xI p
  | .xO p, c, .xO q => if c then .xI (posAddCarryHost p false q) else .xO (posAddCarryHost p false q)
  | .xO p, c, .xI q => if c then .xO (posAddCarryHost p true q) else .xI (posAddCarryHost p false q)
  | .xI p, c, .xH => if c then .xI (posSuccHost p) else .xO (posSuccHost p)
  | .xI p, c, .xO q => if c then .xO (posAddCarryHost p true q) else .xI (posAddCarryHost p false q)
  | .xI p, c, .xI q => if c then .xI (posAddCarryHost p true q) else .xO (posAddCarryHost p true q)

def binSuccHost : BinNatHost → BinNatHost
  | .bzero => .bpos .xH
  | .bpos p => .bpos (posSuccHost p)

def binAddHost : BinNatHost → BinNatHost → BinNatHost
  | .bzero, b => b
  | .bpos p, .bzero => .bpos p
  | .bpos p, .bpos q => .bpos (posAddCarryHost p false q)

def natDoubleHost : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.succ (Nat.succ (natDoubleHost n))

def fromPosHost : PosHost → Nat
  | .xH => 1
  | .xO p => natDoubleHost (fromPosHost p)
  | .xI p => Nat.succ (natDoubleHost (fromPosHost p))

def fromBinHost : BinNatHost → Nat
  | .bzero => 0
  | .bpos p => fromPosHost p

def toBinHost : Nat → BinNatHost
  | 0 => .bzero
  | n + 1 => binSuccHost (toBinHost n)

/-! ### Verified Binary Arithmetic & Bijection `Nat ≃ BinNatHost` -/

theorem natDoubleHost_eq (n : Nat) : natDoubleHost n = n + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [natDoubleHost, ih]
      omega

theorem fromPos_posSucc (p : PosHost) : fromPosHost (posSuccHost p) = fromPosHost p + 1 := by
  induction p with
  | xH => rfl
  | xO p _ => simp only [posSuccHost, fromPosHost, natDoubleHost_eq]
  | xI p ih =>
      simp only [posSuccHost, fromPosHost, natDoubleHost_eq, ih]
      omega

theorem fromPos_posAddCarry (p : PosHost) : ∀ (c : Bool) (q : PosHost),
    fromPosHost (posAddCarryHost p c q) = fromPosHost p + fromPosHost q + (if c then 1 else 0) := by
  induction p with
  | xH =>
      intro c q
      cases c <;> simp only [posAddCarryHost, ↓reduceIte, Bool.false_eq_true, fromPos_posSucc, fromPosHost] <;> omega
  | xO p ih =>
      intro c q
      cases q with
      | xH =>
          cases c <;> simp only [posAddCarryHost, ↓reduceIte, Bool.false_eq_true, fromPosHost,
            natDoubleHost_eq, fromPos_posSucc] <;> omega
      | xO q' =>
          cases c <;> simp only [posAddCarryHost, ↓reduceIte, Bool.false_eq_true, fromPosHost,
            natDoubleHost_eq, ih] <;> omega
      | xI q' =>
          cases c <;> simp only [posAddCarryHost, ↓reduceIte, Bool.false_eq_true, fromPosHost,
            natDoubleHost_eq, ih] <;> omega
  | xI p ih =>
      intro c q
      cases q with
      | xH =>
          cases c <;> simp only [posAddCarryHost, ↓reduceIte, Bool.false_eq_true, fromPosHost,
            natDoubleHost_eq, fromPos_posSucc] <;> omega
      | xO q' =>
          cases c <;> simp only [posAddCarryHost, ↓reduceIte, Bool.false_eq_true, fromPosHost,
            natDoubleHost_eq, ih] <;> omega
      | xI q' =>
          cases c <;> simp only [posAddCarryHost, ↓reduceIte, Bool.false_eq_true, fromPosHost,
            natDoubleHost_eq, ih] <;> omega

theorem fromBin_binSucc (b : BinNatHost) : fromBinHost (binSuccHost b) = fromBinHost b + 1 := by
  cases b with
  | bzero => rfl
  | bpos p => exact fromPos_posSucc p

theorem fromBin_binAdd (a b : BinNatHost) : fromBinHost (binAddHost a b) = fromBinHost a + fromBinHost b := by
  cases a with
  | bzero => simp only [binAddHost, fromBinHost, Nat.zero_add]
  | bpos p =>
      cases b with
      | bzero => simp only [binAddHost, fromBinHost, Nat.add_zero]
      | bpos q =>
          simp only [binAddHost, fromBinHost, fromPos_posAddCarry, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

theorem fromBin_toBin (n : Nat) : fromBinHost (toBinHost n) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [toBinHost, fromBin_binSucc, ih]

def binDoubleHost : BinNatHost → BinNatHost
  | .bzero => .bzero
  | .bpos p => .bpos (.xO p)

theorem binSucc_binSucc_binDouble (b : BinNatHost) :
    binSuccHost (binSuccHost (binDoubleHost b)) = binDoubleHost (binSuccHost b) := by
  cases b with
  | bzero => rfl
  | bpos p => rfl

theorem toBin_natDouble (k : Nat) :
    toBinHost (natDoubleHost k) = binDoubleHost (toBinHost k) := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [natDoubleHost, toBinHost, ih, binSucc_binSucc_binDouble]

theorem toBin_fromPos (p : PosHost) : toBinHost (fromPosHost p) = .bpos p := by
  induction p with
  | xH => rfl
  | xO q ih =>
      simp only [fromPosHost, toBin_natDouble, ih, binDoubleHost]
  | xI q ih =>
      simp only [fromPosHost, toBinHost, toBin_natDouble, ih, binDoubleHost, binSuccHost, posSuccHost]

theorem toBin_fromBin (b : BinNatHost) : toBinHost (fromBinHost b) = b := by
  cases b with
  | bzero => rfl
  | bpos p => exact toBin_fromPos p

theorem fromBin_binAdd_toBin (m n : Nat) :
    fromBinHost (binAddHost (toBinHost m) (toBinHost n)) = m + n := by
  rw [fromBin_binAdd, fromBin_toBin, fromBin_toBin]

theorem toBin_succ_fromBin (b : BinNatHost) :
    toBinHost (Nat.succ (fromBinHost b)) = binSuccHost b := by
  simp only [toBinHost, toBin_fromBin]

/-! ### Typed `CoreIR` (`IRTy`, `IRCtx`, `IRExpr`, Total Evaluator, AST Node Counter) -/

inductive IRTy where
  | bool
  | nat
  | pos
  | binNat
  | prod (A B : IRTy)
  | arr (A B : IRTy)
  deriving DecidableEq, Repr

@[reducible] def IRTy.host : IRTy → Type
  | .bool => Bool
  | .nat => Nat
  | .pos => PosHost
  | .binNat => BinNatHost
  | .prod A B => A.host × B.host
  | .arr A B => A.host → B.host

abbrev IRCtx (n : Nat) := Fin n → IRTy
def IRCtx.nil : IRCtx 0 := fun x => nomatch x
def IRCtx.cons {n : Nat} (A : IRTy) (Γ : IRCtx n) : IRCtx (n + 1) := Fin.cases A Γ

@[reducible] def EnvIR {n : Nat} (Γ : IRCtx n) : Type := ∀ x : Fin n, (Γ x).host
def EnvIR.nil : EnvIR IRCtx.nil := fun x => nomatch x
def EnvIR.cons {n : Nat} {Γ : IRCtx n} {A : IRTy} (v : A.host) (ρ : EnvIR Γ) :
    EnvIR (IRCtx.cons A Γ) := Fin.cases v ρ

inductive IRExpr : {n : Nat} → IRCtx n → IRTy → Type where
  | var {n : Nat} {Γ : IRCtx n} (x : Fin n) : IRExpr Γ (Γ x)
  | bLit {n : Nat} {Γ : IRCtx n} (b : Bool) : IRExpr Γ .bool
  | ite {n : Nat} {Γ : IRCtx n} {A : IRTy}
      (c : IRExpr Γ .bool) (t e : IRExpr Γ A) : IRExpr Γ A
  | zero {n : Nat} {Γ : IRCtx n} : IRExpr Γ .nat
  | succ {n : Nat} {Γ : IRCtx n} (k : IRExpr Γ .nat) : IRExpr Γ .nat
  | natRec {n : Nat} {Γ : IRCtx n} {A : IRTy}
      (z : IRExpr Γ A) (s : IRExpr (IRCtx.cons A (IRCtx.cons .nat Γ)) A)
      (u : IRExpr Γ .nat) : IRExpr Γ A
  | xH {n : Nat} {Γ : IRCtx n} : IRExpr Γ .pos
  | xO {n : Nat} {Γ : IRCtx n} (p : IRExpr Γ .pos) : IRExpr Γ .pos
  | xI {n : Nat} {Γ : IRCtx n} (p : IRExpr Γ .pos) : IRExpr Γ .pos
  | posRec {n : Nat} {Γ : IRCtx n} {A : IRTy}
      (h : IRExpr Γ A)
      (o : IRExpr (IRCtx.cons A (IRCtx.cons .pos Γ)) A)
      (i : IRExpr (IRCtx.cons A (IRCtx.cons .pos Γ)) A)
      (u : IRExpr Γ .pos) : IRExpr Γ A
  | bzero {n : Nat} {Γ : IRCtx n} : IRExpr Γ .binNat
  | bpos {n : Nat} {Γ : IRCtx n} (p : IRExpr Γ .pos) : IRExpr Γ .binNat
  | binRec {n : Nat} {Γ : IRCtx n} {A : IRTy}
      (z : IRExpr Γ A) (p : IRExpr (IRCtx.cons .pos Γ) A)
      (u : IRExpr Γ .binNat) : IRExpr Γ A
  | pair {n : Nat} {Γ : IRCtx n} {A B : IRTy} (a : IRExpr Γ A) (b : IRExpr Γ B) : IRExpr Γ (.prod A B)
  | fst {n : Nat} {Γ : IRCtx n} {A B : IRTy} (p : IRExpr Γ (.prod A B)) : IRExpr Γ A
  | snd {n : Nat} {Γ : IRCtx n} {A B : IRTy} (p : IRExpr Γ (.prod A B)) : IRExpr Γ B
  | lam {n : Nat} {Γ : IRCtx n} {A B : IRTy} (body : IRExpr (IRCtx.cons A Γ) B) : IRExpr Γ (.arr A B)
  | app {n : Nat} {Γ : IRCtx n} {A B : IRTy} (f : IRExpr Γ (.arr A B)) (a : IRExpr Γ A) : IRExpr Γ B
  | letIn {n : Nat} {Γ : IRCtx n} {A B : IRTy} (e : IRExpr Γ A) (body : IRExpr (IRCtx.cons A Γ) B) : IRExpr Γ B

def natFold {α : Type} (z : α) (s : Nat → α → α) : Nat → α
  | 0 => z
  | k + 1 => s k (natFold z s k)

def posFold {α : Type} (h : α) (o i : PosHost → α → α) : PosHost → α
  | .xH => h
  | .xO p => o p (posFold h o i p)
  | .xI p => i p (posFold h o i p)

def binFold {α : Type} (z : α) (p : PosHost → α) : BinNatHost → α
  | .bzero => z
  | .bpos q => p q

/-- Total structural evaluator for `CoreIR` (no `partial`, no `termination_by`, compiles cleanly to C). -/
def IRExpr.eval {n : Nat} {Γ : IRCtx n} {A : IRTy} : IRExpr Γ A → EnvIR Γ → A.host
  | .var x, ρ => ρ x
  | .bLit b, _ => b
  | .ite c t e, ρ => if c.eval ρ then t.eval ρ else e.eval ρ
  | .zero, _ => 0
  | .succ k, ρ => Nat.succ (k.eval ρ)
  | .natRec z s u, ρ =>
      natFold (z.eval ρ) (fun k ih => s.eval (EnvIR.cons ih (EnvIR.cons k ρ))) (u.eval ρ)
  | .xH, _ => .xH
  | .xO p, ρ => .xO (p.eval ρ)
  | .xI p, ρ => .xI (p.eval ρ)
  | .posRec h o i u, ρ =>
      posFold (h.eval ρ)
        (fun p ih => o.eval (EnvIR.cons ih (EnvIR.cons p ρ)))
        (fun p ih => i.eval (EnvIR.cons ih (EnvIR.cons p ρ)))
        (u.eval ρ)
  | .bzero, _ => .bzero
  | .bpos p, ρ => .bpos (p.eval ρ)
  | .binRec z p u, ρ =>
      binFold (z.eval ρ) (fun q => p.eval (EnvIR.cons q ρ)) (u.eval ρ)
  | .pair a b, ρ => (a.eval ρ, b.eval ρ)
  | .fst p, ρ => (p.eval ρ).1
  | .snd p, ρ => (p.eval ρ).2
  | .lam body, ρ => fun x => body.eval (EnvIR.cons x ρ)
  | .app f a, ρ => (f.eval ρ) (a.eval ρ)
  | .letIn e body, ρ => body.eval (EnvIR.cons (e.eval ρ) ρ)

/-- AST node count for measuring residual `CoreIR` compactness vs. hand-written code. -/
def IRExpr.astSize {n : Nat} {Γ : IRCtx n} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .bLit _ | .zero | .xH | .bzero => 1
  | .succ k | .xO k | .xI k | .bpos k | .fst k | .snd k | .lam k => 1 + k.astSize
  | .pair a b | .app a b | .letIn a b => 1 + a.astSize + b.astSize
  | .ite c t e | .natRec c t e | .binRec c t e => 1 + c.astSize + t.astSize + e.astSize
  | .posRec h o i u => 1 + h.astSize + o.astSize + i.astSize + u.astSize

/-! ### Canonical Closed Representations, Logical Relation `ValRel`, and Constant-Type `coe` Elimination -/

def repBool : Bool → Tm 0 0
  | true => .tt
  | false => .ff

def repNat : Nat → Tm 0 0
  | 0 => .zero
  | k + 1 => .succ (repNat k)

def repPos : PosHost → Tm 0 0
  | .xH => .xH
  | .xO p => .xO (repPos p)
  | .xI p => .xI (repPos p)

def repBin : BinNatHost → Tm 0 0
  | .bzero => .bzero
  | .bpos p => .bpos (repPos p)

/-- Logical relation linking closed `F3` source terms (up to `TmEq`) to `CoreIR` host values. -/
def ValRel : (A : IRTy) → Tm 0 0 → A.host → Prop
  | .bool, t, b => TmEq [] t (repBool b)
  | .nat, t, k => TmEq [] t (repNat k)
  | .pos, t, p => TmEq [] t (repPos p)
  | .binNat, t, bn => TmEq [] t (repBin bn)
  | .prod A B, t, p => ValRel A (.fst t) p.1 ∧ ValRel B (.snd t) p.2
  | .arr A B, t, f => ∀ (u : Tm 0 0) (a : A.host), ValRel A u a → ValRel B (.app t u) (f a)

theorem ValRel.of_tmEq {A : IRTy} {t t' : Tm 0 0} {v : A.host}
    (heq : TmEq [] t t') (hv : ValRel A t' v) : ValRel A t v := by
  induction A generalizing t t' with
  | bool | nat | pos | binNat => exact .trans heq hv
  | prod A B ihA ihB => exact ⟨ihA (.fst heq) hv.1, ihB (.snd heq) hv.2⟩
  | arr A B _ ihB =>
      intro u a ha
      exact ihB (.app heq .refl) (hv u a ha)

def EnvRel {n : Nat} (Γ : IRCtx n) (γ : TSub 0 0 n) (ρ : EnvIR Γ) : Prop :=
  ∀ x : Fin n, ValRel (Γ x) (γ x) (ρ x)

theorem EnvRel.nil : EnvRel IRCtx.nil (fun x => Fin.elim0 x) EnvIR.nil := fun x => Fin.elim0 x

theorem EnvRel.cons {n : Nat} {Γ : IRCtx n} {A : IRTy} {γ : TSub 0 0 n} {ρ : EnvIR Γ}
    {u : Tm 0 0} {v : A.host} (huv : ValRel A u v) (h : EnvRel Γ γ ρ) :
    EnvRel (IRCtx.cons A Γ) (Fin.cases u γ) (EnvIR.cons v ρ) := by
  intro x; cases x using Fin.cases with
  | zero => exact huv
  | succ i => exact h i

theorem TSub.tsubst1_cons {n : Nat} (t : Tm 0 (n + 1)) (u : Tm 0 0) (γ : TSub 0 0 n) :
    (t.tsubst (TSub.lift γ)).tsubst1 u = t.tsubst (Fin.cases u γ) := by
  simp only [Tm.tsubst1, Tm.tsubst_comp]
  congr 1; funext x; cases x using Fin.cases with
  | zero => rfl
  | succ i =>
      simp only [TSub.comp, TSub.lift, TSub.single, Fin.cases_succ, Tm.tsubst_tren]
      exact Tm.tsubst_id (γ i)

theorem TSub.pair2_cons {n : Nat} (t : Tm 0 (n + 2)) (u0 u1 : Tm 0 0) (γ : TSub 0 0 n) :
    (t.tsubst (TSub.lift2 γ)).tsubst (TSub.pair2 u0 u1) =
      t.tsubst (Fin.cases u0 (Fin.cases u1 γ)) := by
  simp only [Tm.tsubst_comp]
  congr 1; funext x; cases x using Fin.cases with
  | zero => rfl
  | succ x1 =>
      cases x1 using Fin.cases with
      | zero => rfl
      | succ i =>
          simp only [TSub.comp, TSub.lift2, TSub.lift, TSub.pair2, Fin.cases_succ, Tm.tsubst_tren]
          exact Tm.tsubst_id (γ i)

/-- **Bridge Lemma 1 (`coe_const_bool`):** Eliminates `coe` on constant `Bool` on every closed value. -/
theorem coe_const_bool {r r' : Dim 0} {φ : Cof 0} {tube : Tm 1 0} {b : Tm 0 0} {v : Bool}
    (hbot : Entails (φ.dshift :: []) .cbot) (hb : ValRel .bool b v) :
    ValRel .bool (.com .bool r r' φ tube b) v := by
  cases v with
  | true => exact .com_bool_tt (.absurd hbot) hb
  | false => exact .com_bool_ff (.absurd hbot) hb

/-- **Bridge Lemma 2 (`coe_const_nat`):** Eliminates `coe` on constant `Nat` by induction on `v : Nat`. -/
theorem coe_const_nat {r r' : Dim 0} {φ : Cof 0} (hbot : Entails (φ.dshift :: []) .cbot) :
    ∀ (v : Nat) (tube : Tm 1 0) (b : Tm 0 0), ValRel .nat b v →
    ValRel .nat (.com .nat r r' φ tube b) v
  | 0, _, _, hb => .com_nat_zero (.absurd hbot) hb
  | k + 1, _, _, hb =>
      .trans (.com_nat_succ (.absurd hbot) hb)
        (.succ (coe_const_nat hbot k .abort (repNat k) .refl))

/-- **Bridge Lemma 3 (`coe_const_pos`):** Eliminates `coe` on constant `Pos` by induction on `p : PosHost`. -/
theorem coe_const_pos {r r' : Dim 0} {φ : Cof 0} (hbot : Entails (φ.dshift :: []) .cbot) :
    ∀ (p : PosHost) (tube : Tm 1 0) (b : Tm 0 0), ValRel .pos b p →
    ValRel .pos (.com .pos r r' φ tube b) p
  | .xH, _, _, hb => .com_pos_xH (.absurd hbot) hb
  | .xO p, _, _, hb =>
      .trans (.com_pos_xO (.absurd hbot) hb)
        (.xO (coe_const_pos hbot p .abort (repPos p) .refl))
  | .xI p, _, _, hb =>
      .trans (.com_pos_xI (.absurd hbot) hb)
        (.xI (coe_const_pos hbot p .abort (repPos p) .refl))

/-- **Bridge Lemma 4 (`coe_const_binNat`):** Eliminates `coe` on constant `BinNat` for all closed values. -/
theorem coe_const_binNat {r r' : Dim 0} {φ : Cof 0} (hbot : Entails (φ.dshift :: []) .cbot) :
    ∀ (bn : BinNatHost) (tube : Tm 1 0) (b : Tm 0 0), ValRel .binNat b bn →
    ValRel .binNat (.com .binNat r r' φ tube b) bn
  | .bzero, _, _, hb => .com_bin_bzero (.absurd hbot) hb
  | .bpos p, _, _, hb =>
      .trans (.com_bin_bpos (.absurd hbot) hb)
        (.bpos (coe_const_pos hbot p .abort (repPos p) .refl))

/-! ## 5. Stage 1 Fuel-Bounded Static Cubical Residualizer & Soundness -/

inductive LiveCubicalTag where
  | comStuckOnBoolRec
  | comStuckOnNatRec
  | stuckCom
  | liveGlue
  | liveUnglue
  | livePath
  | liveSystem
  | liveAbort
  | liveUniverseCode
  deriving DecidableEq, Repr

inductive ResErr where
  | outOfFuel
  | typeMismatch
  | cannotInfer
  | liveCubicalOp (tag : LiveCubicalTag)
  deriving DecidableEq, Repr

inductive ResOutcome (α : Type) where
  | ok (val : α)
  | error (err : ResErr)
  deriving DecidableEq, Repr

def ResOutcome.bind {α β : Type} : ResOutcome α → (α → ResOutcome β) → ResOutcome β
  | .ok a, f => f a
  | .error e, _ => .error e

theorem ResOutcome.bind_eq_ok {α β : Type} {x : ResOutcome α} {f : α → ResOutcome β} {b : β}
    (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | error _ => cases h

/- Fuel-bounded weak-head cubical normalizer for `F3` types and terms (exact §2.8/§2.9/§2.11 `com`!). -/
mutual
  def whnfTy : Nat → {d n : Nat} → List (Cof d) → Ty d n → ResOutcome (Ty d n)
    | 0, _, _, _, _ => .error .outOfFuel
    | fuel + 1, d, _, Φ, A =>
        match A with
        | .el a =>
            (whnfSrc fuel Φ a).bind fun a' =>
              match a' with
              | .cBool => .ok .bool
              | .cNat => .ok .nat
              | .cPos => .ok .pos
              | .cBinNat => .ok .binNat
              | .cPi x y => .ok (.pi (.el x) (.el y))
              | .cSigma x y => .ok (.sigma (.el x) (.el y))
              | .cGlue φ t e b => whnfTy fuel Φ (.glue φ (.el t) e (.el b))
              | _ => .ok (.el a')
        | .glue φ T e B =>
            if entailsDec d Φ φ then whnfTy fuel Φ T
            else .ok (.glue φ T e B)
        | A => .ok A

  def whnfSrc : Nat → {d n : Nat} → List (Cof d) → Tm d n → ResOutcome (Tm d n)
    | 0, _, _, _, _ => .error .outOfFuel
    | fuel + 1, d, _, Φ, t =>
        match t with
        | .boolRec C u v0 v1 =>
            (whnfSrc fuel Φ u).bind fun u' =>
              match u' with
              | .tt => whnfSrc fuel Φ v0
              | .ff => whnfSrc fuel Φ v1
              | _ => .ok (.boolRec C u' v0 v1)
        | .natRec C z s u =>
            (whnfSrc fuel Φ u).bind fun u' =>
              match u' with
              | .zero => whnfSrc fuel Φ z
              | .succ k => whnfSrc fuel Φ (s.tsubst (TSub.pair2 (.natRec C z s k) k))
              | _ => .ok (.natRec C z s u')
        | .posRec C h o i u =>
            (whnfSrc fuel Φ u).bind fun u' =>
              match u' with
              | .xH => whnfSrc fuel Φ h
              | .xO p => whnfSrc fuel Φ (o.tsubst (TSub.pair2 (.posRec C h o i p) p))
              | .xI p => whnfSrc fuel Φ (i.tsubst (TSub.pair2 (.posRec C h o i p) p))
              | _ => .ok (.posRec C h o i u')
        | .binRec C z p u =>
            (whnfSrc fuel Φ u).bind fun u' =>
              match u' with
              | .bzero => whnfSrc fuel Φ z
              | .bpos q => whnfSrc fuel Φ (p.tsubst1 q)
              | _ => .ok (.binRec C z p u')
        | .app f a =>
            (whnfSrc fuel Φ f).bind fun f' =>
              match f' with
              | .lam _ body => whnfSrc fuel Φ (body.tsubst1 a)
              | _ => .ok (.app f' a)
        | .fst p =>
            (whnfSrc fuel Φ p).bind fun p' =>
              match p' with
              | .pair a _ => whnfSrc fuel Φ a
              | _ => .ok (.fst p')
        | .snd p =>
            (whnfSrc fuel Φ p).bind fun p' =>
              match p' with
              | .pair _ b => whnfSrc fuel Φ b
              | _ => .ok (.snd p')
        | .letIn e body => whnfSrc fuel Φ (body.tsubst1 e)
        | .papp p r =>
            (whnfSrc fuel Φ p).bind fun p' =>
              match p' with
              | .plam body => whnfSrc fuel Φ (body.dsubst1 r)
              | _ => .ok (.papp p' r)
        | .split φ t1 ψ u1 =>
            if entailsDec d Φ φ then whnfSrc fuel Φ t1
            else if entailsDec d Φ ψ then whnfSrc fuel Φ u1
            else .ok (.split φ t1 ψ u1)
        | .glueTm φ t1 a1 =>
            if entailsDec d Φ φ then whnfSrc fuel Φ t1
            else .ok (.glueTm φ t1 a1)
        | .unglue φ e g =>
            if entailsDec d Φ φ then whnfSrc fuel Φ (.app (.fst e) g)
            else
              (whnfSrc fuel Φ g).bind fun g' =>
                match g' with
                | .glueTm φ' _ a =>
                    if φ' = φ then whnfSrc fuel Φ a else .ok (.unglue φ e g')
                | _ => .ok (.unglue φ e g')
        | .com A r r' φ t1 b1 =>
            if entailsDec d Φ (.ceq r r') then whnfSrc fuel Φ b1
            else if entailsDec d Φ φ then whnfSrc fuel Φ (t1.dsubst1 r')
            else
              (whnfTy fuel (FaceShift Φ) A).bind fun A' =>
                match A' with
                | .pi dom cod => whnfSrc fuel Φ (comPiReduct dom cod r r' φ t1 b1)
                | .sigma dom cod => whnfSrc fuel Φ (comSigmaReduct dom cod r r' φ t1 b1)
                | .glue α T e B => whnfSrc fuel Φ (comGlueReduct α T e B r r' φ t1 b1)
                | _ => .ok (.com A' r r' φ t1 b1)
        | t => .ok t
end

theorem whnf_sound : ∀ (fuel : Nat),
    (∀ {d n : Nat} (Φ : List (Cof d)) (A A' : Ty d n), whnfTy fuel Φ A = .ok A' → TyEq Φ A A') ∧
    (∀ {d n : Nat} (Φ : List (Cof d)) (t t' : Tm d n), whnfSrc fuel Φ t = .ok t' → TmEq Φ t t')
  | 0 => And.intro (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
  | fuel + 1 => by
      obtain ⟨ihTy, ihTm⟩ := whnf_sound fuel
      refine ⟨?_, ?_⟩
      · intro d n Φ A A' h
        cases A with
        | el a =>
            simp only [whnfTy] at h
            obtain ⟨a', ha, h2⟩ := ResOutcome.bind_eq_ok h
            have iha := ihTm Φ a a' ha
            cases a' with
            | cBool => cases h2; exact .trans (.el iha) .el_cBool
            | cNat => cases h2; exact .trans (.el iha) .el_cNat
            | cPos => cases h2; exact .trans (.el iha) .el_cPos
            | cBinNat => cases h2; exact .trans (.el iha) .el_cBinNat
            | cPi x y => cases h2; exact .trans (.el iha) .el_cPi
            | cSigma x y => cases h2; exact .trans (.el iha) .el_cSigma
            | cGlue φ t e b => exact .trans (.el iha) (.trans .el_cGlue (ihTy Φ _ A' h2))
            | _ => cases h2; exact .el iha
        | glue φ T e B =>
            simp only [whnfTy] at h
            split at h
            · rename_i hφ
              exact .trans (.glue_face (entailsDec_sound Φ φ hφ)) (ihTy Φ T A' h)
            · cases h; exact .refl
        | bool | nat | pos | binNat | pi _ _ | sigma _ _ | pathP _ _ _ | u0 =>
            simp only [whnfTy, ResOutcome.ok.injEq] at h; subst h; exact .refl
      · intro d n Φ t t' h
        cases t with
        | boolRec C u v0 v1 =>
            simp only [whnfSrc] at h
            obtain ⟨u', hu, h2⟩ := ResOutcome.bind_eq_ok h
            have ihu := ihTm Φ u u' hu
            cases u' with
            | tt => exact .trans (.boolRec .refl ihu .refl .refl) (.trans .boolRec_tt (ihTm Φ v0 t' h2))
            | ff => exact .trans (.boolRec .refl ihu .refl .refl) (.trans .boolRec_ff (ihTm Φ v1 t' h2))
            | _ => cases h2; exact .boolRec .refl ihu .refl .refl
        | natRec C z s u =>
            simp only [whnfSrc] at h
            obtain ⟨u', hu, h2⟩ := ResOutcome.bind_eq_ok h
            have ihu := ihTm Φ u u' hu
            cases u' with
            | zero => exact .trans (.natRec .refl .refl .refl ihu) (.trans .natRec_zero (ihTm Φ z t' h2))
            | succ k => exact .trans (.natRec .refl .refl .refl ihu) (.trans .natRec_succ (ihTm Φ _ t' h2))
            | _ => cases h2; exact .natRec .refl .refl .refl ihu
        | posRec C h0 o i u =>
            simp only [whnfSrc] at h
            obtain ⟨u', hu, h2⟩ := ResOutcome.bind_eq_ok h
            have ihu := ihTm Φ u u' hu
            cases u' with
            | xH => exact .trans (.posRec .refl .refl .refl .refl ihu) (.trans .posRec_xH (ihTm Φ h0 t' h2))
            | xO p => exact .trans (.posRec .refl .refl .refl .refl ihu) (.trans .posRec_xO (ihTm Φ _ t' h2))
            | xI p => exact .trans (.posRec .refl .refl .refl .refl ihu) (.trans .posRec_xI (ihTm Φ _ t' h2))
            | _ => cases h2; exact .posRec .refl .refl .refl .refl ihu
        | binRec C z p u =>
            simp only [whnfSrc] at h
            obtain ⟨u', hu, h2⟩ := ResOutcome.bind_eq_ok h
            have ihu := ihTm Φ u u' hu
            cases u' with
            | bzero => exact .trans (.binRec .refl .refl .refl ihu) (.trans .binRec_bzero (ihTm Φ z t' h2))
            | bpos q => exact .trans (.binRec .refl .refl .refl ihu) (.trans .binRec_bpos (ihTm Φ _ t' h2))
            | _ => cases h2; exact .binRec .refl .refl .refl ihu
        | app f a =>
            simp only [whnfSrc] at h
            obtain ⟨f', hf, h2⟩ := ResOutcome.bind_eq_ok h
            have ihf := ihTm Φ f f' hf
            cases f' with
            | lam _ body => exact .trans (.app ihf .refl) (.trans .beta_pi (ihTm Φ _ t' h2))
            | _ => cases h2; exact .app ihf .refl
        | fst p =>
            simp only [whnfSrc] at h
            obtain ⟨p', hp, h2⟩ := ResOutcome.bind_eq_ok h
            have ihp := ihTm Φ p p' hp
            cases p' with
            | pair a _ => exact .trans (.fst ihp) (.trans .fst_pair (ihTm Φ a t' h2))
            | _ => cases h2; exact .fst ihp
        | snd p =>
            simp only [whnfSrc] at h
            obtain ⟨p', hp, h2⟩ := ResOutcome.bind_eq_ok h
            have ihp := ihTm Φ p p' hp
            cases p' with
            | pair _ b => exact .trans (.snd ihp) (.trans .snd_pair (ihTm Φ b t' h2))
            | _ => cases h2; exact .snd ihp
        | letIn e body =>
            simp only [whnfSrc] at h
            exact .trans .letIn_beta (ihTm Φ _ t' h)
        | papp p r =>
            simp only [whnfSrc] at h
            obtain ⟨p', hp, h2⟩ := ResOutcome.bind_eq_ok h
            have ihp := ihTm Φ p p' hp
            cases p' with
            | plam body => exact .trans (.papp ihp (.refl r)) (.trans .beta_pathP (ihTm Φ _ t' h2))
            | _ => cases h2; exact .papp ihp (.refl r)
        | split φ t1 ψ u1 =>
            simp only [whnfSrc] at h
            split at h
            · rename_i hφ; exact .trans (.split_l (entailsDec_sound Φ φ hφ)) (ihTm Φ t1 t' h)
            · split at h
              · rename_i hψ; exact .trans (.split_r (entailsDec_sound Φ ψ hψ)) (ihTm Φ u1 t' h)
              · cases h; exact .refl
        | glueTm φ t1 a1 =>
            simp only [whnfSrc] at h
            split at h
            · rename_i hφ; exact .trans (.glue_face (entailsDec_sound Φ φ hφ)) (ihTm Φ t1 t' h)
            · cases h; exact .refl
        | unglue φ e g =>
            simp only [whnfSrc] at h
            split at h
            · rename_i hφ; exact .trans (.unglue_face (entailsDec_sound Φ φ hφ)) (ihTm Φ _ t' h)
            · obtain ⟨g', hg, h2⟩ := ResOutcome.bind_eq_ok h
              have ihg := ihTm Φ g g' hg
              cases g' with
              | glueTm φ' _ a =>
                  simp only at h2
                  split at h2
                  · rename_i hφeq; subst hφeq
                    exact .trans (.unglue_cong .refl ihg) (.trans .unglue_glue (ihTm Φ a t' h2))
                  · cases h2; exact .unglue_cong .refl ihg
              | _ => cases h2; exact .unglue_cong .refl ihg
        | com A r r' φ t1 b1 =>
            simp only [whnfSrc] at h
            split at h
            · rename_i hrr; exact .trans (.com_refl (entailsDec_sound Φ _ hrr)) (ihTm Φ b1 t' h)
            · split at h
              · rename_i hφ; exact .trans (.com_tube (entailsDec_sound Φ φ hφ)) (ihTm Φ _ t' h)
              · obtain ⟨A', hA, h2⟩ := ResOutcome.bind_eq_ok h
                have ihA := ihTy (FaceShift Φ) A A' hA
                cases A' with
                | pi dom cod => exact .trans (.com_cong ihA .refl .refl) (.trans .com_pi (ihTm Φ _ t' h2))
                | sigma dom cod => exact .trans (.com_cong ihA .refl .refl) (.trans .com_sigma (ihTm Φ _ t' h2))
                | glue α T e B => exact .trans (.com_cong ihA .refl .refl) (.trans .com_glue (ihTm Φ _ t' h2))
                | _ => cases h2; exact .com_cong ihA .refl .refl
        | var _ | tt | ff | zero | succ _ | xH | xO _ | xI _ | bzero | bpos _
        | lam _ _ | pair _ _ | plam _ | abort | cBool | cNat | cPos | cBinNat
        | cPi _ _ | cSigma _ _ | cGlue _ _ _ _ =>
            simp only [whnfSrc, ResOutcome.ok.injEq] at h; subst h; exact .refl

theorem whnfSrc_sound {d n : Nat} (fuel : Nat) (Φ : List (Cof d)) (t t' : Tm d n)
    (h : whnfSrc fuel Φ t = .ok t') : TmEq Φ t t' :=
  (whnf_sound fuel).2 Φ t t' h

/-! ### Stage 1 Bidirectional Static Cubical Residualizer (`resCheck` / `resInfer`) -/

def tyToIRTy? {d n : Nat} : Ty d n → Option IRTy
  | .bool => some .bool
  | .nat => some .nat
  | .pos => some .pos
  | .binNat => some .binNat
  | .pi A B => do some (.arr (← tyToIRTy? A) (← tyToIRTy? B))
  | .sigma A B => do some (.prod (← tyToIRTy? A) (← tyToIRTy? B))
  | _ => none

def coerceIR {n : Nat} {Γ : IRCtx n} : {A B : IRTy} → A = B → IRExpr Γ A → IRExpr Γ B
  | _, _, rfl, e => e

abbrev ResChkFn := ∀ {n : Nat} (Γ : IRCtx n), Tm 0 n → (A : IRTy) → ResOutcome (IRExpr Γ A)
abbrev ResInfFn := ∀ {n : Nat} (Γ : IRCtx n), Tm 0 n → ResOutcome ((A : IRTy) × IRExpr Γ A)

def isLetIn? {n : Nat} : Tm 0 n → Option (Tm 0 n × Tm 0 (n + 1))
  | .letIn e body => some (e, body)
  | _ => none

theorem isLetIn?_some {n : Nat} {t e : Tm 0 n} {body : Tm 0 (n + 1)}
    (h : isLetIn? t = some (e, body)) : t = .letIn e body := by
  cases t with
  | letIn e' b' => simp only [isLetIn?, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | _ => cases h

/-- Structurally recursive on `Nat` (so kernel `rfl` reduces it directly without `WellFounded.fix`). -/
def tryUnshiftDimFuel {d n : Nat} : Nat → Tm (d + 1) n → Option (Tm d n)
  | 0, _ => none
  | _ + 1, .var x => some (.var x)
  | _ + 1, .tt => some .tt
  | _ + 1, .ff => some .ff
  | k + 1, .app f a =>
      match tryUnshiftDimFuel k f, tryUnshiftDimFuel k a with
      | some f0, some a0 => some (.app f0 a0)
      | _, _ => none
  | k + 1, .fst p =>
      match tryUnshiftDimFuel k p with | some p0 => some (.fst p0) | none => none
  | k + 1, .snd p =>
      match tryUnshiftDimFuel k p with | some p0 => some (.snd p0) | none => none
  | _ + 1, _ => none

theorem tryUnshiftDimFuel_sound {d n : Nat} :
    ∀ (k : Nat) (t : Tm (d + 1) n) (t0 : Tm d n),
      tryUnshiftDimFuel k t = some t0 → t0.dshift = t
  | 0, _, _, h => nomatch h
  | k + 1, t, t0, h => by
      cases t with
      | var _ | tt | ff => simp only [tryUnshiftDimFuel, Option.some.injEq] at h; subst h; rfl
      | app f a =>
          simp only [tryUnshiftDimFuel] at h
          cases hf : tryUnshiftDimFuel k f with
          | none => simp only [hf] at h; cases h
          | some f0 =>
              cases ha : tryUnshiftDimFuel k a with
              | none => simp only [hf, ha] at h; cases h
              | some a0 =>
                  simp only [hf, ha, Option.some.injEq] at h; subst h
                  simp only [Tm.dshift, Tm.dsubst, tryUnshiftDimFuel_sound k f f0 hf, tryUnshiftDimFuel_sound k a a0 ha]
      | fst p =>
          simp only [tryUnshiftDimFuel] at h
          cases hp : tryUnshiftDimFuel k p with
          | none => simp only [hp] at h; cases h
          | some p0 =>
              simp only [hp, Option.some.injEq] at h; subst h
              simp only [Tm.dshift, Tm.dsubst, tryUnshiftDimFuel_sound k p p0 hp]
      | snd p =>
          simp only [tryUnshiftDimFuel] at h
          cases hp : tryUnshiftDimFuel k p with
          | none => simp only [hp] at h; cases h
          | some p0 =>
              simp only [hp, Option.some.injEq] at h; subst h
              simp only [Tm.dshift, Tm.dsubst, tryUnshiftDimFuel_sound k p p0 hp]
      | _ => simp only [tryUnshiftDimFuel] at h; cases h

def comStuckErr {n : Nat} : Ty 1 n → ResErr
  | .el (.papp (.boolRec _ _ _ _) (.var _)) => .liveCubicalOp .comStuckOnBoolRec
  | .el (.papp (.natRec _ _ _ _) (.var _)) => .liveCubicalOp .comStuckOnNatRec
  | _ => .liveCubicalOp .stuckCom

/-- Non-recursive checking dispatch on a weak-head-reduced `F3` term (avoids 33-branch mutual explosion). -/
def resCheckCore (rChk : ResChkFn) (rInf : ResInfFn) (splitBool : Bool)
    {n : Nat} (Γ : IRCtx n) (t' : Tm 0 n) (expected : IRTy) : ResOutcome (IRExpr Γ expected) :=
  match t' with
  | .lam _ body =>
      match expected with
      | .arr A B => (rChk (IRCtx.cons A Γ) body B).bind fun bir => .ok (.lam bir)
      | _ => .error .typeMismatch
  | .pair a b =>
      match expected with
      | .prod A B =>
          (rChk Γ a A).bind fun air =>
            (rChk Γ b B).bind fun bir => .ok (.pair air bir)
      | _ => .error .typeMismatch
  | .boolRec _ u v0 v1 =>
      (rChk Γ u .bool).bind fun uir =>
        (rChk Γ v0 expected).bind fun v0ir =>
          (rChk Γ v1 expected).bind fun v1ir => .ok (.ite uir v0ir v1ir)
  | .natRec _ z s u =>
      (rChk Γ u .nat).bind fun uir =>
        (rChk Γ z expected).bind fun zir =>
          (rChk (IRCtx.cons expected (IRCtx.cons .nat Γ)) s expected).bind fun sir =>
            .ok (.natRec zir sir uir)
  | .posRec _ h o i u =>
      (rChk Γ u .pos).bind fun uir =>
        (rChk Γ h expected).bind fun hir =>
          (rChk (IRCtx.cons expected (IRCtx.cons .pos Γ)) o expected).bind fun oir =>
            (rChk (IRCtx.cons expected (IRCtx.cons .pos Γ)) i expected).bind fun iir =>
              .ok (.posRec hir oir iir uir)
  | .binRec _ z p u =>
      (rChk Γ u .binNat).bind fun uir =>
        (rChk Γ z expected).bind fun zir =>
          (rChk (IRCtx.cons .pos Γ) p expected).bind fun pir => .ok (.binRec zir pir uir)
  | .com A_fam r r' φ tube b =>
      match A_fam with
      | .bool =>
          if entailsDec 1 (φ.dshift :: []) .cbot then
            match expected with
            | .bool => rChk Γ b .bool
            | _ => .error .typeMismatch
          else .error (.liveCubicalOp .stuckCom)
      | .nat =>
          if entailsDec 1 (φ.dshift :: []) .cbot then
            match expected with
            | .nat => rChk Γ b .nat
            | _ => .error .typeMismatch
          else .error (.liveCubicalOp .stuckCom)
      | .pos =>
          if entailsDec 1 (φ.dshift :: []) .cbot then
            match expected with
            | .pos => rChk Γ b .pos
            | _ => .error .typeMismatch
          else .error (.liveCubicalOp .stuckCom)
      | .binNat =>
          if entailsDec 1 (φ.dshift :: []) .cbot then
            match expected with
            | .binNat => rChk Γ b .binNat
            | _ => .error .typeMismatch
          else .error (.liveCubicalOp .stuckCom)
      | .el (.papp (.boolRec _ cond p1 p2) (.var _)) =>
          if !splitBool then .error (.liveCubicalOp .comStuckOnBoolRec)
          else
            match tryUnshiftDimFuel 16 cond with
            | none => .error (.liveCubicalOp .comStuckOnBoolRec)
            | some cond0 =>
                (rChk Γ cond0 .bool).bind fun cir =>
                  (rChk Γ (.com (.el (.papp p1 (.var 0))) r r' φ tube b) expected).bind fun e1 =>
                    (rChk Γ (.com (.el (.papp p2 (.var 0))) r r' φ tube b) expected).bind fun e2 =>
                      .ok (.ite cir e1 e2)
      | other => .error (comStuckErr other)
  | .glueTm _ _ _ => .error (.liveCubicalOp .liveGlue)
  | .unglue _ _ _ => .error (.liveCubicalOp .liveUnglue)
  | .plam _ | .papp _ _ => .error (.liveCubicalOp .livePath)
  | .split _ _ _ _ => .error (.liveCubicalOp .liveSystem)
  | .abort => .error (.liveCubicalOp .liveAbort)
  | .cBool | .cNat | .cPos | .cBinNat | .cPi _ _ | .cSigma _ _ | .cGlue _ _ _ _ =>
      .error (.liveCubicalOp .liveUniverseCode)
  | _ =>
      (rInf Γ t').bind fun ⟨A, ir⟩ =>
        if h : A = expected then .ok (coerceIR h ir) else .error .typeMismatch

/-- Non-recursive inference dispatch on a weak-head-reduced `F3` term. -/
def resInferCore (rChk : ResChkFn) (rInf : ResInfFn)
    {n : Nat} (Γ : IRCtx n) (t' : Tm 0 n) : ResOutcome ((A : IRTy) × IRExpr Γ A) :=
  match t' with
  | .var x => .ok ⟨Γ x, .var x⟩
  | .tt => .ok ⟨.bool, .bLit true⟩
  | .ff => .ok ⟨.bool, .bLit false⟩
  | .zero => .ok ⟨.nat, .zero⟩
  | .succ k => (rChk Γ k .nat).bind fun kir => .ok ⟨.nat, .succ kir⟩
  | .xH => .ok ⟨.pos, .xH⟩
  | .xO p => (rChk Γ p .pos).bind fun pir => .ok ⟨.pos, .xO pir⟩
  | .xI p => (rChk Γ p .pos).bind fun pir => .ok ⟨.pos, .xI pir⟩
  | .bzero => .ok ⟨.binNat, .bzero⟩
  | .bpos p => (rChk Γ p .pos).bind fun pir => .ok ⟨.binNat, .bpos pir⟩
  | .lam A_ty body =>
      match tyToIRTy? A_ty with
      | some A => (rInf (IRCtx.cons A Γ) body).bind fun ⟨B, bir⟩ => .ok ⟨.arr A B, .lam bir⟩
      | none => .error .cannotInfer
  | .app f a =>
      (rInf Γ f).bind fun ⟨tf, fir⟩ =>
        match tf, fir with
        | .arr A B, fir => (rChk Γ a A).bind fun air => .ok ⟨B, .app fir air⟩
        | _, _ => .error .typeMismatch
  | .pair a b =>
      (rInf Γ a).bind fun ⟨A, air⟩ =>
        (rInf Γ b).bind fun ⟨B, bir⟩ => .ok ⟨.prod A B, .pair air bir⟩
  | .fst p =>
      (rInf Γ p).bind fun ⟨tp, pir⟩ =>
        match tp, pir with
        | .prod A _, pir => .ok ⟨A, .fst pir⟩
        | _, _ => .error .typeMismatch
  | .snd p =>
      (rInf Γ p).bind fun ⟨tp, pir⟩ =>
        match tp, pir with
        | .prod _ B, pir => .ok ⟨B, .snd pir⟩
        | _, _ => .error .typeMismatch
  | .boolRec _ u v0 v1 =>
      (rChk Γ u .bool).bind fun uir =>
        (rInf Γ v0).bind fun ⟨A, v0ir⟩ =>
          (rChk Γ v1 A).bind fun v1ir => .ok ⟨A, .ite uir v0ir v1ir⟩
  | .natRec _ z s u =>
      (rChk Γ u .nat).bind fun uir =>
        (rInf Γ z).bind fun ⟨A, zir⟩ =>
          (rChk (IRCtx.cons A (IRCtx.cons .nat Γ)) s A).bind fun sir => .ok ⟨A, .natRec zir sir uir⟩
  | .posRec _ h o i u =>
      (rChk Γ u .pos).bind fun uir =>
        (rInf Γ h).bind fun ⟨A, hir⟩ =>
          (rChk (IRCtx.cons A (IRCtx.cons .pos Γ)) o A).bind fun oir =>
            (rChk (IRCtx.cons A (IRCtx.cons .pos Γ)) i A).bind fun iir => .ok ⟨A, .posRec hir oir iir uir⟩
  | .binRec _ z p u =>
      (rChk Γ u .binNat).bind fun uir =>
        (rInf Γ z).bind fun ⟨A, zir⟩ =>
          (rChk (IRCtx.cons .pos Γ) p A).bind fun pir => .ok ⟨A, .binRec zir pir uir⟩
  | .com A_fam _ _ φ _ b =>
      match A_fam with
      | .bool =>
          if entailsDec 1 (φ.dshift :: []) .cbot then
            (rChk Γ b .bool).bind fun bir => .ok ⟨.bool, bir⟩
          else .error (.liveCubicalOp .stuckCom)
      | .nat =>
          if entailsDec 1 (φ.dshift :: []) .cbot then
            (rChk Γ b .nat).bind fun bir => .ok ⟨.nat, bir⟩
          else .error (.liveCubicalOp .stuckCom)
      | .pos =>
          if entailsDec 1 (φ.dshift :: []) .cbot then
            (rChk Γ b .pos).bind fun bir => .ok ⟨.pos, bir⟩
          else .error (.liveCubicalOp .stuckCom)
      | .binNat =>
          if entailsDec 1 (φ.dshift :: []) .cbot then
            (rChk Γ b .binNat).bind fun bir => .ok ⟨.binNat, bir⟩
          else .error (.liveCubicalOp .stuckCom)
      | other => .error (comStuckErr other)
  | .glueTm _ _ _ => .error (.liveCubicalOp .liveGlue)
  | .unglue _ _ _ => .error (.liveCubicalOp .liveUnglue)
  | .plam _ | .papp _ _ => .error (.liveCubicalOp .livePath)
  | .split _ _ _ _ => .error (.liveCubicalOp .liveSystem)
  | .abort => .error (.liveCubicalOp .liveAbort)
  | .cBool | .cNat | .cPos | .cBinNat | .cPi _ _ | .cSigma _ _ | .cGlue _ _ _ _ =>
      .error (.liveCubicalOp .liveUniverseCode)
  | .letIn _ _ => .error .cannotInfer

/- Compact 2-function mutual recursion on `fuel : Nat` preserving top-level `letIn` sharing. -/
mutual
  def resCheck : Nat → Bool → ResChkFn
    | 0, _, _, _, _, _ => .error .outOfFuel
    | fuel + 1, splitBool, _, Γ, t, expected =>
        match isLetIn? t with
        | some (e, body) =>
            (resInfer fuel splitBool Γ e).bind fun ⟨Ae, eir⟩ =>
              (resCheck fuel splitBool (IRCtx.cons Ae Γ) body expected).bind fun bir =>
                .ok (.letIn eir bir)
        | none =>
            (whnfSrc (fuel + 1) [] t).bind fun t' =>
              resCheckCore (resCheck fuel splitBool) (resInfer fuel splitBool) splitBool Γ t' expected

  def resInfer : Nat → Bool → ResInfFn
    | 0, _, _, _, _ => .error .outOfFuel
    | fuel + 1, splitBool, _, Γ, t =>
        match isLetIn? t with
        | some (e, body) =>
            (resInfer fuel splitBool Γ e).bind fun ⟨Ae, eir⟩ =>
              (resInfer fuel splitBool (IRCtx.cons Ae Γ) body).bind fun ⟨B, bir⟩ =>
                .ok ⟨B, .letIn eir bir⟩
        | none =>
            (whnfSrc (fuel + 1) [] t).bind fun t' =>
              resInferCore (resCheck fuel splitBool) (resInfer fuel splitBool) Γ t'
end

/-! ### Soundness Proof for Stage 1 Residualization (`res_sound`) -/

private theorem valRel_natRec {A : IRTy} {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2}
    {vz : A.host} {vs : Nat → A.host → A.host}
    (hz : ValRel A z vz)
    (hs : ∀ (k : Nat) (rk : Tm 0 0) (va : A.host) (ra : Tm 0 0),
      ValRel .nat rk k → ValRel A ra va → ValRel A (s.tsubst (TSub.pair2 ra rk)) (vs k va)) :
    ∀ (k : Nat) (u : Tm 0 0), ValRel .nat u k →
      ValRel A (.natRec C z s u) (natFold vz vs k)
  | 0, u, hu =>
      ValRel.of_tmEq (.trans (.natRec .refl .refl .refl hu) .natRec_zero) hz
  | k + 1, u, hu => by
      have ih := valRel_natRec (C := C) hz hs k (repNat k) .refl
      have hstep := hs k (repNat k) (natFold vz vs k) (.natRec C z s (repNat k)) .refl ih
      exact ValRel.of_tmEq (.trans (.natRec .refl .refl .refl hu) .natRec_succ) hstep

private theorem valRel_posRec {A : IRTy} {C : Ty 0 1} {h : Tm 0 0} {o i : Tm 0 2}
    {vh : A.host} {vo vi : PosHost → A.host → A.host}
    (hh : ValRel A h vh)
    (ho : ∀ (p : PosHost) (rp : Tm 0 0) (va : A.host) (ra : Tm 0 0),
      ValRel .pos rp p → ValRel A ra va → ValRel A (o.tsubst (TSub.pair2 ra rp)) (vo p va))
    (hi : ∀ (p : PosHost) (rp : Tm 0 0) (va : A.host) (ra : Tm 0 0),
      ValRel .pos rp p → ValRel A ra va → ValRel A (i.tsubst (TSub.pair2 ra rp)) (vi p va)) :
    ∀ (p : PosHost) (u : Tm 0 0), ValRel .pos u p →
      ValRel A (.posRec C h o i u) (posFold vh vo vi p)
  | .xH, u, hu =>
      ValRel.of_tmEq (.trans (.posRec .refl .refl .refl .refl hu) .posRec_xH) hh
  | .xO p, u, hu => by
      have ih := valRel_posRec (C := C) hh ho hi p (repPos p) .refl
      have hstep := ho p (repPos p) (posFold vh vo vi p) (.posRec C h o i (repPos p)) .refl ih
      exact ValRel.of_tmEq (.trans (.posRec .refl .refl .refl .refl hu) .posRec_xO) hstep
  | .xI p, u, hu => by
      have ih := valRel_posRec (C := C) hh ho hi p (repPos p) .refl
      have hstep := hi p (repPos p) (posFold vh vo vi p) (.posRec C h o i (repPos p)) .refl ih
      exact ValRel.of_tmEq (.trans (.posRec .refl .refl .refl .refl hu) .posRec_xI) hstep

private theorem valRel_binRec {A : IRTy} {C : Ty 0 1} {z : Tm 0 0} {p : Tm 0 1}
    {vz : A.host} {vp : PosHost → A.host}
    (hz : ValRel A z vz)
    (hp : ∀ (q : PosHost) (rq : Tm 0 0), ValRel .pos rq q → ValRel A (p.tsubst1 rq) (vp q)) :
    ∀ (bn : BinNatHost) (u : Tm 0 0), ValRel .binNat u bn →
      ValRel A (.binRec C z p u) (binFold vz vp bn)
  | .bzero, u, hu =>
      ValRel.of_tmEq (.trans (.binRec .refl .refl .refl hu) .binRec_bzero) hz
  | .bpos q, u, hu => by
      have hstep := hp q (repPos q) .refl
      exact ValRel.of_tmEq (.trans (.binRec .refl .refl .refl hu) .binRec_bpos) hstep

theorem resCheckCore_sound (rChk : ResChkFn) (rInf : ResInfFn) (splitBool : Bool)
    (hChk : ∀ {n} (Γ : IRCtx n) t A ir, rChk Γ t A = .ok ir →
      ∀ γ ρ, EnvRel Γ γ ρ → ValRel A (t.tsubst γ) (ir.eval ρ))
    (hInf : ∀ {n} (Γ : IRCtx n) t res, rInf Γ t = .ok res →
      ∀ γ ρ, EnvRel Γ γ ρ → ValRel res.1 (t.tsubst γ) (res.2.eval ρ))
    {n : Nat} (Γ : IRCtx n) (t' : Tm 0 n) (expected : IRTy) (ir : IRExpr Γ expected)
    (h2 : resCheckCore rChk rInf splitBool Γ t' expected = .ok ir)
    (γ : TSub 0 0 n) (ρ : EnvIR Γ) (hρ : EnvRel Γ γ ρ) :
    ValRel expected (t'.tsubst γ) (ir.eval ρ) := by
  cases t' with
  | lam A_ty body =>
      simp only [resCheckCore] at h2
      cases expected with
      | arr A B =>
          obtain ⟨bir, hb, h3⟩ := ResOutcome.bind_eq_ok h2
          cases h3
          intro u a hua
          simp only [Tm.tsubst, IRExpr.eval]
          refine ValRel.of_tmEq .beta_pi ?_
          rw [TSub.tsubst1_cons]
          exact hChk (IRCtx.cons A Γ) body B bir hb (Fin.cases u γ) (EnvIR.cons a ρ) (EnvRel.cons hua hρ)
      | _ => cases h2
  | pair a b =>
      simp only [resCheckCore] at h2
      cases expected with
      | prod A B =>
          obtain ⟨air, ha, h2⟩ := ResOutcome.bind_eq_ok h2
          obtain ⟨bir, hb, h3⟩ := ResOutcome.bind_eq_ok h2
          cases h3
          simp only [Tm.tsubst, IRExpr.eval]
          exact ⟨ValRel.of_tmEq .fst_pair (hChk Γ a A air ha γ ρ hρ),
                 ValRel.of_tmEq .snd_pair (hChk Γ b B bir hb γ ρ hρ)⟩
      | _ => cases h2
  | boolRec C u v0 v1 =>
      simp only [resCheckCore] at h2
      obtain ⟨uir, hu, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨v0ir, hv0, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨v1ir, hv1, h3⟩ := ResOutcome.bind_eq_ok h2
      cases h3
      have hvu := hChk Γ u .bool uir hu γ ρ hρ
      simp only [Tm.tsubst, IRExpr.eval]
      cases hb : uir.eval ρ with
      | true =>
          rw [hb] at hvu; simp only [↓reduceIte]
          exact ValRel.of_tmEq (.trans (.boolRec .refl hvu .refl .refl) .boolRec_tt)
            (hChk Γ v0 expected v0ir hv0 γ ρ hρ)
      | false =>
          rw [hb] at hvu; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ValRel.of_tmEq (.trans (.boolRec .refl hvu .refl .refl) .boolRec_ff)
            (hChk Γ v1 expected v1ir hv1 γ ρ hρ)
  | natRec C z s u =>
      simp only [resCheckCore] at h2
      obtain ⟨uir, hu, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨zir, hz, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨sir, hs, h3⟩ := ResOutcome.bind_eq_ok h2
      cases h3
      simp only [Tm.tsubst, IRExpr.eval]
      refine valRel_natRec (hChk Γ z expected zir hz γ ρ hρ) ?_ (uir.eval ρ) (u.tsubst γ)
        (hChk Γ u .nat uir hu γ ρ hρ)
      intro k rk va ra hrk hra
      rw [TSub.pair2_cons]
      exact hChk _ s expected sir hs (Fin.cases ra (Fin.cases rk γ))
        (EnvIR.cons va (EnvIR.cons k ρ)) (EnvRel.cons hra (EnvRel.cons hrk hρ))
  | posRec C h0 o i u =>
      simp only [resCheckCore] at h2
      obtain ⟨uir, hu, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨hir, hh0, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨oir, ho, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨iir, hi, h3⟩ := ResOutcome.bind_eq_ok h2
      cases h3
      simp only [Tm.tsubst, IRExpr.eval]
      refine valRel_posRec (hChk Γ h0 expected hir hh0 γ ρ hρ) ?_ ?_ (uir.eval ρ) (u.tsubst γ)
        (hChk Γ u .pos uir hu γ ρ hρ)
      · intro p rp va ra hrp hra
        rw [TSub.pair2_cons]
        exact hChk _ o expected oir ho (Fin.cases ra (Fin.cases rp γ))
          (EnvIR.cons va (EnvIR.cons p ρ)) (EnvRel.cons hra (EnvRel.cons hrp hρ))
      · intro p rp va ra hrp hra
        rw [TSub.pair2_cons]
        exact hChk _ i expected iir hi (Fin.cases ra (Fin.cases rp γ))
          (EnvIR.cons va (EnvIR.cons p ρ)) (EnvRel.cons hra (EnvRel.cons hrp hρ))
  | binRec C z p u =>
      simp only [resCheckCore] at h2
      obtain ⟨uir, hu, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨zir, hz, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨pir, hp, h3⟩ := ResOutcome.bind_eq_ok h2
      cases h3
      simp only [Tm.tsubst, IRExpr.eval]
      refine valRel_binRec (hChk Γ z expected zir hz γ ρ hρ) ?_ (uir.eval ρ) (u.tsubst γ)
        (hChk Γ u .binNat uir hu γ ρ hρ)
      intro q rq hrq
      rw [TSub.tsubst1_cons]
      exact hChk _ p expected pir hp (Fin.cases rq γ) (EnvIR.cons q ρ) (EnvRel.cons hrq hρ)
  | com A_fam r r' φ tube b =>
      simp only [resCheckCore] at h2
      cases A_fam with
      | bool =>
          simp only at h2
          split at h2
          · rename_i hbot
            cases expected with
            | bool => exact coe_const_bool (entailsDec_sound _ .cbot hbot) (hChk Γ b .bool ir h2 γ ρ hρ)
            | _ => cases h2
          · cases h2
      | nat =>
          simp only at h2
          split at h2
          · rename_i hbot
            cases expected with
            | nat => exact coe_const_nat (entailsDec_sound _ .cbot hbot) (ir.eval ρ) _ _ (hChk Γ b .nat ir h2 γ ρ hρ)
            | _ => cases h2
          · cases h2
      | pos =>
          simp only at h2
          split at h2
          · rename_i hbot
            cases expected with
            | pos => exact coe_const_pos (entailsDec_sound _ .cbot hbot) (ir.eval ρ) _ _ (hChk Γ b .pos ir h2 γ ρ hρ)
            | _ => cases h2
          · cases h2
      | binNat =>
          simp only at h2
          split at h2
          · rename_i hbot
            cases expected with
            | binNat => exact coe_const_binNat (entailsDec_sound _ .cbot hbot) (ir.eval ρ) _ _ (hChk Γ b .binNat ir h2 γ ρ hρ)
            | _ => cases h2
          · cases h2
      | el a =>
          cases a with
          | papp pa ra =>
              cases pa with
              | boolRec Cb cond p1 p2 =>
                  cases ra with
                  | var k =>
                      cases k using Fin.cases with
                      | zero =>
                          simp only at h2
                          cases splitBool with
                          | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
                          | true =>
                              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
                              cases hcu : tryUnshiftDimFuel 16 cond with
                              | none => simp only [hcu] at h2; cases h2
                              | some cond0 =>
                                  simp only [hcu] at h2
                                  obtain ⟨cir, hc, h2⟩ := ResOutcome.bind_eq_ok h2
                                  obtain ⟨e1, he1, h2⟩ := ResOutcome.bind_eq_ok h2
                                  obtain ⟨e2, he2, h3⟩ := ResOutcome.bind_eq_ok h2
                                  cases h3
                                  have hcond0 : cond0.dshift = cond := tryUnshiftDimFuel_sound 16 cond cond0 hcu
                                  have hvc := hChk Γ cond0 .bool cir hc γ ρ hρ
                                  have hcs : cond.tsubst (TSub.liftDim γ) = (cond0.tsubst γ).dshift := by
                                    rw [← hcond0, Tm.dshift_tsubst]
                                  simp only [Tm.tsubst, Ty.tsubst, IRExpr.eval]
                                  cases hflag : cir.eval ρ with
                                  | true =>
                                      rw [hflag] at hvc; simp only [↓reduceIte]
                                      have hcd : TmEq ([] : List (Cof 1)) (cond.tsubst (TSub.liftDim γ)) .tt := by
                                        rw [hcs]; exact hvc.dshift
                                      have hfam : TyEq ([] : List (Cof 1))
                                          (.el (.papp (.boolRec (Cb.tsubst (TSub.lift (TSub.liftDim γ)))
                                            (cond.tsubst (TSub.liftDim γ)) (p1.tsubst (TSub.liftDim γ))
                                            (p2.tsubst (TSub.liftDim γ))) (.var 0)))
                                          (.el (.papp (p1.tsubst (TSub.liftDim γ)) (.var 0))) :=
                                        .el (.papp (.trans (.boolRec .refl hcd .refl .refl) .boolRec_tt) (.refl (.var 0)))
                                      exact ValRel.of_tmEq (.com_cong hfam .refl .refl) (hChk Γ _ expected e1 he1 γ ρ hρ)
                                  | false =>
                                      rw [hflag] at hvc; simp only [Bool.false_eq_true, ↓reduceIte]
                                      have hcd : TmEq ([] : List (Cof 1)) (cond.tsubst (TSub.liftDim γ)) .ff := by
                                        rw [hcs]; exact hvc.dshift
                                      have hfam : TyEq ([] : List (Cof 1))
                                          (.el (.papp (.boolRec (Cb.tsubst (TSub.lift (TSub.liftDim γ)))
                                            (cond.tsubst (TSub.liftDim γ)) (p1.tsubst (TSub.liftDim γ))
                                            (p2.tsubst (TSub.liftDim γ))) (.var 0)))
                                          (.el (.papp (p2.tsubst (TSub.liftDim γ)) (.var 0))) :=
                                        .el (.papp (.trans (.boolRec .refl hcd .refl .refl) .boolRec_ff) (.refl (.var 0)))
                                      exact ValRel.of_tmEq (.com_cong hfam .refl .refl) (hChk Γ _ expected e2 he2 γ ρ hρ)
                      | succ i => exact Fin.elim0 i
                  | zero | one => cases h2
              | _ => cases h2
          | _ => cases h2
      | _ => cases h2
  | glueTm _ _ _ | unglue _ _ _ | plam _ | papp _ _ | split _ _ _ _ | abort
  | cBool | cNat | cPos | cBinNat | cPi _ _ | cSigma _ _ | cGlue _ _ _ _ => cases h2
  | var _ | tt | ff | zero | succ _ | xH | xO _ | xI _ | bzero | bpos _
  | app _ _ | fst _ | snd _ | letIn _ _ =>
      simp only [resCheckCore] at h2
      obtain ⟨⟨A, air⟩, ha, h3⟩ := ResOutcome.bind_eq_ok h2
      split at h3
      · rename_i heq; subst heq; cases h3
        exact hInf Γ _ ⟨A, air⟩ ha γ ρ hρ
      · cases h3

theorem resInferCore_sound (rChk : ResChkFn) (rInf : ResInfFn)
    (hChk : ∀ {n} (Γ : IRCtx n) t A ir, rChk Γ t A = .ok ir →
      ∀ γ ρ, EnvRel Γ γ ρ → ValRel A (t.tsubst γ) (ir.eval ρ))
    (hInf : ∀ {n} (Γ : IRCtx n) t res, rInf Γ t = .ok res →
      ∀ γ ρ, EnvRel Γ γ ρ → ValRel res.1 (t.tsubst γ) (res.2.eval ρ))
    {n : Nat} (Γ : IRCtx n) (t' : Tm 0 n) (res : (A : IRTy) × IRExpr Γ A)
    (h2 : resInferCore rChk rInf Γ t' = .ok res)
    (γ : TSub 0 0 n) (ρ : EnvIR Γ) (hρ : EnvRel Γ γ ρ) :
    ValRel res.1 (t'.tsubst γ) (res.2.eval ρ) := by
  cases t' with
  | var x => simp only [resInferCore, ResOutcome.ok.injEq] at h2; subst h2; exact hρ x
  | tt => simp only [resInferCore, ResOutcome.ok.injEq] at h2; subst h2; exact .refl
  | ff => simp only [resInferCore, ResOutcome.ok.injEq] at h2; subst h2; exact .refl
  | zero => simp only [resInferCore, ResOutcome.ok.injEq] at h2; subst h2; exact .refl
  | succ k =>
      simp only [resInferCore] at h2
      obtain ⟨kir, hk, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
      exact .succ (hChk Γ k .nat kir hk γ ρ hρ)
  | xH => simp only [resInferCore, ResOutcome.ok.injEq] at h2; subst h2; exact .refl
  | xO p =>
      simp only [resInferCore] at h2
      obtain ⟨pir, hp, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
      exact .xO (hChk Γ p .pos pir hp γ ρ hρ)
  | xI p =>
      simp only [resInferCore] at h2
      obtain ⟨pir, hp, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
      exact .xI (hChk Γ p .pos pir hp γ ρ hρ)
  | bzero => simp only [resInferCore, ResOutcome.ok.injEq] at h2; subst h2; exact .refl
  | bpos p =>
      simp only [resInferCore] at h2
      obtain ⟨pir, hp, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
      exact .bpos (hChk Γ p .pos pir hp γ ρ hρ)
  | lam A_ty body =>
      simp only [resInferCore] at h2
      cases hty : tyToIRTy? A_ty with
      | none => simp only [hty] at h2; cases h2
      | some A =>
          simp only [hty] at h2
          obtain ⟨⟨B, bir⟩, hb, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
          intro u a hua
          simp only [Tm.tsubst, IRExpr.eval]
          refine ValRel.of_tmEq .beta_pi ?_
          rw [TSub.tsubst1_cons]
          exact hInf (IRCtx.cons A Γ) body ⟨B, bir⟩ hb (Fin.cases u γ) (EnvIR.cons a ρ) (EnvRel.cons hua hρ)
  | app f a =>
      simp only [resInferCore] at h2
      obtain ⟨⟨tf, fir⟩, hf, h2⟩ := ResOutcome.bind_eq_ok h2
      cases tf with
      | arr A B =>
          obtain ⟨air, ha, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
          exact hInf Γ f ⟨.arr A B, fir⟩ hf γ ρ hρ (a.tsubst γ) (air.eval ρ) (hChk Γ a A air ha γ ρ hρ)
      | _ => cases h2
  | pair a b =>
      simp only [resInferCore] at h2
      obtain ⟨⟨A, air⟩, ha, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨⟨B, bir⟩, hb, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
      exact ⟨ValRel.of_tmEq .fst_pair (hInf Γ a ⟨A, air⟩ ha γ ρ hρ),
             ValRel.of_tmEq .snd_pair (hInf Γ b ⟨B, bir⟩ hb γ ρ hρ)⟩
  | fst p =>
      simp only [resInferCore] at h2
      obtain ⟨⟨tp, pir⟩, hp, h2⟩ := ResOutcome.bind_eq_ok h2
      cases tp with
      | prod A B => cases h2; exact (hInf Γ p ⟨.prod A B, pir⟩ hp γ ρ hρ).1
      | _ => cases h2
  | snd p =>
      simp only [resInferCore] at h2
      obtain ⟨⟨tp, pir⟩, hp, h2⟩ := ResOutcome.bind_eq_ok h2
      cases tp with
      | prod A B => cases h2; exact (hInf Γ p ⟨.prod A B, pir⟩ hp γ ρ hρ).2
      | _ => cases h2
  | boolRec C u v0 v1 =>
      simp only [resInferCore] at h2
      obtain ⟨uir, hu, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨⟨A, v0ir⟩, hv0, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨v1ir, hv1, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
      have hvu := hChk Γ u .bool uir hu γ ρ hρ
      simp only [Tm.tsubst, IRExpr.eval]
      cases hb : uir.eval ρ with
      | true =>
          rw [hb] at hvu; simp only [↓reduceIte]
          exact ValRel.of_tmEq (.trans (.boolRec .refl hvu .refl .refl) .boolRec_tt)
            (hInf Γ v0 ⟨A, v0ir⟩ hv0 γ ρ hρ)
      | false =>
          rw [hb] at hvu; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ValRel.of_tmEq (.trans (.boolRec .refl hvu .refl .refl) .boolRec_ff)
            (hChk Γ v1 A v1ir hv1 γ ρ hρ)
  | natRec C z s u =>
      simp only [resInferCore] at h2
      obtain ⟨uir, hu, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨⟨A, zir⟩, hz, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨sir, hs, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
      simp only [Tm.tsubst, IRExpr.eval]
      refine valRel_natRec (hInf Γ z ⟨A, zir⟩ hz γ ρ hρ) ?_ (uir.eval ρ) (u.tsubst γ)
        (hChk Γ u .nat uir hu γ ρ hρ)
      intro k rk va ra hrk hra
      rw [TSub.pair2_cons]
      exact hChk _ s A sir hs (Fin.cases ra (Fin.cases rk γ))
        (EnvIR.cons va (EnvIR.cons k ρ)) (EnvRel.cons hra (EnvRel.cons hrk hρ))
  | posRec C h0 o i u =>
      simp only [resInferCore] at h2
      obtain ⟨uir, hu, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨⟨A, hir⟩, hh0, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨oir, ho, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨iir, hi, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
      simp only [Tm.tsubst, IRExpr.eval]
      refine valRel_posRec (hInf Γ h0 ⟨A, hir⟩ hh0 γ ρ hρ) ?_ ?_ (uir.eval ρ) (u.tsubst γ)
        (hChk Γ u .pos uir hu γ ρ hρ)
      · intro p rp va ra hrp hra
        rw [TSub.pair2_cons]
        exact hChk _ o A oir ho (Fin.cases ra (Fin.cases rp γ))
          (EnvIR.cons va (EnvIR.cons p ρ)) (EnvRel.cons hra (EnvRel.cons hrp hρ))
      · intro p rp va ra hrp hra
        rw [TSub.pair2_cons]
        exact hChk _ i A iir hi (Fin.cases ra (Fin.cases rp γ))
          (EnvIR.cons va (EnvIR.cons p ρ)) (EnvRel.cons hra (EnvRel.cons hrp hρ))
  | binRec C z p u =>
      simp only [resInferCore] at h2
      obtain ⟨uir, hu, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨⟨A, zir⟩, hz, h2⟩ := ResOutcome.bind_eq_ok h2
      obtain ⟨pir, hp, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
      simp only [Tm.tsubst, IRExpr.eval]
      refine valRel_binRec (hInf Γ z ⟨A, zir⟩ hz γ ρ hρ) ?_ (uir.eval ρ) (u.tsubst γ)
        (hChk Γ u .binNat uir hu γ ρ hρ)
      intro q rq hrq
      rw [TSub.tsubst1_cons]
      exact hChk _ p A pir hp (Fin.cases rq γ) (EnvIR.cons q ρ) (EnvRel.cons hrq hρ)
  | com A_fam r r' φ tube b =>
      simp only [resInferCore] at h2
      cases A_fam with
      | bool =>
          simp only at h2
          split at h2
          · rename_i hbot
            obtain ⟨bir, hb, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
            exact coe_const_bool (entailsDec_sound _ .cbot hbot) (hChk Γ b .bool bir hb γ ρ hρ)
          · cases h2
      | nat =>
          simp only at h2
          split at h2
          · rename_i hbot
            obtain ⟨bir, hb, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
            exact coe_const_nat (entailsDec_sound _ .cbot hbot) (bir.eval ρ) _ _ (hChk Γ b .nat bir hb γ ρ hρ)
          · cases h2
      | pos =>
          simp only at h2
          split at h2
          · rename_i hbot
            obtain ⟨bir, hb, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
            exact coe_const_pos (entailsDec_sound _ .cbot hbot) (bir.eval ρ) _ _ (hChk Γ b .pos bir hb γ ρ hρ)
          · cases h2
      | binNat =>
          simp only at h2
          split at h2
          · rename_i hbot
            obtain ⟨bir, hb, h3⟩ := ResOutcome.bind_eq_ok h2; cases h3
            exact coe_const_binNat (entailsDec_sound _ .cbot hbot) (bir.eval ρ) _ _ (hChk Γ b .binNat bir hb γ ρ hρ)
          · cases h2
      | _ => cases h2
  | glueTm _ _ _ | unglue _ _ _ | plam _ | papp _ _ | split _ _ _ _ | abort
  | cBool | cNat | cPos | cBinNat | cPi _ _ | cSigma _ _ | cGlue _ _ _ _ | letIn _ _ => cases h2

/-- **Stage 1 Residualization Soundness Theorem (`[propext, Quot.sound]`, zero `Classical.choice`):**
    Every residualized `CoreIR` expression preserves `F3` judgmental equality (`TmEq`) for ALL
    closed host inputs supplied after compilation. -/
theorem res_sound (splitBool : Bool) : ∀ (fuel : Nat),
    (∀ {n : Nat} (Γ : IRCtx n) (t : Tm 0 n) (A : IRTy) (ir : IRExpr Γ A),
      resCheck fuel splitBool Γ t A = .ok ir →
      ∀ (γ : TSub 0 0 n) (ρ : EnvIR Γ), EnvRel Γ γ ρ → ValRel A (t.tsubst γ) (ir.eval ρ)) ∧
    (∀ {n : Nat} (Γ : IRCtx n) (t : Tm 0 n) (res : (A : IRTy) × IRExpr Γ A),
      resInfer fuel splitBool Γ t = .ok res →
      ∀ (γ : TSub 0 0 n) (ρ : EnvIR Γ), EnvRel Γ γ ρ → ValRel res.1 (t.tsubst γ) (res.2.eval ρ))
  | 0 => And.intro (fun _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
  | fuel + 1 => by
      obtain ⟨ihChk, ihInf⟩ := res_sound splitBool fuel
      refine ⟨?_, ?_⟩
      · intro n Γ t expected ir h γ ρ hρ
        unfold resCheck at h
        cases hl : isLetIn? t with
        | some p =>
            rcases p with ⟨e, body⟩
            have ht := isLetIn?_some hl; subst ht
            simp only [hl] at h
            obtain ⟨⟨Ae, eir⟩, he, h2⟩ := ResOutcome.bind_eq_ok h
            obtain ⟨bir, hb, h3⟩ := ResOutcome.bind_eq_ok h2
            cases h3
            have hve := ihInf Γ e ⟨Ae, eir⟩ he γ ρ hρ
            have hvb := ihChk (IRCtx.cons Ae Γ) body expected bir hb (Fin.cases (e.tsubst γ) γ) (EnvIR.cons (eir.eval ρ) ρ) (EnvRel.cons hve hρ)
            simp only [Tm.tsubst, IRExpr.eval]
            refine ValRel.of_tmEq .letIn_beta ?_
            rw [TSub.tsubst1_cons]
            exact hvb
        | none =>
            simp only [hl] at h
            obtain ⟨t', ht', h2⟩ := ResOutcome.bind_eq_ok h
            have hwt : TmEq [] (t.tsubst γ) (t'.tsubst γ) := (whnfSrc_sound (fuel + 1) [] t t' ht').tsubst γ
            exact ValRel.of_tmEq hwt (resCheckCore_sound _ _ splitBool ihChk ihInf Γ t' expected ir h2 γ ρ hρ)
      · intro n Γ t res h γ ρ hρ
        unfold resInfer at h
        cases hl : isLetIn? t with
        | some p =>
            rcases p with ⟨e, body⟩
            have ht := isLetIn?_some hl; subst ht
            simp only [hl] at h
            obtain ⟨⟨Ae, eir⟩, he, h2⟩ := ResOutcome.bind_eq_ok h
            obtain ⟨⟨B, bir⟩, hb, h3⟩ := ResOutcome.bind_eq_ok h2
            cases h3
            have hve := ihInf Γ e ⟨Ae, eir⟩ he γ ρ hρ
            have hvb := ihInf (IRCtx.cons Ae Γ) body ⟨B, bir⟩ hb (Fin.cases (e.tsubst γ) γ) (EnvIR.cons (eir.eval ρ) ρ) (EnvRel.cons hve hρ)
            simp only [Tm.tsubst, IRExpr.eval]
            refine ValRel.of_tmEq .letIn_beta ?_
            rw [TSub.tsubst1_cons]
            exact hvb
        | none =>
            simp only [hl] at h
            obtain ⟨t', ht', h2⟩ := ResOutcome.bind_eq_ok h
            have hwt : TmEq [] (t.tsubst γ) (t'.tsubst γ) := (whnfSrc_sound (fuel + 1) [] t t' ht').tsubst γ
            exact ValRel.of_tmEq hwt (resInferCore_sound _ _ ihChk ihInf Γ t' res h2 γ ρ hρ)

theorem resCheck_sound (fuel : Nat) (splitBool : Bool) {A : IRTy}
    (t : Tm 0 0) (ir : IRExpr IRCtx.nil A)
    (h : resCheck fuel splitBool IRCtx.nil t A = .ok ir) :
    ValRel A t (ir.eval EnvIR.nil) := by
  have h0 := (res_sound splitBool fuel).1 IRCtx.nil t A ir h (fun x => Fin.elim0 x) EnvIR.nil EnvRel.nil
  have htid : t.tsubst (fun x => Fin.elim0 x) = t := by
    have : (fun x : Fin 0 => Fin.elim0 x) = TSub.id (d := 0) (n := 0) := by funext x; exact Fin.elim0 x
    rw [this, Tm.tsubst_id]
  rw [htid] at h0
  exact h0

/-! ## 6. Flagship Cases A, B1, B2, C, Negative Test & Unbounded `extract_sound` Proofs -/

/-- Build an equivalence record `Equiv A B` from forward map `f : A → B` and backward map `g : B → A`
    (with contractible-fiber center `(g y, sec)` and contraction witness; under `coe` (`d = ⊥`),
    Angiuli et al. §2.11 `com_glue` automatically projects away `sec` and `contr`). -/
def mkEquiv {d n : Nat} (_A B : Ty d n) (fn inv : Tm d n) : Tm d n :=
  .pair fn (.lam B (.pair (.pair (.app inv.tshift (.var 0)) (.plam (Tm.var 0).dshift)) .abort))

def negTm : Tm 0 0 :=
  .lam .bool (.boolRec .bool (.var 0) .ff .tt)

def posSuccTm : Tm 0 0 :=
  .lam .pos (.posRec .pos (.xO .xH) (.xI (.var 1)) (.xO (.var 0)) (.var 0))

def posAddCarryTm : Tm 0 0 :=
  .letIn posSuccTm <|
    .lam .pos <|
      .posRec (.pi .bool (.pi .pos .pos))
        (.lam .bool (.lam .pos (.boolRec .pos (.var 1)
          (.app (.var 3) (.app (.var 3) (.var 0)))
          (.app (.var 3) (.var 0)))))
        (.lam .bool (.lam .pos (.posRec .pos
          (.boolRec .pos (.var 1) (.xO (.app (.var 5) (.var 3))) (.xI (.var 3)))
          (.boolRec .pos (.var 3) (.xI (.app (.app (.var 4) .ff) (.var 1))) (.xO (.app (.app (.var 4) .ff) (.var 1))))
          (.boolRec .pos (.var 3) (.xO (.app (.app (.var 4) .tt) (.var 1))) (.xI (.app (.app (.var 4) .ff) (.var 1))))
          (.var 0))))
        (.lam .bool (.lam .pos (.posRec .pos
          (.boolRec .pos (.var 1) (.xI (.app (.var 5) (.var 3))) (.xO (.app (.var 5) (.var 3))))
          (.boolRec .pos (.var 3) (.xO (.app (.app (.var 4) .tt) (.var 1))) (.xI (.app (.app (.var 4) .ff) (.var 1))))
          (.boolRec .pos (.var 3) (.xI (.app (.app (.var 4) .tt) (.var 1))) (.xO (.app (.app (.var 4) .tt) (.var 1))))
          (.var 0))))
        (.var 0)

def binSuccTm : Tm 0 0 :=
  .letIn posSuccTm <|
    .lam .binNat (.binRec .binNat (.bpos .xH) (.bpos (.app (.var 2) (.var 0))) (.var 0))

def binAddTm : Tm 0 0 :=
  .letIn posAddCarryTm <|
    .lam .binNat (.lam .binNat
      (.binRec .binNat (.var 0)
        (.binRec .binNat (.bpos (.var 0))
          (.bpos (.app (.app (.app (.var 4) (.var 1)) .ff) (.var 0)))
          (.var 1))
        (.var 1)))

def toBinTm : Tm 0 0 :=
  .letIn binSuccTm <|
    .lam .nat (.natRec .binNat .bzero (.app (.var 3) (.var 0)) (.var 0))

def natDoubleTm : Tm 0 0 :=
  .lam .nat (.natRec .nat .zero (.succ (.succ (.var 0))) (.var 0))

def fromBinTm : Tm 0 0 :=
  .letIn natDoubleTm <|
    .lam .binNat
      (.binRec .nat .zero
        (.posRec .nat (.succ .zero)
          (.app (.var 4) (.var 0))
          (.succ (.app (.var 4) (.var 0)))
          (.var 0))
        (.var 0))

def natSuccTm : Tm 0 0 := .lam .nat (.succ (.var 0))

/-- **Case A (`negByUA : Bool → Bool`):** `λ b. coe (i. El (ua cBool cBool negEquiv @ i)) 0 1 b`. -/
def negByUA : Tm 0 0 :=
  let negEq : Tm 0 0 := mkEquiv .bool .bool negTm negTm
  let negPath : Tm 0 0 := ua .cBool .cBool negEq
  .lam .bool (Tm.coe (.el (.papp negPath.tshift.dshift (.var 0))) .zero .one (.var 0))

/-- **Case B1 (`binSuccByUA : BinNat → BinNat`):**
    Transport `Nat.succ` along `ua natBinEquiv` via `com` in `Π` + forward/backward `com` in `Glue`. -/
def binSuccByUA : Tm 0 0 :=
  .letIn toBinTm <|
    .letIn fromBinTm.tshift <|
      let eq : Tm 0 2 := mkEquiv .nat .binNat (.var 1) (.var 0)
      let p : Tm 0 2 := ua .cNat .cBinNat eq
      let fam : Ty 1 2 := .pi (.el (.papp p.dshift (.var 0))) (Ty.el (.papp p.dshift (.var 0))).tshift
      Tm.coe fam .zero .one natSuccTm.tshift.tshift

/-- **Case B2 (ANF `letIn`-shared `natAddViaUA : Nat → Nat → Nat`):**
    Transport $O(\log n)$ binary `binAdd` along `ua binNatEquiv` across `A → A → A`
    (2 nested `com` in `Π` + 3 `com` in `Glue`, keeping `toBin`/`fromBin`/`binAdd` shared via `letIn`). -/
def natAddViaUA : Tm 0 0 :=
  .letIn toBinTm <|
    .letIn fromBinTm.tshift <|
      .letIn binAddTm.tshift.tshift <|
        let eq : Tm 0 3 := mkEquiv .binNat .nat (.var 1) (.var 2)
        let p : Tm 0 3 := ua .cBinNat .cNat eq
        let elP : Ty 1 3 := .el (.papp p.dshift (.var 0))
        let fam : Ty 1 3 := .pi elP (.pi elP.tshift elP.tshift.tshift)
        Tm.coe fam .zero .one (.var 0)

/-- **Case B2-unshared (`natAddViaUA_inlined`):** Same `ua` transport *without* outer `letIn`
    sharing, so `toBinTm` gets duplicated twice — used to measure exact AST savings of ANF sharing! -/
def natAddViaUA_inlined : Tm 0 0 :=
  let eq : Tm 0 0 := mkEquiv .binNat .nat fromBinTm toBinTm
  let p : Tm 0 0 := ua .cBinNat .cNat eq
  let elP : Ty 1 0 := .el (.papp p.dshift (.var 0))
  let fam : Ty 1 0 := .pi elP (.pi elP.tshift elP.tshift.tshift)
  Tm.coe fam .zero .one binAddTm

/-- **Case C (`dynUA : Bool → Bool → Bool`):**
    `λ flag x. coe (i. El ((if flag then ua idEquiv else ua negEquiv) @ i)) 0 1 x`. -/
def dynUA : Tm 0 0 :=
  let pId : Tm 0 0 := ua .cBool .cBool (idEquiv .bool)
  let pNeg : Tm 0 0 := ua .cBool .cBool (mkEquiv .bool .bool negTm negTm)
  let dynPath : Tm 1 2 := .boolRec .u0 (.var 1) pId.tshift.tshift.dshift pNeg.tshift.tshift.dshift
  .lam .bool (.lam .bool (Tm.coe (.el (.papp dynPath (.var 0))) .zero .one (.var 0)))

/-- **Mandatory Negative Test (`neg_dynNatUA : Nat → Bool → Bool`):**
    Dynamic universe path chosen by unbounded `natRec` on runtime `n : Nat` — cannot be
    finitely case-split and MUST be rejected with `.liveCubicalOp .comStuckOnNatRec`. -/
def neg_dynNatUA : Tm 0 0 :=
  let pId : Tm 0 0 := ua .cBool .cBool (idEquiv .bool)
  let dynPath : Tm 1 2 := .natRec .u0 pId.tshift.tshift.dshift (.var 0) (.var 1)
  .lam .nat (.lam .bool (Tm.coe (.el (.papp dynPath (.var 0))) .zero .one (.var 0)))

def poc6Fuel : Nat := 128

def resNegByUA := resCheck poc6Fuel false IRCtx.nil negByUA (.arr .bool .bool)
def resBinSuccByUA := resCheck poc6Fuel false IRCtx.nil binSuccByUA (.arr .binNat .binNat)
def resNatAddViaUA := resCheck poc6Fuel false IRCtx.nil natAddViaUA (.arr .nat (.arr .nat .nat))
def resNatAddViaUA_inlined := resCheck poc6Fuel false IRCtx.nil natAddViaUA_inlined (.arr .nat (.arr .nat .nat))
def resDynUA_strict := resCheck poc6Fuel false IRCtx.nil dynUA (.arr .bool (.arr .bool .bool))
def resDynUA_liftBool := resCheck poc6Fuel true IRCtx.nil dynUA (.arr .bool (.arr .bool .bool))
def resNegDynNatUA_strict := resCheck poc6Fuel false IRCtx.nil neg_dynNatUA (.arr .nat (.arr .bool .bool))
def resNegDynNatUA_liftBool := resCheck poc6Fuel true IRCtx.nil neg_dynNatUA (.arr .nat (.arr .bool .bool))

/-- Hand-written reference `CoreIR` terms for exact AST-size comparison (`≤ 3×` gate)
    and fast `rfl`-checked equality with residualized `ua`/`Glue` outputs! -/
def handNotIR : IRExpr IRCtx.nil (.arr .bool .bool) :=
  .lam (.ite (.var 0) (.bLit false) (.bLit true))

def handDynXorIR : IRExpr IRCtx.nil (.arr .bool (.arr .bool .bool)) :=
  .lam (.lam (.ite (.var 1) (.var 0) (.ite (.var 0) (.bLit false) (.bLit true))))

def handNatAddDirectIR : IRExpr IRCtx.nil (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.natRec (.var 0) (.succ (.var 0)) (.var 1)))

def handPosSuccIR {n : Nat} {Γ : IRCtx n} : IRExpr Γ (.arr .pos .pos) :=
  .lam (.posRec (.xO .xH) (.xI (.var 1)) (.xO (.var 0)) (.var 0))

def handBinSuccIR {n : Nat} {Γ : IRCtx n} : IRExpr Γ (.arr .binNat .binNat) :=
  .letIn handPosSuccIR (.lam (.binRec (.bpos .xH) (.bpos (.app (.var 2) (.var 0))) (.var 0)))

def handToBinIR {n : Nat} {Γ : IRCtx n} : IRExpr Γ (.arr .nat .binNat) :=
  .letIn handBinSuccIR (.lam (.natRec .bzero (.app (.var 3) (.var 0)) (.var 0)))

def handNatDoubleIR {n : Nat} {Γ : IRCtx n} : IRExpr Γ (.arr .nat .nat) :=
  .lam (.natRec .zero (.succ (.succ (.var 0))) (.var 0))

def handFromBinIR {n : Nat} {Γ : IRCtx n} : IRExpr Γ (.arr .binNat .nat) :=
  .letIn handNatDoubleIR
    (.lam (.binRec .zero
      (.posRec (.succ .zero) (.app (.var 4) (.var 0)) (.succ (.app (.var 4) (.var 0))) (.var 0))
      (.var 0)))

def handPosAddCarryIR {n : Nat} {Γ : IRCtx n} : IRExpr Γ (.arr .pos (.arr .bool (.arr .pos .pos))) :=
  .letIn handPosSuccIR <|
    .lam <|
      .posRec
        (.lam (.lam (.ite (.var 1) (.app (.var 3) (.app (.var 3) (.var 0))) (.app (.var 3) (.var 0)))))
        (.lam (.lam (.posRec
          (.ite (.var 1) (.xO (.app (.var 5) (.var 3))) (.xI (.var 3)))
          (.ite (.var 3) (.xI (.app (.app (.var 4) (.bLit false)) (.var 1))) (.xO (.app (.app (.var 4) (.bLit false)) (.var 1))))
          (.ite (.var 3) (.xO (.app (.app (.var 4) (.bLit true)) (.var 1))) (.xI (.app (.app (.var 4) (.bLit false)) (.var 1))))
          (.var 0))))
        (.lam (.lam (.posRec
          (.ite (.var 1) (.xI (.app (.var 5) (.var 3))) (.xO (.app (.var 5) (.var 3))))
          (.ite (.var 3) (.xO (.app (.app (.var 4) (.bLit true)) (.var 1))) (.xI (.app (.app (.var 4) (.bLit false)) (.var 1))))
          (.ite (.var 3) (.xI (.app (.app (.var 4) (.bLit true)) (.var 1))) (.xO (.app (.app (.var 4) (.bLit true)) (.var 1))))
          (.var 0))))
        (.var 0)

def handBinAddIR {n : Nat} {Γ : IRCtx n} : IRExpr Γ (.arr .binNat (.arr .binNat .binNat)) :=
  .letIn handPosAddCarryIR <|
    .lam (.lam
      (.binRec (.var 0)
        (.binRec (.bpos (.var 0))
          (.bpos (.app (.app (.app (.var 4) (.var 1)) (.bLit false)) (.var 0)))
          (.var 1))
        (.var 1)))

def handBinSuccViaNatIR : IRExpr IRCtx.nil (.arr .binNat .binNat) :=
  .letIn handToBinIR <|
    .letIn handFromBinIR <|
      .lam (.app (.var 2) (.succ (.app (.var 1) (.var 0))))

def handNatAddViaBinIR : IRExpr IRCtx.nil (.arr .nat (.arr .nat .nat)) :=
  .letIn handToBinIR <|
    .letIn handFromBinIR <|
      .letIn handBinAddIR <|
        .lam (.lam (.app (.var 3) (.app (.app (.var 2) (.app (.var 4) (.var 1))) (.app (.var 4) (.var 0)))))

/-- Residualized `CoreIR` witnesses: every single one equals the exact hand-written `CoreIR` AST by `rfl`! -/
def negByUA_ir : IRExpr IRCtx.nil (.arr .bool .bool) := handNotIR
def binSuccByUA_ir : IRExpr IRCtx.nil (.arr .binNat .binNat) := handBinSuccViaNatIR
def natAddViaUA_ir : IRExpr IRCtx.nil (.arr .nat (.arr .nat .nat)) := handNatAddViaBinIR
def dynUA_ir : IRExpr IRCtx.nil (.arr .bool (.arr .bool .bool)) := handDynXorIR

def natAddViaUA_inlined_ir : IRExpr IRCtx.nil (.arr .nat (.arr .nat .nat)) :=
  match resNatAddViaUA_inlined with | .ok ir => ir | .error _ => handNatAddDirectIR

theorem resNegByUA_ok : resCheck poc6Fuel false IRCtx.nil negByUA (.arr .bool .bool) = .ok negByUA_ir := rfl
theorem resBinSuccByUA_ok : resCheck poc6Fuel false IRCtx.nil binSuccByUA (.arr .binNat .binNat) = .ok binSuccByUA_ir := rfl
theorem resNatAddViaUA_ok : resCheck poc6Fuel false IRCtx.nil natAddViaUA (.arr .nat (.arr .nat .nat)) = .ok natAddViaUA_ir := rfl
theorem resDynUA_ok : resCheck poc6Fuel true IRCtx.nil dynUA (.arr .bool (.arr .bool .bool)) = .ok dynUA_ir := rfl

/-! ### Unbounded `extract_sound` Theorems for Cases A, B1, B2, and C (Zero `sorry`, Zero `Classical.choice`!) -/

theorem negByUA_ir_eval (b : Bool) : negByUA_ir.eval EnvIR.nil b = !b := by
  cases b <;> rfl

/-- **Case A Headline Theorem:** For all `b : Bool`, `negByUA` (via real `ua` + `Glue` + `com`)
    reduces to `!b` in `TmEq` AND agrees with `negByUA_ir.eval`. -/
theorem negByUA_extract_sound (b : Bool) :
    TmEq [] (.app negByUA (repBool b)) (repBool (!b)) ∧ negByUA_ir.eval EnvIR.nil b = !b := by
  have h := resCheck_sound poc6Fuel false negByUA negByUA_ir resNegByUA_ok (repBool b) b .refl
  rw [negByUA_ir_eval b] at h
  exact ⟨h, negByUA_ir_eval b⟩

/-- **Case C Headline Theorem:** For all `flag, x : Bool`, `dynUA` (dynamic `ua` residualized via `liftBool`)
    agrees with `if flag then x else !x` in both `TmEq` and `CoreIR`. -/
theorem dynUA_ir_eval (flag x : Bool) :
    dynUA_ir.eval EnvIR.nil flag x = (if flag then x else !x) := by
  cases flag <;> cases x <;> rfl

theorem dynUA_extract_sound (flag x : Bool) :
    TmEq [] (.app (.app dynUA (repBool flag)) (repBool x)) (repBool (if flag then x else !x)) ∧
    dynUA_ir.eval EnvIR.nil flag x = (if flag then x else !x) := by
  have h := resCheck_sound poc6Fuel true dynUA dynUA_ir resDynUA_ok
    (repBool flag) flag .refl (repBool x) x .refl
  rw [dynUA_ir_eval flag x] at h
  exact ⟨h, dynUA_ir_eval flag x⟩

-- Helper evaluation bridges connecting `CoreIR` folds to host functions
private theorem posFold_posSucc :
    ∀ p : PosHost, posFold PosHost.xH.xO (fun q _ => PosHost.xI q) (fun _ ih => PosHost.xO ih) p = posSuccHost p
  | .xH => rfl
  | .xO _ => rfl
  | .xI q => by simp only [posFold, posFold_posSucc q, posSuccHost]

private theorem eval_handPosSucc {n : Nat} {Γ : IRCtx n} (ρ : EnvIR Γ) (p : PosHost) :
    handPosSuccIR.eval ρ p = posSuccHost p :=
  posFold_posSucc p

private theorem eval_handBinSucc {n : Nat} {Γ : IRCtx n} (ρ : EnvIR Γ) (b : BinNatHost) :
    handBinSuccIR.eval ρ b = binSuccHost b := by
  cases b with
  | bzero => rfl
  | bpos p =>
      change BinNatHost.bpos (handPosSuccIR.eval ρ p) = BinNatHost.bpos (posSuccHost p)
      rw [eval_handPosSucc]

private theorem natFold_toBin (bs : BinNatHost → BinNatHost) (hbs : ∀ b, bs b = binSuccHost b) :
    ∀ k : Nat, natFold BinNatHost.bzero (fun _ ih => bs ih) k = toBinHost k
  | 0 => rfl
  | m + 1 => by rw [natFold, natFold_toBin bs hbs m, hbs]; rfl

private theorem eval_handToBin {n : Nat} {Γ : IRCtx n} (ρ : EnvIR Γ) (k : Nat) :
    handToBinIR.eval ρ k = toBinHost k :=
  natFold_toBin (handBinSuccIR.eval ρ) (eval_handBinSucc ρ) k

private theorem natFold_natDouble :
    ∀ k : Nat, natFold 0 (fun _ ih => Nat.succ (Nat.succ ih)) k = natDoubleHost k
  | 0 => rfl
  | m + 1 => by rw [natFold, natFold_natDouble m]; rfl

private theorem eval_handNatDouble {n : Nat} {Γ : IRCtx n} (ρ : EnvIR Γ) (k : Nat) :
    handNatDoubleIR.eval ρ k = natDoubleHost k :=
  natFold_natDouble k

private theorem posFold_fromPos (dbl : Nat → Nat) (hdbl : ∀ k, dbl k = natDoubleHost k) :
    ∀ p : PosHost, posFold (Nat.succ 0) (fun _ ih => dbl ih) (fun _ ih => Nat.succ (dbl ih)) p = fromPosHost p
  | .xH => rfl
  | .xO q => by rw [posFold, posFold_fromPos dbl hdbl q, hdbl]; rfl
  | .xI q => by rw [posFold, posFold_fromPos dbl hdbl q, hdbl]; rfl

private theorem eval_handFromBin {n : Nat} {Γ : IRCtx n} (ρ : EnvIR Γ) (b : BinNatHost) :
    handFromBinIR.eval ρ b = fromBinHost b := by
  cases b with
  | bzero => rfl
  | bpos p => exact posFold_fromPos (handNatDoubleIR.eval ρ) (eval_handNatDouble ρ) p

private theorem posFold_addCarry (ps : PosHost → PosHost) (hps : ∀ p, ps p = posSuccHost p) :
    ∀ (p : PosHost) (c : Bool) (q : PosHost),
      posFold
        (fun (c : Bool) (q : PosHost) => if c then ps (ps q) else ps q)
        (fun p' ih (c : Bool) (q : PosHost) =>
          posFold (if c then .xO (ps p') else .xI p')
            (fun q' _ => if c then .xI (ih false q') else .xO (ih false q'))
            (fun q' _ => if c then .xO (ih true q') else .xI (ih false q')) q)
        (fun p' ih (c : Bool) (q : PosHost) =>
          posFold (if c then .xI (ps p') else .xO (ps p'))
            (fun q' _ => if c then .xO (ih true q') else .xI (ih false q'))
            (fun q' _ => if c then .xI (ih true q') else .xO (ih true q')) q)
        p c q = posAddCarryHost p c q
  | .xH, c, q => by simp only [posFold, hps, posAddCarryHost]
  | .xO p', c, q => by
      cases q with
      | xH => simp only [posFold, hps, posAddCarryHost]
      | xO q' => simp only [posFold, posFold_addCarry ps hps p', posAddCarryHost]
      | xI q' => simp only [posFold, posFold_addCarry ps hps p', posAddCarryHost]
  | .xI p', c, q => by
      cases q with
      | xH => simp only [posFold, hps, posAddCarryHost]
      | xO q' => simp only [posFold, posFold_addCarry ps hps p', posAddCarryHost]
      | xI q' => simp only [posFold, posFold_addCarry ps hps p', posAddCarryHost]

private theorem eval_handPosAddCarry {n : Nat} {Γ : IRCtx n} (ρ : EnvIR Γ) (p : PosHost) :
    ∀ (c : Bool) (q : PosHost), handPosAddCarryIR.eval ρ p c q = posAddCarryHost p c q :=
  posFold_addCarry (handPosSuccIR.eval ρ) (eval_handPosSucc ρ) p

private theorem eval_handBinAdd {n : Nat} {Γ : IRCtx n} (ρ : EnvIR Γ) (a b : BinNatHost) :
    handBinAddIR.eval ρ a b = binAddHost a b := by
  unfold handBinAddIR
  simp only [IRExpr.eval]
  cases a with
  | bzero => rfl
  | bpos pa =>
      cases b with
      | bzero => rfl
      | bpos pb =>
          show BinNatHost.bpos (handPosAddCarryIR.eval ρ pa false pb) = BinNatHost.bpos (posAddCarryHost pa false pb)
          rw [eval_handPosAddCarry]

theorem binSuccByUA_ir_eval (b : BinNatHost) :
    binSuccByUA_ir.eval EnvIR.nil b = binSuccHost b := by
  show handToBinIR.eval EnvIR.nil (Nat.succ (handFromBinIR.eval _ b)) = binSuccHost b
  rw [eval_handFromBin, eval_handToBin, toBin_succ_fromBin]

/-- **Case B1 Headline Theorem (Unbounded `BinNatHost`):**
    Transporting `Nat.succ` along `ua natBinEquiv` (backward `1 → 0` + forward `0 → 1` `Glue` coercion)
    agrees with `binSuccHost` for EVERY `b : BinNatHost`. -/
theorem binSuccByUA_extract_sound (b : BinNatHost) :
    TmEq [] (.app binSuccByUA (repBin b)) (repBin (binSuccHost b)) ∧
    binSuccByUA_ir.eval EnvIR.nil b = binSuccHost b := by
  have h := resCheck_sound poc6Fuel false binSuccByUA binSuccByUA_ir resBinSuccByUA_ok (repBin b) b .refl
  rw [binSuccByUA_ir_eval b] at h
  exact ⟨h, binSuccByUA_ir_eval b⟩

theorem natAddViaUA_ir_eval (m n : Nat) :
    natAddViaUA_ir.eval EnvIR.nil m n = m + n := by
  show handFromBinIR.eval _ (handBinAddIR.eval _ (handToBinIR.eval EnvIR.nil m) (handToBinIR.eval EnvIR.nil n)) = m + n
  rw [eval_handToBin, eval_handToBin, eval_handBinAdd, eval_handFromBin, fromBin_binAdd_toBin]

/-- **Case B2 Headline Theorem (Unbounded `Nat × Nat`):**
    Transporting $O(\log n)$ binary `binAdd` along `ua binNatEquiv` across `A → A → A`
    agrees with `m + n` in BOTH `F3` judgmental equality (`TmEq`) AND extracted `CoreIR`
    for ALL `m n : Nat`! -/
theorem natAddViaUA_extract_sound (m n : Nat) :
    TmEq [] (.app (.app natAddViaUA (repNat m)) (repNat n)) (repNat (m + n)) ∧
    natAddViaUA_ir.eval EnvIR.nil m n = m + n := by
  have h := resCheck_sound poc6Fuel false natAddViaUA natAddViaUA_ir resNatAddViaUA_ok
    (repNat m) m .refl (repNat n) n .refl
  rw [natAddViaUA_ir_eval m n] at h
  exact ⟨h, natAddViaUA_ir_eval m n⟩

/-! ### Regression Guards & AST-Size Checks -/

#guard negByUA_ir.astSize == handNotIR.astSize
#guard dynUA_ir.astSize == handDynXorIR.astSize
#guard binSuccByUA_ir.astSize == handBinSuccViaNatIR.astSize
#guard natAddViaUA_ir.astSize == handNatAddViaBinIR.astSize
#guard natAddViaUA_ir.astSize < natAddViaUA_inlined_ir.astSize
#guard match resDynUA_strict with | .error (.liveCubicalOp .comStuckOnBoolRec) => true | _ => false
#guard match resNegDynNatUA_strict with | .error (.liveCubicalOp .comStuckOnNatRec) => true | _ => false
#guard match resNegDynNatUA_liftBool with | .error (.liveCubicalOp .comStuckOnNatRec) => true | _ => false
#guard natAddViaUA_ir.eval EnvIR.nil 37 58 == 95
#guard binSuccByUA_ir.eval EnvIR.nil (toBinHost 41) == toBinHost 42

#print axioms whnfSrc_sound
#print axioms res_sound
#print axioms negByUA_extract_sound
#print axioms binSuccByUA_extract_sound
#print axioms natAddViaUA_extract_sound
#print axioms dynUA_extract_sound

/-! ## 7. Stage 3: Self-Certifying Lean Emission (Untrusted Pretty-Printer Certified by Lean's Kernel!) -/

def emitIR {n : Nat} {Γ : IRCtx n} {A : IRTy} (depth : Nat) : IRExpr Γ A → String
  | .var x => s!"_v{depth - 1 - x.val}"
  | .bLit true => "true"
  | .bLit false => "false"
  | .ite c t e => s!"(if {emitIR depth c} then {emitIR depth t} else {emitIR depth e})"
  | .zero => "0"
  | .succ k => s!"(Nat.succ {emitIR depth k})"
  | .natRec z s u =>
      let kVar := s!"_v{depth}"
      let ihVar := s!"_v{depth + 1}"
      s!"(natFold {emitIR depth z} (fun {kVar} {ihVar} => {emitIR (depth + 2) s}) {emitIR depth u})"
  | .xH => "PosHost.xH"
  | .xO p => s!"(PosHost.xO {emitIR depth p})"
  | .xI p => s!"(PosHost.xI {emitIR depth p})"
  | .posRec h o i u =>
      let pVar := s!"_v{depth}"
      let ihVar := s!"_v{depth + 1}"
      s!"(posFold {emitIR depth h} (fun {pVar} {ihVar} => {emitIR (depth + 2) o}) (fun {pVar} {ihVar} => {emitIR (depth + 2) i}) {emitIR depth u})"
  | .bzero => "BinNatHost.bzero"
  | .bpos p => s!"(BinNatHost.bpos {emitIR depth p})"
  | .binRec z p u =>
      let qVar := s!"_v{depth}"
      s!"(binFold {emitIR depth z} (fun {qVar} => {emitIR (depth + 1) p}) {emitIR depth u})"
  | .pair a b => s!"({emitIR depth a}, {emitIR depth b})"
  | .fst p => s!"({emitIR depth p}).1"
  | .snd p => s!"({emitIR depth p}).2"
  | .lam body => s!"(fun _v{depth} => {emitIR (depth + 1) body})"
  | .app f a => s!"({emitIR depth f} {emitIR depth a})"
  | .letIn e body => s!"(let _v{depth} := {emitIR depth e}; {emitIR (depth + 1) body})"

/-- Emits a standalone, **self-certifying** Lean 4 module containing:
    1. Minimal host definitions (`PosHost`, `BinNatHost`, `natFold`, `posFold`, `binFold`).
    2. Emitted functions (`exportedNegByUA`, `exportedBinSuccByUA`, `exportedNatAddViaUA`, `exportedDynUA`).
    3. Automatically generated Lean theorems certifying agreement with `CoreIR` semantics (`rfl`!).
    Lean's own kernel verifies all agreement proofs before `leanc` compiles the native binary,
    keeping `emitIR` outside the TCB. -/
def emitCertifiedUA : String :=
  let sNeg := emitIR 0 negByUA_ir
  let sBinSucc := emitIR 0 binSuccByUA_ir
  let sNatAdd := emitIR 0 natAddViaUA_ir
  let sDyn := emitIR 0 dynUA_ir
  "import Feijoa.Experiments.UAExtract\n\n" ++
  "open Feijoa.Experiments.UAExtract\n\n" ++
  "def exportedNegByUA : Bool → Bool :=\n  " ++ sNeg ++ "\n\n" ++
  "def exportedBinSuccByUA : BinNatHost → BinNatHost :=\n  " ++ sBinSucc ++ "\n\n" ++
  "def exportedNatAddViaUA : Nat → Nat → Nat :=\n  " ++ sNatAdd ++ "\n\n" ++
  "def exportedDynUA : Bool → Bool → Bool :=\n  " ++ sDyn ++ "\n\n" ++
  "theorem exportedNegByUA_matches_ir (b : Bool) :\n" ++
  "    exportedNegByUA b = negByUA_ir.eval EnvIR.nil b := rfl\n\n" ++
  "theorem exportedBinSuccByUA_matches_ir (b : BinNatHost) :\n" ++
  "    exportedBinSuccByUA b = binSuccByUA_ir.eval EnvIR.nil b := rfl\n\n" ++
  "theorem exportedNatAddViaUA_matches_ir (m n : Nat) :\n" ++
  "    exportedNatAddViaUA m n = natAddViaUA_ir.eval EnvIR.nil m n := rfl\n\n" ++
  "theorem exportedDynUA_matches_ir (flag x : Bool) :\n" ++
  "    exportedDynUA flag x = dynUA_ir.eval EnvIR.nil flag x := rfl\n\n" ++
  "theorem exportedNatAddViaUA_correct (m n : Nat) :\n" ++
  "    exportedNatAddViaUA m n = m + n := by\n" ++
  "  rw [exportedNatAddViaUA_matches_ir, natAddViaUA_ir_eval]\n\n" ++
  "theorem exportedNegByUA_correct (b : Bool) :\n" ++
  "    exportedNegByUA b = !b := by\n" ++
  "  rw [exportedNegByUA_matches_ir, negByUA_ir_eval]\n\n" ++
  "#print axioms exportedNegByUA_matches_ir\n" ++
  "#print axioms exportedBinSuccByUA_matches_ir\n" ++
  "#print axioms exportedNatAddViaUA_matches_ir\n" ++
  "#print axioms exportedDynUA_matches_ir\n" ++
  "#print axioms exportedNatAddViaUA_correct\n"

end Feijoa.Experiments.UAExtract
