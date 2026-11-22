import Feijoa.Experiments.CubicalCof

/-!
# PoC 6 — Computational Univalence Extraction (`ua` / `Glue` → Static Residualization → `CoreIR` → Self-Certifying Lean)

Tests `Q4` / `ADR-11` (`F3` extraction gate):
Can static cubical residualization eliminate **real Angiuli et al. §2.11 `Glue` + `com` + `ua`**
redexes on symbolic inputs into compact, zero-cubical `CoreIR` (`≤ 3×` hand-written size),
prove unbounded `extract_sound` cleanly within `[propext, Quot.sound]`, emit a
self-certifying Lean module checked by Lean's own kernel, and run fast natively?

Cases tested:
- **Case A (`negByUA`):** `Bool → Bool` via `coe` along `ua negEquiv`.
- **Case B1 (`binSuccByUA`):** `BinNat → BinNat` via `coe` in `Π` along `ua natBinEquiv`
  (exercising both backward `1 → 0` and forward `0 → 1` `Glue` coercion).
- **Case B2 (`natAddViaUA`):** `Nat → Nat → Nat` via `coe` in `Π → Π` along `ua binNatEquiv`,
  transporting $O(\log n)$ binary addition `binAdd` to unary `Nat` (both `letIn`-shared and
  inlined variants measured for AST size ratio!), with unbounded proof `∀ m n, eval m n = m + n`.
- **Case C (`dynUA`):** dynamic (input-dependent) universe path `if flag then ua idEquiv else ua negEquiv`
  tested in both strict mode (clean `.liveCubicalOp .comStuckOnBoolRec` diagnostic) and
  `liftBool` mode (clean residualization to pure `CoreIR`).
- **Negative test (`neg_dynNatUA`):** dynamic universe path driven by unbounded `natRec` —
  cleanly diagnosed with `.liveCubicalOp .comStuckOnNatRec` in both modes.
-/

namespace Feijoa.Experiments.UAExtract

open Feijoa.Experiments.CubicalCof

/-! ## 1. Well-Scoped `F3` Syntax (Single Universe `U 0`, `Glue`, `Bool`, `Nat`, `Pos`, `BinNat`) -/

mutual
  inductive Ty : Nat → Nat → Type where
    | bool : Ty d n
    | nat : Ty d n
    | pos : Ty d n
    | binNat : Ty d n
    | pi (A : Ty d n) (B : Ty d (n + 1)) : Ty d n
    | sigma (A : Ty d n) (B : Ty d (n + 1)) : Ty d n
    | pathP (A : Ty (d + 1) n) (a0 a1 : Tm d n) : Ty d n
    | u0 : Ty d n
    | el (a : Tm d n) : Ty d n
    | glue (φ : Cof d) (T : Ty d n) (e : Tm d n) (B : Ty d n) : Ty d n

  inductive Tm : Nat → Nat → Type where
    | var (x : Fin n) : Tm d n
    | tt : Tm d n
    | ff : Tm d n
    | boolRec (C : Ty d (n + 1)) (u v0 v1 : Tm d n) : Tm d n
    | zero : Tm d n
    | succ (k : Tm d n) : Tm d n
    | natRec (C : Ty d (n + 1)) (z : Tm d n) (s : Tm d (n + 2)) (u : Tm d n) : Tm d n
    | xH : Tm d n
    | xO (p : Tm d n) : Tm d n
    | xI (p : Tm d n) : Tm d n
    | posRec (C : Ty d (n + 1)) (h : Tm d n) (o i : Tm d (n + 2)) (u : Tm d n) : Tm d n
    | bzero : Tm d n
    | bpos (p : Tm d n) : Tm d n
    | binRec (C : Ty d (n + 1)) (z : Tm d n) (p : Tm d (n + 1)) (u : Tm d n) : Tm d n
    | lam (A : Ty d n) (body : Tm d (n + 1)) : Tm d n
    | app (f a : Tm d n) : Tm d n
    | pair (a b : Tm d n) : Tm d n
    | fst (p : Tm d n) : Tm d n
    | snd (p : Tm d n) : Tm d n
    | letIn (e : Tm d n) (body : Tm d (n + 1)) : Tm d n
    | plam (body : Tm (d + 1) n) : Tm d n
    | papp (p : Tm d n) (r : Dim d) : Tm d n
    | abort : Tm d n
    | split (φ : Cof d) (t : Tm d n) (ψ : Cof d) (u : Tm d n) : Tm d n
    | com (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n
    | cBool : Tm d n
    | cNat : Tm d n
    | cPos : Tm d n
    | cBinNat : Tm d n
    | cPi (a : Tm d n) (b : Tm d (n + 1)) : Tm d n
    | cSigma (a : Tm d n) (b : Tm d (n + 1)) : Tm d n
    | cGlue (φ : Cof d) (t e b : Tm d n) : Tm d n
    | glueTm (φ : Cof d) (t a : Tm d n) : Tm d n
    | unglue (φ : Cof d) (e g : Tm d n) : Tm d n
end

/-! ### Dual-Scope Substitutions (Zero Dependent Casts!) -/

def DSub.insert1 {d : Nat} : DSub (d + 2) (d + 1) :=
  Fin.cases (.var 0) (fun k => .var k.succ.succ)

mutual
  def Ty.dsubst {k d n : Nat} (σ : DSub k d) : Ty d n → Ty k n
    | .bool => .bool
    | .nat => .nat
    | .pos => .pos
    | .binNat => .binNat
    | .pi A B => .pi (A.dsubst σ) (B.dsubst σ)
    | .sigma A B => .sigma (A.dsubst σ) (B.dsubst σ)
    | .pathP A a0 a1 => .pathP (A.dsubst (DSub.lift σ)) (a0.dsubst σ) (a1.dsubst σ)
    | .u0 => .u0
    | .el a => .el (a.dsubst σ)
    | .glue φ T e B => .glue (φ.dsubst σ) (T.dsubst σ) (e.dsubst σ) (B.dsubst σ)

  def Tm.dsubst {k d n : Nat} (σ : DSub k d) : Tm d n → Tm k n
    | .var x => .var x
    | .tt => .tt
    | .ff => .ff
    | .boolRec C u v0 v1 => .boolRec (C.dsubst σ) (u.dsubst σ) (v0.dsubst σ) (v1.dsubst σ)
    | .zero => .zero
    | .succ m => .succ (m.dsubst σ)
    | .natRec C z s u => .natRec (C.dsubst σ) (z.dsubst σ) (s.dsubst σ) (u.dsubst σ)
    | .xH => .xH
    | .xO p => .xO (p.dsubst σ)
    | .xI p => .xI (p.dsubst σ)
    | .posRec C h o i u => .posRec (C.dsubst σ) (h.dsubst σ) (o.dsubst σ) (i.dsubst σ) (u.dsubst σ)
    | .bzero => .bzero
    | .bpos p => .bpos (p.dsubst σ)
    | .binRec C z p u => .binRec (C.dsubst σ) (z.dsubst σ) (p.dsubst σ) (u.dsubst σ)
    | .lam A body => .lam (A.dsubst σ) (body.dsubst σ)
    | .app f a => .app (f.dsubst σ) (a.dsubst σ)
    | .pair a b => .pair (a.dsubst σ) (b.dsubst σ)
    | .fst p => .fst (p.dsubst σ)
    | .snd p => .snd (p.dsubst σ)
    | .letIn e body => .letIn (e.dsubst σ) (body.dsubst σ)
    | .plam body => .plam (body.dsubst (DSub.lift σ))
    | .papp p r => .papp (p.dsubst σ) (r.subst σ)
    | .abort => .abort
    | .split φ t ψ u => .split (φ.dsubst σ) (t.dsubst σ) (ψ.dsubst σ) (u.dsubst σ)
    | .com A r r' φ t b =>
        .com (A.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ)
          (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ)
    | .cBool => .cBool
    | .cNat => .cNat
    | .cPos => .cPos
    | .cBinNat => .cBinNat
    | .cPi a b => .cPi (a.dsubst σ) (b.dsubst σ)
    | .cSigma a b => .cSigma (a.dsubst σ) (b.dsubst σ)
    | .cGlue φ t e b => .cGlue (φ.dsubst σ) (t.dsubst σ) (e.dsubst σ) (b.dsubst σ)
    | .glueTm φ t a => .glueTm (φ.dsubst σ) (t.dsubst σ) (a.dsubst σ)
    | .unglue φ e g => .unglue (φ.dsubst σ) (e.dsubst σ) (g.dsubst σ)
end

abbrev Ty.dshift {d n : Nat} (A : Ty d n) : Ty (d + 1) n := A.dsubst DSub.wk
abbrev Tm.dshift {d n : Nat} (t : Tm d n) : Tm (d + 1) n := t.dsubst DSub.wk
abbrev Ty.dsubst1 {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) : Ty d n := A.dsubst (DSub.single r)
abbrev Tm.dsubst1 {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) : Tm d n := t.dsubst (DSub.single r)

abbrev TRen (m n : Nat) := Fin n → Fin m
def TRen.wk {n : Nat} : TRen (n + 1) n := Fin.succ
def TRen.lift {m n : Nat} (ρ : TRen m n) : TRen (m + 1) (n + 1) :=
  Fin.cases 0 (fun x => (ρ x).succ)
def TRen.lift2 {m n : Nat} (ρ : TRen m n) : TRen (m + 2) (n + 2) :=
  TRen.lift (TRen.lift ρ)

mutual
  def Ty.tren {d m n : Nat} (ρ : TRen m n) : Ty d n → Ty d m
    | .bool => .bool
    | .nat => .nat
    | .pos => .pos
    | .binNat => .binNat
    | .pi A B => .pi (A.tren ρ) (B.tren (TRen.lift ρ))
    | .sigma A B => .sigma (A.tren ρ) (B.tren (TRen.lift ρ))
    | .pathP A a0 a1 => .pathP (A.tren ρ) (a0.tren ρ) (a1.tren ρ)
    | .u0 => .u0
    | .el a => .el (a.tren ρ)
    | .glue φ T e B => .glue φ (T.tren ρ) (e.tren ρ) (B.tren ρ)

  def Tm.tren {d m n : Nat} (ρ : TRen m n) : Tm d n → Tm d m
    | .var x => .var (ρ x)
    | .tt => .tt
    | .ff => .ff
    | .boolRec C u v0 v1 => .boolRec (C.tren (TRen.lift ρ)) (u.tren ρ) (v0.tren ρ) (v1.tren ρ)
    | .zero => .zero
    | .succ k => .succ (k.tren ρ)
    | .natRec C z s u => .natRec (C.tren (TRen.lift ρ)) (z.tren ρ) (s.tren (TRen.lift2 ρ)) (u.tren ρ)
    | .xH => .xH
    | .xO p => .xO (p.tren ρ)
    | .xI p => .xI (p.tren ρ)
    | .posRec C h o i u =>
        .posRec (C.tren (TRen.lift ρ)) (h.tren ρ) (o.tren (TRen.lift2 ρ)) (i.tren (TRen.lift2 ρ)) (u.tren ρ)
    | .bzero => .bzero
    | .bpos p => .bpos (p.tren ρ)
    | .binRec C z p u => .binRec (C.tren (TRen.lift ρ)) (z.tren ρ) (p.tren (TRen.lift ρ)) (u.tren ρ)
    | .lam A body => .lam (A.tren ρ) (body.tren (TRen.lift ρ))
    | .app f a => .app (f.tren ρ) (a.tren ρ)
    | .pair a b => .pair (a.tren ρ) (b.tren ρ)
    | .fst p => .fst (p.tren ρ)
    | .snd p => .snd (p.tren ρ)
    | .letIn e body => .letIn (e.tren ρ) (body.tren (TRen.lift ρ))
    | .plam body => .plam (body.tren ρ)
    | .papp p r => .papp (p.tren ρ) r
    | .abort => .abort
    | .split φ t ψ u => .split φ (t.tren ρ) ψ (u.tren ρ)
    | .com A r r' φ t b => .com (A.tren ρ) r r' φ (t.tren ρ) (b.tren ρ)
    | .cBool => .cBool
    | .cNat => .cNat
    | .cPos => .cPos
    | .cBinNat => .cBinNat
    | .cPi a b => .cPi (a.tren ρ) (b.tren (TRen.lift ρ))
    | .cSigma a b => .cSigma (a.tren ρ) (b.tren (TRen.lift ρ))
    | .cGlue φ t e b => .cGlue φ (t.tren ρ) (e.tren ρ) (b.tren ρ)
    | .glueTm φ t a => .glueTm φ (t.tren ρ) (a.tren ρ)
    | .unglue φ e g => .unglue φ (e.tren ρ) (g.tren ρ)
end

abbrev Ty.tshift {d n : Nat} (A : Ty d n) : Ty d (n + 1) := A.tren TRen.wk
abbrev Tm.tshift {d n : Nat} (t : Tm d n) : Tm d (n + 1) := t.tren TRen.wk

abbrev TSub (d m n : Nat) := Fin n → Tm d m
def TSub.id {d n : Nat} : TSub d n n := Tm.var
def TSub.single {d n : Nat} (u : Tm d n) : TSub d n (n + 1) := Fin.cases u Tm.var
def TSub.pair2 {d n : Nat} (u0 u1 : Tm d n) : TSub d n (n + 2) :=
  Fin.cases u0 (Fin.cases u1 Tm.var)
def TSub.replace0 {d n : Nat} (u : Tm d (n + 1)) : TSub d (n + 1) (n + 1) :=
  Fin.cases u (fun x => .var x.succ)
def TSub.lift {d m n : Nat} (γ : TSub d m n) : TSub d (m + 1) (n + 1) :=
  Fin.cases (.var 0) (fun x => (γ x).tshift)
def TSub.lift2 {d m n : Nat} (γ : TSub d m n) : TSub d (m + 2) (n + 2) :=
  TSub.lift (TSub.lift γ)
def TSub.dmap {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) : TSub k m n :=
  fun x => (γ x).dsubst σ
def TSub.liftDim {d m n : Nat} (γ : TSub d m n) : TSub (d + 1) m n :=
  TSub.dmap DSub.wk γ

mutual
  def Ty.tsubst {d m n : Nat} (γ : TSub d m n) : Ty d n → Ty d m
    | .bool => .bool
    | .nat => .nat
    | .pos => .pos
    | .binNat => .binNat
    | .pi A B => .pi (A.tsubst γ) (B.tsubst (TSub.lift γ))
    | .sigma A B => .sigma (A.tsubst γ) (B.tsubst (TSub.lift γ))
    | .pathP A a0 a1 => .pathP (A.tsubst (TSub.liftDim γ)) (a0.tsubst γ) (a1.tsubst γ)
    | .u0 => .u0
    | .el a => .el (a.tsubst γ)
    | .glue φ T e B => .glue φ (T.tsubst γ) (e.tsubst γ) (B.tsubst γ)

  def Tm.tsubst {d m n : Nat} (γ : TSub d m n) : Tm d n → Tm d m
    | .var x => γ x
    | .tt => .tt
    | .ff => .ff
    | .boolRec C u v0 v1 => .boolRec (C.tsubst (TSub.lift γ)) (u.tsubst γ) (v0.tsubst γ) (v1.tsubst γ)
    | .zero => .zero
    | .succ k => .succ (k.tsubst γ)
    | .natRec C z s u =>
        .natRec (C.tsubst (TSub.lift γ)) (z.tsubst γ) (s.tsubst (TSub.lift2 γ)) (u.tsubst γ)
    | .xH => .xH
    | .xO p => .xO (p.tsubst γ)
    | .xI p => .xI (p.tsubst γ)
    | .posRec C h o i u =>
        .posRec (C.tsubst (TSub.lift γ)) (h.tsubst γ)
          (o.tsubst (TSub.lift2 γ)) (i.tsubst (TSub.lift2 γ)) (u.tsubst γ)
    | .bzero => .bzero
    | .bpos p => .bpos (p.tsubst γ)
    | .binRec C z p u =>
        .binRec (C.tsubst (TSub.lift γ)) (z.tsubst γ) (p.tsubst (TSub.lift γ)) (u.tsubst γ)
    | .lam A body => .lam (A.tsubst γ) (body.tsubst (TSub.lift γ))
    | .app f a => .app (f.tsubst γ) (a.tsubst γ)
    | .pair a b => .pair (a.tsubst γ) (b.tsubst γ)
    | .fst p => .fst (p.tsubst γ)
    | .snd p => .snd (p.tsubst γ)
    | .letIn e body => .letIn (e.tsubst γ) (body.tsubst (TSub.lift γ))
    | .plam body => .plam (body.tsubst (TSub.liftDim γ))
    | .papp p r => .papp (p.tsubst γ) r
    | .abort => .abort
    | .split φ t ψ u => .split φ (t.tsubst γ) ψ (u.tsubst γ)
    | .com A r r' φ t b =>
        .com (A.tsubst (TSub.liftDim γ)) r r' φ (t.tsubst (TSub.liftDim γ)) (b.tsubst γ)
    | .cBool => .cBool
    | .cNat => .cNat
    | .cPos => .cPos
    | .cBinNat => .cBinNat
    | .cPi a b => .cPi (a.tsubst γ) (b.tsubst (TSub.lift γ))
    | .cSigma a b => .cSigma (a.tsubst γ) (b.tsubst (TSub.lift γ))
    | .cGlue φ t e b => .cGlue φ (t.tsubst γ) (e.tsubst γ) (b.tsubst γ)
    | .glueTm φ t a => .glueTm φ (t.tsubst γ) (a.tsubst γ)
    | .unglue φ e g => .unglue φ (e.tsubst γ) (g.tsubst γ)
end

abbrev Ty.tsubst1 {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) : Ty d n := A.tsubst (TSub.single u)
abbrev Tm.tsubst1 {d n : Nat} (t : Tm d (n + 1)) (u : Tm d n) : Tm d n := t.tsubst (TSub.single u)
def TSub.comp {d k m n : Nat} (δ : TSub d k m) (γ : TSub d m n) : TSub d k n :=
  fun x => (γ x).tsubst δ

/-! ### Substitution Algebra (Zero Casts; `tsubst_dsubst_comm` Before `tsubst_comp`) -/

mutual
  theorem Ty.dsubst_id {d n : Nat} : ∀ (A : Ty d n), A.dsubst DSub.id = A
    | .bool => rfl
    | .nat => rfl
    | .pos => rfl
    | .binNat => rfl
    | .pi A B => by simp only [Ty.dsubst, Ty.dsubst_id A, Ty.dsubst_id B]
    | .sigma A B => by simp only [Ty.dsubst, Ty.dsubst_id A, Ty.dsubst_id B]
    | .pathP A a0 a1 => by simp only [Ty.dsubst, DSub.lift_id, Ty.dsubst_id A, Tm.dsubst_id a0, Tm.dsubst_id a1]
    | .u0 => rfl
    | .el a => by simp only [Ty.dsubst, Tm.dsubst_id a]
    | .glue φ T e B => by simp only [Ty.dsubst, Cof.dsubst_id, Ty.dsubst_id T, Tm.dsubst_id e, Ty.dsubst_id B]

  theorem Tm.dsubst_id {d n : Nat} : ∀ (t : Tm d n), t.dsubst DSub.id = t
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by simp only [Tm.dsubst, Ty.dsubst_id C, Tm.dsubst_id u, Tm.dsubst_id v0, Tm.dsubst_id v1]
    | .zero => rfl
    | .succ k => by simp only [Tm.dsubst, Tm.dsubst_id k]
    | .natRec C z s u => by simp only [Tm.dsubst, Ty.dsubst_id C, Tm.dsubst_id z, Tm.dsubst_id s, Tm.dsubst_id u]
    | .xH => rfl
    | .xO p => by simp only [Tm.dsubst, Tm.dsubst_id p]
    | .xI p => by simp only [Tm.dsubst, Tm.dsubst_id p]
    | .posRec C h o i u => by simp only [Tm.dsubst, Ty.dsubst_id C, Tm.dsubst_id h, Tm.dsubst_id o, Tm.dsubst_id i, Tm.dsubst_id u]
    | .bzero => rfl
    | .bpos p => by simp only [Tm.dsubst, Tm.dsubst_id p]
    | .binRec C z p u => by simp only [Tm.dsubst, Ty.dsubst_id C, Tm.dsubst_id z, Tm.dsubst_id p, Tm.dsubst_id u]
    | .lam A b => by simp only [Tm.dsubst, Ty.dsubst_id A, Tm.dsubst_id b]
    | .app f a => by simp only [Tm.dsubst, Tm.dsubst_id f, Tm.dsubst_id a]
    | .pair a b => by simp only [Tm.dsubst, Tm.dsubst_id a, Tm.dsubst_id b]
    | .fst p => by simp only [Tm.dsubst, Tm.dsubst_id p]
    | .snd p => by simp only [Tm.dsubst, Tm.dsubst_id p]
    | .letIn e b => by simp only [Tm.dsubst, Tm.dsubst_id e, Tm.dsubst_id b]
    | .plam b => by simp only [Tm.dsubst, DSub.lift_id, Tm.dsubst_id b]
    | .papp p r => by simp only [Tm.dsubst, Dim.subst_id, Tm.dsubst_id p]
    | .abort => rfl
    | .split φ t ψ u => by simp only [Tm.dsubst, Cof.dsubst_id, Tm.dsubst_id t, Tm.dsubst_id u]
    | .com A r r' φ t b => by
        simp only [Tm.dsubst, DSub.lift_id, Dim.subst_id, Cof.dsubst_id, Ty.dsubst_id A, Tm.dsubst_id t, Tm.dsubst_id b]
    | .cBool => rfl
    | .cNat => rfl
    | .cPos => rfl
    | .cBinNat => rfl
    | .cPi a b => by simp only [Tm.dsubst, Tm.dsubst_id a, Tm.dsubst_id b]
    | .cSigma a b => by simp only [Tm.dsubst, Tm.dsubst_id a, Tm.dsubst_id b]
    | .cGlue φ t e b => by simp only [Tm.dsubst, Cof.dsubst_id, Tm.dsubst_id t, Tm.dsubst_id e, Tm.dsubst_id b]
    | .glueTm φ t a => by simp only [Tm.dsubst, Cof.dsubst_id, Tm.dsubst_id t, Tm.dsubst_id a]
    | .unglue φ e g => by simp only [Tm.dsubst, Cof.dsubst_id, Tm.dsubst_id e, Tm.dsubst_id g]
end

mutual
  theorem Ty.dsubst_comp {j k d n : Nat} (τ : DSub j k) (σ : DSub k d) :
      ∀ (A : Ty d n), (A.dsubst σ).dsubst τ = A.dsubst (DSub.comp τ σ)
    | .bool => rfl
    | .nat => rfl
    | .pos => rfl
    | .binNat => rfl
    | .pi A B => by simp only [Ty.dsubst, Ty.dsubst_comp τ σ A, Ty.dsubst_comp τ σ B]
    | .sigma A B => by simp only [Ty.dsubst, Ty.dsubst_comp τ σ A, Ty.dsubst_comp τ σ B]
    | .pathP A a0 a1 => by
        simp only [Ty.dsubst, DSub.lift_comp, Ty.dsubst_comp (DSub.lift τ) (DSub.lift σ) A,
          Tm.dsubst_comp τ σ a0, Tm.dsubst_comp τ σ a1]
    | .u0 => rfl
    | .el a => by simp only [Ty.dsubst, Tm.dsubst_comp τ σ a]
    | .glue φ T e B => by
        simp only [Ty.dsubst, Cof.dsubst_comp, Ty.dsubst_comp τ σ T, Tm.dsubst_comp τ σ e, Ty.dsubst_comp τ σ B]

  theorem Tm.dsubst_comp {j k d n : Nat} (τ : DSub j k) (σ : DSub k d) :
      ∀ (t : Tm d n), (t.dsubst σ).dsubst τ = t.dsubst (DSub.comp τ σ)
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp only [Tm.dsubst, Ty.dsubst_comp τ σ C, Tm.dsubst_comp τ σ u, Tm.dsubst_comp τ σ v0, Tm.dsubst_comp τ σ v1]
    | .zero => rfl
    | .succ m => by simp only [Tm.dsubst, Tm.dsubst_comp τ σ m]
    | .natRec C z s u => by
        simp only [Tm.dsubst, Ty.dsubst_comp τ σ C, Tm.dsubst_comp τ σ z, Tm.dsubst_comp τ σ s, Tm.dsubst_comp τ σ u]
    | .xH => rfl
    | .xO p => by simp only [Tm.dsubst, Tm.dsubst_comp τ σ p]
    | .xI p => by simp only [Tm.dsubst, Tm.dsubst_comp τ σ p]
    | .posRec C h o i u => by
        simp only [Tm.dsubst, Ty.dsubst_comp τ σ C, Tm.dsubst_comp τ σ h,
          Tm.dsubst_comp τ σ o, Tm.dsubst_comp τ σ i, Tm.dsubst_comp τ σ u]
    | .bzero => rfl
    | .bpos p => by simp only [Tm.dsubst, Tm.dsubst_comp τ σ p]
    | .binRec C z p u => by
        simp only [Tm.dsubst, Ty.dsubst_comp τ σ C, Tm.dsubst_comp τ σ z, Tm.dsubst_comp τ σ p, Tm.dsubst_comp τ σ u]
    | .lam A b => by simp only [Tm.dsubst, Ty.dsubst_comp τ σ A, Tm.dsubst_comp τ σ b]
    | .app f a => by simp only [Tm.dsubst, Tm.dsubst_comp τ σ f, Tm.dsubst_comp τ σ a]
    | .pair a b => by simp only [Tm.dsubst, Tm.dsubst_comp τ σ a, Tm.dsubst_comp τ σ b]
    | .fst p => by simp only [Tm.dsubst, Tm.dsubst_comp τ σ p]
    | .snd p => by simp only [Tm.dsubst, Tm.dsubst_comp τ σ p]
    | .letIn e b => by simp only [Tm.dsubst, Tm.dsubst_comp τ σ e, Tm.dsubst_comp τ σ b]
    | .plam b => by simp only [Tm.dsubst, DSub.lift_comp, Tm.dsubst_comp (DSub.lift τ) (DSub.lift σ) b]
    | .papp p r => by simp only [Tm.dsubst, Dim.subst_comp, Tm.dsubst_comp τ σ p]
    | .abort => rfl
    | .split φ t ψ u => by simp only [Tm.dsubst, Cof.dsubst_comp, Tm.dsubst_comp τ σ t, Tm.dsubst_comp τ σ u]
    | .com A r r' φ t b => by
        simp only [Tm.dsubst, DSub.lift_comp, Dim.subst_comp, Cof.dsubst_comp,
          Ty.dsubst_comp (DSub.lift τ) (DSub.lift σ) A,
          Tm.dsubst_comp (DSub.lift τ) (DSub.lift σ) t, Tm.dsubst_comp τ σ b]
    | .cBool => rfl
    | .cNat => rfl
    | .cPos => rfl
    | .cBinNat => rfl
    | .cPi a b => by simp only [Tm.dsubst, Tm.dsubst_comp τ σ a, Tm.dsubst_comp τ σ b]
    | .cSigma a b => by simp only [Tm.dsubst, Tm.dsubst_comp τ σ a, Tm.dsubst_comp τ σ b]
    | .cGlue φ t e b => by
        simp only [Tm.dsubst, Cof.dsubst_comp, Tm.dsubst_comp τ σ t, Tm.dsubst_comp τ σ e, Tm.dsubst_comp τ σ b]
    | .glueTm φ t a => by simp only [Tm.dsubst, Cof.dsubst_comp, Tm.dsubst_comp τ σ t, Tm.dsubst_comp τ σ a]
    | .unglue φ e g => by simp only [Tm.dsubst, Cof.dsubst_comp, Tm.dsubst_comp τ σ e, Tm.dsubst_comp τ σ g]
end

mutual
  theorem Ty.dsubst_tren_comm {k d m n : Nat} (σ : DSub k d) (ρ : TRen m n) :
      ∀ (A : Ty d n), (A.tren ρ).dsubst σ = (A.dsubst σ).tren ρ
    | .bool => rfl
    | .nat => rfl
    | .pos => rfl
    | .binNat => rfl
    | .pi A B => by simp only [Ty.tren, Ty.dsubst, Ty.dsubst_tren_comm σ ρ A, Ty.dsubst_tren_comm σ (TRen.lift ρ) B]
    | .sigma A B => by simp only [Ty.tren, Ty.dsubst, Ty.dsubst_tren_comm σ ρ A, Ty.dsubst_tren_comm σ (TRen.lift ρ) B]
    | .pathP A a0 a1 => by
        simp only [Ty.tren, Ty.dsubst, Ty.dsubst_tren_comm (DSub.lift σ) ρ A,
          Tm.dsubst_tren_comm σ ρ a0, Tm.dsubst_tren_comm σ ρ a1]
    | .u0 => rfl
    | .el a => by simp only [Ty.tren, Ty.dsubst, Tm.dsubst_tren_comm σ ρ a]
    | .glue φ T e B => by
        simp only [Ty.tren, Ty.dsubst, Ty.dsubst_tren_comm σ ρ T, Tm.dsubst_tren_comm σ ρ e, Ty.dsubst_tren_comm σ ρ B]

  theorem Tm.dsubst_tren_comm {k d m n : Nat} (σ : DSub k d) (ρ : TRen m n) :
      ∀ (t : Tm d n), (t.tren ρ).dsubst σ = (t.dsubst σ).tren ρ
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp only [Tm.tren, Tm.dsubst, Ty.dsubst_tren_comm σ (TRen.lift ρ) C,
          Tm.dsubst_tren_comm σ ρ u, Tm.dsubst_tren_comm σ ρ v0, Tm.dsubst_tren_comm σ ρ v1]
    | .zero => rfl
    | .succ m => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ m]
    | .natRec C z s u => by
        simp only [Tm.tren, Tm.dsubst, Ty.dsubst_tren_comm σ (TRen.lift ρ) C,
          Tm.dsubst_tren_comm σ ρ z, Tm.dsubst_tren_comm σ (TRen.lift2 ρ) s, Tm.dsubst_tren_comm σ ρ u]
    | .xH => rfl
    | .xO p => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ p]
    | .xI p => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ p]
    | .posRec C h o i u => by
        simp only [Tm.tren, Tm.dsubst, Ty.dsubst_tren_comm σ (TRen.lift ρ) C,
          Tm.dsubst_tren_comm σ ρ h, Tm.dsubst_tren_comm σ (TRen.lift2 ρ) o,
          Tm.dsubst_tren_comm σ (TRen.lift2 ρ) i, Tm.dsubst_tren_comm σ ρ u]
    | .bzero => rfl
    | .bpos p => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ p]
    | .binRec C z p u => by
        simp only [Tm.tren, Tm.dsubst, Ty.dsubst_tren_comm σ (TRen.lift ρ) C,
          Tm.dsubst_tren_comm σ ρ z, Tm.dsubst_tren_comm σ (TRen.lift ρ) p, Tm.dsubst_tren_comm σ ρ u]
    | .lam A b => by simp only [Tm.tren, Tm.dsubst, Ty.dsubst_tren_comm σ ρ A, Tm.dsubst_tren_comm σ (TRen.lift ρ) b]
    | .app f a => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ f, Tm.dsubst_tren_comm σ ρ a]
    | .pair a b => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ a, Tm.dsubst_tren_comm σ ρ b]
    | .fst p => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ p]
    | .snd p => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ p]
    | .letIn e b => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ e, Tm.dsubst_tren_comm σ (TRen.lift ρ) b]
    | .plam b => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm (DSub.lift σ) ρ b]
    | .papp p _ => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ p]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ t, Tm.dsubst_tren_comm σ ρ u]
    | .com A _ _ _ t b => by
        simp only [Tm.tren, Tm.dsubst, Ty.dsubst_tren_comm (DSub.lift σ) ρ A,
          Tm.dsubst_tren_comm (DSub.lift σ) ρ t, Tm.dsubst_tren_comm σ ρ b]
    | .cBool => rfl
    | .cNat => rfl
    | .cPos => rfl
    | .cBinNat => rfl
    | .cPi a b => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ a, Tm.dsubst_tren_comm σ (TRen.lift ρ) b]
    | .cSigma a b => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ a, Tm.dsubst_tren_comm σ (TRen.lift ρ) b]
    | .cGlue _ t e b => by
        simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ t, Tm.dsubst_tren_comm σ ρ e, Tm.dsubst_tren_comm σ ρ b]
    | .glueTm _ t a => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ t, Tm.dsubst_tren_comm σ ρ a]
    | .unglue _ e g => by simp only [Tm.tren, Tm.dsubst, Tm.dsubst_tren_comm σ ρ e, Tm.dsubst_tren_comm σ ρ g]
end

theorem TSub.lift_id {d n : Nat} : TSub.lift (TSub.id (d := d) (n := n)) = TSub.id := by
  funext x; cases x using Fin.cases <;> rfl

theorem TSub.lift2_id {d n : Nat} : TSub.lift2 (TSub.id (d := d) (n := n)) = TSub.id := by
  simp only [TSub.lift2, TSub.lift_id]

theorem TSub.liftDim_id {d n : Nat} : TSub.liftDim (TSub.id (d := d) (n := n)) = TSub.id := by
  funext x; rfl

mutual
  theorem Ty.tsubst_id {d n : Nat} : ∀ (A : Ty d n), A.tsubst TSub.id = A
    | .bool => rfl
    | .nat => rfl
    | .pos => rfl
    | .binNat => rfl
    | .pi A B => by simp only [Ty.tsubst, TSub.lift_id, Ty.tsubst_id A, Ty.tsubst_id B]
    | .sigma A B => by simp only [Ty.tsubst, TSub.lift_id, Ty.tsubst_id A, Ty.tsubst_id B]
    | .pathP A a0 a1 => by simp only [Ty.tsubst, TSub.liftDim_id, Ty.tsubst_id A, Tm.tsubst_id a0, Tm.tsubst_id a1]
    | .u0 => rfl
    | .el a => by simp only [Ty.tsubst, Tm.tsubst_id a]
    | .glue φ T e B => by simp only [Ty.tsubst, Ty.tsubst_id T, Tm.tsubst_id e, Ty.tsubst_id B]

  theorem Tm.tsubst_id {d n : Nat} : ∀ (t : Tm d n), t.tsubst TSub.id = t
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp only [Tm.tsubst, TSub.lift_id, Ty.tsubst_id C, Tm.tsubst_id u, Tm.tsubst_id v0, Tm.tsubst_id v1]
    | .zero => rfl
    | .succ m => by simp only [Tm.tsubst, Tm.tsubst_id m]
    | .natRec C z s u => by
        simp only [Tm.tsubst, TSub.lift_id, TSub.lift2_id, Ty.tsubst_id C, Tm.tsubst_id z, Tm.tsubst_id s, Tm.tsubst_id u]
    | .xH => rfl
    | .xO p => by simp only [Tm.tsubst, Tm.tsubst_id p]
    | .xI p => by simp only [Tm.tsubst, Tm.tsubst_id p]
    | .posRec C h o i u => by
        simp only [Tm.tsubst, TSub.lift_id, TSub.lift2_id, Ty.tsubst_id C,
          Tm.tsubst_id h, Tm.tsubst_id o, Tm.tsubst_id i, Tm.tsubst_id u]
    | .bzero => rfl
    | .bpos p => by simp only [Tm.tsubst, Tm.tsubst_id p]
    | .binRec C z p u => by
        simp only [Tm.tsubst, TSub.lift_id, Ty.tsubst_id C, Tm.tsubst_id z, Tm.tsubst_id p, Tm.tsubst_id u]
    | .lam A b => by simp only [Tm.tsubst, TSub.lift_id, Ty.tsubst_id A, Tm.tsubst_id b]
    | .app f a => by simp only [Tm.tsubst, Tm.tsubst_id f, Tm.tsubst_id a]
    | .pair a b => by simp only [Tm.tsubst, Tm.tsubst_id a, Tm.tsubst_id b]
    | .fst p => by simp only [Tm.tsubst, Tm.tsubst_id p]
    | .snd p => by simp only [Tm.tsubst, Tm.tsubst_id p]
    | .letIn e b => by simp only [Tm.tsubst, TSub.lift_id, Tm.tsubst_id e, Tm.tsubst_id b]
    | .plam b => by simp only [Tm.tsubst, TSub.liftDim_id, Tm.tsubst_id b]
    | .papp p _ => by simp only [Tm.tsubst, Tm.tsubst_id p]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tsubst, Tm.tsubst_id t, Tm.tsubst_id u]
    | .com A _ _ _ t b => by simp only [Tm.tsubst, TSub.liftDim_id, Ty.tsubst_id A, Tm.tsubst_id t, Tm.tsubst_id b]
    | .cBool => rfl
    | .cNat => rfl
    | .cPos => rfl
    | .cBinNat => rfl
    | .cPi a b => by simp only [Tm.tsubst, TSub.lift_id, Tm.tsubst_id a, Tm.tsubst_id b]
    | .cSigma a b => by simp only [Tm.tsubst, TSub.lift_id, Tm.tsubst_id a, Tm.tsubst_id b]
    | .cGlue _ t e b => by simp only [Tm.tsubst, Tm.tsubst_id t, Tm.tsubst_id e, Tm.tsubst_id b]
    | .glueTm _ t a => by simp only [Tm.tsubst, Tm.tsubst_id t, Tm.tsubst_id a]
    | .unglue _ e g => by simp only [Tm.tsubst, Tm.tsubst_id e, Tm.tsubst_id g]
end

theorem TSub.dmap_lift {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
    TSub.dmap σ (TSub.lift γ) = TSub.lift (TSub.dmap σ γ) := by
  funext x; cases x using Fin.cases with
  | zero => rfl
  | succ i => simp only [TSub.dmap, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]

theorem TSub.dmap_lift2 {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
    TSub.dmap σ (TSub.lift2 γ) = TSub.lift2 (TSub.dmap σ γ) := by
  simp only [TSub.lift2, TSub.dmap_lift]

theorem TSub.dmap_liftDim {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
    TSub.dmap (DSub.lift σ) (TSub.liftDim γ) = TSub.liftDim (TSub.dmap σ γ) := by
  funext x
  simp only [TSub.dmap, TSub.liftDim, Tm.dsubst_comp]
  rfl

theorem TSub.liftDim_lift {d m n : Nat} (γ : TSub d m n) :
    TSub.liftDim (TSub.lift γ) = TSub.lift (TSub.liftDim γ) :=
  TSub.dmap_lift DSub.wk γ

mutual
  theorem Ty.tsubst_dsubst_comm {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
      ∀ (A : Ty d n), (A.tsubst γ).dsubst σ = (A.dsubst σ).tsubst (TSub.dmap σ γ)
    | .bool => rfl
    | .nat => rfl
    | .pos => rfl
    | .binNat => rfl
    | .pi A B => by
        simp only [Ty.tsubst, Ty.dsubst, TSub.dmap_lift, Ty.tsubst_dsubst_comm σ γ A,
          Ty.tsubst_dsubst_comm σ (TSub.lift γ) B]
    | .sigma A B => by
        simp only [Ty.tsubst, Ty.dsubst, TSub.dmap_lift, Ty.tsubst_dsubst_comm σ γ A,
          Ty.tsubst_dsubst_comm σ (TSub.lift γ) B]
    | .pathP A a0 a1 => by
        simp only [Ty.tsubst, Ty.dsubst, TSub.dmap_liftDim, Ty.tsubst_dsubst_comm (DSub.lift σ) (TSub.liftDim γ) A,
          Tm.tsubst_dsubst_comm σ γ a0, Tm.tsubst_dsubst_comm σ γ a1]
    | .u0 => rfl
    | .el a => by simp only [Ty.tsubst, Ty.dsubst, Tm.tsubst_dsubst_comm σ γ a]
    | .glue φ T e B => by
        simp only [Ty.tsubst, Ty.dsubst, Ty.tsubst_dsubst_comm σ γ T, Tm.tsubst_dsubst_comm σ γ e, Ty.tsubst_dsubst_comm σ γ B]

  theorem Tm.tsubst_dsubst_comm {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
      ∀ (t : Tm d n), (t.tsubst γ).dsubst σ = (t.dsubst σ).tsubst (TSub.dmap σ γ)
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp only [Tm.tsubst, Tm.dsubst, TSub.dmap_lift, Ty.tsubst_dsubst_comm σ (TSub.lift γ) C,
          Tm.tsubst_dsubst_comm σ γ u, Tm.tsubst_dsubst_comm σ γ v0, Tm.tsubst_dsubst_comm σ γ v1]
    | .zero => rfl
    | .succ m => by simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ m]
    | .natRec C z s u => by
        simp only [Tm.tsubst, Tm.dsubst, TSub.dmap_lift, TSub.dmap_lift2, Ty.tsubst_dsubst_comm σ (TSub.lift γ) C,
          Tm.tsubst_dsubst_comm σ γ z, Tm.tsubst_dsubst_comm σ (TSub.lift2 γ) s, Tm.tsubst_dsubst_comm σ γ u]
    | .xH => rfl
    | .xO p => by simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ p]
    | .xI p => by simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ p]
    | .posRec C h o i u => by
        simp only [Tm.tsubst, Tm.dsubst, TSub.dmap_lift, TSub.dmap_lift2, Ty.tsubst_dsubst_comm σ (TSub.lift γ) C,
          Tm.tsubst_dsubst_comm σ γ h, Tm.tsubst_dsubst_comm σ (TSub.lift2 γ) o,
          Tm.tsubst_dsubst_comm σ (TSub.lift2 γ) i, Tm.tsubst_dsubst_comm σ γ u]
    | .bzero => rfl
    | .bpos p => by simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ p]
    | .binRec C z p u => by
        simp only [Tm.tsubst, Tm.dsubst, TSub.dmap_lift, Ty.tsubst_dsubst_comm σ (TSub.lift γ) C,
          Tm.tsubst_dsubst_comm σ γ z, Tm.tsubst_dsubst_comm σ (TSub.lift γ) p, Tm.tsubst_dsubst_comm σ γ u]
    | .lam A b => by
        simp only [Tm.tsubst, Tm.dsubst, TSub.dmap_lift, Ty.tsubst_dsubst_comm σ γ A, Tm.tsubst_dsubst_comm σ (TSub.lift γ) b]
    | .app f a => by simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ f, Tm.tsubst_dsubst_comm σ γ a]
    | .pair a b => by simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ a, Tm.tsubst_dsubst_comm σ γ b]
    | .fst p => by simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ p]
    | .snd p => by simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ p]
    | .letIn e b => by
        simp only [Tm.tsubst, Tm.dsubst, TSub.dmap_lift, Tm.tsubst_dsubst_comm σ γ e, Tm.tsubst_dsubst_comm σ (TSub.lift γ) b]
    | .plam b => by
        simp only [Tm.tsubst, Tm.dsubst, TSub.dmap_liftDim, Tm.tsubst_dsubst_comm (DSub.lift σ) (TSub.liftDim γ) b]
    | .papp p _ => by simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ p]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ t, Tm.tsubst_dsubst_comm σ γ u]
    | .com A _ _ _ t b => by
        simp only [Tm.tsubst, Tm.dsubst, TSub.dmap_liftDim,
          Ty.tsubst_dsubst_comm (DSub.lift σ) (TSub.liftDim γ) A,
          Tm.tsubst_dsubst_comm (DSub.lift σ) (TSub.liftDim γ) t, Tm.tsubst_dsubst_comm σ γ b]
    | .cBool => rfl
    | .cNat => rfl
    | .cPos => rfl
    | .cBinNat => rfl
    | .cPi a b => by
        simp only [Tm.tsubst, Tm.dsubst, TSub.dmap_lift, Tm.tsubst_dsubst_comm σ γ a, Tm.tsubst_dsubst_comm σ (TSub.lift γ) b]
    | .cSigma a b => by
        simp only [Tm.tsubst, Tm.dsubst, TSub.dmap_lift, Tm.tsubst_dsubst_comm σ γ a, Tm.tsubst_dsubst_comm σ (TSub.lift γ) b]
    | .cGlue _ t e b => by
        simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ t, Tm.tsubst_dsubst_comm σ γ e, Tm.tsubst_dsubst_comm σ γ b]
    | .glueTm _ t a => by simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ t, Tm.tsubst_dsubst_comm σ γ a]
    | .unglue _ e g => by simp only [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ e, Tm.tsubst_dsubst_comm σ γ g]
end

theorem TRen.lift_comp {l m n : Nat} (ρ2 : TRen l m) (ρ1 : TRen m n) :
    TRen.lift (fun x => ρ2 (ρ1 x)) = fun x => TRen.lift ρ2 (TRen.lift ρ1 x) := by
  funext x; cases x using Fin.cases <;> rfl

theorem TRen.lift2_comp {l m n : Nat} (ρ2 : TRen l m) (ρ1 : TRen m n) :
    TRen.lift2 (fun x => ρ2 (ρ1 x)) = fun x => TRen.lift2 ρ2 (TRen.lift2 ρ1 x) := by
  simp only [TRen.lift2, TRen.lift_comp]

mutual
  theorem Ty.tren_comp {d l m n : Nat} (ρ2 : TRen l m) (ρ1 : TRen m n) :
      ∀ (A : Ty d n), (A.tren ρ1).tren ρ2 = A.tren (fun x => ρ2 (ρ1 x))
    | .bool => rfl
    | .nat => rfl
    | .pos => rfl
    | .binNat => rfl
    | .pi A B => by simp only [Ty.tren, TRen.lift_comp, Ty.tren_comp ρ2 ρ1 A, Ty.tren_comp (TRen.lift ρ2) (TRen.lift ρ1) B]
    | .sigma A B => by simp only [Ty.tren, TRen.lift_comp, Ty.tren_comp ρ2 ρ1 A, Ty.tren_comp (TRen.lift ρ2) (TRen.lift ρ1) B]
    | .pathP A a0 a1 => by simp only [Ty.tren, Ty.tren_comp ρ2 ρ1 A, Tm.tren_comp ρ2 ρ1 a0, Tm.tren_comp ρ2 ρ1 a1]
    | .u0 => rfl
    | .el a => by simp only [Ty.tren, Tm.tren_comp ρ2 ρ1 a]
    | .glue _ T e B => by simp only [Ty.tren, Ty.tren_comp ρ2 ρ1 T, Tm.tren_comp ρ2 ρ1 e, Ty.tren_comp ρ2 ρ1 B]

  theorem Tm.tren_comp {d l m n : Nat} (ρ2 : TRen l m) (ρ1 : TRen m n) :
      ∀ (t : Tm d n), (t.tren ρ1).tren ρ2 = t.tren (fun x => ρ2 (ρ1 x))
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp only [Tm.tren, TRen.lift_comp, Ty.tren_comp (TRen.lift ρ2) (TRen.lift ρ1) C,
          Tm.tren_comp ρ2 ρ1 u, Tm.tren_comp ρ2 ρ1 v0, Tm.tren_comp ρ2 ρ1 v1]
    | .zero => rfl
    | .succ m => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 m]
    | .natRec C z s u => by
        simp only [Tm.tren, TRen.lift_comp, TRen.lift2_comp, Ty.tren_comp (TRen.lift ρ2) (TRen.lift ρ1) C,
          Tm.tren_comp ρ2 ρ1 z, Tm.tren_comp (TRen.lift2 ρ2) (TRen.lift2 ρ1) s, Tm.tren_comp ρ2 ρ1 u]
    | .xH => rfl
    | .xO p => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 p]
    | .xI p => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 p]
    | .posRec C h o i u => by
        simp only [Tm.tren, TRen.lift_comp, TRen.lift2_comp, Ty.tren_comp (TRen.lift ρ2) (TRen.lift ρ1) C,
          Tm.tren_comp ρ2 ρ1 h, Tm.tren_comp (TRen.lift2 ρ2) (TRen.lift2 ρ1) o,
          Tm.tren_comp (TRen.lift2 ρ2) (TRen.lift2 ρ1) i, Tm.tren_comp ρ2 ρ1 u]
    | .bzero => rfl
    | .bpos p => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 p]
    | .binRec C z p u => by
        simp only [Tm.tren, TRen.lift_comp, Ty.tren_comp (TRen.lift ρ2) (TRen.lift ρ1) C,
          Tm.tren_comp ρ2 ρ1 z, Tm.tren_comp (TRen.lift ρ2) (TRen.lift ρ1) p, Tm.tren_comp ρ2 ρ1 u]
    | .lam A b => by simp only [Tm.tren, TRen.lift_comp, Ty.tren_comp ρ2 ρ1 A, Tm.tren_comp (TRen.lift ρ2) (TRen.lift ρ1) b]
    | .app f a => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 f, Tm.tren_comp ρ2 ρ1 a]
    | .pair a b => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 a, Tm.tren_comp ρ2 ρ1 b]
    | .fst p => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 p]
    | .snd p => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 p]
    | .letIn e b => by simp only [Tm.tren, TRen.lift_comp, Tm.tren_comp ρ2 ρ1 e, Tm.tren_comp (TRen.lift ρ2) (TRen.lift ρ1) b]
    | .plam b => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 b]
    | .papp p _ => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 p]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 t, Tm.tren_comp ρ2 ρ1 u]
    | .com A _ _ _ t b => by simp only [Tm.tren, Ty.tren_comp ρ2 ρ1 A, Tm.tren_comp ρ2 ρ1 t, Tm.tren_comp ρ2 ρ1 b]
    | .cBool => rfl
    | .cNat => rfl
    | .cPos => rfl
    | .cBinNat => rfl
    | .cPi a b => by simp only [Tm.tren, TRen.lift_comp, Tm.tren_comp ρ2 ρ1 a, Tm.tren_comp (TRen.lift ρ2) (TRen.lift ρ1) b]
    | .cSigma a b => by simp only [Tm.tren, TRen.lift_comp, Tm.tren_comp ρ2 ρ1 a, Tm.tren_comp (TRen.lift ρ2) (TRen.lift ρ1) b]
    | .cGlue _ t e b => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 t, Tm.tren_comp ρ2 ρ1 e, Tm.tren_comp ρ2 ρ1 b]
    | .glueTm _ t a => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 t, Tm.tren_comp ρ2 ρ1 a]
    | .unglue _ e g => by simp only [Tm.tren, Tm.tren_comp ρ2 ρ1 e, Tm.tren_comp ρ2 ρ1 g]
end

theorem TSub.lift_ren {d k m n : Nat} (γ : TSub d k m) (ρ : TRen m n) :
    (fun x => TSub.lift γ (TRen.lift ρ x)) = TSub.lift (fun x => γ (ρ x)) := by
  funext x; cases x using Fin.cases <;> rfl

theorem TSub.lift2_ren {d k m n : Nat} (γ : TSub d k m) (ρ : TRen m n) :
    (fun x => TSub.lift2 γ (TRen.lift2 ρ x)) = TSub.lift2 (fun x => γ (ρ x)) := by
  simp only [TSub.lift2, TRen.lift2, TSub.lift_ren]

mutual
  theorem Ty.tsubst_tren {d k m n : Nat} (γ : TSub d k m) (ρ : TRen m n) :
      ∀ (A : Ty d n), (A.tren ρ).tsubst γ = A.tsubst (fun x => γ (ρ x))
    | .bool => rfl
    | .nat => rfl
    | .pos => rfl
    | .binNat => rfl
    | .pi A B => by
        simp only [Ty.tren, Ty.tsubst, TSub.lift_ren, Ty.tsubst_tren γ ρ A, Ty.tsubst_tren (TSub.lift γ) (TRen.lift ρ) B]
    | .sigma A B => by
        simp only [Ty.tren, Ty.tsubst, TSub.lift_ren, Ty.tsubst_tren γ ρ A, Ty.tsubst_tren (TSub.lift γ) (TRen.lift ρ) B]
    | .pathP A a0 a1 => by
        simp only [Ty.tren, Ty.tsubst, Ty.tsubst_tren (TSub.liftDim γ) ρ A, Tm.tsubst_tren γ ρ a0, Tm.tsubst_tren γ ρ a1]; rfl
    | .u0 => rfl
    | .el a => by simp only [Ty.tren, Ty.tsubst, Tm.tsubst_tren γ ρ a]
    | .glue _ T e B => by simp only [Ty.tren, Ty.tsubst, Ty.tsubst_tren γ ρ T, Tm.tsubst_tren γ ρ e, Ty.tsubst_tren γ ρ B]

  theorem Tm.tsubst_tren {d k m n : Nat} (γ : TSub d k m) (ρ : TRen m n) :
      ∀ (t : Tm d n), (t.tren ρ).tsubst γ = t.tsubst (fun x => γ (ρ x))
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp only [Tm.tren, Tm.tsubst, TSub.lift_ren, Ty.tsubst_tren (TSub.lift γ) (TRen.lift ρ) C,
          Tm.tsubst_tren γ ρ u, Tm.tsubst_tren γ ρ v0, Tm.tsubst_tren γ ρ v1]
    | .zero => rfl
    | .succ m => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ m]
    | .natRec C z s u => by
        simp only [Tm.tren, Tm.tsubst, TSub.lift_ren, TSub.lift2_ren, Ty.tsubst_tren (TSub.lift γ) (TRen.lift ρ) C,
          Tm.tsubst_tren γ ρ z, Tm.tsubst_tren (TSub.lift2 γ) (TRen.lift2 ρ) s, Tm.tsubst_tren γ ρ u]
    | .xH => rfl
    | .xO p => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ p]
    | .xI p => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ p]
    | .posRec C h o i u => by
        simp only [Tm.tren, Tm.tsubst, TSub.lift_ren, TSub.lift2_ren, Ty.tsubst_tren (TSub.lift γ) (TRen.lift ρ) C,
          Tm.tsubst_tren γ ρ h, Tm.tsubst_tren (TSub.lift2 γ) (TRen.lift2 ρ) o,
          Tm.tsubst_tren (TSub.lift2 γ) (TRen.lift2 ρ) i, Tm.tsubst_tren γ ρ u]
    | .bzero => rfl
    | .bpos p => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ p]
    | .binRec C z p u => by
        simp only [Tm.tren, Tm.tsubst, TSub.lift_ren, Ty.tsubst_tren (TSub.lift γ) (TRen.lift ρ) C,
          Tm.tsubst_tren γ ρ z, Tm.tsubst_tren (TSub.lift γ) (TRen.lift ρ) p, Tm.tsubst_tren γ ρ u]
    | .lam A b => by
        simp only [Tm.tren, Tm.tsubst, TSub.lift_ren, Ty.tsubst_tren γ ρ A, Tm.tsubst_tren (TSub.lift γ) (TRen.lift ρ) b]
    | .app f a => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ f, Tm.tsubst_tren γ ρ a]
    | .pair a b => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ a, Tm.tsubst_tren γ ρ b]
    | .fst p => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ p]
    | .snd p => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ p]
    | .letIn e b => by
        simp only [Tm.tren, Tm.tsubst, TSub.lift_ren, Tm.tsubst_tren γ ρ e, Tm.tsubst_tren (TSub.lift γ) (TRen.lift ρ) b]
    | .plam b => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren (TSub.liftDim γ) ρ b]; rfl
    | .papp p _ => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ p]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ t, Tm.tsubst_tren γ ρ u]
    | .com A _ _ _ t b => by
        simp only [Tm.tren, Tm.tsubst, Ty.tsubst_tren (TSub.liftDim γ) ρ A,
          Tm.tsubst_tren (TSub.liftDim γ) ρ t, Tm.tsubst_tren γ ρ b]; rfl
    | .cBool => rfl
    | .cNat => rfl
    | .cPos => rfl
    | .cBinNat => rfl
    | .cPi a b => by
        simp only [Tm.tren, Tm.tsubst, TSub.lift_ren, Tm.tsubst_tren γ ρ a, Tm.tsubst_tren (TSub.lift γ) (TRen.lift ρ) b]
    | .cSigma a b => by
        simp only [Tm.tren, Tm.tsubst, TSub.lift_ren, Tm.tsubst_tren γ ρ a, Tm.tsubst_tren (TSub.lift γ) (TRen.lift ρ) b]
    | .cGlue _ t e b => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ t, Tm.tsubst_tren γ ρ e, Tm.tsubst_tren γ ρ b]
    | .glueTm _ t a => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ t, Tm.tsubst_tren γ ρ a]
    | .unglue _ e g => by simp only [Tm.tren, Tm.tsubst, Tm.tsubst_tren γ ρ e, Tm.tsubst_tren γ ρ g]
end

theorem TSub.ren_lift {d k m n : Nat} (ρ : TRen k m) (γ : TSub d m n) :
    (fun x => (TSub.lift γ x).tren (TRen.lift ρ)) = TSub.lift (fun x => (γ x).tren ρ) := by
  funext x; cases x using Fin.cases with
  | zero => rfl
  | succ i => simp only [TSub.lift, Fin.cases_succ, Tm.tren_comp]; rfl

theorem TSub.ren_lift2 {d k m n : Nat} (ρ : TRen k m) (γ : TSub d m n) :
    (fun x => (TSub.lift2 γ x).tren (TRen.lift2 ρ)) = TSub.lift2 (fun x => (γ x).tren ρ) := by
  simp only [TSub.lift2, TRen.lift2, TSub.ren_lift]

theorem TSub.ren_liftDim {d k m n : Nat} (ρ : TRen k m) (γ : TSub d m n) :
    (fun x => (TSub.liftDim γ x).tren ρ) = TSub.liftDim (fun x => (γ x).tren ρ) := by
  funext x; simp only [TSub.liftDim, TSub.dmap, Tm.dsubst_tren_comm]

mutual
  theorem Ty.tren_tsubst {d k m n : Nat} (ρ : TRen k m) (γ : TSub d m n) :
      ∀ (A : Ty d n), (A.tsubst γ).tren ρ = A.tsubst (fun x => (γ x).tren ρ)
    | .bool => rfl
    | .nat => rfl
    | .pos => rfl
    | .binNat => rfl
    | .pi A B => by
        simp only [Ty.tren, Ty.tsubst, TSub.ren_lift, Ty.tren_tsubst ρ γ A, Ty.tren_tsubst (TRen.lift ρ) (TSub.lift γ) B]
    | .sigma A B => by
        simp only [Ty.tren, Ty.tsubst, TSub.ren_lift, Ty.tren_tsubst ρ γ A, Ty.tren_tsubst (TRen.lift ρ) (TSub.lift γ) B]
    | .pathP A a0 a1 => by
        simp only [Ty.tren, Ty.tsubst, TSub.ren_liftDim, Ty.tren_tsubst ρ (TSub.liftDim γ) A,
          Tm.tren_tsubst ρ γ a0, Tm.tren_tsubst ρ γ a1]
    | .u0 => rfl
    | .el a => by simp only [Ty.tren, Ty.tsubst, Tm.tren_tsubst ρ γ a]
    | .glue _ T e B => by simp only [Ty.tren, Ty.tsubst, Ty.tren_tsubst ρ γ T, Tm.tren_tsubst ρ γ e, Ty.tren_tsubst ρ γ B]

  theorem Tm.tren_tsubst {d k m n : Nat} (ρ : TRen k m) (γ : TSub d m n) :
      ∀ (t : Tm d n), (t.tsubst γ).tren ρ = t.tsubst (fun x => (γ x).tren ρ)
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp only [Tm.tren, Tm.tsubst, TSub.ren_lift, Ty.tren_tsubst (TRen.lift ρ) (TSub.lift γ) C,
          Tm.tren_tsubst ρ γ u, Tm.tren_tsubst ρ γ v0, Tm.tren_tsubst ρ γ v1]
    | .zero => rfl
    | .succ m => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ m]
    | .natRec C z s u => by
        simp only [Tm.tren, Tm.tsubst, TSub.ren_lift, TSub.ren_lift2, Ty.tren_tsubst (TRen.lift ρ) (TSub.lift γ) C,
          Tm.tren_tsubst ρ γ z, Tm.tren_tsubst (TRen.lift2 ρ) (TSub.lift2 γ) s, Tm.tren_tsubst ρ γ u]
    | .xH => rfl
    | .xO p => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ p]
    | .xI p => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ p]
    | .posRec C h o i u => by
        simp only [Tm.tren, Tm.tsubst, TSub.ren_lift, TSub.ren_lift2, Ty.tren_tsubst (TRen.lift ρ) (TSub.lift γ) C,
          Tm.tren_tsubst ρ γ h, Tm.tren_tsubst (TRen.lift2 ρ) (TSub.lift2 γ) o,
          Tm.tren_tsubst (TRen.lift2 ρ) (TSub.lift2 γ) i, Tm.tren_tsubst ρ γ u]
    | .bzero => rfl
    | .bpos p => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ p]
    | .binRec C z p u => by
        simp only [Tm.tren, Tm.tsubst, TSub.ren_lift, Ty.tren_tsubst (TRen.lift ρ) (TSub.lift γ) C,
          Tm.tren_tsubst ρ γ z, Tm.tren_tsubst (TRen.lift ρ) (TSub.lift γ) p, Tm.tren_tsubst ρ γ u]
    | .lam A b => by
        simp only [Tm.tren, Tm.tsubst, TSub.ren_lift, Ty.tren_tsubst ρ γ A, Tm.tren_tsubst (TRen.lift ρ) (TSub.lift γ) b]
    | .app f a => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ f, Tm.tren_tsubst ρ γ a]
    | .pair a b => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ a, Tm.tren_tsubst ρ γ b]
    | .fst p => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ p]
    | .snd p => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ p]
    | .letIn e b => by
        simp only [Tm.tren, Tm.tsubst, TSub.ren_lift, Tm.tren_tsubst ρ γ e, Tm.tren_tsubst (TRen.lift ρ) (TSub.lift γ) b]
    | .plam b => by simp only [Tm.tren, Tm.tsubst, TSub.ren_liftDim, Tm.tren_tsubst ρ (TSub.liftDim γ) b]
    | .papp p _ => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ p]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ t, Tm.tren_tsubst ρ γ u]
    | .com A _ _ _ t b => by
        simp only [Tm.tren, Tm.tsubst, TSub.ren_liftDim,
          Ty.tren_tsubst ρ (TSub.liftDim γ) A, Tm.tren_tsubst ρ (TSub.liftDim γ) t, Tm.tren_tsubst ρ γ b]
    | .cBool => rfl
    | .cNat => rfl
    | .cPos => rfl
    | .cBinNat => rfl
    | .cPi a b => by
        simp only [Tm.tren, Tm.tsubst, TSub.ren_lift, Tm.tren_tsubst ρ γ a, Tm.tren_tsubst (TRen.lift ρ) (TSub.lift γ) b]
    | .cSigma a b => by
        simp only [Tm.tren, Tm.tsubst, TSub.ren_lift, Tm.tren_tsubst ρ γ a, Tm.tren_tsubst (TRen.lift ρ) (TSub.lift γ) b]
    | .cGlue _ t e b => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ t, Tm.tren_tsubst ρ γ e, Tm.tren_tsubst ρ γ b]
    | .glueTm _ t a => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ t, Tm.tren_tsubst ρ γ a]
    | .unglue _ e g => by simp only [Tm.tren, Tm.tsubst, Tm.tren_tsubst ρ γ e, Tm.tren_tsubst ρ γ g]
end

theorem TSub.comp_lift {d k m n : Nat} (δ : TSub d k m) (γ : TSub d m n) :
    TSub.comp (TSub.lift δ) (TSub.lift γ) = TSub.lift (TSub.comp δ γ) := by
  funext x; cases x using Fin.cases with
  | zero => rfl
  | succ i => simp only [TSub.comp, TSub.lift, Fin.cases_succ, Tm.tsubst_tren, Tm.tren_tsubst]; rfl

theorem TSub.comp_lift2 {d k m n : Nat} (δ : TSub d k m) (γ : TSub d m n) :
    TSub.comp (TSub.lift2 δ) (TSub.lift2 γ) = TSub.lift2 (TSub.comp δ γ) := by
  simp only [TSub.lift2, TSub.comp_lift]

theorem TSub.comp_liftDim {d k m n : Nat} (δ : TSub d k m) (γ : TSub d m n) :
    TSub.comp (TSub.liftDim δ) (TSub.liftDim γ) = TSub.liftDim (TSub.comp δ γ) := by
  funext x; simp only [TSub.comp, TSub.liftDim, TSub.dmap, Tm.tsubst_dsubst_comm]

mutual
  theorem Ty.tsubst_comp {d k m n : Nat} (δ : TSub d k m) (γ : TSub d m n) :
      ∀ (A : Ty d n), (A.tsubst γ).tsubst δ = A.tsubst (TSub.comp δ γ)
    | .bool => rfl
    | .nat => rfl
    | .pos => rfl
    | .binNat => rfl
    | .pi A B => by
        simp only [Ty.tsubst, TSub.comp_lift, Ty.tsubst_comp δ γ A, Ty.tsubst_comp (TSub.lift δ) (TSub.lift γ) B]
    | .sigma A B => by
        simp only [Ty.tsubst, TSub.comp_lift, Ty.tsubst_comp δ γ A, Ty.tsubst_comp (TSub.lift δ) (TSub.lift γ) B]
    | .pathP A a0 a1 => by
        simp only [Ty.tsubst, TSub.comp_liftDim, Ty.tsubst_comp (TSub.liftDim δ) (TSub.liftDim γ) A,
          Tm.tsubst_comp δ γ a0, Tm.tsubst_comp δ γ a1]
    | .u0 => rfl
    | .el a => by simp only [Ty.tsubst, Tm.tsubst_comp δ γ a]
    | .glue _ T e B => by simp only [Ty.tsubst, Ty.tsubst_comp δ γ T, Tm.tsubst_comp δ γ e, Ty.tsubst_comp δ γ B]

  theorem Tm.tsubst_comp {d k m n : Nat} (δ : TSub d k m) (γ : TSub d m n) :
      ∀ (t : Tm d n), (t.tsubst γ).tsubst δ = t.tsubst (TSub.comp δ γ)
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp only [Tm.tsubst, TSub.comp_lift, Ty.tsubst_comp (TSub.lift δ) (TSub.lift γ) C,
          Tm.tsubst_comp δ γ u, Tm.tsubst_comp δ γ v0, Tm.tsubst_comp δ γ v1]
    | .zero => rfl
    | .succ m => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ m]
    | .natRec C z s u => by
        simp only [Tm.tsubst, TSub.comp_lift, TSub.comp_lift2, Ty.tsubst_comp (TSub.lift δ) (TSub.lift γ) C,
          Tm.tsubst_comp δ γ z, Tm.tsubst_comp (TSub.lift2 δ) (TSub.lift2 γ) s, Tm.tsubst_comp δ γ u]
    | .xH => rfl
    | .xO p => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ p]
    | .xI p => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ p]
    | .posRec C h o i u => by
        simp only [Tm.tsubst, TSub.comp_lift, TSub.comp_lift2, Ty.tsubst_comp (TSub.lift δ) (TSub.lift γ) C,
          Tm.tsubst_comp δ γ h, Tm.tsubst_comp (TSub.lift2 δ) (TSub.lift2 γ) o,
          Tm.tsubst_comp (TSub.lift2 δ) (TSub.lift2 γ) i, Tm.tsubst_comp δ γ u]
    | .bzero => rfl
    | .bpos p => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ p]
    | .binRec C z p u => by
        simp only [Tm.tsubst, TSub.comp_lift, Ty.tsubst_comp (TSub.lift δ) (TSub.lift γ) C,
          Tm.tsubst_comp δ γ z, Tm.tsubst_comp (TSub.lift δ) (TSub.lift γ) p, Tm.tsubst_comp δ γ u]
    | .lam A b => by
        simp only [Tm.tsubst, TSub.comp_lift, Ty.tsubst_comp δ γ A, Tm.tsubst_comp (TSub.lift δ) (TSub.lift γ) b]
    | .app f a => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ f, Tm.tsubst_comp δ γ a]
    | .pair a b => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ a, Tm.tsubst_comp δ γ b]
    | .fst p => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ p]
    | .snd p => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ p]
    | .letIn e b => by
        simp only [Tm.tsubst, TSub.comp_lift, Tm.tsubst_comp δ γ e, Tm.tsubst_comp (TSub.lift δ) (TSub.lift γ) b]
    | .plam b => by simp only [Tm.tsubst, TSub.comp_liftDim, Tm.tsubst_comp (TSub.liftDim δ) (TSub.liftDim γ) b]
    | .papp p _ => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ p]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ t, Tm.tsubst_comp δ γ u]
    | .com A _ _ _ t b => by
        simp only [Tm.tsubst, TSub.comp_liftDim, Ty.tsubst_comp (TSub.liftDim δ) (TSub.liftDim γ) A,
          Tm.tsubst_comp (TSub.liftDim δ) (TSub.liftDim γ) t, Tm.tsubst_comp δ γ b]
    | .cBool => rfl
    | .cNat => rfl
    | .cPos => rfl
    | .cBinNat => rfl
    | .cPi a b => by
        simp only [Tm.tsubst, TSub.comp_lift, Tm.tsubst_comp δ γ a, Tm.tsubst_comp (TSub.lift δ) (TSub.lift γ) b]
    | .cSigma a b => by
        simp only [Tm.tsubst, TSub.comp_lift, Tm.tsubst_comp δ γ a, Tm.tsubst_comp (TSub.lift δ) (TSub.lift γ) b]
    | .cGlue _ t e b => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ t, Tm.tsubst_comp δ γ e, Tm.tsubst_comp δ γ b]
    | .glueTm _ t a => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ t, Tm.tsubst_comp δ γ a]
    | .unglue _ e g => by simp only [Tm.tsubst, Tm.tsubst_comp δ γ e, Tm.tsubst_comp δ γ g]
end

theorem Tm.tsubst1_tsubst {d m n : Nat} (t : Tm d (n + 1)) (u : Tm d n) (γ : TSub d m n) :
    (t.tsubst1 u).tsubst γ = (t.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ) := by
  simp only [Tm.tsubst1, Tm.tsubst_comp]
  congr 1; funext x; cases x using Fin.cases with
  | zero => rfl
  | succ i =>
      simp only [TSub.comp, TSub.single, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
      exact (Tm.tsubst_id (γ i)).symm

theorem Ty.tsubst1_tsubst {d m n : Nat} (A : Ty d (n + 1)) (u : Tm d n) (γ : TSub d m n) :
    (A.tsubst1 u).tsubst γ = (A.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ) := by
  simp only [Ty.tsubst1, Ty.tsubst_comp]
  congr 1; funext x; cases x using Fin.cases with
  | zero => rfl
  | succ i =>
      simp only [TSub.comp, TSub.single, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
      exact (Tm.tsubst_id (γ i)).symm

theorem Tm.pair2_tsubst {d m n : Nat} (t : Tm d (n + 2)) (u0 u1 : Tm d n) (γ : TSub d m n) :
    (t.tsubst (TSub.pair2 u0 u1)).tsubst γ =
      (t.tsubst (TSub.lift2 γ)).tsubst (TSub.pair2 (u0.tsubst γ) (u1.tsubst γ)) := by
  simp only [Tm.tsubst_comp]
  congr 1; funext x; cases x using Fin.cases with
  | zero => rfl
  | succ x1 =>
      cases x1 using Fin.cases with
      | zero =>
          simp only [TSub.comp, TSub.pair2, TSub.lift2, TSub.lift, Fin.cases_succ, Fin.cases_zero,
            Tm.tsubst, Tm.tsubst_tren]
          rfl
      | succ i =>
          simp only [TSub.comp, TSub.pair2, TSub.lift2, TSub.lift, Fin.cases_succ,
            Tm.tsubst, Tm.tsubst_tren]
          exact (Tm.tsubst_id (γ i)).symm

theorem Tm.dsubst1_tsubst {d m n : Nat} (t : Tm (d + 1) n) (r : Dim d) (γ : TSub d m n) :
    (t.dsubst1 r).tsubst γ = (t.tsubst (TSub.liftDim γ)).dsubst1 r := by
  unfold Tm.dsubst1
  rw [Tm.tsubst_dsubst_comm]
  congr 1; funext x
  simp only [TSub.dmap, TSub.liftDim, Tm.dsubst_comp]
  have hid : DSub.comp (DSub.single r) DSub.wk = DSub.id := by funext i; rfl
  rw [hid, Tm.dsubst_id]

theorem Ty.dsubst1_tsubst {d m n : Nat} (A : Ty (d + 1) n) (r : Dim d) (γ : TSub d m n) :
    (A.dsubst1 r).tsubst γ = (A.tsubst (TSub.liftDim γ)).dsubst1 r := by
  unfold Ty.dsubst1
  rw [Ty.tsubst_dsubst_comm]
  congr 1; funext x
  simp only [TSub.dmap, TSub.liftDim, Tm.dsubst_comp]
  have hid : DSub.comp (DSub.single r) DSub.wk = DSub.id := by funext i; rfl
  rw [hid, Tm.dsubst_id]

theorem TSub.dmap_insert1 {d m n : Nat} (γ : TSub d m n) :
    TSub.dmap DSub.insert1 (TSub.liftDim γ) = TSub.liftDim (TSub.liftDim γ) := by
  funext x
  simp only [TSub.dmap, TSub.liftDim, Tm.dsubst_comp]
  rfl

theorem Ty.dshift_tsubst {d m n : Nat} (A : Ty d n) (γ : TSub d m n) :
    (A.dshift).tsubst (TSub.liftDim γ) = (A.tsubst γ).dshift :=
  (Ty.tsubst_dsubst_comm DSub.wk γ A).symm

theorem Tm.dshift_tsubst {d m n : Nat} (t : Tm d n) (γ : TSub d m n) :
    (t.dshift).tsubst (TSub.liftDim γ) = (t.tsubst γ).dshift :=
  (Tm.tsubst_dsubst_comm DSub.wk γ t).symm

theorem Ty.tshift_tsubst {d m n : Nat} (A : Ty d n) (γ : TSub d m n) :
    (A.tshift).tsubst (TSub.lift γ) = (A.tsubst γ).tshift := by
  unfold Ty.tshift
  rw [Ty.tsubst_tren, Ty.tren_tsubst]; rfl

theorem Tm.tshift_tsubst {d m n : Nat} (t : Tm d n) (γ : TSub d m n) :
    (t.tshift).tsubst (TSub.lift γ) = (t.tsubst γ).tshift := by
  unfold Tm.tshift
  rw [Tm.tsubst_tren, Tm.tren_tsubst]; rfl

/-! ### Dimension-Invariance Detector (`tryUnshiftDim?`, Used by `liftBool`) -/

/-- Lightweight dimension-invariance check for boolean conditions (`var x`, `tt`, `ff`, `app`, `fst`, `snd`). -/
def Tm.tryUnshiftDim? {d n : Nat} : Tm (d + 1) n → Option (Tm d n)
  | .var x => some (.var x)
  | .tt => some .tt
  | .ff => some .ff
  | .app f a => do
      let f0 ← f.tryUnshiftDim?
      let a0 ← a.tryUnshiftDim?
      some (.app f0 a0)
  | .fst p => do some (.fst (← p.tryUnshiftDim?))
  | .snd p => do some (.snd (← p.tryUnshiftDim?))
  | _ => none

theorem Tm.tryUnshiftDim?_sound {d n : Nat} (t : Tm (d + 1) n) (t0 : Tm d n)
    (h : t.tryUnshiftDim? = some t0) : t0.dshift = t := by
  cases t with
  | var _ => simp only [Tm.tryUnshiftDim?, Option.some.injEq] at h; subst h; rfl
  | tt => simp only [Tm.tryUnshiftDim?, Option.some.injEq] at h; subst h; rfl
  | ff => simp only [Tm.tryUnshiftDim?, Option.some.injEq] at h; subst h; rfl
  | app f a =>
      simp only [Tm.tryUnshiftDim?, Option.bind_eq_bind] at h
      cases hf : f.tryUnshiftDim? with
      | none => simp [hf] at h
      | some f0 =>
          cases ha : a.tryUnshiftDim? with
          | none => simp [hf, ha] at h
          | some a0 =>
              simp only [hf, ha, Option.bind_some, Option.some.injEq] at h
              subst h
              simp only [Tm.dshift, Tm.dsubst, Tm.tryUnshiftDim?_sound f f0 hf, Tm.tryUnshiftDim?_sound a a0 ha]
  | fst p =>
      simp only [Tm.tryUnshiftDim?, Option.bind_eq_bind] at h
      cases hp : p.tryUnshiftDim? with
      | none => simp [hp] at h
      | some p0 =>
          simp only [hp, Option.bind_some, Option.some.injEq] at h
          subst h
          simp only [Tm.dshift, Tm.dsubst, Tm.tryUnshiftDim?_sound p p0 hp]
  | snd p =>
      simp only [Tm.tryUnshiftDim?, Option.bind_eq_bind] at h
      cases hp : p.tryUnshiftDim? with
      | none => simp [hp] at h
      | some p0 =>
          simp only [hp, Option.bind_some, Option.some.injEq] at h
          subst h
          simp only [Tm.dshift, Tm.dsubst, Tm.tryUnshiftDim?_sound p p0 hp]
  | _ => simp only [Tm.tryUnshiftDim?] at h; cases h

/-! ## 2. Exact Angiuli et al. §2.8, §2.9, §2.11 Combinators & `ua` -/

def Tm.coe {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n :=
  .com A r r' .cbot .abort b

def hfiber {d n : Nat} (A B : Ty d n) (fn b : Tm d n) : Ty d n :=
  .sigma A (.pathP B.dshift.tshift (.app fn.tshift (.var 0)) b.tshift)

def isContr {d n : Nat} (C : Ty d n) : Ty d n :=
  .sigma C (.pi C.tshift (.pathP C.dshift.tshift.tshift (.var 1) (.var 0)))

def equivTy {d n : Nat} (A B : Ty d n) : Ty d n :=
  .sigma (.pi A B.tshift)
    (.pi B.tshift (isContr (hfiber A.tshift.tshift B.tshift.tshift (.var 1) (.var 0))))

/-- Identity equivalence `idEquiv A : Equiv A A` with center `(y, λ^I _. y)`. -/
def idEquiv {d n : Nat} (A : Ty d n) : Tm d n :=
  let fib := hfiber A.tshift A.tshift (.lam A.tshift (.var 0)) (.var 0)
  .pair (.lam A (.var 0))
    (.lam A (.pair (.pair (.var 0) (.plam (Tm.var 0).dshift))
      (.lam fib (.plam (.pair (.papp (Tm.snd (Tm.var 0)).dshift (.var 0))
        (.plam (.papp (Tm.snd (Tm.var 0)).dshift.dshift (.var 0))))))))

def uaC0 {d : Nat} : Cof (d + 1) := .ceq (.var 0) .zero
def uaC1 {d : Nat} : Cof (d + 1) := .ceq (.var 0) .one

/-- Univalence path `ua a b e : PathP (_. U 0) a b` (Cohen et al. Ex. 8 / Loquat `UaTyping.v`). -/
def uaLine {d n : Nat} (a b e : Tm d n) : Tm (d + 1) n :=
  .cGlue (.cor uaC0 uaC1)
    (.split uaC0 a.dshift uaC1 b.dshift)
    (.split uaC0 e.dshift uaC1 (idEquiv (.el b.dshift)))
    b.dshift

def ua {d n : Nat} (a b e : Tm d n) : Tm d n :=
  .plam (uaLine a b e)

/-- Angiuli et al. §2.8: `com` in `Π`. -/
def comPiReduct {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let back : Tm (d + 1) (n + 1) :=
    Tm.coe (A.tshift.dsubst DSub.insert1) r'.dshift (.var 0) (.var 0)
  let backAtR : Tm d (n + 1) := Tm.coe A.tshift r' r (.var 0)
  let B' : Ty (d + 1) (n + 1) := B.tsubst (TSub.replace0 back)
  .lam (A.dsubst1 r') (.com B' r r' φ (.app t.tshift back) (.app b.tshift backAtR))

/-- Angiuli et al. §2.9: `com` in `Σ`. -/
def comSigmaReduct {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let p1 : Tm d n := .com A r r' φ (.fst t) (.fst b)
  let fill1 : Tm (d + 1) n :=
    .com (A.dsubst DSub.insert1) r.dshift (.var 0) φ.dshift (.fst (t.dsubst DSub.insert1)) (Tm.fst b).dshift
  let p2 : Tm d n := .com (B.tsubst1 fill1) r r' φ (.snd t) (.snd b)
  .pair p1 p2

/-- Angiuli et al. §2.11 (`ComGlue.v`): `glue_to_fiber`, `contr_extend`, `wglue`, `icom_glue`, `com_glue`. -/
def glueToFiber {d n : Nat} (α : Cof d) (f g : Tm d n) : Tm d n :=
  .pair g (.plam (Tm.unglue α f g).dshift)

def contrExtend {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) : Tm d n :=
  .com A.dshift .zero .one β (.papp (.app (Tm.snd contr).dshift x.dshift) (.var 0)) (.fst contr)

def wglue {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (h b : Tm d n) (β : Cof d) (g : Tm d n) : Tm d n :=
  .glueTm α (.fst h)
    (.com B.dshift .one .zero (.cor α β)
      (.split α.dshift (.papp (Tm.snd h).dshift (.var 0)) β.dshift (Tm.unglue α f g).dshift)
      b)

def icomGlue {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let α' := α.dsubst1 r'
  let f' := f.dsubst1 r'
  let B' := B.dsubst1 r'
  let b' := .com B r r' c (.unglue α f t) (.unglue (α.dsubst1 r) (f.dsubst1 r) b)
  let δ := .cor c (.ceq r r')
  let g := .split c (t.dsubst1 r') (.ceq r r') b
  let Afib := hfiber (T.dsubst1 r') B' (.fst f') b'
  wglue α' f' B' (contrExtend Afib (.app (.snd f') b') δ (glueToFiber α' f' g)) b' δ g

def comGlueReduct {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let fillT := .com (T.dsubst DSub.insert1) r.dshift (.var 0) c.dshift (t.dsubst DSub.insert1) b.dshift
  icomGlue α T f B r r' (.cor c (.call α)) (.split c.dshift t (Cof.call α).dshift fillT) b

/-! ### `tsubst` Commutation for `comPiReduct`, `comSigmaReduct`, `comGlueReduct` -/

theorem comPiReduct_tsubst {d m n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) (γ : TSub d m n) :
    (comPiReduct A B r r' φ t b).tsubst γ =
      comPiReduct (A.tsubst (TSub.liftDim γ)) (B.tsubst (TSub.lift (TSub.liftDim γ)))
        r r' φ (t.tsubst (TSub.liftDim γ)) (b.tsubst γ) := by
  unfold comPiReduct Tm.coe
  simp only [Tm.tsubst, Ty.dsubst1_tsubst, Tm.tshift_tsubst, Ty.tshift_tsubst, TSub.liftDim_lift]
  have h1 : (A.tshift.dsubst DSub.insert1).tsubst (TSub.lift (TSub.liftDim (TSub.liftDim γ))) =
      ((A.tsubst (TSub.liftDim γ)).tshift).dsubst DSub.insert1 := by
    rw [← TSub.dmap_insert1, ← TSub.dmap_lift, ← Ty.tsubst_dsubst_comm, Ty.tshift_tsubst]
  have hB : (B.tsubst (TSub.replace0
        (.com (A.tshift.dsubst DSub.insert1) r'.dshift (.var 0) .cbot .abort (.var 0)))).tsubst
        (TSub.lift (TSub.liftDim γ)) =
      (B.tsubst (TSub.lift (TSub.liftDim γ))).tsubst
        (TSub.replace0 (.com ((A.tsubst (TSub.liftDim γ)).tshift.dsubst DSub.insert1)
          r'.dshift (.var 0) .cbot .abort (.var 0))) := by
    simp only [Ty.tsubst_comp]
    congr 1; funext x; cases x using Fin.cases with
    | zero =>
        simp only [TSub.comp, TSub.replace0, TSub.lift, Fin.cases_zero, Tm.tsubst, TSub.liftDim_lift, h1]
    | succ i =>
        simp only [TSub.comp, TSub.replace0, TSub.lift, TSub.liftDim, TSub.dmap, Fin.cases_succ,
          Tm.tsubst, Tm.tsubst_tren]
        have hren : ∀ (u : Tm (d + 1) m), u.tsubst (fun y => Tm.var y.succ) = u.tshift := by
          intro u
          have := (Tm.tsubst_tren (TSub.id (d := d + 1) (n := m + 1)) TRen.wk u).symm
          rw [Tm.tsubst_id] at this
          exact this
        change (Tm.dsubst DSub.wk (γ i)).tshift = (Tm.dsubst DSub.wk (γ i)).tsubst (fun y => Tm.var y.succ)
        exact (hren _).symm
  rw [h1, hB]
  rfl

theorem comSigmaReduct_tsubst {d m n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) (γ : TSub d m n) :
    (comSigmaReduct A B r r' φ t b).tsubst γ =
      comSigmaReduct (A.tsubst (TSub.liftDim γ)) (B.tsubst (TSub.lift (TSub.liftDim γ)))
        r r' φ (t.tsubst (TSub.liftDim γ)) (b.tsubst γ) := by
  unfold comSigmaReduct
  simp only [Tm.tsubst, Ty.tsubst1_tsubst, ← TSub.dmap_insert1, ← Ty.tsubst_dsubst_comm,
    ← Tm.tsubst_dsubst_comm, Tm.dshift_tsubst]

theorem hfiber_tsubst {d m n : Nat} (A B : Ty d n) (fn b : Tm d n) (γ : TSub d m n) :
    (hfiber A B fn b).tsubst γ = hfiber (A.tsubst γ) (B.tsubst γ) (fn.tsubst γ) (b.tsubst γ) := by
  unfold hfiber
  simp only [Ty.tsubst, Tm.tsubst, Tm.tshift_tsubst, TSub.liftDim_lift, Ty.tshift_tsubst, Ty.dshift_tsubst]
  rfl

theorem comGlueReduct_tsubst {d m n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n)
    (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) (γ : TSub d m n) :
    (comGlueReduct α T f B r r' c t b).tsubst γ =
      comGlueReduct α (T.tsubst (TSub.liftDim γ)) (f.tsubst (TSub.liftDim γ))
        (B.tsubst (TSub.liftDim γ)) r r' c (t.tsubst (TSub.liftDim γ)) (b.tsubst γ) := by
  unfold comGlueReduct icomGlue wglue contrExtend glueToFiber
  simp only [Tm.tsubst, hfiber_tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst,
    Ty.dshift_tsubst, Tm.dshift_tsubst, ← TSub.dmap_insert1, ← Ty.tsubst_dsubst_comm,
    ← Tm.tsubst_dsubst_comm]

/-! ### `dsubst` Commutation for `comPiReduct`, `comSigmaReduct`, `comGlueReduct` -/

theorem DSub.single_comp {k d : Nat} (σ : DSub k d) (r : Dim d) :
    DSub.comp σ (DSub.single r) = DSub.comp (DSub.single (r.subst σ)) (DSub.lift σ) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      simp only [DSub.comp, DSub.single, DSub.lift, Fin.cases_succ, Dim.subst]
      cases σ j <;> rfl

theorem DSub.wk_comp {k d : Nat} (σ : DSub k d) :
    DSub.comp (DSub.lift σ) DSub.wk = DSub.comp DSub.wk σ := by
  funext i; rfl

theorem DSub.insert1_comp {k d : Nat} (σ : DSub k d) :
    DSub.comp (DSub.lift (DSub.lift σ)) DSub.insert1 = DSub.comp DSub.insert1 (DSub.lift σ) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      simp only [DSub.comp, DSub.insert1, DSub.lift, Fin.cases_succ, Dim.subst]
      cases h : σ j with
      | zero => rfl
      | one => rfl
      | var m => rfl

theorem Tm.dsubst1_dsubst {k d n : Nat} (t : Tm (d + 1) n) (r : Dim d) (σ : DSub k d) :
    (t.dsubst1 r).dsubst σ = (t.dsubst (DSub.lift σ)).dsubst1 (r.subst σ) := by
  simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.single_comp]

theorem Ty.dsubst1_dsubst {k d n : Nat} (A : Ty (d + 1) n) (r : Dim d) (σ : DSub k d) :
    (A.dsubst1 r).dsubst σ = (A.dsubst (DSub.lift σ)).dsubst1 (r.subst σ) := by
  simp only [Ty.dsubst1, Ty.dsubst_comp, DSub.single_comp]

theorem Cof.dsubst1_dsubst {k d : Nat} (φ : Cof (d + 1)) (r : Dim d) (σ : DSub k d) :
    (φ.dsubst1 r).dsubst σ = (φ.dsubst (DSub.lift σ)).dsubst1 (r.subst σ) := by
  simp only [Cof.dsubst1, Cof.dsubst_comp, DSub.single_comp]

theorem Tm.dshift_dsubst {k d n : Nat} (t : Tm d n) (σ : DSub k d) :
    t.dshift.dsubst (DSub.lift σ) = (t.dsubst σ).dshift := by
  simp only [Tm.dshift, Tm.dsubst_comp, DSub.wk_comp]

theorem Ty.dshift_dsubst {k d n : Nat} (A : Ty d n) (σ : DSub k d) :
    A.dshift.dsubst (DSub.lift σ) = (A.dsubst σ).dshift := by
  simp only [Ty.dshift, Ty.dsubst_comp, DSub.wk_comp]

theorem Cof.dshift_dsubst {k d : Nat} (φ : Cof d) (σ : DSub k d) :
    φ.dshift.dsubst (DSub.lift σ) = (φ.dsubst σ).dshift := by
  simp only [Cof.dshift, Cof.dsubst_comp, DSub.wk_comp]

theorem Dim.dshift_subst {k d : Nat} (r : Dim d) (σ : DSub k d) :
    r.dshift.subst (DSub.lift σ) = (r.subst σ).dshift := by
  simp only [Dim.dshift, Dim.subst_comp, DSub.wk_comp]

theorem Tm.tsubst1_dsubst {k d n : Nat} (t : Tm d (n + 1)) (u : Tm d n) (σ : DSub k d) :
    (t.tsubst1 u).dsubst σ = (t.dsubst σ).tsubst1 (u.dsubst σ) := by
  simp only [Tm.tsubst1, Tm.tsubst_dsubst_comm]
  congr 1; funext x; cases x using Fin.cases <;> rfl

theorem Ty.tsubst1_dsubst {k d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) (σ : DSub k d) :
    (A.tsubst1 u).dsubst σ = (A.dsubst σ).tsubst1 (u.dsubst σ) := by
  simp only [Ty.tsubst1, Ty.tsubst_dsubst_comm]
  congr 1; funext x; cases x using Fin.cases <;> rfl

theorem Tm.pair2_dsubst {k d n : Nat} (t : Tm d (n + 2)) (u0 u1 : Tm d n) (σ : DSub k d) :
    (t.tsubst (TSub.pair2 u0 u1)).dsubst σ = (t.dsubst σ).tsubst (TSub.pair2 (u0.dsubst σ) (u1.dsubst σ)) := by
  simp only [Tm.tsubst_dsubst_comm]
  congr 1; funext x; cases x using Fin.cases with
  | zero => rfl
  | succ x1 => cases x1 using Fin.cases <;> rfl

theorem comPiReduct_dsubst {k d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) (σ : DSub k d) :
    (comPiReduct A B r r' φ t b).dsubst σ =
      comPiReduct (A.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ))
        (r.subst σ) (r'.subst σ) (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  unfold comPiReduct Tm.coe
  have h1 : (A.tshift.dsubst DSub.insert1).dsubst (DSub.lift (DSub.lift σ)) =
      ((A.dsubst (DSub.lift σ)).tshift).dsubst DSub.insert1 := by
    rw [Ty.dsubst_comp, DSub.insert1_comp, ← Ty.dsubst_comp, Ty.dsubst_tren_comm]
  have hB : (B.tsubst (TSub.replace0
        (.com (A.tshift.dsubst DSub.insert1) r'.dshift (.var 0) .cbot .abort (.var 0)))).dsubst (DSub.lift σ) =
      (B.dsubst (DSub.lift σ)).tsubst
        (TSub.replace0 (.com ((A.dsubst (DSub.lift σ)).tshift.dsubst DSub.insert1)
          (r'.subst σ).dshift (.var 0) .cbot .abort (.var 0))) := by
    rw [Ty.tsubst_dsubst_comm]
    congr 1; funext x; cases x using Fin.cases with
    | zero =>
        simp only [TSub.dmap, TSub.replace0, Fin.cases_zero, Tm.dsubst, Dim.dshift_subst, h1]
        rfl
    | succ _ => rfl
  simp only [Tm.dsubst, Ty.dsubst1_dsubst, Dim.dshift_subst, h1, hB]
  simp only [Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]
  rfl

theorem comSigmaReduct_dsubst {k d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) (σ : DSub k d) :
    (comSigmaReduct A B r r' φ t b).dsubst σ =
      comSigmaReduct (A.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ))
        (r.subst σ) (r'.subst σ) (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  unfold comSigmaReduct
  simp only [Tm.dsubst, Ty.tsubst1_dsubst, Ty.dsubst_comp, Tm.dsubst_comp, DSub.insert1_comp,
    Dim.dshift_subst, Cof.dshift_dsubst]
  rfl

theorem hfiber_dsubst {k d n : Nat} (A B : Ty d n) (fn b : Tm d n) (σ : DSub k d) :
    (hfiber A B fn b).dsubst σ = hfiber (A.dsubst σ) (B.dsubst σ) (fn.dsubst σ) (b.dsubst σ) := by
  unfold hfiber
  simp only [Ty.dsubst, Tm.dsubst, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm, Ty.dshift_dsubst]

theorem glueToFiber_dsubst {k d n : Nat} (α : Cof d) (f g : Tm d n) (σ : DSub k d) :
    (glueToFiber α f g).dsubst σ = glueToFiber (α.dsubst σ) (f.dsubst σ) (g.dsubst σ) := by
  unfold glueToFiber
  simp only [Tm.dsubst, Cof.dshift_dsubst, Tm.dshift_dsubst]

theorem contrExtend_dsubst {k d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d)
    (x : Tm d n) (σ : DSub k d) :
    (contrExtend A contr β x).dsubst σ =
      contrExtend (A.dsubst σ) (contr.dsubst σ) (β.dsubst σ) (x.dsubst σ) := by
  unfold contrExtend
  simp only [Tm.dsubst, Dim.subst, Ty.dshift_dsubst, Tm.dshift_dsubst]
  rfl

theorem wglue_dsubst {k d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) (σ : DSub k d) :
    (wglue α f B h b β g).dsubst σ =
      wglue (α.dsubst σ) (f.dsubst σ) (B.dsubst σ) (h.dsubst σ) (b.dsubst σ) (β.dsubst σ) (g.dsubst σ) := by
  unfold wglue
  simp only [Tm.dsubst, Cof.dsubst, Dim.subst, Ty.dshift_dsubst, Tm.dshift_dsubst, Cof.dshift_dsubst]
  rfl

theorem icomGlue_dsubst {k d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n)
    (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) (σ : DSub k d) :
    (icomGlue α T f B r r' c t b).dsubst σ =
      icomGlue (α.dsubst (DSub.lift σ)) (T.dsubst (DSub.lift σ)) (f.dsubst (DSub.lift σ))
        (B.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ) (c.dsubst σ)
        (t.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  unfold icomGlue
  simp only [wglue_dsubst, contrExtend_dsubst, glueToFiber_dsubst, hfiber_dsubst,
    Tm.dsubst, Cof.dsubst, Cof.dsubst1_dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]

theorem comGlueReduct_dsubst {k d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n)
    (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) (σ : DSub k d) :
    (comGlueReduct α T f B r r' c t b).dsubst σ =
      comGlueReduct (α.dsubst (DSub.lift σ)) (T.dsubst (DSub.lift σ)) (f.dsubst (DSub.lift σ))
        (B.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ) (c.dsubst σ)
        (t.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  unfold comGlueReduct
  rw [icomGlue_dsubst]
  simp only [Cof.dsubst, Tm.dsubst, Dim.dshift_subst,
    Cof.dsubst_comp, Ty.dsubst_comp, Tm.dsubst_comp, DSub.insert1_comp, DSub.wk_comp, DSub.lift_comp]
  rfl

/-! ## 3. Declarative `F3` Equality (`TyEq`, `TmEq`) & Substitution Stability -/

abbrev FaceShift {d : Nat} (Φ : List (Cof d)) : List (Cof (d + 1)) := Φ.map Cof.dshift

mutual
  inductive TyEq : {d n : Nat} → List (Cof d) → Ty d n → Ty d n → Prop where
    | refl : TyEq Φ A A
    | symm : TyEq Φ A B → TyEq Φ B A
    | trans : TyEq Φ A B → TyEq Φ B C → TyEq Φ A C
    | absurd : Entails Φ .cbot → TyEq Φ A B
    | pi : TyEq Φ A A' → TyEq Φ B B' → TyEq Φ (.pi A B) (.pi A' B')
    | sigma : TyEq Φ A A' → TyEq Φ B B' → TyEq Φ (.sigma A B) (.sigma A' B')
    | pathP : TyEq (FaceShift Φ) A A' → TmEq Φ a0 a0' → TmEq Φ a1 a1' →
        TyEq Φ (.pathP A a0 a1) (.pathP A' a0' a1')
    | el : TmEq Φ a a' → TyEq Φ (.el a) (.el a')
    | glue_cong : TyEq (φ :: Φ) T T' → TmEq (φ :: Φ) e e' → TyEq Φ B B' →
        TyEq Φ (.glue φ T e B) (.glue φ T' e' B')
    | el_cBool : TyEq Φ (.el .cBool) .bool
    | el_cNat : TyEq Φ (.el .cNat) .nat
    | el_cPos : TyEq Φ (.el .cPos) .pos
    | el_cBinNat : TyEq Φ (.el .cBinNat) .binNat
    | el_cPi : TyEq Φ (.el (.cPi a b)) (.pi (.el a) (.el b))
    | el_cSigma : TyEq Φ (.el (.cSigma a b)) (.sigma (.el a) (.el b))
    | el_cGlue : TyEq Φ (.el (.cGlue φ t e b)) (.glue φ (.el t) e (.el b))
    | glue_face : Entails Φ φ → TyEq Φ (.glue φ T e B) T

  inductive TmEq : {d n : Nat} → List (Cof d) → Tm d n → Tm d n → Prop where
    | refl : TmEq Φ t t
    | symm : TmEq Φ t u → TmEq Φ u t
    | trans : TmEq Φ t u → TmEq Φ u v → TmEq Φ t v
    | absurd : Entails Φ .cbot → TmEq Φ t u
    | boolRec : TyEq Φ C C' → TmEq Φ u u' → TmEq Φ v0 v0' → TmEq Φ v1 v1' →
        TmEq Φ (.boolRec C u v0 v1) (.boolRec C' u' v0' v1')
    | succ : TmEq Φ k k' → TmEq Φ (.succ k) (.succ k')
    | natRec : TyEq Φ C C' → TmEq Φ z z' → TmEq Φ s s' → TmEq Φ u u' →
        TmEq Φ (.natRec C z s u) (.natRec C' z' s' u')
    | xO : TmEq Φ p p' → TmEq Φ (.xO p) (.xO p')
    | xI : TmEq Φ p p' → TmEq Φ (.xI p) (.xI p')
    | posRec : TyEq Φ C C' → TmEq Φ h h' → TmEq Φ o o' → TmEq Φ i i' → TmEq Φ u u' →
        TmEq Φ (.posRec C h o i u) (.posRec C' h' o' i' u')
    | bpos : TmEq Φ p p' → TmEq Φ (.bpos p) (.bpos p')
    | binRec : TyEq Φ C C' → TmEq Φ z z' → TmEq Φ p p' → TmEq Φ u u' →
        TmEq Φ (.binRec C z p u) (.binRec C' z' p' u')
    | lam : TyEq Φ A A' → TmEq Φ b b' → TmEq Φ (.lam A b) (.lam A' b')
    | app : TmEq Φ f f' → TmEq Φ a a' → TmEq Φ (.app f a) (.app f' a')
    | pair : TmEq Φ a a' → TmEq Φ b b' → TmEq Φ (.pair a b) (.pair a' b')
    | fst : TmEq Φ p p' → TmEq Φ (.fst p) (.fst p')
    | snd : TmEq Φ p p' → TmEq Φ (.snd p) (.snd p')
    | letIn : TmEq Φ e e' → TmEq Φ b b' → TmEq Φ (.letIn e b) (.letIn e' b')
    | plam : TmEq (FaceShift Φ) b b' → TmEq Φ (.plam b) (.plam b')
    | papp : TmEq Φ p p' → Entails Φ (.ceq r r') → TmEq Φ (.papp p r) (.papp p' r')
    | split_cong : TmEq (φ :: Φ) t t' → TmEq (ψ :: Φ) u u' →
        TmEq Φ (.split φ t ψ u) (.split φ t' ψ u')
    | com_cong : TyEq (FaceShift Φ) A A' → TmEq (φ.dshift :: FaceShift Φ) t t' → TmEq Φ b b' →
        TmEq Φ (.com A r r' φ t b) (.com A' r r' φ t' b')
    | glueTm_cong : TmEq (φ :: Φ) t t' → TmEq Φ a a' →
        TmEq Φ (.glueTm φ t a) (.glueTm φ t' a')
    | unglue_cong : TmEq (φ :: Φ) e e' → TmEq Φ g g' →
        TmEq Φ (.unglue φ e g) (.unglue φ e' g')
    -- β / computation rules
    | boolRec_tt : TmEq Φ (.boolRec C .tt v0 v1) v0
    | boolRec_ff : TmEq Φ (.boolRec C .ff v0 v1) v1
    | natRec_zero : TmEq Φ (.natRec C z s .zero) z
    | natRec_succ : TmEq Φ (.natRec C z s (.succ k)) (s.tsubst (TSub.pair2 (.natRec C z s k) k))
    | posRec_xH : TmEq Φ (.posRec C h o i .xH) h
    | posRec_xO : TmEq Φ (.posRec C h o i (.xO p)) (o.tsubst (TSub.pair2 (.posRec C h o i p) p))
    | posRec_xI : TmEq Φ (.posRec C h o i (.xI p)) (i.tsubst (TSub.pair2 (.posRec C h o i p) p))
    | binRec_bzero : TmEq Φ (.binRec C z p .bzero) z
    | binRec_bpos : TmEq Φ (.binRec C z p (.bpos q)) (p.tsubst1 q)
    | beta_pi : TmEq Φ (.app (.lam A body) a) (body.tsubst1 a)
    | fst_pair : TmEq Φ (.fst (.pair a b)) a
    | snd_pair : TmEq Φ (.snd (.pair a b)) b
    | letIn_beta : TmEq Φ (.letIn e body) (body.tsubst1 e)
    | beta_pathP : TmEq Φ (.papp (.plam body) r) (body.dsubst1 r)
    | split_l : Entails Φ φ → TmEq Φ (.split φ t ψ u) t
    | split_r : Entails Φ ψ → TmEq Φ (.split φ t ψ u) u
    | glue_face : Entails Φ φ → TmEq Φ (.glueTm φ t a) t
    | unglue_face : Entails Φ φ → TmEq Φ (.unglue φ e g) (.app (.fst e) g)
    | unglue_glue : TmEq Φ (.unglue φ e (.glueTm φ t a)) a
    | com_refl : Entails Φ (.ceq r r') → TmEq Φ (.com A r r' φ t b) b
    | com_tube : Entails Φ φ → TmEq Φ (.com A r r' φ t b) (t.dsubst1 r')
    | com_bool_tt : TmEq (φ.dshift :: FaceShift Φ) t .tt → TmEq Φ b .tt →
        TmEq Φ (.com .bool r r' φ t b) .tt
    | com_bool_ff : TmEq (φ.dshift :: FaceShift Φ) t .ff → TmEq Φ b .ff →
        TmEq Φ (.com .bool r r' φ t b) .ff
    | com_nat_zero : TmEq (φ.dshift :: FaceShift Φ) t .zero → TmEq Φ b .zero →
        TmEq Φ (.com .nat r r' φ t b) .zero
    | com_nat_succ : TmEq (φ.dshift :: FaceShift Φ) t (.succ t') → TmEq Φ b (.succ b') →
        TmEq Φ (.com .nat r r' φ t b) (.succ (.com .nat r r' φ t' b'))
    | com_pos_xH : TmEq (φ.dshift :: FaceShift Φ) t .xH → TmEq Φ b .xH →
        TmEq Φ (.com .pos r r' φ t b) .xH
    | com_pos_xO : TmEq (φ.dshift :: FaceShift Φ) t (.xO t') → TmEq Φ b (.xO b') →
        TmEq Φ (.com .pos r r' φ t b) (.xO (.com .pos r r' φ t' b'))
    | com_pos_xI : TmEq (φ.dshift :: FaceShift Φ) t (.xI t') → TmEq Φ b (.xI b') →
        TmEq Φ (.com .pos r r' φ t b) (.xI (.com .pos r r' φ t' b'))
    | com_bin_bzero : TmEq (φ.dshift :: FaceShift Φ) t .bzero → TmEq Φ b .bzero →
        TmEq Φ (.com .binNat r r' φ t b) .bzero
    | com_bin_bpos : TmEq (φ.dshift :: FaceShift Φ) t (.bpos t') → TmEq Φ b (.bpos b') →
        TmEq Φ (.com .binNat r r' φ t b) (.bpos (.com .pos r r' φ t' b'))
    | com_pi : TmEq Φ (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b)
    | com_sigma : TmEq Φ (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b)
    | com_glue : TmEq Φ (.com (.glue α T e B) r r' φ t b) (comGlueReduct α T e B r r' φ t b)
end

/-! ### Term-Substitution Stability of `TyEq` / `TmEq` (Direct Structural Recursion on `Prop`) -/

mutual
  theorem TyEq.tsubst : ∀ {d n : Nat} {Φ : List (Cof d)} {A B : Ty d n},
      TyEq Φ A B → ∀ {m : Nat} (γ : TSub d m n), TyEq Φ (A.tsubst γ) (B.tsubst γ)
    | _, _, _, _, _, .refl, _, _ => .refl
    | _, _, _, _, _, .symm h1, _, γ => .symm (h1.tsubst γ)
    | _, _, _, _, _, .trans h1 h2, _, γ => .trans (h1.tsubst γ) (h2.tsubst γ)
    | _, _, _, _, _, .absurd hbot, _, _ => .absurd hbot
    | _, _, _, _, _, .pi hA hB, _, γ => .pi (hA.tsubst γ) (hB.tsubst (TSub.lift γ))
    | _, _, _, _, _, .sigma hA hB, _, γ => .sigma (hA.tsubst γ) (hB.tsubst (TSub.lift γ))
    | _, _, _, _, _, .pathP hA h0 h1, _, γ => .pathP (hA.tsubst (TSub.liftDim γ)) (h0.tsubst γ) (h1.tsubst γ)
    | _, _, _, _, _, .el ha, _, γ => .el (ha.tsubst γ)
    | _, _, _, _, _, .glue_cong hT he hB, _, γ => .glue_cong (hT.tsubst γ) (he.tsubst γ) (hB.tsubst γ)
    | _, _, _, _, _, .el_cBool, _, _ => .el_cBool
    | _, _, _, _, _, .el_cNat, _, _ => .el_cNat
    | _, _, _, _, _, .el_cPos, _, _ => .el_cPos
    | _, _, _, _, _, .el_cBinNat, _, _ => .el_cBinNat
    | _, _, _, _, _, .el_cPi, _, _ => .el_cPi
    | _, _, _, _, _, .el_cSigma, _, _ => .el_cSigma
    | _, _, _, _, _, .el_cGlue, _, _ => .el_cGlue
    | _, _, _, _, _, .glue_face hφ, _, _ => .glue_face hφ

  theorem TmEq.tsubst : ∀ {d n : Nat} {Φ : List (Cof d)} {t u : Tm d n},
      TmEq Φ t u → ∀ {m : Nat} (γ : TSub d m n), TmEq Φ (t.tsubst γ) (u.tsubst γ)
    | _, _, _, _, _, .refl, _, _ => .refl
    | _, _, _, _, _, .symm h1, _, γ => .symm (h1.tsubst γ)
    | _, _, _, _, _, .trans h1 h2, _, γ => .trans (h1.tsubst γ) (h2.tsubst γ)
    | _, _, _, _, _, .absurd hbot, _, _ => .absurd hbot
    | _, _, _, _, _, .boolRec hC hu hv0 hv1, _, γ =>
        .boolRec (hC.tsubst (TSub.lift γ)) (hu.tsubst γ) (hv0.tsubst γ) (hv1.tsubst γ)
    | _, _, _, _, _, .succ hk, _, γ => .succ (hk.tsubst γ)
    | _, _, _, _, _, .natRec hC hz hs hu, _, γ =>
        .natRec (hC.tsubst (TSub.lift γ)) (hz.tsubst γ) (hs.tsubst (TSub.lift2 γ)) (hu.tsubst γ)
    | _, _, _, _, _, .xO hp, _, γ => .xO (hp.tsubst γ)
    | _, _, _, _, _, .xI hp, _, γ => .xI (hp.tsubst γ)
    | _, _, _, _, _, .posRec hC hh ho hi hu, _, γ =>
        .posRec (hC.tsubst (TSub.lift γ)) (hh.tsubst γ) (ho.tsubst (TSub.lift2 γ)) (hi.tsubst (TSub.lift2 γ)) (hu.tsubst γ)
    | _, _, _, _, _, .bpos hp, _, γ => .bpos (hp.tsubst γ)
    | _, _, _, _, _, .binRec hC hz hp hu, _, γ =>
        .binRec (hC.tsubst (TSub.lift γ)) (hz.tsubst γ) (hp.tsubst (TSub.lift γ)) (hu.tsubst γ)
    | _, _, _, _, _, .lam hA hb, _, γ => .lam (hA.tsubst γ) (hb.tsubst (TSub.lift γ))
    | _, _, _, _, _, .app hf ha, _, γ => .app (hf.tsubst γ) (ha.tsubst γ)
    | _, _, _, _, _, .pair ha hb, _, γ => .pair (ha.tsubst γ) (hb.tsubst γ)
    | _, _, _, _, _, .fst hp, _, γ => .fst (hp.tsubst γ)
    | _, _, _, _, _, .snd hp, _, γ => .snd (hp.tsubst γ)
    | _, _, _, _, _, .letIn he hb, _, γ => .letIn (he.tsubst γ) (hb.tsubst (TSub.lift γ))
    | _, _, _, _, _, .plam hb, _, γ => .plam (hb.tsubst (TSub.liftDim γ))
    | _, _, _, _, _, .papp hp hr, _, γ => .papp (hp.tsubst γ) hr
    | _, _, _, _, _, .split_cong ht hu, _, γ => .split_cong (ht.tsubst γ) (hu.tsubst γ)
    | _, _, _, _, _, .com_cong hA ht hb, _, γ =>
        .com_cong (hA.tsubst (TSub.liftDim γ)) (ht.tsubst (TSub.liftDim γ)) (hb.tsubst γ)
    | _, _, _, _, _, .glueTm_cong ht ha, _, γ => .glueTm_cong (ht.tsubst γ) (ha.tsubst γ)
    | _, _, _, _, _, .unglue_cong he hg, _, γ => .unglue_cong (he.tsubst γ) (hg.tsubst γ)
    | _, _, _, _, _, .boolRec_tt, _, _ => .boolRec_tt
    | _, _, _, _, _, .boolRec_ff, _, _ => .boolRec_ff
    | _, _, _, _, _, .natRec_zero, _, _ => .natRec_zero
    | _, _, _, _, _, .natRec_succ, _, γ => by rw [Tm.pair2_tsubst]; exact .natRec_succ
    | _, _, _, _, _, .posRec_xH, _, _ => .posRec_xH
    | _, _, _, _, _, .posRec_xO, _, γ => by rw [Tm.pair2_tsubst]; exact .posRec_xO
    | _, _, _, _, _, .posRec_xI, _, γ => by rw [Tm.pair2_tsubst]; exact .posRec_xI
    | _, _, _, _, _, .binRec_bzero, _, _ => .binRec_bzero
    | _, _, _, _, _, .binRec_bpos, _, γ => by rw [Tm.tsubst1_tsubst]; exact .binRec_bpos
    | _, _, _, _, _, .beta_pi, _, γ => by rw [Tm.tsubst1_tsubst]; exact .beta_pi
    | _, _, _, _, _, .fst_pair, _, _ => .fst_pair
    | _, _, _, _, _, .snd_pair, _, _ => .snd_pair
    | _, _, _, _, _, .letIn_beta, _, γ => by rw [Tm.tsubst1_tsubst]; exact .letIn_beta
    | _, _, _, _, _, .beta_pathP, _, γ => by rw [Tm.dsubst1_tsubst]; exact .beta_pathP
    | _, _, _, _, _, .split_l hφ, _, _ => .split_l hφ
    | _, _, _, _, _, .split_r hψ, _, _ => .split_r hψ
    | _, _, _, _, _, .glue_face hφ, _, _ => .glue_face hφ
    | _, _, _, _, _, .unglue_face hφ, _, _ => .unglue_face hφ
    | _, _, _, _, _, .unglue_glue, _, _ => .unglue_glue
    | _, _, _, _, _, .com_refl hrr, _, _ => .com_refl hrr
    | _, _, _, _, _, .com_tube hφ, _, γ => by rw [Tm.dsubst1_tsubst]; exact .com_tube hφ
    | _, _, _, _, _, .com_bool_tt ht hb, _, γ => .com_bool_tt (ht.tsubst (TSub.liftDim γ)) (hb.tsubst γ)
    | _, _, _, _, _, .com_bool_ff ht hb, _, γ => .com_bool_ff (ht.tsubst (TSub.liftDim γ)) (hb.tsubst γ)
    | _, _, _, _, _, .com_nat_zero ht hb, _, γ => .com_nat_zero (ht.tsubst (TSub.liftDim γ)) (hb.tsubst γ)
    | _, _, _, _, _, .com_nat_succ ht hb, _, γ => .com_nat_succ (ht.tsubst (TSub.liftDim γ)) (hb.tsubst γ)
    | _, _, _, _, _, .com_pos_xH ht hb, _, γ => .com_pos_xH (ht.tsubst (TSub.liftDim γ)) (hb.tsubst γ)
    | _, _, _, _, _, .com_pos_xO ht hb, _, γ => .com_pos_xO (ht.tsubst (TSub.liftDim γ)) (hb.tsubst γ)
    | _, _, _, _, _, .com_pos_xI ht hb, _, γ => .com_pos_xI (ht.tsubst (TSub.liftDim γ)) (hb.tsubst γ)
    | _, _, _, _, _, .com_bin_bzero ht hb, _, γ => .com_bin_bzero (ht.tsubst (TSub.liftDim γ)) (hb.tsubst γ)
    | _, _, _, _, _, .com_bin_bpos ht hb, _, γ => .com_bin_bpos (ht.tsubst (TSub.liftDim γ)) (hb.tsubst γ)
    | _, _, _, _, _, .com_pi, _, γ => by rw [comPiReduct_tsubst]; exact .com_pi
    | _, _, _, _, _, .com_sigma, _, γ => by rw [comSigmaReduct_tsubst]; exact .com_sigma
    | _, _, _, _, _, .com_glue, _, γ => by rw [comGlueReduct_tsubst]; exact .com_glue
end

/-! ### Dimension-Substitution Stability of `TyEq` / `TmEq` -/

theorem FaceShift_dsubst {k d : Nat} (σ : DSub k d) (Φ : List (Cof d)) :
    (FaceShift Φ).map (Cof.dsubst (DSub.lift σ)) = FaceShift (Φ.map (Cof.dsubst σ)) := by
  induction Φ with
  | nil => rfl
  | cons φ rest ih => simp only [FaceShift, List.map_cons, Cof.dshift_dsubst, ih]

mutual
  theorem TyEq.dsubst : ∀ {d n : Nat} {Φ : List (Cof d)} {A B : Ty d n},
      TyEq Φ A B → ∀ {k : Nat} (σ : DSub k d),
      TyEq (Φ.map (Cof.dsubst σ)) (A.dsubst σ) (B.dsubst σ)
    | _, _, _, _, _, .refl, _, _ => .refl
    | _, _, _, _, _, .symm h1, _, σ => .symm (h1.dsubst σ)
    | _, _, _, _, _, .trans h1 h2, _, σ => .trans (h1.dsubst σ) (h2.dsubst σ)
    | _, _, _, _, _, .absurd hbot, _, σ => .absurd (hbot.dsubst σ)
    | _, _, _, _, _, .pi hA hB, _, σ => .pi (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, .sigma hA hB, _, σ => .sigma (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, .pathP hA h0 h1, _, σ => by
        have hA' := hA.dsubst (DSub.lift σ)
        rw [FaceShift_dsubst] at hA'
        exact .pathP hA' (h0.dsubst σ) (h1.dsubst σ)
    | _, _, _, _, _, .el ha, _, σ => .el (ha.dsubst σ)
    | _, _, _, _, _, .glue_cong hT he hB, _, σ =>
        .glue_cong (hT.dsubst σ) (he.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, .el_cBool, _, _ => .el_cBool
    | _, _, _, _, _, .el_cNat, _, _ => .el_cNat
    | _, _, _, _, _, .el_cPos, _, _ => .el_cPos
    | _, _, _, _, _, .el_cBinNat, _, _ => .el_cBinNat
    | _, _, _, _, _, .el_cPi, _, _ => .el_cPi
    | _, _, _, _, _, .el_cSigma, _, _ => .el_cSigma
    | _, _, _, _, _, .el_cGlue, _, _ => .el_cGlue
    | _, _, _, _, _, .glue_face hφ, _, σ => .glue_face (hφ.dsubst σ)

  theorem TmEq.dsubst : ∀ {d n : Nat} {Φ : List (Cof d)} {t u : Tm d n},
      TmEq Φ t u → ∀ {k : Nat} (σ : DSub k d),
      TmEq (Φ.map (Cof.dsubst σ)) (t.dsubst σ) (u.dsubst σ)
    | _, _, _, _, _, .refl, _, _ => .refl
    | _, _, _, _, _, .symm h1, _, σ => .symm (h1.dsubst σ)
    | _, _, _, _, _, .trans h1 h2, _, σ => .trans (h1.dsubst σ) (h2.dsubst σ)
    | _, _, _, _, _, .absurd hbot, _, σ => .absurd (hbot.dsubst σ)
    | _, _, _, _, _, .boolRec hC hu hv0 hv1, _, σ =>
        .boolRec (hC.dsubst σ) (hu.dsubst σ) (hv0.dsubst σ) (hv1.dsubst σ)
    | _, _, _, _, _, .succ hk, _, σ => .succ (hk.dsubst σ)
    | _, _, _, _, _, .natRec hC hz hs hu, _, σ =>
        .natRec (hC.dsubst σ) (hz.dsubst σ) (hs.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, .xO hp, _, σ => .xO (hp.dsubst σ)
    | _, _, _, _, _, .xI hp, _, σ => .xI (hp.dsubst σ)
    | _, _, _, _, _, .posRec hC hh ho hi hu, _, σ =>
        .posRec (hC.dsubst σ) (hh.dsubst σ) (ho.dsubst σ) (hi.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, .bpos hp, _, σ => .bpos (hp.dsubst σ)
    | _, _, _, _, _, .binRec hC hz hp hu, _, σ =>
        .binRec (hC.dsubst σ) (hz.dsubst σ) (hp.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, .lam hA hb, _, σ => .lam (hA.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, .app hf ha, _, σ => .app (hf.dsubst σ) (ha.dsubst σ)
    | _, _, _, _, _, .pair ha hb, _, σ => .pair (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, .fst hp, _, σ => .fst (hp.dsubst σ)
    | _, _, _, _, _, .snd hp, _, σ => .snd (hp.dsubst σ)
    | _, _, _, _, _, .letIn he hb, _, σ => .letIn (he.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, .plam hb, _, σ => by
        have hb' := hb.dsubst (DSub.lift σ)
        rw [FaceShift_dsubst] at hb'
        exact .plam hb'
    | _, _, _, _, _, .papp hp hr, _, σ => .papp (hp.dsubst σ) (hr.dsubst σ)
    | _, _, _, _, _, .split_cong ht hu, _, σ => .split_cong (ht.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, .com_cong hA ht hb, _, σ => by
        have hA' := hA.dsubst (DSub.lift σ)
        rw [FaceShift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ)
        simp only [List.map_cons, Cof.dshift_dsubst, FaceShift_dsubst] at ht'
        exact .com_cong hA' ht' (hb.dsubst σ)
    | _, _, _, _, _, .glueTm_cong ht ha, _, σ => .glueTm_cong (ht.dsubst σ) (ha.dsubst σ)
    | _, _, _, _, _, .unglue_cong he hg, _, σ => .unglue_cong (he.dsubst σ) (hg.dsubst σ)
    | _, _, _, _, _, .boolRec_tt, _, _ => .boolRec_tt
    | _, _, _, _, _, .boolRec_ff, _, _ => .boolRec_ff
    | _, _, _, _, _, .natRec_zero, _, _ => .natRec_zero
    | _, _, _, _, _, .natRec_succ, _, σ => by rw [Tm.pair2_dsubst]; exact .natRec_succ
    | _, _, _, _, _, .posRec_xH, _, _ => .posRec_xH
    | _, _, _, _, _, .posRec_xO, _, σ => by rw [Tm.pair2_dsubst]; exact .posRec_xO
    | _, _, _, _, _, .posRec_xI, _, σ => by rw [Tm.pair2_dsubst]; exact .posRec_xI
    | _, _, _, _, _, .binRec_bzero, _, _ => .binRec_bzero
    | _, _, _, _, _, .binRec_bpos, _, σ => by rw [Tm.tsubst1_dsubst]; exact .binRec_bpos
    | _, _, _, _, _, .beta_pi, _, σ => by rw [Tm.tsubst1_dsubst]; exact .beta_pi
    | _, _, _, _, _, .fst_pair, _, _ => .fst_pair
    | _, _, _, _, _, .snd_pair, _, _ => .snd_pair
    | _, _, _, _, _, .letIn_beta, _, σ => by rw [Tm.tsubst1_dsubst]; exact .letIn_beta
    | _, _, _, _, _, .beta_pathP, _, σ => by rw [Tm.dsubst1_dsubst]; exact .beta_pathP
    | _, _, _, _, _, .split_l hφ, _, σ => .split_l (hφ.dsubst σ)
    | _, _, _, _, _, .split_r hψ, _, σ => .split_r (hψ.dsubst σ)
    | _, _, _, _, _, .glue_face hφ, _, σ => .glue_face (hφ.dsubst σ)
    | _, _, _, _, _, .unglue_face hφ, _, σ => .unglue_face (hφ.dsubst σ)
    | _, _, _, _, _, .unglue_glue, _, _ => .unglue_glue
    | _, _, _, _, _, .com_refl hrr, _, σ => .com_refl (hrr.dsubst σ)
    | _, _, _, _, _, .com_tube hφ, _, σ => by rw [Tm.dsubst1_dsubst]; exact .com_tube (hφ.dsubst σ)
    | _, _, _, _, _, .com_bool_tt ht hb, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ)
        simp only [List.map_cons, Cof.dshift_dsubst, FaceShift_dsubst] at ht'
        exact .com_bool_tt ht' (hb.dsubst σ)
    | _, _, _, _, _, .com_bool_ff ht hb, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ)
        simp only [List.map_cons, Cof.dshift_dsubst, FaceShift_dsubst] at ht'
        exact .com_bool_ff ht' (hb.dsubst σ)
    | _, _, _, _, _, .com_nat_zero ht hb, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ)
        simp only [List.map_cons, Cof.dshift_dsubst, FaceShift_dsubst] at ht'
        exact .com_nat_zero ht' (hb.dsubst σ)
    | _, _, _, _, _, .com_nat_succ ht hb, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ)
        simp only [List.map_cons, Cof.dshift_dsubst, FaceShift_dsubst] at ht'
        exact .com_nat_succ ht' (hb.dsubst σ)
    | _, _, _, _, _, .com_pos_xH ht hb, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ)
        simp only [List.map_cons, Cof.dshift_dsubst, FaceShift_dsubst] at ht'
        exact .com_pos_xH ht' (hb.dsubst σ)
    | _, _, _, _, _, .com_pos_xO ht hb, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ)
        simp only [List.map_cons, Cof.dshift_dsubst, FaceShift_dsubst] at ht'
        exact .com_pos_xO ht' (hb.dsubst σ)
    | _, _, _, _, _, .com_pos_xI ht hb, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ)
        simp only [List.map_cons, Cof.dshift_dsubst, FaceShift_dsubst] at ht'
        exact .com_pos_xI ht' (hb.dsubst σ)
    | _, _, _, _, _, .com_bin_bzero ht hb, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ)
        simp only [List.map_cons, Cof.dshift_dsubst, FaceShift_dsubst] at ht'
        exact .com_bin_bzero ht' (hb.dsubst σ)
    | _, _, _, _, _, .com_bin_bpos ht hb, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ)
        simp only [List.map_cons, Cof.dshift_dsubst, FaceShift_dsubst] at ht'
        exact .com_bin_bpos ht' (hb.dsubst σ)
    | _, _, _, _, _, .com_pi, _, σ => by rw [comPiReduct_dsubst]; exact .com_pi
    | _, _, _, _, _, .com_sigma, _, σ => by rw [comSigmaReduct_dsubst]; exact .com_sigma
    | _, _, _, _, _, .com_glue, _, σ => by rw [comGlueReduct_dsubst]; exact .com_glue
end

theorem TmEq.dshift {d n : Nat} {Φ : List (Cof d)} {t u : Tm d n} (h : TmEq Φ t u) :
    TmEq (FaceShift Φ) t.dshift u.dshift :=
  h.dsubst DSub.wk

end Feijoa.Experiments.UAExtract
