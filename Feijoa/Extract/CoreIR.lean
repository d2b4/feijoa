import Feijoa.Rules

/-!
# Extraction Observable Types, Representation & Typed `CoreIR` (`Feijoa.Extract.CoreIR`)

Defines the target intermediate representation and observable boundary types
for Fragment `F1` program extraction (`docs/design/extraction.md`):

- `DataTy` (`unit`, `bool`, `nat`, `pair`, `sum`) and `HostTy D` (Lean runtime types,
  keeping unbounded mathematical `Nat`).
- `DataTy.toTy` (embedding into `Feijoa.Syntax.Ty`), `DataTy.reify` (canonical closed
  core term for a host value), and inductive `Rep D t h` canonical representation.
- `ExportSig` (0-or-more curried `DataTy` inputs and 1 `DataTy` output), `HostArgs`,
  `RepArgs`, `applyArgs`, and `evalArgs`.
- Typed first-order/higher-order strictly terminating `CoreIR` (`IRTy`, `IRMem`, `EnvIR`,
  `IRExpr`, total evaluator `IRExpr.eval` backed by tail-recursive `natFoldHost`).

All definitions and proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. `CoreIR` Types & Observable Export `DataTy` -/

/-- Typed `CoreIR` types for Fragments `F1`–`F4` (no `PathP`, no `Empty`, no cubical primitives). -/
inductive IRTy where
  | unit
  | bool
  | nat
  | pair (A B : IRTy)
  | sum (A B : IRTy)
  | list (A : IRTy)
  | arr (A B : IRTy)
  deriving DecidableEq, Repr

/-- Lean runtime type denoted by an `IRTy`. -/
@[reducible] def IRTy.denote : IRTy → Type
  | .unit => Unit
  | .bool => Bool
  | .nat => Nat
  | .pair A B => A.denote × B.denote
  | .sum A B => Sum A.denote B.denote
  | .list A => List A.denote
  | .arr A B => A.denote → B.denote

/-- Observable first-order data types allowed at the export boundary in Fragments `F1`–`F4`. -/
inductive DataTy where
  | unit
  | bool
  | nat
  | pair (A B : DataTy)
  | sum (A B : DataTy)
  | list (A : DataTy)
  deriving DecidableEq, Repr

/-- Embedding of `DataTy` into `IRTy`. -/
@[reducible] def DataTy.toIR : DataTy → IRTy
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .pair A.toIR B.toIR
  | .sum A B => .sum A.toIR B.toIR
  | .list A => .list A.toIR

/-- Lean runtime host type for an observable `DataTy` (definitionally `D.toIR.denote`). -/
abbrev HostTy (D : DataTy) : Type := D.toIR.denote

/-- Embedding of an observable `DataTy` into `Feijoa.Syntax.Ty d n` (non-dependent). -/
def DataTy.toTy {d n : Nat} : DataTy → Ty d n
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .sigma A.toTy B.toTy
  | .sum A B => .sum A.toTy B.toTy
  | .list A => .list A.toTy

theorem DataTy.toTy_dsubst {k d n : Nat} (σ : DSub k d) :
    ∀ (D : DataTy), (D.toTy (d := d) (n := n)).dsubst σ = D.toTy
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [toTy, Ty.dsubst, toTy_dsubst σ A, toTy_dsubst σ B]
  | .sum A B => by simp [toTy, Ty.dsubst, toTy_dsubst σ A, toTy_dsubst σ B]
  | .list A => by simp [toTy, Ty.dsubst, toTy_dsubst σ A]

theorem DataTy.toTy_tren {d m n : Nat} (ρ : TRen m n) :
    ∀ (D : DataTy), (D.toTy (d := d) (n := n)).tren ρ = D.toTy
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [toTy, Ty.tren, toTy_tren ρ A, toTy_tren (TRen.lift ρ) B]
  | .sum A B => by simp [toTy, Ty.tren, toTy_tren ρ A, toTy_tren ρ B]
  | .list A => by simp [toTy, Ty.tren, toTy_tren ρ A]

theorem DataTy.toTy_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (D : DataTy), (D.toTy (d := d) (n := n)).tsubst γ = D.toTy
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [toTy, Ty.tsubst, toTy_tsubst γ A, toTy_tsubst (TSub.lift γ) B]
  | .sum A B => by simp [toTy, Ty.tsubst, toTy_tsubst γ A, toTy_tsubst γ B]
  | .list A => by simp [toTy, Ty.tsubst, toTy_tsubst γ A]

theorem DataTy.toTy_wf {S : Sig} :
    ∀ (D : DataTy) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n},
      CtxWf S Φ Γ → TyWf S Φ Γ D.toTy
  | .unit, _, _, _, _, hΓ => .unit hΓ
  | .bool, _, _, _, _, hΓ => .bool hΓ
  | .nat, _, _, _, _, hΓ => .nat hΓ
  | .pair A B, _, _, _, _, hΓ =>
      let hA := A.toTy_wf hΓ
      .sigma hA (B.toTy_wf (.snoc hΓ hA))
  | .sum A B, _, _, _, _, hΓ =>
      .sum (A.toTy_wf hΓ) (B.toTy_wf hΓ)
  | .list A, _, _, _, _, hΓ =>
      .list (A.toTy_wf hΓ)

/-! ## 2. Canonical Host-to-Core Reification & Representation Relation (`Rep`) -/

/-- Canonical closed `Nat` numeral term. -/
def reifyNat : Nat → Tm 0 0
  | 0 => .zero
  | k + 1 => .succ (reifyNat k)

/-- Canonical closed `Feijoa.Syntax.Tm 0 0` representing a list of host values. -/
def reifyList (reifyElem : α → Tm 0 0) : List α → Tm 0 0
  | [] => .nil
  | x :: xs => .cons (reifyElem x) (reifyList reifyElem xs)

/-- Canonical closed `Feijoa.Syntax.Tm 0 0` representing a Lean host value. -/
def DataTy.reify : (D : DataTy) → HostTy D → Tm 0 0
  | .unit, () => .tt
  | .bool, true => .true
  | .bool, false => .false
  | .nat, n => reifyNat n
  | .pair A B, (a, b) => .pair (A.reify a) (B.reify b)
  | .sum A _, .inl a => .inl (A.reify a)
  | .sum _ B, .inr b => .inr (B.reify b)
  | .list A, xs => reifyList A.reify xs

/-- Inductive canonical representation relation between closed `F1`–`F4` values and Lean host values. -/
inductive Rep : (D : DataTy) → Tm 0 0 → HostTy D → Prop where
  | unit : Rep .unit .tt ()
  | bTrue : Rep .bool .true true
  | bFalse : Rep .bool .false false
  | zero : Rep .nat .zero 0
  | succ {t : Tm 0 0} {n : Nat} : Rep .nat t n → Rep .nat (.succ t) (n + 1)
  | pair {A B : DataTy} {t u : Tm 0 0} {a : HostTy A} {b : HostTy B} :
      Rep A t a → Rep B u b → Rep (.pair A B) (.pair t u) (a, b)
  | inl {A B : DataTy} {t : Tm 0 0} {a : HostTy A} :
      Rep A t a → Rep (.sum A B) (.inl t) (.inl a)
  | inr {A B : DataTy} {t : Tm 0 0} {b : HostTy B} :
      Rep B t b → Rep (.sum A B) (.inr t) (.inr b)
  | nil {A : DataTy} : Rep (.list A) .nil []
  | cons {A : DataTy} {h t : Tm 0 0} {a : HostTy A} {xs : List (HostTy A)} :
      Rep A h a → Rep (.list A) t xs → Rep (.list A) (.cons h t) (a :: xs)

theorem Rep.reifyNat : ∀ (n : Nat), Rep .nat (Feijoa.Extract.reifyNat n) n
  | 0 => .zero
  | k + 1 => .succ (Rep.reifyNat k)

private theorem Rep.reifyList_aux (A : DataTy) (ih : ∀ a : HostTy A, Rep A (A.reify a) a) :
    ∀ (xs : List (HostTy A)), Rep (.list A) (Feijoa.Extract.reifyList A.reify xs) xs
  | [] => .nil
  | x :: xs => .cons (ih x) (Rep.reifyList_aux A ih xs)

theorem Rep.reify : ∀ (D : DataTy) (h : HostTy D), Rep D (D.reify h) h
  | .unit, () => .unit
  | .bool, true => .bTrue
  | .bool, false => .bFalse
  | .nat, n => Rep.reifyNat n
  | .pair A B, (a, b) => .pair (Rep.reify A a) (Rep.reify B b)
  | .sum A _, .inl a => .inl (Rep.reify A a)
  | .sum _ B, .inr b => .inr (Rep.reify B b)
  | .list A, xs => Rep.reifyList_aux A (Rep.reify A) xs

theorem Rep.eq_reify {D : DataTy} {t : Tm 0 0} {h : HostTy D} (hr : Rep D t h) :
    t = D.reify h := by
  induction hr with
  | unit | bTrue | bFalse | zero | nil => rfl
  | succ _ ih => simp [DataTy.reify, Feijoa.Extract.reifyNat] at ih ⊢; exact ih
  | pair _ _ iha ihb => simp [DataTy.reify, iha, ihb]
  | inl _ ih => simp [DataTy.reify, ih]
  | inr _ ih => simp [DataTy.reify, ih]
  | cons _ _ iha ihxs => simp [DataTy.reify, Feijoa.Extract.reifyList] at iha ihxs ⊢; exact ⟨iha, ihxs⟩

theorem reifyNat_hasType {S : Sig} : ∀ (n : Nat), HasType S [] .nil (reifyNat n) .nat
  | 0 => .zero .nil
  | k + 1 => .succ (reifyNat_hasType k)

private theorem reifyList_hasType_aux {S : Sig} (A : DataTy)
    (ih : ∀ a : HostTy A, HasType S [] .nil (A.reify a) A.toTy) :
    ∀ (xs : List (HostTy A)), HasType S [] .nil (reifyList A.reify xs) (.list A.toTy)
  | [] => .nil (A.toTy_wf .nil)
  | x :: xs => .cons (ih x) (reifyList_hasType_aux A ih xs)

theorem DataTy.reify_hasType {S : Sig} :
    ∀ (D : DataTy) (h : HostTy D), HasType S [] .nil (D.reify h) D.toTy
  | .unit, () => .tt .nil
  | .bool, true => .true .nil
  | .bool, false => .false .nil
  | .nat, n => reifyNat_hasType n
  | .pair A B, (a, b) => by
      have hA := A.toTy_wf (S := S) (d := 0) (n := 0) (Φ := []) .nil
      have hB := B.toTy_wf (S := S) (d := 0) (n := 1) (Φ := []) (.snoc .nil hA)
      have hb : HasType S [] .nil (B.reify b) (B.toTy.tsubst1 (A.reify a)) := by
        rw [Ty.tsubst1, DataTy.toTy_tsubst]
        exact DataTy.reify_hasType B b
      exact .pair hA hB (DataTy.reify_hasType A a) hb
  | .sum A B, .inl a =>
      .inl (A.toTy_wf .nil) (B.toTy_wf .nil) (DataTy.reify_hasType A a)
  | .sum A B, .inr b =>
      .inr (A.toTy_wf .nil) (B.toTy_wf .nil) (DataTy.reify_hasType B b)
  | .list A, xs => reifyList_hasType_aux A (DataTy.reify_hasType A) xs

theorem Rep.hasType {S : Sig} {D : DataTy} {t : Tm 0 0} {h : HostTy D} (hr : Rep D t h) :
    HasType S [] .nil t D.toTy := by
  rw [hr.eq_reify]
  exact D.reify_hasType h

/-! ## 3. Multi-Argument Export Signatures -/

/-- Observable export signature: zero or more curried `DataTy` inputs and one `DataTy` output. -/
structure ExportSig where
  inputs : List DataTy
  output : DataTy
  deriving DecidableEq, Repr

/-- `CoreIR` function type corresponding to an `ExportSig`. -/
@[reducible] def ExportSig.toIRTy (es : ExportSig) : IRTy :=
  es.inputs.foldr (fun D acc => .arr D.toIR acc) es.output.toIR

/-- Direct non-dependent `Feijoa.Syntax.Ty 0 0` corresponding to an `ExportSig`. -/
def ExportSig.toCoreTyAux {d n : Nat} (out : DataTy) : List DataTy → Ty d n
  | [] => out.toTy
  | A :: rest => .pi A.toTy (ExportSig.toCoreTyAux out rest)

def ExportSig.toCoreTy (es : ExportSig) : Ty 0 0 :=
  ExportSig.toCoreTyAux es.output es.inputs

theorem ExportSig.toCoreTyAux_tsubst {d m n : Nat} (γ : TSub d m n) (out : DataTy) :
    ∀ (ins : List DataTy), (ExportSig.toCoreTyAux out ins).tsubst γ = ExportSig.toCoreTyAux out ins
  | [] => DataTy.toTy_tsubst γ out
  | A :: rest => by
      simp [ExportSig.toCoreTyAux, Ty.tsubst, DataTy.toTy_tsubst,
        ExportSig.toCoreTyAux_tsubst (TSub.lift γ) out rest]

/-- Heterogeneous tuple of Lean host arguments matching a list of input `DataTy`s. -/
@[reducible] def HostArgs : List DataTy → Type
  | [] => Unit
  | D :: rest => HostTy D × HostArgs rest

/-- Heterogeneous list of closed source terms matching a list of input `DataTy`s. -/
inductive SrcArgs : List DataTy → Type where
  | nil : SrcArgs []
  | cons {D : DataTy} {rest : List DataTy} (t : Tm 0 0) (ts : SrcArgs rest) :
      SrcArgs (D :: rest)

/-- Pointwise `Rep` relation between `SrcArgs` and `HostArgs`. -/
def RepArgs : ∀ {ins : List DataTy}, SrcArgs ins → HostArgs ins → Prop
  | [], .nil, () => True
  | D :: _, .cons t ts, (h, hs) => Rep D t h ∧ RepArgs ts hs

/-- Apply a closed source function `f` to all arguments in `SrcArgs`. -/
def applyArgs {ins : List DataTy} (f : Tm 0 0) : SrcArgs ins → Tm 0 0
  | .nil => f
  | .cons t ts => applyArgs (.app f t) ts

/-- Apply a Lean function of type `(ExportSig.toIRTy es).denote` to `HostArgs es.inputs`. -/
def evalArgs : ∀ (ins : List DataTy) (out : DataTy),
    (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR).denote →
    HostArgs ins → HostTy out
  | [], _, v, () => v
  | _ :: rest, out, f, (h, hs) => evalArgs rest out (f h) hs

/-! ## 4. Typed `CoreIR` Expressions & Total Structural Evaluator -/

/-- Well-typed de Bruijn index into a `CoreIR` context `List IRTy`. -/
inductive IRMem : List IRTy → IRTy → Type where
  | here {Γ : List IRTy} {A : IRTy} : IRMem (A :: Γ) A
  | there {Γ : List IRTy} {A B : IRTy} : IRMem Γ A → IRMem (B :: Γ) A
  deriving DecidableEq, Repr

/-- Runtime environment for a `CoreIR` context. -/
@[reducible] def EnvIR : List IRTy → Type
  | [] => Unit
  | A :: Γ => A.denote × EnvIR Γ

def EnvIR.get {Γ : List IRTy} {A : IRTy} : IRMem Γ A → EnvIR Γ → A.denote
  | .here, (a, _) => a
  | .there m, (_, ρ) => EnvIR.get m ρ

/-- Tail-recursive forward natural-number fold (`O(1)` stack in compiled C). -/
def natFoldLoop {α : Type} (s : Nat → α → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | rem + 1, k, acc => natFoldLoop s rem (k + 1) (s k acc)

/-- Structural natural-number recursion combinator for `CoreIR` & emitted Lean code. -/
def natFoldHost {α : Type} (z : α) (s : Nat → α → α) (n : Nat) : α :=
  natFoldLoop s n 0 z

theorem natFoldHost_zero {α : Type} (z : α) (s : Nat → α → α) :
    natFoldHost z s 0 = z := rfl

private theorem natFoldLoop_succ {α : Type} (s : Nat → α → α) :
    ∀ (rem start : Nat) (acc : α),
      natFoldLoop s (rem + 1) start acc = s (start + rem) (natFoldLoop s rem start acc)
  | 0, start, acc => rfl
  | rem + 1, start, acc => by
      change natFoldLoop s (rem + 1) (start + 1) (s start acc) =
        s (start + (rem + 1)) (natFoldLoop s rem (start + 1) (s start acc))
      rw [natFoldLoop_succ s rem (start + 1) (s start acc)]
      have h : start + 1 + rem = start + (rem + 1) := by omega
      rw [h]

theorem natFoldHost_succ {α : Type} (z : α) (s : Nat → α → α) (k : Nat) :
    natFoldHost z s (k + 1) = s k (natFoldHost z s k) := by
  unfold natFoldHost
  rw [natFoldLoop_succ s k 0 z, Nat.zero_add]

/-- Tail-recursive list suffix reversal (`O(n)` time, `O(1)` stack in compiled C). -/
def revSuffixes {α : Type} : List α → List (α × List α) → List (α × List α)
  | [], acc => acc
  | h :: t, acc => revSuffixes t ((h, t) :: acc)

/-- Tail-recursive paramorphic list fold loop (`O(1)` stack in compiled C). -/
def listFoldLoop {α β : Type} (c : α → List α → β → β) : List (α × List α) → β → β
  | [], acc => acc
  | (h, t) :: rest, acc => listFoldLoop c rest (c h t acc)

/-- Structural paramorphic list recursion combinator for `CoreIR` & emitted Lean code. -/
def listFoldHost {α β : Type} (z : β) (c : α → List α → β → β) (xs : List α) : β :=
  listFoldLoop c (revSuffixes xs []) z

theorem listFoldHost_nil {α β : Type} (z : β) (c : α → List α → β → β) :
    listFoldHost z c [] = z := rfl

private theorem listFoldLoop_revSuffixes {α β : Type} (c : α → List α → β → β) :
    ∀ (xs : List α) (acc : List (α × List α)) (z : β),
      listFoldLoop c (revSuffixes xs acc) z =
        listFoldLoop c acc (listFoldLoop c (revSuffixes xs []) z)
  | [], _, _ => rfl
  | h :: t, acc, z => by
      simp only [revSuffixes]
      rw [listFoldLoop_revSuffixes c t ((h, t) :: acc) z,
        listFoldLoop_revSuffixes c t [(h, t)] z]
      rfl

theorem listFoldHost_cons {α β : Type} (z : β) (c : α → List α → β → β) (h : α) (t : List α) :
    listFoldHost z c (h :: t) = c h t (listFoldHost z c t) := by
  unfold listFoldHost
  simp only [revSuffixes]
  rw [listFoldLoop_revSuffixes c t [(h, t)] z]
  rfl

/-- Intrinsically typed `CoreIR` expressions for Fragments `F1`–`F4`. -/
inductive IRExpr : List IRTy → IRTy → Type where
  | var {Γ : List IRTy} {A : IRTy} : IRMem Γ A → IRExpr Γ A
  | unitLit {Γ : List IRTy} : IRExpr Γ .unit
  | bLit {Γ : List IRTy} : Bool → IRExpr Γ .bool
  | nLit {Γ : List IRTy} : Nat → IRExpr Γ .nat
  | succ {Γ : List IRTy} : IRExpr Γ .nat → IRExpr Γ .nat
  | ite {Γ : List IRTy} {A : IRTy} :
      IRExpr Γ .bool → IRExpr Γ A → IRExpr Γ A → IRExpr Γ A
  | natFold {Γ : List IRTy} {A : IRTy} :
      IRExpr Γ A → IRExpr (A :: .nat :: Γ) A → IRExpr Γ .nat → IRExpr Γ A
  | pair {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ A → IRExpr Γ B → IRExpr Γ (.pair A B)
  | fst {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ (.pair A B) → IRExpr Γ A
  | snd {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ (.pair A B) → IRExpr Γ B
  | inl {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ A → IRExpr Γ (.sum A B)
  | inr {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ B → IRExpr Γ (.sum A B)
  | sumCase {Γ : List IRTy} {A B C : IRTy} :
      IRExpr (A :: Γ) C → IRExpr (B :: Γ) C → IRExpr Γ (.sum A B) → IRExpr Γ C
  | nil {Γ : List IRTy} {A : IRTy} : IRExpr Γ (.list A)
  | cons {Γ : List IRTy} {A : IRTy} :
      IRExpr Γ A → IRExpr Γ (.list A) → IRExpr Γ (.list A)
  | listFold {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ B → IRExpr (B :: .list A :: A :: Γ) B → IRExpr Γ (.list A) → IRExpr Γ B
  | lam {Γ : List IRTy} {A B : IRTy} :
      IRExpr (A :: Γ) B → IRExpr Γ (.arr A B)
  | app {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ (.arr A B) → IRExpr Γ A → IRExpr Γ B
  | letIn {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ A → IRExpr (A :: Γ) B → IRExpr Γ B
  deriving DecidableEq, Repr

/-- Total structural evaluator for `CoreIR` expressions. -/
def IRExpr.eval {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → EnvIR Γ → A.denote
  | .var m, ρ => EnvIR.get m ρ
  | .unitLit, _ => ()
  | .bLit b, _ => b
  | .nLit n, _ => n
  | .succ e, ρ => Nat.succ (e.eval ρ)
  | .ite c t e, ρ => if c.eval ρ then t.eval ρ else e.eval ρ
  | .natFold z s n, ρ => natFoldHost (z.eval ρ) (fun k ih => s.eval (ih, k, ρ)) (n.eval ρ)
  | .pair a b, ρ => (a.eval ρ, b.eval ρ)
  | .fst p, ρ => (p.eval ρ).1
  | .snd p, ρ => (p.eval ρ).2
  | .inl a, ρ => .inl (a.eval ρ)
  | .inr b, ρ => .inr (b.eval ρ)
  | .sumCase u v s, ρ =>
      match s.eval ρ with
      | .inl a => u.eval (a, ρ)
      | .inr b => v.eval (b, ρ)
  | .nil, _ => []
  | .cons h t, ρ => h.eval ρ :: t.eval ρ
  | .listFold z c xs, ρ => listFoldHost (z.eval ρ) (fun h t ih => c.eval (ih, t, h, ρ)) (xs.eval ρ)
  | .lam body, ρ => fun x => body.eval (x, ρ)
  | .app f u, ρ => f.eval ρ (u.eval ρ)
  | .letIn e body, ρ => body.eval (e.eval ρ, ρ)

/-! ## 5. Context Weakening / Renaming for `CoreIR` -/

/-- Well-typed renaming between `CoreIR` contexts (`Γ → Δ`). -/
abbrev IRRen (Δ Γ : List IRTy) := ∀ {A : IRTy}, IRMem Γ A → IRMem Δ A

def IRRen.lift {Δ Γ : List IRTy} {B : IRTy} (r : IRRen Δ Γ) : IRRen (B :: Δ) (B :: Γ)
  | _, .here => .here
  | _, .there m => .there (r m)

def IRExpr.rename {Δ Γ : List IRTy} {A : IRTy} (r : IRRen Δ Γ) : IRExpr Γ A → IRExpr Δ A
  | .var m => .var (r m)
  | .unitLit => .unitLit
  | .bLit b => .bLit b
  | .nLit n => .nLit n
  | .succ e => .succ (e.rename r)
  | .ite c t e => .ite (c.rename r) (t.rename r) (e.rename r)
  | .natFold z s n => .natFold (z.rename r) (s.rename (IRRen.lift (IRRen.lift r))) (n.rename r)
  | .pair a b => .pair (a.rename r) (b.rename r)
  | .fst p => .fst (p.rename r)
  | .snd p => .snd (p.rename r)
  | .inl a => .inl (a.rename r)
  | .inr b => .inr (b.rename r)
  | .sumCase u v s => .sumCase (u.rename r.lift) (v.rename r.lift) (s.rename r)
  | .nil => .nil
  | .cons h t => .cons (h.rename r) (t.rename r)
  | .listFold z c xs =>
      .listFold (z.rename r) (c.rename (IRRen.lift (IRRen.lift (IRRen.lift r)))) (xs.rename r)
  | .lam body => .lam (body.rename r.lift)
  | .app f u => .app (f.rename r) (u.rename r)
  | .letIn e body => .letIn (e.rename r) (body.rename r.lift)

theorem IRExpr.eval_rename {Δ Γ : List IRTy} {A : IRTy} (r : IRRen Δ Γ)
    (e : IRExpr Γ A) {ρΔ : EnvIR Δ} {ρΓ : EnvIR Γ}
    (hρ : ∀ {B} (m : IRMem Γ B), EnvIR.get (r m) ρΔ = EnvIR.get m ρΓ) :
    (e.rename r).eval ρΔ = e.eval ρΓ := by
  induction e generalizing Δ with
  | var m => exact hρ m
  | unitLit | bLit _ | nLit _ => rfl
  | succ e ih => simp only [rename, eval, ih r hρ]
  | ite c t e ihc iht ihe => simp only [rename, eval, ihc r hρ, iht r hρ, ihe r hρ]
  | natFold z s n ihz ihs ihn =>
      simp only [rename, eval, ihz r hρ, ihn r hρ]
      congr 1
      funext k ih
      refine ihs (IRRen.lift (IRRen.lift r)) ?_
      intro B m
      cases m with
      | here => rfl
      | there m =>
          cases m with
          | here => rfl
          | there m => exact hρ m
  | pair a b iha ihb => simp only [rename, eval, iha r hρ, ihb r hρ]
  | fst p ihp => simp only [rename, eval, ihp r hρ]
  | snd p ihp => simp only [rename, eval, ihp r hρ]
  | inl a iha => simp only [rename, eval, iha r hρ]
  | inr b ihb => simp only [rename, eval, ihb r hρ]
  | sumCase u v s ihu ihv ihs =>
      simp only [rename, eval, ihs r hρ]
      cases s.eval ρΓ with
      | inl a =>
          refine ihu r.lift ?_
          intro B m; cases m with | here => rfl | there m => exact hρ m
      | inr b =>
          refine ihv r.lift ?_
          intro B m; cases m with | here => rfl | there m => exact hρ m
  | nil => rfl
  | cons h t ihh iht => simp only [rename, eval, ihh r hρ, iht r hρ]
  | listFold z c xs ihz ihc ihxs =>
      simp only [rename, eval, ihz r hρ, ihxs r hρ]
      congr 1
      funext h t ih
      refine ihc (IRRen.lift (IRRen.lift (IRRen.lift r))) ?_
      intro B m
      cases m with
      | here => rfl
      | there m =>
          cases m with
          | here => rfl
          | there m =>
              cases m with
              | here => rfl
              | there m => exact hρ m
  | lam body ihb =>
      simp only [rename, eval]
      funext x
      refine ihb r.lift ?_
      intro B m; cases m with | here => rfl | there m => exact hρ m
  | app f u ihf ihu => simp only [rename, eval, ihf r hρ, ihu r hρ]
  | letIn e body ihe ihb =>
      simp only [rename, eval, ihe r hρ]
      refine ihb r.lift ?_
      intro B m; cases m with | here => rfl | there m => exact hρ m

/-- Weaken an `IRExpr` by prepending one unused binder `B`. -/
def IRExpr.weaken1 {Γ : List IRTy} {A B : IRTy} (e : IRExpr Γ A) : IRExpr (B :: Γ) A :=
  e.rename (fun m => .there m)

theorem IRExpr.eval_weaken1 {Γ : List IRTy} {A B : IRTy} (e : IRExpr Γ A)
    (b : B.denote) (ρ : EnvIR Γ) :
    (e.weaken1 (B := B)).eval (b, ρ) = e.eval ρ :=
  e.eval_rename (fun m => .there m) (fun _ => rfl)

/-- Empty-context renaming `[] → Γ`. -/
def IRRen.ofNil {Γ : List IRTy} : IRRen Γ [] :=
  fun {_} m => by cases m

/-- Weaken a closed `IRExpr [] A` into any context `Γ`. -/
def IRExpr.weakenClosed {Γ : List IRTy} {A : IRTy} (e : IRExpr [] A) : IRExpr Γ A :=
  e.rename IRRen.ofNil

theorem IRExpr.eval_weakenClosed {Γ : List IRTy} {A : IRTy} (e : IRExpr [] A) (ρ : EnvIR Γ) :
    (e.weakenClosed (Γ := Γ)).eval ρ = e.eval () :=
  e.eval_rename IRRen.ofNil (fun {_} m => by cases m)

end Feijoa.Extract
