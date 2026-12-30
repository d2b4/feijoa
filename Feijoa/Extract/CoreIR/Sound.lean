import Feijoa.Rules.Judgments
import Feijoa.Extract.CoreIR.Defs

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Core Embedding of Observable `DataTy` -/

/-- Embedding of an observable `DataTy` into `Feijoa.Syntax.Ty d n` (non-dependent). -/
def DataTy.toTy {d n : Nat} : DataTy → Ty d n
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .sigma A.toTy B.toTy
  | .sum A B => .sum A.toTy B.toTy
  | .list A => .list A.toTy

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

/-! ## 3. Multi-Argument Export Signatures (Core Embedding & Representation) -/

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

/-- Going down from `n` computes what `natFoldHost` computes going up from `0`. -/
theorem natFoldFunHost_eq {α β : Type} (z : α → β) (s : Nat → (α → β) → α → β) :
    ∀ n, natFoldFunHost z s n = natFoldHost z s n
  | 0 => rfl
  | k + 1 => by rw [natFoldHost_succ, ← natFoldFunHost_eq z s k]; rfl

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

/-- Going through a list from the front computes what `listFoldHost` computes from its end. -/
theorem listFoldFunHost_eq {α β γ : Type} (z : β → γ) (c : α → List α → (β → γ) → β → γ) :
    ∀ xs, listFoldFunHost z c xs = listFoldHost z c xs
  | [] => rfl
  | h :: t => by rw [listFoldHost_cons, ← listFoldFunHost_eq z c t]; rfl

private theorem natFoldStopTwice_eq {β : Type} (z : Unit → β) (s : Nat → FoldStep β) :
    ∀ n up : Nat, natFoldStopTwice z s n up =
      resumeLoop s up n
        (natFoldHost (z ()) (fun k ih => resume (s k) ih) n)
  | 0, _ => rfl
  | k + 1, up => by
      rw [natFoldHost_succ]
      unfold natFoldStopTwice
      cases h : s k with
      | inl v => rfl
      | inr o =>
          refine (natFoldStopTwice_eq z s k (up + 1)).trans ?_
          rw [resumeLoop, h]

private theorem natFoldStopLoop_eq {β : Type} (z : Unit → β) (s : Nat → FoldStep β) :
    ∀ (n room : Nat) (ks : List (β → β)),
      natFoldStopLoop z s n room ks = unwind ks (natFoldHost (z ()) (fun k ih => resume (s k) ih) n)
  | 0, _, _ => rfl
  | k + 1, room, ks => by
      rw [natFoldHost_succ]
      unfold natFoldStopLoop
      cases h : s k with
      | inl v => rfl
      | inr o =>
          cases o with
          | inl _ => exact natFoldStopLoop_eq z s k room ks
          | inr f =>
              cases room with
              | zero =>
                  refine congrArg (unwind ks) ((natFoldStopTwice_eq z s k 1).trans ?_)
                  rw [resumeLoop, h]; rfl
              | succ room => exact natFoldStopLoop_eq z s k room (f :: ks)

/-- Stopping where a step does not need the recursive result computes what `natFoldHost` does. -/
theorem natFoldStopHost_eq {β : Type} (z : Unit → β) (s : Nat → FoldStep β) (n : Nat) :
    natFoldStopHost z s n = natFoldHost (z ()) (fun k ih => resume (s k) ih) n :=
  natFoldStopLoop_eq z s n _ []

private theorem listFoldStopLoop_eq {α β : Type} (z : Unit → β) (c : α → List α → FoldStep β) :
    ∀ (xs : List α) (ks : List (β → β)),
      listFoldStopLoop z c xs ks = unwind ks (listFoldHost (z ()) (fun h t ih => resume (c h t) ih) xs)
  | [], _ => rfl
  | h :: t, ks => by
      rw [listFoldHost_cons]
      unfold listFoldStopLoop
      cases c h t with
      | inl v => rfl
      | inr o =>
          cases o with
          | inl _ => exact listFoldStopLoop_eq z c t ks
          | inr f => exact listFoldStopLoop_eq z c t (f :: ks)

/-- Stopping where a step does not need the recursive result computes what `listFoldHost` does. -/
theorem listFoldStopHost_eq {α β : Type} (z : Unit → β) (c : α → List α → FoldStep β) (xs : List α) :
    listFoldStopHost z c xs = listFoldHost (z ()) (fun h t ih => resume (c h t) ih) xs :=
  listFoldStopLoop_eq z c xs []

theorem IRExpr.eval_rename {Δ Γ : List IRTy} {A : IRTy} (r : IRRen Δ Γ)
    (e : IRExpr Γ A) {ρΔ : EnvIR Δ} {ρΓ : EnvIR Γ}
    (hρ : ∀ {B} (m : IRMem Γ B), EnvIR.get (r m) ρΔ = EnvIR.get m ρΓ) :
    (e.rename r).eval ρΔ = e.eval ρΓ := by
  induction e generalizing Δ with
  | var m => exact hρ m
  | unitLit | bLit _ | nLit _ => rfl
  | succ e ih => simp only [rename, eval, ih r hρ]
  | natOp o a b iha ihb => simp only [rename, eval, iha r hρ, ihb r hρ]
  | ite c t e ihc iht ihe => simp only [rename, eval, ihc r hρ, iht r hρ, ihe r hρ]
  | natCase z s n ihz ihs ihn =>
      simp only [rename, eval, ihn r hρ]
      cases n.eval ρΓ with
      | zero => exact ihz r hρ
      | succ k =>
          refine ihs r.lift ?_
          intro B m; cases m with | here => rfl | there m => exact hρ m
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
  | natFoldFun z s n ihz ihs ihn =>
      simp only [rename, eval, ihz r hρ, ihn r hρ]
      congr 1
      funext k ih a
      refine ihs (IRRen.lift (IRRen.lift (IRRen.lift r))) ?_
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
  | listCase z c xs ihz ihc ihxs =>
      simp only [rename, eval, ihxs r hρ]
      cases xs.eval ρΓ with
      | nil => exact ihz r hρ
      | cons h t =>
          refine ihc (IRRen.lift (IRRen.lift r)) ?_
          intro B m
          cases m with
          | here => rfl
          | there m =>
              cases m with
              | here => rfl
              | there m => exact hρ m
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
  | listFoldFun z c xs ihz ihc ihxs =>
      simp only [rename, eval, ihz r hρ, ihxs r hρ]
      congr 1
      funext h t ih b
      refine ihc (IRRen.lift (IRRen.lift (IRRen.lift (IRRen.lift r)))) ?_
      intro B m
      cases m with
      | here => rfl
      | there m =>
          cases m with
          | here => rfl
          | there m =>
              cases m with
              | here => rfl
              | there m =>
                  cases m with
                  | here => rfl
                  | there m => exact hρ m
  | natFoldStop z s n ihz ihs ihn =>
      simp only [rename, eval, ihz r hρ, ihn r hρ]
      congr 1
      funext k
      refine ihs r.lift ?_
      intro B m; cases m with | here => rfl | there m => exact hρ m
  | listFoldStop z c xs ihz ihc ihxs =>
      simp only [rename, eval, ihz r hρ, ihxs r hρ]
      congr 1
      funext h t
      refine ihc (IRRen.lift (IRRen.lift r)) ?_
      intro B m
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

theorem IRExpr.eval_weaken1 {Γ : List IRTy} {A B : IRTy} (e : IRExpr Γ A)
    (b : B.denote) (ρ : EnvIR Γ) :
    (e.weaken1 (B := B)).eval (b, ρ) = e.eval ρ :=
  e.eval_rename (fun m => .there m) (fun _ => rfl)

theorem IRExpr.eval_weakenClosed {Γ : List IRTy} {A : IRTy} (e : IRExpr [] A) (ρ : EnvIR Γ) :
    (e.weakenClosed (Γ := Γ)).eval ρ = e.eval () :=
  e.eval_rename IRRen.ofNil (fun {_} m => by cases m)

private theorem optBind_some {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : optBind o f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem optMap_some {α β : Type} {o : Option α} {f : α → β} {b : β}
    (h : optMap f o = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => cases h
  | some a => cases h; exact ⟨a, rfl, rfl⟩

theorem pr_lift_ok {Δ Γ : List IRTy} {X : IRTy} {r : IRPRen Δ Γ}
    {ρΔ : EnvIR Δ} {ρΓ : EnvIR Γ}
    (hρ : ∀ {B} (m : IRMem Γ B) (m' : IRMem Δ B), r m = some m' → EnvIR.get m' ρΔ = EnvIR.get m ρΓ)
    (x : X.denote) :
    ∀ {B} (m : IRMem (X :: Γ) B) (m' : IRMem (X :: Δ) B),
      r.lift m = some m' → EnvIR.get m' (x, ρΔ) = EnvIR.get m (x, ρΓ)
  | _, .here, _, h => by cases h; rfl
  | _, .there m, m', h => by
      cases hr : r m with
      | none => simp [IRPRen.lift, hr] at h
      | some m0 =>
          simp only [IRPRen.lift, hr, Option.map_some, Option.some.injEq] at h
          subst h
          exact hρ m m0 hr

theorem IRExpr.eval_prename {Δ Γ : List IRTy} {A : IRTy} (r : IRPRen Δ Γ)
    (e : IRExpr Γ A) {e' : IRExpr Δ A} {ρΔ : EnvIR Δ} {ρΓ : EnvIR Γ}
    (hρ : ∀ {B} (m : IRMem Γ B) (m' : IRMem Δ B), r m = some m' → EnvIR.get m' ρΔ = EnvIR.get m ρΓ)
    (he : e.prename r = some e') :
    e'.eval ρΔ = e.eval ρΓ := by
  induction e generalizing Δ with
  | var m =>
      obtain ⟨m', hm, rfl⟩ := optMap_some he
      exact hρ m m' hm
  | unitLit | bLit _ | nLit _ | nil => cases he; rfl
  | succ e ih =>
      obtain ⟨e0, h0, rfl⟩ := optMap_some he
      exact congrArg Nat.succ (ih r hρ h0)
  | natOp o a b iha ihb =>
      obtain ⟨a', ha, h1⟩ := optBind_some he
      obtain ⟨b', hb, rfl⟩ := optMap_some h1
      simp only [eval, iha r hρ ha, ihb r hρ hb]
  | ite c t e ihc iht ihe =>
      obtain ⟨c', hc, h1⟩ := optBind_some he
      obtain ⟨t', ht, h2⟩ := optBind_some h1
      obtain ⟨e0, he0, rfl⟩ := optMap_some h2
      simp only [eval, ihc r hρ hc, iht r hρ ht, ihe r hρ he0]
  | natCase z s n ihz ihs ihn =>
      obtain ⟨z', hz, h1⟩ := optBind_some he
      obtain ⟨s', hs, h2⟩ := optBind_some h1
      obtain ⟨n', hn, rfl⟩ := optMap_some h2
      simp only [eval, ihn r hρ hn]
      cases n.eval ρΓ with
      | zero => exact ihz r hρ hz
      | succ k => exact ihs r.lift (pr_lift_ok (X := .nat) hρ k) hs
  | natFold z s n ihz ihs ihn =>
      obtain ⟨z', hz, h1⟩ := optBind_some he
      obtain ⟨s', hs, h2⟩ := optBind_some h1
      obtain ⟨n', hn, rfl⟩ := optMap_some h2
      simp only [eval, ihz r hρ hz, ihn r hρ hn]
      congr 1; funext k ih
      exact ihs (IRPRen.lift (IRPRen.lift r)) (pr_lift_ok (pr_lift_ok (X := .nat) hρ k) ih) hs
  | natFoldFun z s n ihz ihs ihn =>
      obtain ⟨z', hz, h1⟩ := optBind_some he
      obtain ⟨s', hs, h2⟩ := optBind_some h1
      obtain ⟨n', hn, rfl⟩ := optMap_some h2
      simp only [eval, ihz r hρ hz, ihn r hρ hn]
      congr 1; funext k ih a
      exact ihs (IRPRen.lift (IRPRen.lift (IRPRen.lift r)))
        (pr_lift_ok (pr_lift_ok (X := .arr _ _) (pr_lift_ok (X := .nat) hρ k) ih) a) hs
  | pair a b iha ihb =>
      obtain ⟨a', ha, h1⟩ := optBind_some he
      obtain ⟨b', hb, rfl⟩ := optMap_some h1
      simp only [eval, iha r hρ ha, ihb r hρ hb]
  | fst p ihp =>
      obtain ⟨p', hp, rfl⟩ := optMap_some he
      exact congrArg Prod.fst (ihp r hρ hp)
  | snd p ihp =>
      obtain ⟨p', hp, rfl⟩ := optMap_some he
      exact congrArg Prod.snd (ihp r hρ hp)
  | inl a iha =>
      obtain ⟨a', ha, rfl⟩ := optMap_some he
      exact congrArg Sum.inl (iha r hρ ha)
  | inr b ihb =>
      obtain ⟨b', hb, rfl⟩ := optMap_some he
      exact congrArg Sum.inr (ihb r hρ hb)
  | sumCase u v s ihu ihv ihs =>
      obtain ⟨u', hu, h1⟩ := optBind_some he
      obtain ⟨v', hv, h2⟩ := optBind_some h1
      obtain ⟨s', hs, rfl⟩ := optMap_some h2
      simp only [eval, ihs r hρ hs]
      cases s.eval ρΓ with
      | inl a => exact ihu r.lift (pr_lift_ok hρ a) hu
      | inr b => exact ihv r.lift (pr_lift_ok hρ b) hv
  | cons hd tl ihh iht =>
      obtain ⟨h', hh, h1⟩ := optBind_some he
      obtain ⟨t', ht, rfl⟩ := optMap_some h1
      simp only [eval, ihh r hρ hh, iht r hρ ht]
  | listCase z c xs ihz ihc ihxs =>
      obtain ⟨z', hz, h1⟩ := optBind_some he
      obtain ⟨c', hc, h2⟩ := optBind_some h1
      obtain ⟨xs', hxs, rfl⟩ := optMap_some h2
      simp only [eval, ihxs r hρ hxs]
      cases xs.eval ρΓ with
      | nil => exact ihz r hρ hz
      | cons hd tl =>
          exact ihc (IRPRen.lift (IRPRen.lift r)) (pr_lift_ok (X := .list _) (pr_lift_ok hρ hd) tl) hc
  | listFold z c xs ihz ihc ihxs =>
      obtain ⟨z', hz, h1⟩ := optBind_some he
      obtain ⟨c', hc, h2⟩ := optBind_some h1
      obtain ⟨xs', hxs, rfl⟩ := optMap_some h2
      simp only [eval, ihz r hρ hz, ihxs r hρ hxs]
      congr 1; funext hd tl ih
      exact ihc (IRPRen.lift (IRPRen.lift (IRPRen.lift r)))
        (pr_lift_ok (pr_lift_ok (X := .list _) (pr_lift_ok hρ hd) tl) ih) hc
  | listFoldFun z c xs ihz ihc ihxs =>
      obtain ⟨z', hz, h1⟩ := optBind_some he
      obtain ⟨c', hc, h2⟩ := optBind_some h1
      obtain ⟨xs', hxs, rfl⟩ := optMap_some h2
      simp only [eval, ihz r hρ hz, ihxs r hρ hxs]
      congr 1; funext hd tl ih b
      exact ihc (IRPRen.lift (IRPRen.lift (IRPRen.lift (IRPRen.lift r))))
        (pr_lift_ok (pr_lift_ok (X := .arr _ _)
          (pr_lift_ok (X := .list _) (pr_lift_ok hρ hd) tl) ih) b) hc
  | natFoldStop z s n ihz ihs ihn =>
      obtain ⟨z', hz, h1⟩ := optBind_some he
      obtain ⟨s', hs, h2⟩ := optBind_some h1
      obtain ⟨n', hn, rfl⟩ := optMap_some h2
      simp only [eval, ihz r hρ hz, ihn r hρ hn]
      congr 1; funext k
      exact ihs r.lift (pr_lift_ok (X := .nat) hρ k) hs
  | listFoldStop z c xs ihz ihc ihxs =>
      obtain ⟨z', hz, h1⟩ := optBind_some he
      obtain ⟨c', hc, h2⟩ := optBind_some h1
      obtain ⟨xs', hxs, rfl⟩ := optMap_some h2
      simp only [eval, ihz r hρ hz, ihxs r hρ hxs]
      congr 1; funext hd tl
      exact ihc (IRPRen.lift (IRPRen.lift r)) (pr_lift_ok (X := .list _) (pr_lift_ok hρ hd) tl) hc
  | lam body ihb =>
      obtain ⟨body', hb, rfl⟩ := optMap_some he
      simp only [eval]; funext x
      exact ihb r.lift (pr_lift_ok hρ x) hb
  | app f u ihf ihu =>
      obtain ⟨f', hf, h1⟩ := optBind_some he
      obtain ⟨u', hu, rfl⟩ := optMap_some h1
      simp only [eval, ihf r hρ hf, ihu r hρ hu]
  | letIn e body ihe ihb =>
      obtain ⟨e0, he0, h1⟩ := optBind_some he
      obtain ⟨body', hb, rfl⟩ := optMap_some h1
      simp only [eval, ihe r hρ he0]
      exact ihb r.lift (pr_lift_ok hρ (e.eval ρΓ)) hb

/-- `IRExpr.optCase` preserves exact denotational semantics (strictly `[propext, Quot.sound]`). -/
theorem IRExpr.eval_optCase {Γ : List IRTy} {A : IRTy} :
    ∀ (e : IRExpr Γ A) (ρ : EnvIR Γ), e.optCase.eval ρ = e.eval ρ
  | .var _, _ | .unitLit, _ | .bLit _, _ | .nLit _, _ | .nil, _ => rfl
  | .succ e, ρ => congrArg Nat.succ (eval_optCase e ρ)
  | .natOp o a b, ρ => by simp only [optCase, eval, eval_optCase a ρ, eval_optCase b ρ]
  | .ite c t e, ρ => by simp only [optCase, eval, eval_optCase c ρ, eval_optCase t ρ, eval_optCase e ρ]
  | .natCase z s n, ρ => by
      simp only [optCase, eval, eval_optCase n ρ]
      cases n.eval ρ with
      | zero => exact eval_optCase z ρ
      | succ k => exact eval_optCase s (k, ρ)
  | .natFold z s n, ρ => by
      dsimp only [optCase]
      cases hs : s.optCase.prename IRPRen.drop0 with
      | none =>
          simp only [eval, eval_optCase z ρ, eval_optCase n ρ]
          congr 1; funext k ih; exact eval_optCase s (ih, k, ρ)
      | some s'' =>
          simp only [eval, eval_optCase n ρ]
          cases hn : n.eval ρ with
          | zero =>
              rw [natFoldHost_zero]
              exact eval_optCase z ρ
          | succ k =>
              rw [natFoldHost_succ]
              dsimp only
              have hEq := eval_prename IRPRen.drop0 s.optCase
                (ρΔ := (k, ρ))
                (ρΓ := (natFoldHost (z.eval ρ) (fun k ih => s.eval (ih, k, ρ)) k, k, ρ))
                (fun m m' hm => by cases m with | here => cases hm | there m0 => cases hm; rfl)
                hs
              rw [hEq, eval_optCase s]
  | .natFoldFun z s n, ρ => by
      simp only [optCase, eval, eval_optCase z ρ, eval_optCase n ρ]
      congr 1; funext k ih a; exact eval_optCase s (a, ih, k, ρ)
  | .pair a b, ρ => by simp only [optCase, eval, eval_optCase a ρ, eval_optCase b ρ]
  | .fst p, ρ => congrArg Prod.fst (eval_optCase p ρ)
  | .snd p, ρ => congrArg Prod.snd (eval_optCase p ρ)
  | .inl a, ρ => congrArg Sum.inl (eval_optCase a ρ)
  | .inr b, ρ => congrArg Sum.inr (eval_optCase b ρ)
  | .sumCase u v s, ρ => by
      simp only [optCase, eval, eval_optCase s ρ]
      cases s.eval ρ with
      | inl a => exact eval_optCase u (a, ρ)
      | inr b => exact eval_optCase v (b, ρ)
  | .cons h t, ρ => by simp only [optCase, eval, eval_optCase h ρ, eval_optCase t ρ]
  | .listCase z c xs, ρ => by
      simp only [optCase, eval, eval_optCase xs ρ]
      cases xs.eval ρ with
      | nil => exact eval_optCase z ρ
      | cons hd tl => exact eval_optCase c (tl, hd, ρ)
  | .listFold z c xs, ρ => by
      dsimp only [optCase]
      cases hc : c.optCase.prename IRPRen.drop0 with
      | none =>
          simp only [eval, eval_optCase z ρ, eval_optCase xs ρ]
          congr 1; funext hd tl ih; exact eval_optCase c (ih, tl, hd, ρ)
      | some c'' =>
          simp only [eval, eval_optCase xs ρ]
          cases hxs : xs.eval ρ with
          | nil =>
              rw [listFoldHost_nil]
              exact eval_optCase z ρ
          | cons hd tl =>
              rw [listFoldHost_cons]
              dsimp only
              have hEq := eval_prename IRPRen.drop0 c.optCase
                (ρΔ := (tl, hd, ρ))
                (ρΓ := (listFoldHost (z.eval ρ) (fun h t ih => c.eval (ih, t, h, ρ)) tl, tl, hd, ρ))
                (fun m m' hm => by cases m with | here => cases hm | there m0 => cases hm; rfl)
                hc
              rw [hEq, eval_optCase c]
  | .listFoldFun z c xs, ρ => by
      simp only [optCase, eval, eval_optCase z ρ, eval_optCase xs ρ]
      congr 1; funext hd tl ih b; exact eval_optCase c (b, ih, tl, hd, ρ)
  | .natFoldStop z s n, ρ => by
      simp only [optCase, eval, eval_optCase z ρ, eval_optCase n ρ]
      congr 1; funext k; exact eval_optCase s (k, ρ)
  | .listFoldStop z c xs, ρ => by
      simp only [optCase, eval, eval_optCase z ρ, eval_optCase xs ρ]
      congr 1; funext hd tl; exact eval_optCase c (tl, hd, ρ)
  | .lam body, ρ => by
      simp only [optCase, eval]; funext x; exact eval_optCase body (x, ρ)
  | .app f u, ρ => by simp only [optCase, eval, eval_optCase f ρ, eval_optCase u ρ]
  | .letIn e body, ρ => by
      simp only [optCase, eval, eval_optCase e ρ]
      exact eval_optCase body (e.eval ρ, ρ)

private theorem drop01_ok {Γ : List IRTy} {X Y : IRTy} (x : X.denote) (y : Y.denote) (ρ : EnvIR Γ) :
    ∀ {B} (m : IRMem (X :: Y :: Γ) B) (m' : IRMem Γ B),
      IRPRen.drop01 m = some m' → EnvIR.get m' ρ = EnvIR.get m (x, y, ρ)
  | _, .here, _, h => nomatch h
  | _, .there .here, _, h => nomatch h
  | _, .there (.there _), _, h => by cases h; rfl

private theorem natFoldHost_count (z n : Nat) :
    natFoldHost z (fun _ ih => Nat.succ ih) n = n + z := by
  induction n with
  | zero => rw [natFoldHost_zero, Nat.zero_add]
  | succ k ih => rw [natFoldHost_succ, ih, Nat.succ_add]

private theorem natFoldHost_repeat (z a n : Nat) :
    natFoldHost z (fun _ ih => a + ih) n = n * a + z := by
  induction n with
  | zero => rw [natFoldHost_zero, Nat.zero_mul, Nat.zero_add]
  | succ k ih => rw [natFoldHost_succ, ih, Nat.succ_mul, Nat.add_comm (k * a) a, Nat.add_assoc]

private theorem natFoldHost_pow (z a n : Nat) :
    natFoldHost z (fun _ ih => a * ih) n = a ^ n * z := by
  induction n with
  | zero => rw [natFoldHost_zero, Nat.pow_zero, Nat.one_mul]
  | succ k ih => rw [natFoldHost_succ, ih, Nat.pow_succ, Nat.mul_comm (a ^ k) a, Nat.mul_assoc]

/-- What is left of the counter after `n` steps of `divModStep` from `u`. -/
private def divModRest (n y u : Nat) : Nat :=
  Nat.rec (u - n) (fun k _ => y - k % (y + 1)) (n - u)

private theorem divModRest_le {n y u : Nat} (h : n ≤ u) : divModRest n y u = u - n := by
  unfold divModRest; rw [Nat.sub_eq_zero_of_le h]; rfl

private theorem divModRest_gt (k y u : Nat) : divModRest (u + k + 1) y u = y - k % (y + 1) := by
  unfold divModRest; rw [show u + k + 1 - u = k + 1 by omega]

private theorem natFoldHost_divMod {β : Type} (z : Nat → Nat → Nat → β)
    (s : Nat → (Nat → Nat → Nat → β) → Nat → Nat → Nat → β)
    (h0 : ∀ k ih y q, s k ih y q 0 = ih y (q + 1) y)
    (h1 : ∀ k ih y q u, s k ih y q (u + 1) = ih y q u) (n : Nat) :
    ∀ y q u : Nat, natFoldHost z s n y q u = z y (q + (n + y - u) / (y + 1)) (divModRest n y u) := by
  induction n with
  | zero =>
      intro y q u
      rw [natFoldHost_zero, divModRest_le (Nat.zero_le u), Nat.zero_add, Nat.sub_zero,
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
  | succ n ih =>
      intro y q u
      rw [natFoldHost_succ]
      cases u with
      | succ u =>
          rw [h1, ih, show n + 1 + y - (u + 1) = n + y - u by omega]
          congr 1
          by_cases h : n ≤ u
          · rw [divModRest_le h, divModRest_le (Nat.succ_le_succ h), Nat.succ_sub_succ]
          · obtain ⟨k, rfl⟩ : ∃ k, n = u + k + 1 := ⟨n - u - 1, by omega⟩
            rw [divModRest_gt, show u + k + 1 + 1 = u + 1 + k + 1 by omega, divModRest_gt]
      | zero =>
          rw [h0, ih, Nat.sub_zero, Nat.add_sub_cancel, show n + 1 + y = n + (y + 1) by omega,
            Nat.add_div_right n (Nat.succ_pos y), Nat.add_assoc, Nat.add_comm 1 (n / (y + 1))]
          congr 1
          have hz := divModRest_gt n y 0
          rw [Nat.zero_add] at hz
          rw [hz]
          by_cases h : n ≤ y
          · rw [divModRest_le h, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)]
          · obtain ⟨k, rfl⟩ : ∃ k, n = y + k + 1 := ⟨n - y - 1, by omega⟩
            rw [divModRest_gt, show y + k + 1 = k + (y + 1) by omega, Nat.add_mod_right]

private theorem natFoldHost_descend {β : Type} (z u : Nat → β) (s : Nat → (Nat → β) → Nat → β)
    (h0 : ∀ k ih, s k ih 0 = u k) (h1 : ∀ k ih b, s k ih (b + 1) = ih b) (n : Nat) :
    ∀ b : Nat, natFoldHost z s n b = Nat.rec (z (b - n)) (fun k _ => u k) (n - b) := by
  induction n with
  | zero => intro b; rw [natFoldHost_zero, Nat.zero_sub, Nat.sub_zero]; rfl
  | succ k ih =>
      intro b
      rw [natFoldHost_succ]
      cases b with
      | zero => exact h0 k _
      | succ b' => rw [h1, ih b', Nat.succ_sub_succ, Nat.succ_sub_succ]

private theorem natFoldHost_descendSucc (z u : Nat → Nat) (s : Nat → (Nat → Nat) → Nat → Nat)
    (h0 : ∀ k ih, s k ih 0 = u k) (h1 : ∀ k ih b, s k ih (b + 1) = ih b + 1) (n : Nat) :
    ∀ b : Nat, natFoldHost z s n b = Nat.rec (n + z (b - n)) (fun k _ => b + u k) (n - b) := by
  induction n with
  | zero => intro b; rw [natFoldHost_zero, Nat.zero_sub, Nat.sub_zero]; exact (Nat.zero_add _).symm
  | succ k ih =>
      intro b
      rw [natFoldHost_succ]
      cases b with
      | zero => exact (h0 k _).trans (Nat.zero_add _).symm
      | succ b' =>
          rw [h1, ih b', Nat.succ_sub_succ, Nat.succ_sub_succ]
          cases k - b' with
          | zero => exact (Nat.succ_add _ _).symm
          | succ j => exact (Nat.succ_add _ _).symm

theorem IRExpr.eval_mulAdd {Γ : List IRTy} (n a z : IRExpr Γ .nat) (ρ : EnvIR Γ) :
    (mulAdd n a z).eval ρ = n.eval ρ * a.eval ρ + z.eval ρ := by
  unfold mulAdd
  split <;> rfl

theorem natPowLoop_eq (a : Nat) : ∀ fuel n : Nat, n < fuel → natPowLoop fuel a n = a ^ n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, h => by
      rw [natPowLoop]
      by_cases hn : n = 0
      · rw [ite_eq_left hn, hn, Nat.pow_zero]
      · simp only [ite_eq_right hn, natPowLoop_eq a fuel (n / 2) (by omega), ← Nat.pow_add, ← Nat.pow_succ]
        split <;> congr 1 <;> omega

/-- `natPowHost` is the power. -/
theorem natPowHost_eq (a n : Nat) : natPowHost a n = a ^ n :=
  natPowLoop_eq a _ n (Nat.lt_succ_self n)

theorem IRExpr.eval_powMul {Γ : List IRTy} (n a z : IRExpr Γ .nat) (ρ : EnvIR Γ) :
    (powMul n a z).eval ρ = a.eval ρ ^ n.eval ρ * z.eval ρ := by
  unfold powMul
  split
  · exact (Nat.mul_zero _).symm
  · exact (natPowHost_eq _ _).trans (Nat.mul_one _).symm
  · exact congrArg (· * _) (natPowHost_eq _ _)
  · simp only [eval, NatOp.eval, EnvIR.get, natPowHost_eq]
    cases z.eval ρ with
    | zero => exact (Nat.mul_zero _).symm
    | succ k =>
        dsimp only
        rw [eval_weaken1 a (B := .nat) k ρ, eval_weaken1 n (B := .nat) k ρ]
        rfl

private theorem IRExpr.eval_repeated
    {op : ∀ {Γ : List IRTy}, IRExpr Γ .nat → IRExpr Γ .nat → IRExpr Γ .nat → IRExpr Γ .nat}
    {g : Nat → Nat → Nat → Nat}
    (hop : ∀ {Γ : List IRTy} (n a z : IRExpr Γ .nat) (ρ : EnvIR Γ),
      (op n a z).eval ρ = g (n.eval ρ) (a.eval ρ) (z.eval ρ))
    (h0 : ∀ a z, g 0 a z = z) {Γ : List IRTy} (n a z : IRExpr Γ .nat) (ρ : EnvIR Γ) :
    (repeated op n a z).eval ρ = g (n.eval ρ) (a.eval ρ) (z.eval ρ) := by
  unfold repeated
  split
  · exact hop n a z ρ
  · split
    · simp only [eval]
      cases n.eval ρ with
      | zero => exact (h0 _ _).symm
      | succ k =>
          simp only [hop, eval, EnvIR.get]
          rw [eval_weaken1 a (B := .nat) k ρ]
    · rename_i hz
      clear hz
      simp only [eval]
      rw [eval_weaken1 n (B := .nat) (z.eval ρ) ρ]
      cases n.eval ρ with
      | zero => exact (h0 _ _).symm
      | succ k =>
          simp only [hop, eval, EnvIR.get]
          rw [eval_weaken1 a.weaken1 (B := .nat) k (z.eval ρ, ρ), eval_weaken1 a (B := .nat) (z.eval ρ) ρ]

private theorem IRExpr.eval_repeated_mulAdd {Γ : List IRTy} (n a z : IRExpr Γ .nat) (ρ : EnvIR Γ) :
    (repeated mulAdd n a z).eval ρ = n.eval ρ * a.eval ρ + z.eval ρ :=
  eval_repeated (g := fun n a z => n * a + z) eval_mulAdd
    (fun a z => by simp only [Nat.zero_mul, Nat.zero_add]) n a z ρ

private theorem IRExpr.eval_repeated_powMul {Γ : List IRTy} (n a z : IRExpr Γ .nat) (ρ : EnvIR Γ) :
    (repeated powMul n a z).eval ρ = a.eval ρ ^ n.eval ρ * z.eval ρ :=
  eval_repeated (g := fun n a z => a ^ n * z) eval_powMul
    (fun a z => by simp only [Nat.pow_zero, Nat.one_mul]) n a z ρ

theorem IRExpr.eval_foldNat {Γ : List IRTy} (z : IRExpr Γ .nat)
    (s : IRExpr (.nat :: .nat :: Γ) .nat) (n : IRExpr Γ .nat) (ρ : EnvIR Γ) :
    (foldNat z s n).eval ρ = (IRExpr.natFold z s n).eval ρ := by
  unfold foldNat
  split
  · exact (natFoldHost_count _ _).symm
  · rename_i a
    split
    · rename_i a' ha
      refine (eval_repeated_mulAdd n a' z ρ).trans ((natFoldHost_repeat (z.eval ρ) (a'.eval ρ) (n.eval ρ)).symm.trans ?_)
      simp only [eval]
      congr 1; funext k ih
      rw [eval_prename IRPRen.drop01 a (drop01_ok (X := .nat) (Y := .nat) ih k ρ) ha]
      rfl
    · rfl
  · rename_i a _
    split
    · rename_i a' ha
      refine (eval_repeated_mulAdd n a' z ρ).trans ((natFoldHost_repeat (z.eval ρ) (a'.eval ρ) (n.eval ρ)).symm.trans ?_)
      simp only [eval]
      congr 1; funext k ih
      rw [eval_prename IRPRen.drop01 a (drop01_ok (X := .nat) (Y := .nat) ih k ρ) ha]
      exact Nat.add_comm _ _
    · rfl
  · rename_i a
    split
    · rename_i a' ha
      refine (eval_repeated_powMul n a' z ρ).trans ((natFoldHost_pow (z.eval ρ) (a'.eval ρ) (n.eval ρ)).symm.trans ?_)
      simp only [eval]
      congr 1; funext k ih
      rw [eval_prename IRPRen.drop01 a (drop01_ok (X := .nat) (Y := .nat) ih k ρ) ha]
      rfl
    · rfl
  · rename_i a _
    split
    · rename_i a' ha
      refine (eval_repeated_powMul n a' z ρ).trans ((natFoldHost_pow (z.eval ρ) (a'.eval ρ) (n.eval ρ)).symm.trans ?_)
      simp only [eval]
      congr 1; funext k ih
      rw [eval_prename IRPRen.drop01 a (drop01_ok (X := .nat) (Y := .nat) ih k ρ) ha]
      exact Nat.mul_comm _ _
    · rfl
  · rfl

theorem lamBody?_some {Γ : List IRTy} {A B : IRTy} {e : IRExpr Γ (.arr A B)}
    {body : IRExpr (A :: Γ) B} (h : e.lamBody? = some body) : e = .lam body := by
  cases e <;> cases h
  rfl

private theorem natCaseParts?_some {Γ : List IRTy} {A : IRTy} {e z : IRExpr Γ A}
    {s : IRExpr (.nat :: Γ) A} {n : IRExpr Γ .nat} (h : e.natCaseParts? = some (z, s, n)) :
    e = .natCase z s n := by
  cases e <;> cases h
  rfl

theorem IRExpr.eval_descend? {Γ : List IRTy} {B : IRTy} {z e : IRExpr Γ (.arr .nat B)}
    {s : IRExpr (.nat :: .arr .nat B :: .nat :: Γ) B} {n : IRExpr Γ .nat}
    (h : descend? z s n = some e) (ρ : EnvIR Γ) :
    e.eval ρ = natFoldHost (z.eval ρ) (fun k ih b => s.eval (b, ih, k, ρ)) (n.eval ρ) := by
  unfold descend? at h
  split at h
  · cases h
  rename_i u t m hparts
  split at h
  case isFalse => cases h
  case isTrue htm =>
    split at h
    · cases h
    rename_i u' hu
    cases h
    obtain ⟨rfl, rfl⟩ := htm
    cases natCaseParts?_some hparts
    funext b
    have hs : ∀ (k b : Nat) (ih : Nat → B.denote), u.eval (b, ih, k, ρ) = u'.eval (k, ρ) :=
      fun k b ih => (eval_prename (IRPRen.drop01 (Γ := .nat :: Γ) (X := .nat) (Y := .arr .nat B)) u
        (drop01_ok (Γ := .nat :: Γ) (X := .nat) (Y := .arr .nat B) b ih (k, ρ)) hu).symm
    refine Eq.trans ?_ (natFoldHost_descend (z.eval ρ) (fun k => u'.eval (k, ρ)) _
      (fun k ih => hs k 0 ih) (fun _ _ _ => rfl) (n.eval ρ) b).symm
    simp only [eval, EnvIR.get, NatOp.eval]
    change Nat.rec (motive := fun _ => B.denote) _ _ (n.eval ρ - b) = _
    cases n.eval ρ - b with
    | zero => exact congrFun (eval_weaken1 z (n.eval ρ) ρ) _
    | succ k => exact eval_rename _ u' (fun m => by cases m <;> rfl)

theorem IRExpr.eval_descendSucc? {Γ : List IRTy} {z e : IRExpr Γ (.arr .nat .nat)}
    {s : IRExpr (.nat :: .arr .nat .nat :: .nat :: Γ) .nat} {n : IRExpr Γ .nat}
    (h : descendSucc? z s n = some e) (ρ : EnvIR Γ) :
    e.eval ρ = natFoldHost (z.eval ρ) (fun k ih b => s.eval (b, ih, k, ρ)) (n.eval ρ) := by
  unfold descendSucc? at h
  split at h
  · cases h
  rename_i u t m hparts
  split at h
  case isFalse => cases h
  case isTrue htm =>
    split at h
    · cases h
    rename_i u' hu
    cases h
    obtain ⟨rfl, rfl⟩ := htm
    cases natCaseParts?_some hparts
    funext b
    have hs : ∀ (k b : Nat) (ih : Nat → Nat), u.eval (b, ih, k, ρ) = u'.eval (k, ρ) :=
      fun k b ih => (eval_prename (IRPRen.drop01 (Γ := .nat :: Γ) (X := .nat) (Y := .arr .nat .nat)) u
        (drop01_ok (Γ := .nat :: Γ) (X := .nat) (Y := .arr .nat .nat) b ih (k, ρ)) hu).symm
    refine Eq.trans ?_ (natFoldHost_descendSucc (z.eval ρ) (fun k => u'.eval (k, ρ)) _
      (fun k ih => hs k 0 ih) (fun _ _ _ => rfl) (n.eval ρ) b).symm
    simp only [eval, EnvIR.get, NatOp.eval]
    change Nat.rec (motive := fun _ => Nat) _ _ (n.eval ρ - b) = _
    cases n.eval ρ - b with
    | zero => exact congrArg (n.eval ρ + ·) (congrFun (eval_weaken1 z (n.eval ρ) ρ) _)
    | succ k => exact congrArg (b + ·) (eval_rename _ u' (fun m => by cases m <;> rfl))

theorem IRExpr.eval_divModFold {Γ : List IRTy} {B : IRTy}
    (z : IRExpr Γ (.arr .nat (.arr .nat (.arr .nat B)))) (n : IRExpr Γ .nat) (ρ : EnvIR Γ) :
    (divModFold z n).eval ρ =
      natFoldHost (z.eval ρ) (fun k ih y => (divModStep (Γ := Γ) (B := B)).eval (y, ih, k, ρ))
        (n.eval ρ) := by
  funext y q u
  rw [natFoldHost_divMod (z.eval ρ) _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)]
  exact congrFun (congrFun (congrFun (eval_weaken1 z (n.eval ρ) ρ) y) _) _

theorem IRExpr.eval_foldFun {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat) (ρ : EnvIR Γ) :
    (foldFun z s n).eval ρ =
      natFoldHost (z.eval ρ) (fun k ih a => s.eval (a, ih, k, ρ)) (n.eval ρ) := by
  unfold foldFun
  split
  · split
    · rename_i h; exact eval_descend? h ρ
    · split
      · rename_i h; exact eval_descendSucc? h ρ
      · exact natFoldFunHost_eq _ _ _
  · split
    · rename_i h; subst h; exact eval_divModFold _ _ ρ
    · split
      · rename_i h; exact eval_descend? h ρ
      · exact natFoldFunHost_eq _ _ _
  · split
    · rename_i h; exact eval_descend? h ρ
    · exact natFoldFunHost_eq _ _ _
  · exact natFoldFunHost_eq _ _ _

theorem IRExpr.eval_foldOpt {Γ : List IRTy} {A : IRTy} (z : IRExpr Γ A)
    (s : IRExpr (A :: .nat :: Γ) A) (n : IRExpr Γ .nat) (ρ : EnvIR Γ) :
    (foldOpt z s n).eval ρ = (IRExpr.natFold z s n).eval ρ := by
  unfold foldOpt
  split
  · exact eval_foldNat _ _ _ ρ
  · split
    · rename_i h
      rw [lamBody?_some h]; exact eval_foldFun _ _ _ ρ
    · rfl
  · rfl

private theorem natOpFun?_some {Γ : List IRTy} {f : IRExpr Γ (.arr .nat (.arr .nat .nat))} {o : NatOp}
    (h : f.natOpFun? = some o) : f = .natOpFun o := by
  unfold IRExpr.natOpFun? at h
  split at h
  · cases h; assumption
  split at h
  · cases h; assumption
  split at h
  · cases h; assumption
  split at h
  · cases h; assumption
  · cases h

theorem IRExpr.eval_appNat {Γ : List IRTy} (f : IRExpr Γ (.arr .nat .nat)) (b : IRExpr Γ .nat)
    (ρ : EnvIR Γ) : (appNat f b).eval ρ = (IRExpr.app f b).eval ρ := by
  unfold appNat
  split
  · split
    · rename_i g a o ho
      rw [natOpFun?_some ho]; rfl
    · rfl
  · rfl

theorem IRExpr.eval_appOpt {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B))
    (u : IRExpr Γ A) (ρ : EnvIR Γ) :
    (appOpt f u).eval ρ = (IRExpr.app f u).eval ρ := by
  unfold appOpt
  split
  · exact eval_appNat _ _ ρ
  · rfl

theorem IRExpr.eval_sumCaseOpt {Γ : List IRTy} {A B C : IRTy} (u : IRExpr (A :: Γ) C)
    (v : IRExpr (B :: Γ) C) (s : IRExpr Γ (.sum A B)) (ρ : EnvIR Γ) :
    (sumCaseOpt u v s).eval ρ = (IRExpr.sumCase u v s).eval ρ := by
  unfold sumCaseOpt
  split
  · split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      simp only [eval]
      cases IRExpr.eval _ ρ <;> rfl
    · rfl
  · rfl

/-- `IRExpr.optNat` preserves what a program computes (strictly `[propext, Quot.sound]`). -/
theorem IRExpr.eval_optNat {Γ : List IRTy} {A : IRTy} :
    ∀ (e : IRExpr Γ A) (ρ : EnvIR Γ), e.optNat.eval ρ = e.eval ρ
  | .var _, _ | .unitLit, _ | .bLit _, _ | .nLit _, _ | .nil, _ => rfl
  | .succ e, ρ => congrArg Nat.succ (eval_optNat e ρ)
  | .natOp o a b, ρ => by simp only [optNat, eval, eval_optNat a ρ, eval_optNat b ρ]
  | .ite c t e, ρ => by
      simp only [optNat, eval, eval_optNat c ρ, eval_optNat t ρ, eval_optNat e ρ]
  | .natCase z s n, ρ => by
      simp only [optNat, eval, eval_optNat n ρ]
      cases n.eval ρ with
      | zero => exact eval_optNat z ρ
      | succ k => exact eval_optNat s (k, ρ)
  | .natFold z s n, ρ => by
      rw [optNat, eval_foldOpt]
      simp only [eval, eval_optNat z ρ, eval_optNat n ρ]
      congr 1; funext k ih; exact eval_optNat s (ih, k, ρ)
  | .natFoldFun z s n, ρ => by
      simp only [optNat, eval, eval_optNat z ρ, eval_optNat n ρ]
      congr 1; funext k ih a; exact eval_optNat s (a, ih, k, ρ)
  | .pair a b, ρ => by simp only [optNat, eval, eval_optNat a ρ, eval_optNat b ρ]
  | .fst p, ρ => congrArg Prod.fst (eval_optNat p ρ)
  | .snd p, ρ => congrArg Prod.snd (eval_optNat p ρ)
  | .inl a, ρ => congrArg Sum.inl (eval_optNat a ρ)
  | .inr b, ρ => congrArg Sum.inr (eval_optNat b ρ)
  | .sumCase u v s, ρ => by
      rw [optNat, eval_sumCaseOpt]
      simp only [eval, eval_optNat s ρ]
      cases s.eval ρ with
      | inl a => exact eval_optNat u (a, ρ)
      | inr b => exact eval_optNat v (b, ρ)
  | .cons h t, ρ => by simp only [optNat, eval, eval_optNat h ρ, eval_optNat t ρ]
  | .listCase z c xs, ρ => by
      simp only [optNat, eval, eval_optNat xs ρ]
      cases xs.eval ρ with
      | nil => exact eval_optNat z ρ
      | cons hd tl => exact eval_optNat c (tl, hd, ρ)
  | .listFold z c xs, ρ => by
      simp only [optNat, eval, eval_optNat z ρ, eval_optNat xs ρ]
      congr 1; funext hd tl ih; exact eval_optNat c (ih, tl, hd, ρ)
  | .listFoldFun z c xs, ρ => by
      simp only [optNat, eval, eval_optNat z ρ, eval_optNat xs ρ]
      congr 1; funext hd tl ih b; exact eval_optNat c (b, ih, tl, hd, ρ)
  | .natFoldStop z s n, ρ => by
      simp only [optNat, eval, eval_optNat z ρ, eval_optNat n ρ]
      congr 1; funext k; exact eval_optNat s (k, ρ)
  | .listFoldStop z c xs, ρ => by
      simp only [optNat, eval, eval_optNat z ρ, eval_optNat xs ρ]
      congr 1; funext hd tl; exact eval_optNat c (tl, hd, ρ)
  | .lam body, ρ => by
      simp only [optNat, eval]; funext x; exact eval_optNat body (x, ρ)
  | .app f u, ρ => by
      rw [optNat, eval_appOpt]
      simp only [eval, eval_optNat f ρ, eval_optNat u ρ]
  | .letIn e body, ρ => by
      simp only [optNat, eval, eval_optNat e ρ]
      exact eval_optNat body (e.eval ρ, ρ)

end Feijoa.Extract
