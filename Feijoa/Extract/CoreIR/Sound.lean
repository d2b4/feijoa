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

theorem IRExpr.eval_rename {Δ Γ : List IRTy} {A : IRTy} (r : IRRen Δ Γ)
    (e : IRExpr Γ A) {ρΔ : EnvIR Δ} {ρΓ : EnvIR Γ}
    (hρ : ∀ {B} (m : IRMem Γ B), EnvIR.get (r m) ρΔ = EnvIR.get m ρΓ) :
    (e.rename r).eval ρΔ = e.eval ρΓ := by
  induction e generalizing Δ with
  | var m => exact hρ m
  | unitLit | bLit _ | nLit _ => rfl
  | succ e ih => simp only [rename, eval, ih r hρ]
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

private theorem pr_lift_ok {Δ Γ : List IRTy} {X : IRTy} {r : IRPRen Δ Γ}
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
  | .lam body, ρ => by
      simp only [optCase, eval]; funext x; exact eval_optCase body (x, ρ)
  | .app f u, ρ => by simp only [optCase, eval, eval_optCase f ρ, eval_optCase u ρ]
  | .letIn e body, ρ => by
      simp only [optCase, eval, eval_optCase e ρ]
      exact eval_optCase body (e.eval ρ, ρ)


end Feijoa.Extract
