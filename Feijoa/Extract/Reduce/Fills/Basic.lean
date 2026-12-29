import Feijoa.Rules.CofDec
import Feijoa.Extract.Reduce.Defs

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## Filling dropped tubes back in (`TyFills`, `TmFills`) -/

/-- The face `φ` can never hold. -/
abbrev DeadFace {d : Nat} (φ : Cof d) : Prop := CofEntails [φ] .cbot

theorem DeadFace.dsubst {k d : Nat} {φ : Cof d} (h : DeadFace φ) (σ : DSub k d) :
    DeadFace (φ.dsubst σ) := CofEntails.dsubst h σ

mutual
  /-- `TyFills D A A'`: `A` is `A'` with each `droppedTube` replaced by some term. A `droppedTube`
      may be replaced only under a face that cannot hold, or anywhere if `D` holds. -/
  inductive TyFills : Prop → {d n : Nat} → Ty d n → Ty d n → Prop where
    | leaf {D : Prop} {d n : Nat} {k : TyLeaf} : TyFills D (d := d) (n := n) (.leaf k) (.leaf k)
    | unOp {D : Prop} {d n : Nat} {op : TyUnOp} {A A' : Ty d n} :
        TyFills D A A' → TyFills D (.unOp op A) (.unOp op A')
    | sum {D : Prop} {d n : Nat} {A A' B B' : Ty d n} :
        TyFills D A A' → TyFills D B B' → TyFills D (.sum A B) (.sum A' B')
    | binder {D : Prop} {d n : Nat} {op : BinderKind} {A A' : Ty d n} {B B' : Ty d (n + 1)} :
        TyFills D A A' → TyFills D B B' → TyFills D (.binder op A B) (.binder op A' B')
    | pathP {D : Prop} {d n : Nat} {A A' : Ty (d + 1) n} {a0 a0' a1 a1' : Tm d n} :
        TyFills D A A' → TmFills D a0 a0' → TmFills D a1 a1' →
        TyFills D (.pathP A a0 a1) (.pathP A' a0' a1')
    | el {D : Prop} {d n : Nat} {a a' : Tm d n} : TmFills D a a' → TyFills D (.el a) (.el a')
    | glue {D : Prop} {d n : Nat} {φ : Cof d} {T T' B B' : Ty d n} {e e' : Tm d n} :
        TyFills D T T' → TmFills D e e' → TyFills D B B' →
        TyFills D (.glue φ T e B) (.glue φ T' e' B')
    | id {D : Prop} {d n : Nat} {A A' : Ty d n} {a0 a0' a1 a1' : Tm d n} :
        TyFills D A A' → TmFills D a0 a0' → TmFills D a1 a1' →
        TyFills D (.id A a0 a1) (.id A' a0' a1')
    | quot {D : Prop} {d n : Nat} {A A' : Ty d n} {R R' : Ty d (n + 2)} :
        TyFills D A A' → TyFills D R R' → TyFills D (.quot A R) (.quot A' R')
    | pushout {D : Prop} {d n : Nat} {A A' B B' C C' : Ty d n} {f f' g g' : Tm d n} :
        TyFills D A A' → TyFills D B B' → TyFills D C C' → TmFills D f f' → TmFills D g g' →
        TyFills D (.pushout A B C f g) (.pushout A' B' C' f' g')

  /-- `TmFills D t t'`: `t` is `t'` with each `droppedTube` replaced by some term (see `TyFills`). -/
  inductive TmFills : Prop → {d n : Nat} → Tm d n → Tm d n → Prop where
    | dropped {D : Prop} {d n : Nat} {t : Tm d n} : D → TmFills D t droppedTube
    | var {D : Prop} {d n : Nat} {x : Fin n} : TmFills D (d := d) (.var x) (.var x)
    | const {D : Prop} {d n : Nat} {c : DeclId} {ls : List Lvl} :
        TmFills D (d := d) (n := n) (.const c ls) (.const c ls)
    | leaf {D : Prop} {d n : Nat} {k : TmLeaf} : TmFills D (d := d) (n := n) (.leaf k) (.leaf k)
    | unOp {D : Prop} {d n : Nat} {op : TmUnOp} {t t' : Tm d n} :
        TmFills D t t' → TmFills D (.unOp op t) (.unOp op t')
    | binOp {D : Prop} {d n : Nat} {op : TmBinOp} {a a' b b' : Tm d n} :
        TmFills D a a' → TmFills D b b' → TmFills D (.binOp op a b) (.binOp op a' b')
    | cBinder {D : Prop} {d n : Nat} {op : BinderKind} {a a' : Tm d n} {b b' : Tm d (n + 1)} :
        TmFills D a a' → TmFills D b b' → TmFills D (.cBinder op a b) (.cBinder op a' b')
    | dim1 {D : Prop} {d n : Nat} {op : TmDim1Op} {t t' : Tm d n} {r : Dim d} :
        TmFills D t t' → TmFills D (.dim1 op t r) (.dim1 op t' r)
    | triDim1 {D : Prop} {d n : Nat} {op : TmTriDim1Op} {a a' b b' c c' : Tm d n} {r : Dim d} :
        TmFills D a a' → TmFills D b b' → TmFills D c c' →
        TmFills D (.triDim1 op a b c r) (.triDim1 op a' b' c' r)
    | coeHit {D : Prop} {d n : Nat} {A A' : Ty (d + 1) n} {r r' : Dim d} {b b' : Tm d n} :
        TyFills D A A' → TmFills D b b' → TmFills D (.coeHit A r r' b) (.coeHit A' r r' b')
    | emptyRec {D : Prop} {d n : Nat} {C C' : Ty d (n + 1)} {t t' : Tm d n} :
        TyFills D C C' → TmFills D t t' → TmFills D (.emptyRec C t) (.emptyRec C' t')
    | boolRec {D : Prop} {d n : Nat} {C C' : Ty d (n + 1)} {t t' u0 u0' u1 u1' : Tm d n} :
        TyFills D C C' → TmFills D t t' → TmFills D u0 u0' → TmFills D u1 u1' →
        TmFills D (.boolRec C t u0 u1) (.boolRec C' t' u0' u1')
    | natRec {D : Prop} {d n : Nat} {C C' : Ty d (n + 1)} {z z' : Tm d n} {s s' : Tm d (n + 2)}
        {t t' : Tm d n} :
        TyFills D C C' → TmFills D z z' → TmFills D s s' → TmFills D t t' →
        TmFills D (.natRec C z s t) (.natRec C' z' s' t')
    | sumRec {D : Prop} {d n : Nat} {C C' : Ty d (n + 1)} {u u' v v' : Tm d (n + 1)}
        {t t' : Tm d n} :
        TyFills D C C' → TmFills D u u' → TmFills D v v' → TmFills D t t' →
        TmFills D (.sumRec C u v t) (.sumRec C' u' v' t')
    | lam {D : Prop} {d n : Nat} {A A' : Ty d n} {t t' : Tm d (n + 1)} :
        TyFills D A A' → TmFills D t t' → TmFills D (.lam A t) (.lam A' t')
    | plam {D : Prop} {d n : Nat} {t t' : Tm (d + 1) n} :
        TmFills D t t' → TmFills D (.plam t) (.plam t')
    | split {D : Prop} {d n : Nat} {φ ψ : Cof d} {t t' u u' : Tm d n} :
        TmFills (D ∨ DeadFace φ) t t' → TmFills (D ∨ DeadFace ψ) u u' →
        TmFills D (.split φ t ψ u) (.split φ t' ψ u')
    | com {D : Prop} {d n : Nat} {A A' : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {t t' : Tm (d + 1) n} {b b' : Tm d n} :
        TyFills D A A' → TmFills (D ∨ DeadFace φ) t t' → TmFills D b b' →
        TmFills D (.com A r r' φ t b) (.com A' r r' φ t' b')
    | fhcom {D : Prop} {d n : Nat} {A A' : Ty d n} {r r' : Dim d} {φ : Cof d}
        {t t' : Tm (d + 1) n} {b b' : Tm d n} :
        TyFills D A A' → TmFills (D ∨ DeadFace φ) t t' → TmFills D b b' →
        TmFills D (.fhcom A r r' φ t b) (.fhcom A' r r' φ t' b')
    | ann {D : Prop} {d n : Nat} {t t' : Tm d n} {A A' : Ty d n} :
        TmFills D t t' → TyFills D A A' → TmFills D (.ann t A) (.ann t' A')
    | cPathP {D : Prop} {d n : Nat} {a a' : Tm (d + 1) n} {a0 a0' a1 a1' : Tm d n} :
        TmFills D a a' → TmFills D a0 a0' → TmFills D a1 a1' →
        TmFills D (.cPathP a a0 a1) (.cPathP a' a0' a1')
    | cGlue {D : Prop} {d n : Nat} {φ : Cof d} {t t' e e' b b' : Tm d n} :
        TmFills D t t' → TmFills D e e' → TmFills D b b' →
        TmFills D (.cGlue φ t e b) (.cGlue φ t' e' b')
    | glueTm {D : Prop} {d n : Nat} {φ : Cof d} {T T' B B' : Ty d n} {e e' t t' a a' : Tm d n} :
        TyFills D T T' → TmFills D e e' → TyFills D B B' → TmFills D t t' → TmFills D a a' →
        TmFills D (.glueTm φ T e B t a) (.glueTm φ T' e' B' t' a')
    | unglue {D : Prop} {d n : Nat} {φ : Cof d} {B B' : Ty d n} {e e' g g' : Tm d n} :
        TmFills D e e' → TyFills D B B' → TmFills D g g' →
        TmFills D (.unglue φ e B g) (.unglue φ e' B' g')
    | listRec {D : Prop} {d n : Nat} {C C' : Ty d (n + 1)} {z z' : Tm d n} {c c' : Tm d (n + 3)}
        {xs xs' : Tm d n} :
        TyFills D C C' → TmFills D z z' → TmFills D c c' → TmFills D xs xs' →
        TmFills D (.listRec C z c xs) (.listRec C' z' c' xs')
    | loop {D : Prop} {d n : Nat} {r : Dim d} : TmFills D (n := n) (.loop r) (.loop r)
    | s1Rec {D : Prop} {d n : Nat} {C C' : Ty d (n + 1)} {b b' : Tm d n} {l l' : Tm (d + 1) n}
        {x x' : Tm d n} :
        TyFills D C C' → TmFills D b b' → TmFills D l l' → TmFills D x x' →
        TmFills D (.s1Rec C b l x) (.s1Rec C' b' l' x')
    | suspRec {D : Prop} {d n : Nat} {C C' : Ty d (n + 1)} {nT nT' sT sT' : Tm d n}
        {m m' : Tm (d + 1) (n + 1)} {x x' : Tm d n} :
        TyFills D C C' → TmFills D nT nT' → TmFills D sT sT' → TmFills D m m' → TmFills D x x' →
        TmFills D (.suspRec C nT sT m x) (.suspRec C' nT' sT' m' x')
    | squash {D : Prop} {d n : Nat} {x x' y y' : Tm d n} {r : Dim d} :
        TmFills D x x' → TmFills D y y' → TmFills D (.squash x y r) (.squash x' y' r)
    | truncRec {D : Prop} {d n : Nat} {C C' : Ty d (n + 1)} {f f' : Tm d (n + 1)}
        {sq sq' x x' : Tm d n} :
        TyFills D C C' → TmFills D f f' → TmFills D sq sq' → TmFills D x x' →
        TmFills D (.truncRec C f sq x) (.truncRec C' f' sq' x')
    | idIn {D : Prop} {d n : Nat} {φ : Cof d} {p p' : Tm d n} :
        TmFills D p p' → TmFills D (.idIn φ p) (.idIn φ p')
    | idRec {D : Prop} {d n : Nat} {A A' : Ty d n} {a0 a0' : Tm d n} {C C' : Ty d (n + 2)}
        {dT dT' e e' : Tm d n} :
        TyFills D A A' → TmFills D a0 a0' → TyFills D C C' → TmFills D dT dT' → TmFills D e e' →
        TmFills D (.idRec A a0 C dT e) (.idRec A' a0' C' dT' e')
    | cId {D : Prop} {d n : Nat} {a a' a0 a0' a1 a1' : Tm d n} :
        TmFills D a a' → TmFills D a0 a0' → TmFills D a1 a1' →
        TmFills D (.cId a a0 a1) (.cId a' a0' a1')
    | quotTrunc {D : Prop} {d n : Nat} {x x' y y' p p' q q' : Tm d n} {r s : Dim d} :
        TmFills D x x' → TmFills D y y' → TmFills D p p' → TmFills D q q' →
        TmFills D (.quotTrunc x y p q r s) (.quotTrunc x' y' p' q' r s)
    | quotRec {D : Prop} {d n : Nat} {C C' : Ty d (n + 1)} {f f' : Tm d (n + 1)}
        {eq eq' tr tr' x x' : Tm d n} :
        TyFills D C C' → TmFills D f f' → TmFills D eq eq' → TmFills D tr tr' → TmFills D x x' →
        TmFills D (.quotRec C f eq tr x) (.quotRec C' f' eq' tr' x')
    | cQuot {D : Prop} {d n : Nat} {a a' : Tm d n} {r r' : Tm d (n + 2)} :
        TmFills D a a' → TmFills D r r' → TmFills D (.cQuot a r) (.cQuot a' r')
    | pushoutRec {D : Prop} {d n : Nat} {M M' : Ty d (n + 1)} {fl fl' fr fr' : Tm d (n + 1)}
        {fg fg' : Tm (d + 1) (n + 1)} {x x' : Tm d n} :
        TyFills D M M' → TmFills D fl fl' → TmFills D fr fr' → TmFills D fg fg' → TmFills D x x' →
        TmFills D (.pushoutRec M fl fr fg x) (.pushoutRec M' fl' fr' fg' x')
    | cPushout {D : Prop} {d n : Nat} {a a' b b' c c' f f' g g' : Tm d n} :
        TmFills D a a' → TmFills D b b' → TmFills D c c' → TmFills D f f' → TmFills D g g' →
        TmFills D (.cPushout a b c f g) (.cPushout a' b' c' f' g')
end

/-! ### Reflexivity, and equality of terms without a dropped tube -/

mutual
  theorem TyFills.refl {D : Prop} {d n : Nat} : ∀ (A : Ty d n), TyFills D A A
    | .leaf _ => .leaf
    | .unOp _ A => .unOp (.refl A)
    | .sum A B => .sum (.refl A) (.refl B)
    | .binder _ A B => .binder (.refl A) (.refl B)
    | .pathP A a0 a1 => .pathP (.refl A) (.refl a0) (.refl a1)
    | .el a => .el (.refl a)
    | .glue _ T e B => .glue (.refl T) (.refl e) (.refl B)
    | .id A a0 a1 => .id (.refl A) (.refl a0) (.refl a1)
    | .quot A R => .quot (.refl A) (.refl R)
    | .pushout A B C f g => .pushout (.refl A) (.refl B) (.refl C) (.refl f) (.refl g)

  theorem TmFills.refl {D : Prop} {d n : Nat} : ∀ (t : Tm d n), TmFills D t t
    | .var _ => .var
    | .const _ _ => .const
    | .leaf _ => .leaf
    | .unOp _ t => .unOp (.refl t)
    | .binOp _ a b => .binOp (.refl a) (.refl b)
    | .cBinder _ a b => .cBinder (.refl a) (.refl b)
    | .dim1 _ t _ => .dim1 (.refl t)
    | .triDim1 _ a b c _ => .triDim1 (.refl a) (.refl b) (.refl c)
    | .coeHit A _ _ b => .coeHit (.refl A) (.refl b)
    | .emptyRec C t => .emptyRec (.refl C) (.refl t)
    | .boolRec C t u0 u1 => .boolRec (.refl C) (.refl t) (.refl u0) (.refl u1)
    | .natRec C z s t => .natRec (.refl C) (.refl z) (.refl s) (.refl t)
    | .sumRec C u v t => .sumRec (.refl C) (.refl u) (.refl v) (.refl t)
    | .lam A t => .lam (.refl A) (.refl t)
    | .plam t => .plam (.refl t)
    | .split _ t _ u => .split (.refl t) (.refl u)
    | .com A _ _ _ t b => .com (.refl A) (.refl t) (.refl b)
    | .fhcom A _ _ _ t b => .fhcom (.refl A) (.refl t) (.refl b)
    | .ann t A => .ann (.refl t) (.refl A)
    | .cPathP a a0 a1 => .cPathP (.refl a) (.refl a0) (.refl a1)
    | .cGlue _ t e b => .cGlue (.refl t) (.refl e) (.refl b)
    | .glueTm _ T e B t a => .glueTm (.refl T) (.refl e) (.refl B) (.refl t) (.refl a)
    | .unglue _ e B g => .unglue (.refl e) (.refl B) (.refl g)
    | .listRec C z c xs => .listRec (.refl C) (.refl z) (.refl c) (.refl xs)
    | .loop _ => .loop
    | .s1Rec C b l x => .s1Rec (.refl C) (.refl b) (.refl l) (.refl x)
    | .suspRec C nT sT m x => .suspRec (.refl C) (.refl nT) (.refl sT) (.refl m) (.refl x)
    | .squash x y _ => .squash (.refl x) (.refl y)
    | .truncRec C f sq x => .truncRec (.refl C) (.refl f) (.refl sq) (.refl x)
    | .idIn _ p => .idIn (.refl p)
    | .idRec A a0 C dT e => .idRec (.refl A) (.refl a0) (.refl C) (.refl dT) (.refl e)
    | .cId a a0 a1 => .cId (.refl a) (.refl a0) (.refl a1)
    | .quotTrunc x y p q _ _ => .quotTrunc (.refl x) (.refl y) (.refl p) (.refl q)
    | .quotRec C f eq tr x => .quotRec (.refl C) (.refl f) (.refl eq) (.refl tr) (.refl x)
    | .cQuot a r => .cQuot (.refl a) (.refl r)
    | .pushoutRec M fl fr fg x =>
        .pushoutRec (.refl M) (.refl fl) (.refl fr) (.refl fg) (.refl x)
    | .cPushout a b c f g => .cPushout (.refl a) (.refl b) (.refl c) (.refl f) (.refl g)
end

private theorem whole_split {d n : Nat} {φ ψ : Cof d} {t u : Tm d n}
    (h : (Tm.split φ t ψ u).whole = true) : t.whole = true ∧ u.whole = true := by
  by_cases hd : t = .abort ∧ u = .abort
  · obtain ⟨rfl, rfl⟩ := hd
    exact ⟨rfl, rfl⟩
  · rw [Tm.whole] at h
    · exact Bool.and_eq_true_iff.mp h
    · exact fun ht hu => hd ⟨ht, hu⟩

local macro "fills_whole" : tactic => `(tactic| (
  intros
  rename_i hw
  first
  | rfl
  | (simp only [Tm.whole, Bool.false_eq_true] at hw; done)
  | (simp only [Ty.whole, Tm.whole, Bool.and_eq_true] at hw; simp_all; done)
  | (have hw' := whole_split hw; simp_all; done)))

/-- A type without a dropped tube is filled in only by itself. -/
theorem TyFills.eq_of_whole {D : Prop} {d n : Nat} {A A' : Ty d n} (h : TyFills D A A') :
    A'.whole = true → A = A' := by
  induction h using TyFills.rec
    (motive_2 := fun _ {_ _} t t' _ => t'.whole = true → t = t') <;> fills_whole

/-- A term without a dropped tube is filled in only by itself. -/
theorem TmFills.eq_of_whole {D : Prop} {d n : Nat} {t t' : Tm d n} (h : TmFills D t t') :
    t'.whole = true → t = t' := by
  induction h using TmFills.rec
    (motive_1 := fun _ {_ _} A A' _ => A'.whole = true → A = A') <;> fills_whole

end Feijoa.Extract
