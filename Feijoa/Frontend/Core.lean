import Feijoa.Frontend.AST

/-!
# Core (`Feijoa.Frontend.Core`)

What the elaborator builds from a surface module, the validator compares with the author's text, and
`Resolve/` turns into kernel terms (ADR-31). A bound variable is a number: it counts the binders of its
kind, term or dimension, between it and its own binder (a de Bruijn index). The name beside a binder is
only for display. Universe level parameters and declarations keep their names.

The elaborator works on the same type `ETm`, with metavariables (`ELvl.lmeta`, `ETm.emeta`) for what it
has yet to find. The resolver refuses both, so core that the kernel accepts has none.
-/

namespace Feijoa.Frontend.Surface

/-- Parameter binder visibility (`(x : A)`, `{x : A}` or the instance binder `[x : A]`). An
    instance argument is not written at a call site: the elaborator fills it with a hypothesis in
    scope or a parent projection of one (ADR-19, `docs/design/instance-args.md`), and the validator
    admits only such fills (`Numbered.InstFill`). `f {{e}}` passes it explicitly. -/
inductive BinderMode where
  | explicit
  | implicit
  | inst
  deriving DecidableEq, Repr

/-- Unscoped elaboration dimension term (index `0` = innermost dimension binder). -/
inductive EDim where
  | zero
  | one
  | var (idx : Nat)
  deriving DecidableEq, Repr

/-- Unscoped elaboration cofibration. -/
inductive ECof where
  | eq (r s : EDim)
  | or (a b : ECof)
  | and (a b : ECof)
  | all (a : ECof)
  deriving DecidableEq, Repr

/-- Elaboration-time universe level expression with declaration parameters and level metas. -/
inductive ELvl where
  | zero
  | succ (l : ELvl)
  | lmax (a b : ELvl)
  | lparam (name : Name)
  | lmeta (id : Nat)
  deriving DecidableEq, Repr

/-- Nullary leaves and global references in `ETm`. -/
inductive ELeaf where
  | empty | unit | bool | nat | s1
  | u (l : ELvl)
  | cEmpty (l : ELvl) | cUnit (l : ELvl) | cBool (l : ELvl) | cNat (l : ELvl) | cS1 (l : ELvl)
  | cU (l j : ELvl)
  | tt | true | false | zero | nil | base | north | south | abort
  | natLit (k : Nat)
  | gvar (mod? : Option ModName) (name : Name) (lvls : List ELvl := [])
  deriving DecidableEq, Repr

/-- Unary pass-through type/term constructors in `ETm`. -/
inductive EUnOp where
  | el | lift | list | cList | susp | cSusp | trunc | cTrunc | inTrunc | quotIn
  | inlP | inrP | succ | inl | inr | fst | snd
  deriving DecidableEq, Repr

/-- Binary pass-through type/term constructors in `ETm`. -/
inductive EBinOp where
  | sum | cSum | cons | pair | app | ann
  deriving DecidableEq, Repr

/-- Factored elaboration IR (~29 constructors vs. 59 unfactored) with unscoped de Bruijn
    term/dimension indices and scoped metavariable applications `emeta`. -/
inductive ETm where
  | leaf (k : ELeaf)
  | unOp (op : EUnOp) (a : ETm)
  | binOp (op : EBinOp) (a b : ETm)
  | lvar (idx : Nat)
  | loop (r : EDim)
  | merid (a : ETm) (r : EDim)
  | squash (x y : ETm) (r : EDim)
  | pi (mode : BinderMode) (x : Name) (A B : ETm)
  | sigma (x : Name) (A B : ETm)
  | pathP (i : Name) (A a0 a1 : ETm)
  | cPi (x : Name) (a b : ETm)
  | cSigma (x : Name) (a b : ETm)
  | cPathP (i : Name) (a a0 a1 : ETm)
  | id (A a0 a1 : ETm)
  | cId (a a0 a1 : ETm)
  | idIn (φ : ECof) (p : ETm)
  | quot (A : ETm) (x y : Name) (R : ETm)
  | cQuot (a : ETm) (x y : Name) (r : ETm)
  | quotEq (a0 a1 rel : ETm) (r : EDim)
  | quotTrunc (x y p q : ETm) (r s : EDim)
  | pushout (A B C f g : ETm)
  | cPushout (a b c f g : ETm)
  | glueP (f g c : ETm) (r : EDim)
  | lam (x : Name) (A body : ETm)
  | plam (i : Name) (body : ETm)
  | papp (p : ETm) (r : EDim)
  | split (φ : ECof) (t : ETm) (ψ : ECof) (u : ETm)
  | glue (φ : ECof) (T e B : ETm)
  | cGlue (φ : ECof) (t e b : ETm)
  | glueTm (φ : ECof) (T e t B a : ETm)
  | unglue (φ : ECof) (e B g : ETm)
  | com (i : Name) (A : ETm) (r r' : EDim) (φ : ECof) (j : Name) (t b : ETm)
  | fhcom (A : ETm) (r r' : EDim) (φ : ECof) (j : Name) (t b : ETm)
  | coe (i : Name) (A : ETm) (r r' : EDim) (b : ETm)
  | coeSusp (i : Name) (A : ETm) (r r' : EDim) (b : ETm)
  | coeTrunc (i : Name) (A : ETm) (r r' : EDim) (b : ETm)
  | coeId (i : Name) (A a0 a1 : ETm) (r r' : EDim) (b : ETm)
  | coeQuot (i : Name) (A : ETm) (x y : Name) (R : ETm) (r r' : EDim) (b : ETm)
  | coePushout (i : Name) (A B C f g : ETm) (r r' : EDim) (b : ETm)
  | hcom (A : ETm) (r r' : EDim) (φ : ECof) (j : Name) (t b : ETm)
  | emptyRec (x : Name) (C t : ETm)
  | boolRec (x : Name) (C t u0 u1 : ETm)
  | natRec (x : Name) (C z : ETm) (k r : Name) (s t : ETm)
  | sumRec (x : Name) (C : ETm) (a : Name) (u : ETm) (b : Name) (v t : ETm)
  | listRec (x : Name) (C z : ETm) (h t r : Name) (c xs : ETm)
  | s1Rec (x : Name) (C b : ETm) (i : Name) (l sc : ETm)
  | suspRec (x : Name) (C nT sT : ETm) (a i : Name) (m sc : ETm)
  | truncRec (x : Name) (C : ETm) (a : Name) (f sq sc : ETm)
  | idRec (y p : Name) (C A a0 d e : ETm)
  | quotRec (x : Name) (C : ETm) (a : Name) (f eq tr sc : ETm)
  | pushoutRec (x : Name) (M : ETm) (a : Name) (fl : ETm) (b : Name) (fr : ETm)
      (c i : Name) (fg sc : ETm)
  | emeta (id : Nat) (dSpine : List EDim) (tSpine : List ETm)

/-- `x = y`, asked only if `b`. -/
@[inline] def sameIf {α : Type} [BEq α] (b : Bool) (x y : α) : Bool := !b || x == y

-- Manual 1-level outer-dispatch structural comparison of `ETm` (avoids `O(k²)` simultaneous-match blowup).
mutual
  def ETm.sameList (n : Bool) (xs ys : List ETm) : Bool :=
    match xs, ys with
    | [], [] => true
    | x :: xs', y :: ys' => x.same n y && ETm.sameList n xs' ys'
    | _, _ => false
  termination_by structural xs

  /-- Whether two terms are equal. Without `n`, the names of binders and the modes of `Pi` may differ:
      they are for readers, and the kernel sees neither. -/
  def ETm.same (n : Bool) (x : ETm) : ETm → Bool :=
    match x with
    | .leaf a => fun | .leaf b => a == b | _ => false
    | .unOp o1 a => fun | .unOp o2 b => o1 == o2 && a.same n b | _ => false
    | .binOp o1 a1 b1 => fun | .binOp o2 a2 b2 => o1 == o2 && a1.same n a2 && b1.same n b2 | _ => false
    | .lvar i => fun | .lvar j => i == j | _ => false
    | .loop r => fun | .loop s => r == s | _ => false
    | .merid a1 r1 => fun | .merid a2 r2 => r1 == r2 && a1.same n a2 | _ => false
    | .squash x1 y1 r1 => fun
        | .squash x2 y2 r2 => r1 == r2 && x1.same n x2 && y1.same n y2 | _ => false
    | .pi m1 x1 A1 B1 => fun
        | .pi m2 x2 A2 B2 => sameIf n m1 m2 && sameIf n x1 x2 && A1.same n A2 && B1.same n B2 | _ => false
    | .sigma x1 A1 B1 => fun
        | .sigma x2 A2 B2 => sameIf n x1 x2 && A1.same n A2 && B1.same n B2 | _ => false
    | .pathP i1 A1 x1 y1 => fun
        | .pathP i2 A2 x2 y2 => sameIf n i1 i2 && A1.same n A2 && x1.same n x2 && y1.same n y2 | _ => false
    | .cPi x1 a1 b1 => fun | .cPi x2 a2 b2 => sameIf n x1 x2 && a1.same n a2 && b1.same n b2 | _ => false
    | .cSigma x1 a1 b1 => fun | .cSigma x2 a2 b2 => sameIf n x1 x2 && a1.same n a2 && b1.same n b2 | _ => false
    | .cPathP i1 a1 x1 y1 => fun
        | .cPathP i2 a2 x2 y2 => sameIf n i1 i2 && a1.same n a2 && x1.same n x2 && y1.same n y2 | _ => false
    | .id A1 x1 y1 => fun
        | .id A2 x2 y2 => A1.same n A2 && x1.same n x2 && y1.same n y2 | _ => false
    | .cId a1 x1 y1 => fun
        | .cId a2 x2 y2 => a1.same n a2 && x1.same n x2 && y1.same n y2 | _ => false
    | .idIn φ1 p1 => fun
        | .idIn φ2 p2 => φ1 == φ2 && p1.same n p2 | _ => false
    | .quot A1 x1 y1 R1 => fun
        | .quot A2 x2 y2 R2 => sameIf n x1 x2 && sameIf n y1 y2 && A1.same n A2 && R1.same n R2 | _ => false
    | .cQuot a1 x1 y1 r1 => fun
        | .cQuot a2 x2 y2 r2 => sameIf n x1 x2 && sameIf n y1 y2 && a1.same n a2 && r1.same n r2 | _ => false
    | .quotEq a01 a11 rel1 r1 => fun
        | .quotEq a02 a12 rel2 r2 => r1 == r2 && a01.same n a02 && a11.same n a12 && rel1.same n rel2 | _ => false
    | .quotTrunc x1 y1 p1 q1 r1 s1 => fun
        | .quotTrunc x2 y2 p2 q2 r2 s2 =>
            r1 == r2 && s1 == s2 && x1.same n x2 && y1.same n y2 && p1.same n p2 && q1.same n q2
        | _ => false
    | .pushout A1 B1 C1 f1 g1 => fun
        | .pushout A2 B2 C2 f2 g2 =>
            A1.same n A2 && B1.same n B2 && C1.same n C2 && f1.same n f2 && g1.same n g2
        | _ => false
    | .cPushout a1 b1 c1 f1 g1 => fun
        | .cPushout a2 b2 c2 f2 g2 =>
            a1.same n a2 && b1.same n b2 && c1.same n c2 && f1.same n f2 && g1.same n g2
        | _ => false
    | .glueP f1 g1 c1 r1 => fun
        | .glueP f2 g2 c2 r2 => r1 == r2 && f1.same n f2 && g1.same n g2 && c1.same n c2
        | _ => false
    | .lam x1 A1 b1 => fun | .lam x2 A2 b2 => sameIf n x1 x2 && A1.same n A2 && b1.same n b2 | _ => false
    | .plam i1 b1 => fun | .plam i2 b2 => sameIf n i1 i2 && b1.same n b2 | _ => false
    | .papp p1 r1 => fun | .papp p2 r2 => r1 == r2 && p1.same n p2 | _ => false
    | .split φ1 t1 ψ1 u1 => fun
        | .split φ2 t2 ψ2 u2 => φ1 == φ2 && ψ1 == ψ2 && t1.same n t2 && u1.same n u2 | _ => false
    | .glue φ1 T1 e1 B1 => fun
        | .glue φ2 T2 e2 B2 => φ1 == φ2 && T1.same n T2 && e1.same n e2 && B1.same n B2 | _ => false
    | .cGlue φ1 t1 e1 b1 => fun
        | .cGlue φ2 t2 e2 b2 => φ1 == φ2 && t1.same n t2 && e1.same n e2 && b1.same n b2 | _ => false
    | .glueTm φ1 T1 e1 t1 B1 a1 => fun
        | .glueTm φ2 T2 e2 t2 B2 a2 =>
            φ1 == φ2 && T1.same n T2 && e1.same n e2 && t1.same n t2 && B1.same n B2 && a1.same n a2
        | _ => false
    | .unglue φ1 e1 B1 g1 => fun
        | .unglue φ2 e2 B2 g2 => φ1 == φ2 && e1.same n e2 && B1.same n B2 && g1.same n g2 | _ => false
    | .com i1 A1 r1 s1 φ1 j1 t1 b1 => fun
        | .com i2 A2 r2 s2 φ2 j2 t2 b2 =>
            sameIf n i1 i2 && r1 == r2 && s1 == s2 && φ1 == φ2 && sameIf n j1 j2 && A1.same n A2 && t1.same n t2 && b1.same n b2
        | _ => false
    | .fhcom A1 r1 s1 φ1 j1 t1 b1 => fun
        | .fhcom A2 r2 s2 φ2 j2 t2 b2 =>
            r1 == r2 && s1 == s2 && φ1 == φ2 && sameIf n j1 j2 && A1.same n A2 && t1.same n t2 && b1.same n b2
        | _ => false
    | .coe i1 A1 r1 s1 b1 => fun
        | .coe i2 A2 r2 s2 b2 => sameIf n i1 i2 && r1 == r2 && s1 == s2 && A1.same n A2 && b1.same n b2 | _ => false
    | .coeSusp i1 A1 r1 s1 b1 => fun
        | .coeSusp i2 A2 r2 s2 b2 => sameIf n i1 i2 && r1 == r2 && s1 == s2 && A1.same n A2 && b1.same n b2 | _ => false
    | .coeTrunc i1 A1 r1 s1 b1 => fun
        | .coeTrunc i2 A2 r2 s2 b2 => sameIf n i1 i2 && r1 == r2 && s1 == s2 && A1.same n A2 && b1.same n b2 | _ => false
    | .coeId i1 A1 x1 y1 r1 s1 b1 => fun
        | .coeId i2 A2 x2 y2 r2 s2 b2 =>
            sameIf n i1 i2 && r1 == r2 && s1 == s2 && A1.same n A2 && x1.same n x2 && y1.same n y2 && b1.same n b2
        | _ => false
    | .coeQuot i1 A1 x1 y1 R1 r1 s1 b1 => fun
        | .coeQuot i2 A2 x2 y2 R2 r2 s2 b2 =>
            sameIf n i1 i2 && sameIf n x1 x2 && sameIf n y1 y2 && r1 == r2 && s1 == s2 && A1.same n A2 && R1.same n R2 && b1.same n b2
        | _ => false
    | .coePushout i1 A1 B1 C1 f1 g1 r1 s1 b1 => fun
        | .coePushout i2 A2 B2 C2 f2 g2 r2 s2 b2 =>
            sameIf n i1 i2 && r1 == r2 && s1 == s2 &&
            A1.same n A2 && B1.same n B2 && C1.same n C2 && f1.same n f2 && g1.same n g2 && b1.same n b2
        | _ => false
    | .hcom A1 r1 s1 φ1 j1 t1 b1 => fun
        | .hcom A2 r2 s2 φ2 j2 t2 b2 =>
            r1 == r2 && s1 == s2 && φ1 == φ2 && sameIf n j1 j2 && A1.same n A2 && t1.same n t2 && b1.same n b2
        | _ => false
    | .emptyRec x1 C1 t1 => fun | .emptyRec x2 C2 t2 => sameIf n x1 x2 && C1.same n C2 && t1.same n t2 | _ => false
    | .boolRec x1 C1 t1 u1 v1 => fun
        | .boolRec x2 C2 t2 u2 v2 => sameIf n x1 x2 && C1.same n C2 && t1.same n t2 && u1.same n u2 && v1.same n v2
        | _ => false
    | .natRec x1 C1 z1 k1 r1 s1 t1 => fun
        | .natRec x2 C2 z2 k2 r2 s2 t2 =>
            sameIf n x1 x2 && sameIf n k1 k2 && sameIf n r1 r2 && C1.same n C2 && z1.same n z2 && s1.same n s2 && t1.same n t2
        | _ => false
    | .sumRec x1 C1 a1 u1 b1 v1 t1 => fun
        | .sumRec x2 C2 a2 u2 b2 v2 t2 =>
            sameIf n x1 x2 && sameIf n a1 a2 && sameIf n b1 b2 && C1.same n C2 && u1.same n u2 && v1.same n v2 && t1.same n t2
        | _ => false
    | .listRec x1 C1 z1 h1 t1 r1 c1 xs1 => fun
        | .listRec x2 C2 z2 h2 t2 r2 c2 xs2 =>
            sameIf n x1 x2 && sameIf n h1 h2 && sameIf n t1 t2 && sameIf n r1 r2 && C1.same n C2 && z1.same n z2 && c1.same n c2 && xs1.same n xs2
        | _ => false
    | .s1Rec x1 C1 b1 i1 l1 sc1 => fun
        | .s1Rec x2 C2 b2 i2 l2 sc2 =>
            sameIf n x1 x2 && sameIf n i1 i2 && C1.same n C2 && b1.same n b2 && l1.same n l2 && sc1.same n sc2
        | _ => false
    | .suspRec x1 C1 n1 s1 a1 i1 m1 sc1 => fun
        | .suspRec x2 C2 n2 s2 a2 i2 m2 sc2 =>
            sameIf n x1 x2 && sameIf n a1 a2 && sameIf n i1 i2 && C1.same n C2 && n1.same n n2 && s1.same n s2 && m1.same n m2 && sc1.same n sc2
        | _ => false
    | .truncRec x1 C1 a1 f1 sq1 sc1 => fun
        | .truncRec x2 C2 a2 f2 sq2 sc2 =>
            sameIf n x1 x2 && sameIf n a1 a2 && C1.same n C2 && f1.same n f2 && sq1.same n sq2 && sc1.same n sc2
        | _ => false
    | .idRec y1 p1 C1 A1 a01 d1 e1 => fun
        | .idRec y2 p2 C2 A2 a02 d2 e2 =>
            sameIf n y1 y2 && sameIf n p1 p2 && C1.same n C2 && A1.same n A2 && a01.same n a02 && d1.same n d2 && e1.same n e2
        | _ => false
    | .quotRec x1 C1 a1 f1 eq1 tr1 sc1 => fun
        | .quotRec x2 C2 a2 f2 eq2 tr2 sc2 =>
            sameIf n x1 x2 && sameIf n a1 a2 && C1.same n C2 && f1.same n f2 && eq1.same n eq2 && tr1.same n tr2 && sc1.same n sc2
        | _ => false
    | .pushoutRec x1 M1 a1 fl1 b1 fr1 c1 i1 fg1 sc1 => fun
        | .pushoutRec x2 M2 a2 fl2 b2 fr2 c2 i2 fg2 sc2 =>
            sameIf n x1 x2 && sameIf n a1 a2 && sameIf n b1 b2 && sameIf n c1 c2 && sameIf n i1 i2 &&
            M1.same n M2 && fl1.same n fl2 && fr1.same n fr2 && fg1.same n fg2 && sc1.same n sc2
        | _ => false
    | .emeta id1 ds1 ts1 => fun
        | .emeta id2 ds2 ts2 => id1 == id2 && ds1 == ds2 && ETm.sameList n ts1 ts2 | _ => false
  termination_by structural x
end

def ETm.beq (x y : ETm) : Bool := x.same true y

instance : BEq ETm := ⟨ETm.beq⟩

/-! `ETm.beq` is equality. Object files need this: a file is written only if it reads back as the same
core (`ObjectFile.readsBack`). -/

/-- `beq_iff_eq` and `beq_self_eq_true` would bring in `Classical.choice`: the first for numbers, the
    second for names. -/
private theorem nat_beq {m n : Nat} : (m == n) = true ↔ m = n :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl m⟩

private theorem self_beq {α : Type} [BEq α] [LawfulBEq α] (x : α) : (x == x) = true := beq_iff_eq.mpr rfl

private theorem sameIf_true {α : Type} [BEq α] (x y : α) : sameIf true x y = (x == y) := rfl

private theorem ETm.eq_of_same (x : ETm) : ∀ y, x.same true y = true → x = y := by
  induction x using ETm.rec (motive_2 := fun xs => ∀ ys, ETm.sameList true xs ys = true → xs = ys) with
  | nil => rename_i ys h; cases ys with | nil => rfl | cons => exact Bool.noConfusion h
  | cons x xs hx hxs =>
      rename_i ys h
      cases ys with
      | nil => exact Bool.noConfusion h
      | cons y ys =>
          have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
          rw [hx _ h1, hxs _ h2]
  | _ =>
      intro y h
      cases y <;> first
        | exact Bool.noConfusion h
        | (simp only [ETm.same, sameIf_true, Bool.and_eq_true, nat_beq] at h
           try simp only [beq_iff_eq] at h
           repeat cases ‹_ ∧ _›
           congr 1 <;> first | assumption | (rename_i ih _ _; solve_by_elim))

private theorem ETm.same_self (x : ETm) : x.same true x = true := by
  induction x using ETm.rec (motive_2 := fun xs => ETm.sameList true xs xs = true) with
  | lvar n => exact Nat.beq_refl n
  | emeta n ds ts h =>
      show (n == n && ds == ds && ETm.sameList true ts ts) = true
      rw [nat_beq.mpr rfl, self_beq ds, h]; rfl
  | nil => rfl
  | cons x xs hx hxs => simp only [ETm.sameList, hx, hxs, Bool.and_self]
  | _ => simp only [ETm.same, sameIf_true, self_beq, Bool.and_self, *]

instance : LawfulBEq ETm where
  eq_of_beq := ETm.eq_of_same _ _
  rfl := ETm.same_self _

instance : DecidableEq ETm := fun _ _ => decidable_of_iff _ beq_iff_eq

end Feijoa.Frontend.Surface

namespace Feijoa.Frontend

/-- Core top-level declaration, with a source span and optional universe level parameters. -/
structure CoreDecl where
  span : Span
  kind : SDeclKind
  name : Name
  levelParams : List Name := []
  ty : Surface.ETm
  body : Option Surface.ETm
  deriving DecidableEq

/-- Core module. -/
structure CoreModule where
  name : ModName
  imports : List (Span × ModName)
  decls : List CoreDecl
  deriving DecidableEq

end Feijoa.Frontend
