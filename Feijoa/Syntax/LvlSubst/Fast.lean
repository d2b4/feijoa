module

public import Feijoa.Syntax.LvlSubst.Defs

@[expose] public section

/-!
# Closure-free level instantiation (`Feijoa.Syntax.LvlSubst.Fast`, issue #124)

`Tm.lsubstFast`, the extraction reducer's level instantiation of a `defDecl` body when it unfolds a
constant. `Tm.lsubst ls` is `Tm.lmap` with the map `fun i => ls.getD i .zero`, a closure;
`Tm.lsubstFast` instead passes the list `ls` and looks a level variable up in it with `lvlGetD`.
`Tm.lsubstFast_eq` shows it is `t.lsubst ls`.
-/

namespace Feijoa.Syntax

/-- `ls.getD i .zero`, with no default-value closure. -/
def lvlGetD : List Lvl → Nat → Lvl
  | [], _ => .zero
  | l :: _, 0 => l
  | _ :: ls, i + 1 => lvlGetD ls i

/-- `Lvl.subst ls`, looking each level variable up in `ls` with `lvlGetD`. -/
def Lvl.lsubstFast (ls : List Lvl) :
    Lvl → Lvl
  | .zero => .zero
  | .succ l =>
      .succ (l.lsubstFast ls)
  | .lmax a b =>
      .lmax (a.lsubstFast ls) (b.lsubstFast ls)
  | .lvar i => lvlGetD ls i

/-- `List.map (Lvl.subst ls)`, with no closure. -/
def Lvl.listLsubstFast (ls : List Lvl) :
    List Lvl → List Lvl
  | [] => []
  | l :: rest =>
      l.lsubstFast ls :: Lvl.listLsubstFast ls rest

/-- The leaf part of `Ty.lsubstFast`: the level of `U l`. -/
def TyLeaf.lsubstFast (ls : List Lvl) :
    TyLeaf → TyLeaf
  | .u l => .u (l.lsubstFast ls)
  | k => k

/-- The leaf part of `Tm.lsubstFast`: the levels of the universe codes. -/
def TmLeaf.lsubstFast (ls : List Lvl) :
    TmLeaf → TmLeaf
  | .cEmpty l => .cEmpty (l.lsubstFast ls)
  | .cUnit l => .cUnit (l.lsubstFast ls)
  | .cBool l => .cBool (l.lsubstFast ls)
  | .cNat l => .cNat (l.lsubstFast ls)
  | .cS1 l => .cS1 (l.lsubstFast ls)
  | .cU l j =>
      .cU (l.lsubstFast ls) (j.lsubstFast ls)
  | k => k

mutual
  /-- `A.lsubst ls`, passing the list `ls` instead of the closure `fun i => ls.getD i .zero`
      (`Ty.lsubstFast_eq`). -/
  def Ty.lsubstFast {d n : Nat}
      (ls : List Lvl) : Ty d n → Ty d n
    | .leaf k =>
        .leaf (k.lsubstFast ls)
    | .unOp op A =>
        .unOp op (A.lsubstFast ls)
    | .sum A B =>
        .sum (A.lsubstFast ls) (B.lsubstFast ls)
    | .binder op A B =>
        .binder op (A.lsubstFast ls) (B.lsubstFast ls)
    | .pathP A a0 a1 =>
        .pathP (A.lsubstFast ls) (a0.lsubstFast ls) (a1.lsubstFast ls)
    | .el a =>
        .el (a.lsubstFast ls)
    | .glue φ T e B =>
        .glue φ (T.lsubstFast ls) (e.lsubstFast ls) (B.lsubstFast ls)
    | .id A a0 a1 =>
        .id (A.lsubstFast ls) (a0.lsubstFast ls) (a1.lsubstFast ls)
    | .quot A R =>
        .quot (A.lsubstFast ls) (R.lsubstFast ls)
    | .pushout A B C f g =>
        .pushout (A.lsubstFast ls) (B.lsubstFast ls) (C.lsubstFast ls) (f.lsubstFast ls)
          (g.lsubstFast ls)

  /-- `t.lsubst ls`; see `Ty.lsubstFast`. The extraction reducer instantiates a `defDecl` body's
      levels with it (`Tm.lsubstFast_eq`). -/
  def Tm.lsubstFast {d n : Nat}
      (ls : List Lvl) : Tm d n → Tm d n
    | .var x => .var x
    | .const c us =>
        .const c (Lvl.listLsubstFast ls us)
    | .leaf k =>
        .leaf (k.lsubstFast ls)
    | .unOp op t =>
        .unOp op (t.lsubstFast ls)
    | .binOp op a b =>
        .binOp op (a.lsubstFast ls) (b.lsubstFast ls)
    | .cBinder op a b =>
        .cBinder op (a.lsubstFast ls) (b.lsubstFast ls)
    | .dim1 op t r =>
        .dim1 op (t.lsubstFast ls) r
    | .triDim1 op a b c r =>
        .triDim1 op (a.lsubstFast ls) (b.lsubstFast ls) (c.lsubstFast ls) r
    | .coeHit A r r' b =>
        .coeHit (A.lsubstFast ls) r r' (b.lsubstFast ls)
    | .emptyRec C t =>
        .emptyRec (C.lsubstFast ls) (t.lsubstFast ls)
    | .boolRec C t u0 u1 =>
        .boolRec (C.lsubstFast ls) (t.lsubstFast ls) (u0.lsubstFast ls) (u1.lsubstFast ls)
    | .natRec C z s t =>
        .natRec (C.lsubstFast ls) (z.lsubstFast ls) (s.lsubstFast ls) (t.lsubstFast ls)
    | .sumRec C u v t =>
        .sumRec (C.lsubstFast ls) (u.lsubstFast ls) (v.lsubstFast ls) (t.lsubstFast ls)
    | .lam A t =>
        .lam (A.lsubstFast ls) (t.lsubstFast ls)
    | .plam t =>
        .plam (t.lsubstFast ls)
    | .split φ t ψ u =>
        .split φ (t.lsubstFast ls) ψ (u.lsubstFast ls)
    | .com A r r' φ t b =>
        .com (A.lsubstFast ls) r r' φ (t.lsubstFast ls) (b.lsubstFast ls)
    | .fhcom A r r' φ t b =>
        .fhcom (A.lsubstFast ls) r r' φ (t.lsubstFast ls) (b.lsubstFast ls)
    | .ann t A =>
        .ann (t.lsubstFast ls) (A.lsubstFast ls)
    | .cPathP a a0 a1 =>
        .cPathP (a.lsubstFast ls) (a0.lsubstFast ls) (a1.lsubstFast ls)
    | .cGlue φ t e b =>
        .cGlue φ (t.lsubstFast ls) (e.lsubstFast ls) (b.lsubstFast ls)
    | .glueTm φ T e B t a =>
        .glueTm φ (T.lsubstFast ls) (e.lsubstFast ls) (B.lsubstFast ls) (t.lsubstFast ls)
          (a.lsubstFast ls)
    | .unglue φ e B g =>
        .unglue φ (e.lsubstFast ls) (B.lsubstFast ls) (g.lsubstFast ls)
    | .listRec C z c xs =>
        .listRec (C.lsubstFast ls) (z.lsubstFast ls) (c.lsubstFast ls) (xs.lsubstFast ls)
    | .loop r => .loop r
    | .s1Rec C b l x =>
        .s1Rec (C.lsubstFast ls) (b.lsubstFast ls) (l.lsubstFast ls) (x.lsubstFast ls)
    | .suspRec C nT sT mt x =>
        .suspRec (C.lsubstFast ls) (nT.lsubstFast ls) (sT.lsubstFast ls) (mt.lsubstFast ls)
          (x.lsubstFast ls)
    | .squash x y r =>
        .squash (x.lsubstFast ls) (y.lsubstFast ls) r
    | .truncRec C f sq x =>
        .truncRec (C.lsubstFast ls) (f.lsubstFast ls) (sq.lsubstFast ls) (x.lsubstFast ls)
    | .idIn φ p =>
        .idIn φ (p.lsubstFast ls)
    | .idRec A a0 C dT e =>
        .idRec (A.lsubstFast ls) (a0.lsubstFast ls) (C.lsubstFast ls) (dT.lsubstFast ls)
          (e.lsubstFast ls)
    | .cId a a0 a1 =>
        .cId (a.lsubstFast ls) (a0.lsubstFast ls) (a1.lsubstFast ls)
    | .quotTrunc x y p q r s =>
        .quotTrunc (x.lsubstFast ls) (y.lsubstFast ls) (p.lsubstFast ls) (q.lsubstFast ls) r s
    | .quotRec C f eq tr x =>
        .quotRec (C.lsubstFast ls) (f.lsubstFast ls) (eq.lsubstFast ls) (tr.lsubstFast ls)
          (x.lsubstFast ls)
    | .cQuot a r =>
        .cQuot (a.lsubstFast ls) (r.lsubstFast ls)
    | .pushoutRec M fl fr fg x =>
        .pushoutRec (M.lsubstFast ls) (fl.lsubstFast ls) (fr.lsubstFast ls) (fg.lsubstFast ls)
          (x.lsubstFast ls)
    | .cPushout a b c f g =>
        .cPushout (a.lsubstFast ls) (b.lsubstFast ls) (c.lsubstFast ls) (f.lsubstFast ls)
          (g.lsubstFast ls)
end

theorem lvlGetD_eq : (ls : List Lvl) → (i : Nat) → lvlGetD ls i = ls.getD i .zero
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ls, i + 1 => lvlGetD_eq ls i

theorem Lvl.lsubstFast_eq (ls : List Lvl) : (l : Lvl) → l.lsubstFast ls = l.subst ls
  | .zero => rfl
  | .succ l => by
      show Lvl.succ (l.lsubstFast ls) = _
      rw [Lvl.lsubstFast_eq ls l]; rfl
  | .lmax a b => by
      show Lvl.lmax (a.lsubstFast ls) (b.lsubstFast ls) = _
      rw [Lvl.lsubstFast_eq ls a, Lvl.lsubstFast_eq ls b]; rfl
  | .lvar i => lvlGetD_eq ls i

theorem Lvl.listLsubstFast_eq (ls : List Lvl) :
    (us : List Lvl) → Lvl.listLsubstFast ls us = us.map (Lvl.lmap fun i => ls.getD i .zero)
  | [] => rfl
  | l :: rest => by
      show l.lsubstFast ls :: Lvl.listLsubstFast ls rest = _
      rw [Lvl.lsubstFast_eq ls l, Lvl.listLsubstFast_eq ls rest]; rfl

theorem TyLeaf.lsubstFast_eq {d n : Nat} (ls : List Lvl) (k : TyLeaf) :
    (Ty.leaf (d := d) (n := n) (k.lsubstFast ls)) = (Ty.leaf k).lsubst ls := by
  cases k <;> simp [TyLeaf.lsubstFast, Ty.lsubst, Ty.lmap, Lvl.lsubstFast_eq, Lvl.subst]

theorem TmLeaf.lsubstFast_eq {d n : Nat} (ls : List Lvl) (k : TmLeaf) :
    (Tm.leaf (d := d) (n := n) (k.lsubstFast ls)) = (Tm.leaf k).lsubst ls := by
  cases k <;> simp [TmLeaf.lsubstFast, Tm.lsubst, Tm.lmap, Lvl.lsubstFast_eq, Lvl.subst]

/-- `Ty.lsubstFast` is `Ty.lsubst`. -/
theorem Ty.lsubstFast_eq {d n : Nat} (ls : List Lvl) (A : Ty d n) :
    A.lsubstFast ls = A.lsubst ls := by
  induction A using Ty.rec (motive_2 := fun _ _ t => t.lsubstFast ls = t.lsubst ls)
  all_goals first
    | exact TyLeaf.lsubstFast_eq ls _
    | exact TmLeaf.lsubstFast_eq ls _
    | (simp [Tm.lsubstFast, Tm.lsubst, Tm.lmap, Lvl.listLsubstFast_eq]; done)
    | (cases ‹TyUnOp› <;> simp_all [Ty.lsubstFast, Ty.lsubst, Ty.lmap]; done)
    | (cases ‹BinderKind› <;>
        simp_all [Ty.lsubstFast, Tm.lsubstFast, Ty.lsubst, Ty.lmap, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmUnOp› <;> simp_all [Tm.lsubstFast, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmBinOp› <;> simp_all [Tm.lsubstFast, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmDim1Op› <;> simp_all [Tm.lsubstFast, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmTriDim1Op› <;> simp_all [Tm.lsubstFast, Tm.lsubst, Tm.lmap]; done)
    | (simp_all [Ty.lsubstFast, Tm.lsubstFast, Ty.lsubst, Tm.lsubst, Ty.lmap, Tm.lmap]; done)

/-- `Tm.lsubstFast` is `Tm.lsubst`. -/
theorem Tm.lsubstFast_eq {d n : Nat} (ls : List Lvl) (t : Tm d n) :
    t.lsubstFast ls = t.lsubst ls := by
  induction t using Tm.rec (motive_1 := fun _ _ A => A.lsubstFast ls = A.lsubst ls)
  all_goals first
    | exact TyLeaf.lsubstFast_eq ls _
    | exact TmLeaf.lsubstFast_eq ls _
    | (simp [Tm.lsubstFast, Tm.lsubst, Tm.lmap, Lvl.listLsubstFast_eq]; done)
    | (cases ‹TyUnOp› <;> simp_all [Ty.lsubstFast, Ty.lsubst, Ty.lmap]; done)
    | (cases ‹BinderKind› <;>
        simp_all [Ty.lsubstFast, Tm.lsubstFast, Ty.lsubst, Ty.lmap, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmUnOp› <;> simp_all [Tm.lsubstFast, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmBinOp› <;> simp_all [Tm.lsubstFast, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmDim1Op› <;> simp_all [Tm.lsubstFast, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmTriDim1Op› <;> simp_all [Tm.lsubstFast, Tm.lsubst, Tm.lmap]; done)
    | (simp_all [Ty.lsubstFast, Tm.lsubstFast, Ty.lsubst, Tm.lsubst, Ty.lmap, Tm.lmap]; done)

end Feijoa.Syntax
