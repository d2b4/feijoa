module

public import Feijoa.Syntax.Term

@[expose] public section

/-!
# Whether a term is small, found in a fixed number of steps (`Feijoa.Syntax.Room`)

A term that was computed can share its parts, and then it is exponentially larger written out than in memory. So a
function that runs beside a step of an evaluation must not read a computed term to its end (ADR-41).

`t.room r` counts the nodes of `t`, with those of its cofibrations and levels, and stops at `r`. It returns how many
of the `r` are left, so `0` says that `t` is too large. `Feijoa.Cost.Room` proves that `t` has at most `r` nodes if
some are left, and that finding this out takes at most `6 * r + 1` steps, however large `t` is.
-/

namespace Feijoa.Syntax

def Lvl.room : Lvl → Nat → Nat
  | .zero, r | .lvar _, r => r - 1
  | .succ l, r => match r with | 0 => 0 | r + 1 => l.room r
  | .lmax a b, r => match r with | 0 => 0 | r + 1 => b.room (a.room r)

def Lvl.listRoom : List Lvl → Nat → Nat
  | [], r => r
  | l :: ls, r => match r with | 0 => 0 | r + 1 => listRoom ls (l.room r)

def Cof.room {d : Nat} : Cof d → Nat → Nat
  | .ceq _ _, r => r - 1
  | .cor a b, r | .cand a b, r => match r with | 0 => 0 | r + 1 => b.room (a.room r)
  | .call a, r => match r with | 0 => 0 | r + 1 => a.room r

def TyLeaf.room : TyLeaf → Nat → Nat
  | .u l, r => l.room r
  | _, r => r

def TmLeaf.room : TmLeaf → Nat → Nat
  | .cEmpty l, r | .cUnit l, r | .cBool l, r | .cNat l, r | .cS1 l, r => l.room r
  | .cU l j, r => j.room (l.room r)
  | _, r => r

mutual
  /-- What is left of `r` after counting the nodes of the type. -/
  def Ty.room {d n : Nat} : Ty d n → Nat → Nat
    | .leaf k, r => match r with | 0 => 0 | r + 1 => k.room r
    | .unOp _ A, r => match r with | 0 => 0 | r + 1 => A.room r
    | .sum A B, r => match r with | 0 => 0 | r + 1 => B.room (A.room r)
    | .binder _ A B, r => match r with | 0 => 0 | r + 1 => B.room (A.room r)
    | .pathP A a0 a1, r => match r with | 0 => 0 | r + 1 => a1.room (a0.room (A.room r))
    | .el a, r => match r with | 0 => 0 | r + 1 => a.room r
    | .glue φ T e B, r => match r with | 0 => 0 | r + 1 => B.room (e.room (T.room (φ.room r)))
    | .id A a0 a1, r => match r with | 0 => 0 | r + 1 => a1.room (a0.room (A.room r))
    | .quot A R, r => match r with | 0 => 0 | r + 1 => R.room (A.room r)
    | .pushout A B C f g, r => match r with | 0 => 0 | r + 1 => g.room (f.room (C.room (B.room (A.room r))))

  /-- What is left of `r` after counting the nodes of the term. -/
  def Tm.room {d n : Nat} : Tm d n → Nat → Nat
    | .var _, r => r - 1
    | .const _ ls, r => match r with | 0 => 0 | r + 1 => Lvl.listRoom ls r
    | .leaf k, r => match r with | 0 => 0 | r + 1 => k.room r
    | .unOp _ t, r => match r with | 0 => 0 | r + 1 => t.room r
    | .binOp _ a b, r => match r with | 0 => 0 | r + 1 => b.room (a.room r)
    | .cBinder _ a b, r => match r with | 0 => 0 | r + 1 => b.room (a.room r)
    | .dim1 _ t _, r => match r with | 0 => 0 | r + 1 => t.room r
    | .triDim1 _ a b c _, r => match r with | 0 => 0 | r + 1 => c.room (b.room (a.room r))
    | .coeHit A _ _ b, r => match r with | 0 => 0 | r + 1 => b.room (A.room r)
    | .emptyRec C t, r => match r with | 0 => 0 | r + 1 => t.room (C.room r)
    | .boolRec C t u0 u1, r => match r with | 0 => 0 | r + 1 => u1.room (u0.room (t.room (C.room r)))
    | .natRec C z s t, r => match r with | 0 => 0 | r + 1 => t.room (s.room (z.room (C.room r)))
    | .sumRec C u v t, r => match r with | 0 => 0 | r + 1 => t.room (v.room (u.room (C.room r)))
    | .lam A t, r => match r with | 0 => 0 | r + 1 => t.room (A.room r)
    | .plam t, r => match r with | 0 => 0 | r + 1 => t.room r
    | .split φ t ψ u, r => match r with | 0 => 0 | r + 1 => u.room (t.room (ψ.room (φ.room r)))
    | .com A _ _ φ t b, r => match r with | 0 => 0 | r + 1 => b.room (t.room (A.room (φ.room r)))
    | .fhcom A _ _ φ t b, r => match r with | 0 => 0 | r + 1 => b.room (t.room (A.room (φ.room r)))
    | .ann t A, r => match r with | 0 => 0 | r + 1 => A.room (t.room r)
    | .cPathP a a0 a1, r => match r with | 0 => 0 | r + 1 => a1.room (a0.room (a.room r))
    | .cGlue φ t e b, r => match r with | 0 => 0 | r + 1 => b.room (e.room (t.room (φ.room r)))
    | .glueTm φ T e B t a, r => match r with | 0 => 0 | r + 1 => a.room (t.room (B.room (e.room (T.room (φ.room r)))))
    | .unglue φ e B g, r => match r with | 0 => 0 | r + 1 => g.room (B.room (e.room (φ.room r)))
    | .listRec C z c xs, r => match r with | 0 => 0 | r + 1 => xs.room (c.room (z.room (C.room r)))
    | .loop _, r => r - 1
    | .s1Rec C b l x, r => match r with | 0 => 0 | r + 1 => x.room (l.room (b.room (C.room r)))
    | .squash x y _, r => match r with | 0 => 0 | r + 1 => y.room (x.room r)
    | .truncRec C f sq x, r => match r with | 0 => 0 | r + 1 => x.room (sq.room (f.room (C.room r)))
    | .idIn φ p, r => match r with | 0 => 0 | r + 1 => p.room (φ.room r)
    | .idRec A a0 C dT e, r => match r with | 0 => 0 | r + 1 => e.room (dT.room (C.room (a0.room (A.room r))))
    | .cId a a0 a1, r => match r with | 0 => 0 | r + 1 => a1.room (a0.room (a.room r))
    | .quotTrunc x y p q _ _, r => match r with | 0 => 0 | r + 1 => q.room (p.room (y.room (x.room r)))
    | .quotRec C f eq tr x, r => match r with | 0 => 0 | r + 1 => x.room (tr.room (eq.room (f.room (C.room r))))
    | .cQuot a R, r => match r with | 0 => 0 | r + 1 => R.room (a.room r)
    | .pushoutRec M fl fr fg x, r => match r with | 0 => 0 | r + 1 => x.room (fg.room (fr.room (fl.room (M.room r))))
    | .cPushout a b c f g, r => match r with | 0 => 0 | r + 1 => g.room (f.room (c.room (b.room (a.room r))))
end

/-- The same for the type of the variable `x`. -/
def Ctx.room {d n : Nat} : Ctx d n → Nat → Nat → Nat
  | .nil, _, r => r
  | .snoc _ A, 0, r => A.room r
  | .snoc Γ _, x + 1, r => Γ.room x r

end Feijoa.Syntax
