import Feijoa.Syntax.FastSubst

/-!
# Size measure on core terms (`Feijoa.Cost.Measure`, issue #100)

`Ty.size` and `Tm.size` count the `Ty` and `Tm` nodes of a core term. A variable is one node
whatever its index, and dimensions and cofibrations count nothing. Lean's derived `sizeOf` cannot
be used: it counts a variable's index, which a shift changes.

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it, so the
measure and the proofs about it never reach `Feijoa` or the `feijoa` binary.
-/

namespace Feijoa.Syntax

mutual
  /-- The number of `Ty` and `Tm` nodes in a type. -/
  def Ty.size {d n : Nat} : Ty d n → Nat
    | .leaf _ => 1
    | .unOp _ A => A.size + 1
    | .sum A B => A.size + B.size + 1
    | .binder _ A B => A.size + B.size + 1
    | .pathP A a0 a1 => A.size + a0.size + a1.size + 1
    | .el a => a.size + 1
    | .glue _ T e B => T.size + e.size + B.size + 1
    | .id A a0 a1 => A.size + a0.size + a1.size + 1
    | .quot A R => A.size + R.size + 1
    | .pushout A B C f g => A.size + B.size + C.size + f.size + g.size + 1

  /-- The number of `Ty` and `Tm` nodes in a term. -/
  def Tm.size {d n : Nat} : Tm d n → Nat
    | .var _ => 1
    | .const _ _ => 1
    | .leaf _ => 1
    | .unOp _ t => t.size + 1
    | .binOp _ a b => a.size + b.size + 1
    | .cBinder _ a b => a.size + b.size + 1
    | .dim1 _ t _ => t.size + 1
    | .triDim1 _ a b c _ => a.size + b.size + c.size + 1
    | .coeHit A _ _ b => A.size + b.size + 1
    | .emptyRec C t => C.size + t.size + 1
    | .boolRec C t u0 u1 => C.size + t.size + u0.size + u1.size + 1
    | .natRec C z s t => C.size + z.size + s.size + t.size + 1
    | .sumRec C u v t => C.size + u.size + v.size + t.size + 1
    | .lam A t => A.size + t.size + 1
    | .plam t => t.size + 1
    | .split _ t _ u => t.size + u.size + 1
    | .com A _ _ _ t b => A.size + t.size + b.size + 1
    | .fhcom A _ _ _ t b => A.size + t.size + b.size + 1
    | .ann t A => t.size + A.size + 1
    | .cPathP a a0 a1 => a.size + a0.size + a1.size + 1
    | .cGlue _ t e b => t.size + e.size + b.size + 1
    | .glueTm _ T e B t a => T.size + e.size + B.size + t.size + a.size + 1
    | .unglue _ e B g => e.size + B.size + g.size + 1
    | .listRec C z c xs => C.size + z.size + c.size + xs.size + 1
    | .loop _ => 1
    | .s1Rec C b l x => C.size + b.size + l.size + x.size + 1
    | .suspRec C nT sT m x => C.size + nT.size + sT.size + m.size + x.size + 1
    | .squash x y _ => x.size + y.size + 1
    | .truncRec C f sq x => C.size + f.size + sq.size + x.size + 1
    | .idIn _ p => p.size + 1
    | .idRec A a0 C dT e => A.size + a0.size + C.size + dT.size + e.size + 1
    | .cId a a0 a1 => a.size + a0.size + a1.size + 1
    | .quotTrunc x y p q _ _ => x.size + y.size + p.size + q.size + 1
    | .quotRec C f eq tr x => C.size + f.size + eq.size + tr.size + x.size + 1
    | .cQuot a r => a.size + r.size + 1
    | .pushoutRec M fl fr fg x => M.size + fl.size + fr.size + fg.size + x.size + 1
    | .cPushout a b c f g => a.size + b.size + c.size + f.size + g.size + 1
end

end Feijoa.Syntax
