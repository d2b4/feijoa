import Feijoa.Syntax.FastSubst
import Feijoa.Syntax.Size

/-!
# Size measure on core terms (`Feijoa.Cost.Measure`, issue #100)

`Ty.size` and `Tm.size` count the `Ty` and `Tm` nodes of a core term. A variable is one node
whatever its index, and dimensions and cofibrations count nothing. Lean's derived `sizeOf` cannot
be used: it counts a variable's index, which a shift changes.

`Cof.size` counts a cofibration's nodes, and `Ty.cofSize` and `Tm.cofSize` add up the sizes of the
cofibrations a type or term contains (issue #124); the shift's step count is `size + cofSize`.

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it, so the
measure and the proofs about it never reach `Feijoa` or the `feijoa` binary.
-/

namespace Feijoa.Syntax

/-- The number of `Cof` nodes in a cofibration. -/
def Cof.size {d : Nat} : Cof d → Nat
  | .ceq _ _ => 1
  | .cor a b => a.size + b.size + 1
  | .cand a b => a.size + b.size + 1
  | .call a => a.size + 1

mutual
  /-- The number of `Cof` nodes in a type's cofibrations. -/
  def Ty.cofSize {d n : Nat} : Ty d n → Nat
    | .leaf _ => 0
    | .unOp _ A => A.cofSize
    | .sum A B => A.cofSize + B.cofSize
    | .binder _ A B => A.cofSize + B.cofSize
    | .pathP A a0 a1 => A.cofSize + a0.cofSize + a1.cofSize
    | .el a => a.cofSize
    | .glue φ T e B => φ.size + T.cofSize + e.cofSize + B.cofSize
    | .id A a0 a1 => A.cofSize + a0.cofSize + a1.cofSize
    | .quot A R => A.cofSize + R.cofSize
    | .pushout A B C f g => A.cofSize + B.cofSize + C.cofSize + f.cofSize + g.cofSize

  /-- The number of `Cof` nodes in a term's cofibrations. -/
  def Tm.cofSize {d n : Nat} : Tm d n → Nat
    | .var _ => 0
    | .const _ _ => 0
    | .leaf _ => 0
    | .unOp _ t => t.cofSize
    | .binOp _ a b => a.cofSize + b.cofSize
    | .cBinder _ a b => a.cofSize + b.cofSize
    | .dim1 _ t _ => t.cofSize
    | .triDim1 _ a b c _ => a.cofSize + b.cofSize + c.cofSize
    | .coeHit A _ _ b => A.cofSize + b.cofSize
    | .emptyRec C t => C.cofSize + t.cofSize
    | .boolRec C t u0 u1 => C.cofSize + t.cofSize + u0.cofSize + u1.cofSize
    | .natRec C z s t => C.cofSize + z.cofSize + s.cofSize + t.cofSize
    | .sumRec C u v t => C.cofSize + u.cofSize + v.cofSize + t.cofSize
    | .lam A t => A.cofSize + t.cofSize
    | .plam t => t.cofSize
    | .split φ t ψ u => φ.size + ψ.size + t.cofSize + u.cofSize
    | .com A _ _ φ t b => φ.size + A.cofSize + t.cofSize + b.cofSize
    | .fhcom A _ _ φ t b => φ.size + A.cofSize + t.cofSize + b.cofSize
    | .ann t A => t.cofSize + A.cofSize
    | .cPathP a a0 a1 => a.cofSize + a0.cofSize + a1.cofSize
    | .cGlue φ t e b => φ.size + t.cofSize + e.cofSize + b.cofSize
    | .glueTm φ T e B t a => φ.size + T.cofSize + e.cofSize + B.cofSize + t.cofSize + a.cofSize
    | .unglue φ e B g => φ.size + e.cofSize + B.cofSize + g.cofSize
    | .listRec C z c xs => C.cofSize + z.cofSize + c.cofSize + xs.cofSize
    | .loop _ => 0
    | .s1Rec C b l x => C.cofSize + b.cofSize + l.cofSize + x.cofSize
    | .squash x y _ => x.cofSize + y.cofSize
    | .truncRec C f sq x => C.cofSize + f.cofSize + sq.cofSize + x.cofSize
    | .idIn φ p => φ.size + p.cofSize
    | .idRec A a0 C dT e => A.cofSize + a0.cofSize + C.cofSize + dT.cofSize + e.cofSize
    | .cId a a0 a1 => a.cofSize + a0.cofSize + a1.cofSize
    | .quotTrunc x y p q _ _ => x.cofSize + y.cofSize + p.cofSize + q.cofSize
    | .quotRec C f eq tr x => C.cofSize + f.cofSize + eq.cofSize + tr.cofSize + x.cofSize
    | .cQuot a r => a.cofSize + r.cofSize
    | .pushoutRec M fl fr fg x => M.cofSize + fl.cofSize + fr.cofSize + fg.cofSize + x.cofSize
    | .cPushout a b c f g => a.cofSize + b.cofSize + c.cofSize + f.cofSize + g.cofSize
end

end Feijoa.Syntax
