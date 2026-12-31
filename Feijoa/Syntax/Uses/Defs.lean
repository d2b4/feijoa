module

public import Feijoa.Syntax.Subst

@[expose] public section

/-!
# The variables that a term reads

`t.used l k` has one bit for each of the variables `l`, …, `l + k - 1`: bit `i` is set if the variable
`l + i` occurs in `t`. The evaluator that keeps arguments in a table (ADR-36) asks which of them a term
still needs. `Feijoa/Syntax/Uses.lean` has the proofs.
-/

namespace Feijoa.Syntax

mutual
  /-- The variables from `l` to `l + k - 1` that occur in a type, one bit for each. -/
  def Ty.used {d n : Nat} (l k : Nat) : Ty d n → Nat
    | .leaf _ => 0
    | .unOp _ A => A.used l k
    | .sum A B => A.used l k ||| B.used l k
    | .binder _ A B => A.used l k ||| B.used (l + 1) k
    | .pathP A a b => A.used l k ||| a.used l k ||| b.used l k
    | .el a => a.used l k
    | .glue _ T e B => T.used l k ||| e.used l k ||| B.used l k
    | .id A a b => A.used l k ||| a.used l k ||| b.used l k
    | .quot A R => A.used l k ||| R.used (l + 2) k
    | .pushout A B C f g => A.used l k ||| B.used l k ||| C.used l k ||| f.used l k ||| g.used l k

  /-- The variables from `l` to `l + k - 1` that occur in a term, one bit for each. -/
  def Tm.used {d n : Nat} (l k : Nat) : Tm d n → Nat
    | .var x => if l ≤ x.val ∧ x.val < l + k then 1 <<< (x.val - l) else 0
    | .const _ _ => 0
    | .leaf _ => 0
    | .unOp _ t => t.used l k
    | .binOp _ a b => a.used l k ||| b.used l k
    | .cBinder _ a b => a.used l k ||| b.used (l + 1) k
    | .dim1 _ t _ => t.used l k
    | .triDim1 _ a b c _ => a.used l k ||| b.used l k ||| c.used l k
    | .coeHit A _ _ b => A.used l k ||| b.used l k
    | .emptyRec C t => C.used (l + 1) k ||| t.used l k
    | .boolRec C t a b => C.used (l + 1) k ||| t.used l k ||| a.used l k ||| b.used l k
    | .natRec C z s t => C.used (l + 1) k ||| z.used l k ||| s.used (l + 2) k ||| t.used l k
    | .sumRec C a b t => C.used (l + 1) k ||| a.used (l + 1) k ||| b.used (l + 1) k ||| t.used l k
    | .lam A t => A.used l k ||| t.used (l + 1) k
    | .plam t => t.used l k
    | .split _ t _ u => t.used l k ||| u.used l k
    | .com A _ _ _ t b => A.used l k ||| t.used l k ||| b.used l k
    | .fhcom A _ _ _ t b => A.used l k ||| t.used l k ||| b.used l k
    | .ann t A => t.used l k ||| A.used l k
    | .cPathP a b c => a.used l k ||| b.used l k ||| c.used l k
    | .cGlue _ t e b => t.used l k ||| e.used l k ||| b.used l k
    | .glueTm _ T e B t a => T.used l k ||| e.used l k ||| B.used l k ||| t.used l k ||| a.used l k
    | .unglue _ e B g => e.used l k ||| B.used l k ||| g.used l k
    | .listRec C z c t => C.used (l + 1) k ||| z.used l k ||| c.used (l + 3) k ||| t.used l k
    | .loop _ => 0
    | .s1Rec C b f t => C.used (l + 1) k ||| b.used l k ||| f.used l k ||| t.used l k
    | .squash a b _ => a.used l k ||| b.used l k
    | .truncRec C f a t => C.used (l + 1) k ||| f.used (l + 1) k ||| a.used l k ||| t.used l k
    | .idIn _ p => p.used l k
    | .idRec A a C b e => A.used l k ||| a.used l k ||| C.used (l + 2) k ||| b.used l k ||| e.used l k
    | .cId a b c => a.used l k ||| b.used l k ||| c.used l k
    | .quotTrunc a b p q _ _ => a.used l k ||| b.used l k ||| p.used l k ||| q.used l k
    | .quotRec C f a b t => C.used (l + 1) k ||| f.used (l + 1) k ||| a.used l k ||| b.used l k ||| t.used l k
    | .cQuot a r => a.used l k ||| r.used (l + 2) k
    | .pushoutRec C f g e t => C.used (l + 1) k ||| f.used (l + 1) k ||| g.used (l + 1) k ||| e.used (l + 1) k ||| t.used l k
    | .cPushout a b c f g => a.used l k ||| b.used l k ||| c.used l k ||| f.used l k ||| g.used l k
end

end Feijoa.Syntax
