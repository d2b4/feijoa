module

public import Feijoa.Syntax.Subst

@[expose] public section

/-!
# The size of a type or term

`Ty.size` and `Tm.size` count the `Ty` and `Tm` nodes of a core term. A variable is one node
whatever its index, and dimensions and cofibrations count nothing. Lean's derived `sizeOf` cannot
be used: it counts a variable's index, which a shift changes.

`size_dsubst` and `size_tren`: a dimension substitution and a variable renaming preserve the size.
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

mutual
  theorem Ty.size_dsubst {k d n : Nat} : ∀ (σ : DSub k d) (A : Ty d n), (A.dsubst σ).size = A.size
    | _, .leaf _ => rfl
    | _, .unOp _ _ => by simp only [Ty.dsubst, Ty.size, Ty.size_dsubst]
    | _, .sum _ _ => by simp only [Ty.dsubst, Ty.size, Ty.size_dsubst]
    | _, .binder _ _ _ => by simp only [Ty.dsubst, Ty.size, Ty.size_dsubst]
    | _, .pathP _ _ _ => by simp only [Ty.dsubst, Ty.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .el _ => by simp only [Ty.dsubst, Ty.size, Tm.size_dsubst]
    | _, .glue _ _ _ _ => by simp only [Ty.dsubst, Ty.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .id _ _ _ => by simp only [Ty.dsubst, Ty.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .quot _ _ => by simp only [Ty.dsubst, Ty.size, Ty.size_dsubst]
    | _, .pushout _ _ _ _ _ => by simp only [Ty.dsubst, Ty.size, Ty.size_dsubst, Tm.size_dsubst]

  theorem Tm.size_dsubst {k d n : Nat} : ∀ (σ : DSub k d) (t : Tm d n), (t.dsubst σ).size = t.size
    | _, .var _ => rfl
    | _, .const _ _ => rfl
    | _, .leaf _ => rfl
    | _, .unOp _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .binOp _ _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .cBinder _ _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .dim1 _ _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .triDim1 _ _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .coeHit _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .emptyRec _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .boolRec _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .natRec _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .sumRec _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .lam _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .plam _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .split _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .com _ _ _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .fhcom _ _ _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .ann _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .cPathP _ _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .cGlue _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .glueTm _ _ _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .unglue _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .listRec _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .loop _ => rfl
    | _, .s1Rec _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .squash _ _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .truncRec _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .idIn _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .idRec _ _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .cId _ _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .quotTrunc _ _ _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .quotRec _ _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .cQuot _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
    | _, .pushoutRec _ _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
    | _, .cPushout _ _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Tm.size_dsubst]
end

mutual
  theorem Ty.size_tren {d m n : Nat} : ∀ (ρ : TRen m n) (A : Ty d n), (A.tren ρ).size = A.size
    | _, .leaf _ => rfl
    | _, .unOp _ _ => by simp only [Ty.tren, Ty.size, Ty.size_tren]
    | _, .sum _ _ => by simp only [Ty.tren, Ty.size, Ty.size_tren]
    | _, .binder _ _ _ => by simp only [Ty.tren, Ty.size, Ty.size_tren]
    | _, .pathP _ _ _ => by simp only [Ty.tren, Ty.size, Ty.size_tren, Tm.size_tren]
    | _, .el _ => by simp only [Ty.tren, Ty.size, Tm.size_tren]
    | _, .glue _ _ _ _ => by simp only [Ty.tren, Ty.size, Ty.size_tren, Tm.size_tren]
    | _, .id _ _ _ => by simp only [Ty.tren, Ty.size, Ty.size_tren, Tm.size_tren]
    | _, .quot _ _ => by simp only [Ty.tren, Ty.size, Ty.size_tren]
    | _, .pushout _ _ _ _ _ => by simp only [Ty.tren, Ty.size, Ty.size_tren, Tm.size_tren]

  theorem Tm.size_tren {d m n : Nat} : ∀ (ρ : TRen m n) (t : Tm d n), (t.tren ρ).size = t.size
    | _, .var _ => rfl
    | _, .const _ _ => rfl
    | _, .leaf _ => rfl
    | _, .unOp _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .binOp _ _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .cBinder _ _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .dim1 _ _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .triDim1 _ _ _ _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .coeHit _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .emptyRec _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .boolRec _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .natRec _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .sumRec _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .lam _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .plam _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .split _ _ _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .com _ _ _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .fhcom _ _ _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .ann _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .cPathP _ _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .cGlue _ _ _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .glueTm _ _ _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .unglue _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .listRec _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .loop _ => rfl
    | _, .s1Rec _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .squash _ _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .truncRec _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .idIn _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .idRec _ _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .cId _ _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .quotTrunc _ _ _ _ _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .quotRec _ _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .cQuot _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
    | _, .pushoutRec _ _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
    | _, .cPushout _ _ _ _ _ => by simp only [Tm.tren, Tm.size, Tm.size_tren]
end

theorem Tm.one_le_size {d n : Nat} (t : Tm d n) : 1 ≤ t.size := by
  cases t <;> simp only [Tm.size] <;> omega

end Feijoa.Syntax
