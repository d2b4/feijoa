import Feijoa.Cost.Measure

/-!
# Size facts about substitution and shifting (`Feijoa.Cost.Size`, issue #100)

These are proved about the production functions themselves, not about a cost model beside them:
- `size_dsubst`, `size_tren`: a dimension substitution and a variable renaming preserve the node
  count of any type or term;
- `Ty.shiftDT_size_eq`, `Tm.shiftDT_size_eq`: so does the fused `FastSubst` shift, for every cut
  and offset, through `shiftDT_eq`.
-/

namespace Feijoa.Syntax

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
    | _, .suspRec _ _ _ _ _ => by simp only [Tm.dsubst, Tm.size, Ty.size_dsubst, Tm.size_dsubst]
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
    | _, .suspRec _ _ _ _ _ => by simp only [Tm.tren, Tm.size, Ty.size_tren, Tm.size_tren]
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

theorem Ty.shiftDT_size_eq {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') (A : Ty d n) :
    (A.shiftDT dcut ddelta hd tcut tdelta hn).size = A.size := by
  rw [Ty.shiftDT_eq, Ty.size_tren, Ty.size_dsubst]

theorem Tm.shiftDT_size_eq {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
    (tcut tdelta : Nat) (hn : n + tdelta ≤ n') (t : Tm d n) :
    (t.shiftDT dcut ddelta hd tcut tdelta hn).size = t.size := by
  rw [Tm.shiftDT_eq, Tm.size_tren, Tm.size_dsubst]

end Feijoa.Syntax
