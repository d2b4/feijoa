import Feijoa.Cost.Measure

/-!
# Size facts about substitution and shifting (`Feijoa.Cost.Size`, issue #100)

These are proved about the production functions themselves, not about a cost model beside them:
- `size_dsubst`, `size_tren`: a dimension substitution and a variable renaming preserve the node
  count of any type or term;
- `Ty.shiftDT_size_eq`, `Tm.shiftDT_size_eq`: so does the fused `FastSubst` shift, for every cut
  and offset, through `shiftDT_eq`;
- `size_tsubst_le`: a term substitution whose every image has at most `K ≥ 1` nodes yields at most
  `K` times the node count;
- `Ty.tsubstFast_size_le`, `Tm.tsubstFast_size_le`: so `FastSubst` substitution yields at most
  `FastTSub.sizeBound s` times the input's node count, through `tsubstFast_eq`. `sizeBound` is
  an upper bound, at least `1`, on the node count of every term `s` puts in place of a
  variable.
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

/-! ## Term substitution grows a term at most linearly -/

theorem Tm.one_le_size {d n : Nat} (t : Tm d n) : 1 ≤ t.size := by
  cases t <;> simp only [Tm.size] <;> omega

/-- Every term `γ` puts in place of a variable has at most `K` nodes. -/
def TSub.SizeLe {d m n : Nat} (γ : TSub d m n) (K : Nat) : Prop := ∀ x, (γ x).size ≤ K

theorem TSub.sizeLe_lift {d m n K : Nat} (hK : 1 ≤ K) {γ : TSub d m n} (hγ : TSub.SizeLe γ K) :
    TSub.SizeLe (TSub.lift γ) K := by
  intro x
  cases x using Fin.cases with
  | zero => simp only [TSub.lift, Fin.cases_zero, Tm.size]; exact hK
  | succ y => simp only [TSub.lift, Fin.cases_succ, Tm.size_tren]; exact hγ y

theorem TSub.sizeLe_lift2 {d m n K : Nat} (hK : 1 ≤ K) {γ : TSub d m n} (hγ : TSub.SizeLe γ K) :
    TSub.SizeLe (TSub.lift2 γ) K :=
  TSub.sizeLe_lift hK (TSub.sizeLe_lift hK hγ)

theorem TSub.sizeLe_lift3 {d m n K : Nat} (hK : 1 ≤ K) {γ : TSub d m n} (hγ : TSub.SizeLe γ K) :
    TSub.SizeLe (TSub.lift3 γ) K :=
  TSub.sizeLe_lift hK (TSub.sizeLe_lift2 hK hγ)

theorem TSub.sizeLe_dshift {d m n K : Nat} {γ : TSub d m n} (hγ : TSub.SizeLe γ K) :
    TSub.SizeLe (TSub.dshift γ) K := by
  intro x
  simp only [TSub.dshift, TSub.dsubst, Tm.size_dsubst]
  exact hγ x

mutual
  theorem Ty.size_tsubst_le {d m n K : Nat} (hK : 1 ≤ K) :
      ∀ (γ : TSub d m n), TSub.SizeLe γ K → ∀ (A : Ty d n), (A.tsubst γ).size ≤ A.size * K
    | _, _, .leaf _ => by simp only [Ty.tsubst, Ty.size, Nat.one_mul]; exact hK
    | γ, hγ, .unOp _ A => by
        have h0 := Ty.size_tsubst_le hK γ hγ A
        simp only [Ty.tsubst, Ty.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .sum A B => by
        have h0 := Ty.size_tsubst_le hK γ hγ A
        have h1 := Ty.size_tsubst_le hK γ hγ B
        simp only [Ty.tsubst, Ty.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .binder _ A B => by
        have h0 := Ty.size_tsubst_le hK γ hγ A
        have h1 := Ty.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) B
        simp only [Ty.tsubst, Ty.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .pathP A a0 a1 => by
        have h0 := Ty.size_tsubst_le hK (TSub.dshift γ) (TSub.sizeLe_dshift hγ) A
        have h1 := Tm.size_tsubst_le hK γ hγ a0
        have h2 := Tm.size_tsubst_le hK γ hγ a1
        simp only [Ty.tsubst, Ty.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .el a => by
        have h0 := Tm.size_tsubst_le hK γ hγ a
        simp only [Ty.tsubst, Ty.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .glue _ T e B => by
        have h0 := Ty.size_tsubst_le hK γ hγ T
        have h1 := Tm.size_tsubst_le hK γ hγ e
        have h2 := Ty.size_tsubst_le hK γ hγ B
        simp only [Ty.tsubst, Ty.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .id A a0 a1 => by
        have h0 := Ty.size_tsubst_le hK γ hγ A
        have h1 := Tm.size_tsubst_le hK γ hγ a0
        have h2 := Tm.size_tsubst_le hK γ hγ a1
        simp only [Ty.tsubst, Ty.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .quot A R => by
        have h0 := Ty.size_tsubst_le hK γ hγ A
        have h1 := Ty.size_tsubst_le hK (TSub.lift2 γ) (TSub.sizeLe_lift2 hK hγ) R
        simp only [Ty.tsubst, Ty.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .pushout A B C f g => by
        have h0 := Ty.size_tsubst_le hK γ hγ A
        have h1 := Ty.size_tsubst_le hK γ hγ B
        have h2 := Ty.size_tsubst_le hK γ hγ C
        have h3 := Tm.size_tsubst_le hK γ hγ f
        have h4 := Tm.size_tsubst_le hK γ hγ g
        simp only [Ty.tsubst, Ty.size, Nat.add_mul, Nat.one_mul]
        omega

  theorem Tm.size_tsubst_le {d m n K : Nat} (hK : 1 ≤ K) :
      ∀ (γ : TSub d m n), TSub.SizeLe γ K → ∀ (t : Tm d n), (t.tsubst γ).size ≤ t.size * K
    | _, hγ, .var x => by simp only [Tm.tsubst, Tm.size, Nat.one_mul]; exact hγ x
    | _, _, .const _ _ => by simp only [Tm.tsubst, Tm.size, Nat.one_mul]; exact hK
    | _, _, .leaf _ => by simp only [Tm.tsubst, Tm.size, Nat.one_mul]; exact hK
    | γ, hγ, .unOp _ t => by
        have h0 := Tm.size_tsubst_le hK γ hγ t
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .binOp _ a b => by
        have h0 := Tm.size_tsubst_le hK γ hγ a
        have h1 := Tm.size_tsubst_le hK γ hγ b
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .cBinder _ a b => by
        have h0 := Tm.size_tsubst_le hK γ hγ a
        have h1 := Tm.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) b
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .dim1 _ t _ => by
        have h0 := Tm.size_tsubst_le hK γ hγ t
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .triDim1 _ a b c _ => by
        have h0 := Tm.size_tsubst_le hK γ hγ a
        have h1 := Tm.size_tsubst_le hK γ hγ b
        have h2 := Tm.size_tsubst_le hK γ hγ c
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .coeHit A _ _ b => by
        have h0 := Ty.size_tsubst_le hK (TSub.dshift γ) (TSub.sizeLe_dshift hγ) A
        have h1 := Tm.size_tsubst_le hK γ hγ b
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .emptyRec C t => by
        have h0 := Ty.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) C
        have h1 := Tm.size_tsubst_le hK γ hγ t
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .boolRec C t u0 u1 => by
        have h0 := Ty.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) C
        have h1 := Tm.size_tsubst_le hK γ hγ t
        have h2 := Tm.size_tsubst_le hK γ hγ u0
        have h3 := Tm.size_tsubst_le hK γ hγ u1
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .natRec C z s t => by
        have h0 := Ty.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) C
        have h1 := Tm.size_tsubst_le hK γ hγ z
        have h2 := Tm.size_tsubst_le hK (TSub.lift2 γ) (TSub.sizeLe_lift2 hK hγ) s
        have h3 := Tm.size_tsubst_le hK γ hγ t
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .sumRec C u v t => by
        have h0 := Ty.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) C
        have h1 := Tm.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) u
        have h2 := Tm.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) v
        have h3 := Tm.size_tsubst_le hK γ hγ t
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .lam A t => by
        have h0 := Ty.size_tsubst_le hK γ hγ A
        have h1 := Tm.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) t
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .plam t => by
        have h0 := Tm.size_tsubst_le hK (TSub.dshift γ) (TSub.sizeLe_dshift hγ) t
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .split _ t _ u => by
        have h0 := Tm.size_tsubst_le hK γ hγ t
        have h1 := Tm.size_tsubst_le hK γ hγ u
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .com A _ _ _ t b => by
        have h0 := Ty.size_tsubst_le hK (TSub.dshift γ) (TSub.sizeLe_dshift hγ) A
        have h1 := Tm.size_tsubst_le hK (TSub.dshift γ) (TSub.sizeLe_dshift hγ) t
        have h2 := Tm.size_tsubst_le hK γ hγ b
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .fhcom A _ _ _ t b => by
        have h0 := Ty.size_tsubst_le hK γ hγ A
        have h1 := Tm.size_tsubst_le hK (TSub.dshift γ) (TSub.sizeLe_dshift hγ) t
        have h2 := Tm.size_tsubst_le hK γ hγ b
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .ann t A => by
        have h0 := Tm.size_tsubst_le hK γ hγ t
        have h1 := Ty.size_tsubst_le hK γ hγ A
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .cPathP a a0 a1 => by
        have h0 := Tm.size_tsubst_le hK (TSub.dshift γ) (TSub.sizeLe_dshift hγ) a
        have h1 := Tm.size_tsubst_le hK γ hγ a0
        have h2 := Tm.size_tsubst_le hK γ hγ a1
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .cGlue _ t e b => by
        have h0 := Tm.size_tsubst_le hK γ hγ t
        have h1 := Tm.size_tsubst_le hK γ hγ e
        have h2 := Tm.size_tsubst_le hK γ hγ b
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .glueTm _ T e B t a => by
        have h0 := Ty.size_tsubst_le hK γ hγ T
        have h1 := Tm.size_tsubst_le hK γ hγ e
        have h2 := Ty.size_tsubst_le hK γ hγ B
        have h3 := Tm.size_tsubst_le hK γ hγ t
        have h4 := Tm.size_tsubst_le hK γ hγ a
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .unglue _ e B g => by
        have h0 := Tm.size_tsubst_le hK γ hγ e
        have h1 := Ty.size_tsubst_le hK γ hγ B
        have h2 := Tm.size_tsubst_le hK γ hγ g
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .listRec C z c xs => by
        have h0 := Ty.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) C
        have h1 := Tm.size_tsubst_le hK γ hγ z
        have h2 := Tm.size_tsubst_le hK (TSub.lift3 γ) (TSub.sizeLe_lift3 hK hγ) c
        have h3 := Tm.size_tsubst_le hK γ hγ xs
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | _, _, .loop _ => by simp only [Tm.tsubst, Tm.size, Nat.one_mul]; exact hK
    | γ, hγ, .s1Rec C b l x => by
        have h0 := Ty.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) C
        have h1 := Tm.size_tsubst_le hK γ hγ b
        have h2 := Tm.size_tsubst_le hK (TSub.dshift γ) (TSub.sizeLe_dshift hγ) l
        have h3 := Tm.size_tsubst_le hK γ hγ x
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .suspRec C nTerm sTerm m x => by
        have h0 := Ty.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) C
        have h1 := Tm.size_tsubst_le hK γ hγ nTerm
        have h2 := Tm.size_tsubst_le hK γ hγ sTerm
        have h3 := Tm.size_tsubst_le hK (TSub.lift (TSub.dshift γ)) (TSub.sizeLe_lift hK (TSub.sizeLe_dshift hγ)) m
        have h4 := Tm.size_tsubst_le hK γ hγ x
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .squash x y _ => by
        have h0 := Tm.size_tsubst_le hK γ hγ x
        have h1 := Tm.size_tsubst_le hK γ hγ y
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .truncRec C f sq x => by
        have h0 := Ty.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) C
        have h1 := Tm.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) f
        have h2 := Tm.size_tsubst_le hK γ hγ sq
        have h3 := Tm.size_tsubst_le hK γ hγ x
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .idIn _ p => by
        have h0 := Tm.size_tsubst_le hK γ hγ p
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .idRec A a0 C dTerm e => by
        have h0 := Ty.size_tsubst_le hK γ hγ A
        have h1 := Tm.size_tsubst_le hK γ hγ a0
        have h2 := Ty.size_tsubst_le hK (TSub.lift2 γ) (TSub.sizeLe_lift2 hK hγ) C
        have h3 := Tm.size_tsubst_le hK γ hγ dTerm
        have h4 := Tm.size_tsubst_le hK γ hγ e
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .cId a a0 a1 => by
        have h0 := Tm.size_tsubst_le hK γ hγ a
        have h1 := Tm.size_tsubst_le hK γ hγ a0
        have h2 := Tm.size_tsubst_le hK γ hγ a1
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .quotTrunc x y p q _ _ => by
        have h0 := Tm.size_tsubst_le hK γ hγ x
        have h1 := Tm.size_tsubst_le hK γ hγ y
        have h2 := Tm.size_tsubst_le hK γ hγ p
        have h3 := Tm.size_tsubst_le hK γ hγ q
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .quotRec C f eq tr x => by
        have h0 := Ty.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) C
        have h1 := Tm.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) f
        have h2 := Tm.size_tsubst_le hK γ hγ eq
        have h3 := Tm.size_tsubst_le hK γ hγ tr
        have h4 := Tm.size_tsubst_le hK γ hγ x
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .cQuot a r => by
        have h0 := Tm.size_tsubst_le hK γ hγ a
        have h1 := Tm.size_tsubst_le hK (TSub.lift2 γ) (TSub.sizeLe_lift2 hK hγ) r
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .pushoutRec M fl fr fg x => by
        have h0 := Ty.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) M
        have h1 := Tm.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) fl
        have h2 := Tm.size_tsubst_le hK (TSub.lift γ) (TSub.sizeLe_lift hK hγ) fr
        have h3 := Tm.size_tsubst_le hK (TSub.lift (TSub.dshift γ)) (TSub.sizeLe_lift hK (TSub.sizeLe_dshift hγ)) fg
        have h4 := Tm.size_tsubst_le hK γ hγ x
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
    | γ, hγ, .cPushout a b c f g => by
        have h0 := Tm.size_tsubst_le hK γ hγ a
        have h1 := Tm.size_tsubst_le hK γ hγ b
        have h2 := Tm.size_tsubst_le hK γ hγ c
        have h3 := Tm.size_tsubst_le hK γ hγ f
        have h4 := Tm.size_tsubst_le hK γ hγ g
        simp only [Tm.tsubst, Tm.size, Nat.add_mul, Nat.one_mul]
        omega
end

/-- The largest node count in a list of terms, and at least `1`. -/
def Tm.listSizeMax {d n : Nat} : List (Tm d n) → Nat
  | [] => 1
  | a :: as => max a.size (Tm.listSizeMax as)

theorem Tm.one_le_listSizeMax {d n : Nat} : ∀ (l : List (Tm d n)), 1 ≤ Tm.listSizeMax l
  | [] => Nat.le_refl 1
  | _ :: as => Nat.le_trans (Tm.one_le_listSizeMax as) (Nat.le_max_right _ _)

theorem Tm.size_le_listSizeMax {d n : Nat} :
    ∀ {l : List (Tm d n)} {a : Tm d n}, a ∈ l → a.size ≤ Tm.listSizeMax l
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ h => Nat.le_trans (Tm.size_le_listSizeMax h) (Nat.le_max_right _ _)

/-- An upper bound, at least `1`, on the node count of every term a `FastTSub` puts in place of a
    variable: the substituted term's size, the largest of them for `pair2`, `pair3` and `spine`,
    and the size of the fixed image (`succ (var 1)`, `cons (var 2) (var 1)`, ...) otherwise. -/
def FastTSub.sizeBound {d m n : Nat} : FastTSub d m n → Nat
  | .single u => u.size
  | .pair2 u1 u0 => max u1.size u0.size
  | .pair3 u2 u1 u0 => max u2.size (max u1.size u0.size)
  | .replace0 u => u.size
  | .natStep => 2
  | .listStep => 3
  | .inlSub => 2
  | .inrSub => 2
  | .suspMerid => 2
  | .inTruncSub => 2
  | .quotInSub => 2
  | .head _ u => u.size
  | .spine args _ => Tm.listSizeMax args.toList

theorem FastTSub.one_le_sizeBound {d m n : Nat} (s : FastTSub d m n) : 1 ≤ s.sizeBound := by
  cases s with
  | single u => exact Tm.one_le_size u
  | pair2 _ u0 => exact Nat.le_trans (Tm.one_le_size u0) (Nat.le_max_right _ _)
  | pair3 _ _ u0 =>
      exact Nat.le_trans (Tm.one_le_size u0)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | replace0 u => exact Tm.one_le_size u
  | head _ u => exact Tm.one_le_size u
  | spine args _ => exact Tm.one_le_listSizeMax args.toList
  | _ => simp only [FastTSub.sizeBound]; omega

theorem FastTSub.toTSub_sizeLe {d m n : Nat} (s : FastTSub d m n) :
    TSub.SizeLe s.toTSub s.sizeBound := by
  intro x
  cases s with
  | single u =>
      cases x using Fin.cases with
      | zero => simp only [FastTSub.toTSub, TSub.single, Fin.cases_zero, FastTSub.sizeBound]; omega
      | succ y =>
          simp only [FastTSub.toTSub, TSub.single, Fin.cases_succ, FastTSub.sizeBound, Tm.size]
          exact Tm.one_le_size u
  | pair2 u1 u0 =>
      have := Tm.one_le_size u1
      cases x using Fin.cases with
      | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Fin.cases_zero, TSub.pair2]; omega
      | succ y =>
          cases y using Fin.cases with
          | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Fin.cases_zero, Fin.cases_succ, TSub.pair2]; omega
          | succ _ => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_succ, TSub.pair2]; omega
  | pair3 u2 u1 u0 =>
      have := Tm.one_le_size u2
      cases x using Fin.cases with
      | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Fin.cases_zero, TSub.pair3]; omega
      | succ y =>
          cases y using Fin.cases with
          | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Fin.cases_zero, Fin.cases_succ, TSub.pair3]; omega
          | succ z =>
              cases z using Fin.cases with
              | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Fin.cases_zero, Fin.cases_succ, TSub.pair3]; omega
              | succ _ => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_succ, TSub.pair3]; omega
  | replace0 u =>
      have := Tm.one_le_size u
      cases x using Fin.cases with
      | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Fin.cases_zero, TSub.replace0]; omega
      | succ _ => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_succ, TSub.replace0]; omega
  | natStep =>
      cases x using Fin.cases with
      | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_zero, TSub.natStep]; omega
      | succ _ => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_succ, TSub.natStep]; omega
  | listStep =>
      cases x using Fin.cases with
      | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_zero, TSub.listStep]; omega
      | succ _ => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_succ, TSub.listStep]; omega
  | inlSub =>
      cases x using Fin.cases with
      | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_zero, TSub.inlSub]; omega
      | succ _ => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_succ, TSub.inlSub]; omega
  | inrSub =>
      cases x using Fin.cases with
      | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_zero, TSub.inrSub]; omega
      | succ _ => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_succ, TSub.inrSub]; omega
  | suspMerid =>
      cases x using Fin.cases with
      | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_zero, TSub.suspMerid]; omega
      | succ _ => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_succ, TSub.suspMerid]; omega
  | inTruncSub =>
      cases x using Fin.cases with
      | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_zero, TSub.inTruncSub]; omega
      | succ _ => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_succ, TSub.inTruncSub]; omega
  | quotInSub =>
      cases x using Fin.cases with
      | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_zero, TSub.quotInSub]; omega
      | succ _ => simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_succ, TSub.quotInSub]; omega
  | head _ u =>
      cases x using Fin.cases with
      | zero => simp only [FastTSub.toTSub, FastTSub.sizeBound, Fin.cases_zero, TSub.head]; omega
      | succ _ =>
          simp only [FastTSub.toTSub, FastTSub.sizeBound, Tm.size, Fin.cases_succ, TSub.head]
          exact Tm.one_le_size u
  | spine args hlen =>
      simp only [FastTSub.toTSub, TSub.spine, FastTSub.sizeBound]
      split
      · exact Tm.size_le_listSizeMax (Array.getElem_mem_toList _)
      · simp only [Tm.size]; exact Tm.one_le_listSizeMax _

/-- `FastSubst` term substitution yields at most `s.sizeBound` times the input's node count.
    For a fixed `s` the growth is linear; the bound is multiplicative, not additive, since each
    node is charged `s.sizeBound`. -/
theorem Ty.tsubstFast_size_le {d m n : Nat} (s : FastTSub d m n) (A : Ty d n) :
    (A.tsubstFast s).size ≤ A.size * s.sizeBound := by
  rw [Ty.tsubstFast_eq]
  exact Ty.size_tsubst_le s.one_le_sizeBound _ s.toTSub_sizeLe A

/-- `FastSubst` term substitution yields at most `s.sizeBound` times the input's node count.
    For a fixed `s` the growth is linear; the bound is multiplicative, not additive, since each
    node is charged `s.sizeBound`. -/
theorem Tm.tsubstFast_size_le {d m n : Nat} (s : FastTSub d m n) (t : Tm d n) :
    (t.tsubstFast s).size ≤ t.size * s.sizeBound := by
  rw [Tm.tsubstFast_eq]
  exact Tm.size_tsubst_le s.one_le_sizeBound _ s.toTSub_sizeLe t

end Feijoa.Syntax
