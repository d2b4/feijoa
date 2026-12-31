module

public import Feijoa.Syntax.Size
public import Feijoa.Syntax.SubstLaws

@[expose] public section

/-!
# The variables that a term reads

`t.used l k` has one bit for each of the variables `l`, …, `l + k - 1`: bit `i` is set if the variable
`l + i` occurs in `t`. The evaluator that keeps arguments in a table (ADR-36) asks which of them a term
still needs.

* `Tm.tsubst_congr_used`: only the variables that a term reads matter for a substitution.
* `Tm.size_le_of_used`: what a substitution puts in for such a variable is a part of the result,
  and a smaller one unless the term is that variable.
* `Tm.used_half`, `Tm.used_dsubst`: the variables that the body of a `λ` or of a path reads.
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

/-- Whether the term is a variable. -/
def Tm.isVar {d n : Nat} : Tm d n → Bool
  | .var _ => .true
  | _ => .false

/-- `γ` and `δ` agree on the variables that have a bit in `b`, and on those outside `l`, …, `l + k - 1`. -/
def TSub.Agree {d m n : Nat} (γ δ : TSub d m n) (l k b : Nat) : Prop :=
  ∀ x : Fin n, (l ≤ x.val → x.val < l + k → b.testBit (x.val - l) = true) → γ x = δ x

namespace TSub.Agree
variable {d m n l k a b : Nat} {γ δ : TSub d m n}

theorem left (h : γ.Agree δ l k (a ||| b)) : γ.Agree δ l k a :=
  fun x hx => h x fun h1 h2 => by rw [Nat.testBit_or, hx h1 h2, Bool.true_or]
theorem right (h : γ.Agree δ l k (a ||| b)) : γ.Agree δ l k b :=
  fun x hx => h x fun h1 h2 => by rw [Nat.testBit_or, hx h1 h2, Bool.or_true]
theorem dshift (h : γ.Agree δ l k b) : (TSub.dshift γ).Agree (TSub.dshift δ) l k b :=
  fun x hx => by simp only [TSub.dshift, TSub.dsubst, h x hx]
theorem lift (h : γ.Agree δ l k b) : (TSub.lift γ).Agree (TSub.lift δ) (l + 1) k b := by
  intro x hx
  cases x using Fin.cases with
  | zero => rfl
  | succ x =>
      simp only [Fin.val_succ, Nat.add_sub_add_right] at hx
      simp only [TSub.lift, Fin.cases_succ,
        h x fun h1 h2 => hx (Nat.succ_le_succ h1) (by omega)]
theorem lift2 (h : γ.Agree δ l k b) : (TSub.lift2 γ).Agree (TSub.lift2 δ) (l + 2) k b := h.lift.lift
theorem lift3 (h : γ.Agree δ l k b) : (TSub.lift3 γ).Agree (TSub.lift3 δ) (l + 3) k b := h.lift2.lift

end TSub.Agree

private theorem testBit_var {n l k : Nat} (x : Fin n) (h1 : l ≤ x.val) (h2 : x.val < l + k) :
    ((Tm.var (d := d) x).used l k).testBit (x.val - l) = true := by
  rw [Tm.used, ite_eq_left ⟨h1, h2⟩, Nat.one_shiftLeft, Nat.testBit_two_pow_self]

mutual
  theorem Ty.tsubst_congr_used {d m n : Nat} {γ δ : TSub d m n} :
      ∀ (A : Ty d n) (l k : Nat), γ.Agree δ l k (A.used l k) → A.tsubst γ = A.tsubst δ
    | .leaf _, _, _, _ => rfl
    | .unOp _ A, _, _, h => by
        simp only [Ty.tsubst, Ty.tsubst_congr_used A _ _ (h)]
    | .sum A B, _, _, h => by
        simp only [Ty.tsubst, Ty.tsubst_congr_used A _ _ (h.left),
          Ty.tsubst_congr_used B _ _ (h.right)]
    | .binder _ A B, _, _, h => by
        simp only [Ty.tsubst, Ty.tsubst_congr_used A _ _ (h.left),
          Ty.tsubst_congr_used B _ _ (h.right.lift)]
    | .pathP A a b, _, _, h => by
        simp only [Ty.tsubst, Ty.tsubst_congr_used A _ _ (h.left.left.dshift),
          Tm.tsubst_congr_used a _ _ (h.left.right),
          Tm.tsubst_congr_used b _ _ (h.right)]
    | .el a, _, _, h => by
        simp only [Ty.tsubst, Tm.tsubst_congr_used a _ _ (h)]
    | .glue _ T e B, _, _, h => by
        simp only [Ty.tsubst, Ty.tsubst_congr_used T _ _ (h.left.left),
          Tm.tsubst_congr_used e _ _ (h.left.right),
          Ty.tsubst_congr_used B _ _ (h.right)]
    | .id A a b, _, _, h => by
        simp only [Ty.tsubst, Ty.tsubst_congr_used A _ _ (h.left.left),
          Tm.tsubst_congr_used a _ _ (h.left.right),
          Tm.tsubst_congr_used b _ _ (h.right)]
    | .quot A R, _, _, h => by
        simp only [Ty.tsubst, Ty.tsubst_congr_used A _ _ (h.left),
          Ty.tsubst_congr_used R _ _ (h.right.lift2)]
    | .pushout A B C f g, _, _, h => by
        simp only [Ty.tsubst, Ty.tsubst_congr_used A _ _ (h.left.left.left.left),
          Ty.tsubst_congr_used B _ _ (h.left.left.left.right),
          Ty.tsubst_congr_used C _ _ (h.left.left.right),
          Tm.tsubst_congr_used f _ _ (h.left.right),
          Tm.tsubst_congr_used g _ _ (h.right)]

  theorem Tm.tsubst_congr_used {d m n : Nat} {γ δ : TSub d m n} :
      ∀ (t : Tm d n) (l k : Nat), γ.Agree δ l k (t.used l k) → t.tsubst γ = t.tsubst δ
    | .var x, _, _, h => h x (testBit_var x)
    | .const _ _, _, _, _ => rfl
    | .leaf _, _, _, _ => rfl
    | .unOp _ t, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used t _ _ (h)]
    | .binOp _ a b, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used a _ _ (h.left),
          Tm.tsubst_congr_used b _ _ (h.right)]
    | .cBinder _ a b, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used a _ _ (h.left),
          Tm.tsubst_congr_used b _ _ (h.right.lift)]
    | .dim1 _ t _, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used t _ _ (h)]
    | .triDim1 _ a b c _, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used a _ _ (h.left.left),
          Tm.tsubst_congr_used b _ _ (h.left.right),
          Tm.tsubst_congr_used c _ _ (h.right)]
    | .coeHit A _ _ b, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used A _ _ (h.left.dshift),
          Tm.tsubst_congr_used b _ _ (h.right)]
    | .emptyRec C t, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used C _ _ (h.left.lift),
          Tm.tsubst_congr_used t _ _ (h.right)]
    | .boolRec C t a b, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used C _ _ (h.left.left.left.lift),
          Tm.tsubst_congr_used t _ _ (h.left.left.right),
          Tm.tsubst_congr_used a _ _ (h.left.right),
          Tm.tsubst_congr_used b _ _ (h.right)]
    | .natRec C z s t, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used C _ _ (h.left.left.left.lift),
          Tm.tsubst_congr_used z _ _ (h.left.left.right),
          Tm.tsubst_congr_used s _ _ (h.left.right.lift2),
          Tm.tsubst_congr_used t _ _ (h.right)]
    | .sumRec C a b t, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used C _ _ (h.left.left.left.lift),
          Tm.tsubst_congr_used a _ _ (h.left.left.right.lift),
          Tm.tsubst_congr_used b _ _ (h.left.right.lift),
          Tm.tsubst_congr_used t _ _ (h.right)]
    | .lam A t, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used A _ _ (h.left),
          Tm.tsubst_congr_used t _ _ (h.right.lift)]
    | .plam t, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used t _ _ (h.dshift)]
    | .split _ t _ u, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used t _ _ (h.left),
          Tm.tsubst_congr_used u _ _ (h.right)]
    | .com A _ _ _ t b, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used A _ _ (h.left.left.dshift),
          Tm.tsubst_congr_used t _ _ (h.left.right.dshift),
          Tm.tsubst_congr_used b _ _ (h.right)]
    | .fhcom A _ _ _ t b, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used A _ _ (h.left.left),
          Tm.tsubst_congr_used t _ _ (h.left.right.dshift),
          Tm.tsubst_congr_used b _ _ (h.right)]
    | .ann t A, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used t _ _ (h.left),
          Ty.tsubst_congr_used A _ _ (h.right)]
    | .cPathP a b c, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used a _ _ (h.left.left.dshift),
          Tm.tsubst_congr_used b _ _ (h.left.right),
          Tm.tsubst_congr_used c _ _ (h.right)]
    | .cGlue _ t e b, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used t _ _ (h.left.left),
          Tm.tsubst_congr_used e _ _ (h.left.right),
          Tm.tsubst_congr_used b _ _ (h.right)]
    | .glueTm _ T e B t a, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used T _ _ (h.left.left.left.left),
          Tm.tsubst_congr_used e _ _ (h.left.left.left.right),
          Ty.tsubst_congr_used B _ _ (h.left.left.right),
          Tm.tsubst_congr_used t _ _ (h.left.right),
          Tm.tsubst_congr_used a _ _ (h.right)]
    | .unglue _ e B g, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used e _ _ (h.left.left),
          Ty.tsubst_congr_used B _ _ (h.left.right),
          Tm.tsubst_congr_used g _ _ (h.right)]
    | .listRec C z c t, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used C _ _ (h.left.left.left.lift),
          Tm.tsubst_congr_used z _ _ (h.left.left.right),
          Tm.tsubst_congr_used c _ _ (h.left.right.lift3),
          Tm.tsubst_congr_used t _ _ (h.right)]
    | .loop _, _, _, _ => rfl
    | .s1Rec C b f t, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used C _ _ (h.left.left.left.lift),
          Tm.tsubst_congr_used b _ _ (h.left.left.right),
          Tm.tsubst_congr_used f _ _ (h.left.right.dshift),
          Tm.tsubst_congr_used t _ _ (h.right)]
    | .squash a b _, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used a _ _ (h.left),
          Tm.tsubst_congr_used b _ _ (h.right)]
    | .truncRec C f a t, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used C _ _ (h.left.left.left.lift),
          Tm.tsubst_congr_used f _ _ (h.left.left.right.lift),
          Tm.tsubst_congr_used a _ _ (h.left.right),
          Tm.tsubst_congr_used t _ _ (h.right)]
    | .idIn _ p, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used p _ _ (h)]
    | .idRec A a C b e, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used A _ _ (h.left.left.left.left),
          Tm.tsubst_congr_used a _ _ (h.left.left.left.right),
          Ty.tsubst_congr_used C _ _ (h.left.left.right.lift2),
          Tm.tsubst_congr_used b _ _ (h.left.right),
          Tm.tsubst_congr_used e _ _ (h.right)]
    | .cId a b c, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used a _ _ (h.left.left),
          Tm.tsubst_congr_used b _ _ (h.left.right),
          Tm.tsubst_congr_used c _ _ (h.right)]
    | .quotTrunc a b p q _ _, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used a _ _ (h.left.left.left),
          Tm.tsubst_congr_used b _ _ (h.left.left.right),
          Tm.tsubst_congr_used p _ _ (h.left.right),
          Tm.tsubst_congr_used q _ _ (h.right)]
    | .quotRec C f a b t, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used C _ _ (h.left.left.left.left.lift),
          Tm.tsubst_congr_used f _ _ (h.left.left.left.right.lift),
          Tm.tsubst_congr_used a _ _ (h.left.left.right),
          Tm.tsubst_congr_used b _ _ (h.left.right),
          Tm.tsubst_congr_used t _ _ (h.right)]
    | .cQuot a r, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used a _ _ (h.left),
          Tm.tsubst_congr_used r _ _ (h.right.lift2)]
    | .pushoutRec C f g e t, _, _, h => by
        simp only [Tm.tsubst, Ty.tsubst_congr_used C _ _ (h.left.left.left.left.lift),
          Tm.tsubst_congr_used f _ _ (h.left.left.left.right.lift),
          Tm.tsubst_congr_used g _ _ (h.left.left.right.lift),
          Tm.tsubst_congr_used e _ _ (h.left.right.dshift.lift),
          Tm.tsubst_congr_used t _ _ (h.right)]
    | .cPushout a b c f g, _, _, h => by
        simp only [Tm.tsubst, Tm.tsubst_congr_used a _ _ (h.left.left.left.left),
          Tm.tsubst_congr_used b _ _ (h.left.left.left.right),
          Tm.tsubst_congr_used c _ _ (h.left.left.right),
          Tm.tsubst_congr_used f _ _ (h.left.right),
          Tm.tsubst_congr_used g _ _ (h.right)]
end

private theorem testBit_zero_ne (i : Nat) : ¬ (0 : Nat).testBit i = true := by
  rw [Nat.zero_testBit]; exact Bool.false_ne_true
private theorem eq_of_testBit_var {n l k : Nat} {x y : Fin n} (hx : l ≤ x.val)
    (h : ((Tm.var (d := d) y).used l k).testBit (x.val - l) = true) : x = y := by
  rw [Tm.used] at h
  split at h
  · next hy =>
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
      have h := of_decide_eq_true h
      exact Fin.ext (by omega)
  · exact absurd h (testBit_zero_ne _)
private theorem lt_both {a b : Nat} {p : Prop} (h : a < b) : a ≤ b ∧ (p → a < b) :=
  ⟨Nat.le_of_lt h, fun _ => h⟩
private theorem succ_sub1 {n : Nat} (x : Fin n) (l : Nat) : x.succ.val - (l + 1) = x.val - l := by
  simp only [Fin.val_succ]; omega
private theorem succ_sub2 {n : Nat} (x : Fin n) (l : Nat) : x.succ.succ.val - (l + 2) = x.val - l := by
  simp only [Fin.val_succ]; omega
private theorem succ_sub3 {n : Nat} (x : Fin n) (l : Nat) :
    x.succ.succ.succ.val - (l + 3) = x.val - l := by
  simp only [Fin.val_succ]; omega
private theorem TSub.size_dshift {d m n : Nat} (γ : TSub d m n) (x : Fin n) :
    (TSub.dshift γ x).size = (γ x).size := Tm.size_dsubst _ _
private theorem TSub.size_lift_succ {d m n : Nat} (γ : TSub d m n) (x : Fin n) :
    (TSub.lift γ x.succ).size = (γ x).size := Tm.size_tren _ _
private theorem TSub.size_lift2_succ {d m n : Nat} (γ : TSub d m n) (x : Fin n) :
    (TSub.lift2 γ x.succ.succ).size = (γ x).size := by
  rw [TSub.lift2, TSub.size_lift_succ, TSub.size_lift_succ]
private theorem TSub.size_lift3_succ {d m n : Nat} (γ : TSub d m n) (x : Fin n) :
    (TSub.lift3 γ x.succ.succ.succ).size = (γ x).size := by
  rw [TSub.lift3, TSub.size_lift_succ, TSub.size_lift2_succ]

mutual
  theorem Ty.size_le_of_used {d m n : Nat} {γ : TSub d m n} :
      ∀ (A : Ty d n) (l k : Nat) (x : Fin n), l ≤ x.val → (A.used l k).testBit (x.val - l) = true →
        (γ x).size < (A.tsubst γ).size
    | .leaf _, _, _, _, _, h => absurd h (testBit_zero_ne _)
    | .unOp _ A, l, k, x, hx, h => by
        simp only [Ty.used] at h
        simp only [Ty.tsubst, Ty.size]
        have := Ty.size_le_of_used (γ := γ) A l k x hx h
        omega
    | .sum A B, l, k, x, hx, h => by
        simp only [Ty.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Ty.tsubst, Ty.size]
        rcases h with h | h
        · have := Ty.size_le_of_used (γ := γ) A l k x hx h
          omega
        · have := Ty.size_le_of_used (γ := γ) B l k x hx h
          omega
    | .binder _ A B, l, k, x, hx, h => by
        simp only [Ty.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Ty.tsubst, Ty.size]
        rcases h with h | h
        · have := Ty.size_le_of_used (γ := γ) A l k x hx h
          omega
        · have := Ty.size_le_of_used (γ := (TSub.lift γ)) B (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)
          rw [TSub.size_lift_succ] at this
          omega
    | .pathP A a b, l, k, x, hx, h => by
        simp only [Ty.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Ty.tsubst, Ty.size]
        rcases h with (h | h) | h
        · have := Ty.size_le_of_used (γ := (TSub.dshift γ)) A l k x hx h
          rw [TSub.size_dshift] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
    | .el a, l, k, x, hx, h => by
        simp only [Ty.used] at h
        simp only [Ty.tsubst, Ty.size]
        have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
        omega
    | .glue _ T e B, l, k, x, hx, h => by
        simp only [Ty.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Ty.tsubst, Ty.size]
        rcases h with (h | h) | h
        · have := Ty.size_le_of_used (γ := γ) T l k x hx h
          omega
        · have := (Tm.size_le_of_used (γ := γ) e l k x hx h).1
          omega
        · have := Ty.size_le_of_used (γ := γ) B l k x hx h
          omega
    | .id A a b, l, k, x, hx, h => by
        simp only [Ty.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Ty.tsubst, Ty.size]
        rcases h with (h | h) | h
        · have := Ty.size_le_of_used (γ := γ) A l k x hx h
          omega
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
    | .quot A R, l, k, x, hx, h => by
        simp only [Ty.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Ty.tsubst, Ty.size]
        rcases h with h | h
        · have := Ty.size_le_of_used (γ := γ) A l k x hx h
          omega
        · have := Ty.size_le_of_used (γ := (TSub.lift2 γ)) R (l + 2) k x.succ.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub2]; exact h)
          rw [TSub.size_lift2_succ] at this
          omega
    | .pushout A B C f g, l, k, x, hx, h => by
        simp only [Ty.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Ty.tsubst, Ty.size]
        rcases h with (((h | h) | h) | h) | h
        · have := Ty.size_le_of_used (γ := γ) A l k x hx h
          omega
        · have := Ty.size_le_of_used (γ := γ) B l k x hx h
          omega
        · have := Ty.size_le_of_used (γ := γ) C l k x hx h
          omega
        · have := (Tm.size_le_of_used (γ := γ) f l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) g l k x hx h).1
          omega

  theorem Tm.size_le_of_used {d m n : Nat} {γ : TSub d m n} :
      ∀ (t : Tm d n) (l k : Nat) (x : Fin n), l ≤ x.val → (t.used l k).testBit (x.val - l) = true →
        (γ x).size ≤ (t.tsubst γ).size ∧ (t.isVar = false → (γ x).size < (t.tsubst γ).size)
    | .var y, _, _, x, hx, h => by rw [eq_of_testBit_var hx h]; exact ⟨Nat.le_refl _, nofun⟩
    | .const _ _, _, _, _, _, h => absurd h (testBit_zero_ne _)
    | .leaf _, _, _, _, _, h => absurd h (testBit_zero_ne _)
    | .unOp _ t, l, k, x, hx, h => by
        simp only [Tm.used] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
        omega
    | .binOp _ a b, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with h | h
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
    | .cBinder _ a b, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with h | h
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.lift γ)) b (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)).1
          rw [TSub.size_lift_succ] at this
          omega
    | .dim1 _ t _, l, k, x, hx, h => by
        simp only [Tm.used] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
        omega
    | .triDim1 _ a b c _, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with (h | h) | h
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) c l k x hx h).1
          omega
    | .coeHit A _ _ b, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with h | h
        · have := Ty.size_le_of_used (γ := (TSub.dshift γ)) A l k x hx h
          rw [TSub.size_dshift] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
    | .emptyRec C t, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with h | h
        · have := Ty.size_le_of_used (γ := (TSub.lift γ)) C (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
    | .boolRec C t a b, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with ((h | h) | h) | h
        · have := Ty.size_le_of_used (γ := (TSub.lift γ)) C (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
    | .natRec C z s t, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with ((h | h) | h) | h
        · have := Ty.size_le_of_used (γ := (TSub.lift γ)) C (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) z l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.lift2 γ)) s (l + 2) k x.succ.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub2]; exact h)).1
          rw [TSub.size_lift2_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
    | .sumRec C a b t, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with ((h | h) | h) | h
        · have := Ty.size_le_of_used (γ := (TSub.lift γ)) C (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.lift γ)) a (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)).1
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.lift γ)) b (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)).1
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
    | .lam A t, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with h | h
        · have := Ty.size_le_of_used (γ := γ) A l k x hx h
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.lift γ)) t (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)).1
          rw [TSub.size_lift_succ] at this
          omega
    | .plam t, l, k, x, hx, h => by
        simp only [Tm.used] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        have := (Tm.size_le_of_used (γ := (TSub.dshift γ)) t l k x hx h).1
        rw [TSub.size_dshift] at this
        omega
    | .split _ t _ u, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with h | h
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) u l k x hx h).1
          omega
    | .com A _ _ _ t b, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with (h | h) | h
        · have := Ty.size_le_of_used (γ := (TSub.dshift γ)) A l k x hx h
          rw [TSub.size_dshift] at this
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.dshift γ)) t l k x hx h).1
          rw [TSub.size_dshift] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
    | .fhcom A _ _ _ t b, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with (h | h) | h
        · have := Ty.size_le_of_used (γ := γ) A l k x hx h
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.dshift γ)) t l k x hx h).1
          rw [TSub.size_dshift] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
    | .ann t A, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with h | h
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
        · have := Ty.size_le_of_used (γ := γ) A l k x hx h
          omega
    | .cPathP a b c, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with (h | h) | h
        · have := (Tm.size_le_of_used (γ := (TSub.dshift γ)) a l k x hx h).1
          rw [TSub.size_dshift] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) c l k x hx h).1
          omega
    | .cGlue _ t e b, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with (h | h) | h
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) e l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
    | .glueTm _ T e B t a, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with (((h | h) | h) | h) | h
        · have := Ty.size_le_of_used (γ := γ) T l k x hx h
          omega
        · have := (Tm.size_le_of_used (γ := γ) e l k x hx h).1
          omega
        · have := Ty.size_le_of_used (γ := γ) B l k x hx h
          omega
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
    | .unglue _ e B g, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with (h | h) | h
        · have := (Tm.size_le_of_used (γ := γ) e l k x hx h).1
          omega
        · have := Ty.size_le_of_used (γ := γ) B l k x hx h
          omega
        · have := (Tm.size_le_of_used (γ := γ) g l k x hx h).1
          omega
    | .listRec C z c t, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with ((h | h) | h) | h
        · have := Ty.size_le_of_used (γ := (TSub.lift γ)) C (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) z l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.lift3 γ)) c (l + 3) k x.succ.succ.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub3]; exact h)).1
          rw [TSub.size_lift3_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
    | .loop _, _, _, _, _, h => absurd h (testBit_zero_ne _)
    | .s1Rec C b f t, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with ((h | h) | h) | h
        · have := Ty.size_le_of_used (γ := (TSub.lift γ)) C (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.dshift γ)) f l k x hx h).1
          rw [TSub.size_dshift] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
    | .squash a b _, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with h | h
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
    | .truncRec C f a t, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with ((h | h) | h) | h
        · have := Ty.size_le_of_used (γ := (TSub.lift γ)) C (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.lift γ)) f (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)).1
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
    | .idIn _ p, l, k, x, hx, h => by
        simp only [Tm.used] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        have := (Tm.size_le_of_used (γ := γ) p l k x hx h).1
        omega
    | .idRec A a C b e, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with (((h | h) | h) | h) | h
        · have := Ty.size_le_of_used (γ := γ) A l k x hx h
          omega
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := Ty.size_le_of_used (γ := (TSub.lift2 γ)) C (l + 2) k x.succ.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub2]; exact h)
          rw [TSub.size_lift2_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) e l k x hx h).1
          omega
    | .cId a b c, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with (h | h) | h
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) c l k x hx h).1
          omega
    | .quotTrunc a b p q _ _, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with ((h | h) | h) | h
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) p l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) q l k x hx h).1
          omega
    | .quotRec C f a b t, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with (((h | h) | h) | h) | h
        · have := Ty.size_le_of_used (γ := (TSub.lift γ)) C (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.lift γ)) f (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)).1
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
    | .cQuot a r, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with h | h
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.lift2 γ)) r (l + 2) k x.succ.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub2]; exact h)).1
          rw [TSub.size_lift2_succ] at this
          omega
    | .pushoutRec C f g e t, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with (((h | h) | h) | h) | h
        · have := Ty.size_le_of_used (γ := (TSub.lift γ)) C (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.lift γ)) f (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)).1
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.lift γ)) g (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)).1
          rw [TSub.size_lift_succ] at this
          omega
        · have := (Tm.size_le_of_used (γ := (TSub.lift (TSub.dshift γ))) e (l + 1) k x.succ (by simp only [Fin.val_succ]; omega)
            (by rw [succ_sub1]; exact h)).1
          rw [TSub.size_lift_succ, TSub.size_dshift] at this
          omega
        · have := (Tm.size_le_of_used (γ := γ) t l k x hx h).1
          omega
    | .cPushout a b c f g, l, k, x, hx, h => by
        simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true] at h
        simp only [Tm.tsubst, Tm.size]
        refine lt_both ?_
        rcases h with (((h | h) | h) | h) | h
        · have := (Tm.size_le_of_used (γ := γ) a l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) b l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) c l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) f l k x hx h).1
          omega
        · have := (Tm.size_le_of_used (γ := γ) g l k x hx h).1
          omega
end

private theorem used_half_var {d n : Nat} (x : Fin n) (l k : Nat) :
    (Tm.var (d := d) x).used l (k + 1) / 2 = (Tm.var (d := d) x).used (l + 1) k := by
  simp only [Tm.used]
  by_cases h : l + 1 ≤ x.val ∧ x.val < l + 1 + k
  · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩, show x.val - l = x.val - (l + 1) + 1 by omega,
      Nat.shiftLeft_succ, Nat.mul_div_cancel_left _ (Nat.succ_pos 1)]
  · rw [ite_eq_right h]
    split
    · next h' =>
        have : ¬ l + 1 ≤ x.val := fun c => h ⟨c, by omega⟩
        rw [show x.val - l = 0 by omega]; rfl
    · rfl

mutual
  /-- The first variable of the range is the first bit. -/
  theorem Ty.used_half {d n : Nat} : ∀ (A : Ty d n) (l k : Nat), A.used l (k + 1) / 2 = A.used (l + 1) k
    | .leaf _, _, _ => Nat.zero_div 2
    | .unOp _ A, l, k => by
        simp only [Ty.used, Ty.used_half A]
    | .sum A B, l, k => by
        simp only [Ty.used, Nat.or_div_two,
          Ty.used_half A,
          Ty.used_half B]
    | .binder _ A B, l, k => by
        simp only [Ty.used, Nat.or_div_two,
          Ty.used_half A,
          Ty.used_half B]
    | .pathP A a b, l, k => by
        simp only [Ty.used, Nat.or_div_two,
          Ty.used_half A,
          Tm.used_half a,
          Tm.used_half b]
    | .el a, l, k => by
        simp only [Ty.used, Tm.used_half a]
    | .glue _ T e B, l, k => by
        simp only [Ty.used, Nat.or_div_two,
          Ty.used_half T,
          Tm.used_half e,
          Ty.used_half B]
    | .id A a b, l, k => by
        simp only [Ty.used, Nat.or_div_two,
          Ty.used_half A,
          Tm.used_half a,
          Tm.used_half b]
    | .quot A R, l, k => by
        simp only [Ty.used, Nat.or_div_two,
          Ty.used_half A,
          Ty.used_half R,
          Nat.add_right_comm l 2 1]
    | .pushout A B C f g, l, k => by
        simp only [Ty.used, Nat.or_div_two,
          Ty.used_half A,
          Ty.used_half B,
          Ty.used_half C,
          Tm.used_half f,
          Tm.used_half g]

  theorem Tm.used_half {d n : Nat} : ∀ (t : Tm d n) (l k : Nat), t.used l (k + 1) / 2 = t.used (l + 1) k
    | .var x, l, k => used_half_var x l k
    | .const _ _, _, _ => Nat.zero_div 2
    | .leaf _, _, _ => Nat.zero_div 2
    | .unOp _ t, l, k => by
        simp only [Tm.used, Tm.used_half t]
    | .binOp _ a b, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half a,
          Tm.used_half b]
    | .cBinder _ a b, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half a,
          Tm.used_half b]
    | .dim1 _ t _, l, k => by
        simp only [Tm.used, Tm.used_half t]
    | .triDim1 _ a b c _, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half a,
          Tm.used_half b,
          Tm.used_half c]
    | .coeHit A _ _ b, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half A,
          Tm.used_half b]
    | .emptyRec C t, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half C,
          Tm.used_half t]
    | .boolRec C t a b, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half C,
          Tm.used_half t,
          Tm.used_half a,
          Tm.used_half b]
    | .natRec C z s t, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half C,
          Tm.used_half z,
          Tm.used_half s,
          Tm.used_half t,
          Nat.add_right_comm l 2 1]
    | .sumRec C a b t, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half C,
          Tm.used_half a,
          Tm.used_half b,
          Tm.used_half t]
    | .lam A t, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half A,
          Tm.used_half t]
    | .plam t, l, k => by
        simp only [Tm.used, Tm.used_half t]
    | .split _ t _ u, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half t,
          Tm.used_half u]
    | .com A _ _ _ t b, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half A,
          Tm.used_half t,
          Tm.used_half b]
    | .fhcom A _ _ _ t b, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half A,
          Tm.used_half t,
          Tm.used_half b]
    | .ann t A, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half t,
          Ty.used_half A]
    | .cPathP a b c, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half a,
          Tm.used_half b,
          Tm.used_half c]
    | .cGlue _ t e b, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half t,
          Tm.used_half e,
          Tm.used_half b]
    | .glueTm _ T e B t a, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half T,
          Tm.used_half e,
          Ty.used_half B,
          Tm.used_half t,
          Tm.used_half a]
    | .unglue _ e B g, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half e,
          Ty.used_half B,
          Tm.used_half g]
    | .listRec C z c t, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half C,
          Tm.used_half z,
          Tm.used_half c,
          Tm.used_half t,
          Nat.add_right_comm l 3 1]
    | .loop _, _, _ => Nat.zero_div 2
    | .s1Rec C b f t, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half C,
          Tm.used_half b,
          Tm.used_half f,
          Tm.used_half t]
    | .squash a b _, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half a,
          Tm.used_half b]
    | .truncRec C f a t, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half C,
          Tm.used_half f,
          Tm.used_half a,
          Tm.used_half t]
    | .idIn _ p, l, k => by
        simp only [Tm.used, Tm.used_half p]
    | .idRec A a C b e, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half A,
          Tm.used_half a,
          Ty.used_half C,
          Tm.used_half b,
          Tm.used_half e,
          Nat.add_right_comm l 2 1]
    | .cId a b c, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half a,
          Tm.used_half b,
          Tm.used_half c]
    | .quotTrunc a b p q _ _, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half a,
          Tm.used_half b,
          Tm.used_half p,
          Tm.used_half q]
    | .quotRec C f a b t, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half C,
          Tm.used_half f,
          Tm.used_half a,
          Tm.used_half b,
          Tm.used_half t]
    | .cQuot a r, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half a,
          Tm.used_half r,
          Nat.add_right_comm l 2 1]
    | .pushoutRec C f g e t, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Ty.used_half C,
          Tm.used_half f,
          Tm.used_half g,
          Tm.used_half e,
          Tm.used_half t]
    | .cPushout a b c f g, l, k => by
        simp only [Tm.used, Nat.or_div_two,
          Tm.used_half a,
          Tm.used_half b,
          Tm.used_half c,
          Tm.used_half f,
          Tm.used_half g]
end

mutual
  theorem Ty.used_dsubst {d d' n : Nat} {σ : DSub d' d} :
      ∀ (A : Ty d n) (l k : Nat), (A.dsubst σ).used l k = A.used l k
    | .leaf _, _, _ => rfl
    | .unOp _ A, l, k => by
        simp only [Ty.dsubst, Ty.used, Ty.used_dsubst A]
    | .sum A B, l, k => by
        simp only [Ty.dsubst, Ty.used, Ty.used_dsubst A,
          Ty.used_dsubst B]
    | .binder _ A B, l, k => by
        simp only [Ty.dsubst, Ty.used, Ty.used_dsubst A,
          Ty.used_dsubst B]
    | .pathP A a b, l, k => by
        simp only [Ty.dsubst, Ty.used, Ty.used_dsubst A,
          Tm.used_dsubst a,
          Tm.used_dsubst b]
    | .el a, l, k => by
        simp only [Ty.dsubst, Ty.used, Tm.used_dsubst a]
    | .glue _ T e B, l, k => by
        simp only [Ty.dsubst, Ty.used, Ty.used_dsubst T,
          Tm.used_dsubst e,
          Ty.used_dsubst B]
    | .id A a b, l, k => by
        simp only [Ty.dsubst, Ty.used, Ty.used_dsubst A,
          Tm.used_dsubst a,
          Tm.used_dsubst b]
    | .quot A R, l, k => by
        simp only [Ty.dsubst, Ty.used, Ty.used_dsubst A,
          Ty.used_dsubst R]
    | .pushout A B C f g, l, k => by
        simp only [Ty.dsubst, Ty.used, Ty.used_dsubst A,
          Ty.used_dsubst B,
          Ty.used_dsubst C,
          Tm.used_dsubst f,
          Tm.used_dsubst g]

  theorem Tm.used_dsubst {d d' n : Nat} {σ : DSub d' d} :
      ∀ (t : Tm d n) (l k : Nat), (t.dsubst σ).used l k = t.used l k
    | .var _, _, _ => rfl
    | .const _ _, _, _ => rfl
    | .leaf _, _, _ => rfl
    | .unOp _ t, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst t]
    | .binOp _ a b, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst a,
          Tm.used_dsubst b]
    | .cBinder _ a b, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst a,
          Tm.used_dsubst b]
    | .dim1 _ t _, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst t]
    | .triDim1 _ a b c _, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst a,
          Tm.used_dsubst b,
          Tm.used_dsubst c]
    | .coeHit A _ _ b, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst A,
          Tm.used_dsubst b]
    | .emptyRec C t, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst C,
          Tm.used_dsubst t]
    | .boolRec C t a b, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst C,
          Tm.used_dsubst t,
          Tm.used_dsubst a,
          Tm.used_dsubst b]
    | .natRec C z s t, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst C,
          Tm.used_dsubst z,
          Tm.used_dsubst s,
          Tm.used_dsubst t]
    | .sumRec C a b t, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst C,
          Tm.used_dsubst a,
          Tm.used_dsubst b,
          Tm.used_dsubst t]
    | .lam A t, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst A,
          Tm.used_dsubst t]
    | .plam t, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst t]
    | .split _ t _ u, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst t,
          Tm.used_dsubst u]
    | .com A _ _ _ t b, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst A,
          Tm.used_dsubst t,
          Tm.used_dsubst b]
    | .fhcom A _ _ _ t b, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst A,
          Tm.used_dsubst t,
          Tm.used_dsubst b]
    | .ann t A, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst t,
          Ty.used_dsubst A]
    | .cPathP a b c, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst a,
          Tm.used_dsubst b,
          Tm.used_dsubst c]
    | .cGlue _ t e b, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst t,
          Tm.used_dsubst e,
          Tm.used_dsubst b]
    | .glueTm _ T e B t a, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst T,
          Tm.used_dsubst e,
          Ty.used_dsubst B,
          Tm.used_dsubst t,
          Tm.used_dsubst a]
    | .unglue _ e B g, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst e,
          Ty.used_dsubst B,
          Tm.used_dsubst g]
    | .listRec C z c t, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst C,
          Tm.used_dsubst z,
          Tm.used_dsubst c,
          Tm.used_dsubst t]
    | .loop _, _, _ => rfl
    | .s1Rec C b f t, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst C,
          Tm.used_dsubst b,
          Tm.used_dsubst f,
          Tm.used_dsubst t]
    | .squash a b _, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst a,
          Tm.used_dsubst b]
    | .truncRec C f a t, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst C,
          Tm.used_dsubst f,
          Tm.used_dsubst a,
          Tm.used_dsubst t]
    | .idIn _ p, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst p]
    | .idRec A a C b e, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst A,
          Tm.used_dsubst a,
          Ty.used_dsubst C,
          Tm.used_dsubst b,
          Tm.used_dsubst e]
    | .cId a b c, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst a,
          Tm.used_dsubst b,
          Tm.used_dsubst c]
    | .quotTrunc a b p q _ _, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst a,
          Tm.used_dsubst b,
          Tm.used_dsubst p,
          Tm.used_dsubst q]
    | .quotRec C f a b t, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst C,
          Tm.used_dsubst f,
          Tm.used_dsubst a,
          Tm.used_dsubst b,
          Tm.used_dsubst t]
    | .cQuot a r, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst a,
          Tm.used_dsubst r]
    | .pushoutRec C f g e t, l, k => by
        simp only [Tm.dsubst, Tm.used, Ty.used_dsubst C,
          Tm.used_dsubst f,
          Tm.used_dsubst g,
          Tm.used_dsubst e,
          Tm.used_dsubst t]
    | .cPushout a b c f g, l, k => by
        simp only [Tm.dsubst, Tm.used, Tm.used_dsubst a,
          Tm.used_dsubst b,
          Tm.used_dsubst c,
          Tm.used_dsubst f,
          Tm.used_dsubst g]
end

end Feijoa.Syntax
