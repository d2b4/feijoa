module

public import Feijoa.Syntax.SubstLaws

@[expose] public section

/-!
# Terms that two substitutions do not tell apart (`Feijoa.Syntax.SameSubst`)

If two substitutions give the same term, they agree on each variable that the term reads. So any two others that
agree wherever these do also give the same term (`Tm.tsubst_eq_of_same`). In particular a term does not read a variable
for which it makes no difference whether `a` or `b` is put in, if `a` and `b` are different
(`Tm.tshift_of_same`).
-/

namespace Feijoa.Syntax

/-- `γ'` and `δ'` agree on each variable on which `γ` and `δ` agree. -/
def TSub.Same {d m m' n : Nat} (γ δ : TSub d m n) (γ' δ' : TSub d m' n) : Prop :=
  ∀ x, γ x = δ x → γ' x = δ' x

private theorem tshift_inj {d n : Nat} {t u : Tm d n} (h : t.tshift = u.tshift) : t = u := by
  have h := congrArg (Tm.tsubst1 · .tt) h
  simpa only [Tm.tsubst1_tshift] using h

private theorem dshift_inj {d n : Nat} {t u : Tm d n} (h : t.dshift = u.dshift) : t = u := by
  have h := congrArg (Tm.dsubst1 · .zero) h
  simpa only [Tm.dsubst1_dshift] using h

namespace TSub.Same
variable {d m m' n : Nat} {γ δ : TSub d m n} {γ' δ' : TSub d m' n}

theorem dshift (H : Same γ δ γ' δ') : Same γ.dshift δ.dshift γ'.dshift δ'.dshift :=
  fun x h => congrArg Tm.dshift (H x (dshift_inj h))

theorem lift (H : Same γ δ γ' δ') : Same γ.lift δ.lift γ'.lift δ'.lift := by
  intro x
  refine Fin.cases (fun _ => rfl) (fun x h => ?_) x
  exact congrArg Tm.tshift (H x (tshift_inj h))

theorem lift2 (H : Same γ δ γ' δ') : Same γ.lift2 δ.lift2 γ'.lift2 δ'.lift2 := H.lift.lift
theorem lift3 (H : Same γ δ γ' δ') : Same γ.lift3 δ.lift3 γ'.lift3 δ'.lift3 := H.lift2.lift

end TSub.Same

open TSub (Same)

mutual
  theorem Ty.tsubst_eq_of_same {d m m' n : Nat} {γ δ : TSub d m n} {γ' δ' : TSub d m' n} :
      ∀ (A : Ty d n), Same γ δ γ' δ' → A.tsubst γ = A.tsubst δ → A.tsubst γ' = A.tsubst δ'
    | .leaf _, _, _ => rfl
    | .unOp _ A, H, h => by
        simp only [Ty.tsubst, Ty.unOp.injEq, true_and] at h ⊢
        exact Ty.tsubst_eq_of_same A H h
    | .sum A B, H, h => by
        simp only [Ty.tsubst, Ty.sum.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨Ty.tsubst_eq_of_same A H h1, Ty.tsubst_eq_of_same B H h2⟩
    | .binder _ A B, H, h => by
        simp only [Ty.tsubst, Ty.binder.injEq, true_and] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨Ty.tsubst_eq_of_same A H h1, Ty.tsubst_eq_of_same B H.lift h2⟩
    | .pathP A a b, H, h => by
        simp only [Ty.tsubst, Ty.pathP.injEq] at h ⊢
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨Ty.tsubst_eq_of_same A H.dshift h1, Tm.tsubst_eq_of_same a H h2, Tm.tsubst_eq_of_same b H h3⟩
    | .el a, H, h => by
        simp only [Ty.tsubst, Ty.el.injEq] at h ⊢
        exact Tm.tsubst_eq_of_same a H h
    | .glue _ T e B, H, h => by
        simp only [Ty.tsubst, Ty.glue.injEq, true_and] at h ⊢
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨Ty.tsubst_eq_of_same T H h1, Tm.tsubst_eq_of_same e H h2, Ty.tsubst_eq_of_same B H h3⟩
    | .id A a b, H, h => by
        simp only [Ty.tsubst, Ty.id.injEq] at h ⊢
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨Ty.tsubst_eq_of_same A H h1, Tm.tsubst_eq_of_same a H h2, Tm.tsubst_eq_of_same b H h3⟩
    | .quot A R, H, h => by
        simp only [Ty.tsubst, Ty.quot.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨Ty.tsubst_eq_of_same A H h1, Ty.tsubst_eq_of_same R H.lift2 h2⟩
    | .pushout A B C f g, H, h => by
        simp only [Ty.tsubst, Ty.pushout.injEq] at h ⊢
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        exact ⟨Ty.tsubst_eq_of_same A H h1, Ty.tsubst_eq_of_same B H h2, Ty.tsubst_eq_of_same C H h3,
          Tm.tsubst_eq_of_same f H h4, Tm.tsubst_eq_of_same g H h5⟩

  theorem Tm.tsubst_eq_of_same {d m m' n : Nat} {γ δ : TSub d m n} {γ' δ' : TSub d m' n} :
      ∀ (t : Tm d n), Same γ δ γ' δ' → t.tsubst γ = t.tsubst δ → t.tsubst γ' = t.tsubst δ'
    | .var x, H, h => H x h
    | .const _ _, _, _ => rfl
    | .leaf _, _, _ => rfl
    | .unOp _ t, H, h => by
        simp only [Tm.tsubst, Tm.unOp.injEq, true_and] at h ⊢
        exact Tm.tsubst_eq_of_same t H h
    | .binOp _ a b, H, h => by
        simp only [Tm.tsubst, Tm.binOp.injEq, true_and] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨Tm.tsubst_eq_of_same a H h1, Tm.tsubst_eq_of_same b H h2⟩
    | .cBinder _ a b, H, h => by
        simp only [Tm.tsubst, Tm.cBinder.injEq, true_and] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨Tm.tsubst_eq_of_same a H h1, Tm.tsubst_eq_of_same b H.lift h2⟩
    | .dim1 _ t _, H, h => by
        simp only [Tm.tsubst, Tm.dim1.injEq, true_and, and_true] at h ⊢
        exact Tm.tsubst_eq_of_same t H h
    | .triDim1 _ a b c _, H, h => by
        simp only [Tm.tsubst, Tm.triDim1.injEq, true_and, and_true] at h ⊢
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨Tm.tsubst_eq_of_same a H h1, Tm.tsubst_eq_of_same b H h2, Tm.tsubst_eq_of_same c H h3⟩
    | .coeHit A _ _ b, H, h => by
        simp only [Tm.tsubst, Tm.coeHit.injEq, true_and] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨Ty.tsubst_eq_of_same A H.dshift h1, Tm.tsubst_eq_of_same b H h2⟩
    | .emptyRec C t, H, h => by
        simp only [Tm.tsubst, Tm.emptyRec.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨Ty.tsubst_eq_of_same C H.lift h1, Tm.tsubst_eq_of_same t H h2⟩
    | .boolRec C t a b, H, h => by
        simp only [Tm.tsubst, Tm.boolRec.injEq] at h ⊢
        obtain ⟨h1, h2, h3, h4⟩ := h
        exact ⟨Ty.tsubst_eq_of_same C H.lift h1, Tm.tsubst_eq_of_same t H h2, Tm.tsubst_eq_of_same a H h3,
          Tm.tsubst_eq_of_same b H h4⟩
    | .natRec C z s t, H, h => by
        simp only [Tm.tsubst, Tm.natRec.injEq] at h ⊢
        obtain ⟨h1, h2, h3, h4⟩ := h
        exact ⟨Ty.tsubst_eq_of_same C H.lift h1, Tm.tsubst_eq_of_same z H h2, Tm.tsubst_eq_of_same s H.lift2 h3,
          Tm.tsubst_eq_of_same t H h4⟩
    | .sumRec C a b t, H, h => by
        simp only [Tm.tsubst, Tm.sumRec.injEq] at h ⊢
        obtain ⟨h1, h2, h3, h4⟩ := h
        exact ⟨Ty.tsubst_eq_of_same C H.lift h1, Tm.tsubst_eq_of_same a H.lift h2,
          Tm.tsubst_eq_of_same b H.lift h3, Tm.tsubst_eq_of_same t H h4⟩
    | .lam A t, H, h => by
        simp only [Tm.tsubst, Tm.lam.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨Ty.tsubst_eq_of_same A H h1, Tm.tsubst_eq_of_same t H.lift h2⟩
    | .plam t, H, h => by
        simp only [Tm.tsubst, Tm.plam.injEq] at h ⊢
        exact Tm.tsubst_eq_of_same t H.dshift h
    | .split _ t _ u, H, h => by
        simp only [Tm.tsubst, Tm.split.injEq, true_and] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨Tm.tsubst_eq_of_same t H h1, Tm.tsubst_eq_of_same u H h2⟩
    | .com A _ _ _ t b, H, h => by
        simp only [Tm.tsubst, Tm.com.injEq, true_and] at h ⊢
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨Ty.tsubst_eq_of_same A H.dshift h1, Tm.tsubst_eq_of_same t H.dshift h2,
          Tm.tsubst_eq_of_same b H h3⟩
    | .fhcom A _ _ _ t b, H, h => by
        simp only [Tm.tsubst, Tm.fhcom.injEq, true_and] at h ⊢
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨Ty.tsubst_eq_of_same A H h1, Tm.tsubst_eq_of_same t H.dshift h2, Tm.tsubst_eq_of_same b H h3⟩
    | .ann t A, H, h => by
        simp only [Tm.tsubst, Tm.ann.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨Tm.tsubst_eq_of_same t H h1, Ty.tsubst_eq_of_same A H h2⟩
    | .cPathP a b c, H, h => by
        simp only [Tm.tsubst, Tm.cPathP.injEq] at h ⊢
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨Tm.tsubst_eq_of_same a H.dshift h1, Tm.tsubst_eq_of_same b H h2, Tm.tsubst_eq_of_same c H h3⟩
    | .cGlue _ t e b, H, h => by
        simp only [Tm.tsubst, Tm.cGlue.injEq, true_and] at h ⊢
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨Tm.tsubst_eq_of_same t H h1, Tm.tsubst_eq_of_same e H h2, Tm.tsubst_eq_of_same b H h3⟩
    | .glueTm _ T e B t a, H, h => by
        simp only [Tm.tsubst, Tm.glueTm.injEq, true_and] at h ⊢
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        exact ⟨Ty.tsubst_eq_of_same T H h1, Tm.tsubst_eq_of_same e H h2, Ty.tsubst_eq_of_same B H h3,
          Tm.tsubst_eq_of_same t H h4, Tm.tsubst_eq_of_same a H h5⟩
    | .unglue _ e B g, H, h => by
        simp only [Tm.tsubst, Tm.unglue.injEq, true_and] at h ⊢
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨Tm.tsubst_eq_of_same e H h1, Ty.tsubst_eq_of_same B H h2, Tm.tsubst_eq_of_same g H h3⟩
    | .listRec C z c t, H, h => by
        simp only [Tm.tsubst, Tm.listRec.injEq] at h ⊢
        obtain ⟨h1, h2, h3, h4⟩ := h
        exact ⟨Ty.tsubst_eq_of_same C H.lift h1, Tm.tsubst_eq_of_same z H h2, Tm.tsubst_eq_of_same c H.lift3 h3,
          Tm.tsubst_eq_of_same t H h4⟩
    | .loop _, _, _ => rfl
    | .s1Rec C b f t, H, h => by
        simp only [Tm.tsubst, Tm.s1Rec.injEq] at h ⊢
        obtain ⟨h1, h2, h3, h4⟩ := h
        exact ⟨Ty.tsubst_eq_of_same C H.lift h1, Tm.tsubst_eq_of_same b H h2, Tm.tsubst_eq_of_same f H.dshift h3,
          Tm.tsubst_eq_of_same t H h4⟩
    | .squash a b _, H, h => by
        simp only [Tm.tsubst, Tm.squash.injEq, and_true] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨Tm.tsubst_eq_of_same a H h1, Tm.tsubst_eq_of_same b H h2⟩
    | .truncRec C f a t, H, h => by
        simp only [Tm.tsubst, Tm.truncRec.injEq] at h ⊢
        obtain ⟨h1, h2, h3, h4⟩ := h
        exact ⟨Ty.tsubst_eq_of_same C H.lift h1, Tm.tsubst_eq_of_same f H.lift h2, Tm.tsubst_eq_of_same a H h3,
          Tm.tsubst_eq_of_same t H h4⟩
    | .idIn _ p, H, h => by
        simp only [Tm.tsubst, Tm.idIn.injEq, true_and] at h ⊢
        exact Tm.tsubst_eq_of_same p H h
    | .idRec A a C b e, H, h => by
        simp only [Tm.tsubst, Tm.idRec.injEq] at h ⊢
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        exact ⟨Ty.tsubst_eq_of_same A H h1, Tm.tsubst_eq_of_same a H h2, Ty.tsubst_eq_of_same C H.lift2 h3,
          Tm.tsubst_eq_of_same b H h4, Tm.tsubst_eq_of_same e H h5⟩
    | .cId a b c, H, h => by
        simp only [Tm.tsubst, Tm.cId.injEq] at h ⊢
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨Tm.tsubst_eq_of_same a H h1, Tm.tsubst_eq_of_same b H h2, Tm.tsubst_eq_of_same c H h3⟩
    | .quotTrunc a b p q _ _, H, h => by
        simp only [Tm.tsubst, Tm.quotTrunc.injEq, and_true] at h ⊢
        obtain ⟨h1, h2, h3, h4⟩ := h
        exact ⟨Tm.tsubst_eq_of_same a H h1, Tm.tsubst_eq_of_same b H h2, Tm.tsubst_eq_of_same p H h3,
          Tm.tsubst_eq_of_same q H h4⟩
    | .quotRec C f a b t, H, h => by
        simp only [Tm.tsubst, Tm.quotRec.injEq] at h ⊢
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        exact ⟨Ty.tsubst_eq_of_same C H.lift h1, Tm.tsubst_eq_of_same f H.lift h2, Tm.tsubst_eq_of_same a H h3,
          Tm.tsubst_eq_of_same b H h4, Tm.tsubst_eq_of_same t H h5⟩
    | .cQuot a r, H, h => by
        simp only [Tm.tsubst, Tm.cQuot.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨Tm.tsubst_eq_of_same a H h1, Tm.tsubst_eq_of_same r H.lift2 h2⟩
    | .pushoutRec C f g e t, H, h => by
        simp only [Tm.tsubst, Tm.pushoutRec.injEq] at h ⊢
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        exact ⟨Ty.tsubst_eq_of_same C H.lift h1, Tm.tsubst_eq_of_same f H.lift h2,
          Tm.tsubst_eq_of_same g H.lift h3, Tm.tsubst_eq_of_same e H.dshift.lift h4, Tm.tsubst_eq_of_same t H h5⟩
    | .cPushout a b c f g, H, h => by
        simp only [Tm.tsubst, Tm.cPushout.injEq] at h ⊢
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        exact ⟨Tm.tsubst_eq_of_same a H h1, Tm.tsubst_eq_of_same b H h2, Tm.tsubst_eq_of_same c H h3,
          Tm.tsubst_eq_of_same f H h4, Tm.tsubst_eq_of_same g H h5⟩
end

variable {d m n : Nat}

/-- If `γ` and `δ` give the same term and differ on variable `0`, the term does not read this variable. -/
theorem Tm.tshift_of_same {γ δ : TSub d m (n + 1)} {s : Tm d (n + 1)} (h0 : γ 0 ≠ δ 0)
    (h : s.tsubst γ = s.tsubst δ) (c : Tm d n) : (s.tsubst1 c).tshift = s := by
  have e := Tm.tsubst_eq_of_same (γ' := fun x => (TSub.single c x).tshift) (δ' := .id) s
    (Fin.cases (fun h => absurd h h0) fun _ _ => rfl) h
  rw [Tm.tsubst_id] at e
  rw [Tm.tsubst1, Tm.tshift, Tm.tren_tsubst]; exact e

/-- `Tm.tshift_of_same` for the variables `0` and `1`. -/
theorem Tm.tshift2_of_same {γ δ : TSub d m (n + 2)} {s : Tm d (n + 2)} (h0 : γ 0 ≠ δ 0) (h1 : γ 1 ≠ δ 1)
    (h : s.tsubst γ = s.tsubst δ) (a b : Tm d n) : (s.tsubst2 a b).tshift.tshift = s := by
  have e := Tm.tsubst_eq_of_same (γ' := fun x => (TSub.pair2 a b x).tshift.tshift) (δ' := .id) s
    (Fin.cases (fun h => absurd h h0) (Fin.cases (fun h => absurd h h1) fun _ _ => rfl)) h
  rw [Tm.tsubst_id] at e
  rw [Tm.tsubst2, Tm.tshift, Tm.tshift, Tm.tren_tsubst, Tm.tren_tsubst]; exact e

end Feijoa.Syntax
