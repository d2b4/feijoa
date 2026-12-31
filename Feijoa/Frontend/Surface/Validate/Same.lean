import Feijoa.Frontend.Surface.AST

/-!
# Comparing two texts is deciding whether they are equal (`Feijoa.Frontend.Surface.Validate.Same`)

The matcher looks up its earlier answers by the text that they are about (`Validate/Check.lean`), so
`SurfaceExpr.beq` must be true of equal texts and of no others.
-/

namespace Feijoa.Frontend.Surface

private theorem self_beq {α : Type} [BEq α] [LawfulBEq α] (x : α) : (x == x) = true := beq_iff_eq.mpr rfl

private theorem SurfaceExpr.eq_of_beq (x : SurfaceExpr) : ∀ y, x.beq y = true → x = y := by
  induction x using SurfaceExpr.rec
    (motive_1 := fun x => ∀ y, x.beq y = true → x = y)
    (motive_3 := fun x => ∀ y, SurfaceExprList.beq x y = true → x = y)
    (motive_4 := fun x => ∀ y, SurfaceOptExpr.beq x y = true → x = y)
    (motive_5 := fun x => ∀ y, SurfaceOptMotive.beq x y = true → x = y)
    (motive_6 := fun x => ∀ y, SurfaceBranches.beq x y = true → x = y)
    (motive_7 := fun x => ∀ y, SurfaceTactics.beq x y = true → x = y)
    (motive_8 := fun x => ∀ y, SurfaceExpr.beq x.2 y = true → x.2 = y)
    (motive_9 := fun x => ∀ y, SurfaceExpr.beq x.2 y = true → x.2 = y) with
  | _ => first
    | (intros; apply_assumption; assumption)
    | (intros
       rename_i y h
       cases y <;> first
         | exact Bool.noConfusion h
         | rfl
         | (repeat first
              | (rename Name × SurfaceExpr => p; cases p)
              | (rename SurfacePat × SurfaceExpr => p; cases p)
            simp only [SurfaceTactic.beq, SurfaceExprList.beq, SurfaceTactics.beq, SurfaceBranches.beq,
              SurfaceOptExpr.beq, SurfaceOptMotive.beq, SurfaceExpr.beq, Bool.and_eq_true, nameEq_true_iff,
              modNameEq_true_iff] at h
            try simp only [beq_iff_eq] at h
            repeat cases ‹_ ∧ _›
            first
            | (congr 1 <;> first | assumption | (apply_assumption; assumption))
            | (congr 2 <;> first | assumption | (apply_assumption; assumption))))

private theorem SurfaceExpr.beq_self (x : SurfaceExpr) : x.beq x = true := by
  induction x using SurfaceExpr.rec
    (motive_1 := fun x => x.beq x = true)
    (motive_3 := fun x => SurfaceExprList.beq x x = true)
    (motive_4 := fun x => SurfaceOptExpr.beq x x = true)
    (motive_5 := fun x => SurfaceOptMotive.beq x x = true)
    (motive_6 := fun x => SurfaceBranches.beq x x = true)
    (motive_7 := fun x => SurfaceTactics.beq x x = true)
    (motive_8 := fun x => SurfaceExpr.beq x.2 x.2 = true)
    (motive_9 := fun x => SurfaceExpr.beq x.2 x.2 = true) with
  | _ => first
    | rfl
    | (simp only [SurfaceTactic.beq, SurfaceExprList.beq, SurfaceTactics.beq, SurfaceBranches.beq,
        SurfaceOptExpr.beq, SurfaceOptMotive.beq, SurfaceExpr.beq, self_beq, nameEq_true_iff.mpr rfl,
        modNameEq_true_iff.mpr rfl, Bool.and_self, *]; done)
instance : LawfulBEq SurfaceExpr where
  eq_of_beq := SurfaceExpr.eq_of_beq _ _
  rfl := SurfaceExpr.beq_self _

instance : DecidableEq SurfaceExpr := fun _ _ => decidable_of_iff _ beq_iff_eq

end Feijoa.Frontend.Surface
