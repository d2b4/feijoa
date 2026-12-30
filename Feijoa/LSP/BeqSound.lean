import Feijoa.Frontend.Surface.AST

/-!
# Soundness of `SurfaceExpr.beq`, `SurfaceDecl.beqNoSpan` & `SurfaceImportSpecs.beqNoSpan` (`Feijoa.LSP.BeqSound`, Issue #138)

Proves constructive (`[propext]`-only) structural-equality soundness for the total curried
1-level outer-dispatch comparators in `Feijoa.Frontend.Surface.AST`:
- `SurfaceTactic.beq_eq`, `SurfaceExpr.beq_eq`, `SurfaceParam.beq_eq`
- `SurfaceDecl.beqNoSpan_eq : SurfaceDecl.beqNoSpan d1 d2 = true → d1.eraseSpan = d2.eraseSpan`
- `SurfaceImportSpecs.beqNoSpan_eq : SurfaceImportSpecs.beqNoSpan ss1 ss2 = true → ss1.map SurfaceImportSpec.eraseSpan = ss2.map SurfaceImportSpec.eraseSpan`

Separated from `Feijoa.LSP.Sound` along the `AST` dependency seam so edits to `LSP.Server` or
`LSP.Sound` never re-elaborate the 58-constructor `SurfaceExpr` induction.
-/

namespace Feijoa.LSP

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.Surface

set_option maxHeartbeats 600000 in
mutual
  theorem SurfaceTactic.beq_eq : ∀ (t1 t2 : SurfaceTactic), SurfaceTactic.beq t1 t2 = true → t1 = t2
    | .intro xs1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i xs2
        have h' : (xs1 == xs2) = true := h
        exact congrArg SurfaceTactic.intro (eq_of_beq h')
    | .introDim i1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i i2
        have h' : nameEq i1 i2 = true := h
        exact congrArg SurfaceTactic.introDim (nameEq_true_iff.mp h')
    | .exact e1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i e2
        exact congrArg SurfaceTactic.exact (SurfaceExpr.beq_eq e1 e2 h)
    | .refine e1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i e2
        exact congrArg SurfaceTactic.refine (SurfaceExpr.beq_eq e1 e2 h)
    | .apply e1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i e2
        exact congrArg SurfaceTactic.apply (SurfaceExpr.beq_eq e1 e2 h)
    | .rfl, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rfl
    | .sym, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rfl
    | .trans m1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i m2
        exact congrArg SurfaceTactic.trans (SurfaceExpr.beq_eq m1 m2 h)
    | .ap f1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i f2
        exact congrArg SurfaceTactic.ap (SurfaceExpr.beq_eq f1 f2 h)
    | .splitGoal, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rfl
    | .cases x1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2
        have h' : nameEq x1 x2 = true := h
        exact congrArg SurfaceTactic.cases (nameEq_true_iff.mp h')
    | .induction x1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i x2
        have h' : nameEq x1 x2 = true := h
        exact congrArg SurfaceTactic.induction (nameEq_true_iff.mp h')
    | .rewrite r1 p1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i r2 p2
        have h' : (r1 == r2 && SurfaceExpr.beq p1 p2) = true := h
        obtain ⟨hr, hp⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [eq_of_beq hr, SurfaceExpr.beq_eq p1 p2 hp]
    | .ring c1 hs1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i c2 hs2
        have h' : (SurfaceExpr.beq c1 c2 && SurfaceExprList.beq hs1 hs2) = true := h
        obtain ⟨hc, hh⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [SurfaceExpr.beq_eq c1 c2 hc, SurfaceExprList.beq_eq hs1 hs2 hh]
    | .linarith c1 hs1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i c2 hs2
        have h' : (SurfaceExpr.beq c1 c2 && SurfaceExprList.beq hs1 hs2) = true := h
        obtain ⟨hc, hh⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [SurfaceExpr.beq_eq c1 c2 hc, SurfaceExprList.beq_eq hs1 hs2 hh]
    | .at sp1, t2, h => by
        cases t2 <;> try exact Bool.noConfusion h
        rename_i sp2
        have h' : (sp1 == sp2) = true := h
        rw [eq_of_beq h']

  theorem SurfaceExprList.beq_eq : ∀ (es1 es2 : List SurfaceExpr), SurfaceExprList.beq es1 es2 = true → es1 = es2
    | [], es2, h => by
        cases es2 with
        | nil => rfl
        | cons _ _ => exact Bool.noConfusion h
    | e1 :: es1, es2, h => by
        cases es2 with
        | nil => exact Bool.noConfusion h
        | cons e2 es2 =>
            have h' : (SurfaceExpr.beq e1 e2 && SurfaceExprList.beq es1 es2) = true := h
            obtain ⟨he, hes⟩ := Bool.and_eq_true _ _ |>.mp h'
            rw [SurfaceExpr.beq_eq e1 e2 he, SurfaceExprList.beq_eq es1 es2 hes]

  theorem SurfaceTactics.beq_eq : ∀ (ts1 ts2 : List SurfaceTactic), SurfaceTactics.beq ts1 ts2 = true → ts1 = ts2
    | [], ts2, h => by
        cases ts2 with
        | nil => rfl
        | cons _ _ => exact Bool.noConfusion h
    | t1 :: ts1, ts2, h => by
        cases ts2 with
        | nil => exact Bool.noConfusion h
        | cons t2 ts2 =>
            have h' : (SurfaceTactic.beq t1 t2 && SurfaceTactics.beq ts1 ts2) = true := h
            obtain ⟨ht, hts⟩ := Bool.and_eq_true _ _ |>.mp h'
            rw [SurfaceTactic.beq_eq t1 t2 ht, SurfaceTactics.beq_eq ts1 ts2 hts]

  theorem SurfaceBranches.beq_eq :
      ∀ (br1 br2 : List (SurfacePat × SurfaceExpr)), SurfaceBranches.beq br1 br2 = true → br1 = br2
    | [], br2, h => by
        cases br2 with
        | nil => rfl
        | cons _ _ => exact Bool.noConfusion h
    | (p1, b1) :: br1, br2, h => by
        cases br2 with
        | nil => exact Bool.noConfusion h
        | cons pb2 br2 =>
            rcases pb2 with ⟨p2, b2⟩
            have h' : ((p1 == p2 && SurfaceExpr.beq b1 b2) && SurfaceBranches.beq br1 br2) = true := h
            obtain ⟨h1, hbr⟩ := Bool.and_eq_true _ _ |>.mp h'
            obtain ⟨hp, hb⟩ := Bool.and_eq_true _ _ |>.mp h1
            rw [eq_of_beq hp, SurfaceExpr.beq_eq b1 b2 hb, SurfaceBranches.beq_eq br1 br2 hbr]

  theorem SurfaceOptExpr.beq_eq : ∀ (o1 o2 : Option SurfaceExpr), SurfaceOptExpr.beq o1 o2 = true → o1 = o2
    | none, o2, h => by
        cases o2 with
        | none => rfl
        | some _ => exact Bool.noConfusion h
    | some e1, o2, h => by
        cases o2 with
        | none => exact Bool.noConfusion h
        | some e2 => exact congrArg some (SurfaceExpr.beq_eq e1 e2 h)

  theorem SurfaceOptMotive.beq_eq :
      ∀ (m1 m2 : Option (Name × SurfaceExpr)), SurfaceOptMotive.beq m1 m2 = true → m1 = m2
    | none, m2, h => by
        cases m2 with
        | none => rfl
        | some _ => exact Bool.noConfusion h
    | some (x1, c1), m2, h => by
        cases m2 with
        | none => exact Bool.noConfusion h
        | some p2 =>
            rcases p2 with ⟨x2, c2⟩
            have h' : (nameEq x1 x2 && SurfaceExpr.beq c1 c2) = true := h
            obtain ⟨hx, hc⟩ := Bool.and_eq_true _ _ |>.mp h'
            rw [nameEq_true_iff.mp hx, SurfaceExpr.beq_eq c1 c2 hc]

  theorem SurfaceExpr.beq_eq : ∀ (e1 e2 : SurfaceExpr), SurfaceExpr.beq e1 e2 = true → e1 = e2
    | .leaf k1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i k2
        have h' : (k1 == k2) = true := h
        exact congrArg SurfaceExpr.leaf (eq_of_beq h')
    | .unOp op1 a1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i op2 a2
        have h' : (op1 == op2 && SurfaceExpr.beq a1 a2) = true := h
        obtain ⟨hop, ha⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [eq_of_beq hop, SurfaceExpr.beq_eq a1 a2 ha]
    | .binOp op1 a1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i op2 a2 b2
        have h' : ((op1 == op2 && SurfaceExpr.beq a1 a2) && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h1, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨hop, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [eq_of_beq hop, SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb]
    | .var x1 l1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i x2 l2
        have h' : (nameEq x1 x2 && l1 == l2) = true := h
        obtain ⟨hx, hl⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [nameEq_true_iff.mp hx, eq_of_beq hl]
    | .qvar m1 x1 l1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 x2 l2
        have h' : ((modNameEq m1 m2 && nameEq x1 x2) && l1 == l2) = true := h
        obtain ⟨h1, hl⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨hm, hx⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [modNameEq_true_iff.mp hm, nameEq_true_iff.mp hx, eq_of_beq hl]
    | .noImpVar x1 l1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i x2 l2
        have h' : (nameEq x1 x2 && l1 == l2) = true := h
        obtain ⟨hx, hl⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [nameEq_true_iff.mp hx, eq_of_beq hl]
    | .noImpQVar m1 x1 l1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 x2 l2
        have h' : ((modNameEq m1 m2 && nameEq x1 x2) && l1 == l2) = true := h
        obtain ⟨h1, hl⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨hm, hx⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [modNameEq_true_iff.mp hm, nameEq_true_iff.mp hx, eq_of_beq hl]
    | .pi m1 x1 a1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 x2 a2 b2
        have h' : (((m1 == m2 && nameEq x1 x2) && SurfaceExpr.beq a1 a2) && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h2, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, ha⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hm, hx⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [eq_of_beq hm, nameEq_true_iff.mp hx, SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb]
    | .sigma x1 a1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i x2 a2 b2
        have h' : ((nameEq x1 x2 && SurfaceExpr.beq a1 a2) && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h1, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨hx, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hx, SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb]
    | .pathP i1 a1 b1 c1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i i2 a2 b2 c2
        have h' : (((nameEq i1 i2 && SurfaceExpr.beq a1 a2) && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq c1 c2) = true := h
        obtain ⟨h2, hc⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, hb⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hi, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hi, SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq c1 c2 hc]
    | .cPi x1 a1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i x2 a2 b2
        have h' : ((nameEq x1 x2 && SurfaceExpr.beq a1 a2) && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h1, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨hx, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hx, SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb]
    | .cSigma x1 a1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i x2 a2 b2
        have h' : ((nameEq x1 x2 && SurfaceExpr.beq a1 a2) && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h1, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨hx, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hx, SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb]
    | .cPathP i1 a1 b1 c1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i i2 a2 b2 c2
        have h' : (((nameEq i1 i2 && SurfaceExpr.beq a1 a2) && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq c1 c2) = true := h
        obtain ⟨h2, hc⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, hb⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hi, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hi, SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq c1 c2 hc]
    | .id a1 b1 c1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 b2 c2
        have h' : ((SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq c1 c2) = true := h
        obtain ⟨h1, hc⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq c1 c2 hc]
    | .cId a1 b1 c1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 b2 c2
        have h' : ((SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq c1 c2) = true := h
        obtain ⟨h1, hc⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq c1 c2 hc]
    | .quot a1 x1 y1 r1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 x2 y2 r2
        have h' : (((SurfaceExpr.beq a1 a2 && nameEq x1 x2) && nameEq y1 y2) && SurfaceExpr.beq r1 r2) = true := h
        obtain ⟨h2, hr⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, hy⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨ha, hx⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceExpr.beq_eq a1 a2 ha, nameEq_true_iff.mp hx, nameEq_true_iff.mp hy, SurfaceExpr.beq_eq r1 r2 hr]
    | .cQuot a1 x1 y1 r1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 x2 y2 r2
        have h' : (((SurfaceExpr.beq a1 a2 && nameEq x1 x2) && nameEq y1 y2) && SurfaceExpr.beq r1 r2) = true := h
        obtain ⟨h2, hr⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, hy⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨ha, hx⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceExpr.beq_eq a1 a2 ha, nameEq_true_iff.mp hx, nameEq_true_iff.mp hy, SurfaceExpr.beq_eq r1 r2 hr]
    | .quotEq a1 b1 c1 r1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 b2 c2 r2
        have h' : (((SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq c1 c2) && r1 == r2) = true := h
        obtain ⟨h2, hr⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, hc⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq c1 c2 hc, eq_of_beq hr]
    | .quotTrunc a1 b1 c1 d1 r1 s1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 b2 c2 d2 r2 s2
        have h' : (((((SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq c1 c2) && SurfaceExpr.beq d1 d2) && r1 == r2) && s1 == s2) = true := h
        obtain ⟨h4, hs⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h3, hr⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, hd⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hc⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq c1 c2 hc, SurfaceExpr.beq_eq d1 d2 hd, eq_of_beq hr, eq_of_beq hs]
    | .pushout a1 b1 c1 f1 g1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 b2 c2 f2 g2
        have h' : ((((SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq c1 c2) && SurfaceExpr.beq f1 f2) && SurfaceExpr.beq g1 g2) = true := h
        obtain ⟨h3, hg⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h2, hf⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hc⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq c1 c2 hc, SurfaceExpr.beq_eq f1 f2 hf, SurfaceExpr.beq_eq g1 g2 hg]
    | .cPushout a1 b1 c1 f1 g1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 b2 c2 f2 g2
        have h' : ((((SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq c1 c2) && SurfaceExpr.beq f1 f2) && SurfaceExpr.beq g1 g2) = true := h
        obtain ⟨h3, hg⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h2, hf⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hc⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq c1 c2 hc, SurfaceExpr.beq_eq f1 f2 hf, SurfaceExpr.beq_eq g1 g2 hg]
    | .glueP f1 g1 c1 r1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i f2 g2 c2 r2
        have h' : (((SurfaceOptExpr.beq f1 f2 && SurfaceOptExpr.beq g1 g2) && SurfaceExpr.beq c1 c2) && r1 == r2) = true := h
        obtain ⟨h2, hr⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, hc⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hf, hg⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceOptExpr.beq_eq f1 f2 hf, SurfaceOptExpr.beq_eq g1 g2 hg, SurfaceExpr.beq_eq c1 c2 hc, eq_of_beq hr]
    | .arrow a1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 b2
        have h' : (SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb]
    | .prod a1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 b2
        have h' : (SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb]
    | .path a1 b1 c1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 b2 c2
        have h' : ((SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq c1 c2) = true := h
        obtain ⟨h1, hc⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq c1 c2 hc]
    | .eqPath a1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 b2
        have h' : (SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb]
    | .lam x1 a1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i x2 a2 b2
        have h' : ((nameEq x1 x2 && SurfaceOptExpr.beq a1 a2) && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h1, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨hx, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hx, SurfaceOptExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb]
    | .app f1 u1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i f2 u2
        have h' : (SurfaceExpr.beq f1 f2 && SurfaceExpr.beq u1 u2) = true := h
        obtain ⟨hf, hu⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [SurfaceExpr.beq_eq f1 f2 hf, SurfaceExpr.beq_eq u1 u2 hu]
    | .plam i1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i i2 b2
        have h' : (nameEq i1 i2 && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨hi, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [nameEq_true_iff.mp hi, SurfaceExpr.beq_eq b1 b2 hb]
    | .split φ1 t1 ψ1 u1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i φ2 t2 ψ2 u2
        have h' : (((φ1 == φ2 && SurfaceExpr.beq t1 t2) && ψ1 == ψ2) && SurfaceExpr.beq u1 u2) = true := h
        obtain ⟨h2, hu⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, hψ⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hφ, ht⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [eq_of_beq hφ, SurfaceExpr.beq_eq t1 t2 ht, eq_of_beq hψ, SurfaceExpr.beq_eq u1 u2 hu]
    | .glue φ1 t1 e1' b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i φ2 t2 e2' b2
        have h' : (((φ1 == φ2 && SurfaceExpr.beq t1 t2) && SurfaceExpr.beq e1' e2') && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h2, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, he⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hφ, ht⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [eq_of_beq hφ, SurfaceExpr.beq_eq t1 t2 ht, SurfaceExpr.beq_eq e1' e2' he, SurfaceExpr.beq_eq b1 b2 hb]
    | .cGlue φ1 t1 e1' b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i φ2 t2 e2' b2
        have h' : (((φ1 == φ2 && SurfaceExpr.beq t1 t2) && SurfaceExpr.beq e1' e2') && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h2, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, he⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hφ, ht⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [eq_of_beq hφ, SurfaceExpr.beq_eq t1 t2 ht, SurfaceExpr.beq_eq e1' e2' he, SurfaceExpr.beq_eq b1 b2 hb]
    | .glueTm φ1 t1 e1' u1 b1 a1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i φ2 t2 e2' u2 b2 a2
        have h' : (((((φ1 == φ2 && SurfaceExpr.beq t1 t2) && SurfaceExpr.beq e1' e2') && SurfaceExpr.beq u1 u2) && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq a1 a2) = true := h
        obtain ⟨h4, ha⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h3, hb⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, hu⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, he⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hφ, ht⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [eq_of_beq hφ, SurfaceExpr.beq_eq t1 t2 ht, SurfaceExpr.beq_eq e1' e2' he, SurfaceExpr.beq_eq u1 u2 hu, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq a1 a2 ha]
    | .unglue φ1 e1' b1 g1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i φ2 e2' b2 g2
        have h' : (((φ1 == φ2 && SurfaceExpr.beq e1' e2') && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq g1 g2) = true := h
        obtain ⟨h2, hg⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, hb⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hφ, he⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [eq_of_beq hφ, SurfaceExpr.beq_eq e1' e2' he, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq g1 g2 hg]
    | .com i1 a1 r1 r1' φ1 j1 t1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i i2 a2 r2 r2' φ2 j2 t2 b2
        have h' : (((((((nameEq i1 i2 && SurfaceExpr.beq a1 a2) && r1 == r2) && r1' == r2') && φ1 == φ2) && nameEq j1 j2) && SurfaceExpr.beq t1 t2) && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h6, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h5, ht⟩ := Bool.and_eq_true _ _ |>.mp h6
        obtain ⟨h4, hj⟩ := Bool.and_eq_true _ _ |>.mp h5
        obtain ⟨h3, hφ⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, hr'⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hr⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hi, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hi, SurfaceExpr.beq_eq a1 a2 ha, eq_of_beq hr, eq_of_beq hr', eq_of_beq hφ, nameEq_true_iff.mp hj, SurfaceExpr.beq_eq t1 t2 ht, SurfaceExpr.beq_eq b1 b2 hb]
    | .fhcom a1 r1 r1' φ1 j1 t1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 r2 r2' φ2 j2 t2 b2
        have h' : ((((((SurfaceExpr.beq a1 a2 && r1 == r2) && r1' == r2') && φ1 == φ2) && nameEq j1 j2) && SurfaceExpr.beq t1 t2) && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h5, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h4, ht⟩ := Bool.and_eq_true _ _ |>.mp h5
        obtain ⟨h3, hj⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, hφ⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hr'⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨ha, hr⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceExpr.beq_eq a1 a2 ha, eq_of_beq hr, eq_of_beq hr', eq_of_beq hφ, nameEq_true_iff.mp hj, SurfaceExpr.beq_eq t1 t2 ht, SurfaceExpr.beq_eq b1 b2 hb]
    | .coe i1 a1 r1 r1' b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i i2 a2 r2 r2' b2
        have h' : ((((nameEq i1 i2 && SurfaceExpr.beq a1 a2) && r1 == r2) && r1' == r2') && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h3, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h2, hr'⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hr⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hi, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hi, SurfaceExpr.beq_eq a1 a2 ha, eq_of_beq hr, eq_of_beq hr', SurfaceExpr.beq_eq b1 b2 hb]
    | .coeSusp i1 a1 r1 r1' b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i i2 a2 r2 r2' b2
        have h' : ((((nameEq i1 i2 && SurfaceExpr.beq a1 a2) && r1 == r2) && r1' == r2') && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h3, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h2, hr'⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hr⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hi, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hi, SurfaceExpr.beq_eq a1 a2 ha, eq_of_beq hr, eq_of_beq hr', SurfaceExpr.beq_eq b1 b2 hb]
    | .coeTrunc i1 a1 r1 r1' b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i i2 a2 r2 r2' b2
        have h' : ((((nameEq i1 i2 && SurfaceExpr.beq a1 a2) && r1 == r2) && r1' == r2') && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h3, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h2, hr'⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hr⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hi, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hi, SurfaceExpr.beq_eq a1 a2 ha, eq_of_beq hr, eq_of_beq hr', SurfaceExpr.beq_eq b1 b2 hb]
    | .coeId i1 a1 b1 c1 r1 r1' d1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i i2 a2 b2 c2 r2 r2' d2
        have h' : ((((((nameEq i1 i2 && SurfaceExpr.beq a1 a2) && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq c1 c2) && r1 == r2) && r1' == r2') && SurfaceExpr.beq d1 d2) = true := h
        obtain ⟨h5, hd⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h4, hr'⟩ := Bool.and_eq_true _ _ |>.mp h5
        obtain ⟨h3, hr⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, hc⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hb⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hi, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hi, SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq c1 c2 hc, eq_of_beq hr, eq_of_beq hr', SurfaceExpr.beq_eq d1 d2 hd]
    | .coeQuot i1 a1 x1 y1 r1 s1 s1' b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i i2 a2 x2 y2 r2 s2 s2' b2
        have h' : (((((((nameEq i1 i2 && SurfaceExpr.beq a1 a2) && nameEq x1 x2) && nameEq y1 y2) && SurfaceExpr.beq r1 r2) && s1 == s2) && s1' == s2') && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h6, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h5, hs'⟩ := Bool.and_eq_true _ _ |>.mp h6
        obtain ⟨h4, hs⟩ := Bool.and_eq_true _ _ |>.mp h5
        obtain ⟨h3, hr⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, hy⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hx⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hi, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hi, SurfaceExpr.beq_eq a1 a2 ha, nameEq_true_iff.mp hx, nameEq_true_iff.mp hy, SurfaceExpr.beq_eq r1 r2 hr, eq_of_beq hs, eq_of_beq hs', SurfaceExpr.beq_eq b1 b2 hb]
    | .coePushout i1 a1 b1 c1 f1 g1 r1 r1' d1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i i2 a2 b2 c2 f2 g2 r2 r2' d2
        have h' : ((((((((nameEq i1 i2 && SurfaceExpr.beq a1 a2) && SurfaceExpr.beq b1 b2) && SurfaceExpr.beq c1 c2) && SurfaceExpr.beq f1 f2) && SurfaceExpr.beq g1 g2) && r1 == r2) && r1' == r2') && SurfaceExpr.beq d1 d2) = true := h
        obtain ⟨h7, hd⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h6, hr'⟩ := Bool.and_eq_true _ _ |>.mp h7
        obtain ⟨h5, hr⟩ := Bool.and_eq_true _ _ |>.mp h6
        obtain ⟨h4, hg⟩ := Bool.and_eq_true _ _ |>.mp h5
        obtain ⟨h3, hf⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, hc⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hb⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hi, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hi, SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq b1 b2 hb, SurfaceExpr.beq_eq c1 c2 hc, SurfaceExpr.beq_eq f1 f2 hf, SurfaceExpr.beq_eq g1 g2 hg, eq_of_beq hr, eq_of_beq hr', SurfaceExpr.beq_eq d1 d2 hd]
    | .hcom a1 r1 r1' φ1 j1 t1 b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 r2 r2' φ2 j2 t2 b2
        have h' : ((((((SurfaceExpr.beq a1 a2 && r1 == r2) && r1' == r2') && φ1 == φ2) && nameEq j1 j2) && SurfaceExpr.beq t1 t2) && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h5, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h4, ht⟩ := Bool.and_eq_true _ _ |>.mp h5
        obtain ⟨h3, hj⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, hφ⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hr'⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨ha, hr⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceExpr.beq_eq a1 a2 ha, eq_of_beq hr, eq_of_beq hr', eq_of_beq hφ, nameEq_true_iff.mp hj, SurfaceExpr.beq_eq t1 t2 ht, SurfaceExpr.beq_eq b1 b2 hb]
    | .emptyRec m1 t1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 t2
        have h' : (SurfaceOptMotive.beq m1 m2 && SurfaceExpr.beq t1 t2) = true := h
        obtain ⟨hm, ht⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [SurfaceOptMotive.beq_eq m1 m2 hm, SurfaceExpr.beq_eq t1 t2 ht]
    | .boolRec m1 t1 u1 v1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 t2 u2 v2
        have h' : (((SurfaceOptMotive.beq m1 m2 && SurfaceExpr.beq t1 t2) && SurfaceExpr.beq u1 u2) && SurfaceExpr.beq v1 v2) = true := h
        obtain ⟨h2, hv⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, hu⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hm, ht⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceOptMotive.beq_eq m1 m2 hm, SurfaceExpr.beq_eq t1 t2 ht, SurfaceExpr.beq_eq u1 u2 hu, SurfaceExpr.beq_eq v1 v2 hv]
    | .natRec m1 z1 k1 r1 s1 t1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 z2 k2 r2 s2 t2
        have h' : (((((SurfaceOptMotive.beq m1 m2 && SurfaceExpr.beq z1 z2) && nameEq k1 k2) && nameEq r1 r2) && SurfaceExpr.beq s1 s2) && SurfaceExpr.beq t1 t2) = true := h
        obtain ⟨h4, ht⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h3, hs⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, hr⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hk⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hm, hz⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceOptMotive.beq_eq m1 m2 hm, SurfaceExpr.beq_eq z1 z2 hz, nameEq_true_iff.mp hk, nameEq_true_iff.mp hr, SurfaceExpr.beq_eq s1 s2 hs, SurfaceExpr.beq_eq t1 t2 ht]
    | .sumRec m1 a1 u1 b1 v1 t1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 a2 u2 b2 v2 t2
        have h' : (((((SurfaceOptMotive.beq m1 m2 && nameEq a1 a2) && SurfaceExpr.beq u1 u2) && nameEq b1 b2) && SurfaceExpr.beq v1 v2) && SurfaceExpr.beq t1 t2) = true := h
        obtain ⟨h4, ht⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h3, hv⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, hb⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hu⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hm, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceOptMotive.beq_eq m1 m2 hm, nameEq_true_iff.mp ha, SurfaceExpr.beq_eq u1 u2 hu, nameEq_true_iff.mp hb, SurfaceExpr.beq_eq v1 v2 hv, SurfaceExpr.beq_eq t1 t2 ht]
    | .listRec m1 z1 h1 t1 r1 c1 xs1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 z2 h2 t2 r2 c2 xs2
        have h' : ((((((SurfaceOptMotive.beq m1 m2 && SurfaceExpr.beq z1 z2) && nameEq h1 h2) && nameEq t1 t2) && nameEq r1 r2) && SurfaceExpr.beq c1 c2) && SurfaceExpr.beq xs1 xs2) = true := h
        obtain ⟨h5, hxs⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h4, hc⟩ := Bool.and_eq_true _ _ |>.mp h5
        obtain ⟨h3, hr⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, ht⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hh⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hm, hz⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceOptMotive.beq_eq m1 m2 hm, SurfaceExpr.beq_eq z1 z2 hz, nameEq_true_iff.mp hh, nameEq_true_iff.mp ht, nameEq_true_iff.mp hr, SurfaceExpr.beq_eq c1 c2 hc, SurfaceExpr.beq_eq xs1 xs2 hxs]
    | .s1Rec m1 b1 i1 l1 sc1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 b2 i2 l2 sc2
        have h' : ((((SurfaceOptMotive.beq m1 m2 && SurfaceExpr.beq b1 b2) && nameEq i1 i2) && SurfaceExpr.beq l1 l2) && SurfaceExpr.beq sc1 sc2) = true := h
        obtain ⟨h3, hsc⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h2, hl⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hi⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hm, hb⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceOptMotive.beq_eq m1 m2 hm, SurfaceExpr.beq_eq b1 b2 hb, nameEq_true_iff.mp hi, SurfaceExpr.beq_eq l1 l2 hl, SurfaceExpr.beq_eq sc1 sc2 hsc]
    | .suspRec m1 n1 s1 a1 i1 m1' sc1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 n2 s2 a2 i2 m2' sc2
        have h' : ((((((SurfaceOptMotive.beq m1 m2 && SurfaceExpr.beq n1 n2) && SurfaceExpr.beq s1 s2) && nameEq a1 a2) && nameEq i1 i2) && SurfaceExpr.beq m1' m2') && SurfaceExpr.beq sc1 sc2) = true := h
        obtain ⟨h5, hsc⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h4, hm'⟩ := Bool.and_eq_true _ _ |>.mp h5
        obtain ⟨h3, hi⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, ha⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hs⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hm, hn⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceOptMotive.beq_eq m1 m2 hm, SurfaceExpr.beq_eq n1 n2 hn, SurfaceExpr.beq_eq s1 s2 hs, nameEq_true_iff.mp ha, nameEq_true_iff.mp hi, SurfaceExpr.beq_eq m1' m2' hm', SurfaceExpr.beq_eq sc1 sc2 hsc]
    | .truncRec m1 a1 f1 sq1 sc1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 a2 f2 sq2 sc2
        have h' : ((((SurfaceOptMotive.beq m1 m2 && nameEq a1 a2) && SurfaceExpr.beq f1 f2) && SurfaceExpr.beq sq1 sq2) && SurfaceExpr.beq sc1 sc2) = true := h
        obtain ⟨h3, hsc⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h2, hsq⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hf⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hm, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceOptMotive.beq_eq m1 m2 hm, nameEq_true_iff.mp ha, SurfaceExpr.beq_eq f1 f2 hf, SurfaceExpr.beq_eq sq1 sq2 hsq, SurfaceExpr.beq_eq sc1 sc2 hsc]
    | .idRec y1 p1 c1 a1 a01 d1 e1', e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i y2 p2 c2 a2 a02 d2 e2'
        have h' : ((((((nameEq y1 y2 && nameEq p1 p2) && SurfaceExpr.beq c1 c2) && SurfaceExpr.beq a1 a2) && SurfaceExpr.beq a01 a02) && SurfaceExpr.beq d1 d2) && SurfaceExpr.beq e1' e2') = true := h
        obtain ⟨h5, he⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h4, hd⟩ := Bool.and_eq_true _ _ |>.mp h5
        obtain ⟨h3, ha0⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, ha⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hc⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hy, hp⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hy, nameEq_true_iff.mp hp, SurfaceExpr.beq_eq c1 c2 hc, SurfaceExpr.beq_eq a1 a2 ha, SurfaceExpr.beq_eq a01 a02 ha0, SurfaceExpr.beq_eq d1 d2 hd, SurfaceExpr.beq_eq e1' e2' he]
    | .quotRec m1 a1 f1 eq1 tr1 sc1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 a2 f2 eq2 tr2 sc2
        have h' : (((((SurfaceOptMotive.beq m1 m2 && nameEq a1 a2) && SurfaceExpr.beq f1 f2) && SurfaceExpr.beq eq1 eq2) && SurfaceExpr.beq tr1 tr2) && SurfaceExpr.beq sc1 sc2) = true := h
        obtain ⟨h4, hsc⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h3, htr⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, heq⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hf⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hm, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceOptMotive.beq_eq m1 m2 hm, nameEq_true_iff.mp ha, SurfaceExpr.beq_eq f1 f2 hf, SurfaceExpr.beq_eq eq1 eq2 heq, SurfaceExpr.beq_eq tr1 tr2 htr, SurfaceExpr.beq_eq sc1 sc2 hsc]
    | .pushoutRec m1 a1 fl1 b1 fr1 c1 i1 fg1 sc1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i m2 a2 fl2 b2 fr2 c2 i2 fg2 sc2
        have h' : ((((((((SurfaceOptMotive.beq m1 m2 && nameEq a1 a2) && SurfaceExpr.beq fl1 fl2) && nameEq b1 b2) && SurfaceExpr.beq fr1 fr2) && nameEq c1 c2) && nameEq i1 i2) && SurfaceExpr.beq fg1 fg2) && SurfaceExpr.beq sc1 sc2) = true := h
        obtain ⟨h7, hsc⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h6, hfg⟩ := Bool.and_eq_true _ _ |>.mp h7
        obtain ⟨h5, hi⟩ := Bool.and_eq_true _ _ |>.mp h6
        obtain ⟨h4, hc⟩ := Bool.and_eq_true _ _ |>.mp h5
        obtain ⟨h3, hfr⟩ := Bool.and_eq_true _ _ |>.mp h4
        obtain ⟨h2, hb⟩ := Bool.and_eq_true _ _ |>.mp h3
        obtain ⟨h1, hfl⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hm, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceOptMotive.beq_eq m1 m2 hm, nameEq_true_iff.mp ha, SurfaceExpr.beq_eq fl1 fl2 hfl, nameEq_true_iff.mp hb, SurfaceExpr.beq_eq fr1 fr2 hfr, nameEq_true_iff.mp hc, nameEq_true_iff.mp hi, SurfaceExpr.beq_eq fg1 fg2 hfg, SurfaceExpr.beq_eq sc1 sc2 hsc]
    | .proj a1 f1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i a2 f2
        have h' : (SurfaceExpr.beq a1 a2 && nameEq f1 f2) = true := h
        obtain ⟨ha, hf⟩ := Bool.and_eq_true _ _ |>.mp h'
        rw [SurfaceExpr.beq_eq a1 a2 ha, nameEq_true_iff.mp hf]
    | .letIn x1 ty1 e1' b1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i x2 ty2 e2' b2
        have h' : (((nameEq x1 x2 && SurfaceOptExpr.beq ty1 ty2) && SurfaceExpr.beq e1' e2') && SurfaceExpr.beq b1 b2) = true := h
        obtain ⟨h2, hb⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨h1, he⟩ := Bool.and_eq_true _ _ |>.mp h2
        obtain ⟨hx, hty⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [nameEq_true_iff.mp hx, SurfaceOptExpr.beq_eq ty1 ty2 hty, SurfaceExpr.beq_eq e1' e2' he, SurfaceExpr.beq_eq b1 b2 hb]
    | .matchExpr sc1 m1 br1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i sc2 m2 br2
        have h' : ((SurfaceExpr.beq sc1 sc2 && SurfaceOptMotive.beq m1 m2) && SurfaceBranches.beq br1 br2) = true := h
        obtain ⟨h1, hbr⟩ := Bool.and_eq_true _ _ |>.mp h'
        obtain ⟨hsc, hm⟩ := Bool.and_eq_true _ _ |>.mp h1
        rw [SurfaceExpr.beq_eq sc1 sc2 hsc, SurfaceOptMotive.beq_eq m1 m2 hm, SurfaceBranches.beq_eq br1 br2 hbr]
    | .byTactics ts1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i ts2
        exact congrArg SurfaceExpr.byTactics (SurfaceTactics.beq_eq ts1 ts2 h)
    | .hole h1, e2, h => by
        cases e2 <;> try exact Bool.noConfusion h
        rename_i h2
        have h' : (h1 == h2) = true := h
        exact congrArg SurfaceExpr.hole (eq_of_beq h')
end

theorem SurfaceParam.beq_eq {p1 p2 : SurfaceParam} (h : SurfaceParam.beq p1 p2 = true) : p1 = p2 := by
  cases p1 with | mk m1 n1 ty1 =>
  cases p2 with | mk m2 n2 ty2 =>
  dsimp only [SurfaceParam.beq] at h
  obtain ⟨h1, hty⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hm, hn⟩ := Bool.and_eq_true _ _ |>.mp h1
  rw [eq_of_beq hm, nameEq_true_iff.mp hn, SurfaceExpr.beq_eq ty1 ty2 hty]

theorem SurfaceParams.beq_eq : ∀ {ps1 ps2 : List SurfaceParam}, SurfaceParams.beq ps1 ps2 = true → ps1 = ps2
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => Bool.noConfusion h
  | p1 :: ps1, p2 :: ps2, h => by
      unfold SurfaceParams.beq at h
      obtain ⟨hp, hps⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [SurfaceParam.beq_eq hp, SurfaceParams.beq_eq hps]

/-- Span-insensitive `SurfaceDecl.beqNoSpan` implies exact equality of span-erased declarations. -/
theorem SurfaceDecl.beqNoSpan_eq {d1 d2 : SurfaceDecl} (h : SurfaceDecl.beqNoSpan d1 d2 = true) :
    d1.eraseSpan = d2.eraseSpan := by
  cases d1 with | mk sp1 k1 nm1 lps1 ps1 ret1 b1 sm1 ii1 loc1 =>
  cases d2 with | mk sp2 k2 nm2 lps2 ps2 ret2 b2 sm2 ii2 loc2 =>
  dsimp only [SurfaceDecl.beqNoSpan] at h
  obtain ⟨h6, hii⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h5, hsm⟩ := Bool.and_eq_true _ _ |>.mp h6
  obtain ⟨h4, hb⟩ := Bool.and_eq_true _ _ |>.mp h5
  obtain ⟨h3, hret⟩ := Bool.and_eq_true _ _ |>.mp h4
  obtain ⟨h2, hps⟩ := Bool.and_eq_true _ _ |>.mp h3
  obtain ⟨h1, hlps⟩ := Bool.and_eq_true _ _ |>.mp h2
  obtain ⟨hk, hnm⟩ := Bool.and_eq_true _ _ |>.mp h1
  simp only [SurfaceDecl.eraseSpan]
  rw [eq_of_beq hk, nameEq_true_iff.mp hnm, eq_of_beq hlps, SurfaceParams.beq_eq hps,
      SurfaceExpr.beq_eq ret1 ret2 hret, SurfaceOptExpr.beq_eq b1 b2 hb, eq_of_beq hsm, eq_of_beq hii]

theorem SurfaceImportSpec.beqNoSpan_eq {s1 s2 : SurfaceImportSpec}
    (h : SurfaceImportSpec.beqNoSpan s1 s2 = true) :
    s1.eraseSpan = s2.eraseSpan := by
  cases s1 with | mk sp1 m1 a1 f1 =>
  cases s2 with | mk sp2 m2 a2 f2 =>
  dsimp only [SurfaceImportSpec.beqNoSpan] at h
  obtain ⟨h1, hf⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hm, ha⟩ := Bool.and_eq_true _ _ |>.mp h1
  simp only [SurfaceImportSpec.eraseSpan]
  rw [modNameEq_true_iff.mp hm, eq_of_beq ha, eq_of_beq hf]

/-- Span-insensitive `SurfaceImportSpecs.beqNoSpan` implies exact equality of span-erased import specs. -/
theorem SurfaceImportSpecs.beqNoSpan_eq :
    ∀ {ss1 ss2 : List SurfaceImportSpec},
      SurfaceImportSpecs.beqNoSpan ss1 ss2 = true →
      ss1.map SurfaceImportSpec.eraseSpan = ss2.map SurfaceImportSpec.eraseSpan
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => Bool.noConfusion h
  | s1 :: ss1, s2 :: ss2, h => by
      unfold SurfaceImportSpecs.beqNoSpan at h
      obtain ⟨hs, hss⟩ := Bool.and_eq_true _ _ |>.mp h
      simp only [List.map_cons, SurfaceImportSpec.beqNoSpan_eq hs, SurfaceImportSpecs.beqNoSpan_eq hss]

end Feijoa.LSP
