import Feijoa.Frontend.Surface.AST

/-!
# The sizes of core and of the author's text (`Feijoa.Frontend.Surface.Validate.Size`)

Every comparison of the matcher leads to smaller ones (`Validate/Numbered.lean`), so the sizes say how deep
it can go. The bounds in `Feijoa/Cost/` are stated in them too.
-/

namespace Feijoa.Frontend.Surface

mutual
  /-- The total node count of a list of terms. -/
  def ETm.sizeList (ts : List ETm) : Nat :=
    match ts with
    | [] => 0
    | t :: ts' => t.size + ETm.sizeList ts'
  termination_by structural ts

  /-- The number of `ETm` nodes in a term. Levels, dimensions, cofibrations and names count
      nothing; a variable is one node. -/
  def ETm.size (t : ETm) : Nat :=
    match t with
    | .leaf _ => 1
    | .unOp _ a => a.size + 1
    | .binOp _ a b => a.size + b.size + 1
    | .lvar _ => 1
    | .loop _ => 1
    | .squash x y _ => x.size + y.size + 1
    | .pi _ _ A B => A.size + B.size + 1
    | .sigma _ A B => A.size + B.size + 1
    | .pathP _ A a0 a1 => A.size + a0.size + a1.size + 1
    | .cPi _ a b => a.size + b.size + 1
    | .cSigma _ a b => a.size + b.size + 1
    | .cPathP _ a a0 a1 => a.size + a0.size + a1.size + 1
    | .id A a0 a1 => A.size + a0.size + a1.size + 1
    | .cId a a0 a1 => a.size + a0.size + a1.size + 1
    | .idIn _ p => p.size + 1
    | .quot A _ _ R => A.size + R.size + 1
    | .cQuot a _ _ r => a.size + r.size + 1
    | .quotEq a0 a1 rel _ => a0.size + a1.size + rel.size + 1
    | .quotTrunc x y p q _ _ => x.size + y.size + p.size + q.size + 1
    | .pushout A B C f g => A.size + B.size + C.size + f.size + g.size + 1
    | .cPushout a b c f g => a.size + b.size + c.size + f.size + g.size + 1
    | .glueP f g c _ => f.size + g.size + c.size + 1
    | .lam _ A body => A.size + body.size + 1
    | .plam _ body => body.size + 1
    | .papp p _ => p.size + 1
    | .split _ t _ u => t.size + u.size + 1
    | .glue _ T e B => T.size + e.size + B.size + 1
    | .cGlue _ t e b => t.size + e.size + b.size + 1
    | .glueTm _ T e t B a => T.size + e.size + t.size + B.size + a.size + 1
    | .unglue _ e B g => e.size + B.size + g.size + 1
    | .com _ A _ _ _ _ t b => A.size + t.size + b.size + 1
    | .fhcom A _ _ _ _ t b => A.size + t.size + b.size + 1
    | .coe _ A _ _ b => A.size + b.size + 1
    | .coeTrunc _ A _ _ b => A.size + b.size + 1
    | .coeId _ A a0 a1 _ _ b => A.size + a0.size + a1.size + b.size + 1
    | .coeQuot _ A _ _ R _ _ b => A.size + R.size + b.size + 1
    | .coePushout _ A B C f g _ _ b => A.size + B.size + C.size + f.size + g.size + b.size + 1
    | .hcom A _ _ _ _ t b => A.size + t.size + b.size + 1
    | .emptyRec _ C t => C.size + t.size + 1
    | .boolRec _ C t u0 u1 => C.size + t.size + u0.size + u1.size + 1
    | .natRec _ C z _ _ s t => C.size + z.size + s.size + t.size + 1
    | .sumRec _ C _ u _ v t => C.size + u.size + v.size + t.size + 1
    | .listRec _ C z _ _ _ c xs => C.size + z.size + c.size + xs.size + 1
    | .s1Rec _ C b _ l sc => C.size + b.size + l.size + sc.size + 1
    | .truncRec _ C _ f sq sc => C.size + f.size + sq.size + sc.size + 1
    | .idRec _ _ C A a0 d e => C.size + A.size + a0.size + d.size + e.size + 1
    | .quotRec _ C _ f eq tr sc => C.size + f.size + eq.size + tr.size + sc.size + 1
    | .pushoutRec _ M _ fl _ fr _ _ fg sc => M.size + fl.size + fr.size + fg.size + sc.size + 1
    | .emeta _ _ ts => ETm.sizeList ts + 1
  termination_by structural t
end

mutual
  def SurfaceExpr.sizeOpt : Option SurfaceExpr → Nat
    | none => 0
    | some e => e.size

  def SurfaceExpr.sizeMotive : Option (Name × SurfaceExpr) → Nat
    | none => 0
    | some (_, e) => e.size

  def SurfaceExpr.sizeBranches : List (SurfacePat × SurfaceExpr) → Nat
    | [] => 0
    | (_, e) :: bs => e.size + SurfaceExpr.sizeBranches bs

  /-- The number of nodes in the author's text, without what is inside `by`. A `let` counts as three, so
      that replacing its name by its value, with the type written at the value, makes the text smaller. -/
  def SurfaceExpr.size : SurfaceExpr → Nat
    | .leaf _ => 1
    | .unOp _ a => a.size + 1
    | .binOp _ a b => a.size + b.size + 1
    | .var _ _ => 1
    | .qvar _ _ _ => 1
    | .noImpVar _ _ => 1
    | .noImpQVar _ _ _ => 1
    | .pi _ _ A B => A.size + B.size + 1
    | .sigma _ A B => A.size + B.size + 1
    | .pathP _ A a0 a1 => A.size + a0.size + a1.size + 1
    | .cPi _ a b => a.size + b.size + 1
    | .cSigma _ a b => a.size + b.size + 1
    | .cPathP _ a a0 a1 => a.size + a0.size + a1.size + 1
    | .id A a0 a1 => A.size + a0.size + a1.size + 1
    | .cId a a0 a1 => a.size + a0.size + a1.size + 1
    | .quot A _ _ R => A.size + R.size + 1
    | .cQuot a _ _ r => a.size + r.size + 1
    | .quotEq a0 a1 rel _ => a0.size + a1.size + rel.size + 1
    | .quotTrunc x y p q _ _ => x.size + y.size + p.size + q.size + 1
    | .pushout A B C f g => A.size + B.size + C.size + f.size + g.size + 1
    | .cPushout a b c f g => a.size + b.size + c.size + f.size + g.size + 1
    | .glueP f g c _ => SurfaceExpr.sizeOpt f + SurfaceExpr.sizeOpt g + c.size + 1
    | .arrow A B => A.size + B.size + 1
    | .prod A B => A.size + B.size + 1
    | .path A a0 a1 => A.size + a0.size + a1.size + 1
    | .eqPath a0 a1 => a0.size + a1.size + 1
    | .lam _ A body => SurfaceExpr.sizeOpt A + body.size + 1
    | .app f u => f.size + u.size + 1
    | .plam _ body => body.size + 1
    | .split _ t _ u => t.size + u.size + 1
    | .glue _ T e B => T.size + e.size + B.size + 1
    | .cGlue _ t e b => t.size + e.size + b.size + 1
    | .glueTm _ T e t B a => T.size + e.size + t.size + B.size + a.size + 1
    | .unglue _ e B g => e.size + B.size + g.size + 1
    | .com _ A _ _ _ _ t b => A.size + t.size + b.size + 1
    | .fhcom A _ _ _ _ t b => A.size + t.size + b.size + 1
    | .coe _ A _ _ b => A.size + b.size + 1
    | .coeTrunc _ A _ _ b => A.size + b.size + 1
    | .coeId _ A a0 a1 _ _ b => A.size + a0.size + a1.size + b.size + 1
    | .coeQuot _ A _ _ R _ _ b => A.size + R.size + b.size + 1
    | .coePushout _ A B C f g _ _ b => A.size + B.size + C.size + f.size + g.size + b.size + 1
    | .hcom A _ _ _ _ t b => A.size + t.size + b.size + 1
    | .emptyRec m t => SurfaceExpr.sizeMotive m + t.size + 1
    | .boolRec m t u0 u1 => SurfaceExpr.sizeMotive m + t.size + u0.size + u1.size + 1
    | .natRec m z _ _ s t => SurfaceExpr.sizeMotive m + z.size + s.size + t.size + 1
    | .sumRec m _ u _ v t => SurfaceExpr.sizeMotive m + u.size + v.size + t.size + 1
    | .listRec m z _ _ _ c xs => SurfaceExpr.sizeMotive m + z.size + c.size + xs.size + 1
    | .s1Rec m b _ l sc => SurfaceExpr.sizeMotive m + b.size + l.size + sc.size + 1
    | .truncRec m _ f sq sc => SurfaceExpr.sizeMotive m + f.size + sq.size + sc.size + 1
    | .idRec _ _ C A a0 d e => C.size + A.size + a0.size + d.size + e.size + 1
    | .quotRec m _ f eq tr sc => SurfaceExpr.sizeMotive m + f.size + eq.size + tr.size + sc.size + 1
    | .pushoutRec m _ fl _ fr _ _ fg sc => SurfaceExpr.sizeMotive m + fl.size + fr.size + fg.size + sc.size + 1
    | .proj e _ => e.size + 1
    | .letIn _ ty e body => SurfaceExpr.sizeOpt ty + e.size + body.size + 3
    | .matchExpr scrut m bs => scrut.size + SurfaceExpr.sizeMotive m + SurfaceExpr.sizeBranches bs + 1
    | .byTactics _ => 1
    | .hole _ => 1
end

theorem ETm.size_pos (t : ETm) : 0 < t.size := by
  cases t <;> simp only [ETm.size] <;> omega

theorem SurfaceExpr.size_pos (e : SurfaceExpr) : 0 < e.size := by
  cases e <;> simp only [SurfaceExpr.size] <;> omega

end Feijoa.Frontend.Surface
