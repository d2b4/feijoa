import Feijoa.Frontend.V2.AST

/-!
# Names a declaration binds (`Feijoa.LSP.Index.Bound`, issue #399)

Every name a `V2` declaration binds anywhere in its text: term binders, dimension binders, pattern
and motive variables, and the hypotheses a tactic block introduces. The LSP answers on a method
name `f` (ADR-19 rule 3) only when the enclosing declaration binds no `f` (`resolveMethodAt`),
and on any one-segment name only then (`resolveNameAt`, issue #415): with no spans in `V2Expr`,
the index cannot tell which occurrence a binder scopes over, so a name bound anywhere in the
declaration gets no answer rather than a wrong one (#109, #160).
-/

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.Frontend.V2

/-- The names a pattern binds, its term and dimension variables both. -/
def v2PatAllNames : V2Pat → List Name
  | .pSucc k | .pInl k | .pInr k | .pInTrunc k => [k]
  | .pCons h t => [h, t]
  | .pLoop i => [i]
  | .pMerid a i => [a, i]
  | _ => []

/-- The stems of the hypotheses `cases` and `induction` name themselves (`pickReadableTermBinder`,
    `pickReadableDimBinder`): `a`, `b`, `h`, `ih` and `i`, or one of them followed by digits. -/
def tacticGenStems : List Name := [['a'], ['b'], ['h'], ['i', 'h'], ['i']]

mutual
  def V2Tactic.boundAcc : V2Tactic → List Name → List Name
    | .intro xs, acc => xs ++ acc
    | .introDim i, acc => i :: acc
    | .cases _, acc | .induction _, acc => tacticGenStems ++ acc
    | .exact e, acc | .refine e, acc | .apply e, acc | .trans e, acc | .ap e, acc
    | .rewrite _ e, acc => V2Expr.boundAcc e acc
    | .ring e hs, acc | .linarith e hs, acc => V2Expr.boundAcc e (V2ExprList.boundAcc hs acc)
    | .rfl, acc | .sym, acc | .splitGoal, acc => acc

  def V2Tactics.boundAcc : List V2Tactic → List Name → List Name
    | [], acc => acc
    | t :: ts, acc => V2Tactic.boundAcc t (V2Tactics.boundAcc ts acc)

  def V2ExprList.boundAcc : List V2Expr → List Name → List Name
    | [], acc => acc
    | e :: es, acc => V2Expr.boundAcc e (V2ExprList.boundAcc es acc)

  def V2OptExpr.boundAcc : Option V2Expr → List Name → List Name
    | none, acc => acc
    | some e, acc => V2Expr.boundAcc e acc

  def V2OptMotive.boundAcc : Option (Name × V2Expr) → List Name → List Name
    | none, acc => acc
    | some (x, C), acc => x :: V2Expr.boundAcc C acc

  def V2Branches.boundAcc : List (V2Pat × V2Expr) → List Name → List Name
    | [], acc => acc
    | (p, b) :: rest, acc => v2PatAllNames p ++ V2Expr.boundAcc b (V2Branches.boundAcc rest acc)

  /-- Every name `e` binds, prepended to `acc`: terms, dimensions, patterns, motives and tactic
      hypotheses, whatever their scope. -/
  def V2Expr.boundAcc : V2Expr → List Name → List Name
    | .leaf _, acc | .var _ _, acc | .noImpVar _ _, acc | .qvar _ _ _, acc
    | .noImpQVar _ _ _, acc | .hole _, acc => acc
    | .unOp _ a, acc | .proj a _, acc => V2Expr.boundAcc a acc
    | .plam i a, acc => i :: V2Expr.boundAcc a acc
    | .binOp _ a b, acc | .arrow a b, acc | .prod a b, acc | .app a b, acc | .eqPath a b, acc
    | .split _ a _ b, acc => V2Expr.boundAcc a (V2Expr.boundAcc b acc)
    | .pi _ x a b, acc | .sigma x a b, acc | .cPi x a b, acc | .cSigma x a b, acc =>
        x :: V2Expr.boundAcc a (V2Expr.boundAcc b acc)
    | .quot a x y r, acc | .cQuot a x y r, acc =>
        x :: y :: V2Expr.boundAcc a (V2Expr.boundAcc r acc)
    | .lam x a? b, acc => x :: V2OptExpr.boundAcc a? (V2Expr.boundAcc b acc)
    | .pathP i a b c, acc | .cPathP i a b c, acc =>
        i :: V2Expr.boundAcc a (V2Expr.boundAcc b (V2Expr.boundAcc c acc))
    | .id a b c, acc | .cId a b c, acc | .path a b c, acc | .quotEq a b c _, acc
    | .glue _ a b c, acc | .cGlue _ a b c, acc | .unglue _ a b c, acc =>
        V2Expr.boundAcc a (V2Expr.boundAcc b (V2Expr.boundAcc c acc))
    | .quotTrunc a b c d _ _, acc =>
        V2Expr.boundAcc a (V2Expr.boundAcc b (V2Expr.boundAcc c (V2Expr.boundAcc d acc)))
    | .pushout a b c f g, acc | .cPushout a b c f g, acc =>
        V2Expr.boundAcc a (V2Expr.boundAcc b (V2Expr.boundAcc c
          (V2Expr.boundAcc f (V2Expr.boundAcc g acc))))
    | .glueP f? g? c _, acc => V2OptExpr.boundAcc f? (V2OptExpr.boundAcc g? (V2Expr.boundAcc c acc))
    | .glueTm _ a b c d f, acc =>
        V2Expr.boundAcc a (V2Expr.boundAcc b (V2Expr.boundAcc c
          (V2Expr.boundAcc d (V2Expr.boundAcc f acc))))
    | .com i a _ _ _ j b c, acc =>
        i :: j :: V2Expr.boundAcc a (V2Expr.boundAcc b (V2Expr.boundAcc c acc))
    | .fhcom a _ _ _ j b c, acc | .hcom a _ _ _ j b c, acc =>
        j :: V2Expr.boundAcc a (V2Expr.boundAcc b (V2Expr.boundAcc c acc))
    | .coe i a _ _ b, acc | .coeSusp i a _ _ b, acc | .coeTrunc i a _ _ b, acc =>
        i :: V2Expr.boundAcc a (V2Expr.boundAcc b acc)
    | .coeId i a b c _ _ d, acc =>
        i :: V2Expr.boundAcc a (V2Expr.boundAcc b (V2Expr.boundAcc c (V2Expr.boundAcc d acc)))
    | .coeQuot i A x y R _ _ b, acc =>
        i :: x :: y :: V2Expr.boundAcc A (V2Expr.boundAcc R (V2Expr.boundAcc b acc))
    | .coePushout i a b c f g _ _ d, acc =>
        i :: V2Expr.boundAcc a (V2Expr.boundAcc b (V2Expr.boundAcc c
          (V2Expr.boundAcc f (V2Expr.boundAcc g (V2Expr.boundAcc d acc)))))
    | .emptyRec m? t, acc => V2OptMotive.boundAcc m? (V2Expr.boundAcc t acc)
    | .boolRec m? t u0 u1, acc =>
        V2OptMotive.boundAcc m? (V2Expr.boundAcc t (V2Expr.boundAcc u0 (V2Expr.boundAcc u1 acc)))
    | .natRec m? z k r s t, acc =>
        k :: r :: V2OptMotive.boundAcc m? (V2Expr.boundAcc z (V2Expr.boundAcc s (V2Expr.boundAcc t acc)))
    | .sumRec m? a u b w t, acc =>
        a :: b :: V2OptMotive.boundAcc m? (V2Expr.boundAcc u (V2Expr.boundAcc w (V2Expr.boundAcc t acc)))
    | .listRec m? z h t r c xs, acc =>
        h :: t :: r :: V2OptMotive.boundAcc m?
          (V2Expr.boundAcc z (V2Expr.boundAcc c (V2Expr.boundAcc xs acc)))
    | .s1Rec m? b i l sc, acc =>
        i :: V2OptMotive.boundAcc m? (V2Expr.boundAcc b (V2Expr.boundAcc l (V2Expr.boundAcc sc acc)))
    | .suspRec m? nT sT a i m sc, acc =>
        a :: i :: V2OptMotive.boundAcc m? (V2Expr.boundAcc nT
          (V2Expr.boundAcc sT (V2Expr.boundAcc m (V2Expr.boundAcc sc acc))))
    | .truncRec m? a f sq sc, acc =>
        a :: V2OptMotive.boundAcc m? (V2Expr.boundAcc f (V2Expr.boundAcc sq (V2Expr.boundAcc sc acc)))
    | .idRec y p C A a0 dT e, acc =>
        y :: p :: V2Expr.boundAcc C (V2Expr.boundAcc A
          (V2Expr.boundAcc a0 (V2Expr.boundAcc dT (V2Expr.boundAcc e acc))))
    | .quotRec m? a f eq tr sc, acc =>
        a :: V2OptMotive.boundAcc m? (V2Expr.boundAcc f
          (V2Expr.boundAcc eq (V2Expr.boundAcc tr (V2Expr.boundAcc sc acc))))
    | .pushoutRec m? a fl b fr c i fg sc, acc =>
        a :: b :: c :: i :: V2OptMotive.boundAcc m? (V2Expr.boundAcc fl
          (V2Expr.boundAcc fr (V2Expr.boundAcc fg (V2Expr.boundAcc sc acc))))
    | .letIn x ty? e body, acc =>
        x :: V2OptExpr.boundAcc ty? (V2Expr.boundAcc e (V2Expr.boundAcc body acc))
    | .matchExpr sc m? brs, acc =>
        V2Expr.boundAcc sc (V2OptMotive.boundAcc m? (V2Branches.boundAcc brs acc))
    | .byTactics tacs, acc => V2Tactics.boundAcc tacs acc
end

/-- Every name the declaration `d` binds: its level and term parameters, and every name its
    parameter types, its type and its body bind (`V2Expr.boundAcc`). -/
def v2DeclBoundNames (d : V2Decl) : List Name :=
  d.levelParams ++ d.params.foldr (fun p acc => p.name :: V2Expr.boundAcc p.ty acc)
    (V2Expr.boundAcc d.retTy (V2OptExpr.boundAcc d.body []))

end Feijoa.LSP
