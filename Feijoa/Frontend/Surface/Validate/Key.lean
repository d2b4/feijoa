import Feijoa.Frontend.Surface.AST

/-!
# A number made from what core and text say (`Feijoa.Frontend.Surface.Validate.Key`)

The matcher finds the answer to a question again by a number (`Validate/Check.lean`). It has to differ for most
questions that differ, or a definition with thousands of parts of one size takes quadratic time. So it is made
from everything that a term says: each function here takes a number `h` for what was read before, and mixes
in its argument. Left out are the names of binders and the universe levels of core, the levels at a name of the
text, what is inside `by`, and names after their first 64 letters. `Feijoa/Cost/MatcherSizes.lean` bounds the steps.
-/

namespace Feijoa.Frontend

/-- `h` with `n` mixed in, a number of 32 binary digits. The product fits in a machine word. -/
def mix (h n : Nat) : Nat := (h * 16777619 + n) % 4294967296

/-- `h` with the first `n` letters of a name. -/
def letters : Nat → Name → Nat → Nat
  | n + 1, c :: x, h => letters n x (mix h c.toNat)
  | _, _, h => h

def nameKey (x : Name) (h : Nat) : Nat := letters 64 x h

/-- `h` with the first `n` parts of the name of a module. -/
def modKey : Nat → ModName → Nat → Nat
  | n + 1, x :: m, h => modKey n m (nameKey x h)
  | _, _, h => h

def SLvl.key : SLvl → Nat → Nat
  | .nat n, h => mix h n
  | .var x, h => nameKey x h
  | l, h => mix h l.ctorIdx

def SDim.key : SDim → Nat → Nat
  | .var i, h => nameKey i h
  | r, h => mix h r.ctorIdx

def SCof.key : SCof → Nat → Nat
  | .eq r s, h => s.key (r.key h)
  | φ, h => mix h φ.ctorIdx

end Feijoa.Frontend

namespace Feijoa.Frontend.Surface

def SurfaceLeaf.key (k : SurfaceLeaf) (h : Nat) : Nat :=
  match k, mix h k.ctorIdx with
  | .natLit n, h => mix h n
  | .u l, h | .cEmpty l, h | .cUnit l, h | .cBool l, h | .cNat l, h | .cS1 l, h => l.key h
  | .cU l j, h => j.key (l.key h)
  | .loop r, h => r.key h
  | _, h => h

def SurfaceUnOp.key (op : SurfaceUnOp) (h : Nat) : Nat :=
  match op, mix h op.ctorIdx with
  | .papp r, h => r.key h
  | .idIn φ, h => φ.key h
  | _, h => h

def SurfaceBinOp.key (op : SurfaceBinOp) (h : Nat) : Nat :=
  match op, mix h op.ctorIdx with
  | .squash r, h => r.key h
  | _, h => h

namespace SurfaceExpr

mutual
  def keyOpt : Option SurfaceExpr → Nat → Nat
    | none, h => mix h 0
    | some e, h => e.key h
  termination_by structural e => e

  def keyMotive : Option (Name × SurfaceExpr) → Nat → Nat
    | none, h => mix h 0
    | some (x, e), h => e.key (nameKey x h)
  termination_by structural e => e

  def keyBranches : List (SurfacePat × SurfaceExpr) → Nat → Nat
    | [], h => h
    | (p, e) :: bs, h => keyBranches bs (e.key (mix h p.ctorIdx))
  termination_by structural e => e

  /-- `h` with an expression. -/
  def key (e : SurfaceExpr) (h : Nat) : Nat :=
    match e, mix h e.ctorIdx with
    | .leaf k, h => k.key h
    | .unOp op a, h => a.key (op.key h)
    | .binOp op a b, h => b.key (a.key (op.key h))
    | .var name _, h => nameKey name h
    | .qvar mod name _, h => nameKey name (modKey 8 mod h)
    | .noImpVar name _, h => nameKey name h
    | .noImpQVar mod name _, h => nameKey name (modKey 8 mod h)
    | .pi _ x A B, h => B.key (A.key (nameKey x h))
    | .sigma x A B, h => B.key (A.key (nameKey x h))
    | .pathP i A a0 a1, h => a1.key (a0.key (A.key (nameKey i h)))
    | .cPi x a b, h => b.key (a.key (nameKey x h))
    | .cSigma x a b, h => b.key (a.key (nameKey x h))
    | .cPathP i a a0 a1, h => a1.key (a0.key (a.key (nameKey i h)))
    | .id A a0 a1, h => a1.key (a0.key (A.key h))
    | .cId a a0 a1, h => a1.key (a0.key (a.key h))
    | .quot A x y R, h => R.key (nameKey y (nameKey x (A.key h)))
    | .cQuot a x y r, h => r.key (nameKey y (nameKey x (a.key h)))
    | .quotEq a0 a1 rel r, h => r.key (rel.key (a1.key (a0.key h)))
    | .quotTrunc x y p q r s, h => s.key (r.key (q.key (p.key (y.key (x.key h)))))
    | .pushout A B C f g, h => g.key (f.key (C.key (B.key (A.key h))))
    | .cPushout a b c f g, h => g.key (f.key (c.key (b.key (a.key h))))
    | .glueP f g c r, h => r.key (c.key (keyOpt g (keyOpt f h)))
    | .arrow A B, h => B.key (A.key h)
    | .prod A B, h => B.key (A.key h)
    | .path A a0 a1, h => a1.key (a0.key (A.key h))
    | .eqPath a0 a1, h => a1.key (a0.key h)
    | .lam x A body, h => body.key (keyOpt A (nameKey x h))
    | .app f u, h => u.key (f.key h)
    | .plam i body, h => body.key (nameKey i h)
    | .split φ t ψ u, h => u.key (ψ.key (t.key (φ.key h)))
    | .glue φ T e B, h => B.key (e.key (T.key (φ.key h)))
    | .cGlue φ t e b, h => b.key (e.key (t.key (φ.key h)))
    | .glueTm φ T e t B a, h => a.key (B.key (t.key (e.key (T.key (φ.key h)))))
    | .unglue φ e B g, h => g.key (B.key (e.key (φ.key h)))
    | .com i A r r' φ j t b, h => b.key (t.key (nameKey j (φ.key (r'.key (r.key (A.key (nameKey i h)))))))
    | .fhcom A r r' φ j t b, h => b.key (t.key (nameKey j (φ.key (r'.key (r.key (A.key h))))))
    | .coe i A r r' b, h => b.key (r'.key (r.key (A.key (nameKey i h))))
    | .coeTrunc i A r r' b, h => b.key (r'.key (r.key (A.key (nameKey i h))))
    | .coeId i A a0 a1 r r' b, h => b.key (r'.key (r.key (a1.key (a0.key (A.key (nameKey i h))))))
    | .coeQuot i A x y R r r' b, h => b.key (r'.key (r.key (R.key (nameKey y (nameKey x (A.key (nameKey i h)))))))
    | .coePushout i A B C f g r r' b, h => b.key (r'.key (r.key (g.key (f.key (C.key (B.key (A.key (nameKey i h))))))))
    | .hcom A r r' φ j t b, h => b.key (t.key (nameKey j (φ.key (r'.key (r.key (A.key h))))))
    | .emptyRec m t, h => t.key (keyMotive m h)
    | .boolRec m t u0 u1, h => u1.key (u0.key (t.key (keyMotive m h)))
    | .natRec m z k r s t, h => t.key (s.key (nameKey r (nameKey k (z.key (keyMotive m h)))))
    | .sumRec m a u b v t, h => t.key (v.key (nameKey b (u.key (nameKey a (keyMotive m h)))))
    | .listRec m z x y r c xs, h => xs.key (c.key (nameKey r (nameKey y (nameKey x (z.key (keyMotive m h))))))
    | .s1Rec m b i l sc, h => sc.key (l.key (nameKey i (b.key (keyMotive m h))))
    | .truncRec m a f sq sc, h => sc.key (sq.key (f.key (nameKey a (keyMotive m h))))
    | .idRec y p C A a0 d e, h => e.key (d.key (a0.key (A.key (C.key (nameKey p (nameKey y h))))))
    | .quotRec m a f eq tr sc, h => sc.key (tr.key (eq.key (f.key (nameKey a (keyMotive m h)))))
    | .pushoutRec m a fl b fr c i fg sc, h =>
        sc.key (fg.key (nameKey i (nameKey c (fr.key (nameKey b (fl.key (nameKey a (keyMotive m h))))))))
    | .proj e field, h => nameKey field (e.key h)
    | .letIn x ty e body, h => body.key (e.key (keyOpt ty (nameKey x h)))
    | .matchExpr e m bs, h => keyBranches bs (keyMotive m (e.key h))
    | .byTactics _, h => h
    | .hole _, h => h
  termination_by structural e
end

end SurfaceExpr

def EDim.key : EDim → Nat → Nat
  | .var i, h => mix h (i + 2)
  | r, h => mix h r.ctorIdx

def ECof.key : ECof → Nat → Nat
  | .eq r s, h => s.key (r.key h)
  | φ, h => mix h φ.ctorIdx

def ELeaf.key (k : ELeaf) (h : Nat) : Nat :=
  match k, mix h k.ctorIdx with
  | .natLit n, h => mix h n
  | .gvar _ x _, h => nameKey x h
  | _, h => h

mutual
  def ETm.keyList (ts : List ETm) (h : Nat) : Nat :=
    match ts with
    | [] => h
    | t :: ts => ETm.keyList ts (t.key h)
  termination_by structural ts

  /-- `h` with a term of core. -/
  def ETm.key (t : ETm) (h : Nat) : Nat :=
    match t, mix h t.ctorIdx with
    | .leaf k, h => k.key h
    | .unOp op a, h => a.key (mix h op.ctorIdx)
    | .binOp op a b, h => b.key (a.key (mix h op.ctorIdx))
    | .lvar idx, h => mix h idx
    | .loop r, h => r.key h
    | .squash x y r, h => r.key (y.key (x.key h))
    | .pi _ _ A B, h => B.key (A.key h)
    | .sigma _ A B, h => B.key (A.key h)
    | .pathP _ A a0 a1, h => a1.key (a0.key (A.key h))
    | .cPi _ a b, h => b.key (a.key h)
    | .cSigma _ a b, h => b.key (a.key h)
    | .cPathP _ a a0 a1, h => a1.key (a0.key (a.key h))
    | .id A a0 a1, h => a1.key (a0.key (A.key h))
    | .cId a a0 a1, h => a1.key (a0.key (a.key h))
    | .idIn φ p, h => p.key (φ.key h)
    | .quot A _ _ R, h => R.key (A.key h)
    | .cQuot a _ _ r, h => r.key (a.key h)
    | .quotEq a0 a1 rel r, h => r.key (rel.key (a1.key (a0.key h)))
    | .quotTrunc x y p q r s, h => s.key (r.key (q.key (p.key (y.key (x.key h)))))
    | .pushout A B C f g, h => g.key (f.key (C.key (B.key (A.key h))))
    | .cPushout a b c f g, h => g.key (f.key (c.key (b.key (a.key h))))
    | .glueP f g c r, h => r.key (c.key (g.key (f.key h)))
    | .lam _ A body, h => body.key (A.key h)
    | .plam _ body, h => body.key h
    | .papp p r, h => r.key (p.key h)
    | .split φ t ψ u, h => u.key (ψ.key (t.key (φ.key h)))
    | .glue φ T e B, h => B.key (e.key (T.key (φ.key h)))
    | .cGlue φ t e b, h => b.key (e.key (t.key (φ.key h)))
    | .glueTm φ T e t B a, h => a.key (B.key (t.key (e.key (T.key (φ.key h)))))
    | .unglue φ e B g, h => g.key (B.key (e.key (φ.key h)))
    | .com _ A r r' φ _ t b, h => b.key (t.key (φ.key (r'.key (r.key (A.key h)))))
    | .fhcom A r r' φ _ t b, h => b.key (t.key (φ.key (r'.key (r.key (A.key h)))))
    | .coe _ A r r' b, h => b.key (r'.key (r.key (A.key h)))
    | .coeTrunc _ A r r' b, h => b.key (r'.key (r.key (A.key h)))
    | .coeId _ A a0 a1 r r' b, h => b.key (r'.key (r.key (a1.key (a0.key (A.key h)))))
    | .coeQuot _ A _ _ R r r' b, h => b.key (r'.key (r.key (R.key (A.key h))))
    | .coePushout _ A B C f g r r' b, h => b.key (r'.key (r.key (g.key (f.key (C.key (B.key (A.key h)))))))
    | .hcom A r r' φ _ t b, h => b.key (t.key (φ.key (r'.key (r.key (A.key h)))))
    | .emptyRec _ C t, h => t.key (C.key h)
    | .boolRec _ C t u0 u1, h => u1.key (u0.key (t.key (C.key h)))
    | .natRec _ C z _ _ s t, h => t.key (s.key (z.key (C.key h)))
    | .sumRec _ C _ u _ v t, h => t.key (v.key (u.key (C.key h)))
    | .listRec _ C z _ _ _ c xs, h => xs.key (c.key (z.key (C.key h)))
    | .s1Rec _ C b _ l sc, h => sc.key (l.key (b.key (C.key h)))
    | .truncRec _ C _ f sq sc, h => sc.key (sq.key (f.key (C.key h)))
    | .idRec _ _ C A a0 d e, h => e.key (d.key (a0.key (A.key (C.key h))))
    | .quotRec _ C _ f eq tr sc, h => sc.key (tr.key (eq.key (f.key (C.key h))))
    | .pushoutRec _ M _ fl _ fr _ _ fg sc, h => sc.key (fg.key (fr.key (fl.key (M.key h))))
    | .emeta n _ ts, h => ETm.keyList ts (mix h n)
  termination_by structural t
end

end Feijoa.Frontend.Surface
