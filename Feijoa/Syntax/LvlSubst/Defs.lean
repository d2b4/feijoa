module

public import Feijoa.Syntax.Subst

@[expose] public section

namespace Feijoa.Syntax

/-! ## Level-Variable Scoping (`lvlScoped`) -/

mutual
  def Ty.lvlScoped {d n : Nat} (u : Nat) : Ty d n → Bool
    | .empty | .unit | .bool | .nat | .s1 => true
    | .sum A B => A.lvlScoped u && B.lvlScoped u
    | .pi A B => A.lvlScoped u && B.lvlScoped u
    | .sigma A B => A.lvlScoped u && B.lvlScoped u
    | .pathP A a0 a1 => A.lvlScoped u && a0.lvlScoped u && a1.lvlScoped u
    | .u l => l.inScope u
    | .el a => a.lvlScoped u
    | .glue _ T e B => T.lvlScoped u && e.lvlScoped u && B.lvlScoped u
    | .list A | .susp A | .trunc A => A.lvlScoped u
    | .id A a0 a1 => A.lvlScoped u && a0.lvlScoped u && a1.lvlScoped u
    | .quot A R => A.lvlScoped u && R.lvlScoped u
    | .pushout A B C f g => A.lvlScoped u && B.lvlScoped u && C.lvlScoped u && f.lvlScoped u && g.lvlScoped u

  def Tm.lvlScoped {d n : Nat} (u : Nat) : Tm d n → Bool
    | .var _ | .tt | .true | .false | .zero | .natLit _ | .abort | .nil | .base | .loop _
    | .north | .south => true
    | .const _ ls => ls.all (Lvl.inScope u)
    | .emptyRec C t => C.lvlScoped u && t.lvlScoped u
    | .boolRec C t u0 u1 => C.lvlScoped u && t.lvlScoped u && u0.lvlScoped u && u1.lvlScoped u
    | .succ t | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _
    | .lift t | .cList t | .merid t _ | .cSusp t | .inTrunc t | .cTrunc t | .quotIn t
    | .inlP t | .inrP t => t.lvlScoped u
    | .natRec C z s t => C.lvlScoped u && z.lvlScoped u && s.lvlScoped u && t.lvlScoped u
    | .sumRec C u0 v0 t => C.lvlScoped u && u0.lvlScoped u && v0.lvlScoped u && t.lvlScoped u
    | .lam A t => A.lvlScoped u && t.lvlScoped u
    | .app f a | .pair f a | .split _ f _ a | .cSum f a | .cPi f a | .cSigma f a
    | .cons f a | .squash f a _ | .cQuot f a => f.lvlScoped u && a.lvlScoped u
    | .com A _ _ _ t b => A.lvlScoped u && t.lvlScoped u && b.lvlScoped u
    | .fhcom A _ _ _ t b => A.lvlScoped u && t.lvlScoped u && b.lvlScoped u
    | .ann t A => t.lvlScoped u && A.lvlScoped u
    | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => l.inScope u
    | .cU l j => l.inScope u && j.inScope u
    | .cPathP a a0 a1 => a.lvlScoped u && a0.lvlScoped u && a1.lvlScoped u
    | .cGlue _ t e b => t.lvlScoped u && e.lvlScoped u && b.lvlScoped u
    | .glueTm _ T e B t a => T.lvlScoped u && e.lvlScoped u && B.lvlScoped u && t.lvlScoped u && a.lvlScoped u
    | .unglue _ e B g => e.lvlScoped u && B.lvlScoped u && g.lvlScoped u
    | .listRec C z c xs => C.lvlScoped u && z.lvlScoped u && c.lvlScoped u && xs.lvlScoped u
    | .s1Rec C b l x => C.lvlScoped u && b.lvlScoped u && l.lvlScoped u && x.lvlScoped u
    | .suspRec C nTerm sTerm m x =>
        C.lvlScoped u && nTerm.lvlScoped u && sTerm.lvlScoped u && m.lvlScoped u && x.lvlScoped u
    | .coeHit A _ _ b => A.lvlScoped u && b.lvlScoped u
    | .truncRec C f sq x => C.lvlScoped u && f.lvlScoped u && sq.lvlScoped u && x.lvlScoped u
    | .idIn _ p => p.lvlScoped u
    | .idRec A a0 C dTerm e =>
        A.lvlScoped u && a0.lvlScoped u && C.lvlScoped u && dTerm.lvlScoped u && e.lvlScoped u
    | .cId a a0 a1 => a.lvlScoped u && a0.lvlScoped u && a1.lvlScoped u
    | .quotEq a0 a1 rel _ | .glueP a0 a1 rel _ => a0.lvlScoped u && a1.lvlScoped u && rel.lvlScoped u
    | .quotTrunc x y p q _ _ => x.lvlScoped u && y.lvlScoped u && p.lvlScoped u && q.lvlScoped u
    | .quotRec C f eq tr x =>
        C.lvlScoped u && f.lvlScoped u && eq.lvlScoped u && tr.lvlScoped u && x.lvlScoped u
    | .pushoutRec M fl fr fg x =>
        M.lvlScoped u && fl.lvlScoped u && fr.lvlScoped u && fg.lvlScoped u && x.lvlScoped u
    | .cPushout a b c f g =>
        a.lvlScoped u && b.lvlScoped u && c.lvlScoped u && f.lvlScoped u && g.lvlScoped u
end

/-- Whether all universe levels in a declaration `d` are within `d.levelParams`. -/
def Decl.lvlScoped (d : Decl) : Bool :=
  d.ty.lvlScoped d.levelParams &&
    match d.kind with
    | .defDecl body => body.lvlScoped d.levelParams
    | .opaqueDecl body => body.lvlScoped d.levelParams
    | .axiomDecl => true

/-! ## Simultaneous Level Maps (`lmap`) & Instantiations (`lsubst`) -/

mutual
  def Ty.lmap {d n : Nat} (f : Nat → Lvl) : Ty d n → Ty d n
    | .empty => .empty
    | .unit => .unit
    | .bool => .bool
    | .nat => .nat
    | .sum A B => .sum (A.lmap f) (B.lmap f)
    | .pi A B => .pi (A.lmap f) (B.lmap f)
    | .sigma A B => .sigma (A.lmap f) (B.lmap f)
    | .pathP A a0 a1 => .pathP (A.lmap f) (a0.lmap f) (a1.lmap f)
    | .u l => .u (l.lmap f)
    | .el a => .el (a.lmap f)
    | .glue φ T e B => .glue φ (T.lmap f) (e.lmap f) (B.lmap f)
    | .list A => .list (A.lmap f)
    | .s1 => .s1
    | .susp A => .susp (A.lmap f)
    | .trunc A => .trunc (A.lmap f)
    | .id A a0 a1 => .id (A.lmap f) (a0.lmap f) (a1.lmap f)
    | .quot A R => .quot (A.lmap f) (R.lmap f)
    | .pushout A B C f0 g0 => .pushout (A.lmap f) (B.lmap f) (C.lmap f) (f0.lmap f) (g0.lmap f)

  def Tm.lmap {d n : Nat} (f : Nat → Lvl) : Tm d n → Tm d n
    | .var x => .var x
    | .const c ls => .const c (ls.map (Lvl.lmap f))
    | .emptyRec C t => .emptyRec (C.lmap f) (t.lmap f)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 => .boolRec (C.lmap f) (t.lmap f) (u0.lmap f) (u1.lmap f)
    | .zero => .zero
    | .natLit k => .natLit k
    | .succ t => .succ (t.lmap f)
    | .natRec C z s t => .natRec (C.lmap f) (z.lmap f) (s.lmap f) (t.lmap f)
    | .inl t => .inl (t.lmap f)
    | .inr t => .inr (t.lmap f)
    | .sumRec C u v t => .sumRec (C.lmap f) (u.lmap f) (v.lmap f) (t.lmap f)
    | .lam A t => .lam (A.lmap f) (t.lmap f)
    | .app fn a => .app (fn.lmap f) (a.lmap f)
    | .pair t u => .pair (t.lmap f) (u.lmap f)
    | .fst t => .fst (t.lmap f)
    | .snd t => .snd (t.lmap f)
    | .plam t => .plam (t.lmap f)
    | .papp p r => .papp (p.lmap f) r
    | .abort => .abort
    | .split φ t ψ u => .split φ (t.lmap f) ψ (u.lmap f)
    | .com A r r' φ t b => .com (A.lmap f) r r' φ (t.lmap f) (b.lmap f)
    | .fhcom A r r' φ t b => .fhcom (A.lmap f) r r' φ (t.lmap f) (b.lmap f)
    | .ann t A => .ann (t.lmap f) (A.lmap f)
    | .cEmpty l => .cEmpty (l.lmap f)
    | .cUnit l => .cUnit (l.lmap f)
    | .cBool l => .cBool (l.lmap f)
    | .cNat l => .cNat (l.lmap f)
    | .cU l j => .cU (l.lmap f) (j.lmap f)
    | .cSum a b => .cSum (a.lmap f) (b.lmap f)
    | .cPi a b => .cPi (a.lmap f) (b.lmap f)
    | .cSigma a b => .cSigma (a.lmap f) (b.lmap f)
    | .cPathP a a0 a1 => .cPathP (a.lmap f) (a0.lmap f) (a1.lmap f)
    | .cGlue φ t e b => .cGlue φ (t.lmap f) (e.lmap f) (b.lmap f)
    | .lift a => .lift (a.lmap f)
    | .glueTm φ T e B t a => .glueTm φ (T.lmap f) (e.lmap f) (B.lmap f) (t.lmap f) (a.lmap f)
    | .unglue φ e B g => .unglue φ (e.lmap f) (B.lmap f) (g.lmap f)
    | .nil => .nil
    | .cons h t => .cons (h.lmap f) (t.lmap f)
    | .listRec C z c xs => .listRec (C.lmap f) (z.lmap f) (c.lmap f) (xs.lmap f)
    | .cList a => .cList (a.lmap f)
    | .base => .base
    | .loop r => .loop r
    | .s1Rec C b l x => .s1Rec (C.lmap f) (b.lmap f) (l.lmap f) (x.lmap f)
    | .cS1 l => .cS1 (l.lmap f)
    | .north => .north
    | .south => .south
    | .merid a r => .merid (a.lmap f) r
    | .suspRec C nTerm sTerm m x =>
        .suspRec (C.lmap f) (nTerm.lmap f) (sTerm.lmap f) (m.lmap f) (x.lmap f)
    | .coeHit A r r' b => .coeHit (A.lmap f) r r' (b.lmap f)
    | .cSusp a => .cSusp (a.lmap f)
    | .inTrunc a => .inTrunc (a.lmap f)
    | .squash x y r => .squash (x.lmap f) (y.lmap f) r
    | .truncRec C fn sq x => .truncRec (C.lmap f) (fn.lmap f) (sq.lmap f) (x.lmap f)
    | .cTrunc a => .cTrunc (a.lmap f)
    | .idIn φ p => .idIn φ (p.lmap f)
    | .idRec A a0 C dTerm e =>
        .idRec (A.lmap f) (a0.lmap f) (C.lmap f) (dTerm.lmap f) (e.lmap f)
    | .cId a a0 a1 => .cId (a.lmap f) (a0.lmap f) (a1.lmap f)
    | .quotIn a => .quotIn (a.lmap f)
    | .quotEq a0 a1 rel r => .quotEq (a0.lmap f) (a1.lmap f) (rel.lmap f) r
    | .quotTrunc x y p q r s => .quotTrunc (x.lmap f) (y.lmap f) (p.lmap f) (q.lmap f) r s
    | .quotRec C fn eq tr x =>
        .quotRec (C.lmap f) (fn.lmap f) (eq.lmap f) (tr.lmap f) (x.lmap f)
    | .cQuot a r => .cQuot (a.lmap f) (r.lmap f)
    | .inlP a => .inlP (a.lmap f)
    | .inrP b => .inrP (b.lmap f)
    | .glueP f0 g0 c r => .glueP (f0.lmap f) (g0.lmap f) (c.lmap f) r
    | .pushoutRec M fl fr fg x =>
        .pushoutRec (M.lmap f) (fl.lmap f) (fr.lmap f) (fg.lmap f) (x.lmap f)
    | .cPushout a b c f0 g0 =>
        .cPushout (a.lmap f) (b.lmap f) (c.lmap f) (f0.lmap f) (g0.lmap f)
end

abbrev Ty.lsubst {d n : Nat} (ls : List Lvl) (A : Ty d n) : Ty d n :=
  A.lmap (fun i => ls.getD i .zero)

abbrev Tm.lsubst {d n : Nat} (ls : List Lvl) (t : Tm d n) : Tm d n :=
  t.lmap (fun i => ls.getD i .zero)

def Ctx.lmap {d : Nat} (f : Nat → Lvl) : ∀ {n : Nat}, Ctx d n → Ctx d n
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => .snoc (Γ.lmap f) (A.lmap f)

abbrev Ctx.lsubst {d n : Nat} (ls : List Lvl) (Γ : Ctx d n) : Ctx d n :=
  Γ.lmap (fun i => ls.getD i .zero)

def TSub.lmap {d m n : Nat} (f : Nat → Lvl) (γ : TSub d m n) : TSub d m n :=
  fun x => (γ x).lmap f


end Feijoa.Syntax
