module

public import Feijoa.Syntax.SubstLaws
public import Feijoa.Syntax.LvlSubst

@[expose] public section

/-!
# Renumbering constants (`cmap`)

`A.cmap f` replaces every constant number `c` in `A` by `f c`, and changes nothing else. A module
that is checked on its own numbers its imports' declarations differently from the library it is
joined to, and `cmap` is the map between the two. This file shows that renumbering commutes with
every substitution and with the terms that the reduction rules build (`*Reduct`).
`Feijoa.Rules.Stability.CMap` uses this to show that renumbering preserves typing.
-/

namespace Feijoa.Syntax

/-! ## The map -/

mutual
  def Ty.cmap {d n : Nat} (f : DeclId → DeclId) : Ty d n → Ty d n
    | .empty => .empty
    | .unit => .unit
    | .bool => .bool
    | .nat => .nat
    | .sum A B => .sum (A.cmap f) (B.cmap f)
    | .pi A B => .pi (A.cmap f) (B.cmap f)
    | .sigma A B => .sigma (A.cmap f) (B.cmap f)
    | .pathP A a0 a1 => .pathP (A.cmap f) (a0.cmap f) (a1.cmap f)
    | .u l => .u l
    | .el a => .el (a.cmap f)
    | .glue φ T e B => .glue φ (T.cmap f) (e.cmap f) (B.cmap f)
    | .list A => .list (A.cmap f)
    | .s1 => .s1
    | .susp A => .susp (A.cmap f)
    | .trunc A => .trunc (A.cmap f)
    | .id A a0 a1 => .id (A.cmap f) (a0.cmap f) (a1.cmap f)
    | .quot A R => .quot (A.cmap f) (R.cmap f)
    | .pushout A B C f0 g0 => .pushout (A.cmap f) (B.cmap f) (C.cmap f) (f0.cmap f) (g0.cmap f)

  def Tm.cmap {d n : Nat} (f : DeclId → DeclId) : Tm d n → Tm d n
    | .var x => .var x
    | .const c ls => .const (f c) ls
    | .emptyRec C t => .emptyRec (C.cmap f) (t.cmap f)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 => .boolRec (C.cmap f) (t.cmap f) (u0.cmap f) (u1.cmap f)
    | .zero => .zero
    | .natLit k => .natLit k
    | .succ t => .succ (t.cmap f)
    | .natRec C z s t => .natRec (C.cmap f) (z.cmap f) (s.cmap f) (t.cmap f)
    | .inl t => .inl (t.cmap f)
    | .inr t => .inr (t.cmap f)
    | .sumRec C u v t => .sumRec (C.cmap f) (u.cmap f) (v.cmap f) (t.cmap f)
    | .lam A t => .lam (A.cmap f) (t.cmap f)
    | .app fn a => .app (fn.cmap f) (a.cmap f)
    | .pair t u => .pair (t.cmap f) (u.cmap f)
    | .fst t => .fst (t.cmap f)
    | .snd t => .snd (t.cmap f)
    | .plam t => .plam (t.cmap f)
    | .papp p r => .papp (p.cmap f) r
    | .abort => .abort
    | .split φ t ψ u => .split φ (t.cmap f) ψ (u.cmap f)
    | .com A r r' φ t b => .com (A.cmap f) r r' φ (t.cmap f) (b.cmap f)
    | .fhcom A r r' φ t b => .fhcom (A.cmap f) r r' φ (t.cmap f) (b.cmap f)
    | .ann t A => .ann (t.cmap f) (A.cmap f)
    | .cEmpty l => .cEmpty l
    | .cUnit l => .cUnit l
    | .cBool l => .cBool l
    | .cNat l => .cNat l
    | .cU l j => .cU l j
    | .cSum a b => .cSum (a.cmap f) (b.cmap f)
    | .cPi a b => .cPi (a.cmap f) (b.cmap f)
    | .cSigma a b => .cSigma (a.cmap f) (b.cmap f)
    | .cPathP a a0 a1 => .cPathP (a.cmap f) (a0.cmap f) (a1.cmap f)
    | .cGlue φ t e b => .cGlue φ (t.cmap f) (e.cmap f) (b.cmap f)
    | .lift a => .lift (a.cmap f)
    | .glueTm φ T e B t a => .glueTm φ (T.cmap f) (e.cmap f) (B.cmap f) (t.cmap f) (a.cmap f)
    | .unglue φ e B g => .unglue φ (e.cmap f) (B.cmap f) (g.cmap f)
    | .nil => .nil
    | .cons h t => .cons (h.cmap f) (t.cmap f)
    | .listRec C z c xs => .listRec (C.cmap f) (z.cmap f) (c.cmap f) (xs.cmap f)
    | .cList a => .cList (a.cmap f)
    | .base => .base
    | .loop r => .loop r
    | .s1Rec C b l x => .s1Rec (C.cmap f) (b.cmap f) (l.cmap f) (x.cmap f)
    | .cS1 l => .cS1 l
    | .north => .north
    | .south => .south
    | .merid a r => .merid (a.cmap f) r
    | .suspRec C nTerm sTerm m x =>
        .suspRec (C.cmap f) (nTerm.cmap f) (sTerm.cmap f) (m.cmap f) (x.cmap f)
    | .coeHit A r r' b => .coeHit (A.cmap f) r r' (b.cmap f)
    | .cSusp a => .cSusp (a.cmap f)
    | .inTrunc a => .inTrunc (a.cmap f)
    | .squash x y r => .squash (x.cmap f) (y.cmap f) r
    | .truncRec C fn sq x => .truncRec (C.cmap f) (fn.cmap f) (sq.cmap f) (x.cmap f)
    | .cTrunc a => .cTrunc (a.cmap f)
    | .idIn φ p => .idIn φ (p.cmap f)
    | .idRec A a0 C dTerm e =>
        .idRec (A.cmap f) (a0.cmap f) (C.cmap f) (dTerm.cmap f) (e.cmap f)
    | .cId a a0 a1 => .cId (a.cmap f) (a0.cmap f) (a1.cmap f)
    | .quotIn a => .quotIn (a.cmap f)
    | .quotEq a0 a1 rel r => .quotEq (a0.cmap f) (a1.cmap f) (rel.cmap f) r
    | .quotTrunc x y p q r s => .quotTrunc (x.cmap f) (y.cmap f) (p.cmap f) (q.cmap f) r s
    | .quotRec C fn eq tr x =>
        .quotRec (C.cmap f) (fn.cmap f) (eq.cmap f) (tr.cmap f) (x.cmap f)
    | .cQuot a r => .cQuot (a.cmap f) (r.cmap f)
    | .inlP a => .inlP (a.cmap f)
    | .inrP b => .inrP (b.cmap f)
    | .glueP f0 g0 c r => .glueP (f0.cmap f) (g0.cmap f) (c.cmap f) r
    | .pushoutRec M fl fr fg x =>
        .pushoutRec (M.cmap f) (fl.cmap f) (fr.cmap f) (fg.cmap f) (x.cmap f)
    | .cPushout a b c f0 g0 =>
        .cPushout (a.cmap f) (b.cmap f) (c.cmap f) (f0.cmap f) (g0.cmap f)
end

def Ctx.cmap {d : Nat} (f : DeclId → DeclId) : ∀ {n : Nat}, Ctx d n → Ctx d n
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => .snoc (Γ.cmap f) (A.cmap f)

def TSub.cmap {d m n : Nat} (f : DeclId → DeclId) (γ : TSub d m n) : TSub d m n :=
  fun x => (γ x).cmap f

/-! ## Commutation with dimension and term substitution -/

mutual
  theorem Ty.dsubst_cmap_comm {k d n : Nat} (σ : DSub k d) (f : DeclId → DeclId) :
      (A : Ty d n) → (A.cmap f).dsubst σ = (A.dsubst σ).cmap f
    | .empty | .unit | .bool | .nat | .s1 | .u _ => rfl
    | .sum A B => by simp only [Ty.cmap, Ty.dsubst, A.dsubst_cmap_comm, B.dsubst_cmap_comm]
    | .pi A B => by simp only [Ty.cmap, Ty.dsubst, A.dsubst_cmap_comm, B.dsubst_cmap_comm]
    | .sigma A B => by simp only [Ty.cmap, Ty.dsubst, A.dsubst_cmap_comm, B.dsubst_cmap_comm]
    | .pathP A a0 a1 => by
        simp only [Ty.cmap, Ty.dsubst, A.dsubst_cmap_comm, a0.dsubst_cmap_comm, a1.dsubst_cmap_comm]
    | .el a => by simp only [Ty.cmap, Ty.dsubst, a.dsubst_cmap_comm]
    | .glue _ T e B => by
        simp only [Ty.cmap, Ty.dsubst, T.dsubst_cmap_comm, e.dsubst_cmap_comm, B.dsubst_cmap_comm]
    | .list A | .susp A | .trunc A => by simp only [Ty.cmap, Ty.dsubst, A.dsubst_cmap_comm]
    | .id A a0 a1 => by
        simp only [Ty.cmap, Ty.dsubst, A.dsubst_cmap_comm, a0.dsubst_cmap_comm, a1.dsubst_cmap_comm]
    | .quot A R => by simp only [Ty.cmap, Ty.dsubst, A.dsubst_cmap_comm, R.dsubst_cmap_comm]
    | .pushout A B C f0 g0 => by
        simp only [Ty.cmap, Ty.dsubst, A.dsubst_cmap_comm, B.dsubst_cmap_comm, C.dsubst_cmap_comm,
          f0.dsubst_cmap_comm, g0.dsubst_cmap_comm]

  theorem Tm.dsubst_cmap_comm {k d n : Nat} (σ : DSub k d) (f : DeclId → DeclId) :
      (t : Tm d n) → (t.cmap f).dsubst σ = (t.dsubst σ).cmap f
    | .var _ | .const _ _ | .tt | .true | .false | .zero | .natLit _ | .abort | .nil | .base | .loop _
    | .north | .south | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .cS1 _ => rfl
    | .emptyRec C t => by simp only [Tm.cmap, Tm.dsubst, C.dsubst_cmap_comm, t.dsubst_cmap_comm]
    | .boolRec C t u0 u1 => by
        simp only [Tm.cmap, Tm.dsubst, C.dsubst_cmap_comm, t.dsubst_cmap_comm,
          u0.dsubst_cmap_comm, u1.dsubst_cmap_comm]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _
    | .lift t | .cList t | .merid t _ | .cSusp t | .inTrunc t | .cTrunc t | .quotIn t
    | .inlP t | .inrP t => by
        simp only [Tm.cmap, Tm.dsubst, t.dsubst_cmap_comm]
    | .natRec C z s t => by
        simp only [Tm.cmap, Tm.dsubst, C.dsubst_cmap_comm, z.dsubst_cmap_comm,
          s.dsubst_cmap_comm, t.dsubst_cmap_comm]
    | .sumRec C u v t => by
        simp only [Tm.cmap, Tm.dsubst, C.dsubst_cmap_comm, u.dsubst_cmap_comm,
          v.dsubst_cmap_comm, t.dsubst_cmap_comm]
    | .lam A t => by simp only [Tm.cmap, Tm.dsubst, A.dsubst_cmap_comm, t.dsubst_cmap_comm]
    | .app fn u | .pair fn u | .split _ fn _ u | .cSum fn u | .cPi fn u | .cSigma fn u
    | .cons fn u | .squash fn u _ | .cQuot fn u => by
        simp only [Tm.cmap, Tm.dsubst, fn.dsubst_cmap_comm, u.dsubst_cmap_comm]
    | .com A _ _ _ t b | .fhcom A _ _ _ t b => by
        simp only [Tm.cmap, Tm.dsubst, A.dsubst_cmap_comm, t.dsubst_cmap_comm, b.dsubst_cmap_comm]
    | .ann t A => by simp only [Tm.cmap, Tm.dsubst, t.dsubst_cmap_comm, A.dsubst_cmap_comm]
    | .cPathP a a0 a1 => by
        simp only [Tm.cmap, Tm.dsubst, a.dsubst_cmap_comm, a0.dsubst_cmap_comm, a1.dsubst_cmap_comm]
    | .cGlue _ t e b => by
        simp only [Tm.cmap, Tm.dsubst, t.dsubst_cmap_comm, e.dsubst_cmap_comm, b.dsubst_cmap_comm]
    | .glueTm _ T e B t a => by
        simp only [Tm.cmap, Tm.dsubst, T.dsubst_cmap_comm, e.dsubst_cmap_comm, B.dsubst_cmap_comm,
          t.dsubst_cmap_comm, a.dsubst_cmap_comm]
    | .unglue _ e B g => by
        simp only [Tm.cmap, Tm.dsubst, e.dsubst_cmap_comm, B.dsubst_cmap_comm, g.dsubst_cmap_comm]
    | .listRec C z c xs => by
        simp only [Tm.cmap, Tm.dsubst, C.dsubst_cmap_comm, z.dsubst_cmap_comm,
          c.dsubst_cmap_comm, xs.dsubst_cmap_comm]
    | .s1Rec C b l x => by
        simp only [Tm.cmap, Tm.dsubst, C.dsubst_cmap_comm, b.dsubst_cmap_comm,
          l.dsubst_cmap_comm, x.dsubst_cmap_comm]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.cmap, Tm.dsubst, C.dsubst_cmap_comm, nTerm.dsubst_cmap_comm,
          sTerm.dsubst_cmap_comm, m.dsubst_cmap_comm, x.dsubst_cmap_comm]
    | .coeHit A _ _ b => by
        simp only [Tm.cmap, Tm.dsubst, A.dsubst_cmap_comm, b.dsubst_cmap_comm]
    | .truncRec C fn sq x => by
        simp only [Tm.cmap, Tm.dsubst, C.dsubst_cmap_comm, fn.dsubst_cmap_comm,
          sq.dsubst_cmap_comm, x.dsubst_cmap_comm]
    | .idIn _ p => by simp only [Tm.cmap, Tm.dsubst, p.dsubst_cmap_comm]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.cmap, Tm.dsubst, A.dsubst_cmap_comm, a0.dsubst_cmap_comm, C.dsubst_cmap_comm,
          dTerm.dsubst_cmap_comm, e.dsubst_cmap_comm]
    | .cId a a0 a1 => by
        simp only [Tm.cmap, Tm.dsubst, a.dsubst_cmap_comm, a0.dsubst_cmap_comm, a1.dsubst_cmap_comm]
    | .quotEq a0 a1 rel _ | .glueP a0 a1 rel _ => by
        simp only [Tm.cmap, Tm.dsubst, a0.dsubst_cmap_comm, a1.dsubst_cmap_comm, rel.dsubst_cmap_comm]
    | .quotTrunc x y p q _ _ => by
        simp only [Tm.cmap, Tm.dsubst, x.dsubst_cmap_comm, y.dsubst_cmap_comm,
          p.dsubst_cmap_comm, q.dsubst_cmap_comm]
    | .quotRec C fn eq tr x => by
        simp only [Tm.cmap, Tm.dsubst, C.dsubst_cmap_comm, fn.dsubst_cmap_comm,
          eq.dsubst_cmap_comm, tr.dsubst_cmap_comm, x.dsubst_cmap_comm]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.cmap, Tm.dsubst, M.dsubst_cmap_comm, fl.dsubst_cmap_comm, fr.dsubst_cmap_comm,
          fg.dsubst_cmap_comm, x.dsubst_cmap_comm]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.cmap, Tm.dsubst, a.dsubst_cmap_comm, b.dsubst_cmap_comm, c.dsubst_cmap_comm,
          f0.dsubst_cmap_comm, g0.dsubst_cmap_comm]
end

mutual
  theorem Ty.tren_cmap_comm {d m n : Nat} (ρ : TRen m n) (f : DeclId → DeclId) :
      (A : Ty d n) → (A.cmap f).tren ρ = (A.tren ρ).cmap f
    | .empty | .unit | .bool | .nat | .s1 | .u _ => rfl
    | .sum A B => by simp only [Ty.cmap, Ty.tren, A.tren_cmap_comm, B.tren_cmap_comm]
    | .pi A B => by simp only [Ty.cmap, Ty.tren, A.tren_cmap_comm, B.tren_cmap_comm]
    | .sigma A B => by simp only [Ty.cmap, Ty.tren, A.tren_cmap_comm, B.tren_cmap_comm]
    | .pathP A a0 a1 => by
        simp only [Ty.cmap, Ty.tren, A.tren_cmap_comm, a0.tren_cmap_comm, a1.tren_cmap_comm]
    | .el a => by simp only [Ty.cmap, Ty.tren, a.tren_cmap_comm]
    | .glue _ T e B => by
        simp only [Ty.cmap, Ty.tren, T.tren_cmap_comm, e.tren_cmap_comm, B.tren_cmap_comm]
    | .list A | .susp A | .trunc A => by simp only [Ty.cmap, Ty.tren, A.tren_cmap_comm]
    | .id A a0 a1 => by
        simp only [Ty.cmap, Ty.tren, A.tren_cmap_comm, a0.tren_cmap_comm, a1.tren_cmap_comm]
    | .quot A R => by simp only [Ty.cmap, Ty.tren, A.tren_cmap_comm, R.tren_cmap_comm]
    | .pushout A B C f0 g0 => by
        simp only [Ty.cmap, Ty.tren, A.tren_cmap_comm, B.tren_cmap_comm, C.tren_cmap_comm,
          f0.tren_cmap_comm, g0.tren_cmap_comm]

  theorem Tm.tren_cmap_comm {d m n : Nat} (ρ : TRen m n) (f : DeclId → DeclId) :
      (t : Tm d n) → (t.cmap f).tren ρ = (t.tren ρ).cmap f
    | .var _ | .const _ _ | .tt | .true | .false | .zero | .natLit _ | .abort | .nil | .base | .loop _
    | .north | .south | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .cS1 _ => rfl
    | .emptyRec C t => by simp only [Tm.cmap, Tm.tren, C.tren_cmap_comm, t.tren_cmap_comm]
    | .boolRec C t u0 u1 => by
        simp only [Tm.cmap, Tm.tren, C.tren_cmap_comm, t.tren_cmap_comm,
          u0.tren_cmap_comm, u1.tren_cmap_comm]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _
    | .lift t | .cList t | .merid t _ | .cSusp t | .inTrunc t | .cTrunc t | .quotIn t
    | .inlP t | .inrP t => by
        simp only [Tm.cmap, Tm.tren, t.tren_cmap_comm]
    | .natRec C z s t => by
        simp only [Tm.cmap, Tm.tren, C.tren_cmap_comm, z.tren_cmap_comm,
          s.tren_cmap_comm, t.tren_cmap_comm]
    | .sumRec C u v t => by
        simp only [Tm.cmap, Tm.tren, C.tren_cmap_comm, u.tren_cmap_comm,
          v.tren_cmap_comm, t.tren_cmap_comm]
    | .lam A t => by simp only [Tm.cmap, Tm.tren, A.tren_cmap_comm, t.tren_cmap_comm]
    | .app fn u | .pair fn u | .split _ fn _ u | .cSum fn u | .cPi fn u | .cSigma fn u
    | .cons fn u | .squash fn u _ | .cQuot fn u => by
        simp only [Tm.cmap, Tm.tren, fn.tren_cmap_comm, u.tren_cmap_comm]
    | .com A _ _ _ t b | .fhcom A _ _ _ t b => by
        simp only [Tm.cmap, Tm.tren, A.tren_cmap_comm, t.tren_cmap_comm, b.tren_cmap_comm]
    | .ann t A => by simp only [Tm.cmap, Tm.tren, t.tren_cmap_comm, A.tren_cmap_comm]
    | .cPathP a a0 a1 => by
        simp only [Tm.cmap, Tm.tren, a.tren_cmap_comm, a0.tren_cmap_comm, a1.tren_cmap_comm]
    | .cGlue _ t e b => by
        simp only [Tm.cmap, Tm.tren, t.tren_cmap_comm, e.tren_cmap_comm, b.tren_cmap_comm]
    | .glueTm _ T e B t a => by
        simp only [Tm.cmap, Tm.tren, T.tren_cmap_comm, e.tren_cmap_comm, B.tren_cmap_comm,
          t.tren_cmap_comm, a.tren_cmap_comm]
    | .unglue _ e B g => by
        simp only [Tm.cmap, Tm.tren, e.tren_cmap_comm, B.tren_cmap_comm, g.tren_cmap_comm]
    | .listRec C z c xs => by
        simp only [Tm.cmap, Tm.tren, C.tren_cmap_comm, z.tren_cmap_comm,
          c.tren_cmap_comm, xs.tren_cmap_comm]
    | .s1Rec C b l x => by
        simp only [Tm.cmap, Tm.tren, C.tren_cmap_comm, b.tren_cmap_comm,
          l.tren_cmap_comm, x.tren_cmap_comm]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.cmap, Tm.tren, C.tren_cmap_comm, nTerm.tren_cmap_comm,
          sTerm.tren_cmap_comm, m.tren_cmap_comm, x.tren_cmap_comm]
    | .coeHit A _ _ b => by
        simp only [Tm.cmap, Tm.tren, A.tren_cmap_comm, b.tren_cmap_comm]
    | .truncRec C fn sq x => by
        simp only [Tm.cmap, Tm.tren, C.tren_cmap_comm, fn.tren_cmap_comm,
          sq.tren_cmap_comm, x.tren_cmap_comm]
    | .idIn _ p => by simp only [Tm.cmap, Tm.tren, p.tren_cmap_comm]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.cmap, Tm.tren, A.tren_cmap_comm, a0.tren_cmap_comm, C.tren_cmap_comm,
          dTerm.tren_cmap_comm, e.tren_cmap_comm]
    | .cId a a0 a1 => by
        simp only [Tm.cmap, Tm.tren, a.tren_cmap_comm, a0.tren_cmap_comm, a1.tren_cmap_comm]
    | .quotEq a0 a1 rel _ | .glueP a0 a1 rel _ => by
        simp only [Tm.cmap, Tm.tren, a0.tren_cmap_comm, a1.tren_cmap_comm, rel.tren_cmap_comm]
    | .quotTrunc x y p q _ _ => by
        simp only [Tm.cmap, Tm.tren, x.tren_cmap_comm, y.tren_cmap_comm,
          p.tren_cmap_comm, q.tren_cmap_comm]
    | .quotRec C fn eq tr x => by
        simp only [Tm.cmap, Tm.tren, C.tren_cmap_comm, fn.tren_cmap_comm,
          eq.tren_cmap_comm, tr.tren_cmap_comm, x.tren_cmap_comm]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.cmap, Tm.tren, M.tren_cmap_comm, fl.tren_cmap_comm, fr.tren_cmap_comm,
          fg.tren_cmap_comm, x.tren_cmap_comm]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.cmap, Tm.tren, a.tren_cmap_comm, b.tren_cmap_comm, c.tren_cmap_comm,
          f0.tren_cmap_comm, g0.tren_cmap_comm]
end

theorem TSub.cmap_lift {d m n : Nat} (f : DeclId → DeclId) (γ : TSub d m n) :
    TSub.cmap f (TSub.lift γ) = TSub.lift (TSub.cmap f γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.cmap, TSub.lift, Fin.cases_succ, Tm.tren_cmap_comm]

theorem TSub.cmap_lift2 {d m n : Nat} (f : DeclId → DeclId) (γ : TSub d m n) :
    TSub.cmap f (TSub.lift2 γ) = TSub.lift2 (TSub.cmap f γ) := by
  simp only [TSub.lift2, TSub.cmap_lift]

theorem TSub.cmap_lift3 {d m n : Nat} (f : DeclId → DeclId) (γ : TSub d m n) :
    TSub.cmap f (TSub.lift3 γ) = TSub.lift3 (TSub.cmap f γ) := by
  simp only [TSub.lift3, TSub.cmap_lift, TSub.cmap_lift2]

theorem TSub.cmap_dshift {d m n : Nat} (f : DeclId → DeclId) (γ : TSub d m n) :
    TSub.cmap f (TSub.dshift γ) = TSub.dshift (TSub.cmap f γ) := by
  funext x
  simp only [TSub.cmap, TSub.dshift, TSub.dsubst, Tm.dsubst_cmap_comm]

mutual
  theorem Ty.tsubst_cmap_comm {d m n : Nat} (γ : TSub d m n) (f : DeclId → DeclId) :
      (A : Ty d n) → (A.cmap f).tsubst (TSub.cmap f γ) = (A.tsubst γ).cmap f
    | .empty | .unit | .bool | .nat | .s1 | .u _ => rfl
    | .sum A B => by simp only [Ty.cmap, Ty.tsubst, A.tsubst_cmap_comm, B.tsubst_cmap_comm]
    | .pi A B => by
        simp only [Ty.cmap, Ty.tsubst, A.tsubst_cmap_comm, ← TSub.cmap_lift, B.tsubst_cmap_comm]
    | .sigma A B => by
        simp only [Ty.cmap, Ty.tsubst, A.tsubst_cmap_comm, ← TSub.cmap_lift, B.tsubst_cmap_comm]
    | .pathP A a0 a1 => by
        simp only [Ty.cmap, Ty.tsubst, ← TSub.cmap_dshift, A.tsubst_cmap_comm,
          a0.tsubst_cmap_comm, a1.tsubst_cmap_comm]
    | .el a => by simp only [Ty.cmap, Ty.tsubst, a.tsubst_cmap_comm]
    | .glue _ T e B => by
        simp only [Ty.cmap, Ty.tsubst, T.tsubst_cmap_comm, e.tsubst_cmap_comm, B.tsubst_cmap_comm]
    | .list A | .susp A | .trunc A => by simp only [Ty.cmap, Ty.tsubst, A.tsubst_cmap_comm]
    | .id A a0 a1 => by
        simp only [Ty.cmap, Ty.tsubst, A.tsubst_cmap_comm, a0.tsubst_cmap_comm, a1.tsubst_cmap_comm]
    | .quot A R => by
        simp only [Ty.cmap, Ty.tsubst, ← TSub.cmap_lift2, A.tsubst_cmap_comm, R.tsubst_cmap_comm]
    | .pushout A B C f0 g0 => by
        simp only [Ty.cmap, Ty.tsubst, A.tsubst_cmap_comm, B.tsubst_cmap_comm, C.tsubst_cmap_comm,
          f0.tsubst_cmap_comm, g0.tsubst_cmap_comm]

  theorem Tm.tsubst_cmap_comm {d m n : Nat} (γ : TSub d m n) (f : DeclId → DeclId) :
      (t : Tm d n) → (t.cmap f).tsubst (TSub.cmap f γ) = (t.tsubst γ).cmap f
    | .var _ => rfl
    | .const _ _ | .tt | .true | .false | .zero | .natLit _ | .abort | .nil | .base | .loop _
    | .north | .south | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .cS1 _ => rfl
    | .emptyRec C t => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift, C.tsubst_cmap_comm, t.tsubst_cmap_comm]
    | .boolRec C t u0 u1 => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift, C.tsubst_cmap_comm, t.tsubst_cmap_comm,
          u0.tsubst_cmap_comm, u1.tsubst_cmap_comm]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .papp t _
    | .lift t | .cList t | .merid t _ | .cSusp t | .inTrunc t | .cTrunc t | .quotIn t
    | .inlP t | .inrP t => by
        simp only [Tm.cmap, Tm.tsubst, t.tsubst_cmap_comm]
    | .plam t => by simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_dshift, t.tsubst_cmap_comm]
    | .natRec C z s t => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift, ← TSub.cmap_lift2,
          C.tsubst_cmap_comm, z.tsubst_cmap_comm, s.tsubst_cmap_comm, t.tsubst_cmap_comm]
    | .sumRec C u v t => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift,
          C.tsubst_cmap_comm, u.tsubst_cmap_comm, v.tsubst_cmap_comm, t.tsubst_cmap_comm]
    | .lam A t => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift, A.tsubst_cmap_comm, t.tsubst_cmap_comm]
    | .app fn u | .pair fn u | .split _ fn _ u | .cSum fn u | .cons fn u | .squash fn u _ => by
        simp only [Tm.cmap, Tm.tsubst, fn.tsubst_cmap_comm, u.tsubst_cmap_comm]
    | .cPi a b | .cSigma a b => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift, a.tsubst_cmap_comm, b.tsubst_cmap_comm]
    | .com A _ _ _ t b => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_dshift,
          A.tsubst_cmap_comm, t.tsubst_cmap_comm, b.tsubst_cmap_comm]
    | .fhcom A _ _ _ t b => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_dshift,
          A.tsubst_cmap_comm, t.tsubst_cmap_comm, b.tsubst_cmap_comm]
    | .ann t A => by simp only [Tm.cmap, Tm.tsubst, t.tsubst_cmap_comm, A.tsubst_cmap_comm]
    | .cPathP a a0 a1 => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_dshift,
          a.tsubst_cmap_comm, a0.tsubst_cmap_comm, a1.tsubst_cmap_comm]
    | .cGlue _ t e b => by
        simp only [Tm.cmap, Tm.tsubst, t.tsubst_cmap_comm, e.tsubst_cmap_comm, b.tsubst_cmap_comm]
    | .glueTm _ T e B t a => by
        simp only [Tm.cmap, Tm.tsubst, T.tsubst_cmap_comm, e.tsubst_cmap_comm, B.tsubst_cmap_comm,
          t.tsubst_cmap_comm, a.tsubst_cmap_comm]
    | .unglue _ e B g => by
        simp only [Tm.cmap, Tm.tsubst, e.tsubst_cmap_comm, B.tsubst_cmap_comm, g.tsubst_cmap_comm]
    | .listRec C z c xs => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift, ← TSub.cmap_lift3,
          C.tsubst_cmap_comm, z.tsubst_cmap_comm, c.tsubst_cmap_comm, xs.tsubst_cmap_comm]
    | .s1Rec C b l x => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift, ← TSub.cmap_dshift,
          C.tsubst_cmap_comm, b.tsubst_cmap_comm, l.tsubst_cmap_comm, x.tsubst_cmap_comm]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift, ← TSub.cmap_dshift,
          C.tsubst_cmap_comm, nTerm.tsubst_cmap_comm, sTerm.tsubst_cmap_comm,
          m.tsubst_cmap_comm, x.tsubst_cmap_comm]
    | .coeHit A _ _ b => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_dshift, A.tsubst_cmap_comm, b.tsubst_cmap_comm]
    | .truncRec C fn sq x => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift,
          C.tsubst_cmap_comm, fn.tsubst_cmap_comm, sq.tsubst_cmap_comm, x.tsubst_cmap_comm]
    | .idIn _ p => by simp only [Tm.cmap, Tm.tsubst, p.tsubst_cmap_comm]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift2, A.tsubst_cmap_comm, a0.tsubst_cmap_comm,
          C.tsubst_cmap_comm, dTerm.tsubst_cmap_comm, e.tsubst_cmap_comm]
    | .cId a a0 a1 => by
        simp only [Tm.cmap, Tm.tsubst, a.tsubst_cmap_comm, a0.tsubst_cmap_comm, a1.tsubst_cmap_comm]
    | .quotEq a0 a1 rel _ | .glueP a0 a1 rel _ => by
        simp only [Tm.cmap, Tm.tsubst, a0.tsubst_cmap_comm, a1.tsubst_cmap_comm, rel.tsubst_cmap_comm]
    | .quotTrunc x y p q _ _ => by
        simp only [Tm.cmap, Tm.tsubst, x.tsubst_cmap_comm, y.tsubst_cmap_comm,
          p.tsubst_cmap_comm, q.tsubst_cmap_comm]
    | .quotRec C fn eq tr x => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift, C.tsubst_cmap_comm, fn.tsubst_cmap_comm,
          eq.tsubst_cmap_comm, tr.tsubst_cmap_comm, x.tsubst_cmap_comm]
    | .cQuot a r => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift2, a.tsubst_cmap_comm, r.tsubst_cmap_comm]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.cmap, Tm.tsubst, ← TSub.cmap_lift, ← TSub.cmap_dshift,
          M.tsubst_cmap_comm, fl.tsubst_cmap_comm, fr.tsubst_cmap_comm,
          fg.tsubst_cmap_comm, x.tsubst_cmap_comm]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.cmap, Tm.tsubst, a.tsubst_cmap_comm, b.tsubst_cmap_comm, c.tsubst_cmap_comm,
          f0.tsubst_cmap_comm, g0.tsubst_cmap_comm]
end

/-! ## Corollaries for Single/Double/Triple/Closed Substitutions, Contexts & Reducts -/

theorem Ty.dsubst1_cmap {d n : Nat} (f : DeclId → DeclId) (A : Ty (d + 1) n) (r : Dim d) :
    (A.dsubst1 r).cmap f = (A.cmap f).dsubst1 r := (A.dsubst_cmap_comm _ f).symm

theorem Tm.dsubst1_cmap {d n : Nat} (f : DeclId → DeclId) (t : Tm (d + 1) n) (r : Dim d) :
    (t.dsubst1 r).cmap f = (t.cmap f).dsubst1 r := (t.dsubst_cmap_comm _ f).symm

theorem Ty.dshift_cmap {d n : Nat} (f : DeclId → DeclId) (A : Ty d n) :
    A.dshift.cmap f = (A.cmap f).dshift := (A.dsubst_cmap_comm _ f).symm

theorem Tm.dshift_cmap {d n : Nat} (f : DeclId → DeclId) (t : Tm d n) :
    t.dshift.cmap f = (t.cmap f).dshift := (t.dsubst_cmap_comm _ f).symm

theorem Ty.tshift_cmap {d n : Nat} (f : DeclId → DeclId) (A : Ty d n) :
    A.tshift.cmap f = (A.cmap f).tshift := (A.tren_cmap_comm _ f).symm

theorem Tm.tshift_cmap {d n : Nat} (f : DeclId → DeclId) (t : Tm d n) :
    t.tshift.cmap f = (t.cmap f).tshift := (t.tren_cmap_comm _ f).symm

theorem Ty.closedShift_cmap {d n : Nat} (f : DeclId → DeclId) (A : Ty 0 0) :
    (A.closedShift (d := d) (n := n)).cmap f = (A.cmap f).closedShift := by
  simp only [Ty.closedShift, Ty.tren_cmap_comm, Ty.dsubst_cmap_comm]

theorem Tm.closedShift_cmap {d n : Nat} (f : DeclId → DeclId) (t : Tm 0 0) :
    (t.closedShift (d := d) (n := n)).cmap f = (t.cmap f).closedShift := by
  simp only [Tm.closedShift, Tm.tren_cmap_comm, Tm.dsubst_cmap_comm]

theorem TSub.cmap_single {d n : Nat} (f : DeclId → DeclId) (u : Tm d n) :
    TSub.cmap f (TSub.single u) = TSub.single (u.cmap f) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_pair2 {d n : Nat} (f : DeclId → DeclId) (u1 u0 : Tm d n) :
    TSub.cmap f (TSub.pair2 u1 u0) = TSub.pair2 (u1.cmap f) (u0.cmap f) := by
  funext x; refine Fin.cases rfl (fun y => Fin.cases rfl (fun _ => rfl) y) x

theorem TSub.cmap_pair3 {d n : Nat} (f : DeclId → DeclId) (u2 u1 u0 : Tm d n) :
    TSub.cmap f (TSub.pair3 u2 u1 u0) = TSub.pair3 (u2.cmap f) (u1.cmap f) (u0.cmap f) := by
  funext x; refine Fin.cases rfl (fun y => Fin.cases rfl (fun z => Fin.cases rfl (fun _ => rfl) z) y) x

theorem TSub.cmap_replace0 {d n : Nat} (f : DeclId → DeclId) (u : Tm d (n + 1)) :
    TSub.cmap f (TSub.replace0 u) = TSub.replace0 (u.cmap f) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_natStep {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.natStep (d := d) (n := n)) = TSub.natStep := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_listStep {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.listStep (d := d) (n := n)) = TSub.listStep := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_inlSub {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.inlSub (d := d) (n := n)) = TSub.inlSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_inrSub {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.inrSub (d := d) (n := n)) = TSub.inrSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_suspMerid {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.suspMerid (d := d) (n := n)) = TSub.suspMerid := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_inTruncSub {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.inTruncSub (d := d) (n := n)) = TSub.inTruncSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_truncSquash {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.truncSquash (d := d) (n := n)) = TSub.truncSquash := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_quotInSub {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.quotInSub (d := d) (n := n)) = TSub.quotInSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_quotEqSub {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.quotEqSub (d := d) (n := n)) = TSub.quotEqSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_quotSetP {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.quotSetP (d := d) (n := n)) = TSub.quotSetP := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_quotSetQ {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.quotSetQ (d := d) (n := n)) = TSub.quotSetQ := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_quotTruncSub {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.quotTruncSub (d := d) (n := n)) = TSub.quotTruncSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_inlPSub {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.inlPSub (d := d) (n := n)) = TSub.inlPSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_inrPSub {d n : Nat} (f : DeclId → DeclId) :
    TSub.cmap f (TSub.inrPSub (d := d) (n := n)) = TSub.inrPSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.cmap_appVarSub {d n : Nat} (f : DeclId → DeclId) (fn : Tm d n) :
    TSub.cmap f (TSub.appVarSub fn) = TSub.appVarSub (fn.cmap f) := by
  funext x
  refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.cmap, TSub.appVarSub, Fin.cases_zero, Tm.cmap, Tm.tshift, Tm.tren_cmap_comm]

theorem TSub.cmap_gluePSub {d n : Nat} (f : DeclId → DeclId) (f0 g0 : Tm d n) :
    TSub.cmap f (TSub.gluePSub f0 g0) = TSub.gluePSub (f0.cmap f) (g0.cmap f) := by
  funext x
  refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.cmap, TSub.gluePSub, Fin.cases_zero, Tm.cmap, Tm.tshift, Tm.dshift,
    Tm.tren_cmap_comm, Tm.dsubst_cmap_comm]

theorem Ty.tsubst1_cmap {d n : Nat} (f : DeclId → DeclId) (A : Ty d (n + 1)) (u : Tm d n) :
    (A.tsubst1 u).cmap f = (A.cmap f).tsubst1 (u.cmap f) := by
  rw [Ty.tsubst1, ← Ty.tsubst_cmap_comm, TSub.cmap_single]

theorem Tm.tsubst1_cmap {d n : Nat} (f : DeclId → DeclId) (t : Tm d (n + 1)) (u : Tm d n) :
    (t.tsubst1 u).cmap f = (t.cmap f).tsubst1 (u.cmap f) := by
  rw [Tm.tsubst1, ← Tm.tsubst_cmap_comm, TSub.cmap_single]

theorem Ty.tsubst2_cmap {d n : Nat} (f : DeclId → DeclId) (A : Ty d (n + 2)) (u1 u0 : Tm d n) :
    (A.tsubst2 u1 u0).cmap f = (A.cmap f).tsubst2 (u1.cmap f) (u0.cmap f) := by
  rw [Ty.tsubst2, ← Ty.tsubst_cmap_comm, TSub.cmap_pair2]

theorem Tm.tsubst2_cmap {d n : Nat} (f : DeclId → DeclId) (t : Tm d (n + 2)) (u1 u0 : Tm d n) :
    (t.tsubst2 u1 u0).cmap f = (t.cmap f).tsubst2 (u1.cmap f) (u0.cmap f) := by
  rw [Tm.tsubst2, ← Tm.tsubst_cmap_comm, TSub.cmap_pair2]

theorem Tm.tsubst3_cmap {d n : Nat} (f : DeclId → DeclId) (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) :
    (t.tsubst3 u2 u1 u0).cmap f = (t.cmap f).tsubst3 (u2.cmap f) (u1.cmap f) (u0.cmap f) := by
  rw [Tm.tsubst3, ← Tm.tsubst_cmap_comm, TSub.cmap_pair3]

theorem Ctx.dsubst_cmap_comm {k d : Nat} (σ : DSub k d) (f : DeclId → DeclId) :
    ∀ {n : Nat} (Γ : Ctx d n), (Γ.cmap f).dsubst σ = (Γ.dsubst σ).cmap f
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
      simp only [Ctx.cmap, Ctx.dsubst, Ctx.dsubst_cmap_comm σ f Γ, Ty.dsubst_cmap_comm]

theorem Ctx.dshift_cmap {d n : Nat} (f : DeclId → DeclId) (Γ : Ctx d n) :
    Γ.dshift.cmap f = (Γ.cmap f).dshift := (Ctx.dsubst_cmap_comm DSub.shift f Γ).symm

theorem Ctx.lookup_cmap {d : Nat} (f : DeclId → DeclId) :
    ∀ {n : Nat} (Γ : Ctx d n) (x : Fin n), (Γ.cmap f).lookup x = (Γ.lookup x).cmap f
  | _ + 1, .snoc _ A, ⟨0, _⟩ => (A.tshift_cmap f).symm
  | _ + 1, .snoc Γ _, ⟨k + 1, hk⟩ => by
      change ((Γ.cmap f).lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩).tshift = _
      rw [Ctx.lookup_cmap f Γ ⟨k, Nat.lt_of_succ_lt_succ hk⟩, ← Ty.tshift_cmap]
      rfl

/-! ## Reduct Helper Commutation Under `cmap` -/

theorem comPiReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) :
    (comPiReduct A B r r' φ t b).cmap f =
      comPiReduct (A.cmap f) (B.cmap f) r r' φ (t.cmap f) (b.cmap f) := by
  simp only [comPiReduct, Tm.cmap, Tm.coe, ← Ty.dsubst_cmap_comm,
    ← Ty.tren_cmap_comm, ← Tm.tren_cmap_comm, ← Ty.tsubst_cmap_comm, TSub.cmap_replace0]

theorem comSigmaReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) :
    (comSigmaReduct A B r r' φ t b).cmap f =
      comSigmaReduct (A.cmap f) (B.cmap f) r r' φ (t.cmap f) (b.cmap f) := by
  simp only [comSigmaReduct, Tm.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm,
    Ty.tsubst1_cmap]

theorem comPathPReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) :
    (comPathPReduct A a0 a1 r r' φ t b).cmap f =
      comPathPReduct (A.cmap f) (a0.cmap f) (a1.cmap f) r r' φ (t.cmap f) (b.cmap f) := by
  simp only [comPathPReduct, Tm.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem fhcomFill_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (fhcomFill A r φ t a).cmap f = fhcomFill (A.cmap f) r φ (t.cmap f) (a.cmap f) := by
  simp only [fhcomFill, Tm.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem s1RecFhcomReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (s1RecFhcomReduct C b l r r' φ t a).cmap f =
      s1RecFhcomReduct (C.cmap f) (b.cmap f) (l.cmap f) r r' φ (t.cmap f) (a.cmap f) := by
  simp only [s1RecFhcomReduct, Tm.cmap, Ty.tsubst1_cmap, ← Ty.dsubst_cmap_comm,
    ← Tm.dsubst_cmap_comm, fhcomFill_cmap, Ty.cmap]

theorem suspRecFhcomReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (suspRecFhcomReduct A C nTerm sTerm m r r' φ t a).cmap f =
      suspRecFhcomReduct (A.cmap f) (C.cmap f) (nTerm.cmap f) (sTerm.cmap f) (m.cmap f)
        r r' φ (t.cmap f) (a.cmap f) := by
  simp only [suspRecFhcomReduct, Tm.cmap, Ty.tsubst1_cmap, ← Ty.dsubst_cmap_comm,
    ← Tm.dsubst_cmap_comm, fhcomFill_cmap, Ty.cmap]

theorem comSuspReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comSuspReduct A r r' φ u b).cmap f =
      comSuspReduct (A.cmap f) r r' φ (u.cmap f) (b.cmap f) := by
  simp only [comSuspReduct, Tm.cmap, Ty.cmap, ← Ty.dsubst_cmap_comm]

theorem coeSuspFhcomReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeSuspFhcomReduct A r r' s s' ψ v c).cmap f =
      coeSuspFhcomReduct (A.cmap f) r r' s s' ψ (v.cmap f) (c.cmap f) := by
  simp only [coeSuspFhcomReduct, Tm.cmap, Ty.cmap, ← Ty.dsubst_cmap_comm]

theorem truncSqTy_cmap {d n : Nat} (f : DeclId → DeclId) (A : Ty d n) (C : Ty d (n + 1)) :
    (truncSqTy A C).cmap f = truncSqTy (A.cmap f) (C.cmap f) := by
  simp only [truncSqTy, Ty.cmap, ← Ty.tren_cmap_comm, ← Ty.dsubst_cmap_comm,
    ← Ty.tsubst_cmap_comm, TSub.cmap_truncSquash, Tm.cmap]

theorem truncRecSquashReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (C : Ty d (n + 1)) (fn : Tm d (n + 1)) (sq x y : Tm d n) (r : Dim d) :
    (truncRecSquashReduct C fn sq x y r).cmap f =
      truncRecSquashReduct (C.cmap f) (fn.cmap f) (sq.cmap f) (x.cmap f) (y.cmap f) r := rfl

theorem truncRecFhcomReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty d n) (C : Ty d (n + 1)) (fn : Tm d (n + 1)) (sq : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (truncRecFhcomReduct A C fn sq r r' φ t a).cmap f =
      truncRecFhcomReduct (A.cmap f) (C.cmap f) (fn.cmap f) (sq.cmap f)
        r r' φ (t.cmap f) (a.cmap f) := by
  simp only [truncRecFhcomReduct, Tm.cmap, Ty.tsubst1_cmap, ← Ty.dsubst_cmap_comm,
    ← Tm.dsubst_cmap_comm, fhcomFill_cmap, Ty.cmap]

theorem comTruncReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comTruncReduct A r r' φ u b).cmap f =
      comTruncReduct (A.cmap f) r r' φ (u.cmap f) (b.cmap f) := by
  simp only [comTruncReduct, Tm.cmap, Ty.cmap, ← Ty.dsubst_cmap_comm]

theorem coeTruncFhcomReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeTruncFhcomReduct A r r' s s' ψ v c).cmap f =
      coeTruncFhcomReduct (A.cmap f) r r' s s' ψ (v.cmap f) (c.cmap f) := by
  simp only [coeTruncFhcomReduct, Tm.cmap, Ty.cmap, ← Ty.dsubst_cmap_comm]

theorem Tm.reflId_cmap {d n : Nat} (f : DeclId → DeclId) (a : Tm d n) :
    (Tm.reflId a).cmap f = Tm.reflId (a.cmap f) := by
  simp only [Tm.reflId, Tm.cmap, ← Tm.dsubst_cmap_comm]

theorem comIdReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) :
    (comIdReduct A a0 a1 r r' φ u b).cmap f =
      comIdReduct (A.cmap f) (a0.cmap f) (a1.cmap f) r r' φ (u.cmap f) (b.cmap f) := by
  simp only [comIdReduct, Tm.cmap, Ty.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem coeIdIdInReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (p : Tm d n) :
    (coeIdIdInReduct A a0 a1 r r' φ p).cmap f =
      coeIdIdInReduct (A.cmap f) (a0.cmap f) (a1.cmap f) r r' φ (p.cmap f) := by
  simp only [coeIdIdInReduct, Tm.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem coeIdFhcomReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c).cmap f =
      coeIdFhcomReduct (A.cmap f) (a0.cmap f) (a1.cmap f) r r' s s' ψ (v.cmap f) (c.cmap f) := by
  simp only [coeIdFhcomReduct, Tm.cmap, Ty.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem idRecIdInReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) :
    (idRecIdInReduct A a0 C dTerm φ p).cmap f =
      idRecIdInReduct (A.cmap f) (a0.cmap f) (C.cmap f) (dTerm.cmap f) φ (p.cmap f) := by
  simp only [idRecIdInReduct, Tm.cmap, Ty.tsubst2_cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem idRecFhcomReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (idRecFhcomReduct A a0 a1 C dTerm r r' φ t a).cmap f =
      idRecFhcomReduct (A.cmap f) (a0.cmap f) (a1.cmap f) (C.cmap f) (dTerm.cmap f)
        r r' φ (t.cmap f) (a.cmap f) := by
  simp only [idRecFhcomReduct, Tm.cmap, Ty.tsubst2_cmap, ← Ty.dsubst_cmap_comm,
    ← Tm.dsubst_cmap_comm, fhcomFill_cmap, Ty.cmap]

theorem hfiber_cmap {d n : Nat} (f : DeclId → DeclId) (A B : Ty d n) (fn b : Tm d n) :
    (hfiber A B fn b).cmap f = hfiber (A.cmap f) (B.cmap f) (fn.cmap f) (b.cmap f) := by
  simp only [hfiber, Ty.cmap, Tm.cmap, ← Ty.dsubst_cmap_comm, ← Ty.tren_cmap_comm, ← Tm.tren_cmap_comm]

theorem isContr_cmap {d n : Nat} (f : DeclId → DeclId) (C : Ty d n) :
    (isContr C).cmap f = isContr (C.cmap f) := by
  simp only [isContr, Ty.cmap, Tm.cmap, ← Ty.dsubst_cmap_comm, ← Ty.tren_cmap_comm]

theorem isEquivTy_cmap {d n : Nat} (f : DeclId → DeclId) (A B : Ty d n) (fn : Tm d n) :
    (isEquivTy A B fn).cmap f = isEquivTy (A.cmap f) (B.cmap f) (fn.cmap f) := by
  simp only [isEquivTy, Ty.cmap, Tm.cmap, isContr_cmap, hfiber_cmap, ← Ty.tren_cmap_comm, ← Tm.tren_cmap_comm]

theorem equivTy_cmap {d n : Nat} (f : DeclId → DeclId) (A B : Ty d n) :
    (equivTy A B).cmap f = equivTy (A.cmap f) (B.cmap f) := by
  simp only [equivTy, Ty.cmap, Tm.cmap, isEquivTy_cmap, ← Ty.tren_cmap_comm]

theorem idEquiv_cmap {d n : Nat} (f : DeclId → DeclId) (A : Ty d n) :
    (idEquiv A).cmap f = idEquiv (A.cmap f) := by
  simp only [idEquiv, Tm.cmap, Tm.hcom, hfiber_cmap, ← Ty.tren_cmap_comm, ← Tm.tren_cmap_comm,
    ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem comGlueReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (α : Cof (d + 1)) (T : Ty (d + 1) n) (e : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comGlueReduct α T e B r r' c t b).cmap f =
      comGlueReduct α (T.cmap f) (e.cmap f) (B.cmap f) r r' c (t.cmap f) (b.cmap f) := by
  simp only [comGlueReduct, icomGlue, wglue, contrExtend, glueToFiber,
    Tm.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm, hfiber_cmap]

theorem comUReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comUReduct r r' α t b).cmap f =
      comUReduct r r' α (t.cmap f) (b.cmap f) := by
  simp only [comUReduct, Tm.cmap, Ty.cmap, Tm.coe, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm,
    ← Ty.tren_cmap_comm, isEquivTy_cmap, idEquiv_cmap]

theorem quotEqTy_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (fn : Tm d (n + 1)) :
    (quotEqTy A R C fn).cmap f = quotEqTy (A.cmap f) (R.cmap f) (C.cmap f) (fn.cmap f) := by
  simp only [quotEqTy, Ty.cmap, ← Ty.tren_cmap_comm, ← Tm.tren_cmap_comm,
    ← Ty.dsubst_cmap_comm, ← Ty.tsubst_cmap_comm, TSub.cmap_quotEqSub]

theorem quotSetTy_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) :
    (quotSetTy A R C).cmap f = quotSetTy (A.cmap f) (R.cmap f) (C.cmap f) := by
  simp only [quotSetTy, Ty.cmap, Tm.cmap, ← Ty.tren_cmap_comm, ← Ty.dsubst_cmap_comm,
    ← Ty.tsubst_cmap_comm, TSub.cmap_quotSetP, TSub.cmap_quotSetQ, TSub.cmap_quotTruncSub]

theorem quotRecEqReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (eq a0 a1 rel : Tm d n) (r : Dim d) :
    (quotRecEqReduct eq a0 a1 rel r).cmap f =
      quotRecEqReduct (eq.cmap f) (a0.cmap f) (a1.cmap f) (rel.cmap f) r := rfl

theorem quotRecTruncReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (C : Ty d (n + 1)) (fn : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d) :
    (quotRecTruncReduct C fn eq tr x y p q r s).cmap f =
      quotRecTruncReduct (C.cmap f) (fn.cmap f) (eq.cmap f) (tr.cmap f)
        (x.cmap f) (y.cmap f) (p.cmap f) (q.cmap f) r s := by
  simp only [quotRecTruncReduct, Tm.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem quotRecFhcomReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (fn : Tm d (n + 1)) (eq tr : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (quotRecFhcomReduct A R C fn eq tr r r' φ t a).cmap f =
      quotRecFhcomReduct (A.cmap f) (R.cmap f) (C.cmap f) (fn.cmap f) (eq.cmap f) (tr.cmap f)
        r r' φ (t.cmap f) (a.cmap f) := by
  simp only [quotRecFhcomReduct, Tm.cmap, Ty.tsubst1_cmap, ← Ty.dsubst_cmap_comm,
    ← Tm.dsubst_cmap_comm, fhcomFill_cmap, Ty.cmap]

theorem coeQuotEqRLine_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n) :
    (coeQuotEqRLine A R r a0 a1).cmap f =
      coeQuotEqRLine (A.cmap f) (R.cmap f) r (a0.cmap f) (a1.cmap f) := by
  simp only [coeQuotEqRLine, Tm.coe, Ty.tsubst2_cmap, Tm.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem coeQuotEqReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) :
    (coeQuotEqReduct A R r r' a0 a1 rel s).cmap f =
      coeQuotEqReduct (A.cmap f) (R.cmap f) r r' (a0.cmap f) (a1.cmap f) (rel.cmap f) s := by
  simp only [coeQuotEqReduct, Tm.coe, Tm.cmap, coeQuotEqRLine_cmap]

theorem coeQuotTruncReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) :
    (coeQuotTruncReduct A R t0 t1 x y p q r s).cmap f =
      coeQuotTruncReduct (A.cmap f) (R.cmap f) t0 t1 (x.cmap f) (y.cmap f) (p.cmap f) (q.cmap f) r s := by
  simp only [coeQuotTruncReduct, Tm.cmap, Ty.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem comQuotReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comQuotReduct A R r r' φ u b).cmap f =
      comQuotReduct (A.cmap f) (R.cmap f) r r' φ (u.cmap f) (b.cmap f) := by
  simp only [comQuotReduct, Tm.cmap, Ty.cmap, ← Ty.dsubst_cmap_comm]

theorem coeQuotFhcomReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coeQuotFhcomReduct A R r r' s s' ψ v c).cmap f =
      coeQuotFhcomReduct (A.cmap f) (R.cmap f) r r' s s' ψ (v.cmap f) (c.cmap f) := by
  simp only [coeQuotFhcomReduct, Tm.cmap, Ty.cmap, ← Ty.dsubst_cmap_comm]

theorem pushoutRecFhcomReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A B C : Ty d n) (f0 g0 : Tm d n) (M : Ty d (n + 1)) (fl fr : Tm d (n + 1))
    (fg : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (pushoutRecFhcomReduct A B C f0 g0 M fl fr fg r r' φ t a).cmap f =
      pushoutRecFhcomReduct (A.cmap f) (B.cmap f) (C.cmap f) (f0.cmap f) (g0.cmap f)
        (M.cmap f) (fl.cmap f) (fr.cmap f) (fg.cmap f) r r' φ (t.cmap f) (a.cmap f) := by
  simp only [pushoutRecFhcomReduct, Tm.cmap, Ty.tsubst1_cmap, ← Ty.dsubst_cmap_comm,
    ← Tm.dsubst_cmap_comm, fhcomFill_cmap, Ty.cmap]

theorem coePushoutGlueReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A B C : Ty (d + 1) n) (f0 g0 : Tm (d + 1) n) (r r' : Dim d) (c : Tm d n) (s : Dim d) :
    (coePushoutGlueReduct A B C f0 g0 r r' c s).cmap f =
      coePushoutGlueReduct (A.cmap f) (B.cmap f) (C.cmap f) (f0.cmap f) (g0.cmap f)
        r r' (c.cmap f) s := by
  simp only [coePushoutGlueReduct, Tm.coe, Tm.cmap, Ty.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem comPushoutReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A B C : Ty (d + 1) n) (f0 g0 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) :
    (comPushoutReduct A B C f0 g0 r r' φ u b).cmap f =
      comPushoutReduct (A.cmap f) (B.cmap f) (C.cmap f) (f0.cmap f) (g0.cmap f)
        r r' φ (u.cmap f) (b.cmap f) := by
  simp only [comPushoutReduct, Tm.cmap, Ty.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem coePushoutFhcomReduct_cmap {d n : Nat} (f : DeclId → DeclId)
    (A B C : Ty (d + 1) n) (f0 g0 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coePushoutFhcomReduct A B C f0 g0 r r' s s' ψ v c).cmap f =
      coePushoutFhcomReduct (A.cmap f) (B.cmap f) (C.cmap f) (f0.cmap f) (g0.cmap f)
        r r' s s' ψ (v.cmap f) (c.cmap f) := by
  simp only [coePushoutFhcomReduct, Tm.cmap, Ty.cmap, ← Ty.dsubst_cmap_comm, ← Tm.dsubst_cmap_comm]

theorem Ty.hasFhcom_cmap {d n : Nat} (f : DeclId → DeclId) :
    (A : Ty d n) → (A.cmap f).hasFhcom = A.hasFhcom
  | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _ | .pathP _ _ _
  | .u _ | .el _ | .glue _ _ _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

theorem Ty.isDiscreteHead_cmap {d n : Nat} (f : DeclId → DeclId) :
    (A : Ty d n) → (A.cmap f).isDiscreteHead = A.isDiscreteHead
  | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _ | .pathP _ _ _
  | .u _ | .el _ | .glue _ _ _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

/-! ## Universe levels -/

mutual
  theorem Ty.lmap_cmap {d n : Nat} (g : Nat → Lvl) (f : DeclId → DeclId) :
      (A : Ty d n) → (A.cmap f).lmap g = (A.lmap g).cmap f
    | .empty | .unit | .bool | .nat | .s1 => rfl
    | .sum A B => by simp only [Ty.lmap, Ty.cmap, A.lmap_cmap, B.lmap_cmap]
    | .pi A B => by simp only [Ty.lmap, Ty.cmap, A.lmap_cmap, B.lmap_cmap]
    | .sigma A B => by simp only [Ty.lmap, Ty.cmap, A.lmap_cmap, B.lmap_cmap]
    | .pathP A a0 a1 => by simp only [Ty.lmap, Ty.cmap, A.lmap_cmap, a0.lmap_cmap, a1.lmap_cmap]
    | .u l => by simp only [Ty.lmap, Ty.cmap]
    | .el a => by simp only [Ty.lmap, Ty.cmap, a.lmap_cmap]
    | .glue _ T e B => by simp only [Ty.lmap, Ty.cmap, T.lmap_cmap, e.lmap_cmap, B.lmap_cmap]
    | .list A | .susp A | .trunc A => by simp only [Ty.lmap, Ty.cmap, A.lmap_cmap]
    | .id A a0 a1 => by simp only [Ty.lmap, Ty.cmap, A.lmap_cmap, a0.lmap_cmap, a1.lmap_cmap]
    | .quot A R => by simp only [Ty.lmap, Ty.cmap, A.lmap_cmap, R.lmap_cmap]
    | .pushout A B C f0 g0 => by
        simp only [Ty.lmap, Ty.cmap, A.lmap_cmap, B.lmap_cmap, C.lmap_cmap, f0.lmap_cmap, g0.lmap_cmap]

  theorem Tm.lmap_cmap {d n : Nat} (g : Nat → Lvl) (f : DeclId → DeclId) :
      (t : Tm d n) → (t.cmap f).lmap g = (t.lmap g).cmap f
    | .var _ | .tt | .true | .false | .zero | .natLit _ | .abort | .nil | .base | .loop _
    | .north | .south => rfl
    | .const _ ls => by simp only [Tm.lmap, Tm.cmap]
    | .emptyRec C t => by simp only [Tm.lmap, Tm.cmap, C.lmap_cmap, t.lmap_cmap]
    | .boolRec C t u0 u1 => by simp only [Tm.lmap, Tm.cmap, C.lmap_cmap, t.lmap_cmap, u0.lmap_cmap, u1.lmap_cmap]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _
    | .lift t | .cList t | .merid t _ | .cSusp t | .inTrunc t | .cTrunc t | .quotIn t
    | .inlP t | .inrP t => by
        simp only [Tm.lmap, Tm.cmap, t.lmap_cmap]
    | .natRec C z s t => by simp only [Tm.lmap, Tm.cmap, C.lmap_cmap, z.lmap_cmap, s.lmap_cmap, t.lmap_cmap]
    | .sumRec C u v t => by simp only [Tm.lmap, Tm.cmap, C.lmap_cmap, u.lmap_cmap, v.lmap_cmap, t.lmap_cmap]
    | .lam A t => by simp only [Tm.lmap, Tm.cmap, A.lmap_cmap, t.lmap_cmap]
    | .app fn u | .pair fn u | .split _ fn _ u | .cSum fn u | .cPi fn u | .cSigma fn u
    | .cons fn u | .squash fn u _ | .cQuot fn u => by simp only [Tm.lmap, Tm.cmap, fn.lmap_cmap, u.lmap_cmap]
    | .com A _ _ _ t b | .fhcom A _ _ _ t b => by simp only [Tm.lmap, Tm.cmap, A.lmap_cmap, t.lmap_cmap, b.lmap_cmap]
    | .ann t A => by simp only [Tm.lmap, Tm.cmap, t.lmap_cmap, A.lmap_cmap]
    | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => by simp only [Tm.lmap, Tm.cmap]
    | .cU l j => by simp only [Tm.lmap, Tm.cmap]
    | .cPathP a a0 a1 => by simp only [Tm.lmap, Tm.cmap, a.lmap_cmap, a0.lmap_cmap, a1.lmap_cmap]
    | .cGlue _ t e b => by simp only [Tm.lmap, Tm.cmap, t.lmap_cmap, e.lmap_cmap, b.lmap_cmap]
    | .glueTm _ T e B t a => by
        simp only [Tm.lmap, Tm.cmap, T.lmap_cmap, e.lmap_cmap, B.lmap_cmap, t.lmap_cmap, a.lmap_cmap]
    | .unglue _ e B h => by simp only [Tm.lmap, Tm.cmap, e.lmap_cmap, B.lmap_cmap, h.lmap_cmap]
    | .listRec C z c xs => by simp only [Tm.lmap, Tm.cmap, C.lmap_cmap, z.lmap_cmap, c.lmap_cmap, xs.lmap_cmap]
    | .s1Rec C b l x => by simp only [Tm.lmap, Tm.cmap, C.lmap_cmap, b.lmap_cmap, l.lmap_cmap, x.lmap_cmap]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.lmap, Tm.cmap, C.lmap_cmap, nTerm.lmap_cmap, sTerm.lmap_cmap, m.lmap_cmap, x.lmap_cmap]
    | .coeHit A _ _ b => by simp only [Tm.lmap, Tm.cmap, A.lmap_cmap, b.lmap_cmap]
    | .truncRec C fn sq x => by simp only [Tm.lmap, Tm.cmap, C.lmap_cmap, fn.lmap_cmap, sq.lmap_cmap, x.lmap_cmap]
    | .idIn _ p => by simp only [Tm.lmap, Tm.cmap, p.lmap_cmap]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.lmap, Tm.cmap, A.lmap_cmap, a0.lmap_cmap, C.lmap_cmap, dTerm.lmap_cmap, e.lmap_cmap]
    | .cId a a0 a1 => by simp only [Tm.lmap, Tm.cmap, a.lmap_cmap, a0.lmap_cmap, a1.lmap_cmap]
    | .quotEq a0 a1 rel _ | .glueP a0 a1 rel _ => by simp only [Tm.lmap, Tm.cmap, a0.lmap_cmap, a1.lmap_cmap, rel.lmap_cmap]
    | .quotTrunc x y p q _ _ => by simp only [Tm.lmap, Tm.cmap, x.lmap_cmap, y.lmap_cmap, p.lmap_cmap, q.lmap_cmap]
    | .quotRec C fn eq tr x => by
        simp only [Tm.lmap, Tm.cmap, C.lmap_cmap, fn.lmap_cmap, eq.lmap_cmap, tr.lmap_cmap, x.lmap_cmap]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.lmap, Tm.cmap, M.lmap_cmap, fl.lmap_cmap, fr.lmap_cmap, fg.lmap_cmap, x.lmap_cmap]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.lmap, Tm.cmap, a.lmap_cmap, b.lmap_cmap, c.lmap_cmap, f0.lmap_cmap, g0.lmap_cmap]
end

theorem Ty.lsubst_cmap {d n : Nat} (f : DeclId → DeclId) (ls : List Lvl) (A : Ty d n) :
    (A.cmap f).lsubst ls = (A.lsubst ls).cmap f := A.lmap_cmap _ f

theorem Tm.lsubst_cmap {d n : Nat} (f : DeclId → DeclId) (ls : List Lvl) (t : Tm d n) :
    (t.cmap f).lsubst ls = (t.lsubst ls).cmap f := t.lmap_cmap _ f

mutual
  theorem Ty.lvlScoped_cmap {d n : Nat} (u : Nat) (f : DeclId → DeclId) :
      (A : Ty d n) → (A.cmap f).lvlScoped u = A.lvlScoped u
    | .empty | .unit | .bool | .nat | .s1 => rfl
    | .sum A B => by simp only [Ty.cmap, Ty.lvlScoped, A.lvlScoped_cmap, B.lvlScoped_cmap]
    | .pi A B => by simp only [Ty.cmap, Ty.lvlScoped, A.lvlScoped_cmap, B.lvlScoped_cmap]
    | .sigma A B => by simp only [Ty.cmap, Ty.lvlScoped, A.lvlScoped_cmap, B.lvlScoped_cmap]
    | .pathP A a0 a1 => by simp only [Ty.cmap, Ty.lvlScoped, A.lvlScoped_cmap, a0.lvlScoped_cmap, a1.lvlScoped_cmap]
    | .u l => by simp only [Ty.cmap, Ty.lvlScoped]
    | .el a => by simp only [Ty.cmap, Ty.lvlScoped, a.lvlScoped_cmap]
    | .glue _ T e B => by simp only [Ty.cmap, Ty.lvlScoped, T.lvlScoped_cmap, e.lvlScoped_cmap, B.lvlScoped_cmap]
    | .list A | .susp A | .trunc A => by simp only [Ty.cmap, Ty.lvlScoped, A.lvlScoped_cmap]
    | .id A a0 a1 => by simp only [Ty.cmap, Ty.lvlScoped, A.lvlScoped_cmap, a0.lvlScoped_cmap, a1.lvlScoped_cmap]
    | .quot A R => by simp only [Ty.cmap, Ty.lvlScoped, A.lvlScoped_cmap, R.lvlScoped_cmap]
    | .pushout A B C f0 g0 => by
        simp only [Ty.cmap, Ty.lvlScoped, A.lvlScoped_cmap, B.lvlScoped_cmap, C.lvlScoped_cmap, f0.lvlScoped_cmap, g0.lvlScoped_cmap]

  theorem Tm.lvlScoped_cmap {d n : Nat} (u : Nat) (f : DeclId → DeclId) :
      (t : Tm d n) → (t.cmap f).lvlScoped u = t.lvlScoped u
    | .var _ | .tt | .true | .false | .zero | .natLit _ | .abort | .nil | .base | .loop _
    | .north | .south => rfl
    | .const _ ls => by simp only [Tm.cmap, Tm.lvlScoped]
    | .emptyRec C t => by simp only [Tm.cmap, Tm.lvlScoped, C.lvlScoped_cmap, t.lvlScoped_cmap]
    | .boolRec C t u0 u1 => by simp only [Tm.cmap, Tm.lvlScoped, C.lvlScoped_cmap, t.lvlScoped_cmap, u0.lvlScoped_cmap, u1.lvlScoped_cmap]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _
    | .lift t | .cList t | .merid t _ | .cSusp t | .inTrunc t | .cTrunc t | .quotIn t
    | .inlP t | .inrP t => by
        simp only [Tm.cmap, Tm.lvlScoped, t.lvlScoped_cmap]
    | .natRec C z s t => by simp only [Tm.cmap, Tm.lvlScoped, C.lvlScoped_cmap, z.lvlScoped_cmap, s.lvlScoped_cmap, t.lvlScoped_cmap]
    | .sumRec C u v t => by simp only [Tm.cmap, Tm.lvlScoped, C.lvlScoped_cmap, u.lvlScoped_cmap, v.lvlScoped_cmap, t.lvlScoped_cmap]
    | .lam A t => by simp only [Tm.cmap, Tm.lvlScoped, A.lvlScoped_cmap, t.lvlScoped_cmap]
    | .app fn u | .pair fn u | .split _ fn _ u | .cSum fn u | .cPi fn u | .cSigma fn u
    | .cons fn u | .squash fn u _ | .cQuot fn u => by simp only [Tm.cmap, Tm.lvlScoped, fn.lvlScoped_cmap, u.lvlScoped_cmap]
    | .com A _ _ _ t b | .fhcom A _ _ _ t b => by simp only [Tm.cmap, Tm.lvlScoped, A.lvlScoped_cmap, t.lvlScoped_cmap, b.lvlScoped_cmap]
    | .ann t A => by simp only [Tm.cmap, Tm.lvlScoped, t.lvlScoped_cmap, A.lvlScoped_cmap]
    | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => by simp only [Tm.cmap, Tm.lvlScoped]
    | .cU l j => by simp only [Tm.cmap, Tm.lvlScoped]
    | .cPathP a a0 a1 => by simp only [Tm.cmap, Tm.lvlScoped, a.lvlScoped_cmap, a0.lvlScoped_cmap, a1.lvlScoped_cmap]
    | .cGlue _ t e b => by simp only [Tm.cmap, Tm.lvlScoped, t.lvlScoped_cmap, e.lvlScoped_cmap, b.lvlScoped_cmap]
    | .glueTm _ T e B t a => by
        simp only [Tm.cmap, Tm.lvlScoped, T.lvlScoped_cmap, e.lvlScoped_cmap, B.lvlScoped_cmap, t.lvlScoped_cmap, a.lvlScoped_cmap]
    | .unglue _ e B h => by simp only [Tm.cmap, Tm.lvlScoped, e.lvlScoped_cmap, B.lvlScoped_cmap, h.lvlScoped_cmap]
    | .listRec C z c xs => by simp only [Tm.cmap, Tm.lvlScoped, C.lvlScoped_cmap, z.lvlScoped_cmap, c.lvlScoped_cmap, xs.lvlScoped_cmap]
    | .s1Rec C b l x => by simp only [Tm.cmap, Tm.lvlScoped, C.lvlScoped_cmap, b.lvlScoped_cmap, l.lvlScoped_cmap, x.lvlScoped_cmap]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.cmap, Tm.lvlScoped, C.lvlScoped_cmap, nTerm.lvlScoped_cmap, sTerm.lvlScoped_cmap, m.lvlScoped_cmap, x.lvlScoped_cmap]
    | .coeHit A _ _ b => by simp only [Tm.cmap, Tm.lvlScoped, A.lvlScoped_cmap, b.lvlScoped_cmap]
    | .truncRec C fn sq x => by simp only [Tm.cmap, Tm.lvlScoped, C.lvlScoped_cmap, fn.lvlScoped_cmap, sq.lvlScoped_cmap, x.lvlScoped_cmap]
    | .idIn _ p => by simp only [Tm.cmap, Tm.lvlScoped, p.lvlScoped_cmap]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.cmap, Tm.lvlScoped, A.lvlScoped_cmap, a0.lvlScoped_cmap, C.lvlScoped_cmap, dTerm.lvlScoped_cmap, e.lvlScoped_cmap]
    | .cId a a0 a1 => by simp only [Tm.cmap, Tm.lvlScoped, a.lvlScoped_cmap, a0.lvlScoped_cmap, a1.lvlScoped_cmap]
    | .quotEq a0 a1 rel _ | .glueP a0 a1 rel _ => by simp only [Tm.cmap, Tm.lvlScoped, a0.lvlScoped_cmap, a1.lvlScoped_cmap, rel.lvlScoped_cmap]
    | .quotTrunc x y p q _ _ => by simp only [Tm.cmap, Tm.lvlScoped, x.lvlScoped_cmap, y.lvlScoped_cmap, p.lvlScoped_cmap, q.lvlScoped_cmap]
    | .quotRec C fn eq tr x => by
        simp only [Tm.cmap, Tm.lvlScoped, C.lvlScoped_cmap, fn.lvlScoped_cmap, eq.lvlScoped_cmap, tr.lvlScoped_cmap, x.lvlScoped_cmap]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.cmap, Tm.lvlScoped, M.lvlScoped_cmap, fl.lvlScoped_cmap, fr.lvlScoped_cmap, fg.lvlScoped_cmap, x.lvlScoped_cmap]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.cmap, Tm.lvlScoped, a.lvlScoped_cmap, b.lvlScoped_cmap, c.lvlScoped_cmap, f0.lvlScoped_cmap, g0.lvlScoped_cmap]
end

end Feijoa.Syntax
