import Feijoa.Frontend.Resolve.Link.Assumptions

/-!
# Renumbering twice

Laws of `cmap` that only the view of an importer needs: renumbering twice is renumbering once by the
composite, and only the numbers that occur matter.
-/

namespace Feijoa.Syntax

open Feijoa.Frontend

mutual
  theorem Ty.cmap_cmap {d n : Nat} (f g : DeclId → DeclId) :
      ∀ x : Ty d n, (x.cmap g).cmap f = x.cmap fun c => f (g c)
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.cmap, A.cmap_cmap, B.cmap_cmap]
    | .pi A B => by simp only [Ty.cmap, A.cmap_cmap, B.cmap_cmap]
    | .sigma A B => by simp only [Ty.cmap, A.cmap_cmap, B.cmap_cmap]
    | .pathP A a0 a1 => by simp only [Ty.cmap, A.cmap_cmap, a0.cmap_cmap, a1.cmap_cmap]
    | .u _ => rfl
    | .el a => by simp only [Ty.cmap, a.cmap_cmap]
    | .glue _ T e B => by simp only [Ty.cmap, T.cmap_cmap, e.cmap_cmap, B.cmap_cmap]
    | .list A => by simp only [Ty.cmap, A.cmap_cmap]
    | .s1 => rfl
    | .susp A => by simp only [Ty.cmap, A.cmap_cmap]
    | .trunc A => by simp only [Ty.cmap, A.cmap_cmap]
    | .id A a0 a1 => by simp only [Ty.cmap, A.cmap_cmap, a0.cmap_cmap, a1.cmap_cmap]
    | .quot A R => by simp only [Ty.cmap, A.cmap_cmap, R.cmap_cmap]
    | .pushout A B C f0 g0 => by
        simp only [Ty.cmap, A.cmap_cmap, B.cmap_cmap, C.cmap_cmap, f0.cmap_cmap, g0.cmap_cmap]

  theorem Tm.cmap_cmap {d n : Nat} (f g : DeclId → DeclId) :
      ∀ x : Tm d n, (x.cmap g).cmap f = x.cmap fun c => f (g c)
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by simp only [Tm.cmap, C.cmap_cmap, t.cmap_cmap]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.cmap, C.cmap_cmap, t.cmap_cmap, u0.cmap_cmap, u1.cmap_cmap]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.cmap, t.cmap_cmap]
    | .natRec C z s t => by simp only [Tm.cmap, C.cmap_cmap, z.cmap_cmap, s.cmap_cmap, t.cmap_cmap]
    | .inl t => by simp only [Tm.cmap, t.cmap_cmap]
    | .inr t => by simp only [Tm.cmap, t.cmap_cmap]
    | .sumRec C u v t => by simp only [Tm.cmap, C.cmap_cmap, u.cmap_cmap, v.cmap_cmap, t.cmap_cmap]
    | .lam A t => by simp only [Tm.cmap, A.cmap_cmap, t.cmap_cmap]
    | .app fn a => by simp only [Tm.cmap, fn.cmap_cmap, a.cmap_cmap]
    | .pair t u => by simp only [Tm.cmap, t.cmap_cmap, u.cmap_cmap]
    | .fst t => by simp only [Tm.cmap, t.cmap_cmap]
    | .snd t => by simp only [Tm.cmap, t.cmap_cmap]
    | .plam t => by simp only [Tm.cmap, t.cmap_cmap]
    | .papp p _ => by simp only [Tm.cmap, p.cmap_cmap]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.cmap, t.cmap_cmap, u.cmap_cmap]
    | .com A _ _ _ t b => by simp only [Tm.cmap, A.cmap_cmap, t.cmap_cmap, b.cmap_cmap]
    | .fhcom A _ _ _ t b => by simp only [Tm.cmap, A.cmap_cmap, t.cmap_cmap, b.cmap_cmap]
    | .ann t A => by simp only [Tm.cmap, t.cmap_cmap, A.cmap_cmap]
    | .cEmpty _ => rfl
    | .cUnit _ => rfl
    | .cBool _ => rfl
    | .cNat _ => rfl
    | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.cmap, a.cmap_cmap, b.cmap_cmap]
    | .cPi a b => by simp only [Tm.cmap, a.cmap_cmap, b.cmap_cmap]
    | .cSigma a b => by simp only [Tm.cmap, a.cmap_cmap, b.cmap_cmap]
    | .cPathP a a0 a1 => by simp only [Tm.cmap, a.cmap_cmap, a0.cmap_cmap, a1.cmap_cmap]
    | .cGlue _ t e b => by simp only [Tm.cmap, t.cmap_cmap, e.cmap_cmap, b.cmap_cmap]
    | .lift a => by simp only [Tm.cmap, a.cmap_cmap]
    | .glueTm _ T e B t a => by
        simp only [Tm.cmap, T.cmap_cmap, e.cmap_cmap, B.cmap_cmap, t.cmap_cmap, a.cmap_cmap]
    | .unglue _ e B g => by simp only [Tm.cmap, e.cmap_cmap, B.cmap_cmap, g.cmap_cmap]
    | .nil => rfl
    | .cons h t => by simp only [Tm.cmap, h.cmap_cmap, t.cmap_cmap]
    | .listRec C z c xs => by
        simp only [Tm.cmap, C.cmap_cmap, z.cmap_cmap, c.cmap_cmap, xs.cmap_cmap]
    | .cList a => by simp only [Tm.cmap, a.cmap_cmap]
    | .base => rfl
    | .loop _ => rfl
    | .s1Rec C b l x => by simp only [Tm.cmap, C.cmap_cmap, b.cmap_cmap, l.cmap_cmap, x.cmap_cmap]
    | .cS1 _ => rfl
    | .north => rfl
    | .south => rfl
    | .merid a _ => by simp only [Tm.cmap, a.cmap_cmap]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.cmap, C.cmap_cmap, nTerm.cmap_cmap, sTerm.cmap_cmap, m.cmap_cmap, x.cmap_cmap]
    | .coeHit A _ _ b => by simp only [Tm.cmap, A.cmap_cmap, b.cmap_cmap]
    | .cSusp a => by simp only [Tm.cmap, a.cmap_cmap]
    | .inTrunc a => by simp only [Tm.cmap, a.cmap_cmap]
    | .squash x y _ => by simp only [Tm.cmap, x.cmap_cmap, y.cmap_cmap]
    | .truncRec C fn sq x => by
        simp only [Tm.cmap, C.cmap_cmap, fn.cmap_cmap, sq.cmap_cmap, x.cmap_cmap]
    | .cTrunc a => by simp only [Tm.cmap, a.cmap_cmap]
    | .idIn _ p => by simp only [Tm.cmap, p.cmap_cmap]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.cmap, A.cmap_cmap, a0.cmap_cmap, C.cmap_cmap, dTerm.cmap_cmap, e.cmap_cmap]
    | .cId a a0 a1 => by simp only [Tm.cmap, a.cmap_cmap, a0.cmap_cmap, a1.cmap_cmap]
    | .quotIn a => by simp only [Tm.cmap, a.cmap_cmap]
    | .quotEq a0 a1 rel _ => by simp only [Tm.cmap, a0.cmap_cmap, a1.cmap_cmap, rel.cmap_cmap]
    | .quotTrunc x y p q _ _ => by
        simp only [Tm.cmap, x.cmap_cmap, y.cmap_cmap, p.cmap_cmap, q.cmap_cmap]
    | .quotRec C fn eq tr x => by
        simp only [Tm.cmap, C.cmap_cmap, fn.cmap_cmap, eq.cmap_cmap, tr.cmap_cmap, x.cmap_cmap]
    | .cQuot a r => by simp only [Tm.cmap, a.cmap_cmap, r.cmap_cmap]
    | .inlP a => by simp only [Tm.cmap, a.cmap_cmap]
    | .inrP b => by simp only [Tm.cmap, b.cmap_cmap]
    | .glueP f0 g0 c _ => by simp only [Tm.cmap, f0.cmap_cmap, g0.cmap_cmap, c.cmap_cmap]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.cmap, M.cmap_cmap, fl.cmap_cmap, fr.cmap_cmap, fg.cmap_cmap, x.cmap_cmap]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.cmap, a.cmap_cmap, b.cmap_cmap, c.cmap_cmap, f0.cmap_cmap, g0.cmap_cmap]
end

mutual
  theorem Ty.cmap_id {d n : Nat} :
      ∀ x : Ty d n, (x.cmap fun c => c) = x
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.cmap, A.cmap_id, B.cmap_id]
    | .pi A B => by simp only [Ty.cmap, A.cmap_id, B.cmap_id]
    | .sigma A B => by simp only [Ty.cmap, A.cmap_id, B.cmap_id]
    | .pathP A a0 a1 => by simp only [Ty.cmap, A.cmap_id, a0.cmap_id, a1.cmap_id]
    | .u _ => rfl
    | .el a => by simp only [Ty.cmap, a.cmap_id]
    | .glue _ T e B => by simp only [Ty.cmap, T.cmap_id, e.cmap_id, B.cmap_id]
    | .list A => by simp only [Ty.cmap, A.cmap_id]
    | .s1 => rfl
    | .susp A => by simp only [Ty.cmap, A.cmap_id]
    | .trunc A => by simp only [Ty.cmap, A.cmap_id]
    | .id A a0 a1 => by simp only [Ty.cmap, A.cmap_id, a0.cmap_id, a1.cmap_id]
    | .quot A R => by simp only [Ty.cmap, A.cmap_id, R.cmap_id]
    | .pushout A B C f0 g0 => by
        simp only [Ty.cmap, A.cmap_id, B.cmap_id, C.cmap_id, f0.cmap_id, g0.cmap_id]

  theorem Tm.cmap_id {d n : Nat} :
      ∀ x : Tm d n, (x.cmap fun c => c) = x
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by simp only [Tm.cmap, C.cmap_id, t.cmap_id]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by simp only [Tm.cmap, C.cmap_id, t.cmap_id, u0.cmap_id, u1.cmap_id]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.cmap, t.cmap_id]
    | .natRec C z s t => by simp only [Tm.cmap, C.cmap_id, z.cmap_id, s.cmap_id, t.cmap_id]
    | .inl t => by simp only [Tm.cmap, t.cmap_id]
    | .inr t => by simp only [Tm.cmap, t.cmap_id]
    | .sumRec C u v t => by simp only [Tm.cmap, C.cmap_id, u.cmap_id, v.cmap_id, t.cmap_id]
    | .lam A t => by simp only [Tm.cmap, A.cmap_id, t.cmap_id]
    | .app fn a => by simp only [Tm.cmap, fn.cmap_id, a.cmap_id]
    | .pair t u => by simp only [Tm.cmap, t.cmap_id, u.cmap_id]
    | .fst t => by simp only [Tm.cmap, t.cmap_id]
    | .snd t => by simp only [Tm.cmap, t.cmap_id]
    | .plam t => by simp only [Tm.cmap, t.cmap_id]
    | .papp p _ => by simp only [Tm.cmap, p.cmap_id]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.cmap, t.cmap_id, u.cmap_id]
    | .com A _ _ _ t b => by simp only [Tm.cmap, A.cmap_id, t.cmap_id, b.cmap_id]
    | .fhcom A _ _ _ t b => by simp only [Tm.cmap, A.cmap_id, t.cmap_id, b.cmap_id]
    | .ann t A => by simp only [Tm.cmap, t.cmap_id, A.cmap_id]
    | .cEmpty _ => rfl
    | .cUnit _ => rfl
    | .cBool _ => rfl
    | .cNat _ => rfl
    | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.cmap, a.cmap_id, b.cmap_id]
    | .cPi a b => by simp only [Tm.cmap, a.cmap_id, b.cmap_id]
    | .cSigma a b => by simp only [Tm.cmap, a.cmap_id, b.cmap_id]
    | .cPathP a a0 a1 => by simp only [Tm.cmap, a.cmap_id, a0.cmap_id, a1.cmap_id]
    | .cGlue _ t e b => by simp only [Tm.cmap, t.cmap_id, e.cmap_id, b.cmap_id]
    | .lift a => by simp only [Tm.cmap, a.cmap_id]
    | .glueTm _ T e B t a => by
        simp only [Tm.cmap, T.cmap_id, e.cmap_id, B.cmap_id, t.cmap_id, a.cmap_id]
    | .unglue _ e B g => by simp only [Tm.cmap, e.cmap_id, B.cmap_id, g.cmap_id]
    | .nil => rfl
    | .cons h t => by simp only [Tm.cmap, h.cmap_id, t.cmap_id]
    | .listRec C z c xs => by simp only [Tm.cmap, C.cmap_id, z.cmap_id, c.cmap_id, xs.cmap_id]
    | .cList a => by simp only [Tm.cmap, a.cmap_id]
    | .base => rfl
    | .loop _ => rfl
    | .s1Rec C b l x => by simp only [Tm.cmap, C.cmap_id, b.cmap_id, l.cmap_id, x.cmap_id]
    | .cS1 _ => rfl
    | .north => rfl
    | .south => rfl
    | .merid a _ => by simp only [Tm.cmap, a.cmap_id]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.cmap, C.cmap_id, nTerm.cmap_id, sTerm.cmap_id, m.cmap_id, x.cmap_id]
    | .coeHit A _ _ b => by simp only [Tm.cmap, A.cmap_id, b.cmap_id]
    | .cSusp a => by simp only [Tm.cmap, a.cmap_id]
    | .inTrunc a => by simp only [Tm.cmap, a.cmap_id]
    | .squash x y _ => by simp only [Tm.cmap, x.cmap_id, y.cmap_id]
    | .truncRec C fn sq x => by simp only [Tm.cmap, C.cmap_id, fn.cmap_id, sq.cmap_id, x.cmap_id]
    | .cTrunc a => by simp only [Tm.cmap, a.cmap_id]
    | .idIn _ p => by simp only [Tm.cmap, p.cmap_id]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.cmap, A.cmap_id, a0.cmap_id, C.cmap_id, dTerm.cmap_id, e.cmap_id]
    | .cId a a0 a1 => by simp only [Tm.cmap, a.cmap_id, a0.cmap_id, a1.cmap_id]
    | .quotIn a => by simp only [Tm.cmap, a.cmap_id]
    | .quotEq a0 a1 rel _ => by simp only [Tm.cmap, a0.cmap_id, a1.cmap_id, rel.cmap_id]
    | .quotTrunc x y p q _ _ => by simp only [Tm.cmap, x.cmap_id, y.cmap_id, p.cmap_id, q.cmap_id]
    | .quotRec C fn eq tr x => by
        simp only [Tm.cmap, C.cmap_id, fn.cmap_id, eq.cmap_id, tr.cmap_id, x.cmap_id]
    | .cQuot a r => by simp only [Tm.cmap, a.cmap_id, r.cmap_id]
    | .inlP a => by simp only [Tm.cmap, a.cmap_id]
    | .inrP b => by simp only [Tm.cmap, b.cmap_id]
    | .glueP f0 g0 c _ => by simp only [Tm.cmap, f0.cmap_id, g0.cmap_id, c.cmap_id]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.cmap, M.cmap_id, fl.cmap_id, fr.cmap_id, fg.cmap_id, x.cmap_id]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.cmap, a.cmap_id, b.cmap_id, c.cmap_id, f0.cmap_id, g0.cmap_id]
end

mutual
  theorem Ty.cmap_congr {d n : Nat} {f g : DeclId → DeclId} :
      ∀ x : Ty d n, (∀ c ∈ tyDeps x, f c = g c) → x.cmap f = x.cmap g
    | .empty, _ => rfl
    | .unit, _ => rfl
    | .bool, _ => rfl
    | .nat, _ => rfl
    | .sum A B, hc => by
        simp only [tyDeps, List.forall_mem_append] at hc
        simp only [Ty.cmap, A.cmap_congr hc.1, B.cmap_congr hc.2]
    | .pi A B, hc => by
        simp only [tyDeps, List.forall_mem_append] at hc
        simp only [Ty.cmap, A.cmap_congr hc.1, B.cmap_congr hc.2]
    | .sigma A B, hc => by
        simp only [tyDeps, List.forall_mem_append] at hc
        simp only [Ty.cmap, A.cmap_congr hc.1, B.cmap_congr hc.2]
    | .pathP A a0 a1, hc => by
        simp only [tyDeps, List.forall_mem_append] at hc
        simp only [Ty.cmap, A.cmap_congr hc.1.1, a0.cmap_congr hc.1.2, a1.cmap_congr hc.2]
    | .u _, _ => rfl
    | .el a, hc => by simp only [Ty.cmap, a.cmap_congr hc]
    | .glue _ T e B, hc => by
        simp only [tyDeps, List.forall_mem_append] at hc
        simp only [Ty.cmap, T.cmap_congr hc.1.1, e.cmap_congr hc.1.2, B.cmap_congr hc.2]
    | .list A, hc => by simp only [Ty.cmap, A.cmap_congr hc]
    | .s1, _ => rfl
    | .susp A, hc => by simp only [Ty.cmap, A.cmap_congr hc]
    | .trunc A, hc => by simp only [Ty.cmap, A.cmap_congr hc]
    | .id A a0 a1, hc => by
        simp only [tyDeps, List.forall_mem_append] at hc
        simp only [Ty.cmap, A.cmap_congr hc.1.1, a0.cmap_congr hc.1.2, a1.cmap_congr hc.2]
    | .quot A R, hc => by
        simp only [tyDeps, List.forall_mem_append] at hc
        simp only [Ty.cmap, A.cmap_congr hc.1, R.cmap_congr hc.2]
    | .pushout A B C f0 g0, hc => by
        simp only [tyDeps, List.forall_mem_append] at hc
        simp only [Ty.cmap, A.cmap_congr hc.1.1.1.1, B.cmap_congr hc.1.1.1.2,
          C.cmap_congr hc.1.1.2, f0.cmap_congr hc.1.2, g0.cmap_congr hc.2]

  theorem Tm.cmap_congr {d n : Nat} {f g : DeclId → DeclId} :
      ∀ x : Tm d n, (∀ c ∈ tmDeps x, f c = g c) → x.cmap f = x.cmap g
    | .var _, _ => rfl
    | .const _ _, hc => by simp only [Tm.cmap, hc _ (List.mem_singleton_self _)]
    | .emptyRec C t, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, C.cmap_congr hc.1, t.cmap_congr hc.2]
    | .tt, _ => rfl
    | .true, _ => rfl
    | .false, _ => rfl
    | .boolRec C t u0 u1, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, C.cmap_congr hc.1.1.1, t.cmap_congr hc.1.1.2, u0.cmap_congr hc.1.2,
          u1.cmap_congr hc.2]
    | .zero, _ => rfl
    | .natLit _, _ => rfl
    | .succ t, hc => by simp only [Tm.cmap, t.cmap_congr hc]
    | .natRec C z s t, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, C.cmap_congr hc.1.1.1, z.cmap_congr hc.1.1.2, s.cmap_congr hc.1.2,
          t.cmap_congr hc.2]
    | .inl t, hc => by simp only [Tm.cmap, t.cmap_congr hc]
    | .inr t, hc => by simp only [Tm.cmap, t.cmap_congr hc]
    | .sumRec C u v t, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, C.cmap_congr hc.1.1.1, u.cmap_congr hc.1.1.2, v.cmap_congr hc.1.2,
          t.cmap_congr hc.2]
    | .lam A t, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, A.cmap_congr hc.1, t.cmap_congr hc.2]
    | .app fn a, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, fn.cmap_congr hc.1, a.cmap_congr hc.2]
    | .pair t u, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, t.cmap_congr hc.1, u.cmap_congr hc.2]
    | .fst t, hc => by simp only [Tm.cmap, t.cmap_congr hc]
    | .snd t, hc => by simp only [Tm.cmap, t.cmap_congr hc]
    | .plam t, hc => by simp only [Tm.cmap, t.cmap_congr hc]
    | .papp p _, hc => by simp only [Tm.cmap, p.cmap_congr hc]
    | .abort, _ => rfl
    | .split _ t _ u, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, t.cmap_congr hc.1, u.cmap_congr hc.2]
    | .com A _ _ _ t b, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, A.cmap_congr hc.1.1, t.cmap_congr hc.1.2, b.cmap_congr hc.2]
    | .fhcom A _ _ _ t b, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, A.cmap_congr hc.1.1, t.cmap_congr hc.1.2, b.cmap_congr hc.2]
    | .ann t A, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, t.cmap_congr hc.1, A.cmap_congr hc.2]
    | .cEmpty _, _ => rfl
    | .cUnit _, _ => rfl
    | .cBool _, _ => rfl
    | .cNat _, _ => rfl
    | .cU _ _, _ => rfl
    | .cSum a b, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, a.cmap_congr hc.1, b.cmap_congr hc.2]
    | .cPi a b, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, a.cmap_congr hc.1, b.cmap_congr hc.2]
    | .cSigma a b, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, a.cmap_congr hc.1, b.cmap_congr hc.2]
    | .cPathP a a0 a1, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, a.cmap_congr hc.1.1, a0.cmap_congr hc.1.2, a1.cmap_congr hc.2]
    | .cGlue _ t e b, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, t.cmap_congr hc.1.1, e.cmap_congr hc.1.2, b.cmap_congr hc.2]
    | .lift a, hc => by simp only [Tm.cmap, a.cmap_congr hc]
    | .glueTm _ T e B t a, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, T.cmap_congr hc.1.1.1.1, e.cmap_congr hc.1.1.1.2,
          B.cmap_congr hc.1.1.2, t.cmap_congr hc.1.2, a.cmap_congr hc.2]
    | .unglue _ e B g, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, e.cmap_congr hc.1.1, B.cmap_congr hc.1.2, g.cmap_congr hc.2]
    | .nil, _ => rfl
    | .cons h t, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, h.cmap_congr hc.1, t.cmap_congr hc.2]
    | .listRec C z c xs, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, C.cmap_congr hc.1.1.1, z.cmap_congr hc.1.1.2, c.cmap_congr hc.1.2,
          xs.cmap_congr hc.2]
    | .cList a, hc => by simp only [Tm.cmap, a.cmap_congr hc]
    | .base, _ => rfl
    | .loop _, _ => rfl
    | .s1Rec C b l x, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, C.cmap_congr hc.1.1.1, b.cmap_congr hc.1.1.2, l.cmap_congr hc.1.2,
          x.cmap_congr hc.2]
    | .cS1 _, _ => rfl
    | .north, _ => rfl
    | .south, _ => rfl
    | .merid a _, hc => by simp only [Tm.cmap, a.cmap_congr hc]
    | .suspRec C nTerm sTerm m x, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, C.cmap_congr hc.1.1.1.1, nTerm.cmap_congr hc.1.1.1.2,
          sTerm.cmap_congr hc.1.1.2, m.cmap_congr hc.1.2, x.cmap_congr hc.2]
    | .coeHit A _ _ b, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, A.cmap_congr hc.1, b.cmap_congr hc.2]
    | .cSusp a, hc => by simp only [Tm.cmap, a.cmap_congr hc]
    | .inTrunc a, hc => by simp only [Tm.cmap, a.cmap_congr hc]
    | .squash x y _, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, x.cmap_congr hc.1, y.cmap_congr hc.2]
    | .truncRec C fn sq x, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, C.cmap_congr hc.1.1.1, fn.cmap_congr hc.1.1.2, sq.cmap_congr hc.1.2,
          x.cmap_congr hc.2]
    | .cTrunc a, hc => by simp only [Tm.cmap, a.cmap_congr hc]
    | .idIn _ p, hc => by simp only [Tm.cmap, p.cmap_congr hc]
    | .idRec A a0 C dTerm e, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, A.cmap_congr hc.1.1.1.1, a0.cmap_congr hc.1.1.1.2,
          C.cmap_congr hc.1.1.2, dTerm.cmap_congr hc.1.2, e.cmap_congr hc.2]
    | .cId a a0 a1, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, a.cmap_congr hc.1.1, a0.cmap_congr hc.1.2, a1.cmap_congr hc.2]
    | .quotIn a, hc => by simp only [Tm.cmap, a.cmap_congr hc]
    | .quotEq a0 a1 rel _, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, a0.cmap_congr hc.1.1, a1.cmap_congr hc.1.2, rel.cmap_congr hc.2]
    | .quotTrunc x y p q _ _, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, x.cmap_congr hc.1.1.1, y.cmap_congr hc.1.1.2, p.cmap_congr hc.1.2,
          q.cmap_congr hc.2]
    | .quotRec C fn eq tr x, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, C.cmap_congr hc.1.1.1.1, fn.cmap_congr hc.1.1.1.2,
          eq.cmap_congr hc.1.1.2, tr.cmap_congr hc.1.2, x.cmap_congr hc.2]
    | .cQuot a r, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, a.cmap_congr hc.1, r.cmap_congr hc.2]
    | .inlP a, hc => by simp only [Tm.cmap, a.cmap_congr hc]
    | .inrP b, hc => by simp only [Tm.cmap, b.cmap_congr hc]
    | .glueP f0 g0 c _, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, f0.cmap_congr hc.1.1, g0.cmap_congr hc.1.2, c.cmap_congr hc.2]
    | .pushoutRec M fl fr fg x, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, M.cmap_congr hc.1.1.1.1, fl.cmap_congr hc.1.1.1.2,
          fr.cmap_congr hc.1.1.2, fg.cmap_congr hc.1.2, x.cmap_congr hc.2]
    | .cPushout a b c f0 g0, hc => by
        simp only [tmDeps, List.forall_mem_append] at hc
        simp only [Tm.cmap, a.cmap_congr hc.1.1.1.1, b.cmap_congr hc.1.1.1.2,
          c.cmap_congr hc.1.1.2, f0.cmap_congr hc.1.2, g0.cmap_congr hc.2]
end

theorem Decl.cmap_cmap (f g : DeclId → DeclId) (d : Decl) :
    (d.cmap g).cmap f = d.cmap fun c => f (g c) := by
  obtain ⟨A, k, u⟩ := d
  cases k <;> simp only [Decl.cmap, DeclKind.cmap, Ty.cmap_cmap, Tm.cmap_cmap]

theorem Decl.cmap_id (d : Decl) : (d.cmap fun c => c) = d := by
  obtain ⟨A, k, u⟩ := d
  cases k <;> simp only [Decl.cmap, DeclKind.cmap, Ty.cmap_id, Tm.cmap_id]

theorem Decl.cmap_congr {f g : DeclId → DeclId} {d : Decl} (h : ∀ c ∈ declDeps d, f c = g c) :
    d.cmap f = d.cmap g := by
  obtain ⟨A, k, u⟩ := d
  cases k <;> simp only [declDeps, List.mem_append] at h <;>
    simp only [Decl.cmap, DeclKind.cmap] <;>
    first
      | rw [Ty.cmap_congr A fun c hc => h c (.inl hc), Tm.cmap_congr _ fun c hc => h c (.inr hc)]
      | rw [Ty.cmap_congr A h]

theorem Decl.iface_cmap (f : DeclId → DeclId) (d : Decl) : (d.cmap f).iface = d.iface.cmap f := by
  obtain ⟨A, k, u⟩ := d
  cases k <;> rfl

theorem Decl.iface_deps {d : Decl} {c : DeclId} (h : c ∈ declDeps d.iface) : c ∈ declDeps d := by
  obtain ⟨A, k, u⟩ := d
  cases k <;> simp only [Decl.iface, declDeps,
          List.mem_append] at h ⊢ <;> first | exact h | exact .inl h

/-- A renumbering that can be undone on the numbers that occur loses nothing. -/
theorem Decl.cmap_inj {f h : DeclId → DeclId} {d e : Decl} (hd : ∀ c ∈ declDeps d, h (f c) = c)
    (he : ∀ c ∈ declDeps e, h (f c) = c) (heq : d.cmap f = e.cmap f) : d = e := by
  have := congrArg (Decl.cmap h) heq
  rwa [Decl.cmap_cmap, Decl.cmap_cmap, Decl.cmap_congr hd, Decl.cmap_congr he, Decl.cmap_id,
    Decl.cmap_id] at this

end Feijoa.Syntax
