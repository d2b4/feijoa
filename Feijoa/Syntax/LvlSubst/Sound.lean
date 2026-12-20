module

public import Feijoa.Syntax.SubstLaws
public import Feijoa.Syntax.LvlSubst.Defs

@[expose] public section

namespace Feijoa.Syntax

/-! ## Algebraic Laws (`lmap_id`, `lmap_comp`, Commutation with `dsubst`/`tren`/`tsubst`) -/

private theorem list_map_lmap_id : ∀ ls : List Lvl, ls.map (Lvl.lmap .lvar) = ls
  | [] => rfl
  | l :: ls => by simp only [List.map, Lvl.lmap_id, list_map_lmap_id ls]

private theorem list_map_lmap_comp (g f : Nat → Lvl) :
    ∀ ls : List Lvl, (ls.map (Lvl.lmap f)).map (Lvl.lmap g) = ls.map (Lvl.lmap (fun i => (f i).lmap g))
  | [] => rfl
  | l :: ls => by simp only [List.map, Lvl.lmap_comp, list_map_lmap_comp g f ls]

mutual
  theorem Ty.lmap_id {d n : Nat} : (A : Ty d n) → A.lmap .lvar = A
    | .empty | .unit | .bool | .nat | .s1 => rfl
    | .sum A B => by simp only [Ty.lmap, A.lmap_id, B.lmap_id]
    | .pi A B => by simp only [Ty.lmap, A.lmap_id, B.lmap_id]
    | .sigma A B => by simp only [Ty.lmap, A.lmap_id, B.lmap_id]
    | .pathP A a0 a1 => by simp only [Ty.lmap, A.lmap_id, a0.lmap_id, a1.lmap_id]
    | .u l => by simp only [Ty.lmap, Lvl.lmap_id]
    | .el a => by simp only [Ty.lmap, a.lmap_id]
    | .glue _ T e B => by simp only [Ty.lmap, T.lmap_id, e.lmap_id, B.lmap_id]
    | .list A | .susp A | .trunc A => by simp only [Ty.lmap, A.lmap_id]
    | .id A a0 a1 => by simp only [Ty.lmap, A.lmap_id, a0.lmap_id, a1.lmap_id]
    | .quot A R => by simp only [Ty.lmap, A.lmap_id, R.lmap_id]
    | .pushout A B C f0 g0 => by
        simp only [Ty.lmap, A.lmap_id, B.lmap_id, C.lmap_id, f0.lmap_id, g0.lmap_id]

  theorem Tm.lmap_id {d n : Nat} : (t : Tm d n) → t.lmap .lvar = t
    | .var _ | .tt | .true | .false | .zero | .natLit _ | .abort | .nil | .base | .loop _
    | .north | .south => rfl
    | .const _ ls => by simp only [Tm.lmap, list_map_lmap_id]
    | .emptyRec C t => by simp only [Tm.lmap, C.lmap_id, t.lmap_id]
    | .boolRec C t u0 u1 => by simp only [Tm.lmap, C.lmap_id, t.lmap_id, u0.lmap_id, u1.lmap_id]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _
    | .lift t | .cList t | .merid t _ | .cSusp t | .inTrunc t | .cTrunc t | .quotIn t
    | .inlP t | .inrP t => by
        simp only [Tm.lmap, t.lmap_id]
    | .natRec C z s t => by simp only [Tm.lmap, C.lmap_id, z.lmap_id, s.lmap_id, t.lmap_id]
    | .sumRec C u v t => by simp only [Tm.lmap, C.lmap_id, u.lmap_id, v.lmap_id, t.lmap_id]
    | .lam A t => by simp only [Tm.lmap, A.lmap_id, t.lmap_id]
    | .app f u | .pair f u | .split _ f _ u | .cSum f u | .cPi f u | .cSigma f u
    | .cons f u | .squash f u _ | .cQuot f u => by simp only [Tm.lmap, f.lmap_id, u.lmap_id]
    | .com A _ _ _ t b | .fhcom A _ _ _ t b => by simp only [Tm.lmap, A.lmap_id, t.lmap_id, b.lmap_id]
    | .ann t A => by simp only [Tm.lmap, t.lmap_id, A.lmap_id]
    | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => by simp only [Tm.lmap, Lvl.lmap_id]
    | .cU l j => by simp only [Tm.lmap, Lvl.lmap_id]
    | .cPathP a a0 a1 => by simp only [Tm.lmap, a.lmap_id, a0.lmap_id, a1.lmap_id]
    | .cGlue _ t e b => by simp only [Tm.lmap, t.lmap_id, e.lmap_id, b.lmap_id]
    | .glueTm _ T e B t a => by
        simp only [Tm.lmap, T.lmap_id, e.lmap_id, B.lmap_id, t.lmap_id, a.lmap_id]
    | .unglue _ e B g => by simp only [Tm.lmap, e.lmap_id, B.lmap_id, g.lmap_id]
    | .listRec C z c xs => by simp only [Tm.lmap, C.lmap_id, z.lmap_id, c.lmap_id, xs.lmap_id]
    | .s1Rec C b l x => by simp only [Tm.lmap, C.lmap_id, b.lmap_id, l.lmap_id, x.lmap_id]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.lmap, C.lmap_id, nTerm.lmap_id, sTerm.lmap_id, m.lmap_id, x.lmap_id]
    | .coeHit A _ _ b => by simp only [Tm.lmap, A.lmap_id, b.lmap_id]
    | .truncRec C f sq x => by simp only [Tm.lmap, C.lmap_id, f.lmap_id, sq.lmap_id, x.lmap_id]
    | .idIn _ p => by simp only [Tm.lmap, p.lmap_id]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.lmap, A.lmap_id, a0.lmap_id, C.lmap_id, dTerm.lmap_id, e.lmap_id]
    | .cId a a0 a1 => by simp only [Tm.lmap, a.lmap_id, a0.lmap_id, a1.lmap_id]
    | .quotEq a0 a1 rel _ | .glueP a0 a1 rel _ => by simp only [Tm.lmap, a0.lmap_id, a1.lmap_id, rel.lmap_id]
    | .quotTrunc x y p q _ _ => by simp only [Tm.lmap, x.lmap_id, y.lmap_id, p.lmap_id, q.lmap_id]
    | .quotRec C f eq tr x => by
        simp only [Tm.lmap, C.lmap_id, f.lmap_id, eq.lmap_id, tr.lmap_id, x.lmap_id]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.lmap, M.lmap_id, fl.lmap_id, fr.lmap_id, fg.lmap_id, x.lmap_id]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.lmap, a.lmap_id, b.lmap_id, c.lmap_id, f0.lmap_id, g0.lmap_id]
end

mutual
  theorem Ty.lmap_comp {d n : Nat} (g f : Nat → Lvl) :
      (A : Ty d n) → (A.lmap f).lmap g = A.lmap (fun i => (f i).lmap g)
    | .empty | .unit | .bool | .nat | .s1 => rfl
    | .sum A B => by simp only [Ty.lmap, A.lmap_comp, B.lmap_comp]
    | .pi A B => by simp only [Ty.lmap, A.lmap_comp, B.lmap_comp]
    | .sigma A B => by simp only [Ty.lmap, A.lmap_comp, B.lmap_comp]
    | .pathP A a0 a1 => by simp only [Ty.lmap, A.lmap_comp, a0.lmap_comp, a1.lmap_comp]
    | .u l => by simp only [Ty.lmap, Lvl.lmap_comp]
    | .el a => by simp only [Ty.lmap, a.lmap_comp]
    | .glue _ T e B => by simp only [Ty.lmap, T.lmap_comp, e.lmap_comp, B.lmap_comp]
    | .list A | .susp A | .trunc A => by simp only [Ty.lmap, A.lmap_comp]
    | .id A a0 a1 => by simp only [Ty.lmap, A.lmap_comp, a0.lmap_comp, a1.lmap_comp]
    | .quot A R => by simp only [Ty.lmap, A.lmap_comp, R.lmap_comp]
    | .pushout A B C f0 g0 => by
        simp only [Ty.lmap, A.lmap_comp, B.lmap_comp, C.lmap_comp, f0.lmap_comp, g0.lmap_comp]

  theorem Tm.lmap_comp {d n : Nat} (g f : Nat → Lvl) :
      (t : Tm d n) → (t.lmap f).lmap g = t.lmap (fun i => (f i).lmap g)
    | .var _ | .tt | .true | .false | .zero | .natLit _ | .abort | .nil | .base | .loop _
    | .north | .south => rfl
    | .const _ ls => by simp only [Tm.lmap, list_map_lmap_comp]
    | .emptyRec C t => by simp only [Tm.lmap, C.lmap_comp, t.lmap_comp]
    | .boolRec C t u0 u1 => by simp only [Tm.lmap, C.lmap_comp, t.lmap_comp, u0.lmap_comp, u1.lmap_comp]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _
    | .lift t | .cList t | .merid t _ | .cSusp t | .inTrunc t | .cTrunc t | .quotIn t
    | .inlP t | .inrP t => by
        simp only [Tm.lmap, t.lmap_comp]
    | .natRec C z s t => by simp only [Tm.lmap, C.lmap_comp, z.lmap_comp, s.lmap_comp, t.lmap_comp]
    | .sumRec C u v t => by simp only [Tm.lmap, C.lmap_comp, u.lmap_comp, v.lmap_comp, t.lmap_comp]
    | .lam A t => by simp only [Tm.lmap, A.lmap_comp, t.lmap_comp]
    | .app fn u | .pair fn u | .split _ fn _ u | .cSum fn u | .cPi fn u | .cSigma fn u
    | .cons fn u | .squash fn u _ | .cQuot fn u => by simp only [Tm.lmap, fn.lmap_comp, u.lmap_comp]
    | .com A _ _ _ t b | .fhcom A _ _ _ t b => by simp only [Tm.lmap, A.lmap_comp, t.lmap_comp, b.lmap_comp]
    | .ann t A => by simp only [Tm.lmap, t.lmap_comp, A.lmap_comp]
    | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => by simp only [Tm.lmap, Lvl.lmap_comp]
    | .cU l j => by simp only [Tm.lmap, Lvl.lmap_comp]
    | .cPathP a a0 a1 => by simp only [Tm.lmap, a.lmap_comp, a0.lmap_comp, a1.lmap_comp]
    | .cGlue _ t e b => by simp only [Tm.lmap, t.lmap_comp, e.lmap_comp, b.lmap_comp]
    | .glueTm _ T e B t a => by
        simp only [Tm.lmap, T.lmap_comp, e.lmap_comp, B.lmap_comp, t.lmap_comp, a.lmap_comp]
    | .unglue _ e B h => by simp only [Tm.lmap, e.lmap_comp, B.lmap_comp, h.lmap_comp]
    | .listRec C z c xs => by simp only [Tm.lmap, C.lmap_comp, z.lmap_comp, c.lmap_comp, xs.lmap_comp]
    | .s1Rec C b l x => by simp only [Tm.lmap, C.lmap_comp, b.lmap_comp, l.lmap_comp, x.lmap_comp]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.lmap, C.lmap_comp, nTerm.lmap_comp, sTerm.lmap_comp, m.lmap_comp, x.lmap_comp]
    | .coeHit A _ _ b => by simp only [Tm.lmap, A.lmap_comp, b.lmap_comp]
    | .truncRec C fn sq x => by simp only [Tm.lmap, C.lmap_comp, fn.lmap_comp, sq.lmap_comp, x.lmap_comp]
    | .idIn _ p => by simp only [Tm.lmap, p.lmap_comp]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.lmap, A.lmap_comp, a0.lmap_comp, C.lmap_comp, dTerm.lmap_comp, e.lmap_comp]
    | .cId a a0 a1 => by simp only [Tm.lmap, a.lmap_comp, a0.lmap_comp, a1.lmap_comp]
    | .quotEq a0 a1 rel _ | .glueP a0 a1 rel _ => by simp only [Tm.lmap, a0.lmap_comp, a1.lmap_comp, rel.lmap_comp]
    | .quotTrunc x y p q _ _ => by simp only [Tm.lmap, x.lmap_comp, y.lmap_comp, p.lmap_comp, q.lmap_comp]
    | .quotRec C fn eq tr x => by
        simp only [Tm.lmap, C.lmap_comp, fn.lmap_comp, eq.lmap_comp, tr.lmap_comp, x.lmap_comp]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.lmap, M.lmap_comp, fl.lmap_comp, fr.lmap_comp, fg.lmap_comp, x.lmap_comp]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.lmap, a.lmap_comp, b.lmap_comp, c.lmap_comp, f0.lmap_comp, g0.lmap_comp]
end

theorem Ty.lmap_lsubst {d n : Nat} (f : Nat → Lvl) (ls : List Lvl) (A : Ty d n) :
    (A.lsubst ls).lmap f = A.lsubst (ls.map (Lvl.lmap f)) := by
  rw [Ty.lsubst, Ty.lsubst, Ty.lmap_comp]
  have hfn : (fun i => (ls.getD i .zero).lmap f) = (fun i => (ls.map (Lvl.lmap f)).getD i .zero) := by
    funext i; simp only [List.getD, List.getElem?_map]; cases ls[i]? <;> rfl
  rw [hfn]

theorem Tm.lmap_lsubst {d n : Nat} (f : Nat → Lvl) (ls : List Lvl) (t : Tm d n) :
    (t.lsubst ls).lmap f = t.lsubst (ls.map (Lvl.lmap f)) := by
  rw [Tm.lsubst, Tm.lsubst, Tm.lmap_comp]
  have hfn : (fun i => (ls.getD i .zero).lmap f) = (fun i => (ls.map (Lvl.lmap f)).getD i .zero) := by
    funext i; simp only [List.getD, List.getElem?_map]; cases ls[i]? <;> rfl
  rw [hfn]

mutual
  theorem Ty.dsubst_lmap_comm {k d n : Nat} (σ : DSub k d) (f : Nat → Lvl) :
      (A : Ty d n) → (A.lmap f).dsubst σ = (A.dsubst σ).lmap f
    | .empty | .unit | .bool | .nat | .s1 | .u _ => rfl
    | .sum A B => by simp only [Ty.lmap, Ty.dsubst, A.dsubst_lmap_comm, B.dsubst_lmap_comm]
    | .pi A B => by simp only [Ty.lmap, Ty.dsubst, A.dsubst_lmap_comm, B.dsubst_lmap_comm]
    | .sigma A B => by simp only [Ty.lmap, Ty.dsubst, A.dsubst_lmap_comm, B.dsubst_lmap_comm]
    | .pathP A a0 a1 => by
        simp only [Ty.lmap, Ty.dsubst, A.dsubst_lmap_comm, a0.dsubst_lmap_comm, a1.dsubst_lmap_comm]
    | .el a => by simp only [Ty.lmap, Ty.dsubst, a.dsubst_lmap_comm]
    | .glue _ T e B => by
        simp only [Ty.lmap, Ty.dsubst, T.dsubst_lmap_comm, e.dsubst_lmap_comm, B.dsubst_lmap_comm]
    | .list A | .susp A | .trunc A => by simp only [Ty.lmap, Ty.dsubst, A.dsubst_lmap_comm]
    | .id A a0 a1 => by
        simp only [Ty.lmap, Ty.dsubst, A.dsubst_lmap_comm, a0.dsubst_lmap_comm, a1.dsubst_lmap_comm]
    | .quot A R => by simp only [Ty.lmap, Ty.dsubst, A.dsubst_lmap_comm, R.dsubst_lmap_comm]
    | .pushout A B C f0 g0 => by
        simp only [Ty.lmap, Ty.dsubst, A.dsubst_lmap_comm, B.dsubst_lmap_comm, C.dsubst_lmap_comm,
          f0.dsubst_lmap_comm, g0.dsubst_lmap_comm]

  theorem Tm.dsubst_lmap_comm {k d n : Nat} (σ : DSub k d) (f : Nat → Lvl) :
      (t : Tm d n) → (t.lmap f).dsubst σ = (t.dsubst σ).lmap f
    | .var _ | .const _ _ | .tt | .true | .false | .zero | .natLit _ | .abort | .nil | .base | .loop _
    | .north | .south | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .cS1 _ => rfl
    | .emptyRec C t => by simp only [Tm.lmap, Tm.dsubst, C.dsubst_lmap_comm, t.dsubst_lmap_comm]
    | .boolRec C t u0 u1 => by
        simp only [Tm.lmap, Tm.dsubst, C.dsubst_lmap_comm, t.dsubst_lmap_comm,
          u0.dsubst_lmap_comm, u1.dsubst_lmap_comm]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _
    | .lift t | .cList t | .merid t _ | .cSusp t | .inTrunc t | .cTrunc t | .quotIn t
    | .inlP t | .inrP t => by
        simp only [Tm.lmap, Tm.dsubst, t.dsubst_lmap_comm]
    | .natRec C z s t => by
        simp only [Tm.lmap, Tm.dsubst, C.dsubst_lmap_comm, z.dsubst_lmap_comm,
          s.dsubst_lmap_comm, t.dsubst_lmap_comm]
    | .sumRec C u v t => by
        simp only [Tm.lmap, Tm.dsubst, C.dsubst_lmap_comm, u.dsubst_lmap_comm,
          v.dsubst_lmap_comm, t.dsubst_lmap_comm]
    | .lam A t => by simp only [Tm.lmap, Tm.dsubst, A.dsubst_lmap_comm, t.dsubst_lmap_comm]
    | .app fn u | .pair fn u | .split _ fn _ u | .cSum fn u | .cPi fn u | .cSigma fn u
    | .cons fn u | .squash fn u _ | .cQuot fn u => by
        simp only [Tm.lmap, Tm.dsubst, fn.dsubst_lmap_comm, u.dsubst_lmap_comm]
    | .com A _ _ _ t b | .fhcom A _ _ _ t b => by
        simp only [Tm.lmap, Tm.dsubst, A.dsubst_lmap_comm, t.dsubst_lmap_comm, b.dsubst_lmap_comm]
    | .ann t A => by simp only [Tm.lmap, Tm.dsubst, t.dsubst_lmap_comm, A.dsubst_lmap_comm]
    | .cPathP a a0 a1 => by
        simp only [Tm.lmap, Tm.dsubst, a.dsubst_lmap_comm, a0.dsubst_lmap_comm, a1.dsubst_lmap_comm]
    | .cGlue _ t e b => by
        simp only [Tm.lmap, Tm.dsubst, t.dsubst_lmap_comm, e.dsubst_lmap_comm, b.dsubst_lmap_comm]
    | .glueTm _ T e B t a => by
        simp only [Tm.lmap, Tm.dsubst, T.dsubst_lmap_comm, e.dsubst_lmap_comm, B.dsubst_lmap_comm,
          t.dsubst_lmap_comm, a.dsubst_lmap_comm]
    | .unglue _ e B g => by
        simp only [Tm.lmap, Tm.dsubst, e.dsubst_lmap_comm, B.dsubst_lmap_comm, g.dsubst_lmap_comm]
    | .listRec C z c xs => by
        simp only [Tm.lmap, Tm.dsubst, C.dsubst_lmap_comm, z.dsubst_lmap_comm,
          c.dsubst_lmap_comm, xs.dsubst_lmap_comm]
    | .s1Rec C b l x => by
        simp only [Tm.lmap, Tm.dsubst, C.dsubst_lmap_comm, b.dsubst_lmap_comm,
          l.dsubst_lmap_comm, x.dsubst_lmap_comm]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.lmap, Tm.dsubst, C.dsubst_lmap_comm, nTerm.dsubst_lmap_comm,
          sTerm.dsubst_lmap_comm, m.dsubst_lmap_comm, x.dsubst_lmap_comm]
    | .coeHit A _ _ b => by
        simp only [Tm.lmap, Tm.dsubst, A.dsubst_lmap_comm, b.dsubst_lmap_comm]
    | .truncRec C fn sq x => by
        simp only [Tm.lmap, Tm.dsubst, C.dsubst_lmap_comm, fn.dsubst_lmap_comm,
          sq.dsubst_lmap_comm, x.dsubst_lmap_comm]
    | .idIn _ p => by simp only [Tm.lmap, Tm.dsubst, p.dsubst_lmap_comm]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.lmap, Tm.dsubst, A.dsubst_lmap_comm, a0.dsubst_lmap_comm, C.dsubst_lmap_comm,
          dTerm.dsubst_lmap_comm, e.dsubst_lmap_comm]
    | .cId a a0 a1 => by
        simp only [Tm.lmap, Tm.dsubst, a.dsubst_lmap_comm, a0.dsubst_lmap_comm, a1.dsubst_lmap_comm]
    | .quotEq a0 a1 rel _ | .glueP a0 a1 rel _ => by
        simp only [Tm.lmap, Tm.dsubst, a0.dsubst_lmap_comm, a1.dsubst_lmap_comm, rel.dsubst_lmap_comm]
    | .quotTrunc x y p q _ _ => by
        simp only [Tm.lmap, Tm.dsubst, x.dsubst_lmap_comm, y.dsubst_lmap_comm,
          p.dsubst_lmap_comm, q.dsubst_lmap_comm]
    | .quotRec C fn eq tr x => by
        simp only [Tm.lmap, Tm.dsubst, C.dsubst_lmap_comm, fn.dsubst_lmap_comm,
          eq.dsubst_lmap_comm, tr.dsubst_lmap_comm, x.dsubst_lmap_comm]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.lmap, Tm.dsubst, M.dsubst_lmap_comm, fl.dsubst_lmap_comm, fr.dsubst_lmap_comm,
          fg.dsubst_lmap_comm, x.dsubst_lmap_comm]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.lmap, Tm.dsubst, a.dsubst_lmap_comm, b.dsubst_lmap_comm, c.dsubst_lmap_comm,
          f0.dsubst_lmap_comm, g0.dsubst_lmap_comm]
end

mutual
  theorem Ty.tren_lmap_comm {d m n : Nat} (ρ : TRen m n) (f : Nat → Lvl) :
      (A : Ty d n) → (A.lmap f).tren ρ = (A.tren ρ).lmap f
    | .empty | .unit | .bool | .nat | .s1 | .u _ => rfl
    | .sum A B => by simp only [Ty.lmap, Ty.tren, A.tren_lmap_comm, B.tren_lmap_comm]
    | .pi A B => by simp only [Ty.lmap, Ty.tren, A.tren_lmap_comm, B.tren_lmap_comm]
    | .sigma A B => by simp only [Ty.lmap, Ty.tren, A.tren_lmap_comm, B.tren_lmap_comm]
    | .pathP A a0 a1 => by
        simp only [Ty.lmap, Ty.tren, A.tren_lmap_comm, a0.tren_lmap_comm, a1.tren_lmap_comm]
    | .el a => by simp only [Ty.lmap, Ty.tren, a.tren_lmap_comm]
    | .glue _ T e B => by
        simp only [Ty.lmap, Ty.tren, T.tren_lmap_comm, e.tren_lmap_comm, B.tren_lmap_comm]
    | .list A | .susp A | .trunc A => by simp only [Ty.lmap, Ty.tren, A.tren_lmap_comm]
    | .id A a0 a1 => by
        simp only [Ty.lmap, Ty.tren, A.tren_lmap_comm, a0.tren_lmap_comm, a1.tren_lmap_comm]
    | .quot A R => by simp only [Ty.lmap, Ty.tren, A.tren_lmap_comm, R.tren_lmap_comm]
    | .pushout A B C f0 g0 => by
        simp only [Ty.lmap, Ty.tren, A.tren_lmap_comm, B.tren_lmap_comm, C.tren_lmap_comm,
          f0.tren_lmap_comm, g0.tren_lmap_comm]

  theorem Tm.tren_lmap_comm {d m n : Nat} (ρ : TRen m n) (f : Nat → Lvl) :
      (t : Tm d n) → (t.lmap f).tren ρ = (t.tren ρ).lmap f
    | .var _ | .const _ _ | .tt | .true | .false | .zero | .natLit _ | .abort | .nil | .base | .loop _
    | .north | .south | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .cS1 _ => rfl
    | .emptyRec C t => by simp only [Tm.lmap, Tm.tren, C.tren_lmap_comm, t.tren_lmap_comm]
    | .boolRec C t u0 u1 => by
        simp only [Tm.lmap, Tm.tren, C.tren_lmap_comm, t.tren_lmap_comm,
          u0.tren_lmap_comm, u1.tren_lmap_comm]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _
    | .lift t | .cList t | .merid t _ | .cSusp t | .inTrunc t | .cTrunc t | .quotIn t
    | .inlP t | .inrP t => by
        simp only [Tm.lmap, Tm.tren, t.tren_lmap_comm]
    | .natRec C z s t => by
        simp only [Tm.lmap, Tm.tren, C.tren_lmap_comm, z.tren_lmap_comm,
          s.tren_lmap_comm, t.tren_lmap_comm]
    | .sumRec C u v t => by
        simp only [Tm.lmap, Tm.tren, C.tren_lmap_comm, u.tren_lmap_comm,
          v.tren_lmap_comm, t.tren_lmap_comm]
    | .lam A t => by simp only [Tm.lmap, Tm.tren, A.tren_lmap_comm, t.tren_lmap_comm]
    | .app fn u | .pair fn u | .split _ fn _ u | .cSum fn u | .cPi fn u | .cSigma fn u
    | .cons fn u | .squash fn u _ | .cQuot fn u => by
        simp only [Tm.lmap, Tm.tren, fn.tren_lmap_comm, u.tren_lmap_comm]
    | .com A _ _ _ t b | .fhcom A _ _ _ t b => by
        simp only [Tm.lmap, Tm.tren, A.tren_lmap_comm, t.tren_lmap_comm, b.tren_lmap_comm]
    | .ann t A => by simp only [Tm.lmap, Tm.tren, t.tren_lmap_comm, A.tren_lmap_comm]
    | .cPathP a a0 a1 => by
        simp only [Tm.lmap, Tm.tren, a.tren_lmap_comm, a0.tren_lmap_comm, a1.tren_lmap_comm]
    | .cGlue _ t e b => by
        simp only [Tm.lmap, Tm.tren, t.tren_lmap_comm, e.tren_lmap_comm, b.tren_lmap_comm]
    | .glueTm _ T e B t a => by
        simp only [Tm.lmap, Tm.tren, T.tren_lmap_comm, e.tren_lmap_comm, B.tren_lmap_comm,
          t.tren_lmap_comm, a.tren_lmap_comm]
    | .unglue _ e B g => by
        simp only [Tm.lmap, Tm.tren, e.tren_lmap_comm, B.tren_lmap_comm, g.tren_lmap_comm]
    | .listRec C z c xs => by
        simp only [Tm.lmap, Tm.tren, C.tren_lmap_comm, z.tren_lmap_comm,
          c.tren_lmap_comm, xs.tren_lmap_comm]
    | .s1Rec C b l x => by
        simp only [Tm.lmap, Tm.tren, C.tren_lmap_comm, b.tren_lmap_comm,
          l.tren_lmap_comm, x.tren_lmap_comm]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.lmap, Tm.tren, C.tren_lmap_comm, nTerm.tren_lmap_comm,
          sTerm.tren_lmap_comm, m.tren_lmap_comm, x.tren_lmap_comm]
    | .coeHit A _ _ b => by
        simp only [Tm.lmap, Tm.tren, A.tren_lmap_comm, b.tren_lmap_comm]
    | .truncRec C fn sq x => by
        simp only [Tm.lmap, Tm.tren, C.tren_lmap_comm, fn.tren_lmap_comm,
          sq.tren_lmap_comm, x.tren_lmap_comm]
    | .idIn _ p => by simp only [Tm.lmap, Tm.tren, p.tren_lmap_comm]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.lmap, Tm.tren, A.tren_lmap_comm, a0.tren_lmap_comm, C.tren_lmap_comm,
          dTerm.tren_lmap_comm, e.tren_lmap_comm]
    | .cId a a0 a1 => by
        simp only [Tm.lmap, Tm.tren, a.tren_lmap_comm, a0.tren_lmap_comm, a1.tren_lmap_comm]
    | .quotEq a0 a1 rel _ | .glueP a0 a1 rel _ => by
        simp only [Tm.lmap, Tm.tren, a0.tren_lmap_comm, a1.tren_lmap_comm, rel.tren_lmap_comm]
    | .quotTrunc x y p q _ _ => by
        simp only [Tm.lmap, Tm.tren, x.tren_lmap_comm, y.tren_lmap_comm,
          p.tren_lmap_comm, q.tren_lmap_comm]
    | .quotRec C fn eq tr x => by
        simp only [Tm.lmap, Tm.tren, C.tren_lmap_comm, fn.tren_lmap_comm,
          eq.tren_lmap_comm, tr.tren_lmap_comm, x.tren_lmap_comm]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.lmap, Tm.tren, M.tren_lmap_comm, fl.tren_lmap_comm, fr.tren_lmap_comm,
          fg.tren_lmap_comm, x.tren_lmap_comm]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.lmap, Tm.tren, a.tren_lmap_comm, b.tren_lmap_comm, c.tren_lmap_comm,
          f0.tren_lmap_comm, g0.tren_lmap_comm]
end

theorem TSub.lmap_lift {d m n : Nat} (f : Nat → Lvl) (γ : TSub d m n) :
    TSub.lmap f (TSub.lift γ) = TSub.lift (TSub.lmap f γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.lmap, TSub.lift, Fin.cases_succ, Tm.tren_lmap_comm]

theorem TSub.lmap_lift2 {d m n : Nat} (f : Nat → Lvl) (γ : TSub d m n) :
    TSub.lmap f (TSub.lift2 γ) = TSub.lift2 (TSub.lmap f γ) := by
  simp only [TSub.lift2, TSub.lmap_lift]

theorem TSub.lmap_lift3 {d m n : Nat} (f : Nat → Lvl) (γ : TSub d m n) :
    TSub.lmap f (TSub.lift3 γ) = TSub.lift3 (TSub.lmap f γ) := by
  simp only [TSub.lift3, TSub.lmap_lift, TSub.lmap_lift2]

theorem TSub.lmap_dshift {d m n : Nat} (f : Nat → Lvl) (γ : TSub d m n) :
    TSub.lmap f (TSub.dshift γ) = TSub.dshift (TSub.lmap f γ) := by
  funext x
  simp only [TSub.lmap, TSub.dshift, TSub.dsubst, Tm.dsubst_lmap_comm]

mutual
  theorem Ty.tsubst_lmap_comm {d m n : Nat} (γ : TSub d m n) (f : Nat → Lvl) :
      (A : Ty d n) → (A.lmap f).tsubst (TSub.lmap f γ) = (A.tsubst γ).lmap f
    | .empty | .unit | .bool | .nat | .s1 | .u _ => rfl
    | .sum A B => by simp only [Ty.lmap, Ty.tsubst, A.tsubst_lmap_comm, B.tsubst_lmap_comm]
    | .pi A B => by
        simp only [Ty.lmap, Ty.tsubst, A.tsubst_lmap_comm, ← TSub.lmap_lift, B.tsubst_lmap_comm]
    | .sigma A B => by
        simp only [Ty.lmap, Ty.tsubst, A.tsubst_lmap_comm, ← TSub.lmap_lift, B.tsubst_lmap_comm]
    | .pathP A a0 a1 => by
        simp only [Ty.lmap, Ty.tsubst, ← TSub.lmap_dshift, A.tsubst_lmap_comm,
          a0.tsubst_lmap_comm, a1.tsubst_lmap_comm]
    | .el a => by simp only [Ty.lmap, Ty.tsubst, a.tsubst_lmap_comm]
    | .glue _ T e B => by
        simp only [Ty.lmap, Ty.tsubst, T.tsubst_lmap_comm, e.tsubst_lmap_comm, B.tsubst_lmap_comm]
    | .list A | .susp A | .trunc A => by simp only [Ty.lmap, Ty.tsubst, A.tsubst_lmap_comm]
    | .id A a0 a1 => by
        simp only [Ty.lmap, Ty.tsubst, A.tsubst_lmap_comm, a0.tsubst_lmap_comm, a1.tsubst_lmap_comm]
    | .quot A R => by
        simp only [Ty.lmap, Ty.tsubst, ← TSub.lmap_lift2, A.tsubst_lmap_comm, R.tsubst_lmap_comm]
    | .pushout A B C f0 g0 => by
        simp only [Ty.lmap, Ty.tsubst, A.tsubst_lmap_comm, B.tsubst_lmap_comm, C.tsubst_lmap_comm,
          f0.tsubst_lmap_comm, g0.tsubst_lmap_comm]

  theorem Tm.tsubst_lmap_comm {d m n : Nat} (γ : TSub d m n) (f : Nat → Lvl) :
      (t : Tm d n) → (t.lmap f).tsubst (TSub.lmap f γ) = (t.tsubst γ).lmap f
    | .var _ => rfl
    | .const _ _ | .tt | .true | .false | .zero | .natLit _ | .abort | .nil | .base | .loop _
    | .north | .south | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .cS1 _ => rfl
    | .emptyRec C t => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift, C.tsubst_lmap_comm, t.tsubst_lmap_comm]
    | .boolRec C t u0 u1 => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift, C.tsubst_lmap_comm, t.tsubst_lmap_comm,
          u0.tsubst_lmap_comm, u1.tsubst_lmap_comm]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .papp t _
    | .lift t | .cList t | .merid t _ | .cSusp t | .inTrunc t | .cTrunc t | .quotIn t
    | .inlP t | .inrP t => by
        simp only [Tm.lmap, Tm.tsubst, t.tsubst_lmap_comm]
    | .plam t => by simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_dshift, t.tsubst_lmap_comm]
    | .natRec C z s t => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift, ← TSub.lmap_lift2,
          C.tsubst_lmap_comm, z.tsubst_lmap_comm, s.tsubst_lmap_comm, t.tsubst_lmap_comm]
    | .sumRec C u v t => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift,
          C.tsubst_lmap_comm, u.tsubst_lmap_comm, v.tsubst_lmap_comm, t.tsubst_lmap_comm]
    | .lam A t => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift, A.tsubst_lmap_comm, t.tsubst_lmap_comm]
    | .app fn u | .pair fn u | .split _ fn _ u | .cSum fn u | .cons fn u | .squash fn u _ => by
        simp only [Tm.lmap, Tm.tsubst, fn.tsubst_lmap_comm, u.tsubst_lmap_comm]
    | .cPi a b | .cSigma a b => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift, a.tsubst_lmap_comm, b.tsubst_lmap_comm]
    | .com A _ _ _ t b => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_dshift,
          A.tsubst_lmap_comm, t.tsubst_lmap_comm, b.tsubst_lmap_comm]
    | .fhcom A _ _ _ t b => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_dshift,
          A.tsubst_lmap_comm, t.tsubst_lmap_comm, b.tsubst_lmap_comm]
    | .ann t A => by simp only [Tm.lmap, Tm.tsubst, t.tsubst_lmap_comm, A.tsubst_lmap_comm]
    | .cPathP a a0 a1 => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_dshift,
          a.tsubst_lmap_comm, a0.tsubst_lmap_comm, a1.tsubst_lmap_comm]
    | .cGlue _ t e b => by
        simp only [Tm.lmap, Tm.tsubst, t.tsubst_lmap_comm, e.tsubst_lmap_comm, b.tsubst_lmap_comm]
    | .glueTm _ T e B t a => by
        simp only [Tm.lmap, Tm.tsubst, T.tsubst_lmap_comm, e.tsubst_lmap_comm, B.tsubst_lmap_comm,
          t.tsubst_lmap_comm, a.tsubst_lmap_comm]
    | .unglue _ e B g => by
        simp only [Tm.lmap, Tm.tsubst, e.tsubst_lmap_comm, B.tsubst_lmap_comm, g.tsubst_lmap_comm]
    | .listRec C z c xs => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift, ← TSub.lmap_lift3,
          C.tsubst_lmap_comm, z.tsubst_lmap_comm, c.tsubst_lmap_comm, xs.tsubst_lmap_comm]
    | .s1Rec C b l x => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift, ← TSub.lmap_dshift,
          C.tsubst_lmap_comm, b.tsubst_lmap_comm, l.tsubst_lmap_comm, x.tsubst_lmap_comm]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift, ← TSub.lmap_dshift,
          C.tsubst_lmap_comm, nTerm.tsubst_lmap_comm, sTerm.tsubst_lmap_comm,
          m.tsubst_lmap_comm, x.tsubst_lmap_comm]
    | .coeHit A _ _ b => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_dshift, A.tsubst_lmap_comm, b.tsubst_lmap_comm]
    | .truncRec C fn sq x => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift,
          C.tsubst_lmap_comm, fn.tsubst_lmap_comm, sq.tsubst_lmap_comm, x.tsubst_lmap_comm]
    | .idIn _ p => by simp only [Tm.lmap, Tm.tsubst, p.tsubst_lmap_comm]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift2, A.tsubst_lmap_comm, a0.tsubst_lmap_comm,
          C.tsubst_lmap_comm, dTerm.tsubst_lmap_comm, e.tsubst_lmap_comm]
    | .cId a a0 a1 => by
        simp only [Tm.lmap, Tm.tsubst, a.tsubst_lmap_comm, a0.tsubst_lmap_comm, a1.tsubst_lmap_comm]
    | .quotEq a0 a1 rel _ | .glueP a0 a1 rel _ => by
        simp only [Tm.lmap, Tm.tsubst, a0.tsubst_lmap_comm, a1.tsubst_lmap_comm, rel.tsubst_lmap_comm]
    | .quotTrunc x y p q _ _ => by
        simp only [Tm.lmap, Tm.tsubst, x.tsubst_lmap_comm, y.tsubst_lmap_comm,
          p.tsubst_lmap_comm, q.tsubst_lmap_comm]
    | .quotRec C fn eq tr x => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift, C.tsubst_lmap_comm, fn.tsubst_lmap_comm,
          eq.tsubst_lmap_comm, tr.tsubst_lmap_comm, x.tsubst_lmap_comm]
    | .cQuot a r => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift2, a.tsubst_lmap_comm, r.tsubst_lmap_comm]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.lmap, Tm.tsubst, ← TSub.lmap_lift, ← TSub.lmap_dshift,
          M.tsubst_lmap_comm, fl.tsubst_lmap_comm, fr.tsubst_lmap_comm,
          fg.tsubst_lmap_comm, x.tsubst_lmap_comm]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.lmap, Tm.tsubst, a.tsubst_lmap_comm, b.tsubst_lmap_comm, c.tsubst_lmap_comm,
          f0.tsubst_lmap_comm, g0.tsubst_lmap_comm]
end

/-! ## Corollaries for Single/Double/Triple/Closed Substitutions, Contexts & Reducts -/

theorem Ty.dsubst1_lmap {d n : Nat} (f : Nat → Lvl) (A : Ty (d + 1) n) (r : Dim d) :
    (A.dsubst1 r).lmap f = (A.lmap f).dsubst1 r := (A.dsubst_lmap_comm _ f).symm

theorem Tm.dsubst1_lmap {d n : Nat} (f : Nat → Lvl) (t : Tm (d + 1) n) (r : Dim d) :
    (t.dsubst1 r).lmap f = (t.lmap f).dsubst1 r := (t.dsubst_lmap_comm _ f).symm

theorem Ty.dshift_lmap {d n : Nat} (f : Nat → Lvl) (A : Ty d n) :
    A.dshift.lmap f = (A.lmap f).dshift := (A.dsubst_lmap_comm _ f).symm

theorem Tm.dshift_lmap {d n : Nat} (f : Nat → Lvl) (t : Tm d n) :
    t.dshift.lmap f = (t.lmap f).dshift := (t.dsubst_lmap_comm _ f).symm

theorem Ty.tshift_lmap {d n : Nat} (f : Nat → Lvl) (A : Ty d n) :
    A.tshift.lmap f = (A.lmap f).tshift := (A.tren_lmap_comm _ f).symm

theorem Tm.tshift_lmap {d n : Nat} (f : Nat → Lvl) (t : Tm d n) :
    t.tshift.lmap f = (t.lmap f).tshift := (t.tren_lmap_comm _ f).symm

theorem Ty.closedShift_lmap {d n : Nat} (f : Nat → Lvl) (A : Ty 0 0) :
    (A.closedShift (d := d) (n := n)).lmap f = (A.lmap f).closedShift := by
  simp only [Ty.closedShift, Ty.tren_lmap_comm, Ty.dsubst_lmap_comm]

theorem Tm.closedShift_lmap {d n : Nat} (f : Nat → Lvl) (t : Tm 0 0) :
    (t.closedShift (d := d) (n := n)).lmap f = (t.lmap f).closedShift := by
  simp only [Tm.closedShift, Tm.tren_lmap_comm, Tm.dsubst_lmap_comm]

theorem TSub.lmap_single {d n : Nat} (f : Nat → Lvl) (u : Tm d n) :
    TSub.lmap f (TSub.single u) = TSub.single (u.lmap f) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_pair2 {d n : Nat} (f : Nat → Lvl) (u1 u0 : Tm d n) :
    TSub.lmap f (TSub.pair2 u1 u0) = TSub.pair2 (u1.lmap f) (u0.lmap f) := by
  funext x; refine Fin.cases rfl (fun y => Fin.cases rfl (fun _ => rfl) y) x

theorem TSub.lmap_pair3 {d n : Nat} (f : Nat → Lvl) (u2 u1 u0 : Tm d n) :
    TSub.lmap f (TSub.pair3 u2 u1 u0) = TSub.pair3 (u2.lmap f) (u1.lmap f) (u0.lmap f) := by
  funext x; refine Fin.cases rfl (fun y => Fin.cases rfl (fun z => Fin.cases rfl (fun _ => rfl) z) y) x

theorem TSub.lmap_replace0 {d n : Nat} (f : Nat → Lvl) (u : Tm d (n + 1)) :
    TSub.lmap f (TSub.replace0 u) = TSub.replace0 (u.lmap f) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_natStep {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.natStep (d := d) (n := n)) = TSub.natStep := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_listStep {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.listStep (d := d) (n := n)) = TSub.listStep := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_inlSub {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.inlSub (d := d) (n := n)) = TSub.inlSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_inrSub {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.inrSub (d := d) (n := n)) = TSub.inrSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_suspMerid {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.suspMerid (d := d) (n := n)) = TSub.suspMerid := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_inTruncSub {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.inTruncSub (d := d) (n := n)) = TSub.inTruncSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_truncSquash {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.truncSquash (d := d) (n := n)) = TSub.truncSquash := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_quotInSub {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.quotInSub (d := d) (n := n)) = TSub.quotInSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_quotEqSub {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.quotEqSub (d := d) (n := n)) = TSub.quotEqSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_quotSetP {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.quotSetP (d := d) (n := n)) = TSub.quotSetP := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_quotSetQ {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.quotSetQ (d := d) (n := n)) = TSub.quotSetQ := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_quotTruncSub {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.quotTruncSub (d := d) (n := n)) = TSub.quotTruncSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_inlPSub {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.inlPSub (d := d) (n := n)) = TSub.inlPSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_inrPSub {d n : Nat} (f : Nat → Lvl) :
    TSub.lmap f (TSub.inrPSub (d := d) (n := n)) = TSub.inrPSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.lmap_appVarSub {d n : Nat} (f : Nat → Lvl) (fn : Tm d n) :
    TSub.lmap f (TSub.appVarSub fn) = TSub.appVarSub (fn.lmap f) := by
  funext x
  refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.lmap, TSub.appVarSub, Fin.cases_zero, Tm.lmap, Tm.tshift, Tm.tren_lmap_comm]

theorem TSub.lmap_gluePSub {d n : Nat} (f : Nat → Lvl) (f0 g0 : Tm d n) :
    TSub.lmap f (TSub.gluePSub f0 g0) = TSub.gluePSub (f0.lmap f) (g0.lmap f) := by
  funext x
  refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.lmap, TSub.gluePSub, Fin.cases_zero, Tm.lmap, Tm.tshift, Tm.dshift,
    Tm.tren_lmap_comm, Tm.dsubst_lmap_comm]

theorem Ty.tsubst1_lmap {d n : Nat} (f : Nat → Lvl) (A : Ty d (n + 1)) (u : Tm d n) :
    (A.tsubst1 u).lmap f = (A.lmap f).tsubst1 (u.lmap f) := by
  rw [Ty.tsubst1, ← Ty.tsubst_lmap_comm, TSub.lmap_single]

theorem Tm.tsubst1_lmap {d n : Nat} (f : Nat → Lvl) (t : Tm d (n + 1)) (u : Tm d n) :
    (t.tsubst1 u).lmap f = (t.lmap f).tsubst1 (u.lmap f) := by
  rw [Tm.tsubst1, ← Tm.tsubst_lmap_comm, TSub.lmap_single]

theorem Ty.tsubst2_lmap {d n : Nat} (f : Nat → Lvl) (A : Ty d (n + 2)) (u1 u0 : Tm d n) :
    (A.tsubst2 u1 u0).lmap f = (A.lmap f).tsubst2 (u1.lmap f) (u0.lmap f) := by
  rw [Ty.tsubst2, ← Ty.tsubst_lmap_comm, TSub.lmap_pair2]

theorem Tm.tsubst2_lmap {d n : Nat} (f : Nat → Lvl) (t : Tm d (n + 2)) (u1 u0 : Tm d n) :
    (t.tsubst2 u1 u0).lmap f = (t.lmap f).tsubst2 (u1.lmap f) (u0.lmap f) := by
  rw [Tm.tsubst2, ← Tm.tsubst_lmap_comm, TSub.lmap_pair2]

theorem Tm.tsubst3_lmap {d n : Nat} (f : Nat → Lvl) (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) :
    (t.tsubst3 u2 u1 u0).lmap f = (t.lmap f).tsubst3 (u2.lmap f) (u1.lmap f) (u0.lmap f) := by
  rw [Tm.tsubst3, ← Tm.tsubst_lmap_comm, TSub.lmap_pair3]

theorem Ctx.dsubst_lmap_comm {k d : Nat} (σ : DSub k d) (f : Nat → Lvl) :
    ∀ {n : Nat} (Γ : Ctx d n), (Γ.lmap f).dsubst σ = (Γ.dsubst σ).lmap f
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
      simp only [Ctx.lmap, Ctx.dsubst, Ctx.dsubst_lmap_comm σ f Γ, Ty.dsubst_lmap_comm]

theorem Ctx.dshift_lmap {d n : Nat} (f : Nat → Lvl) (Γ : Ctx d n) :
    Γ.dshift.lmap f = (Γ.lmap f).dshift := (Ctx.dsubst_lmap_comm DSub.shift f Γ).symm

theorem Ctx.lookup_lmap {d : Nat} (f : Nat → Lvl) :
    ∀ {n : Nat} (Γ : Ctx d n) (x : Fin n), (Γ.lmap f).lookup x = (Γ.lookup x).lmap f
  | _ + 1, .snoc _ A, ⟨0, _⟩ => (A.tshift_lmap f).symm
  | _ + 1, .snoc Γ _, ⟨k + 1, hk⟩ => by
      change ((Γ.lmap f).lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩).tshift = _
      rw [Ctx.lookup_lmap f Γ ⟨k, Nat.lt_of_succ_lt_succ hk⟩, ← Ty.tshift_lmap]
      rfl

/-! ## Reduct Helper Commutation Under `lmap` -/

theorem comPiReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) :
    (comPiReduct A B r r' φ t b).lmap f =
      comPiReduct (A.lmap f) (B.lmap f) r r' φ (t.lmap f) (b.lmap f) := by
  simp only [comPiReduct, Tm.lmap, Tm.coe, ← Ty.dsubst_lmap_comm,
    ← Ty.tren_lmap_comm, ← Tm.tren_lmap_comm, ← Ty.tsubst_lmap_comm, TSub.lmap_replace0]

theorem comSigmaReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) :
    (comSigmaReduct A B r r' φ t b).lmap f =
      comSigmaReduct (A.lmap f) (B.lmap f) r r' φ (t.lmap f) (b.lmap f) := by
  simp only [comSigmaReduct, Tm.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm,
    Ty.tsubst1_lmap]

theorem comPathPReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) :
    (comPathPReduct A a0 a1 r r' φ t b).lmap f =
      comPathPReduct (A.lmap f) (a0.lmap f) (a1.lmap f) r r' φ (t.lmap f) (b.lmap f) := by
  simp only [comPathPReduct, Tm.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem fhcomFill_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (fhcomFill A r φ t a).lmap f = fhcomFill (A.lmap f) r φ (t.lmap f) (a.lmap f) := by
  simp only [fhcomFill, Tm.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem s1RecFhcomReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (s1RecFhcomReduct C b l r r' φ t a).lmap f =
      s1RecFhcomReduct (C.lmap f) (b.lmap f) (l.lmap f) r r' φ (t.lmap f) (a.lmap f) := by
  simp only [s1RecFhcomReduct, Tm.lmap, Ty.tsubst1_lmap, ← Ty.dsubst_lmap_comm,
    ← Tm.dsubst_lmap_comm, fhcomFill_lmap, Ty.lmap]

theorem suspRecFhcomReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (suspRecFhcomReduct A C nTerm sTerm m r r' φ t a).lmap f =
      suspRecFhcomReduct (A.lmap f) (C.lmap f) (nTerm.lmap f) (sTerm.lmap f) (m.lmap f)
        r r' φ (t.lmap f) (a.lmap f) := by
  simp only [suspRecFhcomReduct, Tm.lmap, Ty.tsubst1_lmap, ← Ty.dsubst_lmap_comm,
    ← Tm.dsubst_lmap_comm, fhcomFill_lmap, Ty.lmap]

theorem comSuspReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comSuspReduct A r r' φ u b).lmap f =
      comSuspReduct (A.lmap f) r r' φ (u.lmap f) (b.lmap f) := by
  simp only [comSuspReduct, Tm.lmap, Ty.lmap, ← Ty.dsubst_lmap_comm]

theorem coeSuspFhcomReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeSuspFhcomReduct A r r' s s' ψ v c).lmap f =
      coeSuspFhcomReduct (A.lmap f) r r' s s' ψ (v.lmap f) (c.lmap f) := by
  simp only [coeSuspFhcomReduct, Tm.lmap, Ty.lmap, ← Ty.dsubst_lmap_comm]

theorem truncSqTy_lmap {d n : Nat} (f : Nat → Lvl) (A : Ty d n) (C : Ty d (n + 1)) :
    (truncSqTy A C).lmap f = truncSqTy (A.lmap f) (C.lmap f) := by
  simp only [truncSqTy, Ty.lmap, ← Ty.tren_lmap_comm, ← Ty.dsubst_lmap_comm,
    ← Ty.tsubst_lmap_comm, TSub.lmap_truncSquash, Tm.lmap]

theorem truncRecSquashReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (C : Ty d (n + 1)) (fn : Tm d (n + 1)) (sq x y : Tm d n) (r : Dim d) :
    (truncRecSquashReduct C fn sq x y r).lmap f =
      truncRecSquashReduct (C.lmap f) (fn.lmap f) (sq.lmap f) (x.lmap f) (y.lmap f) r := rfl

theorem truncRecFhcomReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty d n) (C : Ty d (n + 1)) (fn : Tm d (n + 1)) (sq : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (truncRecFhcomReduct A C fn sq r r' φ t a).lmap f =
      truncRecFhcomReduct (A.lmap f) (C.lmap f) (fn.lmap f) (sq.lmap f)
        r r' φ (t.lmap f) (a.lmap f) := by
  simp only [truncRecFhcomReduct, Tm.lmap, Ty.tsubst1_lmap, ← Ty.dsubst_lmap_comm,
    ← Tm.dsubst_lmap_comm, fhcomFill_lmap, Ty.lmap]

theorem comTruncReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comTruncReduct A r r' φ u b).lmap f =
      comTruncReduct (A.lmap f) r r' φ (u.lmap f) (b.lmap f) := by
  simp only [comTruncReduct, Tm.lmap, Ty.lmap, ← Ty.dsubst_lmap_comm]

theorem coeTruncFhcomReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeTruncFhcomReduct A r r' s s' ψ v c).lmap f =
      coeTruncFhcomReduct (A.lmap f) r r' s s' ψ (v.lmap f) (c.lmap f) := by
  simp only [coeTruncFhcomReduct, Tm.lmap, Ty.lmap, ← Ty.dsubst_lmap_comm]

theorem Tm.reflId_lmap {d n : Nat} (f : Nat → Lvl) (a : Tm d n) :
    (Tm.reflId a).lmap f = Tm.reflId (a.lmap f) := by
  simp only [Tm.reflId, Tm.lmap, ← Tm.dsubst_lmap_comm]

theorem comIdReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) :
    (comIdReduct A a0 a1 r r' φ u b).lmap f =
      comIdReduct (A.lmap f) (a0.lmap f) (a1.lmap f) r r' φ (u.lmap f) (b.lmap f) := by
  simp only [comIdReduct, Tm.lmap, Ty.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem coeIdIdInReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (p : Tm d n) :
    (coeIdIdInReduct A a0 a1 r r' φ p).lmap f =
      coeIdIdInReduct (A.lmap f) (a0.lmap f) (a1.lmap f) r r' φ (p.lmap f) := by
  simp only [coeIdIdInReduct, Tm.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem coeIdFhcomReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c).lmap f =
      coeIdFhcomReduct (A.lmap f) (a0.lmap f) (a1.lmap f) r r' s s' ψ (v.lmap f) (c.lmap f) := by
  simp only [coeIdFhcomReduct, Tm.lmap, Ty.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem idRecIdInReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) :
    (idRecIdInReduct A a0 C dTerm φ p).lmap f =
      idRecIdInReduct (A.lmap f) (a0.lmap f) (C.lmap f) (dTerm.lmap f) φ (p.lmap f) := by
  simp only [idRecIdInReduct, Tm.lmap, Ty.tsubst2_lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem idRecFhcomReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (idRecFhcomReduct A a0 a1 C dTerm r r' φ t a).lmap f =
      idRecFhcomReduct (A.lmap f) (a0.lmap f) (a1.lmap f) (C.lmap f) (dTerm.lmap f)
        r r' φ (t.lmap f) (a.lmap f) := by
  simp only [idRecFhcomReduct, Tm.lmap, Ty.tsubst2_lmap, ← Ty.dsubst_lmap_comm,
    ← Tm.dsubst_lmap_comm, fhcomFill_lmap, Ty.lmap]

theorem hfiber_lmap {d n : Nat} (f : Nat → Lvl) (A B : Ty d n) (fn b : Tm d n) :
    (hfiber A B fn b).lmap f = hfiber (A.lmap f) (B.lmap f) (fn.lmap f) (b.lmap f) := by
  simp only [hfiber, Ty.lmap, Tm.lmap, ← Ty.dsubst_lmap_comm, ← Ty.tren_lmap_comm, ← Tm.tren_lmap_comm]

theorem isContr_lmap {d n : Nat} (f : Nat → Lvl) (C : Ty d n) :
    (isContr C).lmap f = isContr (C.lmap f) := by
  simp only [isContr, Ty.lmap, Tm.lmap, ← Ty.dsubst_lmap_comm, ← Ty.tren_lmap_comm]

theorem isEquivTy_lmap {d n : Nat} (f : Nat → Lvl) (A B : Ty d n) (fn : Tm d n) :
    (isEquivTy A B fn).lmap f = isEquivTy (A.lmap f) (B.lmap f) (fn.lmap f) := by
  simp only [isEquivTy, Ty.lmap, Tm.lmap, isContr_lmap, hfiber_lmap, ← Ty.tren_lmap_comm, ← Tm.tren_lmap_comm]

theorem equivTy_lmap {d n : Nat} (f : Nat → Lvl) (A B : Ty d n) :
    (equivTy A B).lmap f = equivTy (A.lmap f) (B.lmap f) := by
  simp only [equivTy, Ty.lmap, Tm.lmap, isEquivTy_lmap, ← Ty.tren_lmap_comm]

theorem idEquiv_lmap {d n : Nat} (f : Nat → Lvl) (A : Ty d n) :
    (idEquiv A).lmap f = idEquiv (A.lmap f) := by
  simp only [idEquiv, Tm.lmap, Tm.hcom, hfiber_lmap, ← Ty.tren_lmap_comm, ← Tm.tren_lmap_comm,
    ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem comGlueReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (α : Cof (d + 1)) (T : Ty (d + 1) n) (e : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comGlueReduct α T e B r r' c t b).lmap f =
      comGlueReduct α (T.lmap f) (e.lmap f) (B.lmap f) r r' c (t.lmap f) (b.lmap f) := by
  simp only [comGlueReduct, icomGlue, wglue, contrExtend, glueToFiber,
    Tm.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm, hfiber_lmap]

theorem comUReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comUReduct r r' α t b).lmap f =
      comUReduct r r' α (t.lmap f) (b.lmap f) := by
  simp only [comUReduct, Tm.lmap, Ty.lmap, Tm.coe, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm,
    ← Ty.tren_lmap_comm, isEquivTy_lmap, idEquiv_lmap]

theorem quotEqTy_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (fn : Tm d (n + 1)) :
    (quotEqTy A R C fn).lmap f = quotEqTy (A.lmap f) (R.lmap f) (C.lmap f) (fn.lmap f) := by
  simp only [quotEqTy, Ty.lmap, ← Ty.tren_lmap_comm, ← Tm.tren_lmap_comm,
    ← Ty.dsubst_lmap_comm, ← Ty.tsubst_lmap_comm, TSub.lmap_quotEqSub]

theorem quotSetTy_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) :
    (quotSetTy A R C).lmap f = quotSetTy (A.lmap f) (R.lmap f) (C.lmap f) := by
  simp only [quotSetTy, Ty.lmap, Tm.lmap, ← Ty.tren_lmap_comm, ← Ty.dsubst_lmap_comm,
    ← Ty.tsubst_lmap_comm, TSub.lmap_quotSetP, TSub.lmap_quotSetQ, TSub.lmap_quotTruncSub]

theorem quotRecEqReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (eq a0 a1 rel : Tm d n) (r : Dim d) :
    (quotRecEqReduct eq a0 a1 rel r).lmap f =
      quotRecEqReduct (eq.lmap f) (a0.lmap f) (a1.lmap f) (rel.lmap f) r := rfl

theorem quotRecTruncReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (C : Ty d (n + 1)) (fn : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d) :
    (quotRecTruncReduct C fn eq tr x y p q r s).lmap f =
      quotRecTruncReduct (C.lmap f) (fn.lmap f) (eq.lmap f) (tr.lmap f)
        (x.lmap f) (y.lmap f) (p.lmap f) (q.lmap f) r s := by
  simp only [quotRecTruncReduct, Tm.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem quotRecFhcomReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (fn : Tm d (n + 1)) (eq tr : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (quotRecFhcomReduct A R C fn eq tr r r' φ t a).lmap f =
      quotRecFhcomReduct (A.lmap f) (R.lmap f) (C.lmap f) (fn.lmap f) (eq.lmap f) (tr.lmap f)
        r r' φ (t.lmap f) (a.lmap f) := by
  simp only [quotRecFhcomReduct, Tm.lmap, Ty.tsubst1_lmap, ← Ty.dsubst_lmap_comm,
    ← Tm.dsubst_lmap_comm, fhcomFill_lmap, Ty.lmap]

theorem coeQuotEqRLine_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n) :
    (coeQuotEqRLine A R r a0 a1).lmap f =
      coeQuotEqRLine (A.lmap f) (R.lmap f) r (a0.lmap f) (a1.lmap f) := by
  simp only [coeQuotEqRLine, Tm.coe, Ty.tsubst2_lmap, Tm.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem coeQuotEqReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) :
    (coeQuotEqReduct A R r r' a0 a1 rel s).lmap f =
      coeQuotEqReduct (A.lmap f) (R.lmap f) r r' (a0.lmap f) (a1.lmap f) (rel.lmap f) s := by
  simp only [coeQuotEqReduct, Tm.coe, Tm.lmap, coeQuotEqRLine_lmap]

theorem coeQuotTruncReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) :
    (coeQuotTruncReduct A R t0 t1 x y p q r s).lmap f =
      coeQuotTruncReduct (A.lmap f) (R.lmap f) t0 t1 (x.lmap f) (y.lmap f) (p.lmap f) (q.lmap f) r s := by
  simp only [coeQuotTruncReduct, Tm.lmap, Ty.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem comQuotReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comQuotReduct A R r r' φ u b).lmap f =
      comQuotReduct (A.lmap f) (R.lmap f) r r' φ (u.lmap f) (b.lmap f) := by
  simp only [comQuotReduct, Tm.lmap, Ty.lmap, ← Ty.dsubst_lmap_comm]

theorem coeQuotFhcomReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coeQuotFhcomReduct A R r r' s s' ψ v c).lmap f =
      coeQuotFhcomReduct (A.lmap f) (R.lmap f) r r' s s' ψ (v.lmap f) (c.lmap f) := by
  simp only [coeQuotFhcomReduct, Tm.lmap, Ty.lmap, ← Ty.dsubst_lmap_comm]

theorem pushoutRecFhcomReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A B C : Ty d n) (f0 g0 : Tm d n) (M : Ty d (n + 1)) (fl fr : Tm d (n + 1))
    (fg : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (pushoutRecFhcomReduct A B C f0 g0 M fl fr fg r r' φ t a).lmap f =
      pushoutRecFhcomReduct (A.lmap f) (B.lmap f) (C.lmap f) (f0.lmap f) (g0.lmap f)
        (M.lmap f) (fl.lmap f) (fr.lmap f) (fg.lmap f) r r' φ (t.lmap f) (a.lmap f) := by
  simp only [pushoutRecFhcomReduct, Tm.lmap, Ty.tsubst1_lmap, ← Ty.dsubst_lmap_comm,
    ← Tm.dsubst_lmap_comm, fhcomFill_lmap, Ty.lmap]

theorem coePushoutGlueReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A B C : Ty (d + 1) n) (f0 g0 : Tm (d + 1) n) (r r' : Dim d) (c : Tm d n) (s : Dim d) :
    (coePushoutGlueReduct A B C f0 g0 r r' c s).lmap f =
      coePushoutGlueReduct (A.lmap f) (B.lmap f) (C.lmap f) (f0.lmap f) (g0.lmap f)
        r r' (c.lmap f) s := by
  simp only [coePushoutGlueReduct, Tm.coe, Tm.lmap, Ty.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem comPushoutReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A B C : Ty (d + 1) n) (f0 g0 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) :
    (comPushoutReduct A B C f0 g0 r r' φ u b).lmap f =
      comPushoutReduct (A.lmap f) (B.lmap f) (C.lmap f) (f0.lmap f) (g0.lmap f)
        r r' φ (u.lmap f) (b.lmap f) := by
  simp only [comPushoutReduct, Tm.lmap, Ty.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem coePushoutFhcomReduct_lmap {d n : Nat} (f : Nat → Lvl)
    (A B C : Ty (d + 1) n) (f0 g0 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coePushoutFhcomReduct A B C f0 g0 r r' s s' ψ v c).lmap f =
      coePushoutFhcomReduct (A.lmap f) (B.lmap f) (C.lmap f) (f0.lmap f) (g0.lmap f)
        r r' s s' ψ (v.lmap f) (c.lmap f) := by
  simp only [coePushoutFhcomReduct, Tm.lmap, Ty.lmap, ← Ty.dsubst_lmap_comm, ← Tm.dsubst_lmap_comm]

theorem Ty.hasFhcom_lmap {d n : Nat} (f : Nat → Lvl) :
    (A : Ty d n) → (A.lmap f).hasFhcom = A.hasFhcom
  | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _ | .pathP _ _ _
  | .u _ | .el _ | .glue _ _ _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

theorem Ty.isDiscreteHead_lmap {d n : Nat} (f : Nat → Lvl) :
    (A : Ty d n) → (A.lmap f).isDiscreteHead = A.isDiscreteHead
  | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _ | .pathP _ _ _
  | .u _ | .el _ | .glue _ _ _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

theorem list_getD_lmap (f : Nat → Lvl) (ls : List Lvl) (i : Nat) :
    (ls.map (Lvl.lmap f)).getD i .zero = (ls.getD i .zero).lmap f := by
  simp only [List.getD, List.getElem?_map]
  cases ls[i]? <;> rfl

theorem Ty.lmap_lsubst_map {d n : Nat} (f : Nat → Lvl) (ls : List Lvl) (A : Ty d n) :
    (A.lsubst ls).lmap f = A.lsubst (ls.map (Lvl.lmap f)) := by
  rw [Ty.lsubst, Ty.lsubst, Ty.lmap_comp]
  congr 1; funext i; exact (list_getD_lmap f ls i).symm

theorem Tm.lmap_lsubst_map {d n : Nat} (f : Nat → Lvl) (ls : List Lvl) (t : Tm d n) :
    (t.lsubst ls).lmap f = t.lsubst (ls.map (Lvl.lmap f)) := by
  rw [Tm.lsubst, Tm.lsubst, Tm.lmap_comp]
  congr 1; funext i; exact (list_getD_lmap f ls i).symm

end Feijoa.Syntax
