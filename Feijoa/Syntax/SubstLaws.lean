module

public import Feijoa.Syntax.Subst

@[expose] public section

/-!
# Fragment `F1` Substitution Algebra (`Feijoa.Syntax.SubstLaws`)

Zero-cast algebraic laws for dual-scope Cartesian cubical substitutions
(`dsubst`, `tren`, `tsubst`), proving the three required laws of
`docs/design/rule-sheet.md` §1.2 (identity, composition, and commutation of
dimension and term substitution) plus single/double/closed-shift corollaries.
-/

namespace Feijoa.Syntax

/-! ## `TRen` Laws -/

namespace TRen

theorem id_comp {m n : Nat} (ρ : TRen m n) : comp id ρ = ρ := rfl
theorem comp_id {m n : Nat} (ρ : TRen m n) : comp ρ id = ρ := rfl

theorem lift_id {n : Nat} : lift (id (n := n)) = id := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem lift2_id {n : Nat} : lift2 (id (n := n)) = id := by
  simp only [lift2, lift_id]

theorem lift3_id {n : Nat} : lift3 (id (n := n)) = id := by
  simp only [lift3, lift2_id, lift_id]

theorem shift_lift {m n : Nat} (ρ : TRen m n) :
    comp (lift ρ) shift = comp shift ρ := rfl

theorem lift_comp {p m n : Nat} (ρ₂ : TRen p m) (ρ₁ : TRen m n) :
    comp (lift ρ₂) (lift ρ₁) = lift (comp ρ₂ ρ₁) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem lift2_comp {p m n : Nat} (ρ₂ : TRen p m) (ρ₁ : TRen m n) :
    comp (lift2 ρ₂) (lift2 ρ₁) = lift2 (comp ρ₂ ρ₁) := by
  simp only [lift2, lift_comp]

theorem lift3_comp {p m n : Nat} (ρ₂ : TRen p m) (ρ₁ : TRen m n) :
    comp (lift3 ρ₂) (lift3 ρ₁) = lift3 (comp ρ₂ ρ₁) := by
  simp only [lift3, lift2_comp, lift_comp]

theorem listMotive_ren {m n : Nat} (ρ : TRen m n) :
    comp (lift2 ρ) listMotive = comp listMotive (lift ρ) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem comp_closed {m n : Nat} (ρ : TRen m n) :
    comp ρ closed = closed := by
  funext x; exact Fin.elim0 x

end TRen

/-! ## `dsubst` Identity & Composition -/

mutual
  theorem Ty.dsubst_id {d n : Nat} : (A : Ty d n) → A.dsubst DSub.id = A
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.dsubst, A.dsubst_id, B.dsubst_id]
    | .pi A B => by simp only [Ty.dsubst, A.dsubst_id, B.dsubst_id]
    | .sigma A B => by simp only [Ty.dsubst, A.dsubst_id, B.dsubst_id]
    | .pathP A a0 a1 => by
        simp only [Ty.dsubst, DSub.lift_id, A.dsubst_id, a0.dsubst_id, a1.dsubst_id]
    | .u _ => rfl
    | .el a => by simp only [Ty.dsubst, a.dsubst_id]
    | .glue φ T e B => by
        simp only [Ty.dsubst, Cof.dsubst_id, T.dsubst_id, e.dsubst_id, B.dsubst_id]
    | .list A => by simp only [Ty.dsubst, A.dsubst_id]
    | .s1 => rfl
    | .susp A => by simp only [Ty.dsubst, A.dsubst_id]
    | .trunc A => by simp only [Ty.dsubst, A.dsubst_id]
    | .id A a0 a1 => by simp only [Ty.dsubst, A.dsubst_id, a0.dsubst_id, a1.dsubst_id]
    | .quot A R => by simp only [Ty.dsubst, A.dsubst_id, R.dsubst_id]
    | .pushout A B C f g => by
        simp only [Ty.dsubst, A.dsubst_id, B.dsubst_id, C.dsubst_id, f.dsubst_id, g.dsubst_id]

  theorem Tm.dsubst_id {d n : Nat} : (t : Tm d n) → t.dsubst DSub.id = t
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by simp only [Tm.dsubst, C.dsubst_id, t.dsubst_id]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.dsubst, C.dsubst_id, t.dsubst_id, u0.dsubst_id, u1.dsubst_id]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.dsubst, t.dsubst_id]
    | .natRec C z s t => by
        simp only [Tm.dsubst, C.dsubst_id, z.dsubst_id, s.dsubst_id, t.dsubst_id]
    | .inl t => by simp only [Tm.dsubst, t.dsubst_id]
    | .inr t => by simp only [Tm.dsubst, t.dsubst_id]
    | .sumRec C u v t => by
        simp only [Tm.dsubst, C.dsubst_id, u.dsubst_id, v.dsubst_id, t.dsubst_id]
    | .lam A t => by simp only [Tm.dsubst, A.dsubst_id, t.dsubst_id]
    | .app f u => by simp only [Tm.dsubst, f.dsubst_id, u.dsubst_id]
    | .pair t u => by simp only [Tm.dsubst, t.dsubst_id, u.dsubst_id]
    | .fst t => by simp only [Tm.dsubst, t.dsubst_id]
    | .snd t => by simp only [Tm.dsubst, t.dsubst_id]
    | .plam t => by simp only [Tm.dsubst, DSub.lift_id, t.dsubst_id]
    | .papp p r => by simp only [Tm.dsubst, p.dsubst_id, Dim.subst_id]
    | .abort => rfl
    | .split φ t ψ u => by
        simp only [Tm.dsubst, Cof.dsubst_id, t.dsubst_id, u.dsubst_id]
    | .com A r r' φ t b => by
        simp only [Tm.dsubst, DSub.lift_id, A.dsubst_id, Dim.subst_id, Cof.dsubst_id,
          t.dsubst_id, b.dsubst_id]
    | .fhcom A r r' φ t b => by
        simp only [Tm.dsubst, DSub.lift_id, A.dsubst_id, Dim.subst_id, Cof.dsubst_id,
          t.dsubst_id, b.dsubst_id]
    | .ann t A => by simp only [Tm.dsubst, t.dsubst_id, A.dsubst_id]
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.dsubst, a.dsubst_id, b.dsubst_id]
    | .cPi a b => by simp only [Tm.dsubst, a.dsubst_id, b.dsubst_id]
    | .cSigma a b => by simp only [Tm.dsubst, a.dsubst_id, b.dsubst_id]
    | .cPathP a a0 a1 => by
        simp only [Tm.dsubst, DSub.lift_id, a.dsubst_id, a0.dsubst_id, a1.dsubst_id]
    | .cGlue φ t e b => by
        simp only [Tm.dsubst, Cof.dsubst_id, t.dsubst_id, e.dsubst_id, b.dsubst_id]
    | .lift a => by simp only [Tm.dsubst, a.dsubst_id]
    | .glueTm φ T e B t a => by
        simp only [Tm.dsubst, Cof.dsubst_id, T.dsubst_id, e.dsubst_id, B.dsubst_id,
          t.dsubst_id, a.dsubst_id]
    | .unglue φ e B g => by
        simp only [Tm.dsubst, Cof.dsubst_id, e.dsubst_id, B.dsubst_id, g.dsubst_id]
    | .nil => rfl
    | .cons h t => by simp only [Tm.dsubst, h.dsubst_id, t.dsubst_id]
    | .listRec C z c xs => by simp only [Tm.dsubst, C.dsubst_id, z.dsubst_id, c.dsubst_id, xs.dsubst_id]
    | .cList a => by simp only [Tm.dsubst, a.dsubst_id]
    | .base | .cS1 _ => rfl
    | .loop r => by simp only [Tm.dsubst, Dim.subst_id]
    | .s1Rec C b l x => by simp only [Tm.dsubst, DSub.lift_id, C.dsubst_id, b.dsubst_id, l.dsubst_id, x.dsubst_id]
    | .north | .south => rfl
    | .merid a r => by simp only [Tm.dsubst, a.dsubst_id, Dim.subst_id]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.dsubst, DSub.lift_id, C.dsubst_id, nTerm.dsubst_id, sTerm.dsubst_id, m.dsubst_id, x.dsubst_id]
    | .coeHit A r r' b => by
        simp only [Tm.dsubst, DSub.lift_id, A.dsubst_id, Dim.subst_id, b.dsubst_id]
    | .cSusp a => by simp only [Tm.dsubst, a.dsubst_id]
    | .inTrunc a => by simp only [Tm.dsubst, a.dsubst_id]
    | .squash x y r => by simp only [Tm.dsubst, x.dsubst_id, y.dsubst_id, Dim.subst_id]
    | .truncRec C f sq x => by
        simp only [Tm.dsubst, C.dsubst_id, f.dsubst_id, sq.dsubst_id, x.dsubst_id]
    | .cTrunc a => by simp only [Tm.dsubst, a.dsubst_id]
    | .idIn φ p => by simp only [Tm.dsubst, Cof.dsubst_id, p.dsubst_id]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.dsubst, A.dsubst_id, a0.dsubst_id, C.dsubst_id, dTerm.dsubst_id, e.dsubst_id]
    | .cId a a0 a1 => by simp only [Tm.dsubst, a.dsubst_id, a0.dsubst_id, a1.dsubst_id]
    | .quotIn a => by simp only [Tm.dsubst, a.dsubst_id]
    | .quotEq a0 a1 rel r => by
        simp only [Tm.dsubst, a0.dsubst_id, a1.dsubst_id, rel.dsubst_id, Dim.subst_id]
    | .quotTrunc x y p q r s => by
        simp only [Tm.dsubst, x.dsubst_id, y.dsubst_id, p.dsubst_id, q.dsubst_id, Dim.subst_id]
    | .quotRec C f eq tr x => by
        simp only [Tm.dsubst, C.dsubst_id, f.dsubst_id, eq.dsubst_id, tr.dsubst_id, x.dsubst_id]
    | .cQuot a r => by simp only [Tm.dsubst, a.dsubst_id, r.dsubst_id]
    | .inlP a => by simp only [Tm.dsubst, a.dsubst_id]
    | .inrP b => by simp only [Tm.dsubst, b.dsubst_id]
    | .glueP f g c r => by
        simp only [Tm.dsubst, f.dsubst_id, g.dsubst_id, c.dsubst_id, Dim.subst_id]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.dsubst, DSub.lift_id, M.dsubst_id, fl.dsubst_id, fr.dsubst_id, fg.dsubst_id, x.dsubst_id]
    | .cPushout a b c f g => by
        simp only [Tm.dsubst, a.dsubst_id, b.dsubst_id, c.dsubst_id, f.dsubst_id, g.dsubst_id]
end

mutual
  theorem Ty.dsubst_comp {m k d n : Nat} (τ : DSub m k) (σ : DSub k d) :
      (A : Ty d n) → (A.dsubst σ).dsubst τ = A.dsubst (DSub.comp τ σ)
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.dsubst, A.dsubst_comp, B.dsubst_comp]
    | .pi A B => by simp only [Ty.dsubst, A.dsubst_comp, B.dsubst_comp]
    | .sigma A B => by simp only [Ty.dsubst, A.dsubst_comp, B.dsubst_comp]
    | .pathP A a0 a1 => by
        simp only [Ty.dsubst, A.dsubst_comp, DSub.lift_comp, a0.dsubst_comp, a1.dsubst_comp]
    | .u _ => rfl
    | .el a => by simp only [Ty.dsubst, a.dsubst_comp]
    | .glue φ T e B => by
        simp only [Ty.dsubst, Cof.dsubst_comp, T.dsubst_comp, e.dsubst_comp, B.dsubst_comp]
    | .list A => by simp only [Ty.dsubst, A.dsubst_comp]
    | .s1 => rfl
    | .susp A => by simp only [Ty.dsubst, A.dsubst_comp]
    | .trunc A => by simp only [Ty.dsubst, A.dsubst_comp]
    | .id A a0 a1 => by simp only [Ty.dsubst, A.dsubst_comp, a0.dsubst_comp, a1.dsubst_comp]
    | .quot A R => by simp only [Ty.dsubst, A.dsubst_comp, R.dsubst_comp]
    | .pushout A B C f g => by
        simp only [Ty.dsubst, A.dsubst_comp, B.dsubst_comp, C.dsubst_comp, f.dsubst_comp, g.dsubst_comp]

  theorem Tm.dsubst_comp {m k d n : Nat} (τ : DSub m k) (σ : DSub k d) :
      (t : Tm d n) → (t.dsubst σ).dsubst τ = t.dsubst (DSub.comp τ σ)
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by simp only [Tm.dsubst, C.dsubst_comp, t.dsubst_comp]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.dsubst, C.dsubst_comp, t.dsubst_comp, u0.dsubst_comp, u1.dsubst_comp]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.dsubst, t.dsubst_comp]
    | .natRec C z s t => by
        simp only [Tm.dsubst, C.dsubst_comp, z.dsubst_comp, s.dsubst_comp, t.dsubst_comp]
    | .inl t => by simp only [Tm.dsubst, t.dsubst_comp]
    | .inr t => by simp only [Tm.dsubst, t.dsubst_comp]
    | .sumRec C u v t => by
        simp only [Tm.dsubst, C.dsubst_comp, u.dsubst_comp, v.dsubst_comp, t.dsubst_comp]
    | .lam A t => by simp only [Tm.dsubst, A.dsubst_comp, t.dsubst_comp]
    | .app f u => by simp only [Tm.dsubst, f.dsubst_comp, u.dsubst_comp]
    | .pair t u => by simp only [Tm.dsubst, t.dsubst_comp, u.dsubst_comp]
    | .fst t => by simp only [Tm.dsubst, t.dsubst_comp]
    | .snd t => by simp only [Tm.dsubst, t.dsubst_comp]
    | .plam t => by simp only [Tm.dsubst, t.dsubst_comp, DSub.lift_comp]
    | .papp p r => by simp only [Tm.dsubst, p.dsubst_comp, Dim.subst_comp]
    | .abort => rfl
    | .split φ t ψ u => by
        simp only [Tm.dsubst, Cof.dsubst_comp, t.dsubst_comp, u.dsubst_comp]
    | .com A r r' φ t b => by
        simp only [Tm.dsubst, A.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
          Cof.dsubst_comp, t.dsubst_comp, b.dsubst_comp]
    | .fhcom A r r' φ t b => by
        simp only [Tm.dsubst, A.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
          Cof.dsubst_comp, t.dsubst_comp, b.dsubst_comp]
    | .ann t A => by simp only [Tm.dsubst, t.dsubst_comp, A.dsubst_comp]
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.dsubst, a.dsubst_comp, b.dsubst_comp]
    | .cPi a b => by simp only [Tm.dsubst, a.dsubst_comp, b.dsubst_comp]
    | .cSigma a b => by simp only [Tm.dsubst, a.dsubst_comp, b.dsubst_comp]
    | .cPathP a a0 a1 => by
        simp only [Tm.dsubst, a.dsubst_comp, DSub.lift_comp, a0.dsubst_comp, a1.dsubst_comp]
    | .cGlue φ t e b => by
        simp only [Tm.dsubst, Cof.dsubst_comp, t.dsubst_comp, e.dsubst_comp, b.dsubst_comp]
    | .lift a => by simp only [Tm.dsubst, a.dsubst_comp]
    | .glueTm φ T e B t a => by
        simp only [Tm.dsubst, Cof.dsubst_comp, T.dsubst_comp, e.dsubst_comp, B.dsubst_comp,
          t.dsubst_comp, a.dsubst_comp]
    | .unglue φ e B g => by
        simp only [Tm.dsubst, Cof.dsubst_comp, e.dsubst_comp, B.dsubst_comp, g.dsubst_comp]
    | .nil => rfl
    | .cons h t => by simp only [Tm.dsubst, h.dsubst_comp, t.dsubst_comp]
    | .listRec C z c xs => by simp only [Tm.dsubst, C.dsubst_comp, z.dsubst_comp, c.dsubst_comp, xs.dsubst_comp]
    | .cList a => by simp only [Tm.dsubst, a.dsubst_comp]
    | .base | .cS1 _ => rfl
    | .loop r => by simp only [Tm.dsubst, Dim.subst_comp]
    | .s1Rec C b l x => by simp only [Tm.dsubst, DSub.lift_comp, C.dsubst_comp, b.dsubst_comp, l.dsubst_comp, x.dsubst_comp]
    | .north | .south => rfl
    | .merid a r => by simp only [Tm.dsubst, a.dsubst_comp, Dim.subst_comp]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.dsubst, DSub.lift_comp, C.dsubst_comp, nTerm.dsubst_comp, sTerm.dsubst_comp, m.dsubst_comp, x.dsubst_comp]
    | .coeHit A r r' b => by
        simp only [Tm.dsubst, DSub.lift_comp, A.dsubst_comp, Dim.subst_comp, b.dsubst_comp]
    | .cSusp a => by simp only [Tm.dsubst, a.dsubst_comp]
    | .inTrunc a => by simp only [Tm.dsubst, a.dsubst_comp]
    | .squash x y r => by simp only [Tm.dsubst, x.dsubst_comp, y.dsubst_comp, Dim.subst_comp]
    | .truncRec C f sq x => by
        simp only [Tm.dsubst, C.dsubst_comp, f.dsubst_comp, sq.dsubst_comp, x.dsubst_comp]
    | .cTrunc a => by simp only [Tm.dsubst, a.dsubst_comp]
    | .idIn φ p => by simp only [Tm.dsubst, Cof.dsubst_comp, p.dsubst_comp]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.dsubst, A.dsubst_comp, a0.dsubst_comp, C.dsubst_comp, dTerm.dsubst_comp, e.dsubst_comp]
    | .cId a a0 a1 => by simp only [Tm.dsubst, a.dsubst_comp, a0.dsubst_comp, a1.dsubst_comp]
    | .quotIn a => by simp only [Tm.dsubst, a.dsubst_comp]
    | .quotEq a0 a1 rel r => by
        simp only [Tm.dsubst, a0.dsubst_comp, a1.dsubst_comp, rel.dsubst_comp, Dim.subst_comp]
    | .quotTrunc x y p q r s => by
        simp only [Tm.dsubst, x.dsubst_comp, y.dsubst_comp, p.dsubst_comp, q.dsubst_comp, Dim.subst_comp]
    | .quotRec C f eq tr x => by
        simp only [Tm.dsubst, C.dsubst_comp, f.dsubst_comp, eq.dsubst_comp, tr.dsubst_comp, x.dsubst_comp]
    | .cQuot a r => by simp only [Tm.dsubst, a.dsubst_comp, r.dsubst_comp]
    | .inlP a => by simp only [Tm.dsubst, a.dsubst_comp]
    | .inrP b => by simp only [Tm.dsubst, b.dsubst_comp]
    | .glueP f g c r => by
        simp only [Tm.dsubst, f.dsubst_comp, g.dsubst_comp, c.dsubst_comp, Dim.subst_comp]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.dsubst, DSub.lift_comp, M.dsubst_comp, fl.dsubst_comp, fr.dsubst_comp,
          fg.dsubst_comp, x.dsubst_comp]
    | .cPushout a b c f g => by
        simp only [Tm.dsubst, a.dsubst_comp, b.dsubst_comp, c.dsubst_comp, f.dsubst_comp, g.dsubst_comp]
end

/-! ## `tren` Identity, Composition, and Commutation with `dsubst` -/

mutual
  theorem Ty.tren_id {d n : Nat} : (A : Ty d n) → A.tren TRen.id = A
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.tren, A.tren_id, B.tren_id]
    | .pi A B => by simp only [Ty.tren, TRen.lift_id, A.tren_id, B.tren_id]
    | .sigma A B => by simp only [Ty.tren, TRen.lift_id, A.tren_id, B.tren_id]
    | .pathP A a0 a1 => by simp only [Ty.tren, A.tren_id, a0.tren_id, a1.tren_id]
    | .u _ => rfl
    | .el a => by simp only [Ty.tren, a.tren_id]
    | .glue _ T e B => by simp only [Ty.tren, T.tren_id, e.tren_id, B.tren_id]
    | .list A => by simp only [Ty.tren, A.tren_id]
    | .s1 => rfl
    | .susp A => by simp only [Ty.tren, A.tren_id]
    | .trunc A => by simp only [Ty.tren, A.tren_id]
    | .id A a0 a1 => by simp only [Ty.tren, A.tren_id, a0.tren_id, a1.tren_id]
    | .quot A R => by simp only [Ty.tren, TRen.lift2_id, A.tren_id, R.tren_id]
    | .pushout A B C f g => by
        simp only [Ty.tren, A.tren_id, B.tren_id, C.tren_id, f.tren_id, g.tren_id]

  theorem Tm.tren_id {d n : Nat} : (t : Tm d n) → t.tren TRen.id = t
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by simp only [Tm.tren, TRen.lift_id, C.tren_id, t.tren_id]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.tren, TRen.lift_id, C.tren_id, t.tren_id, u0.tren_id, u1.tren_id]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.tren, t.tren_id]
    | .natRec C z s t => by
        simp only [Tm.tren, TRen.lift_id, TRen.lift2_id, C.tren_id, z.tren_id, s.tren_id, t.tren_id]
    | .inl t => by simp only [Tm.tren, t.tren_id]
    | .inr t => by simp only [Tm.tren, t.tren_id]
    | .sumRec C u v t => by
        simp only [Tm.tren, TRen.lift_id, C.tren_id, u.tren_id, v.tren_id, t.tren_id]
    | .lam A t => by simp only [Tm.tren, TRen.lift_id, A.tren_id, t.tren_id]
    | .app f u => by simp only [Tm.tren, f.tren_id, u.tren_id]
    | .pair t u => by simp only [Tm.tren, t.tren_id, u.tren_id]
    | .fst t => by simp only [Tm.tren, t.tren_id]
    | .snd t => by simp only [Tm.tren, t.tren_id]
    | .plam t => by simp only [Tm.tren, t.tren_id]
    | .papp p _ => by simp only [Tm.tren, p.tren_id]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tren, t.tren_id, u.tren_id]
    | .com A _ _ _ t b => by simp only [Tm.tren, A.tren_id, t.tren_id, b.tren_id]
    | .fhcom A _ _ _ t b => by simp only [Tm.tren, A.tren_id, t.tren_id, b.tren_id]
    | .ann t A => by simp only [Tm.tren, t.tren_id, A.tren_id]
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.tren, a.tren_id, b.tren_id]
    | .cPi a b => by simp only [Tm.tren, TRen.lift_id, a.tren_id, b.tren_id]
    | .cSigma a b => by simp only [Tm.tren, TRen.lift_id, a.tren_id, b.tren_id]
    | .cPathP a a0 a1 => by simp only [Tm.tren, a.tren_id, a0.tren_id, a1.tren_id]
    | .cGlue _ t e b => by simp only [Tm.tren, t.tren_id, e.tren_id, b.tren_id]
    | .lift a => by simp only [Tm.tren, a.tren_id]
    | .glueTm _ T e B t a => by
        simp only [Tm.tren, T.tren_id, e.tren_id, B.tren_id, t.tren_id, a.tren_id]
    | .unglue _ e B g => by simp only [Tm.tren, e.tren_id, B.tren_id, g.tren_id]
    | .nil => rfl
    | .cons h t => by simp only [Tm.tren, h.tren_id, t.tren_id]
    | .listRec C z c xs => by
        simp only [Tm.tren, TRen.lift_id, TRen.lift3_id, C.tren_id, z.tren_id, c.tren_id, xs.tren_id]
    | .cList a => by simp only [Tm.tren, a.tren_id]
    | .base | .loop _ | .cS1 _ => rfl
    | .s1Rec C b l x => by simp only [Tm.tren, TRen.lift_id, C.tren_id, b.tren_id, l.tren_id, x.tren_id]
    | .north | .south => rfl
    | .merid a _ => by simp only [Tm.tren, a.tren_id]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.tren, TRen.lift_id, C.tren_id, nTerm.tren_id, sTerm.tren_id, m.tren_id, x.tren_id]
    | .coeHit A _ _ b => by simp only [Tm.tren, A.tren_id, b.tren_id]
    | .cSusp a => by simp only [Tm.tren, a.tren_id]
    | .inTrunc a => by simp only [Tm.tren, a.tren_id]
    | .squash x y _ => by simp only [Tm.tren, x.tren_id, y.tren_id]
    | .truncRec C f sq x => by
        simp only [Tm.tren, TRen.lift_id, C.tren_id, f.tren_id, sq.tren_id, x.tren_id]
    | .cTrunc a => by simp only [Tm.tren, a.tren_id]
    | .idIn _ p => by simp only [Tm.tren, p.tren_id]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.tren, TRen.lift2_id, A.tren_id, a0.tren_id, C.tren_id, dTerm.tren_id, e.tren_id]
    | .cId a a0 a1 => by simp only [Tm.tren, a.tren_id, a0.tren_id, a1.tren_id]
    | .quotIn a => by simp only [Tm.tren, a.tren_id]
    | .quotEq a0 a1 rel _ => by simp only [Tm.tren, a0.tren_id, a1.tren_id, rel.tren_id]
    | .quotTrunc x y p q _ _ => by simp only [Tm.tren, x.tren_id, y.tren_id, p.tren_id, q.tren_id]
    | .quotRec C f eq tr x => by
        simp only [Tm.tren, TRen.lift_id, C.tren_id, f.tren_id, eq.tren_id, tr.tren_id, x.tren_id]
    | .cQuot a r => by simp only [Tm.tren, TRen.lift2_id, a.tren_id, r.tren_id]
    | .inlP a => by simp only [Tm.tren, a.tren_id]
    | .inrP b => by simp only [Tm.tren, b.tren_id]
    | .glueP f g c _ => by simp only [Tm.tren, f.tren_id, g.tren_id, c.tren_id]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.tren, TRen.lift_id, M.tren_id, fl.tren_id, fr.tren_id, fg.tren_id, x.tren_id]
    | .cPushout a b c f g => by
        simp only [Tm.tren, a.tren_id, b.tren_id, c.tren_id, f.tren_id, g.tren_id]
end

mutual
  theorem Ty.tren_comp {d p m n : Nat} (ρ₂ : TRen p m) (ρ₁ : TRen m n) :
      (A : Ty d n) → (A.tren ρ₁).tren ρ₂ = A.tren (TRen.comp ρ₂ ρ₁)
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.tren, A.tren_comp, B.tren_comp]
    | .pi A B => by simp only [Ty.tren, A.tren_comp, B.tren_comp, TRen.lift_comp]
    | .sigma A B => by simp only [Ty.tren, A.tren_comp, B.tren_comp, TRen.lift_comp]
    | .pathP A a0 a1 => by simp only [Ty.tren, A.tren_comp, a0.tren_comp, a1.tren_comp]
    | .u _ => rfl
    | .el a => by simp only [Ty.tren, a.tren_comp]
    | .glue _ T e B => by simp only [Ty.tren, T.tren_comp, e.tren_comp, B.tren_comp]
    | .list A => by simp only [Ty.tren, A.tren_comp]
    | .s1 => rfl
    | .susp A => by simp only [Ty.tren, A.tren_comp]
    | .trunc A => by simp only [Ty.tren, A.tren_comp]
    | .id A a0 a1 => by simp only [Ty.tren, A.tren_comp, a0.tren_comp, a1.tren_comp]
    | .quot A R => by simp only [Ty.tren, A.tren_comp, R.tren_comp, TRen.lift2_comp]
    | .pushout A B C f g => by
        simp only [Ty.tren, A.tren_comp, B.tren_comp, C.tren_comp, f.tren_comp, g.tren_comp]

  theorem Tm.tren_comp {d p m n : Nat} (ρ₂ : TRen p m) (ρ₁ : TRen m n) :
      (t : Tm d n) → (t.tren ρ₁).tren ρ₂ = t.tren (TRen.comp ρ₂ ρ₁)
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by simp only [Tm.tren, C.tren_comp, TRen.lift_comp, t.tren_comp]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.tren, C.tren_comp, TRen.lift_comp, t.tren_comp, u0.tren_comp, u1.tren_comp]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.tren, t.tren_comp]
    | .natRec C z s t => by
        simp only [Tm.tren, C.tren_comp, TRen.lift_comp, TRen.lift2_comp, z.tren_comp, s.tren_comp, t.tren_comp]
    | .inl t => by simp only [Tm.tren, t.tren_comp]
    | .inr t => by simp only [Tm.tren, t.tren_comp]
    | .sumRec C u v t => by
        simp only [Tm.tren, C.tren_comp, u.tren_comp, v.tren_comp, TRen.lift_comp, t.tren_comp]
    | .lam A t => by simp only [Tm.tren, A.tren_comp, t.tren_comp, TRen.lift_comp]
    | .app f u => by simp only [Tm.tren, f.tren_comp, u.tren_comp]
    | .pair t u => by simp only [Tm.tren, t.tren_comp, u.tren_comp]
    | .fst t => by simp only [Tm.tren, t.tren_comp]
    | .snd t => by simp only [Tm.tren, t.tren_comp]
    | .plam t => by simp only [Tm.tren, t.tren_comp]
    | .papp p _ => by simp only [Tm.tren, p.tren_comp]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tren, t.tren_comp, u.tren_comp]
    | .com A _ _ _ t b => by simp only [Tm.tren, A.tren_comp, t.tren_comp, b.tren_comp]
    | .fhcom A _ _ _ t b => by simp only [Tm.tren, A.tren_comp, t.tren_comp, b.tren_comp]
    | .ann t A => by simp only [Tm.tren, t.tren_comp, A.tren_comp]
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.tren, a.tren_comp, b.tren_comp]
    | .cPi a b => by simp only [Tm.tren, a.tren_comp, b.tren_comp, TRen.lift_comp]
    | .cSigma a b => by simp only [Tm.tren, a.tren_comp, b.tren_comp, TRen.lift_comp]
    | .cPathP a a0 a1 => by simp only [Tm.tren, a.tren_comp, a0.tren_comp, a1.tren_comp]
    | .cGlue _ t e b => by simp only [Tm.tren, t.tren_comp, e.tren_comp, b.tren_comp]
    | .lift a => by simp only [Tm.tren, a.tren_comp]
    | .glueTm _ T e B t a => by
        simp only [Tm.tren, T.tren_comp, e.tren_comp, B.tren_comp, t.tren_comp, a.tren_comp]
    | .unglue _ e B g => by simp only [Tm.tren, e.tren_comp, B.tren_comp, g.tren_comp]
    | .nil => rfl
    | .cons h t => by simp only [Tm.tren, h.tren_comp, t.tren_comp]
    | .listRec C z c xs => by
        simp only [Tm.tren, C.tren_comp, TRen.lift_comp, TRen.lift3_comp, z.tren_comp, c.tren_comp, xs.tren_comp]
    | .cList a => by simp only [Tm.tren, a.tren_comp]
    | .base | .loop _ | .cS1 _ => rfl
    | .s1Rec C b l x => by simp only [Tm.tren, TRen.lift_comp, C.tren_comp, b.tren_comp, l.tren_comp, x.tren_comp]
    | .north | .south => rfl
    | .merid a _ => by simp only [Tm.tren, a.tren_comp]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.tren, TRen.lift_comp, C.tren_comp, nTerm.tren_comp, sTerm.tren_comp, m.tren_comp, x.tren_comp]
    | .coeHit A _ _ b => by simp only [Tm.tren, A.tren_comp, b.tren_comp]
    | .cSusp a => by simp only [Tm.tren, a.tren_comp]
    | .inTrunc a => by simp only [Tm.tren, a.tren_comp]
    | .squash x y _ => by simp only [Tm.tren, x.tren_comp, y.tren_comp]
    | .truncRec C f sq x => by
        simp only [Tm.tren, TRen.lift_comp, C.tren_comp, f.tren_comp, sq.tren_comp, x.tren_comp]
    | .cTrunc a => by simp only [Tm.tren, a.tren_comp]
    | .idIn _ p => by simp only [Tm.tren, p.tren_comp]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.tren, TRen.lift2_comp, A.tren_comp, a0.tren_comp, C.tren_comp, dTerm.tren_comp, e.tren_comp]
    | .cId a a0 a1 => by simp only [Tm.tren, a.tren_comp, a0.tren_comp, a1.tren_comp]
    | .quotIn a => by simp only [Tm.tren, a.tren_comp]
    | .quotEq a0 a1 rel _ => by simp only [Tm.tren, a0.tren_comp, a1.tren_comp, rel.tren_comp]
    | .quotTrunc x y p q _ _ => by simp only [Tm.tren, x.tren_comp, y.tren_comp, p.tren_comp, q.tren_comp]
    | .quotRec C f eq tr x => by
        simp only [Tm.tren, TRen.lift_comp, C.tren_comp, f.tren_comp, eq.tren_comp, tr.tren_comp, x.tren_comp]
    | .cQuot a r => by simp only [Tm.tren, TRen.lift2_comp, a.tren_comp, r.tren_comp]
    | .inlP a => by simp only [Tm.tren, a.tren_comp]
    | .inrP b => by simp only [Tm.tren, b.tren_comp]
    | .glueP f g c _ => by simp only [Tm.tren, f.tren_comp, g.tren_comp, c.tren_comp]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.tren, TRen.lift_comp, M.tren_comp, fl.tren_comp, fr.tren_comp,
          fg.tren_comp, x.tren_comp]
    | .cPushout a b c f g => by
        simp only [Tm.tren, a.tren_comp, b.tren_comp, c.tren_comp, f.tren_comp, g.tren_comp]
end

mutual
  theorem Ty.dsubst_tren_comm {k d m n : Nat} (σ : DSub k d) (ρ : TRen m n) :
      (A : Ty d n) → (A.tren ρ).dsubst σ = (A.dsubst σ).tren ρ
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.tren, Ty.dsubst, A.dsubst_tren_comm, B.dsubst_tren_comm]
    | .pi A B => by simp only [Ty.tren, Ty.dsubst, A.dsubst_tren_comm, B.dsubst_tren_comm]
    | .sigma A B => by simp only [Ty.tren, Ty.dsubst, A.dsubst_tren_comm, B.dsubst_tren_comm]
    | .pathP A a0 a1 => by
        simp only [Ty.tren, Ty.dsubst, A.dsubst_tren_comm, a0.dsubst_tren_comm, a1.dsubst_tren_comm]
    | .u _ => rfl
    | .el a => by simp only [Ty.tren, Ty.dsubst, a.dsubst_tren_comm]
    | .glue _ T e B => by
        simp only [Ty.tren, Ty.dsubst, T.dsubst_tren_comm, e.dsubst_tren_comm, B.dsubst_tren_comm]
    | .list A => by simp only [Ty.tren, Ty.dsubst, A.dsubst_tren_comm]
    | .s1 => rfl
    | .susp A => by simp only [Ty.tren, Ty.dsubst, A.dsubst_tren_comm]
    | .trunc A => by simp only [Ty.tren, Ty.dsubst, A.dsubst_tren_comm]
    | .id A a0 a1 => by
        simp only [Ty.tren, Ty.dsubst, A.dsubst_tren_comm, a0.dsubst_tren_comm, a1.dsubst_tren_comm]
    | .quot A R => by simp only [Ty.tren, Ty.dsubst, A.dsubst_tren_comm, R.dsubst_tren_comm]
    | .pushout A B C f g => by
        simp only [Ty.tren, Ty.dsubst, A.dsubst_tren_comm, B.dsubst_tren_comm, C.dsubst_tren_comm,
          f.dsubst_tren_comm, g.dsubst_tren_comm]

  theorem Tm.dsubst_tren_comm {k d m n : Nat} (σ : DSub k d) (ρ : TRen m n) :
      (t : Tm d n) → (t.tren ρ).dsubst σ = (t.dsubst σ).tren ρ
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by simp only [Tm.tren, Tm.dsubst, C.dsubst_tren_comm, t.dsubst_tren_comm]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.tren, Tm.dsubst, C.dsubst_tren_comm, t.dsubst_tren_comm,
          u0.dsubst_tren_comm, u1.dsubst_tren_comm]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.tren, Tm.dsubst, t.dsubst_tren_comm]
    | .natRec C z s t => by
        simp only [Tm.tren, Tm.dsubst, C.dsubst_tren_comm, z.dsubst_tren_comm,
          s.dsubst_tren_comm, t.dsubst_tren_comm]
    | .inl t => by simp only [Tm.tren, Tm.dsubst, t.dsubst_tren_comm]
    | .inr t => by simp only [Tm.tren, Tm.dsubst, t.dsubst_tren_comm]
    | .sumRec C u v t => by
        simp only [Tm.tren, Tm.dsubst, C.dsubst_tren_comm, u.dsubst_tren_comm,
          v.dsubst_tren_comm, t.dsubst_tren_comm]
    | .lam A t => by simp only [Tm.tren, Tm.dsubst, A.dsubst_tren_comm, t.dsubst_tren_comm]
    | .app f u => by simp only [Tm.tren, Tm.dsubst, f.dsubst_tren_comm, u.dsubst_tren_comm]
    | .pair t u => by simp only [Tm.tren, Tm.dsubst, t.dsubst_tren_comm, u.dsubst_tren_comm]
    | .fst t => by simp only [Tm.tren, Tm.dsubst, t.dsubst_tren_comm]
    | .snd t => by simp only [Tm.tren, Tm.dsubst, t.dsubst_tren_comm]
    | .plam t => by simp only [Tm.tren, Tm.dsubst, t.dsubst_tren_comm]
    | .papp p _ => by simp only [Tm.tren, Tm.dsubst, p.dsubst_tren_comm]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tren, Tm.dsubst, t.dsubst_tren_comm, u.dsubst_tren_comm]
    | .com A _ _ _ t b => by
        simp only [Tm.tren, Tm.dsubst, A.dsubst_tren_comm, t.dsubst_tren_comm, b.dsubst_tren_comm]
    | .fhcom A _ _ _ t b => by
        simp only [Tm.tren, Tm.dsubst, A.dsubst_tren_comm, t.dsubst_tren_comm, b.dsubst_tren_comm]
    | .ann t A => by simp only [Tm.tren, Tm.dsubst, t.dsubst_tren_comm, A.dsubst_tren_comm]
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm, b.dsubst_tren_comm]
    | .cPi a b => by simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm, b.dsubst_tren_comm]
    | .cSigma a b => by simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm, b.dsubst_tren_comm]
    | .cPathP a a0 a1 => by
        simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm, a0.dsubst_tren_comm, a1.dsubst_tren_comm]
    | .cGlue _ t e b => by
        simp only [Tm.tren, Tm.dsubst, t.dsubst_tren_comm, e.dsubst_tren_comm, b.dsubst_tren_comm]
    | .lift a => by simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm]
    | .glueTm _ T e B t a => by
        simp only [Tm.tren, Tm.dsubst, T.dsubst_tren_comm, e.dsubst_tren_comm, B.dsubst_tren_comm,
          t.dsubst_tren_comm, a.dsubst_tren_comm]
    | .unglue _ e B g => by
        simp only [Tm.tren, Tm.dsubst, e.dsubst_tren_comm, B.dsubst_tren_comm, g.dsubst_tren_comm]
    | .nil => rfl
    | .cons h t => by simp only [Tm.tren, Tm.dsubst, h.dsubst_tren_comm, t.dsubst_tren_comm]
    | .listRec C z c xs => by
        simp only [Tm.tren, Tm.dsubst, C.dsubst_tren_comm, z.dsubst_tren_comm, c.dsubst_tren_comm, xs.dsubst_tren_comm]
    | .cList a => by simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm]
    | .base | .loop _ | .cS1 _ => rfl
    | .s1Rec C b l x => by simp only [Tm.tren, Tm.dsubst, C.dsubst_tren_comm, b.dsubst_tren_comm, l.dsubst_tren_comm, x.dsubst_tren_comm]
    | .north | .south => rfl
    | .merid a _ => by simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.tren, Tm.dsubst, C.dsubst_tren_comm, nTerm.dsubst_tren_comm, sTerm.dsubst_tren_comm,
          m.dsubst_tren_comm, x.dsubst_tren_comm]
    | .coeHit A _ _ b => by simp only [Tm.tren, Tm.dsubst, A.dsubst_tren_comm, b.dsubst_tren_comm]
    | .cSusp a => by simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm]
    | .inTrunc a => by simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm]
    | .squash x y _ => by simp only [Tm.tren, Tm.dsubst, x.dsubst_tren_comm, y.dsubst_tren_comm]
    | .truncRec C f sq x => by
        simp only [Tm.tren, Tm.dsubst, C.dsubst_tren_comm, f.dsubst_tren_comm,
          sq.dsubst_tren_comm, x.dsubst_tren_comm]
    | .cTrunc a => by simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm]
    | .idIn _ p => by simp only [Tm.tren, Tm.dsubst, p.dsubst_tren_comm]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.tren, Tm.dsubst, A.dsubst_tren_comm, a0.dsubst_tren_comm, C.dsubst_tren_comm,
          dTerm.dsubst_tren_comm, e.dsubst_tren_comm]
    | .cId a a0 a1 => by
        simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm, a0.dsubst_tren_comm, a1.dsubst_tren_comm]
    | .quotIn a => by simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm]
    | .quotEq a0 a1 rel _ => by
        simp only [Tm.tren, Tm.dsubst, a0.dsubst_tren_comm, a1.dsubst_tren_comm, rel.dsubst_tren_comm]
    | .quotTrunc x y p q _ _ => by
        simp only [Tm.tren, Tm.dsubst, x.dsubst_tren_comm, y.dsubst_tren_comm,
          p.dsubst_tren_comm, q.dsubst_tren_comm]
    | .quotRec C f eq tr x => by
        simp only [Tm.tren, Tm.dsubst, C.dsubst_tren_comm, f.dsubst_tren_comm,
          eq.dsubst_tren_comm, tr.dsubst_tren_comm, x.dsubst_tren_comm]
    | .cQuot a r => by simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm, r.dsubst_tren_comm]
    | .inlP a => by simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm]
    | .inrP b => by simp only [Tm.tren, Tm.dsubst, b.dsubst_tren_comm]
    | .glueP f g c _ => by
        simp only [Tm.tren, Tm.dsubst, f.dsubst_tren_comm, g.dsubst_tren_comm, c.dsubst_tren_comm]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.tren, Tm.dsubst, M.dsubst_tren_comm, fl.dsubst_tren_comm, fr.dsubst_tren_comm,
          fg.dsubst_tren_comm, x.dsubst_tren_comm]
    | .cPushout a b c f g => by
        simp only [Tm.tren, Tm.dsubst, a.dsubst_tren_comm, b.dsubst_tren_comm, c.dsubst_tren_comm,
          f.dsubst_tren_comm, g.dsubst_tren_comm]
end

/-! ## `tsubst` Identity and Commutation with `dsubst` -/

namespace TSub

theorem lift_id {d n : Nat} : lift (id (d := d) (n := n)) = id := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem lift2_id {d n : Nat} : lift2 (id (d := d) (n := n)) = id := by
  simp only [lift2, lift_id]

theorem lift3_id {d n : Nat} : lift3 (id (d := d) (n := n)) = id := by
  simp only [lift3, lift2_id, lift_id]

theorem dshift_id {d n : Nat} : dshift (id (d := d) (n := n)) = id := by
  funext _; rfl

theorem dsubst_lift {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
    dsubst σ (lift γ) = lift (dsubst σ γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [dsubst, lift, Fin.cases_succ, Tm.dsubst_tren_comm]

theorem dsubst_lift2 {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
    dsubst σ (lift2 γ) = lift2 (dsubst σ γ) := by
  simp only [lift2, dsubst_lift]

theorem dsubst_lift3 {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
    dsubst σ (lift3 γ) = lift3 (dsubst σ γ) := by
  simp only [lift3, dsubst_lift2, dsubst_lift]

theorem dsubst_dshift {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
    dsubst (DSub.lift σ) (dshift γ) = dshift (dsubst σ γ) := by
  funext x
  simp only [dsubst, dshift, Tm.dsubst_comp, DSub.shift_lift]

theorem ofRen_lift {d m n : Nat} (ρ : TRen m n) :
    ofRen (d := d) (TRen.lift ρ) = lift (ofRen ρ) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem ofRen_lift2 {d m n : Nat} (ρ : TRen m n) :
    ofRen (d := d) (TRen.lift2 ρ) = lift2 (ofRen ρ) := by
  simp only [TRen.lift2, lift2, ofRen_lift]

theorem ofRen_lift3 {d m n : Nat} (ρ : TRen m n) :
    ofRen (d := d) (TRen.lift3 ρ) = lift3 (ofRen ρ) := by
  simp only [TRen.lift3, lift3, ofRen_lift2, ofRen_lift]

theorem ofRen_dshift {d m n : Nat} (ρ : TRen m n) :
    dshift (ofRen (d := d) ρ) = ofRen ρ := by
  funext _; rfl

end TSub

mutual
  theorem Ty.tsubst_id {d n : Nat} : (A : Ty d n) → A.tsubst TSub.id = A
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.tsubst, A.tsubst_id, B.tsubst_id]
    | .pi A B => by simp only [Ty.tsubst, TSub.lift_id, A.tsubst_id, B.tsubst_id]
    | .sigma A B => by simp only [Ty.tsubst, TSub.lift_id, A.tsubst_id, B.tsubst_id]
    | .pathP A a0 a1 => by
        simp only [Ty.tsubst, TSub.dshift_id, A.tsubst_id, a0.tsubst_id, a1.tsubst_id]
    | .u _ => rfl
    | .el a => by simp only [Ty.tsubst, a.tsubst_id]
    | .glue _ T e B => by simp only [Ty.tsubst, T.tsubst_id, e.tsubst_id, B.tsubst_id]
    | .list A => by simp only [Ty.tsubst, A.tsubst_id]
    | .s1 => rfl
    | .susp A => by simp only [Ty.tsubst, A.tsubst_id]
    | .trunc A => by simp only [Ty.tsubst, A.tsubst_id]
    | .id A a0 a1 => by simp only [Ty.tsubst, A.tsubst_id, a0.tsubst_id, a1.tsubst_id]
    | .quot A R => by simp only [Ty.tsubst, TSub.lift2_id, A.tsubst_id, R.tsubst_id]
    | .pushout A B C f g => by
        simp only [Ty.tsubst, A.tsubst_id, B.tsubst_id, C.tsubst_id, f.tsubst_id, g.tsubst_id]

  theorem Tm.tsubst_id {d n : Nat} : (t : Tm d n) → t.tsubst TSub.id = t
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by simp only [Tm.tsubst, TSub.lift_id, C.tsubst_id, t.tsubst_id]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.tsubst, TSub.lift_id, C.tsubst_id, t.tsubst_id, u0.tsubst_id, u1.tsubst_id]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.tsubst, t.tsubst_id]
    | .natRec C z s t => by
        simp only [Tm.tsubst, TSub.lift_id, TSub.lift2_id, C.tsubst_id, z.tsubst_id, s.tsubst_id, t.tsubst_id]
    | .inl t => by simp only [Tm.tsubst, t.tsubst_id]
    | .inr t => by simp only [Tm.tsubst, t.tsubst_id]
    | .sumRec C u v t => by
        simp only [Tm.tsubst, TSub.lift_id, C.tsubst_id, u.tsubst_id, v.tsubst_id, t.tsubst_id]
    | .lam A t => by simp only [Tm.tsubst, TSub.lift_id, A.tsubst_id, t.tsubst_id]
    | .app f u => by simp only [Tm.tsubst, f.tsubst_id, u.tsubst_id]
    | .pair t u => by simp only [Tm.tsubst, t.tsubst_id, u.tsubst_id]
    | .fst t => by simp only [Tm.tsubst, t.tsubst_id]
    | .snd t => by simp only [Tm.tsubst, t.tsubst_id]
    | .plam t => by simp only [Tm.tsubst, TSub.dshift_id, t.tsubst_id]
    | .papp p _ => by simp only [Tm.tsubst, p.tsubst_id]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tsubst, t.tsubst_id, u.tsubst_id]
    | .com A _ _ _ t b => by
        simp only [Tm.tsubst, TSub.dshift_id, A.tsubst_id, t.tsubst_id, b.tsubst_id]
    | .fhcom A _ _ _ t b => by
        simp only [Tm.tsubst, TSub.dshift_id, A.tsubst_id, t.tsubst_id, b.tsubst_id]
    | .ann t A => by simp only [Tm.tsubst, t.tsubst_id, A.tsubst_id]
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.tsubst, a.tsubst_id, b.tsubst_id]
    | .cPi a b => by simp only [Tm.tsubst, TSub.lift_id, a.tsubst_id, b.tsubst_id]
    | .cSigma a b => by simp only [Tm.tsubst, TSub.lift_id, a.tsubst_id, b.tsubst_id]
    | .cPathP a a0 a1 => by
        simp only [Tm.tsubst, TSub.dshift_id, a.tsubst_id, a0.tsubst_id, a1.tsubst_id]
    | .cGlue _ t e b => by simp only [Tm.tsubst, t.tsubst_id, e.tsubst_id, b.tsubst_id]
    | .lift a => by simp only [Tm.tsubst, a.tsubst_id]
    | .glueTm _ T e B t a => by
        simp only [Tm.tsubst, T.tsubst_id, e.tsubst_id, B.tsubst_id, t.tsubst_id, a.tsubst_id]
    | .unglue _ e B g => by simp only [Tm.tsubst, e.tsubst_id, B.tsubst_id, g.tsubst_id]
    | .nil => rfl
    | .cons h t => by simp only [Tm.tsubst, h.tsubst_id, t.tsubst_id]
    | .listRec C z c xs => by
        simp only [Tm.tsubst, TSub.lift_id, TSub.lift3_id, C.tsubst_id, z.tsubst_id, c.tsubst_id, xs.tsubst_id]
    | .cList a => by simp only [Tm.tsubst, a.tsubst_id]
    | .base | .loop _ | .cS1 _ => rfl
    | .s1Rec C b l x => by simp only [Tm.tsubst, TSub.lift_id, TSub.dshift_id, C.tsubst_id, b.tsubst_id, l.tsubst_id, x.tsubst_id]
    | .north | .south => rfl
    | .merid a _ => by simp only [Tm.tsubst, a.tsubst_id]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.tsubst, TSub.lift_id, TSub.dshift_id, C.tsubst_id, nTerm.tsubst_id, sTerm.tsubst_id, m.tsubst_id, x.tsubst_id]
    | .coeHit A _ _ b => by simp only [Tm.tsubst, TSub.dshift_id, A.tsubst_id, b.tsubst_id]
    | .cSusp a => by simp only [Tm.tsubst, a.tsubst_id]
    | .inTrunc a => by simp only [Tm.tsubst, a.tsubst_id]
    | .squash x y _ => by simp only [Tm.tsubst, x.tsubst_id, y.tsubst_id]
    | .truncRec C f sq x => by
        simp only [Tm.tsubst, TSub.lift_id, C.tsubst_id, f.tsubst_id, sq.tsubst_id, x.tsubst_id]
    | .cTrunc a => by simp only [Tm.tsubst, a.tsubst_id]
    | .idIn _ p => by simp only [Tm.tsubst, p.tsubst_id]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.tsubst, TSub.lift2_id, A.tsubst_id, a0.tsubst_id, C.tsubst_id, dTerm.tsubst_id, e.tsubst_id]
    | .cId a a0 a1 => by simp only [Tm.tsubst, a.tsubst_id, a0.tsubst_id, a1.tsubst_id]
    | .quotIn a => by simp only [Tm.tsubst, a.tsubst_id]
    | .quotEq a0 a1 rel _ => by simp only [Tm.tsubst, a0.tsubst_id, a1.tsubst_id, rel.tsubst_id]
    | .quotTrunc x y p q _ _ => by simp only [Tm.tsubst, x.tsubst_id, y.tsubst_id, p.tsubst_id, q.tsubst_id]
    | .quotRec C f eq tr x => by
        simp only [Tm.tsubst, TSub.lift_id, C.tsubst_id, f.tsubst_id, eq.tsubst_id, tr.tsubst_id, x.tsubst_id]
    | .cQuot a r => by simp only [Tm.tsubst, TSub.lift2_id, a.tsubst_id, r.tsubst_id]
    | .inlP a => by simp only [Tm.tsubst, a.tsubst_id]
    | .inrP b => by simp only [Tm.tsubst, b.tsubst_id]
    | .glueP f g c _ => by simp only [Tm.tsubst, f.tsubst_id, g.tsubst_id, c.tsubst_id]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.tsubst, TSub.lift_id, TSub.dshift_id, M.tsubst_id, fl.tsubst_id,
          fr.tsubst_id, fg.tsubst_id, x.tsubst_id]
    | .cPushout a b c f g => by
        simp only [Tm.tsubst, a.tsubst_id, b.tsubst_id, c.tsubst_id, f.tsubst_id, g.tsubst_id]
end

/- Required substitution law 3 (`rule-sheet.md` §1.2):
   `(A[γ])⟨σ⟩ = (A⟨σ⟩)[γ⟨σ⟩]` and `(t[γ])⟨σ⟩ = (t⟨σ⟩)[γ⟨σ⟩]`. -/
mutual
  theorem Ty.tsubst_dsubst_comm {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
      (A : Ty d n) → (A.tsubst γ).dsubst σ = (A.dsubst σ).tsubst (TSub.dsubst σ γ)
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.tsubst, Ty.dsubst, A.tsubst_dsubst_comm, B.tsubst_dsubst_comm]
    | .pi A B => by
        simp only [Ty.tsubst, Ty.dsubst, A.tsubst_dsubst_comm, B.tsubst_dsubst_comm, TSub.dsubst_lift]
    | .sigma A B => by
        simp only [Ty.tsubst, Ty.dsubst, A.tsubst_dsubst_comm, B.tsubst_dsubst_comm, TSub.dsubst_lift]
    | .pathP A a0 a1 => by
        simp only [Ty.tsubst, Ty.dsubst, A.tsubst_dsubst_comm, TSub.dsubst_dshift,
          a0.tsubst_dsubst_comm, a1.tsubst_dsubst_comm]
    | .u _ => rfl
    | .el a => by simp only [Ty.tsubst, Ty.dsubst, a.tsubst_dsubst_comm]
    | .glue _ T e B => by
        simp only [Ty.tsubst, Ty.dsubst, T.tsubst_dsubst_comm, e.tsubst_dsubst_comm, B.tsubst_dsubst_comm]
    | .list A => by simp only [Ty.tsubst, Ty.dsubst, A.tsubst_dsubst_comm]
    | .s1 => rfl
    | .susp A => by simp only [Ty.tsubst, Ty.dsubst, A.tsubst_dsubst_comm]
    | .trunc A => by simp only [Ty.tsubst, Ty.dsubst, A.tsubst_dsubst_comm]
    | .id A a0 a1 => by
        simp only [Ty.tsubst, Ty.dsubst, A.tsubst_dsubst_comm, a0.tsubst_dsubst_comm, a1.tsubst_dsubst_comm]
    | .quot A R => by
        simp only [Ty.tsubst, Ty.dsubst, A.tsubst_dsubst_comm, R.tsubst_dsubst_comm, TSub.dsubst_lift2]
    | .pushout A B C f g => by
        simp only [Ty.tsubst, Ty.dsubst, A.tsubst_dsubst_comm, B.tsubst_dsubst_comm, C.tsubst_dsubst_comm,
          f.tsubst_dsubst_comm, g.tsubst_dsubst_comm]

  theorem Tm.tsubst_dsubst_comm {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
      (t : Tm d n) → (t.tsubst γ).dsubst σ = (t.dsubst σ).tsubst (TSub.dsubst σ γ)
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by
        simp only [Tm.tsubst, Tm.dsubst, C.tsubst_dsubst_comm, TSub.dsubst_lift, t.tsubst_dsubst_comm]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.tsubst, Tm.dsubst, C.tsubst_dsubst_comm, TSub.dsubst_lift,
          t.tsubst_dsubst_comm, u0.tsubst_dsubst_comm, u1.tsubst_dsubst_comm]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.tsubst, Tm.dsubst, t.tsubst_dsubst_comm]
    | .natRec C z s t => by
        simp only [Tm.tsubst, Tm.dsubst, C.tsubst_dsubst_comm, TSub.dsubst_lift, TSub.dsubst_lift2,
          z.tsubst_dsubst_comm, s.tsubst_dsubst_comm, t.tsubst_dsubst_comm]
    | .inl t => by simp only [Tm.tsubst, Tm.dsubst, t.tsubst_dsubst_comm]
    | .inr t => by simp only [Tm.tsubst, Tm.dsubst, t.tsubst_dsubst_comm]
    | .sumRec C u v t => by
        simp only [Tm.tsubst, Tm.dsubst, C.tsubst_dsubst_comm, u.tsubst_dsubst_comm,
          v.tsubst_dsubst_comm, TSub.dsubst_lift, t.tsubst_dsubst_comm]
    | .lam A t => by
        simp only [Tm.tsubst, Tm.dsubst, A.tsubst_dsubst_comm, t.tsubst_dsubst_comm, TSub.dsubst_lift]
    | .app f u => by simp only [Tm.tsubst, Tm.dsubst, f.tsubst_dsubst_comm, u.tsubst_dsubst_comm]
    | .pair t u => by simp only [Tm.tsubst, Tm.dsubst, t.tsubst_dsubst_comm, u.tsubst_dsubst_comm]
    | .fst t => by simp only [Tm.tsubst, Tm.dsubst, t.tsubst_dsubst_comm]
    | .snd t => by simp only [Tm.tsubst, Tm.dsubst, t.tsubst_dsubst_comm]
    | .plam t => by simp only [Tm.tsubst, Tm.dsubst, t.tsubst_dsubst_comm, TSub.dsubst_dshift]
    | .papp p _ => by simp only [Tm.tsubst, Tm.dsubst, p.tsubst_dsubst_comm]
    | .abort => rfl
    | .split _ t _ u => by
        simp only [Tm.tsubst, Tm.dsubst, t.tsubst_dsubst_comm, u.tsubst_dsubst_comm]
    | .com A _ _ _ t b => by
        simp only [Tm.tsubst, Tm.dsubst, A.tsubst_dsubst_comm, t.tsubst_dsubst_comm,
          b.tsubst_dsubst_comm, TSub.dsubst_dshift]
    | .fhcom A _ _ _ t b => by
        simp only [Tm.tsubst, Tm.dsubst, A.tsubst_dsubst_comm, t.tsubst_dsubst_comm,
          b.tsubst_dsubst_comm, TSub.dsubst_dshift]
    | .ann t A => by simp only [Tm.tsubst, Tm.dsubst, t.tsubst_dsubst_comm, A.tsubst_dsubst_comm]
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm, b.tsubst_dsubst_comm]
    | .cPi a b => by
        simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm, b.tsubst_dsubst_comm, TSub.dsubst_lift]
    | .cSigma a b => by
        simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm, b.tsubst_dsubst_comm, TSub.dsubst_lift]
    | .cPathP a a0 a1 => by
        simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm, TSub.dsubst_dshift,
          a0.tsubst_dsubst_comm, a1.tsubst_dsubst_comm]
    | .cGlue _ t e b => by
        simp only [Tm.tsubst, Tm.dsubst, t.tsubst_dsubst_comm, e.tsubst_dsubst_comm, b.tsubst_dsubst_comm]
    | .lift a => by simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm]
    | .glueTm _ T e B t a => by
        simp only [Tm.tsubst, Tm.dsubst, T.tsubst_dsubst_comm, e.tsubst_dsubst_comm,
          B.tsubst_dsubst_comm, t.tsubst_dsubst_comm, a.tsubst_dsubst_comm]
    | .unglue _ e B g => by
        simp only [Tm.tsubst, Tm.dsubst, e.tsubst_dsubst_comm, B.tsubst_dsubst_comm, g.tsubst_dsubst_comm]
    | .nil => rfl
    | .cons h t => by simp only [Tm.tsubst, Tm.dsubst, h.tsubst_dsubst_comm, t.tsubst_dsubst_comm]
    | .listRec C z c xs => by
        simp only [Tm.tsubst, Tm.dsubst, C.tsubst_dsubst_comm, TSub.dsubst_lift, TSub.dsubst_lift3,
          z.tsubst_dsubst_comm, c.tsubst_dsubst_comm, xs.tsubst_dsubst_comm]
    | .cList a => by simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm]
    | .base | .loop _ | .cS1 _ => rfl
    | .s1Rec C b l x => by simp only [Tm.tsubst, Tm.dsubst, C.tsubst_dsubst_comm, b.tsubst_dsubst_comm, l.tsubst_dsubst_comm, x.tsubst_dsubst_comm, TSub.dsubst_lift, TSub.dsubst_dshift]
    | .north | .south => rfl
    | .merid a _ => by simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.tsubst, Tm.dsubst, C.tsubst_dsubst_comm, nTerm.tsubst_dsubst_comm, sTerm.tsubst_dsubst_comm,
          m.tsubst_dsubst_comm, x.tsubst_dsubst_comm, TSub.dsubst_lift, TSub.dsubst_dshift]
    | .coeHit A _ _ b => by
        simp only [Tm.tsubst, Tm.dsubst, A.tsubst_dsubst_comm, b.tsubst_dsubst_comm, TSub.dsubst_dshift]
    | .cSusp a => by simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm]
    | .inTrunc a => by simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm]
    | .squash x y _ => by simp only [Tm.tsubst, Tm.dsubst, x.tsubst_dsubst_comm, y.tsubst_dsubst_comm]
    | .truncRec C f sq x => by
        simp only [Tm.tsubst, Tm.dsubst, C.tsubst_dsubst_comm, f.tsubst_dsubst_comm,
          sq.tsubst_dsubst_comm, x.tsubst_dsubst_comm, TSub.dsubst_lift]
    | .cTrunc a => by simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm]
    | .idIn _ p => by simp only [Tm.tsubst, Tm.dsubst, p.tsubst_dsubst_comm]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.tsubst, Tm.dsubst, A.tsubst_dsubst_comm, a0.tsubst_dsubst_comm, C.tsubst_dsubst_comm,
          dTerm.tsubst_dsubst_comm, e.tsubst_dsubst_comm, TSub.dsubst_lift2]
    | .cId a a0 a1 => by
        simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm, a0.tsubst_dsubst_comm, a1.tsubst_dsubst_comm]
    | .quotIn a => by simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm]
    | .quotEq a0 a1 rel _ => by
        simp only [Tm.tsubst, Tm.dsubst, a0.tsubst_dsubst_comm, a1.tsubst_dsubst_comm, rel.tsubst_dsubst_comm]
    | .quotTrunc x y p q _ _ => by
        simp only [Tm.tsubst, Tm.dsubst, x.tsubst_dsubst_comm, y.tsubst_dsubst_comm,
          p.tsubst_dsubst_comm, q.tsubst_dsubst_comm]
    | .quotRec C f eq tr x => by
        simp only [Tm.tsubst, Tm.dsubst, C.tsubst_dsubst_comm, f.tsubst_dsubst_comm,
          eq.tsubst_dsubst_comm, tr.tsubst_dsubst_comm, x.tsubst_dsubst_comm, TSub.dsubst_lift]
    | .cQuot a r => by
        simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm, r.tsubst_dsubst_comm, TSub.dsubst_lift2]
    | .inlP a => by simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm]
    | .inrP b => by simp only [Tm.tsubst, Tm.dsubst, b.tsubst_dsubst_comm]
    | .glueP f g c _ => by
        simp only [Tm.tsubst, Tm.dsubst, f.tsubst_dsubst_comm, g.tsubst_dsubst_comm, c.tsubst_dsubst_comm]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.tsubst, Tm.dsubst, M.tsubst_dsubst_comm, fl.tsubst_dsubst_comm, fr.tsubst_dsubst_comm,
          fg.tsubst_dsubst_comm, x.tsubst_dsubst_comm, TSub.dsubst_lift, TSub.dsubst_dshift]
    | .cPushout a b c f g => by
        simp only [Tm.tsubst, Tm.dsubst, a.tsubst_dsubst_comm, b.tsubst_dsubst_comm, c.tsubst_dsubst_comm,
          f.tsubst_dsubst_comm, g.tsubst_dsubst_comm]
end

/-! ## `tsubst` Composition & Renaming Interaction -/

mutual
  theorem Ty.tsubst_ofRen {d m n : Nat} (ρ : TRen m n) :
      (A : Ty d n) → A.tsubst (TSub.ofRen ρ) = A.tren ρ
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.tsubst, Ty.tren, A.tsubst_ofRen, B.tsubst_ofRen]
    | .pi A B => by simp only [Ty.tsubst, Ty.tren, ← TSub.ofRen_lift, A.tsubst_ofRen, B.tsubst_ofRen]
    | .sigma A B => by simp only [Ty.tsubst, Ty.tren, ← TSub.ofRen_lift, A.tsubst_ofRen, B.tsubst_ofRen]
    | .pathP A a0 a1 => by
        simp only [Ty.tsubst, Ty.tren, TSub.ofRen_dshift, A.tsubst_ofRen, a0.tsubst_ofRen, a1.tsubst_ofRen]
    | .u _ => rfl
    | .el a => by simp only [Ty.tsubst, Ty.tren, a.tsubst_ofRen]
    | .glue _ T e B => by
        simp only [Ty.tsubst, Ty.tren, T.tsubst_ofRen, e.tsubst_ofRen, B.tsubst_ofRen]
    | .list A => by simp only [Ty.tsubst, Ty.tren, A.tsubst_ofRen]
    | .s1 => rfl
    | .susp A => by simp only [Ty.tsubst, Ty.tren, A.tsubst_ofRen]
    | .trunc A => by simp only [Ty.tsubst, Ty.tren, A.tsubst_ofRen]
    | .id A a0 a1 => by simp only [Ty.tsubst, Ty.tren, A.tsubst_ofRen, a0.tsubst_ofRen, a1.tsubst_ofRen]
    | .quot A R => by simp only [Ty.tsubst, Ty.tren, ← TSub.ofRen_lift2, A.tsubst_ofRen, R.tsubst_ofRen]
    | .pushout A B C f g => by
        simp only [Ty.tsubst, Ty.tren, A.tsubst_ofRen, B.tsubst_ofRen, C.tsubst_ofRen,
          f.tsubst_ofRen, g.tsubst_ofRen]

  theorem Tm.tsubst_ofRen {d m n : Nat} (ρ : TRen m n) :
      (t : Tm d n) → t.tsubst (TSub.ofRen ρ) = t.tren ρ
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by
        simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift, C.tsubst_ofRen, t.tsubst_ofRen]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift, C.tsubst_ofRen,
          t.tsubst_ofRen, u0.tsubst_ofRen, u1.tsubst_ofRen]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.tsubst, Tm.tren, t.tsubst_ofRen]
    | .natRec C z s t => by
        simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift, ← TSub.ofRen_lift2,
          C.tsubst_ofRen, z.tsubst_ofRen, s.tsubst_ofRen, t.tsubst_ofRen]
    | .inl t => by simp only [Tm.tsubst, Tm.tren, t.tsubst_ofRen]
    | .inr t => by simp only [Tm.tsubst, Tm.tren, t.tsubst_ofRen]
    | .sumRec C u v t => by
        simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift,
          C.tsubst_ofRen, u.tsubst_ofRen, v.tsubst_ofRen, t.tsubst_ofRen]
    | .lam A t => by simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift, A.tsubst_ofRen, t.tsubst_ofRen]
    | .app f u => by simp only [Tm.tsubst, Tm.tren, f.tsubst_ofRen, u.tsubst_ofRen]
    | .pair t u => by simp only [Tm.tsubst, Tm.tren, t.tsubst_ofRen, u.tsubst_ofRen]
    | .fst t => by simp only [Tm.tsubst, Tm.tren, t.tsubst_ofRen]
    | .snd t => by simp only [Tm.tsubst, Tm.tren, t.tsubst_ofRen]
    | .plam t => by simp only [Tm.tsubst, Tm.tren, TSub.ofRen_dshift, t.tsubst_ofRen]
    | .papp p _ => by simp only [Tm.tsubst, Tm.tren, p.tsubst_ofRen]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tsubst, Tm.tren, t.tsubst_ofRen, u.tsubst_ofRen]
    | .com A _ _ _ t b => by
        simp only [Tm.tsubst, Tm.tren, TSub.ofRen_dshift, A.tsubst_ofRen, t.tsubst_ofRen, b.tsubst_ofRen]
    | .fhcom A _ _ _ t b => by
        simp only [Tm.tsubst, Tm.tren, TSub.ofRen_dshift, A.tsubst_ofRen, t.tsubst_ofRen, b.tsubst_ofRen]
    | .ann t A => by simp only [Tm.tsubst, Tm.tren, t.tsubst_ofRen, A.tsubst_ofRen]
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.tsubst, Tm.tren, a.tsubst_ofRen, b.tsubst_ofRen]
    | .cPi a b => by simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift, a.tsubst_ofRen, b.tsubst_ofRen]
    | .cSigma a b => by simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift, a.tsubst_ofRen, b.tsubst_ofRen]
    | .cPathP a a0 a1 => by
        simp only [Tm.tsubst, Tm.tren, TSub.ofRen_dshift, a.tsubst_ofRen, a0.tsubst_ofRen, a1.tsubst_ofRen]
    | .cGlue _ t e b => by
        simp only [Tm.tsubst, Tm.tren, t.tsubst_ofRen, e.tsubst_ofRen, b.tsubst_ofRen]
    | .lift a => by simp only [Tm.tsubst, Tm.tren, a.tsubst_ofRen]
    | .glueTm _ T e B t a => by
        simp only [Tm.tsubst, Tm.tren, T.tsubst_ofRen, e.tsubst_ofRen, B.tsubst_ofRen,
          t.tsubst_ofRen, a.tsubst_ofRen]
    | .unglue _ e B g => by
        simp only [Tm.tsubst, Tm.tren, e.tsubst_ofRen, B.tsubst_ofRen, g.tsubst_ofRen]
    | .nil => rfl
    | .cons h t => by simp only [Tm.tsubst, Tm.tren, h.tsubst_ofRen, t.tsubst_ofRen]
    | .listRec C z c xs => by
        simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift, ← TSub.ofRen_lift3,
          C.tsubst_ofRen, z.tsubst_ofRen, c.tsubst_ofRen, xs.tsubst_ofRen]
    | .cList a => by simp only [Tm.tsubst, Tm.tren, a.tsubst_ofRen]
    | .base | .loop _ | .cS1 _ => rfl
    | .s1Rec C b l x => by
        simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift, TSub.ofRen_dshift,
          C.tsubst_ofRen, b.tsubst_ofRen, l.tsubst_ofRen, x.tsubst_ofRen]
    | .north | .south => rfl
    | .merid a _ => by simp only [Tm.tsubst, Tm.tren, a.tsubst_ofRen]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift, TSub.ofRen_dshift,
          C.tsubst_ofRen, nTerm.tsubst_ofRen, sTerm.tsubst_ofRen, m.tsubst_ofRen, x.tsubst_ofRen]
    | .coeHit A _ _ b => by
        simp only [Tm.tsubst, Tm.tren, TSub.ofRen_dshift, A.tsubst_ofRen, b.tsubst_ofRen]
    | .cSusp a => by simp only [Tm.tsubst, Tm.tren, a.tsubst_ofRen]
    | .inTrunc a => by simp only [Tm.tsubst, Tm.tren, a.tsubst_ofRen]
    | .squash x y _ => by simp only [Tm.tsubst, Tm.tren, x.tsubst_ofRen, y.tsubst_ofRen]
    | .truncRec C f sq x => by
        simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift,
          C.tsubst_ofRen, f.tsubst_ofRen, sq.tsubst_ofRen, x.tsubst_ofRen]
    | .cTrunc a => by simp only [Tm.tsubst, Tm.tren, a.tsubst_ofRen]
    | .idIn _ p => by simp only [Tm.tsubst, Tm.tren, p.tsubst_ofRen]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift2, A.tsubst_ofRen, a0.tsubst_ofRen,
          C.tsubst_ofRen, dTerm.tsubst_ofRen, e.tsubst_ofRen]
    | .cId a a0 a1 => by simp only [Tm.tsubst, Tm.tren, a.tsubst_ofRen, a0.tsubst_ofRen, a1.tsubst_ofRen]
    | .quotIn a => by simp only [Tm.tsubst, Tm.tren, a.tsubst_ofRen]
    | .quotEq a0 a1 rel _ => by
        simp only [Tm.tsubst, Tm.tren, a0.tsubst_ofRen, a1.tsubst_ofRen, rel.tsubst_ofRen]
    | .quotTrunc x y p q _ _ => by
        simp only [Tm.tsubst, Tm.tren, x.tsubst_ofRen, y.tsubst_ofRen, p.tsubst_ofRen, q.tsubst_ofRen]
    | .quotRec C f eq tr x => by
        simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift,
          C.tsubst_ofRen, f.tsubst_ofRen, eq.tsubst_ofRen, tr.tsubst_ofRen, x.tsubst_ofRen]
    | .cQuot a r => by
        simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift2, a.tsubst_ofRen, r.tsubst_ofRen]
    | .inlP a => by simp only [Tm.tsubst, Tm.tren, a.tsubst_ofRen]
    | .inrP b => by simp only [Tm.tsubst, Tm.tren, b.tsubst_ofRen]
    | .glueP f g c _ => by
        simp only [Tm.tsubst, Tm.tren, f.tsubst_ofRen, g.tsubst_ofRen, c.tsubst_ofRen]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.tsubst, Tm.tren, ← TSub.ofRen_lift, TSub.ofRen_dshift,
          M.tsubst_ofRen, fl.tsubst_ofRen, fr.tsubst_ofRen, fg.tsubst_ofRen, x.tsubst_ofRen]
    | .cPushout a b c f g => by
        simp only [Tm.tsubst, Tm.tren, a.tsubst_ofRen, b.tsubst_ofRen, c.tsubst_ofRen,
          f.tsubst_ofRen, g.tsubst_ofRen]
end

namespace TSub

theorem lift_comp_ren {d p m n : Nat} (γ : TSub d p m) (ρ : TRen m n) :
    (fun x => lift γ (TRen.lift ρ x)) = lift (fun x => γ (ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem lift2_comp_ren {d p m n : Nat} (γ : TSub d p m) (ρ : TRen m n) :
    (fun x => lift2 γ (TRen.lift2 ρ x)) = lift2 (fun x => γ (ρ x)) := by
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun _ => rfl) y

theorem lift3_comp_ren {d p m n : Nat} (γ : TSub d p m) (ρ : TRen m n) :
    (fun x => lift3 γ (TRen.lift3 ρ x)) = lift3 (fun x => γ (ρ x)) := by
  simp only [lift3, TRen.lift3, lift_comp_ren, lift2_comp_ren]

theorem dshift_comp_ren {d p m n : Nat} (γ : TSub d p m) (ρ : TRen m n) :
    (fun x => dshift γ (ρ x)) = dshift (fun x => γ (ρ x)) := rfl

theorem ren_comp_lift {d p m n : Nat} (ρ : TRen p m) (γ : TSub d m n) :
    (fun x => (lift γ x).tren (TRen.lift ρ)) = lift (fun x => (γ x).tren ρ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [lift, Fin.cases_succ, Tm.tren_comp, TRen.shift_lift]

theorem ren_comp_lift2 {d p m n : Nat} (ρ : TRen p m) (γ : TSub d m n) :
    (fun x => (lift2 γ x).tren (TRen.lift2 ρ)) = lift2 (fun x => (γ x).tren ρ) := by
  simp only [lift2, TRen.lift2, ren_comp_lift]

theorem ren_comp_lift3 {d p m n : Nat} (ρ : TRen p m) (γ : TSub d m n) :
    (fun x => (lift3 γ x).tren (TRen.lift3 ρ)) = lift3 (fun x => (γ x).tren ρ) := by
  simp only [lift3, TRen.lift3, ren_comp_lift2, ren_comp_lift]

theorem ren_comp_dshift {d p m n : Nat} (ρ : TRen p m) (γ : TSub d m n) :
    (fun x => (dshift γ x).tren ρ) = dshift (fun x => (γ x).tren ρ) := by
  funext x
  simp only [dshift, dsubst, Tm.dsubst_tren_comm]

end TSub

mutual
  theorem Ty.tsubst_tren {d p m n : Nat} (γ : TSub d p m) (ρ : TRen m n) :
      (A : Ty d n) → (A.tren ρ).tsubst γ = A.tsubst (fun x => γ (ρ x))
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.tren, Ty.tsubst, A.tsubst_tren, B.tsubst_tren]
    | .pi A B => by simp only [Ty.tren, Ty.tsubst, A.tsubst_tren, B.tsubst_tren, TSub.lift_comp_ren]
    | .sigma A B => by simp only [Ty.tren, Ty.tsubst, A.tsubst_tren, B.tsubst_tren, TSub.lift_comp_ren]
    | .pathP A a0 a1 => by
        simp only [Ty.tren, Ty.tsubst, A.tsubst_tren, TSub.dshift_comp_ren, a0.tsubst_tren, a1.tsubst_tren]
    | .u _ => rfl
    | .el a => by simp only [Ty.tren, Ty.tsubst, a.tsubst_tren]
    | .glue _ T e B => by
        simp only [Ty.tren, Ty.tsubst, T.tsubst_tren, e.tsubst_tren, B.tsubst_tren]
    | .list A => by simp only [Ty.tren, Ty.tsubst, A.tsubst_tren]
    | .s1 => rfl
    | .susp A => by simp only [Ty.tren, Ty.tsubst, A.tsubst_tren]
    | .trunc A => by simp only [Ty.tren, Ty.tsubst, A.tsubst_tren]
    | .id A a0 a1 => by simp only [Ty.tren, Ty.tsubst, A.tsubst_tren, a0.tsubst_tren, a1.tsubst_tren]
    | .quot A R => by simp only [Ty.tren, Ty.tsubst, A.tsubst_tren, R.tsubst_tren, TSub.lift2_comp_ren]
    | .pushout A B C f g => by
        simp only [Ty.tren, Ty.tsubst, A.tsubst_tren, B.tsubst_tren, C.tsubst_tren,
          f.tsubst_tren, g.tsubst_tren]

  theorem Tm.tsubst_tren {d p m n : Nat} (γ : TSub d p m) (ρ : TRen m n) :
      (t : Tm d n) → (t.tren ρ).tsubst γ = t.tsubst (fun x => γ (ρ x))
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by
        simp only [Tm.tren, Tm.tsubst, C.tsubst_tren, TSub.lift_comp_ren, t.tsubst_tren]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.tren, Tm.tsubst, C.tsubst_tren, TSub.lift_comp_ren,
          t.tsubst_tren, u0.tsubst_tren, u1.tsubst_tren]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.tren, Tm.tsubst, t.tsubst_tren]
    | .natRec C z s t => by
        simp only [Tm.tren, Tm.tsubst, C.tsubst_tren, TSub.lift_comp_ren, TSub.lift2_comp_ren,
          z.tsubst_tren, s.tsubst_tren, t.tsubst_tren]
    | .inl t => by simp only [Tm.tren, Tm.tsubst, t.tsubst_tren]
    | .inr t => by simp only [Tm.tren, Tm.tsubst, t.tsubst_tren]
    | .sumRec C u v t => by
        simp only [Tm.tren, Tm.tsubst, C.tsubst_tren, u.tsubst_tren, v.tsubst_tren,
          TSub.lift_comp_ren, t.tsubst_tren]
    | .lam A t => by simp only [Tm.tren, Tm.tsubst, A.tsubst_tren, t.tsubst_tren, TSub.lift_comp_ren]
    | .app f u => by simp only [Tm.tren, Tm.tsubst, f.tsubst_tren, u.tsubst_tren]
    | .pair t u => by simp only [Tm.tren, Tm.tsubst, t.tsubst_tren, u.tsubst_tren]
    | .fst t => by simp only [Tm.tren, Tm.tsubst, t.tsubst_tren]
    | .snd t => by simp only [Tm.tren, Tm.tsubst, t.tsubst_tren]
    | .plam t => by simp only [Tm.tren, Tm.tsubst, t.tsubst_tren, TSub.dshift_comp_ren]
    | .papp p _ => by simp only [Tm.tren, Tm.tsubst, p.tsubst_tren]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tren, Tm.tsubst, t.tsubst_tren, u.tsubst_tren]
    | .com A _ _ _ t b => by
        simp only [Tm.tren, Tm.tsubst, A.tsubst_tren, t.tsubst_tren, b.tsubst_tren, TSub.dshift_comp_ren]
    | .fhcom A _ _ _ t b => by
        simp only [Tm.tren, Tm.tsubst, A.tsubst_tren, t.tsubst_tren, b.tsubst_tren, TSub.dshift_comp_ren]
    | .ann t A => by simp only [Tm.tren, Tm.tsubst, t.tsubst_tren, A.tsubst_tren]
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.tren, Tm.tsubst, a.tsubst_tren, b.tsubst_tren]
    | .cPi a b => by simp only [Tm.tren, Tm.tsubst, a.tsubst_tren, b.tsubst_tren, TSub.lift_comp_ren]
    | .cSigma a b => by simp only [Tm.tren, Tm.tsubst, a.tsubst_tren, b.tsubst_tren, TSub.lift_comp_ren]
    | .cPathP a a0 a1 => by
        simp only [Tm.tren, Tm.tsubst, a.tsubst_tren, TSub.dshift_comp_ren, a0.tsubst_tren, a1.tsubst_tren]
    | .cGlue _ t e b => by
        simp only [Tm.tren, Tm.tsubst, t.tsubst_tren, e.tsubst_tren, b.tsubst_tren]
    | .lift a => by simp only [Tm.tren, Tm.tsubst, a.tsubst_tren]
    | .glueTm _ T e B t a => by
        simp only [Tm.tren, Tm.tsubst, T.tsubst_tren, e.tsubst_tren, B.tsubst_tren,
          t.tsubst_tren, a.tsubst_tren]
    | .unglue _ e B g => by
        simp only [Tm.tren, Tm.tsubst, e.tsubst_tren, B.tsubst_tren, g.tsubst_tren]
    | .nil => rfl
    | .cons h t => by simp only [Tm.tren, Tm.tsubst, h.tsubst_tren, t.tsubst_tren]
    | .listRec C z c xs => by
        simp only [Tm.tren, Tm.tsubst, C.tsubst_tren, TSub.lift_comp_ren, TSub.lift3_comp_ren,
          z.tsubst_tren, c.tsubst_tren, xs.tsubst_tren]
    | .cList a => by simp only [Tm.tren, Tm.tsubst, a.tsubst_tren]
    | .base | .loop _ | .cS1 _ => rfl
    | .s1Rec C b l x => by simp only [Tm.tren, Tm.tsubst, C.tsubst_tren, b.tsubst_tren, l.tsubst_tren, x.tsubst_tren, TSub.lift_comp_ren, TSub.dshift_comp_ren]
    | .north | .south => rfl
    | .merid a _ => by simp only [Tm.tren, Tm.tsubst, a.tsubst_tren]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.tren, Tm.tsubst, C.tsubst_tren, nTerm.tsubst_tren, sTerm.tsubst_tren,
          m.tsubst_tren, x.tsubst_tren, TSub.lift_comp_ren, TSub.dshift_comp_ren]
    | .coeHit A _ _ b => by
        simp only [Tm.tren, Tm.tsubst, A.tsubst_tren, b.tsubst_tren, TSub.dshift_comp_ren]
    | .cSusp a => by simp only [Tm.tren, Tm.tsubst, a.tsubst_tren]
    | .inTrunc a => by simp only [Tm.tren, Tm.tsubst, a.tsubst_tren]
    | .squash x y _ => by simp only [Tm.tren, Tm.tsubst, x.tsubst_tren, y.tsubst_tren]
    | .truncRec C f sq x => by
        simp only [Tm.tren, Tm.tsubst, C.tsubst_tren, f.tsubst_tren, sq.tsubst_tren,
          x.tsubst_tren, TSub.lift_comp_ren]
    | .cTrunc a => by simp only [Tm.tren, Tm.tsubst, a.tsubst_tren]
    | .idIn _ p => by simp only [Tm.tren, Tm.tsubst, p.tsubst_tren]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.tren, Tm.tsubst, A.tsubst_tren, a0.tsubst_tren, C.tsubst_tren,
          dTerm.tsubst_tren, e.tsubst_tren, TSub.lift2_comp_ren]
    | .cId a a0 a1 => by simp only [Tm.tren, Tm.tsubst, a.tsubst_tren, a0.tsubst_tren, a1.tsubst_tren]
    | .quotIn a => by simp only [Tm.tren, Tm.tsubst, a.tsubst_tren]
    | .quotEq a0 a1 rel _ => by
        simp only [Tm.tren, Tm.tsubst, a0.tsubst_tren, a1.tsubst_tren, rel.tsubst_tren]
    | .quotTrunc x y p q _ _ => by
        simp only [Tm.tren, Tm.tsubst, x.tsubst_tren, y.tsubst_tren, p.tsubst_tren, q.tsubst_tren]
    | .quotRec C f eq tr x => by
        simp only [Tm.tren, Tm.tsubst, C.tsubst_tren, f.tsubst_tren, eq.tsubst_tren,
          tr.tsubst_tren, x.tsubst_tren, TSub.lift_comp_ren]
    | .cQuot a r => by
        simp only [Tm.tren, Tm.tsubst, a.tsubst_tren, r.tsubst_tren, TSub.lift2_comp_ren]
    | .inlP a => by simp only [Tm.tren, Tm.tsubst, a.tsubst_tren]
    | .inrP b => by simp only [Tm.tren, Tm.tsubst, b.tsubst_tren]
    | .glueP f g c _ => by
        simp only [Tm.tren, Tm.tsubst, f.tsubst_tren, g.tsubst_tren, c.tsubst_tren]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.tren, Tm.tsubst, M.tsubst_tren, fl.tsubst_tren, fr.tsubst_tren,
          fg.tsubst_tren, x.tsubst_tren, TSub.lift_comp_ren, TSub.dshift_comp_ren]
    | .cPushout a b c f g => by
        simp only [Tm.tren, Tm.tsubst, a.tsubst_tren, b.tsubst_tren, c.tsubst_tren,
          f.tsubst_tren, g.tsubst_tren]
end

mutual
  theorem Ty.tren_tsubst {d p m n : Nat} (ρ : TRen p m) (γ : TSub d m n) :
      (A : Ty d n) → (A.tsubst γ).tren ρ = A.tsubst (fun x => (γ x).tren ρ)
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.tsubst, Ty.tren, A.tren_tsubst, B.tren_tsubst]
    | .pi A B => by simp only [Ty.tsubst, Ty.tren, A.tren_tsubst, B.tren_tsubst, TSub.ren_comp_lift]
    | .sigma A B => by simp only [Ty.tsubst, Ty.tren, A.tren_tsubst, B.tren_tsubst, TSub.ren_comp_lift]
    | .pathP A a0 a1 => by
        simp only [Ty.tsubst, Ty.tren, A.tren_tsubst, TSub.ren_comp_dshift, a0.tren_tsubst, a1.tren_tsubst]
    | .u _ => rfl
    | .el a => by simp only [Ty.tsubst, Ty.tren, a.tren_tsubst]
    | .glue _ T e B => by
        simp only [Ty.tsubst, Ty.tren, T.tren_tsubst, e.tren_tsubst, B.tren_tsubst]
    | .list A => by simp only [Ty.tsubst, Ty.tren, A.tren_tsubst]
    | .s1 => rfl
    | .susp A => by simp only [Ty.tsubst, Ty.tren, A.tren_tsubst]
    | .trunc A => by simp only [Ty.tsubst, Ty.tren, A.tren_tsubst]
    | .id A a0 a1 => by simp only [Ty.tsubst, Ty.tren, A.tren_tsubst, a0.tren_tsubst, a1.tren_tsubst]
    | .quot A R => by simp only [Ty.tsubst, Ty.tren, A.tren_tsubst, R.tren_tsubst, TSub.ren_comp_lift2]
    | .pushout A B C f g => by
        simp only [Ty.tsubst, Ty.tren, A.tren_tsubst, B.tren_tsubst, C.tren_tsubst,
          f.tren_tsubst, g.tren_tsubst]

  theorem Tm.tren_tsubst {d p m n : Nat} (ρ : TRen p m) (γ : TSub d m n) :
      (t : Tm d n) → (t.tsubst γ).tren ρ = t.tsubst (fun x => (γ x).tren ρ)
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by
        simp only [Tm.tsubst, Tm.tren, C.tren_tsubst, TSub.ren_comp_lift, t.tren_tsubst]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.tsubst, Tm.tren, C.tren_tsubst, TSub.ren_comp_lift,
          t.tren_tsubst, u0.tren_tsubst, u1.tren_tsubst]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.tsubst, Tm.tren, t.tren_tsubst]
    | .natRec C z s t => by
        simp only [Tm.tsubst, Tm.tren, C.tren_tsubst, TSub.ren_comp_lift, TSub.ren_comp_lift2,
          z.tren_tsubst, s.tren_tsubst, t.tren_tsubst]
    | .inl t => by simp only [Tm.tsubst, Tm.tren, t.tren_tsubst]
    | .inr t => by simp only [Tm.tsubst, Tm.tren, t.tren_tsubst]
    | .sumRec C u v t => by
        simp only [Tm.tsubst, Tm.tren, C.tren_tsubst, u.tren_tsubst, v.tren_tsubst,
          TSub.ren_comp_lift, t.tren_tsubst]
    | .lam A t => by simp only [Tm.tsubst, Tm.tren, A.tren_tsubst, t.tren_tsubst, TSub.ren_comp_lift]
    | .app f u => by simp only [Tm.tsubst, Tm.tren, f.tren_tsubst, u.tren_tsubst]
    | .pair t u => by simp only [Tm.tsubst, Tm.tren, t.tren_tsubst, u.tren_tsubst]
    | .fst t => by simp only [Tm.tsubst, Tm.tren, t.tren_tsubst]
    | .snd t => by simp only [Tm.tsubst, Tm.tren, t.tren_tsubst]
    | .plam t => by simp only [Tm.tsubst, Tm.tren, t.tren_tsubst, TSub.ren_comp_dshift]
    | .papp p _ => by simp only [Tm.tsubst, Tm.tren, p.tren_tsubst]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tsubst, Tm.tren, t.tren_tsubst, u.tren_tsubst]
    | .com A _ _ _ t b => by
        simp only [Tm.tsubst, Tm.tren, A.tren_tsubst, t.tren_tsubst, b.tren_tsubst, TSub.ren_comp_dshift]
    | .fhcom A _ _ _ t b => by
        simp only [Tm.tsubst, Tm.tren, A.tren_tsubst, t.tren_tsubst, b.tren_tsubst, TSub.ren_comp_dshift]
    | .ann t A => by simp only [Tm.tsubst, Tm.tren, t.tren_tsubst, A.tren_tsubst]
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.tsubst, Tm.tren, a.tren_tsubst, b.tren_tsubst]
    | .cPi a b => by simp only [Tm.tsubst, Tm.tren, a.tren_tsubst, b.tren_tsubst, TSub.ren_comp_lift]
    | .cSigma a b => by simp only [Tm.tsubst, Tm.tren, a.tren_tsubst, b.tren_tsubst, TSub.ren_comp_lift]
    | .cPathP a a0 a1 => by
        simp only [Tm.tsubst, Tm.tren, a.tren_tsubst, TSub.ren_comp_dshift, a0.tren_tsubst, a1.tren_tsubst]
    | .cGlue _ t e b => by
        simp only [Tm.tsubst, Tm.tren, t.tren_tsubst, e.tren_tsubst, b.tren_tsubst]
    | .lift a => by simp only [Tm.tsubst, Tm.tren, a.tren_tsubst]
    | .glueTm _ T e B t a => by
        simp only [Tm.tsubst, Tm.tren, T.tren_tsubst, e.tren_tsubst, B.tren_tsubst,
          t.tren_tsubst, a.tren_tsubst]
    | .unglue _ e B g => by
        simp only [Tm.tsubst, Tm.tren, e.tren_tsubst, B.tren_tsubst, g.tren_tsubst]
    | .nil => rfl
    | .cons h t => by simp only [Tm.tsubst, Tm.tren, h.tren_tsubst, t.tren_tsubst]
    | .listRec C z c xs => by
        simp only [Tm.tsubst, Tm.tren, C.tren_tsubst, TSub.ren_comp_lift, TSub.ren_comp_lift3,
          z.tren_tsubst, c.tren_tsubst, xs.tren_tsubst]
    | .cList a => by simp only [Tm.tsubst, Tm.tren, a.tren_tsubst]
    | .base | .loop _ | .cS1 _ => rfl
    | .s1Rec C b l x => by simp only [Tm.tsubst, Tm.tren, C.tren_tsubst, b.tren_tsubst, l.tren_tsubst, x.tren_tsubst, TSub.ren_comp_lift, TSub.ren_comp_dshift]
    | .north | .south => rfl
    | .merid a _ => by simp only [Tm.tsubst, Tm.tren, a.tren_tsubst]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.tsubst, Tm.tren, C.tren_tsubst, nTerm.tren_tsubst, sTerm.tren_tsubst,
          m.tren_tsubst, x.tren_tsubst, TSub.ren_comp_lift, TSub.ren_comp_dshift]
    | .coeHit A _ _ b => by
        simp only [Tm.tsubst, Tm.tren, A.tren_tsubst, b.tren_tsubst, TSub.ren_comp_dshift]
    | .cSusp a => by simp only [Tm.tsubst, Tm.tren, a.tren_tsubst]
    | .inTrunc a => by simp only [Tm.tsubst, Tm.tren, a.tren_tsubst]
    | .squash x y _ => by simp only [Tm.tsubst, Tm.tren, x.tren_tsubst, y.tren_tsubst]
    | .truncRec C f sq x => by
        simp only [Tm.tsubst, Tm.tren, C.tren_tsubst, f.tren_tsubst, sq.tren_tsubst,
          x.tren_tsubst, TSub.ren_comp_lift]
    | .cTrunc a => by simp only [Tm.tsubst, Tm.tren, a.tren_tsubst]
    | .idIn _ p => by simp only [Tm.tsubst, Tm.tren, p.tren_tsubst]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.tsubst, Tm.tren, A.tren_tsubst, a0.tren_tsubst, C.tren_tsubst,
          dTerm.tren_tsubst, e.tren_tsubst, TSub.ren_comp_lift2]
    | .cId a a0 a1 => by simp only [Tm.tsubst, Tm.tren, a.tren_tsubst, a0.tren_tsubst, a1.tren_tsubst]
    | .quotIn a => by simp only [Tm.tsubst, Tm.tren, a.tren_tsubst]
    | .quotEq a0 a1 rel _ => by
        simp only [Tm.tsubst, Tm.tren, a0.tren_tsubst, a1.tren_tsubst, rel.tren_tsubst]
    | .quotTrunc x y p q _ _ => by
        simp only [Tm.tsubst, Tm.tren, x.tren_tsubst, y.tren_tsubst, p.tren_tsubst, q.tren_tsubst]
    | .quotRec C f eq tr x => by
        simp only [Tm.tsubst, Tm.tren, C.tren_tsubst, f.tren_tsubst, eq.tren_tsubst,
          tr.tren_tsubst, x.tren_tsubst, TSub.ren_comp_lift]
    | .cQuot a r => by
        simp only [Tm.tsubst, Tm.tren, a.tren_tsubst, r.tren_tsubst, TSub.ren_comp_lift2]
    | .inlP a => by simp only [Tm.tsubst, Tm.tren, a.tren_tsubst]
    | .inrP b => by simp only [Tm.tsubst, Tm.tren, b.tren_tsubst]
    | .glueP f g c _ => by
        simp only [Tm.tsubst, Tm.tren, f.tren_tsubst, g.tren_tsubst, c.tren_tsubst]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.tsubst, Tm.tren, M.tren_tsubst, fl.tren_tsubst, fr.tren_tsubst,
          fg.tren_tsubst, x.tren_tsubst, TSub.ren_comp_lift, TSub.ren_comp_dshift]
    | .cPushout a b c f g => by
        simp only [Tm.tsubst, Tm.tren, a.tren_tsubst, b.tren_tsubst, c.tren_tsubst,
          f.tren_tsubst, g.tren_tsubst]
end

namespace TSub

theorem lift_comp {d p m n : Nat} (δ : TSub d p m) (γ : TSub d m n) :
    comp (lift δ) (lift γ) = lift (comp δ γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [comp, lift, Fin.cases_succ, Tm.tsubst_tren, Tm.tren_tsubst]
  rfl

theorem lift2_comp {d p m n : Nat} (δ : TSub d p m) (γ : TSub d m n) :
    comp (lift2 δ) (lift2 γ) = lift2 (comp δ γ) := by
  simp only [lift2, lift_comp]

theorem lift3_comp {d p m n : Nat} (δ : TSub d p m) (γ : TSub d m n) :
    comp (lift3 δ) (lift3 γ) = lift3 (comp δ γ) := by
  simp only [lift3, lift2_comp, lift_comp]

theorem dshift_comp {d p m n : Nat} (δ : TSub d p m) (γ : TSub d m n) :
    comp (dshift δ) (dshift γ) = dshift (comp δ γ) := by
  funext x
  simp only [comp, dshift, dsubst, Tm.tsubst_dsubst_comm]

theorem single_lift {d m n : Nat} (γ : TSub d m n) (u : Tm d n) :
    comp (single (u.tsubst γ)) (lift γ) = comp γ (single u) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [comp, lift, Fin.cases_succ, Tm.tsubst_tren]
  have h : (fun y : Fin m => single (u.tsubst γ) (TRen.shift y)) = TSub.id := by
    funext y; rfl
  rw [h, Tm.tsubst_id]; rfl

theorem pair2_lift2 {d m n : Nat} (γ : TSub d m n) (u1 u0 : Tm d n) :
    comp (pair2 (u1.tsubst γ) (u0.tsubst γ)) (lift2 γ) = comp γ (pair2 u1 u0) := by
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases ?_ (fun j => ?_) y
  · simp only [comp, pair2, lift2, lift, Fin.cases_succ, Fin.cases_zero, Tm.tsubst_tren]
    rfl
  · simp only [comp, lift2, lift, Fin.cases_succ, Tm.tren_comp, Tm.tsubst_tren]
    have h : (fun z : Fin m => pair2 (u1.tsubst γ) (u0.tsubst γ) (TRen.comp TRen.shift TRen.shift z)) = TSub.id := by
      funext z; rfl
    rw [h, Tm.tsubst_id]; rfl

theorem single_dsubst {k d n : Nat} (σ : DSub k d) (u : Tm d n) :
    dsubst σ (single u) = single (u.dsubst σ) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem pair2_dsubst {k d n : Nat} (σ : DSub k d) (u1 u0 : Tm d n) :
    dsubst σ (pair2 u1 u0) = pair2 (u1.dsubst σ) (u0.dsubst σ) := by
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun _ => rfl) y

theorem comp_closed {d m n : Nat} (γ : TSub d m n) :
    comp γ closed = closed := by
  funext x; exact Fin.elim0 x

theorem natStep_dsubst {k d n : Nat} (σ : DSub k d) :
    dsubst σ (natStep (d := d) (n := n)) = natStep := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem natStep_lift {d m n : Nat} (γ : TSub d m n) :
    comp (lift2 γ) natStep = comp natStep (lift γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [comp, lift2, lift, Fin.cases_succ]
  change ((γ j).tren TRen.shift).tren TRen.shift = ((γ j).tren TRen.shift).tsubst natStep
  rw [Tm.tren_comp, Tm.tsubst_tren]
  have h : (fun z : Fin m => natStep (d := d) (n := m) (TRen.shift z)) = ofRen (TRen.comp TRen.shift TRen.shift) := by
    funext z; rfl
  rw [h, Tm.tsubst_ofRen]

theorem natStep_ren {d m n : Nat} (ρ : TRen m n) :
    (fun x => (natStep (d := d) (n := n) x).tren (TRen.lift2 ρ)) =
    (fun x => natStep (d := d) (n := m) (TRen.lift ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem pair2_natStep {d n : Nat} (u1 u0 : Tm d n) :
    comp (pair2 u1 u0) natStep = single (.succ u1) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem pair3_lift3 {d m n : Nat} (γ : TSub d m n) (u2 u1 u0 : Tm d n) :
    comp (pair3 (u2.tsubst γ) (u1.tsubst γ) (u0.tsubst γ)) (lift3 γ) = comp γ (pair3 u2 u1 u0) := by
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases ?_ (fun z => ?_) y
  · simp only [comp, pair3, lift3, lift2, lift, Fin.cases_succ, Fin.cases_zero, Tm.tsubst_tren]; rfl
  · refine Fin.cases ?_ (fun j => ?_) z
    · simp only [comp, pair3, lift3, lift2, lift, Fin.cases_succ, Fin.cases_zero, Tm.tren_comp, Tm.tsubst_tren]; rfl
    · simp only [comp, lift3, lift2, lift, Fin.cases_succ, Tm.tren_comp, Tm.tsubst_tren]
      have h : (fun w : Fin m =>
          pair3 (u2.tsubst γ) (u1.tsubst γ) (u0.tsubst γ)
            (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift) w)) = TSub.id := by
        funext w; rfl
      rw [h, Tm.tsubst_id]; rfl

theorem pair3_dsubst {k d n : Nat} (σ : DSub k d) (u2 u1 u0 : Tm d n) :
    dsubst σ (pair3 u2 u1 u0) = pair3 (u2.dsubst σ) (u1.dsubst σ) (u0.dsubst σ) := by
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun z => ?_) y
  refine Fin.cases rfl (fun _ => rfl) z

theorem listStep_dsubst {k d n : Nat} (σ : DSub k d) :
    dsubst σ (listStep (d := d) (n := n)) = listStep := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem listStep_lift {d m n : Nat} (γ : TSub d m n) :
    comp (lift3 γ) listStep = comp listStep (lift γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [comp, lift3, lift2, lift, Fin.cases_succ]
  change (((γ j).tren TRen.shift).tren TRen.shift).tren TRen.shift = ((γ j).tren TRen.shift).tsubst listStep
  rw [Tm.tren_comp, Tm.tren_comp, Tm.tsubst_tren]
  have h : (fun z : Fin m => listStep (d := d) (n := m) (TRen.shift z)) =
      ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) := by
    funext z; rfl
  rw [h, Tm.tsubst_ofRen]

theorem listStep_ren {d m n : Nat} (ρ : TRen m n) :
    (fun x => (listStep (d := d) (n := n) x).tren (TRen.lift3 ρ)) =
    (fun x => listStep (d := d) (n := m) (TRen.lift ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem pair3_listStep {d n : Nat} (u2 u1 u0 : Tm d n) :
    comp (pair3 u2 u1 u0) listStep = single (.cons u2 u1) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem lift2_comp_listMotive {d m n : Nat} (γ : TSub d m n) :
    (fun x => lift2 γ (TRen.listMotive x)) = (fun x => (lift γ x).tren TRen.listMotive) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [lift2, lift, TRen.listMotive, Fin.cases_succ, Tm.tren_comp]
  rfl

theorem pair2_comp_listMotive {d n : Nat} (h t : Tm d n) :
    (fun x => pair2 h t (TRen.listMotive x)) = single t := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem inlSub_dsubst {k d n : Nat} (σ : DSub k d) :
    dsubst σ (inlSub (d := d) (n := n)) = inlSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem inlSub_lift {d m n : Nat} (γ : TSub d m n) :
    comp (lift γ) inlSub = comp inlSub (lift γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  change (γ j).tren TRen.shift = ((γ j).tren TRen.shift).tsubst inlSub
  rw [Tm.tsubst_tren]
  have h : (fun z : Fin m => inlSub (d := d) (n := m) (TRen.shift z)) = ofRen TRen.shift := by
    funext z; rfl
  rw [h, Tm.tsubst_ofRen]

theorem inlSub_ren {d m n : Nat} (ρ : TRen m n) :
    (fun x => (inlSub (d := d) (n := n) x).tren (TRen.lift ρ)) =
    (fun x => inlSub (d := d) (n := m) (TRen.lift ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem single_inlSub {d n : Nat} (a : Tm d n) :
    comp (single a) inlSub = single (.inl a) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem inrSub_dsubst {k d n : Nat} (σ : DSub k d) :
    dsubst σ (inrSub (d := d) (n := n)) = inrSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem inrSub_lift {d m n : Nat} (γ : TSub d m n) :
    comp (lift γ) inrSub = comp inrSub (lift γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  change (γ j).tren TRen.shift = ((γ j).tren TRen.shift).tsubst inrSub
  rw [Tm.tsubst_tren]
  have h : (fun z : Fin m => inrSub (d := d) (n := m) (TRen.shift z)) = ofRen TRen.shift := by
    funext z; rfl
  rw [h, Tm.tsubst_ofRen]

theorem inrSub_ren {d m n : Nat} (ρ : TRen m n) :
    (fun x => (inrSub (d := d) (n := n) x).tren (TRen.lift ρ)) =
    (fun x => inrSub (d := d) (n := m) (TRen.lift ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem single_inrSub {d n : Nat} (b : Tm d n) :
    comp (single b) inrSub = single (.inr b) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

end TSub

/- Required substitution law 2 (`rule-sheet.md` §1.2):
   `A[γ][δ] = A[δ ∘ γ]` and `t[γ][δ] = t[δ ∘ γ]`. -/
mutual
  theorem Ty.tsubst_comp {d p m n : Nat} (δ : TSub d p m) (γ : TSub d m n) :
      (A : Ty d n) → (A.tsubst γ).tsubst δ = A.tsubst (TSub.comp δ γ)
    | .empty => rfl
    | .unit => rfl
    | .bool => rfl
    | .nat => rfl
    | .sum A B => by simp only [Ty.tsubst, A.tsubst_comp, B.tsubst_comp]
    | .pi A B => by simp only [Ty.tsubst, A.tsubst_comp, B.tsubst_comp, TSub.lift_comp]
    | .sigma A B => by simp only [Ty.tsubst, A.tsubst_comp, B.tsubst_comp, TSub.lift_comp]
    | .pathP A a0 a1 => by
        simp only [Ty.tsubst, A.tsubst_comp, TSub.dshift_comp, a0.tsubst_comp, a1.tsubst_comp]
    | .u _ => rfl
    | .el a => by simp only [Ty.tsubst, a.tsubst_comp]
    | .glue _ T e B => by
        simp only [Ty.tsubst, T.tsubst_comp, e.tsubst_comp, B.tsubst_comp]
    | .list A => by simp only [Ty.tsubst, A.tsubst_comp]
    | .s1 => rfl
    | .susp A => by simp only [Ty.tsubst, A.tsubst_comp]
    | .trunc A => by simp only [Ty.tsubst, A.tsubst_comp]
    | .id A a0 a1 => by simp only [Ty.tsubst, A.tsubst_comp, a0.tsubst_comp, a1.tsubst_comp]
    | .quot A R => by simp only [Ty.tsubst, A.tsubst_comp, R.tsubst_comp, TSub.lift2_comp]
    | .pushout A B C f g => by
        simp only [Ty.tsubst, A.tsubst_comp, B.tsubst_comp, C.tsubst_comp, f.tsubst_comp, g.tsubst_comp]

  theorem Tm.tsubst_comp {d p m n : Nat} (δ : TSub d p m) (γ : TSub d m n) :
      (t : Tm d n) → (t.tsubst γ).tsubst δ = t.tsubst (TSub.comp δ γ)
    | .var _ => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by simp only [Tm.tsubst, C.tsubst_comp, TSub.lift_comp, t.tsubst_comp]
    | .tt => rfl
    | .true => rfl
    | .false => rfl
    | .boolRec C t u0 u1 => by
        simp only [Tm.tsubst, C.tsubst_comp, TSub.lift_comp, t.tsubst_comp, u0.tsubst_comp, u1.tsubst_comp]
    | .zero => rfl
    | .natLit _ => rfl
    | .succ t => by simp only [Tm.tsubst, t.tsubst_comp]
    | .natRec C z s t => by
        simp only [Tm.tsubst, C.tsubst_comp, TSub.lift_comp, TSub.lift2_comp,
          z.tsubst_comp, s.tsubst_comp, t.tsubst_comp]
    | .inl t => by simp only [Tm.tsubst, t.tsubst_comp]
    | .inr t => by simp only [Tm.tsubst, t.tsubst_comp]
    | .sumRec C u v t => by
        simp only [Tm.tsubst, C.tsubst_comp, u.tsubst_comp, v.tsubst_comp, TSub.lift_comp, t.tsubst_comp]
    | .lam A t => by simp only [Tm.tsubst, A.tsubst_comp, t.tsubst_comp, TSub.lift_comp]
    | .app f u => by simp only [Tm.tsubst, f.tsubst_comp, u.tsubst_comp]
    | .pair t u => by simp only [Tm.tsubst, t.tsubst_comp, u.tsubst_comp]
    | .fst t => by simp only [Tm.tsubst, t.tsubst_comp]
    | .snd t => by simp only [Tm.tsubst, t.tsubst_comp]
    | .plam t => by simp only [Tm.tsubst, t.tsubst_comp, TSub.dshift_comp]
    | .papp p _ => by simp only [Tm.tsubst, p.tsubst_comp]
    | .abort => rfl
    | .split _ t _ u => by simp only [Tm.tsubst, t.tsubst_comp, u.tsubst_comp]
    | .com A _ _ _ t b => by
        simp only [Tm.tsubst, A.tsubst_comp, t.tsubst_comp, b.tsubst_comp, TSub.dshift_comp]
    | .fhcom A _ _ _ t b => by
        simp only [Tm.tsubst, A.tsubst_comp, t.tsubst_comp, b.tsubst_comp, TSub.dshift_comp]
    | .ann t A => by simp only [Tm.tsubst, t.tsubst_comp, A.tsubst_comp]
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ => rfl
    | .cSum a b => by simp only [Tm.tsubst, a.tsubst_comp, b.tsubst_comp]
    | .cPi a b => by simp only [Tm.tsubst, a.tsubst_comp, b.tsubst_comp, TSub.lift_comp]
    | .cSigma a b => by simp only [Tm.tsubst, a.tsubst_comp, b.tsubst_comp, TSub.lift_comp]
    | .cPathP a a0 a1 => by
        simp only [Tm.tsubst, a.tsubst_comp, TSub.dshift_comp, a0.tsubst_comp, a1.tsubst_comp]
    | .cGlue _ t e b => by
        simp only [Tm.tsubst, t.tsubst_comp, e.tsubst_comp, b.tsubst_comp]
    | .lift a => by simp only [Tm.tsubst, a.tsubst_comp]
    | .glueTm _ T e B t a => by
        simp only [Tm.tsubst, T.tsubst_comp, e.tsubst_comp, B.tsubst_comp,
          t.tsubst_comp, a.tsubst_comp]
    | .unglue _ e B g => by
        simp only [Tm.tsubst, e.tsubst_comp, B.tsubst_comp, g.tsubst_comp]
    | .nil => rfl
    | .cons h t => by simp only [Tm.tsubst, h.tsubst_comp, t.tsubst_comp]
    | .listRec C z c xs => by
        simp only [Tm.tsubst, C.tsubst_comp, TSub.lift_comp, TSub.lift3_comp,
          z.tsubst_comp, c.tsubst_comp, xs.tsubst_comp]
    | .cList a => by simp only [Tm.tsubst, a.tsubst_comp]
    | .base | .loop _ | .cS1 _ => rfl
    | .s1Rec C b l x => by simp only [Tm.tsubst, TSub.lift_comp, TSub.dshift_comp, C.tsubst_comp, b.tsubst_comp, l.tsubst_comp, x.tsubst_comp]
    | .north | .south => rfl
    | .merid a _ => by simp only [Tm.tsubst, a.tsubst_comp]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.tsubst, TSub.lift_comp, TSub.dshift_comp, C.tsubst_comp, nTerm.tsubst_comp, sTerm.tsubst_comp,
          m.tsubst_comp, x.tsubst_comp]
    | .coeHit A _ _ b => by simp only [Tm.tsubst, TSub.dshift_comp, A.tsubst_comp, b.tsubst_comp]
    | .cSusp a => by simp only [Tm.tsubst, a.tsubst_comp]
    | .inTrunc a => by simp only [Tm.tsubst, a.tsubst_comp]
    | .squash x y _ => by simp only [Tm.tsubst, x.tsubst_comp, y.tsubst_comp]
    | .truncRec C f sq x => by
        simp only [Tm.tsubst, TSub.lift_comp, C.tsubst_comp, f.tsubst_comp, sq.tsubst_comp, x.tsubst_comp]
    | .cTrunc a => by simp only [Tm.tsubst, a.tsubst_comp]
    | .idIn _ p => by simp only [Tm.tsubst, p.tsubst_comp]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.tsubst, TSub.lift2_comp, A.tsubst_comp, a0.tsubst_comp, C.tsubst_comp,
          dTerm.tsubst_comp, e.tsubst_comp]
    | .cId a a0 a1 => by simp only [Tm.tsubst, a.tsubst_comp, a0.tsubst_comp, a1.tsubst_comp]
    | .quotIn a => by simp only [Tm.tsubst, a.tsubst_comp]
    | .quotEq a0 a1 rel _ => by simp only [Tm.tsubst, a0.tsubst_comp, a1.tsubst_comp, rel.tsubst_comp]
    | .quotTrunc x y p q _ _ => by simp only [Tm.tsubst, x.tsubst_comp, y.tsubst_comp, p.tsubst_comp, q.tsubst_comp]
    | .quotRec C f eq tr x => by
        simp only [Tm.tsubst, TSub.lift_comp, C.tsubst_comp, f.tsubst_comp, eq.tsubst_comp, tr.tsubst_comp, x.tsubst_comp]
    | .cQuot a r => by simp only [Tm.tsubst, TSub.lift2_comp, a.tsubst_comp, r.tsubst_comp]
    | .inlP a => by simp only [Tm.tsubst, a.tsubst_comp]
    | .inrP b => by simp only [Tm.tsubst, b.tsubst_comp]
    | .glueP f g c _ => by simp only [Tm.tsubst, f.tsubst_comp, g.tsubst_comp, c.tsubst_comp]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.tsubst, TSub.lift_comp, TSub.dshift_comp, M.tsubst_comp, fl.tsubst_comp,
          fr.tsubst_comp, fg.tsubst_comp, x.tsubst_comp]
    | .cPushout a b c f g => by
        simp only [Tm.tsubst, a.tsubst_comp, b.tsubst_comp, c.tsubst_comp, f.tsubst_comp, g.tsubst_comp]
end

/-! ## Single/Double Substitution, Shift, Closed-Shift, and Context Corollaries -/

theorem Ty.tsubst1_tsubst {d m n : Nat} (γ : TSub d m n) (A : Ty d (n + 1)) (u : Tm d n) :
    (A.tsubst1 u).tsubst γ = (A.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ) := by
  simp only [Ty.tsubst1, Ty.tsubst_comp, TSub.single_lift]

theorem Tm.tsubst1_tsubst {d m n : Nat} (γ : TSub d m n) (t : Tm d (n + 1)) (u : Tm d n) :
    (t.tsubst1 u).tsubst γ = (t.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ) := by
  simp only [Tm.tsubst1, Tm.tsubst_comp, TSub.single_lift]

theorem Ty.tsubst1_dsubst {k d n : Nat} (σ : DSub k d) (A : Ty d (n + 1)) (u : Tm d n) :
    (A.tsubst1 u).dsubst σ = (A.dsubst σ).tsubst1 (u.dsubst σ) := by
  simp only [Ty.tsubst1, Ty.tsubst_dsubst_comm, TSub.single_dsubst]

theorem Tm.tsubst1_dsubst {k d n : Nat} (σ : DSub k d) (t : Tm d (n + 1)) (u : Tm d n) :
    (t.tsubst1 u).dsubst σ = (t.dsubst σ).tsubst1 (u.dsubst σ) := by
  simp only [Tm.tsubst1, Tm.tsubst_dsubst_comm, TSub.single_dsubst]

theorem Ty.tsubst2_tsubst {d m n : Nat} (γ : TSub d m n) (A : Ty d (n + 2)) (u1 u0 : Tm d n) :
    (A.tsubst2 u1 u0).tsubst γ = (A.tsubst (TSub.lift2 γ)).tsubst2 (u1.tsubst γ) (u0.tsubst γ) := by
  simp only [Ty.tsubst2, Ty.tsubst_comp, TSub.pair2_lift2]

theorem Tm.tsubst2_tsubst {d m n : Nat} (γ : TSub d m n) (t : Tm d (n + 2)) (u1 u0 : Tm d n) :
    (t.tsubst2 u1 u0).tsubst γ = (t.tsubst (TSub.lift2 γ)).tsubst2 (u1.tsubst γ) (u0.tsubst γ) := by
  simp only [Tm.tsubst2, Tm.tsubst_comp, TSub.pair2_lift2]

theorem Ty.tsubst2_dsubst {k d n : Nat} (σ : DSub k d) (A : Ty d (n + 2)) (u1 u0 : Tm d n) :
    (A.tsubst2 u1 u0).dsubst σ = (A.dsubst σ).tsubst2 (u1.dsubst σ) (u0.dsubst σ) := by
  simp only [Ty.tsubst2, Ty.tsubst_dsubst_comm, TSub.pair2_dsubst]

theorem Tm.tsubst2_dsubst {k d n : Nat} (σ : DSub k d) (t : Tm d (n + 2)) (u1 u0 : Tm d n) :
    (t.tsubst2 u1 u0).dsubst σ = (t.dsubst σ).tsubst2 (u1.dsubst σ) (u0.dsubst σ) := by
  simp only [Tm.tsubst2, Tm.tsubst_dsubst_comm, TSub.pair2_dsubst]

theorem Ty.dsubst1_dsubst {k d n : Nat} (σ : DSub k d) (A : Ty (d + 1) n) (r : Dim d) :
    (A.dsubst1 r).dsubst σ = (A.dsubst (DSub.lift σ)).dsubst1 (r.subst σ) := by
  simp only [Ty.dsubst1, Ty.dsubst_comp, DSub.single_lift]

theorem Tm.dsubst1_dsubst {k d n : Nat} (σ : DSub k d) (t : Tm (d + 1) n) (r : Dim d) :
    (t.dsubst1 r).dsubst σ = (t.dsubst (DSub.lift σ)).dsubst1 (r.subst σ) := by
  simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.single_lift]

theorem Ty.dsubst1_tsubst {d m n : Nat} (γ : TSub d m n) (A : Ty (d + 1) n) (r : Dim d) :
    (A.dsubst1 r).tsubst γ = (A.tsubst (TSub.dshift γ)).dsubst1 r := by
  simp only [Ty.dsubst1, Ty.tsubst_dsubst_comm]
  have h : TSub.dsubst (DSub.single r) (TSub.dshift γ) = γ := by
    funext x
    simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  rw [h]

theorem Tm.dsubst1_tsubst {d m n : Nat} (γ : TSub d m n) (t : Tm (d + 1) n) (r : Dim d) :
    (t.dsubst1 r).tsubst γ = (t.tsubst (TSub.dshift γ)).dsubst1 r := by
  simp only [Tm.dsubst1, Tm.tsubst_dsubst_comm]
  have h : TSub.dsubst (DSub.single r) (TSub.dshift γ) = γ := by
    funext x
    simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  rw [h]

theorem Ty.tsubst1_tshift {d n : Nat} (A : Ty d n) (u : Tm d n) :
    A.tshift.tsubst1 u = A := by
  simp only [Ty.tshift, Ty.tsubst1, Ty.tsubst_tren]
  have h : (fun x : Fin n => TSub.single u (TRen.shift x)) = TSub.id := by
    funext x; rfl
  rw [h, Ty.tsubst_id]

theorem Tm.tsubst1_tshift {d n : Nat} (t : Tm d n) (u : Tm d n) :
    t.tshift.tsubst1 u = t := by
  simp only [Tm.tshift, Tm.tsubst1, Tm.tsubst_tren]
  have h : (fun x : Fin n => TSub.single u (TRen.shift x)) = TSub.id := by
    funext x; rfl
  rw [h, Tm.tsubst_id]

theorem Ty.dsubst1_dshift {d n : Nat} (A : Ty d n) (r : Dim d) :
    A.dshift.dsubst1 r = A := by
  simp only [Ty.dshift, Ty.dsubst1, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]

theorem Tm.dsubst1_dshift {d n : Nat} (t : Tm d n) (r : Dim d) :
    t.dshift.dsubst1 r = t := by
  simp only [Tm.dshift, Tm.dsubst1, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

theorem Ty.tshift_tsubst {d m n : Nat} (γ : TSub d m n) (A : Ty d n) :
    (A.tsubst γ).tshift = A.tshift.tsubst (TSub.lift γ) := by
  simp only [Ty.tshift, Ty.tren_tsubst, Ty.tsubst_tren]; rfl

theorem Tm.tshift_tsubst {d m n : Nat} (γ : TSub d m n) (t : Tm d n) :
    (t.tsubst γ).tshift = t.tshift.tsubst (TSub.lift γ) := by
  simp only [Tm.tshift, Tm.tren_tsubst, Tm.tsubst_tren]; rfl

theorem Ty.tshift_tren {d m n : Nat} (ρ : TRen m n) (A : Ty d n) :
    (A.tren ρ).tshift = A.tshift.tren (TRen.lift ρ) := by
  simp only [Ty.tshift, Ty.tren_comp, TRen.shift_lift]

theorem Tm.tshift_tren {d m n : Nat} (ρ : TRen m n) (t : Tm d n) :
    (t.tren ρ).tshift = t.tshift.tren (TRen.lift ρ) := by
  simp only [Tm.tshift, Tm.tren_comp, TRen.shift_lift]

theorem Ty.dshift_dsubst {k d n : Nat} (σ : DSub k d) (A : Ty d n) :
    (A.dsubst σ).dshift = A.dshift.dsubst (DSub.lift σ) := by
  simp only [Ty.dshift, Ty.dsubst_comp, DSub.shift_lift]

theorem Tm.dshift_dsubst {k d n : Nat} (σ : DSub k d) (t : Tm d n) :
    (t.dsubst σ).dshift = t.dshift.dsubst (DSub.lift σ) := by
  simp only [Tm.dshift, Tm.dsubst_comp, DSub.shift_lift]

theorem Ty.dshift_tsubst {d m n : Nat} (γ : TSub d m n) (A : Ty d n) :
    (A.tsubst γ).dshift = A.dshift.tsubst (TSub.dshift γ) :=
  Ty.tsubst_dsubst_comm DSub.shift γ A

theorem Tm.dshift_tsubst {d m n : Nat} (γ : TSub d m n) (t : Tm d n) :
    (t.tsubst γ).dshift = t.dshift.tsubst (TSub.dshift γ) :=
  Tm.tsubst_dsubst_comm DSub.shift γ t

theorem Ty.tsubst1_tren {d m n : Nat} (ρ : TRen m n) (A : Ty d (n + 1)) (u : Tm d n) :
    (A.tsubst1 u).tren ρ = (A.tren (TRen.lift ρ)).tsubst1 (u.tren ρ) := by
  rw [← Ty.tsubst_ofRen ρ, ← Ty.tsubst_ofRen (TRen.lift ρ), ← Tm.tsubst_ofRen ρ,
      Ty.tsubst1_tsubst, TSub.ofRen_lift]

theorem Tm.tsubst1_tren {d m n : Nat} (ρ : TRen m n) (t : Tm d (n + 1)) (u : Tm d n) :
    (t.tsubst1 u).tren ρ = (t.tren (TRen.lift ρ)).tsubst1 (u.tren ρ) := by
  rw [← Tm.tsubst_ofRen ρ, ← Tm.tsubst_ofRen (TRen.lift ρ), ← Tm.tsubst_ofRen ρ,
      Tm.tsubst1_tsubst, TSub.ofRen_lift]

theorem Ty.tsubst2_tren {d m n : Nat} (ρ : TRen m n) (A : Ty d (n + 2)) (u1 u0 : Tm d n) :
    (A.tsubst2 u1 u0).tren ρ = (A.tren (TRen.lift2 ρ)).tsubst2 (u1.tren ρ) (u0.tren ρ) := by
  rw [← Ty.tsubst_ofRen ρ, ← Ty.tsubst_ofRen (TRen.lift2 ρ), ← Tm.tsubst_ofRen ρ,
      ← Tm.tsubst_ofRen ρ, Ty.tsubst2_tsubst, TSub.ofRen_lift2]

theorem Tm.tsubst2_tren {d m n : Nat} (ρ : TRen m n) (t : Tm d (n + 2)) (u1 u0 : Tm d n) :
    (t.tsubst2 u1 u0).tren ρ = (t.tren (TRen.lift2 ρ)).tsubst2 (u1.tren ρ) (u0.tren ρ) := by
  rw [← Tm.tsubst_ofRen ρ, ← Tm.tsubst_ofRen (TRen.lift2 ρ), ← Tm.tsubst_ofRen ρ,
      ← Tm.tsubst_ofRen ρ, Tm.tsubst2_tsubst, TSub.ofRen_lift2]

theorem Ty.dsubst1_tren {d m n : Nat} (ρ : TRen m n) (A : Ty (d + 1) n) (r : Dim d) :
    (A.dsubst1 r).tren ρ = (A.tren ρ).dsubst1 r :=
  (Ty.dsubst_tren_comm (DSub.single r) ρ A).symm

theorem Tm.dsubst1_tren {d m n : Nat} (ρ : TRen m n) (t : Tm (d + 1) n) (r : Dim d) :
    (t.dsubst1 r).tren ρ = (t.tren ρ).dsubst1 r :=
  (Tm.dsubst_tren_comm (DSub.single r) ρ t).symm

theorem Ty.natStep_tsubst {d m n : Nat} (γ : TSub d m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.natStep).tsubst (TSub.lift2 γ) = (C.tsubst (TSub.lift γ)).tsubst TSub.natStep := by
  simp only [Ty.tsubst_comp, TSub.natStep_lift]

theorem Ty.natStep_tren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.natStep).tren (TRen.lift2 ρ) = (C.tren (TRen.lift ρ)).tsubst TSub.natStep := by
  simp only [Ty.tren_tsubst, Ty.tsubst_tren, TSub.natStep_ren]

theorem Ty.natStep_dsubst {k d n : Nat} (σ : DSub k d) (C : Ty d (n + 1)) :
    (C.tsubst TSub.natStep).dsubst σ = (C.dsubst σ).tsubst TSub.natStep := by
  simp only [Ty.tsubst_dsubst_comm, TSub.natStep_dsubst]

theorem Ty.tsubst3_tsubst {d m n : Nat} (γ : TSub d m n) (A : Ty d (n + 3)) (u2 u1 u0 : Tm d n) :
    (A.tsubst3 u2 u1 u0).tsubst γ = (A.tsubst (TSub.lift3 γ)).tsubst3 (u2.tsubst γ) (u1.tsubst γ) (u0.tsubst γ) := by
  simp only [Ty.tsubst3, Ty.tsubst_comp, TSub.pair3_lift3]

theorem Tm.tsubst3_tsubst {d m n : Nat} (γ : TSub d m n) (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) :
    (t.tsubst3 u2 u1 u0).tsubst γ = (t.tsubst (TSub.lift3 γ)).tsubst3 (u2.tsubst γ) (u1.tsubst γ) (u0.tsubst γ) := by
  simp only [Tm.tsubst3, Tm.tsubst_comp, TSub.pair3_lift3]

theorem Ty.tsubst3_dsubst {k d n : Nat} (σ : DSub k d) (A : Ty d (n + 3)) (u2 u1 u0 : Tm d n) :
    (A.tsubst3 u2 u1 u0).dsubst σ = (A.dsubst σ).tsubst3 (u2.dsubst σ) (u1.dsubst σ) (u0.dsubst σ) := by
  simp only [Ty.tsubst3, Ty.tsubst_dsubst_comm, TSub.pair3_dsubst]

theorem Tm.tsubst3_dsubst {k d n : Nat} (σ : DSub k d) (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) :
    (t.tsubst3 u2 u1 u0).dsubst σ = (t.dsubst σ).tsubst3 (u2.dsubst σ) (u1.dsubst σ) (u0.dsubst σ) := by
  simp only [Tm.tsubst3, Tm.tsubst_dsubst_comm, TSub.pair3_dsubst]

theorem Ty.tsubst3_tren {d m n : Nat} (ρ : TRen m n) (A : Ty d (n + 3)) (u2 u1 u0 : Tm d n) :
    (A.tsubst3 u2 u1 u0).tren ρ = (A.tren (TRen.lift3 ρ)).tsubst3 (u2.tren ρ) (u1.tren ρ) (u0.tren ρ) := by
  rw [← Ty.tsubst_ofRen ρ, ← Ty.tsubst_ofRen (TRen.lift3 ρ), ← Tm.tsubst_ofRen ρ,
      ← Tm.tsubst_ofRen ρ, ← Tm.tsubst_ofRen ρ, Ty.tsubst3_tsubst, TSub.ofRen_lift3]

theorem Tm.tsubst3_tren {d m n : Nat} (ρ : TRen m n) (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) :
    (t.tsubst3 u2 u1 u0).tren ρ = (t.tren (TRen.lift3 ρ)).tsubst3 (u2.tren ρ) (u1.tren ρ) (u0.tren ρ) := by
  rw [← Tm.tsubst_ofRen ρ, ← Tm.tsubst_ofRen (TRen.lift3 ρ), ← Tm.tsubst_ofRen ρ,
      ← Tm.tsubst_ofRen ρ, ← Tm.tsubst_ofRen ρ, Tm.tsubst3_tsubst, TSub.ofRen_lift3]

theorem Ty.listStep_tsubst {d m n : Nat} (γ : TSub d m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.listStep).tsubst (TSub.lift3 γ) = (C.tsubst (TSub.lift γ)).tsubst TSub.listStep := by
  simp only [Ty.tsubst_comp, TSub.listStep_lift]

theorem Ty.listStep_tren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.listStep).tren (TRen.lift3 ρ) = (C.tren (TRen.lift ρ)).tsubst TSub.listStep := by
  simp only [Ty.tren_tsubst, Ty.tsubst_tren, TSub.listStep_ren]

theorem Ty.listStep_dsubst {k d n : Nat} (σ : DSub k d) (C : Ty d (n + 1)) :
    (C.tsubst TSub.listStep).dsubst σ = (C.dsubst σ).tsubst TSub.listStep := by
  simp only [Ty.tsubst_dsubst_comm, TSub.listStep_dsubst]

theorem Ty.listMotive_tsubst {d m n : Nat} (γ : TSub d m n) (C : Ty d (n + 1)) :
    (C.tren TRen.listMotive).tsubst (TSub.lift2 γ) = (C.tsubst (TSub.lift γ)).tren TRen.listMotive := by
  rw [Ty.tsubst_tren, Ty.tren_tsubst, TSub.lift2_comp_listMotive]

theorem Ty.listMotive_tren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.tren TRen.listMotive).tren (TRen.lift2 ρ) = (C.tren (TRen.lift ρ)).tren TRen.listMotive := by
  simp only [Ty.tren_comp, TRen.listMotive_ren]

theorem Ty.listMotive_dsubst {k d n : Nat} (σ : DSub k d) (C : Ty d (n + 1)) :
    (C.tren TRen.listMotive).dsubst σ = (C.dsubst σ).tren TRen.listMotive := by
  exact Ty.dsubst_tren_comm σ TRen.listMotive C

theorem Ty.listMotive_tsubst2 {d n : Nat} (C : Ty d (n + 1)) (h t : Tm d n) :
    (C.tren TRen.listMotive).tsubst2 h t = C.tsubst1 t := by
  rw [Ty.tsubst2, Ty.tsubst_tren, TSub.pair2_comp_listMotive]

theorem Ty.inlSub_tsubst {d m n : Nat} (γ : TSub d m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.inlSub).tsubst (TSub.lift γ) = (C.tsubst (TSub.lift γ)).tsubst TSub.inlSub := by
  simp only [Ty.tsubst_comp, TSub.inlSub_lift]

theorem Ty.inlSub_tren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.inlSub).tren (TRen.lift ρ) = (C.tren (TRen.lift ρ)).tsubst TSub.inlSub := by
  simp only [Ty.tren_tsubst, Ty.tsubst_tren, TSub.inlSub_ren]

theorem Ty.inlSub_dsubst {k d n : Nat} (σ : DSub k d) (C : Ty d (n + 1)) :
    (C.tsubst TSub.inlSub).dsubst σ = (C.dsubst σ).tsubst TSub.inlSub := by
  simp only [Ty.tsubst_dsubst_comm, TSub.inlSub_dsubst]

theorem Ty.inrSub_tsubst {d m n : Nat} (γ : TSub d m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.inrSub).tsubst (TSub.lift γ) = (C.tsubst (TSub.lift γ)).tsubst TSub.inrSub := by
  simp only [Ty.tsubst_comp, TSub.inrSub_lift]

theorem Ty.inrSub_tren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.inrSub).tren (TRen.lift ρ) = (C.tren (TRen.lift ρ)).tsubst TSub.inrSub := by
  simp only [Ty.tren_tsubst, Ty.tsubst_tren, TSub.inrSub_ren]

theorem Ty.inrSub_dsubst {k d n : Nat} (σ : DSub k d) (C : Ty d (n + 1)) :
    (C.tsubst TSub.inrSub).dsubst σ = (C.dsubst σ).tsubst TSub.inrSub := by
  simp only [Ty.tsubst_dsubst_comm, TSub.inrSub_dsubst]

theorem Ty.closedShift_dsubst {k d n : Nat} (σ : DSub k d) (A : Ty 0 0) :
    (A.closedShift (d := d) (n := n)).dsubst σ = A.closedShift := by
  simp only [Ty.closedShift, Ty.dsubst_tren_comm, Ty.dsubst_comp, DSub.comp_closed]

theorem Tm.closedShift_dsubst {k d n : Nat} (σ : DSub k d) (t : Tm 0 0) :
    (t.closedShift (d := d) (n := n)).dsubst σ = t.closedShift := by
  simp only [Tm.closedShift, Tm.dsubst_tren_comm, Tm.dsubst_comp, DSub.comp_closed]

theorem Ty.closedShift_tren {d m n : Nat} (ρ : TRen m n) (A : Ty 0 0) :
    (A.closedShift (d := d) (n := n)).tren ρ = A.closedShift := by
  simp only [Ty.closedShift, Ty.tren_comp, TRen.comp_closed]

theorem Tm.closedShift_tren {d m n : Nat} (ρ : TRen m n) (t : Tm 0 0) :
    (t.closedShift (d := d) (n := n)).tren ρ = t.closedShift := by
  simp only [Tm.closedShift, Tm.tren_comp, TRen.comp_closed]

theorem Ty.closedShift_tsubst {d m n : Nat} (γ : TSub d m n) (A : Ty 0 0) :
    (A.closedShift (d := d) (n := n)).tsubst γ = A.closedShift := by
  rw [Ty.closedShift, Ty.tsubst_tren]
  have h : (fun x : Fin 0 => γ (TRen.closed x)) = TSub.ofRen TRen.closed := by
    funext x; exact Fin.elim0 x
  rw [h, Ty.tsubst_ofRen]

theorem Tm.closedShift_tsubst {d m n : Nat} (γ : TSub d m n) (t : Tm 0 0) :
    (t.closedShift (d := d) (n := n)).tsubst γ = t.closedShift := by
  rw [Tm.closedShift, Tm.tsubst_tren]
  have h : (fun x : Fin 0 => γ (TRen.closed x)) = TSub.ofRen TRen.closed := by
    funext x; exact Fin.elim0 x
  rw [h, Tm.tsubst_ofRen]

theorem Ty.closedShift_zero (A : Ty 0 0) : A.closedShift (d := 0) (n := 0) = A := by
  have hd : DSub.closed (d := 0) = DSub.id := by funext i; exact Fin.elim0 i
  have ht : TRen.closed (n := 0) = TRen.id := by funext x; exact Fin.elim0 x
  simp only [Ty.closedShift, hd, ht, Ty.dsubst_id, Ty.tren_id]

theorem Tm.closedShift_zero (t : Tm 0 0) : t.closedShift (d := 0) (n := 0) = t := by
  have hd : DSub.closed (d := 0) = DSub.id := by funext i; exact Fin.elim0 i
  have ht : TRen.closed (n := 0) = TRen.id := by funext x; exact Fin.elim0 x
  simp only [Tm.closedShift, hd, ht, Tm.dsubst_id, Tm.tren_id]

namespace Ctx

theorem lookup_dsubst {k d : Nat} (σ : DSub k d) :
    ∀ {n : Nat} (Γ : Ctx d n) (x : Fin n),
      (Γ.dsubst σ).lookup x = (Γ.lookup x).dsubst σ
  | _ + 1, .snoc _ A, ⟨0, _⟩ => by
      simp only [dsubst, lookup, Ty.tshift, Ty.dsubst_tren_comm]
  | _ + 1, .snoc Γ _, ⟨j + 1, hj⟩ => by
      simp only [dsubst, lookup, Ty.tshift, Ty.dsubst_tren_comm]
      rw [lookup_dsubst σ Γ ⟨j, Nat.lt_of_succ_lt_succ hj⟩]

theorem dsubst_id {d : Nat} : ∀ {n : Nat} (Γ : Ctx d n), Γ.dsubst DSub.id = Γ
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by simp only [dsubst, dsubst_id Γ, A.dsubst_id]

theorem dsubst_comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) :
    ∀ {n : Nat} (Γ : Ctx d n), (Γ.dsubst σ).dsubst τ = Γ.dsubst (DSub.comp τ σ)
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by simp only [dsubst, dsubst_comp τ σ Γ, A.dsubst_comp]

end Ctx

/-! ## `F2` Cubical Reduct & `isDiscreteHead` Substitution Lemmas -/

@[simp] theorem Ty.isDiscreteHead_dsubst {k d n : Nat} (σ : DSub k d) :
    (A : Ty d n) → (A.dsubst σ).isDiscreteHead = A.isDiscreteHead
  | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _ | .pathP _ _ _
  | .u _ | .el _ | .glue _ _ _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

@[simp] theorem Ty.isDiscreteHead_tren {d m n : Nat} (ρ : TRen m n) :
    (A : Ty d n) → (A.tren ρ).isDiscreteHead = A.isDiscreteHead
  | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _ | .pathP _ _ _
  | .u _ | .el _ | .glue _ _ _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

@[simp] theorem Ty.isDiscreteHead_tsubst {d m n : Nat} (γ : TSub d m n) :
    (A : Ty d n) → (A.tsubst γ).isDiscreteHead = A.isDiscreteHead
  | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _ | .pathP _ _ _
  | .u _ | .el _ | .glue _ _ _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

@[simp] theorem Ty.hasFhcom_dsubst {k d n : Nat} (σ : DSub k d) :
    (A : Ty d n) → (A.dsubst σ).hasFhcom = A.hasFhcom
  | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _ | .pathP _ _ _
  | .u _ | .el _ | .glue _ _ _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

@[simp] theorem Ty.hasFhcom_tren {d m n : Nat} (ρ : TRen m n) :
    (A : Ty d n) → (A.tren ρ).hasFhcom = A.hasFhcom
  | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _ | .pathP _ _ _
  | .u _ | .el _ | .glue _ _ _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

@[simp] theorem Ty.hasFhcom_tsubst {d m n : Nat} (γ : TSub d m n) :
    (A : Ty d n) → (A.tsubst γ).hasFhcom = A.hasFhcom
  | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _ | .pathP _ _ _
  | .u _ | .el _ | .glue _ _ _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

theorem Ty.hasFhcom_of_isDiscreteHead {d n : Nat} : {A : Ty d n} → A.isDiscreteHead = true →
    A.hasFhcom = true
  | .empty, _ | .bool, _ | .nat, _ | .sum _ _, _ | .list _, _ | .s1, _ => rfl
  | .unit, h | .pi _ _, h | .sigma _ _, h | .pathP _ _ _, h | .u _, h | .el _, h
  | .glue _ _ _ _, h | .susp _, h | .trunc _, h | .id _ _ _, h | .quot _ _, h | .pushout _ _ _ _ _, h => nomatch h

@[simp] theorem Ty.isF2Skeleton_dsubst {k d n : Nat} (σ : DSub k d) :
    (A : Ty d n) → (A.dsubst σ).isF2Skeleton = A.isF2Skeleton
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ => rfl
  | .sum A B | .pi A B | .sigma A B => by
      simp only [Ty.dsubst, Ty.isF2Skeleton, A.isF2Skeleton_dsubst, B.isF2Skeleton_dsubst]
  | .list A => by simp only [Ty.dsubst, Ty.isF2Skeleton, A.isF2Skeleton_dsubst]
  | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

@[simp] theorem Ty.isF2Skeleton_tren {d m n : Nat} (ρ : TRen m n) :
    (A : Ty d n) → (A.tren ρ).isF2Skeleton = A.isF2Skeleton
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ => rfl
  | .sum A B | .pi A B | .sigma A B => by
      simp only [Ty.tren, Ty.isF2Skeleton, A.isF2Skeleton_tren, B.isF2Skeleton_tren]
  | .list A => by simp only [Ty.tren, Ty.isF2Skeleton, A.isF2Skeleton_tren]
  | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

@[simp] theorem Ty.isF2Skeleton_tsubst {d m n : Nat} (γ : TSub d m n) :
    (A : Ty d n) → (A.tsubst γ).isF2Skeleton = A.isF2Skeleton
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ => rfl
  | .sum A B | .pi A B | .sigma A B => by
      simp only [Ty.tsubst, Ty.isF2Skeleton, A.isF2Skeleton_tsubst, B.isF2Skeleton_tsubst]
  | .list A => by simp only [Ty.tsubst, Ty.isF2Skeleton, A.isF2Skeleton_tsubst]
  | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl

theorem TSub.replace0_dsubst {k d n : Nat} (σ : DSub k d) (u : Tm d (n + 1)) :
    TSub.dsubst σ (TSub.replace0 u) = TSub.replace0 (u.dsubst σ) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.replace0_ren {d m n : Nat} (ρ : TRen m n) (u : Tm d (n + 1)) :
    (fun x => (TSub.replace0 u x).tren (TRen.lift ρ)) =
    (fun x => TSub.replace0 (u.tren (TRen.lift ρ)) (TRen.lift ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.replace0_lift {d m n : Nat} (γ : TSub d m n) (u : Tm d (n + 1)) :
    TSub.comp (TSub.lift γ) (TSub.replace0 u) =
    TSub.comp (TSub.replace0 (u.tsubst (TSub.lift γ))) (TSub.lift γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.replace0, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
  exact (Tm.tsubst_ofRen TRen.shift (γ j)).symm

theorem comPiReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comPiReduct A B r r' φ t b).dsubst σ =
      comPiReduct (A.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ))
        (r.subst σ) (r'.subst σ) (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  simp only [comPiReduct, Tm.coe, Tm.dsubst, Ty.tshift, Tm.tshift,
    Ty.dsubst_tren_comm, Tm.dsubst_tren_comm, Ty.dsubst_comp, DSub.single_lift, DSub.lift_wk1,
    Dim.dshift_subst, Ty.tsubst_dsubst_comm, TSub.replace0_dsubst,
    Cof.dsubst, Dim.subst_zero, Dim.subst_one, Dim.subst_var]
  rfl

theorem comPiReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comPiReduct A B r r' φ t b).tren ρ =
      comPiReduct (A.tren ρ) (B.tren (TRen.lift ρ)) r r' φ (t.tren ρ) (b.tren ρ) := by
  simp only [comPiReduct, Tm.coe, Tm.tren, Ty.tshift_tren, Tm.tshift_tren,
    Ty.dsubst_tren_comm, Ty.tren_tsubst, Ty.tsubst_tren, TSub.replace0_ren]
  rfl

theorem comPiReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comPiReduct A B r r' φ t b).tsubst γ =
      comPiReduct (A.tsubst (TSub.dshift γ)) (B.tsubst (TSub.lift (TSub.dshift γ)))
        r r' φ (t.tsubst (TSub.dshift γ)) (b.tsubst γ) := by
  have hL : TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
    funext x; refine Fin.cases rfl (fun j => ?_) x
    simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]
  have hW : TSub.dsubst DSub.wk1 (TSub.lift (TSub.dshift γ)) = TSub.dshift (TSub.lift (TSub.dshift γ)) := by
    funext x; refine Fin.cases rfl (fun j => ?_) x
    simp only [TSub.dsubst, TSub.dshift, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm, Tm.dsubst_comp]
    congr 2
  have hS : TSub.dsubst (DSub.single r') (TSub.dshift γ) = γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  have h0 : TSub.lift γ 0 = Tm.var 0 := rfl
  have h0' : TSub.lift (TSub.dshift γ) 0 = Tm.var 0 := rfl
  simp only [comPiReduct, Tm.coe, Tm.tsubst, Ty.tshift_tsubst, Tm.tshift_tsubst,
    Ty.tsubst_dsubst_comm, Ty.tsubst_comp, TSub.replace0_lift, hL, hW, hS, h0, h0']

theorem comSigmaReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comSigmaReduct A B r r' φ t b).dsubst σ =
      comSigmaReduct (A.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ))
        (r.subst σ) (r'.subst σ) (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  simp only [comSigmaReduct, Tm.dsubst, Ty.tsubst1_dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
    DSub.lift_wk1, DSub.shift_lift, Dim.dshift_subst, Cof.dsubst_dshift, Dim.subst_var]
  rfl

theorem comSigmaReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comSigmaReduct A B r r' φ t b).tren ρ =
      comSigmaReduct (A.tren ρ) (B.tren (TRen.lift ρ)) r r' φ (t.tren ρ) (b.tren ρ) := by
  simp only [comSigmaReduct, Tm.tren, Ty.tsubst1_tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem comSigmaReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comSigmaReduct A B r r' φ t b).tsubst γ =
      comSigmaReduct (A.tsubst (TSub.dshift γ)) (B.tsubst (TSub.lift (TSub.dshift γ)))
        r r' φ (t.tsubst (TSub.dshift γ)) (b.tsubst γ) := by
  have hW : TSub.dsubst DSub.wk1 (TSub.dshift γ) = TSub.dshift (TSub.dshift γ) := by
    funext x
    simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp]
    congr 1
  simp only [comSigmaReduct, Tm.tsubst, Ty.tsubst1_tsubst, Ty.tsubst_dsubst_comm,
    Tm.tsubst_dsubst_comm, hW]
  rfl

theorem comPathPReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comPathPReduct A a0 a1 r r' φ t b).dsubst σ =
      comPathPReduct (A.dsubst (DSub.lift (DSub.lift σ)))
        (a0.dsubst (DSub.lift σ)) (a1.dsubst (DSub.lift σ))
        (r.subst σ) (r'.subst σ) (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  simp only [comPathPReduct, Tm.dsubst, Cof.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
    DSub.lift_swap01, DSub.lift_wk1, DSub.shift_lift, Dim.dshift_subst, Cof.dsubst_dshift,
    Dim.subst_zero, Dim.subst_one, Dim.subst_var]
  rfl

theorem comPathPReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comPathPReduct A a0 a1 r r' φ t b).tren ρ =
      comPathPReduct (A.tren ρ) (a0.tren ρ) (a1.tren ρ) r r' φ (t.tren ρ) (b.tren ρ) := by
  simp only [comPathPReduct, Tm.tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem comPathPReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comPathPReduct A a0 a1 r r' φ t b).tsubst γ =
      comPathPReduct (A.tsubst (TSub.dshift (TSub.dshift γ)))
        (a0.tsubst (TSub.dshift γ)) (a1.tsubst (TSub.dshift γ))
        r r' φ (t.tsubst (TSub.dshift γ)) (b.tsubst γ) := by
  have hS : TSub.dsubst DSub.swap01 (TSub.dshift (TSub.dshift γ)) = TSub.dshift (TSub.dshift γ) := by
    funext x
    simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp]
    congr 1
  have hW : TSub.dsubst DSub.wk1 (TSub.dshift γ) = TSub.dshift (TSub.dshift γ) := by
    funext x
    simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp]
    congr 1
  simp only [comPathPReduct, Tm.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, hS, hW]
  rfl

theorem fhcomFill_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (fhcomFill A r φ t b).dsubst (DSub.lift σ) =
      fhcomFill (A.dsubst σ) (r.subst σ) (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  simp only [fhcomFill, Tm.dsubst, Ty.dshift_dsubst, Dim.dshift_subst, Cof.dsubst_dshift,
    Tm.dsubst_comp, DSub.lift_wk1, DSub.shift_lift, Dim.subst_var]
  rfl

theorem fhcomFill_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (fhcomFill A r φ t b).tren ρ =
      fhcomFill (A.tren ρ) r φ (t.tren ρ) (b.tren ρ) := by
  simp only [fhcomFill, Tm.tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem fhcomFill_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (fhcomFill A r φ t b).tsubst (TSub.dshift γ) =
      fhcomFill (A.tsubst γ) r φ (t.tsubst (TSub.dshift γ)) (b.tsubst γ) := by
  have hW : TSub.dsubst DSub.wk1 (TSub.dshift γ) = TSub.dshift (TSub.dshift γ) := by
    funext x
    simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp]
    congr 1
  simp only [fhcomFill, Tm.tsubst, Ty.dshift_tsubst, Tm.tsubst_dsubst_comm, hW]
  rfl

theorem s1RecFhcomReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (s1RecFhcomReduct C b l r r' φ t a).dsubst σ =
      s1RecFhcomReduct (C.dsubst σ) (b.dsubst σ) (l.dsubst (DSub.lift σ))
        (r.subst σ) (r'.subst σ) (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (a.dsubst σ) := by
  simp only [s1RecFhcomReduct, Tm.dsubst, Ty.tsubst1_dsubst, Ty.dshift_dsubst,
    fhcomFill_dsubst, Tm.dsubst_comp, DSub.lift_wk1]
  rfl

theorem s1RecFhcomReduct_tren {d m n : Nat} (ρ : TRen m n)
    (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (s1RecFhcomReduct C b l r r' φ t a).tren ρ =
      s1RecFhcomReduct (C.tren (TRen.lift ρ)) (b.tren ρ) (l.tren ρ)
        r r' φ (t.tren ρ) (a.tren ρ) := by
  simp only [s1RecFhcomReduct, Tm.tren, Ty.tren, Ty.tsubst1_tren, Ty.dsubst_tren_comm,
    Tm.dsubst_tren_comm, fhcomFill_tren]

theorem s1RecFhcomReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (s1RecFhcomReduct C b l r r' φ t a).tsubst γ =
      s1RecFhcomReduct (C.tsubst (TSub.lift γ)) (b.tsubst γ) (l.tsubst (TSub.dshift γ))
        r r' φ (t.tsubst (TSub.dshift γ)) (a.tsubst γ) := by
  have hL : TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
    funext x; refine Fin.cases rfl (fun j => ?_) x
    simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]
  have hW : TSub.dsubst DSub.wk1 (TSub.dshift γ) = TSub.dshift (TSub.dshift γ) := by
    funext x
    simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp]
    congr 1
  simp only [s1RecFhcomReduct, Tm.tsubst, Ty.tsubst1_tsubst, fhcomFill_tsubst,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm]
  simp only [Ty.tsubst]
  rw [← hL, ← hW]
  rfl

theorem fhcomFill_dsubst1 {d n : Nat} (A : Ty d n) (r s : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) :
    (fhcomFill A r φ t b).dsubst1 s = .fhcom A r s φ t b := by
  simp only [fhcomFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst1_dshift, Dim.dsubst1_dshift,
    Cof.dsubst1_dshift, Tm.dsubst_comp, DSub.lift_single_wk1, DSub.single_shift, Tm.dsubst_id,
    Dim.subst_var]
  rfl

/-! ## `F3` Equivalence & `comGlue` / `comU` Substitution Lemmas -/

private theorem tsub_dshift_lift {d m n : Nat} (γ : TSub d m n) :
    TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]

private theorem tsub_dsubst_wk1_dshift {d m n : Nat} (γ : TSub d m n) :
    TSub.dsubst DSub.wk1 (TSub.dshift γ) = TSub.dshift (TSub.dshift γ) := by
  funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp]
  congr 1

theorem hfiber_dsubst {k d n : Nat} (σ : DSub k d) (A B : Ty d n) (fn b : Tm d n) :
    (hfiber A B fn b).dsubst σ = hfiber (A.dsubst σ) (B.dsubst σ) (fn.dsubst σ) (b.dsubst σ) := by
  simp only [hfiber, Ty.dsubst, Tm.dsubst, Ty.tshift, Tm.tshift, Ty.dsubst_tren_comm,
    Tm.dsubst_tren_comm, Ty.dshift_dsubst]

theorem hfiber_tren {d m n : Nat} (ρ : TRen m n) (A B : Ty d n) (fn b : Tm d n) :
    (hfiber A B fn b).tren ρ = hfiber (A.tren ρ) (B.tren ρ) (fn.tren ρ) (b.tren ρ) := by
  simp only [hfiber, Ty.tren, Tm.tren, Ty.tshift_tren, Tm.tshift_tren, Ty.dsubst_tren_comm]
  rfl

theorem hfiber_tsubst {d m n : Nat} (γ : TSub d m n) (A B : Ty d n) (fn b : Tm d n) :
    (hfiber A B fn b).tsubst γ = hfiber (A.tsubst γ) (B.tsubst γ) (fn.tsubst γ) (b.tsubst γ) := by
  simp only [hfiber, Ty.tsubst, Tm.tsubst, Ty.tshift_tsubst, Tm.tshift_tsubst,
    tsub_dshift_lift, Ty.dshift_tsubst]
  rfl

theorem isContr_dsubst {k d n : Nat} (σ : DSub k d) (C : Ty d n) :
    (isContr C).dsubst σ = isContr (C.dsubst σ) := by
  simp only [isContr, Ty.dsubst, Tm.dsubst, Ty.tshift, Ty.dsubst_tren_comm, Ty.dshift_dsubst]

theorem isContr_tren {d m n : Nat} (ρ : TRen m n) (C : Ty d n) :
    (isContr C).tren ρ = isContr (C.tren ρ) := by
  simp only [isContr, Ty.tren, Tm.tren, Ty.tshift_tren, Ty.dsubst_tren_comm]
  rfl

theorem isContr_tsubst {d m n : Nat} (γ : TSub d m n) (C : Ty d n) :
    (isContr C).tsubst γ = isContr (C.tsubst γ) := by
  simp only [isContr, Ty.tsubst, Tm.tsubst, Ty.tshift_tsubst, tsub_dshift_lift, Ty.dshift_tsubst]
  rfl

theorem isEquivTy_dsubst {k d n : Nat} (σ : DSub k d) (A B : Ty d n) (fn : Tm d n) :
    (isEquivTy A B fn).dsubst σ = isEquivTy (A.dsubst σ) (B.dsubst σ) (fn.dsubst σ) := by
  simp only [isEquivTy, Ty.dsubst, isContr_dsubst, hfiber_dsubst,
    Ty.tshift, Tm.tshift, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]
  rfl

theorem isEquivTy_tren {d m n : Nat} (ρ : TRen m n) (A B : Ty d n) (fn : Tm d n) :
    (isEquivTy A B fn).tren ρ = isEquivTy (A.tren ρ) (B.tren ρ) (fn.tren ρ) := by
  simp only [isEquivTy, Ty.tren, isContr_tren, hfiber_tren, Ty.tshift_tren, Tm.tshift_tren]
  rfl

theorem isEquivTy_tsubst {d m n : Nat} (γ : TSub d m n) (A B : Ty d n) (fn : Tm d n) :
    (isEquivTy A B fn).tsubst γ = isEquivTy (A.tsubst γ) (B.tsubst γ) (fn.tsubst γ) := by
  simp only [isEquivTy, Ty.tsubst, isContr_tsubst, hfiber_tsubst, Ty.tshift_tsubst, Tm.tshift_tsubst]
  rfl

theorem equivTy_dsubst {k d n : Nat} (σ : DSub k d) (A B : Ty d n) :
    (equivTy A B).dsubst σ = equivTy (A.dsubst σ) (B.dsubst σ) := by
  simp only [equivTy, Ty.dsubst, isEquivTy_dsubst, Ty.tshift, Ty.dsubst_tren_comm]
  rfl

theorem equivTy_tren {d m n : Nat} (ρ : TRen m n) (A B : Ty d n) :
    (equivTy A B).tren ρ = equivTy (A.tren ρ) (B.tren ρ) := by
  simp only [equivTy, Ty.tren, isEquivTy_tren, Ty.tshift_tren]
  rfl

theorem equivTy_tsubst {d m n : Nat} (γ : TSub d m n) (A B : Ty d n) :
    (equivTy A B).tsubst γ = equivTy (A.tsubst γ) (B.tsubst γ) := by
  simp only [equivTy, Ty.tsubst, isEquivTy_tsubst, Ty.tshift_tsubst]
  rfl

theorem Cof.dsubst1_dsubst {k d : Nat} (σ : DSub k d) (φ : Cof (d + 1)) (r : Dim d) :
    (φ.dsubst1 r).dsubst σ = (φ.dsubst (DSub.lift σ)).dsubst1 (r.subst σ) := by
  simp only [Cof.dsubst1, Cof.dsubst_comp, DSub.single_lift]

theorem idEquiv_dsubst {k d n : Nat} (σ : DSub k d) (A : Ty d n) :
    (idEquiv A).dsubst σ = idEquiv (A.dsubst σ) := by
  simp only [idEquiv, Tm.hcom, Tm.dsubst, Cof.dsubst, hfiber_dsubst,
    Ty.tshift, Tm.tshift, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm,
    ← Ty.dshift_dsubst, Dim.subst_zero, Dim.subst_one, Dim.subst_var]
  rfl

theorem idEquiv_tren {d m n : Nat} (ρ : TRen m n) (A : Ty d n) :
    (idEquiv A).tren ρ = idEquiv (A.tren ρ) := by
  simp only [idEquiv, Tm.hcom, Tm.tren, hfiber_tren, Ty.tshift_tren, Ty.dsubst_tren_comm]
  rfl

theorem idEquiv_tsubst {d m n : Nat} (γ : TSub d m n) (A : Ty d n) :
    (idEquiv A).tsubst γ = idEquiv (A.tsubst γ) := by
  have hL0 : ∀ {d' m' n'} (δ : TSub d' m' n'), TSub.lift δ 0 = Tm.var 0 := fun _ => rfl
  have hL1 : ∀ {d' m' n'} (δ : TSub d' m' n'), TSub.lift (TSub.lift δ) 1 = Tm.var 1 := fun _ => rfl
  simp only [idEquiv, Tm.hcom, Tm.tsubst, hfiber_tsubst, ← Ty.tshift_tsubst, ← Tm.tshift_tsubst,
    ← Ty.dshift_tsubst, ← Tm.dshift_tsubst, hL0, hL1]

theorem glueToFiber_dsubst {k d n : Nat} (σ : DSub k d) (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) :
    (glueToFiber α f B g).dsubst σ = glueToFiber (α.dsubst σ) (f.dsubst σ) (B.dsubst σ) (g.dsubst σ) := by
  simp only [glueToFiber, Tm.dsubst, ← Tm.dshift_dsubst, ← Ty.dshift_dsubst, ← Cof.dsubst_dshift]

theorem glueToFiber_tren {d m n : Nat} (ρ : TRen m n) (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) :
    (glueToFiber α f B g).tren ρ = glueToFiber α (f.tren ρ) (B.tren ρ) (g.tren ρ) := by
  simp only [glueToFiber, Tm.dshift, Tm.tren, ← Tm.dsubst_tren_comm]

theorem glueToFiber_tsubst {d m n : Nat} (γ : TSub d m n) (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) :
    (glueToFiber α f B g).tsubst γ = glueToFiber α (f.tsubst γ) (B.tsubst γ) (g.tsubst γ) := by
  simp only [glueToFiber, Tm.tsubst, ← Tm.dshift_tsubst]

theorem contrExtend_dsubst {k d n : Nat} (σ : DSub k d) (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) :
    (contrExtend A contr β x).dsubst σ =
      contrExtend (A.dsubst σ) (contr.dsubst σ) (β.dsubst σ) (x.dsubst σ) := by
  simp only [contrExtend, Tm.dsubst, ← Ty.dshift_dsubst, ← Tm.dshift_dsubst,
    Dim.subst_zero, Dim.subst_one, Dim.subst_var]
  rfl

theorem contrExtend_tren {d m n : Nat} (ρ : TRen m n) (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) :
    (contrExtend A contr β x).tren ρ = contrExtend (A.tren ρ) (contr.tren ρ) β (x.tren ρ) := by
  simp only [contrExtend, Ty.dshift, Tm.dshift, Tm.tren, ← Ty.dsubst_tren_comm, ← Tm.dsubst_tren_comm]

theorem contrExtend_tsubst {d m n : Nat} (γ : TSub d m n) (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) :
    (contrExtend A contr β x).tsubst γ = contrExtend (A.tsubst γ) (contr.tsubst γ) β (x.tsubst γ) := by
  simp only [contrExtend, Tm.tsubst, ← Ty.dshift_tsubst, ← Tm.dshift_tsubst]

theorem wglue_dsubst {k d n : Nat} (σ : DSub k d) (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) :
    (wglue α T f B h b β g).dsubst σ =
      wglue (α.dsubst σ) (T.dsubst σ) (f.dsubst σ) (B.dsubst σ)
        (h.dsubst σ) (b.dsubst σ) (β.dsubst σ) (g.dsubst σ) := by
  simp only [wglue, Tm.dsubst, Cof.dsubst, ← Ty.dshift_dsubst, ← Tm.dshift_dsubst,
    Cof.dsubst_dshift, Dim.subst_zero, Dim.subst_one, Dim.subst_var]
  rfl

theorem wglue_tren {d m n : Nat} (ρ : TRen m n) (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) :
    (wglue α T f B h b β g).tren ρ =
      wglue α (T.tren ρ) (f.tren ρ) (B.tren ρ) (h.tren ρ) (b.tren ρ) β (g.tren ρ) := by
  simp only [wglue, Ty.dshift, Tm.dshift, Tm.tren, ← Ty.dsubst_tren_comm, ← Tm.dsubst_tren_comm]

theorem wglue_tsubst {d m n : Nat} (γ : TSub d m n) (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) :
    (wglue α T f B h b β g).tsubst γ =
      wglue α (T.tsubst γ) (f.tsubst γ) (B.tsubst γ) (h.tsubst γ) (b.tsubst γ) β (g.tsubst γ) := by
  simp only [wglue, Tm.tsubst, ← Ty.dshift_tsubst, ← Tm.dshift_tsubst]

theorem icomGlue_dsubst {k d n : Nat} (σ : DSub k d)
    (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (icomGlue α T f B r r' c t b).dsubst σ =
      icomGlue (α.dsubst (DSub.lift σ)) (T.dsubst (DSub.lift σ))
        (f.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ))
        (r.subst σ) (r'.subst σ) (c.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  simp only [icomGlue, wglue_dsubst, contrExtend_dsubst, glueToFiber_dsubst, hfiber_dsubst,
    Tm.dsubst, Cof.dsubst, Cof.dsubst1_dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]

theorem icomGlue_tren {d m n : Nat} (ρ : TRen m n)
    (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (icomGlue α T f B r r' c t b).tren ρ =
      icomGlue α (T.tren ρ) (f.tren ρ) (B.tren ρ) r r' c (t.tren ρ) (b.tren ρ) := by
  simp only [icomGlue, wglue_tren, contrExtend_tren, glueToFiber_tren, hfiber_tren,
    Tm.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]

theorem icomGlue_tsubst {d m n : Nat} (γ : TSub d m n)
    (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (icomGlue α T f B r r' c t b).tsubst γ =
      icomGlue α (T.tsubst (TSub.dshift γ)) (f.tsubst (TSub.dshift γ)) (B.tsubst (TSub.dshift γ))
        r r' c (t.tsubst (TSub.dshift γ)) (b.tsubst γ) := by
  simp only [icomGlue, wglue_tsubst, contrExtend_tsubst, glueToFiber_tsubst, hfiber_tsubst,
    Tm.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]

theorem comGlueReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comGlueReduct α T f B r r' c t b).dsubst σ =
      comGlueReduct (α.dsubst (DSub.lift σ)) (T.dsubst (DSub.lift σ))
        (f.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ))
        (r.subst σ) (r'.subst σ) (c.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  simp only [comGlueReduct, icomGlue_dsubst, Tm.dsubst, Cof.dsubst,
    Cof.dsubst_comp, Dim.dshift_subst, Ty.dsubst_comp, Tm.dsubst_comp,
    DSub.lift_comp, DSub.lift_wk1, DSub.shift_lift, Dim.subst_var]
  rfl

theorem comGlueReduct_tren {d m n : Nat} (ρ : TRen m n)
    (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comGlueReduct α T f B r r' c t b).tren ρ =
      comGlueReduct α (T.tren ρ) (f.tren ρ) (B.tren ρ) r r' c (t.tren ρ) (b.tren ρ) := by
  simp only [comGlueReduct, icomGlue_tren, Tm.tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem comGlueReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comGlueReduct α T f B r r' c t b).tsubst γ =
      comGlueReduct α (T.tsubst (TSub.dshift γ)) (f.tsubst (TSub.dshift γ)) (B.tsubst (TSub.dshift γ))
        r r' c (t.tsubst (TSub.dshift γ)) (b.tsubst γ) := by
  simp only [comGlueReduct, icomGlue_tsubst, Tm.tsubst,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, tsub_dsubst_wk1_dshift, ← Tm.dshift_tsubst]

theorem comUReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comUReduct r r' α t b).dsubst σ =
      comUReduct (r.subst σ) (r'.subst σ) (α.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  simp only [comUReduct, Tm.coe, Tm.dsubst, Ty.dsubst, Cof.dsubst, isEquivTy_dsubst,
    idEquiv_dsubst, Ty.tshift, Ty.dsubst_tren_comm, Dim.dshift_subst,
    Tm.dsubst_comp, DSub.single_lift, DSub.lift_wk1,
    Dim.subst_zero, Dim.subst_one, Dim.subst_var]
  simp only [DSub.comp_assoc]
  rfl

theorem comUReduct_tren {d m n : Nat} (ρ : TRen m n)
    (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comUReduct r r' α t b).tren ρ =
      comUReduct r r' α (t.tren ρ) (b.tren ρ) := by
  simp only [comUReduct, Tm.coe, Tm.tren, Ty.tren, isEquivTy_tren, idEquiv_tren,
    ← Tm.tshift_tren, ← Ty.dsubst_tren_comm, ← Tm.dsubst_tren_comm]
  rfl

theorem comUReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comUReduct r r' α t b).tsubst γ =
      comUReduct r r' α (t.tsubst (TSub.dshift γ)) (b.tsubst γ) := by
  have hW : TSub.dsubst DSub.wk1 (TSub.lift (TSub.dshift γ)) = TSub.lift (TSub.dshift (TSub.dshift γ)) := by
    funext x; refine Fin.cases rfl (fun j => ?_) x
    simp only [TSub.dsubst, TSub.dshift, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm, Tm.dsubst_comp]
    congr 2
  have hT1 : ((Ty.el t).tshift).tsubst (TSub.lift (TSub.dshift γ)) = (Ty.el (t.tsubst (TSub.dshift γ))).tshift := by
    rw [← Ty.tshift_tsubst, Ty.tsubst]
  have hT2 : (((Ty.el t).tshift).dsubst DSub.wk1).tsubst (TSub.lift (TSub.dshift (TSub.dshift γ))) =
      ((Ty.el (t.tsubst (TSub.dshift γ))).tshift).dsubst DSub.wk1 := by
    rw [← hW, ← Ty.tsubst_dsubst_comm, ← Ty.tshift_tsubst, Ty.tsubst]
  have h0 : TSub.lift γ 0 = Tm.var 0 := rfl
  have h0' : TSub.lift (TSub.dshift γ) 0 = Tm.var 0 := rfl
  simp only [comUReduct, Tm.coe, Tm.tsubst, Ty.tsubst, isEquivTy_tsubst, idEquiv_tsubst,
    Tm.dsubst1_tsubst, ← Ty.dshift_tsubst, tsub_dshift_lift, hT1, hT2, h0, h0']

/-! ## Fragment `F5` `Susp` Substitution & Reduct Lemmas -/

theorem TSub.suspMerid_dsubst_lift {k d n : Nat} (σ : DSub k d) :
    TSub.dsubst (DSub.lift σ) (TSub.suspMerid (d := d) (n := n)) = TSub.suspMerid := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.suspMerid_lift {d m n : Nat} (γ : TSub (d + 1) m n) :
    TSub.comp (TSub.lift γ) TSub.suspMerid = TSub.comp TSub.suspMerid (TSub.lift γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  change (γ j).tren TRen.shift = ((γ j).tren TRen.shift).tsubst TSub.suspMerid
  rw [Tm.tsubst_tren]
  have h : (fun z : Fin m => TSub.suspMerid (d := d) (n := m) (TRen.shift z)) = TSub.ofRen TRen.shift := by
    funext z; rfl
  rw [h, Tm.tsubst_ofRen]

theorem TSub.suspMerid_ren {d m n : Nat} (ρ : TRen m n) :
    (fun x => (TSub.suspMerid (d := d) (n := n) x).tren (TRen.lift ρ)) =
    (fun x => TSub.suspMerid (d := d) (n := m) (TRen.lift ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem Ty.suspMerid_dsubst {k d n : Nat} (σ : DSub k d) (C : Ty d (n + 1)) :
    (C.dshift.tsubst TSub.suspMerid).dsubst (DSub.lift σ) =
      (C.dsubst σ).dshift.tsubst TSub.suspMerid := by
  simp only [Ty.tsubst_dsubst_comm, TSub.suspMerid_dsubst_lift, Ty.dshift_dsubst]

theorem Ty.suspMerid_tren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.dshift.tsubst TSub.suspMerid).tren (TRen.lift ρ) =
      (C.tren (TRen.lift ρ)).dshift.tsubst TSub.suspMerid := by
  simp only [Ty.tren_tsubst, Ty.tsubst_tren, TSub.suspMerid_ren, Ty.dsubst_tren_comm]

theorem Ty.suspMerid_tsubst {d m n : Nat} (γ : TSub d m n) (C : Ty d (n + 1)) :
    (C.dshift.tsubst TSub.suspMerid).tsubst (TSub.lift (TSub.dshift γ)) =
      (C.tsubst (TSub.lift γ)).dshift.tsubst TSub.suspMerid := by
  simp only [Ty.tsubst_comp, TSub.suspMerid_lift]
  rw [← Ty.tsubst_comp, ← tsub_dshift_lift, ← Ty.dshift_tsubst]

theorem Ty.suspMerid_dsubst1_tsubst1 {d n : Nat} (C : Ty d (n + 1)) (a : Tm d n) (r : Dim d) :
    ((C.dshift.tsubst TSub.suspMerid).dsubst1 r).tsubst1 a = C.tsubst1 (.merid a r) := by
  simp only [Ty.dsubst1, Ty.tsubst1, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.single_shift,
    Ty.dsubst_id, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun _ => rfl) x

theorem Ty.suspMerid_dsubst1_eq {d n : Nat} (C : Ty d (n + 1)) (r : Dim d) :
    (C.dshift.tsubst TSub.suspMerid).dsubst1 r =
      C.tsubst (TSub.replace0 (.merid (.var 0) r)) := by
  simp only [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
  congr 1
  funext x
  refine Fin.cases rfl (fun _ => rfl) x

theorem Ty.tshift_tsubst1_closed_tm {d n : Nat} (C : Ty d (n + 1)) (v : Tm d n) :
    (C.tsubst1 v).tshift = C.tsubst (TSub.replace0 v.tshift) := by
  simp only [Ty.tsubst1, Ty.tshift, Ty.tren_tsubst]
  congr 1
  funext x
  refine Fin.cases rfl (fun _ => rfl) x

theorem suspRecFhcomReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (suspRecFhcomReduct A C nTerm sTerm m r r' φ t a).dsubst σ =
      suspRecFhcomReduct (A.dsubst σ) (C.dsubst σ) (nTerm.dsubst σ) (sTerm.dsubst σ)
        (m.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ) (φ.dsubst σ)
        (t.dsubst (DSub.lift σ)) (a.dsubst σ) := by
  simp only [suspRecFhcomReduct, Tm.dsubst, Ty.tsubst1_dsubst, Ty.dshift_dsubst,
    fhcomFill_dsubst, Tm.dsubst_comp, DSub.lift_wk1]
  rfl

theorem suspRecFhcomReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (mTerm : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (suspRecFhcomReduct A C nTerm sTerm mTerm r r' φ t a).tren ρ =
      suspRecFhcomReduct (A.tren ρ) (C.tren (TRen.lift ρ)) (nTerm.tren ρ) (sTerm.tren ρ)
        (mTerm.tren (TRen.lift ρ)) r r' φ (t.tren ρ) (a.tren ρ) := by
  simp only [suspRecFhcomReduct, Tm.tren, Ty.tren, Ty.tsubst1_tren, Ty.dsubst_tren_comm,
    Tm.dsubst_tren_comm, fhcomFill_tren]

theorem suspRecFhcomReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (mTerm : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (suspRecFhcomReduct A C nTerm sTerm mTerm r r' φ t a).tsubst γ =
      suspRecFhcomReduct (A.tsubst γ) (C.tsubst (TSub.lift γ)) (nTerm.tsubst γ) (sTerm.tsubst γ)
        (mTerm.tsubst (TSub.lift (TSub.dshift γ))) r r' φ (t.tsubst (TSub.dshift γ)) (a.tsubst γ) := by
  have hW : TSub.dsubst DSub.wk1 (TSub.lift (TSub.dshift γ)) =
      TSub.lift (TSub.dshift (TSub.dshift γ)) := by
    funext x; refine Fin.cases rfl (fun j => ?_) x
    simp only [TSub.dsubst, TSub.dshift, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm, Tm.dsubst_comp]
    congr 2
  simp only [suspRecFhcomReduct, Tm.tsubst, Ty.tsubst1_tsubst, fhcomFill_tsubst,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, Ty.tsubst]
  rw [hW, ← tsub_dshift_lift]
  rfl

theorem comSuspReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comSuspReduct A r r' φ u b).dsubst σ =
      comSuspReduct (A.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ) (φ.dsubst σ)
        (u.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  simp only [comSuspReduct, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.single_lift,
    DSub.lift_wk1, Dim.dshift_subst, Dim.subst_var]
  rfl

theorem comSuspReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comSuspReduct A r r' φ u b).tren ρ =
      comSuspReduct (A.tren ρ) r r' φ (u.tren ρ) (b.tren ρ) := by
  simp only [comSuspReduct, Tm.tren, Ty.tren, Ty.dsubst_tren_comm]

theorem comSuspReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comSuspReduct A r r' φ u b).tsubst γ =
      comSuspReduct (A.tsubst (TSub.dshift γ)) r r' φ (u.tsubst (TSub.dshift γ)) (b.tsubst γ) := by
  have hS : TSub.dsubst (DSub.single r') (TSub.dshift γ) = γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  simp only [comSuspReduct, Tm.tsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, hS,
    tsub_dsubst_wk1_dshift]

theorem coeSuspFhcomReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeSuspFhcomReduct A r r' s s' ψ v c).dsubst σ =
      coeSuspFhcomReduct (A.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ)
        (s.subst σ) (s'.subst σ) (ψ.dsubst σ) (v.dsubst (DSub.lift σ)) (c.dsubst σ) := by
  simp only [coeSuspFhcomReduct, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.single_lift,
    DSub.lift_wk1, Dim.dshift_subst]

theorem coeSuspFhcomReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeSuspFhcomReduct A r r' s s' ψ v c).tren ρ =
      coeSuspFhcomReduct (A.tren ρ) r r' s s' ψ (v.tren ρ) (c.tren ρ) := by
  simp only [coeSuspFhcomReduct, Tm.tren, Ty.tren, Ty.dsubst_tren_comm]

theorem coeSuspFhcomReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeSuspFhcomReduct A r r' s s' ψ v c).tsubst γ =
      coeSuspFhcomReduct (A.tsubst (TSub.dshift γ)) r r' s s' ψ (v.tsubst (TSub.dshift γ)) (c.tsubst γ) := by
  have hS : TSub.dsubst (DSub.single r') (TSub.dshift γ) = γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  simp only [coeSuspFhcomReduct, Tm.tsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, hS,
    tsub_dsubst_wk1_dshift]

/-! ## Fragment `F5` `Trunc` Substitution & Reduct Lemmas -/

theorem TSub.inTruncSub_dsubst {k d n : Nat} (σ : DSub k d) :
    TSub.dsubst σ (TSub.inTruncSub (d := d) (n := n)) = TSub.inTruncSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.inTruncSub_ren {d m n : Nat} (ρ : TRen m n) :
    (fun x => (TSub.inTruncSub (d := d) (n := n) x).tren (TRen.lift ρ)) =
    (fun x => TSub.inTruncSub (d := d) (n := m) (TRen.lift ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.inTruncSub_lift {d m n : Nat} (γ : TSub d m n) :
    TSub.comp (TSub.lift γ) TSub.inTruncSub = TSub.comp TSub.inTruncSub (TSub.lift γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  change (γ j).tren TRen.shift = ((γ j).tren TRen.shift).tsubst TSub.inTruncSub
  rw [Tm.tsubst_tren]
  have h : (fun z : Fin m => TSub.inTruncSub (d := d) (n := m) (TRen.shift z)) = TSub.ofRen TRen.shift := by
    funext z; rfl
  rw [h, Tm.tsubst_ofRen]

theorem Ty.inTruncSub_dsubst {k d n : Nat} (σ : DSub k d) (C : Ty d (n + 1)) :
    (C.tsubst TSub.inTruncSub).dsubst σ = (C.dsubst σ).tsubst TSub.inTruncSub := by
  simp only [Ty.tsubst_dsubst_comm, TSub.inTruncSub_dsubst]

theorem Ty.inTruncSub_tren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.inTruncSub).tren (TRen.lift ρ) =
      (C.tren (TRen.lift ρ)).tsubst TSub.inTruncSub := by
  simp only [Ty.tren_tsubst, Ty.tsubst_tren, TSub.inTruncSub_ren]

theorem Ty.inTruncSub_tsubst {d m n : Nat} (γ : TSub d m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.inTruncSub).tsubst (TSub.lift γ) =
      (C.tsubst (TSub.lift γ)).tsubst TSub.inTruncSub := by
  simp only [Ty.tsubst_comp, TSub.inTruncSub_lift]

theorem Ty.inTruncSub_tsubst1 {d n : Nat} (C : Ty d (n + 1)) (a : Tm d n) :
    (C.tsubst TSub.inTruncSub).tsubst1 a = C.tsubst1 (.inTrunc a) := by
  simp only [Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.truncSquash_dsubst_lift {k d n : Nat} (σ : DSub k d) :
    TSub.dsubst (DSub.lift σ) (TSub.truncSquash (d := d) (n := n)) = TSub.truncSquash := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.truncSquash_ren {d m n : Nat} (ρ : TRen m n) :
    (fun x => (TSub.truncSquash (d := d) (n := n) x).tren (TRen.lift (TRen.lift3 ρ))) =
    (fun x => TSub.truncSquash (d := d) (n := m) (TRen.lift ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.truncSquash_lift {d m n : Nat} (γ : TSub (d + 1) m n) :
    TSub.comp (TSub.lift (TSub.lift3 γ)) TSub.truncSquash =
      TSub.comp TSub.truncSquash (TSub.lift γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  change (((((γ j).tren TRen.shift).tren TRen.shift).tren TRen.shift).tren TRen.shift) =
    ((γ j).tren TRen.shift).tsubst TSub.truncSquash
  rw [Tm.tsubst_tren, Tm.tren_comp, Tm.tren_comp, Tm.tren_comp]
  have h : (fun z : Fin m => TSub.truncSquash (d := d) (n := m) (TRen.shift z)) =
      TSub.ofRen (TRen.comp (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) TRen.shift) := by
    funext z; rfl
  rw [h, Tm.tsubst_ofRen]

theorem truncSqTy_dsubst {k d n : Nat} (σ : DSub k d) (A : Ty d n) (C : Ty d (n + 1)) :
    (truncSqTy A C).dsubst σ = truncSqTy (A.dsubst σ) (C.dsubst σ) := by
  simp only [truncSqTy, Ty.dsubst, Ty.dsubst_tren_comm, Ty.tsubst_dsubst_comm,
    TSub.truncSquash_dsubst_lift, Ty.dshift_dsubst]
  rfl

theorem truncSqTy_tren {d m n : Nat} (ρ : TRen m n) (A : Ty d n) (C : Ty d (n + 1)) :
    (truncSqTy A C).tren ρ = truncSqTy (A.tren ρ) (C.tren (TRen.lift ρ)) := by
  have h1 : (A.tshift).tren (TRen.lift ρ) = (A.tren ρ).tshift := by
    simp only [Ty.tshift, Ty.tren_comp, TRen.shift_lift]
  have h2 : (C.tshift).tren (TRen.lift (TRen.lift ρ)) = (C.tren (TRen.lift ρ)).tshift := by
    simp only [Ty.tshift, Ty.tren_comp, TRen.shift_lift]
  have h3 : ((C.tren (TRen.lift TRen.shift)).tshift).tren (TRen.lift (TRen.lift (TRen.lift ρ))) =
      ((C.tren (TRen.lift ρ)).tren (TRen.lift TRen.shift)).tshift := by
    simp only [Ty.tshift, Ty.tren_comp]
    congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  have h4 : (C.dshift.tsubst TSub.truncSquash).tren (TRen.lift (TRen.lift (TRen.lift (TRen.lift ρ)))) =
      (C.tren (TRen.lift ρ)).dshift.tsubst TSub.truncSquash := by
    change (C.dshift.tsubst TSub.truncSquash).tren (TRen.lift (TRen.lift3 ρ)) = _
    rw [Ty.tren_tsubst, TSub.truncSquash_ren, ← Ty.tsubst_tren, ← Ty.dsubst_tren_comm]
  simp only [truncSqTy, Ty.tren, h1, h2, h3, h4]
  rfl

theorem truncSqTy_tsubst {d m n : Nat} (γ : TSub d m n) (A : Ty d n) (C : Ty d (n + 1)) :
    (truncSqTy A C).tsubst γ = truncSqTy (A.tsubst γ) (C.tsubst (TSub.lift γ)) := by
  have h1 : (A.tshift).tsubst (TSub.lift γ) = (A.tsubst γ).tshift := by
    simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_tsubst]; rfl
  have h2 : (C.tshift).tsubst (TSub.lift (TSub.lift γ)) = (C.tsubst (TSub.lift γ)).tshift := by
    simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_tsubst]; rfl
  have h3 : ((C.tren (TRen.lift TRen.shift)).tshift).tsubst (TSub.lift (TSub.lift (TSub.lift γ))) =
      ((C.tsubst (TSub.lift γ)).tren (TRen.lift TRen.shift)).tshift := by
    simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_tsubst]
    congr 1; funext x; refine Fin.cases rfl (fun j => ?_) x
    simp only [TSub.lift, TRen.lift, TRen.shift, Fin.cases_succ, Tm.tren_comp]; rfl
  have h4 : (C.dshift.tsubst TSub.truncSquash).tsubst (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ))))) =
      (C.tsubst (TSub.lift γ)).dshift.tsubst TSub.truncSquash := by
    have hL4 : TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ)))) =
        TSub.lift (TSub.lift3 (TSub.dshift γ)) := by
      rw [tsub_dshift_lift, tsub_dshift_lift, tsub_dshift_lift, tsub_dshift_lift]; rfl
    rw [hL4, Ty.tsubst_comp, TSub.truncSquash_lift, ← Ty.tsubst_comp, ← tsub_dshift_lift, ← Ty.dshift_tsubst]
  simp only [truncSqTy, Ty.tsubst, h1, h2, h3, h4]
  rfl

theorem truncRecSquashReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq x y : Tm d n) (r : Dim d) :
    (truncRecSquashReduct C f sq x y r).dsubst σ =
      truncRecSquashReduct (C.dsubst σ) (f.dsubst σ) (sq.dsubst σ) (x.dsubst σ) (y.dsubst σ) (r.subst σ) := rfl

theorem truncRecSquashReduct_tren {d m n : Nat} (ρ : TRen m n)
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq x y : Tm d n) (r : Dim d) :
    (truncRecSquashReduct C f sq x y r).tren ρ =
      truncRecSquashReduct (C.tren (TRen.lift ρ)) (f.tren (TRen.lift ρ))
        (sq.tren ρ) (x.tren ρ) (y.tren ρ) r := rfl

theorem truncRecSquashReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq x y : Tm d n) (r : Dim d) :
    (truncRecSquashReduct C f sq x y r).tsubst γ =
      truncRecSquashReduct (C.tsubst (TSub.lift γ)) (f.tsubst (TSub.lift γ))
        (sq.tsubst γ) (x.tsubst γ) (y.tsubst γ) r := rfl

theorem truncRecFhcomReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty d n) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (truncRecFhcomReduct A C f sq r r' φ t a).dsubst σ =
      truncRecFhcomReduct (A.dsubst σ) (C.dsubst σ) (f.dsubst σ) (sq.dsubst σ)
        (r.subst σ) (r'.subst σ) (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (a.dsubst σ) := by
  simp only [truncRecFhcomReduct, Tm.dsubst, Ty.tsubst1_dsubst, Ty.dshift_dsubst,
    fhcomFill_dsubst, Tm.dshift_dsubst]
  rfl

theorem truncRecFhcomReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty d n) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (truncRecFhcomReduct A C f sq r r' φ t a).tren ρ =
      truncRecFhcomReduct (A.tren ρ) (C.tren (TRen.lift ρ)) (f.tren (TRen.lift ρ)) (sq.tren ρ)
        r r' φ (t.tren ρ) (a.tren ρ) := by
  simp only [truncRecFhcomReduct, Tm.tren, Ty.tren, Ty.tsubst1_tren, Ty.dsubst_tren_comm,
    Tm.dsubst_tren_comm, fhcomFill_tren]

theorem truncRecFhcomReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty d n) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (truncRecFhcomReduct A C f sq r r' φ t a).tsubst γ =
      truncRecFhcomReduct (A.tsubst γ) (C.tsubst (TSub.lift γ)) (f.tsubst (TSub.lift γ))
        (sq.tsubst γ) r r' φ (t.tsubst (TSub.dshift γ)) (a.tsubst γ) := by
  simp only [truncRecFhcomReduct, Tm.tsubst, Ty.tsubst1_tsubst, fhcomFill_tsubst,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, Ty.tsubst]
  rw [← tsub_dshift_lift]
  rfl

theorem comTruncReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comTruncReduct A r r' φ u b).dsubst σ =
      comTruncReduct (A.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ) (φ.dsubst σ)
        (u.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  simp only [comTruncReduct, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.single_lift,
    DSub.lift_wk1, Dim.dshift_subst, Dim.subst_var]
  rfl

theorem comTruncReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comTruncReduct A r r' φ u b).tren ρ =
      comTruncReduct (A.tren ρ) r r' φ (u.tren ρ) (b.tren ρ) := by
  simp only [comTruncReduct, Tm.tren, Ty.tren, Ty.dsubst_tren_comm]

theorem comTruncReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comTruncReduct A r r' φ u b).tsubst γ =
      comTruncReduct (A.tsubst (TSub.dshift γ)) r r' φ (u.tsubst (TSub.dshift γ)) (b.tsubst γ) := by
  have hS : TSub.dsubst (DSub.single r') (TSub.dshift γ) = γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  simp only [comTruncReduct, Tm.tsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, hS,
    tsub_dsubst_wk1_dshift]

theorem coeTruncFhcomReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeTruncFhcomReduct A r r' s s' ψ v c).dsubst σ =
      coeTruncFhcomReduct (A.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ)
        (s.subst σ) (s'.subst σ) (ψ.dsubst σ) (v.dsubst (DSub.lift σ)) (c.dsubst σ) := by
  simp only [coeTruncFhcomReduct, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.single_lift,
    DSub.lift_wk1, Dim.dshift_subst]

theorem coeTruncFhcomReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeTruncFhcomReduct A r r' s s' ψ v c).tren ρ =
      coeTruncFhcomReduct (A.tren ρ) r r' s s' ψ (v.tren ρ) (c.tren ρ) := by
  simp only [coeTruncFhcomReduct, Tm.tren, Ty.tren, Ty.dsubst_tren_comm]

theorem coeTruncFhcomReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeTruncFhcomReduct A r r' s s' ψ v c).tsubst γ =
      coeTruncFhcomReduct (A.tsubst (TSub.dshift γ)) r r' s s' ψ (v.tsubst (TSub.dshift γ)) (c.tsubst γ) := by
  have hS : TSub.dsubst (DSub.single r') (TSub.dshift γ) = γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  simp only [coeTruncFhcomReduct, Tm.tsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, hS,
    tsub_dsubst_wk1_dshift]

/-! ## Fragment `F5c` Swan's `Id` Substitution & Reduct Lemmas -/

private theorem tsub_dshift_lift2 {d m n : Nat} (γ : TSub d m n) :
    TSub.dshift (TSub.lift2 γ) = TSub.lift2 (TSub.dshift γ) := by
  simp only [TSub.lift2, tsub_dshift_lift]

theorem Tm.reflId_dsubst {k d n : Nat} (σ : DSub k d) (a : Tm d n) :
    (Tm.reflId a).dsubst σ = Tm.reflId (a.dsubst σ) := by
  simp only [Tm.reflId, Tm.dsubst, Cof.ctop, Cof.dsubst, Dim.subst_zero, Tm.dshift_dsubst]

theorem Tm.reflId_tren {d m n : Nat} (ρ : TRen m n) (a : Tm d n) :
    (Tm.reflId a).tren ρ = Tm.reflId (a.tren ρ) := by
  simp only [Tm.reflId, Tm.tren, Tm.dshift, Tm.dsubst_tren_comm]

theorem Tm.reflId_tsubst {d m n : Nat} (γ : TSub d m n) (a : Tm d n) :
    (Tm.reflId a).tsubst γ = Tm.reflId (a.tsubst γ) := by
  simp only [Tm.reflId, Tm.tsubst, Tm.dshift_tsubst]

theorem comIdReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) :
    (comIdReduct A a0 a1 r r' φ u b).dsubst σ =
      comIdReduct (A.dsubst (DSub.lift σ)) (a0.dsubst (DSub.lift σ)) (a1.dsubst (DSub.lift σ))
        (r.subst σ) (r'.subst σ) (φ.dsubst σ) (u.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  simp only [comIdReduct, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, DSub.single_lift,
    DSub.lift_wk1, Dim.dshift_subst, Dim.subst_var]
  rfl

theorem comIdReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) :
    (comIdReduct A a0 a1 r r' φ u b).tren ρ =
      comIdReduct (A.tren ρ) (a0.tren ρ) (a1.tren ρ) r r' φ (u.tren ρ) (b.tren ρ) := by
  simp only [comIdReduct, Tm.tren, Ty.tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem comIdReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) :
    (comIdReduct A a0 a1 r r' φ u b).tsubst γ =
      comIdReduct (A.tsubst (TSub.dshift γ)) (a0.tsubst (TSub.dshift γ)) (a1.tsubst (TSub.dshift γ))
        r r' φ (u.tsubst (TSub.dshift γ)) (b.tsubst γ) := by
  have hS : TSub.dsubst (DSub.single r') (TSub.dshift γ) = γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  simp only [comIdReduct, Tm.tsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, hS,
    tsub_dsubst_wk1_dshift]

theorem coeIdIdInReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (p : Tm d n) :
    (coeIdIdInReduct A a0 a1 r r' φ p).dsubst σ =
      coeIdIdInReduct (A.dsubst (DSub.lift σ)) (a0.dsubst (DSub.lift σ)) (a1.dsubst (DSub.lift σ))
        (r.subst σ) (r'.subst σ) (φ.dsubst σ) (p.dsubst σ) := by
  simp only [coeIdIdInReduct, Tm.dsubst, Cof.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
    DSub.lift_wk1, Dim.dshift_subst, Dim.subst_zero, Dim.subst_one, Dim.subst_var]
  rfl

theorem coeIdIdInReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (p : Tm d n) :
    (coeIdIdInReduct A a0 a1 r r' φ p).tren ρ =
      coeIdIdInReduct (A.tren ρ) (a0.tren ρ) (a1.tren ρ) r r' φ (p.tren ρ) := by
  simp only [coeIdIdInReduct, Tm.tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem coeIdIdInReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (p : Tm d n) :
    (coeIdIdInReduct A a0 a1 r r' φ p).tsubst γ =
      coeIdIdInReduct (A.tsubst (TSub.dshift γ)) (a0.tsubst (TSub.dshift γ)) (a1.tsubst (TSub.dshift γ))
        r r' φ (p.tsubst γ) := by
  simp only [coeIdIdInReduct, Tm.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
    tsub_dsubst_wk1_dshift]
  rfl

theorem coeIdFhcomReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c).dsubst σ =
      coeIdFhcomReduct (A.dsubst (DSub.lift σ)) (a0.dsubst (DSub.lift σ)) (a1.dsubst (DSub.lift σ))
        (r.subst σ) (r'.subst σ) (s.subst σ) (s'.subst σ) (ψ.dsubst σ)
        (v.dsubst (DSub.lift σ)) (c.dsubst σ) := by
  simp only [coeIdFhcomReduct, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, DSub.single_lift,
    DSub.lift_wk1, Dim.dshift_subst]

theorem coeIdFhcomReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c).tren ρ =
      coeIdFhcomReduct (A.tren ρ) (a0.tren ρ) (a1.tren ρ) r r' s s' ψ (v.tren ρ) (c.tren ρ) := by
  simp only [coeIdFhcomReduct, Tm.tren, Ty.tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem coeIdFhcomReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c).tsubst γ =
      coeIdFhcomReduct (A.tsubst (TSub.dshift γ)) (a0.tsubst (TSub.dshift γ)) (a1.tsubst (TSub.dshift γ))
        r r' s s' ψ (v.tsubst (TSub.dshift γ)) (c.tsubst γ) := by
  have hS : TSub.dsubst (DSub.single r') (TSub.dshift γ) = γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  simp only [coeIdFhcomReduct, Tm.tsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, hS,
    tsub_dsubst_wk1_dshift]

theorem idRecIdInReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) :
    (idRecIdInReduct A a0 C dTerm φ p).dsubst σ =
      idRecIdInReduct (A.dsubst σ) (a0.dsubst σ) (C.dsubst σ) (dTerm.dsubst σ)
        (φ.dsubst σ) (p.dsubst σ) := by
  unfold idRecIdInReduct
  have h1 : ∀ (φ_i : Cof (d + 1)) (h : Tm (d + 2) n),
      (Tm.com (C.dshift.tsubst2 (h.dsubst1 .one) (.idIn φ_i (.plam h))) .zero .one φ dTerm.dshift dTerm).dsubst σ =
      Tm.com ((C.dsubst σ).dshift.tsubst2 ((h.dsubst (DSub.lift (DSub.lift σ))).dsubst1 .one)
        (.idIn (φ_i.dsubst (DSub.lift σ)) (.plam (h.dsubst (DSub.lift (DSub.lift σ))))))
        .zero .one (φ.dsubst σ) (dTerm.dsubst σ).dshift (dTerm.dsubst σ) := by
    intro φ_i h
    simp only [Tm.dsubst, Ty.tsubst2_dsubst, Ty.dshift_dsubst, Tm.dsubst1_dsubst, Tm.dshift_dsubst,
      Dim.subst_zero, Dim.subst_one]
  rw [h1]
  congr 1
  simp only [Tm.dsubst, Cof.dsubst, Ty.dshift_dsubst, Tm.dshift_dsubst, Cof.dsubst_dshift,
    Dim.subst_zero, Dim.subst_one, Dim.subst_var]
  rfl

theorem idRecIdInReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) :
    (idRecIdInReduct A a0 C dTerm φ p).tren ρ =
      idRecIdInReduct (A.tren ρ) (a0.tren ρ) (C.tren (TRen.lift2 ρ)) (dTerm.tren ρ) φ (p.tren ρ) := by
  simp only [idRecIdInReduct, Tm.tren, Ty.tsubst2_tren, Tm.dsubst1_tren, Ty.dsubst_tren_comm,
    Tm.dsubst_tren_comm]

theorem idRecIdInReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) :
    (idRecIdInReduct A a0 C dTerm φ p).tsubst γ =
      idRecIdInReduct (A.tsubst γ) (a0.tsubst γ) (C.tsubst (TSub.lift2 γ)) (dTerm.tsubst γ)
        φ (p.tsubst γ) := by
  simp only [idRecIdInReduct, Tm.tsubst, Ty.tsubst2_tsubst, Ty.dshift_tsubst, Tm.dsubst1_tsubst,
    Tm.dshift_tsubst, tsub_dshift_lift2]

theorem idRecFhcomReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (idRecFhcomReduct A a0 a1 C dTerm r r' φ t a).dsubst σ =
      idRecFhcomReduct (A.dsubst σ) (a0.dsubst σ) (a1.dsubst σ) (C.dsubst σ) (dTerm.dsubst σ)
        (r.subst σ) (r'.subst σ) (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (a.dsubst σ) := by
  simp only [idRecFhcomReduct, Tm.dsubst, Ty.tsubst2_dsubst, Ty.dshift_dsubst,
    fhcomFill_dsubst, Tm.dshift_dsubst]
  rfl

theorem idRecFhcomReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (idRecFhcomReduct A a0 a1 C dTerm r r' φ t a).tren ρ =
      idRecFhcomReduct (A.tren ρ) (a0.tren ρ) (a1.tren ρ) (C.tren (TRen.lift2 ρ)) (dTerm.tren ρ)
        r r' φ (t.tren ρ) (a.tren ρ) := by
  simp only [idRecFhcomReduct, Tm.tren, Ty.tren, Ty.tsubst2_tren, Ty.dsubst_tren_comm,
    Tm.dsubst_tren_comm, fhcomFill_tren]

theorem idRecFhcomReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (idRecFhcomReduct A a0 a1 C dTerm r r' φ t a).tsubst γ =
      idRecFhcomReduct (A.tsubst γ) (a0.tsubst γ) (a1.tsubst γ) (C.tsubst (TSub.lift2 γ))
        (dTerm.tsubst γ) r r' φ (t.tsubst (TSub.dshift γ)) (a.tsubst γ) := by
  simp only [idRecFhcomReduct, Tm.tsubst, Ty.tsubst2_tsubst, fhcomFill_tsubst,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, Ty.tsubst]
  rw [← tsub_dshift_lift2]
  rfl

/-! ## Fragment `F6a` Set Quotient (`Quot A R`) Substitution & Reduct Lemmas -/

theorem TSub.quotInSub_dsubst {k d n : Nat} (σ : DSub k d) :
    TSub.dsubst σ (TSub.quotInSub (d := d) (n := n)) = TSub.quotInSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.quotInSub_ren {d m n : Nat} (ρ : TRen m n) :
    (fun x => (TSub.quotInSub (d := d) (n := n) x).tren (TRen.lift ρ)) =
    (fun x => TSub.quotInSub (d := d) (n := m) (TRen.lift ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.quotInSub_lift {d m n : Nat} (γ : TSub d m n) :
    TSub.comp (TSub.lift γ) TSub.quotInSub = TSub.comp TSub.quotInSub (TSub.lift γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  change (γ j).tren TRen.shift = ((γ j).tren TRen.shift).tsubst TSub.quotInSub
  rw [Tm.tsubst_tren]
  have h : (fun z : Fin m => TSub.quotInSub (d := d) (n := m) (TRen.shift z)) = TSub.ofRen TRen.shift := by
    funext z; rfl
  rw [h, Tm.tsubst_ofRen]

theorem Ty.quotInSub_dsubst {k d n : Nat} (σ : DSub k d) (C : Ty d (n + 1)) :
    (C.tsubst TSub.quotInSub).dsubst σ = (C.dsubst σ).tsubst TSub.quotInSub := by
  simp only [Ty.tsubst_dsubst_comm, TSub.quotInSub_dsubst]

theorem Ty.quotInSub_tren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.quotInSub).tren (TRen.lift ρ) =
      (C.tren (TRen.lift ρ)).tsubst TSub.quotInSub := by
  simp only [Ty.tren_tsubst, Ty.tsubst_tren, TSub.quotInSub_ren]

theorem Ty.quotInSub_tsubst {d m n : Nat} (γ : TSub d m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.quotInSub).tsubst (TSub.lift γ) =
      (C.tsubst (TSub.lift γ)).tsubst TSub.quotInSub := by
  simp only [Ty.tsubst_comp, TSub.quotInSub_lift]

theorem Ty.quotInSub_tsubst1 {d n : Nat} (C : Ty d (n + 1)) (a : Tm d n) :
    (C.tsubst TSub.quotInSub).tsubst1 a = C.tsubst1 (.quotIn a) := by
  simp only [Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x; refine Fin.cases rfl (fun _ => rfl) x

private theorem tsub_dsubst_wk1_lift2_dshift {d m n : Nat} (γ : TSub d m n) :
    TSub.dsubst DSub.wk1 (TSub.lift2 (TSub.dshift γ)) = TSub.lift2 (TSub.dshift (TSub.dshift γ)) := by
  rw [TSub.dsubst_lift2, tsub_dsubst_wk1_dshift]

theorem TSub.quotEqSub_dsubst_lift {k d n : Nat} (σ : DSub k d) :
    TSub.dsubst (DSub.lift σ) (TSub.quotEqSub (d := d) (n := n)) = TSub.quotEqSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.quotEqSub_ren {d m n : Nat} (ρ : TRen m n) :
    (fun x => (TSub.quotEqSub (d := d) (n := n) x).tren (TRen.lift3 ρ)) =
    (fun x => TSub.quotEqSub (d := d) (n := m) (TRen.lift ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.quotEqSub_lift {d m n : Nat} (γ : TSub (d + 1) m n) :
    TSub.comp (TSub.lift3 γ) TSub.quotEqSub = TSub.comp TSub.quotEqSub (TSub.lift γ) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  change (((γ j).tren TRen.shift).tren TRen.shift).tren TRen.shift =
    ((γ j).tren TRen.shift).tsubst TSub.quotEqSub
  rw [Tm.tsubst_tren, Tm.tren_comp, Tm.tren_comp]
  have h : (fun z : Fin m => TSub.quotEqSub (d := d) (n := m) (TRen.shift z)) =
      TSub.ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) := by
    funext z; rfl
  rw [h, Tm.tsubst_ofRen]

theorem quotEqTy_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) :
    (quotEqTy A R C f).dsubst σ =
      quotEqTy (A.dsubst σ) (R.dsubst σ) (C.dsubst σ) (f.dsubst σ) := by
  simp only [quotEqTy, Ty.dsubst, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm,
    Ty.tsubst_dsubst_comm, TSub.quotEqSub_dsubst_lift, Ty.dshift_dsubst]

theorem quotEqTy_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) :
    (quotEqTy A R C f).tren ρ =
      quotEqTy (A.tren ρ) (R.tren (TRen.lift2 ρ)) (C.tren (TRen.lift ρ)) (f.tren (TRen.lift ρ)) := by
  have hA : (A.tshift).tren (TRen.lift ρ) = (A.tren ρ).tshift := by
    simp only [Ty.tshift, Ty.tren_comp, TRen.shift_lift]
  have hL : (f.tren TRen.quotEqL).tren (TRen.lift3 ρ) = (f.tren (TRen.lift ρ)).tren TRen.quotEqL := by
    simp only [Tm.tren_comp]; congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  have hR : (f.tren TRen.quotEqR).tren (TRen.lift3 ρ) = (f.tren (TRen.lift ρ)).tren TRen.quotEqR := by
    simp only [Tm.tren_comp]; congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  have hC : (C.dshift.tsubst TSub.quotEqSub).tren (TRen.lift3 ρ) =
      (C.tren (TRen.lift ρ)).dshift.tsubst TSub.quotEqSub := by
    rw [Ty.tren_tsubst, TSub.quotEqSub_ren, ← Ty.tsubst_tren, ← Ty.dsubst_tren_comm]
  change Ty.pi (A.tren ρ) (Ty.pi ((A.tshift).tren (TRen.lift ρ))
    (Ty.pi (R.tren (TRen.lift2 ρ))
      (Ty.pathP ((C.dshift.tsubst TSub.quotEqSub).tren (TRen.lift3 ρ))
        ((f.tren TRen.quotEqL).tren (TRen.lift3 ρ))
        ((f.tren TRen.quotEqR).tren (TRen.lift3 ρ))))) = _
  rw [hA, hC, hL, hR]; rfl

theorem quotEqTy_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) :
    (quotEqTy A R C f).tsubst γ =
      quotEqTy (A.tsubst γ) (R.tsubst (TSub.lift2 γ)) (C.tsubst (TSub.lift γ)) (f.tsubst (TSub.lift γ)) := by
  have hA : (A.tshift).tsubst (TSub.lift γ) = (A.tsubst γ).tshift := by
    simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_tsubst]; rfl
  have hL : (f.tren TRen.quotEqL).tsubst (TSub.lift3 γ) = (f.tsubst (TSub.lift γ)).tren TRen.quotEqL := by
    rw [Tm.tsubst_tren, Tm.tren_tsubst]; congr 1; funext x; refine Fin.cases rfl (fun j => ?_) x
    simp only [TSub.lift3, TSub.lift2, TSub.lift, TRen.quotEqL, Fin.cases_succ, Tm.tren_comp]; rfl
  have hR : (f.tren TRen.quotEqR).tsubst (TSub.lift3 γ) = (f.tsubst (TSub.lift γ)).tren TRen.quotEqR := by
    rw [Tm.tsubst_tren, Tm.tren_tsubst]; congr 1; funext x; refine Fin.cases rfl (fun j => ?_) x
    simp only [TSub.lift3, TSub.lift2, TSub.lift, TRen.quotEqR, Fin.cases_succ, Tm.tren_comp]; rfl
  have hC : (C.dshift.tsubst TSub.quotEqSub).tsubst (TSub.dshift (TSub.lift3 γ)) =
      (C.tsubst (TSub.lift γ)).dshift.tsubst TSub.quotEqSub := by
    have hL3 : TSub.dshift (TSub.lift3 γ) = TSub.lift3 (TSub.dshift γ) := by
      simp only [TSub.lift3, tsub_dshift_lift, tsub_dshift_lift2]
    rw [hL3, Ty.tsubst_comp, TSub.quotEqSub_lift, ← Ty.tsubst_comp, ← tsub_dshift_lift, ← Ty.dshift_tsubst]
  change Ty.pi (A.tsubst γ) (Ty.pi ((A.tshift).tsubst (TSub.lift γ))
    (Ty.pi (R.tsubst (TSub.lift2 γ))
      (Ty.pathP ((C.dshift.tsubst TSub.quotEqSub).tsubst (TSub.dshift (TSub.lift3 γ)))
        ((f.tren TRen.quotEqL).tsubst (TSub.lift3 γ))
        ((f.tren TRen.quotEqR).tsubst (TSub.lift3 γ))))) = _
  rw [hA, hC, hL, hR]; rfl

theorem TSub.quotSetP_dsubst_lift {k d n : Nat} (σ : DSub k d) :
    TSub.dsubst (DSub.lift σ) (TSub.quotSetP (d := d) (n := n)) = TSub.quotSetP := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.quotSetQ_dsubst_lift {k d n : Nat} (σ : DSub k d) :
    TSub.dsubst (DSub.lift σ) (TSub.quotSetQ (d := d) (n := n)) = TSub.quotSetQ := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.quotTruncSub_dsubst_lift2 {k d n : Nat} (σ : DSub k d) :
    TSub.dsubst (DSub.lift (DSub.lift σ)) (TSub.quotTruncSub (d := d) (n := n)) = TSub.quotTruncSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem quotSetTy_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) :
    (quotSetTy A R C).dsubst σ = quotSetTy (A.dsubst σ) (R.dsubst σ) (C.dsubst σ) := by
  simp only [quotSetTy, Ty.dsubst, Ty.dsubst_tren_comm, Ty.tsubst_dsubst_comm,
    TSub.quotSetP_dsubst_lift, TSub.quotSetQ_dsubst_lift, TSub.quotTruncSub_dsubst_lift2,
    Ty.dshift_dsubst]
  rfl

theorem quotSetTy_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) :
    (quotSetTy A R C).tren ρ =
      quotSetTy (A.tren ρ) (R.tren (TRen.lift2 ρ)) (C.tren (TRen.lift ρ)) := by
  let Q := Ty.quot A R
  let Q' := Ty.quot (A.tren ρ) (R.tren (TRen.lift2 ρ))
  have hQ : Q.tren ρ = Q' := rfl
  have h1 : Q.tshift.tren (TRen.lift ρ) = Q'.tshift := by
    rw [Ty.tshift, Ty.tren_comp, TRen.shift_lift, ← hQ, Ty.tshift, Ty.tren_comp]
  have h2 : (Q.dshift.tren TRen.shift2).tren (TRen.lift (TRen.lift ρ)) = Q'.dshift.tren TRen.shift2 := by
    simp only [Ty.dshift, ← hQ, Ty.dsubst_tren_comm, Ty.tren_comp]; congr 1
  have h3 : (Q.dshift.tren TRen.shift3).tren (TRen.lift (TRen.lift (TRen.lift ρ))) = Q'.dshift.tren TRen.shift3 := by
    simp only [Ty.dshift, ← hQ, Ty.dsubst_tren_comm, Ty.tren_comp]; congr 1
  have h4 : (C.tren TRen.quotSetX).tren (TRen.lift (TRen.lift (TRen.lift (TRen.lift ρ)))) = (C.tren (TRen.lift ρ)).tren TRen.quotSetX := by
    simp only [Ty.tren_comp]; congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  have h5 : (C.tren TRen.quotSetY).tren (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift ρ))))) =
      (C.tren (TRen.lift ρ)).tren TRen.quotSetY := by
    simp only [Ty.tren_comp]; congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  have h6 : (C.dshift.tsubst TSub.quotSetP).tren (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift ρ)))))) =
      (C.tren (TRen.lift ρ)).dshift.tsubst TSub.quotSetP := by
    simp only [Ty.dshift, Ty.tren_tsubst, Ty.dsubst_tren_comm, Ty.tsubst_tren]
    congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  have h7 : (C.dshift.tsubst TSub.quotSetQ).tren (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift ρ))))))) =
      (C.tren (TRen.lift ρ)).dshift.tsubst TSub.quotSetQ := by
    simp only [Ty.dshift, Ty.tren_tsubst, Ty.dsubst_tren_comm, Ty.tsubst_tren]
    congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  have h8 : (C.dshift.dshift.tsubst TSub.quotTruncSub).tren (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift ρ)))))))) =
      (C.tren (TRen.lift ρ)).dshift.dshift.tsubst TSub.quotTruncSub := by
    simp only [Ty.dshift, Ty.tren_tsubst, Ty.dsubst_tren_comm, Ty.tsubst_tren]
    congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  unfold quotSetTy
  show Ty.pi (Q.tren ρ) (Ty.pi (Q.tshift.tren (TRen.lift ρ))
    (Ty.pi (Ty.pathP ((Q.dshift.tren TRen.shift2).tren (TRen.lift (TRen.lift ρ))) (.var 1) (.var 0))
      (Ty.pi (Ty.pathP ((Q.dshift.tren TRen.shift3).tren (TRen.lift (TRen.lift (TRen.lift ρ)))) (.var 2) (.var 1))
        (Ty.pi ((C.tren TRen.quotSetX).tren (TRen.lift (TRen.lift (TRen.lift (TRen.lift ρ)))))
          (Ty.pi ((C.tren TRen.quotSetY).tren (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift ρ))))))
            (Ty.pi (Ty.pathP ((C.dshift.tsubst TSub.quotSetP).tren (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift ρ))))))) (.var 1) (.var 0))
              (Ty.pi (Ty.pathP ((C.dshift.tsubst TSub.quotSetQ).tren (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift ρ)))))))) (.var 2) (.var 1))
                (Ty.pathP (Ty.pathP ((C.dshift.dshift.tsubst TSub.quotTruncSub).tren (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift (TRen.lift ρ))))))))) (.var 3) (.var 2)) (.var 1) (.var 0))))))))) = _
  rw [hQ, h1, h2, h3, h4, h5, h6, h7, h8]

theorem quotSetTy_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) :
    (quotSetTy A R C).tsubst γ =
      quotSetTy (A.tsubst γ) (R.tsubst (TSub.lift2 γ)) (C.tsubst (TSub.lift γ)) := by
  let Q := Ty.quot A R
  let Q' := Ty.quot (A.tsubst γ) (R.tsubst (TSub.lift2 γ))
  have hQ : Q.tsubst γ = Q' := rfl
  have h1 : Q.tshift.tsubst (TSub.lift γ) = Q'.tshift := by
    rw [Ty.tshift, Ty.tsubst_tren, ← hQ, Ty.tshift, Ty.tren_tsubst]; rfl
  have h2 : (Q.dshift.tren TRen.shift2).tsubst (TSub.dshift (TSub.lift (TSub.lift γ))) = Q'.dshift.tren TRen.shift2 := by
    have hL2 : TSub.dshift (TSub.lift (TSub.lift γ)) = TSub.lift (TSub.lift (TSub.dshift γ)) := by
      simp only [tsub_dshift_lift]
    rw [hL2, Ty.tsubst_tren, ← hQ, Ty.dshift_tsubst, Ty.tren_tsubst]
    congr 1; funext j; simp only [TSub.lift, TRen.shift2, Fin.cases_succ, Tm.tren_comp]; rfl
  have h3 : (Q.dshift.tren TRen.shift3).tsubst (TSub.dshift (TSub.lift (TSub.lift (TSub.lift γ)))) = Q'.dshift.tren TRen.shift3 := by
    have hL3 : TSub.dshift (TSub.lift (TSub.lift (TSub.lift γ))) = TSub.lift (TSub.lift (TSub.lift (TSub.dshift γ))) := by
      simp only [tsub_dshift_lift]
    rw [hL3, Ty.tsubst_tren, ← hQ, Ty.dshift_tsubst, Ty.tren_tsubst]
    congr 1; funext j; simp only [TSub.lift, TRen.shift3, Fin.cases_succ, Tm.tren_comp]; rfl
  have h4 : (C.tren TRen.quotSetX).tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ)))) =
      (C.tsubst (TSub.lift γ)).tren TRen.quotSetX := by
    rw [Ty.tsubst_tren, Ty.tren_tsubst]; congr 1; funext x; refine Fin.cases rfl (fun j => ?_) x
    simp only [TSub.lift, TRen.quotSetX, Fin.cases_succ, Tm.tren_comp]; rfl
  have h5 : (C.tren TRen.quotSetY).tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ))))) =
      (C.tsubst (TSub.lift γ)).tren TRen.quotSetY := by
    rw [Ty.tsubst_tren, Ty.tren_tsubst]; congr 1; funext x; refine Fin.cases rfl (fun j => ?_) x
    simp only [TSub.lift, TRen.quotSetY, Fin.cases_succ, Tm.tren_comp]; rfl
  have h6 : (C.dshift.tsubst TSub.quotSetP).tsubst (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ))))))) =
      (C.tsubst (TSub.lift γ)).dshift.tsubst TSub.quotSetP := by
    have hL6 : TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ)))))) =
        TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.dshift γ)))))) := by
      simp only [tsub_dshift_lift]
    rw [hL6, Ty.tsubst_comp, Ty.dshift_tsubst, Ty.tsubst_comp]
    congr 1; funext x; refine Fin.cases ?_ (fun j => ?_) x
    · rfl
    · simp only [TSub.comp, tsub_dshift_lift, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
      have hs : (fun z : Fin m => TSub.quotSetP (d := d) (n := m) (TRen.shift z)) =
          TSub.ofRen (fun z => z.succ.succ.succ.succ.succ.succ) := by funext z; rfl
      rw [hs, Tm.tsubst_ofRen]
      simp only [TSub.quotSetP, Fin.cases_succ, Tm.tsubst, TSub.lift, Tm.tren_comp]; rfl
  have h7 : (C.dshift.tsubst TSub.quotSetQ).tsubst (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ)))))))) =
      (C.tsubst (TSub.lift γ)).dshift.tsubst TSub.quotSetQ := by
    have hL7 : TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ))))))) =
        TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.dshift γ))))))) := by
      simp only [tsub_dshift_lift]
    rw [hL7, Ty.tsubst_comp, Ty.dshift_tsubst, Ty.tsubst_comp]
    congr 1; funext x; refine Fin.cases ?_ (fun j => ?_) x
    · rfl
    · simp only [TSub.comp, tsub_dshift_lift, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
      have hs : (fun z : Fin m => TSub.quotSetQ (d := d) (n := m) (TRen.shift z)) =
          TSub.ofRen (fun z => z.succ.succ.succ.succ.succ.succ.succ) := by funext z; rfl
      rw [hs, Tm.tsubst_ofRen]
      simp only [TSub.quotSetQ, Fin.cases_succ, Tm.tsubst, TSub.lift, Tm.tren_comp]; rfl
  have h8 : (C.dshift.dshift.tsubst TSub.quotTruncSub).tsubst (TSub.dshift (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ)))))))))) =
      (C.tsubst (TSub.lift γ)).dshift.dshift.tsubst TSub.quotTruncSub := by
    have hL8 : TSub.dshift (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ))))))))) =
        TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.dshift (TSub.dshift γ))))))))) := by
      simp only [tsub_dshift_lift]
    rw [hL8, Ty.tsubst_comp, Ty.dshift_tsubst, Ty.dshift_tsubst, Ty.tsubst_comp]
    congr 1; funext x; refine Fin.cases ?_ (fun j => ?_) x
    · rfl
    · simp only [TSub.comp, tsub_dshift_lift, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
      have hs : (fun z : Fin m => TSub.quotTruncSub (d := d) (n := m) (TRen.shift z)) =
          TSub.ofRen (fun z => z.succ.succ.succ.succ.succ.succ.succ.succ) := by funext z; rfl
      rw [hs, Tm.tsubst_ofRen]
      simp only [TSub.quotTruncSub, Fin.cases_succ, Tm.tsubst, TSub.lift, Tm.tren_comp]; rfl
  unfold quotSetTy
  show Ty.pi (Q.tsubst γ) (Ty.pi (Q.tshift.tsubst (TSub.lift γ))
    (Ty.pi (Ty.pathP ((Q.dshift.tren TRen.shift2).tsubst (TSub.dshift (TSub.lift (TSub.lift γ)))) (.var 1) (.var 0))
      (Ty.pi (Ty.pathP ((Q.dshift.tren TRen.shift3).tsubst (TSub.dshift (TSub.lift (TSub.lift (TSub.lift γ))))) (.var 2) (.var 1))
        (Ty.pi ((C.tren TRen.quotSetX).tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ)))))
          (Ty.pi ((C.tren TRen.quotSetY).tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ))))))
            (Ty.pi (Ty.pathP ((C.dshift.tsubst TSub.quotSetP).tsubst (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ)))))))) (.var 1) (.var 0))
              (Ty.pi (Ty.pathP ((C.dshift.tsubst TSub.quotSetQ).tsubst (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ))))))))) (.var 2) (.var 1))
                (Ty.pathP (Ty.pathP ((C.dshift.dshift.tsubst TSub.quotTruncSub).tsubst (TSub.dshift (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift γ))))))))))) (.var 3) (.var 2)) (.var 1) (.var 0))))))))) = _
  rw [hQ, h1, h2, h3, h4, h5, h6, h7, h8]

theorem quotRecEqReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (eq a0 a1 rel : Tm d n) (r : Dim d) :
    (quotRecEqReduct eq a0 a1 rel r).dsubst σ =
      quotRecEqReduct (eq.dsubst σ) (a0.dsubst σ) (a1.dsubst σ) (rel.dsubst σ) (r.subst σ) := rfl

theorem quotRecEqReduct_tren {d m n : Nat} (ρ : TRen m n)
    (eq a0 a1 rel : Tm d n) (r : Dim d) :
    (quotRecEqReduct eq a0 a1 rel r).tren ρ =
      quotRecEqReduct (eq.tren ρ) (a0.tren ρ) (a1.tren ρ) (rel.tren ρ) r := rfl

theorem quotRecEqReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (eq a0 a1 rel : Tm d n) (r : Dim d) :
    (quotRecEqReduct eq a0 a1 rel r).tsubst γ =
      quotRecEqReduct (eq.tsubst γ) (a0.tsubst γ) (a1.tsubst γ) (rel.tsubst γ) r := rfl

theorem quotRecTruncReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d) :
    (quotRecTruncReduct C f eq tr x y p q r s).dsubst σ =
      quotRecTruncReduct (C.dsubst σ) (f.dsubst σ) (eq.dsubst σ) (tr.dsubst σ)
        (x.dsubst σ) (y.dsubst σ) (p.dsubst σ) (q.dsubst σ) (r.subst σ) (s.subst σ) := by
  simp only [quotRecTruncReduct, Tm.dsubst, Ty.dshift_dsubst, Tm.dshift_dsubst, Dim.subst_var]
  rfl

theorem quotRecTruncReduct_tren {d m n : Nat} (ρ : TRen m n)
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d) :
    (quotRecTruncReduct C f eq tr x y p q r s).tren ρ =
      quotRecTruncReduct (C.tren (TRen.lift ρ)) (f.tren (TRen.lift ρ)) (eq.tren ρ) (tr.tren ρ)
        (x.tren ρ) (y.tren ρ) (p.tren ρ) (q.tren ρ) r s := by
  simp only [quotRecTruncReduct, Tm.tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem quotRecTruncReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d) :
    (quotRecTruncReduct C f eq tr x y p q r s).tsubst γ =
      quotRecTruncReduct (C.tsubst (TSub.lift γ)) (f.tsubst (TSub.lift γ)) (eq.tsubst γ) (tr.tsubst γ)
        (x.tsubst γ) (y.tsubst γ) (p.tsubst γ) (q.tsubst γ) r s := by
  simp only [quotRecTruncReduct, Tm.tsubst, Ty.dshift_tsubst, Tm.dshift_tsubst, tsub_dshift_lift]

theorem quotRecFhcomReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (quotRecFhcomReduct A R C f eq tr r r' φ t a).dsubst σ =
      quotRecFhcomReduct (A.dsubst σ) (R.dsubst σ) (C.dsubst σ) (f.dsubst σ)
        (eq.dsubst σ) (tr.dsubst σ) (r.subst σ) (r'.subst σ) (φ.dsubst σ)
        (t.dsubst (DSub.lift σ)) (a.dsubst σ) := by
  simp only [quotRecFhcomReduct, Tm.dsubst, Ty.tsubst1_dsubst, Ty.dshift_dsubst,
    fhcomFill_dsubst, Tm.dshift_dsubst]
  rfl

theorem quotRecFhcomReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (quotRecFhcomReduct A R C f eq tr r r' φ t a).tren ρ =
      quotRecFhcomReduct (A.tren ρ) (R.tren (TRen.lift2 ρ)) (C.tren (TRen.lift ρ))
        (f.tren (TRen.lift ρ)) (eq.tren ρ) (tr.tren ρ) r r' φ (t.tren ρ) (a.tren ρ) := by
  simp only [quotRecFhcomReduct, Tm.tren, Ty.tren, Ty.tsubst1_tren, Ty.dsubst_tren_comm,
    Tm.dsubst_tren_comm, fhcomFill_tren]

theorem quotRecFhcomReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (quotRecFhcomReduct A R C f eq tr r r' φ t a).tsubst γ =
      quotRecFhcomReduct (A.tsubst γ) (R.tsubst (TSub.lift2 γ)) (C.tsubst (TSub.lift γ))
        (f.tsubst (TSub.lift γ)) (eq.tsubst γ) (tr.tsubst γ) r r' φ
        (t.tsubst (TSub.dshift γ)) (a.tsubst γ) := by
  simp only [quotRecFhcomReduct, Tm.tsubst, Ty.tsubst1_tsubst, fhcomFill_tsubst,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, Ty.tsubst]
  rw [← tsub_dshift_lift]
  rfl

theorem coeQuotEqRLine_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n) :
    (coeQuotEqRLine A R r a0 a1).dsubst (DSub.lift σ) =
      coeQuotEqRLine (A.dsubst (DSub.lift σ)) (R.dsubst (DSub.lift σ)) (r.subst σ) (a0.dsubst σ) (a1.dsubst σ) := by
  simp only [coeQuotEqRLine, Tm.coe, Ty.tsubst2_dsubst, Tm.dsubst, Cof.dsubst,
    Ty.dsubst_comp, DSub.lift_wk1, Dim.dshift_subst, Dim.subst_var, Tm.dshift_dsubst]
  rfl

theorem coeQuotEqRLine_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n) :
    (coeQuotEqRLine A R r a0 a1).tren ρ =
      coeQuotEqRLine (A.tren ρ) (R.tren (TRen.lift2 ρ)) r (a0.tren ρ) (a1.tren ρ) := by
  simp only [coeQuotEqRLine, Tm.coe, Ty.tsubst2_tren, Tm.tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem coeQuotEqRLine_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n) :
    (coeQuotEqRLine A R r a0 a1).tsubst (TSub.dshift γ) =
      coeQuotEqRLine (A.tsubst (TSub.dshift γ)) (R.tsubst (TSub.lift2 (TSub.dshift γ))) r (a0.tsubst γ) (a1.tsubst γ) := by
  simp only [coeQuotEqRLine, Tm.coe, Ty.tsubst2_tsubst, Tm.tsubst, Ty.tsubst_dsubst_comm,
    tsub_dsubst_wk1_dshift, ← Tm.dshift_tsubst]

theorem coeQuotEqReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) :
    (coeQuotEqReduct A R r r' a0 a1 rel s).dsubst σ =
      coeQuotEqReduct (A.dsubst (DSub.lift σ)) (R.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ)
        (a0.dsubst σ) (a1.dsubst σ) (rel.dsubst σ) (s.subst σ) := by
  simp only [coeQuotEqReduct, Tm.coe, Tm.dsubst, Cof.cbot, Cof.dsubst, Dim.subst, coeQuotEqRLine_dsubst]

theorem coeQuotEqReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) :
    (coeQuotEqReduct A R r r' a0 a1 rel s).tren ρ =
      coeQuotEqReduct (A.tren ρ) (R.tren (TRen.lift2 ρ)) r r' (a0.tren ρ) (a1.tren ρ) (rel.tren ρ) s := by
  simp only [coeQuotEqReduct, Tm.coe, Tm.tren, coeQuotEqRLine_tren]

theorem coeQuotEqReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) :
    (coeQuotEqReduct A R r r' a0 a1 rel s).tsubst γ =
      coeQuotEqReduct (A.tsubst (TSub.dshift γ)) (R.tsubst (TSub.lift2 (TSub.dshift γ))) r r'
        (a0.tsubst γ) (a1.tsubst γ) (rel.tsubst γ) s := by
  simp only [coeQuotEqReduct, Tm.coe, Tm.tsubst, coeQuotEqRLine_tsubst]

theorem coeQuotTruncReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) :
    (coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst σ =
      coeQuotTruncReduct (A.dsubst (DSub.lift σ)) (R.dsubst (DSub.lift σ)) (t0.subst σ) (t1.subst σ)
        (x.dsubst σ) (y.dsubst σ) (p.dsubst σ) (q.dsubst σ) (r.subst σ) (s.subst σ) := by
  simp only [coeQuotTruncReduct, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_wk1,
    Dim.dshift_subst, Dim.subst_var, Tm.dshift_dsubst]
  rfl

theorem coeQuotTruncReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) :
    (coeQuotTruncReduct A R t0 t1 x y p q r s).tren ρ =
      coeQuotTruncReduct (A.tren ρ) (R.tren (TRen.lift2 ρ)) t0 t1
        (x.tren ρ) (y.tren ρ) (p.tren ρ) (q.tren ρ) r s := by
  simp only [coeQuotTruncReduct, Tm.tren, Ty.tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem coeQuotTruncReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) :
    (coeQuotTruncReduct A R t0 t1 x y p q r s).tsubst γ =
      coeQuotTruncReduct (A.tsubst (TSub.dshift γ)) (R.tsubst (TSub.lift2 (TSub.dshift γ))) t0 t1
        (x.tsubst γ) (y.tsubst γ) (p.tsubst γ) (q.tsubst γ) r s := by
  simp only [coeQuotTruncReduct, Tm.tsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, tsub_dsubst_wk1_dshift,
    tsub_dsubst_wk1_lift2_dshift, ← Tm.dshift_tsubst]

theorem comQuotReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comQuotReduct A R r r' φ u b).dsubst σ =
      comQuotReduct (A.dsubst (DSub.lift σ)) (R.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ)
        (φ.dsubst σ) (u.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  simp only [comQuotReduct, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.single_lift,
    DSub.lift_wk1, Dim.dshift_subst, Dim.subst_var]
  rfl

theorem comQuotReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comQuotReduct A R r r' φ u b).tren ρ =
      comQuotReduct (A.tren ρ) (R.tren (TRen.lift2 ρ)) r r' φ (u.tren ρ) (b.tren ρ) := by
  simp only [comQuotReduct, Tm.tren, Ty.tren, Ty.dsubst_tren_comm]

theorem comQuotReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comQuotReduct A R r r' φ u b).tsubst γ =
      comQuotReduct (A.tsubst (TSub.dshift γ)) (R.tsubst (TSub.lift2 (TSub.dshift γ))) r r' φ
        (u.tsubst (TSub.dshift γ)) (b.tsubst γ) := by
  have hS : TSub.dsubst (DSub.single r') (TSub.dshift γ) = γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  have hS2 : TSub.dsubst (DSub.single r') (TSub.lift2 (TSub.dshift γ)) = TSub.lift2 γ := by
    rw [TSub.dsubst_lift2, hS]
  simp only [comQuotReduct, Tm.tsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, hS, hS2,
    tsub_dsubst_wk1_dshift, tsub_dsubst_wk1_lift2_dshift]

theorem coeQuotFhcomReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coeQuotFhcomReduct A R r r' s s' ψ v c).dsubst σ =
      coeQuotFhcomReduct (A.dsubst (DSub.lift σ)) (R.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ)
        (s.subst σ) (s'.subst σ) (ψ.dsubst σ) (v.dsubst (DSub.lift σ)) (c.dsubst σ) := by
  simp only [coeQuotFhcomReduct, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.single_lift,
    DSub.lift_wk1, Dim.dshift_subst]

theorem coeQuotFhcomReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coeQuotFhcomReduct A R r r' s s' ψ v c).tren ρ =
      coeQuotFhcomReduct (A.tren ρ) (R.tren (TRen.lift2 ρ)) r r' s s' ψ (v.tren ρ) (c.tren ρ) := by
  simp only [coeQuotFhcomReduct, Tm.tren, Ty.tren, Ty.dsubst_tren_comm]

theorem coeQuotFhcomReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coeQuotFhcomReduct A R r r' s s' ψ v c).tsubst γ =
      coeQuotFhcomReduct (A.tsubst (TSub.dshift γ)) (R.tsubst (TSub.lift2 (TSub.dshift γ)))
        r r' s s' ψ (v.tsubst (TSub.dshift γ)) (c.tsubst γ) := by
  have hS : TSub.dsubst (DSub.single r') (TSub.dshift γ) = γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  have hS2 : TSub.dsubst (DSub.single r') (TSub.lift2 (TSub.dshift γ)) = TSub.lift2 γ := by
    rw [TSub.dsubst_lift2, hS]
  simp only [coeQuotFhcomReduct, Tm.tsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, hS, hS2,
    tsub_dsubst_wk1_dshift, tsub_dsubst_wk1_lift2_dshift]

/-! ### `F6b` Pushout Substitution & Reduct Commutation Laws -/

theorem TSub.inlPSub_dsubst {k d n : Nat} (σ : DSub k d) :
    TSub.dsubst σ (TSub.inlPSub (d := d) (n := n)) = TSub.inlPSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.inlPSub_ren {d m n : Nat} (ρ : TRen m n) :
    (fun x => (TSub.inlPSub (d := d) (n := n) x).tren (TRen.lift ρ)) =
    (fun x => TSub.inlPSub (d := d) (n := m) (TRen.lift ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.inlPSub_lift {d m n : Nat} (γ : TSub d m n) :
    TSub.comp (TSub.inlPSub (d := d) (n := m)) (TSub.lift γ) =
      TSub.comp (TSub.lift γ) TSub.inlPSub := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
  change Tm.tsubst (fun z : Fin m => TSub.inlPSub (TRen.shift z)) (γ j) = Tm.tren TRen.shift (γ j)
  have hs : (fun z : Fin m => TSub.inlPSub (d := d) (n := m) (TRen.shift z)) =
      TSub.ofRen TRen.shift := by funext z; rfl
  rw [hs, Tm.tsubst_ofRen]

theorem TSub.inrPSub_dsubst {k d n : Nat} (σ : DSub k d) :
    TSub.dsubst σ (TSub.inrPSub (d := d) (n := n)) = TSub.inrPSub := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.inrPSub_ren {d m n : Nat} (ρ : TRen m n) :
    (fun x => (TSub.inrPSub (d := d) (n := n) x).tren (TRen.lift ρ)) =
    (fun x => TSub.inrPSub (d := d) (n := m) (TRen.lift ρ x)) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.inrPSub_lift {d m n : Nat} (γ : TSub d m n) :
    TSub.comp (TSub.inrPSub (d := d) (n := m)) (TSub.lift γ) =
      TSub.comp (TSub.lift γ) TSub.inrPSub := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
  change Tm.tsubst (fun z : Fin m => TSub.inrPSub (TRen.shift z)) (γ j) = Tm.tren TRen.shift (γ j)
  have hs : (fun z : Fin m => TSub.inrPSub (d := d) (n := m) (TRen.shift z)) =
      TSub.ofRen TRen.shift := by funext z; rfl
  rw [hs, Tm.tsubst_ofRen]

theorem TSub.appVarSub_dsubst {k d n : Nat} (σ : DSub k d) (f : Tm d n) :
    TSub.dsubst σ (TSub.appVarSub f) = TSub.appVarSub (f.dsubst σ) := by
  funext x
  refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.dsubst, TSub.appVarSub, Fin.cases_zero, Tm.dsubst, Tm.tshift, Tm.dsubst_tren_comm]

theorem TSub.appVarSub_ren {d m n : Nat} (ρ : TRen m n) (f : Tm d n) :
    (fun x => (TSub.appVarSub f x).tren (TRen.lift ρ)) =
    (fun x => TSub.appVarSub (f.tren ρ) (TRen.lift ρ x)) := by
  funext x
  refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.appVarSub, TRen.lift, Fin.cases_zero, Tm.tren, Tm.tshift, Tm.tren_comp, TRen.shift_lift]

theorem TSub.appVarSub_lift {d m n : Nat} (γ : TSub d m n) (f : Tm d n) :
    TSub.comp (TSub.appVarSub (f.tsubst γ)) (TSub.lift γ) =
      TSub.comp (TSub.lift γ) (TSub.appVarSub f) := by
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.appVarSub, TSub.lift, Fin.cases_zero, Tm.tsubst,
      Tm.tshift, Tm.tsubst_tren, Tm.tren_tsubst]
    rfl
  · simp only [TSub.comp, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
    change Tm.tsubst (fun z : Fin m => TSub.appVarSub (f.tsubst γ) (TRen.shift z)) (γ j) =
      Tm.tren TRen.shift (γ j)
    have hs : (fun z : Fin m => TSub.appVarSub (f.tsubst γ) (TRen.shift z)) =
        TSub.ofRen TRen.shift := by funext z; rfl
    rw [hs, Tm.tsubst_ofRen]

theorem TSub.gluePSub_dsubst_lift {k d n : Nat} (σ : DSub k d) (f g : Tm d n) :
    TSub.dsubst (DSub.lift σ) (TSub.gluePSub f g) = TSub.gluePSub (f.dsubst σ) (g.dsubst σ) := by
  funext x
  refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.dsubst, TSub.gluePSub, Fin.cases_zero, Tm.dsubst, Tm.tshift, Tm.dshift,
    Tm.dsubst_tren_comm, Tm.dsubst_comp, DSub.shift_lift, Dim.subst_var]
  rfl

theorem TSub.gluePSub_ren {d m n : Nat} (ρ : TRen m n) (f g : Tm d n) :
    (fun x => (TSub.gluePSub f g x).tren (TRen.lift ρ)) =
    (fun x => TSub.gluePSub (f.tren ρ) (g.tren ρ) (TRen.lift ρ x)) := by
  funext x
  refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.gluePSub, TRen.lift, Fin.cases_zero, Tm.tren, Tm.tshift, Tm.dshift,
    Tm.dsubst_tren_comm, Tm.tren_comp, TRen.shift_lift]

theorem TSub.gluePSub_lift {d m n : Nat} (γ : TSub d m n) (f g : Tm d n) :
    TSub.comp (TSub.gluePSub (f.tsubst γ) (g.tsubst γ)) (TSub.lift (TSub.dshift γ)) =
      TSub.comp (TSub.lift (TSub.dshift γ)) (TSub.gluePSub f g) := by
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.gluePSub, TSub.lift, Fin.cases_zero, Tm.tsubst,
      Tm.tshift, Tm.dshift, Tm.tsubst_tren, Tm.tren_tsubst, Tm.dshift_tsubst]
    rfl
  · simp only [TSub.comp, TSub.lift, Fin.cases_succ, Tm.tsubst_tren]
    change Tm.tsubst (fun z : Fin m => TSub.gluePSub (f.tsubst γ) (g.tsubst γ) (TRen.shift z))
        (TSub.dshift γ j) = Tm.tren TRen.shift (TSub.dshift γ j)
    have hs : (fun z : Fin m => TSub.gluePSub (f.tsubst γ) (g.tsubst γ) (TRen.shift z)) =
        TSub.ofRen TRen.shift := by funext z; rfl
    rw [hs, Tm.tsubst_ofRen]

theorem pushoutRecFhcomReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A B C : Ty d n) (f g : Tm d n) (M : Ty d (n + 1)) (fl fr : Tm d (n + 1))
    (fg : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (pushoutRecFhcomReduct A B C f g M fl fr fg r r' φ t a).dsubst σ =
      pushoutRecFhcomReduct (A.dsubst σ) (B.dsubst σ) (C.dsubst σ) (f.dsubst σ) (g.dsubst σ)
        (M.dsubst σ) (fl.dsubst σ) (fr.dsubst σ) (fg.dsubst (DSub.lift σ))
        (r.subst σ) (r'.subst σ) (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (a.dsubst σ) := by
  simp only [pushoutRecFhcomReduct, Tm.dsubst, Ty.tsubst1_dsubst, Ty.dshift_dsubst,
    Tm.dsubst_comp, DSub.shift_lift, DSub.lift_wk1, fhcomFill_dsubst, Ty.dsubst]

theorem pushoutRecFhcomReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A B C : Ty d n) (f g : Tm d n) (M : Ty d (n + 1)) (fl fr : Tm d (n + 1))
    (fg : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (pushoutRecFhcomReduct A B C f g M fl fr fg r r' φ t a).tren ρ =
      pushoutRecFhcomReduct (A.tren ρ) (B.tren ρ) (C.tren ρ) (f.tren ρ) (g.tren ρ)
        (M.tren (TRen.lift ρ)) (fl.tren (TRen.lift ρ)) (fr.tren (TRen.lift ρ))
        (fg.tren (TRen.lift ρ)) r r' φ (t.tren ρ) (a.tren ρ) := by
  simp only [pushoutRecFhcomReduct, Tm.tren, Ty.tsubst1_tren, Ty.dsubst_tren_comm,
    Tm.dsubst_tren_comm, fhcomFill_tren, Ty.tren]

theorem pushoutRecFhcomReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A B C : Ty d n) (f g : Tm d n) (M : Ty d (n + 1)) (fl fr : Tm d (n + 1))
    (fg : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (pushoutRecFhcomReduct A B C f g M fl fr fg r r' φ t a).tsubst γ =
      pushoutRecFhcomReduct (A.tsubst γ) (B.tsubst γ) (C.tsubst γ) (f.tsubst γ) (g.tsubst γ)
        (M.tsubst (TSub.lift γ)) (fl.tsubst (TSub.lift γ)) (fr.tsubst (TSub.lift γ))
        (fg.tsubst (TSub.lift (TSub.dshift γ))) r r' φ (t.tsubst (TSub.dshift γ)) (a.tsubst γ) := by
  have hS : TSub.lift (TSub.dshift γ) = TSub.dsubst DSub.shift (TSub.lift γ) := by
    funext x
    refine Fin.cases rfl (fun j => ?_) x
    simp only [TSub.lift, TSub.dsubst, TSub.dshift, Fin.cases_succ, Tm.dsubst_tren_comm]
  have hL : TSub.lift (TSub.dshift (TSub.dshift γ)) =
      TSub.dsubst DSub.wk1 (TSub.lift (TSub.dshift γ)) := by
    funext x
    refine Fin.cases rfl (fun j => ?_) x
    simp only [TSub.lift, TSub.dsubst, TSub.dshift, Fin.cases_succ, Tm.dsubst_tren_comm, Tm.dsubst_comp]
    congr 2
  simp only [pushoutRecFhcomReduct, Tm.tsubst, Ty.tsubst1_tsubst, Ty.dshift, Tm.dshift,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, ← hS, ← hL, fhcomFill_tsubst, Ty.tsubst]

theorem coePushoutGlueReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (c : Tm d n) (s : Dim d) :
    (coePushoutGlueReduct A B C f g r r' c s).dsubst σ =
      coePushoutGlueReduct (A.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)) (C.dsubst (DSub.lift σ))
        (f.dsubst (DSub.lift σ)) (g.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ)
        (c.dsubst σ) (s.subst σ) := by
  simp only [coePushoutGlueReduct, Tm.coe, Tm.dsubst, Ty.dsubst, Cof.dsubst,
    Ty.dsubst_comp, Tm.dsubst_comp, DSub.single_lift, DSub.lift_wk1,
    Dim.dshift_subst, Dim.subst_var, Dim.subst_zero, Dim.subst_one]
  rfl

theorem coePushoutGlueReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (c : Tm d n) (s : Dim d) :
    (coePushoutGlueReduct A B C f g r r' c s).tren ρ =
      coePushoutGlueReduct (A.tren ρ) (B.tren ρ) (C.tren ρ) (f.tren ρ) (g.tren ρ)
        r r' (c.tren ρ) s := by
  simp only [coePushoutGlueReduct, Tm.coe, Tm.tren, Ty.tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem coePushoutGlueReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (c : Tm d n) (s : Dim d) :
    (coePushoutGlueReduct A B C f g r r' c s).tsubst γ =
      coePushoutGlueReduct (A.tsubst (TSub.dshift γ)) (B.tsubst (TSub.dshift γ)) (C.tsubst (TSub.dshift γ))
        (f.tsubst (TSub.dshift γ)) (g.tsubst (TSub.dshift γ)) r r' (c.tsubst γ) s := by
  have hS : TSub.dsubst (DSub.single r') (TSub.dshift γ) = γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  simp only [coePushoutGlueReduct, Tm.coe, Tm.tsubst, Ty.tsubst,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, hS, tsub_dsubst_wk1_dshift, ← Tm.dshift_tsubst]

theorem comPushoutReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) :
    (comPushoutReduct A B C f g r r' φ u b).dsubst σ =
      comPushoutReduct (A.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)) (C.dsubst (DSub.lift σ))
        (f.dsubst (DSub.lift σ)) (g.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ)
        (φ.dsubst σ) (u.dsubst (DSub.lift σ)) (b.dsubst σ) := by
  simp only [comPushoutReduct, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
    DSub.single_lift, DSub.lift_wk1, Dim.dshift_subst, Dim.subst_var]
  rfl

theorem comPushoutReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) :
    (comPushoutReduct A B C f g r r' φ u b).tren ρ =
      comPushoutReduct (A.tren ρ) (B.tren ρ) (C.tren ρ) (f.tren ρ) (g.tren ρ)
        r r' φ (u.tren ρ) (b.tren ρ) := by
  simp only [comPushoutReduct, Tm.tren, Ty.tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem comPushoutReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) :
    (comPushoutReduct A B C f g r r' φ u b).tsubst γ =
      comPushoutReduct (A.tsubst (TSub.dshift γ)) (B.tsubst (TSub.dshift γ)) (C.tsubst (TSub.dshift γ))
        (f.tsubst (TSub.dshift γ)) (g.tsubst (TSub.dshift γ)) r r' φ
        (u.tsubst (TSub.dshift γ)) (b.tsubst γ) := by
  have hS : TSub.dsubst (DSub.single r') (TSub.dshift γ) = γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  simp only [comPushoutReduct, Tm.tsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
    hS, tsub_dsubst_wk1_dshift]

theorem coePushoutFhcomReduct_dsubst {k d n : Nat} (σ : DSub k d)
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coePushoutFhcomReduct A B C f g r r' s s' ψ v c).dsubst σ =
      coePushoutFhcomReduct (A.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)) (C.dsubst (DSub.lift σ))
        (f.dsubst (DSub.lift σ)) (g.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ)
        (s.subst σ) (s'.subst σ) (ψ.dsubst σ) (v.dsubst (DSub.lift σ)) (c.dsubst σ) := by
  simp only [coePushoutFhcomReduct, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
    DSub.single_lift, DSub.lift_wk1, Dim.dshift_subst]

theorem coePushoutFhcomReduct_tren {d m n : Nat} (ρ : TRen m n)
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coePushoutFhcomReduct A B C f g r r' s s' ψ v c).tren ρ =
      coePushoutFhcomReduct (A.tren ρ) (B.tren ρ) (C.tren ρ) (f.tren ρ) (g.tren ρ)
        r r' s s' ψ (v.tren ρ) (c.tren ρ) := by
  simp only [coePushoutFhcomReduct, Tm.tren, Ty.tren, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm]

theorem coePushoutFhcomReduct_tsubst {d m n : Nat} (γ : TSub d m n)
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    (coePushoutFhcomReduct A B C f g r r' s s' ψ v c).tsubst γ =
      coePushoutFhcomReduct (A.tsubst (TSub.dshift γ)) (B.tsubst (TSub.dshift γ)) (C.tsubst (TSub.dshift γ))
        (f.tsubst (TSub.dshift γ)) (g.tsubst (TSub.dshift γ)) r r' s s' ψ
        (v.tsubst (TSub.dshift γ)) (c.tsubst γ) := by
  have hS : TSub.dsubst (DSub.single r') (TSub.dshift γ) = γ := by
    funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
  simp only [coePushoutFhcomReduct, Tm.tsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
    hS, tsub_dsubst_wk1_dshift]

end Feijoa.Syntax
