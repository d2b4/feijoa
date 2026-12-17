import Feijoa.Syntax.LvlSubst.Defs
import Feijoa.Syntax.Tick

/-!
# Counted level instantiation (`Feijoa.Syntax.LvlSubst.Counted`, issue #124)

`Tm.lsubstM`, the counted source of `Tm.lsubst`, which the extraction reducer applies to a
`defDecl` body when it unfolds a constant (issue #124, row 2). `Tm.lsubst ls` is `Tm.lmap` with the
map `fun i => ls.getD i .zero`, a closure; the counted source instead passes the list `ls` and looks
a level variable up in it with `lvlGetDM`. Ticks:
- `lvlGetDM ls i`: one per list cell walked, plus one, so at most `ls.length + 1`;
- `Lvl.lsubstM`: one per `Lvl` node, plus `lvlGetDM`'s at each level variable;
- `Lvl.listLsubstM`: one per list cell, plus `Lvl.lsubstM`'s for each level;
- `{Ty,Tm}.lsubstM`: one per `Ty` or `Tm` node, plus the levels' ticks.

`Tm.lsubstFast ls t` runs the source in `Id`, and `Tm.lsubstFast_eq` shows it is `t.lsubst ls`.
`Feijoa/Cost/LvlSubst.lean` proves each `Cost` run's value and count.
-/

namespace Feijoa.Syntax

/-- `ls.getD i .zero`'s counted source: one step per list cell walked, plus one. -/
@[specialize] def lvlGetDM {m : Type → Type} [Monad m] [MonadTick m] : List Lvl → Nat → m Lvl
  | [], _ => do MonadTick.tick; pure .zero
  | l :: _, 0 => do MonadTick.tick; pure l
  | _ :: ls, i + 1 => do MonadTick.tick; lvlGetDM ls i

/-- `Lvl.subst ls`'s counted source: one step per `Lvl` node, plus the lookups. -/
@[specialize] def Lvl.lsubstM {m : Type → Type} [Monad m] [MonadTick m] (ls : List Lvl) :
    Lvl → m Lvl
  | .zero => do MonadTick.tick; pure .zero
  | .succ l => do
      MonadTick.tick
      let l' ← l.lsubstM ls
      pure (.succ l')
  | .lmax a b => do
      MonadTick.tick
      let a' ← a.lsubstM ls
      let b' ← b.lsubstM ls
      pure (.lmax a' b')
  | .lvar i => do MonadTick.tick; lvlGetDM ls i

/-- `List.map (Lvl.subst ls)`'s counted source: one step per list cell, plus each level's. -/
@[specialize] def Lvl.listLsubstM {m : Type → Type} [Monad m] [MonadTick m] (ls : List Lvl) :
    List Lvl → m (List Lvl)
  | [] => do MonadTick.tick; pure []
  | l :: rest => do
      MonadTick.tick
      let l' ← l.lsubstM ls
      let rest' ← Lvl.listLsubstM ls rest
      pure (l' :: rest')

/-- The leaf part of `Ty.lsubstM`: the level of `U l`. -/
@[specialize] def TyLeaf.lsubstM {m : Type → Type} [Monad m] [MonadTick m] (ls : List Lvl) :
    TyLeaf → m TyLeaf
  | .u l => do let l' ← l.lsubstM ls; pure (.u l')
  | k => pure k

/-- The leaf part of `Tm.lsubstM`: the levels of the universe codes. -/
@[specialize] def TmLeaf.lsubstM {m : Type → Type} [Monad m] [MonadTick m] (ls : List Lvl) :
    TmLeaf → m TmLeaf
  | .cEmpty l => do let l' ← l.lsubstM ls; pure (.cEmpty l')
  | .cUnit l => do let l' ← l.lsubstM ls; pure (.cUnit l')
  | .cBool l => do let l' ← l.lsubstM ls; pure (.cBool l')
  | .cNat l => do let l' ← l.lsubstM ls; pure (.cNat l')
  | .cS1 l => do let l' ← l.lsubstM ls; pure (.cS1 l')
  | .cU l j => do
      let l' ← l.lsubstM ls
      let j' ← j.lsubstM ls
      pure (.cU l' j')
  | k => pure k

mutual
  /-- `Ty.lsubst ls`'s counted source: one step per `Ty` or `Tm` node, plus the levels'. -/
  @[specialize] def Ty.lsubstM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
      (ls : List Lvl) : Ty d n → m (Ty d n)
    | .leaf k => do
        MonadTick.tick
        let k' ← k.lsubstM ls
        pure (.leaf k')
    | .unOp op A => do
        MonadTick.tick
        let A' ← A.lsubstM ls
        pure (.unOp op A')
    | .sum A B => do
        MonadTick.tick
        let A' ← A.lsubstM ls
        let B' ← B.lsubstM ls
        pure (.sum A' B')
    | .binder op A B => do
        MonadTick.tick
        let A' ← A.lsubstM ls
        let B' ← B.lsubstM ls
        pure (.binder op A' B')
    | .pathP A a0 a1 => do
        MonadTick.tick
        let A' ← A.lsubstM ls
        let a0' ← a0.lsubstM ls
        let a1' ← a1.lsubstM ls
        pure (.pathP A' a0' a1')
    | .el a => do
        MonadTick.tick
        let a' ← a.lsubstM ls
        pure (.el a')
    | .glue φ T e B => do
        MonadTick.tick
        let T' ← T.lsubstM ls
        let e' ← e.lsubstM ls
        let B' ← B.lsubstM ls
        pure (.glue φ T' e' B')
    | .id A a0 a1 => do
        MonadTick.tick
        let A' ← A.lsubstM ls
        let a0' ← a0.lsubstM ls
        let a1' ← a1.lsubstM ls
        pure (.id A' a0' a1')
    | .quot A R => do
        MonadTick.tick
        let A' ← A.lsubstM ls
        let R' ← R.lsubstM ls
        pure (.quot A' R')
    | .pushout A B C f g => do
        MonadTick.tick
        let A' ← A.lsubstM ls
        let B' ← B.lsubstM ls
        let C' ← C.lsubstM ls
        let f' ← f.lsubstM ls
        let g' ← g.lsubstM ls
        pure (.pushout A' B' C' f' g')

  /-- `Tm.lsubst ls`'s counted source; see `Ty.lsubstM`. -/
  @[specialize] def Tm.lsubstM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
      (ls : List Lvl) : Tm d n → m (Tm d n)
    | .var x => do MonadTick.tick; pure (.var x)
    | .const c us => do
        MonadTick.tick
        let us' ← Lvl.listLsubstM ls us
        pure (.const c us')
    | .leaf k => do
        MonadTick.tick
        let k' ← k.lsubstM ls
        pure (.leaf k')
    | .unOp op t => do
        MonadTick.tick
        let t' ← t.lsubstM ls
        pure (.unOp op t')
    | .binOp op a b => do
        MonadTick.tick
        let a' ← a.lsubstM ls
        let b' ← b.lsubstM ls
        pure (.binOp op a' b')
    | .cBinder op a b => do
        MonadTick.tick
        let a' ← a.lsubstM ls
        let b' ← b.lsubstM ls
        pure (.cBinder op a' b')
    | .dim1 op t r => do
        MonadTick.tick
        let t' ← t.lsubstM ls
        pure (.dim1 op t' r)
    | .triDim1 op a b c r => do
        MonadTick.tick
        let a' ← a.lsubstM ls
        let b' ← b.lsubstM ls
        let c' ← c.lsubstM ls
        pure (.triDim1 op a' b' c' r)
    | .coeHit A r r' b => do
        MonadTick.tick
        let A' ← A.lsubstM ls
        let b' ← b.lsubstM ls
        pure (.coeHit A' r r' b')
    | .emptyRec C t => do
        MonadTick.tick
        let C' ← C.lsubstM ls
        let t' ← t.lsubstM ls
        pure (.emptyRec C' t')
    | .boolRec C t u0 u1 => do
        MonadTick.tick
        let C' ← C.lsubstM ls
        let t' ← t.lsubstM ls
        let u0' ← u0.lsubstM ls
        let u1' ← u1.lsubstM ls
        pure (.boolRec C' t' u0' u1')
    | .natRec C z s t => do
        MonadTick.tick
        let C' ← C.lsubstM ls
        let z' ← z.lsubstM ls
        let s' ← s.lsubstM ls
        let t' ← t.lsubstM ls
        pure (.natRec C' z' s' t')
    | .sumRec C u v t => do
        MonadTick.tick
        let C' ← C.lsubstM ls
        let u' ← u.lsubstM ls
        let v' ← v.lsubstM ls
        let t' ← t.lsubstM ls
        pure (.sumRec C' u' v' t')
    | .lam A t => do
        MonadTick.tick
        let A' ← A.lsubstM ls
        let t' ← t.lsubstM ls
        pure (.lam A' t')
    | .plam t => do
        MonadTick.tick
        let t' ← t.lsubstM ls
        pure (.plam t')
    | .split φ t ψ u => do
        MonadTick.tick
        let t' ← t.lsubstM ls
        let u' ← u.lsubstM ls
        pure (.split φ t' ψ u')
    | .com A r r' φ t b => do
        MonadTick.tick
        let A' ← A.lsubstM ls
        let t' ← t.lsubstM ls
        let b' ← b.lsubstM ls
        pure (.com A' r r' φ t' b')
    | .fhcom A r r' φ t b => do
        MonadTick.tick
        let A' ← A.lsubstM ls
        let t' ← t.lsubstM ls
        let b' ← b.lsubstM ls
        pure (.fhcom A' r r' φ t' b')
    | .ann t A => do
        MonadTick.tick
        let t' ← t.lsubstM ls
        let A' ← A.lsubstM ls
        pure (.ann t' A')
    | .cPathP a a0 a1 => do
        MonadTick.tick
        let a' ← a.lsubstM ls
        let a0' ← a0.lsubstM ls
        let a1' ← a1.lsubstM ls
        pure (.cPathP a' a0' a1')
    | .cGlue φ t e b => do
        MonadTick.tick
        let t' ← t.lsubstM ls
        let e' ← e.lsubstM ls
        let b' ← b.lsubstM ls
        pure (.cGlue φ t' e' b')
    | .glueTm φ T e B t a => do
        MonadTick.tick
        let T' ← T.lsubstM ls
        let e' ← e.lsubstM ls
        let B' ← B.lsubstM ls
        let t' ← t.lsubstM ls
        let a' ← a.lsubstM ls
        pure (.glueTm φ T' e' B' t' a')
    | .unglue φ e B g => do
        MonadTick.tick
        let e' ← e.lsubstM ls
        let B' ← B.lsubstM ls
        let g' ← g.lsubstM ls
        pure (.unglue φ e' B' g')
    | .listRec C z c xs => do
        MonadTick.tick
        let C' ← C.lsubstM ls
        let z' ← z.lsubstM ls
        let c' ← c.lsubstM ls
        let xs' ← xs.lsubstM ls
        pure (.listRec C' z' c' xs')
    | .loop r => do MonadTick.tick; pure (.loop r)
    | .s1Rec C b l x => do
        MonadTick.tick
        let C' ← C.lsubstM ls
        let b' ← b.lsubstM ls
        let l' ← l.lsubstM ls
        let x' ← x.lsubstM ls
        pure (.s1Rec C' b' l' x')
    | .suspRec C nT sT mt x => do
        MonadTick.tick
        let C' ← C.lsubstM ls
        let nT' ← nT.lsubstM ls
        let sT' ← sT.lsubstM ls
        let mt' ← mt.lsubstM ls
        let x' ← x.lsubstM ls
        pure (.suspRec C' nT' sT' mt' x')
    | .squash x y r => do
        MonadTick.tick
        let x' ← x.lsubstM ls
        let y' ← y.lsubstM ls
        pure (.squash x' y' r)
    | .truncRec C f sq x => do
        MonadTick.tick
        let C' ← C.lsubstM ls
        let f' ← f.lsubstM ls
        let sq' ← sq.lsubstM ls
        let x' ← x.lsubstM ls
        pure (.truncRec C' f' sq' x')
    | .idIn φ p => do
        MonadTick.tick
        let p' ← p.lsubstM ls
        pure (.idIn φ p')
    | .idRec A a0 C dT e => do
        MonadTick.tick
        let A' ← A.lsubstM ls
        let a0' ← a0.lsubstM ls
        let C' ← C.lsubstM ls
        let dT' ← dT.lsubstM ls
        let e' ← e.lsubstM ls
        pure (.idRec A' a0' C' dT' e')
    | .cId a a0 a1 => do
        MonadTick.tick
        let a' ← a.lsubstM ls
        let a0' ← a0.lsubstM ls
        let a1' ← a1.lsubstM ls
        pure (.cId a' a0' a1')
    | .quotTrunc x y p q r s => do
        MonadTick.tick
        let x' ← x.lsubstM ls
        let y' ← y.lsubstM ls
        let p' ← p.lsubstM ls
        let q' ← q.lsubstM ls
        pure (.quotTrunc x' y' p' q' r s)
    | .quotRec C f eq tr x => do
        MonadTick.tick
        let C' ← C.lsubstM ls
        let f' ← f.lsubstM ls
        let eq' ← eq.lsubstM ls
        let tr' ← tr.lsubstM ls
        let x' ← x.lsubstM ls
        pure (.quotRec C' f' eq' tr' x')
    | .cQuot a r => do
        MonadTick.tick
        let a' ← a.lsubstM ls
        let r' ← r.lsubstM ls
        pure (.cQuot a' r')
    | .pushoutRec M fl fr fg x => do
        MonadTick.tick
        let M' ← M.lsubstM ls
        let fl' ← fl.lsubstM ls
        let fr' ← fr.lsubstM ls
        let fg' ← fg.lsubstM ls
        let x' ← x.lsubstM ls
        pure (.pushoutRec M' fl' fr' fg' x')
    | .cPushout a b c f g => do
        MonadTick.tick
        let a' ← a.lsubstM ls
        let b' ← b.lsubstM ls
        let c' ← c.lsubstM ls
        let f' ← f.lsubstM ls
        let g' ← g.lsubstM ls
        pure (.cPushout a' b' c' f' g')
end

/-- `t.lsubst ls`, computed by its counted source run in `Id` (`Tm.lsubstFast_eq`). The extraction
    reducer instantiates a `defDecl` body's levels with it. -/
def Tm.lsubstFast {d n : Nat} (ls : List Lvl) (t : Tm d n) : Tm d n := Id.run (t.lsubstM ls)

theorem lvlGetDM_id : (ls : List Lvl) → (i : Nat) → Id.run (lvlGetDM ls i) = ls.getD i .zero
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ls, i + 1 => lvlGetDM_id ls i

theorem Lvl.lsubstM_id (ls : List Lvl) : (l : Lvl) → Id.run (l.lsubstM ls) = l.subst ls
  | .zero => rfl
  | .succ l => by
      show Lvl.succ (Id.run (l.lsubstM ls)) = _
      rw [Lvl.lsubstM_id ls l]; rfl
  | .lmax a b => by
      show Lvl.lmax (Id.run (a.lsubstM ls)) (Id.run (b.lsubstM ls)) = _
      rw [Lvl.lsubstM_id ls a, Lvl.lsubstM_id ls b]; rfl
  | .lvar i => lvlGetDM_id ls i

theorem Lvl.listLsubstM_id (ls : List Lvl) :
    (us : List Lvl) → Id.run (Lvl.listLsubstM ls us) = us.map (Lvl.lmap fun i => ls.getD i .zero)
  | [] => rfl
  | l :: rest => by
      show Id.run (l.lsubstM ls) :: Id.run (Lvl.listLsubstM ls rest) = _
      rw [Lvl.lsubstM_id ls l, Lvl.listLsubstM_id ls rest]; rfl

theorem TyLeaf.lsubstM_id {d n : Nat} (ls : List Lvl) (k : TyLeaf) :
    (Ty.leaf (d := d) (n := n) (Id.run (k.lsubstM ls))) = (Ty.leaf k).lsubst ls := by
  cases k <;> simp [TyLeaf.lsubstM, Ty.lsubst, Ty.lmap, Lvl.lsubstM_id, Lvl.subst]

theorem TmLeaf.lsubstM_id {d n : Nat} (ls : List Lvl) (k : TmLeaf) :
    (Tm.leaf (d := d) (n := n) (Id.run (k.lsubstM ls))) = (Tm.leaf k).lsubst ls := by
  cases k <;> simp [TmLeaf.lsubstM, Tm.lsubst, Tm.lmap, Id.run_bind, Lvl.lsubstM_id, Lvl.subst]

/-- `Ty.lsubstM` run in `Id` is `Ty.lsubst`. -/
theorem Ty.lsubstM_id {d n : Nat} (ls : List Lvl) (A : Ty d n) :
    Id.run (A.lsubstM ls) = A.lsubst ls := by
  induction A using Ty.rec (motive_2 := fun _ _ t => Id.run (t.lsubstM ls) = t.lsubst ls)
  all_goals first
    | exact TyLeaf.lsubstM_id ls _
    | exact TmLeaf.lsubstM_id ls _
    | (simp [Tm.lsubstM, Tm.lsubst, Tm.lmap, Lvl.listLsubstM_id]; done)
    | (cases ‹TyUnOp› <;> simp_all [Ty.lsubstM, Ty.lsubst, Ty.lmap]; done)
    | (cases ‹BinderKind› <;>
        simp_all [Ty.lsubstM, Tm.lsubstM, Ty.lsubst, Ty.lmap, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmUnOp› <;> simp_all [Tm.lsubstM, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmBinOp› <;> simp_all [Tm.lsubstM, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmDim1Op› <;> simp_all [Tm.lsubstM, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmTriDim1Op› <;> simp_all [Tm.lsubstM, Tm.lsubst, Tm.lmap]; done)
    | (simp_all [Ty.lsubstM, Tm.lsubstM, Ty.lsubst, Tm.lsubst, Ty.lmap, Tm.lmap]; done)

/-- `Tm.lsubstM` run in `Id` is `Tm.lsubst`. -/
theorem Tm.lsubstM_id {d n : Nat} (ls : List Lvl) (t : Tm d n) :
    Id.run (t.lsubstM ls) = t.lsubst ls := by
  induction t using Tm.rec (motive_1 := fun _ _ A => Id.run (A.lsubstM ls) = A.lsubst ls)
  all_goals first
    | exact TyLeaf.lsubstM_id ls _
    | exact TmLeaf.lsubstM_id ls _
    | (simp [Tm.lsubstM, Tm.lsubst, Tm.lmap, Lvl.listLsubstM_id]; done)
    | (cases ‹TyUnOp› <;> simp_all [Ty.lsubstM, Ty.lsubst, Ty.lmap]; done)
    | (cases ‹BinderKind› <;>
        simp_all [Ty.lsubstM, Tm.lsubstM, Ty.lsubst, Ty.lmap, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmUnOp› <;> simp_all [Tm.lsubstM, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmBinOp› <;> simp_all [Tm.lsubstM, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmDim1Op› <;> simp_all [Tm.lsubstM, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmTriDim1Op› <;> simp_all [Tm.lsubstM, Tm.lsubst, Tm.lmap]; done)
    | (simp_all [Ty.lsubstM, Tm.lsubstM, Ty.lsubst, Tm.lsubst, Ty.lmap, Tm.lmap]; done)

theorem Tm.lsubstFast_eq {d n : Nat} (ls : List Lvl) (t : Tm d n) :
    t.lsubstFast ls = t.lsubst ls := Tm.lsubstM_id ls t

end Feijoa.Syntax
