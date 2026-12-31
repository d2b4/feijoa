import CountSteps
import Feijoa.Syntax.LvlSubst
import Feijoa.Syntax.CMap
import Feijoa.Syntax.TermEq
import Feijoa.Kernel.Check.Defs
import Feijoa.Cost.Lists
import Feijoa.Cost.Measure

/-!
# How many steps the kernel's other passes over a term take (`Feijoa.Cost.TermOps`)

`Cost/Steps.lean` has shifting and substitution. The passes here compare two terms, map levels and constants,
check that levels are in scope, and measure the depth, which the kernel uses as its fuel. Each takes a fixed number of
steps for a node of the term, with its levels and faces (`fullSize`).
-/

namespace Feijoa.Syntax

/-! ## Levels -/

/-- The number of nodes in a level. -/
def Lvl.size : Lvl → Nat
  | .zero | .lvar _ => 1
  | .succ l => l.size + 1
  | .lmax a b => a.size + b.size + 1

/-- The number of nodes in a list of levels, and one for each. -/
def Lvl.sizeList : List Lvl → Nat
  | [] => 0
  | l :: ls => l.size + 1 + sizeList ls

theorem Lvl.size_pos (l : Lvl) : 0 < l.size := by cases l <;> exact Nat.succ_pos _

count_steps Lvl.inScope Lvl.lmap

theorem Lvl.inScope_steps_le (u : Nat) (l : Lvl) : inScope.steps u l ≤ l.size := by
  induction l <;> (unfold_steps; simp only [size, Bool.cond_eq_ite]; (repeat' split) <;> omega)

theorem Lvl.lmap_steps_le {f : Nat → Lvl} {f_steps : Nat → Nat} {B : Nat} (h : ∀ i, f_steps i ≤ B) (l : Lvl) :
    lmap.steps f f_steps l ≤ (B + 1) * l.size := by
  induction l with
  | lvar i => have := h i; unfold_steps; simp only [size]; omega
  | _ => unfold_steps; simp only [size, Nat.mul_add]; omega

/-! ## Terms -/

/-- The number of nodes in a type leaf, with those of its level. -/
def TyLeaf.size : TyLeaf → Nat
  | .u l => l.size + 1
  | _ => 1

/-- The number of nodes in a term leaf, with those of its levels. -/
def TmLeaf.size : TmLeaf → Nat
  | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => l.size + 1
  | .cU l j => l.size + j.size + 1
  | _ => 1

mutual
  /-- The number of nodes in a type, with those of its levels and faces. -/
  def Ty.fullSize {d n : Nat} : Ty d n → Nat
    | .leaf l => l.size
    | .unOp _ A => A.fullSize + 1
    | .sum A B => A.fullSize + B.fullSize + 1
    | .binder _ A B => A.fullSize + B.fullSize + 1
    | .pathP A a0 a1 => A.fullSize + a0.fullSize + a1.fullSize + 1
    | .el a => a.fullSize + 1
    | .glue φ T e B => φ.size + T.fullSize + e.fullSize + B.fullSize + 1
    | .id A a0 a1 => A.fullSize + a0.fullSize + a1.fullSize + 1
    | .quot A R => A.fullSize + R.fullSize + 1
    | .pushout A B C f g => A.fullSize + B.fullSize + C.fullSize + f.fullSize + g.fullSize + 1

  /-- The number of nodes in a term, with those of its levels and faces. -/
  def Tm.fullSize {d n : Nat} : Tm d n → Nat
    | .var _ => 1
    | .const _ ls => Lvl.sizeList ls + 1
    | .leaf l => l.size
    | .unOp _ t => t.fullSize + 1
    | .binOp _ a b => a.fullSize + b.fullSize + 1
    | .cBinder _ a b => a.fullSize + b.fullSize + 1
    | .dim1 _ t _ => t.fullSize + 1
    | .triDim1 _ a b c _ => a.fullSize + b.fullSize + c.fullSize + 1
    | .coeHit A _ _ b => A.fullSize + b.fullSize + 1
    | .emptyRec C t => C.fullSize + t.fullSize + 1
    | .boolRec C t u0 u1 => C.fullSize + t.fullSize + u0.fullSize + u1.fullSize + 1
    | .natRec C z s t => C.fullSize + z.fullSize + s.fullSize + t.fullSize + 1
    | .sumRec C u v t => C.fullSize + u.fullSize + v.fullSize + t.fullSize + 1
    | .lam A t => A.fullSize + t.fullSize + 1
    | .plam t => t.fullSize + 1
    | .split φ t ψ u => φ.size + ψ.size + t.fullSize + u.fullSize + 1
    | .com A _ _ φ t b => φ.size + A.fullSize + t.fullSize + b.fullSize + 1
    | .fhcom A _ _ φ t b => φ.size + A.fullSize + t.fullSize + b.fullSize + 1
    | .ann t A => t.fullSize + A.fullSize + 1
    | .cPathP a a0 a1 => a.fullSize + a0.fullSize + a1.fullSize + 1
    | .cGlue φ t e b => φ.size + t.fullSize + e.fullSize + b.fullSize + 1
    | .glueTm φ T e B t a => φ.size + T.fullSize + e.fullSize + B.fullSize + t.fullSize + a.fullSize + 1
    | .unglue φ e B g => φ.size + e.fullSize + B.fullSize + g.fullSize + 1
    | .listRec C z c xs => C.fullSize + z.fullSize + c.fullSize + xs.fullSize + 1
    | .loop _ => 1
    | .s1Rec C b l x => C.fullSize + b.fullSize + l.fullSize + x.fullSize + 1
    | .squash x y _ => x.fullSize + y.fullSize + 1
    | .truncRec C f sq x => C.fullSize + f.fullSize + sq.fullSize + x.fullSize + 1
    | .idIn φ p => φ.size + p.fullSize + 1
    | .idRec A a0 C dT e => A.fullSize + a0.fullSize + C.fullSize + dT.fullSize + e.fullSize + 1
    | .cId a a0 a1 => a.fullSize + a0.fullSize + a1.fullSize + 1
    | .quotTrunc x y p q _ _ => x.fullSize + y.fullSize + p.fullSize + q.fullSize + 1
    | .quotRec C f eq tr x => C.fullSize + f.fullSize + eq.fullSize + tr.fullSize + x.fullSize + 1
    | .cQuot a r => a.fullSize + r.fullSize + 1
    | .pushoutRec M fl fr fg x => M.fullSize + fl.fullSize + fr.fullSize + fg.fullSize + x.fullSize + 1
    | .cPushout a b c f g => a.fullSize + b.fullSize + c.fullSize + f.fullSize + g.fullSize + 1
end

/-- Cases on every operator of a goal about one node, then `t` on each. -/
local macro "each_node" t:tacticSeq : tactic => `(tactic| all_goals first
  | ($t)
  | (rename TyLeaf => o; cases o <;> ($t))
  | (rename TmLeaf => o; cases o <;> ($t))
  | (rename TyUnOp => o; cases o <;> ($t))
  | (rename TmUnOp => o; cases o <;> ($t))
  | (rename BinderKind => o; cases o <;> ($t))
  | (rename TmBinOp => o; cases o <;> ($t))
  | (rename TmDim1Op => o; cases o <;> ($t))
  | (rename TmTriDim1Op => o; cases o <;> ($t))
  | ($t))

count_steps Ty.cmap

theorem Ty.cmap_steps_le {f : DeclId → DeclId} {f_steps : DeclId → Nat} {B : Nat} (h : ∀ c, f_steps c ≤ B) {d n : Nat}
    (A : Ty d n) : cmap.steps f f_steps A + B ≤ (B + 1) * A.fullSize := by
  induction A using Ty.rec (motive_2 := fun {d n} t => Tm.cmap.steps f f_steps t ≤ (B + 1) * t.fullSize)
  case const c ls => have := h c; unfold_steps; simp only [Tm.fullSize, Nat.mul_add]; omega
  each_node (unfold_steps; simp only [Ty.fullSize, Tm.fullSize, TyLeaf.size, TmLeaf.size, Nat.mul_add]; omega)

theorem Tm.cmap_steps_le {f : DeclId → DeclId} {f_steps : DeclId → Nat} {B : Nat} (h : ∀ c, f_steps c ≤ B) {d n : Nat}
    (t : Tm d n) : cmap.steps f f_steps t ≤ (B + 1) * t.fullSize := by
  have := Ty.cmap_steps_le (f := f) h (.el t)
  revert this; unfold_steps; simp only [Ty.fullSize, Nat.mul_add]; omega

theorem Lvl.lmapList_steps_le {f : Nat → Lvl} {f_steps : Nat → Nat} {B : Nat} (h : ∀ i, f_steps i ≤ B) :
    ∀ ls, List.map.steps (Lvl.lmap f) (Lvl.lmap.steps f f_steps) ls ≤ (B + 1) * sizeList ls + 1
  | [] => by unfold_steps; omega
  | l :: ls => by
      have := l.lmap_steps_le (f := f) h
      have := lmapList_steps_le (f := f) h ls
      unfold_steps; simp only [sizeList, Nat.mul_add]; omega

theorem Lvl.inScopeList_steps_le (u : Nat) :
    ∀ ls, List.all.steps ls (Lvl.inScope u) (Lvl.inScope.steps u) ≤ sizeList ls + 1
  | [] => by unfold_steps; exact Nat.le_refl _
  | l :: ls => by
      have := l.inScope_steps_le u
      have := inScopeList_steps_le u ls
      unfold_steps; simp only [sizeList]; cases l.inScope u <;> dsimp only [cond] <;> omega

count_steps Ty.lmap Ty.lvlScoped

theorem Ty.lmap_steps_le {f : Nat → Lvl} {f_steps : Nat → Nat} {B : Nat} (h : ∀ i, f_steps i ≤ B) {d n : Nat}
    (A : Ty d n) : lmap.steps f f_steps A + B + 1 ≤ (B + 2) * A.fullSize := by
  have hl := fun l => Lvl.lmap_steps_le (f := f) h l
  have hls := fun ls => Lvl.lmapList_steps_le (f := f) h ls
  induction A using Ty.rec (motive_2 := fun {d n} t => Tm.lmap.steps f f_steps t ≤ (B + 2) * t.fullSize)
  case const c ls =>
    exact Nat.le_trans (Nat.succ_le_succ (hls ls)) (by simp only [Tm.fullSize, Nat.mul_add, Nat.add_mul]; omega)
  each_node (unfold_steps; simp only [Ty.fullSize, Tm.fullSize, TyLeaf.size, TmLeaf.size, Nat.mul_add, Nat.add_mul]
             use_bounds []; simp only [Nat.add_mul] at *; omega)

theorem Ty.lvlScoped_steps_le (u : Nat) {d n : Nat} (A : Ty d n) : lvlScoped.steps u A + 1 ≤ 2 * A.fullSize := by
  induction A using Ty.rec (motive_2 := fun {d n} t => Tm.lvlScoped.steps u t ≤ 2 * t.fullSize)
  case const c ls =>
    exact Nat.le_trans (Nat.succ_le_succ (Lvl.inScopeList_steps_le u ls)) (by simp only [Tm.fullSize]; omega)
  each_node (unfold_steps; simp only [Ty.fullSize, Tm.fullSize, TyLeaf.size, TmLeaf.size, Bool.cond_eq_ite]
             use_bounds [Lvl.inScope_steps_le, Lvl.inScopeList_steps_le]; (repeat' split) <;> omega)

theorem Tm.lmap_steps_le {f : Nat → Lvl} {f_steps : Nat → Nat} {B : Nat} (h : ∀ i, f_steps i ≤ B) {d n : Nat}
    (t : Tm d n) : lmap.steps f f_steps t ≤ (B + 2) * t.fullSize := by
  have := Ty.lmap_steps_le (f := f) h (.el t)
  revert this; unfold_steps; simp only [Ty.fullSize, Nat.mul_add]; omega

theorem Tm.lvlScoped_steps_le (u : Nat) {d n : Nat} (t : Tm d n) : lvlScoped.steps u t ≤ 2 * t.fullSize := by
  have := Ty.lvlScoped_steps_le u (.el t)
  revert this; unfold_steps; simp only [Ty.fullSize]; omega

end Feijoa.Syntax
