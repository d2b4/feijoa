import Feijoa.Cost.Measure
import Feijoa.Cost.Tick
import Feijoa.Syntax.LvlSubst.Counted
import Feijoa.Syntax.TermEq

/-!
# Step counts of level instantiation and structural equality (`Feijoa.Cost.TermEq`, issue #124)

The extraction reducer instantiates a `defDecl` body's levels with `Tm.lsubstFast` and compares a
`glue` term's fields in its `unglue` check with `{Cof,Ty,Tm}.beqFast`, the `Id` runs of the counted
sources `Tm.lsubstM` and `{Cof,Ty,Tm}.beqM` (`Feijoa/Syntax/LvlSubst/Counted.lean`,
`Feijoa/Syntax/TermEq.lean`). Run in `Cost`, the same sources count their ticks.

The level measure: `Lvl.size` counts a level's nodes, `Lvl.listSize` a level list's cells and
nodes (plus one for its end), and `{Ty,Tm}.lvlSize` add up the levels in a type or term. Then:
- `{Ty,Tm}.lsubstM_cost_le`: instantiating levels takes at most `(size + lvlSize) * (ls.length + 2)`
  steps: one per node, and at most `ls.length + 1` for each level variable it looks up;
- `{Cof,Ty,Tm}.beqM_cost_le`: comparing takes at most one step per node of the first argument,
  counting its cofibrations and levels (`size + cofSize + lvlSize`; `Cof.size` for a cofibration);
- each `_val` theorem shows the counted run returns what production computes.

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it, so it never
reaches `Feijoa` or the `feijoa` binary.
-/

namespace Feijoa.Syntax

/-! ### The level measure -/

/-- The number of nodes in a level. -/
def Lvl.size : Lvl → Nat
  | .zero => 1
  | .succ l => l.size + 1
  | .lmax a b => a.size + b.size + 1
  | .lvar _ => 1

/-- The cells and level nodes of a level list, plus one for its end. -/
def Lvl.listSize : List Lvl → Nat
  | [] => 1
  | l :: us => l.size + 1 + Lvl.listSize us

/-- The level nodes in a type leaf. -/
def TyLeaf.lvlSize : TyLeaf → Nat
  | .u l => l.size
  | _ => 0

/-- The level nodes in a term leaf. -/
def TmLeaf.lvlSize : TmLeaf → Nat
  | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => l.size
  | .cU l j => l.size + j.size
  | _ => 0

mutual
  /-- The level nodes (and level-list cells) in a type. -/
  def Ty.lvlSize {d n : Nat} : Ty d n → Nat
    | .leaf k => k.lvlSize
    | .unOp _ A => A.lvlSize
    | .sum A B => A.lvlSize + B.lvlSize
    | .binder _ A B => A.lvlSize + B.lvlSize
    | .pathP A a0 a1 => A.lvlSize + a0.lvlSize + a1.lvlSize
    | .el a => a.lvlSize
    | .glue _ T e B => T.lvlSize + e.lvlSize + B.lvlSize
    | .id A a0 a1 => A.lvlSize + a0.lvlSize + a1.lvlSize
    | .quot A R => A.lvlSize + R.lvlSize
    | .pushout A B C f g => A.lvlSize + B.lvlSize + C.lvlSize + f.lvlSize + g.lvlSize

  /-- The level nodes (and level-list cells) in a term. -/
  def Tm.lvlSize {d n : Nat} : Tm d n → Nat
    | .var _ => 0
    | .const _ us => Lvl.listSize us
    | .leaf k => k.lvlSize
    | .unOp _ t => t.lvlSize
    | .binOp _ a b => a.lvlSize + b.lvlSize
    | .cBinder _ a b => a.lvlSize + b.lvlSize
    | .dim1 _ t _ => t.lvlSize
    | .triDim1 _ a b c _ => a.lvlSize + b.lvlSize + c.lvlSize
    | .coeHit A _ _ b => A.lvlSize + b.lvlSize
    | .emptyRec C t => C.lvlSize + t.lvlSize
    | .boolRec C t u0 u1 => C.lvlSize + t.lvlSize + u0.lvlSize + u1.lvlSize
    | .natRec C z s t => C.lvlSize + z.lvlSize + s.lvlSize + t.lvlSize
    | .sumRec C u v t => C.lvlSize + u.lvlSize + v.lvlSize + t.lvlSize
    | .lam A t => A.lvlSize + t.lvlSize
    | .plam t => t.lvlSize
    | .split _ t _ u => t.lvlSize + u.lvlSize
    | .com A _ _ _ t b => A.lvlSize + t.lvlSize + b.lvlSize
    | .fhcom A _ _ _ t b => A.lvlSize + t.lvlSize + b.lvlSize
    | .ann t A => t.lvlSize + A.lvlSize
    | .cPathP a a0 a1 => a.lvlSize + a0.lvlSize + a1.lvlSize
    | .cGlue _ t e b => t.lvlSize + e.lvlSize + b.lvlSize
    | .glueTm _ T e B t a => T.lvlSize + e.lvlSize + B.lvlSize + t.lvlSize + a.lvlSize
    | .unglue _ e B g => e.lvlSize + B.lvlSize + g.lvlSize
    | .listRec C z c xs => C.lvlSize + z.lvlSize + c.lvlSize + xs.lvlSize
    | .loop _ => 0
    | .s1Rec C b l x => C.lvlSize + b.lvlSize + l.lvlSize + x.lvlSize
    | .suspRec C nT sT m x => C.lvlSize + nT.lvlSize + sT.lvlSize + m.lvlSize + x.lvlSize
    | .squash x y _ => x.lvlSize + y.lvlSize
    | .truncRec C f sq x => C.lvlSize + f.lvlSize + sq.lvlSize + x.lvlSize
    | .idIn _ p => p.lvlSize
    | .idRec A a0 C dT e => A.lvlSize + a0.lvlSize + C.lvlSize + dT.lvlSize + e.lvlSize
    | .cId a a0 a1 => a.lvlSize + a0.lvlSize + a1.lvlSize
    | .quotTrunc x y p q _ _ => x.lvlSize + y.lvlSize + p.lvlSize + q.lvlSize
    | .quotRec C f eq tr x => C.lvlSize + f.lvlSize + eq.lvlSize + tr.lvlSize + x.lvlSize
    | .cQuot a r => a.lvlSize + r.lvlSize
    | .pushoutRec M fl fr fg x => M.lvlSize + fl.lvlSize + fr.lvlSize + fg.lvlSize + x.lvlSize
    | .cPushout a b c f g => a.lvlSize + b.lvlSize + c.lvlSize + f.lvlSize + g.lvlSize
end

/-! ### Level instantiation -/

theorem lvlGetDM_cost_le : (ls : List Lvl) → (i : Nat) →
    (lvlGetDM (m := Cost) ls i).cost ≤ ls.length + 1
  | [], _ => by simp [lvlGetDM]
  | _ :: _, 0 => by simp [lvlGetDM]
  | _ :: ls, i + 1 => by
      have := lvlGetDM_cost_le ls i
      simp only [lvlGetDM, Cost.bind_cost, Cost.tick_cost, List.length_cons]; omega

theorem lvlGetDM_val : (ls : List Lvl) → (i : Nat) →
    (lvlGetDM (m := Cost) ls i).val = ls.getD i .zero
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ls, i + 1 => lvlGetDM_val ls i

theorem Lvl.lsubstM_cost_le (ls : List Lvl) :
    (l : Lvl) → (l.lsubstM (m := Cost) ls).cost ≤ l.size * (ls.length + 2)
  | .zero => by simp [Lvl.lsubstM, Lvl.size]
  | .succ l => by
      have := Lvl.lsubstM_cost_le ls l
      simp only [Lvl.lsubstM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Lvl.size,
        Nat.add_mul, Nat.one_mul]; omega
  | .lmax a b => by
      have := Lvl.lsubstM_cost_le ls a
      have := Lvl.lsubstM_cost_le ls b
      simp only [Lvl.lsubstM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Lvl.size,
        Nat.add_mul, Nat.one_mul]; omega
  | .lvar i => by
      have := lvlGetDM_cost_le ls i
      simp only [Lvl.lsubstM, Cost.bind_cost, Cost.tick_cost, Lvl.size, Nat.one_mul]; omega

theorem Lvl.lsubstM_val (ls : List Lvl) : (l : Lvl) → (l.lsubstM (m := Cost) ls).val = l.subst ls
  | .zero => rfl
  | .succ l => by
      simp only [Lvl.lsubstM, Cost.bind_val, Cost.pure_val, Lvl.lsubstM_val ls l]; rfl
  | .lmax a b => by
      simp only [Lvl.lsubstM, Cost.bind_val, Cost.pure_val, Lvl.lsubstM_val ls a,
        Lvl.lsubstM_val ls b]; rfl
  | .lvar i => lvlGetDM_val ls i

theorem Lvl.listLsubstM_cost_le (ls : List Lvl) :
    (us : List Lvl) →
      (Lvl.listLsubstM (m := Cost) ls us).cost ≤ Lvl.listSize us * (ls.length + 2)
  | [] => by simp [Lvl.listLsubstM, Lvl.listSize]
  | l :: us => by
      have := Lvl.lsubstM_cost_le ls l
      have := Lvl.listLsubstM_cost_le ls us
      simp only [Lvl.listLsubstM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Lvl.listSize,
        Nat.add_mul, Nat.one_mul]; omega

theorem Lvl.listLsubstM_val (ls : List Lvl) : (us : List Lvl) →
    (Lvl.listLsubstM (m := Cost) ls us).val = us.map (Lvl.lmap fun i => ls.getD i .zero)
  | [] => rfl
  | l :: us => by
      simp only [Lvl.listLsubstM, Cost.bind_val, Cost.pure_val, Lvl.lsubstM_val ls l,
        Lvl.listLsubstM_val ls us]; rfl

theorem TyLeaf.lsubstM_cost_le (ls : List Lvl) (k : TyLeaf) :
    (k.lsubstM (m := Cost) ls).cost ≤ k.lvlSize * (ls.length + 2) := by
  cases k <;> simp only [TyLeaf.lsubstM, TyLeaf.lvlSize, Cost.bind_cost, Cost.pure_cost,
    Nat.zero_mul, Nat.le_refl, Nat.add_zero]
  exact Lvl.lsubstM_cost_le ls _

theorem TmLeaf.lsubstM_cost_le (ls : List Lvl) (k : TmLeaf) :
    (k.lsubstM (m := Cost) ls).cost ≤ k.lvlSize * (ls.length + 2) := by
  cases k <;> simp only [TmLeaf.lsubstM, TmLeaf.lvlSize, Cost.bind_cost, Cost.pure_cost,
    Nat.zero_mul, Nat.le_refl, Nat.add_zero]
  all_goals first
    | exact Lvl.lsubstM_cost_le ls _
    | (rename_i l j
       have := Lvl.lsubstM_cost_le ls l
       have := Lvl.lsubstM_cost_le ls j
       rw [Nat.add_mul]; omega)

theorem TyLeaf.lsubstM_val {d n : Nat} (ls : List Lvl) (k : TyLeaf) :
    Ty.leaf (d := d) (n := n) (k.lsubstM (m := Cost) ls).val = (Ty.leaf k).lsubst ls := by
  cases k <;> simp [TyLeaf.lsubstM, Ty.lsubst, Ty.lmap, Lvl.lsubstM_val, Lvl.subst]

theorem TmLeaf.lsubstM_val {d n : Nat} (ls : List Lvl) (k : TmLeaf) :
    Tm.leaf (d := d) (n := n) (k.lsubstM (m := Cost) ls).val = (Tm.leaf k).lsubst ls := by
  cases k <;> simp [TmLeaf.lsubstM, Tm.lsubst, Tm.lmap, Lvl.lsubstM_val, Lvl.subst]

/-- One case of `{Ty,Tm}.lsubstM_cost_le`: unfold one node and add up the subterms' bounds. -/
local macro "lsubst_cost_case" ls:term : tactic => `(tactic| (
  first
    | have := TyLeaf.lsubstM_cost_le $ls ‹TyLeaf›
    | have := TmLeaf.lsubstM_cost_le $ls ‹TmLeaf›
    | have := Lvl.listLsubstM_cost_le $ls ‹List Lvl›
    | skip
  simp only [Ty.lsubstM, Tm.lsubstM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Ty.size,
    Tm.size, Ty.lvlSize, Tm.lvlSize, Nat.add_mul, Nat.one_mul] at *
  omega))

/-- One case of `{Ty,Tm}.lsubstM_val`. -/
local macro "lsubst_val_case" ls:term : tactic => `(tactic| (
  first
    | exact TyLeaf.lsubstM_val $ls _
    | exact TmLeaf.lsubstM_val $ls _
    | (simp [Tm.lsubstM, Tm.lsubst, Tm.lmap, Lvl.listLsubstM_val]; done)
    | (cases ‹TyUnOp› <;> simp_all [Ty.lsubstM, Ty.lsubst, Ty.lmap]; done)
    | (cases ‹BinderKind› <;>
        simp_all [Ty.lsubstM, Tm.lsubstM, Ty.lsubst, Ty.lmap, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmUnOp› <;> simp_all [Tm.lsubstM, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmBinOp› <;> simp_all [Tm.lsubstM, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmDim1Op› <;> simp_all [Tm.lsubstM, Tm.lsubst, Tm.lmap]; done)
    | (cases ‹TmTriDim1Op› <;> simp_all [Tm.lsubstM, Tm.lsubst, Tm.lmap]; done)
    | (simp_all [Ty.lsubstM, Tm.lsubstM, Ty.lsubst, Tm.lsubst, Ty.lmap, Tm.lmap]; done)))

theorem Ty.lsubstM_cost_le {d n : Nat} (ls : List Lvl) (A : Ty d n) :
    (A.lsubstM (m := Cost) ls).cost ≤ (A.size + A.lvlSize) * (ls.length + 2) := by
  induction A using Ty.rec (motive_2 := fun _ _ t =>
    (t.lsubstM (m := Cost) ls).cost ≤ (t.size + t.lvlSize) * (ls.length + 2))
  all_goals lsubst_cost_case ls

theorem Tm.lsubstM_cost_le {d n : Nat} (ls : List Lvl) (t : Tm d n) :
    (t.lsubstM (m := Cost) ls).cost ≤ (t.size + t.lvlSize) * (ls.length + 2) := by
  induction t using Tm.rec (motive_1 := fun _ _ A =>
    (A.lsubstM (m := Cost) ls).cost ≤ (A.size + A.lvlSize) * (ls.length + 2))
  all_goals lsubst_cost_case ls

theorem Ty.lsubstM_val {d n : Nat} (ls : List Lvl) (A : Ty d n) :
    (A.lsubstM (m := Cost) ls).val = A.lsubst ls := by
  induction A using Ty.rec (motive_2 := fun _ _ t => (t.lsubstM (m := Cost) ls).val = t.lsubst ls)
  all_goals lsubst_val_case ls

theorem Tm.lsubstM_val {d n : Nat} (ls : List Lvl) (t : Tm d n) :
    (t.lsubstM (m := Cost) ls).val = t.lsubst ls := by
  induction t using Tm.rec (motive_1 := fun _ _ A => (A.lsubstM (m := Cost) ls).val = A.lsubst ls)
  all_goals lsubst_val_case ls

/-! ### Structural equality -/

theorem Lvl.beqM_cost_le : (a b : Lvl) → (a.beqM (m := Cost) b).cost ≤ a.size
  | .zero, b => by cases b <;> simp [Lvl.beqM, Lvl.size]
  | .succ a, b => by
      cases b <;> simp only [Lvl.beqM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Lvl.size]
      all_goals first | omega | (have := Lvl.beqM_cost_le a ‹_›; omega)
  | .lmax a1 a2, b => by
      cases b <;> simp only [Lvl.beqM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Lvl.size]
      all_goals try omega
      rename_i b1 b2
      have := Lvl.beqM_cost_le a1 b1
      have := Lvl.beqM_cost_le a2 b2
      split <;> (try simp only [Cost.pure_cost]) <;> omega
  | .lvar i, b => by
      cases b <;> simp only [Lvl.beqM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Lvl.size]
      all_goals (try split) <;> simp

theorem Lvl.beqM_val : (a b : Lvl) → (a.beqM (m := Cost) b).val = decide (a = b)
  | .zero, b => by cases b <;> rfl
  | .succ a, b => by
      cases b <;> simp only [Lvl.beqM, Cost.bind_val] <;> try rfl
      rename_i b; simp [Lvl.beqM_val a b]
  | .lmax a1 a2, b => by
      cases b <;> simp only [Lvl.beqM, Cost.bind_val] <;> try rfl
      rename_i b1 b2
      rw [Lvl.beqM_val a1 b1]
      by_cases h : a1 = b1 <;> simp [h, Lvl.beqM_val a2 b2]
  | .lvar i, b => by
      cases b <;> simp only [Lvl.beqM, Cost.bind_val] <;> try rfl
      rename_i j; by_cases h : i = j <;> simp [h]

theorem Lvl.listBeqM_cost_le : (us vs : List Lvl) →
    (Lvl.listBeqM (m := Cost) us vs).cost ≤ Lvl.listSize us
  | [], vs => by cases vs <;> simp [Lvl.listBeqM, Lvl.listSize]
  | l :: us, vs => by
      cases vs <;> simp only [Lvl.listBeqM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost,
        Lvl.listSize]
      all_goals try omega
      rename_i l' vs
      have := Lvl.beqM_cost_le l l'
      have := Lvl.listBeqM_cost_le us vs
      split <;> (try simp only [Cost.pure_cost]) <;> omega

theorem Lvl.listBeqM_val : (us vs : List Lvl) →
    (Lvl.listBeqM (m := Cost) us vs).val = decide (us = vs)
  | [], vs => by cases vs <;> rfl
  | l :: us, vs => by
      cases vs <;> simp only [Lvl.listBeqM, Cost.bind_val] <;> try rfl
      rename_i l' vs
      rw [Lvl.beqM_val l l']
      by_cases h : l = l' <;> simp [h, Lvl.listBeqM_val us vs]

theorem Cof.beqM_cost_le {d : Nat} : (a b : Cof d) → (a.beqM (m := Cost) b).cost ≤ a.size
  | .ceq r s, b => by
      cases b <;> simp only [Cof.beqM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Cof.size]
      all_goals (try split) <;> simp
  | .cor a1 a2, b => by
      cases b <;> simp only [Cof.beqM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Cof.size]
      all_goals try omega
      rename_i b1 b2
      have := Cof.beqM_cost_le a1 b1
      have := Cof.beqM_cost_le a2 b2
      split <;> (try simp only [Cost.pure_cost]) <;> omega
  | .cand a1 a2, b => by
      cases b <;> simp only [Cof.beqM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Cof.size]
      all_goals try omega
      rename_i b1 b2
      have := Cof.beqM_cost_le a1 b1
      have := Cof.beqM_cost_le a2 b2
      split <;> (try simp only [Cost.pure_cost]) <;> omega
  | .call a, b => by
      cases b <;> simp only [Cof.beqM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Cof.size]
      all_goals first | omega | (have := Cof.beqM_cost_le a ‹_›; omega)

theorem Cof.beqM_val {d : Nat} : (a b : Cof d) → (a.beqM (m := Cost) b).val = decide (a = b)
  | .ceq r s, b => by
      cases b <;> simp only [Cof.beqM, Cost.bind_val] <;> try rfl
      rename_i r' s'
      rw [Dim.beq_eq_decide, Dim.beq_eq_decide]
      by_cases h : r = r' <;> simp [h]
  | .cor a1 a2, b => by
      cases b <;> simp only [Cof.beqM, Cost.bind_val] <;> try rfl
      rename_i b1 b2
      rw [Cof.beqM_val a1 b1]
      by_cases h : a1 = b1 <;> simp [h, Cof.beqM_val a2 b2]
  | .cand a1 a2, b => by
      cases b <;> simp only [Cof.beqM, Cost.bind_val] <;> try rfl
      rename_i b1 b2
      rw [Cof.beqM_val a1 b1]
      by_cases h : a1 = b1 <;> simp [h, Cof.beqM_val a2 b2]
  | .call a, b => by
      cases b <;> simp only [Cof.beqM, Cost.bind_val] <;> try rfl
      rename_i b; simp [Cof.beqM_val a b]

theorem TyLeaf.beqM_cost_le (a b : TyLeaf) : (a.beqM (m := Cost) b).cost ≤ a.lvlSize := by
  cases a <;> cases b <;> simp only [TyLeaf.beqM, TyLeaf.lvlSize, Cost.pure_cost, Nat.le_refl,
    Nat.zero_le]
  exact Lvl.beqM_cost_le _ _

theorem TmLeaf.beqM_cost_le (a b : TmLeaf) : (a.beqM (m := Cost) b).cost ≤ a.lvlSize := by
  cases a <;> cases b <;> simp only [TmLeaf.beqM, TmLeaf.lvlSize, Cost.pure_cost, Nat.le_refl,
    Nat.zero_le, Cost.bind_cost]
  all_goals first
    | exact Lvl.beqM_cost_le _ _
    | (split <;> simp)
    | (rename_i l j l' j'
       have := Lvl.beqM_cost_le l l'
       have := Lvl.beqM_cost_le j j'
       split <;> (try simp only [Cost.pure_cost]) <;> omega)

theorem TyLeaf.beqM_val (a b : TyLeaf) : (a.beqM (m := Cost) b).val = decide (a = b) := by
  cases a <;> cases b <;> simp [TyLeaf.beqM, Lvl.beqM_val]

theorem TmLeaf.beqM_val (a b : TmLeaf) : (a.beqM (m := Cost) b).val = decide (a = b) := by
  cases a <;> cases b <;> simp only [TmLeaf.beqM, Cost.bind_val, Lvl.beqM_val] <;> try rfl
  all_goals first
    | (rename_i k k'; by_cases h : k = k' <;> simp [h]; done)
    | (rename_i l j l' j'; by_cases h : l = l' <;> simp [h, Lvl.beqM_val]; done)
    | simp

/-- The end of one case of `{Ty,Tm}.beqM_cost_le`: unfold the counts, split on each comparison's
    result, and add up the bounds. -/
local macro "beq_cost_finish" : tactic => `(tactic| (
  simp only [Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Ty.size, Tm.size, Ty.cofSize,
    Tm.cofSize, Ty.lvlSize, Tm.lvlSize]
  repeat (any_goals (first | split | simp only [Cost.bind_cost, Cost.pure_cost]))
  all_goals omega))

mutual
  theorem Ty.beqM_cost_le {d n : Nat} : (A B : Ty d n) →
      (A.beqM (m := Cost) B).cost ≤ A.size + A.cofSize + A.lvlSize
    | .leaf k, other => by
        unfold Ty.beqM
        split
        · rename_i k'
          have := TyLeaf.beqM_cost_le k k'
          beq_cost_finish
        · beq_cost_finish
    | .unOp op A, other => by
        unfold Ty.beqM
        split
        · rename_i op' A'
          have := Ty.beqM_cost_le A A'
          beq_cost_finish
        · beq_cost_finish
    | .sum A B, other => by
        unfold Ty.beqM
        split
        · rename_i A' B'
          have := Ty.beqM_cost_le A A'
          have := Ty.beqM_cost_le B B'
          beq_cost_finish
        · beq_cost_finish
    | .binder op A B, other => by
        unfold Ty.beqM
        split
        · rename_i op' A' B'
          have := Ty.beqM_cost_le A A'
          have := Ty.beqM_cost_le B B'
          beq_cost_finish
        · beq_cost_finish
    | .pathP A a0 a1, other => by
        unfold Ty.beqM
        split
        · rename_i A' a0' a1'
          have := Ty.beqM_cost_le A A'
          have := Tm.beqM_cost_le a0 a0'
          have := Tm.beqM_cost_le a1 a1'
          beq_cost_finish
        · beq_cost_finish
    | .el a, other => by
        unfold Ty.beqM
        split
        · rename_i a'
          have := Tm.beqM_cost_le a a'
          beq_cost_finish
        · beq_cost_finish
    | .glue φ T e B, other => by
        unfold Ty.beqM
        split
        · rename_i φ' T' e' B'
          have := Cof.beqM_cost_le φ φ'
          have := Ty.beqM_cost_le T T'
          have := Tm.beqM_cost_le e e'
          have := Ty.beqM_cost_le B B'
          beq_cost_finish
        · beq_cost_finish
    | .id A a0 a1, other => by
        unfold Ty.beqM
        split
        · rename_i A' a0' a1'
          have := Ty.beqM_cost_le A A'
          have := Tm.beqM_cost_le a0 a0'
          have := Tm.beqM_cost_le a1 a1'
          beq_cost_finish
        · beq_cost_finish
    | .quot A R, other => by
        unfold Ty.beqM
        split
        · rename_i A' R'
          have := Ty.beqM_cost_le A A'
          have := Ty.beqM_cost_le R R'
          beq_cost_finish
        · beq_cost_finish
    | .pushout A B C f g, other => by
        unfold Ty.beqM
        split
        · rename_i A' B' C' f' g'
          have := Ty.beqM_cost_le A A'
          have := Ty.beqM_cost_le B B'
          have := Ty.beqM_cost_le C C'
          have := Tm.beqM_cost_le f f'
          have := Tm.beqM_cost_le g g'
          beq_cost_finish
        · beq_cost_finish

  theorem Tm.beqM_cost_le {d n : Nat} : (a b : Tm d n) →
      (a.beqM (m := Cost) b).cost ≤ a.size + a.cofSize + a.lvlSize
    | .var x, other => by
        unfold Tm.beqM
        split
        · rename_i x'
          beq_cost_finish
        · beq_cost_finish
    | .const c us, other => by
        unfold Tm.beqM
        split
        · rename_i c' us'
          have := Lvl.listBeqM_cost_le us us'
          beq_cost_finish
        · beq_cost_finish
    | .leaf k, other => by
        unfold Tm.beqM
        split
        · rename_i k'
          have := TmLeaf.beqM_cost_le k k'
          beq_cost_finish
        · beq_cost_finish
    | .unOp op t, other => by
        unfold Tm.beqM
        split
        · rename_i op' t'
          have := Tm.beqM_cost_le t t'
          beq_cost_finish
        · beq_cost_finish
    | .binOp op a b, other => by
        unfold Tm.beqM
        split
        · rename_i op' a' b'
          have := Tm.beqM_cost_le a a'
          have := Tm.beqM_cost_le b b'
          beq_cost_finish
        · beq_cost_finish
    | .cBinder op a b, other => by
        unfold Tm.beqM
        split
        · rename_i op' a' b'
          have := Tm.beqM_cost_le a a'
          have := Tm.beqM_cost_le b b'
          beq_cost_finish
        · beq_cost_finish
    | .dim1 op t r, other => by
        unfold Tm.beqM
        split
        · rename_i op' t' r'
          have := Tm.beqM_cost_le t t'
          beq_cost_finish
        · beq_cost_finish
    | .triDim1 op a b c r, other => by
        unfold Tm.beqM
        split
        · rename_i op' a' b' c' r'
          have := Tm.beqM_cost_le a a'
          have := Tm.beqM_cost_le b b'
          have := Tm.beqM_cost_le c c'
          beq_cost_finish
        · beq_cost_finish
    | .coeHit A r r2 b, other => by
        unfold Tm.beqM
        split
        · rename_i A' r' r2' b'
          have := Ty.beqM_cost_le A A'
          have := Tm.beqM_cost_le b b'
          beq_cost_finish
        · beq_cost_finish
    | .emptyRec C t, other => by
        unfold Tm.beqM
        split
        · rename_i C' t'
          have := Ty.beqM_cost_le C C'
          have := Tm.beqM_cost_le t t'
          beq_cost_finish
        · beq_cost_finish
    | .boolRec C t u0 u1, other => by
        unfold Tm.beqM
        split
        · rename_i C' t' u0' u1'
          have := Ty.beqM_cost_le C C'
          have := Tm.beqM_cost_le t t'
          have := Tm.beqM_cost_le u0 u0'
          have := Tm.beqM_cost_le u1 u1'
          beq_cost_finish
        · beq_cost_finish
    | .natRec C z s t, other => by
        unfold Tm.beqM
        split
        · rename_i C' z' s' t'
          have := Ty.beqM_cost_le C C'
          have := Tm.beqM_cost_le z z'
          have := Tm.beqM_cost_le s s'
          have := Tm.beqM_cost_le t t'
          beq_cost_finish
        · beq_cost_finish
    | .sumRec C u v t, other => by
        unfold Tm.beqM
        split
        · rename_i C' u' v' t'
          have := Ty.beqM_cost_le C C'
          have := Tm.beqM_cost_le u u'
          have := Tm.beqM_cost_le v v'
          have := Tm.beqM_cost_le t t'
          beq_cost_finish
        · beq_cost_finish
    | .lam A t, other => by
        unfold Tm.beqM
        split
        · rename_i A' t'
          have := Ty.beqM_cost_le A A'
          have := Tm.beqM_cost_le t t'
          beq_cost_finish
        · beq_cost_finish
    | .plam t, other => by
        unfold Tm.beqM
        split
        · rename_i t'
          have := Tm.beqM_cost_le t t'
          beq_cost_finish
        · beq_cost_finish
    | .split φ t ψ u, other => by
        unfold Tm.beqM
        split
        · rename_i φ' t' ψ' u'
          have := Cof.beqM_cost_le φ φ'
          have := Tm.beqM_cost_le t t'
          have := Cof.beqM_cost_le ψ ψ'
          have := Tm.beqM_cost_le u u'
          beq_cost_finish
        · beq_cost_finish
    | .com A r r2 φ t b, other => by
        unfold Tm.beqM
        split
        · rename_i A' r' r2' φ' t' b'
          have := Ty.beqM_cost_le A A'
          have := Cof.beqM_cost_le φ φ'
          have := Tm.beqM_cost_le t t'
          have := Tm.beqM_cost_le b b'
          beq_cost_finish
        · beq_cost_finish
    | .fhcom A r r2 φ t b, other => by
        unfold Tm.beqM
        split
        · rename_i A' r' r2' φ' t' b'
          have := Ty.beqM_cost_le A A'
          have := Cof.beqM_cost_le φ φ'
          have := Tm.beqM_cost_le t t'
          have := Tm.beqM_cost_le b b'
          beq_cost_finish
        · beq_cost_finish
    | .ann t A, other => by
        unfold Tm.beqM
        split
        · rename_i t' A'
          have := Tm.beqM_cost_le t t'
          have := Ty.beqM_cost_le A A'
          beq_cost_finish
        · beq_cost_finish
    | .cPathP a a0 a1, other => by
        unfold Tm.beqM
        split
        · rename_i a' a0' a1'
          have := Tm.beqM_cost_le a a'
          have := Tm.beqM_cost_le a0 a0'
          have := Tm.beqM_cost_le a1 a1'
          beq_cost_finish
        · beq_cost_finish
    | .cGlue φ t e b, other => by
        unfold Tm.beqM
        split
        · rename_i φ' t' e' b'
          have := Cof.beqM_cost_le φ φ'
          have := Tm.beqM_cost_le t t'
          have := Tm.beqM_cost_le e e'
          have := Tm.beqM_cost_le b b'
          beq_cost_finish
        · beq_cost_finish
    | .glueTm φ T e B t a, other => by
        unfold Tm.beqM
        split
        · rename_i φ' T' e' B' t' a'
          have := Cof.beqM_cost_le φ φ'
          have := Ty.beqM_cost_le T T'
          have := Tm.beqM_cost_le e e'
          have := Ty.beqM_cost_le B B'
          have := Tm.beqM_cost_le t t'
          have := Tm.beqM_cost_le a a'
          beq_cost_finish
        · beq_cost_finish
    | .unglue φ e B g, other => by
        unfold Tm.beqM
        split
        · rename_i φ' e' B' g'
          have := Cof.beqM_cost_le φ φ'
          have := Tm.beqM_cost_le e e'
          have := Ty.beqM_cost_le B B'
          have := Tm.beqM_cost_le g g'
          beq_cost_finish
        · beq_cost_finish
    | .listRec C z c xs, other => by
        unfold Tm.beqM
        split
        · rename_i C' z' c' xs'
          have := Ty.beqM_cost_le C C'
          have := Tm.beqM_cost_le z z'
          have := Tm.beqM_cost_le c c'
          have := Tm.beqM_cost_le xs xs'
          beq_cost_finish
        · beq_cost_finish
    | .loop r, other => by
        unfold Tm.beqM
        split
        · rename_i r'
          beq_cost_finish
        · beq_cost_finish
    | .s1Rec C b l x, other => by
        unfold Tm.beqM
        split
        · rename_i C' b' l' x'
          have := Ty.beqM_cost_le C C'
          have := Tm.beqM_cost_le b b'
          have := Tm.beqM_cost_le l l'
          have := Tm.beqM_cost_le x x'
          beq_cost_finish
        · beq_cost_finish
    | .suspRec C nT sT mt x, other => by
        unfold Tm.beqM
        split
        · rename_i C' nT' sT' mt' x'
          have := Ty.beqM_cost_le C C'
          have := Tm.beqM_cost_le nT nT'
          have := Tm.beqM_cost_le sT sT'
          have := Tm.beqM_cost_le mt mt'
          have := Tm.beqM_cost_le x x'
          beq_cost_finish
        · beq_cost_finish
    | .squash x y r, other => by
        unfold Tm.beqM
        split
        · rename_i x' y' r'
          have := Tm.beqM_cost_le x x'
          have := Tm.beqM_cost_le y y'
          beq_cost_finish
        · beq_cost_finish
    | .truncRec C f sq x, other => by
        unfold Tm.beqM
        split
        · rename_i C' f' sq' x'
          have := Ty.beqM_cost_le C C'
          have := Tm.beqM_cost_le f f'
          have := Tm.beqM_cost_le sq sq'
          have := Tm.beqM_cost_le x x'
          beq_cost_finish
        · beq_cost_finish
    | .idIn φ p, other => by
        unfold Tm.beqM
        split
        · rename_i φ' p'
          have := Cof.beqM_cost_le φ φ'
          have := Tm.beqM_cost_le p p'
          beq_cost_finish
        · beq_cost_finish
    | .idRec A a0 C dT e, other => by
        unfold Tm.beqM
        split
        · rename_i A' a0' C' dT' e'
          have := Ty.beqM_cost_le A A'
          have := Tm.beqM_cost_le a0 a0'
          have := Ty.beqM_cost_le C C'
          have := Tm.beqM_cost_le dT dT'
          have := Tm.beqM_cost_le e e'
          beq_cost_finish
        · beq_cost_finish
    | .cId a a0 a1, other => by
        unfold Tm.beqM
        split
        · rename_i a' a0' a1'
          have := Tm.beqM_cost_le a a'
          have := Tm.beqM_cost_le a0 a0'
          have := Tm.beqM_cost_le a1 a1'
          beq_cost_finish
        · beq_cost_finish
    | .quotTrunc x y p q r s, other => by
        unfold Tm.beqM
        split
        · rename_i x' y' p' q' r' s'
          have := Tm.beqM_cost_le x x'
          have := Tm.beqM_cost_le y y'
          have := Tm.beqM_cost_le p p'
          have := Tm.beqM_cost_le q q'
          beq_cost_finish
        · beq_cost_finish
    | .quotRec C f eq tr x, other => by
        unfold Tm.beqM
        split
        · rename_i C' f' eq' tr' x'
          have := Ty.beqM_cost_le C C'
          have := Tm.beqM_cost_le f f'
          have := Tm.beqM_cost_le eq eq'
          have := Tm.beqM_cost_le tr tr'
          have := Tm.beqM_cost_le x x'
          beq_cost_finish
        · beq_cost_finish
    | .cQuot a r, other => by
        unfold Tm.beqM
        split
        · rename_i a' r'
          have := Tm.beqM_cost_le a a'
          have := Tm.beqM_cost_le r r'
          beq_cost_finish
        · beq_cost_finish
    | .pushoutRec M fl fr fg x, other => by
        unfold Tm.beqM
        split
        · rename_i M' fl' fr' fg' x'
          have := Ty.beqM_cost_le M M'
          have := Tm.beqM_cost_le fl fl'
          have := Tm.beqM_cost_le fr fr'
          have := Tm.beqM_cost_le fg fg'
          have := Tm.beqM_cost_le x x'
          beq_cost_finish
        · beq_cost_finish
    | .cPushout a b c f g, other => by
        unfold Tm.beqM
        split
        · rename_i a' b' c' f' g'
          have := Tm.beqM_cost_le a a'
          have := Tm.beqM_cost_le b b'
          have := Tm.beqM_cost_le c c'
          have := Tm.beqM_cost_le f f'
          have := Tm.beqM_cost_le g g'
          beq_cost_finish
        · beq_cost_finish
end

/-- One case of `{Ty,Tm}.beqM_val`; see `beq_id_case` in `Feijoa/Syntax/TermEq.lean`. -/
local macro "beq_val_case" : tactic => `(tactic| (
  first | intro b | rename_i b
  first | unfold Ty.beqM | unfold Tm.beqM
  split
  all_goals try simp only [Cost.bind_val, Cost.pure_val, Cost.tick_val,
      TyLeaf.beqM_val, TmLeaf.beqM_val, Cof.beqM_val,
      Lvl.listBeqM_val, Dim.beq_eq_decide, TyUnOp.beq_eq_decide, BinderKind.beq_eq_decide,
      TmUnOp.beq_eq_decide, TmBinOp.beq_eq_decide, TmDim1Op.beq_eq_decide,
      TmTriDim1Op.beq_eq_decide, Fin.val_inj, *]
  all_goals repeat' (split <;> (try simp only [Cost.bind_val, Cost.pure_val, Cost.tick_val,
      TyLeaf.beqM_val, TmLeaf.beqM_val, Cof.beqM_val,
      Lvl.listBeqM_val, Dim.beq_eq_decide, TyUnOp.beq_eq_decide, BinderKind.beq_eq_decide,
      TmUnOp.beq_eq_decide, TmBinOp.beq_eq_decide, TmDim1Op.beq_eq_decide,
      TmTriDim1Op.beq_eq_decide, Fin.val_inj, *] at *))
  all_goals try simp_all
  all_goals (intro h; subst h; rename_i hne; first | (apply hne <;> rfl) | simp at hne)))

theorem Ty.beqM_val {d n : Nat} (A B : Ty d n) : (A.beqM (m := Cost) B).val = decide (A = B) := by
  revert B
  induction A using Ty.rec
    (motive_2 := fun _ _ a => ∀ b, (a.beqM (m := Cost) b).val = decide (a = b))
  all_goals beq_val_case

theorem Tm.beqM_val {d n : Nat} (a b : Tm d n) : (a.beqM (m := Cost) b).val = decide (a = b) := by
  revert b
  induction a using Tm.rec
    (motive_1 := fun _ _ A => ∀ B, (A.beqM (m := Cost) B).val = decide (A = B))
  all_goals beq_val_case


end Feijoa.Syntax
