import Feijoa.Cost.Steps
import Feijoa.Syntax.Room
import Feijoa.Syntax.TermEq
import Feijoa.Extract.Residualize.BaseDefs

/-!
# Reading a term up to a limit, and comparing two terms (`Feijoa.Cost.Room`)

`t.weight` is the number of nodes of a term written out, with those of its cofibrations and levels.

- `t.room r` takes at most `6 * r + 1` steps, however large `t` is, and if some of `r` is left, then `t.weight` is less
  than `r` (`{Ty,Tm}.room_le`).
- Comparing two terms takes at most `4 * t.weight` steps, where `t` is either of the two (`{Ty,Tm}.beqFast_steps_le`).
-/

namespace Feijoa.Syntax

/-! ## The nodes of a term -/

def Lvl.weight : Lvl → Nat
  | .zero | .lvar _ => 1
  | .succ l => 1 + l.weight
  | .lmax a b => 1 + a.weight + b.weight

def Lvl.listWeight : List Lvl → Nat
  | [] => 0
  | l :: ls => 1 + l.weight + listWeight ls

def TyLeaf.weight : TyLeaf → Nat
  | .u l => l.weight
  | _ => 0

def TmLeaf.weight : TmLeaf → Nat
  | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => l.weight
  | .cU l j => l.weight + j.weight
  | _ => 0

mutual
  /-- The nodes of the type, with those of its cofibrations and levels. -/
  def Ty.weight {d n : Nat} : Ty d n → Nat
    | .leaf k => 1 + k.weight
    | .unOp _ A => 1 + A.weight
    | .sum A B => 1 + A.weight + B.weight
    | .binder _ A B => 1 + A.weight + B.weight
    | .pathP A a0 a1 => 1 + A.weight + a0.weight + a1.weight
    | .el a => 1 + a.weight
    | .glue φ T e B => 1 + φ.size + T.weight + e.weight + B.weight
    | .id A a0 a1 => 1 + A.weight + a0.weight + a1.weight
    | .quot A R => 1 + A.weight + R.weight
    | .pushout A B C f g => 1 + A.weight + B.weight + C.weight + f.weight + g.weight

  /-- The same for a term. -/
  def Tm.weight {d n : Nat} : Tm d n → Nat
    | .var _ => 1
    | .const _ ls => 1 + Lvl.listWeight ls
    | .leaf k => 1 + k.weight
    | .unOp _ t => 1 + t.weight
    | .binOp _ a b => 1 + a.weight + b.weight
    | .cBinder _ a b => 1 + a.weight + b.weight
    | .dim1 _ t _ => 1 + t.weight
    | .triDim1 _ a b c _ => 1 + a.weight + b.weight + c.weight
    | .coeHit A _ _ b => 1 + A.weight + b.weight
    | .emptyRec C t => 1 + C.weight + t.weight
    | .boolRec C t u0 u1 => 1 + C.weight + t.weight + u0.weight + u1.weight
    | .natRec C z s t => 1 + C.weight + z.weight + s.weight + t.weight
    | .sumRec C u v t => 1 + C.weight + u.weight + v.weight + t.weight
    | .lam A t => 1 + A.weight + t.weight
    | .plam t => 1 + t.weight
    | .split φ t ψ u => 1 + φ.size + ψ.size + t.weight + u.weight
    | .com A _ _ φ t b => 1 + φ.size + A.weight + t.weight + b.weight
    | .fhcom A _ _ φ t b => 1 + φ.size + A.weight + t.weight + b.weight
    | .ann t A => 1 + t.weight + A.weight
    | .cPathP a a0 a1 => 1 + a.weight + a0.weight + a1.weight
    | .cGlue φ t e b => 1 + φ.size + t.weight + e.weight + b.weight
    | .glueTm φ T e B t a => 1 + φ.size + T.weight + e.weight + B.weight + t.weight + a.weight
    | .unglue φ e B g => 1 + φ.size + e.weight + B.weight + g.weight
    | .listRec C z c xs => 1 + C.weight + z.weight + c.weight + xs.weight
    | .loop _ => 1
    | .s1Rec C b l x => 1 + C.weight + b.weight + l.weight + x.weight
    | .squash x y _ => 1 + x.weight + y.weight
    | .truncRec C f sq x => 1 + C.weight + f.weight + sq.weight + x.weight
    | .idIn φ p => 1 + φ.size + p.weight
    | .idRec A a0 C dT e => 1 + A.weight + a0.weight + C.weight + dT.weight + e.weight
    | .cId a a0 a1 => 1 + a.weight + a0.weight + a1.weight
    | .quotTrunc x y p q _ _ => 1 + x.weight + y.weight + p.weight + q.weight
    | .quotRec C f eq tr x => 1 + C.weight + f.weight + eq.weight + tr.weight + x.weight
    | .cQuot a R => 1 + a.weight + R.weight
    | .pushoutRec M fl fr fg x => 1 + M.weight + fl.weight + fr.weight + fg.weight + x.weight
    | .cPushout a b c f g => 1 + a.weight + b.weight + c.weight + f.weight + g.weight
end

/-! ## Counting up to a limit -/

count_steps Lvl.room Lvl.listRoom Cof.room TyLeaf.room TmLeaf.room Tm.room

/-- `omega` for a statement of three parts. For all three at once, it would use `Classical.choice`. -/
local macro "room_end" : tactic => `(tactic|
  exact ⟨by omega, by first | omega | exact .inl rfl | exact .inl trivial, by omega⟩)

theorem Lvl.room_le (l : Lvl) : ∀ r, l.room r ≤ r ∧ (l.room r = 0 ∨ l.weight + l.room r ≤ r) ∧ room.steps l r + 6 * l.room r ≤ 6 * r + 1 := by
  induction l <;> intro r <;> cases r <;> unfold_steps <;> simp only [room, weight] <;> use_bounds [] <;>
  room_end

theorem Lvl.listRoom_le (ls : List Lvl) :
    ∀ r, listRoom ls r ≤ r ∧ (listRoom ls r = 0 ∨ listWeight ls + listRoom ls r ≤ r) ∧ listRoom.steps ls r + 6 * listRoom ls r ≤ 6 * r + 1 := by
  induction ls <;> intro r <;> cases r <;> unfold_steps <;> simp only [listRoom, listWeight] <;>
    use_bounds [Lvl.room_le] <;>
  room_end

theorem Cof.room_le {d : Nat} (φ : Cof d) :
    ∀ r, φ.room r ≤ r ∧ (φ.room r = 0 ∨ φ.size + φ.room r ≤ r) ∧ room.steps φ r + 6 * φ.room r ≤ 6 * r + 1 := by
  induction φ <;> intro r <;> cases r <;> unfold_steps <;> simp only [room, size] <;> use_bounds [] <;>
  room_end

theorem TyLeaf.room_le (k : TyLeaf) (r : Nat) :
    k.room r ≤ r ∧ (k.room r = 0 ∨ k.weight + k.room r ≤ r) ∧ room.steps k r + 6 * k.room r ≤ 6 * r + 2 := by
  cases k <;> unfold_steps <;> simp only [room, weight] <;> use_bounds [Lvl.room_le] <;>
  room_end

theorem TmLeaf.room_le (k : TmLeaf) (r : Nat) :
    k.room r ≤ r ∧ (k.room r = 0 ∨ k.weight + k.room r ≤ r) ∧ room.steps k r + 6 * k.room r ≤ 6 * r + 3 := by
  cases k <;> unfold_steps <;> simp only [room, weight] <;> use_bounds [Lvl.room_le] <;>
  room_end

local macro "room_node" : tactic => `(tactic|
  (intros; rename Nat => r; cases r <;> unfold_steps <;> simp only [Ty.room, Tm.room, Ty.weight, Tm.weight] <;>
   use_bounds [Lvl.listRoom_le, Cof.room_le, TyLeaf.room_le, TmLeaf.room_le] <;>
   room_end))

/-- Counting the nodes of a type takes at most six steps for each node counted, and one more. If some of `r` is left, all
    nodes are counted. -/
theorem Ty.room_le {d n : Nat} (A : Ty d n) :
    ∀ r, A.room r ≤ r ∧ (A.room r = 0 ∨ A.weight + A.room r ≤ r) ∧ room.steps A r + 6 * A.room r ≤ 6 * r + 1 := by
  induction A using Ty.rec (motive_2 := fun {d n} t => ∀ r, t.room r ≤ r ∧ (t.room r = 0 ∨ t.weight + t.room r ≤ r) ∧
    Tm.room.steps t r + 6 * t.room r ≤ 6 * r + 1)
  all_goals room_node

/-- The same for a term. -/
theorem Tm.room_le {d n : Nat} (t : Tm d n) :
    ∀ r, t.room r ≤ r ∧ (t.room r = 0 ∨ t.weight + t.room r ≤ r) ∧ room.steps t r + 6 * t.room r ≤ 6 * r + 1 := by
  induction t using Tm.rec (motive_1 := fun {d n} A => ∀ r, A.room r ≤ r ∧ (A.room r = 0 ∨ A.weight + A.room r ≤ r) ∧
    Ty.room.steps A r + 6 * A.room r ≤ 6 * r + 1)
  all_goals room_node

/-! ### The steps alone -/

theorem Lvl.room_steps_le (l : Lvl) (r : Nat) : room.steps l r ≤ 6 * r + 1 := by have := l.room_le r; omega
theorem Lvl.listRoom_steps_le (ls : List Lvl) (r : Nat) : listRoom.steps ls r ≤ 6 * r + 1 := by
  have := listRoom_le ls r; omega
theorem Cof.room_steps_le {d : Nat} (φ : Cof d) (r : Nat) : room.steps φ r ≤ 6 * r + 1 := by have := φ.room_le r; omega
theorem Ty.room_steps_le {d n : Nat} (A : Ty d n) (r : Nat) : room.steps A r ≤ 6 * r + 1 := by have := A.room_le r; omega
theorem Tm.room_steps_le {d n : Nat} (t : Tm d n) (r : Nat) : room.steps t r ≤ 6 * r + 1 := by have := t.room_le r; omega

/-! ## The other measures -/

theorem Ty.size_le_weight {d n : Nat} (A : Ty d n) : A.size + A.cofSize ≤ A.weight := by
  induction A using Ty.rec (motive_2 := fun {d n} t => t.size + t.cofSize ≤ t.weight) <;>
    simp only [size, cofSize, weight, Tm.size, Tm.cofSize, Tm.weight] <;> omega

theorem Tm.size_le_weight {d n : Nat} (t : Tm d n) : t.size + t.cofSize ≤ t.weight := by
  induction t using Tm.rec (motive_1 := fun {d n} A => A.size + A.cofSize ≤ A.weight) <;>
    simp only [size, cofSize, weight, Ty.size, Ty.cofSize, Ty.weight] <;> omega

theorem Ty.weight_dsubst {d n : Nat} (A : Ty d n) : ∀ {k : Nat} (σ : DSub k d), (A.dsubst σ).weight = A.weight := by
  induction A using Ty.rec (motive_2 := fun {d n} t => ∀ {k : Nat} (σ : DSub k d), (t.dsubst σ).weight = t.weight) <;>
    intros <;> simp only [dsubst, Tm.dsubst, weight, Tm.weight, Cof.size_dsubst, *]

theorem Ty.weight_tren {d n : Nat} (A : Ty d n) : ∀ {m : Nat} (ρ : TRen m n), (A.tren ρ).weight = A.weight := by
  induction A using Ty.rec (motive_2 := fun {d n} t => ∀ {m : Nat} (ρ : TRen m n), (t.tren ρ).weight = t.weight) <;>
    intros <;> simp only [tren, Tm.tren, weight, Tm.weight, *]

theorem Ty.weight_shiftDT {d n d' n' : Nat} (dc dd : Nat) (hd : d + dd ≤ d') (tc td : Nat) (hn : n + td ≤ n')
    (A : Ty d n) : (A.shiftDT dc dd hd tc td hn).weight = A.weight := by
  rw [shiftDT_eq, weight_tren, weight_dsubst]

theorem Ty.weight_renumber (ρ : Nat → Nat) {d n : Nat} (A : Ty d n) :
    ∀ (k m : Nat), (A.renumber ρ k (m := m)).weight = A.weight := by
  induction A using Ty.rec (motive_2 := fun {d n} t => ∀ (k m : Nat), (t.renumber ρ k (m := m)).weight = t.weight) <;>
    intros <;> simp only [renumber, Tm.renumber, weight, Tm.weight, *]

theorem Tm.weight_renumber (ρ : Nat → Nat) {d n : Nat} (t : Tm d n) (k m : Nat) :
    (t.renumber ρ k (m := m)).weight = t.weight := by
  have h := Ty.weight_renumber ρ (.el t) k m
  simp only [Ty.renumber, Ty.weight] at h; omega

/-! ## Comparing -/

count_steps Dim.beq TyUnOp.beq BinderKind.beq TmUnOp.beq TmBinOp.beq TmDim1Op.beq TmTriDim1Op.beq
  Lvl.beqFast Lvl.listBeqFast Cof.beqFast TyLeaf.beqFast TmLeaf.beqFast Tm.beqFast

theorem Lvl.beqFast_steps_le (l : Lvl) : ∀ m, beqFast.steps l m ≤ 2 * m.weight := by
  induction l <;> intro m <;> cases m <;> unfold_steps <;> simp only [weight] <;> (repeat' split) <;>
    use_bounds [] <;> omega

theorem Lvl.listBeqFast_steps_le (l : List Lvl) : ∀ m, listBeqFast.steps l m ≤ 2 * listWeight m + 1 := by
  induction l <;> intro m <;> cases m <;> unfold_steps <;> simp only [listWeight] <;> (repeat' split) <;>
    use_bounds [Lvl.beqFast_steps_le] <;> omega

theorem Dim.beq_steps_le {d : Nat} (r s : Dim d) : beq.steps r s ≤ 1 := by
  cases r <;> cases s <;> unfold_steps <;> (repeat' split) <;> omega

theorem Cof.beqFast_steps_le {d : Nat} (φ : Cof d) : ∀ ψ, beqFast.steps φ ψ ≤ 4 * ψ.size := by
  induction φ <;> intro ψ <;> cases ψ <;> unfold_steps <;> simp only [size] <;> (repeat' split) <;>
    use_bounds [Dim.beq_steps_le] <;> omega

theorem TyLeaf.beqFast_steps_le (k l : TyLeaf) : beqFast.steps k l ≤ 2 * l.weight + 1 := by
  cases k <;> cases l <;> unfold_steps <;> simp only [weight] <;> use_bounds [Lvl.beqFast_steps_le] <;> omega

theorem TmLeaf.beqFast_steps_le (k l : TmLeaf) : beqFast.steps k l ≤ 2 * l.weight + 2 := by
  cases k <;> cases l <;> unfold_steps <;> simp only [weight] <;> (repeat' split) <;>
    use_bounds [Lvl.beqFast_steps_le] <;> omega

theorem TyUnOp.beq_steps_le (a b : TyUnOp) : beq.steps a b ≤ 1 := by cases a <;> cases b <;> exact Nat.le_refl _
theorem BinderKind.beq_steps_le (a b : BinderKind) : beq.steps a b ≤ 1 := by
  cases a <;> cases b <;> exact Nat.le_refl _
theorem TmUnOp.beq_steps_le (a b : TmUnOp) : beq.steps a b ≤ 1 := by cases a <;> cases b <;> exact Nat.le_refl _
theorem TmBinOp.beq_steps_le (a b : TmBinOp) : beq.steps a b ≤ 1 := by cases a <;> cases b <;> exact Nat.le_refl _
theorem TmDim1Op.beq_steps_le (a b : TmDim1Op) : beq.steps a b ≤ 1 := by cases a <;> cases b <;> exact Nat.le_refl _
theorem TmTriDim1Op.beq_steps_le (a b : TmTriDim1Op) : beq.steps a b ≤ 1 := by
  cases a <;> cases b <;> exact Nat.le_refl _

theorem Ty.weight_pos {d n : Nat} (A : Ty d n) : 1 ≤ A.weight := by cases A <;> simp only [weight] <;> omega
theorem Tm.weight_pos {d n : Nat} (t : Tm d n) : 1 ≤ t.weight := by cases t <;> simp only [weight] <;> omega

local macro "beq_node" : tactic => `(tactic|
  (intros; unfold_steps; (repeat' split) <;> (try simp only [Ty.weight, Tm.weight]) <;>
   use_bounds [Dim.beq_steps_le, Cof.beqFast_steps_le, Lvl.listBeqFast_steps_le, TyLeaf.beqFast_steps_le,
     TmLeaf.beqFast_steps_le, TyUnOp.beq_steps_le, BinderKind.beq_steps_le, TmUnOp.beq_steps_le,
     TmBinOp.beq_steps_le, TmDim1Op.beq_steps_le, TmTriDim1Op.beq_steps_le] <;> first
    | omega
    | exact Nat.le_trans (Ty.weight_pos _) (Nat.le_mul_of_pos_left _ (by decide))
    | exact Nat.le_trans (Tm.weight_pos _) (Nat.le_mul_of_pos_left _ (by decide))))

/-- Comparing with a type takes at most four steps for each of its nodes. -/
theorem Ty.beqFast_steps_le {d n : Nat} (A : Ty d n) : ∀ B, beqFast.steps A B ≤ 4 * B.weight := by
  induction A using Ty.rec (motive_2 := fun {d n} t => ∀ u, Tm.beqFast.steps t u ≤ 4 * u.weight)
  all_goals beq_node

/-- The same for a term. -/
theorem Tm.beqFast_steps_le {d n : Nat} (t : Tm d n) : ∀ u, beqFast.steps t u ≤ 4 * u.weight := by
  induction t using Tm.rec (motive_1 := fun {d n} A => ∀ B, Ty.beqFast.steps A B ≤ 4 * B.weight)
  all_goals beq_node

end Feijoa.Syntax
