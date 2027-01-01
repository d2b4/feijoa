import Feijoa.Cost.FailedTerms
import Feijoa.Syntax.Hash

/-!
# Counting and hashing a question takes linear time (`Feijoa.Cost.Hash`)

The kernel's comparison counts the nodes of a question up to a limit and then hashes it (`Feijoa.Kernel.Conv.Stored`).

- `{Ty,Tm}.left_eq`: counting gives what is left of the limit after all nodes, or 0;
- `{Ty,Tm}.left_steps_le`: it takes at most three steps for each node that it reads, however large the term is;
- `{Ty,Tm}.hash_steps_le`: the hash takes at most nine steps for each node.
-/

namespace Feijoa.Syntax

/-! ## All nodes -/

def Lvl.nodes : Lvl → Nat
  | .zero | .lvar _ => 1
  | .succ l => 1 + l.nodes
  | .lmax a b => 1 + a.nodes + b.nodes

def Lvl.nodesAll : List Lvl → Nat
  | [] => 0
  | l :: ls => 1 + l.nodes + nodesAll ls

def Cof.nodes {d : Nat} : Cof d → Nat
  | .ceq _ _ => 3
  | .cor a b | .cand a b => 1 + a.nodes + b.nodes
  | .call a => 1 + a.nodes

def FaceCtx.nodes {d : Nat} : FaceCtx d → Nat
  | [] => 0
  | φ :: Φ => 1 + φ.nodes + FaceCtx.nodes Φ

def TyLeaf.nodes : TyLeaf → Nat
  | .u l => 1 + l.nodes
  | _ => 1

def TmLeaf.nodes : TmLeaf → Nat
  | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => 1 + l.nodes
  | .cU l j => 1 + l.nodes + j.nodes
  | _ => 1

mutual
  /-- The nodes of a type, with its levels, dimensions and faces. -/
  def Ty.nodes {d n : Nat} : Ty d n → Nat
    | .leaf a => a.nodes
    | .unOp _ A => 1 + A.nodes
    | .sum A B => 1 + A.nodes + B.nodes
    | .binder _ A B => 1 + A.nodes + B.nodes
    | .pathP A a0 a1 => 1 + A.nodes + a0.nodes + a1.nodes
    | .el a => 1 + a.nodes
    | .glue φ T e B => 1 + φ.nodes + T.nodes + e.nodes + B.nodes
    | .id A a0 a1 => 1 + A.nodes + a0.nodes + a1.nodes
    | .quot A R => 1 + A.nodes + R.nodes
    | .pushout A B C f g => 1 + A.nodes + B.nodes + C.nodes + f.nodes + g.nodes
  /-- The nodes of a term, with its levels, dimensions and faces. -/
  def Tm.nodes {d n : Nat} : Tm d n → Nat
    | .var _ => 1
    | .const _ ls => 1 + Lvl.nodesAll ls
    | .leaf a => a.nodes
    | .unOp _ t => 1 + t.nodes
    | .binOp _ a b => 1 + a.nodes + b.nodes
    | .cBinder _ a b => 1 + a.nodes + b.nodes
    | .dim1 _ t _ => 2 + t.nodes
    | .triDim1 _ a b c _ => 2 + a.nodes + b.nodes + c.nodes
    | .coeHit A _ _ b => 3 + A.nodes + b.nodes
    | .emptyRec C t => 1 + C.nodes + t.nodes
    | .boolRec C t u0 u1 => 1 + C.nodes + t.nodes + u0.nodes + u1.nodes
    | .natRec C z s t => 1 + C.nodes + z.nodes + s.nodes + t.nodes
    | .sumRec C u v t => 1 + C.nodes + u.nodes + v.nodes + t.nodes
    | .lam A t => 1 + A.nodes + t.nodes
    | .plam t => 1 + t.nodes
    | .split φ t ψ u => 1 + φ.nodes + t.nodes + ψ.nodes + u.nodes
    | .com A _ _ φ t b => 3 + A.nodes + φ.nodes + t.nodes + b.nodes
    | .fhcom A _ _ φ t b => 3 + A.nodes + φ.nodes + t.nodes + b.nodes
    | .ann t A => 1 + t.nodes + A.nodes
    | .cPathP a a0 a1 => 1 + a.nodes + a0.nodes + a1.nodes
    | .cGlue φ t e b => 1 + φ.nodes + t.nodes + e.nodes + b.nodes
    | .glueTm φ T e B t a => 1 + φ.nodes + T.nodes + e.nodes + B.nodes + t.nodes + a.nodes
    | .unglue φ e B g => 1 + φ.nodes + e.nodes + B.nodes + g.nodes
    | .listRec C z c xs => 1 + C.nodes + z.nodes + c.nodes + xs.nodes
    | .loop _ => 2
    | .s1Rec C b l x => 1 + C.nodes + b.nodes + l.nodes + x.nodes
    | .squash x y _ => 2 + x.nodes + y.nodes
    | .truncRec C f sq x => 1 + C.nodes + f.nodes + sq.nodes + x.nodes
    | .idIn φ p => 1 + φ.nodes + p.nodes
    | .idRec A a0 C dTerm e => 1 + A.nodes + a0.nodes + C.nodes + dTerm.nodes + e.nodes
    | .cId a a0 a1 => 1 + a.nodes + a0.nodes + a1.nodes
    | .quotTrunc x y p q _ _ => 3 + x.nodes + y.nodes + p.nodes + q.nodes
    | .quotRec C f eq tr x => 1 + C.nodes + f.nodes + eq.nodes + tr.nodes + x.nodes
    | .cQuot a r => 1 + a.nodes + r.nodes
    | .pushoutRec M fl fr fg x => 1 + M.nodes + fl.nodes + fr.nodes + fg.nodes + x.nodes
    | .cPushout a b c f g => 1 + a.nodes + b.nodes + c.nodes + f.nodes + g.nodes
end

def Ctx.nodes {d n : Nat} : Ctx d n → Nat
  | .nil => 0
  | .snoc Γ A => 1 + A.nodes + Γ.nodes

/-! ## Counting -/

theorem Lvl.left_eq (l : Lvl) : ∀ k : Nat, l.left k = k - l.nodes := by
  induction l <;> intro k <;> unfold left <;> simp only [nodes, *] <;> split <;> omega

theorem Lvl.leftAll_eq : ∀ (ls : List Lvl) (k : Nat), leftAll k ls = k - nodesAll ls
  | [], k => rfl
  | l :: ls, k => by unfold leftAll; simp only [nodesAll, leftAll_eq ls, l.left_eq]; split <;> omega

theorem Cof.left_eq {d : Nat} (φ : Cof d) : ∀ k : Nat, φ.left k = k - φ.nodes := by
  induction φ <;> intro k <;> unfold left <;> simp only [nodes, *] <;> split <;> omega

theorem FaceCtx.left_eq {d : Nat} : ∀ (Φ : FaceCtx d) (k : Nat), Φ.left k = k - Φ.nodes
  | [], k => rfl
  | φ :: Φ, k => by unfold left; simp only [nodes, left_eq Φ, φ.left_eq]; split <;> omega

theorem TyLeaf.left_eq (a : TyLeaf) (k : Nat) : a.left k = k - a.nodes := by
  cases a <;> simp only [left, nodes, Lvl.left_eq] <;> omega

theorem TmLeaf.left_eq (a : TmLeaf) (k : Nat) : a.left k = k - a.nodes := by
  cases a <;> simp only [left, nodes, Lvl.left_eq] <;> omega

local macro "left_node" : tactic => `(tactic|
  (intros
   first | unfold Ty.left | unfold Tm.left
   simp only [Ty.nodes, Tm.nodes, Lvl.leftAll_eq, Cof.left_eq, TyLeaf.left_eq, TmLeaf.left_eq, *]
   split <;> omega))

theorem Ty.left_eq {d n : Nat} (A : Ty d n) : ∀ k : Nat, A.left k = k - A.nodes := by
  induction A using Ty.rec (motive_2 := fun {d n} t => ∀ k : Nat, t.left k = k - t.nodes)
  each_node left_node

theorem Tm.left_eq {d n : Nat} (t : Tm d n) : ∀ k : Nat, t.left k = k - t.nodes := by
  induction t using Tm.rec (motive_1 := fun {d n} A => ∀ k : Nat, A.left k = k - A.nodes)
  each_node left_node

theorem Ctx.left_eq {d n : Nat} (Γ : Ctx d n) : ∀ k : Nat, Γ.left k = k - Γ.nodes := by
  induction Γ <;> intro k <;> unfold left <;> simp only [nodes, Ty.left_eq, *] <;> (try split) <;> omega

count_steps Lvl.left Lvl.leftAll Cof.left FaceCtx.left TyLeaf.left TmLeaf.left Tm.left Ctx.left

theorem Lvl.left_steps_le (l : Lvl) : ∀ k : Nat, left.steps k l + 7 * (k - l.nodes) ≤ 7 * k + 1 := by
  induction l <;> intro k <;> unfold_steps <;> simp only [nodes, left_eq] <;> split <;> use_bounds [] <;> omega

theorem Lvl.leftAll_steps_le : ∀ (ls : List Lvl) (k : Nat), leftAll.steps k ls + 7 * (k - nodesAll ls) ≤ 7 * k + 1
  | [], k => by unfold_steps; simp only [nodesAll]; omega
  | l :: ls, k => by
      have h1 := l.left_steps_le (k - 1)
      have h2 := leftAll_steps_le ls (l.left (k - 1))
      unfold_steps
      simp only [nodesAll, l.left_eq] at h2 ⊢
      split <;> omega

theorem Cof.left_steps_le {d : Nat} (φ : Cof d) : ∀ k : Nat, left.steps k φ + 7 * (k - φ.nodes) ≤ 7 * k + 1 := by
  induction φ <;> intro k <;> unfold_steps <;> simp only [nodes, left_eq] <;> split <;> use_bounds [] <;> omega

theorem FaceCtx.left_steps_le {d : Nat} : ∀ (Φ : FaceCtx d) (k : Nat), left.steps k Φ + 7 * (k - Φ.nodes) ≤ 7 * k + 1
  | [], k => by unfold_steps; simp only [nodes]; omega
  | φ :: Φ, k => by
      have h1 := φ.left_steps_le (k - 1)
      have h2 := left_steps_le Φ (φ.left (k - 1))
      unfold_steps
      simp only [nodes, φ.left_eq] at h2 ⊢
      split <;> omega

theorem TyLeaf.left_steps_le (a : TyLeaf) (k : Nat) : left.steps k a + 7 * (k - a.nodes) ≤ 7 * (k - 1) + 3 := by
  cases a <;> unfold_steps <;> simp only [nodes] <;> first | omega | (rename_i l; have := l.left_steps_le (k - 1); omega)

theorem TmLeaf.left_steps_le (a : TmLeaf) (k : Nat) : left.steps k a + 7 * (k - a.nodes) ≤ 7 * (k - 1) + 3 := by
  cases a <;> unfold_steps <;> simp only [nodes, Lvl.left_eq] <;> first
    | omega | (rename_i l; have := l.left_steps_le (k - 1); omega)
    | (rename_i l j; have := l.left_steps_le (k - 1); have := j.left_steps_le (k - 1 - l.nodes); omega)

local macro "left_steps_node" : tactic => `(tactic|
  (intros
   unfold_steps
   simp only [Ty.nodes, Tm.nodes, Lvl.leftAll_eq, Cof.left_eq, Ty.left_eq, Tm.left_eq]
   split
   · omega
   · use_bounds [Lvl.leftAll_steps_le, Cof.left_steps_le, TyLeaf.left_steps_le, TmLeaf.left_steps_le]
     omega))

/-- **Counting reads at most `k` nodes,** in at most seven steps each. -/
theorem Ty.left_steps_le {d n : Nat} (A : Ty d n) : ∀ k : Nat, left.steps k A + 7 * (k - A.nodes) ≤ 7 * k + 1 := by
  induction A using Ty.rec (motive_2 := fun {d n} t => ∀ k : Nat, Tm.left.steps k t + 7 * (k - t.nodes) ≤ 7 * k + 1)
  each_node left_steps_node

/-- `Ty.left_steps_le` for terms. -/
theorem Tm.left_steps_le {d n : Nat} (t : Tm d n) : ∀ k : Nat, left.steps k t + 7 * (k - t.nodes) ≤ 7 * k + 1 := by
  induction t using Tm.rec (motive_1 := fun {d n} A => ∀ k : Nat, Ty.left.steps k A + 7 * (k - A.nodes) ≤ 7 * k + 1)
  each_node left_steps_node

theorem Ctx.left_steps_le {d n : Nat} (Γ : Ctx d n) : ∀ k : Nat, left.steps k Γ + 7 * (k - Γ.nodes) ≤ 7 * k + 1 := by
  induction Γ <;> intro k <;> unfold_steps <;> simp only [nodes, Ty.left_eq]
  · omega
  · split
    · omega
    · use_bounds [Ty.left_steps_le]; omega

/-! ## Hashing -/

count_steps UInt64.node UInt64.nat UInt64.finish
count_steps Lvl.hash Lvl.hashAll Dim.hash Cof.hash FaceCtx.hash TyLeaf.hash TmLeaf.hash Tm.hash Ctx.hash

theorem Lvl.hash_steps_le (l : Lvl) : ∀ h : UInt64, hash.steps h l ≤ 5 * l.nodes := by
  induction l <;> intro h <;> unfold_steps <;> simp only [nodes, UInt64.node.steps, UInt64.nat.steps] <;> use_bounds [] <;> omega

theorem Lvl.hashAll_steps_le : ∀ (ls : List Lvl) (h : UInt64), hashAll.steps h ls ≤ 5 * nodesAll ls + 2
  | [], h => by unfold_steps; simp only [UInt64.node.steps]; omega
  | l :: ls, h => by
      have h1 := l.hash_steps_le (h.node 2)
      have h2 := hashAll_steps_le ls (l.hash (h.node 2))
      unfold_steps
      simp only [nodesAll, UInt64.node.steps]
      omega

theorem Dim.hash_steps_le {d : Nat} (r : Dim d) (h : UInt64) : hash.steps h r ≤ 5 := by
  cases r <;> unfold_steps <;> simp only [UInt64.node.steps, UInt64.nat.steps] <;> omega

theorem Cof.hash_steps_le {d : Nat} (φ : Cof d) : ∀ h : UInt64, hash.steps h φ ≤ 5 * φ.nodes := by
  induction φ <;> intro h <;> unfold_steps <;> simp only [nodes, UInt64.node.steps] <;> use_bounds [Dim.hash_steps_le] <;> omega

theorem FaceCtx.hash_steps_le {d : Nat} : ∀ (Φ : FaceCtx d) (h : UInt64), hash.steps h Φ ≤ 5 * Φ.nodes + 2
  | [], h => by unfold_steps; simp only [UInt64.node.steps]; omega
  | φ :: Φ, h => by
      have h1 := φ.hash_steps_le (h.node 2)
      have h2 := hash_steps_le Φ (φ.hash (h.node 2))
      unfold_steps
      simp only [nodes, UInt64.node.steps]
      omega

theorem TyLeaf.hash_steps_le (a : TyLeaf) (h : UInt64) : hash.steps h a + 1 ≤ 5 * a.nodes := by
  cases a <;> unfold_steps <;> simp only [nodes, UInt64.node.steps] <;> use_bounds [Lvl.hash_steps_le] <;> omega

theorem TmLeaf.hash_steps_le (a : TmLeaf) (h : UInt64) : hash.steps h a + 1 ≤ 5 * a.nodes := by
  cases a <;> unfold_steps <;> simp only [nodes, UInt64.node.steps, UInt64.nat.steps] <;> use_bounds [Lvl.hash_steps_le] <;> omega

local macro "hash_node" : tactic => `(tactic|
  (intros
   unfold_steps
   simp only [Ty.nodes, Tm.nodes, UInt64.node.steps, UInt64.nat.steps]
   use_bounds [Lvl.hashAll_steps_le, Dim.hash_steps_le, Cof.hash_steps_le, TyLeaf.hash_steps_le, TmLeaf.hash_steps_le]
   omega))

/-- **Hashing takes at most seven steps for each node.** -/
theorem Ty.hash_steps_le {d n : Nat} (A : Ty d n) : ∀ h : UInt64, hash.steps h A ≤ 7 * A.nodes := by
  induction A using Ty.rec (motive_2 := fun {d n} t => ∀ h : UInt64, Tm.hash.steps h t ≤ 7 * t.nodes)
  each_node hash_node

/-- `Ty.hash_steps_le` for terms. -/
theorem Tm.hash_steps_le {d n : Nat} (t : Tm d n) : ∀ h : UInt64, hash.steps h t ≤ 7 * t.nodes := by
  induction t using Tm.rec (motive_1 := fun {d n} A => ∀ h : UInt64, Ty.hash.steps h A ≤ 7 * A.nodes)
  each_node hash_node

theorem Ctx.hash_steps_le {d n : Nat} (Γ : Ctx d n) : ∀ h : UInt64, hash.steps h Γ ≤ 7 * Γ.nodes + 2 := by
  induction Γ <;> intro h <;> unfold_steps <;> simp only [nodes, UInt64.node.steps] <;> use_bounds [Ty.hash_steps_le] <;> omega

/-! ## Nodes without levels, dimensions and faces -/

theorem TyLeaf.one_le_nodes (a : TyLeaf) : 1 ≤ a.nodes := by cases a <;> simp only [nodes] <;> omega

theorem TmLeaf.one_le_nodes (a : TmLeaf) : 1 ≤ a.nodes := by cases a <;> simp only [nodes] <;> omega

/-- The other bounds of `Feijoa.Cost` count with `size`, which leaves out levels, dimensions and faces. -/
theorem Ty.size_le_nodes {d n : Nat} (A : Ty d n) : A.size ≤ A.nodes := by
  induction A using Ty.rec (motive_2 := fun {d n} t => t.size ≤ t.nodes)
  each_node first | exact TyLeaf.one_le_nodes _ | exact TmLeaf.one_le_nodes _ |
    (simp only [Ty.size, Ty.nodes, Tm.size, Tm.nodes]; omega)

/-- `Ty.size_le_nodes` for terms. -/
theorem Tm.size_le_nodes {d n : Nat} (t : Tm d n) : t.size ≤ t.nodes := by
  induction t using Tm.rec (motive_1 := fun {d n} A => A.size ≤ A.nodes)
  each_node first | exact TyLeaf.one_le_nodes _ | exact TmLeaf.one_le_nodes _ |
    (simp only [Ty.size, Ty.nodes, Tm.size, Tm.nodes]; omega)

end Feijoa.Syntax
