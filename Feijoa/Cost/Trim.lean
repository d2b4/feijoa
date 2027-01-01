import Feijoa.Cost.Evaluator
import Feijoa.Cost.StoredConv

/-!
# How many steps a look-up takes (`Feijoa.Cost.Trim`)

The table of the kernel's comparison looks a question up without the variables that it doesn't read (`Question.trim`),
and only if that leaves fewer than `k` nodes. Leaving them out takes at most `n + 16` steps for each of the `k` nodes,
where `n` is the number of variables (`Question.trim_steps_le`), and hashing the rest at most 7 for each of its nodes
(`Question.hash_steps_le`). A step can be an operation on numbers with one bit for each variable.
-/

namespace Feijoa.Syntax

count_steps Ty.tsubstFast Tm.tsubstFast
count_steps Ctx.trimFrom Ctx.trimFast

/-- Giving the variables of a type new numbers takes at most `n + 3` steps for each node. -/
theorem Ty.pick_steps_le {d m n : Nat} (b : Nat) (A : Ty d n) :
    tsubstFast.steps (.pick b : FastTSub d m n) A ≤ (n + 3) * A.nodes := by
  have h := A.tsubstFastAt_steps_le (.pick b : FastTSub d m n) 0 0 rfl rfl
  have h1 : (n + 3) * A.size ≤ (n + 3) * A.nodes := Nat.mul_le_mul_left _ A.size_le_nodes
  unfold_steps
  exact Nat.le_trans (by omega) (Nat.le_trans h h1)

/-- `Ty.pick_steps_le` for terms. -/
theorem Tm.pick_steps_le {d m n : Nat} (b : Nat) (t : Tm d n) :
    tsubstFast.steps (.pick b : FastTSub d m n) t ≤ (n + 3) * t.nodes + 1 := by
  have h := t.tsubstFastAt_steps_le (.pick b : FastTSub d m n) 0 0 rfl rfl
  have h1 : (n + 3) * t.size ≤ (n + 3) * t.nodes := Nat.mul_le_mul_left _ t.size_le_nodes
  unfold_steps
  exact Nat.succ_le_succ (Nat.le_trans h h1)

/-- Counting `s` nodes, finding their variables and renaming those costs less than what may be counted of them. -/
theorem trim_room {n s r : Nat} (h : r - s ≠ 0) :
    (n + 16) * (r - s) + (n + 3) * s + 13 * s ≤ (n + 16) * r := by
  have h2 : (n + 16) * s = (n + 3) * s + 13 * s := by rw [← Nat.add_mul]
  have h3 : (n + 16) * (r - s) + (n + 16) * s = (n + 16) * r := by rw [← Nat.mul_add]; congr 1; omega
  omega

theorem Ctx.trimFrom_steps_le : ∀ {d n : Nat} (Γ : Ctx d n) (k z w r b : Nat),
    trimFrom.steps k z w r b Γ ≤ (n + 16) * k + 8 * n + 1
  | _, _, .nil, _, _, _, _, _ => by unfold_steps; omega
  | _, n + 1, .snoc Γ A, k, z, w, r, b => by
      have e : (n + 1 + 16) * k = (n + 16) * k + k := by rw [Nat.add_right_comm, Nat.succ_mul]
      unfold_steps
      split
      · omega
      dsimp only
      split
      all_goals
        split
        · use_bounds [trimFrom_steps_le]
          omega
        · have h1 := A.left_steps_le (k - 1)
          have h2 := A.left_eq (k - 1)
          have h0 : 16 * k ≤ (n + 16) * k := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
          rw [h2] at *
          split
          · omega
          · rename_i hz
            have h3 := A.used_steps_le 0 n
            have h3' := A.size_le_nodes
            have h5 := trim_room (n := n) hz
            have h6 : (n + 16) * (k - 1) + 16 ≤ (n + 16) * k := by
              have h6 : (n + 16) * (k - 1 + 1) ≤ (n + 16) * k := Nat.mul_le_mul_left _ (by omega)
              rw [Nat.mul_succ] at h6
              omega
            split
            · use_bounds [trimFrom_steps_le]
              omega
            · rename_i T _
              have h7 := A.pick_steps_le (m := T.vars) T.bits
              use_bounds [trimFrom_steps_le]
              omega

/-- Leaving out variables takes at most `n + 16` steps for each node that the types may have, and 8 for each of the `n`
    variables. -/
theorem Ctx.trimFast_steps_le {d n : Nat} (Γ : Ctx d n) (k b : Nat) :
    trimFast.steps k Γ b ≤ (n + 16) * k + 8 * n + 2 := by
  unfold_steps; use_bounds [trimFrom_steps_le]; omega

/-- Only a context with `k` nodes or more is refused. -/
theorem Ctx.le_nodes_of_trim : ∀ {d n : Nat} (Γ : Ctx d n) (k b : Nat), Γ.trim k b = none → k ≤ Γ.nodes
  | _, _, .nil, _, _, h => by cases h
  | _, _, .snoc Γ A, k, b, h => by
      unfold trim at h
      dsimp only at h
      rw [Ty.left_eq] at h
      simp only [nodes]
      split at h
      · split at h
        · have := le_nodes_of_trim Γ _ _ ‹_›; omega
        · cases h
      · split at h
        · omega
        · split at h
          · have := le_nodes_of_trim Γ _ _ ‹_›; omega
          · cases h

/-! ## What is left has fewer nodes than the limit -/

/-- Each variable becomes a variable or `tt`. -/
def TSub.Small {d m n : Nat} (γ : TSub d m n) : Prop := ∀ x, (∃ y, γ x = .var y) ∨ γ x = .leaf .tt

theorem TSub.Small.lift {d m n : Nat} {γ : TSub d m n} (h : γ.Small) : γ.lift.Small :=
  Fin.cases (.inl ⟨0, rfl⟩) fun x => (h x).elim (fun ⟨y, e⟩ => .inl ⟨y.succ, by
    show (γ x).tshift = _; rw [e]; rfl⟩) fun e => .inr (by show (γ x).tshift = _; rw [e]; rfl)

theorem TSub.Small.dshift {d m n : Nat} {γ : TSub d m n} (h : γ.Small) : γ.dshift.Small := fun x =>
  (h x).elim (fun ⟨y, e⟩ => .inl ⟨y, by show (γ x).dsubst _ = _; rw [e]; rfl⟩)
    fun e => .inr (by show (γ x).dsubst _ = _; rw [e]; rfl)

theorem TSub.Small.nodes {d m n : Nat} {γ : TSub d m n} (h : γ.Small) (x : Fin n) : (γ x).nodes = 1 := by
  rcases h x with ⟨y, e⟩ | e <;> rw [e] <;> rfl

local macro "small_node" : tactic => `(tactic|
  (intros
   rename_i h
   have h1 := h.lift
   have h2 := h1.lift
   have h3 := h2.lift
   have hd := h.dshift
   have hdl := hd.lift
   simp only [Ty.tsubst, Tm.tsubst, Ty.nodes, Tm.nodes, TSub.lift2, TSub.lift3, h.nodes, *]))

theorem Ty.nodes_tsubst {d n : Nat} (A : Ty d n) : ∀ (m : Nat) (γ : TSub d m n), γ.Small → (A.tsubst γ).nodes = A.nodes := by
  induction A using Ty.rec
    (motive_2 := fun {d n} t => ∀ (m : Nat) (γ : TSub d m n), γ.Small → (t.tsubst γ).nodes = t.nodes)
  each_node small_node

theorem Tm.nodes_tsubst {d n : Nat} (t : Tm d n) : ∀ (m : Nat) (γ : TSub d m n), γ.Small → (t.tsubst γ).nodes = t.nodes := by
  induction t using Tm.rec
    (motive_1 := fun {d n} A => ∀ (m : Nat) (γ : TSub d m n), γ.Small → (A.tsubst γ).nodes = A.nodes)
  each_node small_node

theorem TSub.small_pick {d m n : Nat} (b : Nat) : (pick b m : TSub d m n).Small := fun x => by
  unfold pick
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl

theorem Ty.nodes_pick {d m n : Nat} (b : Nat) (A : Ty d n) :
    (A.tsubstFast (.pick b : FastTSub d m n)).nodes = A.nodes := by
  rw [Ty.tsubstFast_eq]; exact A.nodes_tsubst _ _ (TSub.small_pick b)

theorem Tm.nodes_pick {d m n : Nat} (b : Nat) (t : Tm d n) :
    (t.tsubstFast (.pick b : FastTSub d m n)).nodes = t.nodes := by
  rw [Tm.tsubstFast_eq]; exact t.nodes_tsubst _ _ (TSub.small_pick b)

theorem Ctx.nodes_trim : ∀ {d n : Nat} (Γ : Ctx d n) {k b : Nat} {T : Trimmed d}, k ≠ 0 → Γ.trim k b = some T →
    T.ctx.nodes < k
  | _, _, .nil, _, _, _, hk, h => by cases h; exact Nat.pos_of_ne_zero hk
  | _, _, .snoc Γ A, k, b, T, hk, h => by
      unfold trim at h
      dsimp only at h
      split at h
      · split at h <;> cases h
        rename_i e
        have h := nodes_trim Γ hk e
        exact h
      · split at h
        · cases h
        rename_i h1
        split at h <;> cases h
        have h2 := nodes_trim Γ h1 ‹_›
        rw [Ty.left_eq] at h2
        simp only [nodes, Ty.nodes_pick]
        omega

end Feijoa.Syntax

namespace Feijoa.Kernel
open Feijoa.Syntax

/-- How many variables a question has. -/
def Question.vars : Question → Nat
  | .ty (n := n) .. | .tm (n := n) .. | .neut (n := n) .. => n

count_steps cond Question.hash Question.left Question.trim

/-- **Hashing a question takes at most seven steps for each node.** -/
theorem Question.hash_steps_le (q : Question) : hash.steps q ≤ 7 * q.nodes + 12 := by
  cases q <;> unfold_steps <;> simp only [nodes, UInt64.finish.steps] <;>
    use_bounds [FaceCtx.hash_steps_le, Ty.hash_steps_le, Tm.hash_steps_le, Ctx.hash_steps_le] <;> omega

/-- **Leaving out variables takes at most `n + 16` steps for each node that a question may have**, and 8 for each of its
    `n` variables, however large the question is. -/
theorem Question.trim_steps_le (k : Nat) (q : Question) : trim.steps k q ≤ (q.vars + 16) * k + 8 * q.vars + 32 := by
  have h0 : 16 * k ≤ (q.vars + 16) * k := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  cases q with
  | ty fast Φ Γ A B =>
      have h1 := Φ.left_steps_le k
      have h2 := A.left_steps_le (Φ.left k)
      have h3 := B.left_steps_le (A.left (Φ.left k))
      unfold_steps
      simp only [Question.vars, FaceCtx.left_eq, Ty.left_eq] at *
      split
      · omega
      · rename_i n hz
        have h5 := A.used_steps_le 0 n
        have h6 := B.used_steps_le 0 n
        have h5' := A.size_le_nodes
        have h6' := B.size_le_nodes
        have h7 := Γ.trimFast_steps_le (k - Φ.nodes - A.nodes - B.nodes) (A.used 0 n ||| B.used 0 n)
        have e : k - Φ.nodes - A.nodes - B.nodes = k - (Φ.nodes + (A.nodes + B.nodes)) := by omega
        have h8 := trim_room (n := n) (e ▸ hz)
        rw [← e, Nat.mul_add (n + 3), Nat.mul_add (n + 3) A.nodes] at h8
        split
        · omega
        · rename_i T _
          have h9 := A.pick_steps_le (m := T.vars) T.bits
          have h10 := B.pick_steps_le (m := T.vars) T.bits
          omega
  | tm fast Φ Γ t u A =>
      have h1 := Φ.left_steps_le k
      have h2 := t.left_steps_le (Φ.left k)
      have h3 := u.left_steps_le (t.left (Φ.left k))
      have h4 := A.left_steps_le (u.left (t.left (Φ.left k)))
      unfold_steps
      simp only [Question.vars, FaceCtx.left_eq, Ty.left_eq, Tm.left_eq] at *
      split
      · omega
      · rename_i n hz
        have h5 := t.used_steps_le 0 n
        have h6 := u.used_steps_le 0 n
        have h6' := A.used_steps_le 0 n
        have s1 := t.size_le_nodes
        have s2 := u.size_le_nodes
        have s3 := A.size_le_nodes
        have h7 := Γ.trimFast_steps_le (k - Φ.nodes - t.nodes - u.nodes - A.nodes) (t.used 0 n ||| u.used 0 n ||| A.used 0 n)
        have e : k - Φ.nodes - t.nodes - u.nodes - A.nodes = k - (Φ.nodes + (t.nodes + (u.nodes + A.nodes))) := by omega
        have h8 := trim_room (n := n) (e ▸ hz)
        rw [← e, Nat.mul_add (n + 3), Nat.mul_add (n + 3) t.nodes, Nat.mul_add (n + 3) u.nodes] at h8
        split
        · omega
        · rename_i T _
          have h9 := t.pick_steps_le (m := T.vars) T.bits
          have h10 := u.pick_steps_le (m := T.vars) T.bits
          have h11 := A.pick_steps_le (m := T.vars) T.bits
          omega
  | neut fast Φ Γ t u =>
      have h1 := Φ.left_steps_le k
      have h2 := t.left_steps_le (Φ.left k)
      have h3 := u.left_steps_le (t.left (Φ.left k))
      have h4 := Γ.left_steps_le (u.left (t.left (Φ.left k)))
      unfold_steps
      unfold_steps
      simp only [Question.vars, FaceCtx.left_eq, Tm.left_eq] at *
      omega

/-- **Only a question with `k` nodes or more is too large for the table.** -/
theorem Question.le_nodes_of_trim {k : Nat} {q : Question} (h : q.trim k = none) : k ≤ q.nodes := by
  cases q <;> unfold trim at h <;>
    simp only [left, FaceCtx.left_eq, Ty.left_eq, Tm.left_eq, Ctx.left_eq] at h <;> simp only [nodes]
  · split at h
    · omega
    · split at h
      · have := Ctx.le_nodes_of_trim _ _ _ ((Ctx.trimFast_eq ..).symm.trans ‹_›); omega
      · cases h
  · split at h
    · omega
    · split at h
      · have := Ctx.le_nodes_of_trim _ _ _ ((Ctx.trimFast_eq ..).symm.trans ‹_›); omega
      · cases h
  · split at h
    · omega
    · cases h

/-- **What is looked up has fewer nodes than the limit.** -/
theorem Question.nodes_trim {k : Nat} {q q' : Question} (h : q.trim k = some q') : q'.nodes < k := by
  cases q <;> unfold trim at h <;>
    simp only [left, FaceCtx.left_eq, Ty.left_eq, Tm.left_eq, Ctx.left_eq] at h
  · split at h
    · cases h
    · split at h <;> cases h
      have := Ctx.nodes_trim _ ‹_› ((Ctx.trimFast_eq ..).symm.trans ‹_›)
      simp only [nodes, Ty.nodes_pick]; omega
  · split at h
    · cases h
    · split at h <;> cases h
      have := Ctx.nodes_trim _ ‹_› ((Ctx.trimFast_eq ..).symm.trans ‹_›)
      simp only [nodes, Ty.nodes_pick, Tm.nodes_pick]; omega
  · split at h
    · cases h
    · cases h
      simp only [nodes]; omega

/-- **So the hash, which reads all of it, takes at most seven steps for each node of the limit.** -/
theorem Question.hash_steps_of_trim {k : Nat} {q q' : Question} (h : q.trim k = some q') :
    hash.steps q' ≤ 7 * k + 12 := by
  have h1 := q'.hash_steps_le
  have h2 := nodes_trim h
  omega

end Feijoa.Kernel
