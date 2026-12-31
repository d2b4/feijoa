import Feijoa.Cost.Digest
import Feijoa.Cost.Evaluator
import Feijoa.Cost.StoredConv

/-!
# How many steps leaving out variables takes (`Feijoa.Cost.Trim`)

The table of the kernel's comparison looks a question up without the variables that it doesn't read (`Question.trim`).
That happens at each look-up, so the bound does not depend on the size of the terms: `Question.trim_steps_le`. A step
can be an operation on numbers with one bit for each variable.
-/

namespace Feijoa.Syntax

private theorem Digest.node_mod (c σ : Nat) :
    Digest.node c σ % 2048 = σ % 2048 - 1 := by
  unfold Digest.node; omega

local macro "digest_node" : tactic => `(tactic|
  (intros
   rename_i σ
   first | unfold Ty.digest | unfold Tm.digest
   simp only [Ty.size, Tm.size]
   by_cases h : σ % 2048 = 0
   · rw [ite_eq_left h, h]; exact Nat.zero_le _
   · rw [ite_eq_right h]
     repeat (refine Nat.le_trans (by apply_assumption) ?_; refine Nat.sub_le_of_le_add ?_)
     first | rw [Digest.node_mod] | (dsimp only; rw [Digest.node_mod])
     omega))

/-- A type that was read to its end has no more nodes than were read. -/
theorem Ty.size_of_digest {d n : Nat} (A : Ty d n) : ∀ σ : Nat, digest σ A % 2048 ≤ σ % 2048 - A.size := by
  induction A using Ty.rec (motive_2 := fun {d n} t => ∀ σ : Nat, Tm.digest σ t % 2048 ≤ σ % 2048 - t.size)
  each_node first | digest_node | (rename_i a σ; cases a <;> (revert σ; digest_node))

/-- A term that was read to its end has no more nodes than were read. -/
theorem Tm.size_of_digest {d n : Nat} (t : Tm d n) : ∀ σ : Nat, digest σ t % 2048 ≤ σ % 2048 - t.size := by
  induction t using Tm.rec (motive_1 := fun {d n} A => ∀ σ : Nat, Ty.digest σ A % 2048 ≤ σ % 2048 - A.size)
  each_node first | digest_node | (rename_i a σ; cases a <;> (revert σ; digest_node))

count_steps Digest.full
count_steps Ty.tsubstFast Tm.tsubstFast
count_steps Ctx.trim

/-- Giving the variables of a type new numbers takes at most `n + 3` steps for each node. -/
theorem Ty.pick_steps_le {d m n : Nat} (b : Nat) (A : Ty d n) :
    tsubstFast.steps (.pick b : FastTSub d m n) A ≤ (n + 3) * A.size := by
  have h := A.tsubstFastAt_steps_le (.pick b : FastTSub d m n) 0 0 rfl rfl
  unfold_steps
  exact Nat.le_trans (by omega) h

/-- `Ty.pick_steps_le` for terms. -/
theorem Tm.pick_steps_le {d m n : Nat} (b : Nat) (t : Tm d n) :
    tsubstFast.steps (.pick b : FastTSub d m n) t ≤ (n + 3) * t.size + 1 := by
  have h := t.tsubstFastAt_steps_le (.pick b : FastTSub d m n) 0 0 rfl rfl
  unfold_steps
  exact Nat.succ_le_succ h

/-- Reading `y` nodes, finding their variables and renaming those costs less than what may be read of them. -/
theorem trim_room {n s x r : Nat} (h : x ≤ r - s) (hx : x ≠ 0) :
    (n + 16) * x + (n + 3) * s + 13 * (r - x) ≤ (n + 16) * r := by
  have h1 : (n + 3) * s ≤ (n + 3) * (r - x) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (n + 16) * (r - x) = (n + 3) * (r - x) + 13 * (r - x) := by rw [← Nat.add_mul]
  have h3 : (n + 16) * x + (n + 16) * (r - x) = (n + 16) * r := by rw [← Nat.mul_add]; congr 1; omega
  omega

/-- Leaving out variables takes at most `n + 16` steps for each node that may be read, and 8 for each of the `n`
    variables. -/
theorem Ctx.trim_steps_le : ∀ {d n : Nat} (Γ : Ctx d n) (σ b : Nat),
    trim.steps σ Γ b ≤ (n + 16) * (σ % 2048) + 8 * n + 1
  | _, _, .nil, σ, b => by unfold_steps; omega
  | _, n + 1, .snoc Γ A, σ, b => by
      have e : (n + 1 + 16) * (σ % 2048) = (n + 16) * (σ % 2048) + σ % 2048 := by rw [Nat.add_right_comm, Nat.succ_mul]
      unfold_steps
      split
      · have h := trim_steps_le Γ σ (b / 2)
        omega
      · have h1 := A.digest_steps_le (Digest.node 1 σ)
        have h2 := A.size_of_digest (Digest.node 1 σ)
        simp only [Digest.node.steps, Digest.full.steps]
        rw [Digest.node_mod] at h1 h2
        generalize Ty.digest (Digest.node 1 σ) A = τ at h1 h2 ⊢
        split
        · have h3 : 16 * (σ % 2048) ≤ (n + 16) * (σ % 2048) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
          omega
        · rename_i hf
          have h0 : τ % 2048 ≠ 0 := fun h => hf (by rw [Digest.full, h]; rfl)
          have h3 := A.used_steps_le 0 n
          have h4 := trim_steps_le Γ τ (b / 2 ||| A.used 0 n)
          have h5 := trim_room (n := n) h2 h0
          have h6 : (n + 16) * (σ % 2048 - 1) + 16 ≤ (n + 16) * (σ % 2048) := by
            have h6 : (n + 16) * (σ % 2048 - 1 + 1) ≤ (n + 16) * (σ % 2048) := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.mul_succ] at h6
            omega
          split
          · omega
          · rename_i T _
            have h7 := A.pick_steps_le (m := T.vars) T.bits
            omega

end Feijoa.Syntax

namespace Feijoa.Kernel
open Feijoa.Syntax

count_steps Question.trim

private theorem not_full {σ : Nat} (h : ¬Digest.full σ = true) : σ % 2048 ≠ 0 := fun h' => h (by rw [Digest.full, h']; rfl)

/-- **What leaving out variables costs does not depend on the size of the terms.** -/
theorem Question.trim_steps_le (q : Question) : trim.steps q ≤ 2055 * q.vars + 32768 := by
  have h0 : Digest.start % 2048 = 2047 := rfl
  have h0' : Digest.start.steps ≤ 2 := by decide
  cases q with
  | ty fast Φ Γ A B =>
      have h1 := A.digest_steps_le Digest.start
      have h2 := A.size_of_digest Digest.start
      have h3 := B.digest_steps_le (A.digest Digest.start)
      have h4 := B.size_of_digest (A.digest Digest.start)
      unfold_steps
      simp only [Question.vars, Digest.full.steps]
      generalize B.digest (A.digest Digest.start) = σ at h3 h4 ⊢
      split
      · omega
      · rename_i n hf
        have hz := not_full hf
        have h5 := A.used_steps_le 0 n
        have h6 := B.used_steps_le 0 n
        have h7 := Γ.trim_steps_le σ (A.used 0 n ||| B.used 0 n)
        have h8 : (n + 16) * (σ % 2048) + (n + 3) * (A.size + B.size) + 13 * (2047 - σ % 2048) ≤ (n + 16) * 2047 :=
          trim_room (by omega) hz
        rw [Nat.mul_add (n + 3)] at h8
        split
        · omega
        · rename_i T _
          have h9 := A.pick_steps_le (m := T.vars) T.bits
          have h10 := B.pick_steps_le (m := T.vars) T.bits
          omega
  | tm fast Φ Γ t u A =>
      have h1 := t.digest_steps_le Digest.start
      have h2 := t.size_of_digest Digest.start
      have h3 := u.digest_steps_le (t.digest Digest.start)
      have h4 := u.size_of_digest (t.digest Digest.start)
      have h3' := A.digest_steps_le (u.digest (t.digest Digest.start))
      have h4' := A.size_of_digest (u.digest (t.digest Digest.start))
      unfold_steps
      simp only [Question.vars, Digest.full.steps]
      generalize A.digest (u.digest (t.digest Digest.start)) = σ at h3' h4' ⊢
      split
      · omega
      · rename_i n hf
        have hz := not_full hf
        have h5 := t.used_steps_le 0 n
        have h6 := u.used_steps_le 0 n
        have h6' := A.used_steps_le 0 n
        have h7 := Γ.trim_steps_le σ (t.used 0 n ||| u.used 0 n ||| A.used 0 n)
        have h8 : (n + 16) * (σ % 2048) + (n + 3) * (t.size + u.size + A.size) + 13 * (2047 - σ % 2048) ≤ (n + 16) * 2047 :=
          trim_room (by omega) hz
        rw [Nat.mul_add (n + 3), Nat.mul_add (n + 3)] at h8
        split
        · omega
        · rename_i T _
          have h9 := t.pick_steps_le (m := T.vars) T.bits
          have h10 := u.pick_steps_le (m := T.vars) T.bits
          have h11 := A.pick_steps_le (m := T.vars) T.bits
          omega
  | neut fast Φ Γ t u =>
      have h1 := t.digest_steps_le Digest.start
      have h2 := u.digest_steps_le (t.digest Digest.start)
      have h3 := Γ.digest_steps_le (u.digest (t.digest Digest.start))
      unfold_steps
      simp only [Question.vars, Digest.full.steps]
      omega

end Feijoa.Kernel
