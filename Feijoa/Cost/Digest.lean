import Feijoa.Cost.FailedTerms
import Feijoa.Syntax.Hash

/-!
# How many steps a hash that stops takes (`Feijoa.Cost.Digest`)

The kernel's comparison looks a question up by `Tm.digest` (`Feijoa.Kernel.Conv.Stored`). It reads from the left and
stops after a number of nodes that it is given, so its steps are bounded without the size of the term:

- `{Ty,Tm}.digest_steps_le`: at most `9 * k + 1` steps, where `k` is how many nodes it may read;
- `Ctx.digestHeads_steps_le`: at most `147` steps for the type of each variable, and one more;
- `Ctx.digest_steps_le`: at most `9 * k + 1` steps for the whole types of all variables, where `k` is as above.

`Tm.digest` is called with at most `Digest.limit` nodes to read.
-/

namespace Feijoa.Syntax

count_steps Digest.node
count_steps Tm.digest

private theorem Digest.node_mod (c : Nat) {σ : Nat} (_ : ¬σ % 2048 = 0) :
    Digest.node c σ % 2048 = σ % 2048 - 1 := by
  unfold Digest.node; omega

local macro "digest_node" : tactic => `(tactic|
  (intros
   rename_i σ
   first | unfold Ty.digest | unfold Tm.digest
   unfold_steps
   by_cases h : σ % 2048 = 0
   · simp only [ite_eq_left h]; omega
   · simp only [ite_eq_right h, Digest.node.steps]
     use_bounds []
     simp only [Digest.node_mod _ h] at *
     omega))

/-- Reading on with a type takes at most nine steps for each node that is read. -/
theorem Ty.digest_steps_le {d n : Nat} (A : Ty d n) :
    ∀ σ : Nat, digest.steps σ A + 9 * (digest σ A % 2048) ≤ 9 * (σ % 2048) + 1 := by
  induction A using Ty.rec (motive_2 := fun {d n} t =>
    ∀ σ : Nat, Tm.digest.steps σ t + 9 * (Tm.digest σ t % 2048) ≤ 9 * (σ % 2048) + 1)
  each_node first | digest_node | (rename_i a σ; cases a <;> (revert σ; digest_node))

/-- Reading on with a term takes at most nine steps for each node that is read. -/
theorem Tm.digest_steps_le {d n : Nat} (t : Tm d n) :
    ∀ σ : Nat, digest.steps σ t + 9 * (digest σ t % 2048) ≤ 9 * (σ % 2048) + 1 := by
  induction t using Tm.rec (motive_1 := fun {d n} A =>
    ∀ σ : Nat, Ty.digest.steps σ A + 9 * (Ty.digest σ A % 2048) ≤ 9 * (σ % 2048) + 1)
  each_node first | digest_node | (rename_i a σ; cases a <;> (revert σ; digest_node))

count_steps Ctx.digestHeads

/-- Reading on with the types of `n` variables takes at most 147 steps for each. -/
theorem Ctx.digestHeads_steps_le {d n : Nat} (Γ : Ctx d n) :
    ∀ σ : Nat, digestHeads.steps σ Γ ≤ 147 * n + 1 := by
  induction Γ with
  | nil => intro σ; unfold_steps; omega
  | snoc Γ A ih =>
      intro σ
      have h := A.digest_steps_le (σ / 2048 * 2048 + 16)
      have h' := ih (A.digest (σ / 2048 * 2048 + 16))
      unfold_steps
      omega

count_steps Ctx.digest

/-- Reading on with the whole types of the variables takes at most nine steps for each node that is read. -/
theorem Ctx.digest_steps_le {d n : Nat} (Γ : Ctx d n) :
    ∀ σ : Nat, digest.steps σ Γ + 9 * (digest σ Γ % 2048) ≤ 9 * (σ % 2048) + 1 := by
  induction Γ with
  | nil => intro σ; unfold digest; unfold_steps; omega
  | snoc Γ A ih =>
      intro σ
      unfold digest
      unfold_steps
      by_cases h0 : σ % 2048 = 0
      · simp only [ite_eq_left h0]; omega
      · have h := A.digest_steps_le (Digest.node 1 σ)
        have h' := ih (A.digest (Digest.node 1 σ))
        have h1 := Digest.node_mod 1 h0
        simp only [ite_eq_right h0, Digest.node.steps]
        omega

end Feijoa.Syntax
