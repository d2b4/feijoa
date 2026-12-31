import Feijoa.Cost.Digest
import Feijoa.Kernel.Conv.Mono

/-!
# How many steps the comparison with a table takes (`Feijoa.Cost.StoredConv`)

The comparison without a table can ask the same question 2^n times (#677). With the table, all its steps together are
at most `keepOneIn` for each different question whose answer it keeps, `freeAnswers + fuel` more, and one for each answer
that it did not keep when it was time to, mostly because the question was too large (`Question.stored_steps_le`). One step is one run of `convTyStep`,
`convTmStep` or `convNeutStep`, which can evaluate terms.

Each step looks up one question. The hash for it takes at most `147 * n + 18432` steps, where `n` is the number of
variables, however large the terms are (`Question.hash_steps_le`).
-/

namespace Feijoa.Kernel
open Feijoa.Syntax

namespace Answers

/-- The questions in the table. -/
def questions : Answers → List Question
  | .none => []
  | .node _ q _ even odd => q :: (even.questions ++ odd.questions)

/-- The digits of its hash from the `d`-th on lead to each question. -/
def Placed : Answers → (d : Nat) → Prop
  | .none, _ => True
  | .node h q _ even odd, d => h = q.hash ∧
      (∀ q' ∈ even.questions, q'.hash / 2 ^ d % 2 = 0) ∧ (∀ q' ∈ odd.questions, ¬ q'.hash / 2 ^ d % 2 = 0) ∧
      even.Placed (d + 1) ∧ odd.Placed (d + 1)

/-- Adding an answer puts its question into the table, which did not have it before. -/
theorem add_spec {q : Question} {a : CheckOutcome q.Answer} : ∀ {T T' : Answers} {d : Nat}, T.Placed d →
    T.add q.hash q a (q.hash / 2 ^ d) = some T' →
    T'.Placed d ∧ q ∉ T.questions ∧ T'.questions.Perm (q :: T.questions)
  | .none, _, _, _, e => by
      cases e
      exact ⟨⟨rfl, fun _ h => (nomatch h), fun _ h => (nomatch h), trivial, trivial⟩, fun h => (nomatch h), .refl _⟩
  | .node h' q' a' even odd, T', d, ⟨hh, he, ho, pe, po⟩, e => by
      have hd : q.hash / 2 ^ d / 2 = q.hash / 2 ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      unfold add at e
      split at e
      · cases e
      · rename_i hne
        have hne : q ≠ q' := by
          rintro rfl; subst hh
          exact hne (by simp only [isFor, Nat.beq_refl, ite_true])
        rw [hd] at e
        split at e
        · rename_i h0
          obtain ⟨T, e1, rfl⟩ := Option.map_eq_some_iff.mp e
          have ⟨h1, h2, h3⟩ := add_spec pe e1
          refine ⟨⟨hh, fun x hx => ?_, ho, h1, po⟩, fun hq => ?_, ?_⟩
          · rcases List.mem_cons.mp (h3.mem_iff.mp hx) with rfl | hx
            · exact h0
            · exact he x hx
          · rcases List.mem_cons.mp hq with hq | hq
            · exact hne hq
            · rcases List.mem_append.mp hq with hq | hq
              · exact h2 hq
              · exact ho _ hq h0
          · exact ((h3.append_right _).cons _).trans (.swap _ _ _)
        · rename_i h0
          obtain ⟨T, e1, rfl⟩ := Option.map_eq_some_iff.mp e
          have ⟨h1, h2, h3⟩ := add_spec po e1
          refine ⟨⟨hh, he, fun x hx => ?_, pe, h1⟩, fun hq => ?_, ?_⟩
          · rcases List.mem_cons.mp (h3.mem_iff.mp hx) with rfl | hx
            · exact h0
            · exact ho x hx
          · rcases List.mem_cons.mp hq with hq | hq
            · exact hne hq
            · rcases List.mem_append.mp hq with hq | hq
              · exact h0 (he _ hq)
              · exact h2 hq
          · exact (((h3.append_left _).trans List.perm_middle).cons _).trans (.swap _ _ _)

end Answers

namespace Stored

/-- The table has each question once, where its hash leads. -/
def Good (T : Table) : Prop := T.answers.Placed 0 ∧ T.answers.questions.Nodup

/-- How many of `k` steps can be left without an answer. -/
def owed (k : Nat) {α : Type} : CheckOutcome α → Nat
  | .outOfFuel _ => k
  | _ => 0

/-- From a good table `x` leads to a good one. Each step that it runs brings the next kept answer closer or is paid by
    one that it keeps or by a question that is too large, except up to `k` steps if it runs out of fuel. -/
def Counted (k : Nat) {α : Type} (x : Stored α) (_ : Nat → CheckOutcome α) : Prop :=
  ∀ T, Good T → Good (x T).2 ∧
    (x T).2.steps + (x T).2.wait + keepOneIn * T.answers.questions.length + T.dropped ≤
      T.steps + T.wait + keepOneIn * (x T).2.answers.questions.length + (x T).2.dropped + owed k (x T).1

private theorem counted_lifts (k : Nat) : Lifts (M := Stored) (N := CheckOutcome) (Counted k) where
  give _ T hT := ⟨hT, Nat.le_add_right _ _⟩
  bind {α β x y f g} hx hf T hT := by
    have ⟨h1, h2⟩ := hx T hT
    show Good (Steps.bind x f T).2 ∧ (Steps.bind x f T).2.steps + (Steps.bind x f T).2.wait + _ + _ ≤
      _ + keepOneIn * (Steps.bind x f T).2.answers.questions.length + (Steps.bind x f T).2.dropped +
        owed k (Steps.bind x f T).1
    dsimp only [Steps.bind]
    split <;> rename_i e <;> rw [e] at h1 h2 <;> dsimp only at h1 h2 ⊢
    · rename_i a T'
      have ⟨h3, h4⟩ := hf a T' h1
      dsimp only [owed] at h2
      exact ⟨h3, by omega⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩

private theorem keep_counted {q : Question} {a : CheckOutcome q.Answer} {T : Table} (hT : Good T) :
    Good (keep q a T).2 ∧
      (keep q a T).2.steps + (keep q a T).2.wait + 1 + keepOneIn * T.answers.questions.length + T.dropped ≤
        T.steps + T.wait + keepOneIn * (keep q a T).2.answers.questions.length + (keep q a T).2.dropped +
          owed 1 (keep q a T).1 := by
  unfold keep
  split
  · rename_i w e
    refine ⟨hT, ?_⟩
    dsimp only
    rw [e]; omega
  · rename_i e
    split
    · refine ⟨hT, ?_⟩
      dsimp only
      omega
    rename_i q' e'
    dsimp only
    split
    · rename_i T' e'
      have ⟨h1, h2, h3⟩ := Answers.add_spec (q := q') hT.1 (T' := T') (by rw [Nat.pow_zero, Nat.div_one]; exact e')
      refine ⟨⟨h1, h3.nodup_iff.mpr (List.nodup_cons.mpr ⟨h2, hT.2⟩)⟩, ?_⟩
      dsimp only
      rw [h3.length_eq, List.length_cons, e]
      dsimp only [keepOneIn]; omega
    · refine ⟨hT, ?_⟩
      dsimp only [owed]; omega

private theorem Counted.visit {k : Nat} {q : Question} {x : Stored q.Answer} {y y' : Nat → CheckOutcome q.Answer}
    (hx : Counted k x y) : Counted (k + 1) (visit q x) y' := by
  intro T hT
  unfold Stored.visit
  split
  · exact ⟨hT, Nat.le_add_right _ _⟩
  · have ⟨h1, h2⟩ := hx { T with steps := T.steps + 1 } hT
    split
    · rename_i e; rw [e] at h1 h2; dsimp only [owed] at h2 ⊢; exact ⟨h1, by omega⟩
    · rename_i a T' hne e; rw [e] at h1 h2
      dsimp only at h1 h2 ⊢
      have ⟨h3, h4⟩ := keep_counted (q := q) (a := a) h1
      have h5 : owed k a = 0 := by
        cases a with
        | outOfFuel s => exact absurd rfl (hne s)
        | _ => rfl
      have h6 : owed 1 (keep q a T').1 ≤ owed (k + 1) (keep q a T').1 := by
        cases (keep q a T').1 with
        | outOfFuel _ => exact Nat.succ_le_succ (Nat.zero_le k)
        | _ => exact Nat.le_refl 0
      exact ⟨h3, by omega⟩

private theorem stored_counted [cmp : GlueCmp] (S : Sig) : ∀ fuel,
    Calls.Lift (Counted fuel) (.stored fuel S) fun F => .direct F S
  | 0 => ⟨fun _ {_ _} _ _ _ _ _ h => ⟨h, Nat.le_add_right _ _⟩, fun _ {_ _} _ _ _ _ _ _ h => ⟨h, Nat.le_add_right _ _⟩,
      fun _ {_ _} _ _ _ _ _ h => ⟨h, Nat.le_add_right _ _⟩⟩
  | fuel + 1 => by
      have h := (stored_counted S fuel).next (counted_lifts fuel) (f₂ := id) (.inl ⟨.refl cmp, fuel, fun _ h => h⟩) S
      exact {
        ty := fun fast _ _ Φ Γ A B => Counted.visit (q := .ty fast Φ Γ A B) (h.ty fast Φ Γ A B)
        tm := fun fast _ _ Φ Γ t u A => Counted.visit (q := .tm fast Φ Γ t u A) (h.tm fast Φ Γ t u A)
        neut := fun fast _ _ Φ Γ t u => Counted.visit (q := .neut fast Φ Γ t u) (h.neut fast Φ Γ t u) }

end Stored

/-- **All steps of a comparison together are few.** The questions whose answers it keeps are all different, and for each
    of them it runs at most `keepOneIn` steps, and `freeAnswers + fuel` more. `T.dropped` counts the answers that it did
    not keep because the question was large (`Question.large`), or was answered inside itself. Without the table, the
    number of steps can double with each definition while the number of different questions grows by a few. This is the
    whole of `convTy` and `convTm` (`answer_eq_stored`), also if they run out of fuel. -/
theorem Question.stored_steps_le [GlueCmp] (fuel : Nat) (S : Sig) (q : Question) :
    let T := (q.stored fuel S Stored.start).2
    T.answers.questions.Nodup ∧
      T.steps ≤ Stored.keepOneIn * T.answers.questions.length + Stored.freeAnswers + T.dropped + fuel := by
  have h : Stored.Counted fuel (q.stored fuel S) fun F => q.direct F S := by
    have h := Stored.stored_counted S fuel
    cases q with
    | ty fast Φ Γ A B => exact h.ty fast Φ Γ A B
    | tm fast Φ Γ t u A => exact h.tm fast Φ Γ t u A
    | neut fast Φ Γ t u => exact h.neut fast Φ Γ t u
  have ⟨h1, h2⟩ := h Stored.start ⟨trivial, .nil⟩
  have h3 : Stored.owed fuel (q.stored fuel S Stored.start).1 ≤ fuel := by
    unfold Stored.owed; split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have h4 : Stored.start.steps + Stored.start.wait + Stored.keepOneIn * Stored.start.answers.questions.length =
      Stored.freeAnswers := by rfl
  have h5 : Stored.start.dropped = 0 := rfl
  exact ⟨h1.2, by omega⟩

/-- With the evaluators that the program uses, a comparison is one run with a new table. -/
theorem answer_eq_stored [cmp : GlueCmp] (h : cmp.stores = true) (fuel : Nat) (S : Sig) (q : Question) :
    answer fuel S q = (q.stored fuel S Stored.start).1 := by
  unfold answer; rw [h]

/-! ## One look-up -/

/-- How many variables a question has. -/
def Question.vars : Question → Nat
  | .ty (n := n) .. | .tm (n := n) .. | .neut (n := n) .. => n

count_steps cond Digest.limit Digest.start Question.hash

/-- **Looking a question up starts with a hash whose steps do not depend on the size of the terms.** -/
theorem Question.hash_steps_le (q : Question) : hash.steps q ≤ 147 * q.vars + 18432 := by
  cases q with
  | ty fast Φ Γ A B =>
      have h1 := A.digest_steps_le (Digest.node (cond fast 1 2) Digest.start)
      have h2 := B.digest_steps_le (A.digest (Digest.node (cond fast 1 2) Digest.start))
      have h3 := Γ.digestHeads_steps_le (B.digest (A.digest (Digest.node (cond fast 1 2) Digest.start)))
      have h4 : Digest.node (cond fast 1 2) Digest.start % 2048 ≤ 2046 := by cases fast <;> decide
      have h5 : Digest.start.steps ≤ 2 := by decide
      unfold_steps
      simp only [Question.vars, Digest.node.steps]
      omega
  | tm fast Φ Γ t u A =>
      have h1 := t.digest_steps_le (Digest.node (cond fast 3 4) Digest.start)
      have h2 := u.digest_steps_le (t.digest (Digest.node (cond fast 3 4) Digest.start))
      have h3 := Γ.digestHeads_steps_le (u.digest (t.digest (Digest.node (cond fast 3 4) Digest.start)))
      have h4 : Digest.node (cond fast 3 4) Digest.start % 2048 ≤ 2046 := by cases fast <;> decide
      have h5 : Digest.start.steps ≤ 2 := by decide
      unfold_steps
      simp only [Question.vars, Digest.node.steps]
      omega
  | neut fast Φ Γ t u =>
      have h1 := t.digest_steps_le (Digest.node (cond fast 5 6) Digest.start)
      have h2 := u.digest_steps_le (t.digest (Digest.node (cond fast 5 6) Digest.start))
      have h3 := Γ.digestHeads_steps_le (u.digest (t.digest (Digest.node (cond fast 5 6) Digest.start)))
      have h4 : Digest.node (cond fast 5 6) Digest.start % 2048 ≤ 2046 := by cases fast <;> decide
      have h5 : Digest.start.steps ≤ 2 := by decide
      unfold_steps
      simp only [Question.vars, Digest.node.steps]
      omega

end Feijoa.Kernel
