import Feijoa.Cost.Hash
import Feijoa.Kernel.Conv.Mono

/-!
# How many steps the comparison with a table takes (`Feijoa.Cost.StoredConv`)

The comparison without a table can ask the same question 2^n times (#677). `Question.stored_steps_le` bounds all steps
of the comparison with a table together. Each different question whose answer it keeps pays for 16 steps, and for one
more for each 16 of its nodes. A question that is too large to keep its answer pays for the square of the limit that it
did not meet, divided by 256. One step is one run of `convTyStep`, `convTmStep` or `convNeutStep`, which can evaluate
terms.

Each step looks up one question. `Feijoa.Cost.Trim` bounds what that takes.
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

/-- How many nodes a question has. -/
def Question.nodes : Question → Nat
  | .ty _ Φ Γ A B => Φ.nodes + A.nodes + B.nodes + Γ.nodes
  | .tm _ Φ Γ t u A => Φ.nodes + t.nodes + u.nodes + A.nodes + Γ.nodes
  | .neut _ Φ Γ t u => Φ.nodes + t.nodes + u.nodes + Γ.nodes

theorem Question.left_eq (q : Question) (k : Nat) : q.left k = k - q.nodes := by
  cases q <;> simp only [left, nodes, FaceCtx.left_eq, Ty.left_eq, Tm.left_eq, Ctx.left_eq] <;> omega

namespace Stored

/-- How many steps the questions pay for. -/
def paid (qs : List Question) : Nat := (qs.map fun q => 16 + q.nodes / 16).sum

/-- The table has each question once, where its hash leads. Its questions, and the largest that it did not keep, pay for
    its steps, except for `p` of them. The limit grows with the steps. -/
structure Good (p : Nat) (T : Table) : Prop where
  placed : T.answers.Placed 0
  nodup : T.answers.questions.Nodup
  steps : T.steps + T.wait ≤ paid T.answers.questions + freeAnswers + T.large * T.large / 256 + T.again + p
  large : T.large ≤ T.limit
  low : 256 * T.steps ≤ T.limit * T.limit
  high : T.limit * T.limit ≤ 4194304 + 1024 * T.steps
  room : 2048 ≤ T.limit

theorem Good.mono {p p' : Nat} {T : Table} (h : Good p T) (hp : p ≤ p') : Good p' T :=
  { h with steps := Nat.le_trans h.steps (Nat.add_le_add_left hp _) }

/-- How many of `k` steps can be left without an answer. -/
def owed (k : Nat) {α : Type} : CheckOutcome α → Nat
  | .outOfFuel _ => k
  | _ => 0

/-- From a good table `x` leads to a good one. Up to `k` more steps are not paid if it runs out of fuel. -/
def Counted (k : Nat) {α : Type} (x : Stored α) (_ : Nat → CheckOutcome α) : Prop :=
  ∀ p T, Good p T → Good (p + owed k (x T).1) (x T).2

private theorem counted_lifts (k : Nat) : Lifts (M := Stored) (N := CheckOutcome) (Counted k) where
  give _ _ _ hT := hT.mono (Nat.le_add_right _ _)
  bind {α β x y f g} hx hf p T hT := by
    have h1 := hx p T hT
    show Good (p + owed k (Steps.bind x f T).1) (Steps.bind x f T).2
    dsimp only [Steps.bind]
    split <;> rename_i e <;> rw [e] at h1 <;> dsimp only at h1 ⊢
    · exact hf _ p _ h1
    · exact h1
    · exact h1

private theorem next_good {p : Nat} {T : Table} (hT : Good p T) : Good (p + 1) T.next := by
  have h1 := hT.steps
  have h2 := hT.low
  have h3 := hT.high
  have h4 := hT.room
  have h5 := hT.large
  have h6 : 2048 * 2048 ≤ T.limit * T.limit := Nat.mul_le_mul h4 h4
  have h7 : 2 * T.limit * (2 * T.limit) = 4 * (T.limit * T.limit) := Nat.mul_mul_mul_comm 2 _ 2 _
  unfold Table.next
  dsimp only
  split <;> refine ⟨hT.placed, hT.nodup, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

private theorem keep_good {p : Nat} {q : Question} {a : CheckOutcome q.Answer} {T : Table} (hT : Good (p + 1) T) :
    Good (p + owed 1 (keep q a T).1) (keep q a T).2 := by
  have hs := hT.steps
  unfold keep
  split
  · rename_i w e
    refine { hT with steps := ?_ }
    dsimp only
    rw [e] at hs; omega
  · rename_i e
    split
    · have hl := hT.low
      refine { hT with steps := ?_, large := Nat.le_refl _ }
      dsimp only
      rw [e]; omega
    rename_i q' e'
    dsimp only
    split
    · rename_i A e'
      have ⟨h1, h2, h3⟩ := Answers.add_spec (q := q') hT.placed (T' := A) (by rw [Nat.pow_zero, Nat.div_one]; exact e')
      refine { hT with placed := h1, nodup := h3.nodup_iff.mpr (List.nodup_cons.mpr ⟨h2, hT.nodup⟩), steps := ?_ }
      have h4 : paid A.questions = 16 + q'.nodes / 16 + paid T.answers.questions := by
        unfold paid; rw [(h3.map _).sum_nat, List.map_cons, List.sum_cons]
      have h5 := q'.left_eq T.limit
      dsimp only
      rw [h4, e] at *
      dsimp only [pause]; omega
    · refine { hT with steps := ?_ }
      dsimp only; omega

private theorem Counted.visit {k : Nat} {q : Question} {x : Stored q.Answer} {y y' : Nat → CheckOutcome q.Answer}
    (hx : Counted k x y) : Counted (k + 1) (visit q x) y' := by
  intro p T hT
  unfold Stored.visit
  split
  · exact hT.mono (Nat.le_add_right _ _)
  · have h1 := hx _ _ (next_good hT)
    split
    · rename_i e; rw [e] at h1; dsimp only [owed] at h1 ⊢
      rw [Nat.add_assoc, Nat.add_comm 1] at h1; exact h1
    · rename_i a T' hne e; rw [e] at h1
      have h5 : owed k a = 0 := by
        cases a with
        | outOfFuel s => exact absurd rfl (hne s)
        | _ => rfl
      dsimp only at h1 ⊢
      rw [h5] at h1
      have h3 := keep_good (q := q) (a := a) h1
      have h6 : owed 1 (keep q a T').1 ≤ owed (k + 1) (keep q a T').1 := by
        cases (keep q a T').1 with
        | outOfFuel _ => exact Nat.succ_le_succ (Nat.zero_le k)
        | _ => exact Nat.le_refl 0
      exact h3.mono (Nat.add_le_add_left h6 _)

private theorem stored_counted [cmp : GlueCmp] (S : Sig) : ∀ fuel,
    Calls.Lift (Counted fuel) (.stored fuel S) fun F => .direct F S
  | 0 => by
      have h {α : Type} (o : CheckOutcome α) (y) : Counted 0 (Steps.give o : Stored α) y :=
        fun _ _ hT => hT.mono (Nat.le_add_right _ _)
      exact ⟨fun _ {_ _} _ _ _ _ => h _ _, fun _ {_ _} _ _ _ _ _ => h _ _, fun _ {_ _} _ _ _ _ => h _ _⟩
  | fuel + 1 => by
      have h := (stored_counted S fuel).next (counted_lifts fuel) (f₂ := id) (.inl ⟨.refl cmp, fuel, fun _ h => h⟩) S
      exact {
        ty := fun fast _ _ Φ Γ A B => Counted.visit (q := .ty fast Φ Γ A B) (h.ty fast Φ Γ A B)
        tm := fun fast _ _ Φ Γ t u A => Counted.visit (q := .tm fast Φ Γ t u A) (h.tm fast Φ Γ t u A)
        neut := fun fast _ _ Φ Γ t u => Counted.visit (q := .neut fast Φ Γ t u) (h.neut fast Φ Γ t u) }

end Stored

/-- **All steps of a comparison together are bounded by the different questions that it keeps,** with further terms for
    questions that were too large to keep and for answers that the table already had. The kept questions are all
    different. Each pays for 16 steps, and for one more for each 16 of its nodes (`Stored.paid`). `T.large` is the limit that the last question
    did not meet whose answer it could not keep, and 0 if it could keep all. So a large question can be asked again until
    the steps reach the square of its size, divided by 256, and not longer. `T.again` counts the answers that it did not
    keep because the question was answered inside itself.

    Without the table, the number of steps can double with each definition while the number of different questions grows
    by a few. This is the whole of `convTy` and `convTm` (`answer_eq_stored`), also if they run out of fuel. -/
theorem Question.stored_steps_le [GlueCmp] (fuel : Nat) (S : Sig) (q : Question) :
    let T := (q.stored fuel S Stored.start).2
    T.answers.questions.Nodup ∧
      T.limit * T.limit ≤ 4194304 + 1024 * T.steps ∧
      T.steps ≤ Stored.paid T.answers.questions + Stored.freeAnswers + T.large * T.large / 256 + T.again + fuel := by
  have h : Stored.Counted fuel (q.stored fuel S) fun F => q.direct F S := by
    have h := Stored.stored_counted S fuel
    cases q with
    | ty fast Φ Γ A B => exact h.ty fast Φ Γ A B
    | tm fast Φ Γ t u A => exact h.tm fast Φ Γ t u A
    | neut fast Φ Γ t u => exact h.neut fast Φ Γ t u
  have h1 := h 0 Stored.start ⟨trivial, .nil, by decide, by decide, by decide, by decide, by decide⟩
  have h2 := h1.steps
  have h3 : Stored.owed fuel (q.stored fuel S Stored.start).1 ≤ fuel := by
    unfold Stored.owed; split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  exact ⟨h1.nodup, h1.high, by omega⟩

/-- With the evaluators that the program uses, a comparison is one run with a new table. -/
theorem answer_eq_stored [cmp : GlueCmp] (h : cmp.stores = true) (fuel : Nat) (S : Sig) (q : Question) :
    answer fuel S q = (q.stored fuel S Stored.start).1 := by
  unfold answer; rw [h]

end Feijoa.Kernel
