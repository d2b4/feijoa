import Feijoa.Cost.Lists
import Feijoa.Cost.Unfolding
import Feijoa.Frontend.Surface.Struct

/-!
# How long the search for a field of a structure takes (`Feijoa.Cost.StructFields`)

A structure can extend others that extend one structure in turn, so the ways up to it can double with each level.
`searchField` keeps at most two places for each structure (`FieldPlace.addTo`). So a level costs at most twice what the
structures above cost, however many ways lead to them.
-/

namespace Feijoa.Frontend.Surface

count_steps List.countP.go List.countP FieldPlace.sameStruct FieldPlace.addTo FieldHits.join stepAll searchField

variable {step : FieldPlace → FieldHits × List FieldPlace} {step_steps : FieldPlace → Nat}

private theorem countP_steps_le {α : Type} {p : α → Bool} {p_steps : α → Nat} {E : Nat} : ∀ (l : List α) (n : Nat),
    (∀ a ∈ l, p_steps a ≤ E) → List.countP.go.steps p p_steps l n ≤ (E + 2) * l.length + 1
  | [], _, _ => by unfold_steps; omega
  | a :: l, n, h => by
      have h1 := h a (List.mem_cons_self ..)
      have h2 n := countP_steps_le (p := p) l n fun b hb => h b (List.mem_cons_of_mem _ hb)
      have h3 := h2 n
      have h4 := h2 (n + 1)
      unfold_steps
      rw [List.length_cons, Nat.mul_succ]
      split <;> omega

private theorem countP_le {α : Type} {p : α → Bool} {p_steps : α → Nat} {E : Nat} (l : List α)
    (h : ∀ a ∈ l, p_steps a ≤ E) : List.countP.steps p p_steps l ≤ (E + 2) * l.length + 2 := by
  have := countP_steps_le (p := p) l 0 h
  unfold_steps
  omega

/-- Places that are in `V`, at most two for each structure. -/
private structure Twice (V : FieldPlace → Prop) (ps : List FieldPlace) : Prop where
  all : ∀ p ∈ ps, V p
  two : ∀ p : FieldPlace, ps.countP p.sameStruct ≤ 2

private theorem sameStruct_iff {p q : FieldPlace} : p.sameStruct q = true ↔ p.name = q.name ∧ p.mod = q.mod :=
  (Bool.and_eq_true_iff).trans (and_congr nameEq_true_iff modNameEq_true_iff)

private theorem Twice.addTo {V : FieldPlace → Prop} {ps p} (h : Twice V ps) (hp : V p) : Twice V (p.addTo ps) := by
  unfold FieldPlace.addTo
  split
  · exact h
  · rename_i h2
    refine ⟨fun q hq => ?_, fun q => ?_⟩
    · cases hq with
      | head => exact hp
      | tail _ hq => exact h.all q hq
    · rw [List.countP_cons]
      split
      · rename_i h3
        have h4 : q.sameStruct = p.sameStruct := by
          have ⟨h5, h6⟩ := sameStruct_iff.mp h3
          funext r
          unfold FieldPlace.sameStruct
          rw [h5, h6]
        rw [h4]
        have h5 : ¬ 2 ≤ ps.countP p.sameStruct := fun h => h2 (Nat.ble_eq_true_of_le h)
        omega
      · exact h.two q

private theorem Twice.foldr {V : FieldPlace → Prop} {ps} (h : Twice V ps) : ∀ next : List FieldPlace, (∀ p ∈ next, V p) →
    Twice V (next.foldr FieldPlace.addTo ps)
  | [], _ => h
  | p :: next, hn => (Twice.foldr h next fun q hq => hn q (List.mem_cons_of_mem _ hq)).addTo (hn p (List.mem_cons_self ..))

/-- So there are at most twice as many as there are structures. -/
private theorem length_le : ∀ (S ps : List FieldPlace), (∀ p ∈ ps, ∃ s ∈ S, s.sameStruct p = true) →
    (∀ p : FieldPlace, ps.countP p.sameStruct ≤ 2) → ps.length ≤ 2 * S.length
  | [], [], _, _ => Nat.zero_le _
  | [], p :: _, h, _ => have ⟨_, h, _⟩ := h p (List.mem_cons_self ..); nomatch h
  | s :: S, ps, h, h2 => by
      have h3 := length_le S (ps.filter fun p => !s.sameStruct p) (fun p hp => by
          have ⟨h4, h5⟩ := List.mem_filter.mp hp
          have ⟨r, hr, h6⟩ := h p h4
          cases hr with
          | head => rw [h6] at h5; cases h5
          | tail _ hr => exact ⟨r, hr, h6⟩)
        fun p => Nat.le_trans (List.filter_sublist.countP_le) (h2 p)
      have h4 := h2 s
      have h5 : ps.length = ps.countP s.sameStruct + (ps.filter fun p => !s.sameStruct p).length := by
        clear h h2 h3 h4
        induction ps with
        | nil => rfl
        | cons p ps ih =>
            rw [List.countP_cons, List.filter_cons, List.length_cons]
            cases s.sameStruct p <;> simp only [Bool.not_true, Bool.not_false, ite_true, ite_false,
              Bool.false_eq_true, List.length_cons] <;> omega
      rw [List.length_cons]
      omega

/-- What a bound needs to know about the places `V` that a search comes to: the structures are those of `S`, one step
    takes at most `W` steps of computing and gives at most `P` parents, and to compare two places takes at most `E`. -/
structure FieldSpace (step : FieldPlace → FieldHits × List FieldPlace) (step_steps : FieldPlace → Nat)
    (V : FieldPlace → Prop) (S : List FieldPlace) (W P E : Nat) : Prop where
  structs : ∀ p, V p → ∃ s ∈ S, s.sameStruct p = true
  step_le : ∀ p, V p → step_steps p ≤ W
  few : ∀ p, V p → (step p).2.length ≤ P
  closed : ∀ p, V p → ∀ q ∈ (step p).2, V q
  same_le : ∀ p q, V p → V q → FieldPlace.sameStruct.steps p q ≤ E

section
variable {V : FieldPlace → Prop} {S : List FieldPlace} {W P E : Nat}

private theorem addTo_steps_le (h : FieldSpace step step_steps V S W P E) {p ps} (hp : V p) (hs : Twice V ps) :
    FieldPlace.addTo.steps p ps ≤ (E + 2) * (2 * S.length) + 4 := by
  have h1 : List.countP.steps p.sameStruct (fun q => FieldPlace.sameStruct.steps p q) ps ≤ _ := countP_le ps fun q hq => h.same_le p q hp (hs.all q hq)
  have h2 := Nat.mul_le_mul_left (E + 2) (length_le S ps (fun q hq => h.structs q (hs.all q hq)) hs.two)
  unfold_steps
  omega

private theorem foldr_steps_le (h : FieldSpace step step_steps V S W P E) {ps} (hs : Twice V ps) :
    ∀ next : List FieldPlace, (∀ p ∈ next, V p) →
      List.foldr.steps FieldPlace.addTo FieldPlace.addTo.steps ps next ≤ ((E + 2) * (2 * S.length) + 5) * next.length + 1
  | [], _ => by unfold_steps; omega
  | p :: next, hn => by
      have hn' := fun q hq => hn q (List.mem_cons_of_mem _ hq)
      have h1 := foldr_steps_le h hs next hn'
      have h2 := addTo_steps_le h (hn p (List.mem_cons_self ..)) (hs.foldr next hn')
      unfold_steps
      rw [List.length_cons, Nat.mul_succ]
      omega

private theorem stepAll_twice (h : FieldSpace step step_steps V S W P E) : ∀ ps : List FieldPlace, (∀ p ∈ ps, V p) →
    Twice V (stepAll step ps).2
  | [], _ => ⟨fun _ h => (nomatch h), fun _ => Nat.zero_le _⟩
  | p :: ps, hp => Twice.foldr (stepAll_twice h ps fun q hq => hp q (List.mem_cons_of_mem _ hq)) _
      (h.closed p (hp p (List.mem_cons_self ..)))

theorem stepAll_steps_le (h : FieldSpace step step_steps V S W P E) : ∀ ps : List FieldPlace, (∀ p ∈ ps, V p) →
    stepAll.steps step step_steps ps ≤ (W + ((E + 2) * (2 * S.length) + 5) * P + 4) * ps.length + 1
  | [], _ => by unfold_steps; omega
  | p :: ps, hp => by
      have hp' := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      have h0 := hp p (List.mem_cons_self ..)
      have h1 := h.step_le p h0
      have h2 := stepAll_steps_le h ps hp'
      have h3 : List.foldr.steps FieldPlace.addTo (fun p ps => FieldPlace.addTo.steps p ps) (stepAll step ps).2 (step p).2 ≤ _ :=
        foldr_steps_le h (stepAll_twice h ps hp') (step p).2 (h.closed p h0)
      have h4 := Nat.mul_le_mul_left ((E + 2) * (2 * S.length) + 5) (h.few p h0)
      have h5 (a b) : FieldHits.join.steps a b ≤ 1 := by cases a <;> cases b <;> exact Nat.le_refl 1
      have h6 := h5 (step p).1 (stepAll step ps).1
      unfold_steps
      rw [List.length_cons, Nat.mul_succ]
      omega

/-- **A level of the search costs at most what the structures above cost twice**, however many ways lead to them. -/
theorem searchField_steps_le (h : FieldSpace step step_steps V S W P E) : ∀ (fuel : Nat) (hits : FieldHits)
    (ps : List FieldPlace), (∀ p ∈ ps, V p) → (∀ p : FieldPlace, ps.countP p.sameStruct ≤ 2) →
    searchField.steps step step_steps fuel hits ps ≤
      ((W + ((E + 2) * (2 * S.length) + 5) * P + 4) * (2 * S.length) + 4) * fuel + 1
  | 0, hits, ps, _, _ => by cases hits <;> cases ps <;> (unfold_steps; omega)
  | fuel + 1, hits, ps, hp, h2 => by
      have h1 := stepAll_steps_le h ps hp
      have h3 := Nat.mul_le_mul_left (W + ((E + 2) * (2 * S.length) + 5) * P + 4)
        (length_le S ps (fun q hq => h.structs q (hp q hq)) h2)
      have h4 := stepAll_twice h ps hp
      have h5 (hits) := searchField_steps_le h fuel hits _ h4.all h4.two
      have h6 (a b) : FieldHits.join.steps a b ≤ 1 := by cases a <;> cases b <;> exact Nat.le_refl 1
      rw [Nat.mul_succ]
      have h7 := h5 (hits.join (stepAll step ps).1)
      have h8 := h6 hits (stepAll step ps).1
      rw [searchField.steps.eq_def]
      cases hits <;> cases ps <;> dsimp only <;> omega

end

end Feijoa.Frontend.Surface
