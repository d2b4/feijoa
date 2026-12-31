/-
Trial: ways to make a search fast, with their theorems.

`next q` lists the ways to answer yes to the question `q`. A way is a list of questions that all need a yes.

* `solve` searches with a table. It works out each question at most once, and both of its answers are right
  (`work_le`, `solve_iff`).
* `follow` does not search. It reads from a record which way to take (`follow_iff`).
-/
namespace Ask
variable {Q : Type u}

inductive Yes (next : Q → List (List Q)) : Q → Prop where
  | way {q w} : w ∈ next q → (∀ p ∈ w, Yes next p) → Yes next q

/-- A mark that only takes ways away never adds a yes. -/
theorem Yes.mono {next next' : Q → List (List Q)} (h : ∀ q, ∀ w ∈ next' q, w ∈ next q) {q : Q} (y : Yes next' q) : Yes next q := by
  induction y with
  | way hw _ ih => exact .way (h _ _ hw) ih

/-! ## A search with a table -/

structure Tab (Q : Type u) where
  /-- each question that is finished, with its answer -/
  seen : List (Q × Bool) := []
  /-- the cost of all the questions that were worked out -/
  work : Nat := 0

def Tab.keys (T : Tab Q) : List Q := T.seen.map (·.1)

section
variable [DecidableEq Q] (next : Q → List (List Q)) (cost : Q → Nat)

mutual
  /-- `cost q` is what it takes to list the ways of `q` and to go through them once. -/
  def solve : Nat → Q → Tab Q → Bool × Tab Q
    | 0, _, T => (false, T)
    | n + 1, q, T =>
        match T.seen.lookup q with
        | some b => (b, T)
        | none =>
            let r := some_ n (next q) { T with work := T.work + cost q }
            (r.1, { r.2 with seen := (q, r.1) :: r.2.seen })
  def some_ (n : Nat) : List (List Q) → Tab Q → Bool × Tab Q
    | [], T => (false, T)
    | w :: ws, T => let r := all_ n w T; if r.1 then r else some_ n ws r.2
  def all_ (n : Nat) : List Q → Tab Q → Bool × Tab Q
    | [], T => (true, T)
    | q :: qs, T => let r := solve n q T; if r.1 then all_ n qs r.2 else r
end
end

theorem not_key [DecidableEq Q] {q : Q} : ∀ {l : List (Q × Bool)}, l.lookup q = none → q ∉ l.map (·.1)
  | [], _ => by simp
  | (a, b) :: l, h => by
      simp only [List.lookup] at h; split at h
      · cases h
      · rename_i hne; simp only [List.map, List.mem_cons, not_or]
        exact ⟨by simpa using hne, not_key h⟩

theorem lookup_mem [DecidableEq Q] {q : Q} {b : Bool} : ∀ {l : List (Q × Bool)}, l.lookup q = some b → (q, b) ∈ l
  | (a, c) :: l, h => by
      simp only [List.lookup] at h; split at h
      · rename_i he; cases h; rw [beq_iff_eq.mp he]; exact .head _
      · exact .tail _ (lookup_mem h)

/-- A list without repetition costs at most what any list that contains it costs. -/
theorem sum_le (cost : Q → Nat) : ∀ {l U : List Q}, l.Nodup → (∀ q ∈ l, q ∈ U) → (l.map cost).sum ≤ (U.map cost).sum
  | [], _, _, _ => by simp
  | a :: l, U, h, hs => by
      have ⟨ha, h⟩ := List.nodup_cons.mp h
      obtain ⟨s, t, rfl⟩ := List.append_of_mem (hs a (.head _))
      have := sum_le cost (U := s ++ t) h fun q hq => by
        have hm := hs q (.tail _ hq)
        simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with h | rfl | h
        · exact .inl h
        · exact absurd hq ha
        · exact .inr h
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at this ⊢; omega

section
variable [DecidableEq Q] {next : Q → List (List Q)} {cost : Q → Nat} {U : List Q} {m : Q → Nat}

/-- What every call keeps true: the work is the cost of the finished questions and of the `extra` that is still
open, no question is there twice, all are in `U`, and every answer is right. -/
structure Ok (next : Q → List (List Q)) (cost : Q → Nat) (U : List Q) (extra : Nat) (T : Tab Q) : Prop where
  work : T.work = (T.keys.map cost).sum + extra
  nodup : T.keys.Nodup
  sub : ∀ q ∈ T.keys, q ∈ U
  right : ∀ q b, (q, b) ∈ T.seen → (b = true ↔ Yes next q)

/-- Every question that `T'` has and `T` has not is smaller than `k`. -/
def New (m : Q → Nat) (k : Nat) (T T' : Tab Q) : Prop := ∀ p ∈ T'.keys, p ∈ T.keys ∨ m p < k

omit [DecidableEq Q] in
theorem empty_ok : Ok next cost U 0 {} := ⟨rfl, List.nodup_nil, by simp [Tab.keys], nofun⟩

variable (hU : ∀ q ∈ U, ∀ w ∈ next q, ∀ p ∈ w, p ∈ U) (hm : ∀ q, ∀ w ∈ next q, ∀ p ∈ w, m p < m q)
set_option linter.unusedSectionVars false
include hU hm

mutual
  theorem solve_ok : ∀ n q T x, q ∈ U → m q < n → Ok next cost U x T →
      Ok next cost U x (solve next cost n q T).2 ∧ New m (m q + 1) T (solve next cost n q T).2 ∧
      ((solve next cost n q T).1 = true ↔ Yes next q)
    | 0, _, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
    | n + 1, q, T, x, hq, hn, h => by
        rw [solve]; split
        · rename_i hl; exact ⟨h, fun _ hp => .inl hp, h.right _ _ (lookup_mem hl)⟩
        · rename_i hl
          have ⟨h1, hnew, hr⟩ := some_ok n (m q) (next q) { T with work := T.work + cost q } (x + cost q)
            (hU q hq) (hm q) (by omega) ⟨by have := h.work; simp only [Tab.keys] at this ⊢; omega, h.nodup, h.sub, h.right⟩
          have hr : _ ↔ Yes next q := hr.trans ⟨fun ⟨w, hw, hp⟩ => .way hw hp, fun | .way hw hp => ⟨_, hw, hp⟩⟩
          have hfresh := fun hk => (hnew q hk).elim (not_key hl) (Nat.lt_irrefl _)
          refine ⟨⟨?_, List.nodup_cons.mpr ⟨hfresh, h1.nodup⟩, ?_, ?_⟩, ?_, hr⟩
          · have := h1.work; simp only [Tab.keys, List.map_cons, List.sum_cons] at this ⊢; omega
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
            · exact hq
            · exact h1.sub p hp
          · intro p b hp; rcases List.mem_cons.mp hp with hp | hp
            · cases hp; exact hr
            · exact h1.right p b hp
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
            · exact .inr (Nat.lt_succ_self _)
            · exact (hnew p hp).imp id Nat.lt_succ_of_lt
  theorem some_ok (n k) : ∀ ws T x, (∀ w ∈ ws, ∀ p ∈ w, p ∈ U) → (∀ w ∈ ws, ∀ p ∈ w, m p < k) → k ≤ n →
      Ok next cost U x T → Ok next cost U x (some_ next cost n ws T).2 ∧ New m k T (some_ next cost n ws T).2 ∧
      ((some_ next cost n ws T).1 = true ↔ ∃ w ∈ ws, ∀ p ∈ w, Yes next p)
    | [], _, _, _, _, _, h => by rw [some_]; exact ⟨h, fun _ hp => .inl hp, by simp⟩
    | w :: ws, T, x, hw, hk, hn, h => by
        have ⟨h1, n1, r1⟩ := all_ok n k w T x (hw w (.head _)) (hk w (.head _)) hn h
        rw [some_]; split
        · rename_i hb; exact ⟨h1, n1, iff_of_true hb ⟨w, .head _, r1.mp hb⟩⟩
        · rename_i hb
          have ⟨h2, n2, r2⟩ := some_ok n k ws _ x (fun w h => hw w (.tail _ h)) (fun w h => hk w (.tail _ h)) hn h1
          refine ⟨h2, fun p hp => (n2 p hp).elim (n1 p) .inr, r2.trans ⟨fun ⟨w, h, hp⟩ => ⟨w, .tail _ h, hp⟩, ?_⟩⟩
          rintro ⟨v, hv, hp⟩; rcases List.mem_cons.mp hv with rfl | hv
          · exact absurd (r1.mpr hp) hb
          · exact ⟨v, hv, hp⟩
  theorem all_ok (n k) : ∀ qs T x, (∀ p ∈ qs, p ∈ U) → (∀ p ∈ qs, m p < k) → k ≤ n → Ok next cost U x T →
      Ok next cost U x (all_ next cost n qs T).2 ∧ New m k T (all_ next cost n qs T).2 ∧
      ((all_ next cost n qs T).1 = true ↔ ∀ p ∈ qs, Yes next p)
    | [], _, _, _, _, _, h => by rw [all_]; exact ⟨h, fun _ hp => .inl hp, by simp⟩
    | q :: qs, T, x, hq, hk, hn, h => by
        have ⟨h1, n1, r1⟩ := solve_ok n q T x (hq q (.head _)) (Nat.lt_of_lt_of_le (hk q (.head _)) hn) h
        have n1 : New m k T _ := fun p hp => (n1 p hp).imp id fun h => Nat.lt_of_lt_of_le h (hk q (.head _))
        rw [all_]; split
        · rename_i hb
          have ⟨h2, n2, r2⟩ := all_ok n k qs _ x (fun p h => hq p (.tail _ h)) (fun p h => hk p (.tail _ h)) hn h1
          exact ⟨h2, fun p hp => (n2 p hp).elim (n1 p) .inr,
            r2.trans ⟨fun h => List.forall_mem_cons.mpr ⟨r1.mp hb, h⟩, fun h => (List.forall_mem_cons.mp h).2⟩⟩
        · rename_i hb; exact ⟨h1, n1, iff_of_false hb fun h => hb (r1.mpr (h q (.head _)))⟩
end

/-- The work is at most the cost of every question once. -/
theorem work_le {n q} (hq : q ∈ U) (hn : m q < n) : (solve next cost n q {}).2.work ≤ (U.map cost).sum := by
  have h := (solve_ok (cost := cost) hU hm n q {} 0 hq hn empty_ok).1
  rw [h.work]; exact sum_le cost h.nodup h.sub

/-- Yes and no are both right. -/
theorem solve_iff {n q} (hq : q ∈ U) (hn : m q < n) : (solve next cost n q {}).1 = true ↔ Yes next q :=
  (solve_ok (cost := cost) hU hm n q {} 0 hq hn empty_ok).2.2
end

/-! ## No search: a record says which way to take -/

inductive Record where
  | take (way : Nat) (rest : List Record)

mutual
  def follow (next : Q → List (List Q)) : Record → Q → Bool
    | .take i rs, q => match (next q)[i]? with
        | none => false
        | some w => followAll next rs w
  def followAll (next : Q → List (List Q)) : List Record → List Q → Bool
    | [], [] => true
    | r :: rs, q :: qs => follow next r q && followAll next rs qs
    | _, _ => false
end

mutual
  theorem follow_yes {next : Q → List (List Q)} : ∀ r q, follow next r q = true → Yes next q
    | .take i rs, q, h => by
        rw [follow] at h; split at h
        · cases h
        · rename_i w hw; exact .way (List.mem_of_getElem? hw) (followAll_yes rs w h)
  theorem followAll_yes {next : Q → List (List Q)} : ∀ rs qs, followAll next rs qs = true → ∀ q ∈ qs, Yes next q
    | [], [], _ => nofun
    | r :: rs, q :: qs, h => by
        rw [followAll, Bool.and_eq_true] at h
        exact List.forall_mem_cons.mpr ⟨follow_yes r q h.1, followAll_yes rs qs h.2⟩
    | [], _ :: _, h => by simp [followAll] at h
    | _ :: _, [], h => by simp [followAll] at h
end

/-- A record is accepted only for a question with a derivation, and each such question has one. -/
theorem follow_iff {next : Q → List (List Q)} {q} : (∃ r, follow next r q = true) ↔ Yes next q := by
  refine ⟨fun ⟨r, h⟩ => follow_yes r q h, fun h => ?_⟩
  induction h with
  | @way q w hw _ ih =>
      have : ∀ qs : List Q, (∀ p ∈ qs, ∃ r, follow next r p = true) → ∃ rs, followAll next rs qs = true := by
        intro qs; induction qs with
        | nil => exact fun _ => ⟨[], rfl⟩
        | cons p ps ih =>
            intro h
            have ⟨r, hr⟩ := h p (.head _)
            have ⟨rs, hrs⟩ := ih fun p hp => h p (.tail _ hp)
            exact ⟨r :: rs, by rw [followAll, hr, hrs]; rfl⟩
      have ⟨rs, hrs⟩ := this w ih
      have ⟨i, hi⟩ := List.getElem?_of_mem hw
      exact ⟨.take i rs, by rw [follow, hi]; exact hrs⟩
end Ask

#print axioms Ask.work_le
#print axioms Ask.solve_iff
#print axioms Ask.follow_iff
#print axioms Ask.Yes.mono
