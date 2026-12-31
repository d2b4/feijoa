/-!
# A search that answers each question once (`Feijoa.Frontend.Surface.Search`)

A question holds if in one of its `ways` every smaller question holds. The matcher's questions are of
this kind (`Validate/Numbered.lean`). Trying the ways one after another meets the same question again and
again, and after a refusal the work doubles with each level (#668). `search` keeps the answers to the
questions that have more than one way, and finds them by a number, the `key`. A question with one way or none
only passes on to smaller ones. `Feijoa/Cost/Search.lean` bounds the steps.
-/

namespace Feijoa.Frontend.Surface

variable {α : Type}

/-- The answers so far, in a binary tree. `here` has those whose key is 0. An answer with the key `2 * k + 1` is
    in `odd` under the key `k`, and one with the key `2 * k + 2` is in `even` under `k`. -/
inductive Seen (α : Type) where
  | none
  | node (here : List (α × Bool)) (odd even : Seen α)

/-- The answers with the key `k`. -/
def Seen.at : Seen α → Nat → List (α × Bool)
  | .none, _ => []
  | .node here odd even, k => if k = 0 then here else if k % 2 = 1 then odd.at (k / 2) else even.at (k / 2 - 1)

/-- `s` with the answer `p` under the key `k`. The first argument only bounds the recursion, and `k` is enough. -/
def Seen.add (p : α × Bool) : Nat → Nat → Seen α → Seen α
  | 0, _, s => s
  | d + 1, k, s =>
      let (here, odd, even) := match s with
        | .none => ([], .none, .none)
        | .node here odd even => (here, odd, even)
      if k = 0 then .node (p :: here) odd even
      else if k % 2 = 1 then .node here (odd.add p d (k / 2)) even
      else .node here odd (even.add p d (k / 2 - 1))

/-- The answer to `g` in a list of answers. -/
def answer (eq : α → α → Bool) (g : α) : List (α × Bool) → Option Bool
  | [] => none
  | (h, b) :: s => if eq g h then some b else answer eq g s

/-- Whether all of `gs` hold, by `f`. -/
def allOf (f : α → Seen α → Bool × Seen α) : List α → Seen α → Bool × Seen α
  | [], s => (true, s)
  | g :: gs, s => match f g s with
    | (true, s) => allOf f gs s
    | (false, s) => (false, s)

/-- Whether one of the ways `ws` holds, by `f`. -/
def anyOf (f : α → Seen α → Bool × Seen α) : List (List α) → Seen α → Bool × Seen α
  | [], s => (false, s)
  | gs :: ws, s => match allOf f gs s with
    | (true, s) => (true, s)
    | (false, s) => anyOf f ws s

/-- Whether `g` holds, and the answers with those that this took. `fuel` has to be more than the longest
    chain of questions from `g`. -/
def search (ways : α → List (List α)) (key : α → Nat) (eq : α → α → Bool) : Nat → α → Seen α → Bool × Seen α
  | 0, _, s => (false, s)
  | fuel + 1, g, s => match ways g with
    | [] => (false, s)
    | [gs] => allOf (search ways key eq fuel) gs s
    | ws =>
      let k := key g
      match answer eq g (s.at k) with
      | some b => (b, s)
      | none => match anyOf (search ways key eq fuel) ws s with
        | (b, s) => (b, s.add (g, b) (k + 1) k)

/-! ## It finds what holds -/

/-- After `add`, the new answer is under its key, and nothing else has changed. -/
theorem Seen.at_add {p : α × Bool} : ∀ {d k : Nat} {s : Seen α}, k < d → ∀ j,
    (s.add p d k).at j = if j = k then p :: s.at k else s.at j
  | d + 1, k, s, hd, j => by
      unfold add
      cases s <;> dsimp only <;> split <;> try split
      all_goals
        simp only [Seen.at]
        repeat' split
      all_goals first
        | rfl
        | (exfalso; omega)
        | (rw [at_add (by omega)]; split <;> first | (exfalso; omega) | rfl | (congr 2; omega))

/-- Every answer in `s` is right, and is to a question that is `V`. -/
def Seen.Right (V M : α → Prop) (s : Seen α) : Prop := ∀ k, ∀ p ∈ s.at k, V p.1 ∧ (p.2 = true ↔ M p.1)

theorem Seen.none_right {M V : α → Prop} : Seen.none.Right V M := fun _ _ h => nomatch h

theorem answer_right {V M : α → Prop} {eq : α → α → Bool} {g : α} (heq : ∀ h, V h → eq g h = true → (M g ↔ M h))
    {b : Bool} : ∀ {l : List (α × Bool)}, (∀ p ∈ l, V p.1 ∧ (p.2 = true ↔ M p.1)) → answer eq g l = some b → (b = true ↔ M g)
  | [], _, h => nomatch h
  | (h', _) :: l, hs, h => by
      unfold answer at h
      split at h
      · rename_i he
        cases h
        have ⟨h1, h2⟩ := hs _ (List.mem_cons_self ..)
        exact h2.trans (heq h' h1 he).symm
      · exact answer_right heq (fun p hp => hs p (List.mem_cons_of_mem _ hp)) h

section
variable {V M : α → Prop} {f : α → Seen α → Bool × Seen α}

theorem allOf_right : ∀ {gs : List α} {s : Seen α},
    (∀ g ∈ gs, ∀ s : Seen α, s.Right V M → ((f g s).1 = true ↔ M g) ∧ (f g s).2.Right V M) → s.Right V M →
    ((allOf f gs s).1 = true ↔ ∀ g ∈ gs, M g) ∧ (allOf f gs s).2.Right V M
  | [], _, _, hs => ⟨⟨fun _ => nofun, fun _ => rfl⟩, hs⟩
  | g :: gs, s, hf, hs => by
      have hg := hf g (List.mem_cons_self ..) s hs
      unfold allOf
      split <;> rename_i s' he <;> rw [he] at hg
      · have h := allOf_right (gs := gs) (fun g hg => hf g (List.mem_cons_of_mem _ hg)) hg.2
        refine ⟨h.1.trans ⟨fun h' k hk => ?_, fun h' k hk => h' k (List.mem_cons_of_mem _ hk)⟩, h.2⟩
        exact match List.mem_cons.mp hk with
          | .inl e => e ▸ hg.1.mp rfl
          | .inr hk => h' k hk
      · exact ⟨⟨nofun, fun h => hg.1.mpr (h g (List.mem_cons_self ..))⟩, hg.2⟩

theorem anyOf_right : ∀ {ws : List (List α)} {s : Seen α},
    (∀ gs ∈ ws, ∀ g ∈ gs, ∀ s : Seen α, s.Right V M → ((f g s).1 = true ↔ M g) ∧ (f g s).2.Right V M) → s.Right V M →
    ((anyOf f ws s).1 = true ↔ ∃ gs ∈ ws, ∀ g ∈ gs, M g) ∧ (anyOf f ws s).2.Right V M
  | [], _, _, hs => ⟨⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩, hs⟩
  | gs :: ws, s, hf, hs => by
      have hg := allOf_right (hf gs (List.mem_cons_self ..)) hs
      unfold anyOf
      split <;> rename_i s' he <;> rw [he] at hg
      · exact ⟨⟨fun _ => ⟨gs, List.mem_cons_self .., hg.1.mp rfl⟩, fun _ => rfl⟩, hg.2⟩
      · have h := anyOf_right (ws := ws) (fun gs hg => hf gs (List.mem_cons_of_mem _ hg)) hg.2
        refine ⟨h.1.trans ⟨fun ⟨k, hk, h'⟩ => ⟨k, List.mem_cons_of_mem _ hk, h'⟩, fun ⟨k, hk, h'⟩ => ?_⟩, h.2⟩
        exact match List.mem_cons.mp hk with
          | .inl e => absurd (hg.1.mpr (e ▸ h')) nofun
          | .inr hk => ⟨k, hk, h'⟩
end

/-- If `rank` falls with every question, a fuel above it is enough: `search` answers whether `M` holds,
    and every answer that it keeps is right. `V` is what `eq` may take for granted of a question: the first question has
    to be `V`, and then so are all that follow. -/
theorem search_right {ways : α → List (List α)} {key : α → Nat} {eq : α → α → Bool} {V M : α → Prop} {rank : α → Nat}
    (hM : ∀ g, V g → (M g ↔ ∃ gs ∈ ways g, ∀ h ∈ gs, M h)) (heq : ∀ g h, V g → V h → eq g h = true → (M g ↔ M h))
    (hV : ∀ g, V g → ∀ gs ∈ ways g, ∀ h ∈ gs, V h) (hrank : ∀ g, V g → ∀ gs ∈ ways g, ∀ h ∈ gs, rank h < rank g) :
    ∀ {fuel : Nat} {g : α} {s : Seen α}, rank g < fuel → V g → s.Right V M →
      ((search ways key eq fuel g s).1 = true ↔ M g) ∧ (search ways key eq fuel g s).2.Right V M
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, g, s, hr, hg, hs => by
      have ih : ∀ gs ∈ ways g, ∀ h ∈ gs, ∀ s : Seen α, s.Right V M →
          ((search ways key eq fuel h s).1 = true ↔ M h) ∧ (search ways key eq fuel h s).2.Right V M :=
        fun gs hw h hh s hs => search_right hM heq hV hrank
          (Nat.lt_of_lt_of_le (hrank g hg gs hw h hh) (Nat.le_of_lt_succ hr)) (hV g hg gs hw h hh) hs
      have hm := hM g hg
      unfold search
      split
      · rename_i hw
        rw [hw] at hm
        exact ⟨⟨nofun, fun h => let ⟨_, h, _⟩ := hm.mp h; nomatch h⟩, hs⟩
      · rename_i gs hw
        rw [hw] at hm ih
        have h := allOf_right (ih gs (List.mem_cons_self ..)) hs
        refine ⟨h.1.trans ⟨fun h => hm.mpr ⟨gs, List.mem_cons_self .., h⟩, fun h => ?_⟩, h.2⟩
        let ⟨_, h1, h2⟩ := hm.mp h
        exact List.mem_singleton.mp h1 ▸ h2
      · dsimp only
        split
        · exact ⟨answer_right (heq g · hg) (hs _) ‹_›, hs⟩
        · have h := anyOf_right ih hs
          have hb := h.1.trans hm.symm
          refine ⟨hb, fun j p hp => ?_⟩
          dsimp only at hp
          rw [Seen.at_add (Nat.lt_succ_self _)] at hp
          split at hp
          · exact match List.mem_cons.mp hp with
              | .inl e => e ▸ ⟨hg, hb⟩
              | .inr hp => h.2 _ p hp
          · exact h.2 _ p hp

end Feijoa.Frontend.Surface
