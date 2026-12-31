import CountSteps
import Feijoa.Frontend.Surface.Validate.Search

/-!
# How many steps a search takes that answers each question once (`Feijoa.Cost.Search`)

`search_steps_le` bounds `search` whatever the answer is. The bound is for questions from a list `S` that is
closed under asking. Each question of `S` is taken apart at most once, so the number of steps grows with the
length of `S`, and not with the number of ways to reach a question, which can double at each level (#668).
-/

namespace Feijoa.Frontend.Surface

variable {α : Type}

count_steps Seen.at Seen.add answer allOf anyOf search

/-- The sum of `f` over a list. -/
def total (f : α → Nat) : List α → Nat
  | [] => 0
  | g :: gs => f g + total f gs

theorem le_total {f : α → Nat} : ∀ {gs : List α} {g}, g ∈ gs → f g ≤ total f gs
  | _ :: _, _, .head _ => Nat.le_add_right ..
  | _ :: _, _, .tail _ h => Nat.le_trans (le_total h) (Nat.le_add_left ..)

/-- `List.Nodup.length_le_of_subset`, which uses `Classical.choice`. -/
theorem length_le_of_subset : ∀ {l S : List α}, l.Nodup → l ⊆ S → l.length ≤ S.length
  | [], _, _, _ => Nat.zero_le _
  | g :: l, S, h, hs => by
      have ⟨hg, hl⟩ := List.nodup_cons.mp h
      have ⟨S₁, S₂, e⟩ := List.append_of_mem (hs (List.mem_cons_self ..))
      subst e
      have := length_le_of_subset (S := S₁ ++ S₂) hl fun h hh =>
        match List.mem_append.mp (hs (List.mem_cons_of_mem _ hh)) with
        | .inl h' => List.mem_append_left _ h'
        | .inr h' => match List.mem_cons.mp h' with
          | .inl e => absurd (e ▸ hh) hg
          | .inr h' => List.mem_append_right _ h'
      simp only [List.length_append, List.length_cons] at this ⊢
      omega

/-- What a bound needs to know about the questions in `S`: finding the ways and the key of one
    takes at most `W` steps, it has at most `K` ways, and its key fits in `D` binary digits. Comparing two takes at
    most `E`. `tree g` is more than the sum of the `tree`s
    of the questions in one way of `g`, so it bounds a search from `g` that goes one way at each question. -/
structure Space (ways : α → List (List α)) (ways_steps key key_steps : α → Nat) (eq_steps : α → α → Nat)
    (S : List α) (tree : α → Nat) (W E K D T : Nat) : Prop where
  closed : ∀ g ∈ S, ∀ gs ∈ ways g, ∀ h ∈ gs, h ∈ S
  falls : ∀ g ∈ S, ∀ gs ∈ ways g, total tree gs < tree g
  pos : ∀ g ∈ S, 0 < tree g
  tree_le : ∀ g ∈ S, tree g ≤ T
  ways_le : ∀ g ∈ S, ways_steps g + key_steps g ≤ W
  few : ∀ g ∈ S, (ways g).length ≤ K
  digits : ∀ g ∈ S, key g + 1 < 2 ^ D
  eq_le : ∀ g ∈ S, ∀ h ∈ S, eq_steps g h ≤ E

/-- `s` has answers to the questions `l`, which are in `S` and differ from each other. -/
structure Seen.Fine (key : α → Nat) (S : List α) (s : Seen α) (l : List α) : Prop where
  sub : l ⊆ S
  once : l.Nodup
  found : ∀ g ∈ l, g ∈ (s.at (key g)).map (·.1)
  few : ∀ k, (s.at k).length ≤ l.length
  asked : ∀ k, (s.at k).map (·.1) ⊆ S

theorem Seen.none_fine {key : α → Nat} {S : List α} : Seen.none.Fine key S [] :=
  ⟨List.nil_subset _, List.nodup_nil, nofun, fun _ => Nat.le_refl _, fun _ => List.nil_subset _⟩

theorem Seen.Fine.add {key : α → Nat} {S : List α} {s : Seen α} {l : List α} (h : s.Fine key S l) {g : α} {b : Bool}
    (hg : g ∈ S) (hn : g ∉ l) : (s.add (g, b) (key g + 1) (key g)).Fine key S (g :: l) := by
  have e := Seen.at_add (p := (g, b)) (s := s) (Nat.lt_succ_self (key g))
  refine ⟨List.cons_subset.mpr ⟨hg, h.sub⟩, List.nodup_cons.mpr ⟨hn, h.once⟩, fun k hk => ?_, fun k => ?_, fun k => ?_⟩
  · rw [e]
    split
    · rename_i he
      exact match List.mem_cons.mp hk with
        | .inl hk => hk ▸ List.mem_cons_self ..
        | .inr hk => List.mem_cons_of_mem _ (he ▸ h.found k hk)
    · rename_i he
      exact match List.mem_cons.mp hk with
        | .inl hk => absurd (hk ▸ rfl) he
        | .inr hk => h.found k hk
  · have h1 := h.few (key g)
    have h2 := h.few k
    rw [e, List.length_cons]
    split
    · rw [List.length_cons]; omega
    · omega
  · rw [e]
    split
    · exact List.cons_subset.mpr ⟨hg, h.asked _⟩
    · exact h.asked k

theorem answer_none {eq : α → α → Bool} {g : α} (heq : eq g g = true) :
    ∀ {l : List (α × Bool)}, answer eq g l = none → g ∉ l.map (·.1)
  | [], _, h => nomatch h
  | (h', _) :: l, hn, h => by
      unfold answer at hn
      split at hn
      · cases hn
      · rename_i he
        exact match List.mem_cons.mp h with
          | .inl e => he (e ▸ heq)
          | .inr h => answer_none heq hn h

theorem answer_steps_le {S : List α} {eq : α → α → Bool} {eq_steps : α → α → Nat} {E : Nat} {g : α}
    (hE : ∀ h ∈ S, eq_steps g h ≤ E) : ∀ {l : List (α × Bool)}, l.map (·.1) ⊆ S →
      answer.steps eq eq_steps g l ≤ l.length * (E + 1) + 1
  | [], _ => by unfold_steps; omega
  | (h', b) :: l, hs => by
      have h1 := hE h' (hs (List.mem_cons_self ..))
      have h2 := answer_steps_le (eq := eq) hE (l := l) fun _ h => hs (List.mem_cons_of_mem _ h)
      unfold_steps
      rw [List.length_cons, Nat.succ_mul]
      split <;> omega

/-- `omega` on the implications `h1` and `h2` would use `Classical.choice`. -/
local macro "digits" h1:ident h2:ident : tactic => `(tactic| first
  | (clear $h1 $h2; omega)
  | (have := $h1 (by clear $h1 $h2; omega); clear $h1 $h2; omega)
  | (have := $h2 (by clear $h1 $h2; omega); clear $h1 $h2; omega))

/-- Finding the place of a key takes a step for each of its binary digits. -/
theorem Seen.at_steps_le : ∀ {D k : Nat} (s : Seen α), k + 1 < 2 ^ D → at.steps s k ≤ D + 1
  | _, _, .none, _ => by unfold_steps; omega
  | 0, _, _, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | D + 1, k, .node here odd even, h => by
      rw [Nat.pow_succ] at h
      have h1 := at_steps_le (D := D) (k := k / 2) odd
      have h2 := at_steps_le (D := D) (k := k / 2 - 1) even
      generalize 2 ^ D = P at h h1 h2
      unfold_steps
      repeat' split
      all_goals digits h1 h2

theorem Seen.add_steps_le {p : α × Bool} : ∀ {D d k : Nat} (s : Seen α), k + 1 < 2 ^ D → add.steps p d k s ≤ D + 1
  | _, 0, _, _, _ => by unfold_steps; omega
  | 0, _ + 1, _, _, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | D + 1, d + 1, k, s, h => by
      rw [Nat.pow_succ] at h
      have h1 := fun s => add_steps_le (p := p) (D := D) (d := d) (k := k / 2) s
      have h2 := fun s => add_steps_le (p := p) (D := D) (d := d) (k := k / 2 - 1) s
      generalize 2 ^ D = P at h h1 h2
      cases s with
      | none =>
          have h1 := h1 .none
          have h2 := h2 .none
          unfold_steps
          repeat' split
          all_goals digits h1 h2
      | node here odd even =>
          have h1 := h1 odd
          have h2 := h2 even
          unfold_steps
          repeat' split
          all_goals digits h1 h2

section
variable {key : α → Nat} {S : List α} {tree : α → Nat} {B : Nat}

/-- From `s`, which answers `l₀`, to `s'` new answers were added, to questions of `S` below `r`, and the steps are at
    most `b`, and `B` for each new answer. -/
def Within (key : α → Nat) (S : List α) (tree : α → Nat) (B r steps b : Nat) (l₀ : List α) (s' : Seen α) : Prop :=
  ∃ l : List α, (∀ g ∈ l, tree g < r) ∧ s'.Fine key S (l ++ l₀) ∧ steps ≤ b + B * l.length

theorem Within.none {r steps b : Nat} {s : Seen α} {l₀ : List α} (hs : s.Fine key S l₀) (h : steps ≤ b) :
    Within key S tree B r steps b l₀ s :=
  ⟨[], nofun, hs, h⟩

/-- One search after another. -/
theorem Within.trans {r n₁ n b₁ b : Nat} {l₀ : List α} {s₁ s₂ : Seen α} {n₂ b₂ : Nat}
    (h : ∀ k, n₁ ≤ b₁ + k → ∀ k', n₂ ≤ b₂ + k' → n ≤ b + (k' + k)) :
    Within key S tree B r n₁ b₁ l₀ s₁ → (∀ l, s₁.Fine key S l → Within key S tree B r n₂ b₂ l s₂) →
    Within key S tree B r n b l₀ s₂
  | ⟨l₁, h₁, f₁, c₁⟩, h' => by
      have ⟨l₂, h₂, f₂, c₂⟩ := h' _ f₁
      refine ⟨l₂ ++ l₁, fun g hg => (List.mem_append.mp hg).elim (h₂ g) (h₁ g), List.append_assoc .. ▸ f₂, ?_⟩
      rw [List.length_append, Nat.mul_add]
      exact h _ c₁ _ c₂

theorem Within.weaken {r r' n n' b b' : Nat} {l₀ : List α} {s' : Seen α} (hr : r ≤ r') (h : ∀ k, n ≤ b + k → n' ≤ b' + k) :
    Within key S tree B r n b l₀ s' → Within key S tree B r' n' b' l₀ s'
  | ⟨l, h₁, f, c⟩ => ⟨l, fun g hg => Nat.lt_of_lt_of_le (h₁ g hg) hr, f, h _ c⟩

variable {A : Nat} {f : α → Seen α → Bool × Seen α} {f_steps : α → Seen α → Nat}

theorem allOf_within {r : Nat} : ∀ {gs : List α} {s : Seen α} {l : List α},
    (∀ g ∈ gs, ∀ (s : Seen α) l, s.Fine key S l → Within key S tree B r (f_steps g s + 2) (A * tree g) l (f g s).2) →
    s.Fine key S l →
    Within key S tree B r (allOf.steps f f_steps gs s) (A * total tree gs + 1) l (allOf f gs s).2
  | [], s, _, _, hs => .none hs (by unfold_steps; omega)
  | g :: gs, s, _, hf, hs => by
      have hg := hf g (List.mem_cons_self ..) s _ hs
      unfold allOf total
      unfold_steps
      rw [Nat.mul_add]
      split <;> rename_i s' he <;> rw [he] at hg
      · exact .trans (by omega) hg fun l hl =>
          allOf_within (r := r) (gs := gs) (fun g hg => hf g (List.mem_cons_of_mem _ hg)) hl
      · exact hg.weaken (Nat.le_refl _) (by omega)

theorem anyOf_within {r Q : Nat} : ∀ {ws : List (List α)} {s : Seen α} {l : List α},
    (∀ gs ∈ ws, A * total tree gs + 2 ≤ Q) →
    (∀ gs ∈ ws, ∀ g ∈ gs, ∀ (s : Seen α) l, s.Fine key S l →
      Within key S tree B r (f_steps g s + 2) (A * tree g) l (f g s).2) → s.Fine key S l →
    Within key S tree B r (anyOf.steps f f_steps ws s) (ws.length * Q + 1) l (anyOf f ws s).2
  | [], s, _, _, _, hs => .none hs (by unfold_steps; omega)
  | gs :: ws, s, _, hQ, hf, hs => by
      have hg := allOf_within (r := r) (hf gs (List.mem_cons_self ..)) hs
      have hq := hQ gs (List.mem_cons_self ..)
      unfold anyOf
      unfold_steps
      rw [List.length_cons, Nat.succ_mul]
      split <;> rename_i s' he <;> rw [he] at hg
      · exact hg.weaken (Nat.le_refl _) (by omega)
      · exact .trans (by omega) hg fun l hl =>
          anyOf_within (r := r) (ws := ws) (fun gs hg => hQ gs (List.mem_cons_of_mem _ hg))
            (fun gs hg => hf gs (List.mem_cons_of_mem _ hg)) hl
end

/-- Asking the questions of one way, if each takes at most `F` steps. -/
theorem allOf_steps_le {f : α → Seen α → Bool × Seen α} {f_steps : α → Seen α → Nat} {F : Nat}
    (hf : ∀ g s, f_steps g s ≤ F) (gs : List α) (s : Seen α) : allOf.steps f f_steps gs s ≤ gs.length * (F + 2) + 1 := by
  induction gs generalizing s with
  | nil => unfold_steps; omega
  | cons g gs ih =>
      have h1 := hf g s
      have h2 := ih (f g s).2
      unfold_steps
      rw [List.length_cons, Nat.succ_mul]
      split
      · rename_i he; rw [he] at h2; dsimp only at h2 ⊢; omega
      · omega

/-- Trying the ways one after another, if none has more than `N` questions. -/
theorem anyOf_steps_le {f : α → Seen α → Bool × Seen α} {f_steps : α → Seen α → Nat} {F N : Nat}
    (hf : ∀ g s, f_steps g s ≤ F) (ws : List (List α)) (hN : ∀ gs ∈ ws, gs.length ≤ N) (s : Seen α) :
    anyOf.steps f f_steps ws s ≤ ws.length * (N * (F + 2) + 3) + 1 := by
  induction ws generalizing s with
  | nil => unfold_steps; omega
  | cons gs ws ih =>
      have h1 := allOf_steps_le (f := f) hf gs s
      have h3 := Nat.mul_le_mul_right (F + 2) (hN gs (List.mem_cons_self ..))
      have h2 := ih (fun gs h => hN gs (List.mem_cons_of_mem _ h)) (allOf f gs s).2
      unfold_steps
      rw [List.length_cons, Nat.succ_mul]
      split
      · omega
      · rename_i he; rw [he] at h2; dsimp only at h2 ⊢; omega

variable {ways : α → List (List α)} {ways_steps key key_steps : α → Nat} {eq : α → α → Bool} {eq_steps : α → α → Nat}
  {S : List α} {tree : α → Nat} {W E K D T : Nat}

private theorem search_within (hS : Space ways ways_steps key key_steps eq_steps S tree W E K D T) (heq : ∀ g ∈ S, eq g g = true)
    {A B : Nat} (hA : A = W + S.length * (E + 1) + 2 * D + 8) (hB : B = K * (A * T)) :
    ∀ {fuel : Nat} {g : α} {s : Seen α} {l : List α}, g ∈ S → s.Fine key S l →
      Within key S tree B (tree g + 1) (search.steps ways ways_steps key key_steps eq eq_steps fuel g s + 2) (A * tree g) l
        (search ways key eq fuel g s).2
  | 0, g, s, _, hg, hs => by
      have h := Nat.mul_le_mul_left A (hS.pos g hg)
      exact .none hs (by unfold_steps; omega)
  | fuel + 1, g, s, l₀, hg, hs => by
      have h1 := Nat.mul_le_mul_left A (hS.pos g hg)
      have hw := hS.ways_le g hg
      have hk := hS.few g hg
      have hc := hS.closed g hg
      have hsum : ∀ gs ∈ ways g, A * total tree gs + A ≤ A * tree g := fun gs h => by
        have := Nat.mul_le_mul_left A (hS.falls g hg gs h)
        rwa [Nat.mul_succ] at this
      have ih : ∀ gs ∈ ways g, ∀ h ∈ gs, ∀ (s : Seen α) l, s.Fine key S l →
          Within key S tree B (tree g) (search.steps ways ways_steps key key_steps eq eq_steps fuel h s + 2) (A * tree h) l
            (search ways key eq fuel h s).2 := fun gs hw h hh s _ hs =>
        (search_within hS heq hA hB (hc gs hw h hh) hs).weaken
          (Nat.lt_of_le_of_lt (le_total hh) (hS.falls g hg gs hw)) fun _ h => h
      unfold search
      unfold_steps
      split
      · rename_i he
        exact .none hs (by omega)
      · rename_i gs he
        rw [he] at ih hsum
        have hq := hsum gs (List.mem_cons_self ..)
        exact (allOf_within (f_steps := fun a s => search.steps ways ways_steps key key_steps eq eq_steps fuel a s) (ih gs (List.mem_cons_self ..)) hs).weaken (Nat.le_succ _) (by omega)
      · rename_i ws _ _
        have hf := answer_steps_le (eq := eq) (hS.eq_le g hg) (hs.asked (key g))
        have hl := Nat.mul_le_mul_right (E + 1) (Nat.le_trans (hs.few (key g)) (length_le_of_subset hs.once hs.sub))
        have ha := Seen.at_steps_le s (hS.digits g hg)
        dsimp only
        split
        · exact .none hs (by omega)
        · rename_i hn
          have ⟨l, hr, hf', hs'⟩ := anyOf_within (Q := A * T)
            (f_steps := fun a s => search.steps ways ways_steps key key_steps eq eq_steps fuel a s) (fun gs h => by
            have := hsum gs h; have := Nat.mul_le_mul_left A (hS.tree_le g hg); omega) ih hs
          have hb := Nat.mul_le_mul_right (A * T) hk
          have hd := Seen.add_steps_le (p := (g, (anyOf (search ways key eq fuel) (ways g) s).1)) (d := key g + 1)
            (anyOf (search ways key eq fuel) (ways g) s).2 (hS.digits g hg)
          have hnot : g ∉ l ++ l₀ := fun h => by
            exact match List.mem_append.mp h with
              | .inl h => Nat.lt_irrefl _ (hr g h)
              | .inr h => answer_none (heq g hg) hn (hs.found g h)
          refine ⟨g :: l, fun h hh => ?_, hf'.add hg hnot, ?_⟩
          · exact match List.mem_cons.mp hh with
              | .inl e => e ▸ Nat.lt_succ_self _
              | .inr hh => Nat.lt_succ_of_lt (hr h hh)
          · rw [List.length_cons, Nat.mul_succ]
            omega

/-- **A search takes at most `(W + N * (E + 1) + 2 * D + 8) * T * (1 + K * N)` steps,** where `N` is the number of
    questions that can come up. It does not matter what the answer is, or how large the fuel. -/
theorem search_steps_le (hS : Space ways ways_steps key key_steps eq_steps S tree W E K D T) (heq : ∀ g ∈ S, eq g g = true)
    (fuel : Nat) {g : α} (hg : g ∈ S) :
    search.steps ways ways_steps key key_steps eq eq_steps fuel g .none ≤
      (W + S.length * (E + 1) + 2 * D + 8) * T * (1 + K * S.length) := by
  have ⟨l, _, hf, h⟩ := search_within hS heq rfl rfl (fuel := fuel) hg Seen.none_fine
  rw [List.append_nil] at hf
  have hl := length_le_of_subset hf.once hf.sub
  generalize W + S.length * (E + 1) + 2 * D + 8 = A at h ⊢
  have h1 := Nat.mul_le_mul_left A (hS.tree_le g hg)
  have h2 := Nat.mul_le_mul_left (K * (A * T)) hl
  have h3 : A * T * (1 + K * S.length) = A * T + K * (A * T) * S.length := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (A * T) K]
  omega

end Feijoa.Frontend.Surface
