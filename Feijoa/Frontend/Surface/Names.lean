import Feijoa.Frontend.Surface.Tactic

/-!
# A definition that only names a type is seen through (`Feijoa.Frontend.Surface.Names`)

Writing `T` for a type that it is defined as must not make the elaborator refuse a program (#670). Three
places used to: `linarith` did not find the relation that a goal names, `rewrite` did not find its term in
such a goal, and unification lost the arguments of a structure that the expected type names. These theorems
say that all three now see through the name, however many names there are on the way.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Frontend

/-- `t` after `k` steps, if there are that many. -/
def stepped {α : Type} (step : α → Option α) : Nat → α → Option α
  | 0, t => some t
  | k + 1, t => (step t).bind (stepped step k)

/-- `firstUnfolded` finds `r` exactly if some term within `n` steps shows it and none before it shows
    anything. `linarith` reads its goal and its hypotheses this way, and `rewrite` its goal. -/
theorem firstUnfolded_eq_ok_some_iff {α β ε : Type} {step : α → Option α} {p : α → Except ε (Option β)} {r : β} :
    ∀ {n : Nat} {t : α}, firstUnfolded step p n t = .ok (some r) ↔
      ∃ k u, k ≤ n ∧ stepped step k t = some u ∧ p u = .ok (some r) ∧
        ∀ j v, j < k → stepped step j t = some v → p v = .ok none
  | 0, t => by
      constructor
      · intro h
        exact ⟨0, t, Nat.le_refl 0, rfl, h, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
      · rintro ⟨k, u, hk, hs, hp, -⟩
        obtain rfl := Nat.le_zero.mp hk
        cases hs
        exact hp
  | n + 1, t => by
      constructor
      · intro h
        unfold firstUnfolded at h
        split at h
        · next h0 =>
          split at h
          · next t' ht =>
            obtain ⟨k, u, hk, hs, hp, hb⟩ := firstUnfolded_eq_ok_some_iff.mp h
            refine ⟨k + 1, u, Nat.succ_le_succ hk, by simp only [stepped, ht, Option.bind_some, hs], hp, ?_⟩
            intro j v hj hv
            cases j with
            | zero => cases hv; exact h0
            | succ j =>
                simp only [stepped, ht, Option.bind_some] at hv
                exact hb j v (Nat.lt_of_succ_lt_succ hj) hv
          · cases h
        · exact ⟨0, t, Nat.zero_le _, rfl, h, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
      · rintro ⟨k, u, hk, hs, hp, hb⟩
        unfold firstUnfolded
        cases k with
        | zero => cases hs; simp only [hp]
        | succ k =>
            simp only [hb 0 t (Nat.zero_lt_succ k) rfl]
            cases ht : step t with
            | none => simp only [stepped, ht, Option.bind_none] at hs; cases hs
            | some t' =>
                simp only [stepped, ht, Option.bind_some] at hs
                refine firstUnfolded_eq_ok_some_iff.mpr ⟨k, u, Nat.le_of_succ_le_succ hk, hs, hp, ?_⟩
                intro j v hj hv
                exact hb (j + 1) v (Nat.succ_lt_succ hj) (by simp only [stepped, ht, Option.bind_some, hv])

/-- The definition that the application `t` applies. -/
def headDef? (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName) (t : ETm) : Option GlobalInfo :=
  (transparentHead? globals curMod impMods (eAppSpine t []).1).map (·.1)

/-- If `a` unfolds to an application `u` of the definition that `b` applies, through definitions declared
    after that one, then unification compares the arguments of `u` with those of `b`. -/
theorem alignHeads_left {annotate : Bool} {globals : List GlobalInfo} {curMod : ModName} {impMods : List ModName} {b u : ETm}
    {g : GlobalInfo} (hb : headDef? globals curMod impMods b = some g) (hu : headDef? globals curMod impMods u = some g) :
    ∀ {k n : Nat} {a : ETm}, k < n → stepped (unfoldHead? annotate globals curMod impMods) k a = some u →
      (∀ j v, j < k → stepped (unfoldHead? annotate globals curMod impMods) j a = some v →
        ∃ g', headDef? globals curMod impMods v = some g' ∧ declaredAfter g' g globals = true ∧
          (modNameEq g'.mod g.mod && nameEq g'.name g.name) = false) →
      alignHeads annotate globals curMod impMods n a b = some (u, b)
  | _, 0, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | 0, n + 1, a, _, hs, _ => by
      cases hs
      unfold headDef? at hb hu
      obtain ⟨⟨g1, l1⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp hu
      obtain ⟨⟨g2, l2⟩, h2, he⟩ := Option.map_eq_some_iff.mp hb
      cases he
      have hm : modNameEq g1.mod g1.mod = true := modNameEq_true_iff.mpr rfl
      have hn : nameEq g1.name g1.name = true := nameEq_true_iff.mpr rfl
      simp only [alignHeads, h1, h2, hm, hn, Bool.and_self, ite_true]
  | k + 1, n + 1, a, hk, hs, hj => by
      obtain ⟨g', hg', hd, hne⟩ := hj 0 a (Nat.zero_lt_succ k) rfl
      unfold headDef? at hb hg'
      obtain ⟨⟨g1, l1⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp hg'
      obtain ⟨⟨g2, l2⟩, h2, he⟩ := Option.map_eq_some_iff.mp hb
      cases he
      cases ha : unfoldHead? annotate globals curMod impMods a with
      | none => simp only [stepped, ha, Option.bind_none] at hs; cases hs
      | some a' =>
          simp only [stepped, ha, Option.bind_some] at hs
          simp only [alignHeads, h1, h2, hne, hd, ha, Bool.false_eq_true, ite_false, ite_true, Option.bind_some]
          exact alignHeads_left hb hu (Nat.lt_of_succ_lt_succ hk) hs fun j v hjk hv =>
            hj (j + 1) v (Nat.succ_lt_succ hjk) (by simp only [stepped, ha, Option.bind_some, hv])

end Feijoa.Frontend.Surface
