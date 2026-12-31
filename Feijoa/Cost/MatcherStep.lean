import Feijoa.Cost.MatcherSizes
import Feijoa.Cost.Unfolding
import Feijoa.Frontend.Surface.Validate.Check

/-!
# How long the matcher takes to find its one way (`Feijoa.Cost.MatcherStep`)

`Feijoa/Cost/Matcher.lean` bounds the number of the matcher's questions. This file is about what one question costs:
finding the mark of a `let` (`letsAround`, `keeps`), and the end of a chain of projections that the text is about
(`projNames`, `writes`). The bounds for the other functions that a question needs are still to come (#685).
-/

namespace Feijoa.Frontend.Surface.Numbered

count_steps letsAround keeps projNames writes

theorem letsAround_steps_le : ∀ s : List Entry, letsAround.steps s ≤ 4 * letsAround s + s.length + 1
  | [] => by unfold_steps; omega
  | k :: s => by
      have := letsAround_steps_le s
      cases k <;> unfold_steps <;> simp only [letsAround, List.length_cons] <;>
        first | omega | (rename SurfaceExpr => e; have := e.size_steps_le; omega)

theorem keeps_steps_le (l : Name) (t : ETm) : keeps.steps l t ≤ t.size + l.length + 1 := by
  fun_induction keeps l t with
  | case1 t ih | case2 t ih | case3 t _ ih => unfold_steps; simp only [ETm.size]; omega
  | case4 _ _ _ _ m => have := nameEq_steps_le m l; have := ETm.size_pos; unfold_steps; simp only [ETm.size]; omega
  | case5 t h1 h2 h3 h4 =>
      rw [keeps.steps.eq_def]
      split <;> first
        | omega | exact (h1 _ rfl).elim | exact (h2 _ rfl).elim | exact (h3 _ _ rfl).elim
        | exact (h4 _ _ _ _ _ _ _ _ rfl).elim

/-- `projNames` takes one projection off at each turn, and what is left is smaller. -/
theorem projNames_steps_le {step : ETm → Option (ModName × Name × ETm)} {step_steps : ETm → Nat} {W : Nat} (P : ETm → Prop)
    (hW : ∀ t, P t → step_steps t ≤ W) (hs : ∀ t m p s, P t → step t = some (m, p, s) → P s ∧ s.size < t.size) :
    ∀ fuel t acc, P t → projNames.steps step step_steps fuel t acc ≤ (W + 1) * t.size + 1
  | 0, t, acc, _ => by unfold_steps; omega
  | fuel + 1, t, acc, ht => by
      have h1 := hW t ht
      have h2 := Nat.mul_le_mul_left (W + 1) t.size_pos
      unfold_steps
      cases h : step t with
      | none => dsimp only; omega
      | some r =>
          obtain ⟨m, p, s⟩ := r
          have ⟨h3, h4⟩ := hs t m p s ht h
          have h5 := projNames_steps_le P hW hs fuel s ((m, p) :: acc) h3
          have h6 := Nat.mul_le_mul_left (W + 1) h4
          rw [Nat.mul_succ] at h6
          dsimp only
          omega

/-- `writes` asks about one smaller text at each turn. -/
theorem writes_steps_le {step : Ctx → SurfaceExpr → Writes} {step_steps : Ctx → SurfaceExpr → Nat}
    {around : Around → Nat → Option Nat} {around_steps : Around → Nat → Nat} {W A : Nat} (P : Ctx → SurfaceExpr → Prop)
    (hW : ∀ c e, P c e → step_steps c e ≤ W) (hA : ∀ a n, around_steps a n ≤ A)
    (hs : ∀ c e c' e' a, P c e → step c e = .ask c' e' a → P c' e') :
    ∀ fuel c e, P c e → writes.steps step step_steps around around_steps fuel c e ≤ (W + A + 1) * fuel + 1
  | 0, c, e, _ => by unfold_steps; omega
  | fuel + 1, c, e, h => by
      have h1 := hW c e h
      unfold_steps
      rw [Nat.mul_succ]
      cases h2 : step c e with
      | done n? => dsimp only; omega
      | ask c' e' a =>
          have h3 := writes_steps_le (around := around) P hW hA hs fuel c' e' (hs c e c' e' a h h2)
          dsimp only
          cases writes step around fuel c' e' with
          | none => dsimp only; omega
          | some n => have := hA a n; dsimp only; omega

end Feijoa.Frontend.Surface.Numbered
