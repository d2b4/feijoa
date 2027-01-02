import Feijoa.Frontend.Surface.ElabIR.Types

/-!
# The least universe that a type fits (`Feijoa.Frontend.Surface.Levels`)

A type such as `Nat -> A -> Nat`, given where a type of any universe `?l` may stand, leads to the equation
`?l = max ?l (max u ?l)`, since `Nat` is in every universe. The elaborator solves it by `ELvl.withoutMeta`,
here by `u`. It used to find a solution only if `?l` was the first or the last part of the maximum, and the kernel
then refused the program. These theorems say that the solution is right and the least one, wherever `?l` stands.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Frontend

/-- The number that `l` stands for, where `ρ` says it for the parameters and `μ` for the metavariables. -/
def ELvl.value (ρ : Name → Nat) (μ : Nat → Nat) : ELvl → Nat
  | .zero => 0
  | .succ l => l.value ρ μ + 1
  | .lmax a b => max (a.value ρ μ) (b.value ρ μ)
  | .lparam x => ρ x
  | .lmeta id => μ id

theorem ELvl.value_join (ρ : Name → Nat) (μ : Nat → Nat) (a b : ELvl) :
    (a.join b).value ρ μ = max (a.value ρ μ) (b.value ρ μ) := by
  unfold join; split <;> simp [value]

/-- Leaving `id` out changes the value at most by the value of `id`. -/
theorem ELvl.value_withoutMeta (ρ : Name → Nat) (μ : Nat → Nat) (id : Nat) : ∀ l : ELvl,
    max (μ id) ((l.withoutMeta id).value ρ μ) = max (μ id) (l.value ρ μ)
  | .zero | .succ _ | .lparam _ => rfl
  | .lmeta id' => by
      unfold withoutMeta
      split
      · next h => obtain rfl := Nat.eq_of_beq_eq_true h; simp only [value]; omega
      · rfl
  | .lmax a b => by
      have ha := value_withoutMeta ρ μ id a
      have hb := value_withoutMeta ρ μ id b
      simp only [withoutMeta, value_join, value]; omega

theorem ELvl.value_withoutMeta_le (ρ : Name → Nat) (μ : Nat → Nat) (id : Nat) : ∀ l : ELvl,
    (l.withoutMeta id).value ρ μ ≤ l.value ρ μ
  | .zero | .succ _ | .lparam _ => Nat.le_refl _
  | .lmeta id' => by
      unfold withoutMeta
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
  | .lmax a b => by
      have ha := value_withoutMeta_le ρ μ id a
      have hb := value_withoutMeta_le ρ μ id b
      simp only [withoutMeta, value_join, value]; omega

/-- The value of `id` does not matter where `id` does not occur. -/
theorem ELvl.value_congr {ρ : Name → Nat} {μ ν : Nat → Nat} {id : Nat} (h : ∀ j, j ≠ id → μ j = ν j) :
    ∀ {l : ELvl}, l.occursMeta id = false → l.value ρ μ = l.value ρ ν
  | .zero, _ | .lparam _, _ => rfl
  | .succ l, hl => by simp only [value, value_congr (l := l) h hl]
  | .lmax a b, hl => by
      simp only [occursMeta, Bool.or_eq_false_iff] at hl
      simp only [value, value_congr h hl.1, value_congr h hl.2]
  | .lmeta j, hl => h j (Nat.ne_of_beq_eq_false hl)

/-- **`withoutMeta` solves `id = l`, and with the least level.** If `id` is gone from `l.withoutMeta id`, then giving
    `id` that value makes `id` and `l` equal, and no solution is smaller. -/
theorem ELvl.withoutMeta_least {ρ : Name → Nat} {μ : Nat → Nat} {id : Nat} {l : ELvl}
    (h : (l.withoutMeta id).occursMeta id = false) :
    let least := (l.withoutMeta id).value ρ μ
    l.value ρ (fun j => if j = id then least else μ j) = least ∧
      (∀ ν, (∀ j, j ≠ id → ν j = μ j) → ν id = l.value ρ ν → least ≤ ν id) := by
  intro least
  constructor
  · have h1 := value_withoutMeta ρ (fun j => if j = id then least else μ j) id l
    have h2 := value_withoutMeta_le ρ (fun j => if j = id then least else μ j) id l
    rw [value_congr (ν := μ) (fun j hj => ite_eq_right hj) h] at h1 h2
    simp only [ite_eq_left] at h1
    omega
  · intro ν hν hs
    have h1 := value_withoutMeta ρ ν id l
    rw [value_congr hν h] at h1
    omega

end Feijoa.Frontend.Surface
