import Feijoa.Cost.TermOps

/-!
# How many steps comparing universe levels takes (`Feijoa.Cost.Levels`)

The kernel decides whether two levels are equal for every value of their parameters. Its normal form
is a list with one entry for each parameter, and it adds one to every entry for each successor around it, so the
bound is quadratic in the sizes of the two levels.
-/

namespace Feijoa.Syntax.Lvl

count_steps nf floorVars leDec eqDec ltDec listEqDec

theorem nf_length_le : ∀ l : Lvl, l.nf.2.length ≤ l.size
  | .zero => Nat.zero_le _
  | .lvar _ => Nat.le_refl _
  | .succ l => by have := nf_length_le l; simp only [nf, size, List.length_map]; omega
  | .lmax a b => by
      have := nf_length_le a; have := nf_length_le b
      simp only [nf, size, List.length_append]; omega

theorem nf_steps_le : ∀ l : Lvl, nf.steps l ≤ 3 * (l.size * l.size)
  | .zero | .lvar _ => by unfold_steps; simp only [size]; omega
  | .succ l => by
      have h1 := nf_steps_le l
      have h2 := nf_length_le l
      have h3 := Cost.map_steps_le (f := fun ik : Nat × Nat => (ik.1, ik.2 + 1)) (f_steps := fun _ => 0) (B := 0) l.nf.2
        fun _ _ => Nat.le_refl _
      unfold_steps; simp only [size, Nat.mul_add, Nat.add_mul]; omega
  | .lmax a b => by
      have h1 := nf_steps_le a
      have h2 := nf_steps_le b
      have h3 := nf_length_le a
      have h4 := Cost.append_steps a.nf.2 b.nf.2
      unfold_steps; simp only [size, Nat.mul_add, Nat.add_mul]; omega

theorem floorVars_steps : ∀ vs : List (Nat × Nat), floorVars.steps vs = vs.length + 1
  | [] => rfl
  | _ :: vs => by have := floorVars_steps vs; unfold_steps; rw [List.length_cons]; omega

/-- Whether one level is at most another. -/
theorem leDec_steps_le (a b : Lvl) : leDec.steps a b ≤ 5 * ((a.size + b.size) * (a.size + b.size)) := by
  have h1 := nf_steps_le a
  have h2 := nf_steps_le b
  have h3 := nf_length_le a
  have h4 := nf_length_le b
  have h5 := floorVars_steps b.nf.2
  have h6 := Cost.all_steps_le (p := fun ik : Nat × Nat => b.nf.2.any fun jm => ik.1.beq jm.1 && ik.2.ble jm.2)
    (p_steps := fun ik => List.any.steps b.nf.2 (fun jm => ik.1.beq jm.1 && ik.2.ble jm.2) fun _ => 0)
    (B := b.size + 1) a.nf.2 fun ik _ =>
      Nat.le_trans (Cost.any_steps_le (B := 0) b.nf.2 fun _ _ => Nat.le_refl _) (by omega)
  have h7 := Nat.mul_le_mul_right (b.size + 1 + 1) h3
  have h8 := Nat.mul_le_mul_left a.size b.size_pos
  have h9 := Nat.mul_le_mul_right b.size a.size_pos
  have h10 := a.size_pos
  unfold_steps
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm b.size a.size] at *
  try dsimp only at *
  cases Nat.ble a.nf.1 (max b.nf.1 (floorVars b.nf.2)) <;> dsimp only [cond] <;> omega

/-- Whether two levels are equal for every value of their parameters. -/
theorem eqDec_steps_le (a b : Lvl) : eqDec.steps a b ≤ 11 * ((a.size + b.size) * (a.size + b.size)) := by
  have h1 := leDec_steps_le a b
  have h2 := leDec_steps_le b a
  have h3 := Nat.mul_le_mul (Nat.add_le_add a.size_pos b.size_pos) (Nat.add_le_add a.size_pos b.size_pos)
  rw [Nat.add_comm b.size a.size] at h2
  unfold_steps
  cases leDec a b <;> dsimp only [cond] <;> omega

/-- The same for two lists of levels, up to the end of the shorter. -/
theorem listEqDec_steps_le : ∀ as bs : List Lvl,
    listEqDec.steps as bs ≤ 11 * ((sizeList as + sizeList bs) * (sizeList as + sizeList bs)) + 1
  | [], [] | [], _ :: _ | _ :: _, [] => by unfold_steps; omega
  | a :: as, b :: bs => by
      have h1 := eqDec_steps_le a b
      have h2 := listEqDec_steps_le as bs
      unfold_steps
      simp only [sizeList]
      have h3 : (a.size + b.size + 1 + (sizeList as + sizeList bs)) * (a.size + b.size + 1 + (sizeList as + sizeList bs))
          ≤ (a.size + 1 + sizeList as + (b.size + 1 + sizeList bs)) * (a.size + 1 + sizeList as + (b.size + 1 + sizeList bs)) :=
        Nat.mul_le_mul (by omega) (by omega)
      generalize a.size + b.size = x at *
      generalize sizeList as + sizeList bs = y at *
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at h3 ⊢
      cases eqDec a b <;> dsimp only [cond] <;> omega

end Feijoa.Syntax.Lvl
