import Feijoa.Extract.Counting.TermDefs
import Feijoa.Extract.CoreIR.Sound

/-!
# The functions of `lib/` that a generated function calls compute what they should (ADR-33)

`StepLib.eval_def`: the definition that the kernel compares with the one in `lib/` computes `StepLib.eval`.
-/

namespace Feijoa.Extract

theorem natRecS_unique {α : Type} {s : Nat → α → α} (f : Nat → α) (h : ∀ k, s k (f k) = f (k + 1)) :
    ∀ n, natRecS (f 0) s n = f n
  | 0 => rfl
  | n + 1 => by rw [natRecS, natRecS_unique f h n]; exact h n

theorem natRecS_add (m : Nat) : ∀ n : Nat, natRecS m (fun _ ih => Nat.succ ih) n = n + m
  | 0 => (Nat.zero_add m).symm
  | n + 1 => by rw [natRecS, natRecS_add m n, Nat.succ_add]

theorem natRecS_sub : ∀ n m : Nat,
    natRecS (fun _ => 0) (fun k ih m => natRecS (Nat.succ k) (fun j _ => ih j) m) n m = n - m
  | 0, m => (Nat.zero_sub m).symm
  | _ + 1, 0 => rfl
  | n + 1, m + 1 => (natRecS_sub n m).trans (Nat.succ_sub_succ n m).symm

theorem natRecS_mul (m : Nat) : ∀ n : Nat, natRecS 0 (fun _ ih => Nat.add m ih) n = n * m
  | 0 => (Nat.zero_mul m).symm
  | n + 1 => by rw [natRecS, natRecS_mul m n, Nat.succ_mul]; exact Nat.add_comm _ _

theorem natRecS_pow (a : Nat) : ∀ n : Nat, natRecS 1 (fun _ ih => Nat.mul a ih) n = a ^ n
  | 0 => (Nat.pow_zero a).symm
  | n + 1 => by rw [natRecS, natRecS_pow a n, Nat.pow_succ]; exact Nat.mul_comm _ _

/-- Rocq's `divmod`: `q` counts the quotient, and `u` counts down from `y` to the next multiple of `y + 1`. -/
theorem divMod_eq : ∀ (x y q u : Nat), u ≤ y → StepLib.divMod.eval x y q u =
    (q + (x + (y - u)) / (y + 1), y - (x + (y - u)) % (y + 1))
  | 0, y, q, u, h => by
      show (q, u) = _
      rw [Nat.zero_add, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_zero, Nat.sub_sub_self h]
  | x + 1, y, q, 0, _ => by
      refine (divMod_eq x y (q + 1) y (Nat.le_refl y)).trans ?_
      rw [Nat.sub_self, Nat.sub_zero, Nat.add_zero, show x + 1 + y = x + (y + 1) by omega,
        Nat.add_div_right x (Nat.succ_pos y), Nat.add_mod_right]
      simp only [Nat.succ_eq_add_one, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
  | x + 1, y, q, u + 1, h => by
      refine (divMod_eq x y q u (by omega)).trans ?_
      rw [show x + 1 + (y - (u + 1)) = x + (y - u) by omega]

theorem StepLib.eval_div (x y : Nat) :
    natRecS 0 (fun k _ => (StepLib.divMod.eval x k 0 k).1) y = x / y := by
  cases y with
  | zero => exact (Nat.div_zero x).symm
  | succ y =>
      show (StepLib.divMod.eval x y 0 y).1 = _
      rw [divMod_eq x y 0 y (Nat.le_refl y), Nat.sub_self, Nat.add_zero, Nat.zero_add]

theorem StepLib.eval_mod (x y : Nat) :
    natRecS x (fun k _ => Nat.sub k (StepLib.divMod.eval x k 0 k).2) y = x % y := by
  cases y with
  | zero => exact (Nat.mod_zero x).symm
  | succ y =>
      show y - (StepLib.divMod.eval x y 0 y).2 = _
      rw [divMod_eq x y 0 y (Nat.le_refl y), Nat.sub_self, Nat.add_zero]
      exact Nat.sub_sub_self (Nat.le_of_lt_succ (Nat.mod_lt x (Nat.succ_pos y)))

theorem powSteps_eq : ∀ f n : Nat,
    natRecS (fun _ => 0) (fun _ ih m => natRecS 0 (fun k _ =>
      Nat.add (ih (Nat.div (Nat.succ k) 2)) (Nat.succ (Nat.mod (Nat.succ k) 2))) m) f n = powSteps f n
  | 0, _ => rfl
  | f + 1, 0 => rfl
  | f + 1, n + 1 => by
      refine (congrArg (Nat.add · _) (powSteps_eq f _)).trans ?_
      rfl

theorem StepLib.eval_def : ∀ {A : IRTy} (l : StepLib A), l.def.eval () = l.eval
  | _, .op .add => funext fun n => funext fun m => natRecS_add m n
  | _, .op .sub => funext fun n => funext fun m => natRecS_sub n m
  | _, .op .mul => funext fun n => funext fun m => natRecS_mul m n
  | _, .op .pow => funext fun a => funext fun n => (natRecS_pow a n).trans (natPowHost_eq a n).symm
  | _, .op .div => funext fun x => funext fun y => eval_div x y
  | _, .op .mod => funext fun x => funext fun y => eval_mod x y
  | _, .divMod => funext fun x => natRecS_unique StepLib.divMod.eval (fun k => by
      funext y q u; cases u <;> rfl) x
  | _, .powRun => funext fun a => funext fun n => congrArg (·, natPowHost a n) (powSteps_eq (n + 1) n)
  | _, .tick _ => rfl
  | _, .bnd _ _ => rfl
  | _, .resume _ => by funext o v; rcases o with w | _ | f <;> rfl
  | _, .stopTwice A => funext fun z => funext fun s => funext fun n =>
      natRecS_unique (stopTwiceS z s) (fun k => by
        show _ = stopTwiceS z s (k + 1)
        rw [stopTwiceS]
        simp only [FjExpr.eval, FjExpr.tickOf, FjExpr.bndOf, FjExpr.app2, StepLib.eval, EnvIR.get]
        generalize s k = r
        obtain ⟨c, v | w | f⟩ := r <;> rfl) n
  | _, .stopFold A => funext fun z => funext fun s => funext fun n =>
      natRecS_unique (stopFoldS z s) (fun k => by
        funext room
        simp only [FjExpr.eval, FjExpr.tickOf, FjExpr.bndOf, FjExpr.app2, StepLib.eval, EnvIR.get]
        cases room <;> rw [stopFoldS]
        all_goals
          generalize s k = r
          obtain ⟨c, v | w | f⟩ := r <;> rfl) n

end Feijoa.Extract
