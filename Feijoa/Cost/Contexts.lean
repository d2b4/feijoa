import Feijoa.Cost.FailedTerms
import Feijoa.Cost.TermOps
import Feijoa.Cost.Steps

/-!
# How many steps the kernel's contexts and applications take (`Feijoa.Cost.Contexts`)
-/

namespace Feijoa.Kernel
open Feijoa.Syntax

count_steps tyDepth

/-- The kernel measures the depth of a term before it checks it. -/
theorem tyDepth_steps_le {d n : Nat} (A : Ty d n) : tyDepth.steps A + 1 ≤ 2 * A.size := by
  induction A using Ty.rec (motive_2 := fun {d n} t => tmDepth.steps t ≤ 2 * t.size)
  all_goals unfold_steps; simp only [Ty.size, Tm.size]; omega

theorem tmDepth_steps_le {d n : Nat} (t : Tm d n) : tmDepth.steps t ≤ 2 * t.size := by
  have := tyDepth_steps_le (.el t)
  revert this; unfold_steps; simp only [Ty.size]; omega

end Feijoa.Kernel

namespace Feijoa.Syntax

/-- The sum of the sizes that a shift goes through, over the types of a context. -/
def Ctx.weight {d : Nat} : {n : Nat} → Ctx d n → Nat
  | _, .nil => 0
  | _, .snoc Γ A => Γ.weight + (4 * A.size + 3 * A.cofSize)

count_steps Ty.dshiftFast Ctx.dshiftFast peelApps mkApps

theorem Ty.dshiftFast_steps_le {d n : Nat} (A : Ty d n) : dshiftFast.steps A ≤ 4 * A.size + 3 * A.cofSize := by
  unfold_steps; use_bounds [Ty.shiftDT_steps_le]; omega

theorem Ctx.dshiftFast_steps_le {d : Nat} : ∀ {n : Nat} (Γ : Ctx d n), dshiftFast.steps Γ ≤ Γ.weight + n + 1
  | _, .nil => by unfold_steps; omega
  | _, .snoc Γ A => by
      have := dshiftFast_steps_le Γ
      unfold_steps; simp only [weight]; use_bounds [Ty.dshiftFast_steps_le]; omega

theorem peelApps_steps_le {d n : Nat} (t : Tm d n) : ∀ acc, peelApps.steps t acc ≤ t.size := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | (intros; unfold_steps; simp only [Tm.size]; omega)
    | (rename TmBinOp => o; cases o <;> (intros; unfold_steps; simp only [Tm.size]; use_bounds []; omega))

theorem mkApps_steps {d n : Nat} : ∀ (us : List (Tm d n)) (t : Tm d n), mkApps.steps t us = us.length + 1
  | [], _ => rfl
  | u :: us, t => by have := mkApps_steps us (.app t u); unfold_steps; rw [List.length_cons]; omega

theorem Cof.size_pos {d : Nat} (φ : Cof d) : 0 < φ.size := by cases φ <;> exact Nat.succ_pos _

count_steps FaceCtx.dshiftFast

/-- The sum of the sizes of the faces. -/
def FaceCtx.size {d : Nat} : FaceCtx d → Nat
  | [] => 0
  | φ :: Φ => Cof.size φ + FaceCtx.size Φ

theorem FaceCtx.dshiftFast_steps_le {d : Nat} : ∀ Φ : FaceCtx d, dshiftFast.steps Φ ≤ 4 * FaceCtx.size Φ + 1
  | [] => by unfold_steps; omega
  | φ :: Φ => by
      have := dshiftFast_steps_le Φ
      have := φ.dshiftAt_steps_le 0 1 (Nat.le_refl _)
      have := φ.size_pos
      unfold_steps; use_bounds []; simp only [FaceCtx.size]; omega

end Feijoa.Syntax
