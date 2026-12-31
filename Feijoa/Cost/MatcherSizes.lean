import CountSteps
import Feijoa.Frontend.Surface.Validate.Check

/-!
# Taking the size of core and of text takes linear time (`Feijoa.Cost.MatcherSizes`)

The matcher works out the sizes of what it compares, for its bound on the depth and for the keys of its
answers (`Validate/Check.lean`). Each size takes at most three steps for a node of core, and four for a node
of text.
-/

namespace Feijoa.Frontend.Surface

count_steps ETm.size SurfaceExpr.size Numbered.valSize Numbered.paramSize Numbered.scopeKey

theorem ETm.size_steps_le (t : ETm) : size.steps t + 1 ≤ 3 * t.size := by
  induction t using ETm.rec (motive_2 := fun ts => sizeList.steps ts ≤ 3 * ETm.sizeList ts + 1)
  all_goals
    unfold_steps
    simp only [ETm.size, ETm.sizeList]
    omega

theorem ETm.sizeList_steps_le : ∀ (ts : List ETm), sizeList.steps ts ≤ 3 * ETm.sizeList ts + 1
  | [] => by unfold_steps; omega
  | t :: ts => by
      have h1 := t.size_steps_le
      have h2 := sizeList_steps_le ts
      unfold_steps
      simp only [ETm.sizeList]
      omega

theorem SurfaceExpr.size_steps_le (e : SurfaceExpr) : size.steps e + 1 ≤ 4 * e.size := by
  induction e using SurfaceExpr.rec
    (motive_1 := fun _ => True) (motive_3 := fun _ => True) (motive_7 := fun _ => True)
    (motive_4 := fun e => sizeOpt.steps e ≤ 4 * SurfaceExpr.sizeOpt e + 1)
    (motive_5 := fun m => sizeMotive.steps m ≤ 4 * SurfaceExpr.sizeMotive m + 1)
    (motive_6 := fun bs => sizeBranches.steps bs ≤ 4 * SurfaceExpr.sizeBranches bs + 1)
    (motive_8 := fun p => size.steps p.2 + 1 ≤ 4 * p.2.size)
    (motive_9 := fun p => size.steps p.2 + 1 ≤ 4 * p.2.size)
  all_goals first
    | trivial
    | assumption
    | (unfold_steps
       simp only [SurfaceExpr.size, SurfaceExpr.sizeOpt, SurfaceExpr.sizeMotive, SurfaceExpr.sizeBranches]
       omega)

theorem SurfaceExpr.sizeOpt_steps_le : ∀ (e : Option SurfaceExpr), sizeOpt.steps e ≤ 4 * SurfaceExpr.sizeOpt e + 1
  | none => by unfold_steps; omega
  | some e => by have := e.size_steps_le; unfold_steps; simp only [SurfaceExpr.sizeOpt]; omega

theorem SurfaceExpr.sizeMotive_steps_le : ∀ (m : Option (Name × SurfaceExpr)),
    sizeMotive.steps m ≤ 4 * SurfaceExpr.sizeMotive m + 1
  | none => by unfold_steps; omega
  | some (_, e) => by have := e.size_steps_le; unfold_steps; simp only [SurfaceExpr.sizeMotive]; omega

theorem SurfaceExpr.sizeBranches_steps_le : ∀ (bs : List (SurfacePat × SurfaceExpr)),
    sizeBranches.steps bs ≤ 4 * SurfaceExpr.sizeBranches bs + 1
  | [] => by unfold_steps; omega
  | (_, e) :: bs => by
      have := e.size_steps_le
      have := sizeBranches_steps_le bs
      unfold_steps
      simp only [SurfaceExpr.sizeBranches]
      omega

theorem Numbered.valSize_steps_le : ∀ (s : List Entry), valSize.steps s ≤ 4 * valSize s + s.length + 1
  | [] => by unfold_steps; omega
  | k :: s => by
      have := valSize_steps_le s
      cases k <;> unfold_steps <;> simp only [valSize, List.length_cons] <;>
        first | omega | (rename SurfaceExpr => e; have := e.size_steps_le; omega)

theorem Numbered.scopeKey_steps_le : ∀ (s : List Entry), scopeKey.steps s ≤ s.length + 1
  | [] => by unfold_steps; omega
  | k :: s => by have := scopeKey_steps_le s; cases k <;> unfold_steps <;> rw [List.length_cons] <;> omega

theorem Numbered.paramSize_steps_le : ∀ (ps : List SurfaceParam), paramSize.steps ps ≤ 4 * paramSize ps + ps.length + 1
  | [] => by unfold_steps; omega
  | p :: ps => by
      have := paramSize_steps_le ps
      have := p.ty.size_steps_le
      unfold_steps
      simp only [paramSize, List.length_cons]
      omega

end Feijoa.Frontend.Surface
