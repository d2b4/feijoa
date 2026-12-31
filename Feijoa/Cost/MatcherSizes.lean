import CountSteps
import Feijoa.Frontend.Surface.Validate.Check

/-!
# The sizes and the keys of core and of text take linear time (`Feijoa.Cost.MatcherSizes`)

The matcher works out the sizes of what it compares, for its bound on the depth, and a key for each question whose
answer it keeps (`Validate/Check.lean`). Each size takes at most three steps for a node of core, and four for a node
of text. A key takes at most 135 for a node of core and 1,200 for a node of text, most of them for the
first 64 letters of its names.
-/

namespace Feijoa.Frontend.Surface

count_steps ETm.size SurfaceExpr.size Numbered.valSize Numbered.paramSize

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

theorem Numbered.paramSize_steps_le : ∀ (ps : List SurfaceParam), paramSize.steps ps ≤ 4 * paramSize ps + ps.length + 1
  | [] => by unfold_steps; omega
  | p :: ps => by
      have := paramSize_steps_le ps
      have := p.ty.size_steps_le
      unfold_steps
      simp only [paramSize, List.length_cons]
      omega

/-! ## Keys

A name and a level take a bounded number of steps, since only the first letters count. -/

end Feijoa.Frontend.Surface

namespace Feijoa.Frontend

count_steps mix letters nameKey modKey SLvl.key SDim.key SCof.key

theorem mix_steps (h n : Nat) : mix.steps h n = 1 := rfl

theorem letters_steps_le : ∀ (n : Nat) (x : Name) (h : Nat), letters.steps n x h ≤ 2 * n + 1
  | 0, x, h => by cases x <;> unfold_steps <;> omega
  | n + 1, [], h => by unfold_steps; omega
  | n + 1, c :: x, h => by
      have := letters_steps_le n x (mix h c.toNat)
      unfold_steps; rw [mix_steps]; omega

theorem nameKey_steps_le (x : Name) (h : Nat) : nameKey.steps x h ≤ 130 := by
  have := letters_steps_le 64 x h
  unfold_steps; omega

theorem modKey_steps_le : ∀ (n : Nat) (m : ModName) (h : Nat), modKey.steps n m h ≤ 131 * n + 1
  | 0, m, h => by cases m <;> unfold_steps <;> omega
  | n + 1, [], h => by unfold_steps; omega
  | n + 1, x :: m, h => by
      have := modKey_steps_le n m (nameKey x h)
      have := nameKey_steps_le x h
      unfold_steps; omega

theorem SLvl.key_steps_le (l : SLvl) (h : Nat) : key.steps l h ≤ 131 := by
  cases l <;> unfold_steps <;> use_bounds [nameKey_steps_le, mix_steps] <;> omega

theorem SDim.key_steps_le (r : SDim) (h : Nat) : key.steps r h ≤ 131 := by
  cases r <;> unfold_steps <;> use_bounds [nameKey_steps_le, mix_steps] <;> omega

theorem SCof.key_steps_le (φ : SCof) (h : Nat) : key.steps φ h ≤ 263 := by
  cases φ <;> unfold_steps <;> use_bounds [SDim.key_steps_le, mix_steps] <;> omega

end Feijoa.Frontend

namespace Feijoa.Frontend.Surface

count_steps SurfaceLeaf.key SurfaceUnOp.key SurfaceBinOp.key SurfaceExpr.key EDim.key ECof.key ELeaf.key ETm.key
  Numbered.scopeKey Numbered.Ask.key

local macro "key_leaf" : tactic => `(tactic|
  (unfold_steps
   use_bounds [mix_steps, nameKey_steps_le, SDim.key_steps_le, SCof.key_steps_le, SLvl.key_steps_le]
   omega))

theorem SurfaceLeaf.key_steps_le (k : SurfaceLeaf) (h : Nat) : key.steps k h ≤ 264 := by cases k <;> key_leaf
theorem SurfaceUnOp.key_steps_le (op : SurfaceUnOp) (h : Nat) : key.steps op h ≤ 265 := by cases op <;> key_leaf
theorem SurfaceBinOp.key_steps_le (op : SurfaceBinOp) (h : Nat) : key.steps op h ≤ 133 := by cases op <;> key_leaf

theorem EDim.key_steps_le (r : EDim) (h : Nat) : key.steps r h ≤ 2 := by cases r <;> key_leaf

theorem ECof.key_steps_le (φ : ECof) (h : Nat) : key.steps φ h ≤ 5 := by
  cases φ <;> unfold_steps <;> use_bounds [EDim.key_steps_le, mix_steps] <;> omega

theorem ELeaf.key_steps_le (k : ELeaf) (h : Nat) : key.steps k h ≤ 132 := by cases k <;> key_leaf

/-- The key of core takes linear time. -/
theorem ETm.key_steps_le (t : ETm) : ∀ h, key.steps t h + 1 ≤ 135 * t.size := by
  induction t using ETm.rec (motive_2 := fun ts => ∀ h, keyList.steps ts h ≤ 135 * ETm.sizeList ts + 1)
  all_goals
    intros; unfold_steps
    simp only [ETm.size, ETm.sizeList]
    use_bounds [mix_steps, EDim.key_steps_le, ECof.key_steps_le, ELeaf.key_steps_le]
    omega

/-- And so does the key of text. -/
theorem SurfaceExpr.key_steps_le (e : SurfaceExpr) : ∀ h, key.steps e h + 2 ≤ 1200 * e.size := by
  induction e using SurfaceExpr.rec
    (motive_1 := fun _ => True) (motive_3 := fun _ => True) (motive_7 := fun _ => True)
    (motive_4 := fun e => ∀ h, keyOpt.steps e h ≤ 1200 * SurfaceExpr.sizeOpt e + 2)
    (motive_5 := fun m => ∀ h, keyMotive.steps m h ≤ 1200 * SurfaceExpr.sizeMotive m + 131)
    (motive_6 := fun bs => ∀ h, keyBranches.steps bs h ≤ 1200 * SurfaceExpr.sizeBranches bs + 1)
    (motive_8 := fun p => ∀ h, key.steps p.2 h + 2 ≤ 1200 * p.2.size)
    (motive_9 := fun p => ∀ h, key.steps p.2 h + 2 ≤ 1200 * p.2.size)
  all_goals first
    | trivial
    | assumption
    | (intros; unfold_steps
       simp only [SurfaceExpr.size, SurfaceExpr.sizeOpt, SurfaceExpr.sizeMotive, SurfaceExpr.sizeBranches]
       use_bounds [mix_steps, nameKey_steps_le, modKey_steps_le, SDim.key_steps_le, SCof.key_steps_le,
         SurfaceLeaf.key_steps_le, SurfaceUnOp.key_steps_le, SurfaceBinOp.key_steps_le]
       omega)

theorem ETm.keyList_steps_le : ∀ (ts : List ETm) (h : Nat), keyList.steps ts h ≤ 135 * ETm.sizeList ts + 1
  | [], _ => by unfold_steps; omega
  | t :: ts, h => by
      have ih := keyList_steps_le ts
      unfold_steps; simp only [ETm.sizeList]; use_bounds [ETm.key_steps_le, ih]; omega

theorem SurfaceExpr.keyOpt_steps_le (e : Option SurfaceExpr) (h : Nat) :
    keyOpt.steps e h ≤ 1200 * SurfaceExpr.sizeOpt e + 2 := by
  cases e <;> unfold_steps <;> simp only [SurfaceExpr.sizeOpt] <;> use_bounds [mix_steps, SurfaceExpr.key_steps_le] <;> omega

theorem SurfaceExpr.keyMotive_steps_le (m : Option (Name × SurfaceExpr)) (h : Nat) :
    keyMotive.steps m h ≤ 1200 * SurfaceExpr.sizeMotive m + 131 := by
  rcases m with _ | ⟨x, e⟩ <;> unfold_steps <;> simp only [SurfaceExpr.sizeMotive] <;>
    use_bounds [mix_steps, nameKey_steps_le, SurfaceExpr.key_steps_le] <;> omega

theorem SurfaceExpr.keyBranches_steps_le : ∀ (bs : List (SurfacePat × SurfaceExpr)) (h : Nat),
    keyBranches.steps bs h ≤ 1200 * SurfaceExpr.sizeBranches bs + 1
  | [], _ => by unfold_steps; omega
  | (_, _) :: bs, h => by
      have ih := keyBranches_steps_le bs
      unfold_steps; simp only [SurfaceExpr.sizeBranches]; use_bounds [mix_steps, SurfaceExpr.key_steps_le, ih]; omega

/-- The size of the core in the scope: the terms that a `match` is on. -/
def Numbered.conSize : List Entry → Nat
  | [] => 0
  | .con _ t _ :: s => t.size + conSize s
  | _ :: s => conSize s

theorem Numbered.scopeKey_steps_le : ∀ (s : List Entry) (h : Nat),
    scopeKey.steps s h ≤ 1200 * valSize s + 135 * conSize s + 2 * s.length + 1
  | [], _ => by unfold_steps; omega
  | k :: s, h => by
      have ih := scopeKey_steps_le s
      cases k <;> unfold_steps <;> simp only [valSize, conSize, List.length_cons] <;>
        use_bounds [mix_steps, ih, ETm.key_steps_le, SurfaceExpr.key_steps_le] <;> omega

def Numbered.Ask.scope : Ask → List Entry
  | .expr g => g.1.scope
  | .body a _ _ => a.c.scope

/-- Finding the key of a question takes linear time in its text, its core and its scope. -/
theorem Numbered.Ask.key_steps_le (q : Ask) :
    key.steps q ≤ 1200 * q.text + 135 * (q.core.size + conSize q.scope) + 2 * q.scope.length + 3 := by
  rcases q with ⟨c, e, t⟩ | ⟨a, e, t⟩ <;> unfold_steps <;> use_bounds [mix_steps, scopeKey_steps_le, ETm.key_steps_le, SurfaceExpr.key_steps_le] <;>
    simp only [text, core, scope, textSize] <;> omega

end Feijoa.Frontend.Surface
