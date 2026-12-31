import CountSteps
import Feijoa.Cost.ETmMeasure
import Feijoa.Frontend.Lexer
import Feijoa.Frontend.Resolve.Elab.Visible
import Feijoa.Frontend.Resolve.Table

/-!
# How many steps the checker's tables take (`Feijoa.Cost.Tables`)

Bounds on the tree that finds a declaration by its name or number (#620) and on reading a long numeral
(#629), counted as in `Feijoa.Cost.Steps`.
-/

namespace Feijoa.Frontend

count_steps Trie.depth Trie.get Trie.insert Trie.ofList digitVal takeDigits

namespace Trie

variable {α : Type}

/-- A lookup takes one step for each bit of the hash, however many entries the tree has. -/
theorem get_steps_le : ∀ (depth h : Nat) (t : Trie α), get.steps depth h t ≤ depth + 1
  | 0, h, t => by cases t <;> exact Nat.le_refl _
  | depth + 1, h, t => by
      have hl := fun t => get_steps_le depth (h / 2) t
      cases t <;> unfold_steps
      · omega
      · omega
      · rename_i l r
        have h1 := hl l
        have h2 := hl r
        clear hl
        split <;> omega

/-- So does an insertion. -/
theorem insert_steps_le (x : α) : ∀ (depth h : Nat) (t : Trie α), insert.steps x depth h t ≤ depth + 1
  | 0, h, t => by cases t <;> exact Nat.le_refl _
  | depth + 1, h, t => by
      have hl := fun t => insert_steps_le x depth (h / 2) t
      cases t <;> unfold_steps
      · have h1 := hl .nil
        clear hl
        split <;> omega
      · have h1 := hl .nil
        clear hl
        split <;> omega
      · rename_i l r
        have h1 := hl l
        have h2 := hl r
        clear hl
        split <;> omega

/-- Building the tree of a list takes a fixed number of steps for each entry, if finding its hash does. -/
theorem ofList_steps_le {κ : Type} {key : α → κ} {key_steps : α → Nat} {hash : κ → Nat}
    {hash_steps : κ → Nat} {w : Nat} (h : ∀ x, key_steps x + hash_steps (key x) ≤ w) :
    ∀ xs : List α, ofList.steps key key_steps hash hash_steps xs ≤ (w + depth + 4) * xs.length + 1
  | [] => Nat.le_refl _
  | x :: xs => by
      have ih := ofList_steps_le (hash := hash) h xs
      have h1 := h x
      have h2 := insert_steps_le x depth (hash (key x)) (ofList key hash xs)
      have h3 : (w + depth + 4) * (xs.length + 1) = (w + depth + 4) * xs.length + (w + depth + 4) :=
        Nat.mul_succ _ _
      have h4 : depth.steps = 1 := rfl
      clear h
      unfold_steps
      simp only [List.length_cons]
      omega

end Trie

/-- The digits of a numeral are taken in one step for each character. -/
theorem takeDigits_steps_le : ∀ (cs : List Char) (acc : List Nat) (count : Nat),
    takeDigits.steps acc count cs ≤ 2 * cs.length + 1
  | [], _, _ => Nat.le_refl _
  | c :: cs, acc, count => by
      have ih := fun d => takeDigits_steps_le cs (d :: acc) (count + 1)
      unfold_steps
      simp only [List.length_cons]
      have hd : digitVal.steps c = 1 := rfl
      rw [hd]
      split
      · rename_i d _
        have h := ih d
        clear ih
        omega
      · omega

/-! ## The names of a declaration -/

/-- Written by hand, because it calls `List.any`: one step, and one for each name that it compares. -/
def addName.steps (_ : Name) (ns : List Name) : Nat := ns.length + 1

count_steps globalNames

theorem addName_length_le (x : Name) (ns : List Name) : (addName x ns).length ≤ ns.length + 1 := by
  unfold addName
  split
  · exact Nat.le_succ _
  · exact Nat.le_refl _

open Surface (ELeaf ETm)

/-- The bound below. It has a name so that `omega` does not take the implication apart. -/
private def NamesCost (w : Nat) (e : ETm) (ns : List Name) : Prop :=
  ns.length + e.size ≤ w → globalNames.steps e ns ≤ (w + 3) * e.size

private theorem globalNames_cost (w : Nat) (e : ETm) (ns : List Name) :
    (globalNames e ns).length ≤ ns.length + e.size ∧ NamesCost w e ns := by
  fun_induction globalNames e ns
  case case1 x _ ns =>
    refine ⟨addName_length_le x ns, fun h => ?_⟩
    unfold_steps
    simp only [ETm.size, addName.steps] at *
    omega
  all_goals
    simp only [ETm.size] at *
    repeat cases ‹_ ∧ NamesCost _ _ _›
    refine ⟨by omega, fun hw => ?_⟩
    simp only [ETm.size] at hw
    repeat (have := ‹NamesCost _ _ _› (by omega); clear ‹NamesCost _ _ _›)
    first
      | (unfold_steps; simp only [ETm.size, Nat.mul_add]; omega)
      | (rename ELeaf => k; cases k <;> unfold_steps <;> simp only [ETm.size, addName.steps] <;> omega)

/-- The names of an expression are found in at most `w + 3` steps for each node, where `w` is the number of
    nodes and of the names that were found before. -/
theorem globalNames_steps_le (e : ETm) (ns : List Name) :
    globalNames.steps e ns ≤ (ns.length + e.size + 3) * e.size :=
  (globalNames_cost _ e ns).2 (Nat.le_refl _)

end Feijoa.Frontend
