import Feijoa.Cost.Room
import Feijoa.Extract.Residualize.FailedSound

/-!
# How many steps looking up a failed term takes (`Feijoa.Cost.FailedTerms`)

The extractor remembers the terms that it could not translate, and looks up each term before it tries it
(`docs/design/extraction-search.md`). These are bounds on what a lookup runs, counted as in `Feijoa.Cost.Steps`. The
result comes first:

- `Failed.why?_steps_le` and `Failed.add_steps_le`: looking up a term, or remembering it, takes at most
  `lookupBound Problem.room n h` steps, where `n` is the number of variables in scope and `h` the height of the tree of
  failed terms. The size of the term does not occur in it. A term can be exponentially larger written out than in memory,
  and then the lookup stops (issue 698).

It rests on:

- `Tm.shape_steps_le`: the number that is compared first takes at most `3 * k + 2` steps, where `k` is the most nodes
  that it may read. `shapeDigit` uses 64;
- `{Ty,Tm}.fold_steps_le`: a hash or a set of free variables takes at most `5 * size` steps, where what the `Fold` does
  at one node counts as one step;
- `{Ty,Tm}.renumber_steps_le`: numbering the variables again takes at most `(w + 3) * size` steps, where `w` bounds the
  steps for one variable, and `placeIn_steps_le`: that is one for each entry of the list, and one more;
- `Ctx.lookupFastAux_steps_le`: looking up the type of a variable takes one shift and at most one step for each entry of
  the context;
- `usedFrom_steps_le`: finding the variables that a term needs, with those in their types, takes at most `2 * n + 7` steps
  for each of `k` variables, and 15 for each node of their types that it may read;
- `Problem.beq_steps_le`: comparing two problems takes at most four steps for each node of the first;
- `FailedTerms.add_steps_le`, `FailedTerms.find?_steps_le`: adding or finding a term follows one path in the tree, so
  its steps are bounded by the height of the tree, however many terms it has;
- `Tm.waits_steps_le`, `Tm.callee?_steps_le`, `Tm.args_steps_le`: at most `size` steps.

A set of variables is one number with a binary digit for each variable in scope, and an operation on it counts as one
step, though it takes the machine one word for every 64 variables. How many terms are looked up is bounded in
`Feijoa.Cost.ExtractSearch`.
-/

namespace Feijoa.Extract

/-- Written by hand, like the two below, because a `Fold` carries functions, whose steps nobody can count
    here. Each counts as one step. -/
def Fold.var.steps (_ : Fold) (_ _ : Nat) : Nat := 1
def Fold.tag.steps (_ : Fold) (_ : Nat) : Nat := 1
def Fold.add.steps (_ : Fold) (_ _ : Nat) : Nat := 1

end Feijoa.Extract

namespace Feijoa.Syntax

/-! ## One pass over a term -/

count_steps Fin.ofNat

count_steps Tm.fold Tm.renumber

local macro "fold_node" : tactic => `(tactic|
  (intros; unfold_steps
   simp only [Ty.size, Tm.size, Extract.Fold.var.steps, Extract.Fold.tag.steps, Extract.Fold.add.steps]
   use_bounds []; omega))

/-- Computing a number from a type takes at most five steps for each node. -/
theorem Ty.fold_steps_le (F : Extract.Fold) {d n : Nat} (A : Ty d n) :
    ∀ k : Nat, fold.steps F k A + 1 ≤ 5 * A.size := by
  induction A using Ty.rec (motive_2 := fun {d n} t => ∀ k : Nat, Tm.fold.steps F k t + 1 ≤ 5 * t.size)
  each_node fold_node

/-- Computing a number from a term takes at most five steps for each node. -/
theorem Tm.fold_steps_le (F : Extract.Fold) {d n : Nat} (k : Nat) (t : Tm d n) :
    fold.steps F k t ≤ 5 * t.size := by
  suffices h : ∀ k, fold.steps F k t + 1 ≤ 5 * t.size from Nat.le_of_succ_le (h k)
  induction t using Tm.rec (motive_1 := fun {d n} A => ∀ k : Nat, Ty.fold.steps F k A + 1 ≤ 5 * A.size)
  each_node fold_node

local macro "renumber_node" : tactic => `(tactic|
  (intros; unfold_steps; simp only [Ty.size, Tm.size, Nat.mul_add, Fin.ofNat.steps]
   (repeat' split) <;> use_bounds [] <;> omega))

/-- Numbering the variables of a type again takes at most `w + 3` steps for each node, if the number of
    one variable takes at most `w`. -/
theorem Ty.renumber_steps_le {ρ ρ_steps : Nat → Nat} {w : Nat} (hw : ∀ x, ρ_steps x ≤ w) {d n : Nat}
    (A : Ty d n) : ∀ k m : Nat, renumber.steps ρ ρ_steps k (m := m) A + w + 2 ≤ (w + 3) * A.size := by
  induction A using Ty.rec (motive_2 := fun {d n} t =>
    ∀ k m : Nat, Tm.renumber.steps ρ ρ_steps k (m := m) t ≤ (w + 3) * t.size)
  case var x k m => have := hw (x - k); renumber_node
  each_node renumber_node

/-- Numbering the variables of a term again takes at most `w + 3` steps for each node, if the number of
    one variable takes at most `w`. -/
theorem Tm.renumber_steps_le {ρ ρ_steps : Nat → Nat} {w : Nat} (hw : ∀ x, ρ_steps x ≤ w) {d n : Nat}
    (k m : Nat) (t : Tm d n) : renumber.steps ρ ρ_steps k (m := m) t ≤ (w + 3) * t.size := by
  have h := Ty.renumber_steps_le (ρ := ρ) hw (.el t) k m
  revert h; unfold_steps; simp only [Ty.size, Nat.mul_add]; omega

/-! ## The function and the arguments of a call -/

count_steps Tm.shape Tm.waits Tm.callee? Tm.args

local macro "head_node" : tactic => `(tactic|
  first | exact True.intro | (unfold_steps; simp only [Tm.size]; use_bounds []; omega))

/-- The number for the head of a call and the kinds of its arguments is found in at most `3 * k + 2` steps, however large
    the term is. -/
theorem Tm.shape_steps_le : ∀ (k : Nat) {d n : Nat} (t : Tm d n), shape.steps k t ≤ 3 * k + 2 := by
  intro k
  induction k with
  | zero => intro d n t; cases t <;> (try rename_i op _ _; cases op) <;> (unfold_steps; use_bounds []; omega)
  | succ k ih =>
      intro d n t
      cases t
      case binOp op _ _ => cases op <;> (unfold_steps; use_bounds [ih]; omega)
      all_goals (unfold_steps; use_bounds [ih]; omega)

/-- Whether a term waits for a variable is found in at most one step for each node. -/
theorem Tm.waits_steps_le {d n : Nat} (t : Tm d n) : waits.steps t ≤ t.size := by
  induction t using Tm.rec (motive_1 := fun {_ _} _ => True)
  each_node head_node

/-- The function of a call is found in at most one step for each node. -/
theorem Tm.callee?_steps_le {d n : Nat} (t : Tm d n) : callee?.steps t ≤ t.size := by
  induction t using Tm.rec (motive_1 := fun {_ _} _ => True)
  each_node head_node

/-- The arguments of a call are found in at most one step for each node. -/
theorem Tm.args_steps_le {d n : Nat} (t : Tm d n) : args.steps t ≤ t.size := by
  induction t using Tm.rec (motive_1 := fun {_ _} _ => True)
  each_node head_node

/-! ## The variables that a term needs -/

count_steps Ctx.lookupFastAux Ctx.lookupFast Ctx.room

/-- Looking up a type takes at most the steps of one shift, and one for each entry of the context passed. -/
theorem Ctx.lookupFastAux_steps_le {d n m : Nat} (Γ : Ctx d m) :
    ∀ (shift : Nat) (hm : m + shift = n) (k : Nat) (hk : k < m),
      lookupFastAux.steps shift hm Γ k hk ≤
        4 * (lookupFastAux shift hm Γ k hk).size + 3 * (lookupFastAux shift hm Γ k hk).cofSize + k + 1 := by
  induction Γ with
  | nil => intro _ _ _ hk; omega
  | snoc Γ A ih =>
      intro shift hm k hk
      cases k with
      | zero =>
          unfold_steps; simp only [lookupFastAux, Ty.shiftDT_size_eq, Ty.shiftDT_cofSize_eq]
          use_bounds [Ty.shiftDT_steps_le]; omega
      | succ k => unfold_steps; simp only [lookupFastAux]; use_bounds [ih]; omega

theorem Ctx.lookupFast_steps_le {d n : Nat} (Γ : Ctx d n) (x : Fin n) :
    lookupFast.steps Γ x ≤ 4 * (Γ.lookupFast x).weight + n + 1 := by
  have := Γ.lookupFastAux_steps_le 0 (Nat.add_zero n) x.val x.isLt
  have := x.isLt
  unfold lookupFast.steps lookupFast
  have := (lookupFastAux 0 (Nat.add_zero n) Γ x.val x.isLt).size_le_weight; omega

/-- Counting the nodes of the type of a variable, up to `r`. -/
theorem Ctx.room_le {d n m : Nat} (Γ : Ctx d m) : ∀ (shift : Nat) (hm : m + shift = n) (k : Nat) (hk : k < m) (r : Nat),
    Γ.room k r ≤ r ∧ (Γ.room k r = 0 ∨ (lookupFastAux shift hm Γ k hk).weight + Γ.room k r ≤ r) ∧
      room.steps Γ k r + 6 * Γ.room k r ≤ 6 * r + k + 2 := by
  induction Γ with
  | nil => intro _ _ _ hk; omega
  | snoc Γ A ih =>
      intro shift hm k hk r
      cases k with
      | zero =>
          unfold_steps; simp only [lookupFastAux, Ty.weight_shiftDT, room]
          have := A.room_le r; exact ⟨by omega, by omega, by omega⟩
      | succ k =>
          unfold_steps; simp only [lookupFastAux, room]
          have := ih (shift + 1) (by omega) k (by omega) r; exact ⟨by omega, by omega, by omega⟩

theorem Ctx.room_steps_le {d n : Nat} (Γ : Ctx d n) (x r : Nat) : room.steps Γ x r ≤ 6 * r + x + 2 := by
  induction Γ generalizing x with
  | nil => unfold_steps; omega
  | snoc Γ A ih => cases x <;> unfold_steps <;> use_bounds [Ty.room_steps_le] <;> omega

end Feijoa.Syntax

namespace Feijoa.Extract
open Feijoa.Syntax

/-! ## The tree of failed terms -/

count_steps placeIn FailedTerms.add FailedTerms.find?

/-- Finding a variable takes at most one step for each entry, and one more. -/
theorem placeIn_steps_le {n : Nat} (x : Nat) (l : List (Fin n)) : placeIn.steps x l ≤ l.length + 1 := by
  induction l <;> (unfold_steps; simp only [List.length]; (repeat' split) <;> use_bounds [] <;> omega)

/-- The length of the longest path. -/
def FailedTerms.height : FailedTerms → Nat
  | .none => 0
  | .node _ even odd => max even.height odd.height + 1

/-- Adding a term takes at most three steps for each level of the tree, and one more. -/
theorem FailedTerms.add_steps_le (f : FailedTerm) (t : FailedTerms) :
    ∀ k, add.steps f t k ≤ 3 * t.height + 1 := by
  induction t <;> (intros; unfold_steps; simp only [height]
                   (repeat' split) <;> use_bounds [] <;> omega)

/-- Finding a term takes at most `w + 3` steps for each level of the tree, and one more, if comparing with
    one term takes at most `w`. -/
theorem FailedTerms.find?_steps_le {p : FailedTerm → Bool} {p_steps : FailedTerm → Nat} {w : Nat}
    (hw : ∀ g, p_steps g ≤ w) (t : FailedTerms) :
    ∀ k, find?.steps p p_steps t k ≤ (w + 3) * t.height + 1 := by
  induction t with
  | none => intros; unfold_steps; omega
  | node g even odd iheven ihodd =>
      intro k
      have := hw g; have := iheven (k / 2); have := ihodd (k / 2)
      have := Nat.mul_le_mul_left (w + 3) (Nat.le_max_left even.height odd.height)
      have := Nat.mul_le_mul_left (w + 3) (Nat.le_max_right even.height odd.height)
      unfold_steps; simp only [height, Nat.mul_add]
      (repeat' split) <;> omega

/-! ## The variables that a term needs, continued -/

count_steps freeVars usedFrom

/-- The nodes in the types of the variables. -/
def typesWeight {n : Nat} (Γ : Ctx 0 n) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => (Γ.lookupFast x).weight + typesWeight Γ xs

/-- The variables that a term needs, with those in their types, are found in at most `2 * n + 7` steps for each of the `k`
    variables looked at, and 15 for each node that may be read. -/
theorem usedFrom_steps_le {n : Nat} (Γ : Ctx 0 n) (k : Nat) :
    ∀ x used room : Nat, usedFrom.steps Γ k x used room ≤ k * (2 * n + 7) + 15 * room + 1 := by
  induction k with
  | zero => intros; unfold_steps; omega
  | succ k ih =>
      intro x used r
      unfold_steps
      rw [Nat.succ_mul]
      have h0 := ih (x + 1) (used / 2) r
      split
      · omega
      split
      next h =>
        split
        · have := Γ.room_le 0 (Nat.add_zero n) x h r
          have := ih (x + 1) ((used ||| ((Γ.lookupFast ⟨x, h⟩).fold freeVars 0 >>> x)) / 2) (Γ.room x r)
          have := Γ.lookupFast_steps_le ⟨x, h⟩
          have := (Γ.lookupFast ⟨x, h⟩).size_le_weight
          have := Ty.fold_steps_le freeVars (Γ.lookupFast ⟨x, h⟩) 0
          have : freeVars.steps = 1 := rfl
          have e : (Ctx.lookupFastAux 0 (Nat.add_zero n) Γ x h).weight = (Γ.lookupFast ⟨x, h⟩).weight := rfl
          dsimp only
          split <;> omega
        · omega
      · omega

/-- There are at most `k` of them, and their types have at most `room` nodes together. -/
theorem usedFrom_some {n : Nat} (Γ : Ctx 0 n) (k : Nat) :
    ∀ (x used room : Nat) (vars : List (Fin n)), usedFrom Γ k x used room = some vars →
      vars.length ≤ k ∧ typesWeight Γ vars ≤ room := by
  induction k with
  | zero => intro _ _ _ vars h; cases h; exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  | succ k ih =>
      intro x used r vars h
      unfold usedFrom at h
      split at h
      · cases h; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      split at h
      next hx =>
        split at h
        · dsimp only at h
          split at h
          · cases h
          next hr =>
            split at h
            · cases h
            next vars' h' =>
              cases h
              have := ih _ _ _ _ h'
              have := Γ.room_le 0 (Nat.add_zero n) x hx r
              have e : (Ctx.lookupFastAux 0 (Nat.add_zero n) Γ x hx).weight = (Γ.lookupFast ⟨x, hx⟩).weight := rfl
              simp only [typesWeight, List.length_cons]
              constructor <;> omega
        · have := ih _ _ _ _ h; constructor <;> omega
      · cases h; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-! ## The problem that a term gives -/

count_steps Option.isSome Option.isNone Problem.room hash
count_steps EShape.room EShape.beqFast Expected.renumber
count_steps roomAfter usedBy problemLater? problem?

theorem length_steps {α : Type} (l : List α) : List.length.steps l = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => unfold_steps; rw [ih]; rfl

/-- Counting the parts of a shape takes at most six steps for each part counted, and one more, as for a type
    (`Ty.room_le`). -/
theorem EShape.room_le (s : EShape) :
    ∀ r, s.room r ≤ r ∧ (s.room r = 0 ∨ s.size + s.room r ≤ r) ∧ room.steps s r + 6 * s.room r ≤ 6 * r + 1 := by
  induction s <;> intro r <;> cases r <;> unfold_steps <;> simp only [room, size] <;> use_bounds [] <;>
    exact ⟨by omega, by first | omega | exact .inl rfl | exact .inl trivial, by omega⟩

theorem EShape.room_steps_le (s : EShape) (r : Nat) : room.steps s r ≤ 6 * r + 1 := by have := s.room_le r; omega

/-- Comparing two shapes takes at most four steps for each part of either of them. -/
theorem EShape.beqFast_steps_le (s : EShape) : ∀ t, beqFast.steps s t ≤ 4 * t.size := by
  induction s <;> intro t <;> cases t <;> unfold_steps <;> simp only [size] <;> (repeat' split) <;> use_bounds [] <;> omega

/-- The nodes of the type that is asked for, and the parts of its shape. -/
def expectedWeight {n : Nat} : Option (Expected n) → Nat
  | none => 0
  | some A => A.ty.weight + A.sh.size

/-- Finding out whether a term is too large takes at most `6 * Problem.room + 5` steps, however large it is. -/
theorem roomAfter_le {n : Nat} (t : Tm 0 n) (A : Option (Expected n)) :
    roomAfter.steps t A ≤ 6 * Problem.room + 5 ∧
      (roomAfter t A = 0 ∨ t.weight + expectedWeight A + roomAfter t A ≤ Problem.room) := by
  have h : Problem.room.steps = 1 := rfl
  cases A <;> unfold_steps <;> simp only [roomAfter, expectedWeight, h] <;> generalize Problem.room = r
  case none => have := t.room_le r; constructor <;> omega
  case some A =>
    have := t.room_le r; have := A.ty.room_le (t.room r); have := A.sh.room_le (A.ty.room (t.room r)); constructor <;> omega

theorem usedBy_steps_le {n : Nat} (t : Tm 0 n) (A : Option (Expected n)) :
    usedBy.steps t A ≤ 5 * (t.weight + expectedWeight A) + 3 := by
  have h : freeVars.steps = 1 := rfl
  have := Tm.fold_steps_le freeVars 0 t; have := t.size_le_weight
  cases A <;> unfold_steps <;> simp only [expectedWeight, h]
  case none => omega
  case some A => have := Ty.fold_steps_le freeVars A.ty 0; have := A.ty.size_le_weight; omega

/-- Computing `f` for the types of the variables. -/
theorem mapTypes_steps_le {n : Nat} (Γ : Ctx 0 n) {β : Type} {f : Fin n → β} {f_steps : Fin n → Nat} {c d : Nat}
    (hf : ∀ x, f_steps x ≤ c + d * (Γ.lookupFast x).weight) (l : List (Fin n)) :
    List.map.steps f f_steps l ≤ l.length * (c + 1) + d * typesWeight Γ l + 1 := by
  induction l with
  | nil => unfold_steps; omega
  | cons x l ih =>
      have := hf x
      unfold_steps; simp only [List.length_cons, typesWeight, Nat.mul_add, Nat.succ_mul] at *; omega

/-- **The problem of a term is computed in a number of steps that does not depend on the size of the term.** With `n`
    variables in scope it is at most `(n + 34) * Problem.room + n * (4 * n + 13) + 20`. This includes the steps that are
    taken when the `Thunk` is first used. -/
theorem problemLater?_steps_le {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (A : Option (Expected n)) :
    problemLater?.steps Γ t A ≤ (n + 34) * Problem.room + n * (4 * n + 13) + 20 := by
  have hr := roomAfter_le t A
  have hfold := usedBy_steps_le t A
  unfold_steps
  generalize roomAfter t A = r at hr ⊢
  generalize Problem.room = R at hr ⊢
  generalize usedBy t A = used
  dsimp only
  have hR : (n + 34) * R = n * R + 34 * R := Nat.add_mul ..
  split
  · omega
  next h0 =>
    have hw := hr.2.resolve_left h0
    have h2 := t.size_le_weight
    have hu := usedFrom_steps_le Γ n 0 used r
    have hs := usedFrom_some Γ n 0 used r
    have e1 : n * (2 * n + 7) = 2 * (n * n) + 7 * n := by rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm n 7]
    have e2 : n * (4 * n + 13) = 4 * (n * n) + 13 * n := by rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm n 13]
    split
    · omega
    next vars hv =>
      obtain ⟨hm, hS⟩ := hs vars hv
      have hp : ∀ x, placeIn.steps x vars ≤ vars.length + 1 := fun x => placeIn_steps_le x vars
      have h3 := Tm.renumber_steps_le (ρ := fun x => placeIn x vars) hp 0 vars.length t
      have h4 := mapTypes_steps_le Γ (f := fun x => Ty.renumber (fun x => placeIn x vars) 0 (m := vars.length) (Γ.lookupFast x))
        (f_steps := fun x => List.length.steps vars + Ctx.lookupFast.steps Γ x +
          Ty.renumber.steps (fun x => placeIn x vars) (fun x => placeIn.steps x vars) 0 (m := vars.length) (Γ.lookupFast x))
        (c := vars.length + n + 2) (d := vars.length + 8) (fun x => by
          have := Γ.lookupFast_steps_le x
          have := Ty.renumber_steps_le (ρ := fun x => placeIn x vars) hp (Γ.lookupFast x) 0 vars.length
          have := (Γ.lookupFast x).size_le_weight
          have := Nat.mul_le_mul_left (vars.length + 1 + 3) (Nat.le_trans (Nat.le_add_right _ _) this)
          have e : (vars.length + 8) * (Γ.lookupFast x).weight =
            (vars.length + 1 + 3) * (Γ.lookupFast x).weight + 4 * (Γ.lookupFast x).weight := by
              rw [← Nat.add_mul]
          rw [length_steps]; omega) vars
      have h5 : Option.map.steps (fun E : Expected n => E.renumber (m := vars.length) (fun x => placeIn x vars) 0)
          (fun E => List.length.steps vars +
            Expected.renumber.steps (fun x => placeIn x vars) (fun x => placeIn.steps x vars) 0 (m := vars.length) E) A ≤
          vars.length + 3 + (vars.length + 8) * expectedWeight A := by
        cases A with
        | none => unfold_steps; omega
        | some A =>
            have := Ty.renumber_steps_le (ρ := fun x => placeIn x vars) hp A.ty 0 vars.length
            have := A.ty.size_le_weight
            have := Nat.mul_le_mul (show vars.length + 1 + 3 ≤ vars.length + 8 by omega) (Nat.le_trans (Nat.le_add_right _ _) this)
            unfold_steps; unfold_steps; rw [length_steps]; simp only [expectedWeight, Nat.mul_add]; omega
      have h6 := Nat.mul_le_mul (show vars.length + 1 + 3 ≤ vars.length + 8 by omega) (Nat.le_trans (Nat.le_add_right _ _) h2)
      have h7 : (vars.length + 8) * t.weight + (vars.length + 8) * expectedWeight A + (vars.length + 8) * typesWeight Γ vars
          ≤ (n + 8) * R := by
        rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul (by omega) (by omega)
      have h8 : vars.length * (vars.length + n + 2 + 1) ≤ n * (2 * n + 3) := Nat.mul_le_mul hm (by omega)
      have e3 : n * (2 * n + 3) = 2 * (n * n) + 3 * n := by rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm n 3]
      have e4 : (n + 8) * R = n * R + 8 * R := Nat.add_mul ..
      simp only [length_steps] at *
      omega

theorem problem?_steps_le {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (A : Option (Expected n)) :
    problem?.steps Γ t A ≤ (n + 34) * Problem.room + n * (4 * n + 13) + 21 := by
  have := problemLater?_steps_le Γ t A
  unfold_steps; omega

/-! ## The lookup -/

count_steps listBeq Expected.optionBeq Problem.beq problemKey shapeDigit
count_steps Failed.find?
count_steps Failed.why? Failed.add

/-- The nodes in a list of types. -/
def listWeight {d n : Nat} : List (Ty d n) → Nat
  | [] => 0
  | A :: As => A.weight + listWeight As

/-- The nodes in a problem. -/
def Problem.weight (p : Problem) : Nat := p.t.weight + expectedWeight p.expected + listWeight p.Γ

/-- The problem of a term is small, however large the term is. -/
theorem problem?_weight {n : Nat} {Γ : Ctx 0 n} {t : Tm 0 n} {A : Option (Expected n)} {p : Problem}
    (h : problem? Γ t A = some p) :
    p.weight ≤ Problem.room ∧ t.weight + expectedWeight A ≤ Problem.room ∧ p.Γ.length ≤ n := by
  have hr := (roomAfter_le t A).2
  rw [problem?_later] at h
  unfold problemLater? at h
  generalize roomAfter t A = r at h hr
  generalize Problem.room = R at hr ⊢
  dsimp only at h
  split at h
  · cases h
  next h0 =>
    split at h
    · cases h
    next vars hv =>
      have hw := hr.resolve_left h0
      obtain ⟨hm, hS⟩ := usedFrom_some _ _ _ _ _ _ hv
      cases h
      have hl : ∀ l : List (Fin n), listWeight (l.map fun x =>
          (Γ.lookupFast x).renumber (m := vars.length) (fun x => placeIn x vars) 0) = typesWeight Γ l := by
        intro l; induction l with
        | nil => rfl
        | cons x l ih => simp only [List.map_cons, listWeight, typesWeight, Ty.weight_renumber, ih]
      have hA : expectedWeight (A.map (·.renumber (m := vars.length) (fun x => placeIn x vars) 0)) = expectedWeight A := by
        cases A <;> simp only [Option.map, expectedWeight, Expected.renumber, Ty.weight_renumber]
      simp only [Problem.weight, Thunk.get, Tm.weight_renumber, hl, hA, List.length_map]
      exact ⟨by omega, by omega, by omega⟩

theorem listBeq_steps_le {d n : Nat} (As : List (Ty d n)) :
    ∀ Bs, listBeq.steps As Bs ≤ 4 * listWeight Bs + Bs.length + 1 := by
  induction As <;> intro Bs <;> cases Bs <;> unfold_steps <;> simp only [listWeight, List.length_cons] <;>
    (repeat' split) <;> use_bounds [Ty.beqFast_steps_le] <;> omega

theorem optionBeq_steps_le {n : Nat} (A B : Option (Expected n)) : Expected.optionBeq.steps A B ≤ 4 * expectedWeight B + 1 := by
  cases A <;> cases B <;> unfold_steps <;> simp only [expectedWeight] <;> (repeat' split) <;>
    use_bounds [Ty.beqFast_steps_le, EShape.beqFast_steps_le] <;> omega

/-- Comparing a stored problem with `p` takes at most four steps for each node of `p`, and three more for each of its
    variables or so. -/
theorem Problem.beq_steps_le (q p : Problem) : beq.steps q p ≤ 4 * p.weight + p.Γ.length + 3 := by
  obtain ⟨n, Γ, t, A⟩ := q
  obtain ⟨m, Δ, u, B⟩ := p
  unfold_steps
  simp only [Problem.weight]
  split
  next h =>
    subst h
    have := Tm.beqFast_steps_le t u; have := optionBeq_steps_le A B; have := listBeq_steps_le Γ Δ
    dsimp only
    (repeat' split) <;> omega
  · omega

theorem problemKey_steps_le {n : Nat} (t : Tm 0 n) (A : Option (Expected n)) :
    problemKey.steps t A ≤ 5 * (t.weight + expectedWeight A) + 10 := by
  have h : hash.steps = 1 := rfl
  have := Tm.fold_steps_le hash 0 t; have := t.size_le_weight
  cases A <;> unfold_steps <;> simp only [expectedWeight, h, Fold.add.steps]
  case none => omega
  case some A => have := Ty.fold_steps_le hash A.ty 0; have := A.ty.size_le_weight; omega

/-- The first comparison of a lookup takes at most 200 steps, however large the term is. -/
theorem shapeDigit_steps_le {n : Nat} (t : Tm 0 n) (A : Option (Expected n)) : shapeDigit.steps t A ≤ 200 := by
  have := Tm.shape_steps_le 64 t
  cases A <;> (unfold_steps; unfold_steps; omega)

theorem Failed.find?_steps_le (failed : Failed) (l : Thunk Problem) (key : Nat) :
    find?.steps failed l key ≤ (4 * l.get.weight + l.get.Γ.length + 6) * failed.terms.height + 4 := by
  unfold find?.steps
  generalize l.get = p
  have h := FailedTerms.find?_steps_le (p := fun f => f.key == key && f.problem.get.beq p)
    (p_steps := fun f => bif f.key == key then Problem.beq.steps f.problem.get p else 0) (w := 4 * p.weight + p.Γ.length + 3)
    (fun f => by cases f.key == key; exact Nat.zero_le _; exact Problem.beq_steps_le ..) failed.terms key
  rw [show 4 * p.weight + p.Γ.length + 3 + 3 = 4 * p.weight + p.Γ.length + 6 from rfl] at h
  have h' : ∀ o : Option FailedTerm, Option.map.steps (·.why) (fun _ => 0) o ≤ 1 := fun o => by
    cases o <;> exact Nat.le_refl _
  have := h' (failed.terms.find? (fun f => f.key == key && f.problem.get.beq p) key)
  omega

/-- What one question to the table costs at most: `R` is the most nodes that it reads, `n` the number of variables in
    scope, and `h` the height of the tree. -/
def lookupBound (R n h : Nat) : Nat := (n + 45) * R + n * (4 * n + 13) + (4 * R + n + 10) * h + 261

/-- **A lookup takes a number of steps that does not depend on the size of the term.** A term that shares its parts can
    be exponentially larger written out than in memory, and the lookup stops after `Problem.room` nodes (issue 698). -/
theorem Failed.why?_steps_le (failed : Failed) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (A : Option (Expected n)) :
    why?.steps failed Γ t A ≤ lookupBound Problem.room n failed.terms.height := by
  have h1 := shapeDigit_steps_le t A
  have h2 := roomAfter_le t A
  have h3 := problemKey_steps_le t A
  have h4 := problem?_steps_le Γ t A
  have h5 := FailedTerms.find?_steps_le (p := fun f => f.key == problemKey t A) (p_steps := fun _ => 0) (w := 0)
    (fun _ => Nat.le_refl _) failed.terms (problemKey t A)
  have h6 : ∀ p, problem? Γ t A = some p → _ ∧ find?.steps failed (.pure p) (problemKey t A) ≤
      (4 * p.weight + p.Γ.length + 6) * failed.terms.height + 4 :=
    fun p hp => And.intro (problem?_weight hp) (failed.find?_steps_le (.pure p) (problemKey t A))
  have h7 : ∀ o : Option FailedTerm, Option.isNone.steps o = 1 := fun o => by cases o <;> rfl
  unfold_steps
  dsimp only
  simp only [h7, lookupBound]
  generalize problem? Γ t A = o at h6 ⊢
  generalize failed.terms.height = h at *
  generalize Problem.room = R at *
  have e1 : (n + 45) * R = (n + 34) * R + 11 * R := by rw [← Nat.add_mul]
  have e2 : (4 * R + n + 10) * h = (4 * R + n + 6) * h + 4 * h := by rw [← Nat.add_mul]
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  next p =>
    obtain ⟨⟨h8, h9, h10⟩, h11⟩ := h6 p rfl
    have := Nat.mul_le_mul_right h (show 4 * p.weight + p.Γ.length + 6 ≤ 4 * R + n + 6 by omega)
    omega

/-- Remembering a term takes at most as many steps as looking it up. -/
theorem Failed.add_steps_le (failed : Failed) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (A : Option (Expected n))
    (why : ExtractErr) : add.steps failed Γ t A why ≤ lookupBound Problem.room n failed.terms.height := by
  have h1 := shapeDigit_steps_le t A
  have h3 := problemKey_steps_le t A
  have h4 := problemLater?_steps_le Γ t A
  have h6 := fun l (hl : problemLater? Γ t A = some l) =>
    And.intro (problem?_weight ((problem?_later Γ t A).trans (congrArg (Option.map Thunk.get) hl)))
      (failed.find?_steps_le l (problemKey t A))
  have h5 := fun f => FailedTerms.add_steps_le f failed.terms (problemKey t A)
  have h7 : ∀ o : Option ExtractErr, Option.isSome.steps o = 1 := fun o => by cases o <;> rfl
  unfold_steps
  dsimp only
  simp only [h7, lookupBound]
  generalize problemLater? Γ t A = o at h6 ⊢
  generalize failed.terms.height = h at *
  generalize Problem.room = R at *
  have e1 : (n + 45) * R = (n + 34) * R + 11 * R := by rw [← Nat.add_mul]
  have e2 : (4 * R + n + 10) * h = (4 * R + n + 6) * h + 4 * h := by rw [← Nat.add_mul]
  split
  · omega
  next l =>
    obtain ⟨⟨h8, h9, h10⟩, h11⟩ := h6 l rfl
    generalize l.get = p at *
    have := Nat.mul_le_mul_right h (show 4 * p.weight + p.Γ.length + 6 ≤ 4 * R + n + 6 by omega)
    have := h5 ⟨problemKey t A, l, why⟩
    split <;> omega

/-- Every level of the tree holds a term, so with `m` failed terms the tree has at most `m` levels. The keys have 31
    binary digits, so it is higher than 31 only for terms with the same key. -/
theorem FailedTerms.height_add_le (f : FailedTerm) (t : FailedTerms) : ∀ k, (t.add f k).height ≤ t.height + 1 := by
  induction t with
  | none => intro k; exact Nat.le_refl _
  | node g even odd iheven ihodd =>
      intro k; have := iheven (k / 2); have := ihodd (k / 2)
      unfold add; split <;> simp only [height] <;> omega

end Feijoa.Extract
