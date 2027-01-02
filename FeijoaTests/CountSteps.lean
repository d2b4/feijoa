import CountSteps
import Feijoa.Cost.Matcher

/-! `count_steps` counts what a definition does, and refuses what it can't count. -/

namespace FeijoaTests.CountSteps

def len : List Nat → Nat
  | [] => 0
  | _ :: xs => len xs + 1

count_steps len

example (x : Nat) (xs : List Nat) : len.steps (x :: xs) = len.steps xs + 1 := rfl

theorem len_steps_eq (xs : List Nat) : len.steps xs = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons _ _ _ => unfold_steps; use_bounds []; simp only [List.length]; omega

/-! Two calls on the same argument double at each step. -/

def twice : List Nat → Nat
  | [] => 1
  | _ :: xs => twice xs + twice xs

count_steps twice

example : (List.range 11).map (fun n => twice.steps (List.replicate n 0)) =
    [1, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 2047] := by decide

/-! A `let` is counted once, however often it is used. -/

def shared : List Nat → Nat
  | [] => 1
  | _ :: xs => let n := shared xs; n + n

count_steps shared

example (x : Nat) (xs : List Nat) : shared.steps (x :: xs) = shared.steps xs + 1 := rfl

/-! Only the branch that is taken counts, but the arguments of a call count even if it ignores them. -/

def find (p : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs => p x || find p xs

def ignore (_ _ : Nat) : Nat := 0

def wasteful (xs : List Nat) : Nat := ignore (len xs) (len xs)

count_steps find ignore wasteful

example : find.steps (fun _ => true) (fun _ => 5) [1, 2, 3] = 6 := rfl
example : find.steps (fun _ => false) (fun _ => 5) [1, 2, 3] = 19 := rfl
example : wasteful.steps [1, 2, 3] = 10 := rfl

/-! Comparing two characters is part of the call that asks for it, as with numbers. -/

def sameText : List Char → List Char → Bool
  | x :: xs, y :: ys => if x = y then sameText xs ys else false
  | [], [] => true
  | _, _ => false

count_steps sameText

example : sameText.steps ['a', 'b', 'c'] ['a', 'b', 'd'] = 3 := by decide

/-! A function argument comes with its own count, as in `List.map.steps` (`Feijoa/Cost/Lists.lean`). -/

def lens (xss : List (List Nat)) : List Nat := xss.map fun xs => len xs

count_steps lens

example : lens.steps [[1, 2], [], [3]] = 11 := rfl

/-! That also holds for a function that is matched on together with the rest. -/

example : List.any.steps [1, 2, 3] (fun _ => true) (fun _ => 5) = 6 := rfl
example : List.any.steps [1, 2, 3] (fun _ => false) (fun _ => 5) = 19 := rfl

/-! An operation such as `max` uses its arguments twice, but works them out once. -/

def deep (xss : List Nat) : Nat := max (len xss) (len xss)

count_steps deep

example : deep.steps [1, 2] = 7 := rfl

/-! Mutual and well-founded recursion. -/

mutual
def evens : List Nat → List Nat
  | [] => []
  | x :: xs => x :: odds xs
def odds : List Nat → List Nat
  | [] => []
  | _ :: xs => evens xs
end

count_steps evens

example : evens.steps [1, 2, 3] = 4 := rfl

def divisors (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.gcd k (n + 1) + divisors k n

def halvings (n : Nat) : Nat := if n = 0 then 0 else halvings (n / 2) + 1
termination_by n

def digits (n : Nat) : Nat := if n = 0 then 0 else digits (n / 2) + n.log2
termination_by n

/-! A `let` of function type is counted at its calls, so its value must be a `fun`. Otherwise the work of
making it, here `len xs`, would be missing where no branch calls it. -/

def add3 (a b c : Nat) : Nat := a + b + c

def partialLet (xs : List Nat) (b : Bool) : Nat := let h := add3 (len xs) 1; if b then h 2 else 0

count_steps add3

/--
error: count_steps: this `let` works out a function, and a count at its calls would leave that work out. Write its value as a `fun`:
  add3 (len xs) 1
-/
#guard_msgs in count_steps partialLet

def funLet (xs : List Nat) (b : Bool) : Nat :=
  let n := len xs
  let h := fun c => add3 n 1 c
  if b then h 2 else 0

count_steps funLet

example : funLet.steps [1, 2, 3] false = 5 := rfl
example : funLet.steps [1, 2, 3] true = 6 := rfl

/-- error: count_steps: Nat.gcd has no count. Give it one first -/
#guard_msgs in count_steps divisors

/-- error: count_steps: Nat.log2 has no count. Give it one first -/
#guard_msgs in count_steps digits

count_steps halvings

example : halvings.steps 8 = 5 := by simp [halvings.steps]

def countdown (n : Nat) : Nat := if n = 0 then 0 else countdown (n - 1)
termination_by n

count_steps countdown

example : countdown.steps 3 = 4 := by simp [countdown.steps]

/-! A function argument after the `match` may change in a recursion, and its count changes with it. -/

inductive Chain where
  | stop (n : Nat)
  | next (n : Nat) (c : Chain)

def Chain.run : Chain → (Nat → Nat) → Nat
  | .stop n => fun g => g n
  | .next n c => fun g => c.run (fun m => g (m + n))

count_steps Chain.run

-- `g` takes 3 steps, and each link adds one for itself. The addition in the new function is free.
example : Chain.run.steps (.next 1 (.next 2 (.stop 0))) (fun m => m) (fun _ => 3) = 6 := by decide

-- `g` takes as many steps as its argument says, so the count follows what the links add: 3 and 3 more.
example : Chain.run.steps (.next 1 (.next 2 (.stop 0))) (fun m => m) (fun m => m) = 6 := by decide

example : Chain.run.steps (.next 1 (.next 2 (.stop 4))) (fun m => m) (fun m => m) = 10 := by decide

/-! What can't be counted is an error. -/

def callsLen (xs : List Nat) : Nat := (find (fun _ => true) xs).toNat

/-- error: count_steps: Bool.toNat has no count. Give it one first -/
#guard_msgs in count_steps callsLen

structure Box where
  run : Nat → Nat

def runBox (b : Box) : Nat := b.run 0

/--
error: count_steps: the steps of a function that data carries are not known:
  b.run 0
-/
#guard_msgs in count_steps runBox

def twoTimes [Add α] (x : α) : α := x + x

/--
error: count_steps: cannot count
  inst✝.1 x x
-/
#guard_msgs in count_steps twoTimes

/-! The matcher follows one way (`Feijoa/Cost/Matcher.lean`). Here a question of size `n` leads to the two halves of
the rest, and the steps grow with `n`. -/

open Feijoa.Frontend.Surface.Numbered

def halves : Nat → Option (List Nat)
  | 0 => some []
  | n + 1 => some [n / 2, n - n / 2]

example (fuel n : Nat) : follow.steps halves (fun _ => 1) fuel n + 2 ≤ 6 * (2 * n + 1) :=
  follow_steps_le (V := fun _ => True) (rank := (2 * · + 1))
    (fun q _ qs h => ⟨fun _ _ => trivial, by
      cases q <;> cases h
      · exact Nat.zero_lt_one
      · simp only [total]; omega⟩)
    (fun _ _ => Nat.le_refl 1) (fun _ => Nat.succ_pos _) fuel n trivial

#guard follow.steps halves (fun _ => 1) 100 100 ≤ 1206
#guard follow.steps halves (fun _ => 1) 200 200 ≤ 2406

end FeijoaTests.CountSteps
