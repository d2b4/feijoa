import CountSteps
import Ask -- beside this file
import Feijoa.Frontend.Surface.Validate.Numbered

open Feijoa.Frontend Feijoa.Frontend.Surface Feijoa.Frontend.Surface.Numbered Feijoa.Cost

/-! `checkBody.steps` counts the comparisons that the matcher makes for the body of a declaration. `List.any` and `List.all` stop at the first
answer that decides. `ways` and `bodyWays`, which only list the comparisons to make, count as nothing here. -/

def List.any.steps {α} (l : List α) (p : α → Bool) (s : α → Nat) : Nat := match l with
  | [] => 0 | x :: xs => s x + if p x then 0 else List.any.steps xs p s
def List.all.steps {α} (l : List α) (p : α → Bool) (s : α → Nat) : Nat := match l with
  | [] => 0 | x :: xs => s x + if p x then List.all.steps xs p s else 0
def Feijoa.Frontend.Surface.Numbered.ways.steps (_ : Globals) (_ : Numbered.Ctx) (_ : SurfaceExpr) (_ : ETm) : Nat := 0
def Feijoa.Frontend.Surface.Numbered.bodyWays.steps (_ : At) (_ : SurfaceExpr) (_ : ETm) : Nat := 0

count_steps Feijoa.Frontend.Surface.Numbered.check
count_steps Feijoa.Frontend.Surface.Numbered.checkBody

-- For running only: `SurfaceExpr` has a test for equality, and no `DecidableEq`.
unsafe def eqImpl (a b : SurfaceExpr) : Decidable (a = b) :=
  if SurfaceExpr.beq a b then isTrue lcProof else isFalse lcProof
@[implemented_by eqImpl] opaque eqDec (a b : SurfaceExpr) : Decidable (a = b) := Classical.propDecidable _
instance : DecidableEq SurfaceExpr := eqDec
deriving instance DecidableEq for Entry
deriving instance DecidableEq for Numbered.Ctx
deriving instance DecidableEq for SurfaceParam
deriving instance DecidableEq for At
instance : DecidableEq Goal := inferInstanceAs (DecidableEq (Numbered.Ctx × SurfaceExpr × ETm))

def G : Globals := { self := "f".toList, lvls := [], mod := ["M".toList], specs := [], env := [] }

/-- The questions of the matcher: is this the body of a declaration, or is it a term inside one? -/
abbrev Question := (At × SurfaceExpr × ETm) ⊕ Goal
def next : Question → List (List Question)
  | .inl (a, e, t) => (bodyWays a e t).map fun w => w.1.map .inr ++ w.2.toList.map .inl
  | .inr (c, e, t) => (ways G c e t).map fun gs => gs.map .inr

/-- The same questions when core says which `let` it keeps. The mark of a kept `let` is the name of its function here, and the
variable of the `let` stands for its size, because no two are the same in these cases. Another `let` can then only be put in. -/
def marked (q : Question) : List (List Question) :=
  let (e, t) := match q with | .inl (_, e, t) => (e, t) | .inr (_, e, t) => (e, t)
  let other := match e, t with
    | .letIn x _ _ _, .binOp .app (.lam m _ _) _ => m != "_".toList && m != x
    | _, _ => false
  let core : Question → ETm | .inl (_, _, t) => t | .inr (_, _, t) => t
  if other then (next q).filter (·.all fun p => decide (core p = t)) else next q

/-- An untrusted search that writes a record. It works backwards from the table of `solve`. -/
partial def write (T : Ask.Tab Question) (q : Question) : Option Ask.Record :=
  let good (p : Question) := T.seen.lookup p == some true
  match (next q).findIdx? (·.all good) with
  | none => none
  | some i => ((next q)[i]!.mapM (write T)).map (.take i)

partial def Ask.Record.size : Ask.Record → Nat | .take _ rs => 1 + (rs.map size).sum

/-- The answer, and the comparisons made: by the matcher of today, by the search with a table, with a table and marks,
and with a record. -/
def run (e : SurfaceExpr) (t : ETm) : List (Bool × Nat) :=
  let a : At := { c := {}, left := [] }
  let r := Ask.solve next (fun _ => 1) 500 (.inl (a, e, t)) {}
  let m := Ask.solve marked (fun _ => 1) 500 (.inl (a, e, t)) {}
  let w := write r.2 (.inl (a, e, t))
  [(checkBody G 500 a e t, checkBody.steps G 500 a e t), (r.1, r.2.work), (m.1, m.2.work),
   match w with | none => (false, 0) | some w => (Ask.follow next w (.inl (a, e, t)), w.size)]

/-! Case 1 (#668): `true` under `k` annotations against `false` under `k` annotations. Refused. -/
def annS (b : SurfaceExpr) : Nat → SurfaceExpr | 0 => b | n + 1 => .binOp .ann (annS b n) (.leaf .bool)
def annC (b : ETm) : Nat → ETm | 0 => b | n + 1 => .binOp .ann (annC b n) (.leaf .bool)
#eval [2, 4, 6, 8, 10].map fun k => (k, run (annS (.leaf .true) k) (annC (.leaf .false) k))
#eval [2, 4, 6, 8, 10].map fun k => (k, run (annS (.leaf .true) k) (annC (.leaf .true) k))

/-! Case 2 (#673): `let x1 := 0 in let y1 := 0 in ... (x1, (y1, ...))`, with `2k` `let`s. Core put each `x` in and
kept each `y`. Accepted. -/
def nm (c : Char) (i : Nat) : Name := (c.toString ++ toString i).toList
def pairS (a b : SurfaceExpr) : SurfaceExpr := .binOp .pair a b
def bodyS : Nat → SurfaceExpr
  | 0 => .leaf .tt | n + 1 => pairS (.var (nm 'x' (n + 1)) none) (pairS (.var (nm 'y' (n + 1)) none) (bodyS n))
def letsS (k : Nat) : Nat → SurfaceExpr
  | 0 => bodyS k
  | n + 1 => .letIn (nm 'x' (k - n)) none (.leaf .zero) (.letIn (nm 'y' (k - n)) none (.leaf .zero) (letsS k n))
def bodyC (k : Nat) : Nat → ETm
  | 0 => .leaf .tt | n + 1 => .binOp .pair (.leaf .zero) (.binOp .pair (.lvar (k - (n + 1))) (bodyC k n))
def redexes (k : Nat) (b : ETm) : Nat → ETm
  | 0 => b | n + 1 => .binOp .app (.lam (nm 'y' (k - n)) (.leaf .nat) (redexes k b n)) (.leaf .zero)
#eval [1, 2, 3, 4, 5].map fun k => (k, run (letsS k k) (redexes k (bodyC k k) k))

/-! Case 3: `let x1 := (x0, x0) in let x2 := (x1, x1) in ... xk`, with each `let` put in. Core has `2 ^ k` leaves. -/
def dblS (k : Nat) : Nat → SurfaceExpr
  | 0 => .var (nm 'x' k) none
  | n + 1 => let x := .var (nm 'x' (k - n - 1)) none; .letIn (nm 'x' (k - n)) none (pairS x x) (dblS k n)
def dblC : Nat → ETm | 0 => .leaf .zero | n + 1 => .binOp .pair (dblC n) (dblC n)
#eval [2, 4, 6].map fun k => (k, run (.letIn (nm 'x' 0) none (.leaf .zero) (dblS k k)) (dblC k))
