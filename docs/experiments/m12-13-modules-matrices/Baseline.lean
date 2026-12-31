/-! The product of two matrices written by hand in Lean, for comparison with `rows_product` of
`lib/Programs/MatrixProduct.fj`: in the same way with lists, by the columns of the second matrix, which are
made first, and with arrays. `run.py` compiles and runs it. -/

def addScaled (r : Nat) : List Nat → List Nat → List Nat
  | x :: bs, a :: as => (a + r * x) :: addScaled r bs as
  | _, _ => []

def rowProduct : List Nat → List (List Nat) → List Nat → List Nat
  | x :: r, b :: B, acc => rowProduct r B (addScaled x b acc)
  | _, _, acc => acc

def dot : List Nat → List Nat → Nat → Nat
  | x :: r, y :: c, a => dot r c (a + x * y)
  | _, _, a => a

def mat (n s : Nat) : List (List Nat) := (List.range n).map fun i => (List.range n).map fun j => (i*7+j*13+s) % 100

def consEach : List Nat → List (List Nat) → List (List Nat)
  | x :: bs, c :: cs => (x :: c) :: consEach bs cs
  | _, _ => []

def cols (B : List (List Nat)) (n : Nat) : List (List Nat) := B.foldr consEach (List.replicate n [])

def amul (n : Nat) (A B : Array (Array Nat)) : Array (Array Nat) := Id.run do
  let mut out := #[]
  for i in [0:n] do
    let mut row := #[]
    for j in [0:n] do
      let mut s := 0
      for l in [0:n] do s := s + A[i]![l]! * B[l]![j]!
      row := row.push s
    out := out.push row
  return out

/-- Prints how long `f` takes, without making the matrices. -/
def time (nm : String) (f : Unit → Nat) : IO Unit := do
  let start ← IO.monoMsNow
  let sum := f ()
  IO.println s!"  {nm}: sum of the entries {sum}"
  let stop ← IO.monoMsNow
  IO.println s!"    {stop - start} ms"

def main : IO Unit := do
  for n in [100, 200, 400] do
    let A := mat n 1; let B := mat n 5
    IO.println s!"{n} by {n}, sum of the entries of both {(A.map List.sum).sum + (B.map List.sum).sum}"
    time "lists same way" fun _ => ((A.map fun r => rowProduct r B (List.replicate n 0)).map List.sum).sum
    time "lists by columns" fun _ =>
      let C := cols B n
      ((A.map fun r => C.map fun c => dot r c 0).map List.sum).sum
    let A' := (A.map List.toArray).toArray; let B' := (B.map List.toArray).toArray
    time "arrays" fun _ => ((amul n A' B').map Array.sum).sum
