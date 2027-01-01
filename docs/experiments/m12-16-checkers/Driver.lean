-- Reads a formula and a proof from files, and times a checker. run.py puts a checker and a `main` behind it.

abbrev Cl := List (Bool × Nat)
abbrev Stp := Sum (Nat × (Cl × List Nat)) (List Nat)
def litOf (x : Int) : Bool × Nat := (decide (x > 0), x.natAbs)
def readCnf (p : String) : IO (List Cl) := do
  let ls ← IO.FS.lines p
  let mut o := #[]
  for l in ls do
    if l.startsWith "p" || l.startsWith "c" || l.trimAscii.isEmpty then continue
    o := o.push ((l.splitOn " ").filterMap String.toInt? |>.filter (· != 0) |>.map litOf)
  return o.toList
def readLrat (p : String) : IO (List Stp) := do
  let ls ← IO.FS.lines p
  let mut o : Array Stp := #[]
  for l in ls do
    let t := l.splitOn " "
    match t with
    | _ :: "d" :: r => o := o.push (.inr (r.filterMap String.toNat? |>.filter (· != 0)))
    | i :: r =>
      let xs := r.filterMap String.toInt?
      let c := xs.takeWhile (· != 0)
      let h := (xs.drop (c.length + 1)).filter (· != 0)
      o := o.push (.inl (i.toNat!, (c.map litOf, h.map Int.natAbs)))
    | _ => pure ()
  return o.toList
def timed {α} [ToString α] (args : List String) (f : List Cl → List Stp → α) : IO UInt32 := do
  let c ← readCnf args[0]!; let p ← readLrat args[1]!
  let t0 ← IO.monoMsNow
  let r ← (IO.lazyPure (fun _ => f c p))
  let said := s!"{r}"
  let t1 ← IO.monoMsNow
  IO.println s!"{said} {t1 - t0} ms"
  return 0

-- The same for shortest paths. The file has the numbers of the edges, the question, the walk and the table, a line each.
def triples : List Nat → List (Nat × (Nat × Nat))
  | u :: v :: w :: l => (u, (v, w)) :: triples l
  | _ => []
def pairs : List Nat → List (Nat × Nat)
  | u :: v :: l => (u, v) :: pairs l
  | _ => []
def timedShortest {α} [ToString α] (args : List String)
    (f : List (Nat × (Nat × Nat)) → Nat → Nat → (Sum Nat Unit) → List Nat → List (Nat × Nat) → α) : IO UInt32 := do
  let l := (← IO.FS.lines args[0]!).map fun l => (l.splitOn " ").filterMap String.toNat?
  let g := triples l[0]!; let q := l[1]!; let p := pairs l[3]!
  IO.eprintln s!"{g.length} edges"
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure (fun _ => f g q[0]! q[1]! (.inl q[2]!) l[2]! p)
  let said := s!"{r}"
  let t1 ← IO.monoMsNow
  IO.println s!"{said} {t1 - t0} ms"
  return 0
