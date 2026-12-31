import Std.Data.HashMap
import Init.Data.Queue
/-! The long day of examples/services/Runs.fj as a Lean programmer would write it: arrays of bytes, a hash map and a queue. -/

def key (n : Nat) : Nat := n * 7368787 % 1073741789

partial def putNum (n : Nat) (o : ByteArray) : ByteArray :=
  if n < 128 then o.push n.toUInt8 else putNum (n / 128) (o.push (128 + n % 128).toUInt8)

partial def getNum (b : ByteArray) (i : Nat) (shift : Nat := 0) (acc : Nat := 0) : Nat × Nat :=
  let d := (b.get! i).toNat
  if d < 128 then (acc + d <<< shift, i + 1) else getNum b (i + 1) (shift + 7) (acc + (d - 128) <<< shift)

def frame (o m : ByteArray) : ByteArray :=
  ((o.push (m.size / 256).toUInt8).push (m.size % 256).toUInt8) ++ m

def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩

def day (n : Nat) : ByteArray := Id.run do
  let mut o := ByteArray.empty
  for k in [0:n] do o := frame o (putNum k (putNum (key k) (bytes [0])))
  for k in [0:n] do
    o := frame o (bytes [1, 0])
    o := frame o (putNum (key k) (bytes [1, 1, 1, 1]))
    o := frame o (putNum (key k) (bytes [1, 1, 0]))
  return o

structure St where
  jobs : Std.HashMap Nat (Bool × Nat) := {}
  waiting : Std.Queue Nat := .empty

partial def serve (b : ByteArray) (i : Nat) (s : St) (o : ByteArray) : ByteArray :=
  if i ≥ b.size then o else
  let next := i + 2 + (b.get! i).toNat * 256 + (b.get! (i + 1)).toNat
  let i := i + 2
  let yes := fun (o : ByteArray) => (o.push 1).push 0
  let no := fun (o : ByteArray) => ((o.push 1).push 1).push 0
  if b.get! i == 0 then
    let (n, j) := getNum b (i + 1)
    let (v, _) := getNum b j
    if s.jobs.contains n then serve b next s (no o)
    else serve b next { jobs := s.jobs.insert n (false, v), waiting := s.waiting.enqueue n } (yes o)
  else if b.get! (i + 1) == 0 then
    match s.waiting.dequeue? with
    | none => serve b next s (no o)
    | some (n, q) =>
        let v := (s.jobs.getD n (false, 0)).2
        serve b next { jobs := s.jobs.insert n (true, v), waiting := q } (putNum v (putNum n (o.push 0)))
  else if b.get! (i + 2) == 0 then
    let (n, _) := getNum b (i + 3)
    match s.jobs[n]? with
    | some (true, _) => serve b next { s with jobs := s.jobs.erase n } (yes o)
    | _ => serve b next s (no o)
  else
    let (n, _) := getNum b (i + 4)
    match s.jobs[n]? with
    | some (_, v) => serve b next s (putNum v (putNum n (o.push 0)))
    | none => serve b next s (no o)

def main (args : List String) : IO Unit := do
  IO.println (serve (day (args.headD "0").toNat!) 0 {} ByteArray.empty).size
