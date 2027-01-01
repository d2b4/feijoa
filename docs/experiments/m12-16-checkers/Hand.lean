-- The same test, as one would write it in Lean: hash maps that are updated in place. It refuses a hint whose clause has a
-- literal that is true already, where the checker in Feijoa counts that literal as open.
def hand (f : List Cl) (p : List Stp) : String := Id.run do
  let mut db : Std.HashMap Nat Cl := {}
  let mut n := 1
  for c in f do
    db := db.insert n c; n := n + 1
  let mut k := 0
  for s in p do
    match s with
    | .inr l => for i in l do db := db.erase i
    | .inl (i, c, h) =>
      let mut m : Std.HashMap Nat Bool := {}
      for (b, v) in c do m := m.insert v (!b)
      let mut closed := false
      for j in h do
        if closed then break
        match db[j]? with
        | none => return s!"refused {k}"
        | some d =>
          let mut op : Option (Bool × Nat) := none
          let mut bad := false
          for (b, v) in d do
            match m[v]? with
            | none => if op.isSome then bad := true
                      op := some (b, v)
            | some x => if x == b then bad := true
          if bad then return s!"refused {k}"
          match op with
          | none => closed := true
          | some (b, v) => m := m.insert v b
      if !closed then return s!"refused {k}"
      if c.isEmpty then return "accepted"
      db := db.insert i c
    k := k + 1
  return "no empty clause"

-- Shortest paths: the same test, with a hash map for the table and an array of edges
def handShortest (g : List (Nat × (Nat × Nat))) (s t : Nat) (a : Sum Nat Unit) (ns : List Nat) (l : List (Nat × Nat)) : Bool := Id.run do
  let edges := g.toArray
  let mut table : Std.HashMap Nat Nat := {}
  for (v, d) in l do table := table.insert v d
  if table[s]? != some 0 then return false
  for (u, v, w) in edges do
    if let some d := table[u]? then
      match table[v]? with
      | none => return false
      | some e => if e > d + w then return false
  match a with
  | .inr _ => return table[t]?.isNone
  | .inl d =>
    let mut at_ := s
    let mut sum := 0
    for n in ns do
      match edges[n]? with
      | none => return false
      | some (u, v, w) => if u != at_ then return false
                          at_ := v; sum := sum + w
    return at_ == t && sum == d && table[t]? == some d
