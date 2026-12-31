import Std.Data.TreeMap
/-! The programs of examples/ordered_maps/Runs.fj as a Lean programmer would write them. -/

abbrev M := Std.TreeMap Nat Nat

def key (n : Nat) : Nat := n * 7368787 % 1073741789

def fill (at' : Nat → Nat) : Nat → M → M
  | 0, m => m
  | k + 1, m => fill at' k (m.insert (at' k) k)

def ask (at' : Nat → Nat) (m : M) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => ask at' m k (m.getD (at' k) 0 + a)

def erase : Nat → M → M
  | 0, m => m
  | k + 1, m => erase k (m.erase (key k))

def near (m : M) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => near m k (match m.getEntryLT? (key k), m.getEntryGT? (key k) with
      | some e, some g => e.2 + g.2 + a
      | some e, none => e.2 + a
      | none, _ => a)

def main (args : List String) : IO Unit := do
  let n := (args.getD 1 "0").toNat!
  let up := fun k => n - k
  IO.println <| match args.headD "" with
    | "with_tree" => ask key (fill key n {}) n 0
    | "tree_up" => ask up (fill up n {}) n 0
    | "tree_drop" => (erase n (fill key (n + n) {})).size
    | _ => near (fill key n {}) n 0
