import Std.Data.HashMap
/-! The program of examples/finite_maps/Runs.fj as a Lean programmer would write it. -/

def key (n : Nat) : Nat := n * 7368787 % 1073741789

def fill : Nat → Std.HashMap Nat Nat → Std.HashMap Nat Nat
  | 0, m => m
  | k + 1, m => fill k (m.insert (key k) k)

def ask (m : Std.HashMap Nat Nat) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => ask m k (m.getD (key k) 0 + a)

def main (args : List String) : IO Unit := do
  let n := (args.headD "0").toNat!
  IO.println (ask (fill n {}) n 0)
