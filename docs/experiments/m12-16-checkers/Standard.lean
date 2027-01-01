-- The checker that Lean's own tactic `bv_decide` uses, which is proved right in Lean
open Std.Sat Std.Tactic.BVDecide LRAT
def main (a : List String) : IO UInt32 := do
  let c ← readCnf a[0]!
  let f : CNF Nat := c.foldl (fun f d => f.add (.ofLiterals (d.map (fun (b, v) => (v - 1, b))))) .empty
  let p ← loadLRATProof a[1]!
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure (fun _ => check p f)
  let said := s!"{r}"
  let t1 ← IO.monoMsNow
  IO.println s!"{said} {t1 - t0} ms"
  return 0
