import Feijoa.Frontend.Surface.AST
import Feijoa.Frontend.Surface.Struct

/-!
# Equality of Universe Levels in the Author's Text (`Feijoa.Frontend.Surface.Validate.Levels`)

The elaborator emits levels in normal form, so `U (succ 0)` in the source becomes `U 1`. The
validator therefore compares levels by value (#471), with the kernel's decider `Lvl.eqDec`.
`sLvlEqv_iff` (`Validate/LvlSound.lean`) is the specification.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Frontend

/-- The parameter names a surface level mentions. -/
def sLvlNames : SLvl → List Name
  | .nat _ => []
  | .var x => [x]
  | .succ l => sLvlNames l
  | .lmax a b => sLvlNames a ++ sLvlNames b

/-- The position of `x` in `ns` (`ns.length` if absent). -/
def lvlNameIdx (x : Name) : List Name → Nat
  | [] => 0
  | y :: ys => match nameEq x y with
      | true => 0
      | false => lvlNameIdx x ys + 1

/-- A surface level as a core level, with each parameter numbered by its position in `ns`. -/
def sLvlToLvl (ns : List Name) : SLvl → Lvl
  | .nat n => .ofNat n
  | .var x => .lvar (lvlNameIdx x ns)
  | .succ l => .succ (sLvlToLvl ns l)
  | .lmax a b => .lmax (sLvlToLvl ns a) (sLvlToLvl ns b)

/-- Whether two surface levels are equal for every value of their parameters. Levels written the
    same way, the usual case, are recognized without normalizing. -/
def sLvlEqv (a b : SLvl) : Bool :=
  match sLvlEq a b with
  | true => true
  | false =>
      let ns := sLvlNames a ++ sLvlNames b
      Lvl.eqDec (sLvlToLvl ns a) (sLvlToLvl ns b)

/-- Pointwise `sLvlEqv` on level lists of the same length. -/
def sLvlListEqv : List SLvl → List SLvl → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      match sLvlEqv a b with
      | true => sLvlListEqv as bs
      | false => false

end Feijoa.Frontend.Surface
