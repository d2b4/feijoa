import FeijoaTests.Surface.Base

/-! # Implicit and instance parameters after the last explicit argument (issue #408)

A call that stopped at a global's last explicit argument did not receive the implicit or instance
arguments declared after it, so the kernel got a function where the author meant its value
(`TYPE_MISMATCH`, or `SURFACE_STMT_MISMATCH` in a statement). The application case of `elabSurfaceTerm` now
inserts them, as it does for a head, unless the expected type is itself an implicit or instance
`Pi`. Every `ok` check below that is not marked as a control failed on `a65c856`; the controls
passed there. -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

/-- The verdict on module `name` with source `src`: `ok`, the elaborator error at stake, or the
    stage that rejected it. -/
private def trailCode (name src : String) : String :=
  match hygFile name src with
  | .ok _ => "ok"
  | .error (.elabErr (.unsolvedMeta ..)) => "UNSOLVED_META"
  | .error (.elabErr (.instanceNotFound ..)) => "INSTANCE_NOT_FOUND"
  | .error (.elabErr (.misplacedInstArg ..)) => "MISPLACED_INST_ARG"
  | .error (.elabErr _) => "elab"
  | .error (.certErr (.coreErr _)) | .error (.falseEq ..) => "kernel"
  | .error (.certErr (.valErr _)) => "validator"
  | .error (.parseOrGraph _) => "parse"

private def trailPrelude : String :=
  "module Trail\n\
   structure Pt (A : U 0) : U 0 where pt : A; pt_n : Nat; pt_eq : pt_n = pt_n; pt_self : pt = pt end\n\
   def ptNOf {A : U 0} (x : A) [P : Pt A] : Nat := P.pt_n\n\
   def ptAt (A : U 0) [P : Pt A] : A := P.pt\n\
   def mk (n : Nat) {m : Nat} : m = m := <i> m\n\
   def k (A : U 0) {n : Nat} : Nat := zero\n\
   def two (x : Nat) [P : Pt Nat] (y : Nat) : Nat := P.pt_n\n\
   def ptNFirst {A : U 0} [P : Pt A] (x : A) : Nat := P.pt_n\n\
   def ptN2 {A : U 0} (x : A) [P : Pt A] [Q : Pt Nat] : Nat := Q.pt_n\n\
   def ptNMid {A : U 0} (x : A) [P : Pt A] (y : Nat) [Q : Pt Nat] : Nat := Q.pt_n\n"

private def trail (body : String) : String := trailCode "Trail" (trailPrelude ++ body)

/-! ## The issue's four rows -/

#guard trail "def a [P : Pt Nat] : Nat := ptNOf zero\n" == "ok"
#guard trail "def a [P : Pt Nat] : Nat := succ (ptNOf zero)\n" == "ok"
#guard trail "def a [P : Pt Nat] : ptAt Nat = pt := <i> pt\n" == "ok"
#guard trail "def a : Path Nat zero zero := mk zero\n" == "ok"

/-! ## Controls that checked before the fix -/

#guard trail "def a [P : Pt Nat] : Nat := ptNOf zero {{P}}\n" == "ok"
#guard trail "def a [P : Pt Nat] : Nat := @ptNOf Nat zero P\n" == "ok"
#guard trail "def a : Path Nat zero zero := @mk zero zero\n" == "ok"
#guard trail "def a [P : Pt Nat] : Nat := ptNFirst zero\n" == "ok"
#guard trail "def a [P : Pt Nat] : Nat := two zero zero\n" == "ok"
-- An expected implicit `Pi` takes the function itself: nothing is inserted.
#guard trail "def b : Pi {m : Nat} -> m = m := mk zero\n" == "ok"

/-! ## `{{e}}` after an application

The head `ptN2 zero` of `ptN2 zero {{P}}` stops before the instance binder `{{P}}` fills; the
slot after it is then inserted. -/

#guard trail "def a [P : Pt Nat] : Nat := ptN2 zero {{P}}\n" == "ok"
#guard trail "def a [P : Pt Nat] : Nat := ptNMid zero {{P}} zero\n" == "ok"
#guard trail "def a [P : Pt Nat] : Nat := ptNMid zero zero\n" == "ok"
-- `@f` takes every argument plainly, so `{{e}}` after it stays an error.
#guard trail "def a [P : Pt Nat] : Nat := @ptNOf Nat zero {{P}}\n" == "MISPLACED_INST_ARG"

/-! ## Negative controls: each fails for its stated reason -/

-- A trailing instance slot with no candidate (`TYPE_MISMATCH` before the fix).
#guard trail "def a : Nat := ptNOf zero\n" == "INSTANCE_NOT_FOUND"
-- A trailing implicit that nothing determines (`TYPE_MISMATCH` before the fix).
#guard trail "def a : Nat := k Nat\n" == "UNSOLVED_META"

end Feijoa.Surface.Tests
