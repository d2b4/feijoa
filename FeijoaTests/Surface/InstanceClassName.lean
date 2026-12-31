import FeijoaTests.Surface.Base

/-! # An instance slot is filled only by a candidate of its class, by name (issue #407)

Structures are transparent `Sigma`s, so two classes with one field layout are convertible, and a
hypothesis of one unified with a slot of the other up to conversion (ADR-19 rule 6). The search
then filled a method of `IsJoinSL` with an `IsMeetSL` hypothesis, and an `IsLat` hypothesis gave
two candidates for an `IsJoinSL` slot. The search now keeps only candidates whose type is headed
by the slot's class (`instOfClass`). Each case marked "before" had the stated other verdict on
`main` at `a65c856`; the controls had the same verdict there. Not changed here: a slot that
unification fixes before the search reaches it (#398's route) is still admitted with a hypothesis
of another class of the same layout, and the validator's `Numbered.InstFill` admits a fill by its shape,
leaving its type to the kernel. -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

/-- The verdict on module `name` with source `src`: `ok`, the instance error, or where else it
    failed. -/
private def clsCode (name src : String) : String :=
  match hygFile name src with
  | .ok _ => "ok"
  | .error (.elabErr (.instanceNotFound ..)) => "INSTANCE_NOT_FOUND"
  | .error (.elabErr (.instanceAmbiguous ..)) => "INSTANCE_AMBIGUOUS"
  | .error (.elabErr _) => "elab"
  | .error (.certErr (.coreErr _)) | .error (.falseEq ..) => "kernel"
  | .error (.certErr (.valErr _)) => "validator"
  | .error (.parseOrGraph _) => "parse"

/-! ## Two semilattice classes of one layout (the issue's `probe` and `islattice_dual`) -/

private def latPrelude : String :=
  "module ClsLat\n\
   structure IsMeetSL {A : U 0} (meet : A -> A -> A) : U 0 where\n\
     meet_comm : Pi (x y : A) -> meet x y = meet y x;\n\
     meet_pt : A\n\
   end\n\
   structure IsJoinSL {A : U 0} (join : A -> A -> A) : U 0 where\n\
     join_comm : Pi (x y : A) -> join x y = join y x;\n\
     join_pt : A\n\
   end\n\
   structure IsLat {A : U 0} (meet : A -> A -> A) (join : A -> A -> A) : U 0 where\n\
     lat_meet : IsMeetSL meet;\n\
     lat_join : IsJoinSL join\n\
   end\n\
   structure IsCo {A : U 0} (op : A -> A -> A) : U 0 where\n\
     co_comm : Pi (x y : A) -> op x y = op y x;\n\
     co_pt : A\n\
   end\n\
   instance def meetOfCo {A : U 0} {op : A -> A -> A} [C : IsCo op] : IsMeetSL op := C\n"

private def latCode (body : String) : String := clsCode "ClsLat" (latPrelude ++ body)

-- The issue's `probe`: only an `IsMeetSL` is in scope (before: `ok`, filled with `M`).
#guard latCode "def probe {A : U 0} {meet : A -> A -> A} [M : IsMeetSL meet] (x y : A) :\n\
    meet x y = meet y x := join_comm x y\n" == "INSTANCE_NOT_FOUND"
-- The same in a statement, where the slot's class is all that tells the candidates apart.
#guard latCode "def st {A : U 0} {meet : A -> A -> A} [M : IsMeetSL meet] : A := join_pt\n" ==
  "INSTANCE_NOT_FOUND"
-- `islattice_dual`'s `join_set`: a field that does not mention the operation, under `IsLat`
-- (before: `INSTANCE_AMBIGUOUS` between `L.lat_meet` and `L.lat_join`). The statement holds
-- only with the fill `L.lat_join`: the two points are different projections of `L`.
#guard latCode "def dual {A : U 0} {meet join : A -> A -> A} [L : IsLat meet join] :\n\
    join_pt = L.lat_join.join_pt := <i> L.lat_join.join_pt\n" == "ok"
#guard latCode "def dualM {A : U 0} {meet join : A -> A -> A} [L : IsLat meet join] :\n\
    meet_pt = L.lat_meet.meet_pt := <i> L.lat_meet.meet_pt\n" == "ok"
-- A hypothesis of a third class of the layout is no candidate (before: `ok`, filled with `C`);
-- the declared instance `meetOfCo` gives an `IsMeetSL`, not an `IsJoinSL`.
#guard latCode "def co {A : U 0} {op : A -> A -> A} [C : IsCo op] (x y : A) :\n\
    op x y = op y x := join_comm x y\n" == "INSTANCE_NOT_FOUND"
-- Controls: the slot's own class, from a hypothesis, a parent projection and tier 3.
#guard latCode "def c1 {A : U 0} {meet : A -> A -> A} [M : IsMeetSL meet] (x y : A) :\n\
    meet x y = meet y x := meet_comm x y\n" == "ok"
#guard latCode "def c2 {A : U 0} {meet join : A -> A -> A} [L : IsLat meet join] (x y : A) :\n\
    join x y = join y x := join_comm x y\n" == "ok"
#guard latCode "def c3 {A : U 0} {op : A -> A -> A} [C : IsCo op] (x y : A) :\n\
    op x y = op y x := meet_comm x y\n" == "ok"
-- Control: an explicit `{{e}}` is the author's choice; the kernel checks its type up to
-- conversion, and the validator's `consExp` admits it.
#guard latCode "def c4 {A : U 0} {meet : A -> A -> A} [M : IsMeetSL meet] (x y : A) :\n\
    meet x y = meet y x := join_comm {{M}} x y\n" == "ok"

end Feijoa.Surface.Tests
