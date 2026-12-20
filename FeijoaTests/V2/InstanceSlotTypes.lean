import FeijoaTests.V2.Base

/-! # Instance slots that unification solves determine their class parameters (issue #398)

A projection unfolds to a projection of the structure value alone, so unifying `Two.af ?n ?s` with
`Two.af zero T` solves the slot `?s := T` and leaves the class parameter `?n` open, which the issue
reports as `UNSOLVED_META` (or `UNSOLVED_LEVEL_META`). The resolver now unifies the type of such a
slot with its fill's type (`typeSolvedInstSlots`). Every `ok` check below that is not marked as a
control failed before the fix; the controls passed. The issue's cases use methods; these are their stage-1 forms,
with a `def` over an instance binder in place of each method. -/

namespace Feijoa.V2.Tests

open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

/-- The verdict on module `name` with source `src`: `ok`, the elaborator error the issue is about,
    or where else it failed. -/
private def slotTyCode (name src : String) : String :=
  match hygFile name src with
  | .ok _ => "ok"
  | .error (.elabErr (.unsolvedMeta ..)) => "UNSOLVED_META"
  | .error (.elabErr (.unsolvedLvlMeta ..)) => "UNSOLVED_LEVEL_META"
  | .error (.elabErr _) => "elab"
  | .error (.certErr (.v1Err _)) => "kernel"
  | .error (.certErr (.valErr _)) => "validator"
  | .error (.parseOrGraph _) => "parse"

/-! ## `Two` and `getA` (the issue's stage-1 case) -/

private def twoPrelude : String :=
  "module SlotTwo\n\
   structure Two (n : Nat) : U 0 where af : Nat; bf : af = af end\n\
   def getA {n : Nat} [T : Two n] : Nat := T.af\n\
   def rfl {A : U 0} {x : A} : x = x := <i> x\n"

private def twoCode (body : String) : String := slotTyCode "SlotTwo" (twoPrelude ++ body)

#guard twoCode "def u [T : Two zero] : getA = getA := T.bf\n" == "ok"
#guard twoCode "def u [T : Two zero] : getA = getA := rfl\n" == "ok"
#guard twoCode "def u {m : Nat} [T : Two (succ m)] : getA = getA := T.bf\n" == "ok"
-- Controls that checked before the fix.
#guard twoCode "def u [T : Two zero] : getA {{T}} = getA {{T}} := T.bf\n" == "ok"
#guard twoCode "def u [T : Two zero] : getA = getA := <i> getA\n" == "ok"
#guard twoCode "def u [T : Two zero] : Nat := getA\n" == "ok"

/-! ## `Pt`: a class parameter that only some fields mention -/

private def ptPrelude : String :=
  "module SlotPt\n\
   structure Pt (A : U 0) : U 0 where pt : A; pt_n : Nat; pt_eq : pt_n = pt_n; pt_self : pt = pt end\n\
   def ptN {A : U 0} [P : Pt A] : Nat := P.pt_n\n\
   def ptEq {A : U 0} [P : Pt A] : P.pt_n = P.pt_n := P.pt_eq\n\
   def ptSelf {A : U 0} [P : Pt A] : P.pt = P.pt := P.pt_self\n\
   def rfl {A : U 0} {x : A} : x = x := <i> x\n"

private def ptCode (body : String) : String := slotTyCode "SlotPt" (ptPrelude ++ body)

-- The issue's `pt_n = pt_n` with `pt_eq`, `P.pt_eq` and `refl`, and `P.pt_n = P.pt_n` with `pt_eq`.
#guard ptCode "def a [P : Pt Nat] : ptN = ptN := ptEq\n" == "ok"
#guard ptCode "def a [P : Pt Nat] : ptN = ptN := P.pt_eq\n" == "ok"
#guard ptCode "def a [P : Pt Nat] : ptN = ptN := rfl\n" == "ok"
#guard ptCode "def a [P : Pt Nat] : P.pt_n = P.pt_n := ptEq\n" == "ok"
#guard ptCode "def a {A : U 0} [P : Pt A] : ptN = ptN := P.pt_eq\n" == "ok"
-- Controls that checked before the fix.
#guard ptCode "def a [P : Pt Nat] : P.pt = P.pt := ptSelf\n" == "ok"
#guard ptCode "def a [P : Pt Nat] : Nat := ptN\n" == "ok"
#guard ptCode "def a [P : Pt Nat] : ptN {{P}} = ptN {{P}} := ptEq {{P}}\n" == "ok"
#guard ptCode "def a [P : Pt Nat] : P.pt_n = P.pt_n := P.pt_eq\n" == "ok"

/-! ## `Pt` with methods (the issue's eight lines)

The same cases with `Pt`'s fields as methods (ADR-19 stage 2) in place of the `def`s above. The
issue reports the first four as `UNSOLVED_META`; the last four are its controls. The `Lub` method
lines against `lib/OrderTheory/LeastUpperBounds.fj` are in `tests/extraction.sh`. -/

private def ptMethPrelude : String :=
  "module SlotPtMeth\n\
   structure Pt (A : U 0) : U 0 where pt : A; pt_n : Nat; pt_eq : pt_n = pt_n; pt_self : pt = pt end\n\
   def refl {A : U 0} {x : A} : x = x := <i> x\n"

private def ptMethCode (body : String) : String := slotTyCode "SlotPtMeth" (ptMethPrelude ++ body)

#guard ptMethCode "def a [P : Pt Nat] : pt_n = pt_n := pt_eq\n" == "ok"
#guard ptMethCode "def a [P : Pt Nat] : pt_n = pt_n := P.pt_eq\n" == "ok"
#guard ptMethCode "def a [P : Pt Nat] : pt_n = pt_n := refl\n" == "ok"
#guard ptMethCode "def a [P : Pt Nat] : P.pt_n = P.pt_n := pt_eq\n" == "ok"
-- Controls that checked before the fix.
#guard ptMethCode "def a [P : Pt Nat] : pt = pt := pt_self\n" == "ok"
#guard ptMethCode "def a [P : Pt Nat] : Nat := pt_n\n" == "ok"
#guard ptMethCode "def a [P : Pt Nat] : pt_n {{P}} = pt_n {{P}} := pt_eq {{P}}\n" == "ok"
#guard ptMethCode "def a [P : Pt Nat] : P.pt_n = P.pt_n := P.pt_eq\n" == "ok"

/-! ## `Lub`: universe-polymorphic, under section variables

`lib/OrderTheory/LeastUpperBounds.fj`'s `Lub`, with `is_ub` for its `is_least_upperbound`. The
element mentions neither `R` nor `D`. -/

private def lubPrelude : String :=
  "module SlotLub\n\
   def is_ub.{u, v, w} {X : U u} (R : X -> X -> U v) {I : U w} (D : I -> X) (x : X) : U (max v w) :=\n\
     Pi (i : I) -> R (D i) x\n\
   structure Lub.{u, v, w} {X : U u} (R : X -> X -> U v) {I : U w} (D : I -> X) :\n\
       U (max u (max v w)) where\n\
     lub_element : X;\n\
     lub_property : is_ub.{u, v, w} R D lub_element\n\
   end\n\
   def rfl.{u} {A : U u} {x : A} : x = x := <i> x\n\
   section S\n\
     universe u v w\n\
     variable {X : U u} {R : X -> X -> U v} {I : U w} {D : I -> X} [L : Lub.{u, v, w} R D]\n\
     include L\n\
     def lubEl : X := L.lub_element\n\
     def lubProp : is_ub.{u, v, w} R D (lubEl.{u, v, w} {{L}}) := L.lub_property\n"

private def lubCode (body : String) : String :=
  slotTyCode "SlotLub" (lubPrelude ++ body ++ "end S\n")

#guard lubCode "def b : is_ub.{u, v, w} R D lubEl.{u, v, w} := L.lub_property\n" == "ok"
#guard lubCode "def b : is_ub.{u, v, w} R D lubEl.{u, v, w} := lubProp.{u, v, w} {{L}}\n" == "ok"
#guard lubCode "def b : lubEl.{u, v, w} = lubEl.{u, v, w} := rfl.{u}\n" == "ok"
#guard lubCode "def b : is_ub.{u, v, w} R D lubEl.{u, v, w} := lubProp.{u, v, w}\n" == "ok"
-- The level arguments left to unification as well (the issue's `UNSOLVED_LEVEL_META` case).
#guard lubCode "def b : is_ub.{u, v, w} R D lubEl := lubProp\n" == "ok"
-- Controls that checked before the fix.
#guard lubCode "" == "ok"
#guard lubCode "def b : is_ub.{u, v, w} R D L.lub_element := L.lub_property\n" == "ok"

/-! ## The slot's type is still checked

When the class parameter matters to the structure's type, a slot that unification solves with a
hypothesis of another parameter is rejected, by the kernel as before the fix. When it does not
(`Two`'s `n` above occurs in no field), the types are equal and the fill is well typed. -/

private def twoNPrelude : String :=
  "module SlotTwoN\n\
   structure TwoN (n : Nat) : U 0 where af : Nat; bf : af = af; cf : n = n end\n\
   def getA {n : Nat} [T : TwoN n] : Nat := T.af\n\
   def getZ [T : TwoN zero] : Nat := getA\n"

#guard slotTyCode "SlotTwoN" (twoNPrelude ++ "def u [T : TwoN zero] : getZ = getZ := T.bf\n") == "ok"
#guard slotTyCode "SlotTwoN" (twoNPrelude ++ "def bad [T : TwoN (succ zero)] : getZ = getZ := T.bf\n") ==
  "kernel"

end Feijoa.V2.Tests
