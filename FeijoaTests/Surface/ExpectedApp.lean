import FeijoaTests.Surface.Base

/-! # The expected type of an application fixes its implicit arguments first (issue #432)

An explicit argument was checked before the expected type of the whole application was consulted,
so an implicit argument that only that type fixes was still a metavariable while the argument was
checked: `inl a` against it failed with `NOT_SUM`, and a pair against it was synthesized
non-dependently and refused by the kernel (`TYPE_MISMATCH`). The application case of
`elabSurfaceTerm` now unifies the head's result type with the expected type before the first explicit
argument (`propagateAppExpected`). Every `ok` row in the first section failed on `9863d65`; the
controls checked there. -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

/-- The verdict on module `name` with source `src`: `ok`, the elaborator error at stake, or the
    stage that rejected it. -/
private def expAppCode (name src : String) : String :=
  match hygFile name src with
  | .ok _ => "ok"
  | .error (.elabErr (.expectedSum ..)) => "NOT_SUM"
  | .error (.elabErr _) => "elab"
  | .error (.certErr (.coreErr _)) | .error (.falseEq ..) => "kernel"
  | .error (.certErr (.valErr _)) => "validator"
  | .error (.parseOrGraph _) => "parse"

private def expAppPrelude : String :=
  "module ExpApp\n\
   def isProp (A : U 0) : U 0 := cPi (x : A) -> cPi (y : A) -> cPathP (_. A) x y\n\
   theorem isPropTrunc {A : U 0} : isProp (Trunc A) := fun x y => <i> squash x y i\n\
   def truncRecProp {A : U 0} {B : U 0} (hB : isProp B) (f : A -> B) (x : Trunc A) : B :=\n\
   \x20 match x with\n\
   \x20 | inTrunc a => f a\n\
   \x20 | squash => fun _ _ p q => hB p q\n\
   \x20 end\n\
   def HProp : U 1 := cSigma (A : cU 1 0) * isProp A\n\
   def P (n : Nat) : HProp := (Trunc (Sigma (m : Nat) * Path Nat m n), isPropTrunc)\n\
   def orEq {A : U 0} (r : A -> A -> U 0) : A -> A -> U 0 :=\n\
   \x20 fun (x y : A) => Sum (r x y) (Path A x y)\n\
   def mk {A : U 0} {le : A -> A -> U 0} (f : Pi (x : A) -> le x x) : Pi (x : A) -> le x x := f\n\
   structure S {A : U 0} (le : A -> A -> U 0) : U 0 where\n\
   \x20 s_refl : Pi (x : A) -> le x x\n\
   end\n\
   def symP {A : U 0} {x y : A} (p : x = y) : y = x :=\n\
   \x20 <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> p @ j | i = 1 -> x]] x\n\
   def Rel (p q : Sigma (_ : Nat) * Nat) : U 0 := Path Nat (fst p) (fst q)\n"

private def expApp (body : String) : String := expAppCode "ExpApp" (expAppPrelude ++ body)

/-! ## The issue's three forms -/

-- A pair whose component has type `fst (P k)` (`TYPE_MISMATCH` before the fix).
#guard expApp "theorem t (h : Trunc Nat) : Trunc (Sigma (k : Nat) * fst (P k)) :=\n\
  truncRecProp isPropTrunc (fun (n : Nat) => inTrunc (n, inTrunc (n, <i> n))) h\n" == "ok"
-- An injection under `truncRecProp` (`NOT_SUM` before the fix).
#guard expApp "theorem t (A B : U 0) (h : Trunc A) : Trunc (Sum A B) :=\n\
  truncRecProp isPropTrunc (fun (a : A) => inTrunc (inl a)) h\n" == "ok"
-- An implicit that only the expected type fixes, through `?le x x =?= orEq r x x`.
#guard expApp "theorem t {A : U 0} (r : A -> A -> U 0) (h : Pi (x : A) -> r x x) :\n\
  Pi (x : A) -> orEq r x x := mk (fun (x : A) => inl (h x))\n" == "ok"
#guard expApp "theorem t {A : U 0} (r : A -> A -> U 0) (h : Pi (x : A) -> r x x) : S (orEq r) :=\n\
  S_mk (fun (x : A) => inl (h x))\n" == "ok"

/-! ## Controls that checked before the fix -/

#guard expApp "theorem t (h : Trunc Nat) : Trunc (Sigma (k : Nat) * fst (P k)) :=\n\
  truncRecProp isPropTrunc\n\
  (fun (n : Nat) => let l : fst (P n) := inTrunc (n, <i> n) in inTrunc (n, l)) h\n" == "ok"
#guard expApp "theorem t {A : U 0} (r : A -> A -> U 0) (h : Pi (x : A) -> r x x) : S (orEq r) :=\n\
  @S_mk A (orEq r) (fun (x : A) => inl (h x))\n" == "ok"
-- The expected type has a redex `(fun (n : Nat) => (n, n)) zero`, which the kernel cannot infer
-- where `symP`'s implicit endpoint is emitted, so it is not propagated (`CANNOT_INFER` without
-- the `ETm.hasCheckRedex` guard, as in `compEquiv` of `lib/Foundations/Equiv.fj`).
#guard expApp "theorem t (q : Path (Sigma (_ : Nat) * Nat) (zero, zero) (zero, zero)) :\n\
  Sigma (f : Nat -> Sigma (_ : Nat) * Nat) * Path (Sigma (_ : Nat) * Nat) (f zero) (zero, zero) :=\n\
  (fun (n : Nat) => (n, n), symP q)\n" == "ok"

-- Unifying `Path ?A ?y ?x` with `Rel (a, a) (b, b)` unfolds `Rel` and would solve
-- `?y := fst (a, a)`, which the kernel cannot infer (`CANNOT_INFER` when only the expected type
-- was guarded, as in `zNeg` of `examples/surface/Quotient.fj`), so that propagation is dropped.
#guard expApp "theorem t (a b : Nat) (h : Path Nat b a) : Rel (a, a) (b, b) := symP h\n" == "ok"

/-! ## Negative controls: each fails for its stated reason -/

-- `@f` takes no hint: the pair is synthesized as before and the kernel refuses it.
#guard expApp "theorem t (h : Trunc Nat) : Trunc (Sigma (k : Nat) * fst (P k)) :=\n\
  @truncRecProp _ _ isPropTrunc (fun (n : Nat) => inTrunc (n, inTrunc (n, <i> n))) h\n" == "kernel"
-- `inl a : Sum A B` is not `Sum B A`: the meta-free conversion `A = B` is left to the kernel.
#guard expApp "theorem t (A B : U 0) (h : Trunc A) : Trunc (Sum B A) :=\n\
  truncRecProp isPropTrunc (fun (a : A) => inTrunc (inl a)) h\n" == "kernel"
-- No expected type fixes `?le`: the injection still has no sum to check against.
#guard expApp "def t {A : U 0} (r : A -> A -> U 0) (h : Pi (x : A) -> r x x) (x : A) : Nat :=\n\
  let g := mk (fun (y : A) => inl (h y)) in zero\n" == "NOT_SUM"

end Feijoa.Surface.Tests
