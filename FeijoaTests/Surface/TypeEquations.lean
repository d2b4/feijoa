import FeijoaTests.Surface.Base

/-! # An equation between two types (#656)

`Nat = Nat` leaves out the type of its sides, and so does `(A -> B) = (A -> B)`. Neither side has a type
of its own: it is a code of some universe. The elaborator took such a side for a term, found no type,
and refused the statement. -/

namespace Feijoa.Surface.Tests

private def eqTypes (body : String) : Bool :=
  match hygFile "EqTypes" ("module EqTypes\n" ++ body) with
  | .ok _ => true
  | .error _ => false

-- Base types, function types and pairs, with types in scope and without.
#guard eqTypes "theorem a : Nat = Nat := <i> Nat\n"
#guard eqTypes "theorem a (A B : U 0) : (A -> B) = (A -> B) := <i> A -> B\n"
#guard eqTypes "theorem a : List Nat = List Nat := <i> List Nat\n"
-- The universe is the one that the types need.
#guard eqTypes "theorem a : U 0 = U 0 := <i> U 0\n"
#guard eqTypes "theorem a (A : U 0) (B : U 1) : (A * B) = (A * B) := <i> A * B\n"
#guard eqTypes "theorem a.{l} (A : U l) : (A -> Nat) = (A -> Nat) := <i> A -> Nat\n"
#guard eqTypes "theorem a (A : U 0) (p : Nat = A) : Nat = A := p\n"
#guard eqTypes "theorem a (A : U 1) (p : Nat = A) : Nat = A := p\n"
-- An equation between equations.
#guard eqTypes "theorem a : (Nat = Nat) = (Nat = Nat) := <i> Nat = Nat\n"
#guard eqTypes "theorem a (A : U 1) : (A = (Nat = Nat)) = (A = (Nat = Nat)) := <i> A = (Nat = Nat)\n"
#guard eqTypes "theorem a (A : U 0) (x y : A) (p : (x = y) = (x = y)) : (x = y) = (x = y) := p\n"
-- Controls: different types, a type against a term, and two sides that show no type.
#guard !eqTypes "theorem a : Nat = Bool := <i> Nat\n"
#guard !eqTypes "def a : U 0 := Nat = zero\n"
#guard !eqTypes "def a : U 0 := nil = nil\n"

end Feijoa.Surface.Tests
