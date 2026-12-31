import FeijoaTests.Surface.Base

/-! # An omitted type is filled in by its name (#566)

`flip : Op Two` gives the omitted `A` of `Box flip` the type `Two`. Filled in as the sigma type that `Two`
unfolds to, it has no field `low`, no instance is found for it, and its text names declarations of a module
that the file does not import. -/

namespace Feijoa.Surface.Tests

private def named (m : String) : Option String :=
  if m == "Deep" then some "module Deep\n\
      theorem e : tt = tt := <i> tt\n\
      def P : U 0 := e = e\n"
  else if m == "Lib" then some "module Lib\n\
      import Deep\n\
      structure Two : U 0 where\n  low : P;\n  high : P\nend\n\
      def Op.{u} (A : U u) : U u := A -> A\n\
      def flip : Op.{0} Two := fun t => Two_mk t.high t.low\n\
      structure Box.{u} {A : U u} (op : Op.{u} A) : U u where\n  item : A\nend\n\
      structure Sized (A : U 0) : U 0 where\n  size : Nat\nend\n\
      def Three : U 0 := Sum (Sum Unit Unit) Unit\n\
      def three_rot : Op.{0} Three := fun t => t\n\
      def Foo (x : tt = tt) : U 0 := Nat\n\
      def foo_id : Op.{0} (Foo e) := fun t => t\n\
      instance def sized_three : Sized Three := Sized_mk (succ (succ (succ zero)))\n\
      def count {A : U 0} [s : Sized A] (op : Op.{0} A) : Nat := s.size\n"
  else none

private def namedOk (body : String) : Bool :=
  match checkFiles (fun k => if k == "User" then some ("module User\nimport Lib\nimport Deep\n" ++ body) else named k)
      "User" 128 with
  | .ok _ => true
  | .error _ => false

-- A field of the omitted carrier.
#guard namedOk "theorem t (b : Box.{0} flip) : b.item.low = b.item.low := <i> b.item.low\n"
-- `Two` unfolds to a type that names `Deep`, which this module does not import.
#guard match checkFiles (fun k => if k == "User" then some "module User\nimport Lib\ndef BoxFlip : U 0 := Box.{0} flip\n"
    else named k) "User" 128 with
  | .ok _ => true
  | .error _ => false
-- `Foo e` names `Deep` in its argument, which this module does not import. What it unfolds to does not.
#guard match checkFiles (fun k => if k == "User" then some "module User\nimport Lib\ndef BoxFoo : U 0 := Box.{0} foo_id\n"
    else named k) "User" 128 with
  | .ok _ => true
  | .error _ => false
-- `Nat1` is in `U 1` and unfolds to `lift Nat`, so `A : U 0` is `Nat`.
#guard namedOk "def Nat1 : U 1 := lift Nat\n\
  def drop {A : U 0} (x : A) : Nat := zero\n\
  def drop_trunc {A : U 0} (x : Trunc A) : Nat := zero\n\
  def drop_op {A : U 0} (op : Op.{0} A) : Nat := zero\n\
  def id1 : Op.{1} Nat1 := fun x => x\n\
  def a (x : Nat1) : Nat := drop x\n\
  def b (x : Trunc Nat1) : Nat := drop_trunc x\n\
  def c : Nat := drop_op id1\n"
-- An instance for a named type.
#guard namedOk "def n : Nat := count three_rot\n"
-- The name and what it unfolds to stay equal, in either order.
#guard namedOk "def f (x : Three) : Sum (Sum Unit Unit) Unit := x\n\
  def g : Op.{0} (Sum (Sum Unit Unit) Unit) := three_rot\n\
  def h (b : Box.{0} g) : Box.{0} three_rot := b\n"
-- Different names are still told apart.
#guard !namedOk "def h (b : Box.{0} flip) : Box.{0} three_rot := b\n"

end Feijoa.Surface.Tests
