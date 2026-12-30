import FeijoaTests.Surface.Base
import Feijoa.CLI.Diagnostics

/-! # Where an elaboration error is (danblick issue 108, issue #564)

Before this, every such error was at the first character of its declaration, because the parser kept
no position inside one. Now a declaration that fails is elaborated once more from a copy with
positions (`SurfaceDecl.located`), and the error says which expression it is about. -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

/-- `line:column CODE message` for the module `T` with source `src`, or `ok`. -/
private def errorAt (src : String) : String :=
  match hygFile "T" ("module T\n" ++ src) with
  | .ok _ => "ok"
  | .error e =>
      let d := diagnosticOfSurfaceFrontErr e
      let sp := match d.span with
        | some sp => s!"{sp.line}:{sp.col}"
        | none => "no position"
      s!"{sp} {d.code} {d.message}"

/-- `errorAt` without the message. -/
private def codeAt (src : String) : String :=
  " ".intercalate ((errorAt src).splitOn " " |>.take 2)

private def paths : String :=
  "def trans {A : U 0} {x y z : A} (p : x = y) (q : y = z) : x = z :=\n\
   <i> hcom (El A) 0 1 [(i = 0) \\/ (i = 1) -> j. split [(i = 0) -> x | (i = 1) -> q @ j]] (p @ i)\n"

-- The prelude itself checks, so the errors below are those of the declarations that follow it.
#guard errorAt paths == "ok"

/-! ## The place of a name, an argument and a branch -/

#guard errorAt "def a (n : Nat) : Nat :=\n  let x := n in\n  succ foo\n" ==
  "4:8 UNKNOWN_NAME unknown identifier 'foo' in 'T.a'"
#guard codeAt "def a (n : Nat) : Nat :=\n  succ\n    (n zero)\n" == "4:6 NOT_PI"
#guard codeAt "def a (n : Nat) : foo :=\n  n\n" == "2:19 UNKNOWN_NAME"
#guard codeAt "def a (n : Nat) (m : foo) : Nat :=\n  n\n" == "2:22 UNKNOWN_NAME"
#guard codeAt "def a (n : Nat) : Nat = foo :=\n  n\n" == "2:25 UNKNOWN_NAME"
#guard codeAt "def add (n m : Nat) : Nat :=\n  match n with\n  | zero => m\n  | succ k => succ (add n m)\n  end\n" ==
  "5:21 NON_STRUCTURAL_RECURSION"
-- The error is in the second branch, and the first one has already been elaborated.
#guard codeAt "def a (b : Bool) : Nat :=\n  match b with\n  | true => zero\n  | false => foo\n  end\n" ==
  "5:14 UNKNOWN_NAME"

/-! ## The argument that was not found (danblick issue 108) -/

#guard errorAt (paths ++ "theorem a (n : Nat) : n = n :=\n  let r := trans (<i> n) (<i> n) in\n  <i> n\n") ==
  "5:12 UNSOLVED_META could not determine the implicit argument 'x : El (cNat 0)' of 'trans' in \
   'T.a'; supply an explicit annotation or use '@'"

-- The argument would need `s`, which is bound after it (a term of the M12.8 port).
#guard errorAt (paths ++ "def ap {A B : U 0} (f : A -> B) {x y : A} (p : x = y) : f x = f y :=\n  <i> f (p @ i)\ntheorem unit {A : U 0} {x y : A} (p : x = y) (q : trans p (<i> y) = p) : trans p (<i> y) = p := q\ndef a {A : U 0} {x y : A} (p : x = y) : trans (<i> x) p = p :=\n  ap (fun s => trans s _) (unit (<i> x) (<i> <j> x))\n") ==
  "8:28 META_SCOPE_ESCAPE could not determine the implicit argument 'y : El A' of 'unit' in 'T.a': it \
   would have to depend on a term or dimension variable that is bound after it; supply it explicitly \
   or use '@'"

-- A `_` has a type, unless that is not known either, and no function.
#guard errorAt "def k {A : U 0} (x : A) (y : Nat) : A := x\ndef a (n : Nat) : Nat :=\n  let r := k n _ in\n  n\n" ==
  "4:16 UNSOLVED_META could not determine the placeholder '_ : Nat' in 'T.a'; supply an explicit annotation or use '@'"
#guard errorAt "def a (n : Nat) : Nat :=\n  let r := _ in\n  n\n" ==
  "3:12 UNSOLVED_META could not determine the placeholder '_' in 'T.a'; supply an explicit annotation or use '@'"

/-! ## A universe level, and an argument that would need a face -/

#guard errorAt "def k.{u} (n : Nat) : Nat := n\ndef a (n : Nat) : Nat :=\n  succ (k n)\n" ==
  "4:9 UNSOLVED_LEVEL_META could not determine a universe level of 'k' in 'T.a'; supply an explicit '.{...}' level instantiation"
#guard errorAt "def reflN {x : Nat} : Path Nat x x := <i> x\ndef a : Path Nat zero zero :=\n  let m : Nat := _ in\n  <i> hcom Nat 0 1 [i = 0 -> _. (reflN : Path Nat m zero) @ i] zero\n" ==
  "4:18 META_FACE_ESCAPE could not determine the placeholder '_ : Nat' in 'T.a': it is constrained only under a stronger face than the one it was made under; supply it explicitly or use '@'"

/-! ## An instance argument that was not found -/

#guard codeAt "structure Pointed (A : U 0) : U 0 where\n  pt : A\nend\ndef get {A : U 0} [P : Pointed A] (x : A) : A := P.pt\ndef a (n : Nat) : Nat :=\n  succ\n    (get n)\n" ==
  "8:6 INSTANCE_NOT_FOUND"

/-! ## Tactics -/

#guard codeAt "theorem a (n m : Nat) (p : n = m) : m = n :=\n  by {\n    sym;\n    split;\n    exact p\n  }\n" ==
  "5:5 TACTIC_FAILED"
#guard codeAt "theorem a (n m : Nat) (p : n = m) : m = n :=\n  by {\n    sym;\n    exact q\n  }\n" ==
  "5:11 UNKNOWN_NAME"
-- A tactic block below the root of a transparent `def` (issue #564). It was refused before as
-- `SURFACE_BODY_MISMATCH`, by the validator.
#guard codeAt "def a (n : Nat) : n = n :=\n  let e : n = n := by { rfl } in\n  e\n" ==
  "3:20 TACTIC_IN_TRANSPARENT_DEF"
#guard codeAt "def a (n : Nat) : n = n :=\n  by { rfl }\n" == "3:3 TACTIC_IN_TRANSPARENT_DEF"
#guard codeAt "theorem a (n : Nat) : n = n :=\n  let e : n = n := by { rfl } in\n  e\n" == "ok"

/-! ## Declarations that the parser writes: a section's variables and a structure's fields -/

#guard codeAt "section S\n  variable (n : Nat)\n  include n\n  def a : Nat := zero\n  def b : Nat :=\n    succ foo\nend S\n" ==
  "7:10 UNKNOWN_NAME"
#guard codeAt "structure S : U 0 where\n  x : Nat;\n  y : foo\nend\n" == "4:7 UNKNOWN_NAME"
-- The parents of a structure are read from the copy too.
#guard codeAt "structure S (A : U 0) : U 0 where\n  x : A\nend\nstructure R (A : U 0) : U 0 extends S A, s2 : (S Nat) where\n  y : foo\nend\n" ==
  "6:7 UNKNOWN_NAME"

/-! ## The copy with positions -/

/-- The text round-trips through the packed form that `located` keeps. -/
private def roundTrips (s : String) : Bool := unpackChars (packChars s.toList) s.length == s.toList

#guard roundTrips ""
#guard roundTrips "a → 𝔸\n\u0000\uFFFF"

/-- The parse that is checked has no positions, and every declaration has a copy with them. -/
private def firstBody (src : String) : Option (Bool × Bool) :=
  match (mustParseSurface src).decls with
  | d :: _ => do
      let marked : Option SurfaceExpr → Bool
        | some (.unOp (.at _) _) => true
        | _ => false
      some (marked d.body, marked (← d.located ()).body)
  | [] => none

#guard firstBody "module T\ndef a : Nat := zero\n" == some (false, true)

/-- The validator has no rule for a position, so a located copy in place of the text is refused. -/
private def locatedIsRefused (src : String) : Bool :=
  let m := mustParseSurface src
  let marked := { m with decls := m.decls.map fun d => match d.located () with
    | some l => { d with body := l.body }
    | none => d }
  match elabSurfaceModules 64 [m] with
  | .ok cores => matchVerdict [m] cores == 0 && matchVerdict [marked] cores == 1
  | .error _ => false

#guard locatedIsRefused "module T\ndef a : Nat := zero\n"

end Feijoa.Surface.Tests
