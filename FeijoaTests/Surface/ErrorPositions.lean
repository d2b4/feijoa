import FeijoaTests.Surface.Base
import Feijoa.CLI.Diagnostics

/-! # Where an elaboration error is (#605, issue #564)

Before this, every such error was at the first character of its declaration, because the parser kept
no position inside one. Now a declaration that fails is elaborated once more from a copy with
positions (`SurfaceDecl.located`), and the error says which expression it is about. -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

/-- `line:column CODE message` for the module `T` with source `src`, or `ok`. -/
private def errorAt (src : String) : String :=
  match checkSurfaceFiles (fun k => if k == "T" then some ("module T\n" ++ src) else none) "T" 128 with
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

/-! ## The argument that was not found (#605) -/

#guard errorAt (paths ++ "theorem a (n : Nat) : n = n :=\n  let r := trans (<i> n) (<i> n) in\n  <i> n\n") ==
  "5:12 UNSOLVED_META could not determine the implicit argument 'x : Nat' of 'trans' in \
   'T.a'; supply an explicit annotation or use '@'"

-- The argument would need `s`, which is bound after it (a term of the M12.8 port).
#guard errorAt (paths ++ "def ap {A B : U 0} (f : A -> B) {x y : A} (p : x = y) : f x = f y :=\n  <i> f (p @ i)\ntheorem unit {A : U 0} {x y : A} (p : x = y) (q : trans p (<i> y) = p) : trans p (<i> y) = p := q\ndef a {A : U 0} {x y : A} (p : x = y) : trans (<i> x) p = p :=\n  ap (fun s => trans s _) (unit (<i> x) (<i> <j> x))\n") ==
  "8:28 META_SCOPE_ESCAPE could not determine the implicit argument 'y : A' of 'unit' in 'T.a': it \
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

/-! ## What the kernel refuses (#630)

The kernel sees no positions. The elaborator says which equations it relied on, and the kernel's own
conversion test finds the first that is false. -/

#guard errorAt "def a (n : Nat) : Nat :=\n  let x := n in\n  true\n" ==
  "4:3 TYPE_MISMATCH this has type 'Bool', where 'Nat' is expected"
#guard errorAt "def f (n : Nat) (b : Bool) : Nat := n\ndef a (n : Nat) : Nat :=\n  f n\n    (f n n)\n" ==
  "5:10 TYPE_MISMATCH this has type 'Nat', where 'Bool' is expected"
#guard errorAt "theorem a (n m : Nat) : n = n := by {\n  exact (<i>\n    m)\n}\n" ==
  "4:5 PATH_BOUNDARY_MISMATCH this path is 'm' at its end 0, where 'n' is expected"
#guard errorAt "theorem a (n m : Nat) (p : n = m) : m = n :=\n  <j> p @ j\n" ==
  "3:7 PATH_BOUNDARY_MISMATCH this path is 'p @ 0' at its end 0, where 'm' is expected"
-- The ends of the branch for `loop` or `glueP` are those of the other branches (#646).
#guard errorAt "def a (x : S1) : Nat :=\n  match x with\n  | base => zero\n  | loop i => succ zero\n  end\n" ==
  "5:15 PATH_BOUNDARY_MISMATCH this path is 'succ zero' at its end 0, where 'zero' is expected"
#guard errorAt "def a (x : S1) : Nat :=\n  s1Rec (_. Nat) zero (i. succ zero) x\n" ==
  "3:27 PATH_BOUNDARY_MISMATCH this path is 'succ zero' at its end 0, where 'zero' is expected"
#guard errorAt "def Sus (A : U 0) : U 0 := Pushout Unit Unit A (fun _ => tt) (fun _ => tt)\n\
    def a (A : U 0) (n : Nat) (x : Sus A) : Nat :=\n  pushoutRec (_. Nat) (_. n) (_. zero)\n    (_ _. n) x\n" ==
  "5:11 PATH_BOUNDARY_MISMATCH this path is 'n' at its end 1, where 'zero' is expected"
-- The type written for the variable of a `fun`: the error is about the variable, and not the `fun`.
#guard errorAt "def a (n : Nat) : Nat :=\n  let f : Nat -> Nat := fun (b : Bool) => zero in f n\n" ==
  "3:25 TYPE_MISMATCH the variable 'b' has type 'Bool', where 'Nat' is expected"
-- A type given by a code is shown as the type: `Bool`, and not `El (cBool 0)`.
#guard errorAt "def id.{u} {A : U u} (x : A) : A := x\ndef f (n : Nat) (b : Bool) : Nat := n\n\
    def a (n : Nat) : Nat := f (id n) (id n)\n" ==
  "4:39 TYPE_MISMATCH this has type 'Nat', where 'Bool' is expected"
#guard errorAt "def id.{u} {A : U u} (x : A) : A := x\ndef f (n : Nat) (g : Nat -> Nat) : Nat := n\n\
    def a (n : Nat) (g : Nat -> Bool) : Nat := f n (id g)\n" ==
  "4:52 TYPE_MISMATCH this has type 'Nat -> Bool', where 'Nat -> Nat' is expected"
-- Computation does not hide a mistake, nor does it make one: `add 1 n` is `succ n`, and not `n`.
#guard errorAt "theorem a (n : Nat) : succ n = n :=\n  let q : succ n = succ n := <i> succ n in\n  q\n" ==
  "4:3 TYPE_MISMATCH this has type 'succ n = succ n', where 'succ n = n' is expected"
-- The equation mentions a `let` variable, whose value decides that it is false, and a local variable
-- whose type mentions another.
#guard codeAt "theorem a (A : U 0) (P : A -> U 0) (x y : A) (u : P x) : P y :=\n  let z : A := y in\n  let w : P z := u in\n  w\n" ==
  "4:18 TYPE_MISMATCH"
#guard codeAt "theorem a (A : U 0) (P : A -> U 0) (x : A) (u : P x) : P x :=\n  let z : A := x in\n  let w : P z := u in\n  w\n" ==
  "ok"
-- Universe levels: in an argument, and in the value found for an omitted argument.
#guard errorAt "def f (A : U 0) : Nat := zero\ndef T : U 1 := U 0\ndef a : Nat :=\n  f T\n" ==
  "5:5 TYPE_MISMATCH this has type 'U 1', where 'U 0' is expected"
-- The program that #630 was written for: `Idx` is at level 1.
#guard errorAt "def isProp.{u} (B : U u) : U u := Pi (x y : B) -> x = y\n\
    theorem isPropTrunc.{u} {A : U u} : isProp.{u} (Trunc A) := fun x y => <i> squash x y i\n\
    def truncRecProp.{u, v} {A : U u} {B : U v} (hB : isProp.{v} B) (f : A -> B) (x : Trunc A) : B :=\n  \
    match x with\n  | inTrunc a => f a\n  | squash => fun _ _ p q => hB p q\n  end\n\
    def Idx : U 1 := Sigma (N : Nat) * (Pi (A : U 0) -> A -> A)\n\
    theorem use0 (h : Trunc Idx) : Trunc Nat :=\n  \
    truncRecProp.{0, 0} isPropTrunc.{0} (fun (w : Idx) => inTrunc (fst w)) h\n" ==
  "11:3 TYPE_MISMATCH the implicit argument 'A' of 'truncRecProp' is \
    'Sigma (N : Nat) * Pi (A : U 0) -> A -> A' here, and has type 'U 1', where 'U 0' is expected"
-- The same for a `_`.
#guard errorAt "def rec.{u} (A : U u) (f : Trunc A -> Nat) (t : Trunc A) : Nat := f t\n\
    def T : U 1 := Sigma (n : Nat) * (Pi (A : U 0) -> A -> A)\n\
    def a (h : Trunc T) : Nat :=\n  rec.{0} _ (fun (x : Trunc T) => zero) h\n" ==
  "5:11 TYPE_MISMATCH the placeholder '_' is \
    'Sigma (n : Nat) * Pi (A : U 0) -> A -> A' here, and has type 'U 1', where 'U 0' is expected"
-- Under a face, which decides the equation too.
#guard codeAt "def a (n : Nat) : n = n :=\n  <i> hcom Nat 0 1 [(i = 0) \\/ (i = 1) -> j. n] true\n" ==
  "3:49 TYPE_MISMATCH"
-- The errors about the parts of a composition have a cause of their own, and keep their message.
#guard errorAt "def a (i0 : Nat) : zero = zero :=\n  <i> hcom Nat 0 1 [(i = 0) \\/ (0 = 0) -> _. split [(i = 0) -> zero | (0 = 0) -> succ zero]] zero\n" ==
  "2:1 BAD_OVERLAP split branches do not agree on overlap (phi /\\ psi)"

/-! ## The text of types (`prettyForReader`)

A message writes a type as an author would, with the shorthands of `docs/guide.md`. -/

-- The examples of issue 652: a branch, and a lemma without its argument.
#guard errorAt "def add (m n : Nat) : Nat :=\n  match m with\n  | zero => n\n  | succ k => succ (add k n)\n  end\n\
    theorem a (n : Nat) : add n zero = n :=\n  match n with\n  | zero => <i> zero\n  | succ k => a k\n  end\n" ==
  "10:15 TYPE_MISMATCH this has type 'add k zero = k', where 'add (succ k) zero = succ k' is expected"
#guard errorAt "theorem l (n : Nat) : n = n := <i> n\ntheorem a (n : Nat) : n = n :=\n  l\n" ==
  "4:3 TYPE_MISMATCH this has type 'Pi (n : Nat) -> n = n', where 'n = n' is expected"
-- `nil = nil` would not say which lists these are, so the type of the ends is written.
#guard errorAt "theorem a (p : nil =[List Nat] nil) : nil =[List Bool] nil :=\n  p\n" ==
  "3:3 TYPE_MISMATCH this has type 'nil =[List Nat] nil', where 'nil =[List Bool] nil' is expected"
-- The same beside another difference, which alone would point away from the mistake.
#guard errorAt "def nb : List Bool := nil\ntheorem a (p : nil =[List Nat] nil) : nil =[List Bool] nb :=\n  p\n" ==
  "4:3 TYPE_MISMATCH this has type 'nil =[List Nat] nil', where 'nil =[List Bool] nb' is expected"
#guard errorAt "def idn (l : List Nat) : List Nat := l\n\
    theorem a (x : List Bool) (p : idn nil =[List Nat] idn nil) : x =[List Bool] x :=\n  p\n" ==
  "4:3 TYPE_MISMATCH this has type 'idn nil =[List Nat] idn nil', where 'x =[List Bool] x' is expected"

section
open Feijoa.Frontend
private def x : CoreExpr := .var ['x'] []
private def f : CoreExpr := .var ['f'] []
private def w : Name := ['_']
private def eq (a b : CoreExpr) : CoreExpr := .pathP w .nat a b

#guard prettyForReader (.app (.app f x) (.app f x)) == "f x (f x)"
#guard prettyForReader (.app (.lam ['x'] .nat x) x) == "(fun (x : Nat) => x) x"
#guard prettyForReader (.pi w (.pi w .nat .nat) (.pi w .nat .nat)) == "(Nat -> Nat) -> Nat -> Nat"
#guard prettyForReader (.pi w (eq x x) (eq x .zero)) == "(x = x) -> x = zero"
#guard prettyForReader (.sigma w .nat (.pi w .nat .nat)) == "Nat * (Nat -> Nat)"
#guard prettyForReader (eq (.lam ['x'] .nat x) f) == "(fun (x : Nat) => x) = f"
#guard prettyForReader (.list (.pi w .nat .nat)) == "List (Nat -> Nat)"
-- The type of the ends is written where they don't show it, and with the level of a path between types.
#guard prettyForReader (.pathP w (.list .nat) .nil .nil) == "nil =[List Nat] nil"
#guard prettyForReader (.pathP w (.list .nat) .nil x) == "nil = x"
#guard prettyForReader (eq (.lam ['x'] .nat .nil) (.lam ['x'] .nat .nil)) ==
  "(fun (x : Nat) => nil) =[Nat] (fun (x : Nat) => nil)"
#guard prettyForReader (.pathP w (.u (.nat 0)) (.cNat (.nat 0)) x) == "Nat =[U 0] x"
#guard prettyForReader (eq x x) (ends := true) == "x =[Nat] x"
-- Two terms: the types of the ends if they differ, and core if nothing else shows the difference.
#guard prettyPairForReader (eq x .zero) (eq .zero x) == ("x = zero", "zero = x")
#guard prettyPairForReader (.pi w (eq x x) .nat) (.pi w (.pathP w .bool x f) .nat) ==
  ("(x =[Nat] x) -> Nat", "(x =[Bool] f) -> Nat")
#guard prettyPairForReader (.pathP ['i'] (.app f (.papp x (.var ['i']))) x x) (eq x x) ==
  ("PathP (i. f (x @ i)) x x", "x =[Nat] x")
#guard prettyPairForReader (.app f (.cNat (.nat 0))) (.app f (.cNat (.nat 1))) == ("f (cNat 0)", "f (cNat 1)")
-- A binder that is used keeps its name, and a path between different types keeps its line of types.
#guard prettyForReader (.pi ['x'] .nat (eq x x)) == "Pi (x : Nat) -> x = x"
#guard prettyForReader (.pathP ['i'] (.app f (.papp x (.var ['i']))) x x) == "PathP (i. f (x @ i)) x x"
-- `El`, `lift` and codes are what the elaborator adds. Without them, parentheses stay right.
#guard prettyForReader (.el (.app f x)) == "f x"
#guard prettyForReader (.list (.el x)) == "List x"
#guard prettyForReader (.list (.el (.app f x))) == "List (f x)"
#guard prettyForReader (.app f (.cPi w (.cNat (.nat 0)) (.lift (.cBool (.nat 0))))) == "f (Nat -> Bool)"
-- `--emit-core` prints canonical core as before.
#guard prettyCoreExpr (.pi w .nat (.el (.app (.app f x) x))) == "Pi (_ : Nat) -> El ((f x) x)"
end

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
