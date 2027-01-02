import FeijoaTests.Surface.Base

/-! # A name for a type, or for an argument, does not change the verdict (#670)

`tools/FjRewrites.lean` tests this on every declaration of the library. Here is the smallest program for each
cause that it found, with the program without the name as a control. Every check marked "was refused" failed
on f47ab42. `linarith` needs the library, so its cases are only there. -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

private def nameCode (src : String) : String :=
  match hygFile "TypeNames" src with
  | .ok _ => "ok"
  | .error (.elabErr (.unsolvedMeta ..)) => "UNSOLVED_META"
  | .error (.elabErr (.metaScopeEscape ..)) => "META_SCOPE_ESCAPE"
  | .error (.elabErr _) => "elab"
  | .error (.certErr (.coreErr _)) | .error (.falseEq ..) => "kernel"
  | .error (.certErr (.valErr _)) => "validator"
  | .error (.parseOrGraph _) => "parse"

private def namePrelude : String :=
  "module TypeNames\n\
   structure Unital {A : U 0} (op : A -> A -> A) (e : A) : U 0 where\n  left : Pi (x : A) -> op e x = x\nend\n\
   def first (x y : Nat) : Nat := x\n\
   def second (x y : Nat) : Nat := y\n\
   def Named : U 0 := Unital second zero\n\
   def Again : U 0 := Named\n\
   def Wrong : U 0 := Unital first zero\n\
   def refl (n : Nat) : n = n := <i> n\n\
   def ends {n m : Nat} (p : n = m) : Nat := n\n"

private def named (body : String) : String := nameCode (namePrelude ++ body)

/-! ## A definition that names the expected type

`Unital_mk` has to find `op` and `e` in the type. Unfolded all the way, the type no longer has them. -/

#guard named "def t : Unital second zero := Unital_mk (fun x => <i> x)\n" == "ok"
#guard named "def t : Named := Unital_mk (fun x => <i> x)\n" == "ok" -- was refused (`UNSOLVED_META`)
#guard named "def t : Again := Unital_mk (fun x => <i> x)\n" == "ok" -- was refused (`UNSOLVED_META`)
-- A name for another type is no way around the check.
#guard named "def t : Wrong := Unital_mk (fun x => <i> x)\n" != "ok"

/-! ## A `let` that names an argument

`ends` has omitted arguments, which are found inside the `let`, where they mention `v`. -/

#guard named "def t : Nat := ends (refl (succ zero))\n" == "ok"
#guard named "def t : Nat := ends (let v := succ zero in refl v)\n" == "ok" -- was refused (`META_SCOPE_ESCAPE`)
#guard named "def t : Nat := ends (let u := zero in let v := succ u in refl v)\n" == "ok" -- was refused
-- The value has an omitted argument too, `V`, which only the use of `a` gives.
#guard named "structure Level (K V : U 0) : U 1 where\n  Sub : U 0;\n  small : Sub -> V\nend\n\
  def tree {K V : U 0} (k : K) : Level K V := (V, fun (v : V) => v)\n\
  def row {K V : U 0} (T : Level K V) (l : T.Sub) : Nat := zero\n\
  def t {K V : U 0} (k : K) (l : V) : Nat := let a := tree k in row a l\n" == "ok" -- was refused (`META_SCOPE_ESCAPE`)
-- A variable without a value can't be replaced, so the omitted argument has no solution.
#guard named "def t (f : (Nat -> Nat) -> Nat) : Nat := f (fun v => ends (refl v))\n" == "ok"
#guard named "def g {n : Nat} (p : Pi (v : Nat) -> n = n) : Nat := n\ndef t : Nat := g (fun v => refl v)\n" == "META_SCOPE_ESCAPE"

/-! ## A definition applied to a pair

Its body takes the pair apart. The kernel can't infer the type of `snd (a, b)`, so the pair that takes the place of `x` has
to keep its type. A version of this repair left it out, and refused the second program, which was accepted before. -/

private def pairs : String :=
  "def snd2 (x : Nat * Nat) : Nat := snd x\n\
   structure Good (n : Nat) : U 0 where\n  good : n = n\nend\n\
   def GoodSnd (x : Nat * Nat) : U 0 := Good (snd x)\n\
   def GoodName (x : Nat * Nat) : U 0 := Good (snd2 x)\n\
   def get {n : Nat} (p : Good n) : Nat := n\n"

#guard named (pairs ++ "def t (a b : Nat) (p : Good b) : Nat := get p\n") == "ok"
#guard named (pairs ++ "def t (a b : Nat) (p : GoodSnd (a, b)) : Nat := get p\n") == "ok"
#guard named (pairs ++ "def t (a b : Nat) (p : GoodName (a, b)) : Nat := get p\n") == "ok"

/-! ## An instance whose operations have names of their own

The goal `Unital second 0` has nothing left to solve, and `unitalNamed` has it under other names. With `?A` or a
level still open the arguments were compared one by one, and without they were not. -/

private def instances : String :=
  "def named (x y : Nat) : Nat := second x y\n\
   def none : Nat := zero\n\
   instance def unitalNamed : Unital named none := Unital_mk (fun x => <i> x)\n\
   def use {A : U 0} (op : A -> A -> A) (e : A) [h : Unital op e] (x : A) : A := x\n"

#guard named (instances ++ "def t : Nat := use named none zero\n") == "ok"
#guard named (instances ++ "def t : Nat := use second zero zero\n") == "ok" -- was refused (`INSTANCE_NOT_FOUND`)
#guard named (instances ++ "def t : Nat := use second 0 zero\n") == "ok" -- was refused (`INSTANCE_NOT_FOUND`)
#guard named (instances ++ "def t : Nat := use first zero zero\n") == "elab"

/-! ## `rewrite` in a goal that a definition names -/

private def goalNames : String :=
  "def Same (n m : Nat) : U 0 := first n zero = m\n\
   def Still (n m : Nat) : U 0 := Same n m\n"

#guard named (goalNames ++ "theorem t (n m : Nat) (p : n = m) (q : first m zero = m) : first n zero = m := by { rewrite p; exact q }\n") == "ok"
#guard named (goalNames ++ "theorem t (n m : Nat) (p : n = m) (q : first m zero = m) : Same n m := by { rewrite p; exact q }\n") == "ok"
#guard named (goalNames ++ "theorem t (n m : Nat) (p : first n zero = m) (q : m = m) : Same n m := by { rewrite p; exact q }\n") == "ok" -- was refused
#guard named (goalNames ++ "theorem t (n m : Nat) (p : first n zero = m) (q : m = m) : Still n m := by { rewrite p; exact q }\n") == "ok" -- was refused
#guard named (goalNames ++ "theorem t (n m k : Nat) (p : k = m) (q : m = m) : Still n m := by { rewrite p; exact q }\n") == "elab"

end Feijoa.Surface.Tests
