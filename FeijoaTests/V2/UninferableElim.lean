import FeijoaTests.V2.Base

/-! # A solution never eliminates a constructor form without its type (issue #473)

An implicit argument solved from `Has (cons k nil)`, for a type family `Has` defined by `match`,
received the unfolded family. Its eliminator stood at a bare `nil`, whose type the kernel does not
infer, so the kernel refused the declaration with `CANNOT_INFER`. A declaration with such a term is
now elaborated again with reduction keeping the types of constructor forms
(`ElabState.annotate`). Every `ok` row in the first two sections was `CANNOT_INFER` on `b779848`; the
controls checked there. -/

namespace Feijoa.V2.Tests

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

/-- The verdict on module `UElim` with source `src`: `ok`, the kernel errors at stake, or the stage
    that rejected it. -/
private def uElimCode (src : String) : String :=
  match hygFile "UElim" src with
  | .ok _ => "ok"
  | .error (.certErr (.v1Err (.kernelError _ _ _ .cannotInfer))) => "CANNOT_INFER"
  | .error (.certErr (.v1Err (.kernelError _ _ _ .typeMismatch))) => "TYPE_MISMATCH"
  | .error (.certErr (.v1Err _)) => "kernel"
  | .error (.certErr (.valErr _)) => "validator"
  | .error (.elabErr _) => "elab"
  | .error (.parseOrGraph _) => "parse"

private def uElimPrelude : String :=
  "module UElim\n\
   def Has (l : List Nat) : U 0 :=\n\
   \x20 match l return (_. U 0) with | nil => Empty | cons b m => Sum (Has m) Nat end\n\
   def Fam (o : Sum Nat Nat) : U 0 :=\n\
   \x20 Nat -> match o return (_. U 0) with | inl a => Nat | inr b => Empty end\n\
   def FstEq (p : Nat * Nat) : U 0 := Nat -> Path Nat (fst p) (snd p)\n\
   def FstFam (p : (Sum Nat Nat) * Nat) : U 0 :=\n\
   \x20 Nat -> match fst p return (_. U 0) with | inl a => Nat | inr b => Nat end\n\
   def AtZero (f : Nat -> List Nat) : U 0 := Nat -> Has (f 0)\n\
   def pe {A : U 0} (f : A -> Nat) : Nat := 0\n\
   def pe2 {A B : U 0} (f : Sum A B -> Nat) : Nat := 0\n\
   def pc {A : U 0} (x : A) : Nat := 0\n\
   def g (o : Sum Nat Nat) : Nat -> match o return (_. U 0) with | inl a => Nat | inr b => Nat end :=\n\
   \x20 match o with | inl a => fun (n : Nat) => a | inr b => fun (n : Nat) => b end\n\
   def gi {o : Sum Nat Nat} (p : Path (Sum Nat Nat) o o) :\n\
   \x20 Nat -> match o return (_. U 0) with | inl a => Nat | inr b => Nat end := g o\n"

private def uElim (body : String) : String := uElimCode (uElimPrelude ++ body)

/-! ## The issue's form, and a tail left at a longer list -/

#guard uElim "def t (k : Nat) (f : Has (cons k nil) -> Nat) : Nat := pe f\n" == "ok"
#guard uElim "def t (k j : Nat) (f : Has (cons k (cons j nil)) -> Nat) : Nat := pe2 f\n" == "ok"
#guard uElim "def t (k : Nat) (f : (let x : List Nat := cons k nil in Has x) -> Nat) : Nat := pe f\n"
  == "ok"
-- In a statement, which the validator also compares with the source.
#guard uElim "def t (k : Nat) (f : Has (cons k nil) -> Nat) : Path Nat (pe f) 0 := <i> 0\n" == "ok"

/-! ## Other eliminations of a constructor form: under a binder, projections, applications -/

#guard uElim "def t (k : Nat) (f : Fam (inl k) -> Nat) : Nat := pe f\n" == "ok"
#guard uElim "def t (k : Nat) (f : FstEq (k, k) -> Nat) : Nat := pe f\n" == "ok"
#guard uElim "def t (k : Nat) (f : FstFam (inl k, k) -> Nat) : Nat := pe f\n" == "ok"
#guard uElim "def t (f : AtZero (fun n => cons n nil) -> Nat) : Nat := pe f\n" == "ok"
-- The type of an application at a constructor form.
#guard uElim "def t (k : Nat) : Nat := pc (g (inl k))\n" == "ok"
-- A constructor form that is itself the solution of an implicit argument.
#guard uElim "def t (k : Nat) (q : Path (Sum Nat Nat) (inl k) (inl k)) : Nat := pc (gi q)\n" == "ok"

/-! ## Controls that checked before the fix -/

#guard uElim "def t (k : Nat) (f : Has (cons k nil) -> Nat) : Nat := @pe (Has (cons k nil)) f\n"
  == "ok"
#guard uElim "def t (l : List Nat) (f : Has l -> Nat) : Nat := pe f\n" == "ok"
#guard uElim "def t (k : Nat) (f : FstFam (inl k, k) -> Nat) : Nat := @pe (FstFam (inl k, k)) f\n"
  == "ok"

/-! ## Negative controls: each fails for its stated reason -/

-- The second elaboration makes nothing false acceptable: `Has (cons k nil)` is not `Has nil`, by
-- hand, nor `Has (cons k (cons k nil))`, through the implicit argument.
#guard uElim "def t (k : Nat) (f : Has (cons k nil) -> Nat) : Nat := @pe (Has nil) f\n"
  == "TYPE_MISMATCH"
#guard uElim "def same {A : U 0} (f h : A -> Nat) : Nat := 0\n\
  def t (k : Nat) (f : Has (cons k nil) -> Nat) (h : Has (cons k (cons k nil)) -> Nat) : Nat :=\n\
  \x20 same f h\n" == "TYPE_MISMATCH"

/-! ## `ETm.hasUninferableElim` and `annotateParts` -/

private def uNil : ETm := .leaf .nil
private def uNat : ETm := .leaf .nat
private def uListNat : ETm := .unOp .list uNat
private def uOne : ETm := .binOp .cons (.leaf .zero) uNil
private def uRec (xs : ETm) : ETm := .listRec ['_'] uNat (.leaf .zero) ['h'] ['t'] ['r'] (.lvar 0) xs

#guard (uRec uNil).hasUninferableElim
#guard (ETm.unOp .succ (uRec uOne)).hasUninferableElim
#guard !(uRec (.binOp .ann uNil uListNat)).hasUninferableElim
#guard !(uRec (.lvar 0)).hasUninferableElim
-- The kernel infers the type of a lambda whose body it can infer, and of no other lambda.
#guard !(ETm.binOp .app (.lam ['x'] uNat (.lvar 0)) (.leaf .zero)).hasUninferableElim
#guard (ETm.binOp .app (.lam ['x'] uNat uNil) (.leaf .zero)).hasUninferableElim
-- `natRec` checks its scrutinee, so a constructor form there needs no annotation.
#guard !(ETm.natRec ['_'] uNat (.leaf .zero) ['k'] ['r'] (.lvar 0) (.leaf .zero)).hasUninferableElim

#guard annotateParts uOne uListNat == .binOp .cons (.leaf .zero) (.binOp .ann uNil uListNat)
-- A type that does not show the constructor's former leaves the term as it is.
#guard annotateParts uOne uNat == uOne

end Feijoa.V2.Tests
