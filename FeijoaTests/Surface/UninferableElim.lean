import FeijoaTests.Surface.Base

/-! # A solution never eliminates a constructor form without its type (issue #473)

An implicit argument solved from `Has (cons k nil)`, for a type family `Has` defined by `match`,
received the unfolded family. Its eliminator stood at a bare `nil`, whose type the kernel does not
infer, so the kernel refused the declaration with `CANNOT_INFER`. A declaration with such a term is
now elaborated again with reduction keeping the types of constructor forms
(`ElabState.annotate`). Every `ok` row before the controls was `CANNOT_INFER` on `b779848`; the
controls checked there. -/

namespace Feijoa.Surface.Tests

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

/-- The verdict on module `UElim` with source `src`: `ok`, the kernel errors at stake, or the stage
    that rejected it. -/
private def uElimCode (src : String) : String :=
  match hygFile "UElim" src with
  | .ok _ => "ok"
  | .error (.certErr (.coreErr (.kernelError _ _ _ .cannotInfer))) => "CANNOT_INFER"
  | .error (.certErr (.coreErr (.kernelError _ _ _ .typeMismatch))) => "TYPE_MISMATCH"
  | .error (.certErr (.coreErr _)) | .error (.falseEq ..) => "kernel"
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
   def IdFam (p : Id Nat 0 0) : U 0 := Nat -> idRec (y q. U 0) _ _ Nat p\n\
   def Dep (p : Sigma (l : List Nat) * Sum (Path (List Nat) l l) Nat) : U 0 :=\n\
   \x20 Nat -> match snd p return (_. U 0) with | inl a => Has (fst p) | inr b => Nat end\n\
   def Bind (o : Sum Nat Nat) : U 0 := Pi (k : Nat) ->\n\
   \x20 match o return (_. U 0) with | inl a => Path Nat a k | inr b => Nat end\n\
   def ident (o : Sum Nat Nat) : Sum Nat Nat := o\n\
   def PushFam (z : Pushout (Sum Nat Nat) (Sum Nat Nat) (Sum Nat Nat) ident ident) : U 0 :=\n\
   \x20 pushoutRec (z. U 0) (a. Fam a) (b. Fam b) (c i. cPi (_ : cNat 0) ->\n\
   \x20 match c return (_. U 0) with | inl a => Nat | inr b => Empty end) z\n\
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
-- `idRec` infers its scrutinee, as `match` does.
#guard uElim "def t (f : IdFam (idIn [0 = 0] (<i> 0)) -> Nat) : Nat := pe f\n" == "ok"
-- The type of a pair's second component mentions the first.
#guard uElim "def t (k : Nat) (f : Dep (cons k nil, inl (<i> cons k nil)) -> Nat) : Nat := pe f\n"
  == "ok"
-- The component of a path constructor.
#guard uElim "def t (k : Nat) (f : Pi (z : Pushout (Sum Nat Nat) (Sum Nat Nat) (Sum Nat Nat)\n\
  \x20 ident ident) -> PushFam z -> Nat) : Path Nat 0 0 :=\n\
  \x20 <i> pe (f (glueP ident ident (inl k) i))\n" == "ok"
-- The type of an application at a constructor form.
#guard uElim "def t (k : Nat) : Nat := pc (g (inl k))\n" == "ok"
-- A constructor form that is itself the solution of an implicit argument.
#guard uElim "def t (k : Nat) (q : Path (Sum Nat Nat) (inl k) (inl k)) : Nat := pc (gi q)\n" == "ok"

/-! ## Binders of the same name

The unfolded `Bind o` binds `k`. An annotated solution under that binder may mention an outer `k`. -/

#guard uElim "def t (k : Nat) (f : Bind (inl 0) -> Nat) : Nat := pe f\n" == "ok"
#guard uElim "def t (k : Nat) (f : Bind (inl k) -> Nat) : Nat := pe f\n" == "ok"
#guard uElim "def t (n : Nat) (f : Bind (inl n) -> Nat) : Nat := pe f\n" == "ok"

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

/-! ## A motive with a `match` in it (#647)

In each branch the motive stands at the branch's constructor form, and an argument that is left out is
solved from it. Each was `CANNOT_INFER` before the branch's type named the type of that form. -/

private def uMotive (body : String) : String := uElimCode (
  "module UElim\n\
   def tr {A : U 0} {x y z : A} (p : x = y) (q : y = z) : x = z :=\n\
   \x20 <i> hcom (El A) 0 1 [(i = 0) \\/ (i = 1) -> j. split [(i = 0) -> x | (i = 1) -> q @ j]] (p @ i)\n\
   def c (n : Nat) : n = n := <i> n\n\
   def f (d : Sum Nat Nat) : Nat := match d with | inl _ => 0 | inr _ => 1 end\n\
   def l (d : List Nat) : Nat := match d with | nil => 0 | cons _ _ => 1 end\n" ++ body)

#guard uMotive "theorem a (d : Sum Nat Nat) : f d = f d :=\n\
  \x20 match d return (e. match e with | inl _ => 0 | inr _ => 1 end = f e) with\n\
  \x20 | inl _ => tr (c 0) (c 0)\n  | inr _ => tr (c 1) (c 1)\n  end\n" == "ok"
#guard uMotive "theorem a (d : List Nat) : l d = l d :=\n\
  \x20 match d return (e. match e with | nil => 0 | cons _ _ => 1 end = l e) with\n\
  \x20 | nil => tr (c 0) (c 0)\n  | cons _ _ => tr (c 1) (c 1)\n  end\n" == "ok"
#guard uMotive "theorem a (d : Sum Nat Nat) : f d = f d :=\n\
  \x20 sumRec (e. match e with | inl _ => 0 | inr _ => 1 end = f e) (_. tr (c 0) (c 0)) (_. tr (c 1) (c 1)) d\n" == "ok"
#guard uMotive "theorem a (d : Sum Nat Nat) : match d with | inl _ => 0 | inr _ => 1 end = f d := by {\n\
  \x20 cases d;\n  exact tr (c 0) (c 0);\n  exact tr (c 1) (c 1)\n}\n" == "ok"
-- Control: a wrong branch is still refused.
#guard uMotive "theorem a (d : Sum Nat Nat) : f d = f d :=\n\
  \x20 match d return (e. match e with | inl _ => 0 | inr _ => 1 end = f e) with\n\
  \x20 | inl _ => tr (c 1) (c 1)\n  | inr _ => tr (c 1) (c 1)\n  end\n" != "ok"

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
-- The second component's type is taken at the annotated first component.
#guard annotateParts (.binOp .pair uNil uNil) (.sigma ['l'] uListNat (.id uListNat (.lvar 0) (.lvar 0)))
  == (let l : ETm := .binOp .ann uNil uListNat
      .binOp .pair l (.binOp .ann uNil (.id uListNat l l)))
#guard annotateParts (.squash uNil uNil (.var 0)) (.unOp .trunc uNat)
  == (let l : ETm := .binOp .ann uNil (.unOp .trunc uNat)
      .squash l l (.var 0))
#guard annotateParts (.quotEq uNil uNil uNil (.var 0)) (.quot uListNat ['x'] ['y'] (.id uListNat (.lvar 1) (.lvar 0)))
  == (let l : ETm := .binOp .ann uNil uListNat
      .quotEq l l (.binOp .ann uNil (.id uListNat l l)) (.var 0))
#guard annotateParts (.glueP (.lvar 0) (.lam ['c'] uNat uNil) uNil (.var 0))
    (.pushout uNat uListNat uListNat (.lvar 0) (.lvar 0))
  == .glueP (.lvar 0) (.binOp .ann (.lam ['c'] uNat uNil) (.pi .explicit ['_'] uListNat uListNat))
      (.binOp .ann uNil uListNat) (.var 0)
-- The scrutinee of `idRec` and the argument of `unglue` are inferred too.
#guard (ETm.idRec ['y'] ['p'] uNat uNat (.leaf .zero) (.leaf .zero)
  (.idIn (.eq .zero .zero) (.plam ['i'] (.leaf .zero)))).hasUninferableElim
#guard (ETm.unglue (.eq .zero .zero) (.lvar 0) uNat (.leaf .abort)).hasUninferableElim
-- A type that does not show the constructor's former leaves the term as it is.
#guard annotateParts uOne uNat == uOne

end Feijoa.Surface.Tests
