import FeijoaTests.Surface.Base

/-!
# The rules for core with numbered variables, on their own (`FeijoaTests.Surface.Numbered`)

Pairs of text and core in which a binder hides another of the same name. The validator that read core
with names refused them all, right core or wrong (ADR-31).
-/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend Feijoa.Frontend.Surface

private def says (text core : String) : Bool :=
  matchVerdict [mustParseSurface ("module M\n" ++ text)] [mustParseCore ("module M\n" ++ core)] == 0

-- The pattern `m` hides the parameter `m`, which core binds inside the branch.
private def hidesParam := "def f (n m : Nat) : Nat := match n with | zero => m | succ m => m end\n"
private def hidesParamCore (last : String) := s!"def f : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
  fun (n : Nat) => natRec (x. Pi (m : Nat) -> Nat) (fun (m : Nat) => m) (k ih. fun (m : Nat) => {last}) n\n"
#guard says hidesParam (hidesParamCore "k")
#guard !says hidesParam (hidesParamCore "m")
#guard !says hidesParam (hidesParamCore "(ih m)")

-- `y` is the outer `a`, which the inner `a` hides.
private def hiddenLet := "def f (a : Nat) : Nat -> Nat := let y := a in fun (a : Nat) => y\n"
#guard says hiddenLet "def f : Pi (a : Nat) -> Pi (_ : Nat) -> Nat := fun (a : Nat) => fun (b : Nat) => a\n"
#guard !says hiddenLet "def f : Pi (a : Nat) -> Pi (_ : Nat) -> Nat := fun (a : Nat) => fun (b : Nat) => b\n"

-- Two parameters of one name: the `match` is on the second one.
#guard !says "def f (n n : Nat) : Nat := match n with | zero => zero | succ k => zero end\n"
  "def f : Pi (n : Nat) -> Pi (n : Nat) -> Nat :=\n\
   fun (n : Nat) => natRec (x. Pi (m : Nat) -> Nat) (fun (m : Nat) => zero) (k ih. fun (m : Nat) => zero) n\n"

-- In a branch, `n` is `succ k`, and the induction hypothesis answers `f k` and nothing else.
private def scrutinee (e : String) := s!"def f (n : Nat) : Nat := match n with | zero => zero | succ k => {e} end\n"
private def scrutineeCore (t : String) := s!"def f : Pi (n : Nat) -> Nat :=\n\
  fun (n : Nat) => natRec (x. Nat) zero (k ih. {t}) n\n"
#guard says (scrutinee "n") (scrutineeCore "(succ k)")
#guard !says (scrutinee "n") (scrutineeCore "k")
#guard !says (scrutinee "n") (scrutineeCore "ih")
#guard says (scrutinee "f k") (scrutineeCore "ih")
#guard !says (scrutinee "f n") (scrutineeCore "ih")
#guard !says (scrutinee "f k") (scrutineeCore "k")

-- A bound variable is not the declaration of the same name.
private def hidesDecl := "def b : Nat := zero\ndef f (b : Nat) : Nat := b\n"
private def hidesDeclCore (x : String) := s!"def b : Nat := zero\ndef f : Pi (n : Nat) -> Nat := fun (n : Nat) => {x}\n"
#guard says hidesDecl (hidesDeclCore "n")
#guard !says hidesDecl (hidesDeclCore "b")

-- With `@` too. And a name that no binder has is the declaration, not a variable.
private def atBound := "def b : Nat := zero\ndef f (b : Nat) : Nat := @b\n"
#guard says atBound (hidesDeclCore "n")
#guard !says atBound (hidesDeclCore "b")
private def freeName := "def b : Nat := zero\ndef f (a : Nat) : Nat := b\n"
#guard says freeName (hidesDeclCore "b")
#guard !says freeName (hidesDeclCore "n")

-- A bound name that is applied is not the declaration of that name either.
private def applied (e : String) := s!"def b (n : Nat) : Nat := n\ndef f (b : Nat -> Nat) (n : Nat) : Nat := {e} n\n"
private def appliedCore (x : String) := s!"def b : Pi (n : Nat) -> Nat := fun (n : Nat) => n\n\
  def f : Pi (g : Pi (_ : Nat) -> Nat) -> Pi (n : Nat) -> Nat := fun (g : Pi (_ : Nat) -> Nat) => fun (n : Nat) => {x} n\n"
#guard says (applied "b") (appliedCore "g")
#guard !says (applied "b") (appliedCore "b")
#guard says (applied "@b") (appliedCore "g")
#guard !says (applied "@b") (appliedCore "b")

-- The induction hypothesis may be applied to what is left of the arguments.
private def curried (e : String) := s!"def f (n : Nat) : Nat -> Nat := match n with | zero => fun (m : Nat) => m | succ k => fun (m : Nat) => {e} end\n"
private def curriedCore (t : String) := s!"def f : Pi (n : Nat) -> Pi (_ : Nat) -> Nat :=\n\
  fun (n : Nat) => natRec (x. Pi (_ : Nat) -> Nat) (fun (m : Nat) => m) (k ih. fun (m : Nat) => {t}) n\n"
#guard says (curried "f k m") (curriedCore "(ih m)")
#guard !says (curried "f k m") (curriedCore "(ih k)")
#guard !says (curried "f m k") (curriedCore "(ih k)")
#guard !says (scrutinee "k") (scrutineeCore "ih")

/-! ## Names for a reader

A name is kept unless it would mean another variable, or hide a declaration that is used under it. -/

private def shown (text : String) : String :=
  match elabSurfaceModules 1024 [mustParseSurface ("module M\n" ++ text)] with
  | .ok ms => ((ms.getLast?.bind (·.decls.getLast?)).bind (·.body)).elim "no body" (prettyCoreExpr ·.named)
  | .error _ => "not elaborated"

#guard shown "def f (a : Bool) : Bool -> Bool := fun (a : Bool) => a\n" ==
  "fun (a : Bool) => fun (a : Bool) => a"
#guard shown "def f (a : Bool) : Bool -> Path Bool a a := let y := a in fun (a : Bool) => <i> y\n" ==
  "fun (a : Bool) => fun (a1 : Bool) => <i> a"
#guard shown "def f (p : Path Nat zero zero) : Path Nat zero zero := <i> let y := p @ i in ((<i> y) @ i)\n" ==
  "fun (p : PathP (_. Nat) zero zero) => <i> (<i1> p @ i : PathP (i. Nat) (p @ i) (p @ i)) @ i"
#guard shown "def b : Bool := true\ndef f : Bool -> Path Bool b b := let y := b in fun (b : Bool) => <i> y\n" ==
  "fun (b1 : Bool) => <i> b"

/-! ## The number by which an answer is found (`Placed.key`)

If questions about parts of one size share it, a definition with thousands of such parts takes quadratic time. In each
family one part varies, and its size does not. -/

open Numbered in
/-- All questions that come up from `ps`, for at most `n` levels. -/
private def questions (G : Globals) : Nat → List Placed → List Placed
  | 0, ps => ps
  | n + 1, ps => ps ++ if ps.isEmpty then [] else questions G n (ps.flatMap fun p => (p.ways G).flatten)

open Numbered in
/-- Whether each question about the pairs of `part 0`, …, `part 499` has a number of its own. -/
private def keysDiffer (part : Nat → SurfaceExpr × ETm) : Bool :=
  let parts := (List.range 500).map part
  let e := parts.foldl (fun e p => SurfaceExpr.binOp .pair e p.1) (.leaf .zero)
  let t := parts.foldl (fun t p => ETm.binOp .pair t p.2) (.leaf .zero)
  let qs := questions ⟨[], [], [], [], []⟩ 600 [(Ask.expr ({}, e, t)).place]
  let sorted := (qs.map fun q => (q.key, q.text.id, q.core.id, q.scope.length)).mergeSort fun a b => a.1 ≤ b.1
  qs.length > 1500 && (sorted.zip (sorted.drop 1)).all fun (a, b) => a.1 != b.1 || a == b

private def annText (i : Nat) : SurfaceExpr := .binOp .ann (.leaf (.natLit i)) (.leaf .nat)
private def annCore (i : Nat) : ETm := .binOp .ann (.leaf (.natLit i)) (.leaf .nat)

#guard keysDiffer fun i => (annText i, annCore i)
#guard keysDiffer fun _ => (annText 0, annCore 0)
#guard keysDiffer fun i => (.letIn s!"x{i}".toList none (annText i) (.var s!"x{i}".toList), annCore i)
#guard keysDiffer fun i => (.lam s!"x{i}".toList (some (.leaf .nat)) (annText i), .lam ['x'] (.leaf .nat) (annCore i))

-- Two binders of one name, both used under a third: each new name differs from the names in scope.
private def threeAs : ETm :=
  .lam ['a'] (.leaf .nat) <| .lam ['a'] (.leaf .nat) <| .lam ['a'] (.leaf .nat) <|
    .binOp .pair (.binOp .pair (.lvar 0) (.lvar 1)) (.lvar 2)
#guard prettyCoreExpr threeAs.named == "fun (a : Nat) => fun (a1 : Nat) => fun (a2 : Nat) => ((a2, a1), a)"
#guard threeAs.namedReadsBack
-- A binder `_` that is used gets a name.
#guard prettyCoreExpr (ETm.lam ['_'] (.leaf .nat) (.lvar 0)).named == "fun (x1 : Nat) => x1"

end Feijoa.Surface.Tests
