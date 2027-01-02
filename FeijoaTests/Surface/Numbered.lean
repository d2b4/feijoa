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
private def hidesParam := "def f (n m : Nat) : Nat := match n with | zero => m | succ m => f m m end\n"
private def hidesParamCore (last : String) := s!"def f : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
  fun (n : Nat) => natRec (x. Pi (m : Nat) -> Nat) (fun (m : Nat) => m) (k ih. fun (m : Nat) => {last}) n\n"
#guard says hidesParam (hidesParamCore "(ih k)")
#guard !says hidesParam (hidesParamCore "k")
#guard !says hidesParam (hidesParamCore "(ih m)")

-- Without a call of itself, a `match` stays under the parameters.
private def plainMatch := "def f (n m : Nat) : Nat := match n with | zero => m | succ m => m end\n"
#guard says plainMatch "def f : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
  fun (n : Nat) => fun (m : Nat) => natRec (x. Nat) m (k ih. k) n\n"
#guard !says plainMatch (hidesParamCore "k")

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
#guard says (scrutinee "(f k, n)") (scrutineeCore "(ih, succ k)")
#guard !says (scrutinee "(f k, n)") (scrutineeCore "(ih, k)")
#guard !says (scrutinee "(f k, n)") (scrutineeCore "(ih, ih)")
#guard !says (scrutinee "(f k, n)") (scrutineeCore "(ih, n)")
-- Without a call of itself, the `match` keeps reading `n` as the parameter.
#guard says (scrutinee "n") (scrutineeCore "n")
#guard !says (scrutinee "n") (scrutineeCore "(succ k)")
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

/-! ## One way at each step (#685)

`y` could stand for either of the two binders of core at each level, so a matcher that tried both took twice as long for
each: 0.3 s at 10. Now the marks of the kept `let`s say which one it is. -/

section
open Numbered

private def named (x : String) (n : Nat) : Name := (x ++ toString n).toList
private def wild : SurfaceExpr := .hole none
private def pairOf (n : Nat) : SurfaceExpr := .binOp .ann (.var (named "r" n) none) (.var (named "s" n) none)
private def twoWays : Nat → SurfaceExpr
  | 0 => .leaf .tt
  | n + 1 => .letIn (named "x" n) none wild (.app (.lam (named "y" n) none
      (.letIn (named "r" n) none (twoWays n) (.letIn (named "s" n) none wild (pairOf n)))) (.var (named "x" n) none))
private def keptLet (mark : Nat) (b : ETm) : ETm :=
  .binOp .app (.binOp .ann (.lam [] (.leaf .unit) b) (.pi .explicit (letName mark) (.leaf .unit) (.leaf .unit))) (.lvar 0)
private def twoWaysCore : Nat → ETm
  | 0 => .leaf .true
  | n + 1 => keptLet (twoWays (n + 1)).size (keptLet (SurfaceExpr.letIn [] none wild (.binOp .ann wild wild)).size
      (.binOp .ann (twoWaysCore n) (.lvar 0)))
#guard !check ⟨"f".toList, [], [], [], []⟩ { vars := 1 } (twoWays 60) (twoWaysCore 60)
end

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

-- Two binders of one name, both used under a third: each new name differs from the names in scope.
private def threeAs : ETm :=
  .lam ['a'] (.leaf .nat) <| .lam ['a'] (.leaf .nat) <| .lam ['a'] (.leaf .nat) <|
    .binOp .pair (.binOp .pair (.lvar 0) (.lvar 1)) (.lvar 2)
#guard prettyCoreExpr threeAs.named == "fun (a : Nat) => fun (a1 : Nat) => fun (a2 : Nat) => ((a2, a1), a)"
#guard threeAs.namedReadsBack
-- A binder `_` that is used gets a name.
#guard prettyCoreExpr (ETm.lam ['_'] (.leaf .nat) (.lvar 0)).named == "fun (x1 : Nat) => x1"

end Feijoa.Surface.Tests
