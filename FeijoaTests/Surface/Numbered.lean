import FeijoaTests.Surface.Base

/-!
# The rules for core with numbered variables, on their own (`FeijoaTests.Surface.Numbered`)

`Base.checkSurfaceValidatedModules` runs these rules on every pair of text and core in the other files.
Here are pairs that today's validator refuses for the names beside the binders, right core or wrong.
-/

namespace Feijoa.Surface.Tests

private def says (text core : String) : Bool :=
  numberedVerdict [mustParseSurface ("module M\n" ++ text)] [mustParseCore ("module M\n" ++ core)] == 0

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
#guard !says (scrutinee "k") (scrutineeCore "ih")

end Feijoa.Surface.Tests
