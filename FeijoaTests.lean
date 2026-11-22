import Feijoa
import FeijoaTests.Negative

open Feijoa

-- A free variable becomes bound when checked in a context with one binder.
example : (Term.var 0).isScoped 0 = false := rfl
example : (Term.var 0).isScoped 1 = true := rfl

-- λx. λy. x y refers to both binders.
example : (Term.lam (.lam (.app (.var 1) (.var 0)))).isScoped 0 = true := rfl

-- Either side of an application can introduce an out-of-scope reference.
example : (Term.lam (.app (.var 1) (.var 0))).isScoped 0 = false := rfl
example : (Term.lam (.app (.var 0) (.var 1))).isScoped 0 = false := rfl

namespace Feijoa.Cubical.Tests

-- The inner binder receives zero. The path application refers to the outer
-- binder and must still see the original dimension after both beta steps.
private def outer : Expr 1 1 :=
  .lineApp (.lineApp (.pathApp 0 (.var 1)) .zero) (.var 0)

example : outer.reduce Dim.var = .pathApp 0 (.var 0) := rfl
example : outer.reduce (fun _ => .zero : Fin 1 → Dim 0) = .pathApp 0 .zero := rfl
example : outer.reduce (fun _ => .one : Fin 1 → Dim 0) = .pathApp 0 .one := rfl

private def shadow : Expr 1 1 :=
  .lineApp (.lineApp (.pathApp 0 (.var 0)) .zero) (.var 0)

example : shadow.reduce Dim.var = .pathApp 0 .zero := rfl

example : negation.check.map Checked.extract = .ok ⟨true, false⟩ := rfl

-- The result applies the line at one, but the other face must also check.
example : ({ negation with left := .input } : Program).emitLean =
    .error .leftMismatch := rfl
example : ({ negation with right := .input } : Program).emitLean =
    .error .rightMismatch := rfl

-- Accept a boundary after Boolean reduction, even with the input still open.
private def identityProgram : Program where
  left := .branch (.lit false) (.lit false) .input
  right := .input
  line := .input
  result := .pathApp 0 .zero

example : identityProgram.check.map Checked.extract = .ok ⟨false, true⟩ := rfl

-- Agreement on the two runtime inputs is not a rule of judgmental equality.
example : ({ identityProgram with right := .branch .input (.lit true) (.lit false) } :
    Program).emitLean = .error .rightMismatch := rfl

-- Keep the result expression independent of the exporter's choice of example.
example : ({ negation with result := .lit true } : Program).check.map Checked.extract =
    .ok ⟨true, true⟩ := rfl
example : ({ negation with result := .lit false } : Program).check.map Checked.extract =
    .ok ⟨false, false⟩ := rfl

end Feijoa.Cubical.Tests

namespace Feijoa.Syntax.Tests

-- Diagonal substitution merges two distinct dimension variables cleanly.
private def twoDimApp : Tm 2 1 :=
  .papp (.papp (.var 0) (.var 1)) (.var 0)

example : twoDimApp.dsubst DSub.diag0 = .papp (.papp (.var 0) (.var 0)) (.var 0) := rfl

-- Commutation of term and dimension substitution under a path abstraction (`plam`).
private def plamVar : Tm 1 1 :=
  .plam (.papp (.var 0) (.var 0))

example (r : Dim 0) (u : Tm 1 0) :
    (plamVar.tsubst1 u).dsubst1 r = (plamVar.dsubst1 r).tsubst1 (u.dsubst1 r) :=
  Tm.tsubst1_dsubst (DSub.single r) plamVar u

-- Snoc signature lookup preserves earlier DeclIds after appending.
private def s0 : Sig := .snoc .nil { ty := .nat, kind := .defDecl .zero }
private def s1 : Sig := .snoc s0 { ty := .bool, kind := .defDecl .true }

example : s0.lookup 0 = some { ty := .nat, kind := .defDecl .zero } := rfl
example : s1.lookup 0 = some { ty := .nat, kind := .defDecl .zero } := rfl
example : s1.lookup 1 = some { ty := .bool, kind := .defDecl .true } := rfl
example : s1.lookup 2 = none := rfl

end Feijoa.Syntax.Tests
