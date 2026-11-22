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
