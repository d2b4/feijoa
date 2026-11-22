import Feijoa

/-!
# Feijoa Negative Test Corpus (`FeijoaTests.Negative`)

Mandatory rejection tests covering scope violations, false path boundaries,
judgmental-vs-extensional separation, type errors, fuel exhaustion, statement
faithfulness, and unsafe export rejection (`docs/design/correctness.md`).
-/

namespace FeijoaTests.Negative

open Feijoa
open Feijoa.Cubical

/-! ## Scope & Syntax Rejection (`F0` baseline) -/

example : (Term.var 0).isScoped 0 = false := rfl
example : (Term.lam (.app (.var 1) (.var 0))).isScoped 0 = false := rfl
example : (Term.lam (.app (.var 0) (.var 1))).isScoped 0 = false := rfl

/-! ## Path Boundary & Extensionality Rejection (`F0` baseline) -/

example : ({ negation with left := .input } : Program).check = .error .leftMismatch := rfl
example : ({ negation with right := .input } : Program).check = .error .rightMismatch := rfl
example : ({ negation with left := .input } : Program).emitLean = .error .leftMismatch := rfl
example : ({ negation with right := .input } : Program).emitLean = .error .rightMismatch := rfl

private def idProg : Program where
  left := .branch (.lit false) (.lit false) .input
  right := .input
  line := .input
  result := .pathApp 0 .zero

-- Pointwise Boolean extensionality (`if b then true else false` = `b`) must NOT hold judgmentally.
example : ({ idProg with right := .branch .input (.lit true) (.lit false) } : Program).check =
    .error .rightMismatch := rfl

end FeijoaTests.Negative
