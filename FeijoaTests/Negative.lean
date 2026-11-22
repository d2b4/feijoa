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

/-! ## Fragment `F1` Kernel Rejection Tests -/

section KernelF1

open Feijoa.Syntax
open Feijoa.Kernel

private def nil0 : Ctx 0 0 := .nil

-- Left path boundary mismatch (`zero` vs `succ zero`).
example :
    checkType 32 .nil nil0 (.plam .zero) (.pathP .nat (.succ .zero) .zero) =
      .error .leftBoundaryMismatch := rfl

-- Right path boundary mismatch (`zero` vs `succ zero`).
example :
    checkType 32 .nil nil0 (.plam .zero) (.pathP .nat .zero (.succ .zero)) =
      .error .rightBoundaryMismatch := rfl

-- Extensional-only Boolean equality (`λ b => boolRec Bool b true false` vs `λ b => b`)
-- is NOT judgmentally equal in `F1`.
private def boolIdFun : Tm 0 0 := .lam .bool (.var 0)
private def boolEtaFun : Tm 0 0 := .lam .bool (.boolRec .bool (.var 0) .true .false)

example :
    checkType 32 .nil nil0 (.plam boolIdFun.dshift) (.pathP (.pi .bool .bool) boolIdFun boolEtaFun) =
      .error .rightBoundaryMismatch := rfl

-- Ill-typed application: non-function head and argument type mismatch.
example :
    inferType 32 .nil nil0 (.app .zero .zero) = .error .notPi := rfl

example :
    inferType 32 .nil nil0 (.app (.lam .nat (.var 0)) .true) = .error .typeMismatch := rfl

-- Unannotated checking-only forms cannot synthesize a type.
example :
    inferType 32 .nil nil0 (.inl .zero) = .error .cannotInfer := rfl

example :
    inferType 32 .nil nil0 (.plam .zero) = .error .cannotInfer := rfl

-- Unknown global declaration index is rejected.
example :
    inferType 32 .nil nil0 (.const 0) = .error (.unknownConst 0) := rfl

-- Opaque declaration must NOT unfold during conversion.
private def opaqueSig : Sig :=
  Sig.nil.snoc { ty := .nat, kind := .opaqueDecl .zero }

example :
    checkType 32 opaqueSig nil0 (.plam (.const 0)) (.pathP .nat (.const 0) .zero) =
      .error .rightBoundaryMismatch := rfl

-- Axiom declaration must NOT unfold during conversion.
private def axiomSig : Sig :=
  Sig.nil.snoc { ty := .nat, kind := .axiomDecl }

example :
    checkType 32 axiomSig nil0 (.plam (.const 0)) (.pathP .nat (.const 0) .zero) =
      .error .rightBoundaryMismatch := rfl

-- Fuel exhaustion reports `.outOfFuel`, distinct from `.error`.
example :
    checkType 0 .nil nil0 (.plam .zero) (.pathP .nat .zero (.succ .zero)) =
      .outOfFuel .conv := rfl

end KernelF1

end FeijoaTests.Negative
