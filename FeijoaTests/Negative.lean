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

/-! ## Fragment `F1` Front-End Rejection Tests -/

section FrontendF1

open Feijoa.Frontend

private def modN (parts : List String) : ModName :=
  parts.map String.toList

private def singleFile (m : ModName) (src : String) : ModName → Option (List Char) :=
  fun k => if k = m then some src.toList else none

-- Unexpected character fails lexing.
example :
    (match checkCharModules (singleFile (modN ["Bad"]) "module Bad\ndef x : Nat := $") (modN ["Bad"]) 32 with
     | .error (.unexpectedChar _ '$') => true
     | _ => false) = true := by
  decide

-- Syntax error (missing `:=` before EOF) fails parsing.
example :
    (match checkCharModules (singleFile (modN ["Bad"]) "module Bad\ndef x : Nat zero") (modN ["Bad"]) 32 with
     | .error (.unexpectedEof _) => true
     | _ => false) = true := by
  decide

-- Syntax error (unexpected token `)` in expression position) fails parsing.
example :
    (match checkCharModules (singleFile (modN ["Bad"]) "module Bad\ndef x : Nat := )") (modN ["Bad"]) 32 with
     | .error (.expectedToken _) => true
     | _ => false) = true := by
  decide

-- Trailing garbage token after a valid declaration fails parsing.
example :
    (match checkCharModules (singleFile (modN ["Bad"]) "module Bad\ndef x : Nat := zero\n)") (modN ["Bad"]) 32 with
     | .error (.expectedToken _) => true
     | _ => false) = true := by
  decide

-- Missing imported module is rejected.
example :
    (match checkCharModules (singleFile (modN ["A"]) "module A\nimport Missing\ndef x : Nat := zero") (modN ["A"]) 32 with
     | .error (.missingModule m) => m = modN ["Missing"]
     | _ => false) = true := by
  decide

-- Module header name mismatch is rejected.
example :
    (match checkCharModules (singleFile (modN ["A"]) "module B\ndef x : Nat := zero") (modN ["A"]) 32 with
     | .error (.moduleNameMismatch e f) => e = modN ["A"] ∧ f = modN ["B"]
     | _ => false) = true := by
  decide

-- Import cycle (`A` -> `B` -> `A`) is rejected deterministically.
private def cycleFiles : ModName → Option (List Char) := fun m =>
  if m = modN ["A"] then some "module A\nimport B\ndef a : Nat := zero\n".toList
  else if m = modN ["B"] then some "module B\nimport A\ndef b : Nat := zero\n".toList
  else none

example :
    (match checkCharModules cycleFiles (modN ["A"]) 32 with
     | .error (.importCycle m) => m = modN ["A"]
     | _ => false) = true := by
  decide

-- Duplicate declaration in the same module is rejected.
example :
    (match checkCharModules (singleFile (modN ["Dup"]) "module Dup\ndef x : Nat := zero\ndef x : Nat := zero") (modN ["Dup"]) 32 with
     | .error (.duplicateDecl _ _ _) => true
     | _ => false) = true := by
  decide

-- Ambiguous unqualified import from two modules exporting `foo` is rejected.
private def ambigFiles : ModName → Option (List Char) := fun m =>
  if m = modN ["A"] then some "module A\ndef foo : Nat := zero\n".toList
  else if m = modN ["B"] then some "module B\ndef foo : Nat := succ zero\n".toList
  else if m = modN ["C"] then some "module C\nimport A\nimport B\ndef bad : Nat := foo\n".toList
  else none

example :
    (match checkCharModules ambigFiles (modN ["C"]) 32 with
     | .error (.ambiguousName _ _) => true
     | _ => false) = true := by
  decide

-- Last declaration ill-typed MUST be rejected (guards against dropping trailing decls).
example :
    (match checkCharModules
        (singleFile (modN ["LastBad"]) "module LastBad\ndef ok : Nat := zero\ndef bad : Nat := true")
        (modN ["LastBad"]) 32 with
     | .error (.kernelError _ _ _ .typeMismatch) => true
     | _ => false) = true := by
  decide

-- False path boundary in `.fj` source is rejected by the kernel.
example :
    (match checkCharModules
        (singleFile (modN ["PathBad"]) "module PathBad\ntheorem bad : PathP (_. Nat) zero (succ zero) := <i> zero")
        (modN ["PathBad"]) 32 with
     | .error (.kernelError _ _ _ .rightBoundaryMismatch) => true
     | _ => false) = true := by
  decide

-- Fuel exhaustion in the kernel surfaces distinctly as `.kernelOutOfFuel`.
example :
    (match checkCharModules
        (singleFile (modN ["FuelBad"]) "module FuelBad\ntheorem t : PathP (_. Nat) zero (succ zero) := <i> zero")
        (modN ["FuelBad"]) 0 with
     | .error (.kernelOutOfFuel _ _ _ .conv) => true
     | _ => false) = true := by
  decide

end FrontendF1

end FeijoaTests.Negative
