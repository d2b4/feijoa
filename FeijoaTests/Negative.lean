import Feijoa.Cubical
import Feijoa.Rules.Judgments
import Feijoa.Kernel.Check.Defs
import FeijoaTests.CoreText
import Feijoa.Extract.Residualize.EntryDefs
import Feijoa.CLI.Json.Defs

/-!
# Feijoa Negative Test Corpus (`FeijoaTests.Negative`)

Mandatory rejection tests covering scope violations, false path boundaries,
judgmental-vs-extensional separation, type errors, fuel exhaustion, statement
faithfulness, and unsafe export rejection (`docs/design/correctness.md`).
-/

-- The guards below compare the annotations of `unglue` and `glueTm` after evaluation (`GlueCmp`).
attribute [local instance] Feijoa.Kernel.GlueCmp.evaluated

namespace FeijoaTests.Negative

open Feijoa
open Feijoa.Cubical

/-! ## Scope & Syntax Rejection (`F0` baseline) -/

#guard (Term.var 0).isScoped 0 = false
#guard (Term.lam (.app (.var 1) (.var 0))).isScoped 0 = false
#guard (Term.lam (.app (.var 0) (.var 1))).isScoped 0 = false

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
#guard
    checkType 32 .nil [] nil0 (.plam .zero) (.pathP .nat (.succ .zero) .zero) =
      .error .leftBoundaryMismatch

-- Right path boundary mismatch (`zero` vs `succ zero`).
#guard
    checkType 32 .nil [] nil0 (.plam .zero) (.pathP .nat .zero (.succ .zero)) =
      .error .rightBoundaryMismatch

-- Extensional-only Boolean equality (`λ b => boolRec Bool b true false` vs `λ b => b`)
-- is NOT judgmentally equal in `F1`.
private def boolIdFun : Tm 0 0 := .lam .bool (.var 0)
private def boolEtaFun : Tm 0 0 := .lam .bool (.boolRec .bool (.var 0) .true .false)

#guard
    checkType 32 .nil [] nil0 (.plam boolIdFun.dshift) (.pathP (.pi .bool .bool) boolIdFun boolEtaFun) =
      .error .rightBoundaryMismatch

-- Ill-typed application: non-function head and argument type mismatch.
#guard
    inferType 32 .nil [] nil0 (.app .zero .zero) = .error .notPi

#guard
    inferType 32 .nil [] nil0 (.app (.lam .nat (.var 0)) .true) = .error .typeMismatch

-- Unannotated checking-only forms cannot synthesize a type.
#guard
    inferType 32 .nil [] nil0 (.inl .zero) = .error .cannotInfer

#guard
    inferType 32 .nil [] nil0 (.plam .zero) = .error .cannotInfer

-- Unknown global declaration index is rejected.
#guard
    inferType 32 .nil [] nil0 (.const 0) = .error (.unknownConst 0)

-- Opaque declaration must NOT unfold during conversion.
private def opaqueSig : Sig :=
  Sig.nil.snoc { ty := .nat, kind := .opaqueDecl .zero }

#guard
    checkType 32 opaqueSig [] nil0 (.plam (.const 0)) (.pathP .nat (.const 0) .zero) =
      .error .rightBoundaryMismatch

-- Axiom declaration must NOT unfold during conversion.
private def axiomSig : Sig :=
  Sig.nil.snoc { ty := .nat, kind := .axiomDecl }

#guard
    checkType 32 axiomSig [] nil0 (.plam (.const 0)) (.pathP .nat (.const 0) .zero) =
      .error .rightBoundaryMismatch

-- Fuel exhaustion reports `.outOfFuel`, distinct from `.error`.
#guard
    checkType 0 .nil [] nil0 (.plam .zero) (.pathP .nat .zero (.succ .zero)) =
      .outOfFuel .whnf

end KernelF1

/-! ## Fragment `F1` Front-End Rejection Tests -/

section FrontendF1

open Feijoa.Frontend
open Feijoa.CoreText

private def modN (parts : List String) : ModName :=
  parts.map String.toList

private def singleFile (m : ModName) (src : String) : ModName → Option (List Char) :=
  fun k => if k = m then some src.toList else none

-- Unexpected character fails lexing.
#guard
    (match checkCoreCharModules (singleFile (modN ["Bad"]) "module Bad\ndef x : Nat := $") (modN ["Bad"]) 32 with
     | .error (.inModule m (.unexpectedChar _ '$')) => m == modN ["Bad"]
     | _ => false) = true

-- Syntax error (missing `:=` before EOF) fails parsing.
#guard
    (match checkCoreCharModules (singleFile (modN ["Bad"]) "module Bad\ndef x : Nat zero") (modN ["Bad"]) 32 with
     | .error (.inModule m (.unexpectedEof _)) => m == modN ["Bad"]
     | _ => false) = true

-- Syntax error (unexpected token `)` in expression position) fails parsing.
#guard
    (match checkCoreCharModules (singleFile (modN ["Bad"]) "module Bad\ndef x : Nat := )") (modN ["Bad"]) 32 with
     | .error (.inModule m (.expectedToken _)) => m == modN ["Bad"]
     | _ => false) = true

-- Trailing garbage token after a valid declaration fails parsing.
#guard
    (match checkCoreCharModules (singleFile (modN ["Bad"]) "module Bad\ndef x : Nat := zero\n)") (modN ["Bad"]) 32 with
     | .error (.inModule m (.expectedToken _)) => m == modN ["Bad"]
     | _ => false) = true

-- `M10.0n`: in core a numeral after an application spine is a literal argument (a parse error
-- before), a literal equals `succ` of its predecessor, and `0`/`1` after `@` stay dimensions.
#guard (match checkCoreCharModules (singleFile (modN ["Lit"])
    "module Lit\n\
     def f : Pi (n : Nat) -> Nat := fun (n : Nat) => n\n\
     theorem t : PathP (_. Nat) (f 3) (succ 2) := <i> 3\n\
     theorem e : Pi (p : PathP (_. Nat) 0 1) -> PathP (_. Nat) (p @ 0) 0 := fun (p : PathP (_. Nat) 0 1) => <i> p @ 0")
    (modN ["Lit"]) 32 with
  | .ok _ => true
  | _ => false)

-- A numeral ends at a token boundary: `2n` is a lexical error, not the arguments `2` and `n`.
#guard (match checkCoreCharModules (singleFile (modN ["Lit"]) "module Lit\ndef x : Nat := 2n")
    (modN ["Lit"]) 32 with
  | .error (.inModule m (.unexpectedChar _ 'n')) => m == modN ["Lit"]
  | _ => false)

-- A false literal equation is rejected by the kernel.
#guard (match checkCoreCharModules (singleFile (modN ["Lit"])
    "module Lit\ntheorem t : PathP (_. Nat) (succ 2) 4 := <i> 4") (modN ["Lit"]) 32 with
  | .ok _ => false
  | _ => true)

-- Missing imported module is rejected.
#guard
    (match checkCoreCharModules (singleFile (modN ["A"]) "module A\nimport Missing\ndef x : Nat := zero") (modN ["A"]) 32 with
     | .error (.missingModule m) => m = modN ["Missing"]
     | _ => false) = true

-- Module header name mismatch is rejected.
#guard
    (match checkCoreCharModules (singleFile (modN ["A"]) "module B\ndef x : Nat := zero") (modN ["A"]) 32 with
     | .error (.moduleNameMismatch e f) => e = modN ["A"] ∧ f = modN ["B"]
     | _ => false) = true

-- Import cycle (`A` -> `B` -> `A`) is rejected deterministically.
private def cycleFiles : ModName → Option (List Char) := fun m =>
  if m = modN ["A"] then some "module A\nimport B\ndef a : Nat := zero\n".toList
  else if m = modN ["B"] then some "module B\nimport A\ndef b : Nat := zero\n".toList
  else none

#guard
    (match checkCoreCharModules cycleFiles (modN ["A"]) 32 with
     | .error (.importCycle m) => m = modN ["A"]
     | _ => false) = true

-- Duplicate declaration in the same module is rejected.
#guard
    (match checkCoreCharModules (singleFile (modN ["Dup"]) "module Dup\ndef x : Nat := zero\ndef x : Nat := zero") (modN ["Dup"]) 32 with
     | .error (.duplicateDecl _ _ _) => true
     | _ => false) = true

-- Ambiguous unqualified import from two modules exporting `foo` is rejected.
private def ambigFiles : ModName → Option (List Char) := fun m =>
  if m = modN ["A"] then some "module A\ndef foo : Nat := zero\n".toList
  else if m = modN ["B"] then some "module B\ndef foo : Nat := succ zero\n".toList
  else if m = modN ["C"] then some "module C\nimport A\nimport B\ndef bad : Nat := foo\n".toList
  else none

#guard
    (match checkCoreCharModules ambigFiles (modN ["C"]) 32 with
     | .error (.inModule m (.ambiguousName _ _)) => m == modN ["C"]
     | _ => false) = true

-- Last declaration ill-typed MUST be rejected (guards against dropping trailing decls).
#guard
    (match checkCoreCharModules
        (singleFile (modN ["LastBad"]) "module LastBad\ndef ok : Nat := zero\ndef bad : Nat := true")
        (modN ["LastBad"]) 32 with
     | .error (.kernelError _ _ _ .typeMismatch) => true
     | _ => false) = true

private def oneModule (decls : List CoreDecl) : List CoreModule :=
  [{ name := modN ["M"], imports := [], decls := decls }]

-- Kernel-checked witness (#54): `checkCoreModules` rejects a kernel type error in the last declaration.
example :
    (match checkCoreModules (oneModule
        [{ span := ⟨2, 1⟩, kind := .defDecl, name := "ok".toList, ty := .nat, body := some .zero },
         { span := ⟨3, 1⟩, kind := .defDecl, name := "bad".toList, ty := .nat, body := some .true }]) 32 with
     | .error (.kernelError _ _ _ .typeMismatch) => true
     | _ => false) = true := by
  decide

-- False path boundary in `.fj` source is rejected by the kernel.
#guard
    (match checkCoreCharModules
        (singleFile (modN ["PathBad"]) "module PathBad\ntheorem bad : PathP (_. Nat) zero (succ zero) := <i> zero")
        (modN ["PathBad"]) 32 with
     | .error (.kernelError _ _ _ .rightBoundaryMismatch) => true
     | _ => false) = true

-- Kernel-checked witness (#54): `checkCoreModules` rejects a false path boundary.
example :
    (match checkCoreModules (oneModule
        [{ span := ⟨2, 1⟩, kind := .theoremDecl, name := "bad".toList,
           ty := .pathP "_".toList .nat .zero (.succ .zero), body := some (.plam "i".toList .zero) }]) 32 with
     | .error (.kernelError _ _ _ .rightBoundaryMismatch) => true
     | _ => false) = true := by
  decide

-- Fuel exhaustion in the kernel surfaces distinctly as `.kernelOutOfFuel`.
#guard
    (match checkCoreCharModules
        (singleFile (modN ["FuelBad"]) "module FuelBad\ntheorem t : PathP (_. Nat) zero (succ zero) := <i> zero")
        (modN ["FuelBad"]) 0 with
     | .error (.kernelOutOfFuel _ _ _ .conv) => true
     | _ => false) = true

-- F2 front-end negative: uncovered `split` (`i = 0 \/ i = 1` in unrestricted `i`).
set_option maxRecDepth 8192 in
#guard
    (match checkCoreCharModules
        (singleFile (modN ["BadCover"])
          "module BadCover\ndef bad : PathP (_. Nat) zero zero := <i> split [i = 0 -> zero | i = 1 -> zero]")
        (modN ["BadCover"]) 32 with
     | .error (.kernelError _ _ _ .coverNotEntailed) => true
     | _ => false) = true

-- F2 front-end negative: incompatible overlapping `split` branches (`i = 0 /\ j = 0`).
set_option maxRecDepth 8192 in
#guard
    (match checkCoreCharModules
        (singleFile (modN ["BadOverlap"])
          "module BadOverlap\ndef bad : PathP (_. PathP (_. Nat) zero zero) (<i> zero) (<i> zero) :=\n\
           <i> <j> hcom Nat 0 1 [i = 0 \\/ j = 0 -> _. split [i = 0 -> zero | j = 0 -> succ zero]] zero")
        (modN ["BadOverlap"]) 32 with
     | .error (.kernelError _ _ _ .badOverlap) => true
     | _ => false) = true

-- F2 front-end negative: mismatched `com` cap (`zero` vs `succ zero` under `i = 0`).
set_option maxRecDepth 8192 in
#guard
    (match checkCoreCharModules
        (singleFile (modN ["BadCap"])
          "module BadCap\ndef bad : PathP (_. Nat) zero zero :=\n\
           <i> hcom Nat 0 1 [i = 0 -> _. zero] (succ zero)")
        (modN ["BadCap"]) 32 with
     | .error (.kernelError _ _ _ .badCap) => true
     | _ => false) = true

-- F2 front-end negative: `abort` in satisfiable (empty) face context.
#guard
    (match checkCoreCharModules
        (singleFile (modN ["BadAbort"]) "module BadAbort\ndef bad : Nat := abort")
        (modN ["BadAbort"]) 32 with
     | .error (.kernelError _ _ _ .notInconsistent) => true
     | _ => false) = true

-- F2 front-end negative: `fhcom` on non-discrete type (`Unit`).
#guard
    (match checkCoreCharModules
        (singleFile (modN ["BadFhcom"])
          "module BadFhcom\ndef bad : Unit := fhcom Unit 0 1 [0 = 1 -> _. abort] tt")
        (modN ["BadFhcom"]) 32 with
     | .error (.kernelError _ _ _ .notDiscreteType) => true
     | _ => false) = true

end FrontendF1

namespace ExtractF1

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.CoreText
open Feijoa.Extract

private def modN (segs : List String) : ModName := segs.map String.toList

private def singleFile (m : ModName) (src : String) : ModName → Option (List Char) :=
  fun k => if k = m then some src.toList else none

private def checkAndExtract (m : ModName) (src : String) (declId : DeclId) (fuel : Nat := 32) :
    Except ExtractErr ExportSig :=
  match checkCoreCharModules (singleFile m src) m 64 with
  | .error _ => .error (.unknownEntry declId)
  | .ok r =>
      match extractToIR fuel r.sig declId with
      | .ok prog => .ok prog.sig
      | .error e => .error e

-- Reject export depending directly on an `axiom`.
#guard
    (match checkAndExtract (modN ["AxDirect"])
        "module AxDirect\naxiom a : Nat\ndef bad : Nat := a" 1 with
     | .error (.dependsOnAxiom _ 0) => true
     | _ => false) = true

-- Reject export depending transitively on an `axiom` through another `def`.
#guard
    (match checkAndExtract (modN ["AxTrans"])
        "module AxTrans\naxiom a : Nat\ndef mid : Nat := succ a\ndef bad : Nat := succ mid" 2 with
     | .error (.dependsOnAxiom _ 0) => true
     | _ => false) = true

-- Reject export depending on an `opaque` declaration (even when the opaque body is clean).
#guard
    (match checkAndExtract (modN ["OpaqueDep"])
        "module OpaqueDep\nopaque secret : Nat := zero\ndef bad : Nat := succ secret" 1 with
     | .error (.dependsOnOpaque _ 0) => true
     | _ => false) = true

-- Reject export whose type is a pure `PathP` proposition (erases completely).
#guard
    (match checkAndExtract (modN ["PurePath"])
        "module PurePath\ndef p : PathP (_. Nat) zero zero := <i> zero" 0 with
     | .error .erasedExportType => true
     | _ => false) = true

-- Reject export whose type is higher-order `(Nat -> Nat) -> Nat`.
set_option maxRecDepth 8192 in
#guard
    (match checkAndExtract (modN ["HigherOrder"])
        "module HigherOrder\ndef apply0 : Pi (f : Pi (x : Nat) -> Nat) -> Nat := fun (f : Pi (x : Nat) -> Nat) => f zero" 0 with
     | .error .nonDataExportType => true
     | _ => false) = true

-- Reject `emptyRec` with a computational motive (`Empty` itself erases like `PathP`, #410).
set_option maxRecDepth 8192 in
#guard
    (match checkAndExtract (modN ["EmptyOut"])
        "module EmptyOut\ndef exfalso : Pi (e : Empty) -> Nat := fun (e : Empty) => emptyRec (_. Nat) e" 0 with
     | .error .unsupportedEmptyType => true
     | _ => false) = true

-- Reject extraction out of fuel cleanly with `.fuelExhausted`.
#guard
    (match checkAndExtract (modN ["FuelExt"])
        "module FuelExt\ndef x : Nat := zero" 0 0 with
     | .error (.fuelExhausted _) => true
     | _ => false) = true

-- Reject malformed JSON inputs in the verified codec.
example :decodeJsonChars .unit ("nil".toList) = .error .expectedNull := rfl
example :decodeJsonChars .bool ("yes".toList) = .error .expectedBool := rfl
example :decodeJsonChars .nat ("abc".toList) = .error .expectedNat := rfl
example :decodeJsonChars (.sum .nat .bool) ("{\"foo\":1}".toList) = .error .expectedSumTag := rfl
example :decodeJsonChars .nat ("42 extra".toList) = .error .trailingInput := rfl
example :decodeArgsChars [.nat, .nat] ("[1]".toList) = .error .expectedComma := rfl
example :decodeArgsChars [.nat, .nat] ("[1,2,3]".toList) = .error .expectedRBracket := rfl
example :decodeArgsChars [.nat] ("[1] junk".toList) = .error .trailingInput := rfl

end ExtractF1

namespace CofF2

open Feijoa.Syntax
open Feijoa.Kernel

-- Mandatory negative test: rejects Boolean excluded middle `i = 0 ∨ i = 1` on a generic dimension.
#guard
    entailsDec 1 [] (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) = false

-- Rejects `∀ i. (i = 0 ∨ i = 1)` in empty context.
#guard
    entailsDec 0 [] (.call (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))) = false

-- Rejects `i = 0 ⊢ i = 1`.
#guard
    entailsDec 1 [.ceq (.var 0) .zero] (.ceq (.var 0) .one) = false

-- Rejects `i = j ⊢ i = 0` (diagonal does not collapse to endpoint).
#guard
    entailsDec 2 [.ceq (.var 0) (.var 1)] (.ceq (.var 0) .zero) = false

-- Rejects `i = 0 ∨ j = 0 ⊢ i = 0 ∧ j = 0`.
#guard
    entailsDec 2 [.cor (.ceq (.var 0) .zero) (.ceq (.var 1) .zero)]
      (.cand (.ceq (.var 0) .zero) (.ceq (.var 1) .zero)) = false

-- Issue #152 negative control: in a 4-variable binary disjunction (`16` leaves), `15` leaves satisfy
-- `i₀ = 0 ∨ i₁ = 0 ∨ i₂ = 0 ∨ i₃ = 0` and ONLY the very last DFS leaf `(1, 1, 1, 1)` falsifies it.
#guard
    entailsDec 4
      [ .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
      , .cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one)
      , .cor (.ceq (.var 2) .zero) (.ceq (.var 2) .one)
      , .cor (.ceq (.var 3) .zero) (.ceq (.var 3) .one) ]
      (.cor (.cor (.ceq (.var 0) .zero) (.ceq (.var 1) .zero))
            (.cor (.ceq (.var 2) .zero) (.ceq (.var 3) .zero))) = false

-- Issue #152 negative control: a transitive variable chain `i₀ = i₁, i₁ = i₂, i₂ = i₃` is consistent
-- and must NOT collapse to `i₀ = 0` or `⊥`.
#guard
    entailsDec 4
      [.ceq (.var 0) (.var 1), .ceq (.var 1) (.var 2), .ceq (.var 2) (.var 3)]
      (.ceq (.var 0) .zero) = false

end CofF2

/-! ## Fragment `F2` Kernel Rejection Tests (Kan `com`/`fhcom`/`split`/`abort`) -/

section KernelF2

open Feijoa.Syntax
open Feijoa.Kernel

-- Uncovered `split`: `i = 0 ∨ i = 1` is NOT entailed in unrestricted dimension `i`.
#guard
    checkType 32 .nil (d := 1) [] .nil
      (.split (.ceq (.var 0) .zero) .zero (.ceq (.var 0) .one) .zero) .nat =
      .error .coverNotEntailed

-- Incompatible overlapping system: `split` branches disagree on overlap `i = 0 ∧ j = 0`.
#guard
    let φ : Cof 2 := .ceq (.var 0) .zero
    let ψ : Cof 2 := .ceq (.var 1) .zero
    checkType 32 .nil (d := 2) [.cor φ ψ] .nil
      (.split φ .zero ψ (.succ .zero)) .nat =
      .error .badOverlap

-- Mismatched `com` cap: tube `zero` disagrees with cap `succ zero` at `r = 0` under `i = 0`.
#guard
    checkType 32 .nil (d := 1) [] .nil
      (.com .nat .zero .one (.ceq (.var 0) .zero) .zero (.succ .zero)) .nat =
      .error .badCap

-- Wrong `com` endpoint boundary inside `plam` (left/right boundary mismatch).
#guard
    let φ : Cof 1 := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
    let tube : Tm 2 0 :=
      .split (.ceq (.var 1) .zero) .zero (.ceq (.var 1) .one) .zero
    checkType 32 .nil (d := 0) [] .nil
      (.plam (.com .nat .zero .one φ tube .zero)) (.pathP .nat .zero (.succ .zero)) =
      .error .rightBoundaryMismatch

-- Diagonal specialization mismatch: under `i = j`, `i = 0 ∨ j = 1` is NOT a valid cover.
#guard
    checkType 32 .nil (d := 2) [.ceq (.var 0) (.var 1)] .nil
      (.split (.ceq (.var 0) .zero) .zero (.ceq (.var 1) .one) .zero) .nat =
      .error .coverNotEntailed

-- Diagonal overlap mismatch: under `i = j ∧ (i = 0 ∨ j = 0)` — branches `zero` vs `succ zero` disagree!
#guard
    let φ : Cof 2 := .ceq (.var 0) .zero
    let ψ : Cof 2 := .ceq (.var 1) .zero
    checkType 32 .nil (d := 2) [.ceq (.var 0) (.var 1), .cor φ ψ] .nil
      (.split φ .zero ψ (.succ .zero)) .nat =
      .error .badOverlap

-- `abort` rejected under empty (satisfiable) face context.
#guard
    checkType 32 .nil (d := 0) [] .nil .abort .nat =
      .error .notInconsistent

-- `abort` rejected under satisfiable face context `[i = 0]`.
#guard
    checkType 32 .nil (d := 1) [.ceq (.var 0) .zero] .nil .abort .nat =
      .error .notInconsistent

-- Non-discrete `fhcom` head types (`Pi` and `Unit`) are rejected.
#guard
    checkType 32 .nil (d := 0) [] .nil
      (.fhcom (.pi .nat .nat) .zero .one .cbot .abort (.lam .nat (.var 0))) (.pi .nat .nat) =
      .error .notDiscreteType

#guard
    checkType 32 .nil (d := 0) [] .nil
      (.fhcom .unit .zero .one .cbot .abort .tt) .unit =
      .error .notDiscreteType

-- Checking-only `abort` and `split` cannot synthesize a type in `inferType`.
#guard
    inferType 32 .nil (d := 0) [.cbot] .nil .abort =
      .error .cannotInfer

#guard
    inferType 32 .nil (d := 1) [.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)] .nil
      (.split (.ceq (.var 0) .zero) .zero (.ceq (.var 0) .one) .zero) =
      .error .cannotInfer

-- Fuel exhaustion inside `com` cap-conversion checking reports `.outOfFuel .conv` cleanly.
#guard
    checkType 0 .nil (d := 1) [] .nil
      (.com .nat .zero .one (.ceq (.var 0) .zero) .zero (.succ .zero)) .nat =
      .outOfFuel .conv

end KernelF2

/-! ## Fragment `F2` Program Extraction Rejection Tests (`LIVE_CUBICAL_OP`) -/

namespace ExtractF2

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.CoreText
open Feijoa.Extract

private def modN (segs : List String) : ModName := segs.map String.toList

private def checkAndExtract (m : ModName) (src : String) (entry : DeclId)
    (extFuel : Nat := 64) : Except ExtractErr ExtractedProg :=
  match checkCoreCharModules (fun k => if k = m then some src.toList else none) m 64 with
  | .error _ => .error (.unknownEntry 9999)
  | .ok r => extractToIR extFuel r.sig entry

-- Reject live `papp` on a runtime path variable `p : PathP (_. Nat) x x`.
set_option maxRecDepth 8192 in
#guard
    (match checkAndExtract (modN ["LivePapp"])
        "module LivePapp\ndef bad : Pi (x : Nat) -> Pi (p : PathP (_. Nat) x x) -> Nat := fun (x : Nat) => fun (p : PathP (_. Nat) x x) => p @ 0" 0 with
     | .error (.liveCubicalOp _) => true
     | _ => false) = true

-- Reject live `coe` along an abstract runtime universe path `p : PathP (_. U 0) (cNat 0) (cNat 0)`
-- (rejected in both strict mode and `--lift-bool` mode).
set_option maxRecDepth 8192 in
#guard
    (match checkAndExtract (modN ["LiveCom"])
        "module LiveCom\ndef bad : Pi (p : PathP (_. U 0) (cNat 0) (cNat 0)) -> Pi (n : Nat) -> Nat := fun (p : PathP (_. U 0) (cNat 0) (cNat 0)) => fun (n : Nat) => coe (i. El (p @ i)) 0 1 n" 0 with
     | .error (.liveCubicalOp _) => true
     | _ => false) = true

private def codePath : CoreExpr := .pathP "_".toList (.u 0) (.cNat 0) (.cNat 0)

-- Kernel-checked witness (#54): extraction rejects the same live cubical operation.
set_option maxRecDepth 8192 in
example :
    (match checkCoreModules [{ name := modN ["LiveCom"], imports := [], decls :=
        [{ span := ⟨2, 1⟩, kind := .defDecl, name := "bad".toList
           ty := .pi "p".toList codePath (.pi "n".toList .nat .nat)
           body := some (.lam "p".toList codePath (.lam "n".toList .nat
             (.coe "i".toList (.el (.papp (.var "p".toList) (.var "i".toList))) .zero .one
               (.var "n".toList)))) }] }] 64 with
     | .ok r =>
         match extractToIR 64 r.sig 0 with
         | .error (.liveCubicalOp _) => true
         | _ => false
     | .error _ => false) = true := rfl

-- Reject live `coe` over a runtime `Bool`-branched universe path in strict mode (`liftBool = false`),
-- and reject live `coe` over a runtime `Nat`-branched universe path even with `liftBool = true`.
set_option maxRecDepth 8192 in
#guard
    (match checkCoreCharModules
        (fun k => if k = modN ["DynBoolStrict"] then
          some "module DynBoolStrict\ndef bad : Pi (flag : Bool) -> Pi (n : Nat) -> Nat := fun (flag : Bool) => fun (n : Nat) => coe (i. El ((boolRec (_. PathP (_. U 0) (cNat 0) (cNat 0)) flag (<i> cNat 0) (<i> cNat 0)) @ i)) 0 1 n\n".toList
        else none) (modN ["DynBoolStrict"]) 64 with
     | .ok r =>
         match extractToIR 64 r.sig 0 with
         | .error (.liveCubicalOp _) => true
         | _ => false
     | .error _ => false) = true

set_option maxRecDepth 8192 in
#guard
    (match checkCoreCharModules
        (fun k => if k = modN ["DynNatLift"] then
          some "module DynNatLift\ndef bad : Pi (k : Nat) -> Pi (n : Nat) -> Nat := fun (k : Nat) => fun (n : Nat) => coe (i. El ((natRec (_. PathP (_. U 0) (cNat 0) (cNat 0)) (<i> cNat 0) (_ _. <i> cNat 0) k) @ i)) 0 1 n\n".toList
        else none) (modN ["DynNatLift"]) 64 with
     | .ok r =>
         match extractToIRWith 64 r.sig 0 true with
         | .error (.liveCubicalOp _) => true
         | _ => false
     | .error _ => false) = true

end ExtractF2

/-! ## Milestone `M2.6` Hardening Regression Tests (Completeness Discipline & Erased-Field Axioms) -/

namespace HardeningM26

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel

-- Finding 1 counterexample to unrestricted completeness:
-- `fst (pair zero zero)` is declaratively derivable at `Nat`, yet rejected with `.cannotInfer`
-- for EVERY `fuel : Nat` because unannotated `.pair` is checking-only (annotate via `.ann`).
private def unannotatedProj : Tm 0 0 := .fst (.pair .zero .zero)

example : HasType .nil [] .nil unannotatedProj .nat :=
  .fst (.pair (B := .nat) (.nat .nil) (.nat (.snoc .nil (.nat .nil))) (.zero .nil) (.zero .nil))

example (fuel : Nat) :
    checkDecl fuel .nil ⟨.nat, .defDecl unannotatedProj, 0⟩ = .error .cannotInfer := rfl

-- Finding 2 (`Conditional.witness`): an axiom appearing only inside an erased `PathP` field
-- appears in `Conditional.witness`'s checked assumption ledger `[0]` (while `Conditional.clean`
-- has `[]`), so `feijoa extract` rejects it by default (`ENTRY_HAS_ASSUMPTIONS`,
-- exercised end-to-end in `tests/extraction.sh`).
private def condCharSrc : List Char :=
  String.toList
    "module Conditional\n\
     axiom premise : PathP (_. Nat) zero (succ zero)\n\
     def witness : Sigma (s : Nat) * PathP (_. Nat) s (succ zero) := (zero, premise)\n\
     def clean : Nat := zero\n"

private def condCharFiles : Feijoa.Frontend.ModName → Option (List Char) := fun k =>
  if k = ["Conditional".toList] then some condCharSrc else none

set_option maxRecDepth 8192 in
#guard
    (match Feijoa.CoreText.checkCoreCharModules condCharFiles ["Conditional".toList] 64 with
     | .ok r => r.decls.map (fun d => (d.source.name, d.assumptions))
     | .error _ => []) =
      [("premise".toList, [0]), ("witness".toList, [0]), ("clean".toList, [])]

-- Decoded erased-input-precondition classifier (`EShape.hasErasedInput` / `ExtractedProg.hasErasedInputPreconds`)
-- distinguishes total/postcondition-only signatures (`false`) from signatures carrying erased
-- proof obligations (`true`), even across `El`/universe-code spellings or nested return `Sigma`s.
#guard
    (Feijoa.Extract.eraseShape (d := 0) (n := 0)
      (.pi .nat (.pi .nat (.sigma .nat (.pathP .nat .zero .zero))))).hasErasedInput = false

#guard
    (Feijoa.Extract.eraseShape (d := 0) (n := 0)
      (.pi .nat (.pi (.pathP .nat .zero .zero) .nat))).hasErasedInput = true

#guard
    (Feijoa.Extract.eraseShape (d := 0) (n := 0)
      (.pi (.sigma .nat (.pathP .nat .zero .zero)) .nat)).hasErasedInput = true

#guard
    (Feijoa.Extract.eraseShape (d := 0) (n := 0)
      (.pi .nat (.sigma (.pi (.pathP .nat .zero .zero) .nat) (.pathP .nat .zero .zero)))).hasErasedInput = true

private def reviewPrecondSig : Feijoa.Syntax.Sig :=
  let directTy : Feijoa.Syntax.Ty 0 0 :=
    .pi .nat (.pi .nat (.pi (.pathP .nat (.var 1) (.var 0)) .nat))
  let directBody : Feijoa.Syntax.Tm 0 0 :=
    .lam .nat (.lam .nat (.lam (.pathP .nat (.var 1) (.var 0)) (.var 2)))
  let indirectTy : Feijoa.Syntax.Ty 0 0 :=
    .el (.cPi (.cNat 0) (.cPi (.cNat 0) (.cPi (.cPathP (.cNat 0) (.var 1) (.var 0)) (.cNat 0))))
  let sneakyTy : Feijoa.Syntax.Ty 0 0 :=
    .pi .nat (.sigma (.pi (.pathP .nat (.var 0) .zero) .nat) (.pathP .nat (.var 1) (.var 1)))
  let sneakyBody : Feijoa.Syntax.Tm 0 0 :=
    .lam .nat (.pair (.lam (.pathP .nat (.var 0) .zero) (.var 1)) (.plam (.var 0)))
  let boolIdBody : Feijoa.Syntax.Tm 0 0 := .lam .bool (.var 0)
  ((((((Feijoa.Syntax.Sig.nil
    |>.snoc ⟨directTy, .defDecl directBody, 0⟩)
    |>.snoc ⟨indirectTy, .defDecl directBody, 0⟩)
    |>.snoc ⟨sneakyTy, .defDecl sneakyBody, 0⟩)
    |>.snoc ⟨.pi .bool .bool, .defDecl boolIdBody, 0⟩)
    |>.snoc ⟨.pi (.el (.cBool 0)) .bool, .defDecl boolIdBody, 0⟩)
    |>.snoc ⟨.el (.cPi (.cBool 0) (.cBool 0)), .defDecl boolIdBody, 0⟩)

#guard
    ([0, 1, 2, 3, 4, 5].map fun id =>
      (Feijoa.Extract.extractToIR 32 reviewPrecondSig id).toOption.map
        Feijoa.Extract.ExtractedProg.hasErasedInputPreconds) =
    [some true, some true, some true, some false, some false, some false]

end HardeningM26

/-! ## Fragment `F3` Kernel Negative Tests (Universes, Predicativity, `Glue`, Fuel) -/

namespace KernelF3

open Feijoa.Syntax
open Feijoa.Kernel

private abbrev nil0 : Ctx 0 0 := .nil

-- 1. Universe-in-itself (`U 0 : U 0`, `U l : U l`, `U (l+1) : U l`) rejected.
#guard inferType 16 .nil [] nil0 (.cU 0 0) = .error .invalidUniverseLevel
#guard inferType 16 .nil [] nil0 (.cU 1 1) = .error .invalidUniverseLevel
#guard inferType 16 .nil [] nil0 (.cU 1 2) = .error .invalidUniverseLevel

-- 2. Girard / Russell-style self-membership & impredicativity encodings rejected.
-- `cU 2 0 : U 2` cannot inhabit `U 1` (level confusion).
#guard checkType 16 .nil [] nil0 (.cU 2 0) (.u 1) = .error .typeMismatch
-- Self-referential `Π (X : U 0). U 1` at level `1` fails `j < l`.
#guard inferType 16 .nil [] nil0 (.cPi (.cU 1 0) (.cU 1 1)) = .error .invalidUniverseLevel
-- Under `F5b` heterogeneous `cPi`/`cSum`/`cSigma`, `cPi (cU 1 0) (cU 2 1)` lives in `U (lmax 1 2) ≡ U 2`, NOT `U 1`!
#guard checkType 16 .nil [] nil0 (.cPi (.cU 1 0) (.cU 2 1)) (.u 1) = .error .typeMismatch
-- Impredicative `Π (X : U 0). X` lives in `U (lmax 1 0) ≡ U 1`, NOT `U 0`!
#guard
    checkType 16 .nil [] nil0 (.cPi (.cU 1 0) (.lift (.var 0))) (.u 0) = .error .typeMismatch
#guard
    checkType 16 .nil [] nil0 (.cPi (.cU 1 0) (.var 0)) (.u 0) = .error .typeMismatch

-- 3. Level mismatch in `cGlue`, `cPathP`, and heterogeneous `cSum`/`cPi`/`cSigma` lower-level rejection.
#guard checkType 16 .nil [] nil0 (.cSum (.cBool 0) (.cNat 1)) (.u 0) = .error .typeMismatch
#guard checkType 16 .nil [] nil0 (.cPi (.cBool 0) (.cNat 1)) (.u 0) = .error .typeMismatch
#guard checkType 16 .nil [] nil0 (.cSigma (.cBool 0) (.cNat 1)) (.u 0) = .error .typeMismatch
#guard checkType 16 .nil [] nil0 (.cPathP (.cBool 0) .true .true) (.u 1) = .error .typeMismatch
#guard
    inferType 32 .nil [] nil0 (.cGlue .ctop (.cBool 1) (idEquiv .bool) (.cBool 0)) = .error .levelMismatch

-- 3b. `F5b` Universe Polymorphism negative checks (predicativity on `lvar`, arity mismatch, unbound level var).
#guard inferType 16 .nil [] nil0 (.cU (.lvar 0) (.lvar 0)) = .error .invalidUniverseLevel
#guard inferType 16 .nil [] nil0 (.cU (.succ (.lvar 0)) (.succ (.lvar 0))) = .error .invalidUniverseLevel
#guard inferType 16 .nil [] nil0 (.cU (.lvar 1) (.lvar 0)) = .error .invalidUniverseLevel
#guard checkDecl 16 .nil ⟨.u (.lvar 0), .axiomDecl, 0⟩ = .error .unboundLevelVar
#guard checkDecl 16 .nil ⟨.u (.lvar 1), .axiomDecl, 1⟩ = .error .unboundLevelVar
example :
    let polySig := Sig.nil.snoc ⟨.pi (.u (.lvar 0)) (.pi (.el (.var 0)) (.el (.var 1))),
      .defDecl (.lam (.u (.lvar 0)) (.lam (.el (.var 0)) (.var 0))), 1⟩
    inferType 16 polySig [] nil0 (.const 0 []) = .error .levelArityMismatch ∧
    inferType 16 polySig [] nil0 (.const 0 [0, 1]) = .error .levelArityMismatch := ⟨rfl, rfl⟩
#guard
    let monoSig := Sig.nil.snoc ⟨.nat, .defDecl .zero, 0⟩
    inferType 16 monoSig [] nil0 (.const 0 [0]) = .error .levelArityMismatch

-- 4. Non-universe terms rejected by `El`, `lift`, and universe code formers.
#guard checkTyWf 16 .nil [] nil0 (.el .true) = .error .notUniverse
#guard inferType 16 .nil [] nil0 (.lift .true) = .error .notUniverse
#guard inferType 16 .nil [] nil0 (.cSum .true (.cBool 0)) = .error .notUniverse
#guard inferType 16 .nil [] nil0 (.cPi .zero (.cBool 0)) = .error .notUniverse
#guard inferType 16 .nil [] nil0 (.cSigma .tt (.cBool 0)) = .error .notUniverse
#guard inferType 16 .nil [] nil0 (.cPathP .true .true .true) = .error .notUniverse
#guard inferType 16 .nil [] nil0 (.cGlue .ctop (.cBool 0) (idEquiv .bool) .true) = .error .notUniverse

-- 5. `Glue` with non-equivalence `e` rejected (both wrong type and bogus contraction witness).
#guard checkTyWf 16 .nil [] nil0 (.glue .ctop .bool .true .bool) = .error .typeMismatch
#guard
    checkTyWf 32 .nil [] nil0
      (.glue .ctop .bool (.pair (.lam .bool .true) .zero) .bool) = .error .typeMismatch

-- 6. `glueTm` boundary mismatch (`app (fst e) t ≠ a` under `φ`) rejected.
#guard
    inferType 32 .nil [] nil0
      (.glueTm .ctop .bool (idEquiv .bool) .bool .true .false) = .error .badGlueBoundary

-- 7. `unglue` on non-`Glue` term and mismatched `Glue` annotations rejected.
#guard
    inferType 16 .nil [] nil0
      (.unglue .cbot (idEquiv .bool) .bool .true) = .error .notGlue
#guard
    inferType 32 .nil [] nil0
      (.unglue .cbot (idEquiv .bool) .nat
        (.glueTm .cbot .bool (idEquiv .bool) .bool .abort .true)) = .error .glueEquivMismatch

-- 8. Fuel exhaustion inside `com` in `Glue` returns `.outOfFuel`.
#guard
    let uaId : Tm 0 0 :=
      .plam (.cGlue (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
        (.cBool 0)
        (.split (.ceq (.var 0) .zero) (idEquiv .bool).dshift
                (.ceq (.var 0) .one) (idEquiv .bool).dshift)
        (.cBool 0))
    let t : Tm 0 0 := Tm.coe (.el (.papp uaId.dshift (.var 0))) .zero .one .true
    (match convTm 1 .nil [] nil0 t .true .bool with
     | .outOfFuel _ => true
     | _ => false) = true

-- 9. `F3` Core Frontend + Kernel end-to-end negative checks (`checkCoreCharModules`).
private def f3FrontCheck (mod : String) (src : String) :
    Except Feijoa.Frontend.FrontErr Feijoa.Frontend.CheckCharReport :=
  Feijoa.CoreText.checkCoreCharModules
    (fun m => if m = [mod.toList] then some src.toList else none)
    [mod.toList] 32

set_option maxRecDepth 8192 in
#guard
    (match f3FrontCheck "BadU" "module BadU\ndef bad : U 0 := cU 0 0\n" with
     | .error (.kernelError ⟨2, 1⟩ _ _ .invalidUniverseLevel) => true
     | _ => false) = true

set_option maxRecDepth 8192 in
#guard
    (match f3FrontCheck "BadLevel" "module BadLevel\ndef bad : U 0 := cSum (cBool 0) (cNat 1)\n" with
     | .error (.kernelError ⟨2, 1⟩ _ _ .typeMismatch) => true
     | _ => false) = true

set_option maxRecDepth 8192 in
#guard
    (match f3FrontCheck "BadGlueLevel" "module BadGlueLevel\ndef bad : U 0 := cGlue [0 = 0 -> (cBool 1, true)] (cBool 0)\n" with
     | .error (.kernelError ⟨2, 1⟩ _ _ .levelMismatch) => true
     | _ => false) = true

set_option maxRecDepth 8192 in
#guard
    (match f3FrontCheck "BadGlueEq" "module BadGlueEq\ndef bad : U 0 := cGlue [0 = 0 -> (cBool 0, true)] (cBool 0)\n" with
     | .error (.kernelError ⟨2, 1⟩ _ _ .typeMismatch) => true
     | _ => false) = true

set_option maxRecDepth 8192 in
#guard
    (match f3FrontCheck "BadUNat" "module BadUNat\ndef bad : U x := cBool 0\n" with
     | .error (.inModule m (.unknownLevelVar ⟨2, 1⟩ ['x'])) => m == modN ["BadUNat"]
     | _ => false) = true

set_option maxRecDepth 8192 in
#guard
    (match f3FrontCheck "BadULvl" "module BadULvl\ndef bad : U -> := cBool 0\n" with
     | .error (.inModule m (.expectedLevel ⟨2, 13⟩)) => m == modN ["BadULvl"]
     | _ => false) = true

set_option maxRecDepth 8192 in
#guard
    (match f3FrontCheck "BadDupLvl" "module BadDupLvl\ndef bad.{u, u} : U u := cBool u\n" with
     | .error (.inModule m (.duplicateLevelParam ⟨2, 1⟩ ['u'])) => m == modN ["BadDupLvl"]
     | _ => false) = true

set_option maxRecDepth 8192 in
#guard
    (match f3FrontCheck "BadLvlArity" "module BadLvlArity\ndef id.{u} : U u := cBool u\ndef bad : U 0 := id.{0, 1}\n" with
     | .error (.kernelError ⟨3, 1⟩ _ _ .levelArityMismatch) => true
     | _ => false) = true

end KernelF3

/-! ## Fragment `F4` (`M4.1`) `List A` Kernel Rejection Tests -/

section KernelList

open Feijoa.Syntax
open Feijoa.Kernel

private abbrev nil0L : Ctx 0 0 := .nil

-- 1. `nil` and `cons` are checking-only and fail synthesis with `.cannotInfer`.
#guard inferType 16 .nil [] nil0L .nil = .error .cannotInfer
#guard inferType 16 .nil [] nil0L (.cons .zero .nil) = .error .cannotInfer

-- 2. `nil` and `cons` checked against a non-list type fail with `.notList`.
#guard checkType 16 .nil [] nil0L .nil .nat = .error .notList
#guard checkType 16 .nil [] nil0L (.cons .zero .nil) .bool = .error .notList

-- 3. `cons` head or tail element-type mismatch fails with `.typeMismatch`.
#guard checkType 16 .nil [] nil0L (.cons .true .nil) (.list .nat) = .error .typeMismatch
#guard checkType 16 .nil [] nil0L (.cons .zero .true) (.list .nat) = .error .typeMismatch

-- 4. `listRec` rejects non-list scrutinees with `.notList` and ill-typed branches with `.typeMismatch`.
#guard
    inferType 16 .nil [] nil0L (.listRec .nat .zero (.var 0) .zero) = .error .notList
#guard
    inferType 16 .nil [] nil0L
      (.listRec .nat .true (.var 0) (.ann .nil (.list .nat))) = .error .typeMismatch
#guard
    inferType 16 .nil [] nil0L
      (.listRec .nat .zero .true (.ann .nil (.list .nat))) = .error .typeMismatch

-- 5. `cList` rejects non-universe code arguments with `.notUniverse`.
#guard inferType 16 .nil [] nil0L (.cList .zero) = .error .notUniverse

-- 6. `M4.2` Malformed JSON list inputs rejected cleanly by verified `Codec`.
example :Feijoa.Extract.decodeJsonChars (.list .nat) "[1, 2".toList = .error .expectedRBracket := rfl
example :Feijoa.Extract.decodeJsonChars (.list .nat) "[1,,2]".toList = .error .expectedNat := rfl
example :Feijoa.Extract.decodeJsonChars (.list .nat) "1,2]".toList = .error .expectedLBracket := rfl
example :Feijoa.Extract.decodeJsonChars (.list .nat) "[true]".toList = .error .expectedNat := rfl
example :Feijoa.Extract.decodeJsonChars (.list .nat) "[] extra".toList = .error .trailingInput := rfl

-- 7. `M4.2` Core Frontend + Kernel negative checks for `List` / `listRec` / `cList`.
private def listFrontCheck (mod : String) (src : String) :
    Except Feijoa.Frontend.FrontErr Feijoa.Frontend.CheckCharReport :=
  Feijoa.CoreText.checkCoreCharModules
    (fun m => if m = [mod.toList] then some src.toList else none)
    [mod.toList] 32

set_option maxRecDepth 8192 in
#guard
    (match listFrontCheck "BadListRec"
        "module BadListRec\ndef bad : Nat := listRec (_. Nat) zero (h t r. succ r) zero\n" with
     | .error (.kernelError ⟨2, 1⟩ _ _ .notList) => true
     | _ => false) = true

set_option maxRecDepth 8192 in
#guard
    (match listFrontCheck "BadNil"
        "module BadNil\ndef bad : Nat := nil\n" with
     | .error (.kernelError ⟨2, 1⟩ _ _ .notList) => true
     | _ => false) = true

set_option maxRecDepth 8192 in
#guard
    (match listFrontCheck "BadConsElem"
        "module BadConsElem\ndef bad : List Nat := cons true nil\n" with
     | .error (.kernelError ⟨2, 1⟩ _ _ .typeMismatch) => true
     | _ => false) = true

end KernelList

/-! ## Fragment `F4` (`M4.3`) Circle HIT `S¹` Rejection Tests -/

section KernelS1

open Feijoa.Syntax
open Feijoa.Kernel

private abbrev nil0S1 : Ctx 0 0 := .nil

-- 1. `s1Rec` rejects left boundary mismatch `l⟨0/i⟩ ≢ b`.
#guard
    inferType 32 .nil [] nil0S1
      (.s1Rec .nat .zero (.succ .zero) .base) = .error .leftBoundaryMismatch

-- 2. `s1Rec` rejects right boundary mismatch `l⟨1/i⟩ ≢ b`.
#guard
    inferType 32 .nil [] (.snoc nil0S1 (.pathP .nat .zero (.succ .zero)))
      (.s1Rec .nat .zero (.papp (.var 0) (.var 0)) .base) =
      .error .rightBoundaryMismatch

-- 3. `s1Rec` rejects non-`S1` scrutinee.
#guard
    inferType 32 .nil [] nil0S1 (.s1Rec .nat .zero .zero .zero) = .error .typeMismatch

-- 4. Conversion rejects `<i> loop i ≡ <i> base` at `PathP (_. S1) base base`.
#guard
    convTm 32 .nil [] nil0S1
      (.plam (.loop (.var 0))) (.plam .base) (.pathP .s1 .base .base) =
      .ok false

-- 5. Extraction rejects a function taking `S1` as a runtime argument (`liveCubicalOp`).
private def badS1FnSig : Sig :=
  Sig.nil.snoc ⟨.pi .s1 .nat, .defDecl (.lam .s1 (.s1Rec .nat .zero .zero (.var 0))), 0⟩

#guard
    (match Feijoa.Extract.extractToIR 32 badS1FnSig 0 with
     | .error (.liveCubicalOp _) => true
     | _ => false) = true

-- 6. The core front end rejects `s1Rec` with unbound dimension variable in `loop`.
private def badS1DimSrc : String :=
  "module BadS1Dim\n" ++
  "def bad : S1 := loop i\n"

set_option maxRecDepth 4096 in
#guard
    (match Feijoa.CoreText.checkCoreCharModules
        (fun m => if m = ["BadS1Dim".toList] then some badS1DimSrc.toList else none)
        ["BadS1Dim".toList] 32 with
     | .error (.inModule m (.unknownDimVar _ _)) => m == ["BadS1Dim".toList]
     | _ => false) = true

-- 7. The core front end rejects `S1` in term position and `base` in type position.
private def badS1PosSrc : String :=
  "module BadS1Pos\n" ++
  "def bad : base := S1\n"

set_option maxRecDepth 4096 in
#guard
    (match Feijoa.CoreText.checkCoreCharModules
        (fun m => if m = ["BadS1Pos".toList] then some badS1PosSrc.toList else none)
        ["BadS1Pos".toList] 32 with
     | .error (.inModule m (.expectedType _)) => m == ["BadS1Pos".toList]
     | _ => false) = true

end KernelS1

/-! ## `M4.7c` RFC 8259 JSON Escaping & Strict Natural Number Codec Tests -/

section JsonHardening

-- 1. `jsonEscape` escapes every ASCII control character `0x00`–`0x1F`, `"`, and `\` per RFC 8259 §7.
#guard Feijoa.CLI.jsonEscape (String.singleton (Char.ofNat 0)) = "\\u0000"
#guard Feijoa.CLI.jsonEscape (String.singleton (Char.ofNat 1)) = "\\u0001"
#guard Feijoa.CLI.jsonEscape (String.singleton (Char.ofNat 8)) = "\\b"
#guard Feijoa.CLI.jsonEscape (String.singleton (Char.ofNat 9)) = "\\t"
#guard Feijoa.CLI.jsonEscape (String.singleton (Char.ofNat 10)) = "\\n"
#guard Feijoa.CLI.jsonEscape (String.singleton (Char.ofNat 12)) = "\\f"
#guard Feijoa.CLI.jsonEscape (String.singleton (Char.ofNat 13)) = "\\r"
#guard Feijoa.CLI.jsonEscape (String.singleton (Char.ofNat 31)) = "\\u001f"
#guard
    ((List.range 32).all fun code =>
      (Feijoa.CLI.jsonEscape (String.singleton (Char.ofNat code))).toList.all fun c => c.toNat >= 32) = true

-- 2. Strict RFC 8259 §6 JSON natural number codec rejects leading zeros (`00`, `03`, `[03,09]`)
--    while accepting canonical `0` and multi-digit non-zero numerals (`[0,0]`, `[0,42]`).
example :Feijoa.Extract.decodeJsonChars .nat "00".toList = .error .expectedNat := rfl
example :Feijoa.Extract.decodeJsonChars .nat "03".toList = .error .expectedNat := rfl
example :Feijoa.Extract.decodeArgsChars [.nat, .nat] "[03,09]".toList = .error .expectedNat := rfl
example :Feijoa.Extract.decodeArgsChars [.nat, .nat] "[00,1]".toList = .error .expectedNat := rfl
example :Feijoa.Extract.decodeJsonChars .nat "0".toList = .ok 0 := rfl
example :Feijoa.Extract.decodeArgsChars [.nat, .nat] "[0, 42]".toList = .ok (0, (42, ())) := rfl

end JsonHardening

end FeijoaTests.Negative
