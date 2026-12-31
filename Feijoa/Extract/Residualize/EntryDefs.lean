import Feijoa.Extract.Residualize.LowerDefs

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 8. Top-Level Entry-Point Extraction (`extractToIR`) & `extract_sound` -/

/-- Match an `IRTy` against a first-order observable `DataTy`. -/
def irTyToDataTy : IRTy → Option DataTy
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .pair A B => do
      let dA ← irTyToDataTy A
      let dB ← irTyToDataTy B
      some (.pair dA dB)
  | .sum A B => do
      let dA ← irTyToDataTy A
      let dB ← irTyToDataTy B
      some (.sum dA dB)
  | .list A => do
      let dA ← irTyToDataTy A
      some (.list dA)
  | .arr _ _ => none

def irTyToExportSig : IRTy → Option ExportSig
  | .arr A B => do
      let dA ← irTyToDataTy A
      let es ← irTyToExportSig B
      some { inputs := dA :: es.inputs, output := es.output }
  | T => do
      let dOut ← irTyToDataTy T
      some { inputs := [], output := dOut }

structure ExtractedProg where
  sig : ExportSig
  shape : EShape
  ir : IRExpr [] sig.toIRTy
  deriving DecidableEq, Repr

/-- True iff the decoded entry erasure shape carries caller-supplied erased proof
    obligations (guaranteed meaningful by `extractToIRWith_noPreconds_sound`). -/
def ExtractedProg.hasErasedInputPreconds (p : ExtractedProg) : Bool :=
  p.shape.hasErasedInput

/-- Whether the function has an input of type `Empty`, so that nobody can call it. -/
def hasEmptyInput {d n : Nat} : Ty d n → Bool
  | .pi .empty _ => true
  | .pi _ B => hasEmptyInput B
  | _ => false

/-- Parameterized Stage 1 extractor: checks entry admissibility (`defDecl`, zero reachable
    `axiomDecl` or `opaqueDecl`, monomorphic `levelParams = 0`), normalizes `F3` entry types
    (`El`/static `Glue`), erases `PathP` proofs, verifies observable `ExportSig`, and lowers
    to typed `CoreIR` (with optional `--lift-bool` hoisting when `liftBool = true`). -/
def extractToIRWith (fuel : Nat) (S : Sig) (entry : DeclId) (liftBool : Bool := false) :
    Except ExtractErr ExtractedProg :=
  match S.lookup entry with
  | none => .error (.unknownEntry entry)
  | some ⟨_, .axiomDecl, _⟩ => .error (.dependsOnAxiom [entry] entry)
  | some ⟨_, .opaqueDecl _, _⟩ => .error (.dependsOnOpaque [entry] entry)
  | some ⟨_, .defDecl _, _ + 1⟩ => .error .nonDataExportType
  | some ⟨A, .defDecl body, 0⟩ =>
      match extEntryTy fuel S A with
      | none => .error (.fuelExhausted [entry])
      | some A' =>
          -- Inside a program, types and proofs by recursion are left out, but callers must be able to read the type
          -- of the program itself, and to call it.
          if !A'.isF2Skeleton then .error (.liveCubicalOp [])
          else if hasEmptyInput A' then .error .unsupportedEmptyType
          else do
            let sh ← eraseCoreShape A'
            match sh.toIR with
            | none => .error .erasedExportType
            | some T =>
                match irTyToExportSig T with
                | none => .error .nonDataExportType
                | some es => do
                    let res ← (lowerTm liftBool fuel S { chain := [entry] } .nil body (some (.of A'))).mapError .core
                    let ir ← expectIR es.toIRTy res
                    .ok { sig := es, shape := sh, ir := ir.optCase.optNat.optDemand }

/-- Top-level Stage 1 extractor (strict mode, `liftBool = false`). -/
def extractToIR (fuel : Nat) (S : Sig) (entry : DeclId) : Except ExtractErr ExtractedProg :=
  extractToIRWith fuel S entry false


end Feijoa.Extract
