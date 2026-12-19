import Feijoa.CLI

/-!
# `feijoa extract --run` composed with the extraction theorem (issue #216)

`Main.lean` calls `runExtracted (fun o => o.prog) (extractV2FromFiles …) input`, and
`extractFromFiles …` in place of `extractV2FromFiles …` under `--v1-strict`. The first clause of
`CLI.runExtracted_ok` is then `extractV2FromFiles … = .ok out`, the hypothesis of
`CLI.extractV2FromFiles_sound`. The examples below compose the two on exactly that call into the
statement issue #216 asks for: a success prints `encodeJsonChars` of
`evalArgs … (out.prog.ir.eval ()) vals`, where `vals` decodes the input and `out` is the output
the extraction theorem describes for the same files and entry. They are `example`s, not pinned
theorems, because their statements name the `String` boundary function `extractV2FromFiles` (or
`extractFromFiles`) and so carry `Classical.choice` (ADR-05); the pinned `runExtracted_ok` stays
within `[propext]`.
-/

namespace Feijoa.CLI.ExtractRunTests

open Feijoa.Extract
open Feijoa.CLI

example {files : ModulePath → Option String} {root : ModulePath} {entry : String}
    {fuel : Nat} {allowErasedAssumptions liftBool : Bool} {input : List Char}
    {out : ExtractV2FileOutput} {s : List Char}
    (h : runExtracted (fun o => o.prog)
      (extractV2FromFiles files root entry fuel false allowErasedAssumptions liftBool) input
        = .ok (out, s)) :
    extractV2FromFiles files root entry fuel false allowErasedAssumptions liftBool = .ok out ∧
    ExtRel out.v2Report.v1Report.sig out.entryDecl.core.ty (.const out.entryDecl.declId [])
      (some out.prog.sig.toIRTy) (out.prog.ir.eval ()) ∧
    ∃ vals : HostArgs out.prog.sig.inputs,
      decodeArgsChars out.prog.sig.inputs input = .ok vals ∧
      s = encodeJsonChars out.prog.sig.output
        (evalArgs out.prog.sig.inputs out.prog.sig.output (out.prog.ir.eval ()) vals) := by
  obtain ⟨hr, hRun⟩ := runExtracted_ok h
  exact ⟨hr, (extractV2FromFiles_sound hr).2.2.2.2.2.2.2.1, hRun⟩

/-- The same composition under `--v1-strict`, on the call `runExtracted (fun o => o.prog)
(extractFromFiles …)`. -/
example {files : ModulePath → Option String} {root : ModulePath} {entry : String}
    {fuel : Nat} {allowErasedAssumptions liftBool : Bool} {input : List Char}
    {out : ExtractFileOutput} {s : List Char}
    (h : runExtracted (fun o => o.prog)
      (extractFromFiles files root entry fuel false allowErasedAssumptions liftBool) input
        = .ok (out, s)) :
    extractFromFiles files root entry fuel false allowErasedAssumptions liftBool = .ok out ∧
    ExtRel out.report.sig out.entryDecl.core.ty (.const out.entryDecl.declId [])
      (some out.prog.sig.toIRTy) (out.prog.ir.eval ()) ∧
    ∃ vals : HostArgs out.prog.sig.inputs,
      decodeArgsChars out.prog.sig.inputs input = .ok vals ∧
      s = encodeJsonChars out.prog.sig.output
        (evalArgs out.prog.sig.inputs out.prog.sig.output (out.prog.ir.eval ()) vals) := by
  obtain ⟨hr, hRun⟩ := runExtracted_ok h
  exact ⟨hr, (extractFromFiles_sound hr).2.2.2.2.2.2.1, hRun⟩

end Feijoa.CLI.ExtractRunTests
