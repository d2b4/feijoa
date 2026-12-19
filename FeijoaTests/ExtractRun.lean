import Feijoa.CLI

/-!
# `feijoa extract --run` composed with the extraction theorem (issue #216)

`Main.lean` calls `runExtracted id ((extractV2FromFiles …).map (·.prog)) input`. The example
below derives, from `CLI.runExtracted_ok` and `CLI.extractV2FromFiles_sound`, the statement
issue #216 asks for: a success prints `encodeJsonChars` of `evalArgs … (prog.ir.eval ()) vals`,
where `vals` decodes the input and `prog` is the program `extractV2FromFiles_sound` describes
for the same files and entry. It is an `example`, not a pinned theorem, because its statement
names the `String` boundary function `extractV2FromFiles` and so carries `Classical.choice`
(ADR-05); the pinned `runExtracted_ok` stays within `[propext]`.
-/

namespace Feijoa.CLI.ExtractRunTests

open Feijoa.Extract
open Feijoa.CLI

example {files : ModulePath → Option String} {root : ModulePath} {entry : String}
    {fuel : Nat} {allowErasedAssumptions liftBool : Bool} {input : List Char}
    {prog : ExtractedProg} {s : List Char}
    (h : runExtracted id
      ((extractV2FromFiles files root entry fuel false allowErasedAssumptions liftBool).map
        fun o => o.prog) input = .ok (prog, s)) :
    ∃ out : ExtractV2FileOutput,
      extractV2FromFiles files root entry fuel false allowErasedAssumptions liftBool = .ok out ∧
      out.prog = prog ∧
      ExtRel out.v2Report.v1Report.sig out.entryDecl.core.ty (.const out.entryDecl.declId [])
        (some prog.sig.toIRTy) (prog.ir.eval ()) ∧
      ∃ vals : HostArgs prog.sig.inputs,
        decodeArgsChars prog.sig.inputs input = .ok vals ∧
        s = encodeJsonChars prog.sig.output
          (evalArgs prog.sig.inputs prog.sig.output (prog.ir.eval ()) vals) := by
  obtain ⟨hr, hRun⟩ := runExtracted_ok h
  cases hExt : extractV2FromFiles files root entry fuel false allowErasedAssumptions liftBool with
  | error e => rw [hExt] at hr; cases hr
  | ok out =>
      rw [hExt] at hr
      injection hr with hProg
      subst hProg
      have hSound := extractV2FromFiles_sound hExt
      exact ⟨out, rfl, rfl, hSound.2.2.2.2.2.2.2.1, hRun⟩

/-- The same composition under `--v1-strict`, with `extractFromFiles`. -/
example {files : ModulePath → Option String} {root : ModulePath} {entry : String}
    {fuel : Nat} {allowErasedAssumptions liftBool : Bool} {input : List Char}
    {prog : ExtractedProg} {s : List Char}
    (h : runExtracted id
      ((extractFromFiles files root entry fuel false allowErasedAssumptions liftBool).map
        fun o => o.prog) input = .ok (prog, s)) :
    ∃ out : ExtractFileOutput,
      extractFromFiles files root entry fuel false allowErasedAssumptions liftBool = .ok out ∧
      out.prog = prog ∧
      ExtRel out.report.sig out.entryDecl.core.ty (.const out.entryDecl.declId [])
        (some prog.sig.toIRTy) (prog.ir.eval ()) ∧
      ∃ vals : HostArgs prog.sig.inputs,
        decodeArgsChars prog.sig.inputs input = .ok vals ∧
        s = encodeJsonChars prog.sig.output
          (evalArgs prog.sig.inputs prog.sig.output (prog.ir.eval ()) vals) := by
  obtain ⟨hr, hRun⟩ := runExtracted_ok h
  cases hExt : extractFromFiles files root entry fuel false allowErasedAssumptions liftBool with
  | error e => rw [hExt] at hr; cases hr
  | ok out =>
      rw [hExt] at hr
      injection hr with hProg
      subst hProg
      have hSound := extractFromFiles_sound hExt
      exact ⟨out, rfl, rfl, hSound.2.2.2.2.2.2.1, hRun⟩

end Feijoa.CLI.ExtractRunTests
