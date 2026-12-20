import Feijoa.Extract.Residualize.EntryDefs
import Feijoa.Extract.RunExported

/-!
# In-process evaluation of an extracted entry (`feijoa extract --run`, issue #216)

`runExtracted` is the pure function `feijoa extract --run` calls. It takes the result of the
extraction pipeline (`Main.lean` passes `extractV2FromFiles …`, or `extractFromFiles …` under
`--v1-strict`), decodes the JSON arguments with `decodeArgsChars`, evaluates `prog.ir` with the
proved evaluator `IRExpr.eval`, and encodes the result with `encodeJsonChars`. Those three steps
are `runExportedChars` (`Runtime.lean`), which the `main` printed into every extracted Lean file
also calls, through `exportedMain` (issue #411); `--run` applies it to `prog.ir.eval ()` without
printing, elaborating or compiling any per-program text.

`runExtracted_ok` says what a success means. Instantiated with `r := extractV2FromFiles files
root entry fuel false …`, its first clause is the hypothesis of `CLI.extractV2FromFiles_sound`,
so the printed value is `encodeJsonChars` of `evalArgs … (prog.ir.eval ()) vals` for the program
that theorem describes (`RunSound.lean` states and proves that composition). The
theorem is generic in the extraction result so that it stays free of the `String`-boundary
`Classical.choice` the file-level extraction functions carry (ADR-05).
-/

namespace Feijoa.CLI

open Feijoa.Extract

/-- Why `runExtracted` produced no output: extraction failed, or the JSON arguments do not
    decode as values of the entry's input types. -/
inductive RunErr (ε : Type) where
  | extract (err : ε)
  | decode (err : CodecErr)

/-- Decode `input` as the arguments of `prog`, evaluate `prog.ir` with `IRExpr.eval`, and encode
    the result: `runExportedChars`, the pure part every extracted program's `main` runs, applied
    to `IRExpr.eval` of `prog.ir` (issue #411). -/
def evalExtracted (prog : ExtractedProg) (input : List Char) : Except CodecErr (List Char) :=
  runExportedChars prog.sig (prog.ir.eval ()) input

/-- The pure function `feijoa extract --run` calls: run `evalExtracted` on the program of a
    successful extraction `r`, returning the extraction output beside the encoded result. -/
def runExtracted {α ε : Type} (progOf : α → ExtractedProg) (r : Except ε α)
    (input : List Char) : Except (RunErr ε) (α × List Char) :=
  match r with
  | .error e => .error (.extract e)
  | .ok out =>
      match evalExtracted (progOf out) input with
      | .error e => .error (.decode e)
      | .ok s => .ok (out, s)

/-- **`feijoa extract --run` output (issue #216):** a success came from a successful extraction
    `r = .ok out`, the input decodes as `vals`, and the printed characters are
    `encodeJsonChars` of `evalArgs` applied to `IRExpr.eval` of the extracted program. -/
theorem runExtracted_ok {α ε : Type} {progOf : α → ExtractedProg} {r : Except ε α}
    {input : List Char} {out : α} {s : List Char}
    (h : runExtracted progOf r input = .ok (out, s)) :
    r = .ok out ∧
    ∃ vals : HostArgs (progOf out).sig.inputs,
      decodeArgsChars (progOf out).sig.inputs input = .ok vals ∧
      s = encodeJsonChars (progOf out).sig.output
        (evalArgs (progOf out).sig.inputs (progOf out).sig.output ((progOf out).ir.eval ()) vals) := by
  unfold runExtracted at h
  cases r with
  | error e => cases h
  | ok o =>
      dsimp only at h
      unfold evalExtracted at h
      cases hRun : runExportedChars (progOf o).sig ((progOf o).ir.eval ()) input with
      | error e => rw [hRun] at h; cases h
      | ok s' =>
          rw [hRun] at h
          injection h with h
          injection h with hOut hS
          subst hOut; subst hS
          exact ⟨rfl, runExportedChars_ok.mp hRun⟩

end Feijoa.CLI
