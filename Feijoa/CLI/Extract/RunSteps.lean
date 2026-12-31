import Feijoa.CLI.Extract.Run
import Feijoa.Extract.CoreIR.StepsSound

/-!
# `feijoa extract --run --steps` changes nothing but the count (ADR-33)

`Main.lean` calls `runExtractedSteps` where it calls `runExtracted` without `--steps`. The theorem below
says that the two succeed and fail alike and print the same result, so what `runExtracted_ok` and
`runExtracted_extractSurfaceFromFiles_sound` say of a result holds for this one too. It also says which
number the count is.
-/

namespace Feijoa.CLI

open Feijoa.Extract

/-- **`feijoa extract --run --steps` output (ADR-33):** without the count, the outcome is that of
    `runExtracted`. The count is that of `IRExpr.runSteps` for the extracted program on the decoded
    arguments. -/
theorem runExtractedSteps_eq {α ε : Type} (progOf : α → ExtractedProg) (r : Except ε α) (input : List Char) :
    (runExtractedSteps progOf r input).map (fun o => (o.1, o.2.1)) = runExtracted progOf r input ∧
    ∀ {out : α} {s : List Char} {n : Nat}, runExtractedSteps progOf r input = .ok (out, s, n) →
      ∃ vals : HostArgs (progOf out).sig.inputs,
        decodeArgsChars (progOf out).sig.inputs input = .ok vals ∧
        n = ((progOf out).ir.runSteps (progOf out).sig vals).1 := by
  cases r with
  | error e => exact ⟨rfl, fun h => by cases h⟩
  | ok o =>
      simp only [runExtractedSteps, runExtracted, evalExtracted, runExportedChars, IRExpr.run_eq]
      cases hd : decodeArgsChars (progOf o).sig.inputs input with
      | error e => exact ⟨rfl, fun h => by cases h⟩
      | ok vals =>
          refine ⟨?_, fun h => ?_⟩
          · simp only [Except.map, IRExpr.runSteps_eq]
          · injection h with h
            injection h with hOut h
            injection h with _ hn
            subst hOut
            exact ⟨vals, hd, hn.symm⟩

end Feijoa.CLI
