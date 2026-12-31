import Feijoa.CLI.Extract.Sound
import Feijoa.CLI.Extract.Run

/-!
# `feijoa extract --run` composed with the extraction theorems (issues #216, #386)

`Main.lean` calls `runExtracted (fun o => o.prog) (extractSurfaceFromFiles …) input`. The theorem below
composes `runExtracted_ok` with `extractSurfaceFromFiles_sound` on exactly that call: a success came
from a successful extraction of the same files and entry, the extracted program is related to the
entry's source constant by `ExtRel`, the input decodes as `vals`, and the printed characters are
`encodeJsonChars` of `evalArgs … (out.prog.ir.eval ()) vals`.

Its statement names the `String` boundary function `extractSurfaceFromFiles`, so it depends on
`Classical.choice`, which Lean's `String` handling brings in; the proof adds none. The owner put it
on the boundary allowlist on 2026-12-19 (issue #386, ADR-05). The generic `runExtracted_ok` it uses
stays within `[propext, Quot.sound]`.
-/

namespace Feijoa.CLI

open Feijoa.Extract

/-- **`feijoa extract --run` output (issue #386):** a success of the call `Main.lean` makes
    prints `encodeJsonChars` of `evalArgs` applied to `IRExpr.eval` of a program that
    `extractSurfaceFromFiles` returned for the same files and entry, and that program is related to
    the entry's source constant by `ExtRel`. -/
theorem runExtracted_extractSurfaceFromFiles_sound {files : ModulePath → Option String}
    {root : ModulePath} {entry : String} {fuel : Nat} {allowErasedAssumptions liftBool : Bool}
    {input : List Char} {out : ExtractSurfaceFileOutput} {s : List Char}
    (h : runExtracted (fun o => o.prog)
      (extractSurfaceFromFiles files root entry fuel false allowErasedAssumptions liftBool) input
        = .ok (out, s)) :
    extractSurfaceFromFiles files root entry fuel false allowErasedAssumptions liftBool = .ok out ∧
    ExtRel out.surfaceReport.coreReport.sig out.entryDecl.core.ty (.const out.entryDecl.declId [])
      (some out.prog.sig.toIRTy) (out.prog.ir.eval ()) ∧
    ∃ vals : HostArgs out.prog.sig.inputs,
      decodeArgsChars out.prog.sig.inputs input = .ok vals ∧
      s = encodeJsonChars out.prog.sig.output
        (evalArgs out.prog.sig.inputs out.prog.sig.output (out.prog.ir.eval ()) vals) := by
  obtain ⟨hr, hRun⟩ := runExtracted_ok h
  exact ⟨hr, (extractSurfaceFromFiles_sound hr).2.2.2.2.2.2.2.1, hRun⟩

end Feijoa.CLI
