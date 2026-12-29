import Feijoa.CLI.ObjectFiles

/-!
# The Goal Pass Agrees with Elaboration on One Module (`fj-goals`)

`feijoa check` and `feijoa check --goals` must accept the same modules (issue #414). They elaborate a
module in the same way, except that the goal pass records open goals where the other fails. This runs
the goal pass on one module, given the interface file that `feijoa elaborate` wrote for it. It fails if the
pass rejects the module, reports a goal, or gives importers another interface. The interface file may have
been written without the proofs (`--statements`), so run this only after `feijoa elaborate` has accepted the
whole module. Otherwise a wrong proof looks like a disagreement between the two.

The Bazel build (`bazel/feijoa.bzl`) runs it on every module of the library and the examples. Since the
interfaces agree module by module, the goal pass over a module with all its imports should see what it
saw here. That rests on a module getting the same answer inside a larger load as alone, which is tested
(`FeijoaTests/Surface/ImportLocality.lean`) and not proved. So the weekly run also compares the two commands
on the whole library (`tests/goal_parity.py --whole`).

Usage: `fj-goals <output> <source> <its interface file> [<interface file of an import>]...`
-/

open Feijoa.CLI Feijoa.Frontend Feijoa.Frontend.Surface Feijoa.Frontend.ObjectFile

/-- What the goal pass finds wrong with the module, if anything. -/
def disagreement (source : String) (own : ByteArray) (imported : List Interface) : Option String :=
  let result : Except ElabErr (List DisplayGoal × Interface) := do
    let m ← (parseSurfaceChars source.toList).mapError .parse
    let imports := m.imports.map Prod.snd
    let blocks ← blocksOf imported m.name imports
    let (goals, block) ← (inspectSurfaceBlockGoals ({} : ElaborateArgs).fuel blocks m).mapError .elab
    .ok (goals, { name := m.name, imports, globals := block.globals })
  match result with
  | .error e => some s!"the goal pass rejects it: {(diagnosticOfElabErr e).renderHuman}"
  | .ok (goals@(_ :: _), _) => some s!"the goal pass reports goals:\n{renderGoalsHuman goals}"
  | .ok ([], interface) =>
      if (encodeInterface interface).any (· == own) then none
      else some "the goal pass gives importers another interface than feijoa elaborate"

def main (args : List String) : IO UInt32 := do
  let output :: source :: own :: imported := args
    | IO.eprintln "usage: fj-goals <output> <source> <interface> [<interface of an import>]..."; return 2
  let imported ← imported.mapM fun (path : String) => do
    match decodeInterface (← IO.FS.readBinFile path) with
    | .ok i => pure i
    | .error e => throw (IO.userError s!"cannot use '{path}': {e.describe}")
  match disagreement (← IO.FS.readFile source) (← IO.FS.readBinFile own) imported with
  | some problem => IO.eprintln s!"error: {source}: {problem}"; return 1
  | none => IO.FS.writeFile output ""; return 0
