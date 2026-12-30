import Feijoa.CLI.Diagnostics
import Feijoa.CLI.Sha256
import Feijoa.Frontend.ObjectFile.Core

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.ObjectFile (CoreFile)


/-- Dot-separated module identifier string, e.g. `"Examples.NatAdd"`. -/
abbrev ModulePath := String

/-- Convert a dot-separated `ModulePath` to a structured `ModName`. -/
def pathToModName (p : ModulePath) : ModName :=
  (p.splitOn ".").map String.toList

/-- Convert a structured `ModName` back to its canonical dot-separated `ModulePath`. -/
def modNameToPath (m : ModName) : ModulePath :=
  modNameToString m

/-- Lift a `String`-valued immutable file map to a `List Char`-valued module map. -/
def filesToCharMap (files : ModulePath → Option String) : ModName → Option (List Char) :=
  fun m => (files (modNameToPath m)).map String.toList

/-- Pure top-level multi-file validating checker for surface ergonomic `.fj` modules. -/
def checkSurfaceFiles (files : ModulePath → Option String) (root : ModulePath) (fuel : Nat) :
    Except Surface.SurfaceFrontErr Surface.CheckSurfaceReport :=
  Surface.checkSurfaceCharModules (filesToCharMap files) (pathToModName root) fuel

/-- Why a check that reads core files failed. -/
inductive CoreCheckErr where
  | front (err : Surface.SurfaceFrontErr)
  /-- No core file was given for a module that the run needs. -/
  | noCore (mod : ModName)
  /-- The core file of `mod` was made from another source, or against another interface file of
      `imp`. -/
  | outOfDate (mod : ModName) (imp : Option ModName)

/-- The digest by which a core file names the source that it was made from. -/
def sourceDigest (cs : List Char) : ByteArray := sha256 (String.ofList cs).toUTF8

/-- `f` records the digest of the source that `files` gives for `m`. And for each import that `f`
    lists, it records the digest of the interface file that the import's own core file was written
    with. A file that `feijoa elaborate` wrote lists every import, direct or not, and was made from
    what it records; that is not proved here. -/
def CoreCurrent (files : ModName → Option (List Char)) (core : ModName → Option CoreFile)
    (m : ModName) (f : CoreFile) : Prop :=
  (files m).map sourceDigest = some f.source ∧
  ∀ i ∈ f.imports, (core i.1).map (·.interface) = some i.2

instance {files : ModName → Option (List Char)} {core : ModName → Option CoreFile} {m : ModName}
    {f : CoreFile} : Decidable (CoreCurrent files core m f) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The core of `m`, if its core file is up to date. -/
def coreFor (files : ModName → Option (List Char)) (core : ModName → Option CoreFile)
    (m : ModName) : Except CoreCheckErr CoreModule :=
  match core m with
  | none => .error (.noCore m)
  | some f =>
      if CoreCurrent files core m f then .ok f.module
      else if (files m).map sourceDigest = some f.source then
        .error (.outOfDate m ((f.imports.find? fun i =>
          (core i.1).map (·.interface) ≠ some i.2).map Prod.fst))
      else .error (.outOfDate m none)

/-- `feijoa check --core`: the check of `Surface.checkSurfaceCharModules`, with the core of every module taken
    from `core` instead of from the elaborator. The sources are still read and compared with it.

    The matcher does not compare a theorem's proof or the body of an opaque definition with the
    source, and does not settle every term that an author leaves out (issues #154, #225). So a core
    file that is out of date is refused, even if the matcher and the kernel would accept it. -/
def checkFilesFromCore (files : ModName → Option (List Char)) (core : ModName → Option CoreFile)
    (root : ModName) (fuel : Nat) : Except CoreCheckErr Surface.CheckSurfaceReport := do
  let sources ← (Surface.loadSurfaceModuleGraph (fuel + 64) files root).mapError fun e =>
    .front (.parseOrGraph e)
  let cores ← sources.mapM fun m => coreFor files core m.name
  let (env, rep) ← (Surface.checkSurfaceValidatedModules fuel sources cores).mapError fun e =>
    .front (e.explain (Surface.explainKernelErr fuel sources cores))
  .ok { surfaceModules := sources, metaEnv := env, coreReport := rep }

/-- Pure top-level goal inspector for `feijoa check --goals` (non-validating inspection pass). -/
def inspectSurfaceFileGoals (files : ModulePath → Option String) (root : ModulePath) (fuel : Nat) :
    Except Surface.SurfaceFrontErr (List Surface.DisplayGoal) :=
  Surface.inspectSurfaceCharGoals (filesToCharMap files) (pathToModName root) fuel


end Feijoa.CLI
