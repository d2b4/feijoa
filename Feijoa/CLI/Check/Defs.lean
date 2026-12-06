import Feijoa.CLI.Diagnostics

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Frontend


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

/-- Pure top-level multi-file checker for Fragment `F1` (`V1` annotated `.fj`). -/
def checkFiles (files : ModulePath → Option String) (root : ModulePath) (fuel : Nat) :
    Except FrontErr CheckCharReport :=
  checkCharModules (filesToCharMap files) (pathToModName root) fuel

/-- Pure top-level multi-file certifying checker for `V2` ergonomic `.fj` modules. -/
def checkV2Files (files : ModulePath → Option String) (root : ModulePath) (fuel : Nat) :
    Except V2.V2FrontErr V2.CheckV2Report :=
  V2.checkV2CharModules (filesToCharMap files) (pathToModName root) fuel

/-- Pure top-level hint-assisted `V2` checker (skipping `V2` elaboration on valid cached
    canonical `V1` hints while ALWAYS re-running verified `Validate.lean` + `Kernel`). -/
def checkV2FilesWithHints (files : ModulePath → Option String)
    (hints : ModName → Option SModule) (root : ModulePath) (fuel : Nat) :
    Except V2.V2FrontErr V2.CheckV2Report :=
  V2.checkV2CharModulesWithHints (filesToCharMap files) hints (pathToModName root) fuel

/-- Strict hint-assisted `V2` checker (surfaces tampered hints directly via `Validate.lean`). -/
def checkV2FilesWithHintsStrict (files : ModulePath → Option String)
    (hints : ModName → Option SModule) (root : ModulePath) (fuel : Nat) :
    Except V2.V2FrontErr V2.CheckV2Report :=
  V2.checkV2CharModulesWithHintsStrict (filesToCharMap files) hints (pathToModName root) fuel

/-- Pure top-level goal inspector for `feijoa check --goals` (non-certifying inspection pass). -/
def inspectV2FileGoals (files : ModulePath → Option String) (root : ModulePath) (fuel : Nat) :
    Except V2.V2FrontErr (List V2.DisplayGoal) :=
  V2.inspectV2CharGoals (filesToCharMap files) (pathToModName root) fuel


end Feijoa.CLI
