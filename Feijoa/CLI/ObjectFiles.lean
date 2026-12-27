import Feijoa.CLI.Check.Defs
import Feijoa.Frontend.ObjectFile.Core
import Feijoa.Frontend.ObjectFile.Elaborate

/-!
# Commands That Use Object Files (`Feijoa.CLI.ObjectFiles`)

`feijoa elaborate` writes the interface file and the core file of one module. `feijoa check --core`
reads core files instead of elaborating. `docs/design/object-files.md` explains the design.

Every command names the files that it reads and writes, and it never falls back to the source when a
file is missing or damaged. So a build system knows exactly what a step depends on.
-/

namespace Feijoa.CLI

open Feijoa.Frontend
open Feijoa.Frontend.ObjectFile

private def ioError (msg : String) : Diagnostic :=
  { severity := .error, stage := .cli, code := "IO_ERROR", message := msg, kind := .io }

private def usageError (msg : String) : Diagnostic :=
  { ioError msg with code := "USAGE_ERROR" }

private def importError (code : String) (mod : ModName) (msg : String) : Diagnostic :=
  { severity := .error, stage := .imports, code, moduleName := some (modNameToString mod),
    message := msg }

def diagnosticOfElabErr : ElabErr → Diagnostic
  | .parse e => diagnosticOfFrontErr e
  | .elab e => diagnosticOfV2ElabErr e
  | .noInterface m i => importError "MISSING_INTERFACE" m
      s!"there is no interface file for its import '{modNameToString i}'; pass one for every module that is imported, directly or not"
  | .twoInterfaces m => importError "DUPLICATE_OBJECT_FILE" m "two interface files hold this module"
  | .cycle m => importError "IMPORT_CYCLE" m "this module imports itself, directly or through others"

def diagnosticOfCoreCheckErr : CoreCheckErr → Diagnostic
  | .front e => diagnosticOfV2FrontErr e
  | .noCore m => importError "MISSING_CORE_FILE" m
      "there is no core file for this module; pass --core for the module and for everything it imports"

/-- Run `act`. If it fails, the diagnostic says what was attempted. -/
private def orIOError {α : Type} (attempt : String) (act : IO α) : ExceptT Diagnostic IO α := do
  match ← act.toBaseIO with
  | .ok x => return x
  | .error e => throw (ioError s!"failed to {attempt}: {e}")

/-- Read an object file with `decode`. -/
private def readObjectFile {α : Type} (decode : ByteArray → Except ReadErr α)
    (path : System.FilePath) : ExceptT Diagnostic IO α := do
  let bytes ← orIOError s!"read '{path}'" (IO.FS.readBinFile path)
  match decode bytes with
  | .ok x => return x
  | .error e =>
      throw { ioError s!"cannot use '{path}': {e.describe}" with code := "BAD_OBJECT_FILE" }

/-- The modules that core files hold, by name. -/
def readCoreFiles (paths : List System.FilePath) :
    ExceptT Diagnostic IO (ModName → Option SModule) := do
  let mut modules : List SModule := []
  for path in paths do
    let m ← readObjectFile decodeCore path
    if modules.any (modNameEq ·.name m.name) then
      throw (importError "DUPLICATE_OBJECT_FILE" m.name "two core files hold this module")
    modules := m :: modules
  return fun name => modules.find? (modNameEq ·.name name)

/-- A name for the file that is the same however its directory is written. -/
private def resolvedPath (path : System.FilePath) : IO System.FilePath := do
  let dir ← IO.FS.realPath (path.parent.getD ".")
  return dir / path.fileName.getD ""

/-- Write files under temporary names and then rename them, so that no reader sees half a file. If
    anything fails, none of them is left. -/
private def writeObjectFiles (files : List (System.FilePath × ByteArray)) :
    ExceptT Diagnostic IO Unit := do
  let pid ← IO.Process.getPID
  let mut resolved : List System.FilePath := []
  for (path, _) in files do
    let r ← orIOError s!"write '{path}'" (resolvedPath path)
    if resolved.contains r then
      throw (usageError "--write-interface and --write-core name the same file")
    resolved := r :: resolved
  let mut made : List System.FilePath := []
  let failed (made : List System.FilePath) (path : System.FilePath) (e : IO.Error) :
      ExceptT Diagnostic IO Unit := do
    for f in made do
      let _ ← (IO.FS.removeFile f).toBaseIO
    throw (ioError s!"failed to write '{path}': {e}")
  for (path, bytes) in files do
    let temporary : System.FilePath := s!"{path}.{pid}-{made.length}.tmp"
    made := made ++ [temporary]
    if let .error e ← (IO.FS.writeBinFile temporary bytes).toBaseIO then failed made path e
  for ((path, _), temporary) in files.zip made do
    match ← (IO.FS.rename temporary path).toBaseIO with
    | .ok () => made := path :: made
    | .error e => failed made path e

structure ElaborateArgs where
  fuel : Nat := 1024
  /-- Report an error as JSON. A successful run prints nothing either way. -/
  json : Bool := false
  file : Option System.FilePath := none
  interfaces : List System.FilePath := []
  writeInterface : Option System.FilePath := none
  writeCore : Option System.FilePath := none

def parseElaborateArgs (acc : ElaborateArgs) : List String → Except String ElaborateArgs
  | [] => .ok { acc with interfaces := acc.interfaces.reverse }
  | "--json" :: rest => parseElaborateArgs { acc with json := true } rest
  | "--interface" :: f :: rest =>
      parseElaborateArgs { acc with interfaces := ⟨f⟩ :: acc.interfaces } rest
  | "--write-interface" :: f :: rest =>
      parseElaborateArgs { acc with writeInterface := some ⟨f⟩ } rest
  | "--write-core" :: f :: rest => parseElaborateArgs { acc with writeCore := some ⟨f⟩ } rest
  | "--fuel" :: n :: rest =>
      match n.toNat? with
      | some n => parseElaborateArgs { acc with fuel := n } rest
      | none => .error s!"invalid --fuel value '{n}' (expected non-negative integer)"
  | arg :: rest =>
      if ["--interface", "--write-interface", "--write-core", "--fuel"].contains arg then
        .error s!"missing argument for {arg}"
      else if arg.startsWith "-" then
        .error s!"unknown option '{arg}' for 'feijoa elaborate'"
      else if acc.file.isSome then .error s!"unexpected extra positional argument '{arg}'"
      else parseElaborateArgs { acc with file := some ⟨arg⟩ } rest

/-- `feijoa elaborate`: elaborate one module against its imports' interface files, and write what
    was asked for. Nothing is checked here. -/
def runElaborate (cfg : ElaborateArgs) (file : System.FilePath) : ExceptT Diagnostic IO Unit := do
  let source ← orIOError s!"read '{file}'" (IO.FS.readFile file)
  let interfaces ← cfg.interfaces.mapM (readObjectFile decodeInterface)
  match elaborate cfg.fuel interfaces source.toList with
  | .error e => throw (diagnosticOfElabErr e)
  | .ok (core, interface) =>
      let encoded (what : String) (path? : Option System.FilePath) (bytes : Unit → Option ByteArray) :
          ExceptT Diagnostic IO (List (System.FilePath × ByteArray)) := do
        let some path := path? | return []
        match bytes () with
        | some b => return [(path, b)]
        | none => throw { ioError s!"cannot store {what} of '{file}': it does not read back the same; this is a defect in feijoa" with
            code := "OBJECT_FILE_DEFECT" }
      writeObjectFiles <|
        (← encoded "the interface" cfg.writeInterface fun _ => encodeInterface interface) ++
        (← encoded "the core" cfg.writeCore fun _ => encodeCore core)

end Feijoa.CLI
