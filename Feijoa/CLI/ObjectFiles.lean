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

def ioError (msg : String) : Diagnostic :=
  { severity := .error, stage := .cli, code := "IO_ERROR", message := msg, kind := .io }

def usageError (msg : String) : Diagnostic :=
  { ioError msg with code := "USAGE_ERROR" }

def importError (code : String) (mod : ModName) (msg : String) : Diagnostic :=
  { severity := .error, stage := .imports, code, moduleName := some (modNameToString mod),
    message := msg }

/-- `kind` says which files the command was given. -/
def diagnosticOfImportErr (kind : String) : ImportErr → Diagnostic
  | .missing m i => importError "MISSING_INTERFACE" m
      s!"there is no {kind} file for its import '{modNameToString i}'; pass one for every module that is imported, directly or not"
  | .twice m => importError "DUPLICATE_OBJECT_FILE" m s!"two {kind} files hold this module"
  | .cycle m => importError "IMPORT_CYCLE" m "this module imports itself, directly or through others"

def diagnosticOfElabErr : ElabErr → Diagnostic
  | .parse e => diagnosticOfFrontErr e
  | .elab e => diagnosticOfSurfaceElabErr e
  | .imports e => diagnosticOfImportErr "interface" e

def diagnosticOfCoreCheckErr : CoreCheckErr → Diagnostic
  | .front e => diagnosticOfSurfaceFrontErr e
  | .noCore m => importError "MISSING_CORE_FILE" m
      "there is no core file for this module; pass --core for the module and for everything it imports"
  | .outOfDate m none => importError "STALE_CORE_FILE" m
      "its core file was made from another version of the source; run feijoa elaborate on this module again"
  | .outOfDate m (some i) => importError "STALE_CORE_FILE" m
      s!"its core file was made against another version of the interface of '{modNameToString i}'; run feijoa elaborate on this module again"

/-- Run `act`. If it fails, the diagnostic says what was attempted. -/
def orIOError {α : Type} (attempt : String) (act : IO α) : ExceptT Diagnostic IO α := do
  match ← act.toBaseIO with
  | .ok x => return x
  | .error e => throw (ioError s!"failed to {attempt}: {e}")

def readObjectBytes (path : System.FilePath) : ExceptT Diagnostic IO ByteArray :=
  orIOError s!"read '{path}'" (IO.FS.readBinFile path)

def badObjectFile (path : String) (e : ReadErr) : Diagnostic :=
  { ioError s!"cannot use '{path}': {e.describe}" with code := "BAD_OBJECT_FILE" }

/-- Read an object file with `decode`. -/
def readObjectFile {α : Type} (decode : ByteArray → Except ReadErr α)
    (path : System.FilePath) : ExceptT Diagnostic IO α := do
  match decode (← readObjectBytes path) with
  | .ok x => return x
  | .error e => throw (badObjectFile path.toString e)

/-- The modules that core files hold, by name. -/
def readCoreFiles (paths : List System.FilePath) :
    ExceptT Diagnostic IO (ModName → Option CoreFile) := do
  let mut files : List CoreFile := []
  for path in paths do
    let f ← readObjectFile decodeCore path
    if files.any (modNameEq ·.module.name f.module.name) then
      throw (importError "DUPLICATE_OBJECT_FILE" f.module.name "two core files hold this module")
    files := f :: files
  return fun name => files.find? (modNameEq ·.module.name name)

/-- A name for the file that is the same however its directory is written. -/
private def resolvedPath (path : System.FilePath) : IO System.FilePath := do
  let dir ← IO.FS.realPath (path.parent.getD ".")
  return dir / path.fileName.getD ""

/-- Write files under temporary names and then rename them, so that no reader sees half a file. If
    anything fails, none of them is left. No output may replace one of the files in `inputs`. -/
def writeObjectFiles (inputs : List System.FilePath)
    (files : List (System.FilePath × ByteArray)) : ExceptT Diagnostic IO Unit := do
  let pid ← IO.Process.getPID
  let mut read : List System.FilePath := []
  for path in inputs do
    -- The name that was given and, if it is a symbolic link, the file that it leads to.
    read := (← orIOError s!"find '{path}'" (resolvedPath path)) ::
      (← orIOError s!"find '{path}'" (IO.FS.realPath path)) :: read
  let mut resolved : List System.FilePath := []
  for (path, _) in files do
    let r ← orIOError s!"write '{path}'" (resolvedPath path)
    if resolved.contains r then
      throw (usageError "two outputs name the same file")
    -- An output that is a link to an input is refused too.
    let target := (← (IO.FS.realPath path).toBaseIO).toOption.getD r
    if read.contains r || read.contains target then
      throw (usageError s!"writing '{path}' would replace a file that this command reads")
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
  fuel : Nat := Kernel.defaultFuel
  /-- Report an error as JSON. A successful run prints nothing either way. -/
  json : Bool := false
  file : Option System.FilePath := none
  interfaces : List System.FilePath := []
  /-- Elaborate only what importers see, without any proof. -/
  statements : Bool := false
  /-- The interface file that a run with `statements` wrote for this module. -/
  sameInterface : Option System.FilePath := none
  writeInterface : Option System.FilePath := none
  writeCore : Option System.FilePath := none
  /-- A file with the digest of this program, which the core file is to name. -/
  programDigest : Option System.FilePath := none

def parseElaborateArgs (acc : ElaborateArgs) : List String → Except String ElaborateArgs
  | [] => .ok { acc with interfaces := acc.interfaces.reverse }
  | "--json" :: rest => parseElaborateArgs { acc with json := true } rest
  | "--statements" :: rest => parseElaborateArgs { acc with statements := true } rest
  | "--same-interface" :: f :: rest =>
      parseElaborateArgs { acc with sameInterface := some ⟨f⟩ } rest
  | "--interface" :: f :: rest =>
      parseElaborateArgs { acc with interfaces := ⟨f⟩ :: acc.interfaces } rest
  | "--write-interface" :: f :: rest =>
      parseElaborateArgs { acc with writeInterface := some ⟨f⟩ } rest
  | "--write-core" :: f :: rest => parseElaborateArgs { acc with writeCore := some ⟨f⟩ } rest
  | "--program-digest-file" :: f :: rest =>
      parseElaborateArgs { acc with programDigest := some ⟨f⟩ } rest
  | "--fuel" :: n :: rest =>
      match n.toNat? with
      | some n => parseElaborateArgs { acc with fuel := n } rest
      | none => .error s!"invalid --fuel value '{n}' (expected non-negative integer)"
  | arg :: rest =>
      if ["--interface", "--same-interface", "--write-interface", "--write-core",
          "--program-digest-file", "--fuel"].contains arg then
        .error s!"missing argument for {arg}"
      else if arg.startsWith "-" then
        .error s!"unknown option '{arg}' for 'feijoa elaborate'"
      else if acc.file.isSome then .error s!"unexpected extra positional argument '{arg}'"
      else parseElaborateArgs { acc with file := some ⟨arg⟩ } rest

private def objectFileDefect (m : ModName) : Diagnostic :=
  { importError "OBJECT_FILE_DEFECT" m
      "its object files are incomplete or do not read back the same; this is a defect in feijoa" with
    stage := .cli, kind := .io }

/-- The interface file of the module with source `cs`, made without elaborating any proof. -/
def statementsFile (fuel : Nat) (interfaces : List Interface) (cs : List Char) :
    Except Diagnostic ByteArray := do
  let interface ← (elaborateStatements fuel interfaces cs).mapError fun e =>
    let d := diagnosticOfElabErr e
    if d.code = "UNSOLVED_META" || d.code = "UNSOLVED_LEVEL_META" then
      { d with message := d.message ++
          "; --statements does not elaborate proofs, so a statement must write out what only its proof determines" }
    else d
  match encodeInterface interface with
  | some b => .ok b
  | none => .error (objectFileDefect interface.name)

/-- Why `made`, the interface of a module elaborated with its proofs, is not `first`, which was made without them. -/
def interfaceMismatch (first made : Interface) : Diagnostic :=
  let differs := (first.globals.reverse.zip made.globals.reverse).find? fun (x, y) => x ≠ y
  match differs with
  | some (_, d) =>
      { importError "INTERFACE_MISMATCH" made.name
          "the file given with --same-interface has another statement or definition here; either it was made from another version of the source, or the statement leaves out an argument that its proof determines, and has to write it out" with
        declaration := some s!"{modNameToString d.mod}.{nameToString d.name}" }
  | none => importError "INTERFACE_MISMATCH" made.name
      "the file given with --same-interface belongs to another module or another version of the source"

/-- The interface file and the core file of the module with source `cs`, elaborated against these
    interfaces, each given with the digest of its file. With `same`, the interface must be this one. `program`
    says which `feijoa` this is. -/
def objectFiles (fuel : Nat) (interfaces : List (Interface × ByteArray)) (cs : List Char)
    (same : Option Interface := none) (program : ByteArray := .empty) :
    Except Diagnostic (ByteArray × ByteArray) := do
  let made ← (elaborate fuel (interfaces.map Prod.fst) cs).mapError diagnosticOfElabErr
  if let some first := same then
    unless first = made.interface do throw (interfaceMismatch first made.interface)
  let defect := objectFileDefect made.core.name
  let some interface := encodeInterface made.interface | throw defect
  let some imports := made.imports.mapM fun name => do
      return (name, (← interfaces.find? (·.1.name == name)).2)
    | throw defect
  let some core := encodeCore {
      module := made.core, source := sourceDigest cs, interface := sha256 interface, imports, program, fuel }
    | throw defect
  return (interface, core)

/-- `feijoa elaborate`: elaborate one module against its imports' interface files, and write what
    was asked for. Nothing is checked here. -/
def runElaborate (cfg : ElaborateArgs) (file : System.FilePath) : ExceptT Diagnostic IO Unit := do
  if cfg.statements && (cfg.writeCore.isSome || cfg.sameInterface.isSome) then
    throw (usageError "--statements elaborates no proof, so it takes neither --write-core nor --same-interface")
  let source ← orIOError s!"read '{file}'" (IO.FS.readFile file)
  let interfaces ← cfg.interfaces.mapM
    (readObjectFile fun b => (decodeInterface b).map (·, sha256 b))
  let program ← cfg.programDigest.mapM readObjectBytes
  let outputs ← if cfg.statements then do
      let interface ← statementsFile cfg.fuel (interfaces.map Prod.fst) source.toList
      pure (cfg.writeInterface.map (·, interface)).toList
    else do
      let same ← cfg.sameInterface.mapM (readObjectFile decodeInterface)
      let (interface, core) ← objectFiles cfg.fuel interfaces source.toList same (program.getD .empty)
      pure <| (cfg.writeInterface.map (·, interface)).toList ++ (cfg.writeCore.map (·, core)).toList
  writeObjectFiles (file :: cfg.interfaces ++ cfg.sameInterface.toList ++ cfg.programDigest.toList) outputs

end Feijoa.CLI
