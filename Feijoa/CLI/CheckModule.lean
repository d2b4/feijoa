import Feijoa.CLI.ObjectFiles
import Feijoa.Frontend.ObjectFile.CheckModule

/-!
# `feijoa check-module` (`Feijoa.CLI.CheckModule`)

Runs the matcher and the kernel on one module, over the checked interfaces of its imports, and writes
the module's own checked interface and its check record. The imports are not checked: this command
accepts a module that rests on a wrong import. `feijoa join` puts such checks together
(`Feijoa.CLI.Join`, `docs/design/object-files.md`).
-/

namespace Feijoa.CLI

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.Frontend.ObjectFile

inductive CheckModuleErr where
  | parse (err : FrontErr)
  /-- The core file of `mod` was made from another source. -/
  | outOfDate (mod : ModName)
  | imports (err : ImportErr)
  | check (mod : ModName) (err : CheckOverErr)
  /-- The files would not read back as they were written. -/
  | defect (mod : ModName)

/-- The files that a check writes. -/
structure ModuleFiles where
  checked : ByteArray
  record : ByteArray

/-- A checked interface, read from the bytes of its file, with their digest. -/
def checkedInput (b : ByteArray) : Except ReadErr (CheckedFile × ByteArray) :=
  (decodeChecked b).map (·, sha256 b)

/-- Check the module with source `cs` and core file `core` over the checked interfaces `supplied`, each
    with the digest of its file. They may come in any order, and those that the module does not reach
    are ignored. -/
def checkModule (fuel : Nat) (cs : List Char) (core : CoreFile)
    (supplied : List (CheckedFile × ByteArray)) : Except CheckModuleErr ModuleFiles := do
  let m ← (parseSurfaceChars cs).mapError fun e => .parse (e.withEofSpan (eofSpan cs))
  if core.source = sourceDigest cs then
    let used ← (importsAmong (·.1.checked.name) (·.1.imports) supplied m.name
      (m.imports.map Prod.snd)).mapError .imports
    let f ← (checkOver fuel m core.module (used.map Prod.fst)).mapError (.check m.name)
    let some checked := encodeChecked f | .error (.defect m.name)
    let some record := encodeRecord {
        name := m.name, fuel, interface := core.interface, imports := core.imports
        written := sha256 checked, read := used.map fun u => (u.1.checked.name, u.2) }
      | .error (.defect m.name)
    .ok { checked, record }
  else .error (.outOfDate m.name)

/-- **What an accepted run of `feijoa check-module` establishes.** The matcher and the kernel accepted
    every declaration of the module over the interfaces `used`, all of them among those supplied, and
    the core file was made from this source. The files hold the module's checked interface, and the
    digests of what was read and written. Nothing follows about the module's imports. -/
theorem checkModule_sound {fuel : Nat} {cs : List Char} {core : CoreFile}
    {supplied : List (CheckedFile × ByteArray)} {files : ModuleFiles}
    (h : checkModule fuel cs core supplied = .ok files) :
    ∃ (m : SurfaceModule) (used : List (CheckedFile × ByteArray)) (f : CheckedFile),
      parseSurfaceChars cs = .ok m ∧ core.source = sourceDigest cs ∧ (∀ u ∈ used, u ∈ supplied) ∧
      ModuleChecked fuel m core.module (used.map Prod.fst) f ∧
      decodeChecked files.checked = .ok f ∧
      decodeRecord files.record = .ok {
        name := m.name, fuel, interface := core.interface, imports := core.imports
        written := sha256 files.checked, read := used.map fun u => (u.1.checked.name, u.2) } := by
  unfold checkModule at h
  obtain ⟨m, hm, h⟩ := except_bind_ok h
  split at h
  case isFalse => cases h
  rename_i hsrc
  obtain ⟨used, hused, h⟩ := except_bind_ok h
  obtain ⟨f, hf, h⟩ := except_bind_ok h
  split at h
  case h_2 => cases h
  rename_i checked hchecked
  split at h
  case h_2 => cases h
  rename_i record hrecord
  cases h
  exact ⟨m, used, f, except_mapError_ok hm, hsrc, importsAmong_mem (except_mapError_ok hused),
    checkOver_sound (except_mapError_ok hf), decodeChecked_encodeChecked hchecked,
    decodeRecord_encodeRecord hrecord⟩

def diagnosticOfCheckModuleErr : CheckModuleErr → Diagnostic
  | .parse e => diagnosticOfFrontErr e
  | .outOfDate m => diagnosticOfCoreCheckErr (.outOfDate m none)
  | .imports e => diagnosticOfImportErr "checked interface" e
  | .check m .misfit => importError "STALE_CHECKED_INTERFACE" m
      "the checked interfaces of its imports do not fit together; some were written by a check that read another version of the others"
  | .check _ (.matcher e) => diagnosticOfSurfaceCertErr (.valErr e)
  | .check _ (.kernel e) => diagnosticOfSurfaceCertErr (.coreErr e)
  | .defect m =>
      { importError "OBJECT_FILE_DEFECT" m
          "its checked interface or check record does not read back the same; this is a defect in feijoa" with
        stage := .cli, kind := .io }

structure CheckModuleArgs where
  fuel : Nat := Kernel.defaultFuel
  /-- Report an error as JSON. A successful run prints nothing either way. -/
  json : Bool := false
  file : Option System.FilePath := none
  core : Option System.FilePath := none
  checked : List System.FilePath := []
  writeChecked : Option System.FilePath := none
  writeRecord : Option System.FilePath := none

def parseCheckModuleArgs (acc : CheckModuleArgs) : List String → Except String CheckModuleArgs
  | [] => .ok { acc with checked := acc.checked.reverse }
  | "--json" :: rest => parseCheckModuleArgs { acc with json := true } rest
  | "--core" :: f :: rest =>
      if acc.core.isSome then .error "'feijoa check-module' takes one --core, for the module itself"
      else parseCheckModuleArgs { acc with core := some ⟨f⟩ } rest
  | "--checked" :: f :: rest =>
      parseCheckModuleArgs { acc with checked := ⟨f⟩ :: acc.checked } rest
  | "--write-checked" :: f :: rest =>
      parseCheckModuleArgs { acc with writeChecked := some ⟨f⟩ } rest
  | "--write-record" :: f :: rest =>
      parseCheckModuleArgs { acc with writeRecord := some ⟨f⟩ } rest
  | "--fuel" :: n :: rest =>
      match n.toNat? with
      | some n => parseCheckModuleArgs { acc with fuel := n } rest
      | none => .error s!"invalid --fuel value '{n}' (expected non-negative integer)"
  | arg :: rest =>
      if ["--core", "--checked", "--write-checked", "--write-record", "--fuel"].contains arg then
        .error s!"missing argument for {arg}"
      else if arg.startsWith "-" then
        .error s!"unknown option '{arg}' for 'feijoa check-module'"
      else if acc.file.isSome then .error s!"unexpected extra positional argument '{arg}'"
      else parseCheckModuleArgs { acc with file := some ⟨arg⟩ } rest

/-- What `feijoa check-module` reads. -/
structure ModuleInputs where
  source : List Char
  core : CoreFile
  /-- The checked interfaces, each with the digest of its file. -/
  supplied : List (CheckedFile × ByteArray)

def readModuleInputs (cfg : CheckModuleArgs) (file : System.FilePath) :
    ExceptT Diagnostic IO ModuleInputs := do
  let some corePath := cfg.core
    | throw (usageError "missing --core for 'feijoa check-module'; feijoa elaborate writes the core file")
  let source ← orIOError s!"read '{file}'" (IO.FS.readFile file)
  let core ← readObjectFile decodeCore corePath
  let supplied ← cfg.checked.mapM (readObjectFile checkedInput)
  return { source := source.toList, core, supplied }

/-- Write the files that were asked for. -/
def writeModuleFiles (cfg : CheckModuleArgs) (file : System.FilePath) (files : ModuleFiles) :
    ExceptT Diagnostic IO Unit :=
  writeObjectFiles (file :: cfg.core.toList ++ cfg.checked) <|
    (cfg.writeChecked.map (·, files.checked)).toList ++
      (cfg.writeRecord.map (·, files.record)).toList

end Feijoa.CLI
