import Feijoa

open Feijoa.Frontend
open Feijoa.CLI

/-!
# Feijoa CLI Entry Point (`Main.lean`)

Thin, total IO driver for the verified `F1` theorem prover and extractor:
- `feijoa check [--fuel N] [--json] [--root DIR] <file.fj>`
- `feijoa extract [--fuel N] [--json] [--verify] [--root DIR] <file.fj> --entry <Mod.name> [--output <path.lean>]`

Exit codes:
- `0`: success
- `1`: lex / parse / import / resolution / kernel / extraction error
- `2`: CLI usage or OS file I/O error
- `3`: fuel exhaustion (`OUT_OF_FUEL`)
-/

private def usageText : String :=
  "Feijoa — Verified Cartesian Cubical Theorem Prover & Extractor (Fragment F1)\n\n" ++
  "Usage:\n" ++
  "  feijoa check [--fuel N] [--json] [--root DIR] <file.fj>\n" ++
  "  feijoa extract [--fuel N] [--json] [--verify] [--root DIR] <file.fj> --entry <Mod.name> [--output <path.lean>]\n" ++
  "  feijoa --help\n\n" ++
  "Exit codes:\n" ++
  "  0  success\n" ++
  "  1  check or extraction error\n" ++
  "  2  CLI usage or file I/O error\n" ++
  "  3  fuel exhausted (OUT_OF_FUEL)\n"

private def emitDiag (jsonMode : Bool) (d : Diagnostic) : IO UInt32 := do
  if jsonMode then
    IO.eprintln d.renderJson
  else
    IO.eprintln d.renderHuman
  return d.exitCode

private def usageDiag (msg : String) : Diagnostic :=
  { severity := .error, stage := .cli, code := "USAGE_ERROR", message := msg, exitCode := 2 }

private def ioDiag (msg : String) : Diagnostic :=
  { severity := .error, stage := .cli, code := "IO_ERROR", message := msg, exitCode := 2 }

private structure CheckArgs where
  fuel : Nat := 1024
  json : Bool := false
  rootDir : Option System.FilePath := none
  file : Option System.FilePath := none

private def parseCheckArgs (acc : CheckArgs) : List String → Except String CheckArgs
  | [] => .ok acc
  | "--json" :: rest => parseCheckArgs { acc with json := true } rest
  | "--fuel" :: nStr :: rest =>
      match nStr.toNat? with
      | some n => parseCheckArgs { acc with fuel := n } rest
      | none => .error s!"invalid --fuel value '{nStr}' (expected non-negative integer)"
  | "--fuel" :: [] => .error "missing argument for --fuel"
  | "--root" :: dir :: rest =>
      parseCheckArgs { acc with rootDir := some (System.FilePath.mk dir) } rest
  | "--root" :: [] => .error "missing argument for --root"
  | arg :: rest =>
      if arg.startsWith "-" then
        .error s!"unknown option '{arg}' for 'feijoa check'"
      else
        match acc.file with
        | none => parseCheckArgs { acc with file := some (System.FilePath.mk arg) } rest
        | some _ => .error s!"unexpected extra positional argument '{arg}'"

private structure ExtractArgs where
  fuel : Nat := 1024
  json : Bool := false
  verify : Bool := false
  rootDir : Option System.FilePath := none
  file : Option System.FilePath := none
  entry : Option String := none
  output : Option System.FilePath := none

private def parseExtractArgs (acc : ExtractArgs) : List String → Except String ExtractArgs
  | [] => .ok acc
  | "--json" :: rest => parseExtractArgs { acc with json := true } rest
  | "--verify" :: rest => parseExtractArgs { acc with verify := true } rest
  | "--fuel" :: nStr :: rest =>
      match nStr.toNat? with
      | some n => parseExtractArgs { acc with fuel := n } rest
      | none => .error s!"invalid --fuel value '{nStr}' (expected non-negative integer)"
  | "--fuel" :: [] => .error "missing argument for --fuel"
  | "--root" :: dir :: rest =>
      parseExtractArgs { acc with rootDir := some (System.FilePath.mk dir) } rest
  | "--root" :: [] => .error "missing argument for --root"
  | "--entry" :: e :: rest =>
      parseExtractArgs { acc with entry := some e } rest
  | "--entry" :: [] => .error "missing argument for --entry"
  | "--output" :: out :: rest =>
      parseExtractArgs { acc with output := some (System.FilePath.mk out) } rest
  | "--output" :: [] => .error "missing argument for --output"
  | "-o" :: out :: rest =>
      parseExtractArgs { acc with output := some (System.FilePath.mk out) } rest
  | "-o" :: [] => .error "missing argument for -o"
  | arg :: rest =>
      if arg.startsWith "-" then
        .error s!"unknown option '{arg}' for 'feijoa extract'"
      else
        match acc.file with
        | none => parseExtractArgs { acc with file := some (System.FilePath.mk arg) } rest
        | some _ => .error s!"unexpected extra positional argument '{arg}'"

/-- Build candidate filesystem paths for an imported module name. -/
private def candidatePaths (searchDirs : List System.FilePath) (mod : ModName) :
    List System.FilePath :=
  let segs := mod.map String.ofList
  let dotted := modNameToPath mod
  searchDirs.foldr (fun dir acc =>
    let hier : List System.FilePath :=
      match segs.reverse with
      | [] => []
      | last :: revInit =>
          let base := revInit.reverse.foldl (fun p seg => p / seg) dir
          [base / s!"{last}.fj"]
    let flat : List System.FilePath :=
      match segs.reverse with
      | [] => []
      | last :: _ => [dir / s!"{last}.fj"]
    let dotPath : List System.FilePath := [dir / s!"{dotted}.fj"]
    hier ++ flat ++ dotPath ++ acc) []

private def findFirstExisting : List System.FilePath → IO (Option System.FilePath)
  | [] => pure none
  | p :: ps => do
      if ← p.pathExists then pure (some p)
      else findFirstExisting ps

/-- Bounded-fuel IO loader collecting the transitive import closure into an
    immutable in-memory `List (ModulePath × String)` map before calling the
    verified pure `Feijoa.CLI.checkFiles` / `extractFromFiles`. -/
private def loadImportsIO : Nat → List System.FilePath → List ModName →
    List (ModulePath × String) → IO (List (ModulePath × String))
  | 0, _, _, loaded => pure loaded
  | _ + 1, _, [], loaded => pure loaded
  | fuel + 1, searchDirs, imp :: rest, loaded => do
      let key := modNameToPath imp
      if loaded.any (fun p => p.1 == key) then
        loadImportsIO fuel searchDirs rest loaded
      else
        match ← findFirstExisting (candidatePaths searchDirs imp) with
        | none => loadImportsIO fuel searchDirs rest loaded
        | some path =>
            let content ← IO.FS.readFile path
            let nextImps :=
              match parseChars content.toList with
              | .ok m => m.imports.map Prod.snd
              | .error _ => []
            loadImportsIO fuel searchDirs (nextImps ++ rest) ((key, content) :: loaded)

private def deriveFallbackModName (file : System.FilePath) : ModulePath :=
  match file.fileStem with
  | some stem => if stem.isEmpty then "Main" else stem
  | none => "Main"

private def loadProjectMap (file : System.FilePath) (rootDirOpt : Option System.FilePath) :
    IO (Except Diagnostic (ModulePath × (ModulePath → Option String))) := do
  if !(← file.pathExists) then
    return .error (ioDiag s!"file not found: '{file}'")
  let content ←
    try
      IO.FS.readFile file
    catch e =>
      return .error (ioDiag s!"failed to read '{file}': {e}")
  let fileDir : System.FilePath := file.parent.getD (System.FilePath.mk ".")
  let searchDirs : List System.FilePath :=
    match rootDirOpt with
    | some d => [d, fileDir]
    | none => [fileDir, System.FilePath.mk "."]
  let (rootPath, initialImps) :=
    match parseChars content.toList with
    | .ok m => (modNameToPath m.name, m.imports.map Prod.snd)
    | .error _ => (deriveFallbackModName file, [])
  let loaded ← loadImportsIO 256 searchDirs initialImps [(rootPath, content)]
  let filesMap : ModulePath → Option String := fun k =>
    (loaded.find? (fun p => p.1 == k)).map Prod.snd
  return .ok (rootPath, filesMap)

private def runCheck (args : List String) : IO UInt32 := do
  match parseCheckArgs {} args with
  | .error msg => emitDiag false (usageDiag msg)
  | .ok cfg =>
      match cfg.file with
      | none => emitDiag cfg.json (usageDiag "missing <file.fj> argument for 'feijoa check'")
      | some file =>
          match ← loadProjectMap file cfg.rootDir with
          | .error d => emitDiag cfg.json d
          | .ok (rootPath, filesMap) =>
              match checkFiles filesMap rootPath cfg.fuel with
              | .error ferr => emitDiag cfg.json (diagnosticOfFrontErr ferr)
              | .ok report =>
                  if cfg.json then
                    IO.println (renderCheckReportJson report)
                  else
                    IO.println (renderCheckReportHuman report)
                  return 0

private def runExtract (args : List String) : IO UInt32 := do
  match parseExtractArgs {} args with
  | .error msg => emitDiag false (usageDiag msg)
  | .ok cfg =>
      match cfg.file, cfg.entry with
      | none, _ => emitDiag cfg.json (usageDiag "missing <file.fj> argument for 'feijoa extract'")
      | _, none => emitDiag cfg.json (usageDiag "missing required --entry <Mod.name> option for 'feijoa extract'")
      | some file, some entry =>
          match ← loadProjectMap file cfg.rootDir with
          | .error d => emitDiag cfg.json d
          | .ok (rootPath, filesMap) =>
              match extractFromFiles filesMap rootPath entry cfg.fuel cfg.verify with
              | .error eerr => emitDiag cfg.json (diagnosticOfExtractFileErr eerr)
              | .ok out =>
                  match cfg.output with
                  | none =>
                      IO.print out.leanSource
                      return 0
                  | some outPath =>
                      try
                        IO.FS.writeFile outPath out.leanSource
                      catch e =>
                        return ← emitDiag cfg.json (ioDiag s!"failed to write '{outPath}': {e}")
                      if cfg.json then
                        IO.println s!"\{\"status\":\"ok\",\"entry\":{jsonStr entry},\"output\":{jsonStr outPath.toString},\"verify\":{cfg.verify}}"
                      else
                        IO.println s!"ok: extracted '{entry}' -> {outPath}"
                      return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] | ["help"] =>
      IO.print usageText
      return 0
  | "check" :: rest => runCheck rest
  | "extract" :: rest => runExtract rest
  | cmd :: _ =>
      emitDiag false (usageDiag s!"unknown command '{cmd}' (expected 'check' or 'extract')")
