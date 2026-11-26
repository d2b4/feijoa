import Feijoa

open Feijoa.Frontend
open Feijoa.CLI
open Feijoa.LSP

/-!
# Feijoa CLI Entry Point (`Main.lean`)

Thin, total IO driver for the verified `F1`–`F5c` theorem prover, extractor, and LSP 3.17 server:
- `feijoa check [--v1-strict] [--emit-v1] [--goals] [--cache-dir DIR] [--strict-cache] [--fuel N] [--max-imports N] [--json] [--root DIR] <file.fj>`
- `feijoa extract [--v1-strict] [--fuel N] [--max-imports N] [--json] [--verify] [--allow-erased-assumptions] [--lift-bool] [--root DIR] <file.fj> --entry <Mod.name> [--output <path.lean>]`
- `feijoa lsp [--root DIR] [--fuel N] [--max-imports N]`

`check` and `extract` also accept `--timeout-ms N`, a wall-clock budget for the whole command.
`--fuel` bounds recursion depth, not total work, so it does not bound time.

Imported modules are looked up under `--root DIR` (when given) and then beside the checked file.
The current working directory is never searched implicitly.

Exit codes:
- `0`: success
- `1`: lex / parse / import / resolution / kernel / extraction error (or LSP `exit` before `shutdown`)
- `2`: CLI usage or OS file I/O error
- `3`: fuel, import-loader or wall-clock budget exhaustion (`OUT_OF_FUEL` / `IMPORT_LIMIT_EXCEEDED` / `TIMEOUT`)
-/

private def usageText : String :=
  "Feijoa — Verified Cartesian Cubical Theorem Prover, Extractor & LSP Server (Fragments F1–F5c, V1/V2/V3)\n\n" ++
  "Usage:\n" ++
  "  feijoa check [--v1-strict] [--emit-v1] [--goals] [--cache-dir DIR] [--strict-cache] [--fuel N] [--max-imports N] [--json] [--root DIR] <file.fj>\n" ++
  "  feijoa extract [--v1-strict] [--fuel N] [--max-imports N] [--json] [--verify] [--allow-erased-assumptions] [--lift-bool] [--root DIR] <file.fj> --entry <Mod.name> [--output <path.lean>]\n" ++
  "  feijoa lsp [--root DIR] [--fuel N] [--max-imports N]\n" ++
  "  feijoa --help\n\n" ++
  "check and extract also accept --timeout-ms N (wall-clock budget; --fuel bounds depth, not time).\n" ++
  "Imports resolve under --root DIR, then beside the checked file; the working directory is not searched.\n\n" ++
  "Exit codes:\n" ++
  "  0  success\n" ++
  "  1  check, cache-tampering, or extraction error (or LSP exit before shutdown)\n" ++
  "  2  CLI usage or file I/O error\n" ++
  "  3  fuel, import-loader or wall-clock budget exhausted (OUT_OF_FUEL / IMPORT_LIMIT_EXCEEDED / TIMEOUT)\n"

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

private def importLimitDiag (limit : Nat) (nextMod : ModName) : Diagnostic :=
  { severity := .error
    stage := .imports
    code := "IMPORT_LIMIT_EXCEEDED"
    moduleName := some (modNameToString nextMod)
    message := s!"import loader budget ({limit} distinct imported modules) exhausted before loading '{modNameToString nextMod}'; increase --max-imports"
    exitCode := 3 }

private def timeoutDiag (ms : Nat) : Diagnostic :=
  { severity := .error, stage := .cli, code := "TIMEOUT",
    message := s!"wall-clock budget of {ms} ms (--timeout-ms) exhausted before the command finished; --fuel bounds recursion depth, not total work"
    exitCode := 3 }

/-- A cache is an optimisation. Failing to write it is reported as a warning on stderr and never
    turns an accepted check into a failure (2026-11-26 review, defect `D8`). -/
private def cacheWriteWarning (msg : String) : Diagnostic :=
  { severity := .warning, stage := .cache, code := "CACHE_WRITE_FAILED",
    message := s!"{msg}; the check result is unaffected", exitCode := 0 }

private def cacheTamperedDiag (modOpt : Option String) (msg : String) : Diagnostic :=
  { severity := .error, stage := .cache, code := "CACHE_TAMPERED", moduleName := modOpt,
    message := msg, exitCode := 1 }

private structure CheckArgs where
  fuel : Nat := 1024
  maxImports : Nat := 4096
  json : Bool := false
  v1Strict : Bool := false
  emitV1 : Bool := false
  goals : Bool := false
  cacheDir : Option System.FilePath := none
  strictCache : Bool := false
  rootDir : Option System.FilePath := none
  file : Option System.FilePath := none

private def parseCheckArgs (acc : CheckArgs) : List String → Except String CheckArgs
  | [] => .ok acc
  | "--json" :: rest => parseCheckArgs { acc with json := true } rest
  | "--v1-strict" :: rest => parseCheckArgs { acc with v1Strict := true } rest
  | "--emit-v1" :: rest => parseCheckArgs { acc with emitV1 := true } rest
  | "--goals" :: rest => parseCheckArgs { acc with goals := true } rest
  | "--strict-cache" :: rest => parseCheckArgs { acc with strictCache := true } rest
  | "--cache-dir" :: dir :: rest =>
      parseCheckArgs { acc with cacheDir := some (System.FilePath.mk dir) } rest
  | "--cache-dir" :: [] => .error "missing argument for --cache-dir"
  | "--fuel" :: nStr :: rest =>
      match nStr.toNat? with
      | some n => parseCheckArgs { acc with fuel := n } rest
      | none => .error s!"invalid --fuel value '{nStr}' (expected non-negative integer)"
  | "--fuel" :: [] => .error "missing argument for --fuel"
  | "--max-imports" :: nStr :: rest =>
      match nStr.toNat? with
      | some n => parseCheckArgs { acc with maxImports := n } rest
      | none => .error s!"invalid --max-imports value '{nStr}' (expected non-negative integer)"
  | "--max-imports" :: [] => .error "missing argument for --max-imports"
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
  maxImports : Nat := 4096
  json : Bool := false
  v1Strict : Bool := false
  verify : Bool := false
  allowErasedAssumptions : Bool := false
  liftBool : Bool := false
  rootDir : Option System.FilePath := none
  file : Option System.FilePath := none
  entry : Option String := none
  output : Option System.FilePath := none

private def parseExtractArgs (acc : ExtractArgs) : List String → Except String ExtractArgs
  | [] => .ok acc
  | "--json" :: rest => parseExtractArgs { acc with json := true } rest
  | "--v1-strict" :: rest => parseExtractArgs { acc with v1Strict := true } rest
  | "--verify" :: rest => parseExtractArgs { acc with verify := true } rest
  | "--allow-erased-assumptions" :: rest =>
      parseExtractArgs { acc with allowErasedAssumptions := true } rest
  | "--lift-bool" :: rest =>
      parseExtractArgs { acc with liftBool := true } rest
  | "--fuel" :: nStr :: rest =>
      match nStr.toNat? with
      | some n => parseExtractArgs { acc with fuel := n } rest
      | none => .error s!"invalid --fuel value '{nStr}' (expected non-negative integer)"
  | "--fuel" :: [] => .error "missing argument for --fuel"
  | "--max-imports" :: nStr :: rest =>
      match nStr.toNat? with
      | some n => parseExtractArgs { acc with maxImports := n } rest
      | none => .error s!"invalid --max-imports value '{nStr}' (expected non-negative integer)"
  | "--max-imports" :: [] => .error "missing argument for --max-imports"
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

/-- Strip leading already-seen modules from the import worklist without charging budget. -/
private def dropSeen (seen : List ModulePath) : List ModName → List ModName
  | [] => []
  | imp :: rest =>
      if seen.any (fun k => k == modNameToPath imp) then
        dropSeen seen rest
      else
        imp :: rest

private def parseHeaderForLoader (v1Strict : Bool) (content : String) :
    Option (ModName × List ModName) :=
  if v1Strict then
    match parseChars content.toList with
    | .ok m => some (m.name, m.imports.map Prod.snd)
    | .error _ => none
  else
    match V2.parseV2Chars content.toList with
    | .ok m => some (m.name, m.imports.map Prod.snd)
    | .error _ => none

/-- Bounded-budget IO loader collecting the transitive import closure into an
    immutable in-memory `List (ModulePath × String)` map before calling the
    verified pure `Feijoa.CLI.checkFiles` / `checkV2Files` / `extractFromFiles`.
    Deduplicates seen modules before charging budget, and returns an explicit
    exit-3 `IMPORT_LIMIT_EXCEEDED` diagnostic if the distinct-module budget runs out. -/
private def loadImportsIO (v1Strict : Bool) (limit : Nat) : Nat → List System.FilePath → List ModName →
    List ModulePath → List (ModulePath × String) →
    IO (Except Diagnostic (List (ModulePath × String)))
  | rem, searchDirs, worklist, seen, loaded =>
      match dropSeen seen worklist with
      | [] => pure (.ok loaded)
      | imp :: rest =>
          match rem with
          | 0 => pure (.error (importLimitDiag limit imp))
          | rem' + 1 => do
              let key := modNameToPath imp
              match ← findFirstExisting (candidatePaths searchDirs imp) with
              | none =>
                  loadImportsIO v1Strict limit rem' searchDirs rest (key :: seen) loaded
              | some path =>
                  let content ←
                    try
                      IO.FS.readFile path
                    catch e =>
                      return .error { ioDiag s!"failed to read imported file '{path}' (module '{key}'): {e}" with
                        moduleName := some key }
                  let nextImps :=
                    match parseHeaderForLoader v1Strict content with
                    | some (_, imps) => imps
                    | none => []
                  loadImportsIO v1Strict limit rem' searchDirs (nextImps ++ rest) (key :: seen) ((key, content) :: loaded)

private def deriveFallbackModName (file : System.FilePath) : ModulePath :=
  match file.fileStem with
  | some stem => if stem.isEmpty then "Main" else stem
  | none => "Main"

private def loadProjectMap (v1Strict : Bool) (file : System.FilePath) (rootDirOpt : Option System.FilePath)
    (maxImports : Nat) :
    IO (Except Diagnostic (ModulePath × (ModulePath → Option String))) := do
  if !(← file.pathExists) then
    return .error (ioDiag s!"file not found: '{file}'")
  let content ←
    try
      IO.FS.readFile file
    catch e =>
      return .error (ioDiag s!"failed to read '{file}': {e}")
  let fileDir : System.FilePath := file.parent.getD (System.FilePath.mk ".")
  -- The working directory is deliberately not a search root: the same command must resolve the
  -- same files wherever it is run from (2026-11-26 review, defect `D8`).
  let searchDirs : List System.FilePath :=
    match rootDirOpt with
    | some d => [d, fileDir]
    | none => [fileDir]
  let (rootPath, initialImps) :=
    match parseHeaderForLoader v1Strict content with
    | some (nm, imps) => (modNameToPath nm, imps)
    | none => (deriveFallbackModName file, [])
  match ← loadImportsIO v1Strict maxImports maxImports searchDirs initialImps [rootPath] [(rootPath, content)] with
  | .error d => return .error d
  | .ok loaded =>
      let filesMap : ModulePath → Option String := fun k =>
        (loaded.find? (fun p => p.1 == k)).map Prod.snd
      return .ok (rootPath, filesMap)

private def emitCheckSuccess (cfg : CheckArgs) (rootPath : ModulePath) (report : CheckCharReport) :
    IO UInt32 := do
  if cfg.emitV1 then
    match report.modules.find? (fun m => modNameToPath m.name == rootPath) with
    | some m => IO.print (V2.prettySModule m)
    | none =>
        match report.modules.getLast? with
        | some m => IO.print (V2.prettySModule m)
        | none => pure ()
  else if cfg.json then
    IO.println (renderCheckReportJson report)
  else
    IO.println (renderCheckReportHuman report)
  return 0

private def hasJsonFlag (args : List String) : Bool :=
  args.any (· == "--json")

private def writeCacheBestEffort (cfg : CheckArgs) (cacheDir : System.FilePath)
    (arts : List CacheArtifact) : IO Unit := do
  match ← writeDiskArtifactsIO cacheDir arts with
  | .ok () => pure ()
  | .error msg => let _ ← emitDiag cfg.json (cacheWriteWarning msg)

private def runCheckWithCache (cfg : CheckArgs) (cacheDir : System.FilePath)
    (rootPath : ModulePath) (filesMap : ModulePath → Option String) : IO UInt32 := do
  match V2.loadV2ModuleGraph (cfg.fuel + 64) (filesToCharMap filesMap) (pathToModName rootPath) with
  | .error ferr => emitDiag cfg.json (diagnosticOfFrontErr ferr)
  | .ok v2Mods =>
      let diskArts ← loadDiskArtifactsIO cacheDir v2Mods
      let res := resolveCacheHints "v2" cfg.fuel filesMap v2Mods diskArts
      if cfg.strictCache && !res.tamperedMods.isEmpty then
        match res.tamperedMods with
        | (mp, why) :: _ =>
            emitDiag cfg.json (cacheTamperedDiag (some mp) s!"cached artifact for '{mp}' failed strict revalidation: {why}")
        | [] => emitDiag cfg.json (cacheTamperedDiag none "cached artifact failed strict revalidation")
      else if res.hitMods.isEmpty then
        match checkV2Files filesMap rootPath cfg.fuel with
        | .error ferr => emitDiag cfg.json (diagnosticOfV2FrontErr ferr)
        | .ok report =>
            let arts := buildCacheArtifacts "v2" cfg.fuel filesMap report
            writeCacheBestEffort cfg cacheDir arts
            emitCheckSuccess cfg rootPath report.v1Report
      else
        match checkV2FilesWithHintsStrict filesMap res.lookupHint rootPath cfg.fuel with
        | .ok report =>
            if res.missMods.isEmpty then
              emitCheckSuccess cfg rootPath report.v1Report
            else
              let arts := buildCacheArtifacts "v2" cfg.fuel filesMap report
              writeCacheBestEffort cfg cacheDir arts
              emitCheckSuccess cfg rootPath report.v1Report
        | .error ferr =>
            if cfg.strictCache then
              let inner := diagnosticOfV2FrontErr ferr
              let isHitMod := match inner.moduleName with
                | some m => res.hitMods.any (· == m)
                | none => false
              match ferr with
              | .certErr (.valErr _) =>
                  emitDiag cfg.json (cacheTamperedDiag inner.moduleName
                    s!"cached artifact failed verified revalidation ({inner.code}): {inner.message}")
              | _ =>
                  if isHitMod then
                    emitDiag cfg.json (cacheTamperedDiag inner.moduleName
                      s!"cached artifact failed verified revalidation ({inner.code}): {inner.message}")
                  else
                    -- Failing module was an uncached miss: cross-check without hints so genuine
                    -- user errors keep their exact span/code while hint-induced mismatches still
                    -- surface as `CACHE_TAMPERED`.
                    match checkV2Files filesMap rootPath cfg.fuel with
                    | .ok _ =>
                        emitDiag cfg.json (cacheTamperedDiag inner.moduleName
                          s!"cached artifact caused revalidation failure ({inner.code}): {inner.message}")
                    | .error ferrFresh =>
                        let freshDiag := diagnosticOfV2FrontErr ferrFresh
                        if freshDiag.stage == inner.stage && freshDiag.code == inner.code &&
                           freshDiag.moduleName == inner.moduleName then
                          emitDiag cfg.json freshDiag
                        else
                          emitDiag cfg.json (cacheTamperedDiag inner.moduleName
                            s!"cached artifact diverged from source ({inner.code}): {inner.message}")
            else
              -- Untrusted cache hint rejected by Validate/Kernel: discard hints and re-verify cleanly from source.
              match checkV2Files filesMap rootPath cfg.fuel with
              | .error ferrFresh => emitDiag cfg.json (diagnosticOfV2FrontErr ferrFresh)
              | .ok report =>
                  let arts := buildCacheArtifacts "v2" cfg.fuel filesMap report
                  writeCacheBestEffort cfg cacheDir arts
                  emitCheckSuccess cfg rootPath report.v1Report

private def runCheck (args : List String) : IO UInt32 := do
  match parseCheckArgs {} args with
  | .error msg => emitDiag (hasJsonFlag args) (usageDiag msg)
  | .ok cfg =>
      if cfg.emitV1 && cfg.json then
        emitDiag true (usageDiag "--emit-v1 cannot be combined with --json")
      else if cfg.emitV1 && cfg.goals then
        emitDiag cfg.json (usageDiag "--emit-v1 cannot be combined with --goals")
      else if cfg.v1Strict && cfg.goals then
        emitDiag cfg.json (usageDiag "--goals is not supported with --v1-strict")
      else if cfg.strictCache && cfg.cacheDir.isNone then
        emitDiag cfg.json (usageDiag "--strict-cache requires --cache-dir DIR")
      else if cfg.cacheDir.isSome && cfg.v1Strict then
        emitDiag cfg.json (usageDiag "--cache-dir is not supported with --v1-strict")
      else if cfg.cacheDir.isSome && cfg.goals then
        emitDiag cfg.json (usageDiag "--cache-dir cannot be combined with --goals")
      else
      match cfg.file with
      | none => emitDiag cfg.json (usageDiag "missing <file.fj> argument for 'feijoa check'")
      | some file =>
          match ← loadProjectMap cfg.v1Strict file cfg.rootDir cfg.maxImports with
          | .error d => emitDiag cfg.json d
          | .ok (rootPath, filesMap) =>
              if cfg.v1Strict then
                match checkFiles filesMap rootPath cfg.fuel with
                | .error ferr => emitDiag cfg.json (diagnosticOfFrontErr ferr)
                | .ok report => emitCheckSuccess cfg rootPath report
              else if cfg.goals then
                match inspectV2FileGoals filesMap rootPath cfg.fuel with
                | .error ferr => emitDiag cfg.json (diagnosticOfV2FrontErr ferr)
                | .ok gs =>
                    if gs.isEmpty then
                      match checkV2Files filesMap rootPath cfg.fuel with
                      | .error ferr => emitDiag cfg.json (diagnosticOfV2FrontErr ferr)
                      | .ok report => emitCheckSuccess cfg rootPath report.v1Report
                    else do
                      if cfg.json then
                        IO.println (renderGoalsJson gs)
                      else
                        IO.println (renderGoalsHuman gs)
                      return 1
              else
                match cfg.cacheDir with
                | some cdir => runCheckWithCache cfg cdir rootPath filesMap
                | none =>
                    match checkV2Files filesMap rootPath cfg.fuel with
                    | .error ferr => emitDiag cfg.json (diagnosticOfV2FrontErr ferr)
                    | .ok report => emitCheckSuccess cfg rootPath report.v1Report

private def emitExtractSuccess (cfg : ExtractArgs) (entry : String)
    (leanSource : String) (assumptions : List String) (hasErasedInputPreconds : Bool) : IO UInt32 := do
  match cfg.output with
  | none =>
      IO.print leanSource
      return 0
  | some outPath =>
      try
        IO.FS.writeFile outPath leanSource
      catch e =>
        return ← emitDiag cfg.json (ioDiag s!"failed to write '{outPath}': {e}")
      if cfg.json then
        let assumpsJson := "[" ++ String.intercalate "," (assumptions.map jsonStr) ++ "]"
        IO.println s!"\{\"status\":\"ok\",\"entry\":{jsonStr entry},\"output\":{jsonStr outPath.toString},\"verify\":{cfg.verify},\"liftBool\":{cfg.liftBool},\"assumptions\":{assumpsJson},\"erasedInputPreconditions\":{hasErasedInputPreconds}}"
      else
        IO.println s!"ok: extracted '{entry}' -> {outPath}"
      return 0

private def runExtract (args : List String) : IO UInt32 := do
  match parseExtractArgs {} args with
  | .error msg => emitDiag (hasJsonFlag args) (usageDiag msg)
  | .ok cfg =>
      match cfg.file, cfg.entry with
      | none, _ => emitDiag cfg.json (usageDiag "missing <file.fj> argument for 'feijoa extract'")
      | _, none => emitDiag cfg.json (usageDiag "missing required --entry <Mod.name> option for 'feijoa extract'")
      | some file, some entry =>
          match ← loadProjectMap cfg.v1Strict file cfg.rootDir cfg.maxImports with
          | .error d => emitDiag cfg.json d
          | .ok (rootPath, filesMap) =>
              if cfg.v1Strict then
                match extractFromFiles filesMap rootPath entry cfg.fuel cfg.verify cfg.allowErasedAssumptions cfg.liftBool with
                | .error eerr => emitDiag cfg.json (diagnosticOfExtractFileErr eerr)
                | .ok out => emitExtractSuccess cfg entry out.leanSource out.assumptions out.hasErasedInputPreconds
              else
                match extractV2FromFiles filesMap rootPath entry cfg.fuel cfg.verify cfg.allowErasedAssumptions cfg.liftBool with
                | .error eerr => emitDiag cfg.json (diagnosticOfExtractFileErr eerr)
                | .ok out => emitExtractSuccess cfg entry out.leanSource out.assumptions out.hasErasedInputPreconds

private def parseLspArgs (acc : LspConfig) : List String → Except String LspConfig
  | [] => .ok acc
  | "--root" :: dir :: rest =>
      parseLspArgs { acc with rootDir := some (System.FilePath.mk dir) } rest
  | "--root" :: [] => .error "missing argument for --root"
  | "--fuel" :: nStr :: rest =>
      match nStr.toNat? with
      | some n => parseLspArgs { acc with fuel := n } rest
      | none => .error s!"invalid --fuel value '{nStr}' (expected non-negative integer)"
  | "--fuel" :: [] => .error "missing argument for --fuel"
  | "--max-imports" :: nStr :: rest =>
      match nStr.toNat? with
      | some n => parseLspArgs { acc with maxFiles := n } rest
      | none => .error s!"invalid --max-imports value '{nStr}' (expected non-negative integer)"
  | "--max-imports" :: [] => .error "missing argument for --max-imports"
  | arg :: _ =>
      if arg.startsWith "-" then
        .error s!"unknown option '{arg}' for 'feijoa lsp'"
      else
        .error s!"unexpected positional argument '{arg}' for 'feijoa lsp'"

private def runLsp (args : List String) : IO UInt32 := do
  match parseLspArgs {} args with
  | .error msg => emitDiag false (usageDiag msg)
  | .ok cfg => runLspServer cfg

/-- Split `--timeout-ms N` out of a `check`/`extract` argument list. -/
private def takeTimeout : List String → Except String (Option Nat × List String)
  | [] => .ok (none, [])
  | "--timeout-ms" :: nStr :: rest =>
      match nStr.toNat? with
      | some n => do
          let (_, rest') ← takeTimeout rest
          .ok (some n, rest')
      | none => .error s!"invalid --timeout-ms value '{nStr}' (expected non-negative integer)"
  | "--timeout-ms" :: [] => .error "missing argument for --timeout-ms"
  | arg :: rest => do
      let (t, rest') ← takeTimeout rest
      .ok (t, arg :: rest')

/-- Run a command under an optional wall-clock budget. Kernel fuel bounds recursion *depth*; a
    term that uses a recursive result twice does exponential work inside a fixed depth, so a
    caller checking untrusted input needs a time bound as well (2026-11-26 review, defect `D10`).
    On expiry the process reports `TIMEOUT` and exits `3`; nothing is reported as accepted. -/
private def runWithTimeout (args : List String) (run : List String → IO UInt32) : IO UInt32 := do
  match takeTimeout args with
  | .error msg => emitDiag (hasJsonFlag args) (usageDiag msg)
  | .ok (none, rest) => run rest
  | .ok (some ms, rest) =>
      let work ← IO.asTask (prio := .dedicated) (run rest)
      let timer ← IO.asTask (prio := .dedicated) (IO.sleep (UInt32.ofNat (min ms 4000000000)))
      let first ← IO.waitAny
        [work.map (fun r => some r), timer.map (fun _ => (none : Option (Except IO.Error UInt32)))]
      match first with
      | some (.ok code) => return code
      | some (.error e) => throw e
      | none =>
          let code ← emitDiag (hasJsonFlag args) (timeoutDiag ms)
          (← IO.getStdout).flush
          IO.Process.exit code.toUInt8

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] | ["help"] =>
      IO.print usageText
      return 0
  | "check" :: rest => runWithTimeout rest runCheck
  | "extract" :: rest => runWithTimeout rest runExtract
  | "lsp" :: rest => runLsp rest
  | cmd :: rest =>
      emitDiag (hasJsonFlag (cmd :: rest)) (usageDiag s!"unknown command '{cmd}' (expected 'check', 'extract', or 'lsp')")
