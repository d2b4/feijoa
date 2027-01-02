import Feijoa.LSP.IO
import Feijoa.CLI.Extract.Run
import Feijoa.CLI.Extract.CountedDefs
import Feijoa.CLI.ObjectFiles
import Feijoa.CLI.CheckModule
import Feijoa.CLI.Join

open Feijoa.Frontend
open Feijoa.CLI
open Feijoa.LSP

/-!
# Feijoa CLI Entry Point (`Main.lean`)

Thin, total IO driver for the verified `F1`–`F5c` theorem prover, extractor, and LSP 3.17 server:
- `feijoa check [--emit-core] [--goals] [--fuel N] [--max-imports N] [--json] [--stats] [--root DIR]... <file.fj>`
- `feijoa check (--core FILE)... [--json] [--root DIR]... <file.fj>`
- `feijoa elaborate [--interface FILE]... [--same-interface FILE] [--write-interface FILE] [--write-core FILE] [--program-digest-file FILE] [--fuel N] [--json] <file.fj>`
- `feijoa elaborate --statements [--interface FILE]... [--write-interface FILE] [--fuel N] [--json] <file.fj>`
- `feijoa check-module --core FILE [--checked FILE]... [--write-checked FILE] [--write-record FILE] [--fuel N] [--json] <file.fj>`
- `feijoa join [--module CHECKED RECORD]... [--json] <Module.Name>`
- `feijoa extract [--fuel N] [--max-imports N] [--json] [--stats] [--verify] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> [--output <path.lean>]`
- `feijoa extract [--fuel N] [--max-imports N] [--json] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> --run <json-args|-> [--steps]`
- `feijoa extract [--fuel N] [--max-imports N] [--json] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> --steps-module <Mod> [--output <path.fj>]`
- `feijoa extract [--fuel N] [--max-imports N] [--json] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> --counted-by <Mod.name>`
- `feijoa lsp [--root DIR]... [--objects DIR]... [--program-digest HEX] [--fuel N] [--max-imports N]`

`elaborate`, `check --core`, `check-module`, `join` and `lsp --objects` work with object files (`docs/design/object-files.md`).
`check-module` checks one module and not its imports. `join` tests that such checks fit together.

`check` and `extract` also accept `--timeout-ms N`, a wall-clock budget for the whole command.
`--fuel` bounds recursion depth, not total work, so it does not bound time.

Every `--root DIR` is asked for each imported module, and the checked file's directory only when
no root offers it. If two roots offer different files for one module the loader refuses
(`AMBIGUOUS_MODULE`) instead of choosing by flag order. The current working directory is never
searched implicitly.

Exit codes:
- `0`: success
- `1`: lex / parse / import / resolution / kernel / extraction error, `extract --run` arguments that do not decode (or LSP `exit` before `shutdown`)
- `2`: CLI usage or OS file I/O error
- `3`: fuel, import-loader or wall-clock budget exhaustion (`OUT_OF_FUEL` / `IMPORT_LIMIT_EXCEEDED` / `TIMEOUT`), or a
  full stack under a raised `--fuel` (`STACK_LIMIT`)
-/

private def usageText : String :=
  "Feijoa — Verified Cartesian Cubical Theorem Prover, Extractor & LSP Server (Fragments F1–F5c)\n\n" ++
  "Usage:\n" ++
  "  feijoa check [--emit-core] [--emit-core-dir DIR] [--goals] [--fuel N] [--max-imports N] [--json] [--stats] [--root DIR]... <file.fj>\n" ++
  "  feijoa check (--core FILE)... [--json] [--root DIR]... <file.fj>\n" ++
  "  feijoa elaborate [--interface FILE]... [--same-interface FILE] [--write-interface FILE] [--write-core FILE] [--program-digest-file FILE] [--fuel N] [--json] <file.fj>\n" ++
  "  feijoa elaborate --statements [--interface FILE]... [--write-interface FILE] [--fuel N] [--json] <file.fj>\n" ++
  "  feijoa check-module --core FILE [--checked FILE]... [--write-checked FILE] [--write-record FILE] [--fuel N] [--json] <file.fj>\n" ++
  "  feijoa join [--module CHECKED RECORD]... [--json] <Module.Name>\n" ++
  "  feijoa extract [--fuel N] [--max-imports N] [--json] [--stats] [--verify] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> [--output <path.lean>]\n" ++
  "  feijoa extract [--fuel N] [--max-imports N] [--json] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> --run <json-args|-> [--steps]\n" ++
  "  feijoa extract [--fuel N] [--max-imports N] [--json] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> --steps-module <Mod> [--output <path.fj>]\n" ++
  "  feijoa extract [--fuel N] [--max-imports N] [--json] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> --counted-by <Mod.name>\n" ++
  "  feijoa lsp [--root DIR]... [--objects DIR]... [--program-digest HEX] [--fuel N] [--max-imports N]\n" ++
  "  feijoa resolve [--root DIR]... [--file FILE] [--json] --module <Mod>\n" ++
  "  feijoa resolve --defaults [--root DIR]... [--file FILE] [--repo-root DIR] [--json]\n" ++
  "  feijoa --help\n\n" ++
  "elaborate writes object files for one module and checks nothing. With --statements it skips the\n" ++
  "proofs and writes only the interface file. --same-interface tests that a file written that way is\n" ++
  "the interface that the module has with its proofs. check --core takes the core of every module from\n" ++
  "the files given, one --core for each, and runs the full check on them.\n" ++
  "--program-digest-file names a file with the SHA-256 digest of this program, which the core file is\n" ++
  "to record. lsp --objects reads the object files in DIR that record --program-digest, so that it\n" ++
  "need not elaborate those modules. It still checks them.\n" ++
  "check-module checks one module over the checked interfaces of its imports, one --checked for each.\n" ++
  "It does not check the imports, so only check says that a source is checked.\n" ++
  "join tests that the separate checks of a module and its imports fit together, and reports on them.\n" ++
  "check and extract also accept --timeout-ms N (wall-clock budget; --fuel bounds depth, not time).\n" ++
  "Every --root DIR is asked for each import; one offer is used, and two roots offering different\n" ++
  "files for one module is an error (AMBIGUOUS_MODULE). The checked file's directory is asked only\n" ++
  "when no root offers the module; the working directory is never searched.\n" ++
  "--stats (with --json) adds deterministic coarse counters to the check report or diagnostic;\n" ++
  "extract --stats also needs --output, since without it stdout carries the Lean source.\n" ++
  "extract --run evaluates the entry in process with the proved CoreIR evaluator and prints the\n" ++
  "JSON result, as the native program would; '-' reads the arguments from stdin. An argument that\n" ++
  "does not decode as the entry's inputs exits 1 (INVALID_RUN_INPUT), as the native program does.\n" ++
  "With --steps it prints {\"result\":RESULT,\"steps\":N}, where N counts the operations and the turns\n" ++
  "of loops that the extracted program ran. N is the same in every run and on every machine.\n" ++
  "extract --steps-module writes the Feijoa module Mod. It has a function <name>_steps that returns N\n" ++
  "and the result, and theorems can bound N. extract --counted-by checks that a function of the project\n" ++
  "is that function, so that a bound on it is a bound on the steps of the extracted program.\n\n" ++
  "Exit codes:\n" ++
  "  0  success\n" ++
  "  1  check, extraction, or extract --run argument error (or LSP exit before shutdown)\n" ++
  "  2  CLI usage or file I/O error\n" ++
  "  3  fuel, stack, import-loader or wall-clock budget exhausted (OUT_OF_FUEL / STACK_LIMIT / IMPORT_LIMIT_EXCEEDED / TIMEOUT)\n"

private def emitDiag (jsonMode : Bool) (d : Diagnostic) : IO UInt32 := do
  if jsonMode then
    IO.eprintln d.renderJson
  else
    IO.eprintln d.renderHuman
  return d.exitCode

private def usageDiag (msg : String) : Diagnostic :=
  { severity := .error, stage := .cli, code := "USAGE_ERROR", message := msg, kind := .usage }

private def ioDiag (msg : String) : Diagnostic :=
  { severity := .error, stage := .cli, code := "IO_ERROR", message := msg, kind := .io }

private def timeoutDiag (ms : Nat) : Diagnostic :=
  { severity := .error, stage := .cli, code := "TIMEOUT",
    message := s!"wall-clock budget of {ms} ms (--timeout-ms) exhausted before the command finished; --fuel bounds recursion depth, not total work"
    kind := .resource }

private def stackDiag (code : UInt32) : Diagnostic :=
  { severity := .error, stage := .cli, code := "STACK_LIMIT",
    message := s!"the process stopped with exit code {code}: with this --fuel, the recursion went deeper than its stack holds; a smaller --fuel ends with OUT_OF_FUEL instead"
    kind := .resource }

/-- `--emit-core` or `--emit-core-dir` met a module that cannot be printed faithfully
    (`prettyCoreModuleChecked`). Nothing is written for that run. -/
private def emitCoreDiag (msg : String) : Diagnostic :=
  { severity := .error, stage := .cli, code := "EMIT_CORE_FAILED",
    message := s!"{msg}; nothing was emitted", kind := .io }

private structure CheckArgs where
  fuel : Nat := Feijoa.Kernel.defaultFuel
  maxImports : Nat := 4096
  json : Bool := false
  emitCore : Bool := false
  emitCoreDir : Option System.FilePath := none
  goals : Bool := false
  stats : Bool := false
  /-- Core files (`--core`). When there is one, no module is elaborated. -/
  coreFiles : List System.FilePath := []
  rootDirs : List System.FilePath := []
  file : Option System.FilePath := none

private def parseCheckArgs (acc : CheckArgs) : List String → Except String CheckArgs
  | [] => .ok acc
  | "--json" :: rest => parseCheckArgs { acc with json := true } rest
  | "--stats" :: rest => parseCheckArgs { acc with stats := true } rest
  | "--emit-core" :: rest => parseCheckArgs { acc with emitCore := true } rest
  | "--emit-core-dir" :: dir :: rest =>
      parseCheckArgs { acc with emitCoreDir := some (System.FilePath.mk dir) } rest
  | "--emit-core-dir" :: [] => .error "missing argument for --emit-core-dir"
  | "--goals" :: rest => parseCheckArgs { acc with goals := true } rest
  | "--core" :: f :: rest =>
      parseCheckArgs { acc with coreFiles := acc.coreFiles ++ [System.FilePath.mk f] } rest
  | "--core" :: [] => .error "missing argument for --core"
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
      parseCheckArgs { acc with rootDirs := acc.rootDirs ++ [System.FilePath.mk dir] } rest
  | "--root" :: [] => .error "missing argument for --root"
  | arg :: rest =>
      if arg.startsWith "-" then
        .error s!"unknown option '{arg}' for 'feijoa check'"
      else
        match acc.file with
        | none => parseCheckArgs { acc with file := some (System.FilePath.mk arg) } rest
        | some _ => .error s!"unexpected extra positional argument '{arg}'"

private structure ExtractArgs where
  fuel : Nat := Feijoa.Kernel.defaultFuel
  maxImports : Nat := 4096
  json : Bool := false
  verify : Bool := false
  allowErasedAssumptions : Bool := false
  liftBool : Bool := false
  stats : Bool := false
  rootDirs : List System.FilePath := []
  file : Option System.FilePath := none
  entry : Option String := none
  output : Option System.FilePath := none
  /-- `--run JSON`: evaluate the entry in process on these arguments (`-` reads stdin, #216). -/
  run : Option String := none
  /-- `--steps`: print the steps of the run too (ADR-33). -/
  steps : Bool := false
  /-- `--steps-module MOD`: write the module `MOD` that counts the steps of the entry (ADR-33). -/
  stepsModule : Option String := none
  /-- `--counted-by NAME`: check that the function `NAME` counts the steps of the entry (ADR-33). -/
  countedBy : Option String := none

private def parseExtractArgs (acc : ExtractArgs) : List String → Except String ExtractArgs
  | [] => .ok acc
  | "--json" :: rest => parseExtractArgs { acc with json := true } rest
  | "--stats" :: rest => parseExtractArgs { acc with stats := true } rest
  | "--steps" :: rest => parseExtractArgs { acc with steps := true } rest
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
      parseExtractArgs { acc with rootDirs := acc.rootDirs ++ [System.FilePath.mk dir] } rest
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
  | "--run" :: j :: rest =>
      parseExtractArgs { acc with run := some j } rest
  | "--steps-module" :: m :: rest => parseExtractArgs { acc with stepsModule := some m } rest
  | "--steps-module" :: [] => .error "missing argument for --steps-module"
  | "--counted-by" :: c :: rest => parseExtractArgs { acc with countedBy := some c } rest
  | "--counted-by" :: [] => .error "missing argument for --counted-by"
  | "--run" :: [] => .error "missing argument for --run (JSON arguments, or '-' for stdin)"
  | arg :: rest =>
      if arg.startsWith "-" then
        .error s!"unknown option '{arg}' for 'feijoa extract'"
      else
        match acc.file with
        | none => parseExtractArgs { acc with file := some (System.FilePath.mk arg) } rest
        | some _ => .error s!"unexpected extra positional argument '{arg}'"

/-- `d` as reported for the root module: without a module name when the root's header was not
    read. -/
private def rootDiag (headerKnown : Bool) (rootPath : ModulePath) (d : Diagnostic) : Diagnostic :=
  let rootMod := modNameToString (pathToModName rootPath)
  if !headerKnown && d.moduleName == some rootMod then { d with moduleName := none } else d

private def emitRootDiag (jsonMode headerKnown : Bool) (rootPath : ModulePath) (d : Diagnostic) : IO UInt32 :=
  emitDiag jsonMode (rootDiag headerKnown rootPath d)

/-- Report the error `d` and end a `feijoa check` run with the outcome it stands for. -/
private def failCheck (jsonMode : Bool) (d : Diagnostic) : IO CheckOutcome := do
  let _ ← emitDiag jsonMode d
  return .ofDiag d

private def failCheckRoot (jsonMode headerKnown : Bool) (rootPath : ModulePath) (d : Diagnostic) :
    IO CheckOutcome :=
  failCheck jsonMode (rootDiag headerKnown rootPath d)

/-- Load a project file and its transitive imports via the unified `loadTransitiveImportsIO`
    (wrapping verified `Feijoa.CLI.resolveImport`, shared with `feijoa lsp` and `feijoa resolve`). -/
private def loadProjectMap (file : System.FilePath) (rootDirs : List System.FilePath)
    (maxImports : Nat) :
    IO (Except Diagnostic (ModulePath × Bool × (ModulePath → Option String) × List (ModulePath × String))) := do
  if !(← file.pathExists) then
    return .error (ioDiag s!"file not found: '{file}'")
  let content ←
    try
      IO.FS.readFile file
    catch e =>
      return .error (ioDiag s!"failed to read '{file}': {e}")
  let fileDir : System.FilePath := file.parent.getD (System.FilePath.mk ".")
  let realFile ← canonicalPathIO file
  let (rootPath, headerKnown, initialImps) :=
    match parseHeaderForLoader content with
    | some (nm, imps) => (modNameToPath nm, true, imps)
    | none =>
        match headerModulePath content with
        | some mp => (mp, true, [])
        | none => ("__unparsed_root__", false, [])
  match ← loadTransitiveImportsIO maxImports rootDirs (some fileDir) []
      maxImports initialImps [rootPath] [(rootPath, (filePathToUri realFile, content))] with
  | .error d => return .error d
  | .ok loaded =>
      let filesMap : ModulePath → Option String := fun k =>
        (loaded.find? (fun p => p.1 == k)).map (fun p => p.2.2)
      let sources : List (ModulePath × String) :=
        loaded.map fun p => (p.1, (uriToFilePath p.2.1).toString)
      return .ok (rootPath, headerKnown, filesMap, sources)

private def moduleOutputRelPath (baseDir : System.FilePath) (modName : ModName) :
    Except String System.FilePath := do
  let segs := modName.map String.ofList
  if segs.isEmpty then
    .error "cannot emit module with empty name"
  else if segs.any (fun s => s.isEmpty || s == "." || s == ".." || s.contains '/' || s.contains '\\') then
    .error s!"refusing unsafe module path segment in '{modNameToPath modName}'"
  else
    match segs.reverse with
    | [] => .error "cannot emit module with empty name"
    | lastSeg :: revParents =>
        let dirPath := revParents.reverse.foldl (fun p s => p / s) baseDir
        .ok (dirPath / (lastSeg ++ ".fj"))

private def writeEmittedCoreDirIO (dir : System.FilePath) (texts : List (CoreModule × String)) :
    IO (Except String Unit) := do
  for (m, text) in texts do
    match moduleOutputRelPath dir m.name with
    | .error msg => return .error msg
    | .ok outPath =>
        try
          if let some parent := outPath.parent then
            IO.FS.createDirAll parent
          IO.FS.writeFile outPath text
        catch e =>
          return .error s!"failed to write emitted core module '{outPath}': {e}"
  return .ok ()

private def emitCheckSuccess (cfg : CheckArgs) (rootPath : ModulePath)
    (sources : List (ModulePath × String)) (report : CheckCharReport)
    (stats : String := "") : IO CheckOutcome := do
  if let some outDir := cfg.emitCoreDir then
    match report.modules.mapM (fun m => (Surface.prettyCoreModuleChecked m).map (m, ·)) with
    | .error msg => return ← failCheck cfg.json (emitCoreDiag msg)
    | .ok texts =>
        match ← writeEmittedCoreDirIO outDir texts with
        | .ok () => pure ()
        | .error msg => return ← failCheck cfg.json (ioDiag msg)
  if cfg.emitCore then
    let target? := match report.modules.find? (fun m => modNameToPath m.name == rootPath) with
      | some m => some m
      | none => report.modules.getLast?
    match target? with
    | some m =>
        match Surface.prettyCoreModuleChecked m with
        | .ok text => IO.print text
        | .error msg => return ← failCheck cfg.json (emitCoreDiag msg)
    | none => pure ()
  else if cfg.json then
    IO.println (renderCheckReportJson report sources stats)
  else
    IO.println (renderCheckReportHuman report)
  return .accepted

/-- Run the pure check `f ()` and count the Lean runtime's small-object allocations in this thread
    while it runs (`IO.getNumHeartbeats`, issue #125). The count is a coarse step counter: it is
    the same on every run of one binary on the same sources, whatever the host's load, and grows
    with the work done. It is read beside the check, never passed to it, so it cannot change a
    verdict. Allocations of more than a small object's size go to `malloc` and are not counted. -/
private def countAllocations {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let h0 ← IO.getNumHeartbeats
  let r ← IO.lazyPure f
  let h1 ← IO.getNumHeartbeats
  return (r, h1 - h0)

/-- The `,"stats":{...}` field that `--stats` appends to the check or extraction report or
    diagnostic (`docs/design/compatibility.md` §4.9), or `""` without `--stats`. -/
private def statsField (enabled : Bool) (allocations : Nat) (filesMap : ModulePath → Option String)
    (sources : List (ModulePath × String)) : String :=
  if !enabled then "" else
  let bytes := sources.foldl (fun acc p => acc + ((filesMap p.1).map String.utf8ByteSize).getD 0) 0
  s!",\"stats\":\{\"allocations\":{allocations},\"loadedModules\":{sources.length},\"sourceBytes\":{bytes}}"

/-- `failCheckRoot` carrying the `--stats` field. -/
private def failCheckRootStats (cfg : CheckArgs) (headerKnown : Bool) (rootPath : ModulePath)
    (stats : String) (d : Diagnostic) : IO CheckOutcome := do
  if stats.isEmpty then failCheckRoot cfg.json headerKnown rootPath d
  else
    let d' := rootDiag headerKnown rootPath d
    IO.eprintln (d'.renderJson stats)
    return .ofDiag d'

private def hasJsonFlag (args : List String) : Bool :=
  args.any (· == "--json")

private def runCheck (args : List String) : IO CheckOutcome := do
  match parseCheckArgs {} args with
  | .error msg => failCheck (hasJsonFlag args) (usageDiag msg)
  | .ok cfg =>
      if cfg.emitCore && cfg.json then
        failCheck true (usageDiag "--emit-core cannot be combined with --json")
      else if cfg.emitCore && cfg.emitCoreDir.isSome then
        failCheck cfg.json (usageDiag "--emit-core cannot be combined with --emit-core-dir")
      else if cfg.emitCore && cfg.goals then
        failCheck cfg.json (usageDiag "--emit-core cannot be combined with --goals")
      else if cfg.emitCoreDir.isSome && cfg.goals then
        failCheck cfg.json (usageDiag "--emit-core-dir cannot be combined with --goals")
      else if cfg.stats && !cfg.json then
        failCheck cfg.json (usageDiag "--stats requires --json")
      else if !cfg.coreFiles.isEmpty && (cfg.goals || cfg.stats) then
        failCheck cfg.json (usageDiag "--core cannot be combined with --goals or --stats")
      else if cfg.stats && (cfg.goals || cfg.emitCoreDir.isSome) then
        -- A goals listing skips work, so its counts would not be comparable.
        failCheck cfg.json (usageDiag "--stats cannot be combined with --goals or --emit-core-dir")
      else
      match cfg.file with
      | none => failCheck cfg.json (usageDiag "missing <file.fj> argument for 'feijoa check'")
      | some file =>
          match ← loadProjectMap file cfg.rootDirs cfg.maxImports with
          | .error d => failCheck cfg.json d
          | .ok (rootPath, headerKnown, filesMap, sources) =>
              if !cfg.coreFiles.isEmpty then
                match ← (readCoreFiles cfg.coreFiles).run with
                | .error d => failCheck cfg.json d
                | .ok core =>
                    match checkFilesFromCore (filesToCharMap filesMap) core (pathToModName rootPath)
                        cfg.fuel with
                    | .error e => failCheckRoot cfg.json headerKnown rootPath (diagnosticOfCoreCheckErr e)
                    | .ok report => emitCheckSuccess cfg rootPath sources report.coreReport
              else if cfg.goals then
                match inspectSurfaceFileGoals filesMap rootPath cfg.fuel with
                | .error ferr => failCheckRoot cfg.json headerKnown rootPath (diagnosticOfSurfaceFrontErr ferr)
                | .ok gs =>
                    if gs.isEmpty then
                      match checkSurfaceFiles filesMap rootPath cfg.fuel with
                      | .error ferr => failCheckRoot cfg.json headerKnown rootPath (diagnosticOfSurfaceFrontErr ferr)
                      | .ok report => emitCheckSuccess cfg rootPath sources report.coreReport
                    else do
                      if cfg.json then
                        IO.println (renderGoalsJson gs)
                      else
                        IO.println (renderGoalsHuman gs)
                      return .rejected
              else
                let (res, allocs) ← countAllocations fun _ => checkSurfaceFiles filesMap rootPath cfg.fuel
                let stats := statsField cfg.stats allocs filesMap sources
                match res with
                | .error ferr => failCheckRootStats cfg headerKnown rootPath stats (diagnosticOfSurfaceFrontErr ferr)
                | .ok report => emitCheckSuccess cfg rootPath sources report.coreReport (stats := stats)

private def emitExtractSuccess (cfg : ExtractArgs) (entry : String)
    (leanSource : String) (assumptions : List String) (hasErasedInputPreconds : Bool)
    (stats : String := "") : IO UInt32 := do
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
        IO.println s!"\{\"status\":\"ok\",\"entry\":{jsonStr entry},\"output\":{jsonStr outPath.toString},\"verify\":{cfg.verify},\"liftBool\":{cfg.liftBool},\"assumptions\":{assumpsJson},\"erasedInputPreconditions\":{hasErasedInputPreconds}{stats}}"
      else
        IO.println s!"ok: extracted '{entry}' -> {outPath}"
      return 0

/-- Report an extraction error, with the `--stats` field when `stats` is not empty. -/
private def emitExtractRootDiag (cfg : ExtractArgs) (headerKnown : Bool) (rootPath : ModulePath)
    (stats : String) (d : Diagnostic) : IO UInt32 := do
  if stats.isEmpty then emitRootDiag cfg.json headerKnown rootPath d
  else
    let d' := rootDiag headerKnown rootPath d
    IO.eprintln (d'.renderJson stats)
    return d'.exitCode

/-- `feijoa extract --run`: evaluate the extracted entry in process with `IRExpr.run` through
    `runExtracted`, whose success is described by `CLI.runExtracted_ok` (issue #216). With `--steps`
    it runs `runExtractedSteps`, which `CLI.runExtractedSteps_eq` relates to it. Reading the arguments
    and printing the result are unproved I/O, as in every command. -/
private def runExtractEval (cfg : ExtractArgs) (file : System.FilePath) (entry input : String) :
    IO UInt32 := do
  let inputStr ← if input == "-" then
      try
        pure (some (← (← IO.getStdin).readToEnd))
      catch e =>
        let _ ← emitDiag cfg.json (ioDiag s!"failed to read --run arguments from stdin: {e}")
        pure none
    else pure (some input)
  match inputStr with
  | none => return 2
  | some inputStr =>
  match ← loadProjectMap file cfg.rootDirs cfg.maxImports with
  | .error d => emitDiag cfg.json d
  | .ok (rootPath, headerKnown, filesMap, _) =>
      -- `r := extractSurfaceFromFiles …` itself, so the first clause of `runExtracted_ok` is the
      -- hypothesis of `extractSurfaceFromFiles_sound`; the output is projected only after
      -- `runExtracted` returns.
      let res : Except (RunErr ExtractFileErr) ((Feijoa.Extract.ExtractedProg × List String) × List Char) :=
        let r := extractSurfaceFromFiles filesMap rootPath entry cfg.fuel false cfg.allowErasedAssumptions
          cfg.liftBool
        if cfg.steps then
          (runExtractedSteps (fun o => o.prog) r inputStr.toList).map fun (o, s, n) =>
            ((o.prog, o.assumptions), "{\"result\":".toList ++ s ++ s!",\"steps\":{n}}".toList)
        else
          (runExtracted (fun o => o.prog) r inputStr.toList).map fun (o, s) => ((o.prog, o.assumptions), s)
      match res with
      | .error (.extract eerr) => emitRootDiag cfg.json headerKnown rootPath (diagnosticOfExtractFileErr eerr)
      | .error (.decode err) =>
          emitDiag cfg.json
            { severity := .error, stage := .extract, code := "INVALID_RUN_INPUT",
              declaration := some entry,
              message := s!"--run arguments do not decode as the inputs of '{entry}': {err.render}" }
      | .ok ((prog, assumptions), s) =>
          -- `--allow-erased-assumptions`: the Lean file header and the JSON report name the
          -- assumptions the entry rests on; `--run` names them on stderr (stdout unchanged).
          if !assumptions.isEmpty then
            let _ ← emitDiag cfg.json
              { severity := .warning, stage := .extract, code := "ERASED_ASSUMPTIONS",
                declaration := some entry,
                message := s!"'{entry}' was extracted under --allow-erased-assumptions; the result is proved only if these assumptions hold: {String.intercalate ", " assumptions}" }
          if prog.hasErasedInputPreconds then
            let _ ← emitDiag cfg.json
              { severity := .warning, stage := .extract, code := "ERASED_INPUT_PRECONDITIONS",
                declaration := some entry,
                message := s!"'{entry}' has erased input preconditions; the result is proved only for arguments that satisfy them" }
          IO.println (String.ofList s)
          return 0

/-- `feijoa extract --steps-module`: write the module that counts the steps of the entry. Nothing is claimed
    about its text, which is checked like any other module. `--counted-by` checks what it says. -/
private def runStepsModule (cfg : ExtractArgs) (file : System.FilePath) (entry modName : String) :
    IO UInt32 := do
  match ← loadProjectMap file cfg.rootDirs cfg.maxImports with
  | .error d => emitDiag cfg.json d
  | .ok (rootPath, headerKnown, filesMap, _) =>
      match extractSurfaceFromFiles filesMap rootPath entry cfg.fuel false cfg.allowErasedAssumptions
          cfg.liftBool with
      | .error e => emitRootDiag cfg.json headerKnown rootPath (diagnosticOfExtractFileErr e)
      | .ok out =>
          let text := stepsModuleOf modName entry out.prog
          let counter := s!"{modName}.{stepsFunName entry}"
          match cfg.output with
          | none =>
              IO.print text
              return 0
          | some path =>
              try
                IO.FS.writeFile path text
              catch e =>
                return ← emitDiag cfg.json (ioDiag s!"failed to write '{path}': {e}")
              if cfg.json then
                IO.println s!"\{\"status\":\"ok\",\"entry\":{jsonStr entry},\"output\":{jsonStr path.toString},\"counter\":{jsonStr counter}}"
              else
                IO.println s!"ok: wrote '{counter}', which counts the steps of '{entry}' -> {path}"
              return 0

/-- `feijoa extract --counted-by`: check that a function of the project counts the steps of the entry.
    `CLI.countedByFromFiles_sound` says what a success means. -/
private def runCountedBy (cfg : ExtractArgs) (file : System.FilePath) (entry counter : String) :
    IO UInt32 := do
  match ← loadProjectMap file cfg.rootDirs cfg.maxImports with
  | .error d => emitDiag cfg.json d
  | .ok (rootPath, headerKnown, filesMap, _) =>
      match countedByFromFiles filesMap rootPath entry counter cfg.fuel cfg.allowErasedAssumptions
          cfg.liftBool with
      | .error e => emitRootDiag cfg.json headerKnown rootPath (diagnosticOfCountedErr entry e)
      | .ok _ =>
          if cfg.json then
            IO.println s!"\{\"status\":\"ok\",\"entry\":{jsonStr entry},\"countedBy\":{jsonStr counter}}"
          else
            IO.println s!"ok: '{counter}' counts the steps of '{entry}'"
          return 0

private def runExtract (args : List String) : IO UInt32 := do
  match parseExtractArgs {} args with
  | .error msg => emitDiag (hasJsonFlag args) (usageDiag msg)
  | .ok cfg =>
      if cfg.run.isSome && (cfg.output.isSome || cfg.verify || cfg.stats) then
        -- `--run` prints the entry's result on stdout and writes no Lean file.
        emitDiag cfg.json (usageDiag "--run cannot be combined with --output, --verify or --stats")
      else if cfg.steps && cfg.run.isNone then
        emitDiag cfg.json (usageDiag "--steps requires --run")
      else if cfg.stepsModule.isSome && (cfg.run.isSome || cfg.countedBy.isSome || cfg.verify || cfg.stats) then
        emitDiag cfg.json (usageDiag "--steps-module cannot be combined with --run, --counted-by, --verify or --stats")
      else if cfg.countedBy.isSome && (cfg.run.isSome || cfg.output.isSome || cfg.verify || cfg.stats) then
        emitDiag cfg.json (usageDiag "--counted-by cannot be combined with --run, --output, --verify or --stats")
      else if cfg.stats && (!cfg.json || cfg.output.isNone) then
        -- Without `--output` stdout carries the Lean source, so there is no report to extend.
        emitDiag cfg.json (usageDiag "--stats requires --json and --output")
      else
      match cfg.file, cfg.entry with
      | none, _ => emitDiag cfg.json (usageDiag "missing <file.fj> argument for 'feijoa extract'")
      | _, none => emitDiag cfg.json (usageDiag "missing required --entry <Mod.name> option for 'feijoa extract'")
      | some file, some entry =>
          match cfg.run, cfg.stepsModule, cfg.countedBy with
          | some input, _, _ => runExtractEval cfg file entry input
          | none, some modName, _ => runStepsModule cfg file entry modName
          | none, none, some counter => runCountedBy cfg file entry counter
          | none, none, none =>
          match ← loadProjectMap file cfg.rootDirs cfg.maxImports with
          | .error d => emitDiag cfg.json d
          | .ok (rootPath, headerKnown, filesMap, sources) =>
              -- `--stats` counts the pure extraction (checking, residualizing and, with `--verify`,
              -- the certificate) the same way `check --stats` counts the check (issue #365).
              let (res, allocs) ← countAllocations fun _ =>
                (extractSurfaceFromFiles filesMap rootPath entry cfg.fuel cfg.verify cfg.allowErasedAssumptions
                  cfg.liftBool).map fun o => (o.leanSource, o.assumptions, o.hasErasedInputPreconds)
              let stats := statsField cfg.stats allocs filesMap sources
              match res with
              | .error eerr => emitExtractRootDiag cfg headerKnown rootPath stats (diagnosticOfExtractFileErr eerr)
              | .ok (leanSource, assumptions, preconds) =>
                  emitExtractSuccess cfg entry leanSource assumptions preconds stats

private def parseLspArgs (acc : LspConfig) : List String → Except String LspConfig
  | [] => .ok acc
  | "--root" :: dir :: rest =>
      parseLspArgs { acc with rootDirs := acc.rootDirs ++ [System.FilePath.mk dir] } rest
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
  | "--objects" :: dir :: rest => parseLspArgs { acc with objectDirs := acc.objectDirs ++ [⟨dir⟩] } rest
  | "--objects" :: [] => .error "missing argument for --objects"
  | "--program-digest" :: d :: rest => parseLspArgs { acc with programDigest := some d } rest
  | "--program-digest" :: [] => .error "missing argument for --program-digest"
  | arg :: _ =>
      if arg.startsWith "-" then
        .error s!"unknown option '{arg}' for 'feijoa lsp'"
      else
        .error s!"unexpected positional argument '{arg}' for 'feijoa lsp'"

private def runLsp (args : List String) : IO UInt32 := do
  match parseLspArgs {} args with
  | .error msg => emitDiag false (usageDiag msg)
  | .ok cfg =>
      if !cfg.objectDirs.isEmpty && (cfg.programDigest.getD "").isEmpty then
        emitDiag false (usageDiag "--objects needs --program-digest, the SHA-256 digest of this feijoa")
      else
        match ← (readObjects cfg).run with
        | .ok objects => runLspServer cfg objects
        | .error d => emitDiag false d

private structure ResolveArgs where
  rootDirs : List System.FilePath := []
  file : Option System.FilePath := none
  repoRoot : Option System.FilePath := none
  modPath : Option ModulePath := none
  defaults : Bool := false
  json : Bool := false

private def parseResolveArgs (acc : ResolveArgs) : List String → Except String ResolveArgs
  | [] => .ok acc
  | "--json" :: rest => parseResolveArgs { acc with json := true } rest
  | "--defaults" :: rest => parseResolveArgs { acc with defaults := true } rest
  | "--root" :: dir :: rest =>
      parseResolveArgs { acc with rootDirs := acc.rootDirs ++ [System.FilePath.mk dir] } rest
  | "--root" :: [] => .error "missing argument for --root"
  | "--file" :: f :: rest =>
      parseResolveArgs { acc with file := some (System.FilePath.mk f) } rest
  | "--file" :: [] => .error "missing argument for --file"
  | "--repo-root" :: dir :: rest =>
      parseResolveArgs { acc with repoRoot := some (System.FilePath.mk dir) } rest
  | "--repo-root" :: [] => .error "missing argument for --repo-root"
  | "--module" :: mp :: rest =>
      parseResolveArgs { acc with modPath := some mp } rest
  | "--module" :: [] => .error "missing argument for --module"
  | arg :: _ =>
      if arg.startsWith "-" then
        .error s!"unknown option '{arg}' for 'feijoa resolve'"
      else
        .error s!"unexpected positional argument '{arg}' for 'feijoa resolve'"

/-- `mp` has the shape of a module name: segments separated by `.`, each an identifier as the
    lexers read one (`isIdentStart`, then `isIdentCont`). So `../X`, `/abs/X`, `A/B` and empty
    segments are refused. Keywords are not refused. -/
private def isModuleNameShape (mp : String) : Bool :=
  (mp.splitOn ".").all fun seg =>
    match seg.toList with
    | c :: rest => isIdentStart c && rest.all isIdentCont
    | [] => false

private def runResolve (args : List String) : IO UInt32 := do
  match parseResolveArgs {} args with
  | .error msg => emitDiag (hasJsonFlag args) (usageDiag msg)
  | .ok cfg =>
      if cfg.defaults then
        if cfg.modPath.isSome then
          emitDiag cfg.json (usageDiag "--defaults cannot be combined with --module")
        else
          let (roots, fallback?) ← defaultRootsAndFallbackIO cfg.rootDirs cfg.file cfg.repoRoot
          if cfg.json then
            let rootsJson := "[" ++ String.intercalate "," (roots.map (fun r => jsonStr r.toString)) ++ "]"
            let fbJson := match fallback? with | some fb => jsonStr fb.toString | none => "null"
            IO.println s!"\{\"status\":\"ok\",\"roots\":{rootsJson},\"fallbackDir\":{fbJson}}"
          else
            for r in roots do
              IO.println s!"root: {r}"
            match fallback? with
            | some fb => IO.println s!"fallback: {fb}"
            | none => pure ()
          return 0
      else
        match cfg.modPath with
        | none =>
            emitDiag cfg.json (usageDiag "missing required --module <Mod> (or --defaults) for 'feijoa resolve'")
        | some mp =>
          if !isModuleNameShape mp then
            emitDiag cfg.json (usageDiag s!"invalid module name '{mp}' for --module: expected identifiers separated by '.'")
          else
            let fallbackDir? : Option System.FilePath :=
              cfg.file.map (fun f => f.parent.getD (System.FilePath.mk "."))
            match ← resolveImportIO cfg.rootDirs fallbackDir? [] mp with
            | .offered path entry =>
                if cfg.json then
                  IO.println s!"\{\"status\":\"offered\",\"module\":{jsonStr mp},\"path\":{jsonStr path.toString},\"realPath\":{jsonStr entry.realPath.toString},\"readable\":{entry.content?.isSome}}"
                else
                  IO.println path.toString
                return 0
            | .nonOfferFallback path entry =>
                if cfg.json then
                  IO.println s!"\{\"status\":\"non_offer_fallback\",\"module\":{jsonStr mp},\"path\":{jsonStr path.toString},\"realPath\":{jsonStr entry.realPath.toString},\"readable\":{entry.content?.isSome}}"
                else
                  IO.println path.toString
                return 0
            | .missing =>
                if cfg.json then
                  IO.println s!"\{\"status\":\"missing\",\"module\":{jsonStr mp}}"
                else
                  IO.eprintln s!"missing: module '{mp}'"
                return 1
            | .ambiguous _ (p1, _) (p2, _) =>
                emitDiag cfg.json (ambiguousModuleDiag (pathToModName mp) p1 p2)

private def elaborateCommand (args : List String) : IO UInt32 := do
  match parseElaborateArgs {} args with
  | .error msg => emitDiag (hasJsonFlag args) (usageDiag msg)
  | .ok cfg =>
      match cfg.file with
      | none => emitDiag cfg.json (usageDiag "missing <file.fj> argument for 'feijoa elaborate'")
      | some file =>
          match ← (runElaborate cfg file).run with
          | .ok () => return 0
          | .error d => emitDiag cfg.json d

private def checkModuleCommand (args : List String) : IO UInt32 := do
  match parseCheckModuleArgs {} args with
  | .error msg => emitDiag (hasJsonFlag args) (usageDiag msg)
  | .ok cfg =>
      match cfg.file with
      | none => emitDiag cfg.json (usageDiag "missing <file.fj> argument for 'feijoa check-module'")
      | some file =>
          match ← (readModuleInputs cfg file).run with
          | .error d => emitDiag cfg.json d
          | .ok i =>
              match checkModule cfg.fuel i.source i.core i.supplied with
              | .error e => emitDiag cfg.json (diagnosticOfCheckModuleErr e)
              | .ok files =>
                  match ← (writeModuleFiles cfg file files).run with
                  | .ok () => return 0
                  | .error d => emitDiag cfg.json d

private def joinCommand (args : List String) : IO UInt32 := do
  match parseJoinArgs {} args with
  | .error msg => emitDiag (hasJsonFlag args) (usageDiag msg)
  | .ok cfg =>
      match cfg.root with
      | none => emitDiag cfg.json (usageDiag "missing <Module.Name> argument for 'feijoa join'")
      | some root =>
          match ← (readJoinFiles cfg).run with
          | .error d => emitDiag cfg.json d
          | .ok pairs =>
              match joinFiles root pairs with
              | .error e => emitDiag cfg.json (diagnosticOfJoinFilesErr cfg e)
              | .ok report =>
                  IO.println (if cfg.json then renderJoinReportJson report
                    else renderJoinReportHuman report)
                  return 0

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

/-- Flush standard output and error; `false` when either fails, so the output was not delivered. -/
private def flushOutput : IO Bool := do
  try
    (← IO.getStdout).flush
    (← IO.getStderr).flush
    return true
  catch _ => return false

/-- Report an exception the command did not handle, ignoring a failure to report it. -/
private def reportCrash (e : IO.Error) : IO Unit :=
  try IO.eprintln s!"uncaught exception: {e}" catch _ => pure ()

/-- How a command's result becomes the process exit status, and the results that stand for a
    malformed `--timeout-ms`, an expired budget, and an uncaught exception. -/
private structure ExitPolicy (α : Type) where
  code : α → UInt32
  usage : α
  timeout : α
  crash : α

/-- `feijoa check` exits only through `CheckOutcome.exitCode` (issue #204). An exception the run
    did not handle, or output that could not be flushed, is a host I/O error (`IO` throws only
    `IO.Error`), so it exits `2` as `docs/testing.md` §2 documents for I/O errors. -/
private def checkExits : ExitPolicy CheckOutcome :=
  { code := CheckOutcome.exitCode, usage := .usageError, timeout := .resourceLimit, crash := .ioError }

private def statusExits : ExitPolicy UInt32 :=
  { code := id, usage := 2, timeout := 3, crash := 1 }

/-- Run a command under an optional wall-clock budget. Kernel fuel bounds recursion *depth*; a
    term that uses a recursive result twice does exponential work inside a fixed depth, so a
    caller checking untrusted input needs a time bound as well (2026-11-26 review, defect `D10`).
    On expiry the process reports `TIMEOUT` and exits `3`; nothing is reported as accepted.
    Either way the process exits as soon as the first task finishes: returning from `main` would
    wait for the sleeping timer task, so a fast check under `--timeout-ms N` took `N` ms (PR #1
    review). -/
private def runWithTimeout {α : Type} (pol : ExitPolicy α) (args : List String)
    (run : List String → IO α) : IO UInt32 := do
  match takeTimeout args with
  | .error msg =>
      let _ ← emitDiag (hasJsonFlag args) (usageDiag msg)
      return pol.code pol.usage
  | .ok (none, rest) =>
      let r ← try some <$> run rest catch e => do reportCrash e; pure none
      match r with
      | some r => return pol.code (if ← flushOutput then r else pol.crash)
      | none => return pol.code pol.crash
  | .ok (some ms, rest) =>
      let work ← IO.asTask (prio := .dedicated) (run rest)
      let timer ← IO.asTask (prio := .dedicated) (IO.sleep (UInt32.ofNat (min ms 4000000000)))
      let first ← IO.waitAny
        [work.map (fun r => some r), timer.map (fun _ => (none : Option (Except IO.Error α)))]
      match first with
      | some (.ok r) =>
          IO.Process.exit (pol.code (if ← flushOutput then r else pol.crash)).toUInt8
      | some (.error e) =>
          reportCrash e
          let _ ← flushOutput
          IO.Process.exit (pol.code pol.crash).toUInt8
      | none =>
          let reported ← try do let _ ← emitDiag (hasJsonFlag args) (timeoutDiag ms); pure true
            catch _ => pure false
          let flushed ← flushOutput
          IO.Process.exit (pol.code (if reported && flushed then pol.timeout else pol.crash)).toUInt8

private def command (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] | ["help"] =>
      IO.print usageText
      return 0
  | "check" :: rest => runWithTimeout checkExits rest runCheck
  | "extract" :: rest => runWithTimeout statusExits rest runExtract
  | "elaborate" :: rest => elaborateCommand rest
  | "check-module" :: rest => checkModuleCommand rest
  | "join" :: rest => joinCommand rest
  | "lsp" :: rest => runLsp rest
  | "resolve" :: rest => runResolve rest
  | cmd :: rest =>
      emitDiag (hasJsonFlag (cmd :: rest)) (usageDiag s!"unknown command '{cmd}' (expected 'check', 'check-module', 'elaborate', 'extract', 'join', 'lsp', or 'resolve')")

/-- Whether `args` raise `--fuel` above its default. -/
private def raisesFuel (args : List String) : Bool :=
  (args.zip args.tail).any fun (option, n) => option == "--fuel" && n.toNat?.any (Feijoa.Kernel.defaultFuel < ·)

/-- Marks the process that `withStackLimit` starts, and holds the number of the one that started it. -/
private def stackLimitVar : String := "FEIJOA_STACK_LIMIT"

/-- End this process within a second after the process `pid`, where the system has `/proc`. So a caller
    that kills `feijoa` leaves nothing behind. -/
private def endAfter (pid : String) : IO Unit := do
  repeat do
    IO.sleep 1000
    unless ← System.FilePath.pathExists s!"/proc/{pid}" do IO.Process.exit 3

/-- Whether `err` has the line that Lean's run-time system prints when a stack is full. -/
private def saysStackFull (err : String) : Bool := (err.splitOn "Stack overflow detected").length > 1

/-- Whether `err` has the line that Lean's run-time system prints when the system refuses a thread. -/
private def saysNoThread (err : String) : Bool := (err.splitOn "failed to create thread").length > 1

/-- Run a command that recurses as deeply as `--fuel` allows. Lean aborts a process whose stack is
    full, and nothing inside that process can report it (#640). So with a raised `--fuel` the command
    runs in a process of its own, and an abort there becomes the diagnostic `STACK_LIMIT`, exit `3`.
    That process has one more thread, for `endAfter`. Under a limit on memory the system can refuse it,
    which aborts the process too, before the command starts. Then the command runs without that thread. -/
private def withStackLimit (args : List String) (run : IO UInt32) : IO UInt32 := do
  if let some parent ← IO.getEnv stackLimitVar then
    if parent.isNat && (← System.FilePath.pathExists "/proc/self") then
      let _ ← IO.asTask (prio := .dedicated) (endAfter parent)
    IO.Process.exit (← run).toUInt8
  else if !raisesFuel args then run
  else
    let attempt (parent : String) : IO (UInt32 × String) := do
      let child ← IO.Process.spawn {
        cmd := (← IO.appPath).toString, args := args.toArray, env := #[(stackLimitVar, parent)]
        stdin := .inherit, stdout := .inherit, stderr := .piped }
      let err ← child.stderr.readToEnd
      return (← child.wait, err)
    let first ← attempt (toString (← IO.Process.getPID))
    let (code, err) ← if first.1 == 134 && saysNoThread first.2 then attempt "none" else pure first
    if code == 139 || (code == 134 && saysStackFull err) then emitDiag (hasJsonFlag args) (stackDiag code)
    else
      IO.eprint err
      return code

def main (args : List String) : IO UInt32 := do
  match args with
  | "check" :: _ | "extract" :: _ | "elaborate" :: _ | "check-module" :: _ => withStackLimit args (command args)
  | _ => command args
