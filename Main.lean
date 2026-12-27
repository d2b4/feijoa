import Feijoa.LSP.IO
import Feijoa.CLI.Extract.Run
import Feijoa.CLI.ObjectFiles

open Feijoa.Frontend
open Feijoa.CLI
open Feijoa.LSP

/-!
# Feijoa CLI Entry Point (`Main.lean`)

Thin, total IO driver for the verified `F1`–`F5c` theorem prover, extractor, and LSP 3.17 server:
- `feijoa check [--v1-strict] [--emit-v1] [--goals] [--cache-dir DIR] [--strict-cache] [--trust-cache] [--fuel N] [--max-imports N] [--json] [--stats] [--root DIR]... <file.fj>`
- `feijoa check (--core FILE)... [--json] [--root DIR]... <file.fj>`
- `feijoa elaborate [--interface FILE]... [--write-interface FILE] [--write-core FILE] [--fuel N] [--json] <file.fj>`
- `feijoa extract [--v1-strict] [--fuel N] [--max-imports N] [--json] [--stats] [--verify] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> [--output <path.lean>]`
- `feijoa extract [--v1-strict] [--fuel N] [--max-imports N] [--json] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> --run <json-args|->`
- `feijoa lsp [--root DIR]... [--fuel N] [--max-imports N]`
- `feijoa cache gc --cache-dir DIR [--max-age-days N] [--json]`

`check --cache-dir DIR --trust-cache` counts a module whose cached object matches its SHA-256 key
as checked without validating or kernel-checking it (opt-in, issue #57). No soundness theorem
covers such a run; `Feijoa.CLI.Trust` states what is proved instead.

`elaborate` and `check --core` work with object files (`docs/design/object-files.md`).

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
- `3`: fuel, import-loader or wall-clock budget exhaustion (`OUT_OF_FUEL` / `IMPORT_LIMIT_EXCEEDED` / `TIMEOUT`)
-/

private def usageText : String :=
  "Feijoa — Verified Cartesian Cubical Theorem Prover, Extractor & LSP Server (Fragments F1–F5c, V1/V2/V3)\n\n" ++
  "Usage:\n" ++
  "  feijoa check [--v1-strict] [--emit-v1] [--emit-v1-dir DIR] [--goals] [--cache-dir DIR] [--strict-cache] [--trust-cache] [--fuel N] [--max-imports N] [--json] [--stats] [--root DIR]... <file.fj>\n" ++
  "  feijoa check (--core FILE)... [--json] [--root DIR]... <file.fj>\n" ++
  "  feijoa elaborate [--interface FILE]... [--write-interface FILE] [--write-core FILE] [--fuel N] [--json] <file.fj>\n" ++
  "  feijoa extract [--v1-strict] [--fuel N] [--max-imports N] [--json] [--stats] [--verify] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> [--output <path.lean>]\n" ++
  "  feijoa extract [--v1-strict] [--fuel N] [--max-imports N] [--json] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> --run <json-args|->\n" ++
  "  feijoa lsp [--root DIR]... [--fuel N] [--max-imports N]\n" ++
  "  feijoa resolve [--root DIR]... [--file FILE] [--json] --module <Mod>\n" ++
  "  feijoa resolve --defaults [--root DIR]... [--file FILE] [--repo-root DIR] [--json]\n" ++
  "  feijoa cache gc --cache-dir DIR [--max-age-days N] [--json]\n" ++
  "  feijoa --help\n\n" ++
  "elaborate writes object files for one module and checks nothing. check --core takes the core of\n" ++
  "every module from the files given, one --core for each, and runs the full check on them.\n" ++
  "check and extract also accept --timeout-ms N (wall-clock budget; --fuel bounds depth, not time).\n" ++
  "Every --root DIR is asked for each import; one offer is used, and two roots offering different\n" ++
  "files for one module is an error (AMBIGUOUS_MODULE). The checked file's directory is asked only\n" ++
  "when no root offers the module; the working directory is never searched.\n" ++
  "--trust-cache counts modules whose cached objects match as checked without checking them; no\n" ++
  "verified guarantee covers such a run, and its output names the modules it trusted.\n" ++
  "--stats (with --json) adds deterministic coarse counters to the check report or diagnostic;\n" ++
  "extract --stats also needs --output, since without it stdout carries the Lean source.\n" ++
  "extract --run evaluates the entry in process with the proved CoreIR evaluator and prints the\n" ++
  "JSON result, as the native program would; '-' reads the arguments from stdin. An argument that\n" ++
  "does not decode as the entry's inputs exits 1 (INVALID_RUN_INPUT), as the native program does.\n\n" ++
  "Exit codes:\n" ++
  "  0  success\n" ++
  "  1  check, cache-tampering, extraction, or extract --run argument error (or LSP exit before shutdown)\n" ++
  "  2  CLI usage or file I/O error\n" ++
  "  3  fuel, import-loader or wall-clock budget exhausted (OUT_OF_FUEL / IMPORT_LIMIT_EXCEEDED / TIMEOUT)\n"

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

/-- A cache is an optimisation. Failing to write it is reported as a warning on stderr and never
    turns an accepted check into a failure (2026-11-26 review, defect `D8`). -/
private def cacheWriteWarning (msg : String) : Diagnostic :=
  { severity := .warning, stage := .cache, code := "CACHE_WRITE_FAILED",
    message := s!"{msg}; the check result is unaffected" }

/-- `--emit-v1` or `--emit-v1-dir` could not produce text that parses back to the checked module
    (`prettySModuleChecked`, issue #150). Nothing is written for that run. -/
private def emitV1Diag (msg : String) : Diagnostic :=
  { severity := .error, stage := .cli, code := "EMIT_V1_FAILED",
    message := s!"{msg}; nothing was emitted", kind := .io }

private def cacheTamperedDiag (modOpt : Option String) (msg : String) : Diagnostic :=
  { severity := .error, stage := .cache, code := "CACHE_TAMPERED", moduleName := modOpt,
    message := msg, kind := .rejected }

private structure CheckArgs where
  fuel : Nat := 1024
  maxImports : Nat := 4096
  json : Bool := false
  v1Strict : Bool := false
  emitV1 : Bool := false
  emitV1Dir : Option System.FilePath := none
  goals : Bool := false
  cacheDir : Option System.FilePath := none
  strictCache : Bool := false
  trustCache : Bool := false
  stats : Bool := false
  /-- Core files (`--core`). When there is one, no module is elaborated. -/
  coreFiles : List System.FilePath := []
  rootDirs : List System.FilePath := []
  file : Option System.FilePath := none

private def parseCheckArgs (acc : CheckArgs) : List String → Except String CheckArgs
  | [] => .ok acc
  | "--json" :: rest => parseCheckArgs { acc with json := true } rest
  | "--stats" :: rest => parseCheckArgs { acc with stats := true } rest
  | "--v1-strict" :: rest => parseCheckArgs { acc with v1Strict := true } rest
  | "--emit-v1" :: rest => parseCheckArgs { acc with emitV1 := true } rest
  | "--emit-v1-dir" :: dir :: rest =>
      parseCheckArgs { acc with emitV1Dir := some (System.FilePath.mk dir) } rest
  | "--emit-v1-dir" :: [] => .error "missing argument for --emit-v1-dir"
  | "--goals" :: rest => parseCheckArgs { acc with goals := true } rest
  | "--core" :: f :: rest =>
      parseCheckArgs { acc with coreFiles := acc.coreFiles ++ [System.FilePath.mk f] } rest
  | "--core" :: [] => .error "missing argument for --core"
  | "--strict-cache" :: rest => parseCheckArgs { acc with strictCache := true } rest
  | "--trust-cache" :: rest => parseCheckArgs { acc with trustCache := true } rest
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
  fuel : Nat := 1024
  maxImports : Nat := 4096
  json : Bool := false
  v1Strict : Bool := false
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

private def parseExtractArgs (acc : ExtractArgs) : List String → Except String ExtractArgs
  | [] => .ok acc
  | "--json" :: rest => parseExtractArgs { acc with json := true } rest
  | "--stats" :: rest => parseExtractArgs { acc with stats := true } rest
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
  | "--run" :: [] => .error "missing argument for --run (JSON arguments, or '-' for stdin)"
  | arg :: rest =>
      if arg.startsWith "-" then
        .error s!"unknown option '{arg}' for 'feijoa extract'"
      else
        match acc.file with
        | none => parseExtractArgs { acc with file := some (System.FilePath.mk arg) } rest
        | some _ => .error s!"unexpected extra positional argument '{arg}'"

private def skipV1WsComments : Nat → List Char → List Char
  | 0, cs => cs
  | fuel + 1, '\n' :: rest | fuel + 1, ' ' :: rest
  | fuel + 1, '\t' :: rest | fuel + 1, '\r' :: rest => skipV1WsComments fuel rest
  | fuel + 1, '-' :: '-' :: rest => skipV1WsComments fuel (dropLineComment rest)
  | _ + 1, cs => cs

private def readV1ModSegs : Nat → List Char → Option ModName
  | 0, _ => none
  | fuel + 1, c :: rest =>
      if isIdentStart c then
        let (tail, after) := takeIdentChars rest
        match keywordOrIdent (c :: tail) with
        | .ident seg =>
            match skipV1WsComments fuel after with
            | '.' :: more =>
                (readV1ModSegs fuel (skipV1WsComments fuel more)).map (seg :: ·)
            | _ => some [seg]
        | _ => none
      else none
  | _ + 1, [] => none

private def extractV1ModulePathQuick (src : String) : Option ModulePath :=
  let cs := src.toList
  let fuel := cs.length + 1
  match skipV1WsComments fuel cs with
  | c :: rest =>
      if isIdentStart c then
        let (tail, after) := takeIdentChars rest
        if keywordOrIdent (c :: tail) == .kwModule then
          (readV1ModSegs fuel (skipV1WsComments fuel after)).map modNameToPath
        else none
      else none
  | [] => none

private def headerModulePathForMode (v1Strict : Bool) (content : String) : Option ModulePath :=
  if v1Strict then
    match extractV1ModulePathQuick content with
    | some mp => some mp
    | none =>
        match parseChars content.toList with
        | .ok m => some (modNameToPath m.name)
        | .error _ => none
  else
    headerModulePath content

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
private def loadProjectMap (v1Strict : Bool) (file : System.FilePath) (rootDirs : List System.FilePath)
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
    match parseHeaderForLoader v1Strict content with
    | some (nm, imps) => (modNameToPath nm, true, imps)
    | none =>
        match headerModulePathForMode v1Strict content with
        | some mp => (mp, true, [])
        | none => ("__unparsed_root__", false, [])
  match ← loadTransitiveImportsIO v1Strict maxImports rootDirs (some fileDir) []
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

private def writeEmittedV1DirIO (dir : System.FilePath) (texts : List (SModule × String)) :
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
          return .error s!"failed to write emitted V1 module '{outPath}': {e}"
  return .ok ()

private def emitCheckSuccess (cfg : CheckArgs) (rootPath : ModulePath)
    (sources : List (ModulePath × String)) (report : CheckCharReport)
    (trusted : List ModulePath := []) (stats : String := "") : IO CheckOutcome := do
  if let some outDir := cfg.emitV1Dir then
    match report.modules.mapM (fun m => (V2.prettySModuleChecked m).map (m, ·)) with
    | .error msg => return ← failCheck cfg.json (emitV1Diag msg)
    | .ok texts =>
        match ← writeEmittedV1DirIO outDir texts with
        | .ok () => pure ()
        | .error msg => return ← failCheck cfg.json (ioDiag msg)
  if cfg.emitV1 then
    let target? := match report.modules.find? (fun m => modNameToPath m.name == rootPath) with
      | some m => some m
      | none => report.modules.getLast?
    match target? with
    | some m =>
        match V2.prettySModuleChecked m with
        | .ok text => IO.print text
        | .error msg => return ← failCheck cfg.json (emitV1Diag msg)
    | none => pure ()
  else if cfg.json then
    IO.println (renderCheckReportJson report sources (if cfg.trustCache then some trusted else none) stats)
  else
    IO.println (renderCheckReportHuman report trusted)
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

/-- Warn about each module in `mods` that got no cache object because its printed `V1` does not
    parse back to the checked module (`buildCacheArtifacts_v1Source_roundTrip`, issue #150). -/
private def warnUncachedMods (cfg : CheckArgs) (mods : List ModulePath)
    (arts : List CacheArtifact) : IO Unit := do
  for mp in mods do
    if !arts.any (·.moduleName == mp) then
      let _ ← emitDiag cfg.json (cacheWriteWarning
        s!"module '{mp}' was not cached: its printed V1 does not parse back to the checked module")

private def writeCacheBestEffort (cfg : CheckArgs) (cacheDir : System.FilePath)
    (arts : List CacheArtifact) : IO Unit := do
  match ← writeDiskArtifactsIO cacheDir arts with
  | .ok () => pure ()
  | .error msg => let _ ← emitDiag cfg.json (cacheWriteWarning msg)

/-- The cache hits whose stored `v1Source` differs from the `V1` this run checked and would write.
    `v1Source` is the rendered checked module; it does not depend on where the module sits in the
    import graph, unlike the declaration ids in the object's summaries. -/
private def staleHitMods (res : CacheResolution) (diskArts : String → DiskObject)
    (fresh : List CacheArtifact) : List ModulePath :=
  res.keys.filterMap fun k =>
    if res.hitMods.any (· == k.modPath) then
      match (diskArts k.key).toOption, fresh.find? (·.moduleName == k.modPath) with
      | some disk, some art => if disk.v1Source == art.v1Source then none else some k.modPath
      | _, _ => some k.modPath
    else none

/-- The verified cached check. It reads no hints: the verdict and the report are those of
    `checkV2Files` on the sources, which `checkV2Files_sound` covers, so nothing in the cache
    directory can change what is accepted (issues #154 and #225: a hint that passes the validator
    can still choose what is checked). The cache only stores objects for later `--trust-cache`
    runs. An object that is malformed, fails its integrity check, or holds a `V1` other than the
    one this run checked is rewritten, or reported as `CACHE_TAMPERED` under `--strict-cache`. -/
private def runCheckCachedVerified (cfg : CheckArgs) (cacheDir : System.FilePath)
    (rootPath : ModulePath) (headerKnown : Bool) (filesMap : ModulePath → Option String)
    (sources : List (ModulePath × String)) (checkerId : String)
    (diskArts : String → DiskObject) (res : CacheResolution) : IO CheckOutcome := do
  if cfg.strictCache && !res.tamperedMods.isEmpty then
    match res.tamperedMods with
    | (mp, why) :: _ =>
        failCheck cfg.json (cacheTamperedDiag (some mp) s!"cached artifact for '{mp}' failed strict revalidation: {why}")
    | [] => failCheck cfg.json (cacheTamperedDiag none "cached artifact failed strict revalidation")
  else
    match checkV2Files filesMap rootPath cfg.fuel with
    | .error ferr => failCheckRoot cfg.json headerKnown rootPath (diagnosticOfV2FrontErr ferr)
    | .ok report =>
        let arts := buildCacheArtifacts "v2" cfg.fuel checkerId filesMap report
        warnUncachedMods cfg (res.keys.map (·.modPath)) arts
        let stale := staleHitMods res diskArts arts
        match cfg.strictCache, stale with
        | true, mp :: _ =>
            failCheck cfg.json (cacheTamperedDiag (some mp)
              s!"cached artifact for '{mp}' holds a V1 module that differs from the one this check verified")
        | _, _ =>
            -- Rewrite agreeing hit objects more than a day old, so `feijoa cache gc` measures age
            -- from last use; write the misses, and replace the objects that disagree.
            let hitArts := res.keys.filterMap fun k =>
              if res.hitMods.any (· == k.modPath) && !stale.any (· == k.modPath) then
                (diskArts k.key).toOption
              else none
            refreshObjectsIO cacheDir hitArts
            let newArts := arts.filter fun a =>
              res.missMods.any (· == a.moduleName) || stale.any (· == a.moduleName)
            if !newArts.isEmpty then
              writeCacheBestEffort cfg cacheDir newArts
            emitCheckSuccess cfg rootPath sources report.v1Report

/-- `feijoa check --cache-dir DIR [--strict-cache] [--trust-cache]`. Under `--trust-cache` the
    modules `trustedModulePaths` names are counted as checked (`checkV2FilesTrusted`). A trusted run
    only ever reports acceptance: if it fails for any reason, its result is discarded and the
    verified cached check decides, so a rejection never rests on the cache. -/
private def runCheckWithCache (cfg : CheckArgs) (cacheDir : System.FilePath)
    (rootPath : ModulePath) (headerKnown : Bool) (filesMap : ModulePath → Option String)
    (sources : List (ModulePath × String)) : IO CheckOutcome := do
  match V2.loadV2ModuleGraph (cfg.fuel + 64) (filesToCharMap filesMap) (pathToModName rootPath) with
  | .error ferr => failCheckRoot cfg.json headerKnown rootPath (diagnosticOfFrontErr ferr)
  | .ok v2Mods =>
      let checkerId ← checkerIdIO cacheDir
      let keys := computeGraphKeys "v2" cfg.fuel checkerId filesMap v2Mods
      let diskArts ← loadDiskArtifactsIO cacheDir keys
      let res := resolveCacheHintsWith "v2" cfg.fuel checkerId keys v2Mods diskArts
      let trusted :=
        if cfg.trustCache && !(cfg.strictCache && !res.tamperedMods.isEmpty) then
          trustedModulePaths checkerId res
        else []
      if trusted.isEmpty then
        runCheckCachedVerified cfg cacheDir rootPath headerKnown filesMap sources checkerId diskArts res
      else
        let isTrusted : ModName → Bool := fun mn => trusted.contains (modNameToPath mn)
        -- Only trusted modules take their `V1` from the cache. Every other module is elaborated
        -- from its source, so the validator checks the elaborator's output, not a cached object
        -- that could choose a projection or an implicit argument (issues #154, #225).
        let trustedHints : ModName → Option SModule := fun mn =>
          if isTrusted mn then res.lookupHint mn else none
        match checkV2FilesTrusted filesMap trustedHints isTrusted rootPath cfg.fuel with
        | .ok report =>
            let hitArts := res.keys.filterMap fun k =>
              if res.hitMods.any (· == k.modPath) then (diskArts k.key).toOption else none
            refreshObjectsIO cacheDir hitArts
            if !res.missMods.isEmpty then
              let arts := buildCacheArtifacts "v2" cfg.fuel checkerId filesMap report
              let missArts := arts.filter fun a => res.missMods.any (· == a.moduleName)
              warnUncachedMods cfg res.missMods arts
              writeCacheBestEffort cfg cacheDir missArts
            emitCheckSuccess cfg rootPath sources report.v1Report trusted
        | .error _ =>
            runCheckCachedVerified cfg cacheDir rootPath headerKnown filesMap sources checkerId diskArts res

private def runCheck (args : List String) : IO CheckOutcome := do
  match parseCheckArgs {} args with
  | .error msg => failCheck (hasJsonFlag args) (usageDiag msg)
  | .ok cfg =>
      if cfg.emitV1 && cfg.json then
        failCheck true (usageDiag "--emit-v1 cannot be combined with --json")
      else if cfg.emitV1 && cfg.emitV1Dir.isSome then
        failCheck cfg.json (usageDiag "--emit-v1 cannot be combined with --emit-v1-dir")
      else if cfg.emitV1 && cfg.goals then
        failCheck cfg.json (usageDiag "--emit-v1 cannot be combined with --goals")
      else if cfg.emitV1Dir.isSome && cfg.goals then
        failCheck cfg.json (usageDiag "--emit-v1-dir cannot be combined with --goals")
      else if cfg.v1Strict && cfg.goals then
        failCheck cfg.json (usageDiag "--goals is not supported with --v1-strict")
      else if cfg.strictCache && cfg.cacheDir.isNone then
        failCheck cfg.json (usageDiag "--strict-cache requires --cache-dir DIR")
      else if cfg.cacheDir.isSome && cfg.v1Strict then
        failCheck cfg.json (usageDiag "--cache-dir is not supported with --v1-strict")
      else if cfg.cacheDir.isSome && cfg.goals then
        failCheck cfg.json (usageDiag "--cache-dir cannot be combined with --goals")
      else if cfg.trustCache && cfg.cacheDir.isNone then
        failCheck cfg.json (usageDiag "--trust-cache requires --cache-dir DIR")
      else if cfg.trustCache && (cfg.emitV1 || cfg.emitV1Dir.isSome) then
        -- Emitted `V1` is meant to be re-checked as evidence; a trusted module's would not be.
        failCheck cfg.json (usageDiag "--trust-cache cannot be combined with --emit-v1 or --emit-v1-dir")
      else if !cfg.coreFiles.isEmpty &&
          (cfg.v1Strict || cfg.goals || cfg.cacheDir.isSome || cfg.stats) then
        failCheck cfg.json
          (usageDiag "--core cannot be combined with --v1-strict, --goals, --cache-dir or --stats")
      else if cfg.stats && !cfg.json then
        failCheck cfg.json (usageDiag "--stats requires --json")
      else if cfg.stats && (cfg.goals || cfg.cacheDir.isSome || cfg.emitV1Dir.isSome) then
        -- A cache hit or a goals listing skips work, so its counts would not be comparable.
        failCheck cfg.json (usageDiag "--stats cannot be combined with --goals, --cache-dir or --emit-v1-dir")
      else
      match cfg.file with
      | none => failCheck cfg.json (usageDiag "missing <file.fj> argument for 'feijoa check'")
      | some file =>
          match ← loadProjectMap cfg.v1Strict file cfg.rootDirs cfg.maxImports with
          | .error d => failCheck cfg.json d
          | .ok (rootPath, headerKnown, filesMap, sources) =>
              if cfg.v1Strict then
                let (res, allocs) ← countAllocations fun _ => checkFiles filesMap rootPath cfg.fuel
                let stats := statsField cfg.stats allocs filesMap sources
                match res with
                | .error ferr => failCheckRootStats cfg headerKnown rootPath stats (diagnosticOfFrontErr ferr)
                | .ok report => emitCheckSuccess cfg rootPath sources report (stats := stats)
              else if !cfg.coreFiles.isEmpty then
                match ← (readCoreFiles cfg.coreFiles).run with
                | .error d => failCheck cfg.json d
                | .ok core =>
                    match checkFilesFromCore (filesToCharMap filesMap) core (pathToModName rootPath)
                        cfg.fuel with
                    | .error e => failCheckRoot cfg.json headerKnown rootPath (diagnosticOfCoreCheckErr e)
                    | .ok report => emitCheckSuccess cfg rootPath sources report.v1Report
              else if cfg.goals then
                match inspectV2FileGoals filesMap rootPath cfg.fuel with
                | .error ferr => failCheckRoot cfg.json headerKnown rootPath (diagnosticOfV2FrontErr ferr)
                | .ok gs =>
                    if gs.isEmpty then
                      match checkV2Files filesMap rootPath cfg.fuel with
                      | .error ferr => failCheckRoot cfg.json headerKnown rootPath (diagnosticOfV2FrontErr ferr)
                      | .ok report => emitCheckSuccess cfg rootPath sources report.v1Report
                    else do
                      if cfg.json then
                        IO.println (renderGoalsJson gs)
                      else
                        IO.println (renderGoalsHuman gs)
                      return .rejected
              else
                match cfg.cacheDir with
                | some cdir => runCheckWithCache cfg cdir rootPath headerKnown filesMap sources
                | none =>
                    let (res, allocs) ← countAllocations fun _ => checkV2Files filesMap rootPath cfg.fuel
                    let stats := statsField cfg.stats allocs filesMap sources
                    match res with
                    | .error ferr => failCheckRootStats cfg headerKnown rootPath stats (diagnosticOfV2FrontErr ferr)
                    | .ok report => emitCheckSuccess cfg rootPath sources report.v1Report (stats := stats)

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

/-- `feijoa extract --run`: evaluate the extracted entry in process with `IRExpr.eval` through
    `runExtracted`, whose success is described by `CLI.runExtracted_ok` (issue #216). Reading the
    arguments and printing the result are unproved I/O, as in every command. -/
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
  match ← loadProjectMap cfg.v1Strict file cfg.rootDirs cfg.maxImports with
  | .error d => emitDiag cfg.json d
  | .ok (rootPath, headerKnown, filesMap, _) =>
      -- `r := extractV2FromFiles …` (or `extractFromFiles …`) itself, so the first clause of
      -- `runExtracted_ok` is the hypothesis of that function's soundness theorem; the output is
      -- projected only after `runExtracted` returns.
      let res : Except (RunErr ExtractFileErr) ((Feijoa.Extract.ExtractedProg × List String) × List Char) :=
        if cfg.v1Strict then
          (runExtracted (fun o => o.prog)
            (extractFromFiles filesMap rootPath entry cfg.fuel false cfg.allowErasedAssumptions
              cfg.liftBool) inputStr.toList).map fun (o, s) => ((o.prog, o.assumptions), s)
        else
          (runExtracted (fun o => o.prog)
            (extractV2FromFiles filesMap rootPath entry cfg.fuel false cfg.allowErasedAssumptions
              cfg.liftBool) inputStr.toList).map fun (o, s) => ((o.prog, o.assumptions), s)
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

private def runExtract (args : List String) : IO UInt32 := do
  match parseExtractArgs {} args with
  | .error msg => emitDiag (hasJsonFlag args) (usageDiag msg)
  | .ok cfg =>
      if cfg.run.isSome && (cfg.output.isSome || cfg.verify || cfg.stats) then
        -- `--run` prints the entry's result on stdout and writes no Lean file.
        emitDiag cfg.json (usageDiag "--run cannot be combined with --output, --verify or --stats")
      else if cfg.stats && (!cfg.json || cfg.output.isNone) then
        -- Without `--output` stdout carries the Lean source, so there is no report to extend.
        emitDiag cfg.json (usageDiag "--stats requires --json and --output")
      else
      match cfg.file, cfg.entry with
      | none, _ => emitDiag cfg.json (usageDiag "missing <file.fj> argument for 'feijoa extract'")
      | _, none => emitDiag cfg.json (usageDiag "missing required --entry <Mod.name> option for 'feijoa extract'")
      | some file, some entry =>
          match cfg.run with
          | some input => runExtractEval cfg file entry input
          | none =>
          match ← loadProjectMap cfg.v1Strict file cfg.rootDirs cfg.maxImports with
          | .error d => emitDiag cfg.json d
          | .ok (rootPath, headerKnown, filesMap, sources) =>
              -- `--stats` counts the pure extraction (checking, residualizing and, with `--verify`,
              -- the certificate) the same way `check --stats` counts the check (issue #365).
              let (res, allocs) ← countAllocations fun _ =>
                if cfg.v1Strict then
                  (extractFromFiles filesMap rootPath entry cfg.fuel cfg.verify cfg.allowErasedAssumptions
                    cfg.liftBool).map fun o => (o.leanSource, o.assumptions, o.hasErasedInputPreconds)
                else
                  (extractV2FromFiles filesMap rootPath entry cfg.fuel cfg.verify cfg.allowErasedAssumptions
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
  | arg :: _ =>
      if arg.startsWith "-" then
        .error s!"unknown option '{arg}' for 'feijoa lsp'"
      else
        .error s!"unexpected positional argument '{arg}' for 'feijoa lsp'"

private def runLsp (args : List String) : IO UInt32 := do
  match parseLspArgs {} args with
  | .error msg => emitDiag false (usageDiag msg)
  | .ok cfg => runLspServer cfg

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
    segments are refused. Keywords are not: V1 and V2 reserve different words, and
    `--v1-strict` imports `A.with`, whose last segment V2 reserves. -/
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

private structure CacheGcArgs where
  cacheDir : Option System.FilePath := none
  maxAgeDays : Nat := 30
  json : Bool := false

private def parseCacheGcArgs (acc : CacheGcArgs) : List String → Except String CacheGcArgs
  | [] => .ok acc
  | "--json" :: rest => parseCacheGcArgs { acc with json := true } rest
  | "--cache-dir" :: dir :: rest => parseCacheGcArgs { acc with cacheDir := some (System.FilePath.mk dir) } rest
  | "--cache-dir" :: [] => .error "missing argument for --cache-dir"
  | "--max-age-days" :: nStr :: rest =>
      match nStr.toNat? with
      | some n => parseCacheGcArgs { acc with maxAgeDays := n } rest
      | none => .error s!"invalid --max-age-days value '{nStr}' (expected non-negative integer)"
  | "--max-age-days" :: [] => .error "missing argument for --max-age-days"
  | arg :: _ => .error s!"unknown argument '{arg}' for 'feijoa cache gc'"

/-- `feijoa cache gc`: remove cache objects not used for `--max-age-days` days (default 30; a hit
    rewrites an object more than a day old), leftover temporary files and files of the version-1
    layout (issue #57). A removed object is rebuilt by the next check that needs it, so
    collection never changes a verdict. -/
private def runCache (args : List String) : IO UInt32 := do
  match args with
  | "gc" :: rest =>
      match parseCacheGcArgs {} rest with
      | .error msg => emitDiag (hasJsonFlag args) (usageDiag msg)
      | .ok cfg =>
          match cfg.cacheDir with
          | none => emitDiag cfg.json (usageDiag "missing required --cache-dir DIR for 'feijoa cache gc'")
          | some dir =>
              try
                let r ← collectCacheGarbageIO dir (cfg.maxAgeDays * 86400)
                if cfg.json then
                  IO.println s!"\{\"status\":\"ok\",\"removedObjects\":{r.removedObjects},\"keptObjects\":{r.keptObjects},\"removedTemporary\":{r.removedTemporary},\"removedLegacy\":{r.removedLegacy},\"removedCheckerMemos\":{r.removedCheckerMemos}}"
                else
                  IO.println s!"ok: removed {r.removedObjects} object(s), kept {r.keptObjects}; removed {r.removedTemporary} temporary, {r.removedLegacy} version-1 and {r.removedCheckerMemos} checker-memo file(s)"
                return 0
              catch e =>
                emitDiag cfg.json (ioDiag s!"cache gc failed under '{dir}': {e}")
  | _ => emitDiag (hasJsonFlag args) (usageDiag "expected 'feijoa cache gc --cache-dir DIR [--max-age-days N] [--json]'")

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

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] | ["help"] =>
      IO.print usageText
      return 0
  | "check" :: rest => runWithTimeout checkExits rest runCheck
  | "extract" :: rest => runWithTimeout statusExits rest runExtract
  | "elaborate" :: rest => elaborateCommand rest
  | "lsp" :: rest => runLsp rest
  | "resolve" :: rest => runResolve rest
  | "cache" :: rest => runCache rest
  | cmd :: rest =>
      emitDiag (hasJsonFlag (cmd :: rest)) (usageDiag s!"unknown command '{cmd}' (expected 'check', 'elaborate', 'extract', 'lsp', 'resolve', or 'cache')")
