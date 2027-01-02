import Feijoa.LSP.Objects

/-!
# Total Stdio JSON-RPC Transport & Per-Document Import Loader (`Feijoa.LSP.IO`)

Thin, total (zero `partial`) IO shell for `feijoa lsp` (Phase 7b `M7.4`, issue `#221`):
- `Content-Length` framed stdio reader/writer over `IO.getStdin` / `IO.getStdout`.
- Per-document transitive import loader over `Feijoa.CLI.loadTransitiveImportsFrom` +
  `Feijoa.CLI.resolveImport` (each `--root DIR`, with open-document parent directory or LSP
  `initialize.params.rootUri` as fallback only when no root offers the import). Two roots that
  offer different files for one module report `AMBIGUOUS_MODULE` on any document whose transitive
  import graph reaches that module and never block startup or documents that do not import it,
  matching batch `feijoa check` (`loadTransitiveImportsFrom_unreached_congr`,
  `loadTransitiveImportsFrom_batch_lsp_agrees`, issue `#221`).
- Clean LSP 3.17 exit-code handling (`0` after `shutdown` + `exit`, `1` on `exit` before
  `shutdown`).
-/

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI
open Feijoa.Frontend.ObjectFile

/-- CLI configuration for `feijoa lsp`. -/
structure LspConfig where
  rootDirs : List System.FilePath := []
  fuel : Nat := Kernel.defaultFuel
  maxFiles : Nat := 4096
  /-- Directories with the interface files and core files that a build wrote. -/
  objectDirs : List System.FilePath := []
  /-- The digest of this program, as the core files name it. -/
  programDigest : Option String := none
  deriving Repr

/-! ## 1. Fast Module-Header Scanner & Per-Document Workspace Disk Loader -/

theorem dropLineComment_length_le :
    ∀ (cs : List Char), (dropLineComment cs).length ≤ cs.length
  | [] => by simp [dropLineComment]
  | '\n' :: rest => by simp [dropLineComment]
  | c :: rest => by
      have ih := dropLineComment_length_le rest
      by_cases hc : c = '\n'
      · subst hc; simp [dropLineComment]
      · have hstep : dropLineComment (c :: rest) = dropLineComment rest := by
          rw [dropLineComment]
          exact hc
        rw [hstep, List.length_cons]
        omega

private theorem takeIdentChars_rem_len_le (cs : List Char) :
    (takeIdentChars cs).2.length ≤ cs.length := by
  induction cs with
  | nil => simp [takeIdentChars]
  | cons c rest ih =>
      unfold takeIdentChars
      split
      · simp only [List.length_cons]; omega
      · exact Nat.le_refl _

/-- Skip leading ASCII whitespace and `-- ...` line comments, matching `lexSurfaceLoop`. -/
def skipWsAndComments (cs : List Char) : List Char :=
  match cs with
  | [] => []
  | '\n' :: rest => skipWsAndComments rest
  | ' ' :: rest => skipWsAndComments rest
  | '\t' :: rest => skipWsAndComments rest
  | '\r' :: rest => skipWsAndComments rest
  | '-' :: '-' :: rest => skipWsAndComments (dropLineComment rest)
  | cs => cs
termination_by cs.length
decreasing_by
  all_goals
    simp_wf
    try exact Nat.lt_of_le_of_lt (dropLineComment_length_le _) (by omega)
    try omega

theorem skipWsAndComments_length_le (cs : List Char) :
    (skipWsAndComments cs).length ≤ cs.length := by
  unfold skipWsAndComments
  split
  · exact Nat.le_refl _
  · rename_i rest; have h := skipWsAndComments_length_le rest; simp only [List.length_cons]; omega
  · rename_i rest; have h := skipWsAndComments_length_le rest; simp only [List.length_cons]; omega
  · rename_i rest; have h := skipWsAndComments_length_le rest; simp only [List.length_cons]; omega
  · rename_i rest; have h := skipWsAndComments_length_le rest; simp only [List.length_cons]; omega
  · rename_i rest
    have h1 := skipWsAndComments_length_le (dropLineComment rest)
    have h2 := dropLineComment_length_le rest
    simp only [List.length_cons]
    omega
  · exact Nat.le_refl _
termination_by cs.length
decreasing_by
  all_goals
    simp_wf
    subst_vars
    simp only [List.length_cons]
    try exact Nat.lt_of_le_of_lt (dropLineComment_length_le _) (by omega)
    try omega

/-- Read a module name `Seg (. Seg)*` using the lexer's `isIdentStart`/`takeIdentChars`/`surfaceKeywordOrIdent`
    rules, with whitespace and `--` comments allowed on both sides of each `.` (`module Q . Dep` is `Q.Dep`). -/
def readModSegs (cs : List Char) : Option ModName :=
  match cs with
  | [] => none
  | c :: rest =>
      if isIdentStart c then
        let res := takeIdentChars rest
        match surfaceKeywordOrIdent (c :: res.1) with
        | .v1 (.ident seg) =>
            match _hSkip : skipWsAndComments res.2 with
            | '.' :: more =>
                match readModSegs (skipWsAndComments more) with
                | some segs => some (seg :: segs)
                | none => none
            | ch :: more =>
                if isIdentStart ch && surfaceKeywordOrIdent (ch :: (takeIdentChars more).1) == .v1 .dot then
                  none
                else
                  some [seg]
            | [] => some [seg]
        | _ => none
      else none
termination_by cs.length
decreasing_by
  simp_wf
  have h1 := skipWsAndComments_length_le more
  have h2 := skipWsAndComments_length_le (takeIdentChars rest).2
  have h3 := takeIdentChars_rem_len_le rest
  have h4 : ('.' :: more).length ≤ (takeIdentChars rest).2.length := by
    rw [← _hSkip]
    exact h2
  simp only [List.length_cons] at h4 ⊢
  omega

/-- Quickly extract the declared `module Foo.Bar` name from `.fj` source without
    running a full parse (falls back to `parseSurfaceChars` if needed). -/
def extractModulePathQuick (src : String) : Option ModulePath :=
  match skipWsAndComments src.toList with
  | c :: rest =>
      if isIdentStart c then
        let res := takeIdentChars rest
        if surfaceKeywordOrIdent (c :: res.1) == .v1 .kwModule then
          (readModSegs (skipWsAndComments res.2)).map modNameToPath
        else none
      else none
  | _ => none

/-- The module a file's header declares: the quick reader's answer, else the full parser's (for a
    header the quick reader cannot read), else `none`. -/
def headerModulePath (content : String) : Option ModulePath :=
  match extractModulePathQuick content with
  | some mp => some mp
  | none =>
      match parseSurfaceChars content.toList with
      | .ok m => some (modNameToPath m.name)
      | .error _ => none

/-- Canonical symlink-resolved path, falling back to `p` on OS error. -/
def canonicalPathIO (p : System.FilePath) : IO System.FilePath := do
  try IO.FS.realPath p catch _ => pure p

/-- Shared `AMBIGUOUS_MODULE` diagnostic for batch (`Main.lean`), `feijoa lsp`, and `feijoa resolve`. -/
def ambiguousModuleDiag (imp : ModName) (p1 p2 : System.FilePath) : Diagnostic :=
  { severity := .error
    stage := .imports
    code := "AMBIGUOUS_MODULE"
    moduleName := some (modNameToString imp)
    message := s!"module '{modNameToString imp}' is offered by two --root directories ('{p1}' and '{p2}'); remove one root or rename one module"
    kind := .rejected }

/-- Shared `IMPORT_LIMIT_EXCEEDED` diagnostic for batch (`Main.lean`) and `feijoa lsp`. -/
def importLimitDiag (limit : Nat) (nextMod : ModName) : Diagnostic :=
  { severity := .error
    stage := .imports
    code := "IMPORT_LIMIT_EXCEEDED"
    moduleName := some (modNameToString nextMod)
    message := s!"import loader budget ({limit} distinct imported modules) exhausted before loading '{modNameToString nextMod}'; increase --max-imports"
    kind := .resource }

/-- Shared `IO_ERROR` diagnostic for file read failures. -/
def ioReadDiag (modOpt : Option String) (msg : String) : Diagnostic :=
  { severity := .error
    stage := .cli
    code := "IO_ERROR"
    moduleName := modOpt
    message := msg
    kind := .io }

/-- Shared IO adapter over the verified pure `Feijoa.CLI.resolveImport`:
    1. Probes every candidate path under `roots` and optional `fallbackDir?`.
    2. For each existing candidate, resolves its canonical `realPath` and consults
       `openOverlay` (keyed by canonical `realPath`) before reading from disk.
    3. Delegates the entire offer/ambiguity/fallback decision to `Feijoa.CLI.resolveImport`.

    Batch (`Main.lean`), `feijoa lsp` (`runLspServer`), and `feijoa resolve` all call this
    exact function so their import resolution cannot drift apart (Issue #30). -/
def resolveImportIO (roots : List System.FilePath) (fallbackDir? : Option System.FilePath)
    (openOverlay : List (System.FilePath × String)) (mp : ModulePath) :
    IO (ResolveImportResult System.FilePath System.FilePath ModulePath) := do
  let searchDirs := match fallbackDir? with | some fb => roots ++ [fb] | none => roots
  let mut table : List (System.FilePath × FileEntry System.FilePath) := []
  for dir in searchDirs do
    for c in candidatePathsIn dir mp do
      if !table.any (fun kv => kv.1 == c) then
        if ← c.pathExists then
          let real ← canonicalPathIO c
          let content? ←
            match openOverlay.find? (fun kv => kv.1 == real) with
            | some (_, liveTxt) => pure (some liveTxt)
            | none => try (some <$> IO.FS.readFile c) catch _ => pure none
          table := (c, { realPath := real, content? := content? }) :: table
        else
          match openOverlay.find? (fun kv => kv.1 == c) with
          | some (_, liveTxt) =>
              table := (c, { realPath := c, content? := some liveTxt }) :: table
          | none => pure ()
  let files : System.FilePath → Option (FileEntry System.FilePath) := fun p =>
    (table.find? (fun kv => kv.1 == p)).map Prod.snd
  return Feijoa.CLI.resolveImport candidatePathsIn headerModulePath roots fallbackDir? files mp

/-- Parse a module's declared name and imported modules for transitive import loading. -/
def parseHeaderForLoader (content : String) : Option (ModName × List ModName) :=
  match parseSurfaceChars content.toList with
  | .ok m => some (m.name, m.imports.map Prod.snd)
  | .error _ => none

/-- Shared bounded-budget transitive import loader used by both batch (`Main.lean`) and
    `feijoa lsp` (`runLspServer`), instantiating `Feijoa.CLI.loadTransitiveImportsFrom`
    (`loadTransitiveImportsFrom_unreached_congr`, `loadTransitiveImportsFrom_batch_lsp_agrees`,
    issue `#221`) over `resolveImportIO`. -/
def loadTransitiveImportsIO (limit : Nat)
    (roots : List System.FilePath) (fallbackDir? : Option System.FilePath)
    (openOverlay : List (System.FilePath × String)) :
    Nat → List ModName → List ModulePath → List (ModulePath × (String × String)) →
    IO (Except Diagnostic (List (ModulePath × (String × String)))) :=
  loadTransitiveImportsFrom
    modNameToPath
    limit
    (resolveImportIO roots fallbackDir? openOverlay)
    (fun key path content? => do
      match content? with
      | some txt => pure (.ok txt)
      | none =>
          try
            pure (.ok (← IO.FS.readFile path))
          catch e =>
            pure (.error (ioReadDiag (some key)
              s!"failed to read imported file '{path}' (module '{key}'): {e}")))
    (fun content =>
      match parseHeaderForLoader content with
      | some (_, imps) => imps
      | none => [])
    filePathToUri
    ambiguousModuleDiag
    importLimitDiag

private def resolveAbsPathIO (p : System.FilePath) : IO System.FilePath := do
  let abs ←
    if p.isAbsolute then pure p
    else pure ((← IO.currentDir) / p)
  canonicalPathIO abs

private def resolveFileParentDirIO (file : System.FilePath) : IO System.FilePath := do
  let abs ←
    if file.isAbsolute then pure file
    else pure ((← IO.currentDir) / file)
  let real ← canonicalPathIO abs
  match real.parent with
  | some par => canonicalPathIO par
  | none => canonicalPathIO (System.FilePath.mk ".")

private def isSameOrSubdir (dir base : System.FilePath) : Bool :=
  let ds := dir.toString
  let bs := base.toString
  ds == bs || ds.startsWith (bs ++ "/")

/-- Canonical default `(roots, fallbackDir?)` calculation shared by `feijoa resolve --defaults`
    and the agent tools (`tools/feijoa-lsp-ctl.py`, `tools/feijoa-mcp.py`) (Issue #30). -/
def defaultRootsAndFallbackIO (explicitRoots : List System.FilePath)
    (fileArg? : Option System.FilePath) (repoRoot? : Option System.FilePath) :
    IO (List System.FilePath × Option System.FilePath) := do
  if !explicitRoots.isEmpty then
    let resolved ← explicitRoots.mapM resolveAbsPathIO
    return (resolved, none)
  let baseDir ←
    match repoRoot? with
    | some rr => resolveAbsPathIO rr
    | none => canonicalPathIO (← IO.currentDir)
  let ws ←
    match fileArg? with
    | some f => resolveFileParentDirIO f
    | none =>
        let surfaceDir := baseDir / "examples" / "surface"
        if ← surfaceDir.isDir then
          canonicalPathIO surfaceDir
        else
          canonicalPathIO (← IO.currentDir)
  let libDir := baseDir / "lib"
  if !(← libDir.isDir) then
    return ([ws], none)
  let realLib ← canonicalPathIO libDir
  if isSameOrSubdir ws realLib then
    return ([realLib], none)
  else
    return ([realLib], some ws)

private def makeDiskMap (entries : List (ModulePath × (String × String))) : WorkspaceDiskMap :=
  fun mp => (entries.find? (fun p => p.1 == mp)).map Prod.snd

/-! ## 2. Total `Content-Length` Stdio Frame Reader / Writer -/

private def readExactBytes (stdin : IO.FS.Stream) (n : Nat) : IO (Option ByteArray) := do
  let mut acc := ByteArray.empty
  let mut rem := n
  repeat do
    if rem == 0 then break
    let chunkSize : USize := (min rem 65536).toUSize
    let chunk ← stdin.read chunkSize
    if chunk.size == 0 then
      return none
    acc := acc ++ chunk
    rem := rem - chunk.size
  return some acc

private inductive HeaderReadResult where
  | eof
  | ok (headers : List (List UInt8))
  | malformed (msg : String)

/-- Read LSP headers terminated by `\r\n\r\n` or `\n\n`, one byte at a time: the pure
    reader `readHeaderFrom` of `Feijoa/LSP/Protocol.lean` with a byte source over standard input.
    `readHeaderFrom_scanHeader` proves that the same generic reader, run over a list of bytes,
    returns what `scanHeader headerLineValid HeaderScan.init` returns on them and reads exactly
    the bytes before `scanHeaderRest` (issue #207). Unproved: the byte source, and that running the
    generic code in `IO` behaves as it does over a list. -/
private def readHeaderLines (stdin : IO.FS.Stream) : IO HeaderReadResult := do
  -- An empty read is end of input; no panicking accessor is needed (issue #202).
  let next : IO (Option UInt8) := do return (← stdin.read 1)[0]?
  match ← readHeaderFrom next headerLineValid (maxHeaderBytes + 1) HeaderScan.init with
  | .needMore _ => return .eof
  | .done lines => return .ok lines
  | .malformed e => return .malformed e.message

private inductive FrameReadResult where
  | eof
  | body (raw : String)
  /-- The body was read in full but is not valid UTF-8: the stream is still in step. -/
  | frameErr (msg : String)
  /-- The header gave no usable length, so the body's extent is unknown and every later byte
      would be misread as a header. The server reports the error and stops (defect `D8`). -/
  | desynced (msg : String)

/-- Read one complete `Content-Length`-framed UTF-8 JSON body from `stdin`. -/
private def readLspFrame (stdin : IO.FS.Stream) : IO FrameReadResult := do
  match ← readHeaderLines stdin with
  | .eof => return .eof
  | .malformed msg => return .desynced msg
  | .ok headers =>
      match parseContentLength headers with
      | .error e => return .desynced e.message
      | .ok len =>
          match ← readExactBytes stdin len with
          | none => return .eof
          | some bytes =>
              match String.fromUTF8? bytes with
              | some s => return .body s
              | none => return .frameErr "invalid UTF-8 in LSP JSON-RPC body"

private def writeLspFrames (stdout : IO.FS.Stream) (msgs : List JsonVal) : IO Unit := do
  for m in msgs do
    stdout.write (encodeLspFrame m)
  stdout.flush

/-! ## 3. Main Total Stdio Server Loop (`feijoa lsp`) -/

private def extractInitRootDir (msg : JsonVal) : Option System.FilePath :=
  match msg.getStr? "method" with
  | some "initialize" =>
      match msg.getField? "params" with
      | some params =>
          match params.getStr? "rootUri" with
          | some u => if u.isEmpty then none else some (uriToFilePath u)
          | none =>
              match params.getStr? "rootPath" with
              | some p => if p.isEmpty then none else some (System.FilePath.mk p)
              | none => none
      | none => none
  | _ => none

/-- Extract `(uri, version?, text)` from `didOpen`, `didChange`, or `didSave` messages. -/
private def extractDocAnalysisTarget (st : ServerState) (msg : JsonVal) :
    Option (String × Option Nat × String) :=
  match msg.getStr? "method", msg.getField? "params" with
  | some "textDocument/didOpen", some params => do
      let td ← params.getField? "textDocument"
      let uri ← td.getStr? "uri"
      let text ← td.getStr? "text"
      pure (uri, td.getNat? "version", text)
  | some "textDocument/didChange", some params => do
      let td ← params.getField? "textDocument"
      let uri ← td.getStr? "uri"
      let changes ← params.getArr? "contentChanges"
      let lastCh ← changes.getLast?
      let text ← lastCh.getStr? "text"
      pure (uri, td.getNat? "version", text)
  | some "textDocument/didSave", some params => do
      let td ← params.getField? "textDocument"
      let uri ← td.getStr? "uri"
      match params.getStr? "text" with
      | some txt =>
          let ver? := (st.openDocs.find? (fun d => d.uri == uri)).bind (·.version?)
          pure (uri, ver?, txt)
      | none =>
          let od ← st.openDocs.find? (fun d => d.uri == uri)
          pure (uri, od.version?, od.text)
  | _, _ => none

private def buildOpenOverlayIO (st : ServerState)
    (goodByReal : List (System.FilePath × String)) :
    IO (List (System.FilePath × String)) := do
  let mut overlay : List (System.FilePath × String) := []
  for od in st.openDocs do
    let real ← canonicalPathIO (uriToFilePath od.uri)
    if !overlay.any (fun kv => kv.1 == real) then
      let snapBroken :=
        match st.docSnapshots.find? (fun s => s.uri == od.uri) with
        | some snap => !snap.checkedOk
        | none => false
      let effText :=
        if snapBroken then
          match goodByReal.find? (fun kv => kv.1 == real) with
          | some (_, goodTxt) => goodTxt
          | none => od.text
        else
          od.text
      overlay := (real, effText) :: overlay
  return overlay

/-- The elaborations that the object files in `cfg.objectDirs` hold, for the sources in `cfg.rootDirs`.
    A file that is damaged, out of date or from another `feijoa` is left out, because the server can
    do without it. A directory that cannot be read is an error. -/
def readObjects (cfg : LspConfig) : ExceptT Diagnostic IO (List ElabMemo) := do
  let orNone {α : Type} (act : ExceptT Diagnostic IO α) : ExceptT Diagnostic IO (Option α) :=
    tryCatch (some <$> act) fun _ => pure none
  let mut cores : List CoreFile := []
  let mut interfaces : List (Interface × ByteArray) := []
  for dir in cfg.objectDirs do
    for entry in ← orIOError s!"read '{dir}'" dir.readDir do
      match entry.path.extension with
      | some "fjo" =>
          if let some c ← orNone (readObjectFile decodeCore entry.path) then
            cores := c :: cores
      | some "fji" =>
          if let some i ← orNone (readObjectFile (fun b => (decodeInterface b).map (·, sha256 b)) entry.path) then
            interfaces := i :: interfaces
      | _ => pure ()
  let program := (cfg.programDigest.getD "").toUTF8
  let mut found : List ElabMemo := []
  for c in cores do
    if c.program == program && c.fuel == cfg.fuel then
      for path in cfg.rootDirs.flatMap (candidatePathsIn · (modNameToString c.module.name)) do
        if let some source ← orNone (orIOError "read a source" (IO.FS.readFile path)) then
          if let some e := elabOfObject interfaces c source.toList then
            found := e :: found
            break
  return found

/-- Run the total `feijoa lsp` stdio server loop until `exit` notification or stdin EOF. -/
def runLspServer (cfg : LspConfig) (objects : List ElabMemo := []) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  -- Deduplicate `--root` directories by canonical realPath so one directory named twice
  -- (e.g. via a symlink) is probed once (`resolveImport_root_order_indep`). Cross-root module
  -- ambiguity is reported per document by `loadTransitiveImportsIO` (`AMBIGUOUS_MODULE`),
  -- matching batch `feijoa check` (`#221`).
  let mut seenRoots : List System.FilePath := []
  let mut rootsScanned : List System.FilePath := []
  for dir in cfg.rootDirs do
    let real ← canonicalPathIO dir
    if seenRoots.any (· == real) then continue
    seenRoots := seenRoots ++ [real]
    rootsScanned := rootsScanned ++ [dir]
  let mut initRootDir? : Option System.FilePath := none
  let mut goodByReal : List (System.FilePath × String) := []
  let mut session : Session objects := .start cfg.fuel objects
  repeat do
    if session.st.exited then break
    match ← readLspFrame stdin with
    | .eof => break
    | .frameErr msg =>
        writeLspFrames stdout [rpcError .null errParseError s!"LSP frame error: {msg}"]
    | .desynced msg =>
        writeLspFrames stdout
          [rpcError .null errParseError s!"LSP frame error: {msg}; the stream cannot be resynchronized, closing"]
        return 1
    | .body raw =>
        match parseJson raw with
        | .error msg =>
            writeLspFrames stdout [rpcError .null errParseError s!"JSON parse error: {msg}"]
        | .ok j =>
            if let some dir := extractInitRootDir j then
              initRootDir? := some dir
            if j.getStr? "method" == some "textDocument/didClose" then
              if let some u := j.getField? "params" >>= (·.getField? "textDocument") >>= (·.getStr? "uri") then
                let real ← canonicalPathIO (uriToFilePath u)
                goodByReal := goodByReal.filter (fun kv => kv.1 != real)
            if session.st.initialized && !session.st.shuttingDown then
              match extractDocAnalysisTarget session.st j with
              | some (uri, ver?, text) =>
                  let docDir? : Option System.FilePath :=
                    match (uriToFilePath uri).parent with
                    | some d => some d
                    | none => initRootDir?
                  let openOverlay ← buildOpenOverlayIO session.st goodByReal
                  match parseHeaderForLoader text with
                  | none =>
                      -- The text does not parse, so the server reads no imported module.
                      let (next, outMsgs) := session.message emptyDiskMap j
                      session := next
                      writeLspFrames stdout outMsgs
                  | some (nm, imps) =>
                      match ← loadTransitiveImportsIO cfg.maxFiles rootsScanned docDir? openOverlay
                          cfg.maxFiles imps [modNameToPath nm] [] with
                      | .error diag =>
                          let (next, outMsgs) := session.preCheckError uri ver? text diag
                          session := next
                          writeLspFrames stdout outMsgs
                      | .ok loaded =>
                          let (next, outMsgs) := session.message (makeDiskMap loaded) j
                          session := next
                          if (next.st.docSnapshots.find? (fun s => s.uri == uri)).map (·.checkedOk) == some true then
                            let real ← canonicalPathIO (uriToFilePath uri)
                            goodByReal := (real, text) :: goodByReal.filter (fun kv => kv.1 != real)
                          writeLspFrames stdout outMsgs
              | none =>
                  let (next, outMsgs) := session.message emptyDiskMap j
                  session := next
                  writeLspFrames stdout outMsgs
            else
              let (next, outMsgs) := session.message emptyDiskMap j
              session := next
              writeLspFrames stdout outMsgs
  return session.st.exitCode


end Feijoa.LSP
