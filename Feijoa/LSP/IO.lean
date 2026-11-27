import Feijoa.LSP.Server

/-!
# Total Stdio JSON-RPC Transport & Workspace Disk Scanner (`Feijoa.LSP.IO`)

Thin, total (zero `partial`) IO shell for `feijoa lsp` (Phase 7b `M7.4`):
- `Content-Length` framed stdio reader/writer over `IO.getStdin` / `IO.getStdout`.
- Bounded directory scanner discovering `.fj` workspace files for unopened cross-module
  imports and go-to-definition (each `--root DIR`, LSP `initialize.params.rootUri`, and open
  document parent directories). Two roots that offer different files for one module stop the
  server at startup (`AMBIGUOUS_MODULE`, exit `1`), matching the batch loader's refusal. A
  directory scanned later (the `rootUri`, an opened document's directory) only adds modules the
  roots do not offer, as the batch loader looks beside the checked file only when no root offers
  the import.
- Clean LSP 3.17 exit-code handling (`0` after `shutdown` + `exit`, `1` on `exit` before
  `shutdown`).
-/

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

/-- CLI configuration for `feijoa lsp`. -/
structure LspConfig where
  rootDirs : List System.FilePath := []
  fuel : Nat := 1024
  maxFiles : Nat := 4096
  deriving Repr

/-! ## 1. Fast Module-Header Scanner & Bounded Workspace Disk Loader -/

private def isModSegChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

/-- Skip leading whitespace and `-- ...` line comments. -/
private def skipWsAndComments : Nat → List Char → List Char
  | 0, cs => cs
  | _ + 1, [] => []
  | n + 1, '-' :: '-' :: rest =>
      let afterLine := (rest.dropWhile (· != '\n')).drop 1
      skipWsAndComments n afterLine
  | n + 1, c :: rest =>
      if c == ' ' || c == '\t' || c == '\r' || c == '\n' then
        skipWsAndComments n rest
      else c :: rest

/-- Read a module name `Seg (. Seg)*`, with whitespace and `--` comments allowed on both sides of
    each `.`, as the lexer allows them between any two tokens: `module Q . Dep` is `Q.Dep`
    (PR #1 review: reading only up to the first space gave `Q`). -/
private def readModSegs : Nat → List Char → List String → Option (List String)
  | 0, _, _ => none
  | n + 1, cs, acc =>
      let seg := cs.takeWhile isModSegChar
      if seg.isEmpty then none
      else
        let rest := cs.drop seg.length
        let acc' := acc ++ [String.ofList seg]
        match skipWsAndComments (rest.length + 1) rest with
        | '.' :: more => readModSegs n (skipWsAndComments (more.length + 1) more) acc'
        | _ => some acc'

/-- Quickly extract the declared `module Foo.Bar` name from `.fj` source without
    running a full parse (falls back to `parseV2Chars` if needed). -/
def extractModulePathQuick (src : String) : Option ModulePath :=
  let cs := src.toList
  let trimmed := skipWsAndComments (cs.length + 1) cs
  match trimmed with
  | 'm' :: 'o' :: 'd' :: 'u' :: 'l' :: 'e' :: c :: rest =>
      -- The keyword ends at whitespace or at a `--` comment (`module--note` then the name on the
      -- next line is a valid header: PR #1 re-review).
      if c == ' ' || c == '\t' || c == '\r' || c == '\n' || (c == '-' && rest.head? == some '-') then
        let afterWs := skipWsAndComments (rest.length + 2) (c :: rest)
        (readModSegs (afterWs.length + 1) afterWs []).map (String.intercalate ".")
      else none
  | _ => none

/-- The module a file's header declares: the quick reader's answer, else the full parser's (for a
    header the quick reader cannot read), else `none`. -/
def headerModulePath (content : String) : Option ModulePath :=
  match extractModulePathQuick content with
  | some mp => some mp
  | none =>
      match parseV2Chars content.toList with
      | .ok m => some (modNameToPath m.name)
      | .error _ => none

/-- Bounded iterative scan of `rootDir` collecting `(ModulePath, (fileUri, sourceText))`
    entries for all `.fj` files (skipping hidden/build directories like `.git` and `.lake`). -/
def scanDirFjFilesIO (rootDir : System.FilePath) (maxFiles : Nat := 4096) :
    IO (List (ModulePath × (String × String))) := do
  if !(← rootDir.pathExists) then
    return []
  let mut stack : List System.FilePath := [rootDir]
  let mut visited : Nat := 0
  let mut entries : List (ModulePath × (String × String)) := []
  repeat do
    if visited >= maxFiles then break
    match stack with
    | [] => break
    | dir :: rest =>
        stack := rest
        let dirEntries ←
          try
            dir.readDir
          catch _ =>
            pure #[]
        for ent in dirEntries do
          if visited >= maxFiles then break
          let fn := ent.fileName
          if fn == ".git" || fn == ".lake" || fn == "build" || fn.startsWith "." then
            pure ()
          else
            let p := ent.path
            let isDir ←
              try
                p.isDir
              catch _ =>
                pure false
            if isDir then
              stack := p :: stack
            else if fn.endsWith ".fj" then
              visited := visited + 1
              let contentOpt ←
                try
                  let s ← IO.FS.readFile p
                  pure (some s)
                catch _ =>
                  pure none
              match contentOpt with
              | none => pure ()
              | some content =>
                  match headerModulePath content with
                  | none => pure ()
                  | some mp =>
                      let realP ←
                        try
                          IO.FS.realPath p
                        catch _ =>
                          pure p
                      let uri := filePathToUri realP
                      entries := (mp, (uri, content)) :: entries
  return entries

private def mergeDiskEntries (existing extra : List (ModulePath × (String × String))) :
    List (ModulePath × (String × String)) :=
  extra.foldl (fun acc e => e :: acc.filter (fun x => x.1 != e.1)) existing

/-- The paths at which an import of module `mp` is looked up under `dir`, in the batch loader's
    order: `dir/A/B.fj`, `dir/B.fj`, `dir/A.B.fj`. Batch (`Main.lean`) and the server share this, so
    their offers cannot drift apart (PR #1 review). -/
def candidatePathsIn (dir : System.FilePath) (mp : ModulePath) : List System.FilePath :=
  match (mp.splitOn ".").reverse with
  | [] => []
  | last :: revInit =>
      [(revInit.reverse.foldl (fun p seg => p / seg) dir) / s!"{last}.fj",
       dir / s!"{last}.fj", dir / s!"{mp}.fj"]

/-- The file `dir` offers for module `mp`, with its content (`none` when it cannot be read): its
    first existing candidate path whose header names `mp` or cannot be read. A file whose header
    names another module is not an offer (the flat candidate `B.fj` for `A.B` is often a different
    module); an unreadable or headerless one is, so that a broken copy is refused or reported
    instead of being passed over for another root's file. The loader reports what such a file
    holds (`IO_ERROR`, a parse error) when it loads it. -/
def rootOfferIO (dir : System.FilePath) (mp : ModulePath) :
    IO (Option (System.FilePath × Option String)) := do
  for c in candidatePathsIn dir mp do
    if ← c.pathExists then
      let content? ← try (some <$> IO.FS.readFile c) catch _ => pure none
      match content?.bind headerModulePath with
      | some h => if h == mp then return some (c, content?)
      | none => return some (c, content?)
  return none

/-- What `dir` offers for each module of `mods`, as index entries `(module, (uri, content))`. A
    file elsewhere in `dir` (`archive/Old.fj` declaring `Q.Dep`) is not an offer of `Q.Dep`, since
    batch never loads it for `import Q.Dep` (PR #1 review). -/
def rootOffersIO (dir : System.FilePath) (mods : List ModulePath) :
    IO (List (ModulePath × (String × String))) := do
  let mut offers : List (ModulePath × (String × String)) := []
  for mp in mods do
    match ← rootOfferIO dir mp with
    | some (c, content?) =>
        let real ← try IO.FS.realPath c catch _ => pure c
        offers := offers ++ [(mp, (filePathToUri real, content?.getD ""))]
    | none => pure ()
  return offers

/-- The first module that two different `--root` scans offer as different files, with both file
    URIs. Duplicates inside one root keep their earlier behaviour (the later scan wins). -/
def findCrossRootDuplicate (perRoot : List (List (ModulePath × (String × String)))) :
    Option (ModulePath × String × String) :=
  let rec go (seen : List (ModulePath × String × Nat)) (k : Nat) :
      List (List (ModulePath × (String × String))) → Option (ModulePath × String × String)
    | [] => none
    | entries :: rest =>
        match entries.findSome? (fun e =>
            (seen.find? (fun x => x.1 == e.1 && x.2.2 != k && x.2.1 != e.2.1)).map
              (fun x => (e.1, x.2.1, e.2.1))) with
        | some dup => some dup
        | none => go (entries.map (fun e => (e.1, e.2.1, k)) ++ seen) (k + 1) rest
  go [] 0 perRoot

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
  | ok (headers : List String)
  | malformed (msg : String)

/-- Read HTTP-style LSP headers terminated by `\r\n\r\n` or `\n\n` (total `repeat do` loop). -/
private def readHeaderLines (stdin : IO.FS.Stream) : IO HeaderReadResult := do
  let mut lines : List String := []
  let mut curBytes := ByteArray.empty
  let mut sawAny := false
  let mut totalBytes : Nat := 0
  let maxHeaderBytes : Nat := 16384
  repeat do
    if totalBytes >= maxHeaderBytes then
      return .malformed "LSP header section exceeded 16 KiB limit"
    let b ← stdin.read 1
    if b.size == 0 then
      if !sawAny then return .eof
      else return .eof
    sawAny := true
    totalBytes := totalBytes + 1
    let byte := b.get! 0
    if byte == 10 then -- '\n'
      -- Strip trailing '\r' if present
      let lineBytes :=
        if curBytes.size > 0 && curBytes.get! (curBytes.size - 1) == 13 then
          curBytes.extract 0 (curBytes.size - 1)
        else curBytes
      if lineBytes.size == 0 then
        if !lines.isEmpty then
          return .ok lines.reverse
        else
          -- Ignore leading stray blank lines before headers
          curBytes := ByteArray.empty
      else
        match String.fromUTF8? lineBytes with
        | some s =>
            lines := s :: lines
            curBytes := ByteArray.empty
        | none =>
            return .malformed "invalid UTF-8 in LSP header line"
    else
      curBytes := curBytes.push byte
  return .eof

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
      | .error msg => return .desynced msg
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

private def extractHintDirs (msg : JsonVal) : List System.FilePath :=
  match msg.getStr? "method" with
  | some "initialize" =>
      match msg.getField? "params" with
      | some params =>
          let fromUri :=
            match params.getStr? "rootUri" with
            | some u => if u.isEmpty then [] else [uriToFilePath u]
            | none => []
          let fromPath :=
            match params.getStr? "rootPath" with
            | some p => if p.isEmpty then [] else [System.FilePath.mk p]
            | none => []
          fromUri ++ fromPath
      | none => []
  | some "textDocument/didOpen" =>
      match msg.getField? "params" >>= (·.getField? "textDocument") >>= (·.getStr? "uri") with
      | some u =>
          match (uriToFilePath u).parent with
          | some dir => [dir]
          | none => []
      | none => []
  | _ => []

/-- Run the total `feijoa lsp` stdio server loop until `exit` notification or stdin EOF. -/
def runLspServer (cfg : LspConfig) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut scannedDirs : List String := []
  let mut diskEntries : List (ModulePath × (String × String)) := []
  let mut perRoot : List (List (ModulePath × (String × String))) := []
  let mut perRootOffers : List (List (ModulePath × (String × String))) := []
  -- One directory named twice (once through a symlink) is scanned once, so a duplicate inside it
  -- is not reported as two roots offering one module (PR #1 review).
  let mut seenRoots : List System.FilePath := []
  let mut rootsScanned : List System.FilePath := []
  for dir in cfg.rootDirs do
    let real ← try IO.FS.realPath dir catch _ => pure dir
    if seenRoots.any (· == real) then continue
    seenRoots := seenRoots ++ [real]
    let found ← scanDirFjFilesIO dir cfg.maxFiles
    perRoot := perRoot ++ [found]
    rootsScanned := rootsScanned ++ [dir]
    scannedDirs := dir.toString :: scannedDirs
  -- Each root is asked for every module some root declares, so that a root's candidate without a
  -- readable header counts against another root's file, as in batch.
  let mods : List ModulePath := ((perRoot.foldl (· ++ ·) []).map (·.1)).eraseDups
  for dir in rootsScanned do
    perRootOffers := perRootOffers ++ [← rootOffersIO dir mods]
  -- Only offers count: two roots holding a module at a path batch never loads for it is no
  -- conflict, as in batch (PR #1 review).
  match findCrossRootDuplicate perRootOffers with
  | some (mp, u1, u2) =>
      IO.eprintln (s!"feijoa lsp: AMBIGUOUS_MODULE: module '{mp}' is offered by two --root " ++
        s!"directories ('{u1}' and '{u2}'); remove one root or rename one module")
      -- Exit `1`, as `check` and `extract` do for the same refusal (an import error, not usage).
      return 1
  | none => pure ()
  -- The index holds what batch would load and nothing else (PR #1 re-review): the roots' offers,
  -- the first root last so that its offer wins, as the batch loader takes the first offer. A file
  -- at another path in a root is not indexed, since batch reports `MISSING_MODULE` for it.
  for offers in perRootOffers.reverse do
    diskEntries := mergeDiskEntries diskEntries offers
  -- The modules the roots offer. A directory scanned later never replaces one of them (PR #1
  -- self-review), and neither does an open document at another path (PR #1 re-review): batch
  -- `check` uses a root's file whenever a root offers the module.
  let rootModules : List ModulePath := (perRootOffers.foldl (· ++ ·) []).map (·.1)
  let rootPins : List (ModulePath × List String) :=
    diskEntries.filterMap (fun e => if rootModules.any (· == e.1) then some (e.1, [e.2.1]) else none)
  -- The resolved path of each pinned file, so that a document a client opens through a symlink,
  -- or with its URI written differently, is recognized as the root's own file (PR #1 final review).
  let pinPaths : List (ModulePath × System.FilePath) := rootPins.map (fun (mp, us) =>
    (mp, match us with | u :: _ => uriToFilePath u | [] => System.FilePath.mk ""))
  let mut resolvedUris : List String := []
  let mut st : ServerState := { initServerState cfg.fuel with rootPins := rootPins }
  repeat do
    if st.exited then break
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
            -- Opportunistically scan newly referenced workspace/parent dirs for cross-module imports
            for dir in extractHintDirs j do
              let key := dir.toString
              if !scannedDirs.any (· == key) then
                scannedDirs := key :: scannedDirs
                -- Such a directory is the checked file's directory in batch terms: it adds its
                -- offers (candidate paths only, as for a root) for modules no root offers.
                let found ← scanDirFjFilesIO dir cfg.maxFiles
                let mods := ((found.map (·.1)).eraseDups).filter (fun m => !rootModules.any (· == m))
                diskEntries := mergeDiskEntries diskEntries (← rootOffersIO dir mods)
            -- A document URI seen for the first time is resolved once; if it names a pinned root
            -- file, it joins that pin.
            match j.getField? "params" >>= (·.getField? "textDocument") >>= (·.getStr? "uri") with
            | some u =>
                if !resolvedUris.any (· == u) then
                  resolvedUris := u :: resolvedUris
                  let p := uriToFilePath u
                  let real ← try IO.FS.realPath p catch _ => pure p
                  match pinPaths.find? (fun (_, rp) => rp == real) with
                  | some (mp, _) =>
                      st := { st with rootPins := st.rootPins.map (fun (m, us) =>
                        if m == mp && !us.any (· == u) then (m, us ++ [u]) else (m, us)) }
                  | none => pure ()
            | none => pure ()
            let disk := makeDiskMap diskEntries
            let (st', outMsgs) := handleMessage disk st j
            st := st'
            writeLspFrames stdout outMsgs
  return st.exitCode

end Feijoa.LSP
