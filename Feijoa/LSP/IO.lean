import Feijoa.LSP.Server

/-!
# Total Stdio JSON-RPC Transport & Workspace Disk Scanner (`Feijoa.LSP.IO`)

Thin, total (zero `partial`) IO shell for `feijoa lsp` (Phase 7b `M7.4`):
- `Content-Length` framed stdio reader/writer over `IO.getStdin` / `IO.getStdout`.
- Bounded directory scanner discovering `.fj` workspace files for unopened cross-module
  imports and go-to-definition (`--root DIR`, LSP `initialize.params.rootUri`, and open
  document parent directories).
- Clean LSP 3.17 exit-code handling (`0` after `shutdown` + `exit`, `1` on `exit` before
  `shutdown`).
-/

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

/-- CLI configuration for `feijoa lsp`. -/
structure LspConfig where
  rootDir : Option System.FilePath := none
  fuel : Nat := 1024
  maxFiles : Nat := 4096
  deriving Repr

/-! ## 1. Fast Module-Header Scanner & Bounded Workspace Disk Loader -/

private def isModIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.'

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

/-- Quickly extract the declared `module Foo.Bar` name from `.fj` source without
    running a full parse (falls back to `parseV2Chars` if needed). -/
def extractModulePathQuick (src : String) : Option ModulePath :=
  let cs := src.toList
  let trimmed := skipWsAndComments (cs.length + 1) cs
  match trimmed with
  | 'm' :: 'o' :: 'd' :: 'u' :: 'l' :: 'e' :: c :: rest =>
      if c == ' ' || c == '\t' || c == '\r' || c == '\n' then
        let afterWs := skipWsAndComments (rest.length + 1) rest
        let nameChars := afterWs.takeWhile isModIdentChar
        if nameChars.isEmpty then none else some (String.ofList nameChars)
      else none
  | _ => none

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
                  let modOpt :=
                    match extractModulePathQuick content with
                    | some mp => some mp
                    | none =>
                        match parseV2Chars content.toList with
                        | .ok m => some (modNameToPath m.name)
                        | .error _ => none
                  match modOpt with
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
  match cfg.rootDir with
  | some dir =>
      let found ← scanDirFjFilesIO dir cfg.maxFiles
      diskEntries := mergeDiskEntries diskEntries found
      scannedDirs := dir.toString :: scannedDirs
  | none => pure ()
  let mut st : ServerState := initServerState cfg.fuel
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
                let found ← scanDirFjFilesIO dir cfg.maxFiles
                diskEntries := mergeDiskEntries diskEntries found
            let disk := makeDiskMap diskEntries
            let (st', outMsgs) := handleMessage disk st j
            st := st'
            writeLspFrames stdout outMsgs
  return st.exitCode

end Feijoa.LSP
