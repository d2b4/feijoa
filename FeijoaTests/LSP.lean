import Feijoa.LSP.IO
import Feijoa.CLI.Json.Sound
import Feijoa.LSP.ObjectsSound
import Feijoa.LSP.Sound

/-!
# LSP 3.17 Server, Incremental Prefix Cache & Protocol Negative Tests (`FeijoaTests/LSP.lean`)

Phase 7b (`M7.4`) pure unit and adversarial tests for `Feijoa.LSP`:
1. `Content-Length` framing (incl. multi-byte UTF-8), case-insensitive header parsing & `file://` URIs.
2. LSP 3.17 / JSON-RPC 2.0 lifecycle & negative controls (`-32700`, `-32600`, `-32601`, `-32002`, `exit` codes `0`/`1`).
3. Multi-module `didOpen` / `didChange` / `didClose`; `hover`, `definition`, `completion` and
   `documentSymbol` answer method-not-found (`-32601`, ADR-26).
4. Verified module-prefix & declaration-prefix reuse stats (`reusedDepMods`, `reusedDecls`, `checkedDecls`)
   for tail edits, blank-line span shifts, and first-decl edits.
5. Live cubical `?h` holes and unfinished `by { ... }` tactic blocks (`feijoa/goals`).
6. Last-known-good downstream preservation (`lastGood`) across broken upstream edits and strict
   transitive invalidation once the upstream edit recovers.
-/

namespace Feijoa.LSP.Tests

open Feijoa.CLI
open Feijoa.LSP

/-! ## 1. Framing, Header Parsing & URI Round-Trips -/

private def sampleRpcMsg : JsonVal :=
  rpcResult (.int 1) (.obj [("arrow", .str "A → B")])

#guard
  let frame := encodeLspFrame sampleRpcMsg
  let body := sampleRpcMsg.render.toUTF8
  let expectedPrefix := s!"Content-Length: {body.size}\r\n\r\n".toUTF8
  frame.size == expectedPrefix.size + body.size &&
  frame.extract 0 expectedPrefix.size == expectedPrefix

private def hdrs (ls : List String) : List (List UInt8) := ls.map (·.toUTF8.toList)

#guard match parseContentLength (hdrs ["Content-Type: application/vscode-jsonrpc; charset=utf-8", "content-length: 128"]) with
  | .ok 128 => true
  | _ => false
#guard match parseContentLength (hdrs ["Content-Type: text/plain"]) with | .error _ => true | .ok _ => false
#guard match parseContentLength (hdrs ["Content-Length: nope"]) with | .error _ => true | .ok _ => false
#guard match parseContentLength (hdrs ["Content-Length: -5"]) with | .error _ => true | .ok _ => false
#guard match parseContentLength (hdrs ["  CONTENT-length  :  42  "]) with | .ok 42 => true | _ => false
#guard match parseContentLength (hdrs ["Content-Length"]) with | .error _ => true | .ok _ => false
-- `String.trimAscii` does not trim `\v` or `\f`, so neither does the header parser.
#guard match parseContentLength (hdrs ["Content-Length: 5\x0b"]) with | .error _ => true | .ok _ => false
#guard match parseContentLength (hdrs ["\x0cContent-Length: 5"]) with | .error _ => true | .ok _ => false
-- A bad value that is valid UTF-8 is quoted as text.
#guard match parseContentLength (hdrs ["Content-Length: é"]) with
  | .error e => e.message == "invalid Content-Length value 'é'"
  | .ok _ => false

-- Issue #207: the byte-built header is the text `toString` would write, and the scanner reads a
-- frame's header back to its length.
#guard [0, 7, 9, 10, 99, 100, 12345, 1000000, 18446744073709551615].all fun n =>
  frameHeaderBytes n == s!"Content-Length: {n}\r\n\r\n".toUTF8.toList
#guard match scanHeader headerLineValid HeaderScan.init (encodeLspFrame sampleRpcMsg).data.toList with
  | .done ls =>
      match parseContentLength ls with
      | .ok n => n == sampleRpcMsg.render.toUTF8.size
      | .error _ => false
  | _ => false
#guard match scanHeader headerLineValid HeaderScan.init ("\r\n\nX-A: 1\nContent-Length: 3\n\n{}}".toUTF8.toList) with
  | .done ls => ls == hdrs ["X-A: 1", "Content-Length: 3"]
  | _ => false
#guard match scanHeader headerLineValid HeaderScan.init (List.replicate maxHeaderBytes 65) with
  | .malformed e => e == .tooLong
  | _ => false
#guard match scanHeader headerLineValid HeaderScan.init ([67, 255, 10, 10] : List UInt8) with
  | .malformed e => e == .badUtf8
  | _ => false

#guard uriToFilePath "file:///tmp/my%20dir/Prelude.fj" == System.FilePath.mk "/tmp/my dir/Prelude.fj"
-- Escapes are UTF-8 bytes (PR #1 final review): `caf%C3%A9` is `café`, not two Latin-1 characters;
-- an escape that is not valid UTF-8 is kept one character per escape, as before.
#guard uriToFilePath "file:///tmp/caf%C3%A9/Prelude.fj" == System.FilePath.mk "/tmp/café/Prelude.fj"
#guard uriToFilePath "file:///tmp/%41%42/P.fj" == System.FilePath.mk "/tmp/AB/P.fj"
#guard uriToFilePath "file:///tmp/%zz/P.fj" == System.FilePath.mk "/tmp/%zz/P.fj"
#guard filePathToUri (System.FilePath.mk "/tmp/Prelude.fj") == "file:///tmp/Prelude.fj"

/-! ## 2. LSP 3.17 / JSON-RPC 2.0 Lifecycle & Protocol Negative Controls -/

private def getErrorCode? (j : JsonVal) : Option Int := do
  let err ← j.getField? "error"
  err.getInt? "code"

-- Malformed JSON → -32700 Parse Error
#guard
  let (_, out) := handleRawMessage emptyDiskMap (initServerState 128) "{bad json"
  match out with
  | [resp] => getErrorCode? resp == some errParseError
  | _ => false

-- Non-object JSON → -32600 Invalid Request
#guard
  let (_, out) := handleRawMessage emptyDiskMap (initServerState 128) "[1, 2, 3]"
  match out with
  | [resp] => getErrorCode? resp == some errInvalidRequest
  | _ => false

-- Request before `initialize` → -32002 ServerNotInitialized
#guard
  let req := "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"feijoa/stats\",\"params\":{}}"
  let (_, out) := handleRawMessage emptyDiskMap (initServerState 128) req
  match out with
  | [resp] => getErrorCode? resp == some errServerNotInitialized
  | _ => false

-- `exit` before `shutdown` → exited = true, exitCode = 1 (LSP 3.17 §3.1.2)
#guard
  let notif := "{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}"
  let (st1, out) := handleRawMessage emptyDiskMap (initServerState 128) notif
  st1.exited && st1.exitCode == 1 && out.isEmpty

-- Full lifecycle: initialize → unknown method (-32601) → unknown notif (ignored) → shutdown → post-shutdown request (-32600) → exit (0)
#guard
  let st0 := initServerState 128
  let (st1, outInit) := handleRawMessage emptyDiskMap st0 "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}"
  let initOk :=
    st1.initialized &&
    match outInit with
    | [r] =>
        match r.getField? "result" >>= (·.getField? "capabilities") with
        | some caps =>
            caps.getInt? "textDocumentSync" == some 1 &&
            caps.getBool? "feijoaGoalsProvider" == some true &&
            -- No text-editor capability is advertised (ADR-26).
            (caps.getField? "hoverProvider").isNone &&
            (caps.getField? "definitionProvider").isNone &&
            (caps.getField? "completionProvider").isNone &&
            (caps.getField? "documentSymbolProvider").isNone
        | none => false
    | _ => false
  let (st2, outUnkReq) := handleRawMessage emptyDiskMap st1 "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"workspace/nope\",\"params\":{}}"
  let unkReqOk := match outUnkReq with | [r] => getErrorCode? r == some errMethodNotFound | _ => false
  let (st3, outUnkNotif) := handleRawMessage emptyDiskMap st2 "{\"jsonrpc\":\"2.0\",\"method\":\"$/unknown\"}"
  let unkNotifOk := outUnkNotif.isEmpty
  let (st4, outShut) := handleRawMessage emptyDiskMap st3 "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"shutdown\"}"
  let shutOk := st4.shuttingDown && match outShut with
    | [r] => match r.getField? "result" with | some .null => true | _ => false
    | _ => false
  let (st5, outAfterShut) := handleRawMessage emptyDiskMap st4 "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"feijoa/stats\"}"
  let afterShutOk := match outAfterShut with | [r] => getErrorCode? r == some errInvalidRequest | _ => false
  let (st6, outExit) := handleRawMessage emptyDiskMap st5 "{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}"
  let exitOk := st6.exited && st6.exitCode == 0 && outExit.isEmpty
  initOk && unkReqOk && unkNotifOk && shutOk && afterShutOk && exitOk

/-! ## 3. Multi-Module Session & Incremental Prefix Reuse -/

private def libUri : String := "file:///ws/LspLib.fj"
private def clientUri : String := "file:///ws/LspClient.fj"

private def libSrcCore : String :=
  "module LspLib\n\n" ++
  "def addTwo (n : Nat) : Nat := succ (succ n)\n" ++
  "axiom myAx : Path Nat zero zero\n"

private def clientSrcCore : String :=
  "module LspClient\n" ++
  "import LspLib\n\n" ++
  "def useLib (n : Nat) : Nat := addTwo n\n" ++
  "theorem thm1 : addTwo zero = succ (succ zero) := <i> succ (succ zero)\n" ++
  "theorem thm2 : Path Nat zero zero := myAx\n" ++
  "theorem thm3 : useLib zero = succ (succ zero) := by { rfl }\n"

private def clientSrcTailEdit : String :=
  "module LspClient\n" ++
  "import LspLib\n\n" ++
  "def useLib (n : Nat) : Nat := addTwo n\n" ++
  "theorem thm1 : addTwo zero = succ (succ zero) := <i> succ (succ zero)\n" ++
  "theorem thm2 : Path Nat zero zero := myAx\n" ++
  "theorem thm3 : useLib (succ zero) = succ (succ (succ zero)) := by { rfl }\n"

private def clientSrcShiftLines : String :=
  "module LspClient\n" ++
  "import LspLib\n\n" ++
  "-- extra comment line shifting spans\n\n" ++
  "def useLib (n : Nat) : Nat := addTwo n\n" ++
  "theorem thm1 : addTwo zero = succ (succ zero) := <i> succ (succ zero)\n" ++
  "theorem thm2 : Path Nat zero zero := myAx\n" ++
  "theorem thm3 : useLib (succ zero) = succ (succ (succ zero)) := by { rfl }\n"

private def clientSrcFirstEdit : String :=
  "module LspClient\n" ++
  "import LspLib\n\n" ++
  "def useLib (n : Nat) : Nat := addTwo (succ n)\n" ++
  "theorem thm1 : addTwo zero = succ (succ zero) := <i> succ (succ zero)\n" ++
  "theorem thm2 : Path Nat zero zero := myAx\n" ++
  "theorem thm3 : useLib zero = succ (succ (succ zero)) := by { rfl }\n"

private def mkInit (st : ServerState) : ServerState :=
  (handleMessage emptyDiskMap st (.obj [("jsonrpc", .str "2.0"), ("id", .int 0), ("method", .str "initialize")])).1

private def mkDidOpen (uri : String) (ver : Nat) (text : String) : JsonVal :=
  rpcNotification "textDocument/didOpen"
    (.obj [("textDocument", .obj [("uri", .str uri), ("version", .int ver), ("text", .str text)])])

private def mkDidChange (uri : String) (ver : Nat) (text : String) : JsonVal :=
  rpcNotification "textDocument/didChange"
    (.obj [
      ("textDocument", .obj [("uri", .str uri), ("version", .int ver)]),
      ("contentChanges", .arr [.obj [("text", .str text)]])
    ])

private def mkReq (id : Int) (method : String) (params : JsonVal) : JsonVal :=
  .obj [("jsonrpc", .str "2.0"), ("id", .int id), ("method", .str method), ("params", params)]

private def diagCount (out : List JsonVal) : Option Nat :=
  match out with
  | [n] => (n.getField? "params" >>= (·.getArr? "diagnostics")).map List.length
  | _ => none

-- 3a. Multi-module didOpen and verified incremental prefix reuse across tail edits, blank-line
--     shifts, and first-decl edits
#guard
  let st0 := mkInit (initServerState 128)
  let (st1, outLib) := handleMessage emptyDiskMap st0 (mkDidOpen libUri 1 libSrcCore)
  let (st2, outCli) := handleMessage emptyDiskMap st1 (mkDidOpen clientUri 1 clientSrcCore)
  let openClean := diagCount outLib == some 0 && diagCount outCli == some 0
  -- Tail edit on `thm3` reuses 1 dep mod and 3 leading decls, checking only 1 decl!
  let (st3, outTail) := handleMessage emptyDiskMap st2 (mkDidChange clientUri 2 clientSrcTailEdit)
  let tailOk :=
    diagCount outTail == some 0 &&
    st3.lastStats == { reusedDepMods := 1, reusedDepElabs := 1, reusedDecls := 3, reusedDeclElabs := 3, checkedDecls := 1, totalDecls := 4 }
  -- Blank-line / comment shift reuses ALL 4 decls (`checkedDecls == 0`)!
  let (st4, outShift) := handleMessage emptyDiskMap st3 (mkDidChange clientUri 3 clientSrcShiftLines)
  let shiftOk :=
    diagCount outShift == some 0 &&
    st4.lastStats == { reusedDepMods := 1, reusedDepElabs := 1, reusedDecls := 4, reusedDeclElabs := 4, checkedDecls := 0, totalDecls := 4 }
  -- First-decl edit reuses 1 dep mod and 0 decls (re-checks all 4 decls cleanly)!
  let (st5, outFirst) := handleMessage emptyDiskMap st4 (mkDidChange clientUri 4 clientSrcFirstEdit)
  let firstOk :=
    diagCount outFirst == some 0 &&
    st5.lastStats == { reusedDepMods := 1, reusedDepElabs := 1, reusedDecls := 0, reusedDeclElabs := 0, checkedDecls := 4, totalDecls := 4 }
  openClean && tailOk && shiftOk && firstOk

-- 3a'. Issue #439: after a comment line moved every reused declaration, a later tail edit reuses
--      the moved checkpoints and checks the document, and an elaboration error reports its
--      declaration's line (0-based 8), not the erased span `elabSurfaceDecl` elaborates with.
private def clientSrcShiftTailEdit : String :=
  "module LspClient\n" ++
  "import LspLib\n\n" ++
  "-- extra comment line shifting spans\n\n" ++
  "def useLib (n : Nat) : Nat := addTwo n\n" ++
  "theorem thm1 : addTwo zero = succ (succ zero) := <i> succ (succ zero)\n" ++
  "theorem thm2 : Path Nat zero zero := myAx\n" ++
  "theorem thm3 : useLib zero = succ (succ zero) := by { rfl }\n"

private def clientSrcShiftElabErr : String :=
  "module LspClient\n" ++
  "import LspLib\n\n" ++
  "-- extra comment line shifting spans\n\n" ++
  "def useLib (n : Nat) : Nat := addTwo n\n" ++
  "theorem thm1 : addTwo zero = succ (succ zero) := <i> succ (succ zero)\n" ++
  "theorem thm2 : Path Nat zero zero := myAx\n" ++
  "theorem thm3 : useLib zero = succ (succ zero) := noSuchName\n"

private def firstDiagLine? (out : List JsonVal) : Option Int :=
  match out with
  | [n] => do
      let d ← (n.getField? "params" >>= (·.getArr? "diagnostics")).bind List.head?
      let start ← d.getField? "range" >>= (·.getField? "start")
      match start.getField? "line" with
      | some (.int l) => some l
      | _ => none
  | _ => none

#guard
  let st0 := mkInit (initServerState 128)
  let (st1, _) := handleMessage emptyDiskMap st0 (mkDidOpen libUri 1 libSrcCore)
  let (st2, _) := handleMessage emptyDiskMap st1 (mkDidOpen clientUri 1 clientSrcTailEdit)
  let (st3, outShift) := handleMessage emptyDiskMap st2 (mkDidChange clientUri 2 clientSrcShiftLines)
  let (st4, outTail) := handleMessage emptyDiskMap st3 (mkDidChange clientUri 3 clientSrcShiftTailEdit)
  let tailOk :=
    diagCount outShift == some 0 && diagCount outTail == some 0 &&
    st4.lastStats == { reusedDepMods := 1, reusedDepElabs := 1, reusedDecls := 3, reusedDeclElabs := 3, checkedDecls := 1, totalDecls := 4 } &&
    (findSnapshot st4 clientUri).map (·.checkedOk) == some true
  let (st5, outErr) := handleMessage emptyDiskMap st4 (mkDidChange clientUri 4 clientSrcShiftElabErr)
  let errOk :=
    diagCount outErr == some 1 && firstDiagLine? outErr == some 8 &&
    (findSnapshot st5 clientUri).map (·.checkedOk) == some false
  tailOk && errOk

-- 3a''. After an import changes, only what the change can affect is elaborated again
--      (`Feijoa.LSP.ElabMemo`, `checkDeclsKnown`). `MemoTop` imports `MemoMid`, which imports
--      `MemoBase`. The imports come from the disk map, so each step can change one.
private def memoBase (proof : String) (tail : String := "") : String :=
  "module MemoBase\n" ++
  "def two : Nat := succ (succ zero)\n" ++
  "theorem twoIs : two = succ (succ zero) := " ++ proof ++ "\n" ++ tail

private def memoMid : String :=
  "module MemoMid\nimport MemoBase\ndef three : Nat := succ two\n"

private def memoTop : String :=
  "module MemoTop\nimport MemoMid\nimport MemoBase\n" ++
  "theorem useTwo : two = succ (succ zero) := twoIs\n" ++
  "theorem useThree : three = succ (succ (succ zero)) := by { rfl }\n"

private def memoDisk (base : String) (mid : String := memoMid) : WorkspaceDiskMap := fun mp =>
  if mp == "MemoBase" then some ("file:///ws/MemoBase.fj", base)
  else if mp == "MemoMid" then some ("file:///ws/MemoMid.fj", mid)
  else none

private def memoUri : String := "file:///ws/MemoTop.fj"

/-- The state after `MemoTop` was opened and checked. -/
private def memoSt : ServerState :=
  (handleMessage (memoDisk (memoBase "<i> two")) (mkInit (initServerState 128))
    (mkDidOpen memoUri 1 memoTop)).1

private def memoStep (st : ServerState) (disk : WorkspaceDiskMap) (text : String := memoTop) :
    ServerState × Option Bool :=
  let st' := (handleMessage disk st (mkDidChange memoUri 2 text)).1
  (st', (findSnapshot st' memoUri).map (·.checkedOk))

#guard memoSt.lastStats == { checkedDecls := 2, totalDecls := 2 }
#guard (findSnapshot memoSt memoUri).map (·.checkedOk) == some true

-- A comment at the end of an import: nothing is elaborated, and everything is checked.
#guard
  let (st, ok) := memoStep memoSt (memoDisk (memoBase "<i> two" "-- a comment\n"))
  ok == some true &&
  st.lastStats == { reusedDepElabs := 2, reusedDeclElabs := 2, checkedDecls := 2, totalDecls := 2 }

-- Another proof of the same theorem: only that module is elaborated.
#guard
  let (st, ok) := memoStep memoSt (memoDisk (memoBase "by { rfl }"))
  ok == some true &&
  st.lastStats == { reusedDepElabs := 1, reusedDeclElabs := 2, checkedDecls := 2, totalDecls := 2 }

-- A wrong proof in an import fails the check, although the entries of the imports are the same.
#guard
  let (_, ok) := memoStep memoSt (memoDisk (memoBase "<i> zero"))
  ok == some false

-- A `def` with another body: both importers are elaborated again, and the change is noticed.
#guard
  let base := "module MemoBase\ndef two : Nat := succ zero\ntheorem twoIs : two = succ zero := <i> two\n"
  let (st, ok) := memoStep memoSt (memoDisk base)
  ok == some false && st.lastStats.reusedDepElabs == 0 && st.lastStats.reusedDeclElabs == 0

-- An error in `MemoMid` keeps the elaboration of `MemoBase`, and mending it gets everything back.
#guard
  let (st1, ok1) := memoStep memoSt (memoDisk (memoBase "by { rfl }") (memoMid ++ "def bad : Nat := noSuch\n"))
  let (st2, ok2) := memoStep st1 (memoDisk (memoBase "by { rfl }"))
  ok1 == some false && ok2 == some true &&
  st2.lastStats == { reusedDepElabs := 2, reusedDeclElabs := 2, checkedDecls := 2, totalDecls := 2 }

-- The count of elaborations used again is also right when an import fails.
#guard
  let (st, ok) := memoStep memoSt (memoDisk (memoBase "<i> two") (memoMid ++ "def bad : Nat := noSuch\n"))
  ok == some false && st.lastStats == { reusedDepElabs := 1, totalDecls := 2 }

-- An import and the open module changed together: the declarations before the edit are not
-- elaborated again. The first one moved, so its position is taken from the new text.
#guard
  let top := "module MemoTop\nimport MemoMid\nimport MemoBase\n\n" ++
    "theorem useTwo : two = succ (succ zero) := twoIs\n" ++
    "theorem useThree : three = succ two := by { rfl }\n"
  let (st, ok) := memoStep memoSt (memoDisk (memoBase "by { rfl }")) top
  ok == some true &&
  st.lastStats == { reusedDepElabs := 1, reusedDeclElabs := 1, checkedDecls := 2, totalDecls := 2 }

-- The hypotheses of `elabDepModulesMemo_eq` and `checkDeclsKnown_eq` hold of a store and of
-- checkpoints that are not empty.
private theorem handleMessage_inv {disk : WorkspaceDiskMap} {st : ServerState} {msg : JsonVal}
    {objects : List ElabMemo} (h : ServerStateInv objects st) :
    ServerStateInv objects (handleMessage disk st msg).1 := by
  have hSound := handleMessage_checkedOk_sound (disk := disk) (msg := msg) h
  cases hm : handleMessage disk st msg
  rw [hm] at hSound
  exact hSound.1
example : ServerStateInv [] memoSt := by
  unfold memoSt mkInit
  exact handleMessage_inv (handleMessage_inv (initServerState_inv 128))
#guard memoSt.elabMemo.length == 2
#guard memoSt.declPrefixCache.map (·.checkpoints.length) == [2]

-- The server's loop can't go on in a state of its own making: Lean asks for a proof that it is reached.
example {objects : List ElabMemo} (s : Session objects) : True := by
  have : Session objects := { s with st := s.st }
  fail_if_success have : Session objects := { s with st := { s.st with objects := [] } }
  fail_if_success have : Session objects := ⟨{ initServerState with useDiskResolution := true }, .start 1024⟩
  trivial

-- 3a'''. Object files (`--objects`) spare the first check the elaboration of the imports.
section Objects
open Feijoa.Frontend (CoreDecl CoreModule)
open Feijoa.Frontend.Surface (SurfaceModule GlobalInfo)
open Feijoa.Frontend.ObjectFile

private def fileInterface (b : ByteArray) : Option (Interface × ByteArray) :=
  (decodeInterface b).toOption.map (·, sha256 b)

/-- The interface file and the core file of a module, made against these interface files. -/
private def filesOf (src : String) (imports : List ByteArray) : Option (ByteArray × ByteArray) := do
  (objectFiles 128 (← imports.mapM fileInterface) src.toList).toOption

private def baseFiles := (filesOf (memoBase "<i> two") []).getD default
private def midFiles := (filesOf memoMid [baseFiles.1]).getD default

/-- What the server takes from the core file `core` and these interface files for this source. -/
private def entryOf (core : ByteArray) (interfaces : List ByteArray) (src : String) : Option ElabMemo := do
  elabOfObject (← interfaces.mapM fileInterface) (← (decodeCore core).toOption) src.toList

private def bothEntries : List ElabMemo :=
  [entryOf baseFiles.2 [midFiles.1, baseFiles.1] (memoBase "<i> two"),
   entryOf midFiles.2 [midFiles.1, baseFiles.1] memoMid].filterMap id
#guard bothEntries.length == 2

-- A file is left out if the source has changed, if an interface file that it was made with is
-- missing or has changed, or if its own has.
#guard (entryOf midFiles.2 [midFiles.1, baseFiles.1] (memoMid ++ "-- a comment\n")).isNone
#guard (entryOf midFiles.2 [midFiles.1] memoMid).isNone
#guard
  let changed := (filesOf "module MemoBase\ndef two : Nat := zero\n" []).getD default
  (entryOf midFiles.2 [midFiles.1, changed.1] memoMid).isNone &&
    (entryOf baseFiles.2 [changed.1] (memoBase "<i> two")).isNone

private def withObjects (objects : List ElabMemo) (base : String) : ServerState :=
  (handleMessage (memoDisk base) (mkInit (startServerState 128 objects)) (mkDidOpen memoUri 1 memoTop)).1
private def verdict (st : ServerState) : Option Bool := (findSnapshot st memoUri).map (·.checkedOk)

-- The first check elaborates no import, and checks them all.
#guard
  let st := withObjects bothEntries (memoBase "<i> two")
  verdict st == some true &&
  st.lastStats == { reusedDepElabs := 2, checkedDecls := 2, totalDecls := 2 }
-- If an import has changed, its file is not used. That of its importer still is, because the entries
-- are the same.
#guard
  let st := withObjects bothEntries (memoBase "by { rfl }")
  verdict st == some true && st.lastStats.reusedDepElabs == 1

-- A file with another proof, statement or definition than the source is found out by the check.
private def forged (change : CoreDecl → CoreDecl) : List ElabMemo :=
  bothEntries.map fun e => { e with core := { e.core with decls := e.core.decls.map change } }
#guard verdict (withObjects (forged id) (memoBase "<i> two")) == some true
#guard verdict (withObjects (forged fun d => { d with body := d.body.map fun _ => .leaf .zero })
  (memoBase "<i> two")) == some false
#guard verdict (withObjects (forged fun d => { d with ty := .leaf .unit }) (memoBase "<i> two")) == some false

-- `ObjectsFaithful` holds of an entry with what the elaborator gives, and there is one.
example {fuel : Nat} {m : SurfaceModule} {seen : List GlobalInfo} {core : CoreModule} {added : List GlobalInfo}
    (h : elabModuleWith [] fuel seen m = .ok (core, added)) :
    ObjectsFaithful [{ fuel, surface := m, seen, core, added }] := by
  intro e he
  cases List.mem_singleton.mp he
  exact h
#guard bothEntries.all fun e =>
  match elabModuleWith [] e.fuel e.seen e.surface with
  | .ok (core, added) => decide (core = e.core) && decide (added = e.added)
  | .error _ => false

-- The assumptions of `ObjectsWritten` can hold: these files meet them.
example {interface core : ByteArray} {cs : List Char} {i : Interface} {c : CoreFile} {e : ElabMemo}
    (hwritten : objectFiles 128 [] cs = .ok (interface, core)) (hcore : decodeCore core = .ok c)
    (hinterface : decodeInterface interface = .ok i)
    (he : elabOfObject [(i, sha256 interface)] c cs = some e) : ObjectsWritten [e] := by
  refine ⟨[interface], [cs], fun a ha b hb _ => ?_, fun a ha b hb _ => ?_, fun e' he' => ?_⟩
  · rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
  · rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
  cases List.mem_singleton.mp he'
  refine ⟨_, c, cs, fun x hx => ?_, ?_, List.mem_cons_self, he⟩
  · cases List.mem_singleton.mp hx
    exact ⟨interface, List.mem_cons_self, hinterface, rfl⟩
  · exact ⟨128, [], cs, none, .empty, interface, core, fun _ h => (nomatch h),
      List.mem_cons_self, List.mem_cons_self, hwritten, hcore⟩
#guard (entryOf baseFiles.2 [baseFiles.1] (memoBase "<i> two")).isSome

end Objects

-- 3b. ADR-26: Feijoa has no text-editor features. On an open, checked document, each of the four
--     editor requests answers method-not-found (`-32601`) and leaves the state as it was, a
--     position on `feijoa/goals` is ignored, and the same notifications get no reply.
#guard
  let st0 := mkInit (initServerState 128)
  let (st1, _) := handleMessage emptyDiskMap st0 (mkDidOpen libUri 1 libSrcCore)
  let (st2, outCli) := handleMessage emptyDiskMap st1 (mkDidOpen clientUri 1 clientSrcCore)
  let params : JsonVal := .obj [
    ("textDocument", .obj [("uri", .str clientUri)]),
    ("position", .obj [("line", .int 3), ("character", .int 32)])
  ]
  let editorMethods :=
    ["textDocument/hover", "textDocument/definition", "textDocument/completion",
     "textDocument/documentSymbol"]
  let notFound := editorMethods.all fun m =>
    let (st', out) := handleMessage emptyDiskMap st2 (mkReq 40 m params)
    st'.docSnapshots.length == st2.docSnapshots.length &&
    match out with
    | [r] => getErrorCode? r == some errMethodNotFound && (r.getField? "result").isNone
    | _ => false
  let notifSilent := editorMethods.all fun m =>
    (handleMessage emptyDiskMap st2 (rpcNotification m params)).2.isEmpty
  let (_, outGoals) := handleMessage emptyDiskMap st2 (mkReq 41 "feijoa/goals" params)
  let goalsIgnorePos := match outGoals with
    | [r] => (r.getField? "result" >>= (·.getStr? "status")) == some "ok"
    | _ => false
  diagCount outCli == some 0 && notFound && notifSilent && goalsIgnorePos

/-! ## 4. Live Cubical Holes (`?h`) & Unfinished Tactic Blocks (`feijoa/goals`) -/

private def clientWithCubicalHole : String :=
  "module LspClient\n" ++
  "import LspLib\n\n" ++
  "def useLib (n : Nat) : Nat := addTwo n\n" ++
  "theorem holeThm (n : Nat) : Path Nat n n := <i> ?h\n"

private def clientWithOpenBy : String :=
  "module LspClient\n" ++
  "import LspLib\n\n" ++
  "def useLib (n : Nat) : Nat := addTwo n\n" ++
  "theorem tacThm : Pi (n : Nat) -> Path Nat n n := by { intro n }\n"

#guard
  let st0 := mkInit (initServerState 128)
  let (st1, _) := handleMessage emptyDiskMap st0 (mkDidOpen libUri 1 libSrcCore)
  let (st2, outHole) := handleMessage emptyDiskMap st1 (mkDidOpen clientUri 1 clientWithCubicalHole)
  -- Publishes Information-severity (3) UNSOLVED_HOLE diagnostic
  let diagInfoOk := match outHole with
    | [n] => match n.getField? "params" >>= (·.getArr? "diagnostics") with
             | some [d] => d.getInt? "severity" == some 3 && d.getStr? "code" == some "UNSOLVED_HOLE"
             | _ => false
    | _ => false
  -- `feijoa/goals` returns hole "h" with cubical dim ["i"] and local "n"
  let (_, outGoals) := handleMessage emptyDiskMap st2
    (mkReq 20 "feijoa/goals" (.obj [("textDocument", .obj [("uri", .str clientUri)])]))
  let goalsOk := match outGoals with
    | [r] => match r.getField? "result" with
             | some res =>
                 res.getStr? "status" == some "goals" &&
                 match res.getArr? "goals" with
                 | some [g] =>
                     g.getStr? "hole" == some "h" &&
                     match g.getArr? "dims" with
                     | some [d0] => d0.asStr? == some "i"
                     | _ => false
                 | _ => false
             | none => false
    | _ => false
  -- Unfinished `by { intro n }` tactic block reuses `useLib` (`reusedDecls == 1`) & reports live subgoal!
  let (st3, outBy) := handleMessage emptyDiskMap st2 (mkDidChange clientUri 2 clientWithOpenBy)
  let (_, outByGoals) := handleMessage emptyDiskMap st3
    (mkReq 22 "feijoa/goals" (.obj [("textDocument", .obj [("uri", .str clientUri)])]))
  let byOk :=
    st3.lastStats.reusedDepMods == 1 &&
    st3.lastStats.reusedDecls == 1 &&
    diagCount outBy == some 1 &&
    match outByGoals with
    | [r] => match r.getField? "result" with
             | some res =>
                 res.getStr? "status" == some "goals" &&
                 match res.getArr? "goals" with
                 | some [g] =>
                     match g.getArr? "locals" with
                     | some [loc] => loc.getStr? "name" == some "n"
                     | _ => false
                 | _ => false
             | none => false
    | _ => false
  diagInfoOk && goalsOk && byOk

/-! ## 5. Last-Known-Good Downstream Preservation & Transitive Invalidation -/

private def libSrcBroken : String :=
  "module LspLib\n\n" ++
  "def addTwo (n : Nat) : Nat := \n" -- incomplete syntax error mid-edit

private def libSrcChanged : String :=
  "module LspLib\n\n" ++
  "def addTwo (n : Nat) : Nat := succ (succ (succ n))\n" ++
  "axiom myAx : Path Nat zero zero\n"

#guard
  let st0 := mkInit (initServerState 128)
  let (st1, _) := handleMessage emptyDiskMap st0 (mkDidOpen libUri 1 libSrcCore)
  let (st2, _) := handleMessage emptyDiskMap st1 (mkDidOpen clientUri 1 clientSrcCore)
  -- Break `LspLib` mid-edit → `LspLib` gets error diagnostic, `lastGood` stays intact!
  let (st3, outBroken) := handleMessage emptyDiskMap st2 (mkDidChange libUri 2 libSrcBroken)
  let brokenHasErr := diagCount outBroken == some 1
  -- Downstream `LspClient` STILL checks cleanly using `lastGood[LspLib]`!
  let (st4, outDownstreamOk) := handleMessage emptyDiskMap st3 (mkDidChange clientUri 2 clientSrcTailEdit)
  let downstreamPreserved := diagCount outDownstreamOk == some 0
  -- Now fix `LspLib` with a CHANGED semantics (`addTwo` adds 3 instead of 2) → `lastGood` updates!
  let (st5, outFixed) := handleMessage emptyDiskMap st4 (mkDidChange libUri 3 libSrcChanged)
  let fixedClean := diagCount outFixed == some 0
  -- Re-checking `LspClient` invalidates `modPrefixCache` (`reusedDepMods == 0`) and catches mismatch in `thm1`!
  let (st6, outInvalidated) := handleMessage emptyDiskMap st5 (mkDidChange clientUri 3 clientSrcCore)
  let invalidatedCaught :=
    st6.lastStats.reusedDepMods == 0 &&
    diagCount outInvalidated == some 1
  -- Closing `LspLib` clears its `openDocs`, `docSnapshots`, and `lastGood` entries while preserving caches
  let (st7, outClose) := handleMessage emptyDiskMap st6
    (rpcNotification "textDocument/didClose" (.obj [("textDocument", .obj [("uri", .str libUri)])]))
  let closeCleaned :=
    diagCount outClose == some 0 &&
    !(st7.openDocs.any (fun d => d.uri == libUri)) &&
    !(st7.docSnapshots.any (fun s => s.uri == libUri)) &&
    !(st7.lastGood.any (fun g => g.uri == libUri))
  brokenHasErr && downstreamPreserved && fixedClean && invalidatedCaught && closeCleaned

/-! ## 7. RFC 3986 URI Percent-Encoding & Round-Trip Tests (Issues #24, #29(1)) -/

#guard filePathToUri (System.FilePath.mk "/tmp/sp ace é/Prelude.fj") ==
  "file:///tmp/sp%20ace%20%C3%A9/Prelude.fj"
#guard filePathToUri (System.FilePath.mk "/tmp/pct%41x/X.fj") ==
  "file:///tmp/pct%2541x/X.fj"
#guard filePathToUri (System.FilePath.mk "/tmp/100%25/X.fj") ==
  "file:///tmp/100%2525/X.fj"
#guard
  let paths := [
    "/tmp/plain/X.fj",
    "/tmp/sp ace é/X.fj",
    "/tmp/pct%41x/X.fj",
    "/tmp/100%25/X.fj",
    "/tmp/a#b?c[d]/X.fj"
  ]
  paths.all fun p =>
    (uriToFilePath (filePathToUri (System.FilePath.mk p))).toString == p

/-! ## 9. Fast Module-Header Reader Agreement Tests (Issue #29(2)) -/

#guard
  let headerCases : List String := [
    "module A.B\n", "module A . B\n", "module--c\nA\n", "module A.B -- c\n", "module A.B.\n",
    "module A..B\n", "module A\nimport B\n", "  module A\n", "module 1A\n", "module A.1\n",
    "module A B\n", "module A.B x\n", "module\tA\n", "module\r\nA\n", "-- c\nmodule A\n",
    "module A_b'\n", "module A.b\n", "module A /- x -/\n", "module A.B.{u}\n", "module A;\n",
    "module A\ndef x : Nat := zero\n", "module A\n\ndef broken\n", "moduleA\n", "module A.B.C\n",
    "module A.def\n", "module def\n"
  ]
  headerCases.all (fun s =>
    match Feijoa.Frontend.Surface.parseSurfaceChars s.toList with
    | .ok m =>
        let expected := modNameToPath m.name
        extractModulePathQuick s == some expected && headerModulePath s == some expected
    | .error _ => true) &&
  extractModulePathQuick "module A\n\ndef broken\n" == some "A" &&
  extractModulePathQuick "module 1A\n" == none &&
  extractModulePathQuick "module A.1\n" == none &&
  extractModulePathQuick "module A.def\n" == none

/-! ## 10. Unified Pure Import Resolution Tests (Issue #30) -/

#guard
  let cands : String → String → List String := fun d m => [d ++ "/" ++ m ++ ".fj", d ++ "/flat.fj"]
  let hdr : String → Option String := fun s =>
    if s == "mod:A.B" then some "A.B"
    else if s == "mod:Other" then some "Other"
    else none
  let files : String → Option (FileEntry String) := fun p =>
    if p == "r1/A.B.fj" then some { realPath := "real/r1/A.B.fj", content? := some "mod:A.B" }
    else if p == "r2/A.B.fj" then some { realPath := "real/r2/A.B.fj", content? := some "mod:A.B" }
    else if p == "r1link/A.B.fj" then some { realPath := "real/r1/A.B.fj", content? := some "mod:A.B" }
    else if p == "rdecoy/flat.fj" then some { realPath := "real/decoy/flat.fj", content? := some "mod:Other" }
    else if p == "rbroken/A.B.fj" then some { realPath := "real/broken/A.B.fj", content? := none }
    else if p == "fb/A.B.fj" then some { realPath := "real/fb/A.B.fj", content? := some "mod:A.B" }
    else none
  let okSingle :=
    match resolveImport cands hdr ["r1"] (some "fb") files "A.B" with
    | .offered "r1/A.B.fj" _ => true
    | _ => false
  let okSymlinkDedup :=
    match resolveImport cands hdr ["r1", "r1link"] (some "fb") files "A.B" with
    | .offered _ e => e.realPath == "real/r1/A.B.fj"
    | _ => false
  let okAmbiguous :=
    match resolveImport cands hdr ["r1", "r2"] (some "fb") files "A.B" with
    | .ambiguous "A.B" (_, e1) (_, e2) => e1.realPath != e2.realPath
    | _ => false
  let okAmbiguousReversed :=
    match resolveImport cands hdr ["r2", "r1"] (some "fb") files "A.B" with
    | .ambiguous "A.B" (_, e1) (_, e2) => e1.realPath != e2.realPath
    | _ => false
  let okDecoyDoesNotHideFallback :=
    match resolveImport cands hdr ["rdecoy"] (some "fb") files "A.B" with
    | .offered "fb/A.B.fj" _ => true
    | _ => false
  let okDecoyWithoutOfferIsNonOfferFallback :=
    match resolveImport cands hdr ["rdecoy"] none files "A.B" with
    | .nonOfferFallback "rdecoy/flat.fj" _ => true
    | _ => false
  let okUnreadableIsOffer :=
    match resolveImport cands hdr ["rbroken"] (some "fb") files "A.B" with
    | .offered "rbroken/A.B.fj" e => e.content? == none
    | _ => false
  let okMissing :=
    match resolveImport cands hdr ["rempty"] none files "A.B" with
    | .missing => true
    | _ => false
  okSingle && okSymlinkDedup && okAmbiguous && okAmbiguousReversed &&
    okDecoyDoesNotHideFallback && okDecoyWithoutOfferIsNonOfferFallback &&
    okUnreadableIsOffer && okMissing

-- 11. Issue #146: RFC 8259 fractional & scientific-notation JSON numbers in `parseJson` and `feijoa lsp`
#guard
  let validRaw := ["0.5", "-0.5", "0.05", "-1.25", "1.0", "1e5", "1e+05", "2.5E-3", "-0e0", "12.34E+56"]
  let okValid := validRaw.all fun s =>
    match parseJson s with
    | .ok (.numRaw r) => r == s && (JsonVal.numRaw r).render == s
    | _ => false
  let okInts :=
    match parseJson "0", parseJson "-42", parseJson "999" with
    | .ok (.int 0), .ok (.int (-42)), .ok (.int 999) => true
    | _, _, _ => false
  let badNums := ["01", "-01", "00.5", "1.", "0.", ".5", "-.5", "1.e2", "1e", "1E", "1e+", "1E-", "-", "+1"]
  let okBad := badNums.all fun s =>
    match parseJson s with
    | .error _ => true
    | .ok _ => false
  let initRaw :=
    "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"initializationOptions\":{\"debounceSec\":0.5,\"timeout\":1e3,\"bias\":-1.25,\"scale\":2.5E-3}}}"
  let (st1, out1) := handleRawMessage emptyDiskMap (initServerState 256) initRaw
  let okInit := st1.initialized && match out1 with | [m] => (getErrorCode? m).isNone | _ => false
  let cfgRaw :=
    "{\"jsonrpc\":\"2.0\",\"method\":\"workspace/didChangeConfiguration\",\"params\":{\"settings\":{\"rate\":1.0,\"exp\":1e-4}}}"
  let (st2, out2) := handleRawMessage emptyDiskMap st1 cfgRaw
  let okCfg := st2.initialized && out2.isEmpty
  let (_, outBad) := handleRawMessage emptyDiskMap st2 "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\",\"params\":{\"bad\":1.}}"
  let okBadFrame := match outBad with | [m] => getErrorCode? m == some (-32700) | _ => false
  okValid && okInts && okBad && okInit && okCfg && okBadFrame

-- 12. Issue #132: foreign dependency check and load diagnostics land on the import line (or line 1 when indirect) and name the module
#guard
  let disk : WorkspaceDiskMap := fun mp =>
    if mp == "Good" then some ("file:///ws/Good.fj", "module Good\ndef ok : Nat := zero\n")
    else if mp == "Broken" then some ("file:///ws/Broken.fj", "module Broken\ndef bad : Nat := true\n")
    else if mp == "Mid" then some ("file:///ws/Mid.fj", "module Mid\nimport Broken\ndef m : Nat := zero\n")
    else none
  let st0 := mkInit (initServerState 128)
  let c3Src := "module C3\nimport Good\nimport Broken\ndef z : Nat := zero\n"
  let (st1, _) := handleMessage disk st0 (mkDidOpen "file:///ws/C3.fj" 1 c3Src)
  let okDirect :=
    match st1.docSnapshots.find? (·.uri == "file:///ws/C3.fj") with
    | some snap =>
        match snap.diagnostics with
        | [d] =>
            d.range.startPos.line == 2 && d.code == "TYPE_MISMATCH" &&
            (d.message.splitOn "in module Broken at 2:18: this has type 'Bool', where 'Nat' is expected").length > 1
        | _ => false
    | none => false
  let c4Src := "module C4\nimport Good\nimport Mid\ndef z : Nat := zero\n"
  let (st2, _) := handleMessage disk st1 (mkDidOpen "file:///ws/C4.fj" 1 c4Src)
  let okIndirect :=
    match st2.docSnapshots.find? (·.uri == "file:///ws/C4.fj") with
    | some snap =>
        match snap.diagnostics with
        | [d] =>
            d.range.startPos.line == 0 && d.code == "TYPE_MISMATCH" &&
            (d.message.splitOn "in module Broken at 2:18: this has type 'Bool', where 'Nat' is expected").length > 1
        | _ => false
    | none => false
  let c5Src := "module C5\nimport Good\nimport Missing\ndef z : Nat := zero\n"
  let (st3, _) := handleMessage disk st2 (mkDidOpen "file:///ws/C5.fj" 1 c5Src)
  let okMissingLine :=
    match st3.docSnapshots.find? (·.uri == "file:///ws/C5.fj") with
    | some snap =>
        match snap.diagnostics with
        | [d] =>
            d.range.startPos.line == 2 && d.code == "MISSING_MODULE" &&
            (d.message.splitOn "Missing").length > 1
        | _ => false
    | none => false
  okDirect && okIndirect && okMissingLine

-- 13. A kernel error in the open file is at the wrong expression and has both types (#630),
-- also after an edit, when the declarations before it are used again without a check
#guard
  let src (body : String) := s!"module K\nimport Good\ndef a (n : Nat) : Nat := n\ndef b (n : Nat) : Nat :=\n  a ({body})\n"
  let disk : WorkspaceDiskMap := fun mp =>
    if mp == "Good" then some ("file:///ws/Good.fj", "module Good\ndef ok : Bool := true\n") else none
  let diags (st : ServerState) : List (Nat × Nat × String) :=
    match st.docSnapshots.find? (·.uri == "file:///ws/K.fj") with
    | some snap => snap.diagnostics.map fun d => (d.range.startPos.line, d.range.startPos.character, d.message)
    | none => []
  let wrong := "this has type 'Bool', where 'Nat' is expected"
  let (st1, _) := handleMessage disk (mkInit (initServerState 128)) (mkDidOpen "file:///ws/K.fj" 1 (src "ok"))
  let (st2, _) := handleMessage disk st1 (mkDidChange "file:///ws/K.fj" 2 (src "a n"))
  let (st3, _) := handleMessage disk st2 (mkDidChange "file:///ws/K.fj" 3 (src "a (a ok)"))
  diags st1 == [(4, 5, wrong)] && diags st2 == [] && diags st3 == [(4, 10, wrong)]

/-! ## 17. JSON Codec, `ValidNumRaw` Tests (Issue #139) -/

#guard
  -- `ValidNumRaw` accepts valid fractional/scientific RFC 8259 numbers and rejects integers / malformed lexemes
  let validNums := ["0.0", "-0.025", "123.456", "1e10", "-9E+07", "6.022e-23"]
  let invalidNums := ["", "-", "0", "-42", "01.5", "-00.1", "1.", ".5", "1e", "1e+", "1e-", "1.5x"]
  let okNumWf := validNums.all ValidNumRaw && invalidNums.all (!ValidNumRaw ·)
  -- Complex well-formed `JsonVal` round-trips through `render` -> `parseJson` -> `render`
  let ctrlStr := String.ofList [Char.ofNat 0, Char.ofNat 8, Char.ofNat 12, '\n', '\r', '\t', '"', '\\', 'é']
  let sampleJson : JsonVal := .obj [
    ("nullField", .null),
    ("flags", .arr [.bool true, .bool false, .arr [], .obj []]),
    ("ints", .arr [.int 0, .int (-1), .int 9876543210, .int (-9876543210)]),
    ("reals", .arr [.numRaw "-0.025", .numRaw "6.022e+23"]),
    ("escaped", .str ctrlStr)
  ]
  let okJsonRt :=
    sampleJson.wf &&
    match parseJson sampleJson.render sampleJson.minFuel with
    | .ok parsed => parsed.render == sampleJson.render && parsed.getStr? "escaped" == some ctrlStr
    | .error _ => false
  okNumWf && okJsonRt

/-! ## 13. Span-Insensitive `SurfaceImportSpecs.beqNoSpan` & `SurfaceDecl.beqNoSpan` Prefix Reuse (Issue #137) -/

private def clientShiftAboveImport : String :=
  "module LspClient\n\n" ++
  "-- extra comment above import shifting SurfaceImportSpec.span!\n\n" ++
  "import LspLib\n\n" ++
  "def useLib (n : Nat) : Nat := addTwo n\n" ++
  "theorem thm1 : addTwo zero = succ (succ zero) := <i> succ (succ zero)\n" ++
  "theorem thm2 : Path Nat zero zero := myAx\n" ++
  "theorem thm3 : useLib zero = succ (succ zero) := by {\n\n  -- extra blank line inside tactic block\n  rfl\n}\n"

private def clientChangedImportFilter : String :=
  "module LspClient\n" ++
  "import LspLib hiding (myAx)\n\n" ++
  "def useLib (n : Nat) : Nat := addTwo n\n" ++
  "theorem thm1 : addTwo zero = succ (succ zero) := <i> succ (succ zero)\n" ++
  "theorem thm2 : Path Nat zero zero := LspLib.myAx\n" ++
  "theorem thm3 : useLib zero = succ (succ zero) := by { rfl }\n"

private def clientChangedTactic : String :=
  "module LspClient\n" ++
  "import LspLib\n\n" ++
  "def useLib (n : Nat) : Nat := addTwo n\n" ++
  "theorem thm1 : addTwo zero = succ (succ zero) := <i> succ (succ zero)\n" ++
  "theorem thm2 : Path Nat zero zero := myAx\n" ++
  "theorem thm3 : useLib zero = succ (succ zero) := by { exact (<i> succ (succ zero)) }\n"

#guard
  let st0 := mkInit (initServerState 128)
  let (st1, _) := handleMessage emptyDiskMap st0 (mkDidOpen libUri 1 libSrcCore)
  let (st2, outOpen) := handleMessage emptyDiskMap st1 (mkDidOpen clientUri 1 clientSrcCore)
  -- Positive: shifting lines above `import LspLib` (changing `SurfaceImportSpec.span`) AND inside `by { ... }`
  -- still reuses ALL 4 declarations (`checkedDecls == 0`) via `SurfaceImportSpecs.beqNoSpan` + `SurfaceDecl.beqNoSpan`!
  let (st3, outShiftImp) := handleMessage emptyDiskMap st2 (mkDidChange clientUri 2 clientShiftAboveImport)
  let shiftImpOk :=
    diagCount outOpen == some 0 &&
    diagCount outShiftImp == some 0 &&
    st3.lastStats == { reusedDepMods := 1, reusedDepElabs := 1, reusedDecls := 4, reusedDeclElabs := 4, checkedDecls := 0, totalDecls := 4 }
  -- Negative control 1: changing `import LspLib` to `import LspLib hiding (myAx)` invalidates
  -- `declPrefixCache` completely (`reusedDecls == 0`, re-checks all 4 declarations)!
  let (st4, outFilter) := handleMessage emptyDiskMap st3 (mkDidChange clientUri 3 clientChangedImportFilter)
  let filterInvalidatedOk :=
    diagCount outFilter == some 0 &&
    st4.lastStats == { reusedDepMods := 1, reusedDepElabs := 1, reusedDecls := 0, reusedDeclElabs := 0, checkedDecls := 4, totalDecls := 4 }
  -- Negative control 2: restoring `clientSrcCore` then changing the tactic inside `by { ... }` on `thm3`
  -- reuses the 3 leading declarations and re-checks `thm3` (`reusedDecls == 3`, `checkedDecls == 1`)!
  let (st5, _) := handleMessage emptyDiskMap st4 (mkDidChange clientUri 4 clientSrcCore)
  let (st6, outTac) := handleMessage emptyDiskMap st5 (mkDidChange clientUri 5 clientChangedTactic)
  let tacInvalidatedOk :=
    diagCount outTac == some 0 &&
    st6.lastStats == { reusedDepMods := 1, reusedDepElabs := 1, reusedDecls := 3, reusedDeclElabs := 3, checkedDecls := 1, totalDecls := 4 }
  shiftImpOk && filterInvalidatedOk && tacInvalidatedOk

/-! ## 14. Exact `depSources` Cache Keying, `fuel + 512` Validator Parity & `recordPreCheckDiagnostic` (Issue #138) -/

#guard
  -- 1. Validator `fuel + 512` parity: at tiny kernel `fuel := 8`, a nested expression of depth > 8
  --    checks in batch `checkSurfaceCharModules` (which validates at `fuel + 512`) AND now also checks
  --    identically in `feijoa lsp`'s `checkDepsPrefix` and `checkDeclsIncremental`!
  let deepDepSrc :=
    "module DeepDep\n" ++
    "def ten : Nat := succ (succ (succ (succ (succ (succ (succ (succ (succ (succ zero)))))))))\n"
  let deepClientSrc :=
    "module DeepClient\nimport DeepDep\n" ++
    "def eleven : Nat := succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ zero))))))))))\n" ++
    "def twelve : Nat := succ eleven\n"
  let st0 := mkInit (initServerState 8)
  let (st1, outDep) := handleMessage emptyDiskMap st0 (mkDidOpen "file:///ws/DeepDep.fj" 1 deepDepSrc)
  let (st2, outCli) := handleMessage emptyDiskMap st1 (mkDidOpen "file:///ws/DeepClient.fj" 1 deepClientSrc)
  let fuelParityOk :=
    diagCount outDep == some 0 &&
    diagCount outCli == some 0 &&
    (findSnapshot st2 "file:///ws/DeepClient.fj").map (·.checkedOk) == some true
  -- 2. Exact `depSources` invalidation: editing `DeepDep` invalidates `modPrefixCache` and `declPrefixCache`
  --    while an unedited re-check hits both caches (`reusedDepMods == 1`, `reusedDecls == 2`).
  let (st3, _) := handleMessage emptyDiskMap st2 (mkDidChange "file:///ws/DeepClient.fj" 2 (deepClientSrc ++ "\n"))
  let hitBothOk :=
    st3.lastStats == { reusedDepMods := 1, reusedDepElabs := 1, reusedDecls := 2, reusedDeclElabs := 2, checkedDecls := 0, totalDecls := 2 }
  let deepDepSrc2 := deepDepSrc ++ "def extra : Nat := zero\n"
  let (st4, _) := handleMessage emptyDiskMap st3 (mkDidChange "file:///ws/DeepDep.fj" 2 deepDepSrc2)
  let (st5, outAfterDepEdit) := handleMessage emptyDiskMap st4 (mkDidChange "file:///ws/DeepClient.fj" 3 deepClientSrc)
  let depEditInvalidatesOk :=
    diagCount outAfterDepEdit == some 0 &&
    st5.lastStats == { reusedDepMods := 0, reusedDepElabs := 0, reusedDecls := 0, reusedDeclElabs := 0, checkedDecls := 2, totalDecls := 2 }
  -- 3. `recordPreCheckDiagnostic` sets `checkedOk = false` on the active snapshot while preserving `lastGood`!
  let fakeDiag : Diagnostic := {
    severity := .error, stage := .imports, code := "MISSING_MODULE", message := "missing Mod",
    span := some ⟨2, 1⟩
  }
  let (st6, _) := recordPreCheckDiagnostic st5 "file:///ws/DeepClient.fj" (some 4)
    "module DeepClient\nimport Missing\n" fakeDiag
  let preCheckOk :=
    (findSnapshot st6 "file:///ws/DeepClient.fj").map (·.checkedOk) == some false &&
    st6.lastGood.any (fun p => p.1 == ["DeepClient".toList])
  fuelParityOk && hitBothOk && depEditInvalidatesOk && preCheckOk

/-! ## 15. Per-Document `AMBIGUOUS_MODULE` Resolution & Unimported-Ambiguity Parity (Issue #221) -/

#guard
  let cands : String → String → List String := fun d m => [d ++ "/" ++ m ++ ".fj"]
  let hdr : String → Option String := headerModulePath
  let usedSrc := "module Used\ndef val : Nat := zero\n"
  let midSrc := "module Mid\nimport Dup\ndef m : Nat := Dup.v\n"
  let dupASrc := "module Dup\ndef v : Nat := zero\n"
  let dupBSrc := "module Dup\ndef v : Nat := succ zero\n"
  let files : String → Option (FileEntry String) := fun p =>
    if p == "r1/Used.fj" then some { realPath := "/r1/Used.fj", content? := some usedSrc }
    else if p == "r1/Mid.fj" then some { realPath := "/r1/Mid.fj", content? := some midSrc }
    else if p == "r1/Dup.fj" then some { realPath := "/r1/Dup.fj", content? := some dupASrc }
    else if p == "r2/Dup.fj" then some { realPath := "/r2/Dup.fj", content? := some dupBSrc }
    else none
  let resolveTwo := resolveImport cands hdr ["r1", "r2"] none files
  let resolveOne := resolveImport cands hdr ["r1"] none files
  let readC : String → String → Option String → Except Diagnostic String :=
    fun _ _ oc => match oc with | some c => .ok c | none => .error (ambiguousModuleDiag ["?".toList] "a" "b")
  let parseImps : String → List Feijoa.Frontend.ModName := fun s =>
    match parseHeaderForLoader s with
    | some (_, imps) => imps
    | none => []
  let mkUri : String → String := fun rp => "file://" ++ rp
  let mkAmb : Feijoa.Frontend.ModName → String → String → Diagnostic :=
    fun imp p1 p2 => ambiguousModuleDiag imp p1 p2
  let mkLim : Nat → Feijoa.Frontend.ModName → Diagnostic := fun n imp => {
    severity := .error, stage := .imports, code := "IMPORT_LIMIT_EXCEEDED",
    message := s!"limit {n} on {modNameToPath imp}", span := none
  }
  let runLspLoad (res : String → ResolveImportResult String String String)
      (rootKey : String) (src : String) :=
    loadTransitiveImportsFrom (m := Id) modNameToPath 64 res readC parseImps mkUri mkAmb mkLim
      64 (parseImps src) [rootKey] []
  let runBatchLoad (res : String → ResolveImportResult String String String)
      (rootKey : String) (uri src : String) :=
    loadTransitiveImportsFrom (m := Id) modNameToPath 64 res readC parseImps mkUri mkAmb mkLim
      64 (parseImps src) [rootKey] [(rootKey, (uri, src))]
  -- (a) Unimported ambiguous module `Dup` across `["r1", "r2"]` does NOT block `CleanClient`!
  let cleanSrc := "module CleanClient\nimport Used\ntheorem ok : Used.val = zero := <i> zero\n"
  let cleanUri := "file:///ws/CleanClient.fj"
  let st0 := mkInit (initServerState 128)
  let unimportedOk :=
    match runLspLoad resolveTwo "CleanClient" cleanSrc,
          runLspLoad resolveOne "CleanClient" cleanSrc,
          runBatchLoad resolveTwo "CleanClient" cleanUri cleanSrc with
    | .ok loadedTwo, .ok loadedOne, .ok batchTwo =>
        let disk : WorkspaceDiskMap := fun mp => (loadedTwo.find? (·.1 == mp)).map (·.2)
        let (st1, out1) := handleMessage disk st0 (mkDidOpen cleanUri 1 cleanSrc)
        loadedTwo == loadedOne &&
        batchTwo == loadedTwo ++ [("CleanClient", (cleanUri, cleanSrc))] &&
        diagCount out1 == some 0 &&
        (findSnapshot st1 cleanUri).map (·.checkedOk) == some true
    | _, _, _ => false
  -- (b) Direct import of ambiguous `Dup` fails with `AMBIGUOUS_MODULE`, sets `checkedOk == false`,
  --     and editing out `import Dup` in the same session recovers `checkedOk == true`.
  let directSrc := "module DirectClient\nimport Dup\ndef x : Nat := Dup.v\n"
  let directUri := "file:///ws/DirectClient.fj"
  let directAndRecoverOk :=
    match runLspLoad resolveTwo "DirectClient" directSrc,
          runBatchLoad resolveTwo "DirectClient" directUri directSrc with
    | .error dLsp, .error dBatch =>
        let (st1, outErr) := recordPreCheckDiagnostic st0 directUri (some 1) directSrc dLsp
        let fixedSrc := "module DirectClient\ndef x : Nat := zero\n"
        let (st2, outFixed) := handleMessage emptyDiskMap st1 (mkDidChange directUri 2 fixedSrc)
        dLsp.code == "AMBIGUOUS_MODULE" &&
        dBatch.code == "AMBIGUOUS_MODULE" &&
        diagCount outErr == some 1 &&
        (findSnapshot st1 directUri).map (·.checkedOk) == some false &&
        diagCount outFixed == some 0 &&
        (findSnapshot st2 directUri).map (·.checkedOk) == some true
    | _, _ => false
  -- (c) Transitive import `TransClient -> Mid -> Dup` also reports `AMBIGUOUS_MODULE` and sets `checkedOk == false`.
  let transSrc := "module TransClient\nimport Mid\ndef y : Nat := Mid.m\n"
  let transUri := "file:///ws/TransClient.fj"
  let transitiveOk :=
    match runLspLoad resolveTwo "TransClient" transSrc,
          runBatchLoad resolveTwo "TransClient" transUri transSrc with
    | .error dLsp, .error dBatch =>
        let (st1, outErr) := recordPreCheckDiagnostic st0 transUri (some 1) transSrc dLsp
        dLsp.code == "AMBIGUOUS_MODULE" &&
        dBatch.code == "AMBIGUOUS_MODULE" &&
        diagCount outErr == some 1 &&
        (findSnapshot st1 transUri).map (·.checkedOk) == some false
    | _, _ => false
  unimportedOk && directAndRecoverOk && transitiveOk

end Feijoa.LSP.Tests
