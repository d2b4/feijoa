import Feijoa.LSP.IO
import Feijoa.CLI.Json.Sound

/-!
# LSP 3.17 Server, Incremental Prefix Cache & Protocol Negative Tests (`FeijoaTests/LSP.lean`)

Phase 7b (`M7.4`) pure unit and adversarial tests for `Feijoa.LSP`:
1. `Content-Length` framing (incl. multi-byte UTF-8), case-insensitive header parsing & `file://` URIs.
2. LSP 3.17 / JSON-RPC 2.0 lifecycle & negative controls (`-32700`, `-32600`, `-32601`, `-32002`, `exit` codes `0`/`1`).
3. Multi-module `didOpen` / `didChange` / `didClose`, `documentSymbol`, `hover`, `definition`, `completion`.
4. Verified module-prefix & declaration-prefix reuse stats (`reusedDepMods`, `reusedDecls`, `checkedDecls`)
   for tail edits, blank-line span shifts, and first-decl edits.
5. Live cubical `?h` holes and unfinished `by { ... }` tactic blocks (`feijoa/goals` + goal hover).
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
            caps.getBool? "hoverProvider" == some true &&
            caps.getBool? "definitionProvider" == some true &&
            caps.getBool? "documentSymbolProvider" == some true &&
            caps.getBool? "feijoaGoalsProvider" == some true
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

/-! ## 3. Multi-Module Session, Queries & Incremental Prefix Reuse -/

private def libUri : String := "file:///ws/LspLib.fj"
private def clientUri : String := "file:///ws/LspClient.fj"

private def libSrcV1 : String :=
  "module LspLib\n\n" ++
  "def addTwo (n : Nat) : Nat := succ (succ n)\n" ++
  "axiom myAx : Path Nat zero zero\n"

private def clientSrcV1 : String :=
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

-- 3a. Multi-module didOpen, documentSymbol, cross-module hover (incl. assumptions), definition, completion,
--     and verified incremental prefix reuse across tail edits, blank-line shifts, and first-decl edits
#guard
  let st0 := mkInit (initServerState 128)
  let (st1, outLib) := handleMessage emptyDiskMap st0 (mkDidOpen libUri 1 libSrcV1)
  let (st2, outCli) := handleMessage emptyDiskMap st1 (mkDidOpen clientUri 1 clientSrcV1)
  let openClean := diagCount outLib == some 0 && diagCount outCli == some 0
  -- documentSymbol returns all 4 declarations in LspClient
  let (_, outSym) := handleMessage emptyDiskMap st2
    (mkReq 10 "textDocument/documentSymbol" (.obj [("textDocument", .obj [("uri", .str clientUri)])]))
  let symOk := match outSym with
    | [r] => match r.getArr? "result" with | some syms => syms.length == 4 | none => false
    | _ => false
  -- Cross-module hover on `addTwo` (line 3, col 32 in clientSrcV1)
  let (_, outHovAdd) := handleMessage emptyDiskMap st2
    (mkReq 11 "textDocument/hover" (.obj [
      ("textDocument", .obj [("uri", .str clientUri)]),
      ("position", .obj [("line", .int 3), ("character", .int 32)])
    ]))
  let hovAddOk := match outHovAdd with
    | [r] => match r.getField? "result" >>= (·.getField? "contents") >>= (·.getStr? "value") with
             | some md => (md.splitOn "LspLib.addTwo").length > 1 && (md.splitOn "Assumptions: `[]`").length > 1
             | none => false
    | _ => false
  -- Hover on `thm2` (line 5, col 9) reports transitive assumption `[LspLib.myAx]`
  let (_, outHovThm2) := handleMessage emptyDiskMap st2
    (mkReq 12 "textDocument/hover" (.obj [
      ("textDocument", .obj [("uri", .str clientUri)]),
      ("position", .obj [("line", .int 5), ("character", .int 9)])
    ]))
  let hovAssumpOk := match outHovThm2 with
    | [r] => match r.getField? "result" >>= (·.getField? "contents") >>= (·.getStr? "value") with
             | some md => (md.splitOn "LspLib.myAx").length > 1
             | none => false
    | _ => false
  -- Cross-module go-to-definition on `addTwo` jumps straight to `libUri` line 2
  let (_, outDef) := handleMessage emptyDiskMap st2
    (mkReq 13 "textDocument/definition" (.obj [
      ("textDocument", .obj [("uri", .str clientUri)]),
      ("position", .obj [("line", .int 3), ("character", .int 32)])
    ]))
  let defOk := match outDef with
    | [r] => match r.getField? "result" with
             | some loc =>
                 loc.getStr? "uri" == some libUri &&
                 (loc.getField? "range" >>= (·.getField? "start") >>= (·.getNat? "line")) == some 2
             | none => false
    | _ => false
  -- Context-aware completion inside `by { rfl }` (line 6, col 55) includes `rewrite` tactic
  let (_, outComp) := handleMessage emptyDiskMap st2
    (mkReq 14 "textDocument/completion" (.obj [
      ("textDocument", .obj [("uri", .str clientUri)]),
      ("position", .obj [("line", .int 6), ("character", .int 55)])
    ]))
  let compOk := match outComp with
    | [r] => match r.getArr? "result" with
             | some items => items.any (fun it => it.getStr? "label" == some "rewrite") &&
                             items.any (fun it => it.getStr? "label" == some "addTwo")
             | none => false
    | _ => false
  -- Tail edit on `thm3` reuses 1 dep mod and 3 leading decls, checking only 1 decl!
  let (st3, outTail) := handleMessage emptyDiskMap st2 (mkDidChange clientUri 2 clientSrcTailEdit)
  let tailOk :=
    diagCount outTail == some 0 &&
    st3.lastStats == { reusedDepMods := 1, reusedDecls := 3, checkedDecls := 1, totalDecls := 4 }
  -- Blank-line / comment shift reuses ALL 4 decls (`checkedDecls == 0`)!
  let (st4, outShift) := handleMessage emptyDiskMap st3 (mkDidChange clientUri 3 clientSrcShiftLines)
  let shiftOk :=
    diagCount outShift == some 0 &&
    st4.lastStats == { reusedDepMods := 1, reusedDecls := 4, checkedDecls := 0, totalDecls := 4 }
  -- First-decl edit reuses 1 dep mod and 0 decls (re-checks all 4 decls cleanly)!
  let (st5, outFirst) := handleMessage emptyDiskMap st4 (mkDidChange clientUri 4 clientSrcFirstEdit)
  let firstOk :=
    diagCount outFirst == some 0 &&
    st5.lastStats == { reusedDepMods := 1, reusedDecls := 0, checkedDecls := 4, totalDecls := 4 }
  openClean && symOk && hovAddOk && hovAssumpOk && defOk && compOk && tailOk && shiftOk && firstOk

/-! ## 4. Live Cubical Holes (`?h`) & Unfinished Tactic Blocks (`feijoa/goals` + Hover) -/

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
  let (st1, _) := handleMessage emptyDiskMap st0 (mkDidOpen libUri 1 libSrcV1)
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
  -- Hover directly on `?h` (line 4, col 48) shows live cubical goal Markdown
  let (_, outHovGoal) := handleMessage emptyDiskMap st2
    (mkReq 21 "textDocument/hover" (.obj [
      ("textDocument", .obj [("uri", .str clientUri)]),
      ("position", .obj [("line", .int 4), ("character", .int 48)])
    ]))
  let hovGoalOk := match outHovGoal with
    | [r] => match r.getField? "result" >>= (·.getField? "contents") >>= (·.getStr? "value") with
             | some md => (md.splitOn "Goal `?h`").length > 1 && (md.splitOn "dims: i").length > 1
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
  diagInfoOk && goalsOk && hovGoalOk && byOk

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
  let (st1, _) := handleMessage emptyDiskMap st0 (mkDidOpen libUri 1 libSrcV1)
  let (st2, _) := handleMessage emptyDiskMap st1 (mkDidOpen clientUri 1 clientSrcV1)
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
  let (st6, outInvalidated) := handleMessage emptyDiskMap st5 (mkDidChange clientUri 3 clientSrcV1)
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

/-! ## 6. `isLikelyInByBlock` Edge Cases (Implicit `{...}`, Universe `.{u}`, Nested Braces, Comments) -/

#guard
  let s1 := "theorem f {A : U 0} (x : A) : x = x := by { rfl }\n"
  let s2 := "theorem g.{u} (A : U u) (x : A) : x = x := by { rfl }\n"
  let s3 := "theorem h : Nat = Nat := by {\n  refine (fun {A : U 0} => _)\n  rfl\n}\n"
  let s4 := "-- by {\ndef notBy (n : Nat) : Nat := n\n"
  let s5 := "def aby {A : U 0} (x : A) : A := x\n"
  isLikelyInByBlock s1 ⟨0, 44⟩ == true &&
  isLikelyInByBlock s1 ⟨0, 49⟩ == false &&
  isLikelyInByBlock s1 ⟨0, 12⟩ == false &&
  isLikelyInByBlock s2 ⟨0, 48⟩ == true &&
  isLikelyInByBlock s2 ⟨0, 53⟩ == false &&
  isLikelyInByBlock s3 ⟨2, 3⟩ == true &&
  isLikelyInByBlock s3 ⟨3, 1⟩ == false &&
  isLikelyInByBlock s4 ⟨1, 10⟩ == false &&
  isLikelyInByBlock s5 ⟨0, 15⟩ == false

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

/-! ## 8. Lexer-Backed `tokenAtPosition` & Comment Exclusion (Issues #25, #29(5)) -/

#guard tokenAtPosition "-- note: v is here" ⟨0, 9⟩ == none
#guard tokenAtPosition "def w : Nat := v -- note: v" ⟨0, 15⟩ == some "v"
#guard tokenAtPosition "def w : Nat := v -- note: v" ⟨0, 26⟩ == none
#guard tokenAtPosition "V2.Prelude.ua.{u} ?h" ⟨0, 0⟩ == some "V2.Prelude.ua"
#guard tokenAtPosition "V2.Prelude.ua.{u} ?h" ⟨0, 12⟩ == some "V2.Prelude.ua"
#guard tokenAtPosition "V2.Prelude.ua.{u} ?h" ⟨0, 15⟩ == some "u"
#guard tokenAtPosition "V2.Prelude.ua.{u} ?h" ⟨0, 18⟩ == some "?h"
#guard tokenAtPosition "V2.Prelude.ua.{u} ?h" ⟨0, 19⟩ == some "?h"
#guard tokenAtPosition "V2.Prelude.ua.{u} ?h" ⟨0, 20⟩ == none

-- Live LSP server: hover and go-to-definition inside a `--` comment return `null`, while code resolves.
#guard
  let uri := "file:///ws/CommentTest.fj"
  let src :=
    "module CommentTest\n\n" ++
    "def v : Nat := zero\n\n" ++
    "-- note: v is not used below\n" ++
    "def w : Nat := v -- trailing v\n"
  let st0 := mkInit (initServerState 128)
  let (st1, outOpen) := handleMessage emptyDiskMap st0 (mkDidOpen uri 1 src)
  let openOk := diagCount outOpen == some 0
  -- Line 4 (`-- note: v is not used below`), col 9 is `v` inside full-line comment → `null`
  let (_, outHovCmt) := handleMessage emptyDiskMap st1
    (mkReq 30 "textDocument/hover" (.obj [
      ("textDocument", .obj [("uri", .str uri)]),
      ("position", .obj [("line", .int 4), ("character", .int 9)])
    ]))
  let (_, outDefCmt) := handleMessage emptyDiskMap st1
    (mkReq 31 "textDocument/definition" (.obj [
      ("textDocument", .obj [("uri", .str uri)]),
      ("position", .obj [("line", .int 4), ("character", .int 9)])
    ]))
  -- Line 5 (`def w : Nat := v -- trailing v`), col 29 is `v` in trailing comment → `null`
  let (_, outHovTrail) := handleMessage emptyDiskMap st1
    (mkReq 32 "textDocument/hover" (.obj [
      ("textDocument", .obj [("uri", .str uri)]),
      ("position", .obj [("line", .int 5), ("character", .int 29)])
    ]))
  -- Line 5, col 15 is `v` in code → resolves to `CommentTest.v` and jumps to line 2
  let (_, outHovCode) := handleMessage emptyDiskMap st1
    (mkReq 33 "textDocument/hover" (.obj [
      ("textDocument", .obj [("uri", .str uri)]),
      ("position", .obj [("line", .int 5), ("character", .int 15)])
    ]))
  let (_, outDefCode) := handleMessage emptyDiskMap st1
    (mkReq 34 "textDocument/definition" (.obj [
      ("textDocument", .obj [("uri", .str uri)]),
      ("position", .obj [("line", .int 5), ("character", .int 15)])
    ]))
  let isNull (out : List JsonVal) : Bool :=
    match out with
    | [r] => match r.getField? "result" with | some .null => true | _ => false
    | _ => false
  let hovCodeOk := match outHovCode with
    | [r] => match r.getField? "result" >>= (·.getField? "contents") >>= (·.getStr? "value") with
             | some md => (md.splitOn "CommentTest.v").length > 1
             | none => false
    | _ => false
  let defCodeOk := match outDefCode with
    | [r] => match r.getField? "result" with
             | some loc =>
                 loc.getStr? "uri" == some uri &&
                 (loc.getField? "range" >>= (·.getField? "start") >>= (·.getNat? "line")) == some 2
             | none => false
    | _ => false
  openOk && isNull outHovCmt && isNull outDefCmt && isNull outHovTrail && hovCodeOk && defCodeOk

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
    match Feijoa.Frontend.V2.parseV2Chars s.toList with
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
            (d.message.splitOn "in module Broken at 2:1:").length > 1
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
            (d.message.splitOn "in module Broken at 2:1:").length > 1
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

-- 12b. Issue #206: a declaration's selection is its identifier token, or, when no token names it
-- (here an index built from text that does not lex), the whole declaration range, never the
-- keyword plus the name's length (which selected `de` for `def pz`, #161). Checked on the
-- `DeclEntry`, on `declRanges` (which `definition` also uses), and on the `documentSymbol` JSON.
#guard
  let good := "module T206\n\ndef pz : Nat := zero\n"
  match Feijoa.Frontend.V2.parseV2Chars good.toList with
  | .ok m =>
      let lexed := buildDeclIndex "file:///T206.fj" good m none
      let unlexed := buildDeclIndex "file:///T206.fj" (good ++ "2n\n") m none
      match lexed, unlexed with
      | [e], [u] =>
          -- `pz` is at line 3 (1-based), column 5, two characters; the keyword is at column 1.
          let (eFull, eSel) := declRanges e
          let (uFull, uSel) := declRanges u
          e.selSpan.line == 3 && e.selSpan.col == 5 && e.selLen == 2 &&
          eSel.startPos.line == 2 && eSel.startPos.character == 4 &&
          eSel.endPos.line == 2 && eSel.endPos.character == 6 && eSel != eFull &&
          u.selSpan == u.span && u.selLen == 0 && uSel == uFull &&
          (match computeDocumentSymbols [u] with
           | .arr [.obj fs] =>
               (fs.lookup "range").map (·.render) == (fs.lookup "selectionRange").map (·.render) &&
               (fs.lookup "range").isSome
           | _ => false)
      | _, _ => false
  | .error _ => false

-- 12c. A declared instance's span starts at `instance` (ADR-19 stage 3); its selection is still
-- its name, after `def`, as for its plain twin, not the whole-range fallback.
#guard
  let src := "module T403\n\ninstance def iz : Nat := zero\ndef pz : Nat := zero\n"
  match Feijoa.Frontend.V2.parseV2Chars src.toList with
  | .ok m =>
      match buildDeclIndex "file:///T403.fj" src m none with
      | [i, p] =>
          i.name == "iz" && i.span.col == 1 && i.selSpan.line == 3 && i.selSpan.col == 14 &&
          i.selLen == 2 && p.selSpan.line == 4 && p.selSpan.col == 5 && p.selLen == 2
      | _ => false
  | .error _ => false

-- 13. Issue #161: go-to-definition and documentSymbol selectionRange select the exact identifier (not keyword or trailing tokens)
#guard
  let otherUri := "file:///ws/Other161.fj"
  let otherSrc :=
    "module Other161\n" ++                 -- line 0
    "structure P : U 0 where\n" ++         -- line 1: `P` at col 10..11
    "  val : Nat\n" ++                     -- line 2: `val` at col 2..5
    "end\n" ++                             -- line 3
    "structure S : U 0 extends P where\n" ++ -- line 4: `S` at col 10..11, `P` at col 26..27
    "  extra : Nat\n" ++                   -- line 5: `extra` at col 2..7
    "end\n" ++                             -- line 6
    "def pz : P := P_mk zero\n"            -- line 7: `pz` at col 4..6
  let useUri := "file:///ws/Use161.fj"
  let useSrc :=
    "module Use161\n" ++
    "import Other161\n" ++
    "structure Q : U 0 extends Other161.P where\n" ++ -- line 2: `P` at col 35..36
    "  q : Nat\n" ++
    "end\n" ++
    "structure R : U 0 extends baseP : Other161.P where\n" ++ -- line 5: `baseP` at col 26..31
    "  r : Nat\n" ++
    "end\n" ++
    "def useAll (s : S) (q : Q) (r : R) : Nat := Other161.P_val s.toP\n" ++ -- line 8
    "def useMore (q : Q) (r : R) : P := P_mk (Other161.P_val (Q_toP q))\n" ++ -- line 9
    "def useNamed (r : R) : P := r.baseP\n" ++ -- line 10
    "def usePz : P := Other161.pz\n" -- line 11
  let disk : WorkspaceDiskMap := fun mp =>
    if mp == "Other161" then some (otherUri, otherSrc) else none
  let st0 := mkInit (initServerState 128)
  let (st1, _) := handleMessage disk st0 (mkDidOpen useUri 1 useSrc)
  let (st2, _) := handleMessage disk st1 (mkDidOpen otherUri 1 otherSrc)
  let defRangeAt (u : String) (ln ch : Nat) : Option (String × Nat × Nat × Nat) :=
    let (_, out) := handleMessage disk st2
      (mkReq 90 "textDocument/definition" (.obj [
        ("textDocument", .obj [("uri", .str u)]),
        ("position", .obj [("line", .int ln), ("character", .int ch)])
      ]))
    match out with
    | [r] => do
        let loc ← r.getField? "result"
        let tu ← loc.getStr? "uri"
        let rng ← loc.getField? "range"
        let s ← rng.getField? "start"
        let e ← rng.getField? "end"
        let sl ← s.getNat? "line"
        let sc ← s.getNat? "character"
        let ec ← e.getNat? "character"
        some (tu, sl, sc, ec)
    | _ => none
  -- `Other161.pz` on line 11, col 26 -> `pz` at line 7, col 4..6
  let okPz := defRangeAt useUri 11 26 == some (otherUri, 7, 4, 6)
  -- `s.toP` on line 8, col 62 -> `P` in `extends P` at line 4, col 26..27
  let okToP := defRangeAt useUri 8 62 == some (otherUri, 4, 26, 27)
  -- Direct `Other161.P_val` on line 8, col 55 -> `val` at line 2, col 2..5
  let okDirectVal := defRangeAt useUri 8 55 == some (otherUri, 2, 2, 5)
  -- `P_mk` on line 9, col 36 -> `P` in `structure P` at line 1, col 10..11
  let okMk := defRangeAt useUri 9 36 == some (otherUri, 1, 10, 11)
  -- `Q_toP` from `extends Other161.P` on line 9, col 58 -> `P` at line 2, col 35..36
  let okQualParent := defRangeAt useUri 9 58 == some (useUri, 2, 35, 36)
  -- `r.baseP` from `extends baseP : Other161.P` on line 10, col 31 -> `baseP` at line 5, col 26..31
  let okNamedParent := defRangeAt useUri 10 31 == some (useUri, 5, 26, 31)
  -- `documentSymbol` on `otherUri`: every symbol has `range.start <= selectionRange.start < selectionRange.end <= range.end`
  let (_, outSyms) := handleMessage disk st2
    (mkReq 91 "textDocument/documentSymbol" (.obj [("textDocument", .obj [("uri", .str otherUri)])]))
  let posLe (l1 c1 l2 c2 : Nat) : Bool := l1 < l2 || (l1 == l2 && c1 ≤ c2)
  let okSyms :=
    match outSyms with
    | [r] =>
        match r.getArr? "result" with
        | some syms =>
            !syms.isEmpty && syms.all fun sym =>
              match (do
                let rng ← sym.getField? "range"
                let sel ← sym.getField? "selectionRange"
                let rs ← rng.getField? "start"; let re ← rng.getField? "end"
                let ss ← sel.getField? "start"; let se ← sel.getField? "end"
                let rsl ← rs.getNat? "line"; let rsc ← rs.getNat? "character"
                let rel ← re.getNat? "line"; let rec_ ← re.getNat? "character"
                let ssl ← ss.getNat? "line"; let ssc ← ss.getNat? "character"
                let sel_ ← se.getNat? "line"; let sec ← se.getNat? "character"
                some (posLe rsl rsc ssl ssc && ssc < sec && ssl == sel_ && posLe sel_ sec rel rec_)) with
              | some b => b
              | none => false
        | none => false
    | _ => false
  okPz && okToP && okDirectVal && okMk && okQualParent && okNamedParent && okSyms

-- 14. Issues #130 & #143: `headerImportSpecs?` preserves import filters/aliases across body lex errors,
--     and error paths update `impMods` alongside `impSpecs` (including fresh open & pre-check paths)
#guard
  let other2Uri := "file:///ws/Other2_130.fj"
  let other2Src := "module Other2\ndef visible : Nat := zero\ndef hidden : Nat := zero\n"
  let recUri := "file:///ws/RecMod_130.fj"
  let recSrc := "module RecMod\ndef two : Nat := succ (succ zero)\n"
  let extraUri := "file:///ws/Extra_130.fj"
  let extraSrc := "module Extra\ndef e : Nat := zero\n"
  let disk : WorkspaceDiskMap := fun mp =>
    if mp == "Other2" then some (other2Uri, other2Src)
    else if mp == "RecMod" then some (recUri, recSrc)
    else if mp == "Extra" then some (extraUri, extraSrc)
    else none
  let st0 := mkInit (initServerState 128)
  let (st1, _) := handleMessage disk st0 (mkDidOpen other2Uri 1 other2Src)
  let (st2, _) := handleMessage disk st1 (mkDidOpen recUri 1 recSrc)
  let (st3, _) := handleMessage disk st2 (mkDidOpen extraUri 1 extraSrc)
  -- Fresh open (`prevSnap? = none`) with a lex error `2n` on line 6: `hidden` filtered out, `R.two` and `e` resolve!
  let freshUri := "file:///ws/FreshLex130.fj"
  let freshSrc :=
    "module FreshLex130\n" ++
    "import Other2 (visible)\n" ++
    "import RecMod as R\n" ++
    "import Extra\n" ++
    "def a : Nat := hidden\n" ++
    "def b : Nat := R.two\n" ++
    "def d : Nat := e\n" ++
    "def c : Nat := 2n\n"
  let (st4, _) := handleMessage disk st3 (mkDidOpen freshUri 1 freshSrc)
  let hovStr? (st : ServerState) (u : String) (ln ch : Nat) : Option String :=
    let (_, out) := handleMessage disk st
      (mkReq 95 "textDocument/hover" (.obj [
        ("textDocument", .obj [("uri", .str u)]),
        ("position", .obj [("line", .int ln), ("character", .int ch)])
      ]))
    match out with
    | [r] => r.getField? "result" >>= (·.getField? "contents") >>= (·.getStr? "value")
    | _ => none
  let okFreshHidden := (hovStr? st4 freshUri 4 16).isNone
  let okFreshAlias := (((hovStr? st4 freshUri 5 18).getD "").splitOn "RecMod.two").length > 1
  let okFreshExtra := (((hovStr? st4 freshUri 6 15).getD "").splitOn "Extra.e").length > 1
  -- Pre-check diagnostic on an unparsed/lex-broken buffer updates both `impMods` and `impSpecs`
  let preUri := "file:///ws/PreLex130.fj"
  let (st5, _) := recordPreCheckDiagnostic st4 preUri (some 1) freshSrc
    { severity := .error, stage := .imports, code := "IMPORT_LIMIT_EXCEEDED", message := "limit" }
  let okPreHidden := (hovStr? st5 preUri 4 16).isNone
  let okPreAlias := (((hovStr? st5 preUri 5 18).getD "").splitOn "RecMod.two").length > 1
  let okPreExtra := (((hovStr? st5 preUri 6 15).getD "").splitOn "Extra.e").length > 1
  -- Broken import header `import Other2.$` returns `none` (does not pretend header parsed)
  let badHdrToks := lexV2ValidPrefix ("module M\nimport Other2.$\ndef x : Nat := zero\n").toList
  let okBadHdrIncomp := !badHdrToks.2
  okFreshHidden && okFreshAlias && okFreshExtra && okPreHidden && okPreAlias && okPreExtra && okBadHdrIncomp

-- 15. Issue #160: `(e).field` is never read as a same-named declaration when the document fails to lex
#guard
  let otherUri := "file:///ws/Other160.fj"
  let otherSrc := "module Other160\nstructure P : U 0 where\n  val : Nat\nend\n"
  let testUri := "file:///ws/Test160.fj"
  let testGood :=
    "module Test160\n" ++
    "import Other160\n" ++
    "def val : Nat := zero\n" ++
    "def mkP (n : Nat) : P := P_mk n\n" ++
    "def d (n : Nat) : Nat := (mkP n).val\n"
  let disk : WorkspaceDiskMap := fun mp =>
    if mp == "Other160" then some (otherUri, otherSrc) else none
  let st0 := mkInit (initServerState 128)
  let (st1, _) := handleMessage disk st0 (mkDidOpen testUri 1 testGood)
  let hovAt (st : ServerState) (ln ch : Nat) : Option String :=
    let (_, out) := handleMessage disk st
      (mkReq 97 "textDocument/hover" (.obj [
        ("textDocument", .obj [("uri", .str testUri)]),
        ("position", .obj [("line", .int ln), ("character", .int ch)])
      ]))
    match out with
    | [r] => r.getField? "result" >>= (·.getField? "contents") >>= (·.getStr? "value")
    | _ => none
  let okChecked := (((hovAt st1 4 34).getD "").splitOn "Other160.P_val").length > 1
  -- Lex error added on a later line (`2n`): must give `none`, never `Test160.val`
  let (st2, _) := handleMessage disk st1 (mkDidChange testUri 2 (testGood ++ "def bad : Nat := 2n\n"))
  let okLexAfter := (hovAt st2 4 34).isNone
  -- Lex error added on an earlier line (`2n` before `d`): must also give `none`, never `Test160.val`
  let testLexBefore :=
    "module Test160\n" ++
    "import Other160\n" ++
    "def val : Nat := zero\n" ++
    "def early : Nat := 2n\n" ++
    "def mkP (n : Nat) : P := P_mk n\n" ++
    "def d (n : Nat) : Nat := (mkP n).val\n"
  let (st3, _) := handleMessage disk st2 (mkDidChange testUri 3 testLexBefore)
  let okLexBefore := (hovAt st3 5 34).isNone
  okChecked && okLexAfter && okLexBefore

-- 16. Issues #142 & #158: qualified self-module & unimported visibility, per-document root-isolated
--     `depDecls` (including byte-identical `modPrefixCache` URI rebinding & parse-broken fallback),
--     ambiguous unqualified import refusal, duplicate same-module import deduplication, and alias conflicts
#guard
  -- Part A (#142 Bug 1 & Bug 2): `SelfMod.newDef` when `!checkedOk` + unimported `Secret.secretVal`
  let selfUri := "file:///ws/SelfMod142.fj"
  let selfV1 := "module SelfMod\ndef oldDef : Nat := zero\n"
  let selfV2 :=
    "module SelfMod\n" ++
    "def oldDef : Nat := zero\n" ++
    "def newDef : Nat := zero\n" ++
    "def useUnqual : Nat := newDef\n" ++
    "def useQual : Nat := SelfMod.newDef\n" ++
    "def wip : Nat := ?h\n"
  let selfV3 := selfV2 ++ "def badSelf : Nat := SelfMod.missing\n"
  let secretUri := "file:///ws/Secret142.fj"
  let secretSrc := "module Secret\ndef secretVal : Nat := zero\n"
  let client142Uri := "file:///ws/Client142.fj"
  let client142Src := "module Client142\ndef bad : Nat := Secret.secretVal\n"
  let stA0 := mkInit (initServerState 128)
  let (stA1, _) := handleMessage emptyDiskMap stA0 (mkDidOpen selfUri 1 selfV1)
  let (stA2, _) := handleMessage emptyDiskMap stA1 (mkDidChange selfUri 2 selfV2)
  let (stA3, _) := handleMessage emptyDiskMap stA2 (mkDidOpen secretUri 1 secretSrc)
  let (stA4, _) := handleMessage emptyDiskMap stA3 (mkDidOpen client142Uri 1 client142Src)
  let hovVal? (d : WorkspaceDiskMap) (st : ServerState) (u : String) (ln ch : Nat) : Option String :=
    let (_, out) := handleMessage d st
      (mkReq 101 "textDocument/hover" (.obj [
        ("textDocument", .obj [("uri", .str u)]),
        ("position", .obj [("line", .int ln), ("character", .int ch)])
      ]))
    match out with
    | [r] => r.getField? "result" >>= (·.getField? "contents") >>= (·.getStr? "value")
    | _ => none
  let defUri? (d : WorkspaceDiskMap) (st : ServerState) (u : String) (ln ch : Nat) : Option (String × Nat) :=
    let (_, out) := handleMessage d st
      (mkReq 102 "textDocument/definition" (.obj [
        ("textDocument", .obj [("uri", .str u)]),
        ("position", .obj [("line", .int ln), ("character", .int ch)])
      ]))
    match out with
    | [r] => do
        let loc ← r.getField? "result"
        let tu ← loc.getStr? "uri"
        let ln0 ← loc.getField? "range" >>= (·.getField? "start") >>= (·.getNat? "line")
        some (tu, ln0)
    | _ => none
  let compLabels (d : WorkspaceDiskMap) (st : ServerState) (u : String) (ln ch : Nat) : List String :=
    let (_, out) := handleMessage d st
      (mkReq 103 "textDocument/completion" (.obj [
        ("textDocument", .obj [("uri", .str u)]),
        ("position", .obj [("line", .int ln), ("character", .int ch)])
      ]))
    match out with
    | [r] => ((r.getArr? "result").getD []).filterMap (·.getStr? "label")
    | _ => []
  let okSelfUnqual := (((hovVal? emptyDiskMap stA4 selfUri 3 25).getD "").splitOn "SelfMod.newDef").length > 1
  let okSelfQualHov := (((hovVal? emptyDiskMap stA4 selfUri 4 31).getD "").splitOn "SelfMod.newDef").length > 1
  let okSelfQualDef := defUri? emptyDiskMap stA4 selfUri 4 31 == some (selfUri, 2)
  let okSelfGoalHov := (((hovVal? emptyDiskMap stA4 selfUri 5 18).getD "").splitOn "Goal `?h`").length > 1
  let (stA5, _) := handleMessage emptyDiskMap stA4 (mkDidChange selfUri 3 selfV3)
  let okSelfMissing := (hovVal? emptyDiskMap stA5 selfUri 6 31).isNone && (defUri? emptyDiskMap stA5 selfUri 6 31).isNone
  let okUnimportedSecret :=
    (hovVal? emptyDiskMap stA5 client142Uri 1 26).isNone &&
    (defUri? emptyDiskMap stA5 client142Uri 1 26).isNone
  -- Part B (#158 Part 1): `useDiskResolution = true` isolates `snap.depDecls` across stray open files
  -- and rebinds `dUri` across worktrees even when `modPrefixCache` hits on byte-identical `Q/Dep.fj`
  let rootDepUri := "file:///root/Q/Dep.fj"
  let wt2DepUri := "file:///wt2/Q/Dep.fj"
  let depNatSrc := "module Q.Dep\ndef val : Nat := zero\n"
  let strayDepUri := "file:///stray/Q/Dep.fj"
  let strayDepSrc := "module Q.Dep\ndef val : Bool := true\ndef strayOnly : Nat := zero\n"
  let diskRoot : WorkspaceDiskMap := fun mp =>
    if mp == "Q.Dep" then some (rootDepUri, depNatSrc) else none
  let diskWt2 : WorkspaceDiskMap := fun mp =>
    if mp == "Q.Dep" then some (wt2DepUri, depNatSrc) else none
  let stB0 := { mkInit (initServerState 128) with useDiskResolution := true }
  let (stB1, _) := handleMessage emptyDiskMap stB0 (mkDidOpen strayDepUri 1 strayDepSrc)
  let clientRootUri := "file:///proj/Client.fj"
  let clientRootSrc := "module Client\nimport Q.Dep\ndef use : Nat := val\ndef useQ : Nat := Q.Dep.val\n"
  let (stB2, _) := handleMessage diskRoot stB1 (mkDidOpen clientRootUri 1 clientRootSrc)
  let okIsoHov := (((hovVal? emptyDiskMap stB2 clientRootUri 2 18).getD "").splitOn "Nat").length > 1
  let okIsoDef := defUri? emptyDiskMap stB2 clientRootUri 2 18 == some (rootDepUri, 1)
  let okIsoQualDef := defUri? emptyDiskMap stB2 clientRootUri 3 25 == some (rootDepUri, 1)
  let labelsRoot := compLabels emptyDiskMap stB2 clientRootUri 2 18
  let okIsoComp := labelsRoot.contains "val" && !labelsRoot.contains "strayOnly"
  -- Second worktree with byte-identical `Q/Dep.fj` hits `modPrefixCache` (`reusedDepMods == 1`) yet rebinds `dUri` to `wt2DepUri`!
  let clientWt2Uri := "file:///wt2/Client.fj"
  let (stB3, _) := handleMessage diskWt2 stB2 (mkDidOpen clientWt2Uri 1 clientRootSrc)
  let okWt2Reused := stB3.lastStats.reusedDepMods == 1
  let okWt2Def := defUri? emptyDiskMap stB3 clientWt2Uri 2 18 == some (wt2DepUri, 1)
  -- Parse/lex-broken edit of `clientRootUri` still resolves `val` to `rootDepUri` (never `strayDepUri`)
  let (stB4, _) := handleMessage diskRoot stB3 (mkDidChange clientRootUri 2 (clientRootSrc ++ "def brk : Nat := 2n\n"))
  let okIsoBroken :=
    defUri? emptyDiskMap stB4 clientRootUri 2 18 == some (rootDepUri, 1) &&
    !(compLabels emptyDiskMap stB4 clientRootUri 2 18).contains "strayOnly"
  -- Part C (#158 Part 2 & alias conflict): ambiguous unqualified `dup` returns `none`, while duplicate
  -- import of the same module still resolves once, and conflicting alias `X` returns `none`
  let m1Uri := "file:///root/M1.fj"
  let m1Src := "module M1\ndef dup : Nat := zero\n"
  let m2Uri := "file:///root/M2.fj"
  let m2Src := "module M2\ndef dup : Bool := true\n"
  let diskAmb : WorkspaceDiskMap := fun mp =>
    if mp == "M1" then some (m1Uri, m1Src)
    else if mp == "M2" then some (m2Uri, m2Src)
    else none
  let ambUri := "file:///proj/Amb.fj"
  let ambSrc := "module Amb\nimport M1\nimport M2\ndef bad : Nat := dup\ndef q1 : Nat := M1.dup\ndef q2 : Bool := M2.dup\n"
  let (stC1, _) := handleMessage diskAmb stB4 (mkDidOpen ambUri 1 ambSrc)
  let okAmbUnqual :=
    (hovVal? emptyDiskMap stC1 ambUri 3 18).isNone &&
    (defUri? emptyDiskMap stC1 ambUri 3 18).isNone
  let okAmbQual1 := defUri? emptyDiskMap stC1 ambUri 4 20 == some (m1Uri, 1)
  let okAmbQual2 := defUri? emptyDiskMap stC1 ambUri 5 21 == some (m2Uri, 1)
  let dupImpUri := "file:///proj/DupImp.fj"
  let dupImpSrc := "module DupImp\nimport M1\nimport M1 as A\ndef ok : Nat := dup\ndef okA : Nat := A.dup\n"
  let (stC2, _) := handleMessage diskAmb stC1 (mkDidOpen dupImpUri 1 dupImpSrc)
  let okSameModUnqual := defUri? emptyDiskMap stC2 dupImpUri 3 17 == some (m1Uri, 1)
  let okSameModAlias := defUri? emptyDiskMap stC2 dupImpUri 4 19 == some (m1Uri, 1)
  let okSameModCompOnce := (compLabels emptyDiskMap stC2 dupImpUri 3 17).count "dup" == 1
  let confAliasUri := "file:///proj/ConfAlias.fj"
  let confAliasSrc := "module ConfAlias\nimport M1 as X\nimport M2 as X\ndef bad : Nat := X.dup\n"
  let (stC3, _) := handleMessage diskAmb stC2 (mkDidOpen confAliasUri 1 confAliasSrc)
  let okConfAlias :=
    (hovVal? emptyDiskMap stC3 confAliasUri 3 20).isNone &&
    (defUri? emptyDiskMap stC3 confAliasUri 3 20).isNone
  okSelfUnqual && okSelfQualHov && okSelfQualDef && okSelfMissing && okSelfGoalHov &&
    okUnimportedSecret && okIsoHov && okIsoDef && okIsoQualDef && okIsoComp &&
    okWt2Reused && okWt2Def && okIsoBroken &&
    okAmbUnqual && okAmbQual1 && okAmbQual2 &&
    okSameModUnqual && okSameModAlias && okSameModCompOnce && okConfAlias

/-! ## 17. JSON Codec, `ValidNumRaw`, `.fjc` Artifact & `trustedModulePaths` Boundary Tests (Issue #139) -/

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
  -- `CacheArtifact.parse?` inverts `CacheArtifact.render` including control-char escapes, imports, and decls
  let validHex64 := String.ofList (List.replicate 64 'a')
  let sampleArt : CacheArtifact := {
    schemaVersion := cacheSchemaVersion
    mode := "v2"
    moduleName := "Foundations.Sample"
    fuel := 1024
    checkerId := validHex64
    sourceHash := validHex64
    importKeys := [("Foundations.Dep", validHex64)]
    key := validHex64
    v1Source := "(module Foundations.Sample)\n" ++ ctrlStr
    declarations := [{
      name := "sampleThm"
      kind := "theorem"
      levelParams := ["u", "v"]
      declId := 7
      line := 12
      col := 1
      assumptions := []
    }]
    payloadHash := ""
  }
  let signedArt := { sampleArt with payloadHash := sampleArt.computePayloadHash }
  let sampleKey : ComputedModKey := {
    mod := ["Foundations".toList, "Sample".toList]
    modPath := "Foundations.Sample"
    sourceHash := validHex64
    importKeys := [("Foundations.Dep", validHex64)]
    key := validHex64
  }
  let okArtRt :=
    CacheArtifact.parse? signedArt.render == some signedArt &&
    artifactMismatch "v2" 1024 validHex64 sampleKey signedArt == none &&
    (artifactMismatch "v2" 1024 validHex64 sampleKey { signedArt with payloadHash := "tampered" }).isSome
  -- `trustedModulePaths` rejects unidentified checkers and hit modules with untrusted direct imports
  let kBase : ComputedModKey := {
    mod := ["Base".toList], modPath := "Base", sourceHash := validHex64, importKeys := [], key := validHex64
  }
  let kGood : ComputedModKey := {
    mod := ["Good".toList], modPath := "Good", sourceHash := validHex64,
    importKeys := [("Base", validHex64)], key := validHex64
  }
  let kBlocked : ComputedModKey := {
    mod := ["Blocked".toList], modPath := "Blocked", sourceHash := validHex64,
    importKeys := [("Base", validHex64), ("MissDep", validHex64)], key := validHex64
  }
  let kDownstream : ComputedModKey := {
    mod := ["Downstream".toList], modPath := "Downstream", sourceHash := validHex64,
    importKeys := [("Blocked", validHex64)], key := validHex64
  }
  let res : CacheResolution := {
    keys := [kBase, kGood, kBlocked, kDownstream]
    hints := []
    hitMods := ["Base", "Good", "Blocked", "Downstream"]
    missMods := ["MissDep"]
    tamperedMods := []
  }
  let okTrust :=
    trustedModulePaths "unidentified-checker" res == [] &&
    trustedModulePaths validHex64 res == ["Base", "Good"]
  okNumWf && okJsonRt && okArtRt && okTrust

/-! ## 13. Span-Insensitive `V2ImportSpecs.beqNoSpan` & `V2Decl.beqNoSpan` Prefix Reuse (Issue #137) -/

private def clientShiftAboveImport : String :=
  "module LspClient\n\n" ++
  "-- extra comment above import shifting V2ImportSpec.span!\n\n" ++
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
  let (st1, _) := handleMessage emptyDiskMap st0 (mkDidOpen libUri 1 libSrcV1)
  let (st2, outOpen) := handleMessage emptyDiskMap st1 (mkDidOpen clientUri 1 clientSrcV1)
  -- Positive: shifting lines above `import LspLib` (changing `V2ImportSpec.span`) AND inside `by { ... }`
  -- still reuses ALL 4 declarations (`checkedDecls == 0`) via `V2ImportSpecs.beqNoSpan` + `V2Decl.beqNoSpan`!
  let (st3, outShiftImp) := handleMessage emptyDiskMap st2 (mkDidChange clientUri 2 clientShiftAboveImport)
  let shiftImpOk :=
    diagCount outOpen == some 0 &&
    diagCount outShiftImp == some 0 &&
    st3.lastStats == { reusedDepMods := 1, reusedDecls := 4, checkedDecls := 0, totalDecls := 4 }
  -- Negative control 1: changing `import LspLib` to `import LspLib hiding (myAx)` invalidates
  -- `declPrefixCache` completely (`reusedDecls == 0`, re-checks all 4 declarations)!
  let (st4, outFilter) := handleMessage emptyDiskMap st3 (mkDidChange clientUri 3 clientChangedImportFilter)
  let filterInvalidatedOk :=
    diagCount outFilter == some 0 &&
    st4.lastStats == { reusedDepMods := 1, reusedDecls := 0, checkedDecls := 4, totalDecls := 4 }
  -- Negative control 2: restoring `clientSrcV1` then changing the tactic inside `by { ... }` on `thm3`
  -- reuses the 3 leading declarations and re-checks `thm3` (`reusedDecls == 3`, `checkedDecls == 1`)!
  let (st5, _) := handleMessage emptyDiskMap st4 (mkDidChange clientUri 4 clientSrcV1)
  let (st6, outTac) := handleMessage emptyDiskMap st5 (mkDidChange clientUri 5 clientChangedTactic)
  let tacInvalidatedOk :=
    diagCount outTac == some 0 &&
    st6.lastStats == { reusedDepMods := 1, reusedDecls := 3, checkedDecls := 1, totalDecls := 4 }
  shiftImpOk && filterInvalidatedOk && tacInvalidatedOk

/-! ## 14. Exact `depSources` Cache Keying, `fuel + 512` Validator Parity & `recordPreCheckDiagnostic` (Issue #138) -/

#guard
  -- 1. Validator `fuel + 512` parity: at tiny kernel `fuel := 8`, a nested expression of depth > 8
  --    checks in batch `checkV2CharModules` (which validates at `fuel + 512`) AND now also checks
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
    st3.lastStats == { reusedDepMods := 1, reusedDecls := 2, checkedDecls := 0, totalDecls := 2 }
  let deepDepSrc2 := deepDepSrc ++ "def extra : Nat := zero\n"
  let (st4, _) := handleMessage emptyDiskMap st3 (mkDidChange "file:///ws/DeepDep.fj" 2 deepDepSrc2)
  let (st5, outAfterDepEdit) := handleMessage emptyDiskMap st4 (mkDidChange "file:///ws/DeepClient.fj" 3 deepClientSrc)
  let depEditInvalidatesOk :=
    diagCount outAfterDepEdit == some 0 &&
    st5.lastStats == { reusedDepMods := 0, reusedDecls := 0, checkedDecls := 2, totalDecls := 2 }
  -- 3. `recordPreCheckDiagnostic` sets `checkedOk = false` on the active snapshot while preserving `lastGood`!
  let fakeDiag : Diagnostic := {
    severity := .error, stage := .imports, code := "MISSING_MODULE", message := "missing Mod",
    span := some ⟨2, 1⟩
  }
  let (st6, _) := recordPreCheckDiagnostic st5 "file:///ws/DeepClient.fj" (some 4)
    "module DeepClient\nimport Missing\n" fakeDiag emptyDiskMap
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
    match parseHeaderForLoader false s with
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
        let (st1, outErr) := recordPreCheckDiagnostic st0 directUri (some 1) directSrc dLsp emptyDiskMap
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
        let (st1, outErr) := recordPreCheckDiagnostic st0 transUri (some 1) transSrc dLsp emptyDiskMap
        dLsp.code == "AMBIGUOUS_MODULE" &&
        dBatch.code == "AMBIGUOUS_MODULE" &&
        diagCount outErr == some 1 &&
        (findSnapshot st1 transUri).map (·.checkedOk) == some false
    | _, _ => false
  unimportedOk && directAndRecoverOk && transitiveOk

end Feijoa.LSP.Tests
