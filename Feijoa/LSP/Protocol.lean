import Feijoa.CLI

/-!
# LSP 3.17 & JSON-RPC 2.0 Protocol Types and Framing (`Feijoa.LSP.Protocol`)

Pure, total LSP 3.17 data types, JSON-RPC 2.0 message builders, `Content-Length`
framing helpers, and `file://` URI conversions for `feijoa lsp` (Phase 7b `M7.4`).
-/

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.CLI

/-! ## 1. Standard JSON-RPC 2.0 / LSP 3.17 Error Codes -/

def errParseError : Int := -32700
def errInvalidRequest : Int := -32600
def errMethodNotFound : Int := -32601
def errInvalidParams : Int := -32602
def errInternalError : Int := -32603
def errServerNotInitialized : Int := -32002

/-! ## 2. Core LSP 3.17 Geometry & Structures -/

/-- 0-based LSP text position (`line`, `character`). -/
structure LspPos where
  line : Nat
  character : Nat
  deriving DecidableEq, Repr

/-- 0-based half-open LSP range. -/
structure LspRange where
  startPos : LspPos
  endPos : LspPos
  deriving DecidableEq, Repr

/-- Document location (`uri` + `range`). -/
structure LspLocation where
  uri : String
  range : LspRange
  deriving DecidableEq, Repr

/-- LSP 3.17 diagnostic severity (`1 = Error`, `2 = Warning`, `3 = Information`, `4 = Hint`). -/
inductive LspSeverity where
  | error
  | warning
  | information
  | hint
  deriving DecidableEq, Repr

def LspSeverity.toInt : LspSeverity → Int
  | .error => 1
  | .warning => 2
  | .information => 3
  | .hint => 4

structure LspDiagnostic where
  range : LspRange
  severity : LspSeverity := .error
  code : String
  source : String := "feijoa"
  message : String
  deriving DecidableEq, Repr

structure LspDocSymbol where
  name : String
  detail : String
  kind : Nat   -- 12 = Function (`def`), 14 = Constant (`theorem`/`opaque`/`axiom`)
  range : LspRange
  selectionRange : LspRange
  deriving DecidableEq, Repr

structure LspCompletionItem where
  label : String
  kind : Nat   -- 3 = Function, 14 = Keyword, 21 = Constant
  detail : String := ""
  deriving DecidableEq, Repr

/-- Convert Feijoa's 1-based `Span` to a 0-based `LspPos`. -/
def spanToLspPos (sp : Span) : LspPos :=
  { line := if sp.line > 0 then sp.line - 1 else 0
    character := if sp.col > 0 then sp.col - 1 else 0 }

/-- Build a single-token/single-line `LspRange` from a 1-based `Span` and token length. -/
def spanToLspRange (sp : Span) (len : Nat := 1) : LspRange :=
  let s := spanToLspPos sp
  { startPos := s, endPos := { line := s.line, character := s.character + max 1 len } }

def LspPos.toJson (p : LspPos) : JsonVal :=
  .obj [("line", .int p.line), ("character", .int p.character)]

def LspPos.fromJson? (j : JsonVal) : Option LspPos := do
  let line ← j.getNat? "line"
  let character ← j.getNat? "character"
  some { line, character }

def LspRange.toJson (r : LspRange) : JsonVal :=
  .obj [("start", r.startPos.toJson), ("end", r.endPos.toJson)]

def LspLocation.toJson (loc : LspLocation) : JsonVal :=
  .obj [("uri", .str loc.uri), ("range", loc.range.toJson)]

def LspDiagnostic.toJson (d : LspDiagnostic) : JsonVal :=
  .obj [
    ("range", d.range.toJson),
    ("severity", .int d.severity.toInt),
    ("code", .str d.code),
    ("source", .str d.source),
    ("message", .str d.message)
  ]

def LspDocSymbol.toJson (s : LspDocSymbol) : JsonVal :=
  .obj [
    ("name", .str s.name),
    ("detail", .str s.detail),
    ("kind", .int s.kind),
    ("range", s.range.toJson),
    ("selectionRange", s.selectionRange.toJson)
  ]

def LspCompletionItem.toJson (c : LspCompletionItem) : JsonVal :=
  .obj [
    ("label", .str c.label),
    ("kind", .int c.kind),
    ("detail", .str c.detail)
  ]

/-- Convert a Feijoa `CLI.Diagnostic` into an `LspDiagnostic`. -/
def lspDiagOfCli (d : Diagnostic) : LspDiagnostic :=
  let sp := d.span.getD ⟨1, 1⟩
  let sev :=
    match d.severity with
    | .error => LspSeverity.error
    | .warning => LspSeverity.warning
    | .info => LspSeverity.information
  { range := spanToLspRange sp 4
    severity := sev
    code := d.code
    source := s!"feijoa/{d.stage.render}"
    message := d.message }

/-! ## 3. JSON-RPC 2.0 Message Builders -/

def rpcResult (id : JsonVal) (result : JsonVal) : JsonVal :=
  .obj [("jsonrpc", .str "2.0"), ("id", id), ("result", result)]

def rpcError (id : JsonVal) (code : Int) (message : String) : JsonVal :=
  .obj [
    ("jsonrpc", .str "2.0"),
    ("id", id),
    ("error", .obj [("code", .int code), ("message", .str message)])
  ]

def rpcNotification (method : String) (params : JsonVal) : JsonVal :=
  .obj [("jsonrpc", .str "2.0"), ("method", .str method), ("params", params)]

def publishDiagnosticsNotif (uri : String) (version? : Option Nat) (diags : List LspDiagnostic) : JsonVal :=
  let base : List (String × JsonVal) :=
    [("uri", .str uri), ("diagnostics", .arr (diags.map LspDiagnostic.toJson))]
  let fields :=
    match version? with
    | some v => ("uri", .str uri) :: ("version", .int v) :: [("diagnostics", .arr (diags.map LspDiagnostic.toJson))]
    | none => base
  rpcNotification "textDocument/publishDiagnostics" (.obj fields)

/-! ## 4. `Content-Length` Framing & `file://` URI Helpers -/

/-- Encode a `JsonVal` into an LSP `Content-Length: N\r\n\r\n<body>` byte frame. -/
def encodeLspFrame (msg : JsonVal) : ByteArray :=
  let body := msg.render.toUTF8
  let hdr := s!"Content-Length: {body.size}\r\n\r\n".toUTF8
  hdr ++ body

private def asciiLower (s : String) : String :=
  String.ofList (s.toList.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c)

/-- Parse `Content-Length` from a list of header lines (case-insensitive header name). -/
def parseContentLength (headers : List String) : Except String Nat :=
  let rec go : List String → Option (Except String Nat)
    | [] => none
    | line :: rest =>
        match line.splitOn ":" with
        | k :: vParts =>
            if asciiLower k.trimAscii.toString == "content-length" then
              let valStr := (String.intercalate ":" vParts).trimAscii.toString
              match valStr.toNat? with
              | some n => some (.ok n)
              | none => some (.error s!"invalid Content-Length value '{valStr}'")
            else go rest
        | [] => go rest
  match go headers with
  | some r => r
  | none => .error "missing Content-Length header"

private def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def percentDecodeChars : List Char → List Char
  | '%' :: h1 :: h2 :: rest =>
      match hexDigitVal h1, hexDigitVal h2 with
      | some a, some b => Char.ofNat (a * 16 + b) :: percentDecodeChars rest
      | _, _ => '%' :: percentDecodeChars (h1 :: h2 :: rest)
  | c :: rest => c :: percentDecodeChars rest
  | [] => []

/-- The bytes a percent-encoded string stands for: each `%XX` escape is one byte, and every other
    character stands for its own UTF-8 bytes. A malformed escape is kept as written. -/
private def percentDecodeBytes : List Char → ByteArray → ByteArray
  | '%' :: h1 :: h2 :: rest, acc =>
      match hexDigitVal h1, hexDigitVal h2 with
      | some a, some b => percentDecodeBytes rest (acc.push (UInt8.ofNat (a * 16 + b)))
      | _, _ => percentDecodeBytes (h1 :: h2 :: rest) (acc.append "%".toUTF8)
  | c :: rest, acc => percentDecodeBytes rest (acc.append (String.singleton c).toUTF8)
  | [], acc => acc

/-- Decode a percent-encoded string as UTF-8 (RFC 3986), so `caf%C3%A9` is `café`. Escapes that
    do not form valid UTF-8 fall back to one character per escape, as before (PR #1 final review:
    every escape was decoded as one Latin-1 character, so a non-ASCII path never matched). -/
def percentDecode (s : String) : String :=
  match String.fromUTF8? (percentDecodeBytes s.toList ByteArray.empty) with
  | some t => t
  | none => String.ofList (percentDecodeChars s.toList)

/-- Convert a `file://` URI into a local `System.FilePath`. -/
def uriToFilePath (uri : String) : System.FilePath :=
  let stripped :=
    if uri.startsWith "file://" then
      (uri.drop 7).toString
    else uri
  System.FilePath.mk (percentDecode stripped)

/-- Convert a local `System.FilePath` into a `file://` URI. -/
def filePathToUri (p : System.FilePath) : String :=
  let s := p.toString
  if s.startsWith "file://" then s
  else if s.startsWith "/" then s!"file://{s}"
  else s!"file:///{s}"

end Feijoa.LSP
