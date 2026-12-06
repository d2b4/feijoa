import Feijoa.CLI.Defs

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

/-! ### Decimal digits as ASCII bytes (issue #207)

The frame writer and the header parser share these, so their round trip is a theorem about
Feijoa's own functions (`scanHeader_encodeLspFrame` below). -/

/-- The ASCII digit byte of `d % 10`. -/
def digitByte (d : Nat) : UInt8 := (48 + d % 10).toUInt8

/-- The decimal digits of `n`, most significant first; `fuel` exceeds `n` at every call. -/
def natDigitsAux : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n => if n < 10 then [digitByte n] else natDigitsAux fuel (n / 10) ++ [digitByte n]

/-- The decimal digits of `n` as ASCII bytes, as `toString n` writes them. -/
def natDecimalBytes (n : Nat) : List UInt8 := natDigitsAux (n + 1) n

/-- Accumulate ASCII decimal digits onto `a`; `none` at the first byte that is not a digit. -/
def digitsAcc (a : Nat) : List UInt8 → Option Nat
  | [] => some a
  | b :: bs => if 48 ≤ b && b ≤ 57 then digitsAcc (a * 10 + (b.toNat - 48)) bs else none

/-- The value of a non-empty run of ASCII decimal digits. -/
def decimalValue : List UInt8 → Option Nat
  | [] => none
  | bs => digitsAcc 0 bs

/-! ### Frames and headers -/

/-- `Content-Length: ` as ASCII bytes. -/
def contentLengthPrefix : List UInt8 :=
  [67, 111, 110, 116, 101, 110, 116, 45, 76, 101, 110, 103, 116, 104, 58, 32]

/-- The header section of a frame whose body has `n` bytes: `Content-Length: n\r\n\r\n`. -/
def frameHeaderBytes (n : Nat) : List UInt8 :=
  contentLengthPrefix ++ natDecimalBytes n ++ [13, 10, 13, 10]

/-- The LSP frame of a body: `Content-Length: N\r\n\r\n` followed by the body. -/
def lspFrameOf (body : ByteArray) : ByteArray :=
  (frameHeaderBytes body.size).toByteArray ++ body

/-- Encode a `JsonVal` into an LSP `Content-Length: N\r\n\r\n<body>` byte frame. -/
def encodeLspFrame (msg : JsonVal) : ByteArray :=
  lspFrameOf msg.render.toUTF8

/-- The most header bytes the reader accepts before the blank line that ends the headers. -/
def maxHeaderBytes : Nat := 16384

/-- The pure LSP header scanner's state: complete lines (newest first), the current line (newest
    byte first), and the bytes consumed so far. -/
structure HeaderScan where
  lines : List (List UInt8)
  cur : List UInt8
  total : Nat

def HeaderScan.init : HeaderScan := ⟨[], [], 0⟩

/-- `true` once the scanner has consumed `maxHeaderBytes` bytes; the reader then stops. -/
def HeaderScan.overLimit (s : HeaderScan) : Bool := maxHeaderBytes ≤ s.total

/-- Why a header section is rejected. -/
inductive HeaderError where
  | tooLong
  | badUtf8
  deriving DecidableEq, Repr

def HeaderError.message : HeaderError → String
  | .tooLong => "LSP header section exceeded 16 KiB limit"
  | .badUtf8 => "invalid UTF-8 in LSP header line"

/-- The production line check: valid UTF-8, with ASCII lines checked without decoding. The
    scanner takes the check as a parameter, so its theorems hold for any check that accepts ASCII
    lines (`headerLineValid_ascii`) and stay free of `String`'s axioms. -/
def headerLineValid (line : List UInt8) : Bool :=
  line.all (fun b => decide (b < 128)) || (String.fromUTF8? line.toByteArray).isSome

theorem headerLineValid_ascii (l : List UInt8) (h : ∀ b ∈ l, b < 128) : headerLineValid l = true := by
  simp [headerLineValid, List.all_eq_true.mpr (fun b hb => decide_eq_true (h b hb))]

/-- What one byte does to the scanner. -/
inductive HeaderStep where
  | more (s : HeaderScan)
  | done (lines : List (List UInt8))
  | malformed (e : HeaderError)

/-- The current line in order, without one trailing `\r`. -/
def HeaderScan.line (s : HeaderScan) : List UInt8 :=
  (match s.cur with | 13 :: rest => rest | cur => cur).reverse

/-- Consume one header byte: a newline ends the current line, dropping one trailing `\r`; an
    empty line ends the headers, unless no header came before it (stray blank lines are
    skipped); `valid` checks each complete line. -/
def HeaderScan.feed (valid : List UInt8 → Bool) (s : HeaderScan) (b : UInt8) : HeaderStep :=
  if b = 10 then
    if s.line.isEmpty then
      if s.lines.isEmpty then .more ⟨[], [], s.total + 1⟩ else .done s.lines.reverse
    else if valid s.line then .more ⟨s.line :: s.lines, [], s.total + 1⟩
    else .malformed .badUtf8
  else .more ⟨s.lines, b :: s.cur, s.total + 1⟩

/-- How a header scan over the available bytes ends. -/
inductive HeaderScanResult where
  /-- The bytes ran out before the headers ended (end of input, for the reader). -/
  | needMore (s : HeaderScan)
  | done (lines : List (List UInt8))
  | malformed (e : HeaderError)

/-- Scan header bytes exactly as `readHeaderLines` reads them: check the limit, then consume one
    byte. -/
def scanHeader (valid : List UInt8 → Bool) (s : HeaderScan) : List UInt8 → HeaderScanResult
  | [] => if s.overLimit then .malformed .tooLong else .needMore s
  | b :: bs =>
      if s.overLimit then .malformed .tooLong
      else
        match s.feed valid b with
        | .more s' => scanHeader valid s' bs
        | .done ls => .done ls
        | .malformed e => .malformed e

/-- The header reader over any monad with a byte source: `next` yields the next byte, or `none` at
    the end of input. Each step checks the limit, then reads and feeds one byte, as `scanHeader`
    does over a list. `feijoa lsp` runs it in `IO` over standard input (`readHeaderLines` in
    `Feijoa/LSP/IO.lean`). `fuel` bounds the loop; from `HeaderScan.init`, `maxHeaderBytes` steps
    already reach the limit (the server passes one more), so the result is `scanHeader`'s and the
    bytes left unread are `scanHeaderRest`'s (`readHeaderFrom_scanHeader`). -/
def readHeaderFrom {m : Type → Type} [Monad m] (next : m (Option UInt8))
    (valid : List UInt8 → Bool) : Nat → HeaderScan → m HeaderScanResult
  | 0, s => pure (if s.overLimit then .malformed .tooLong else .needMore s)
  | fuel + 1, s =>
      if s.overLimit then pure (.malformed .tooLong)
      else
        next >>= fun b? =>
          match b? with
          | none => pure (.needMore s)
          | some b =>
              match s.feed valid b with
              | .more s' => readHeaderFrom next valid fuel s'
              | .done ls => pure (.done ls)
              | .malformed e => pure (.malformed e)

/-- The bytes a header scan leaves unread: none once the limit is reached (the limit is checked
    before each read), and everything after the byte that ends the headers or makes them
    malformed. -/
def scanHeaderRest (valid : List UInt8 → Bool) (s : HeaderScan) : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
      if s.overLimit then b :: bs
      else
        match s.feed valid b with
        | .more s' => scanHeaderRest valid s' bs
        | .done _ => bs
        | .malformed _ => bs

/-- A byte source over a list, for stating what `readHeaderFrom` computes. -/
def popByte : StateM (List UInt8) (Option UInt8) := fun
  | [] => (none, [])
  | b :: bs => (some b, bs)

/-- An ASCII whitespace byte, exactly as `String.trimAscii` trims (`Char.isWhitespace`). -/
def isAsciiSpaceByte (b : UInt8) : Bool :=
  decide (b = 32) || decide (b = 9) || decide (b = 10) || decide (b = 13)

def trimAsciiBytes (bs : List UInt8) : List UInt8 :=
  ((bs.dropWhile isAsciiSpaceByte).reverse.dropWhile isAsciiSpaceByte).reverse

def asciiLowerByte (b : UInt8) : UInt8 := if 65 ≤ b && b ≤ 90 then b + 32 else b

/-- `content-length` as ASCII bytes. -/
def contentLengthName : List UInt8 :=
  [99, 111, 110, 116, 101, 110, 116, 45, 108, 101, 110, 103, 116, 104]

/-- A header line's name: the bytes before its first `:`, trimmed and lowercased. -/
def headerName (line : List UInt8) : List UInt8 :=
  (trimAsciiBytes (line.takeWhile fun b => !decide (b = 58))).map asciiLowerByte

/-- A header line's value: the bytes after its first `:`, trimmed. -/
def headerValue (line : List UInt8) : List UInt8 :=
  trimAsciiBytes ((line.dropWhile fun b => !decide (b = 58)).drop 1)

/-- Why no length could be read. -/
inductive LengthError where
  | missing
  | badValue (value : List UInt8)

/-- The message the server reports; a value from a valid UTF-8 line is shown as text. -/
def LengthError.message : LengthError → String
  | .missing => "missing Content-Length header"
  | .badValue v =>
      let text := (String.fromUTF8? v.toByteArray).getD (String.ofList (v.map fun b => Char.ofNat b.toNat))
      s!"invalid Content-Length value '{text}'"

/-- Parse `Content-Length` from header lines: the first line whose name is `content-length`,
    ignoring case, must carry a decimal value. -/
def parseContentLength : List (List UInt8) → Except LengthError Nat
  | [] => .error .missing
  | line :: rest =>
      if headerName line = contentLengthName then
        match decimalValue (headerValue line) with
        | some n => .ok n
        | none => .error (.badValue (headerValue line))
      else parseContentLength rest

def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexUpperChar (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'A' | 11 => 'B' | 12 => 'C' | 13 => 'D' | 14 => 'E' | 15 => 'F'
  | _ => '0'

/-- RFC 3986 unreserved bytes (`A-Za-z0-9-._~`) plus path separator `'/'` (matching `Path.as_uri()`). -/
def isUriPathSafeByte (b : UInt8) : Bool :=
  let n := b.toNat
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || (48 ≤ n && n ≤ 57) ||
  n == 45 || n == 46 || n == 47 || n == 95 || n == 126

/-- Percent-encode a sequence of UTF-8 bytes for a `file://` URI path. -/
def percentEncodeByteList : List UInt8 → List Char
  | [] => []
  | b :: bs =>
      if isUriPathSafeByte b then
        Char.ofNat b.toNat :: percentEncodeByteList bs
      else
        '%' :: hexUpperChar (b.toNat / 16) :: hexUpperChar (b.toNat % 16) :: percentEncodeByteList bs

/-- Percent-encode a filesystem path string as UTF-8 bytes per RFC 3986. -/
def percentEncodePath (s : String) : String :=
  String.ofList (percentEncodeByteList s.toUTF8.data.toList)

private def percentDecodeChars : List Char → List Char
  | '%' :: h1 :: h2 :: rest =>
      match hexDigitVal h1, hexDigitVal h2 with
      | some a, some b => Char.ofNat (a * 16 + b) :: percentDecodeChars rest
      | _, _ => '%' :: percentDecodeChars (h1 :: h2 :: rest)
  | c :: rest => c :: percentDecodeChars rest
  | [] => []

/-- The bytes a percent-encoded string stands for: each `%XX` escape is one byte, and every other
    character stands for its own UTF-8 bytes. A malformed escape is kept as written. -/
def percentDecodeBytes : List Char → ByteArray → ByteArray
  | [], acc => acc
  | c :: rest, acc =>
      if c == '%' then
        match rest with
        | h1 :: h2 :: rest' =>
            match hexDigitVal h1, hexDigitVal h2 with
            | some a, some b => percentDecodeBytes rest' (acc.push (UInt8.ofNat (a * 16 + b)))
            | _, _ => percentDecodeBytes (h1 :: h2 :: rest') (acc.append "%".toUTF8)
        | rest => percentDecodeBytes rest (acc.append "%".toUTF8)
      else
        percentDecodeBytes rest (acc.append (String.singleton c).toUTF8)

def percentDecodeList (cs : List Char) : String :=
  match String.fromUTF8? (percentDecodeBytes cs ByteArray.empty) with
  | some t => t
  | none => String.ofList (percentDecodeChars cs)

/-- Decode a percent-encoded string as UTF-8 (RFC 3986), so `caf%C3%A9` is `café`. Escapes that
    do not form valid UTF-8 fall back to one character per escape, as before (PR #1 final review:
    every escape was decoded as one Latin-1 character, so a non-ASCII path never matched). -/
def percentDecode (s : String) : String :=
  percentDecodeList s.toList

/-- Convert a `file://` URI into a local `System.FilePath`. -/
def uriToFilePath (uri : String) : System.FilePath :=
  let stripped :=
    match uri.toList with
    | 'f' :: 'i' :: 'l' :: 'e' :: ':' :: '/' :: '/' :: rest => rest
    | cs => cs
  System.FilePath.mk (percentDecodeList stripped)

/-- Convert a local `System.FilePath` into an RFC 3986 percent-encoded `file://` URI. -/
def filePathToUri (p : System.FilePath) : String :=
  let s := p.toString
  if s.startsWith "/" then "file://" ++ percentEncodePath s
  else if s.startsWith "file://" then s
  else "file:///" ++ percentEncodePath s


end Feijoa.LSP
