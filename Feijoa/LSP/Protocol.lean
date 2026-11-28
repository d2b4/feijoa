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

private def hexUpperChar (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'A' | 11 => 'B' | 12 => 'C' | 13 => 'D' | 14 => 'E' | 15 => 'F'
  | _ => '0'

/-- RFC 3986 unreserved bytes (`A-Za-z0-9-._~`) plus path separator `'/'` (matching `Path.as_uri()`). -/
private def isUriPathSafeByte (b : UInt8) : Bool :=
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
private def percentDecodeBytes : List Char → ByteArray → ByteArray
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

private def percentDecodeList (cs : List Char) : String :=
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

/-! ## 6. URI Round-Trip Proofs (Issues #24, #29(1)) -/

private theorem hexDigitVal_hexUpperChar {n : Nat} (hn : n < 16) :
    hexDigitVal (hexUpperChar n) = some n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | n + 16 => omega

private theorem isUriPathSafeByte_props {b : UInt8} (h : isUriPathSafeByte b = true) :
    b.toNat < 128 ∧ Char.ofNat b.toNat ≠ '%' := by
  unfold isUriPathSafeByte at h
  have hlt : b.toNat < 128 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    omega
  have hne : b.toNat ≠ 37 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    omega
  refine ⟨hlt, ?_⟩
  intro heq
  have hval : (Char.ofNat b.toNat).toNat = '%'.toNat := congrArg Char.toNat heq
  have hvalid : Nat.isValidChar b.toNat := Or.inl (by omega)
  simp only [Char.ofNat, hvalid, ↓reduceDIte, Char.toNat] at hval
  exact hne hval

private theorem singleton_toUTF8_ascii {b : UInt8} (hb : b.toNat < 128) :
    (String.singleton (Char.ofNat b.toNat)).toUTF8 = ByteArray.mk #[b] := by
  have hvalid : Nat.isValidChar b.toNat := Or.inl (by omega)
  have hcn : (Char.ofNat b.toNat).val.toNat = b.toNat := by
    simp only [Char.ofNat, hvalid, ↓reduceDIte, Char.ofNatAux]
    rfl
  have hle : b.toNat ≤ 0x7f := by omega
  simp only [String.toUTF8, String.toByteArray_singleton, List.utf8Encode,
    String.utf8EncodeChar, hcn, hle, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.toByteArray]
  apply ByteArray.ext
  have hpu : (List.toByteArray.loop [UInt8.ofNat b.toNat] ByteArray.empty).data = #[UInt8.ofNat b.toNat] := rfl
  rw [hpu]
  simp [UInt8.ofNat_toNat]

private theorem byteArray_append_singleton (acc : ByteArray) (b : UInt8) :
    acc.append (ByteArray.mk #[b]) = acc.push b := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [ByteArray.append, ByteArray.push]

private theorem byteArray_push_append (acc : ByteArray) (b : UInt8) (bs : List UInt8) :
    (acc.push b) ++ ByteArray.mk bs.toArray = acc ++ ByteArray.mk (b :: bs).toArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [ByteArray.push]

private theorem byteArray_append_empty (acc : ByteArray) :
    acc ++ ByteArray.mk (#[] : Array UInt8) = acc := by
  apply ByteArray.ext
  simp

private theorem byteArray_empty_append (ba : ByteArray) :
    ByteArray.empty ++ ba = ba := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp

private theorem percentDecodeBytes_percentEncodeByteList (bs : List UInt8) (acc : ByteArray) :
    percentDecodeBytes (percentEncodeByteList bs) acc = acc ++ ByteArray.mk bs.toArray := by
  induction bs generalizing acc with
  | nil =>
      simp only [percentEncodeByteList, percentDecodeBytes]
      exact (byteArray_append_empty acc).symm
  | cons b bs ih =>
      unfold percentEncodeByteList
      cases hSafe : isUriPathSafeByte b with
      | true =>
          simp only [↓reduceIte]
          obtain ⟨hbLt, hNePct⟩ := isUriPathSafeByte_props hSafe
          have hBeq : (Char.ofNat b.toNat == '%') = false := beq_false_of_ne hNePct
          unfold percentDecodeBytes
          simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
          rw [singleton_toUTF8_ascii hbLt, byteArray_append_singleton, ih]
          exact byteArray_push_append acc b bs
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold percentDecodeBytes
          simp only [beq_self_eq_true, ↓reduceIte]
          have hHi : b.toNat / 16 < 16 := by
            have := b.toNat_lt
            omega
          have hLo : b.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
          rw [hexDigitVal_hexUpperChar hHi, hexDigitVal_hexUpperChar hLo]
          dsimp only
          have hRecomp : UInt8.ofNat (b.toNat / 16 * 16 + b.toNat % 16) = b := by
            have hdiv : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
            rw [hdiv, UInt8.ofNat_toNat]
          rw [hRecomp, ih]
          exact byteArray_push_append acc b bs

/-- `percentDecode` is a left inverse to `percentEncodePath` for every UTF-8 string. -/
theorem percentDecode_percentEncodePath (s : String) :
    percentDecode (percentEncodePath s) = s := by
  unfold percentDecode percentDecodeList percentEncodePath
  rw [String.toList_ofList, percentDecodeBytes_percentEncodeByteList, byteArray_empty_append]
  have hBa : ByteArray.mk s.toUTF8.data.toList.toArray = s.toUTF8 := by
    apply ByteArray.ext
    simp
  rw [hBa]
  simp [String.fromUTF8?, String.toUTF8, String.fromUTF8, s.isValidUTF8]

/-- `uriToFilePath` is a left inverse to `filePathToUri` for every absolute POSIX path. -/
theorem uriToFilePath_filePathToUri (p : System.FilePath)
    (hAbs : p.toString.startsWith "/" = true) :
    uriToFilePath (filePathToUri p) = p := by
  unfold filePathToUri uriToFilePath
  simp only [hAbs, ↓reduceIte, String.toList_append]
  have hPref : "file://".toList = ['f', 'i', 'l', 'e', ':', '/', '/'] := rfl
  rw [hPref]
  change System.FilePath.mk (percentDecodeList (percentEncodePath p.toString).toList) = p
  have hDec : percentDecodeList (percentEncodePath p.toString).toList = p.toString :=
    percentDecode_percentEncodePath p.toString
  rw [hDec]

end Feijoa.LSP
