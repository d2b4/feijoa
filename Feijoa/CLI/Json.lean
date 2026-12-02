/-!
# Total RFC 8259 JSON AST, Parser & Renderer (`Feijoa.CLI.Json`)

Shared total (zero-`partial`) JSON library used by both:
- `Feijoa.CLI.Cache` (`feijoa-cache-v2` `.fjc` module artifacts, `M7.3`, issue #57)
- `Feijoa.LSP.*` (JSON-RPC 2.0 / LSP 3.17 server, `M7.4`)

Supports full RFC 8259 strings (including `\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r`, `\t`,
and `\uXXXX` escapes, with UTF-16 surrogate pairs combined), signed integers, fractional and
scientific-notation numbers, booleans, `null`, arrays, and objects, with explicit fuel bounds
and clean error reporting on malformed or truncated inputs.
-/

namespace Feijoa.CLI

private def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

/-- Escape JSON strings per RFC 8259 §7, including `"`, `\`, and all control
    characters `U+0000`–`U+001F`. -/
private def jsonEscapeChar (c : Char) : String :=
  match c with
  | '"'  => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
      let code := c.toNat
      if code == 8 then "\\b"
      else if code == 12 then "\\f"
      else if code < 32 then
        String.ofList ['\\', 'u', '0', '0', hexDigit (code / 16), hexDigit (code % 16)]
      else
        String.singleton c

def jsonEscape (s : String) : String :=
  String.join (s.toList.map jsonEscapeChar)

def jsonStr (s : String) : String :=
  "\"" ++ jsonEscape s ++ "\""

/-- General JSON value AST. Exact integers use `.int`; valid RFC 8259 numbers with a fractional
    or exponent part use `.numRaw` so `render` preserves the exact lexeme without float rounding (#146). -/
inductive JsonVal where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | numRaw (raw : String)
  | str (s : String)
  | arr (items : List JsonVal)
  | obj (fields : List (String × JsonVal))
  deriving Repr

/-! ## 1. Rendering & Accessors -/

mutual
  def JsonVal.renderList : List JsonVal → String
    | [] => ""
    | [x] => x.render
    | x :: xs => x.render ++ "," ++ JsonVal.renderList xs

  def JsonVal.renderFields : List (String × JsonVal) → String
    | [] => ""
    | [(k, v)] => jsonStr k ++ ":" ++ v.render
    | (k, v) :: rest => jsonStr k ++ ":" ++ v.render ++ "," ++ JsonVal.renderFields rest

  def JsonVal.render : JsonVal → String
    | .null => "null"
    | .bool true => "true"
    | .bool false => "false"
    | .int n => toString n
    | .numRaw raw => raw
    | .str s => jsonStr s
    | .arr xs => "[" ++ JsonVal.renderList xs ++ "]"
    | .obj fs => "{" ++ JsonVal.renderFields fs ++ "}"
end

def JsonVal.getField? (j : JsonVal) (key : String) : Option JsonVal :=
  match j with
  | .obj fs => (fs.find? (fun kv => kv.1 == key)).map Prod.snd
  | _ => none

def JsonVal.asStr? : JsonVal → Option String
  | .str s => some s
  | _ => none

def JsonVal.asBool? : JsonVal → Option Bool
  | .bool b => some b
  | _ => none

def JsonVal.asInt? : JsonVal → Option Int
  | .int n => some n
  | _ => none

def JsonVal.asNat? : JsonVal → Option Nat
  | .int n => if n >= 0 then some n.toNat else none
  | _ => none

def JsonVal.asArr? : JsonVal → Option (List JsonVal)
  | .arr xs => some xs
  | _ => none

def JsonVal.asObj? : JsonVal → Option (List (String × JsonVal))
  | .obj fs => some fs
  | _ => none

def JsonVal.getStr? (j : JsonVal) (k : String) : Option String :=
  (j.getField? k).bind JsonVal.asStr?

def JsonVal.getBool? (j : JsonVal) (k : String) : Option Bool :=
  (j.getField? k).bind JsonVal.asBool?

def JsonVal.getInt? (j : JsonVal) (k : String) : Option Int :=
  (j.getField? k).bind JsonVal.asInt?

def JsonVal.getNat? (j : JsonVal) (k : String) : Option Nat :=
  (j.getField? k).bind JsonVal.asNat?

def JsonVal.getArr? (j : JsonVal) (k : String) : Option (List JsonVal) :=
  (j.getField? k).bind JsonVal.asArr?

def JsonVal.getObj? (j : JsonVal) (k : String) : Option (List (String × JsonVal)) :=
  (j.getField? k).bind JsonVal.asObj?

/-! ## 2. Total Fuel-Bounded RFC 8259 Parser -/

private def isJsonWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def skipWs : List Char → List Char
  | c :: cs => if isJsonWs c then skipWs cs else c :: cs
  | [] => []

private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHex4 : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: rest => do
      let ha ← hexVal a
      let hb ← hexVal b
      let hc ← hexVal c
      let hd ← hexVal d
      some (ha * 4096 + hb * 256 + hc * 16 + hd, rest)
  | _ => none

/-- Decode the code unit of a `\uXXXX` escape, given the input after it (RFC 8259 §7).
    A high surrogate followed by an escaped low surrogate is one character outside the
    Basic Multilingual Plane, and both escapes are consumed. An unpaired surrogate decodes
    to U+FFFD, the replacement character. -/
private def decodeUEscape (code : Nat) (rest : List Char) : Char × List Char :=
  if code < 0xD800 || code > 0xDFFF then (Char.ofNat code, rest)
  else if code ≤ 0xDBFF then
    match rest with
    | '\\' :: 'u' :: more =>
        match parseHex4 more with
        | some (lo, rest') =>
            if 0xDC00 ≤ lo && lo ≤ 0xDFFF then
              (Char.ofNat (0x10000 + (code - 0xD800) * 0x400 + (lo - 0xDC00)), rest')
            else (Char.ofNat 0xFFFD, rest)
        | none => (Char.ofNat 0xFFFD, rest)
    | _ => (Char.ofNat 0xFFFD, rest)
  else (Char.ofNat 0xFFFD, rest)

private def parseJsonStrChars : Nat → List Char → List Char → Except String (String × List Char)
  | 0, _, _ => .error "JSON string parser fuel exhausted"
  | _ + 1, _, [] => .error "unterminated JSON string"
  | _ + 1, acc, '"' :: rest => .ok (String.ofList acc.reverse, rest)
  | fuel + 1, acc, '\\' :: esc :: rest =>
      match esc with
      | '"'  => parseJsonStrChars fuel ('"' :: acc) rest
      | '\\' => parseJsonStrChars fuel ('\\' :: acc) rest
      | '/'  => parseJsonStrChars fuel ('/' :: acc) rest
      | 'b'  => parseJsonStrChars fuel (Char.ofNat 8 :: acc) rest
      | 'f'  => parseJsonStrChars fuel (Char.ofNat 12 :: acc) rest
      | 'n'  => parseJsonStrChars fuel ('\n' :: acc) rest
      | 'r'  => parseJsonStrChars fuel ('\r' :: acc) rest
      | 't'  => parseJsonStrChars fuel ('\t' :: acc) rest
      | 'u'  =>
          match parseHex4 rest with
          | some (code, rest') =>
              let (ch, rest'') := decodeUEscape code rest'
              parseJsonStrChars fuel (ch :: acc) rest''
          | none => .error "invalid \\uXXXX escape in JSON string"
      | other => .error s!"invalid JSON escape '\\{other}'"
  | _ + 1, _, ['\\'] => .error "dangling backslash in JSON string"
  | fuel + 1, acc, c :: rest =>
      if c.toNat < 32 then .error "unescaped control character in JSON string"
      else parseJsonStrChars fuel (c :: acc) rest

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def takeDigits (revAcc : List Char) : List Char → List Char × List Char
  | c :: rest =>
      if isAsciiDigit c then takeDigits (c :: revAcc) rest
      else (revAcc, c :: rest)
  | [] => (revAcc, [])

private def parseDigitsVal (acc : Nat) (revAcc : List Char) : List Char → Nat × List Char × List Char
  | c :: rest =>
      if isAsciiDigit c then
        parseDigitsVal (acc * 10 + (c.toNat - '0'.toNat)) (c :: revAcc) rest
      else (acc, revAcc, c :: rest)
  | [] => (acc, revAcc, [])

/-- Parse an RFC 8259 §6 number `[ '-' ] int [ '.' 1*DIGIT ] [ ('e'|'E') ['+'|'-'] 1*DIGIT ]`.
    Numbers without `.` or `e`/`E` decode to exact `.int`; numbers with a fraction or exponent
    decode to `.numRaw` (#146). -/
private def parseJsonNum (cs : List Char) : Except String (JsonVal × List Char) := do
  let (neg, rev0, cs1) :=
    match cs with
    | '-' :: rest => (true, ['-'], rest)
    | _ => (false, [], cs)
  let (intVal, rev1, cs2) ←
    match cs1 with
    | '0' :: c :: rest =>
        if isAsciiDigit c then
          .error "leading zeros are forbidden in RFC 8259 JSON numbers"
        else
          .ok (0, '0' :: rev0, c :: rest)
    | '0' :: [] => .ok (0, '0' :: rev0, [])
    | c :: rest =>
        if '1' ≤ c && c ≤ '9' then
          let (n, rAcc, rem) := parseDigitsVal (c.toNat - '0'.toNat) (c :: rev0) rest
          .ok (n, rAcc, rem)
        else .error "expected digit in JSON number"
    | [] => .error "unexpected EOF in JSON number"
  let (hasFrac, rev2, cs3) ←
    match cs2 with
    | '.' :: d :: rest =>
        if isAsciiDigit d then
          let (rAcc, rem) := takeDigits (d :: '.' :: rev1) rest
          .ok (true, rAcc, rem)
        else .error "expected digit after '.' in JSON number"
    | '.' :: [] => .error "expected digit after '.' in JSON number"
    | _ => .ok (false, rev1, cs2)
  let (hasExp, rev3, cs4) ←
    match cs3 with
    | e :: rest =>
        if e == 'e' || e == 'E' then
          let (revE, afterSign) :=
            match rest with
            | '+' :: more => ('+' :: e :: rev2, more)
            | '-' :: more => ('-' :: e :: rev2, more)
            | _ => (e :: rev2, rest)
          match afterSign with
          | d :: more =>
              if isAsciiDigit d then
                let (rAcc, rem) := takeDigits (d :: revE) more
                .ok (true, rAcc, rem)
              else .error "expected digit in JSON exponent"
          | [] => .error "expected digit in JSON exponent"
        else .ok (false, rev2, cs3)
    | [] => .ok (false, rev2, [])
  if hasFrac || hasExp then
    .ok (.numRaw (String.ofList rev3.reverse), cs4)
  else
    .ok (.int (if neg then -(Int.ofNat intVal) else Int.ofNat intVal), cs4)

private def matchKeyword : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | k :: ks, c :: cs => if k == c then matchKeyword ks cs else none
  | _ :: _, [] => none

private def parseJsonVal (strFuel fuel : Nat) (cs : List Char) : Except String (JsonVal × List Char) :=
  match fuel with
  | 0 => .error "JSON parser fuel exhausted"
  | fuel' + 1 =>
      match skipWs cs with
      | [] => .error "unexpected end of JSON input"
      | '"' :: rest => do
          let (s, rem) ← parseJsonStrChars strFuel [] rest
          .ok (.str s, rem)
      | '[' :: rest =>
          match skipWs rest with
          | ']' :: rem => .ok (.arr [], rem)
          | cs1 => parseJsonArr strFuel fuel' fuel' [] cs1
      | '{' :: rest =>
          match skipWs rest with
          | '}' :: rem => .ok (.obj [], rem)
          | cs1 => parseJsonObj strFuel fuel' fuel' [] cs1
      | 't' :: rest =>
          match matchKeyword ['r', 'u', 'e'] rest with
          | some rem => .ok (.bool true, rem)
          | none => .error "expected 'true' in JSON"
      | 'f' :: rest =>
          match matchKeyword ['a', 'l', 's', 'e'] rest with
          | some rem => .ok (.bool false, rem)
          | none => .error "expected 'false' in JSON"
      | 'n' :: rest =>
          match matchKeyword ['u', 'l', 'l'] rest with
          | some rem => .ok (.null, rem)
          | none => .error "expected 'null' in JSON"
      | c :: rest =>
          if c == '-' || isAsciiDigit c then
            parseJsonNum (c :: rest)
          else .error s!"unexpected character '{c}' in JSON"
where
  parseJsonArr (strFuel valFuel : Nat) : Nat → List JsonVal → List Char → Except String (JsonVal × List Char)
    | 0, _, _ => .error "JSON array fuel exhausted"
    | arrFuel + 1, acc, cs => do
        let (v, rem1) ← parseJsonVal strFuel valFuel cs
        match skipWs rem1 with
        | ',' :: rem2 => parseJsonArr strFuel valFuel arrFuel (v :: acc) rem2
        | ']' :: rem2 => .ok (.arr (v :: acc).reverse, rem2)
        | _ => .error "expected ',' or ']' in JSON array"

  parseJsonObj (strFuel valFuel : Nat) : Nat → List (String × JsonVal) → List Char → Except String (JsonVal × List Char)
    | 0, _, _ => .error "JSON object fuel exhausted"
    | objFuel + 1, acc, cs =>
        match skipWs cs with
        | '"' :: rest => do
            let (k, rem1) ← parseJsonStrChars strFuel [] rest
            match skipWs rem1 with
            | ':' :: rem2 => do
                let (v, rem3) ← parseJsonVal strFuel valFuel rem2
                match skipWs rem3 with
                | ',' :: rem4 => parseJsonObj strFuel valFuel objFuel ((k, v) :: acc) rem4
                | '}' :: rem4 => .ok (.obj ((k, v) :: acc).reverse, rem4)
                | _ => .error "expected ',' or '}' in JSON object"
            | _ => .error "expected ':' after JSON object key"
        | _ => .error "expected string key in JSON object"

/-- Parse a complete RFC 8259 JSON document, rejecting trailing tokens. -/
def parseJson (src : String) (maxItems : Nat := 131072) : Except String JsonVal := do
  let cs := src.toList
  let strFuel := cs.length + 1
  let fuel := max 64 (min maxItems (strFuel + 63))
  let (v, rem) ← parseJsonVal strFuel fuel cs
  match skipWs rem with
  | [] => .ok v
  | c :: _ => .error s!"unexpected trailing character '{c}' after JSON document"

end Feijoa.CLI
