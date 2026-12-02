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

private def parseNumSign : List Char → Bool × List Char × List Char
  | '-' :: rest => (true, ['-'], rest)
  | cs => (false, [], cs)

private def parseNumInt (rev0 : List Char) : List Char → Except String (Nat × List Char × List Char)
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

private def parseNumFrac (rev1 : List Char) : List Char → Except String (Bool × List Char × List Char)
  | '.' :: d :: rest =>
      if isAsciiDigit d then
        let (rAcc, rem) := takeDigits (d :: '.' :: rev1) rest
        .ok (true, rAcc, rem)
      else .error "expected digit after '.' in JSON number"
  | '.' :: [] => .error "expected digit after '.' in JSON number"
  | cs => .ok (false, rev1, cs)

private def parseNumExpSign (e : Char) (rev2 : List Char) : List Char → List Char × List Char
  | '+' :: more => ('+' :: e :: rev2, more)
  | '-' :: more => ('-' :: e :: rev2, more)
  | rest => (e :: rev2, rest)

private def parseNumExp (rev2 : List Char) : List Char → Except String (Bool × List Char × List Char)
  | e :: rest =>
      if e == 'e' || e == 'E' then
        let (revE, afterSign) := parseNumExpSign e rev2 rest
        match afterSign with
        | d :: more =>
            if isAsciiDigit d then
              let (rAcc, rem) := takeDigits (d :: revE) more
              .ok (true, rAcc, rem)
            else .error "expected digit in JSON exponent"
        | [] => .error "expected digit in JSON exponent"
      else .ok (false, rev2, e :: rest)
  | [] => .ok (false, rev2, [])

/-- Parse an RFC 8259 §6 number `[ '-' ] int [ '.' 1*DIGIT ] [ ('e'|'E') ['+'|'-'] 1*DIGIT ]`.
    Numbers without `.` or `e`/`E` decode to exact `.int`; numbers with a fraction or exponent
    decode to `.numRaw` (#146). -/
private def parseJsonNum (cs : List Char) : Except String (JsonVal × List Char) :=
  let (neg, rev0, cs1) := parseNumSign cs
  (parseNumInt rev0 cs1).bind fun (intVal, rev1, cs2) =>
  (parseNumFrac rev1 cs2).bind fun (hasFrac, rev2, cs3) =>
  (parseNumExp rev2 cs3).bind fun (hasExp, rev3, cs4) =>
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

/-! ## 3. Formal RFC 8259 Render / Parse Round-Trip Specification (#139) -/

private def validNumSign : List Char → List Char
  | '-' :: rest => rest
  | cs => cs

private def validNumInt : List Char → Option (List Char)
  | '0' :: c :: rest => if isAsciiDigit c then none else some (c :: rest)
  | ['0'] => some []
  | c :: rest => if '1' ≤ c && c ≤ '9' then some (rest.dropWhile isAsciiDigit) else none
  | [] => none

private def validNumFrac : List Char → Option (Bool × List Char)
  | '.' :: d :: rest =>
      if isAsciiDigit d then some (true, rest.dropWhile isAsciiDigit) else none
  | ['.'] => none
  | cs => some (false, cs)

private def validNumExpSign : List Char → List Char
  | '+' :: more => more
  | '-' :: more => more
  | rest => rest

private def validNumExp : List Char → Option (Bool × List Char)
  | e :: rest =>
      if e == 'e' || e == 'E' then
        match validNumExpSign rest with
        | d :: more =>
            if isAsciiDigit d then some (true, more.dropWhile isAsciiDigit) else none
        | [] => none
      else some (false, e :: rest)
  | [] => some (false, [])

/-- Syntactic RFC 8259 §6 check for fractional or scientific-notation numbers stored in `JsonVal.numRaw`:
    `[ '-' ] ( '0' | ['1'-'9'] *DIGIT ) ( ('.' 1*DIGIT [ ('e'|'E') ['+'|'-'] 1*DIGIT ]) | (('e'|'E') ['+'|'-'] 1*DIGIT) )`. -/
def validNumRawChars (cs : List Char) : Bool :=
  match validNumInt (validNumSign cs) with
  | none => false
  | some cs2 =>
      match validNumFrac cs2 with
      | none => false
      | some (hasFrac, cs3) =>
          match validNumExp cs3 with
          | some (hasExp, []) => hasFrac || hasExp
          | _ => false

/-- Whether `raw` is a valid fractional or scientific-notation RFC 8259 number lexeme. -/
def ValidNumRaw (raw : String) : Bool :=
  validNumRawChars raw.toList

mutual
  def JsonVal.wfList : List JsonVal → Bool
    | [] => true
    | x :: xs => x.wf && JsonVal.wfList xs

  def JsonVal.wfFields : List (String × JsonVal) → Bool
    | [] => true
    | (_, v) :: fs => v.wf && JsonVal.wfFields fs

  /-- Lossless RFC 8259 round-trip well-formedness: every `.numRaw raw` is a valid fractional
      or scientific-notation number lexeme (`ValidNumRaw raw = true`). -/
  def JsonVal.wf : JsonVal → Bool
    | .null | .bool _ | .int _ | .str _ => true
    | .numRaw raw => ValidNumRaw raw
    | .arr xs => JsonVal.wfList xs
    | .obj fs => JsonVal.wfFields fs
end

mutual
  def JsonVal.minFuelList : List JsonVal → Nat
    | [] => 0
    | x :: xs => x.minFuel + JsonVal.minFuelList xs

  def JsonVal.minFuelFields : List (String × JsonVal) → Nat
    | [] => 0
    | (_, v) :: fs => v.minFuel + JsonVal.minFuelFields fs

  /-- Structural parser-fuel bound sufficient for `parseJson` to parse `v.render`. -/
  def JsonVal.minFuel : JsonVal → Nat
    | .null | .bool _ | .int _ | .numRaw _ | .str _ => 1
    | .arr xs => xs.length + 1 + JsonVal.minFuelList xs
    | .obj fs => fs.length + 1 + JsonVal.minFuelFields fs
end

private def noLeadingDigit : List Char → Bool
  | [] => true
  | c :: _ => !isAsciiDigit c

private def notNumCont : List Char → Bool
  | [] => true
  | c :: _ => !isAsciiDigit c && c != '.' && c != 'e' && c != 'E'

private theorem isAsciiDigit_of_19 {c : Char} (h : ('1' ≤ c && c ≤ '9') = true) :
    isAsciiDigit c = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Nat.le_trans (by decide : ('0' : Char).toNat ≤ ('1' : Char).toNat) h.1, h.2⟩

private theorem toList_singleton_eq (c : Char) : (String.singleton c).toList = [c] :=
  String.toList_singleton c

private theorem hexVal_hexDigit_lt16 {n : Nat} (h : n < 16) : hexVal (hexDigit n) = some n := by
  match n, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => decide
  | n + 16, h16 => omega

private theorem jsonEscapeChar_other {c : Char}
    (hq : c ≠ '"') (hb : c ≠ '\\') (hn : c ≠ '\n') (hr : c ≠ '\r') (ht : c ≠ '\t') :
    jsonEscapeChar c =
      (let code := c.toNat
       if code == 8 then "\\b"
       else if code == 12 then "\\f"
       else if code < 32 then
         String.ofList ['\\', 'u', '0', '0', hexDigit (code / 16), hexDigit (code % 16)]
       else String.singleton c) := by
  unfold jsonEscapeChar
  split <;> first | contradiction | rfl

private theorem parseJsonStrChars_escapeChar (c : Char) (fuel : Nat) (acc rest : List Char) :
    parseJsonStrChars (fuel + 1) acc ((jsonEscapeChar c).toList ++ rest) =
      parseJsonStrChars fuel (c :: acc) rest := by
  by_cases hq : c = '"'
  · subst hq; rfl
  · by_cases hb : c = '\\'
    · subst hb; rfl
    · by_cases hn : c = '\n'
      · subst hn; rfl
      · by_cases hr : c = '\r'
        · subst hr; rfl
        · by_cases ht : c = '\t'
          · subst ht; rfl
          · rw [jsonEscapeChar_other hq hb hn hr ht]
            dsimp only
            by_cases h8 : (c.toNat == 8) = true
            · simp only [h8, ↓reduceIte]
              have hc8 : Char.ofNat 8 = c := by
                have hEq : c.toNat = 8 := eq_of_beq h8
                rw [← hEq, Char.ofNat_toNat]
              have hbList : ("\\b" : String).toList = ['\\', 'b'] := rfl
              rw [hbList, List.cons_append, List.singleton_append, parseJsonStrChars, hc8]
            · simp only [h8, Bool.false_eq_true, ↓reduceIte]
              by_cases h12 : (c.toNat == 12) = true
              · simp only [h12, ↓reduceIte]
                have hc12 : Char.ofNat 12 = c := by
                  have hEq : c.toNat = 12 := eq_of_beq h12
                  rw [← hEq, Char.ofNat_toNat]
                have hfList : ("\\f" : String).toList = ['\\', 'f'] := rfl
                rw [hfList, List.cons_append, List.singleton_append, parseJsonStrChars, hc12]
              · simp only [h12, Bool.false_eq_true, ↓reduceIte]
                by_cases h32 : c.toNat < 32
                · simp only [h32, ↓reduceIte, String.toList_ofList, List.cons_append,
                    List.nil_append, parseJsonStrChars, parseHex4]
                  have hz : hexVal '0' = some 0 := by decide
                  have hhi : hexVal (hexDigit (c.toNat / 16)) = some (c.toNat / 16) :=
                    hexVal_hexDigit_lt16 (by omega)
                  have hlo : hexVal (hexDigit (c.toNat % 16)) = some (c.toNat % 16) :=
                    hexVal_hexDigit_lt16 (by omega)
                  rw [hz, hhi, hlo]
                  dsimp only [bind, Option.bind]
                  have hsum : 0 * 4096 + 0 * 256 + c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by omega
                  rw [hsum]
                  have hltD8 : c.toNat < 0xD800 := by omega
                  simp only [decodeUEscape, hltD8, decide_true, Bool.true_or, ↓reduceIte,
                    Char.ofNat_toNat]
                · simp only [h32, ↓reduceIte]
                  rw [toList_singleton_eq, List.singleton_append]
                  have step : parseJsonStrChars (fuel + 1) acc (c :: rest) =
                      (if c.toNat < 32 then .error "unescaped control character in JSON string"
                       else parseJsonStrChars fuel (c :: acc) rest) := by
                    cases rest with
                    | nil => simp [parseJsonStrChars, hb]
                    | cons r rs => simp [parseJsonStrChars, hb]
                  rw [step]
                  simp only [h32, ↓reduceIte]

private theorem toList_foldl_append (init : String) :
    ∀ (ss : List String),
      (ss.foldl (fun r s => r ++ s) init).toList = init.toList ++ (ss.map String.toList).flatten
  | [] => by simp
  | s :: ss => by
      simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
      rw [toList_foldl_append (init ++ s) ss, String.toList_append, List.append_assoc]

private theorem toList_join (ss : List String) :
    (String.join ss).toList = (ss.map String.toList).flatten := by
  unfold String.join
  simpa using toList_foldl_append "" ss

private theorem jsonEscapeChar_len_pos (c : Char) : 1 ≤ (jsonEscapeChar c).toList.length := by
  unfold jsonEscapeChar
  split
  · decide
  · decide
  · decide
  · decide
  · decide
  · dsimp only
    split
    · decide
    · split
      · decide
      · split
        · rw [String.toList_ofList]; simp
        · rw [toList_singleton_eq]; simp

private theorem jsonEscape_len_ge :
    ∀ (cs : List Char), cs.length ≤ ((cs.map jsonEscapeChar).map String.toList).flatten.length
  | [] => Nat.le_refl 0
  | c :: cs => by
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      have h1 := jsonEscapeChar_len_pos c
      have h2 := jsonEscape_len_ge cs
      omega

private theorem parseJsonStrChars_escapeList :
    ∀ (cs : List Char) (fuel : Nat) (acc rest : List Char),
      fuel > cs.length →
      parseJsonStrChars fuel acc (((cs.map jsonEscapeChar).map String.toList).flatten ++ '"' :: rest) =
        .ok (String.ofList (acc.reverse ++ cs), rest)
  | [], 0, _, _, h => False.elim (Nat.not_lt_zero 0 h)
  | [], _ + 1, acc, rest, _ => by
      simp [parseJsonStrChars]
  | c :: cs, 0, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | c :: cs, fuel + 1, acc, rest, h => by
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      rw [parseJsonStrChars_escapeChar c fuel acc]
      have hfuel : fuel > cs.length := by simp only [List.length_cons] at h; omega
      rw [parseJsonStrChars_escapeList cs fuel (c :: acc) rest hfuel]
      simp [List.reverse_cons, List.append_assoc]

private theorem parseJsonStrChars_jsonEscape (s : String) (fuel : Nat) (rest : List Char)
    (hfuel : fuel > (jsonEscape s).toList.length) :
    parseJsonStrChars fuel [] ((jsonEscape s).toList ++ '"' :: rest) = .ok (s, rest) := by
  unfold jsonEscape at hfuel ⊢
  rw [toList_join] at hfuel ⊢
  have hge := jsonEscape_len_ge s.toList
  have hlen : fuel > s.toList.length := Nat.lt_of_le_of_lt hge hfuel
  rw [parseJsonStrChars_escapeList s.toList fuel [] rest hlen]
  simp [String.ofList_toList]

private theorem digitChar_lt10 {d : Nat} (hd : d < 10) :
    isAsciiDigit d.digitChar = true ∧ d.digitChar.toNat - '0'.toNat = d := by
  match d, hd with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide
  | d + 10, h10 => omega

private theorem digitChar_pos_lt10 {d : Nat} (hpos : 0 < d) (hd : d < 10) :
    ('1' ≤ d.digitChar && d.digitChar ≤ '9') = true := by
  match d, hpos, hd with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _
  | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ => decide
  | 0, h0, _ => omega
  | d + 10, _, h10 => omega

private def pow10 : Nat → Nat
  | 0 => 1
  | k + 1 => 10 * pow10 k

private theorem parseDigitsVal_toDigitsCore0 :
    ∀ (fuel n : Nat) (ds : List Char) (valDs : Nat) (revAcc rest : List Char),
      fuel > n →
      (∀ acc rev0, parseDigitsVal acc rev0 (ds ++ rest) =
        (acc * pow10 ds.length + valDs, ds.reverse ++ rev0, rest)) →
      parseDigitsVal 0 revAcc (Nat.toDigitsCore 10 fuel n ds ++ rest) =
        (n * pow10 ds.length + valDs,
         (Nat.toDigitsCore 10 fuel n ds).reverse ++ revAcc, rest)
  | 0, n, _, _, _, _, hlt, _ => False.elim (Nat.not_lt_zero n hlt)
  | fuel + 1, n, ds, valDs, revAcc, rest, hlt, hds => by
      rw [Nat.toDigitsCore.eq_2]
      have ⟨hdDig, hdVal⟩ := digitChar_lt10 (d := n % 10) (by omega)
      by_cases hdiv : n / 10 = 0
      · simp only [hdiv, ↓reduceIte]
        have hn10 : n < 10 := by omega
        have hmod : n % 10 = n := Nat.mod_eq_of_lt hn10
        rw [hmod] at hdDig hdVal ⊢
        simp only [List.cons_append, parseDigitsVal, hdDig, ↓reduceIte, hdVal,
          Nat.zero_mul, Nat.zero_add]
        rw [hds n (n.digitChar :: revAcc)]
        simp [List.reverse_cons, List.append_assoc]
      · simp only [hdiv, ↓reduceIte]
        let ds' := (n % 10).digitChar :: ds
        have hds' : ∀ acc' rev0, parseDigitsVal acc' rev0 (ds' ++ rest) =
            (acc' * pow10 ds'.length + ((n % 10) * pow10 ds.length + valDs),
             ds'.reverse ++ rev0, rest) := by
          intro acc' rev0
          simp only [ds', List.cons_append, List.length_cons, pow10, parseDigitsVal, hdDig, ↓reduceIte, hdVal]
          rw [hds (acc' * 10 + n % 10) ((n % 10).digitChar :: rev0)]
          refine Prod.ext ?_ (Prod.ext ?_ rfl)
          · rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          · simp [List.reverse_cons, List.append_assoc]
        have ih := parseDigitsVal_toDigitsCore0 fuel (n / 10) ds'
          ((n % 10) * pow10 ds.length + valDs) revAcc rest (by omega) hds'
        refine ih.trans ?_
        refine Prod.ext ?_ rfl
        have hnEq : (n / 10) * 10 + n % 10 = n := by omega
        calc (n / 10) * (10 * pow10 ds.length) + ((n % 10) * pow10 ds.length + valDs)
          _ = ((n / 10) * 10 + n % 10) * pow10 ds.length + valDs := by
              rw [← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul]
          _ = n * pow10 ds.length + valDs := by rw [hnEq]

private theorem toDigitsCore_pos_head :
    ∀ (fuel n : Nat) (ds : List Char),
      fuel > n → 0 < n →
      ∃ c cs, Nat.toDigitsCore 10 fuel n ds = c :: cs ∧ ('1' ≤ c && c ≤ '9') = true
  | 0, n, _, hlt, _ => False.elim (Nat.not_lt_zero n hlt)
  | fuel + 1, n, ds, hlt, hpos => by
      rw [Nat.toDigitsCore.eq_2]
      by_cases hdiv : n / 10 = 0
      · simp only [hdiv, ↓reduceIte]
        have hn10 : n < 10 := by omega
        have hmod : n % 10 = n := Nat.mod_eq_of_lt hn10
        rw [hmod]
        exact ⟨n.digitChar, ds, rfl, digitChar_pos_lt10 hpos hn10⟩
      · simp only [hdiv, ↓reduceIte]
        exact toDigitsCore_pos_head fuel (n / 10) ((n % 10).digitChar :: ds) (by omega) (by omega)

private theorem notNumCont_noDigit {rest : List Char} (h : notNumCont rest = true) :
    noLeadingDigit rest = true := by
  cases rest with
  | nil => rfl
  | cons c cs =>
      simp only [notNumCont, Bool.and_eq_true] at h
      exact h.1.1.1

private theorem parseNumFrac_notNumCont (rev1 rest : List Char) (h : notNumCont rest = true) :
    parseNumFrac rev1 rest = .ok (false, rev1, rest) := by
  cases rest with
  | nil => rfl
  | cons c cs =>
      simp only [notNumCont, Bool.and_eq_true, bne_iff_ne] at h
      have hc : c ≠ '.' := h.1.1.2
      cases cs <;> simp [parseNumFrac, hc]

private theorem parseNumExp_notNumCont (rev2 rest : List Char) (h : notNumCont rest = true) :
    parseNumExp rev2 rest = .ok (false, rev2, rest) := by
  cases rest with
  | nil => rfl
  | cons c cs =>
      simp only [notNumCont, Bool.and_eq_true, bne_iff_ne] at h
      have he : (c == 'e' || c == 'E') = false := by
        simp [beq_eq_false_iff_ne, h.1.2, h.2]
      simp [parseNumExp, he]

private theorem parseNumInt_posNat (k : Nat) (rev0 rest : List Char)
    (hrest : notNumCont rest = true) :
    parseNumInt rev0 (Nat.toDigits 10 (k + 1) ++ rest) =
      .ok (k + 1, (Nat.toDigits 10 (k + 1)).reverse ++ rev0, rest) := by
  unfold Nat.toDigits
  obtain ⟨c, cs, hEq, h19⟩ := toDigitsCore_pos_head (k + 2) (k + 1) [] (by omega) (by omega)
  have hBase : ∀ acc revA, parseDigitsVal acc revA ([] ++ rest) =
      (acc * pow10 ([] : List Char).length + 0, ([] : List Char).reverse ++ revA, rest) := by
    intro acc revA
    have hnd := notNumCont_noDigit hrest
    cases rest with
    | nil => simp [parseDigitsVal, pow10]
    | cons r rs =>
        have hr : isAsciiDigit r = false := by simpa [noLeadingDigit] using hnd
        simp [parseDigitsVal, pow10, hr]
  have hAll := parseDigitsVal_toDigitsCore0 (k + 2) (k + 1) [] 0 rev0 rest (by omega) hBase
  simp only [List.length_nil, pow10, Nat.mul_one, Nat.add_zero] at hAll
  rw [hEq] at hAll ⊢
  have hcDig : isAsciiDigit c = true := isAsciiDigit_of_19 h19
  have hcNe0 : c ≠ '0' := by
    intro h0; subst h0; simp at h19
  simp only [List.cons_append, parseDigitsVal, hcDig, ↓reduceIte, Nat.zero_mul, Nat.zero_add] at hAll
  simp only [List.cons_append]
  have hStep : parseNumInt rev0 (c :: (cs ++ rest)) =
      (let (n, rAcc, rem) := parseDigitsVal (c.toNat - '0'.toNat) (c :: rev0) (cs ++ rest)
       Except.ok (n, rAcc, rem)) := by
    cases hmr : cs ++ rest <;> simp [parseNumInt, hcNe0, h19]
  rw [hStep, hAll]

private theorem parseJsonNum_int (n : Int) (rest : List Char) (hrest : notNumCont rest = true) :
    parseJsonNum ((toString n).toList ++ rest) = .ok (.int n, rest) := by
  change parseJsonNum ((Int.repr n).toList ++ rest) = .ok (.int n, rest)
  unfold parseJsonNum
  cases n with
  | ofNat m =>
      cases m with
      | zero =>
          have h0 : (Int.repr (Int.ofNat 0)).toList = ['0'] := rfl
          rw [h0, List.singleton_append]
          have hs : parseNumSign ('0' :: rest) = (false, [], '0' :: rest) := rfl
          rw [hs]
          dsimp only
          have hnd := notNumCont_noDigit hrest
          have hi : parseNumInt [] ('0' :: rest) = .ok (0, ['0'], rest) := by
            cases rest with
            | nil => rfl
            | cons r rs =>
                have hr : isAsciiDigit r = false := by simpa [noLeadingDigit] using hnd
                simp [parseNumInt, hr]
          rw [hi]
          dsimp only [Except.bind]
          rw [parseNumFrac_notNumCont ['0'] rest hrest]
          dsimp only [Except.bind]
          rw [parseNumExp_notNumCont ['0'] rest hrest]
          rfl
      | succ k =>
          have hRepr : (Int.repr (Int.ofNat (k + 1))).toList = Nat.toDigits 10 (k + 1) := by
            simp [Int.repr, Nat.repr, String.toList_ofList]
          rw [hRepr]
          obtain ⟨c, cs, hHead, h19⟩ := toDigitsCore_pos_head (k + 2) (k + 1) [] (by omega) (by omega)
          have hNeMinus : c ≠ '-' := by
            intro hm; subst hm; simp at h19
          have hs : parseNumSign (Nat.toDigits 10 (k + 1) ++ rest) =
              (false, [], Nat.toDigits 10 (k + 1) ++ rest) := by
            unfold Nat.toDigits
            rw [hHead, List.cons_append]
            simp [parseNumSign, hNeMinus]
          rw [hs]
          dsimp only
          rw [parseNumInt_posNat k [] rest hrest]
          dsimp only [Except.bind]
          rw [parseNumFrac_notNumCont _ rest hrest]
          dsimp only [Except.bind]
          rw [parseNumExp_notNumCont _ rest hrest]
          rfl
  | negSucc k =>
      have hRepr : (Int.repr (Int.negSucc k)).toList = '-' :: Nat.toDigits 10 (k + 1) := by
        simp [Int.repr, Nat.repr, String.toList_append, String.toList_ofList]
      rw [hRepr, List.cons_append]
      have hs : parseNumSign ('-' :: (Nat.toDigits 10 (k + 1) ++ rest)) =
          (true, ['-'], Nat.toDigits 10 (k + 1) ++ rest) := rfl
      rw [hs]
      dsimp only
      rw [parseNumInt_posNat k ['-'] rest hrest]
      dsimp only [Except.bind]
      rw [parseNumFrac_notNumCont _ rest hrest]
      dsimp only [Except.bind]
      rw [parseNumExp_notNumCont _ rest hrest]
      rfl

private theorem dropWhile_digits_spec :
    ∀ (more : List Char) (acc : Nat) (revAcc rest : List Char),
      noLeadingDigit rest = true →
      ∃ p, more = p ++ more.dropWhile isAsciiDigit ∧
        (parseDigitsVal acc revAcc (more ++ rest)).2 =
          (p.reverse ++ revAcc, more.dropWhile isAsciiDigit ++ rest) ∧
        takeDigits revAcc (more ++ rest) =
          (p.reverse ++ revAcc, more.dropWhile isAsciiDigit ++ rest)
  | [], acc, revAcc, rest, hrest => by
      refine ⟨[], rfl, ?_, ?_⟩
      · cases rest with
        | nil => simp [parseDigitsVal]
        | cons c cs =>
            have hc : isAsciiDigit c = false := by simpa [noLeadingDigit] using hrest
            simp [parseDigitsVal, hc]
      · cases rest with
        | nil => simp [takeDigits]
        | cons c cs =>
            have hc : isAsciiDigit c = false := by simpa [noLeadingDigit] using hrest
            simp [takeDigits, hc]
  | c :: ms, acc, revAcc, rest, hrest => by
      by_cases hc : isAsciiDigit c = true
      · simp only [List.dropWhile_cons, hc, ↓reduceIte, List.cons_append, parseDigitsVal, takeDigits]
        obtain ⟨p1, hp1Eq, hp1Parse, _⟩ :=
          dropWhile_digits_spec ms (acc * 10 + (c.toNat - '0'.toNat)) (c :: revAcc) rest hrest
        obtain ⟨p2, hp2Eq, _, hp2Take⟩ := dropWhile_digits_spec ms 0 (c :: revAcc) rest hrest
        have hpSame : p1 = p2 := List.append_cancel_right (hp1Eq.symm.trans hp2Eq)
        subst hpSame
        refine ⟨c :: p1, congrArg (c :: ·) hp1Eq, ?_, ?_⟩
        · simp only [hp1Parse, List.reverse_cons, List.append_assoc, List.singleton_append]
        · simp only [hp2Take, List.reverse_cons, List.append_assoc, List.singleton_append]
      · have hcf : isAsciiDigit c = false := Bool.eq_false_iff.mpr hc
        simp only [List.dropWhile_cons, hcf, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          parseDigitsVal, takeDigits]
        exact ⟨[], rfl, rfl, rfl⟩

private theorem parseNumSign_spec {cs rest : List Char} (hne : cs ≠ []) :
    ∃ (neg : Bool) (pre0 : List Char),
      cs = pre0 ++ validNumSign cs ∧
      parseNumSign (cs ++ rest) = (neg, pre0.reverse, validNumSign cs ++ rest) := by
  cases cs with
  | nil => exact False.elim (hne rfl)
  | cons c tl =>
      by_cases hm : c = '-'
      · subst hm; exact ⟨true, ['-'], rfl, rfl⟩
      · exact ⟨false, [], by simp [validNumSign, hm], by simp [parseNumSign, validNumSign, hm]⟩

private theorem parseNumInt_spec {cs1 cs2 rev0 rest : List Char}
    (hv : validNumInt cs1 = some cs2) (hnd : noLeadingDigit rest = true) :
    ∃ (intV : Nat) (pre1 : List Char),
      cs1 = pre1 ++ cs2 ∧
      parseNumInt rev0 (cs1 ++ rest) = .ok (intV, pre1.reverse ++ rev0, cs2 ++ rest) := by
  cases cs1 with
  | nil => simp [validNumInt] at hv
  | cons c1 tl1 =>
      by_cases hz : c1 = '0'
      · subst hz
        cases tl1 with
        | nil =>
            simp only [validNumInt, Option.some.injEq] at hv
            subst hv
            refine ⟨0, ['0'], rfl, ?_⟩
            cases rest with
            | nil => rfl
            | cons r rs =>
                have hr : isAsciiDigit r = false := by simpa [noLeadingDigit] using hnd
                simp [parseNumInt, hr]
        | cons c2 tl2 =>
            by_cases hd2 : isAsciiDigit c2 = true
            · simp [validNumInt, hd2] at hv
            · have hd2f : isAsciiDigit c2 = false := Bool.eq_false_iff.mpr hd2
              simp only [validNumInt, hd2f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv
              subst hv
              exact ⟨0, ['0'], rfl, by simp [parseNumInt, hd2f]⟩
      · have h19 : ('1' ≤ c1 && c1 ≤ '9') = true := by
          by_cases h : ('1' ≤ c1 && c1 ≤ '9') = true
          · exact h
          · cases tl1 <;> simp [validNumInt, hz, h] at hv
        have hvEq : tl1.dropWhile isAsciiDigit = cs2 := by
          cases tl1 <;> simpa [validNumInt, hz, h19] using hv
        subst hvEq
        obtain ⟨p, hpEq, hpParse, _⟩ :=
          dropWhile_digits_spec tl1 (c1.toNat - '0'.toNat) (c1 :: rev0) rest hnd
        let res := parseDigitsVal (c1.toNat - '0'.toNat) (c1 :: rev0) (tl1 ++ rest)
        refine ⟨res.1, c1 :: p, congrArg (c1 :: ·) hpEq, ?_⟩
        simp only [List.cons_append]
        have hStep : parseNumInt rev0 (c1 :: (tl1 ++ rest)) = .ok (res.1, res.2.1, res.2.2) := by
          cases hmr : tl1 ++ rest <;> simp [parseNumInt, hz, h19, res, hmr]
        rw [hStep]
        have h21 : res.2.1 = (c1 :: p).reverse ++ rev0 := by
          have := congrArg Prod.fst hpParse
          simpa [res, List.reverse_cons, List.append_assoc] using this
        have h22 : res.2.2 = tl1.dropWhile isAsciiDigit ++ rest :=
          congrArg Prod.snd hpParse
        rw [h21, h22]

private theorem parseNumFrac_spec {cs2 cs3 rev1 rest : List Char} {hasFrac : Bool}
    (hv : validNumFrac cs2 = some (hasFrac, cs3)) (hrest : notNumCont rest = true) :
    ∃ pre2 : List Char,
      cs2 = pre2 ++ cs3 ∧
      parseNumFrac rev1 (cs2 ++ rest) = .ok (hasFrac, pre2.reverse ++ rev1, cs3 ++ rest) := by
  have hnd := notNumCont_noDigit hrest
  cases cs2 with
  | nil =>
      simp only [validNumFrac, Option.some.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      exact ⟨[], rfl, parseNumFrac_notNumCont rev1 rest hrest⟩
  | cons c2 tl2 =>
      by_cases hdot : c2 = '.'
      · subst hdot
        cases tl2 with
        | nil => simp [validNumFrac] at hv
        | cons d tl2' =>
            by_cases hd : isAsciiDigit d = true
            · simp only [validNumFrac, hd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hv
              rcases hv with ⟨rfl, rfl⟩
              obtain ⟨p, hpEq, _, hpTake⟩ :=
                dropWhile_digits_spec tl2' 0 (d :: '.' :: rev1) rest hnd
              refine ⟨'.' :: d :: p, congrArg (fun l => '.' :: d :: l) hpEq, ?_⟩
              simp [List.cons_append, parseNumFrac, hd, hpTake, List.reverse_cons,
                List.append_assoc]
            · simp [validNumFrac, hd] at hv
      · have hvEq : (false, c2 :: tl2) = (hasFrac, cs3) := by
          cases tl2 <;> simpa [validNumFrac, hdot] using hv
        injection hvEq with hF hC
        subst hF hC
        refine ⟨[], rfl, ?_⟩
        cases tl2 ++ rest <;> simp [parseNumFrac, hdot]

private theorem parseNumExp_spec {cs3 cs4 rev2 rest : List Char} {hasExp : Bool}
    (hv : validNumExp cs3 = some (hasExp, cs4)) (hrest : notNumCont rest = true) :
    ∃ pre3 : List Char,
      cs3 = pre3 ++ cs4 ∧
      parseNumExp rev2 (cs3 ++ rest) = .ok (hasExp, pre3.reverse ++ rev2, cs4 ++ rest) := by
  have hnd := notNumCont_noDigit hrest
  cases cs3 with
  | nil =>
      simp only [validNumExp, Option.some.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      exact ⟨[], rfl, parseNumExp_notNumCont rev2 rest hrest⟩
  | cons e tl3 =>
      by_cases he : (e == 'e' || e == 'E') = true
      · simp only [validNumExp, he, ↓reduceIte] at hv
        cases tl3 with
        | nil => simp [validNumExpSign] at hv
        | cons s1 ms1 =>
            have ⟨preSign, afterSignRaw, hSignSplit, hSignStep, hSignVal⟩ :
                ∃ (preSign afterSignRaw : List Char),
                  s1 :: ms1 = preSign ++ afterSignRaw ∧
                  parseNumExpSign e rev2 ((s1 :: ms1) ++ rest) =
                    ((e :: preSign).reverse ++ rev2, afterSignRaw ++ rest) ∧
                  validNumExpSign (s1 :: ms1) = afterSignRaw := by
              by_cases hp : s1 = '+'
              · subst hp
                exact ⟨['+'], ms1, rfl, rfl, rfl⟩
              · by_cases hm : s1 = '-'
                · subst hm
                  exact ⟨['-'], ms1, rfl, rfl, rfl⟩
                · exact ⟨[], s1 :: ms1, rfl,
                    by simp [parseNumExpSign, hp, hm],
                    by simp [validNumExpSign, hp, hm]⟩
            rw [hSignVal] at hv
            cases afterSignRaw with
            | nil => simp at hv
            | cons d more =>
                by_cases hd : isAsciiDigit d = true
                · simp only [hd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hv
                  rcases hv with ⟨rfl, rfl⟩
                  obtain ⟨p, hpEq, _, hpTake⟩ :=
                    dropWhile_digits_spec more 0 (d :: ((e :: preSign).reverse ++ rev2)) rest hnd
                  refine ⟨e :: (preSign ++ d :: p), ?_, ?_⟩
                  · rw [hSignSplit, congrArg (d :: ·) hpEq]
                    simp [List.append_assoc]
                  · simp only [List.cons_append, parseNumExp, he, ↓reduceIte]
                    rw [← List.cons_append, hSignStep]
                    simp only [List.cons_append, hd, ↓reduceIte]
                    rw [hpTake]
                    simp [List.reverse_cons, List.reverse_append, List.append_assoc]
                · simp [hd] at hv
      · have hef : (e == 'e' || e == 'E') = false := Bool.eq_false_iff.mpr he
        simp only [validNumExp, hef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        exact ⟨[], rfl, by simp [parseNumExp, hef]⟩

private theorem parseJsonNum_validNumRaw (raw : String) (rest : List Char)
    (hvalid : ValidNumRaw raw = true) (hrest : notNumCont rest = true) :
    parseJsonNum (raw.toList ++ rest) = .ok (.numRaw raw, rest) := by
  unfold ValidNumRaw validNumRawChars at hvalid
  have hne : raw.toList ≠ [] := by
    intro hnil; rw [hnil] at hvalid; simp [validNumSign, validNumInt] at hvalid
  obtain ⟨neg, pre0, hSplit0, hStep0⟩ := parseNumSign_spec (rest := rest) hne
  cases hInt : validNumInt (validNumSign raw.toList) with
  | none => simp [hInt] at hvalid
  | some cs2 =>
      rw [hInt] at hvalid
      dsimp only at hvalid
      cases hFrac : validNumFrac cs2 with
      | none => simp [hFrac] at hvalid
      | some pFrac =>
          rcases pFrac with ⟨hasFrac, cs3⟩
          rw [hFrac] at hvalid
          dsimp only at hvalid
          cases hExp : validNumExp cs3 with
          | none => simp [hExp] at hvalid
          | some pExp =>
              rcases pExp with ⟨hasExp, cs4⟩
              rw [hExp] at hvalid
              cases cs4 with
              | cons _ _ => simp at hvalid
              | nil =>
                  dsimp only at hvalid
                  obtain ⟨intV, pre1, hSplit1, hStep1⟩ :=
                    parseNumInt_spec (rev0 := pre0.reverse) hInt (notNumCont_noDigit hrest)
                  obtain ⟨pre2, hSplit2, hStep2⟩ :=
                    parseNumFrac_spec (rev1 := pre1.reverse ++ pre0.reverse) hFrac hrest
                  obtain ⟨pre3, hSplit3, hStep3⟩ :=
                    parseNumExp_spec (rev2 := pre2.reverse ++ (pre1.reverse ++ pre0.reverse))
                      hExp hrest
                  unfold parseJsonNum
                  rw [hStep0]
                  dsimp only
                  rw [hStep1]
                  dsimp only [Except.bind]
                  rw [hStep2]
                  dsimp only [Except.bind]
                  rw [hStep3]
                  dsimp only [Except.bind]
                  simp only [hvalid, ↓reduceIte, List.nil_append]
                  have hRev : (pre3.reverse ++ (pre2.reverse ++ (pre1.reverse ++ pre0.reverse))).reverse =
                      raw.toList := by
                    rw [hSplit0, hSplit1, hSplit2, hSplit3, List.append_nil]
                    simp [List.reverse_append, List.reverse_reverse, List.append_assoc]
                  rw [hRev, String.ofList_toList]

private theorem skipWs_nonWs {c : Char} {cs : List Char} (h : isJsonWs c = false) :
    skipWs (c :: cs) = c :: cs := by
  simp [skipWs, h]

private theorem validNumRaw_head {raw : String} (h : ValidNumRaw raw = true) :
    ∃ c cs, raw.toList = c :: cs ∧ (c == '-' || isAsciiDigit c) = true := by
  unfold ValidNumRaw validNumRawChars at h
  cases hcs : raw.toList with
  | nil => simp [hcs, validNumSign, validNumInt] at h
  | cons c cs =>
      refine ⟨c, cs, rfl, ?_⟩
      by_cases hm : c = '-'
      · subst hm; rfl
      · by_cases hz : c = '0'
        · subst hz; rfl
        · have hSign : validNumSign (c :: cs) = c :: cs := by simp [validNumSign, hm]
          rw [hcs, hSign] at h
          have h19 : ('1' ≤ c && c ≤ '9') = true := by
            by_cases h1 : ('1' ≤ c && c ≤ '9') = true
            · exact h1
            · have hNone : validNumInt (c :: cs) = none := by
                cases cs <;> simp [validNumInt, hz, h1]
              simp [hNone] at h
          simp only [Bool.or_eq_true]
          exact Or.inr (isAsciiDigit_of_19 h19)

private theorem int_repr_head (n : Int) :
    ∃ c cs, (toString n).toList = c :: cs ∧ (c == '-' || isAsciiDigit c) = true := by
  change ∃ c cs, (Int.repr n).toList = c :: cs ∧ (c == '-' || isAsciiDigit c) = true
  cases n with
  | ofNat m =>
      cases m with
      | zero => exact ⟨'0', [], rfl, rfl⟩
      | succ k =>
          have hRepr : (Int.repr (Int.ofNat (k + 1))).toList = Nat.toDigits 10 (k + 1) := by
            simp [Int.repr, Nat.repr, String.toList_ofList]
          rw [hRepr]
          unfold Nat.toDigits
          obtain ⟨c, cs, hEq, h19⟩ := toDigitsCore_pos_head (k + 2) (k + 1) [] (by omega) (by omega)
          refine ⟨c, cs, hEq, ?_⟩
          simp only [Bool.or_eq_true]
          exact Or.inr (isAsciiDigit_of_19 h19)
  | negSucc k =>
      have hRepr : (Int.repr (Int.negSucc k)).toList = '-' :: Nat.toDigits 10 (k + 1) := by
        simp [Int.repr, Nat.repr, String.toList_append, String.toList_ofList]
      exact ⟨'-', Nat.toDigits 10 (k + 1), hRepr, rfl⟩

private theorem numHead_props {c : Char} (h : (c == '-' || isAsciiDigit c) = true) :
    isJsonWs c = false ∧ c ≠ ']' ∧ c ≠ '}' ∧
    c ≠ '"' ∧ c ≠ '[' ∧ c ≠ '{' ∧ c ≠ 't' ∧ c ≠ 'f' ∧ c ≠ 'n' := by
  simp only [Bool.or_eq_true, beq_iff_eq, isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨h0, h9⟩
  · decide
  · have hc0 : (48 : Nat) ≤ c.toNat := h0
    have hc9 : c.toNat ≤ 57 := h9
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [isJsonWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (intro heq; subst heq; simp at hc0 hc9)
    · intro heq; subst heq; simp at hc0 hc9
    · intro heq; subst heq; simp at hc0 hc9
    · intro heq; subst heq; simp at hc0 hc9
    · intro heq; subst heq; simp at hc0 hc9
    · intro heq; subst heq; simp at hc0 hc9
    · intro heq; subst heq; simp at hc0 hc9
    · intro heq; subst heq; simp at hc0 hc9
    · intro heq; subst heq; simp at hc0 hc9

private theorem parseJsonVal_numHead (strFuel fuel : Nat) (c : Char) (more : List Char)
    (hNum : (c == '-' || isAsciiDigit c) = true) :
    parseJsonVal strFuel (fuel + 1) (c :: more) = parseJsonNum (c :: more) := by
  obtain ⟨hws, _, _, hq, hl, hb, ht, hf, hn⟩ := numHead_props hNum
  rw [parseJsonVal, skipWs_nonWs hws]
  split
  · contradiction
  · rename_i r heq; injection heq with hc _; exact False.elim (hq hc)
  · rename_i r heq; injection heq with hc _; exact False.elim (hl hc)
  · rename_i r heq; injection heq with hc _; exact False.elim (hb hc)
  · rename_i r heq; injection heq with hc _; exact False.elim (ht hc)
  · rename_i r heq; injection heq with hc _; exact False.elim (hf hc)
  · rename_i r heq; injection heq with hc _; exact False.elim (hn hc)
  · rename_i c1 r _ _ _ _ _ _ heq
    injection heq with hc hr
    subst hc hr
    simp only [hNum, ↓reduceIte]

private theorem render_head_nonWs {v : JsonVal} (hwf : v.wf = true) :
    ∃ c cs, v.render.toList = c :: cs ∧ isJsonWs c = false ∧ c ≠ ']' := by
  cases v with
  | null => exact ⟨'n', ['u', 'l', 'l'], rfl, rfl, by decide⟩
  | bool b =>
      cases b with
      | false => exact ⟨'f', ['a', 'l', 's', 'e'], rfl, rfl, by decide⟩
      | true => exact ⟨'t', ['r', 'u', 'e'], rfl, rfl, by decide⟩
  | int n =>
      obtain ⟨c, cs, hEq, hNum⟩ := int_repr_head n
      have hp := numHead_props hNum
      exact ⟨c, cs, hEq, hp.1, hp.2.1⟩
  | numRaw raw =>
      obtain ⟨c, cs, hEq, hNum⟩ := validNumRaw_head hwf
      have hp := numHead_props hNum
      exact ⟨c, cs, hEq, hp.1, hp.2.1⟩
  | str s =>
      have h : (jsonStr s).toList = '"' :: ((jsonEscape s).toList ++ ['"']) := by
        simp [jsonStr, String.toList_append]
      exact ⟨'"', (jsonEscape s).toList ++ ['"'], h, rfl, by decide⟩
  | arr xs =>
      have h : ("[" ++ JsonVal.renderList xs ++ "]").toList =
          '[' :: ((JsonVal.renderList xs).toList ++ [']']) := by
        simp [String.toList_append]
      exact ⟨'[', (JsonVal.renderList xs).toList ++ [']'], h, rfl, by decide⟩
  | obj fs =>
      have h : ("{" ++ JsonVal.renderFields fs ++ "}").toList =
          '{' :: ((JsonVal.renderFields fs).toList ++ ['}']) := by
        simp [String.toList_append]
      exact ⟨'{', (JsonVal.renderFields fs).toList ++ ['}'], h, rfl, by decide⟩

mutual
  private theorem minFuelList_le_renderList_len :
      ∀ (xs : List JsonVal),
        JsonVal.wfList xs = true →
        (xs ≠ [] → xs.length - 1 + JsonVal.minFuelList xs ≤ (JsonVal.renderList xs).toList.length)
    | [], _, hne => False.elim (hne rfl)
    | [x], hwf, _ => by
        rw [JsonVal.wfList, JsonVal.wfList, Bool.and_true] at hwf
        simp only [JsonVal.renderList, JsonVal.minFuelList, List.length_singleton, Nat.sub_self,
          Nat.zero_add, Nat.add_zero]
        exact minFuel_le_render_len x hwf
    | x :: y :: ys, hwf, _ => by
        rw [JsonVal.wfList, Bool.and_eq_true] at hwf
        have hx := minFuel_le_render_len x hwf.1
        have hys := minFuelList_le_renderList_len (y :: ys) hwf.2 (by simp)
        rw [JsonVal.minFuelList]
        simp only [JsonVal.renderList, String.toList_append, List.length_append]
        have hComma : ("," : String).toList.length = 1 := rfl
        rw [hComma]
        have hLen : (x :: y :: ys).length = (y :: ys).length + 1 := rfl
        have hNe0 : 1 ≤ (y :: ys).length := by simp
        omega

  private theorem minFuelFields_le_renderFields_len :
      ∀ (fs : List (String × JsonVal)),
        JsonVal.wfFields fs = true →
        (fs ≠ [] → fs.length - 1 + JsonVal.minFuelFields fs ≤ (JsonVal.renderFields fs).toList.length)
    | [], _, hne => False.elim (hne rfl)
    | [(k, v)], hwf, _ => by
        rw [JsonVal.wfFields, JsonVal.wfFields, Bool.and_true] at hwf
        have hv := minFuel_le_render_len v hwf
        simp only [JsonVal.renderFields, jsonStr, String.toList_append, List.length_append,
          JsonVal.minFuelFields, List.length_singleton, Nat.sub_self, Nat.zero_add, Nat.add_zero]
        omega
    | (k, v) :: kv2 :: kvs, hwf, _ => by
        rw [JsonVal.wfFields, Bool.and_eq_true] at hwf
        have hv := minFuel_le_render_len v hwf.1
        have hkvs := minFuelFields_le_renderFields_len (kv2 :: kvs) hwf.2 (by simp)
        rw [JsonVal.minFuelFields]
        simp only [JsonVal.renderFields, jsonStr, String.toList_append, List.length_append]
        have hColon : (":" : String).toList.length = 1 := rfl
        have hComma : ("," : String).toList.length = 1 := rfl
        rw [hColon, hComma]
        have hLen : ((k, v) :: kv2 :: kvs).length = (kv2 :: kvs).length + 1 := rfl
        have hNe0 : 1 ≤ (kv2 :: kvs).length := by simp
        omega

  theorem minFuel_le_render_len :
      ∀ (v : JsonVal), v.wf = true → v.minFuel ≤ v.render.toList.length
    | .null, _ => by decide
    | .bool b, _ => by cases b <;> decide
    | .int n, _ => by
        obtain ⟨c, cs, hEq, _⟩ := int_repr_head n
        simp only [JsonVal.minFuel, JsonVal.render, hEq, List.length_cons]
        omega
    | .numRaw raw, hwf => by
        obtain ⟨c, cs, hEq, _⟩ := validNumRaw_head hwf
        simp only [JsonVal.minFuel, JsonVal.render, hEq, List.length_cons]
        omega
    | .str s, _ => by
        simp only [JsonVal.minFuel, JsonVal.render, jsonStr, String.toList_append, List.length_append]
        have hq : ("\"" : String).toList.length = 1 := rfl
        rw [hq]
        omega
    | .arr [], _ => by decide
    | .arr (x :: xs), hwf => by
        have h := minFuelList_le_renderList_len (x :: xs) hwf (by simp)
        simp only [JsonVal.minFuel, JsonVal.render, String.toList_append, List.length_append]
        have hb1 : ("[" : String).toList.length = 1 := rfl
        have hb2 : ("]" : String).toList.length = 1 := rfl
        rw [hb1, hb2]
        have hNe0 : 1 ≤ (x :: xs).length := by simp
        omega
    | .obj [], _ => by decide
    | .obj (kv :: kvs), hwf => by
        have h := minFuelFields_le_renderFields_len (kv :: kvs) hwf (by simp)
        simp only [JsonVal.minFuel, JsonVal.render, String.toList_append, List.length_append]
        have hb1 : ("{" : String).toList.length = 1 := rfl
        have hb2 : ("}" : String).toList.length = 1 := rfl
        rw [hb1, hb2]
        have hNe0 : 1 ≤ (kv :: kvs).length := by simp
        omega
end

mutual
  private theorem parseJsonArr_renderList :
      ∀ (xs : List JsonVal) (strFuel valFuel arrFuel : Nat) (acc : List JsonVal) (rest : List Char),
        xs ≠ [] →
        JsonVal.wfList xs = true →
        (JsonVal.renderList xs).toList.length < strFuel →
        JsonVal.minFuelList xs ≤ valFuel →
        xs.length ≤ arrFuel →
        parseJsonVal.parseJsonArr strFuel valFuel arrFuel acc
          ((JsonVal.renderList xs).toList ++ ']' :: rest) =
          .ok (.arr (acc.reverse ++ xs), rest)
    | [], _, _, _, _, _, hne, _, _, _, _ => False.elim (hne rfl)
    | [x], strFuel, valFuel, 0, _, _, _, _, _, _, harr =>
        False.elim (by simp at harr)
    | [x], strFuel, valFuel, arrFuel + 1, acc, rest, _, hwf, hstr, hval, _ => by
        rw [JsonVal.wfList, JsonVal.wfList, Bool.and_true] at hwf
        rw [JsonVal.minFuelList, JsonVal.minFuelList, Nat.add_zero] at hval
        simp only [JsonVal.renderList] at hstr ⊢
        rw [parseJsonVal.parseJsonArr]
        have hx := parseJsonVal_render x strFuel valFuel (']' :: rest) hwf hstr hval rfl
        rw [hx]
        dsimp only [bind, Except.bind]
        rw [skipWs_nonWs (by decide)]
        simp [List.reverse_cons]
    | x :: y :: ys, strFuel, valFuel, 0, _, _, _, _, _, _, harr =>
        False.elim (by simp at harr)
    | x :: y :: ys, strFuel, valFuel, arrFuel + 1, acc, rest, _, hwf, hstr, hval, harr => by
        rw [JsonVal.wfList, Bool.and_eq_true] at hwf
        rw [JsonVal.minFuelList] at hval
        have harr' : (y :: ys).length ≤ arrFuel := by
          have : (y :: ys).length + 1 ≤ arrFuel + 1 := harr
          omega
        simp only [JsonVal.renderList, String.toList_append, List.length_append, List.append_assoc] at hstr ⊢
        have hCommaList : ("," : String).toList = [','] := rfl
        rw [hCommaList, List.singleton_append]
        rw [parseJsonVal.parseJsonArr]
        have hx := parseJsonVal_render x strFuel valFuel
          (',' :: ((JsonVal.renderList (y :: ys)).toList ++ ']' :: rest))
          hwf.1 (by omega) (by omega) rfl
        rw [hx]
        dsimp only [bind, Except.bind]
        rw [skipWs_nonWs (by decide)]
        simp only []
        have ih := parseJsonArr_renderList (y :: ys) strFuel valFuel arrFuel (x :: acc) rest
          (by simp) hwf.2 (by omega) (by omega) harr'
        rw [ih]
        simp [List.reverse_cons, List.append_assoc]

  private theorem parseJsonObj_renderFields :
      ∀ (fs : List (String × JsonVal)) (strFuel valFuel objFuel : Nat)
        (acc : List (String × JsonVal)) (rest : List Char),
        fs ≠ [] →
        JsonVal.wfFields fs = true →
        (JsonVal.renderFields fs).toList.length < strFuel →
        JsonVal.minFuelFields fs ≤ valFuel →
        fs.length ≤ objFuel →
        parseJsonVal.parseJsonObj strFuel valFuel objFuel acc
          ((JsonVal.renderFields fs).toList ++ '}' :: rest) =
          .ok (.obj (acc.reverse ++ fs), rest)
    | [], _, _, _, _, _, hne, _, _, _, _ => False.elim (hne rfl)
    | [(k, v)], strFuel, valFuel, 0, _, _, _, _, _, _, hobj =>
        False.elim (by simp at hobj)
    | [(k, v)], strFuel, valFuel, objFuel + 1, acc, rest, _, hwf, hstr, hval, _ => by
        rw [JsonVal.wfFields, JsonVal.wfFields, Bool.and_true] at hwf
        rw [JsonVal.minFuelFields, JsonVal.minFuelFields, Nat.add_zero] at hval
        simp only [JsonVal.renderFields, jsonStr, String.toList_append, List.length_append,
          List.append_assoc] at hstr ⊢
        have hq : ("\"" : String).toList = ['"'] := rfl
        have hc : (":" : String).toList = [':'] := rfl
        rw [hq] at hstr ⊢
        rw [hc] at hstr ⊢
        simp only [List.singleton_append, List.length_cons] at hstr ⊢
        rw [parseJsonVal.parseJsonObj, skipWs_nonWs (by decide)]
        simp only []
        have hk := parseJsonStrChars_jsonEscape k strFuel (':' :: (v.render.toList ++ '}' :: rest))
          (by omega)
        rw [hk]
        dsimp only [bind, Except.bind]
        rw [skipWs_nonWs (by decide)]
        simp only []
        have hv := parseJsonVal_render v strFuel valFuel ('}' :: rest) hwf (by omega) hval rfl
        rw [hv]
        dsimp only [bind, Except.bind]
        rw [skipWs_nonWs (by decide)]
        simp [List.reverse_cons]
    | (k, v) :: kv2 :: kvs, strFuel, valFuel, 0, _, _, _, _, _, _, hobj =>
        False.elim (by simp at hobj)
    | (k, v) :: kv2 :: kvs, strFuel, valFuel, objFuel + 1, acc, rest, _, hwf, hstr, hval, hobj => by
        rw [JsonVal.wfFields, Bool.and_eq_true] at hwf
        rw [JsonVal.minFuelFields] at hval
        have hobj' : (kv2 :: kvs).length ≤ objFuel := by
          have : (kv2 :: kvs).length + 1 ≤ objFuel + 1 := hobj
          omega
        simp only [JsonVal.renderFields, jsonStr, String.toList_append, List.length_append,
          List.append_assoc] at hstr ⊢
        have hq : ("\"" : String).toList = ['"'] := rfl
        have hc : (":" : String).toList = [':'] := rfl
        have hm : ("," : String).toList = [','] := rfl
        rw [hq] at hstr ⊢
        rw [hc] at hstr ⊢
        rw [hm] at hstr ⊢
        simp only [List.singleton_append, List.length_cons] at hstr ⊢
        rw [parseJsonVal.parseJsonObj, skipWs_nonWs (by decide)]
        simp only []
        have hk := parseJsonStrChars_jsonEscape k strFuel
          (':' :: (v.render.toList ++ ',' :: ((JsonVal.renderFields (kv2 :: kvs)).toList ++ '}' :: rest)))
          (by omega)
        rw [hk]
        dsimp only [bind, Except.bind]
        rw [skipWs_nonWs (by decide)]
        simp only []
        have hv := parseJsonVal_render v strFuel valFuel
          (',' :: ((JsonVal.renderFields (kv2 :: kvs)).toList ++ '}' :: rest))
          hwf.1 (by omega) (by omega) rfl
        rw [hv]
        dsimp only [bind, Except.bind]
        rw [skipWs_nonWs (by decide)]
        simp only []
        have ih := parseJsonObj_renderFields (kv2 :: kvs) strFuel valFuel objFuel ((k, v) :: acc) rest
          (by simp) hwf.2 (by omega) (by omega) hobj'
        rw [ih]
        simp [List.reverse_cons, List.append_assoc]

  private theorem parseJsonVal_render :
      ∀ (v : JsonVal) (strFuel fuel : Nat) (rest : List Char),
        v.wf = true →
        v.render.toList.length < strFuel →
        v.minFuel ≤ fuel →
        notNumCont rest = true →
        parseJsonVal strFuel fuel (v.render.toList ++ rest) = .ok (v, rest)
    | v, _, 0, _, _, _, hfuel, _ => by
        cases v <;> simp [JsonVal.minFuel] at hfuel
    | .null, strFuel, fuel + 1, rest, _, _, _, _ => by
        have h : (JsonVal.null.render).toList = ['n', 'u', 'l', 'l'] := rfl
        rw [h, List.cons_append, parseJsonVal, skipWs_nonWs (by decide)]
        rfl
    | .bool true, strFuel, fuel + 1, rest, _, _, _, _ => by
        have h : ((JsonVal.bool true).render).toList = ['t', 'r', 'u', 'e'] := rfl
        rw [h, List.cons_append, parseJsonVal, skipWs_nonWs (by decide)]
        rfl
    | .bool false, strFuel, fuel + 1, rest, _, _, _, _ => by
        have h : ((JsonVal.bool false).render).toList = ['f', 'a', 'l', 's', 'e'] := rfl
        rw [h, List.cons_append, parseJsonVal, skipWs_nonWs (by decide)]
        rfl
    | .int n, strFuel, fuel + 1, rest, _, _, _, hrest => by
        simp only [JsonVal.render]
        obtain ⟨c, cs, hEq, hNum⟩ := int_repr_head n
        have hIn : (toString n).toList ++ rest = c :: (cs ++ rest) := by
          rw [hEq, List.cons_append]
        rw [hIn, parseJsonVal_numHead strFuel fuel c (cs ++ rest) hNum, ← hIn]
        exact parseJsonNum_int n rest hrest
    | .numRaw raw, strFuel, fuel + 1, rest, hwf, _, _, hrest => by
        simp only [JsonVal.render]
        obtain ⟨c, cs, hEq, hNum⟩ := validNumRaw_head hwf
        have hIn : raw.toList ++ rest = c :: (cs ++ rest) := by
          rw [hEq, List.cons_append]
        rw [hIn, parseJsonVal_numHead strFuel fuel c (cs ++ rest) hNum, ← hIn]
        exact parseJsonNum_validNumRaw raw rest hwf hrest
    | .str s, strFuel, fuel + 1, rest, _, hstr, _, _ => by
        simp only [JsonVal.render, jsonStr, String.toList_append, List.length_append,
          List.append_assoc] at hstr ⊢
        have hq : ("\"" : String).toList = ['"'] := rfl
        rw [hq] at hstr ⊢
        simp only [List.singleton_append, List.length_cons] at hstr ⊢
        rw [parseJsonVal, skipWs_nonWs (by decide)]
        simp only []
        rw [parseJsonStrChars_jsonEscape s strFuel rest (by omega)]
        rfl
    | .arr [], strFuel, fuel + 1, rest, _, _, _, _ => by
        have h : ((JsonVal.arr []).render).toList = ['[', ']'] := rfl
        rw [h, List.cons_append, List.singleton_append, parseJsonVal,
          skipWs_nonWs (by decide)]
        simp only []
        rw [skipWs_nonWs (by decide)]
        rfl
    | .arr (x :: xs), strFuel, fuel + 1, rest, hwf, hstr, hfuel, _ => by
        rw [JsonVal.wf, JsonVal.wfList, Bool.and_eq_true] at hwf
        rw [JsonVal.minFuel] at hfuel
        have hlenX : (x :: xs).length = xs.length + 1 := rfl
        simp only [JsonVal.render, String.toList_append, List.length_append, List.append_assoc] at hstr ⊢
        have hb1 : ("[" : String).toList = ['['] := rfl
        have hb2 : ("]" : String).toList = [']'] := rfl
        rw [hb1, hb2] at hstr ⊢
        simp only [List.singleton_append, List.length_cons] at hstr ⊢
        rw [parseJsonVal, skipWs_nonWs (by decide)]
        simp only []
        obtain ⟨ch, chs, hHeadX, hwsX, hneBrX⟩ := render_head_nonWs hwf.1
        have hListHead : ∃ tail, (JsonVal.renderList (x :: xs)).toList = ch :: tail := by
          cases xs with
          | nil => exact ⟨chs, hHeadX⟩
          | cons y ys =>
              simp only [JsonVal.renderList, String.toList_append, hHeadX, List.cons_append]
              exact ⟨_, rfl⟩
        obtain ⟨tail, hTail⟩ := hListHead
        have hSkipInner :
            skipWs ((JsonVal.renderList (x :: xs)).toList ++ ']' :: rest) =
              ch :: (tail ++ ']' :: rest) := by
          rw [hTail, List.cons_append, skipWs_nonWs hwsX]
        rw [hSkipInner]
        have hBranch :
            (match ch :: (tail ++ ']' :: rest) with
             | ']' :: rem => Except.ok (JsonVal.arr [], rem)
             | cs1 => parseJsonVal.parseJsonArr strFuel fuel fuel [] cs1) =
            parseJsonVal.parseJsonArr strFuel fuel fuel [] (ch :: (tail ++ ']' :: rest)) := by
          simp [hneBrX]
        rw [hBranch]
        have hRestore : ch :: (tail ++ ']' :: rest) =
            (JsonVal.renderList (x :: xs)).toList ++ ']' :: rest := by
          rw [hTail, List.cons_append]
        rw [hRestore]
        have hwfAll : JsonVal.wfList (x :: xs) = true := by
          rw [JsonVal.wfList, Bool.and_eq_true]; exact hwf
        have hArr := parseJsonArr_renderList (x :: xs) strFuel fuel fuel [] rest
          (by simp) hwfAll (by omega) (by omega) (by omega)
        simpa using hArr
    | .obj [], strFuel, fuel + 1, rest, _, _, _, _ => by
        have h : ((JsonVal.obj []).render).toList = ['{', '}'] := rfl
        rw [h, List.cons_append, List.singleton_append, parseJsonVal,
          skipWs_nonWs (by decide)]
        simp only []
        rw [skipWs_nonWs (by decide)]
        rfl
    | .obj ((k, v) :: kvs), strFuel, fuel + 1, rest, hwf, hstr, hfuel, _ => by
        rw [JsonVal.wf] at hwf
        rw [JsonVal.minFuel] at hfuel
        have hlenK : ((k, v) :: kvs).length = kvs.length + 1 := rfl
        simp only [JsonVal.render, String.toList_append, List.length_append, List.append_assoc] at hstr ⊢
        have hb1 : ("{" : String).toList = ['{'] := rfl
        have hb2 : ("}" : String).toList = ['}'] := rfl
        rw [hb1, hb2] at hstr ⊢
        simp only [List.singleton_append, List.length_cons] at hstr ⊢
        rw [parseJsonVal, skipWs_nonWs (by decide)]
        simp only []
        have hListHead : ∃ tail, (JsonVal.renderFields ((k, v) :: kvs)).toList = '"' :: tail := by
          cases kvs with
          | nil =>
              simp only [JsonVal.renderFields, jsonStr, String.toList_append, List.append_assoc]
              exact ⟨_, rfl⟩
          | cons kv2 kvs' =>
              simp only [JsonVal.renderFields, jsonStr, String.toList_append, List.append_assoc]
              exact ⟨_, rfl⟩
        obtain ⟨tail, hTail⟩ := hListHead
        have hSkipInner :
            skipWs ((JsonVal.renderFields ((k, v) :: kvs)).toList ++ '}' :: rest) =
              '"' :: (tail ++ '}' :: rest) := by
          rw [hTail, List.cons_append, skipWs_nonWs (by decide)]
        rw [hSkipInner]
        have hBranch :
            (match '"' :: (tail ++ '}' :: rest) with
             | '}' :: rem => Except.ok (JsonVal.obj [], rem)
             | cs1 => parseJsonVal.parseJsonObj strFuel fuel fuel [] cs1) =
            parseJsonVal.parseJsonObj strFuel fuel fuel [] ('"' :: (tail ++ '}' :: rest)) := rfl
        rw [hBranch]
        have hRestore : '"' :: (tail ++ '}' :: rest) =
            (JsonVal.renderFields ((k, v) :: kvs)).toList ++ '}' :: rest := by
          rw [hTail, List.cons_append]
        rw [hRestore]
        have hObj := parseJsonObj_renderFields ((k, v) :: kvs) strFuel fuel fuel [] rest
          (by simp) hwf (by omega) (by omega) (by omega)
        simpa using hObj
end

/-- `parseJson` is a left inverse to `JsonVal.render` on every well-formed `JsonVal`
    once `maxItems ≥ v.minFuel` (issue #139). -/
theorem parseJson_render (v : JsonVal) (maxItems : Nat)
    (hwf : v.wf = true) (hfuel : v.minFuel ≤ maxItems) :
    parseJson v.render maxItems = .ok v := by
  unfold parseJson
  dsimp only
  have hMinLen := minFuel_le_render_len v hwf
  have hVal := parseJsonVal_render v (v.render.toList.length + 1)
    (max 64 (min maxItems (v.render.toList.length + 1 + 63))) []
    hwf (by omega) (by omega) rfl
  rw [List.append_nil] at hVal
  rw [hVal]
  rfl

end Feijoa.CLI
