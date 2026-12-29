/-!
# Standalone Verified Extraction Runtime (`Feijoa/Extract/Runtime.lean`)

Zero-import runtime definitions shared verbatim between:
1. Verified proofs in `Feijoa.Extract.CoreIR` (`natFoldHost_zero`/`succ`, `natFoldFunHost_eq`,
   `listFoldHost_nil`/`cons`, `IRExpr.eval`, `eval_optCase`, `eval_optNat`) and
   `Feijoa.Extract.Codec` (`decodeJsonChars_encodeJsonChars`,
   `decodeArgsChars_encodeArgsChars`).
2. Standalone zero-import Lean emission in `Feijoa.Extract.EmitLean`
   (`standaloneRuntimePrelude := include_str "Runtime.lean"`), whose emitted `main`
   is one call to `exportedMain` (section 4).
3. `feijoa extract --run`, whose `CLI.evalExtracted` calls `runExportedChars`, the
   pure step of `exportedMain` (`Feijoa.Extract.RunExported` states what it returns).

Keeping this module import-free eliminates manual string duplication in
`EmitLean.lean` by construction: every theorem proved in `CoreIR` and `Codec`
targets the exact source text embedded into standalone extracted binaries.
All definitions stay strictly total and, except the `IO` wrapper `exportedMain`
(whose `String` operations carry Lean's UTF-8 `Classical.choice`, ADR-05, and about
which no theorem is stated), within `[propext, Quot.sound]`.
-/

namespace Feijoa.Extract

/-! ## 1. `CoreIR` Types, Observable `DataTy` & Multi-Argument Host Interface -/

/-- Typed `CoreIR` types for Fragments `F1`–`F6b` (no `PathP`, no `Empty`, no cubical primitives). -/
inductive IRTy where
  | unit
  | bool
  | nat
  | pair (A B : IRTy)
  | sum (A B : IRTy)
  | list (A : IRTy)
  | arr (A B : IRTy)
  deriving DecidableEq, Repr

/-- Lean runtime type denoted by an `IRTy`. -/
@[reducible] def IRTy.denote : IRTy → Type
  | .unit => Unit
  | .bool => Bool
  | .nat => Nat
  | .pair A B => A.denote × B.denote
  | .sum A B => Sum A.denote B.denote
  | .list A => List A.denote
  | .arr A B => A.denote → B.denote

/-- Observable first-order data types allowed at the export boundary. -/
inductive DataTy where
  | unit
  | bool
  | nat
  | pair (A B : DataTy)
  | sum (A B : DataTy)
  | list (A : DataTy)
  deriving DecidableEq, Repr

/-- Embedding of `DataTy` into `IRTy`. -/
@[reducible] def DataTy.toIR : DataTy → IRTy
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .pair A.toIR B.toIR
  | .sum A B => .sum A.toIR B.toIR
  | .list A => .list A.toIR

/-- Lean runtime host type for an observable `DataTy` (definitionally `D.toIR.denote`). -/
abbrev HostTy (D : DataTy) : Type := D.toIR.denote

/-- Observable export signature: zero or more curried `DataTy` inputs and one `DataTy` output. -/
structure ExportSig where
  inputs : List DataTy
  output : DataTy
  deriving DecidableEq, Repr

/-- `CoreIR` function type corresponding to an `ExportSig`. -/
@[reducible] def ExportSig.toIRTy (es : ExportSig) : IRTy :=
  es.inputs.foldr (fun D acc => .arr D.toIR acc) es.output.toIR

/-- Heterogeneous tuple of Lean host arguments matching a list of input `DataTy`s. -/
@[reducible] def HostArgs : List DataTy → Type
  | [] => Unit
  | D :: rest => HostTy D × HostArgs rest

/-- Apply a Lean function of type `(ExportSig.toIRTy es).denote` to `HostArgs es.inputs`. -/
def evalArgs : ∀ (ins : List DataTy) (out : DataTy),
    (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR).denote →
    HostArgs ins → HostTy out
  | [], _, v, () => v
  | _ :: rest, out, f, (h, hs) => evalArgs rest out (f h) hs

/-! ## 2. Tail-Recursive Structural Fold Combinators -/

/-- Tail-recursive forward natural-number fold (`O(1)` stack in compiled C). -/
def natFoldLoop {α : Type} (s : Nat → α → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | rem + 1, k, acc => natFoldLoop s rem (k + 1) (s k acc)

/-- Structural natural-number recursion combinator for `CoreIR` & emitted Lean code. -/
def natFoldHost {α : Type} (z : α) (s : Nat → α → α) (n : Nat) : α :=
  natFoldLoop s n 0 z

/-- `natFoldHost` for a fold whose value is a function: start at `n` and go down, calling the recursive
    result only where the step calls it. `natFoldHost` starts at `0` and has to build all `n` functions,
    one inside the other, before the first call. This one holds one at a time when each step ends with
    the recursive call, and stops as soon as a step does not make it. -/
@[specialize] def natFoldFunHost {α β : Type} (z : α → β) (s : Nat → (α → β) → α → β) : Nat → α → β
  | 0, a => z a
  | k + 1, a => s k (natFoldFunHost z s k) a

/-- Tail-recursive list suffix reversal (`O(n)` time, `O(1)` stack in compiled C). -/
def revSuffixes {α : Type} : List α → List (α × List α) → List (α × List α)
  | [], acc => acc
  | h :: t, acc => revSuffixes t ((h, t) :: acc)

/-- Tail-recursive paramorphic list fold loop (`O(1)` stack in compiled C). -/
def listFoldLoop {α β : Type} (c : α → List α → β → β) : List (α × List α) → β → β
  | [], acc => acc
  | (h, t) :: rest, acc => listFoldLoop c rest (c h t acc)

/-- Structural paramorphic list recursion combinator for `CoreIR` & emitted Lean code. -/
def listFoldHost {α β : Type} (z : β) (c : α → List α → β → β) (xs : List α) : β :=
  listFoldLoop c (revSuffixes xs []) z

/-! ## 3. Structured JSON Boundary Codec (`List Char`) -/

inductive CodecErr where
  | expectedNull
  | expectedBool
  | expectedNat
  | expectedLBracket
  | expectedComma
  | expectedRBracket
  | expectedLBrace
  | expectedSumTag
  | expectedColon
  | expectedRBrace
  | trailingInput
  deriving DecidableEq, Repr

def CodecErr.render : CodecErr → String
  | .expectedNull     => "expected JSON 'null'"
  | .expectedBool     => "expected JSON boolean ('true' or 'false')"
  | .expectedNat      => "expected JSON natural number"
  | .expectedLBracket => "expected '['"
  | .expectedComma    => "expected ','"
  | .expectedRBracket => "expected ']'"
  | .expectedLBrace   => "expected '{'"
  | .expectedSumTag   => "expected '\"inl\"' or '\"inr\"' tag"
  | .expectedColon    => "expected ':'"
  | .expectedRBrace   => "expected '}'"
  | .trailingInput    => "unexpected trailing characters after JSON value"

def digitToChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

def charToDigit (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | _ => none

/-- Tail-recursive, structurally terminating decimal encoder (MSB-first). -/
def encodeNatAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      let c := digitToChar (n % 10)
      if n < 10 then c :: acc
      else encodeNatAux fuel (n / 10) (c :: acc)

def encodeNatChars (n : Nat) : List Char :=
  encodeNatAux (n + 1) n []

def decodeNatAcc (acc : Nat) : List Char → Option (Nat × List Char)
  | [] => some (acc, [])
  | c :: cs =>
      match charToDigit c with
      | some d => decodeNatAcc (acc * 10 + d) cs
      | none => some (acc, c :: cs)

/-- Strict RFC 8259 §6 unsigned decimal integer parser: accepts `0` (not followed
    by another digit) or `[1-9][0-9]*`, rejecting leading zeros such as `00` or `03`. -/
def decodeNatPrefix : List Char → Option (Nat × List Char)
  | [] => none
  | '0' :: cs =>
      match cs with
      | c2 :: _ =>
          match charToDigit c2 with
          | some _ => none
          | none => some (0, cs)
      | [] => some (0, [])
  | c :: cs =>
      match charToDigit c with
      | some d => decodeNatAcc d cs
      | none => none

def isWs : Char → Bool
  | ' ' | '\t' | '\n' | '\r' => true
  | _ => false

def skipSpaces : List Char → List Char
  | [] => []
  | c :: cs => if isWs c then skipSpaces cs else c :: cs

def expectChars : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | p :: ps, c :: cs => if p = c then expectChars ps cs else none
  | _ :: _, [] => none

def encodeJsonListAux {α : Type} (enc : α → List Char) : List α → List Char
  | [] => []
  | [x] => enc x
  | x :: y :: xs => enc x ++ ',' :: encodeJsonListAux enc (y :: xs)

def encodeJsonChars : (D : DataTy) → HostTy D → List Char
  | .unit, () => ['n', 'u', 'l', 'l']
  | .bool, true => ['t', 'r', 'u', 'e']
  | .bool, false => ['f', 'a', 'l', 's', 'e']
  | .nat, n => encodeNatChars n
  | .pair A B, (a, b) =>
      '[' :: encodeJsonChars A a ++ (',' :: encodeJsonChars B b ++ [']'])
  | .sum A _, .inl a =>
      ['{', '"', 'i', 'n', 'l', '"', ':'] ++ encodeJsonChars A a ++ ['}']
  | .sum _ B, .inr b =>
      ['{', '"', 'i', 'n', 'r', '"', ':'] ++ encodeJsonChars B b ++ ['}']
  | .list A, xs =>
      '[' :: encodeJsonListAux (encodeJsonChars A) xs ++ [']']

def decodeJsonListTail {α : Type}
    (decElem : List Char → Except CodecErr (α × List Char)) :
    Nat → List Char → List α → Except CodecErr (List α × List Char)
  | 0, _, _ => .error .expectedRBracket
  | fuel + 1, cs, acc =>
      let cs' := skipSpaces cs
      match expectChars [']'] cs' with
      | some rest => .ok (acc.reverse, rest)
      | none =>
          match expectChars [','] cs' with
          | none => .error .expectedRBracket
          | some cs1 => do
              let (v, cs2) ← decElem cs1
              decodeJsonListTail decElem fuel cs2 (v :: acc)

def decodeJsonPrefixAux (listFuel : Nat) : (D : DataTy) → List Char → Except CodecErr (HostTy D × List Char)
  | .unit, cs =>
      match expectChars ['n', 'u', 'l', 'l'] (skipSpaces cs) with
      | some rest => .ok ((), rest)
      | none => .error .expectedNull
  | .bool, cs =>
      let cs' := skipSpaces cs
      match expectChars ['t', 'r', 'u', 'e'] cs' with
      | some rest => .ok (true, rest)
      | none =>
          match expectChars ['f', 'a', 'l', 's', 'e'] cs' with
          | some rest => .ok (false, rest)
          | none => .error .expectedBool
  | .nat, cs =>
      match decodeNatPrefix (skipSpaces cs) with
      | some (n, rest) => .ok (n, rest)
      | none => .error .expectedNat
  | .pair A B, cs =>
      match expectChars ['['] (skipSpaces cs) with
      | none => .error .expectedLBracket
      | some cs1 => do
          let (a, cs2) ← decodeJsonPrefixAux listFuel A cs1
          match expectChars [','] (skipSpaces cs2) with
          | none => .error .expectedComma
          | some cs3 => do
              let (b, cs4) ← decodeJsonPrefixAux listFuel B cs3
              match expectChars [']'] (skipSpaces cs4) with
              | none => .error .expectedRBracket
              | some cs5 => .ok ((a, b), cs5)
  | .sum A B, cs =>
      match expectChars ['{'] (skipSpaces cs) with
      | none => .error .expectedLBrace
      | some cs1 =>
          let cs1' := skipSpaces cs1
          match expectChars ['"', 'i', 'n', 'l', '"'] cs1' with
          | some cs2 =>
              match expectChars [':'] (skipSpaces cs2) with
              | none => .error .expectedColon
              | some cs3 => do
                  let (a, cs4) ← decodeJsonPrefixAux listFuel A cs3
                  match expectChars ['}'] (skipSpaces cs4) with
                  | none => .error .expectedRBrace
                  | some cs5 => .ok (.inl a, cs5)
          | none =>
              match expectChars ['"', 'i', 'n', 'r', '"'] cs1' with
              | some cs2 =>
                  match expectChars [':'] (skipSpaces cs2) with
                  | none => .error .expectedColon
                  | some cs3 => do
                      let (b, cs4) ← decodeJsonPrefixAux listFuel B cs3
                      match expectChars ['}'] (skipSpaces cs4) with
                      | none => .error .expectedRBrace
                      | some cs5 => .ok (.inr b, cs5)
              | none => .error .expectedSumTag
  | .list A, cs =>
      match expectChars ['['] (skipSpaces cs) with
      | none => .error .expectedLBracket
      | some cs1 =>
          let cs1' := skipSpaces cs1
          match expectChars [']'] cs1' with
          | some rest => .ok ([], rest)
          | none => do
              let (v, cs2) ← decodeJsonPrefixAux listFuel A cs1'
              decodeJsonListTail (decodeJsonPrefixAux listFuel A) listFuel cs2 [v]

def decodeJsonPrefix (D : DataTy) (cs : List Char) : Except CodecErr (HostTy D × List Char) :=
  decodeJsonPrefixAux (cs.length + 1) D cs

def decodeJsonChars (D : DataTy) (cs : List Char) : Except CodecErr (HostTy D) := do
  let (v, rest) ← decodeJsonPrefixAux (cs.length + 1) D cs
  match skipSpaces rest with
  | [] => .ok v
  | _ => .error .trailingInput

def encodeArgsInner : (ins : List DataTy) → HostArgs ins → List Char
  | [], () => []
  | [D], (v, ()) => encodeJsonChars D v
  | D :: D2 :: ds, (v, vs) =>
      encodeJsonChars D v ++ ',' :: encodeArgsInner (D2 :: ds) vs

def encodeArgsChars (ins : List DataTy) (vs : HostArgs ins) : List Char :=
  '[' :: encodeArgsInner ins vs ++ [']']

def decodeArgsInnerAux (listFuel : Nat) : (ins : List DataTy) → List Char → Except CodecErr (HostArgs ins × List Char)
  | [], cs => .ok ((), cs)
  | [D], cs => do
      let (v, rest) ← decodeJsonPrefixAux listFuel D cs
      .ok ((v, ()), rest)
  | D :: D2 :: ds, cs => do
      let (v, cs1) ← decodeJsonPrefixAux listFuel D cs
      match expectChars [','] (skipSpaces cs1) with
      | none => .error .expectedComma
      | some cs2 => do
          let (vs, cs3) ← decodeArgsInnerAux listFuel (D2 :: ds) cs2
          .ok ((v, vs), cs3)

def decodeArgsInner (ins : List DataTy) (cs : List Char) : Except CodecErr (HostArgs ins × List Char) :=
  decodeArgsInnerAux (cs.length + 1) ins cs

def decodeArgsChars (ins : List DataTy) (cs : List Char) : Except CodecErr (HostArgs ins) :=
  match expectChars ['['] (skipSpaces cs) with
  | none => .error .expectedLBracket
  | some cs1 => do
      let (vs, cs2) ← decodeArgsInnerAux (cs.length + 1) ins cs1
      match expectChars [']'] (skipSpaces cs2) with
      | none => .error .expectedRBracket
      | some cs3 =>
          match skipSpaces cs3 with
          | [] => .ok vs
          | _ => .error .trailingInput

/-! ## 4. The Wrapper Every Extracted Program Runs (native-tcb route B2, issue #411) -/

/-- The pure part of an extracted program's `main`: decode `input` as the arguments of `es`,
    apply `f` to them with `evalArgs`, and encode the result. `feijoa extract --run` calls it
    through `CLI.evalExtracted` with `f := prog.ir.eval ()`, and every emitted `main` calls it
    through `exportedMain` with `f := exported`, so the two paths share one definition. -/
def runExportedChars (es : ExportSig) (f : es.toIRTy.denote) (input : List Char) :
    Except CodecErr (List Char) :=
  match decodeArgsChars es.inputs input with
  | .error e => .error e
  | .ok vals => .ok (encodeJsonChars es.output (evalArgs es.inputs es.output f vals))

/-- The `main` of an extracted program, whose emitted `main` is one call to this function:
    read the JSON arguments from the single command-line argument or, with none, from standard
    input; run `runExportedChars`; print the result and return `0`, or report the error and
    return `1` (a read or decode error) or `2` (more than one argument). Only the `IO` here is
    unproved; the pure step is `runExportedChars`. -/
def exportedMain (es : ExportSig) (f : es.toIRTy.denote) (args : List String) : IO UInt32 := do
  let inputStr ← match args with
    | [s] => pure s
    | [] => do
        try
          let stdin ← IO.getStdin
          stdin.readToEnd
        catch e =>
          IO.eprintln s!"feijoa-extracted: input error: {e}"
          return 1
    | _ => do
        IO.eprintln "usage: <extracted> [json-args]"
        return 2
  match runExportedChars es f inputStr.toList with
  | .error err =>
      IO.eprintln s!"feijoa-extracted: decode error: {err.render}"
      return 1
  | .ok out =>
      IO.println (String.ofList out)
      return 0

end Feijoa.Extract
