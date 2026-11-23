import Feijoa.Extract.CoreIR

namespace Feijoa.Extract

/-!
# Verified Total JSON Boundary Codec (`Feijoa/Extract/Codec.lean`)

Provides a total, constructive JSON encoder and decoder over `List Char` for
every observable `DataTy` (`Unit`, `Bool`, `Nat`, `Pair`, `Sum`, `List`) and for
multi-argument `ExportSig` argument lists (`HostArgs`), together with
unbounded round-trip theorems proved strictly within `[propext, Quot.sound]`:

- `decodeJsonChars_encodeJsonChars`
- `decodeArgsChars_encodeArgsChars`

## Canonical JSON Wire Format

- `Unit`      ↔ `null`
- `Bool`      ↔ `true` | `false`
- `Nat`       ↔ non-negative decimal integer (`0`, `42`, `500001`, …)
- `Pair A B`  ↔ `[<a>,<b>]`
- `Sum A B`   ↔ `{"inl":<a>}` | `{"inr":<b>}`
- `List A`    ↔ `[<a₁>,...,<aₖ>]` (`[]` for empty list)
- `HostArgs`  ↔ `[<a₁>,...,<aₖ>]` (`[]` for 0-argument exports)
-/

/-! ## 1. Structured Codec Errors -/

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

/-! ## 2. Decimal Natural Number Codec -/

def digitToChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

def charToDigit (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | _ => none

theorem charToDigit_digitToChar (d : Nat) (hd : d < 10) :
    charToDigit (digitToChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | d + 10 => omega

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

/-- Delimiter condition: the remaining input does not begin with a decimal digit. -/
def NotDigitHead : List Char → Prop
  | [] => True
  | c :: _ => charToDigit c = none

private theorem decodeNatAcc_append (acc : Nat) (ds rest : List Char)
    (hnone : NotDigitHead rest) :
    ∀ k, decodeNatAcc acc ds = some (k, []) →
      decodeNatAcc acc (ds ++ rest) = some (k, rest) := by
  induction ds generalizing acc with
  | nil =>
      intro k hk
      simp only [decodeNatAcc, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, _⟩ := hk
      cases rest with
      | nil => rfl
      | cons c cs =>
          simp only [NotDigitHead] at hnone
          simp [decodeNatAcc, hnone]
  | cons c cs ih =>
      intro k hk
      simp only [List.cons_append, decodeNatAcc] at hk ⊢
      cases hd : charToDigit c with
      | none => simp [hd] at hk
      | some d =>
          simp only [hd] at hk ⊢
          exact ih (acc * 10 + d) k hk

private theorem encodeNatAux_nonempty : ∀ (fuel n : Nat) (acc : List Char),
    fuel > n → ∃ c cs, encodeNatAux fuel n acc = c :: cs ∧ charToDigit c ≠ none
  | 0, n, _, h => False.elim (Nat.not_lt_zero n h)
  | fuel + 1, n, acc, h => by
      simp only [encodeNatAux]
      by_cases hlt : n < 10
      · simp only [hlt, ↓reduceIte]
        refine ⟨digitToChar (n % 10), acc, rfl, ?_⟩
        rw [charToDigit_digitToChar (n % 10) (Nat.mod_lt n (by decide))]
        intro hc; cases hc
      · simp only [hlt, ↓reduceIte]
        exact encodeNatAux_nonempty fuel (n / 10) (digitToChar (n % 10) :: acc) (by omega)

private theorem decodeNatAcc_encodeNatAux (fuel n : Nat) (acc : List Char)
    (hfuel : fuel > n) (init : Nat) :
    decodeNatAcc init (encodeNatAux fuel n acc) =
      decodeNatAcc (init * 10 ^ ((encodeNatAux fuel n []).length) + n) acc := by
  induction fuel generalizing n acc init with
  | zero => exact False.elim (Nat.not_lt_zero n hfuel)
  | succ fuel ih =>
      simp only [encodeNatAux]
      by_cases hlt : n < 10
      · simp only [hlt, ↓reduceIte]
        have hmod : n % 10 = n := Nat.mod_eq_of_lt hlt
        simp only [List.length_singleton, Nat.pow_one, decodeNatAcc, hmod,
          charToDigit_digitToChar n hlt]
      · simp only [hlt, ↓reduceIte]
        have hlt_div : n / 10 < fuel := by omega
        have hlen : (encodeNatAux fuel (n / 10) [digitToChar (n % 10)]).length =
            (encodeNatAux fuel (n / 10) []).length + 1 := by
          have gen : ∀ (f m : Nat) (a b : List Char), f > m →
              (encodeNatAux f m (a ++ b)).length = (encodeNatAux f m a).length + b.length := by
            intro f
            induction f with
            | zero => intro m _ _ hm; exact False.elim (Nat.not_lt_zero m hm)
            | succ f ihf =>
                intro m a b hm
                simp only [encodeNatAux]
                by_cases hmlt : m < 10
                · simp only [hmlt, ↓reduceIte, List.length_cons, List.length_append]
                  omega
                · simp only [hmlt, ↓reduceIte]
                  exact ihf (m / 10) (digitToChar (m % 10) :: a) b (by omega)
          have := gen fuel (n / 10) [] [digitToChar (n % 10)] hlt_div
          simpa using this
        rw [ih (n / 10) (digitToChar (n % 10) :: acc) hlt_div init]
        simp only [decodeNatAcc, charToDigit_digitToChar (n % 10) (Nat.mod_lt n (by decide))]
        rw [hlen, Nat.pow_succ]
        congr 1
        have hdiv : (n / 10) * 10 + n % 10 = n := by omega
        calc (init * 10 ^ (encodeNatAux fuel (n / 10) []).length + n / 10) * 10 + n % 10
            = init * (10 ^ (encodeNatAux fuel (n / 10) []).length * 10) + ((n / 10) * 10 + n % 10) := by
                rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          _ = init * (10 ^ (encodeNatAux fuel (n / 10) []).length * 10) + n := by rw [hdiv]

private theorem encodeNatAux_pos_head_ne_zero : ∀ (fuel n : Nat) (acc : List Char),
    fuel > n → n > 0 →
    ∃ c cs, encodeNatAux fuel n acc = c :: cs ∧ charToDigit c ≠ none ∧ c ≠ '0'
  | 0, n, _, h, _ => False.elim (Nat.not_lt_zero n h)
  | fuel + 1, n, acc, h, hpos => by
      simp only [encodeNatAux]
      by_cases hlt : n < 10
      · simp only [hlt, ↓reduceIte]
        have hmod : n % 10 = n := Nat.mod_eq_of_lt hlt
        refine ⟨digitToChar n, acc, by rw [hmod], ?_, ?_⟩
        · rw [charToDigit_digitToChar n hlt]; intro hc; cases hc
        · match n, hpos, hlt with
          | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _
          | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ => decide
          | 0, h0, _ => omega
          | n + 10, _, h10 => omega
      · simp only [hlt, ↓reduceIte]
        exact encodeNatAux_pos_head_ne_zero fuel (n / 10) (digitToChar (n % 10) :: acc)
          (by omega) (by omega)

theorem decodeNatPrefix_encodeNatChars (n : Nat) (rest : List Char)
    (hnone : NotDigitHead rest) :
    decodeNatPrefix (encodeNatChars n ++ rest) = some (n, rest) := by
  cases n with
  | zero =>
      change decodeNatPrefix ('0' :: rest) = some (0, rest)
      cases rest with
      | nil => rfl
      | cons c2 cs2 =>
          simp only [NotDigitHead] at hnone
          simp only [decodeNatPrefix, hnone]
  | succ k =>
      have hacc : decodeNatAcc 0 (encodeNatChars (k + 1)) = some (k + 1, []) := by
        unfold encodeNatChars
        rw [decodeNatAcc_encodeNatAux (k + 2) (k + 1) [] (Nat.lt_succ_self (k + 1)) 0]
        simp [decodeNatAcc]
      have hne := encodeNatAux_pos_head_ne_zero (k + 2) (k + 1) [] (Nat.lt_succ_self (k + 1))
        (Nat.succ_pos k)
      rcases hne with ⟨c, cs, hEq, hdig, hne0⟩
      have hfull := decodeNatAcc_append 0 (encodeNatChars (k + 1)) rest hnone (k + 1) hacc
      unfold encodeNatChars at hfull ⊢
      rw [hEq] at hfull ⊢
      simp only [List.cons_append, decodeNatAcc] at hfull ⊢
      have hpref : decodeNatPrefix (c :: (cs ++ rest)) =
          match charToDigit c with | some d => decodeNatAcc d (cs ++ rest) | none => none := by
        unfold decodeNatPrefix
        split
        · contradiction
        · rename_i heq; cases heq; exact False.elim (hne0 rfl)
        · rename_i heq; cases heq; rfl
      rw [hpref]
      cases hc : charToDigit c with
      | none => exact absurd hc hdig
      | some d =>
          simp only [hc, Nat.zero_mul, Nat.zero_add] at hfull ⊢
          exact hfull

/-! ## 3. Whitespace & Exact-Token Helpers -/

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

theorem expectChars_append (p rest : List Char) :
    expectChars p (p ++ rest) = some rest := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.cons_append, expectChars, ↓reduceIte]
      exact ih

private theorem isWs_digit_false (c : Char) (h : charToDigit c ≠ none) : isWs c = false := by
  cases hws : isWs c with
  | false => rfl
  | true =>
      exfalso
      unfold isWs at hws
      split at hws
      · exact h rfl
      · exact h rfl
      · exact h rfl
      · exact h rfl
      · cases hws

private theorem skipSpaces_encodeNatChars (n : Nat) (rest : List Char) :
    skipSpaces (encodeNatChars n ++ rest) = encodeNatChars n ++ rest := by
  rcases encodeNatAux_nonempty (n + 1) n [] (Nat.lt_succ_self n) with ⟨c, cs, hEq, hdig⟩
  unfold encodeNatChars
  rw [hEq]
  simp only [List.cons_append, skipSpaces, isWs_digit_false c hdig, Bool.false_eq_true, ↓reduceIte]

/-! ## 4. Total JSON Encoder & Decoder for `DataTy` -/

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

def decodeJsonPrefix : (D : DataTy) → List Char → Except CodecErr (HostTy D × List Char)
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
          let (a, cs2) ← decodeJsonPrefix A cs1
          match expectChars [','] (skipSpaces cs2) with
          | none => .error .expectedComma
          | some cs3 => do
              let (b, cs4) ← decodeJsonPrefix B cs3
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
                  let (a, cs4) ← decodeJsonPrefix A cs3
                  match expectChars ['}'] (skipSpaces cs4) with
                  | none => .error .expectedRBrace
                  | some cs5 => .ok (.inl a, cs5)
          | none =>
              match expectChars ['"', 'i', 'n', 'r', '"'] cs1' with
              | some cs2 =>
                  match expectChars [':'] (skipSpaces cs2) with
                  | none => .error .expectedColon
                  | some cs3 => do
                      let (b, cs4) ← decodeJsonPrefix B cs3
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
              let (v, cs2) ← decodeJsonPrefix A cs1'
              decodeJsonListTail (decodeJsonPrefix A) (cs2.length + 1) cs2 [v]

def decodeJsonChars (D : DataTy) (cs : List Char) : Except CodecErr (HostTy D) := do
  let (v, rest) ← decodeJsonPrefix D cs
  match skipSpaces rest with
  | [] => .ok v
  | _ => .error .trailingInput

private theorem encodeJsonChars_head_safe :
    ∀ (D : DataTy) (v : HostTy D),
      ∃ c cs, encodeJsonChars D v = c :: cs ∧ isWs c = false ∧ c ≠ ']'
  | .unit, () => ⟨'n', ['u', 'l', 'l'], rfl, rfl, by decide⟩
  | .bool, true => ⟨'t', ['r', 'u', 'e'], rfl, rfl, by decide⟩
  | .bool, false => ⟨'f', ['a', 'l', 's', 'e'], rfl, rfl, by decide⟩
  | .nat, n => by
      rcases encodeNatAux_nonempty (n + 1) n [] (Nat.lt_succ_self n) with ⟨c, cs, hEq, hdig⟩
      refine ⟨c, cs, hEq, isWs_digit_false c hdig, ?_⟩
      intro hbr; subst hbr; exact hdig rfl
  | .pair A B, (a, b) =>
      ⟨'[', encodeJsonChars A a ++ (',' :: encodeJsonChars B b ++ [']']), rfl, rfl, by decide⟩
  | .sum A _, .inl a =>
      ⟨'{', ['"', 'i', 'n', 'l', '"', ':'] ++ encodeJsonChars A a ++ ['}'], rfl, rfl, by decide⟩
  | .sum _ B, .inr b =>
      ⟨'{', ['"', 'i', 'n', 'r', '"', ':'] ++ encodeJsonChars B b ++ ['}'], rfl, rfl, by decide⟩
  | .list A, xs =>
      ⟨'[', encodeJsonListAux (encodeJsonChars A) xs ++ [']'], rfl, rfl, by decide⟩

private theorem encodeJsonListAux_len_ge {α : Type} (enc : α → List Char)
    (hne : ∀ a, (enc a).length ≥ 1) :
    ∀ (xs : List α), (encodeJsonListAux enc xs).length ≥ xs.length
  | [] => Nat.le_refl 0
  | [x] => hne x
  | x :: y :: xs => by
      simp only [encodeJsonListAux, List.length_append, List.length_cons]
      have h1 := hne x
      have h2 := encodeJsonListAux_len_ge enc hne (y :: xs)
      simp only [List.length_cons] at h2
      omega

private theorem decodeJsonListTail_encode (A : DataTy)
    (ihA : ∀ (v : HostTy A) (rest : List Char),
      NotDigitHead rest → decodeJsonPrefix A (encodeJsonChars A v ++ rest) = .ok (v, rest)) :
    ∀ (xs : List (HostTy A)) (fuel : Nat) (acc : List (HostTy A)) (rest : List Char),
      fuel > xs.length →
      decodeJsonListTail (decodeJsonPrefix A) fuel
        (match xs with
         | [] => ']' :: rest
         | _ :: _ => ',' :: encodeJsonListAux (encodeJsonChars A) xs ++ ']' :: rest)
        acc = .ok (acc.reverse ++ xs, rest)
  | [], 0, _, _, h => False.elim (Nat.not_lt_zero 0 h)
  | [], _ + 1, acc, rest, _ => by
      simp [decodeJsonListTail, skipSpaces, isWs, expectChars]
  | [x], 0, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | [x], 1, _, _, h => by simp at h
  | [x], fuel + 2, acc, rest, _ => by
      simp only [encodeJsonListAux, List.cons_append]
      change (do
        let (v, cs2) ← decodeJsonPrefix A (encodeJsonChars A x ++ ']' :: rest)
        decodeJsonListTail (decodeJsonPrefix A) (fuel + 1) cs2 (v :: acc)) =
        Except.ok (acc.reverse ++ [x], rest)
      simp only [bind, Except.bind, ihA x (']' :: rest) rfl]
      change Except.ok ((x :: acc).reverse, rest) = Except.ok (acc.reverse ++ [x], rest)
      simp only [List.reverse_cons]
  | x :: y :: ys, 0, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | x :: y :: ys, fuel + 1, acc, rest, h => by
      simp only [encodeJsonListAux, List.cons_append, List.append_assoc]
      change (do
        let (v, cs2) ← decodeJsonPrefix A (encodeJsonChars A x ++
            (',' :: (encodeJsonListAux (encodeJsonChars A) (y :: ys) ++ ']' :: rest)))
        decodeJsonListTail (decodeJsonPrefix A) fuel cs2 (v :: acc)) =
        Except.ok (acc.reverse ++ x :: y :: ys, rest)
      simp only [bind, Except.bind,
        ihA x (',' :: (encodeJsonListAux (encodeJsonChars A) (y :: ys) ++ ']' :: rest)) rfl]
      have hfuel : fuel > (y :: ys).length := by simp only [List.length_cons] at h ⊢; omega
      have ih := decodeJsonListTail_encode A ihA (y :: ys) fuel (x :: acc) rest hfuel
      simpa only [List.cons_append, List.nil_append, List.reverse_cons, List.append_assoc,
        List.singleton_append] using ih

theorem decodeJsonPrefix_encodeJsonChars :
    ∀ (D : DataTy) (v : HostTy D) (rest : List Char),
      NotDigitHead rest →
      decodeJsonPrefix D (encodeJsonChars D v ++ rest) = .ok (v, rest)
  | .unit, (), rest, _ => rfl
  | .bool, true, rest, _ => rfl
  | .bool, false, rest, _ => rfl
  | .nat, n, rest, hrest => by
      simp only [encodeJsonChars, decodeJsonPrefix]
      rw [skipSpaces_encodeNatChars, decodeNatPrefix_encodeNatChars n rest hrest]
  | .pair A B, (a, b), rest, _ => by
      simp only [encodeJsonChars, List.cons_append, List.nil_append, List.append_assoc, decodeJsonPrefix]
      have hws1 : skipSpaces ('[' :: (encodeJsonChars A a ++ ',' :: (encodeJsonChars B b ++ ']' :: rest))) =
          '[' :: (encodeJsonChars A a ++ ',' :: (encodeJsonChars B b ++ ']' :: rest)) := rfl
      rw [hws1]
      have he1 : expectChars ['['] ('[' :: (encodeJsonChars A a ++ ',' :: (encodeJsonChars B b ++ ']' :: rest))) =
          some (encodeJsonChars A a ++ ',' :: (encodeJsonChars B b ++ ']' :: rest)) := rfl
      rw [he1]
      have ihA := decodeJsonPrefix_encodeJsonChars A a (',' :: (encodeJsonChars B b ++ ']' :: rest)) rfl
      simp only [bind, Except.bind, ihA]
      have hws2 : skipSpaces (',' :: (encodeJsonChars B b ++ ']' :: rest)) =
          ',' :: (encodeJsonChars B b ++ ']' :: rest) := rfl
      rw [hws2]
      have he2 : expectChars [','] (',' :: (encodeJsonChars B b ++ ']' :: rest)) =
          some (encodeJsonChars B b ++ ']' :: rest) := rfl
      rw [he2]
      have ihB := decodeJsonPrefix_encodeJsonChars B b (']' :: rest) rfl
      simp only [ihB]
      rfl
  | .sum A B, .inl a, rest, _ => by
      simp only [encodeJsonChars, List.cons_append, List.nil_append, List.append_assoc, decodeJsonPrefix]
      have ihA := decodeJsonPrefix_encodeJsonChars A a ('}' :: rest) rfl
      change (do
        let (a', cs4) ← decodeJsonPrefix A (encodeJsonChars A a ++ '}' :: rest)
        match expectChars ['}'] (skipSpaces cs4) with
        | none => .error .expectedRBrace
        | some cs5 => .ok ((Sum.inl a' : HostTy A ⊕ HostTy B), cs5)) =
        .ok ((Sum.inl a : HostTy A ⊕ HostTy B), rest)
      simp only [bind, Except.bind, ihA]
      rfl
  | .sum A B, .inr b, rest, _ => by
      simp only [encodeJsonChars, List.cons_append, List.nil_append, List.append_assoc, decodeJsonPrefix]
      have ihB := decodeJsonPrefix_encodeJsonChars B b ('}' :: rest) rfl
      change (do
        let (b', cs4) ← decodeJsonPrefix B (encodeJsonChars B b ++ '}' :: rest)
        match expectChars ['}'] (skipSpaces cs4) with
        | none => .error .expectedRBrace
        | some cs5 => .ok ((Sum.inr b' : HostTy A ⊕ HostTy B), cs5)) =
        .ok ((Sum.inr b : HostTy A ⊕ HostTy B), rest)
      simp only [bind, Except.bind, ihB]
      rfl
  | .list A, [], rest, _ => rfl
  | .list A, x :: xs, rest, _ => by
      have hne : ∀ a : HostTy A, (encodeJsonChars A a).length ≥ 1 := fun a => by
        rcases encodeJsonChars_head_safe A a with ⟨_, _, hEq, _, _⟩
        rw [hEq]; exact Nat.succ_le_succ (Nat.zero_le _)
      rcases encodeJsonChars_head_safe A x with ⟨c, cs0, hHead, hWs, hNe⟩
      have hNe' : ¬ (']' = c) := fun h => hNe h.symm
      cases xs with
      | nil =>
          simp only [encodeJsonChars, encodeJsonListAux, List.cons_append, List.nil_append,
            List.append_assoc]
          have hskip1 : skipSpaces (encodeJsonChars A x ++ ']' :: rest) =
              encodeJsonChars A x ++ ']' :: rest := by
            rw [hHead]; simp [skipSpaces, hWs]
          have hexp1 : expectChars [']'] (encodeJsonChars A x ++ ']' :: rest) = none := by
            rw [hHead]; simp [expectChars, hNe']
          change (match expectChars [']'] (skipSpaces (encodeJsonChars A x ++ ']' :: rest)) with
            | some rest' => Except.ok (([] : List (HostTy A)), rest')
            | none => do
                let (v, cs2) ← decodeJsonPrefix A (skipSpaces (encodeJsonChars A x ++ ']' :: rest))
                decodeJsonListTail (decodeJsonPrefix A) (cs2.length + 1) cs2 [v]) =
            Except.ok ([x], rest)
          rw [hskip1, hexp1]
          simp only [bind, Except.bind, decodeJsonPrefix_encodeJsonChars A x (']' :: rest) rfl]
          have htail := decodeJsonListTail_encode A (decodeJsonPrefix_encodeJsonChars A) []
            ((']' :: rest).length + 1) [x] rest (Nat.succ_pos _)
          simpa using htail
      | cons y ys =>
          let tail := ',' :: (encodeJsonListAux (encodeJsonChars A) (y :: ys) ++ ']' :: rest)
          simp only [encodeJsonChars, encodeJsonListAux, List.cons_append, List.nil_append,
            List.append_assoc]
          have hskip1 : skipSpaces (encodeJsonChars A x ++ tail) = encodeJsonChars A x ++ tail := by
            rw [hHead]; simp [skipSpaces, hWs]
          have hexp1 : expectChars [']'] (encodeJsonChars A x ++ tail) = none := by
            rw [hHead]; simp [expectChars, hNe']
          have hnotd : NotDigitHead tail := rfl
          have hlen : tail.length + 1 > (y :: ys).length := by
            have hge := encodeJsonListAux_len_ge (encodeJsonChars A) hne (y :: ys)
            simp only [tail, List.length_cons, List.length_append] at hge ⊢
            omega
          change (match expectChars [']'] (skipSpaces (encodeJsonChars A x ++ tail)) with
            | some rest' => Except.ok (([] : List (HostTy A)), rest')
            | none => do
                let (v, cs2) ← decodeJsonPrefix A (skipSpaces (encodeJsonChars A x ++ tail))
                decodeJsonListTail (decodeJsonPrefix A) (cs2.length + 1) cs2 [v]) =
            Except.ok (x :: y :: ys, rest)
          rw [hskip1, hexp1]
          simp only [bind, Except.bind, decodeJsonPrefix_encodeJsonChars A x tail hnotd]
          have htail := decodeJsonListTail_encode A (decodeJsonPrefix_encodeJsonChars A) (y :: ys)
            (tail.length + 1) [x] rest hlen
          simpa only [tail, List.cons_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append] using htail

/-- **Verified JSON Codec Round-Trip (All 6 `DataTy`s, Unbounded Inputs):**
    Strictly constructive (`[propext, Quot.sound]`). -/
theorem decodeJsonChars_encodeJsonChars (D : DataTy) (v : HostTy D) :
    decodeJsonChars D (encodeJsonChars D v) = .ok v := by
  unfold decodeJsonChars
  have h := decodeJsonPrefix_encodeJsonChars D v [] trivial
  rw [List.append_nil] at h
  simp only [bind, Except.bind, h]
  rfl

/-! ## 5. Multi-Argument JSON Codec (`HostArgs`) -/

def encodeArgsInner : (ins : List DataTy) → HostArgs ins → List Char
  | [], () => []
  | [D], (v, ()) => encodeJsonChars D v
  | D :: D2 :: ds, (v, vs) =>
      encodeJsonChars D v ++ ',' :: encodeArgsInner (D2 :: ds) vs

def encodeArgsChars (ins : List DataTy) (vs : HostArgs ins) : List Char :=
  '[' :: encodeArgsInner ins vs ++ [']']

def decodeArgsInner : (ins : List DataTy) → List Char → Except CodecErr (HostArgs ins × List Char)
  | [], cs => .ok ((), cs)
  | [D], cs => do
      let (v, rest) ← decodeJsonPrefix D cs
      .ok ((v, ()), rest)
  | D :: D2 :: ds, cs => do
      let (v, cs1) ← decodeJsonPrefix D cs
      match expectChars [','] (skipSpaces cs1) with
      | none => .error .expectedComma
      | some cs2 => do
          let (vs, cs3) ← decodeArgsInner (D2 :: ds) cs2
          .ok ((v, vs), cs3)

def decodeArgsChars (ins : List DataTy) (cs : List Char) : Except CodecErr (HostArgs ins) :=
  match expectChars ['['] (skipSpaces cs) with
  | none => .error .expectedLBracket
  | some cs1 => do
      let (vs, cs2) ← decodeArgsInner ins cs1
      match expectChars [']'] (skipSpaces cs2) with
      | none => .error .expectedRBracket
      | some cs3 =>
          match skipSpaces cs3 with
          | [] => .ok vs
          | _ => .error .trailingInput

theorem decodeArgsInner_encodeArgsInner :
    ∀ (ins : List DataTy) (vs : HostArgs ins) (rest : List Char),
      NotDigitHead rest →
      decodeArgsInner ins (encodeArgsInner ins vs ++ rest) = .ok (vs, rest)
  | [], (), rest, _ => rfl
  | [D], (v, ()), rest, hrest => by
      simp only [encodeArgsInner, decodeArgsInner, bind, Except.bind]
      rw [decodeJsonPrefix_encodeJsonChars D v rest hrest]
  | D :: D2 :: ds, (v, vs), rest, hrest => by
      simp only [encodeArgsInner, List.append_assoc, List.cons_append, decodeArgsInner,
        bind, Except.bind]
      rw [decodeJsonPrefix_encodeJsonChars D v (',' :: (encodeArgsInner (D2 :: ds) vs ++ rest)) rfl]
      dsimp only
      have hws : skipSpaces (',' :: (encodeArgsInner (D2 :: ds) vs ++ rest)) =
          ',' :: (encodeArgsInner (D2 :: ds) vs ++ rest) := rfl
      rw [hws]
      have he : expectChars [','] (',' :: (encodeArgsInner (D2 :: ds) vs ++ rest)) =
          some (encodeArgsInner (D2 :: ds) vs ++ rest) := rfl
      rw [he]
      dsimp only
      rw [decodeArgsInner_encodeArgsInner (D2 :: ds) vs rest hrest]

/-- **Verified Multi-Argument JSON Codec Round-Trip (Unbounded Inputs):**
    Strictly constructive (`[propext, Quot.sound]`). -/
theorem decodeArgsChars_encodeArgsChars (ins : List DataTy) (vs : HostArgs ins) :
    decodeArgsChars ins (encodeArgsChars ins vs) = .ok vs := by
  unfold decodeArgsChars encodeArgsChars
  simp only [List.cons_append]
  have hws : skipSpaces ('[' :: (encodeArgsInner ins vs ++ [']'])) =
      '[' :: (encodeArgsInner ins vs ++ [']']) := rfl
  rw [hws]
  have he : expectChars ['['] ('[' :: (encodeArgsInner ins vs ++ [']'])) =
      some (encodeArgsInner ins vs ++ [']']) := rfl
  rw [he]
  simp only [bind, Except.bind]
  rw [decodeArgsInner_encodeArgsInner ins vs [']'] rfl]
  rfl

end Feijoa.Extract
