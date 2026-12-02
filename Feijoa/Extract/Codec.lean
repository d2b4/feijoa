import Feijoa.Extract.Runtime

namespace Feijoa.Extract

/-!
# Verified Total JSON Boundary Codec Proofs (`Feijoa/Extract/Codec.lean`)

Proves unbounded round-trip theorems strictly within `[propext, Quot.sound]`
directly about the zero-import JSON encoder and decoder in
`Feijoa.Extract.Runtime` (the exact source file embedded verbatim into
standalone extracted executables by `Feijoa.Extract.EmitLean`):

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

/-! ## 1. Decimal Natural Number Codec Proofs -/

theorem charToDigit_digitToChar (d : Nat) (hd : d < 10) :
    charToDigit (digitToChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | d + 10 => omega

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

/-! ## 2. Whitespace & Exact-Token Proofs -/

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

/-! ## 3. Total JSON Encoder & Decoder Proofs for `DataTy` -/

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

private theorem encodeJsonListAux_elem_len_le {α : Type} (enc : α → List Char) :
    ∀ {xs : List α} {z : α}, z ∈ xs → (enc z).length ≤ (encodeJsonListAux enc xs).length
  | [], _, h => nomatch h
  | [x], _, h => by cases List.mem_singleton.mp h; exact Nat.le_refl _
  | x :: y :: xs, z, h => by
      simp only [encodeJsonListAux, List.length_append, List.length_cons]
      rcases List.mem_cons.mp h with rfl | htail
      · omega
      · have ih := encodeJsonListAux_elem_len_le enc htail
        omega

private theorem decodeJsonListTail_encode (A : DataTy) (listFuel : Nat) :
    ∀ (xs : List (HostTy A))
      (_ : ∀ v ∈ xs, ∀ (rest : List Char),
        NotDigitHead rest → decodeJsonPrefixAux listFuel A (encodeJsonChars A v ++ rest) = .ok (v, rest))
      (fuel : Nat) (acc : List (HostTy A)) (rest : List Char),
      fuel > xs.length →
      decodeJsonListTail (decodeJsonPrefixAux listFuel A) fuel
        (match xs with
         | [] => ']' :: rest
         | _ :: _ => ',' :: encodeJsonListAux (encodeJsonChars A) xs ++ ']' :: rest)
        acc = .ok (acc.reverse ++ xs, rest)
  | [], _, 0, _, _, h => False.elim (Nat.not_lt_zero 0 h)
  | [], _, _ + 1, acc, rest, _ => by
      simp [decodeJsonListTail, skipSpaces, isWs, expectChars]
  | [x], _, 0, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | [x], _, 1, _, _, h => by simp at h
  | [x], ihXs, fuel + 2, acc, rest, _ => by
      simp only [encodeJsonListAux, List.cons_append]
      change (do
        let (v, cs2) ← decodeJsonPrefixAux listFuel A (encodeJsonChars A x ++ ']' :: rest)
        decodeJsonListTail (decodeJsonPrefixAux listFuel A) (fuel + 1) cs2 (v :: acc)) =
        Except.ok (acc.reverse ++ [x], rest)
      have hx := ihXs x List.mem_cons_self (']' :: rest) rfl
      simp only [bind, Except.bind, hx]
      change Except.ok ((x :: acc).reverse, rest) = Except.ok (acc.reverse ++ [x], rest)
      simp only [List.reverse_cons]
  | x :: y :: ys, _, 0, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | x :: y :: ys, ihXs, fuel + 1, acc, rest, h => by
      simp only [encodeJsonListAux, List.cons_append, List.append_assoc]
      change (do
        let (v, cs2) ← decodeJsonPrefixAux listFuel A (encodeJsonChars A x ++
            (',' :: (encodeJsonListAux (encodeJsonChars A) (y :: ys) ++ ']' :: rest)))
        decodeJsonListTail (decodeJsonPrefixAux listFuel A) fuel cs2 (v :: acc)) =
        Except.ok (acc.reverse ++ x :: y :: ys, rest)
      have hx := ihXs x List.mem_cons_self
        (',' :: (encodeJsonListAux (encodeJsonChars A) (y :: ys) ++ ']' :: rest)) rfl
      simp only [bind, Except.bind, hx]
      have hfuel : fuel > (y :: ys).length := by simp only [List.length_cons] at h ⊢; omega
      have ihTail : ∀ v ∈ y :: ys, ∀ (r : List Char),
          NotDigitHead r → decodeJsonPrefixAux listFuel A (encodeJsonChars A v ++ r) = .ok (v, r) :=
        fun v hv => ihXs v (List.mem_cons_of_mem x hv)
      have ih := decodeJsonListTail_encode A listFuel (y :: ys) ihTail fuel (x :: acc) rest hfuel
      simpa only [List.cons_append, List.nil_append, List.reverse_cons, List.append_assoc,
        List.singleton_append] using ih

theorem decodeJsonPrefixAux_encodeJsonChars :
    ∀ (D : DataTy) (v : HostTy D) (listFuel : Nat) (rest : List Char),
      listFuel > (encodeJsonChars D v).length →
      NotDigitHead rest →
      decodeJsonPrefixAux listFuel D (encodeJsonChars D v ++ rest) = .ok (v, rest)
  | .unit, (), _, _, _, _ => rfl
  | .bool, true, _, _, _, _ => rfl
  | .bool, false, _, _, _, _ => rfl
  | .nat, n, _, rest, _, hrest => by
      simp only [encodeJsonChars, decodeJsonPrefixAux]
      rw [skipSpaces_encodeNatChars, decodeNatPrefix_encodeNatChars n rest hrest]
  | .pair A B, (a, b), listFuel, rest, hFuel, _ => by
      have hFuelA : listFuel > (encodeJsonChars A a).length := by
        simp only [encodeJsonChars, List.length_cons, List.length_append, List.length_nil] at hFuel
        omega
      have hFuelB : listFuel > (encodeJsonChars B b).length := by
        simp only [encodeJsonChars, List.length_cons, List.length_append, List.length_nil] at hFuel
        omega
      simp only [encodeJsonChars, List.cons_append, List.nil_append, List.append_assoc, decodeJsonPrefixAux]
      have hws1 : skipSpaces ('[' :: (encodeJsonChars A a ++ ',' :: (encodeJsonChars B b ++ ']' :: rest))) =
          '[' :: (encodeJsonChars A a ++ ',' :: (encodeJsonChars B b ++ ']' :: rest)) := rfl
      rw [hws1]
      have he1 : expectChars ['['] ('[' :: (encodeJsonChars A a ++ ',' :: (encodeJsonChars B b ++ ']' :: rest))) =
          some (encodeJsonChars A a ++ ',' :: (encodeJsonChars B b ++ ']' :: rest)) := rfl
      rw [he1]
      have ihA := decodeJsonPrefixAux_encodeJsonChars A a listFuel (',' :: (encodeJsonChars B b ++ ']' :: rest)) hFuelA rfl
      simp only [bind, Except.bind, ihA]
      have hws2 : skipSpaces (',' :: (encodeJsonChars B b ++ ']' :: rest)) =
          ',' :: (encodeJsonChars B b ++ ']' :: rest) := rfl
      rw [hws2]
      have he2 : expectChars [','] (',' :: (encodeJsonChars B b ++ ']' :: rest)) =
          some (encodeJsonChars B b ++ ']' :: rest) := rfl
      rw [he2]
      have ihB := decodeJsonPrefixAux_encodeJsonChars B b listFuel (']' :: rest) hFuelB rfl
      simp only [ihB]
      rfl
  | .sum A B, .inl a, listFuel, rest, hFuel, _ => by
      have hFuelA : listFuel > (encodeJsonChars A a).length := by
        simp only [encodeJsonChars, List.length_cons, List.length_append, List.length_nil] at hFuel
        omega
      simp only [encodeJsonChars, List.cons_append, List.nil_append, List.append_assoc, decodeJsonPrefixAux]
      have ihA := decodeJsonPrefixAux_encodeJsonChars A a listFuel ('}' :: rest) hFuelA rfl
      change (do
        let (a', cs4) ← decodeJsonPrefixAux listFuel A (encodeJsonChars A a ++ '}' :: rest)
        match expectChars ['}'] (skipSpaces cs4) with
        | none => .error .expectedRBrace
        | some cs5 => .ok ((Sum.inl a' : HostTy A ⊕ HostTy B), cs5)) =
        .ok ((Sum.inl a : HostTy A ⊕ HostTy B), rest)
      simp only [bind, Except.bind, ihA]
      rfl
  | .sum A B, .inr b, listFuel, rest, hFuel, _ => by
      have hFuelB : listFuel > (encodeJsonChars B b).length := by
        simp only [encodeJsonChars, List.length_cons, List.length_append, List.length_nil] at hFuel
        omega
      simp only [encodeJsonChars, List.cons_append, List.nil_append, List.append_assoc, decodeJsonPrefixAux]
      have ihB := decodeJsonPrefixAux_encodeJsonChars B b listFuel ('}' :: rest) hFuelB rfl
      change (do
        let (b', cs4) ← decodeJsonPrefixAux listFuel B (encodeJsonChars B b ++ '}' :: rest)
        match expectChars ['}'] (skipSpaces cs4) with
        | none => .error .expectedRBrace
        | some cs5 => .ok ((Sum.inr b' : HostTy A ⊕ HostTy B), cs5)) =
        .ok ((Sum.inr b : HostTy A ⊕ HostTy B), rest)
      simp only [bind, Except.bind, ihB]
      rfl
  | .list A, [], _, _, _, _ => rfl
  | .list A, x :: xs, listFuel, rest, hFuel, _ => by
      have hne : ∀ a : HostTy A, (encodeJsonChars A a).length ≥ 1 := fun a => by
        rcases encodeJsonChars_head_safe A a with ⟨_, _, hEq, _, _⟩
        rw [hEq]; exact Nat.succ_le_succ (Nat.zero_le _)
      have hElemFuel : ∀ z ∈ x :: xs, listFuel > (encodeJsonChars A z).length := fun z hz => by
        have hle := encodeJsonListAux_elem_len_le (encodeJsonChars A) hz
        simp only [encodeJsonChars, List.length_cons, List.length_append, List.length_nil] at hFuel
        omega
      have ihElem : ∀ z ∈ x :: xs, ∀ (r : List Char),
          NotDigitHead r → decodeJsonPrefixAux listFuel A (encodeJsonChars A z ++ r) = .ok (z, r) :=
        fun z hz r hr => decodeJsonPrefixAux_encodeJsonChars A z listFuel r (hElemFuel z hz) hr
      have ihTail : ∀ z ∈ xs, ∀ (r : List Char),
          NotDigitHead r → decodeJsonPrefixAux listFuel A (encodeJsonChars A z ++ r) = .ok (z, r) :=
        fun z hz => ihElem z (List.mem_cons_of_mem x hz)
      have hFuelLen : listFuel > xs.length := by
        have hge := encodeJsonListAux_len_ge (encodeJsonChars A) hne (x :: xs)
        simp only [encodeJsonChars, List.length_cons, List.length_append, List.length_nil] at hFuel hge
        omega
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
                let (v, cs2) ← decodeJsonPrefixAux listFuel A (skipSpaces (encodeJsonChars A x ++ ']' :: rest))
                decodeJsonListTail (decodeJsonPrefixAux listFuel A) listFuel cs2 [v]) =
            Except.ok ([x], rest)
          rw [hskip1, hexp1]
          simp only [bind, Except.bind, ihElem x List.mem_cons_self (']' :: rest) rfl]
          have htail := decodeJsonListTail_encode A listFuel [] ihTail listFuel [x] rest hFuelLen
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
          change (match expectChars [']'] (skipSpaces (encodeJsonChars A x ++ tail)) with
            | some rest' => Except.ok (([] : List (HostTy A)), rest')
            | none => do
                let (v, cs2) ← decodeJsonPrefixAux listFuel A (skipSpaces (encodeJsonChars A x ++ tail))
                decodeJsonListTail (decodeJsonPrefixAux listFuel A) listFuel cs2 [v]) =
            Except.ok (x :: y :: ys, rest)
          rw [hskip1, hexp1]
          simp only [bind, Except.bind, ihElem x List.mem_cons_self tail hnotd]
          have htail := decodeJsonListTail_encode A listFuel (y :: ys) ihTail listFuel [x] rest hFuelLen
          simpa only [tail, List.cons_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append] using htail

theorem decodeJsonPrefix_encodeJsonChars (D : DataTy) (v : HostTy D) (rest : List Char)
    (hrest : NotDigitHead rest) :
    decodeJsonPrefix D (encodeJsonChars D v ++ rest) = .ok (v, rest) := by
  unfold decodeJsonPrefix
  apply decodeJsonPrefixAux_encodeJsonChars D v _ rest _ hrest
  simp only [List.length_append]
  omega

/-- **Verified JSON Codec Round-Trip (All 6 `DataTy`s, Unbounded Inputs):**
    Strictly constructive (`[propext, Quot.sound]`). -/
theorem decodeJsonChars_encodeJsonChars (D : DataTy) (v : HostTy D) :
    decodeJsonChars D (encodeJsonChars D v) = .ok v := by
  unfold decodeJsonChars
  have h := decodeJsonPrefixAux_encodeJsonChars D v ((encodeJsonChars D v).length + 1) []
    (Nat.lt_succ_self _) trivial
  rw [List.append_nil] at h
  simp only [bind, Except.bind, h]
  rfl

/-! ## 4. Multi-Argument JSON Codec Proofs (`HostArgs`) -/

theorem decodeArgsInnerAux_encodeArgsInner :
    ∀ (ins : List DataTy) (vs : HostArgs ins) (listFuel : Nat) (rest : List Char),
      listFuel > (encodeArgsInner ins vs).length →
      NotDigitHead rest →
      decodeArgsInnerAux listFuel ins (encodeArgsInner ins vs ++ rest) = .ok (vs, rest)
  | [], (), _, _, _, _ => rfl
  | [D], (v, ()), listFuel, rest, hFuel, hrest => by
      simp only [encodeArgsInner] at hFuel
      simp only [encodeArgsInner, decodeArgsInnerAux, bind, Except.bind]
      rw [decodeJsonPrefixAux_encodeJsonChars D v listFuel rest hFuel hrest]
  | D :: D2 :: ds, (v, vs), listFuel, rest, hFuel, hrest => by
      have hFuelD : listFuel > (encodeJsonChars D v).length := by
        simp only [encodeArgsInner, List.length_append, List.length_cons] at hFuel
        omega
      have hFuelRest : listFuel > (encodeArgsInner (D2 :: ds) vs).length := by
        simp only [encodeArgsInner, List.length_append, List.length_cons] at hFuel
        omega
      simp only [encodeArgsInner, List.append_assoc, List.cons_append, decodeArgsInnerAux,
        bind, Except.bind]
      rw [decodeJsonPrefixAux_encodeJsonChars D v listFuel
        (',' :: (encodeArgsInner (D2 :: ds) vs ++ rest)) hFuelD rfl]
      dsimp only
      have hws : skipSpaces (',' :: (encodeArgsInner (D2 :: ds) vs ++ rest)) =
          ',' :: (encodeArgsInner (D2 :: ds) vs ++ rest) := rfl
      rw [hws]
      have he : expectChars [','] (',' :: (encodeArgsInner (D2 :: ds) vs ++ rest)) =
          some (encodeArgsInner (D2 :: ds) vs ++ rest) := rfl
      rw [he]
      dsimp only
      rw [decodeArgsInnerAux_encodeArgsInner (D2 :: ds) vs listFuel rest hFuelRest hrest]

theorem decodeArgsInner_encodeArgsInner (ins : List DataTy) (vs : HostArgs ins) (rest : List Char)
    (hrest : NotDigitHead rest) :
    decodeArgsInner ins (encodeArgsInner ins vs ++ rest) = .ok (vs, rest) := by
  unfold decodeArgsInner
  apply decodeArgsInnerAux_encodeArgsInner ins vs _ rest _ hrest
  simp only [List.length_append]
  omega

/-- **Verified Multi-Argument JSON Codec Round-Trip (Unbounded Inputs):**
    Strictly constructive (`[propext, Quot.sound]`). -/
theorem decodeArgsChars_encodeArgsChars (ins : List DataTy) (vs : HostArgs ins) :
    decodeArgsChars ins (encodeArgsChars ins vs) = .ok vs := by
  unfold decodeArgsChars encodeArgsChars
  simp only [List.cons_append]
  have hFuel : ('[' :: (encodeArgsInner ins vs ++ [']'])).length + 1 > (encodeArgsInner ins vs).length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  have hws : skipSpaces ('[' :: (encodeArgsInner ins vs ++ [']'])) =
      '[' :: (encodeArgsInner ins vs ++ [']']) := rfl
  rw [hws]
  have he : expectChars ['['] ('[' :: (encodeArgsInner ins vs ++ [']'])) =
      some (encodeArgsInner ins vs ++ [']']) := rfl
  rw [he]
  simp only [bind, Except.bind]
  rw [decodeArgsInnerAux_encodeArgsInner ins vs _ [']'] hFuel rfl]
  rfl

end Feijoa.Extract
