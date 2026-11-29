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

/-! ## 4. Multi-Argument JSON Codec Proofs (`HostArgs`) -/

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
