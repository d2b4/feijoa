import Feijoa.LSP.Protocol.Defs

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.CLI

/-! ### Specification of the frame header (issue #207) -/

private theorem digitByte_lt : ∀ r, r < 10 →
    48 ≤ (48 + r).toUInt8 ∧ (48 + r).toUInt8 ≤ 57 ∧ ((48 + r).toUInt8).toNat - 48 = r := by
  decide

theorem digitByte_spec (d : Nat) :
    48 ≤ digitByte d ∧ digitByte d ≤ 57 ∧ (digitByte d).toNat - 48 = d % 10 :=
  digitByte_lt (d % 10) (Nat.mod_lt _ (by decide))

private theorem digitsAcc_append (a : Nat) (xs ys : List UInt8) :
    digitsAcc a (xs ++ ys) = (digitsAcc a xs).bind fun a' => digitsAcc a' ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, digitsAcc]
      split
      · exact ih _
      · rfl

private theorem natDigitsAux_digits : ∀ (fuel n : Nat), ∀ b ∈ natDigitsAux fuel n, 48 ≤ b ∧ b ≤ 57
  | 0, _, b, h => by simp [natDigitsAux] at h
  | fuel + 1, n, b, h => by
      simp only [natDigitsAux] at h
      split at h
      · simp only [List.mem_singleton] at h; subst h; exact ⟨(digitByte_spec n).1, (digitByte_spec n).2.1⟩
      · rcases List.mem_append.mp h with h | h
        · exact natDigitsAux_digits fuel (n / 10) b h
        · simp only [List.mem_singleton] at h; subst h; exact ⟨(digitByte_spec n).1, (digitByte_spec n).2.1⟩

private theorem natDigitsAux_value : ∀ (fuel n a : Nat), n < fuel →
    digitsAcc a (natDigitsAux fuel n) = some (a * 10 ^ (natDigitsAux fuel n).length + n)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, a, h => by
      obtain ⟨h48, h57, hval⟩ := digitByte_spec n
      simp only [natDigitsAux]
      split
      · rename_i hlt
        have hb : (48 ≤ digitByte n && digitByte n ≤ 57) = true := by simp [h48, h57]
        simp only [digitsAcc, hb, ↓reduceIte, List.length_singleton, Nat.pow_one, hval]
        congr 1; rw [Nat.mod_eq_of_lt hlt]
      · rename_i hge
        have hq : n / 10 < fuel := by omega
        rw [digitsAcc_append, natDigitsAux_value fuel (n / 10) a hq]
        have hb : (48 ≤ digitByte n && digitByte n ≤ 57) = true := by simp [h48, h57]
        simp only [Option.bind_some, digitsAcc, hb, ↓reduceIte, List.length_append,
          List.length_singleton, Nat.pow_succ, hval]
        congr 1
        generalize 10 ^ (natDigitsAux fuel (n / 10)).length = p
        have := Nat.div_add_mod n 10
        rw [← Nat.mul_assoc]
        generalize a * p = A
        omega

theorem natDecimalBytes_digits (n : Nat) : ∀ b ∈ natDecimalBytes n, 48 ≤ b ∧ b ≤ 57 :=
  natDigitsAux_digits (n + 1) n

theorem natDecimalBytes_ne_nil (n : Nat) : natDecimalBytes n ≠ [] := by
  simp only [natDecimalBytes, natDigitsAux]
  split <;> simp

/-- The parser reads back the writer's digits. -/
theorem decimalValue_natDecimalBytes (n : Nat) : decimalValue (natDecimalBytes n) = some n := by
  have h := natDigitsAux_value (n + 1) n 0 (Nat.lt_succ_self n)
  rw [Nat.zero_mul, Nat.zero_add] at h
  have hne := natDecimalBytes_ne_nil n
  match hbs : natDecimalBytes n, hne with
  | b :: bs, _ =>
      show digitsAcc 0 (b :: bs) = some n
      rw [← hbs]; exact h

/-- Bytes without a newline only extend the current line, while the limit is not reached. -/
theorem scanHeader_noNewline (valid : List UInt8 → Bool) (bs rest : List UInt8) :
    ∀ (s : HeaderScan), (∀ b ∈ bs, b ≠ 10) → s.total + bs.length < maxHeaderBytes →
      scanHeader valid s (bs ++ rest) =
        scanHeader valid ⟨s.lines, bs.reverse ++ s.cur, s.total + bs.length⟩ rest := by
  induction bs with
  | nil => intro s _ _; rfl
  | cons b bs ih =>
      intro s h10 hlim
      have hb : ¬ b = 10 := h10 b (List.mem_cons_self ..)
      have hov : s.overLimit = false := by
        simp only [HeaderScan.overLimit, decide_eq_false_iff_not, Nat.not_le]
        simp only [List.length_cons] at hlim; omega
      simp only [List.cons_append, scanHeader, hov, HeaderScan.feed, hb, Bool.false_eq_true,
        ↓reduceIte]
      rw [ih ⟨s.lines, b :: s.cur, s.total + 1⟩ (fun x hx => h10 x (List.mem_cons_of_mem _ hx))
        (by simp only [List.length_cons] at hlim; show s.total + 1 + bs.length < _; omega)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      congr 2; omega

private theorem digit_lt_128 {b : UInt8} (h : b ≤ 57) : b < 128 := by
  rw [UInt8.le_iff_toNat_le] at h; rw [UInt8.lt_iff_toNat_lt]; simp at h ⊢; omega

private theorem digit_not_space {b : UInt8} (h1 : 48 ≤ b) : isAsciiSpaceByte b = false := by
  rw [UInt8.le_iff_toNat_le] at h1
  have ne : ∀ k : UInt8, k.toNat < 48 → b ≠ k := by
    intro k hk hbk; subst hbk; simp at h1; omega
  simp only [isAsciiSpaceByte, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨⟨⟨ne 32 (by decide), ne 9 (by decide)⟩, ne 10 (by decide)⟩, ne 13 (by decide)⟩

private theorem dropWhile_space_digits {l : List UInt8} (h : ∀ b ∈ l, 48 ≤ b) :
    l.dropWhile isAsciiSpaceByte = l := by
  cases l with
  | nil => rfl
  | cons x xs => simp [digit_not_space (h x (List.mem_cons_self ..))]

private theorem headerName_frame (D : List UInt8) :
    headerName (contentLengthPrefix ++ D) = contentLengthName := by
  have : (contentLengthPrefix ++ D).takeWhile (fun b => !decide (b = 58)) =
      [67, 111, 110, 116, 101, 110, 116, 45, 76, 101, 110, 103, 116, 104] := by
    simp [contentLengthPrefix]
  simp only [headerName, this]
  rfl

private theorem headerValue_frame (D : List UInt8) (hdig : ∀ b ∈ D, 48 ≤ b ∧ b ≤ 57) :
    headerValue (contentLengthPrefix ++ D) = D := by
  have hdrop : (contentLengthPrefix ++ D).dropWhile (fun b => !decide (b = 58)) = 58 :: 32 :: D := by
    simp [contentLengthPrefix]
  have h48 : ∀ b ∈ D, 48 ≤ b := fun b hb => (hdig b hb).1
  have h48r : ∀ b ∈ D.reverse, 48 ≤ b := fun b hb => h48 b (List.mem_reverse.mp hb)
  simp only [headerValue, hdrop, List.drop_succ_cons, List.drop_zero, trimAsciiBytes]
  rw [show (32 :: D).dropWhile isAsciiSpaceByte = D.dropWhile isAsciiSpaceByte from rfl,
    dropWhile_space_digits h48, dropWhile_space_digits h48r, List.reverse_reverse]

/-- The scanner reads the header of the server's frame back to the body's length, for any body
    whose length has at most `maxHeaderBytes - 20` digits and any line check that accepts ASCII
    lines, such as the production `headerLineValid` (`headerLineValid_ascii`). -/
theorem scanHeader_lspFrameOf (valid : List UInt8 → Bool)
    (hascii : ∀ l : List UInt8, (∀ b ∈ l, b < 128) → valid l = true) (body : ByteArray)
    (hfit : (natDecimalBytes body.size).length + 20 ≤ maxHeaderBytes) :
    ∃ ls, scanHeader valid HeaderScan.init (lspFrameOf body).data.toList = .done ls ∧
      parseContentLength ls = .ok body.size := by
  generalize hN : body.size = N at hfit
  generalize hD : natDecimalBytes N = D at hfit
  have hdig : ∀ b ∈ D, 48 ≤ b ∧ b ≤ 57 := hD ▸ natDecimalBytes_digits N
  have hDne : D ≠ [] := hD ▸ natDecimalBytes_ne_nil N
  have hval : decimalValue D = some N := hD ▸ decimalValue_natDecimalBytes N
  have hmax : maxHeaderBytes = 16384 := rfl
  rw [hmax] at hfit
  have hbytes : (lspFrameOf body).data.toList =
      (contentLengthPrefix ++ D ++ [13]) ++ (10 :: 13 :: 10 :: body.data.toList) := by
    have : lspFrameOf body = (frameHeaderBytes N).toByteArray ++ body := by
      simp only [lspFrameOf, hN]
    rw [this, ByteArray.toList_data_append, List.data_toByteArray, List.toList_toArray]
    simp only [frameHeaderBytes, hD, List.append_assoc, List.cons_append, List.nil_append]
  have hpre : ∀ b ∈ contentLengthPrefix, b ≠ 10 := by
    have h : contentLengthPrefix.all (fun b => decide (b ≠ 10)) = true := rfl
    intro b hb; exact of_decide_eq_true (List.all_eq_true.mp h b hb)
  have hno10 : ∀ b ∈ contentLengthPrefix ++ D ++ [13], b ≠ 10 := by
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with (hb | hb) | hb
    · exact hpre b hb
    · intro h; subst h; have := (hdig _ hb).1; revert this; decide
    · subst hb; decide
  have hlen : (contentLengthPrefix ++ D ++ [13]).length = D.length + 17 := by
    simp [contentLengthPrefix]
  rw [hbytes, scanHeader_noNewline valid _ _ HeaderScan.init hno10
    (by simp only [HeaderScan.init, hlen, hmax]; omega)]
  have hpre128 : ∀ b ∈ contentLengthPrefix, b < 128 := by
    have h : contentLengthPrefix.all (fun b => decide (b < 128)) = true := rfl
    intro b hb; exact of_decide_eq_true (List.all_eq_true.mp h b hb)
  have hvalid : valid (contentLengthPrefix ++ D) = true := by
    apply hascii
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hpre128 b hb
    · exact digit_lt_128 (hdig b hb).2
  have hne : (contentLengthPrefix ++ D).isEmpty = false := by simp [contentLengthPrefix]
  have hrev : (contentLengthPrefix ++ D ++ [13]).reverse =
      13 :: (contentLengthPrefix ++ D).reverse := by simp
  simp only [HeaderScan.init, List.append_nil, Nat.zero_add]
  rw [hrev, hlen]
  refine ⟨[contentLengthPrefix ++ D], ?_, ?_⟩
  · simp [scanHeader, HeaderScan.overLimit, HeaderScan.feed, HeaderScan.line, hmax, hvalid, hne]
    have h1 : ¬ 16367 ≤ D.length := by omega
    have h2 : ¬ 16366 ≤ D.length := by omega
    have h3 : ¬ 16365 ≤ D.length := by omega
    simp only [h1, h2, h3, ↓reduceIte]
  · simp only [parseContentLength, headerName_frame, headerValue_frame D hdig, hval]
    simp

/-- `scanHeader_lspFrameOf` for the frames the server writes. Not pinned: `JsonVal.render` uses
    Lean's `String`, whose UTF-8 operations carry `Classical.choice` (ADR-05). -/
theorem scanHeader_encodeLspFrame (valid : List UInt8 → Bool)
    (hascii : ∀ l : List UInt8, (∀ b ∈ l, b < 128) → valid l = true) (msg : JsonVal)
    (hfit : (natDecimalBytes msg.render.toUTF8.size).length + 20 ≤ maxHeaderBytes) :
    ∃ ls, scanHeader valid HeaderScan.init (encodeLspFrame msg).data.toList = .done ls ∧
      parseContentLength ls = .ok msg.render.toUTF8.size :=
  scanHeader_lspFrameOf valid hascii msg.render.toUTF8 hfit

/-- Without a line named `content-length`, ignoring case and surrounding spaces, there is no
    length: the reader then ends the session (defect `D8`). -/
theorem parseContentLength_missing (hs : List (List UInt8))
    (h : ∀ l ∈ hs, headerName l ≠ contentLengthName) : ∃ e, parseContentLength hs = .error e := by
  induction hs with
  | nil => exact ⟨_, rfl⟩
  | cons l ls ih =>
      have hl := h l (List.mem_cons_self ..)
      simp only [parseContentLength, hl, ↓reduceIte]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem feed_more_total {valid : List UInt8 → Bool} {s s' : HeaderScan} {b : UInt8}
    (h : s.feed valid b = .more s') : s'.total = s.total + 1 := by
  unfold HeaderScan.feed at h
  by_cases hb : b = 10 <;> simp only [hb, ↓reduceIte] at h
  · by_cases he : s.line.isEmpty = true <;> simp only [he, ↓reduceIte, Bool.false_eq_true] at h
    · by_cases hl : s.lines.isEmpty = true <;> simp only [hl, ↓reduceIte, Bool.false_eq_true] at h
      · cases h; rfl
      · cases h
    · by_cases hv : valid s.line = true <;> simp only [hv, ↓reduceIte, Bool.false_eq_true] at h
      · cases h; rfl
      · cases h
  · cases h; rfl

private theorem scanHeader_not_needMore (valid : List UInt8 → Bool) : ∀ (bs : List UInt8)
    (s : HeaderScan), maxHeaderBytes ≤ s.total + bs.length → ∀ s', scanHeader valid s bs ≠ .needMore s'
  | [], s, h, s' => by
      have hov : s.overLimit = true := by simpa [HeaderScan.overLimit] using h
      simp [scanHeader, hov]
  | b :: bs, s, h, s' => by
      unfold scanHeader
      split
      · simp
      · split
        · rename_i s'' hfeed
          apply scanHeader_not_needMore valid bs s''
          have := feed_more_total hfeed
          simp only [List.length_cons] at h
          omega
        · simp
        · simp

/-- Once `maxHeaderBytes` bytes have been seen, the scan has ended: it returned the headers or
    rejected them, and never asks for more input. So headers that reach 16 KiB without the blank
    line that ends them are malformed. -/
theorem scanHeader_limit (valid : List UInt8 → Bool) (bs : List UInt8)
    (hlen : maxHeaderBytes ≤ bs.length) (hnot : ∀ ls, scanHeader valid HeaderScan.init bs ≠ .done ls) :
    ∃ e, scanHeader valid HeaderScan.init bs = .malformed e := by
  have hnm := scanHeader_not_needMore valid bs HeaderScan.init (by simpa [HeaderScan.init] using hlen)
  cases h : scanHeader valid HeaderScan.init bs with
  | needMore s => exact absurd h (hnm s)
  | done ls => exact absurd h (hnot ls)
  | malformed e => exact ⟨e, rfl⟩

private theorem popByte_bind_cons {α : Type} (f : Option UInt8 → StateM (List UInt8) α)
    (b : UInt8) (bs : List UInt8) : (popByte >>= f).run (b :: bs) = (f (some b)).run bs := rfl

private theorem popByte_bind_nil {α : Type} (f : Option UInt8 → StateM (List UInt8) α) :
    (popByte >>= f).run [] = (f none).run [] := rfl

/-- **The header reader computes `scanHeader`.** Run over a list of bytes, with fuel enough to
    reach the limit, `readHeaderFrom` returns exactly what `scanHeader` returns on that list, and
    leaves exactly the bytes `scanHeaderRest` names unread: it checks the limit before each read
    and stops right after the byte that decides the result. The server's `readHeaderLines` runs
    the same generic function in `IO`, over a source reading one byte of standard input at a time,
    with fuel `maxHeaderBytes + 1` from `HeaderScan.init`. -/
theorem readHeaderFrom_scanHeader (valid : List UInt8 → Bool) :
    ∀ (fuel : Nat) (s : HeaderScan) (bytes : List UInt8), maxHeaderBytes ≤ s.total + fuel →
      Id.run ((readHeaderFrom popByte valid fuel s).run bytes) =
        (scanHeader valid s bytes, scanHeaderRest valid s bytes)
  | 0, s, bytes, h => by
      have hov : s.overLimit = true := by simpa [HeaderScan.overLimit] using h
      cases bytes <;> simp only [readHeaderFrom, scanHeader, scanHeaderRest, hov, ↓reduceIte] <;> rfl
  | fuel + 1, s, bytes, h => by
      by_cases hov : s.overLimit = true
      · cases bytes <;> simp only [readHeaderFrom, scanHeader, scanHeaderRest, hov, ↓reduceIte] <;> rfl
      · have hovf : s.overLimit = false := by simpa using hov
        cases bytes with
        | nil =>
            simp only [readHeaderFrom, scanHeader, scanHeaderRest, hovf, Bool.false_eq_true,
              ↓reduceIte]
            rw [popByte_bind_nil]; rfl
        | cons b bs =>
            simp only [readHeaderFrom, scanHeader, scanHeaderRest, hovf, Bool.false_eq_true,
              ↓reduceIte]
            rw [popByte_bind_cons]
            dsimp only
            cases hfeed : s.feed valid b with
            | more s' =>
                have ht := feed_more_total hfeed
                exact readHeaderFrom_scanHeader valid fuel s' bs (by omega)
            | done ls => rfl
            | malformed e => rfl

/-- A single unterminated line of `maxHeaderBytes` bytes or more is rejected as too long. -/
theorem scanHeader_long_line (valid : List UInt8 → Bool) (bs : List UInt8)
    (h10 : ∀ b ∈ bs, b ≠ 10) (hlen : maxHeaderBytes ≤ bs.length) :
    scanHeader valid HeaderScan.init bs = .malformed .tooLong := by
  have hmax : maxHeaderBytes = 16384 := rfl
  have hsplit := (List.take_append_drop (maxHeaderBytes - 1) bs).symm
  generalize hxs : bs.take (maxHeaderBytes - 1) = xs at hsplit
  generalize hys : bs.drop (maxHeaderBytes - 1) = ys at hsplit
  have hxlen : xs.length = maxHeaderBytes - 1 := by
    rw [← hxs, List.length_take]; omega
  have hylen : ys.length = bs.length - (maxHeaderBytes - 1) := by rw [← hys, List.length_drop]
  cases ys with
  | nil =>
      have hl : bs.length = maxHeaderBytes - 1 := by rw [hsplit, List.append_nil, hxlen]
      rw [hmax] at hl hlen; rw [hl] at hlen
      exact absurd hlen (by decide)
  | cons b rest =>
      have hs := hsplit
      have hxs10 : ∀ x ∈ xs, x ≠ 10 := by
        intro x hx; apply h10; rw [hs]; exact List.mem_append_left _ hx
      have hb10 : b ≠ 10 := by
        apply h10; rw [hs]; exact List.mem_append_right _ (List.mem_cons_self ..)
      rw [hs, scanHeader_noNewline valid xs (b :: rest) HeaderScan.init hxs10
        (by simp only [HeaderScan.init, hxlen, hmax]; omega)]
      have hov1 : (HeaderScan.mk HeaderScan.init.lines (xs.reverse ++ HeaderScan.init.cur)
          (HeaderScan.init.total + xs.length)).overLimit = false := by
        simp only [HeaderScan.overLimit, HeaderScan.init, hxlen, hmax, decide_eq_false_iff_not,
          Nat.zero_add]
        omega
      simp only [scanHeader, hov1, Bool.false_eq_true, ↓reduceIte, HeaderScan.feed, hb10]
      have hov2 : (HeaderScan.mk HeaderScan.init.lines (b :: (xs.reverse ++ HeaderScan.init.cur))
          (HeaderScan.init.total + xs.length + 1)).overLimit = true := by
        simp only [HeaderScan.overLimit, HeaderScan.init, hxlen, hmax, decide_eq_true_eq,
          Nat.zero_add]
        omega
      cases rest <;> simp only [scanHeader, hov2, ↓reduceIte]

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
