import Feijoa.Frontend.Lexer
import Feijoa.Frontend.V2.PrettyV1

/-!
# `PrettyV1` Lexer Round-Trip (`Feijoa.Frontend.V2.PrettyV1.LexSound`)

Proves `lexChars_prettySModuleChars` (`#150`, strictly `[propext, Quot.sound]`, zero
`Classical.choice`): for every `m : SModule` satisfying `PrettyWf m = true`, `lexChars`
on `prettySModuleChars m` succeeds and produces a token stream whose `TokKind` list equals
`(prettySModuleItems m).filterMap V1EmitItem.tok?`.
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

/-! ## 1. `ppNatChars` Decimal Digit & Lexer Step Lemmas -/

private def evalDigits (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs => evalDigits (acc * 10 + (digitVal c).getD 0) cs

private theorem evalDigits_shift (acc : Nat) (cs : List Char) :
    evalDigits acc cs = acc * 10 ^ cs.length + evalDigits 0 cs := by
  induction cs generalizing acc with
  | nil => simp [evalDigits]
  | cons c cs ih =>
      simp only [evalDigits, Nat.zero_mul, Nat.zero_add, List.length_cons]
      rw [ih (acc * 10 + (digitVal c).getD 0), ih ((digitVal c).getD 0)]
      rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ cs.length)]
      omega

private theorem digitVal_ofNat {d : Nat} (hd : d < 10) :
    digitVal (Char.ofNat (48 + d)) = some d := by
  match d, hd with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl

private theorem ppNatCharsAux_props :
    ∀ (fuel n : Nat) (acc : List Char),
      n > 0 → n < fuel → (∀ c ∈ acc, (digitVal c).isSome = true) →
      ppNatCharsAux fuel n acc ≠ [] ∧
      (∀ c ∈ ppNatCharsAux fuel n acc, (digitVal c).isSome = true) ∧
      evalDigits 0 (ppNatCharsAux fuel n acc) = n * 10 ^ acc.length + evalDigits 0 acc
  | 0, _, _, _, hlt, _ => by omega
  | _ + 1, 0, _, hpos, _, _ => by omega
  | fuel + 1, n + 1, acc, _, hlt, hAcc => by
      simp only [ppNatCharsAux]
      have hmod : (n + 1) % 10 < 10 := Nat.mod_lt _ (by omega)
      have hdSome : (digitVal (Char.ofNat (48 + (n + 1) % 10))).isSome = true := by
        rw [digitVal_ofNat hmod]; rfl
      cases hq : ((n + 1) / 10 == 0) with
      | true =>
          simp only [↓reduceIte]
          refine ⟨by simp, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hrest
            · exact hdSome
            · exact hAcc c hrest
          · simp only [evalDigits, Nat.zero_mul, Nat.zero_add, digitVal_ofNat hmod, Option.getD_some]
            rw [evalDigits_shift]
            have hq0 : (n + 1) / 10 = 0 := Nat.eq_of_beq_eq_true hq
            have heq : (n + 1) % 10 = n + 1 := by omega
            rw [heq]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hqPos : (n + 1) / 10 > 0 := by
            have hne : (n + 1) / 10 ≠ 0 := fun h => by rw [h] at hq; cases hq
            omega
          have hAcc' : ∀ c ∈ Char.ofNat (48 + (n + 1) % 10) :: acc, (digitVal c).isSome = true := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hrest
            · exact hdSome
            · exact hAcc c hrest
          obtain ⟨hNe, hDig, hVal⟩ :=
            ppNatCharsAux_props fuel ((n + 1) / 10) (Char.ofNat (48 + (n + 1) % 10) :: acc)
              hqPos (by omega) hAcc'
          refine ⟨hNe, hDig, ?_⟩
          rw [hVal]
          simp only [List.length_cons, evalDigits, Nat.zero_mul, Nat.zero_add,
                     digitVal_ofNat hmod, Option.getD_some]
          rw [evalDigits_shift]
          have hdiv : (n + 1) / 10 * 10 + (n + 1) % 10 = n + 1 := by omega
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm ((n + 1) / 10) (10 ^ acc.length) 10,
              ← Nat.add_assoc, ← Nat.add_mul, hdiv]

private theorem ppNatChars_spec (n : Nat) :
    ∃ c tail, ppNatChars n = c :: tail ∧
      (digitVal c).isSome = true ∧
      (∀ ch ∈ tail, (digitVal ch).isSome = true) ∧
      evalDigits 0 (c :: tail) = n := by
  cases n with
  | zero => exact ⟨'0', [], rfl, rfl, (fun _ h => by cases h), rfl⟩
  | succ k =>
      have ⟨hNe, hDig, hVal⟩ :=
        ppNatCharsAux_props (k + 2) (k + 1) [] (by omega) (by omega) (fun _ h => by cases h)
      have hEq : ppNatChars (k + 1) = ppNatCharsAux (k + 2) (k + 1) [] := rfl
      rw [← hEq] at hNe hDig hVal
      cases hCs : ppNatChars (k + 1) with
      | nil => exact False.elim (hNe hCs)
      | cons c tail =>
          rw [hCs] at hDig hVal
          simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, evalDigits, Nat.add_zero] at hVal
          exact ⟨c, tail, rfl, hDig c (List.mem_cons_self ..),
                 fun ch hch => hDig ch (List.mem_cons_of_mem c hch), by simpa [evalDigits] using hVal⟩

private theorem isIdentCont_of_digitVal {c : Char} {d : Nat} (h : digitVal c = some d) :
    isIdentCont c = true := by
  unfold digitVal at h
  split at h <;> first | rfl | cases h

private theorem digitVal_none_of_not_identCont {c : Char} (h : isIdentCont c = false) :
    digitVal c = none := by
  cases hd : digitVal c with
  | none => rfl
  | some d => rw [isIdentCont_of_digitVal hd] at h; cases h

private theorem takeNatChars_digits (acc count : Nat) (tail rest : List Char)
    (hTail : ∀ ch ∈ tail, (digitVal ch).isSome = true)
    (hRest : match rest with | [] => True | r :: _ => isIdentCont r = false) :
    takeNatChars acc count (tail ++ rest) = (evalDigits acc tail, count + tail.length, rest) := by
  induction tail generalizing acc count with
  | nil =>
      cases rest with
      | nil => simp [takeNatChars, evalDigits]
      | cons r rs =>
          simp [takeNatChars, evalDigits, digitVal_none_of_not_identCont hRest]
  | cons c cs ih =>
      have hcSome := hTail c (List.mem_cons_self ..)
      cases hd : digitVal c with
      | none => rw [hd] at hcSome; cases hcSome
      | some d =>
          simp only [List.cons_append, takeNatChars, hd, evalDigits, Option.getD_some, List.length_cons]
          rw [ih (acc * 10 + d) (count + 1) (fun ch hch => hTail ch (List.mem_cons_of_mem c hch))]
          have hAdd : count + 1 + cs.length = count + (cs.length + 1) := by omega
          rw [hAdd]

/-! ## 2. Single-Item `lexLoop` Step Lemmas -/

private theorem lexLoop_ident_step {fuel line col : Nat} {c : Char} {tail rest : List Char} {acc : List Tok}
    (hs : isIdentStart c = true)
    (ht : ∀ ch ∈ tail, isIdentCont ch = true)
    (hb : match rest with | [] => True | r :: _ => isIdentCont r = false) :
    lexLoop (fuel + 1) line col (c :: (tail ++ rest)) acc =
      lexLoop fuel line (col + 1 + tail.length) rest
        ({ kind := keywordOrIdent (c :: tail), span := ⟨line, col⟩ } :: acc) := by
  have hTake : takeIdentChars (tail ++ rest) = (tail, rest) := by
    induction tail with
    | nil =>
        cases rest with
        | nil => rfl
        | cons r rs =>
            simp only [List.nil_append, takeIdentChars, hb, Bool.false_eq_true, ↓reduceIte]
    | cons d ds ih =>
        have hd : isIdentCont d = true := ht d (List.mem_cons_self ..)
        simp only [List.cons_append, takeIdentChars, hd, ↓reduceIte]
        rw [ih (fun ch hch => ht ch (List.mem_cons_of_mem d hch))]
  have hDigit : digitVal c = none := by
    unfold digitVal
    split <;> first | rfl | cases hs
  rw [lexLoop.eq_def]
  dsimp only
  split <;> first | cases hs | simp only [hDigit, hs, ↓reduceIte, hTake]

private theorem lexLoop_nat_step {fuel line col n : Nat} {rest : List Char} {acc : List Tok}
    (hb : match rest with | [] => True | r :: _ => isIdentCont r = false) :
    ∃ col',
      lexLoop (fuel + 1) line col (ppNatChars n ++ rest) acc =
        lexLoop fuel line col' rest ({ kind := .natLit n, span := ⟨line, col⟩ } :: acc) := by
  obtain ⟨c, tail, hCs, hcSome, hTail, hVal⟩ := ppNatChars_spec n
  cases hd : digitVal c with
  | none => rw [hd] at hcSome; cases hcSome
  | some d =>
      have hTake := takeNatChars_digits d 1 tail rest hTail hb
      have hVal' : evalDigits d tail = n := by
        simpa [evalDigits, hd] using hVal
      rw [hVal'] at hTake
      refine ⟨col + (1 + tail.length), ?_⟩
      rw [hCs, List.cons_append, lexLoop.eq_def]
      dsimp only
      split <;> first
        | (exfalso; simp [digitVal] at hd; done)
        | (rw [hd]; dsimp only; rw [hTake]; dsimp only
           cases rest with
           | nil => rfl
           | cons r rs => simp only [hb, Bool.false_eq_true, ↓reduceIte])

/-! ## 3. Adjacency Guards & `emitItemsLexOk` -/

inductive NextGuard where
  | any
  | notEq
  | notGt
  | notIdentCont
  deriving DecidableEq, Repr

def validEmitTok : TokKind → Bool
  | .ident x => validV1Name x
  | _ => true

def validEmitItem : V1EmitItem → Bool
  | .tok k => validEmitTok k
  | _ => true

def isKeywordTok : TokKind → Bool
  | .ident _ | .natLit _
  | .lparen | .rparen | .lbracket | .rbracket | .rbrace | .dotLBrace | .pipe
  | .colon | .colonEq | .eqSign | .arrow | .fatArrow | .orOp | .andOp
  | .star | .comma | .dot | .lt | .gt | .atSign => false
  | _ => true

def itemOutGuard : V1EmitItem → NextGuard
  | .sp | .nl | .nl2 | .nlIndent => .any
  | .tok k =>
      match k with
      | .lparen | .rparen | .lbracket | .rbracket | .rbrace | .dotLBrace | .pipe
      | .colonEq | .arrow | .fatArrow | .orOp | .andOp | .star | .comma | .dot
      | .lt | .gt | .atSign => .any
      | .colon => .notEq
      | .eqSign => .notGt
      | _ => .notIdentCont

def guardMetByItem (g : NextGuard) (it : V1EmitItem) : Bool :=
  match g with
  | .any => true
  | .notEq => it != .tok .eqSign && it != .tok .fatArrow
  | .notGt => it != .tok .gt
  | .notIdentCont =>
      match it with
      | .sp | .nl | .nl2 | .nlIndent => true
      | .tok .lparen | .tok .rparen | .tok .lbracket | .tok .rbracket | .tok .rbrace
      | .tok .dotLBrace | .tok .pipe | .tok .colon | .tok .colonEq | .tok .eqSign
      | .tok .arrow | .tok .fatArrow | .tok .orOp | .tok .andOp | .tok .star
      | .tok .comma | .tok .dot | .tok .lt | .tok .gt | .tok .atSign => true
      | _ => false

def emitItemsLexOk (g : NextGuard) : List V1EmitItem → Bool
  | [] => true
  | it :: rest =>
      validEmitItem it && guardMetByItem g it && emitItemsLexOk (itemOutGuard it) rest

def isSepAcc : List V1EmitItem → Bool
  | [] => true
  | it :: _ => guardMetByItem .notIdentCont it && decide (itemOutGuard it = .any)

private theorem keyword_tokToChars_props (k : TokKind) (hk : isKeywordTok k = true) :
    ∃ c tail, tokToChars k = c :: tail ∧
      isIdentStart c = true ∧
      tail.all isIdentCont = true ∧
      keywordOrIdent (c :: tail) = k := by
  cases k <;> first | contradiction | exact ⟨_, _, rfl, rfl, rfl, rfl⟩

private theorem itemToChars_nonempty {it : V1EmitItem} (hv : validEmitItem it = true) :
    ∃ c tail, itemToChars it = c :: tail := by
  cases it with
  | sp | nl | nl2 | nlIndent => exact ⟨_, _, rfl⟩
  | tok k =>
      cases hk : isKeywordTok k with
      | true =>
          obtain ⟨c, tail, hEq, _, _, _⟩ := keyword_tokToChars_props k hk
          exact ⟨c, tail, hEq⟩
      | false =>
          cases k <;> try exact ⟨_, _, rfl⟩
          · rename_i nm
            cases nm with
            | nil => simp [validEmitItem, validEmitTok, validV1Name] at hv
            | cons c tail => exact ⟨c, tail, rfl⟩
          · rename_i n
            obtain ⟨c, tail, hEq, _, _, _⟩ := ppNatChars_spec n
            exact ⟨c, tail, hEq⟩

private theorem head_not_brace {it : V1EmitItem} (hv : validEmitItem it = true)
    {c : Char} {tail : List Char} (hEq : itemToChars it = c :: tail) : c ≠ '{' := by
  cases it with
  | sp | nl | nl2 | nlIndent => injection hEq with h; subst h; decide
  | tok k =>
      simp only [itemToChars] at hEq
      cases hk : isKeywordTok k with
      | true =>
          obtain ⟨c', tail', hEq', hs, _, _⟩ := keyword_tokToChars_props k hk
          rw [hEq'] at hEq; injection hEq with hc; subst hc
          intro h; rw [h] at hs; cases hs
      | false =>
          cases k <;> try (injection hEq with hc; subst hc; decide)
          · rename_i nm
            cases nm with
            | nil => simp [validEmitItem, validEmitTok, validV1Name] at hv
            | cons c' tail' =>
                simp only [validEmitItem, validEmitTok, validV1Name, Bool.and_eq_true] at hv
                have hs := hv.1.1
                injection hEq with hc; subst hc
                intro h; rw [h] at hs; cases hs
          · rename_i n
            simp only [tokToChars] at hEq
            obtain ⟨c', tail', hEq', hd, _, _⟩ := ppNatChars_spec n
            rw [hEq'] at hEq; injection hEq with hc; subst hc
            intro h; rw [h] at hd; cases hd

private theorem head_of_guardMet {g : NextGuard} {it : V1EmitItem}
    (hv : validEmitItem it = true) (hg : guardMetByItem g it = true)
    {c : Char} {tail : List Char} (hEq : itemToChars it = c :: tail) :
    (g = .notEq → c ≠ '=') ∧
    (g = .notGt → c ≠ '>') ∧
    (g = .notIdentCont → isIdentCont c = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hG; subst hG
    cases it with
    | sp | nl | nl2 | nlIndent => injection hEq with hc; subst hc; decide
    | tok k =>
        simp only [itemToChars] at hEq
        cases hk : isKeywordTok k with
        | true =>
            obtain ⟨c', tail', hEq', hs, _, _⟩ := keyword_tokToChars_props k hk
            rw [hEq'] at hEq; injection hEq with hc; subst hc
            intro h; rw [h] at hs; cases hs
        | false =>
            cases k <;> try (simp [guardMetByItem] at hg; done)
            all_goals try (injection hEq with hc; subst hc; decide)
            · rename_i nm
              cases nm with
              | nil => simp [validEmitItem, validEmitTok, validV1Name] at hv
              | cons c' tail' =>
                  simp only [validEmitItem, validEmitTok, validV1Name, Bool.and_eq_true] at hv
                  have hs := hv.1.1
                  injection hEq with hc; subst hc
                  intro h; rw [h] at hs; cases hs
            · rename_i n
              simp only [tokToChars] at hEq
              obtain ⟨c', tail', hEq', hd, _, _⟩ := ppNatChars_spec n
              rw [hEq'] at hEq; injection hEq with hc; subst hc
              intro h; rw [h] at hd; cases hd
  · intro hG; subst hG
    cases it with
    | sp | nl | nl2 | nlIndent => injection hEq with hc; subst hc; decide
    | tok k =>
        simp only [itemToChars] at hEq
        cases hk : isKeywordTok k with
        | true =>
            obtain ⟨c', tail', hEq', hs, _, _⟩ := keyword_tokToChars_props k hk
            rw [hEq'] at hEq; injection hEq with hc; subst hc
            intro h; rw [h] at hs; cases hs
        | false =>
            cases k <;> try (simp [guardMetByItem] at hg; done)
            all_goals try (injection hEq with hc; subst hc; decide)
            · rename_i nm
              cases nm with
              | nil => simp [validEmitItem, validEmitTok, validV1Name] at hv
              | cons c' tail' =>
                  simp only [validEmitItem, validEmitTok, validV1Name, Bool.and_eq_true] at hv
                  have hs := hv.1.1
                  injection hEq with hc; subst hc
                  intro h; rw [h] at hs; cases hs
            · rename_i n
              simp only [tokToChars] at hEq
              obtain ⟨c', tail', hEq', hd, _, _⟩ := ppNatChars_spec n
              rw [hEq'] at hEq; injection hEq with hc; subst hc
              intro h; rw [h] at hd; cases hd
  · intro hG; subst hG
    cases it with
    | sp | nl | nl2 | nlIndent => injection hEq with hc; subst hc; rfl
    | tok k =>
        simp only [itemToChars] at hEq
        cases k <;> first
          | (simp [guardMetByItem] at hg; done)
          | (simp only [tokToChars] at hEq; injection hEq with hc; subst hc; rfl)

private def itemLexSteps : V1EmitItem → Nat
  | .tok _ | .sp | .nl => 1
  | .nl2 => 2
  | .nlIndent => 3

private theorem itemLexSteps_le_length {it : V1EmitItem} (hv : validEmitItem it = true) :
    itemLexSteps it ≤ (itemToChars it).length := by
  cases it with
  | sp | nl | nl2 | nlIndent => decide
  | tok k =>
      obtain ⟨c, tail, hEq⟩ := itemToChars_nonempty (it := .tok k) hv
      simp only [itemLexSteps]
      change 1 ≤ (itemToChars (.tok k)).length
      rw [hEq]; simp

private theorem lexLoop_item_step {it : V1EmitItem} {restItems : List V1EmitItem}
    (hv : validEmitItem it = true)
    (hNext : match restItems with
      | [] => True
      | next :: _ => validEmitItem next = true ∧ guardMetByItem (itemOutGuard it) next = true)
    (fuel line col : Nat) (acc : List Tok) :
    ∃ line' col' acc',
      (match it.tok? with
       | none => acc' = acc
       | some k => ∃ sp, acc' = { kind := k, span := sp } :: acc) ∧
      lexLoop (itemLexSteps it + fuel) line col (itemToChars it ++ renderEmitItemsAux restItems []) acc =
        lexLoop fuel line' col' (renderEmitItemsAux restItems []) acc' := by
  have hRemProps :
      (∀ c rs, renderEmitItemsAux restItems [] = c :: rs → c ≠ '{') ∧
      (itemOutGuard it = .notEq → ∀ c rs, renderEmitItemsAux restItems [] = c :: rs → c ≠ '=') ∧
      (itemOutGuard it = .notGt → ∀ c rs, renderEmitItemsAux restItems [] = c :: rs → c ≠ '>') ∧
      (itemOutGuard it = .notIdentCont →
        match renderEmitItemsAux restItems [] with | [] => True | c :: _ => isIdentCont c = false) := by
    cases restItems with
    | nil =>
        exact ⟨(fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h),
               (fun _ _ _ h => nomatch h), (fun _ => trivial)⟩
    | cons nxt nrest =>
        obtain ⟨hNxtV, hNxtG⟩ := hNext
        obtain ⟨c0, t0, hNxtEq⟩ := itemToChars_nonempty hNxtV
        have hRemEq : renderEmitItemsAux (nxt :: nrest) [] = c0 :: (t0 ++ renderEmitItemsAux nrest []) := by
          simp [renderEmitItemsAux, hNxtEq]
        have hNB := head_not_brace hNxtV hNxtEq
        obtain ⟨hNE, hNG, hNI⟩ := head_of_guardMet hNxtV hNxtG hNxtEq
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c rs h; rw [hRemEq] at h; injection h with hc; subst hc; exact hNB
        · intro hg c rs h; rw [hRemEq] at h; injection h with hc; subst hc; exact hNE hg
        · intro hg c rs h; rw [hRemEq] at h; injection h with hc; subst hc; exact hNG hg
        · intro hg; rw [hRemEq]; exact hNI hg
  cases it with
  | sp =>
      refine ⟨line, col + 1, acc, rfl, ?_⟩
      simp [itemLexSteps, itemToChars, Nat.add_comm 1 fuel, lexLoop]
  | nl =>
      refine ⟨line + 1, 1, acc, rfl, ?_⟩
      simp [itemLexSteps, itemToChars, Nat.add_comm 1 fuel, lexLoop]
  | nl2 =>
      refine ⟨line + 2, 1, acc, rfl, ?_⟩
      have hf : 2 + fuel = (fuel + 1) + 1 := by omega
      rw [show itemLexSteps .nl2 + fuel = (fuel + 1) + 1 from hf]
      simp [itemToChars, lexLoop, Nat.add_assoc]
  | nlIndent =>
      refine ⟨line + 1, 3, acc, rfl, ?_⟩
      have hf : 3 + fuel = ((fuel + 1) + 1) + 1 := by omega
      rw [show itemLexSteps .nlIndent + fuel = ((fuel + 1) + 1) + 1 from hf]
      simp [itemToChars, lexLoop]
  | tok k =>
      have hf : itemLexSteps (.tok k) + fuel = fuel + 1 := Nat.add_comm 1 fuel
      cases hk : isKeywordTok k with
      | true =>
          obtain ⟨c, tail, hEq, hs, htAll, hKw⟩ := keyword_tokToChars_props k hk
          have hOut : itemOutGuard (.tok k) = .notIdentCont := by
            cases k <;> first | contradiction | rfl
          have hb := hRemProps.2.2.2 hOut
          refine ⟨line, col + 1 + tail.length, { kind := k, span := ⟨line, col⟩ } :: acc,
                  ⟨⟨line, col⟩, rfl⟩, ?_⟩
          rw [hf, show itemToChars (.tok k) = c :: tail from hEq, List.cons_append]
          rw [lexLoop_ident_step hs (fun ch hch => List.all_eq_true.mp htAll ch hch) hb, hKw]
      | false =>
          cases k <;> try contradiction
          · -- ident
            rename_i nm
            cases nm with
            | nil => simp [validEmitItem, validEmitTok, validV1Name] at hv
            | cons c tail =>
                simp only [validEmitItem, validEmitTok, validV1Name, Bool.and_eq_true,
                           decide_eq_true_eq] at hv
                obtain ⟨⟨hs, htAll⟩, hKw⟩ := hv
                have hb := hRemProps.2.2.2 rfl
                refine ⟨line, col + 1 + tail.length, { kind := .ident (c :: tail), span := ⟨line, col⟩ } :: acc,
                        ⟨⟨line, col⟩, rfl⟩, ?_⟩
                rw [hf]
                change lexLoop (fuel + 1) line col ((c :: tail) ++ renderEmitItemsAux restItems []) acc = _
                rw [List.cons_append, lexLoop_ident_step hs (fun ch hch => List.all_eq_true.mp htAll ch hch) hb, hKw]
          · -- natLit
            rename_i n
            have hb := hRemProps.2.2.2 rfl
            obtain ⟨col', hStep⟩ := lexLoop_nat_step (fuel := fuel) (line := line) (col := col) (n := n) (acc := acc) hb
            exact ⟨line, col', _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; exact hStep⟩
          · exact ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 2, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · -- colon
            refine ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, ?_⟩
            rw [hf]
            simp only [itemToChars, tokToChars, List.singleton_append]
            cases hR : renderEmitItemsAux restItems [] with
            | nil => rfl
            | cons c rs =>
                have hne : c ≠ '=' := hRemProps.2.1 rfl c rs hR
                conv => lhs; simp only [lexLoop]
                split <;> first | (exfalso; injection ‹_› with hc; exact hne hc) | rfl
          · exact ⟨line, col + 2, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · -- eqSign
            refine ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, ?_⟩
            rw [hf]
            simp only [itemToChars, tokToChars, List.singleton_append]
            cases hR : renderEmitItemsAux restItems [] with
            | nil => rfl
            | cons c rs =>
                have hne : c ≠ '>' := hRemProps.2.2.1 rfl c rs hR
                conv => lhs; simp only [lexLoop]
                split <;> first | (exfalso; injection ‹_› with hc; exact hne hc) | rfl
          · exact ⟨line, col + 2, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 2, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 2, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 2, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · -- dot
            refine ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, ?_⟩
            rw [hf]
            simp only [itemToChars, tokToChars, List.singleton_append]
            cases hR : renderEmitItemsAux restItems [] with
            | nil => rfl
            | cons c rs =>
                have hne : c ≠ '{' := hRemProps.1 c rs hR
                conv => lhs; simp only [lexLoop]
                split <;> first | (exfalso; injection ‹_› with hc; exact hne hc) | rfl
          · exact ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩
          · exact ⟨line, col + 1, _, ⟨⟨line, col⟩, rfl⟩, by rw [hf]; simp [itemToChars, tokToChars, lexLoop]⟩

private def totalLexSteps : List V1EmitItem → Nat
  | [] => 0
  | it :: rest => itemLexSteps it + totalLexSteps rest

private theorem totalLexSteps_le_length :
    ∀ {items : List V1EmitItem} {g : NextGuard},
      emitItemsLexOk g items = true → totalLexSteps items ≤ (renderEmitItemsAux items []).length
  | [], _, _ => Nat.zero_le _
  | it :: rest, g, hOk => by
      simp only [emitItemsLexOk, Bool.and_eq_true] at hOk
      have h1 := itemLexSteps_le_length hOk.1.1
      have h2 := totalLexSteps_le_length hOk.2
      simp only [totalLexSteps, renderEmitItemsAux, List.length_append]
      omega

private theorem nextGuard_of_emitItemsLexOk (g : NextGuard) :
    ∀ (rest : List V1EmitItem),
      emitItemsLexOk g rest = true →
      match rest with
      | [] => True
      | nxt :: _ => validEmitItem nxt = true ∧ guardMetByItem g nxt = true
  | [], _ => trivial
  | nxt :: _, h => by
      simp only [emitItemsLexOk, Bool.and_eq_true] at h
      exact ⟨h.1.1, h.1.2⟩

private theorem lexLoop_items :
    ∀ (items : List V1EmitItem) (g : NextGuard) (extraFuel line col : Nat) (acc : List Tok),
      emitItemsLexOk g items = true →
      ∃ toks : List Tok,
        toks.map (·.kind) = items.filterMap V1EmitItem.tok? ∧
        lexLoop (totalLexSteps items + extraFuel) line col (renderEmitItemsAux items []) acc =
          .ok (acc.reverse ++ toks)
  | [], _, extraFuel, line, col, acc, _ =>
      ⟨[], rfl, by cases extraFuel <;> simp [totalLexSteps, renderEmitItemsAux, lexLoop]⟩
  | it :: rest, g, extraFuel, line, col, acc, hOk => by
      simp only [emitItemsLexOk, Bool.and_eq_true] at hOk
      obtain ⟨⟨hv, _⟩, hRestOk⟩ := hOk
      have hNext := nextGuard_of_emitItemsLexOk (itemOutGuard it) rest hRestOk
      obtain ⟨line', col', acc', hAcc', hStep⟩ :=
        lexLoop_item_step (restItems := rest) hv hNext (totalLexSteps rest + extraFuel) line col acc
      obtain ⟨toksRest, hKinds, hTail⟩ := lexLoop_items rest (itemOutGuard it) extraFuel line' col' acc' hRestOk
      simp only [totalLexSteps, renderEmitItemsAux, Nat.add_assoc]
      rw [hStep, hTail]
      cases hTok : it.tok? with
      | none =>
          rw [hTok] at hAcc'
          subst hAcc'
          exact ⟨toksRest, by simp [List.filterMap, hTok, hKinds], rfl⟩
      | some k =>
          rw [hTok] at hAcc'
          obtain ⟨sp, rfl⟩ := hAcc'
          refine ⟨{ kind := k, span := sp } :: toksRest,
                  by simp [List.filterMap, hTok, hKinds], ?_⟩
          simp [List.reverse_cons, List.append_assoc]

theorem lexChars_renderEmitItems {items : List V1EmitItem}
    (hOk : emitItemsLexOk .any items = true) :
    ∃ toks : List Tok,
      lexChars (renderEmitItems items) = .ok toks ∧
      toks.map (·.kind) = items.filterMap V1EmitItem.tok? := by
  let extra := (renderEmitItems items).length + 1 - totalLexSteps items
  obtain ⟨toks, hKinds, hLoop⟩ := lexLoop_items items .any extra 1 1 [] hOk
  simp only [List.reverse_nil, List.nil_append] at hLoop
  have hFuelEq : totalLexSteps items + extra = (renderEmitItems items).length + 1 := by
    have := totalLexSteps_le_length hOk
    simp only [renderEmitItems, extra] at this ⊢
    omega
  rw [hFuelEq] at hLoop
  exact ⟨toks, hLoop, hKinds⟩

/-! ## 4. `PrettyWf` Implies `emitItemsLexOk` -/

private theorem emitItemsLexOk_notIdentCont_of_sep {acc : List V1EmitItem}
    (hSep : isSepAcc acc = true) (hAcc : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .notIdentCont acc = true := by
  cases acc with
  | nil => rfl
  | cons it rest =>
      simp only [isSepAcc, Bool.and_eq_true, decide_eq_true_eq] at hSep
      simp only [emitItemsLexOk] at hAcc ⊢
      simp only [Bool.and_eq_true] at hAcc ⊢
      exact ⟨⟨hAcc.1.1, hSep.1⟩, hAcc.2⟩

private theorem ppSDimItem_valid {r : SDim} (h : prettySDimWf r = true) :
    validEmitTok (ppSDimItem r) = true ∧ itemOutGuard (.tok (ppSDimItem r)) = .notIdentCont := by
  cases r with
  | zero => exact ⟨rfl, rfl⟩
  | one => exact ⟨rfl, rfl⟩
  | var x => exact ⟨h, rfl⟩

private theorem lexOk_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    isSepAcc (.sp :: acc) = true ∧ emitItemsLexOk .any (.sp :: acc) = true :=
  ⟨rfl, by simp [emitItemsLexOk, validEmitItem, guardMetByItem, itemOutGuard, h]⟩

private theorem lexOk_lparen {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok .lparen :: acc) = true := by
  simp [emitItemsLexOk, validEmitItem, validEmitTok, guardMetByItem, itemOutGuard, h]

private theorem lexOk_rparen {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    isSepAcc (.tok .rparen :: acc) = true ∧ emitItemsLexOk .any (.tok .rparen :: acc) = true :=
  ⟨rfl, by simp [emitItemsLexOk, validEmitItem, validEmitTok, guardMetByItem, itemOutGuard, h]⟩

private theorem lexOk_rbracket {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    isSepAcc (.tok .rbracket :: acc) = true ∧ emitItemsLexOk .any (.tok .rbracket :: acc) = true :=
  ⟨rfl, by simp [emitItemsLexOk, validEmitItem, validEmitTok, guardMetByItem, itemOutGuard, h]⟩

private theorem lexOk_comma_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    isSepAcc (.tok .comma :: .sp :: acc) = true ∧ emitItemsLexOk .any (.tok .comma :: .sp :: acc) = true :=
  ⟨rfl, by simp [emitItemsLexOk, validEmitItem, validEmitTok, guardMetByItem, itemOutGuard, h]⟩

private theorem lexOk_dim {r : SDim} {acc : List V1EmitItem}
    (hr : prettySDimWf r = true) (hSep : isSepAcc acc = true) (hAcc : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok (ppSDimItem r) :: acc) = true := by
  obtain ⟨hrV, hrO⟩ := ppSDimItem_valid hr
  simp only [emitItemsLexOk, validEmitItem, hrV, guardMetByItem, hrO, Bool.true_and]
  exact emitItemsLexOk_notIdentCont_of_sep hSep hAcc

private theorem lexOk_ident {x : Name} {acc : List V1EmitItem}
    (hx : validV1Name x = true) (hSep : isSepAcc acc = true) (hAcc : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok (.ident x) :: acc) = true := by
  simp only [emitItemsLexOk, validEmitItem, validEmitTok, hx, guardMetByItem, itemOutGuard, Bool.true_and]
  exact emitItemsLexOk_notIdentCont_of_sep hSep hAcc

private theorem lexOk_kw_leaf {k : TokKind} {acc : List V1EmitItem}
    (hk : isKeywordTok k = true) (hSep : isSepAcc acc = true) (hAcc : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok k :: acc) = true := by
  have hOut : itemOutGuard (.tok k) = .notIdentCont := by
    cases k <;> first | contradiction | rfl
  have hv : validEmitTok k = true := by
    cases k <;> first | contradiction | rfl
  simp only [emitItemsLexOk, validEmitItem, hv, guardMetByItem, hOut, Bool.true_and]
  exact emitItemsLexOk_notIdentCont_of_sep hSep hAcc

private theorem lexOk_kw_sp {k : TokKind} {acc : List V1EmitItem}
    (hk : isKeywordTok k = true) (hAcc : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok k :: .sp :: acc) = true :=
  lexOk_kw_leaf hk rfl (lexOk_sp hAcc).2

private theorem lexOk_binder1 {x : Name} {body : List V1EmitItem}
    (hx : validV1Name x = true) (hB : emitItemsLexOk .any body = true) :
    isSepAcc (.tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp :: body) = true ∧
    emitItemsLexOk .any (.tok .lparen :: .tok (.ident x) :: .tok .dot :: .sp :: body) = true :=
  ⟨rfl, by simp [emitItemsLexOk, validEmitItem, validEmitTok, hx, guardMetByItem, itemOutGuard, hB]⟩

private theorem lexOk_binder2 {x y : Name} {body : List V1EmitItem}
    (hx : validV1Name x = true) (hy : validV1Name y = true) (hB : emitItemsLexOk .any body = true) :
    isSepAcc (.tok .lparen :: .tok (.ident x) :: .sp :: .tok (.ident y) :: .tok .dot :: .sp :: body) = true ∧
    emitItemsLexOk .any (.tok .lparen :: .tok (.ident x) :: .sp :: .tok (.ident y) :: .tok .dot :: .sp :: body) = true :=
  ⟨rfl, by simp [emitItemsLexOk, validEmitItem, validEmitTok, hx, hy, guardMetByItem, itemOutGuard, hB]⟩

private theorem lexOk_binder3 {x y z : Name} {body : List V1EmitItem}
    (hx : validV1Name x = true) (hy : validV1Name y = true) (hz : validV1Name z = true)
    (hB : emitItemsLexOk .any body = true) :
    isSepAcc (.tok .lparen :: .tok (.ident x) :: .sp :: .tok (.ident y) :: .sp :: .tok (.ident z) :: .tok .dot :: .sp :: body) = true ∧
    emitItemsLexOk .any (.tok .lparen :: .tok (.ident x) :: .sp :: .tok (.ident y) :: .sp :: .tok (.ident z) :: .tok .dot :: .sp :: body) = true :=
  ⟨rfl, by simp [emitItemsLexOk, validEmitItem, validEmitTok, hx, hy, hz, guardMetByItem, itemOutGuard, hB]⟩

local macro "by_wrap_lex" w:ident a:ident hs:ident ha:ident t:ident hst:ident hot:ident " => " body:tacticSeq : tactic =>
  `(tactic| (
      cases $w:ident <;> dsimp only [ppSExprItemsAux, isBareV1Atom]
      · let $t:ident := $a:ident
        have $hst:ident : isSepAcc $t:ident = true := $hs:ident
        have $hot:ident : emitItemsLexOk .any $t:ident = true := $ha:ident
        ($body)
      · refine lexOk_lparen ?_
        let $t:ident := V1EmitItem.tok .rparen :: $a:ident
        have $hst:ident : isSepAcc $t:ident = true := rfl
        have $hot:ident : emitItemsLexOk .any $t:ident = true := (lexOk_rparen $ha:ident).2
        ($body)))

private theorem lexOk_uncond_item {it : V1EmitItem} {acc : List V1EmitItem}
    (hv : validEmitItem it = true) (ho : itemOutGuard it = .any)
    (hAcc : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (it :: acc) = true := by
  conv => lhs; unfold emitItemsLexOk
  simp only [hv, guardMetByItem, ho, hAcc, Bool.and_self]

private theorem lexOk_lbracket {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok .lbracket :: acc) = true :=
  lexOk_uncond_item rfl rfl h

private theorem lexOk_dot {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok .dot :: acc) = true :=
  lexOk_uncond_item rfl rfl h

private theorem lexOk_dotLBrace {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok .dotLBrace :: acc) = true :=
  lexOk_uncond_item rfl rfl h

private theorem lexOk_lt {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok .lt :: acc) = true :=
  lexOk_uncond_item rfl rfl h

private theorem lexOk_gt {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok .gt :: acc) = true :=
  lexOk_uncond_item rfl rfl h

private theorem lexOk_nl {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.nl :: acc) = true :=
  lexOk_uncond_item rfl rfl h

private theorem lexOk_nl2 {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.nl2 :: acc) = true :=
  lexOk_uncond_item rfl rfl h

private theorem lexOk_nlIndent {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.nlIndent :: acc) = true :=
  lexOk_uncond_item rfl rfl h

private theorem lexOk_colon_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok .colon :: .sp :: acc) = true := by
  conv => lhs; unfold emitItemsLexOk
  simp only [validEmitItem, validEmitTok, guardMetByItem, itemOutGuard, Bool.true_and]
  exact (lexOk_sp h).2

private theorem lexOk_eqSign_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok .eqSign :: .sp :: acc) = true := by
  conv => lhs; unfold emitItemsLexOk
  simp only [validEmitItem, validEmitTok, guardMetByItem, itemOutGuard, Bool.true_and]
  exact (lexOk_sp h).2

private theorem lexOk_sp_colon_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.sp :: .tok .colon :: .sp :: acc) = true :=
  (lexOk_sp (lexOk_colon_sp h)).2

private theorem lexOk_sp_arrow_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.sp :: .tok .arrow :: .sp :: acc) = true :=
  (lexOk_sp (lexOk_uncond_item rfl rfl (lexOk_sp h).2)).2

private theorem lexOk_sp_orOp_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.sp :: .tok .orOp :: .sp :: acc) = true :=
  (lexOk_sp (lexOk_uncond_item rfl rfl (lexOk_sp h).2)).2

private theorem lexOk_sp_andOp_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.sp :: .tok .andOp :: .sp :: acc) = true :=
  (lexOk_sp (lexOk_uncond_item rfl rfl (lexOk_sp h).2)).2

private theorem lexOk_sp_pipe_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.sp :: .tok .pipe :: .sp :: acc) = true :=
  (lexOk_sp (lexOk_uncond_item rfl rfl (lexOk_sp h).2)).2

private theorem lexOk_sp_atSign_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.sp :: .tok .atSign :: .sp :: acc) = true :=
  (lexOk_sp (lexOk_uncond_item rfl rfl (lexOk_sp h).2)).2

private theorem lexOk_dot_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (.tok .dot :: .sp :: acc) = true :=
  lexOk_dot (lexOk_sp h).2

private theorem lexOk_rparen_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    isSepAcc (.tok .rparen :: .sp :: acc) = true ∧
    emitItemsLexOk .any (.tok .rparen :: .sp :: acc) = true :=
  lexOk_rparen (lexOk_sp h).2

private theorem lexOk_rbracket_sp {acc : List V1EmitItem} (h : emitItemsLexOk .any acc = true) :
    isSepAcc (.tok .rbracket :: .sp :: acc) = true ∧
    emitItemsLexOk .any (.tok .rbracket :: .sp :: acc) = true :=
  lexOk_rbracket (lexOk_sp h).2

private theorem ppModNameItemsAux_lexOk :
    ∀ (m : ModName) (acc : List V1EmitItem),
      validV1ModName m = true → isSepAcc acc = true → emitItemsLexOk .any acc = true →
      emitItemsLexOk .any (ppModNameItemsAux m acc) = true
  | [], _, hm, _, _ => by simp [validV1ModName] at hm
  | [x], acc, hm, hSep, hAcc => by
      simp only [validV1ModName, List.all_nil, Bool.and_true] at hm
      exact lexOk_ident hm hSep hAcc
  | x :: y :: rest, acc, hm, hSep, hAcc => by
      simp only [validV1ModName, List.all_cons, Bool.and_eq_true] at hm
      have hm' : validV1ModName (y :: rest) = true := by
        simp [validV1ModName, hm.2.1, hm.2.2]
      have ih := ppModNameItemsAux_lexOk (y :: rest) acc hm' hSep hAcc
      exact lexOk_ident hm.1 rfl (lexOk_dot ih)

private theorem ppSLvlItemsAux_lexOk :
    ∀ (l : SLvl) (wrap : Bool) (acc : List V1EmitItem),
      prettySLvlWf l = true → isSepAcc acc = true → emitItemsLexOk .any acc = true →
      emitItemsLexOk .any (ppSLvlItemsAux wrap l acc) = true
  | .nat n, _, acc, _, hSep, hAcc => by
      dsimp only [ppSLvlItemsAux]
      exact emitItemsLexOk_notIdentCont_of_sep hSep hAcc
  | .var x, _, acc, hl, hSep, hAcc => by
      simp only [prettySLvlWf] at hl
      exact lexOk_ident hl hSep hAcc
  | .succ l, wrap, acc, hl, hSep, hAcc => by
      simp only [prettySLvlWf] at hl
      cases wrap <;> dsimp only [ppSLvlItemsAux]
      · exact lexOk_kw_sp rfl (ppSLvlItemsAux_lexOk l true acc hl hSep hAcc)
      · exact lexOk_lparen (lexOk_kw_sp rfl (ppSLvlItemsAux_lexOk l true _ hl rfl (lexOk_rparen hAcc).2))
  | .lmax a b, wrap, acc, hl, hSep, hAcc => by
      simp only [prettySLvlWf, Bool.and_eq_true] at hl
      have hx : validV1Name ['m', 'a', 'x'] = true := rfl
      cases wrap <;> dsimp only [ppSLvlItemsAux]
      · have ihB := ppSLvlItemsAux_lexOk b true acc hl.2 hSep hAcc
        have ihA := ppSLvlItemsAux_lexOk a true _ hl.1 rfl (lexOk_sp ihB).2
        exact lexOk_ident hx rfl (lexOk_sp ihA).2
      · have ihB := ppSLvlItemsAux_lexOk b true _ hl.2 rfl (lexOk_rparen hAcc).2
        have ihA := ppSLvlItemsAux_lexOk a true _ hl.1 rfl (lexOk_sp ihB).2
        exact lexOk_lparen (lexOk_ident hx rfl (lexOk_sp ihA).2)

private theorem ppSLvlListRestItemsAux_lexOk :
    ∀ (ls : List SLvl) (acc : List V1EmitItem),
      ls.all prettySLvlWf = true → emitItemsLexOk .any acc = true →
      isSepAcc (ppSLvlListRestItemsAux ls acc) = true ∧
      emitItemsLexOk .any (ppSLvlListRestItemsAux ls acc) = true
  | [], acc, _, hAcc =>
      ⟨rfl, lexOk_uncond_item rfl rfl hAcc⟩
  | l :: ls, acc, hls, hAcc => by
      simp only [List.all_cons, Bool.and_eq_true] at hls
      obtain ⟨hSepR, hOkR⟩ := ppSLvlListRestItemsAux_lexOk ls acc hls.2 hAcc
      have hL := ppSLvlItemsAux_lexOk l false _ hls.1 hSepR hOkR
      exact lexOk_comma_sp hL

private theorem ppSLvlInstItemsAux_lexOk (ls : List SLvl) (acc : List V1EmitItem)
    (hls : ls.all prettySLvlWf = true) (hSep : isSepAcc acc = true) (hAcc : emitItemsLexOk .any acc = true) :
    isSepAcc (ppSLvlInstItemsAux ls acc) = true ∧
    emitItemsLexOk .any (ppSLvlInstItemsAux ls acc) = true := by
  cases ls with
  | nil => exact ⟨hSep, hAcc⟩
  | cons l rest =>
      simp only [List.all_cons, Bool.and_eq_true] at hls
      obtain ⟨hSepR, hOkR⟩ := ppSLvlListRestItemsAux_lexOk rest acc hls.2 hAcc
      have hL := ppSLvlItemsAux_lexOk l false _ hls.1 hSepR hOkR
      exact ⟨rfl, lexOk_dotLBrace hL⟩

private theorem ppSLvlParamsRestItemsAux_lexOk :
    ∀ (ps : List Name) (acc : List V1EmitItem),
      ps.all validV1Name = true → emitItemsLexOk .any acc = true →
      isSepAcc (ppSLvlParamsRestItemsAux ps acc) = true ∧
      emitItemsLexOk .any (ppSLvlParamsRestItemsAux ps acc) = true
  | [], acc, _, hAcc =>
      ⟨rfl, lexOk_uncond_item rfl rfl hAcc⟩
  | p :: ps, acc, hps, hAcc => by
      simp only [List.all_cons, Bool.and_eq_true] at hps
      obtain ⟨hSepR, hOkR⟩ := ppSLvlParamsRestItemsAux_lexOk ps acc hps.2 hAcc
      exact lexOk_comma_sp (lexOk_ident hps.1 hSepR hOkR)

private theorem ppSLvlParamsItemsAux_lexOk (ps : List Name) (acc : List V1EmitItem)
    (hps : ps.all validV1Name = true) (hSep : isSepAcc acc = true) (hAcc : emitItemsLexOk .any acc = true) :
    isSepAcc (ppSLvlParamsItemsAux ps acc) = true ∧
    emitItemsLexOk .any (ppSLvlParamsItemsAux ps acc) = true := by
  cases ps with
  | nil => exact ⟨hSep, hAcc⟩
  | cons p rest =>
      simp only [List.all_cons, Bool.and_eq_true] at hps
      obtain ⟨hSepR, hOkR⟩ := ppSLvlParamsRestItemsAux_lexOk rest acc hps.2 hAcc
      exact ⟨rfl, lexOk_dotLBrace (lexOk_ident hps.1 hSepR hOkR)⟩

private theorem ppSCofItemsAux_lexOk :
    ∀ (φ : SCof) (acc : List V1EmitItem),
      prettySCofWf φ = true → isSepAcc acc = true → emitItemsLexOk .any acc = true →
      emitItemsLexOk .any (ppSCofItemsAux φ acc) = true
  | .eq r s, acc, hφ, hSep, hAcc => by
      simp only [prettySCofWf, Bool.and_eq_true] at hφ
      exact lexOk_dim hφ.1 rfl (lexOk_sp (lexOk_eqSign_sp (lexOk_dim hφ.2 hSep hAcc))).2
  | .or a b, acc, hφ, _, hAcc => by
      simp only [prettySCofWf, Bool.and_eq_true] at hφ
      have ihB := ppSCofItemsAux_lexOk b _ hφ.2 rfl (lexOk_rparen hAcc).2
      exact lexOk_lparen (ppSCofItemsAux_lexOk a _ hφ.1 rfl (lexOk_sp_orOp_sp ihB))
  | .and a b, acc, hφ, _, hAcc => by
      simp only [prettySCofWf, Bool.and_eq_true] at hφ
      have ihB := ppSCofItemsAux_lexOk b _ hφ.2 rfl (lexOk_rparen hAcc).2
      exact lexOk_lparen (ppSCofItemsAux_lexOk a _ hφ.1 rfl (lexOk_sp_andOp_sp ihB))
  | .all i a, acc, hφ, _, hAcc => by
      simp only [prettySCofWf, Bool.and_eq_true] at hφ
      have ihA := ppSCofItemsAux_lexOk a _ hφ.2 rfl (lexOk_rparen hAcc).2
      exact lexOk_lparen (lexOk_kw_sp rfl (lexOk_ident hφ.1 rfl (lexOk_dot_sp ihA)))

private theorem ppSExprItemsAux_lexOk (e : SExpr) :
    prettySExprWf e = true →
    ∀ (wrap : Bool) (acc : List V1EmitItem),
      isSepAcc acc = true → emitItemsLexOk .any acc = true →
      emitItemsLexOk .any (ppSExprItemsAux wrap e acc) = true := by
  induction e with
  | empty | unit | bool | nat | s1 | tt | true | false | zero | nil | base | north | south | abort =>
      intro _ wrap acc hSep hAcc
      cases wrap <;> exact lexOk_kw_leaf rfl hSep hAcc
  | natLit k =>
      intro _ wrap acc hSep hAcc
      cases wrap <;> exact emitItemsLexOk_notIdentCont_of_sep hSep hAcc
  | var x ls =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      obtain ⟨hSepI, hOkI⟩ := ppSLvlInstItemsAux_lexOk ls acc hWf.2 hSep hAcc
      cases wrap <;> exact lexOk_ident hWf.1 hSepI hOkI
  | qvar m x ls =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      obtain ⟨hSepI, hOkI⟩ := ppSLvlInstItemsAux_lexOk ls acc hWf.2 hSep hAcc
      have hX := lexOk_ident hWf.1.2 hSepI hOkI
      cases wrap <;> exact ppModNameItemsAux_lexOk m _ hWf.1.1 rfl (lexOk_dot hX)
  | pair a b ihA ihB =>
      intro hWf wrap acc _ hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      cases wrap <;> exact lexOk_lparen (ihA hWf.1 false _ rfl (lexOk_comma_sp (ihB hWf.2 false _ rfl (lexOk_rparen hAcc).2)).2)
  | ann t A ihT ihA =>
      intro hWf wrap acc _ hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      have h1 := ihA hWf.2 false _ rfl (lexOk_rparen hAcc).2
      cases wrap <;> exact lexOk_lparen (ihT hWf.1 false _ rfl (lexOk_sp_colon_sp h1))
  | u l | cEmpty l | cUnit l | cBool l | cNat l | cS1 l =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact lexOk_kw_sp rfl (ppSLvlItemsAux_lexOk l true tail hWf hSt hOt)
  | cU l j =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact lexOk_kw_sp rfl (ppSLvlItemsAux_lexOk l true _ hWf.1 rfl (lexOk_sp (ppSLvlItemsAux_lexOk j true tail hWf.2 hSt hOt)).2)
  | el a ih | lift a ih | list a ih | cList a ih | succ a ih | inl a ih | inr a ih
  | fst a ih | snd a ih | susp a ih | cSusp a ih | trunc a ih | cTrunc a ih
  | inTrunc a ih | quotIn a ih | inlP a ih | inrP a ih =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact lexOk_kw_sp rfl (ih hWf true tail hSt hOt)
  | sum a b ihA ihB | cSum a b ihA ihB | cons a b ihA ihB =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact lexOk_kw_sp rfl (ihA hWf.1 true _ rfl (lexOk_sp (ihB hWf.2 true tail hSt hOt)).2)
  | app f u ihF ihU =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact ihF hWf.1 true _ rfl (lexOk_sp (ihU hWf.2 true tail hSt hOt)).2
  | loop r =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact lexOk_kw_sp rfl (lexOk_dim hWf hSt hOt)
  | merid a r ih =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact lexOk_kw_sp rfl (ih hWf.1 true _ rfl (lexOk_sp (lexOk_dim hWf.2 hSt hOt)).2)
  | papp p r ih =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact ih hWf.1 true _ rfl (lexOk_sp_atSign_sp (lexOk_dim hWf.2 hSt hOt))
  | squash x y r ihX ihY =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact lexOk_kw_sp rfl (ihX hWf.1.1 true _ rfl
        (lexOk_sp (ihY hWf.1.2 true _ rfl (lexOk_sp (lexOk_dim hWf.2 hSt hOt)).2)).2)
  | pi x A B ihA ihB =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hMid := (lexOk_rparen (lexOk_sp_arrow_sp (ihB hWf.2 false tail hSt hOt))).2
      exact lexOk_kw_sp rfl (lexOk_lparen (lexOk_ident hWf.1.1 rfl (lexOk_sp_colon_sp (ihA hWf.1.2 false _ rfl hMid))))
  | cPi x A B ihA ihB =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hMid := (lexOk_rparen (lexOk_sp_arrow_sp (ihB hWf.2 false tail hSt hOt))).2
      exact lexOk_kw_sp rfl (lexOk_lparen (lexOk_ident hWf.1.1 rfl (lexOk_sp_colon_sp (ihA hWf.1.2 false _ rfl hMid))))
  | sigma x A B ihA ihB =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hMid := (lexOk_rparen (lexOk_sp (lexOk_uncond_item (it := .tok .star) rfl rfl (lexOk_sp (ihB hWf.2 false tail hSt hOt)).2)).2).2
      exact lexOk_kw_sp rfl (lexOk_lparen (lexOk_ident hWf.1.1 rfl (lexOk_sp_colon_sp (ihA hWf.1.2 false _ rfl hMid))))
  | cSigma x A B ihA ihB =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hMid := (lexOk_rparen (lexOk_sp (lexOk_uncond_item (it := .tok .star) rfl rfl (lexOk_sp (ihB hWf.2 false tail hSt hOt)).2)).2).2
      exact lexOk_kw_sp rfl (lexOk_lparen (lexOk_ident hWf.1.1 rfl (lexOk_sp_colon_sp (ihA hWf.1.2 false _ rfl hMid))))
  | lam x A B ihA ihB =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hMid := (lexOk_rparen (lexOk_sp (lexOk_uncond_item (it := .tok .fatArrow) rfl rfl (lexOk_sp (ihB hWf.2 false tail hSt hOt)).2)).2).2
      exact lexOk_kw_sp rfl (lexOk_lparen (lexOk_ident hWf.1.1 rfl (lexOk_sp_colon_sp (ihA hWf.1.2 false _ rfl hMid))))
  | plam i t ih =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hGt := lexOk_gt (lexOk_sp (ih hWf.2 false tail hSt hOt)).2
      exact lexOk_lt (lexOk_ident hWf.1 rfl hGt)
  | pathP i A a0 a1 ihA ih0 ih1 | cPathP i A a0 a1 ihA ih0 ih1 =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1
        (ihA hWf.1.1.2 false _ rfl
          (lexOk_rparen_sp (ih0 hWf.1.2 true _ rfl
            (lexOk_sp (ih1 hWf.2 true tail hSt hOt)).2)).2)).2
  | id A a0 a1 ihA ih0 ih1 | cId A a0 a1 ihA ih0 ih1 =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact lexOk_kw_sp rfl (ihA hWf.1.1 true _ rfl
        (lexOk_sp (ih0 hWf.1.2 true _ rfl (lexOk_sp (ih1 hWf.2 true tail hSt hOt)).2)).2)
  | idIn φ p ihP =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact lexOk_kw_sp rfl (lexOk_lbracket
        (ppSCofItemsAux_lexOk φ _ hWf.1 rfl
          (lexOk_rbracket_sp (ihP hWf.2 true tail hSt hOt)).2))
  | glue φ T e B ihT ihE ihB | cGlue φ T e B ihT ihE ihB =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hB := ihB hWf.2 true tail hSt hOt
      have hCl := (lexOk_rparen (lexOk_rbracket_sp hB).2).2
      have hE := ihE hWf.1.2 false _ rfl hCl
      have hT := ihT hWf.1.1.2 false _ rfl (lexOk_comma_sp hE).2
      exact lexOk_kw_sp rfl (lexOk_lbracket (ppSCofItemsAux_lexOk φ _ hWf.1.1.1 rfl (lexOk_sp_arrow_sp (lexOk_lparen hT))))
  | glueTm φ T e t B a ihT ihE ihTm ihB ihA =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hB := ihB hWf.1.2 true _ rfl (lexOk_sp (ihA hWf.2 true tail hSt hOt)).2
      have hCl := (lexOk_rparen (lexOk_rbracket_sp hB).2).2
      have hTm := ihTm hWf.1.1.2 false _ rfl hCl
      have hE := ihE hWf.1.1.1.2 false _ rfl (lexOk_comma_sp hTm).2
      have hT := ihT hWf.1.1.1.1.2 false _ rfl (lexOk_comma_sp hE).2
      exact lexOk_kw_sp rfl (lexOk_lbracket (ppSCofItemsAux_lexOk φ _ hWf.1.1.1.1.1 rfl (lexOk_sp_arrow_sp (lexOk_lparen hT))))
  | unglue φ e B g ihE ihB ihG =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hB := ihB hWf.1.2 true _ rfl (lexOk_sp (ihG hWf.2 true tail hSt hOt)).2
      have hE := ihE hWf.1.1.2 false _ rfl (lexOk_rbracket_sp hB).2
      exact lexOk_kw_sp rfl (lexOk_lbracket (ppSCofItemsAux_lexOk φ _ hWf.1.1.1 rfl (lexOk_sp_arrow_sp hE)))
  | split φ t ψ u ihT ihU =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail _hSt hOt =>
      have hU := ihU hWf.2 false _ rfl (lexOk_rbracket hOt).2
      have hCof2 := ppSCofItemsAux_lexOk ψ _ hWf.1.2 rfl (lexOk_sp_arrow_sp hU)
      have hT := ihT hWf.1.1.2 false _ rfl (lexOk_sp_pipe_sp hCof2)
      exact lexOk_kw_sp rfl (lexOk_lbracket (ppSCofItemsAux_lexOk φ _ hWf.1.1.1 rfl (lexOk_sp_arrow_sp hT)))
  | com i A r r' φ j t b ihA ihT ihB =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hT := ihT hWf.1.2 false _ rfl (lexOk_rbracket_sp (ihB hWf.2 true tail hSt hOt)).2
      have hJ := lexOk_ident hWf.1.1.2 rfl (lexOk_dot_sp hT)
      have hCof := ppSCofItemsAux_lexOk φ _ hWf.1.1.1.2 rfl (lexOk_sp_arrow_sp hJ)
      have hR' := lexOk_dim hWf.1.1.1.1.2 rfl (lexOk_sp (lexOk_lbracket hCof)).2
      have hR := lexOk_dim hWf.1.1.1.1.1.2 rfl (lexOk_sp hR').2
      have hA := ihA hWf.1.1.1.1.1.1.2 false _ rfl (lexOk_rparen_sp hR).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1.1.1.1 hA).2
  | fhcom A r r' φ j t b ihA ihT ihB | hcom A r r' φ j t b ihA ihT ihB =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hT := ihT hWf.1.2 false _ rfl (lexOk_rbracket_sp (ihB hWf.2 true tail hSt hOt)).2
      have hJ := lexOk_ident hWf.1.1.2 rfl (lexOk_dot_sp hT)
      have hCof := ppSCofItemsAux_lexOk φ _ hWf.1.1.1.2 rfl (lexOk_sp_arrow_sp hJ)
      have hR' := lexOk_dim hWf.1.1.1.1.2 rfl (lexOk_sp (lexOk_lbracket hCof)).2
      have hR := lexOk_dim hWf.1.1.1.1.1.2 rfl (lexOk_sp hR').2
      exact lexOk_kw_sp rfl (ihA hWf.1.1.1.1.1.1 true _ rfl (lexOk_sp hR).2)
  | coe i A r r' b ihA ihB | coeSusp i A r r' b ihA ihB | coeTrunc i A r r' b ihA ihB =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hR' := lexOk_dim hWf.1.2 rfl (lexOk_sp (ihB hWf.2 true tail hSt hOt)).2
      have hR := lexOk_dim hWf.1.1.2 rfl (lexOk_sp hR').2
      have hA := ihA hWf.1.1.1.2 false _ rfl (lexOk_rparen_sp hR).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1 hA).2
  | coeId i A a0 a1 r r' b ihA ih0 ih1 ihB =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hR' := lexOk_dim hWf.1.2 rfl (lexOk_sp (ihB hWf.2 true tail hSt hOt)).2
      have hR := lexOk_dim hWf.1.1.2 rfl (lexOk_sp hR').2
      have h1 := ih1 hWf.1.1.1.2 false _ rfl (lexOk_rparen_sp hR).2
      have h0 := ih0 hWf.1.1.1.1.2 false _ rfl (lexOk_comma_sp h1).2
      have hA := ihA hWf.1.1.1.1.1.2 false _ rfl (lexOk_comma_sp h0).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1.1.1 hA).2
  | quot A x y R ihA ihR | cQuot A x y R ihA ihR =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail _hSt hOt =>
      exact lexOk_kw_sp rfl (ihA hWf.1.1.1 true _ rfl
        (lexOk_sp (lexOk_binder2 hWf.1.1.2 hWf.1.2
          (ihR hWf.2 false _ rfl (lexOk_rparen hOt).2)).2).2)
  | quotEq a0 a1 rel r ih0 ih1 ihRel | glueP a0 a1 rel r ih0 ih1 ihRel =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact lexOk_kw_sp rfl (ih0 hWf.1.1.1 true _ rfl
        (lexOk_sp (ih1 hWf.1.1.2 true _ rfl
          (lexOk_sp (ihRel hWf.1.2 true _ rfl (lexOk_sp (lexOk_dim hWf.2 hSt hOt)).2)).2)).2)
  | quotTrunc x y p q r s ihX ihY ihP ihQ =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hS := lexOk_dim hWf.2 hSt hOt
      have hR := lexOk_dim hWf.1.2 rfl (lexOk_sp hS).2
      have hQ := ihQ hWf.1.1.2 true _ rfl (lexOk_sp hR).2
      have hP := ihP hWf.1.1.1.2 true _ rfl (lexOk_sp hQ).2
      have hY := ihY hWf.1.1.1.1.2 true _ rfl (lexOk_sp hP).2
      exact lexOk_kw_sp rfl (ihX hWf.1.1.1.1.1 true _ rfl (lexOk_sp hY).2)
  | coeQuot i A x y R r r' b ihA ihR ihB =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hR' := lexOk_dim hWf.1.2 rfl (lexOk_sp (ihB hWf.2 true tail hSt hOt)).2
      have hR := lexOk_dim hWf.1.1.2 rfl (lexOk_sp hR').2
      have hRel := ihR hWf.1.1.1.2 false _ rfl (lexOk_rparen (lexOk_rparen_sp hR).2).2
      have hBnd := (lexOk_binder2 hWf.1.1.1.1.1.2 hWf.1.1.1.1.2 hRel).2
      have hA := ihA hWf.1.1.1.1.1.1.2 false _ rfl (lexOk_comma_sp hBnd).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1.1.1.1 hA).2
  | pushout A B C f g ihA ihB ihC ihF ihG | cPushout A B C f g ihA ihB ihC ihF ihG =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hG := ihG hWf.2 true tail hSt hOt
      have hF := ihF hWf.1.2 true _ rfl (lexOk_sp hG).2
      have hC := ihC hWf.1.1.2 true _ rfl (lexOk_sp hF).2
      have hB := ihB hWf.1.1.1.2 true _ rfl (lexOk_sp hC).2
      exact lexOk_kw_sp rfl (ihA hWf.1.1.1.1 true _ rfl (lexOk_sp hB).2)
  | coePushout i A B C f g r r' b ihA ihB ihC ihF ihG ihBb =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hR' := lexOk_dim hWf.1.2 rfl (lexOk_sp (ihBb hWf.2 true tail hSt hOt)).2
      have hR := lexOk_dim hWf.1.1.2 rfl (lexOk_sp hR').2
      have hG := ihG hWf.1.1.1.2 false _ rfl (lexOk_rparen_sp hR).2
      have hF := ihF hWf.1.1.1.1.2 false _ rfl (lexOk_comma_sp hG).2
      have hC := ihC hWf.1.1.1.1.1.2 false _ rfl (lexOk_comma_sp hF).2
      have hB := ihB hWf.1.1.1.1.1.1.2 false _ rfl (lexOk_comma_sp hC).2
      have hA := ihA hWf.1.1.1.1.1.1.1.2 false _ rfl (lexOk_comma_sp hB).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1.1.1.1.1 hA).2
  | emptyRec x C t ihC ihT =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1
        (ihC hWf.1.2 false _ rfl (lexOk_rparen_sp (ihT hWf.2 true tail hSt hOt)).2)).2
  | boolRec x C t u0 u1 ihC ihT ih0 ih1 =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have h1 := ih1 hWf.2 true tail hSt hOt
      have h0 := ih0 hWf.1.2 true _ rfl (lexOk_sp h1).2
      have hT := ihT hWf.1.1.2 true _ rfl (lexOk_sp h0).2
      have hC := ihC hWf.1.1.1.2 false _ rfl (lexOk_rparen_sp hT).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1 hC).2
  | natRec x C z k r s t ihC ihZ ihS ihT =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hS := ihS hWf.1.2 false _ rfl (lexOk_rparen_sp (ihT hWf.2 true tail hSt hOt)).2
      have hBnd2 := (lexOk_binder2 hWf.1.1.1.2 hWf.1.1.2 hS).2
      have hZ := ihZ hWf.1.1.1.1.2 true _ rfl (lexOk_sp hBnd2).2
      have hC := ihC hWf.1.1.1.1.1.2 false _ rfl (lexOk_rparen_sp hZ).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1.1.1 hC).2
  | sumRec x C a u b v t ihC ihU ihV ihT =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hV := ihV hWf.1.2 false _ rfl (lexOk_rparen_sp (ihT hWf.2 true tail hSt hOt)).2
      have hBnd3 := (lexOk_binder1 hWf.1.1.2 hV).2
      have hU := ihU hWf.1.1.1.2 false _ rfl (lexOk_rparen_sp hBnd3).2
      have hBnd2 := (lexOk_binder1 hWf.1.1.1.1.2 hU).2
      have hC := ihC hWf.1.1.1.1.1.2 false _ rfl (lexOk_rparen_sp hBnd2).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1.1.1 hC).2
  | listRec x C z h t r c xs ihC ihZ ihCons ihXs =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hCons := ihCons hWf.1.2 false _ rfl (lexOk_rparen_sp (ihXs hWf.2 true tail hSt hOt)).2
      have hBnd2 := (lexOk_binder3 hWf.1.1.1.1.2 hWf.1.1.1.2 hWf.1.1.2 hCons).2
      have hZ := ihZ hWf.1.1.1.1.1.2 true _ rfl (lexOk_sp hBnd2).2
      have hC := ihC hWf.1.1.1.1.1.1.2 false _ rfl (lexOk_rparen_sp hZ).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1.1.1.1 hC).2
  | s1Rec x C b i l sc ihC ihB ihL ihSc =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hL := ihL hWf.1.2 false _ rfl (lexOk_rparen_sp (ihSc hWf.2 true tail hSt hOt)).2
      have hBnd2 := (lexOk_binder1 hWf.1.1.2 hL).2
      have hB := ihB hWf.1.1.1.2 true _ rfl (lexOk_sp hBnd2).2
      have hC := ihC hWf.1.1.1.1.2 false _ rfl (lexOk_rparen_sp hB).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1.1 hC).2
  | suspRec x C nT sT a i m sc ihC ihN ihS ihM ihSc =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hM := ihM hWf.1.2 false _ rfl (lexOk_rparen_sp (ihSc hWf.2 true tail hSt hOt)).2
      have hBnd2 := (lexOk_binder2 hWf.1.1.1.2 hWf.1.1.2 hM).2
      have hS := ihS hWf.1.1.1.1.2 true _ rfl (lexOk_sp hBnd2).2
      have hN := ihN hWf.1.1.1.1.1.2 true _ rfl (lexOk_sp hS).2
      have hC := ihC hWf.1.1.1.1.1.1.2 false _ rfl (lexOk_rparen_sp hN).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1.1.1.1 hC).2
  | truncRec x C a f sq sc ihC ihF ihSq ihSc =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hSq := ihSq hWf.1.2 true _ rfl (lexOk_sp (ihSc hWf.2 true tail hSt hOt)).2
      have hF := ihF hWf.1.1.2 false _ rfl (lexOk_rparen_sp hSq).2
      have hBnd2 := (lexOk_binder1 hWf.1.1.1.2 hF).2
      have hC := ihC hWf.1.1.1.1.2 false _ rfl (lexOk_rparen_sp hBnd2).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1.1 hC).2
  | idRec y p C A a0 d e ihC ihA ih0 ihD ihE =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hD := ihD hWf.1.2 true _ rfl (lexOk_sp (ihE hWf.2 true tail hSt hOt)).2
      have h0 := ih0 hWf.1.1.2 true _ rfl (lexOk_sp hD).2
      have hA := ihA hWf.1.1.1.2 true _ rfl (lexOk_sp h0).2
      have hC := ihC hWf.1.1.1.1.2 false _ rfl (lexOk_rparen_sp hA).2
      exact lexOk_kw_sp rfl (lexOk_binder2 hWf.1.1.1.1.1.1 hWf.1.1.1.1.1.2 hC).2
  | quotRec x C a f eq tr sc ihC ihF ihEq ihTr ihSc =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hTr := ihTr hWf.1.2 true _ rfl (lexOk_sp (ihSc hWf.2 true tail hSt hOt)).2
      have hEq := ihEq hWf.1.1.2 true _ rfl (lexOk_sp hTr).2
      have hF := ihF hWf.1.1.1.2 false _ rfl (lexOk_rparen_sp hEq).2
      have hBnd2 := (lexOk_binder1 hWf.1.1.1.1.2 hF).2
      have hC := ihC hWf.1.1.1.1.1.2 false _ rfl (lexOk_rparen_sp hBnd2).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1.1.1 hC).2
  | pushoutRec x M a fl b fr c i fg sc ihM ihFl ihFr ihFg ihSc =>
      intro hWf wrap acc hSep hAcc
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      by_wrap_lex wrap acc hSep hAcc tail hSt hOt =>
      have hFg := ihFg hWf.1.2 false _ rfl (lexOk_rparen_sp (ihSc hWf.2 true tail hSt hOt)).2
      have hBnd4 := (lexOk_binder2 hWf.1.1.1.2 hWf.1.1.2 hFg).2
      have hFr := ihFr hWf.1.1.1.1.2 false _ rfl (lexOk_rparen_sp hBnd4).2
      have hBnd3 := (lexOk_binder1 hWf.1.1.1.1.1.2 hFr).2
      have hFl := ihFl hWf.1.1.1.1.1.1.2 false _ rfl (lexOk_rparen_sp hBnd3).2
      have hBnd2 := (lexOk_binder1 hWf.1.1.1.1.1.1.1.2 hFl).2
      have hM := ihM hWf.1.1.1.1.1.1.1.1.2 false _ rfl (lexOk_rparen_sp hBnd2).2
      exact lexOk_kw_sp rfl (lexOk_binder1 hWf.1.1.1.1.1.1.1.1.1 hM).2

private theorem ppSDeclItemsAux_lexOk (d : SDecl) (acc : List V1EmitItem)
    (hd : prettySDeclWf d = true) (hSep : isSepAcc acc = true) (hAcc : emitItemsLexOk .any acc = true) :
    emitItemsLexOk .any (ppSDeclItemsAux d acc) = true := by
  simp only [prettySDeclWf, Bool.and_eq_true] at hd
  obtain ⟨⟨⟨hNm, hLps⟩, hTyWf⟩, hBodyWf⟩ := hd
  have hBodyTail : isSepAcc (match d.body with | none => acc | some b => .sp :: .tok .colonEq :: .nlIndent :: ppSExprItemsAux false b acc) = true ∧
                   emitItemsLexOk .any (match d.body with | none => acc | some b => .sp :: .tok .colonEq :: .nlIndent :: ppSExprItemsAux false b acc) = true := by
    cases hb : d.body with
    | none => exact ⟨hSep, hAcc⟩
    | some b =>
        rw [hb] at hBodyWf
        have hbWf : prettySExprWf b = true := by
          cases hk : d.kind <;> rw [hk] at hBodyWf <;> first | contradiction | exact hBodyWf
        have hBOk := ppSExprItemsAux_lexOk b hbWf false acc hSep hAcc
        exact ⟨rfl, (lexOk_sp (lexOk_uncond_item rfl rfl (lexOk_nlIndent hBOk))).2⟩
  have hTyOk := ppSExprItemsAux_lexOk d.ty hTyWf false _ hBodyTail.1 hBodyTail.2
  obtain ⟨hSepLps, hOkLps⟩ := ppSLvlParamsItemsAux_lexOk d.levelParams _ hLps rfl (lexOk_sp_colon_sp hTyOk)
  have hId := lexOk_ident hNm hSepLps hOkLps
  have hKw : isKeywordTok (declKindTok d.kind) = true := by cases d.kind <;> rfl
  exact lexOk_kw_sp hKw hId

private theorem ppSDeclsItemsAux_lexOk :
    ∀ (ds : List SDecl) (acc : List V1EmitItem),
      ds.all prettySDeclWf = true → isSepAcc acc = true → emitItemsLexOk .any acc = true →
      emitItemsLexOk .any (ppSDeclsItemsAux ds acc) = true
  | [], acc, _, _, hAcc => hAcc
  | [d], acc, hds, hSep, hAcc => by
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hds
      exact ppSDeclItemsAux_lexOk d acc hds hSep hAcc
  | d :: d2 :: rest, acc, hds, hSep, hAcc => by
      simp only [List.all_cons, Bool.and_eq_true] at hds
      have hRestWf : (d2 :: rest).all prettySDeclWf = true := by
        simp [hds.2.1, hds.2.2]
      have ih := ppSDeclsItemsAux_lexOk (d2 :: rest) acc hRestWf hSep hAcc
      exact ppSDeclItemsAux_lexOk d _ hds.1 rfl (lexOk_nl2 ih)

private theorem ppSImportsItemsAux_lexOk :
    ∀ (imps : List (Span × ModName)) (acc : List V1EmitItem),
      imps.all (fun p => validV1ModName p.2) = true → emitItemsLexOk .any acc = true →
      emitItemsLexOk .any (ppSImportsItemsAux imps acc) = true
  | [], acc, _, hAcc => hAcc
  | (_, imp) :: rest, acc, himps, hAcc => by
      simp only [List.all_cons, Bool.and_eq_true] at himps
      have ih := ppSImportsItemsAux_lexOk rest acc himps.2 hAcc
      exact lexOk_kw_sp rfl (ppModNameItemsAux_lexOk imp _ himps.1 rfl (lexOk_nl ih))

theorem prettySModuleItems_lexOk {m : SModule} (hWf : PrettyWf m = true) :
    emitItemsLexOk .any (prettySModuleItems m) = true := by
  simp only [PrettyWf, Bool.and_eq_true] at hWf
  obtain ⟨⟨hMod, hImps⟩, hDecls⟩ := hWf
  have hNl : emitItemsLexOk .any [.nl] = true := rfl
  have hAfter := ppSDeclsItemsAux_lexOk m.decls [.nl] hDecls rfl hNl
  have hImpsDecls : emitItemsLexOk .any
      (if m.imports.isEmpty then ppSDeclsItemsAux m.decls [.nl]
       else ppSImportsItemsAux m.imports (.nl :: ppSDeclsItemsAux m.decls [.nl])) = true := by
    cases m.imports.isEmpty with
    | true => exact hAfter
    | false => exact ppSImportsItemsAux_lexOk m.imports _ hImps (lexOk_nl hAfter)
  exact lexOk_kw_sp rfl (ppModNameItemsAux_lexOk m.name _ hMod rfl (lexOk_nl2 hImpsDecls))

/-- **Lexer Round-Trip for `PrettyV1` (`#150`, strictly `[propext, Quot.sound]`):**
    Every syntactically well-formed `SModule` prints to a `List Char` whose `lexChars`
    output has exact `TokKind` sequence `(prettySModuleItems m).filterMap V1EmitItem.tok?`. -/
theorem lexChars_prettySModuleChars {m : SModule} (hWf : PrettyWf m = true) :
    ∃ toks : List Tok,
      lexChars (prettySModuleChars m) = .ok toks ∧
      toks.map (·.kind) = (prettySModuleItems m).filterMap V1EmitItem.tok? :=
  lexChars_renderEmitItems (prettySModuleItems_lexOk hWf)

end Feijoa.Frontend.V2
