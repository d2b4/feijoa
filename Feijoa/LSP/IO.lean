import Feijoa.LSP.Server

/-!
# Total Stdio JSON-RPC Transport & Workspace Disk Scanner (`Feijoa.LSP.IO`)

Thin, total (zero `partial`) IO shell for `feijoa lsp` (Phase 7b `M7.4`):
- `Content-Length` framed stdio reader/writer over `IO.getStdin` / `IO.getStdout`.
- Bounded directory scanner discovering `.fj` workspace files for unopened cross-module
  imports and go-to-definition (each `--root DIR`, LSP `initialize.params.rootUri`, and open
  document parent directories). Two roots that offer different files for one module stop the
  server at startup (`AMBIGUOUS_MODULE`, exit `1`), matching the batch loader's refusal. A
  directory scanned later (the `rootUri`, an opened document's directory) only adds modules the
  roots do not offer, as the batch loader looks beside the checked file only when no root offers
  the import.
- Clean LSP 3.17 exit-code handling (`0` after `shutdown` + `exit`, `1` on `exit` before
  `shutdown`).
-/

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

/-- CLI configuration for `feijoa lsp`. -/
structure LspConfig where
  rootDirs : List System.FilePath := []
  fuel : Nat := 1024
  maxFiles : Nat := 4096
  deriving Repr

/-! ## 1. Fast Module-Header Scanner & Bounded Workspace Disk Loader -/

private theorem dropLineComment_length_le :
    ∀ (cs : List Char), (dropLineComment cs).length ≤ cs.length
  | [] => by simp [dropLineComment]
  | '\n' :: rest => by simp [dropLineComment]
  | c :: rest => by
      have ih := dropLineComment_length_le rest
      by_cases hc : c = '\n'
      · subst hc; simp [dropLineComment]
      · have hstep : dropLineComment (c :: rest) = dropLineComment rest := by
          rw [dropLineComment]
          exact hc
        rw [hstep, List.length_cons]
        omega

private theorem takeIdentChars_rem_len_le (cs : List Char) :
    (takeIdentChars cs).2.length ≤ cs.length := by
  induction cs with
  | nil => simp [takeIdentChars]
  | cons c rest ih =>
      unfold takeIdentChars
      split
      · simp only [List.length_cons]; omega
      · exact Nat.le_refl _

/-- Skip leading ASCII whitespace and `-- ...` line comments, matching `lexV2Loop`. -/
private def skipWsAndComments (cs : List Char) : List Char :=
  match cs with
  | [] => []
  | '\n' :: rest => skipWsAndComments rest
  | ' ' :: rest => skipWsAndComments rest
  | '\t' :: rest => skipWsAndComments rest
  | '\r' :: rest => skipWsAndComments rest
  | '-' :: '-' :: rest => skipWsAndComments (dropLineComment rest)
  | cs => cs
termination_by cs.length
decreasing_by
  all_goals
    simp_wf
    try exact Nat.lt_of_le_of_lt (dropLineComment_length_le _) (by omega)
    try omega

private theorem skipWsAndComments_length_le (cs : List Char) :
    (skipWsAndComments cs).length ≤ cs.length := by
  unfold skipWsAndComments
  split
  · exact Nat.le_refl _
  · rename_i rest; have h := skipWsAndComments_length_le rest; simp only [List.length_cons]; omega
  · rename_i rest; have h := skipWsAndComments_length_le rest; simp only [List.length_cons]; omega
  · rename_i rest; have h := skipWsAndComments_length_le rest; simp only [List.length_cons]; omega
  · rename_i rest; have h := skipWsAndComments_length_le rest; simp only [List.length_cons]; omega
  · rename_i rest
    have h1 := skipWsAndComments_length_le (dropLineComment rest)
    have h2 := dropLineComment_length_le rest
    simp only [List.length_cons]
    omega
  · exact Nat.le_refl _
termination_by cs.length
decreasing_by
  all_goals
    simp_wf
    subst_vars
    simp only [List.length_cons]
    try exact Nat.lt_of_le_of_lt (dropLineComment_length_le _) (by omega)
    try omega

/-- Read a module name `Seg (. Seg)*` using the lexer's `isIdentStart`/`takeIdentChars`/`v2KeywordOrIdent`
    rules, with whitespace and `--` comments allowed on both sides of each `.` (`module Q . Dep` is `Q.Dep`). -/
private def readModSegs (cs : List Char) : Option ModName :=
  match cs with
  | [] => none
  | c :: rest =>
      if isIdentStart c then
        let res := takeIdentChars rest
        match v2KeywordOrIdent (c :: res.1) with
        | .v1 (.ident seg) =>
            match _hSkip : skipWsAndComments res.2 with
            | '.' :: more =>
                match readModSegs (skipWsAndComments more) with
                | some segs => some (seg :: segs)
                | none => none
            | ch :: more =>
                if isIdentStart ch && v2KeywordOrIdent (ch :: (takeIdentChars more).1) == .v1 .dot then
                  none
                else
                  some [seg]
            | [] => some [seg]
        | _ => none
      else none
termination_by cs.length
decreasing_by
  simp_wf
  have h1 := skipWsAndComments_length_le more
  have h2 := skipWsAndComments_length_le (takeIdentChars rest).2
  have h3 := takeIdentChars_rem_len_le rest
  have h4 : ('.' :: more).length ≤ (takeIdentChars rest).2.length := by
    rw [← _hSkip]
    exact h2
  simp only [List.length_cons] at h4 ⊢
  omega

/-- Quickly extract the declared `module Foo.Bar` name from `.fj` source without
    running a full parse (falls back to `parseV2Chars` if needed). -/
def extractModulePathQuick (src : String) : Option ModulePath :=
  match skipWsAndComments src.toList with
  | c :: rest =>
      if isIdentStart c then
        let res := takeIdentChars rest
        if v2KeywordOrIdent (c :: res.1) == .v1 .kwModule then
          (readModSegs (skipWsAndComments res.2)).map modNameToPath
        else none
      else none
  | _ => none

private theorem lexV2Loop_acc :
    ∀ (fuel line col : Nat) (cs : List Char) (acc : List V2Tok),
      lexV2Loop fuel line col cs acc =
        (lexV2Loop fuel line col cs []).map (acc.reverse ++ ·) := by
  intro fuel
  induction fuel with
  | zero =>
      intro line col cs acc
      cases cs <;> simp [lexV2Loop, Except.map]
  | succ fuel ih =>
      intro line col cs acc
      cases cs with
      | nil => simp [lexV2Loop, Except.map]
      | cons c rest =>
          have hStep : ∀ (l' c' : Nat) (cs' : List Char) (tok : V2Tok),
              lexV2Loop fuel l' c' cs' (tok :: acc) =
                (lexV2Loop fuel l' c' cs' [tok]).map (acc.reverse ++ ·) := by
            intro l' c' cs' tok
            rw [ih l' c' cs' (tok :: acc), ih l' c' cs' [tok]]
            cases lexV2Loop fuel l' c' cs' [] with
            | error e => rfl
            | ok ts => simp [Except.map, List.reverse_cons, List.append_assoc]
          unfold lexV2Loop
          split
          all_goals
            first
            | exact ih _ _ _ acc
            | rfl
            | exact hStep _ _ _ _
            | (split
               · first | exact ih _ _ _ acc | exact hStep _ _ _ _ | rfl
               · first | exact ih _ _ _ acc | exact hStep _ _ _ _ | rfl
               · first | exact ih _ _ _ acc | exact hStep _ _ _ _ | rfl)
            | (split
               · first | exact ih _ _ _ acc | exact hStep _ _ _ _ | rfl
               · first | exact ih _ _ _ acc | exact hStep _ _ _ _ | rfl)
            | (cases digitVal c with
               | some d =>
                   dsimp only
                   cases takeNatChars d 1 rest with
                   | mk n p =>
                       cases p with
                       | mk count rest' =>
                           dsimp only
                           cases rest' with
                           | nil => exact hStep _ _ _ _
                           | cons c' tail' =>
                               dsimp only
                               cases isIdentCont c' with
                               | true => rfl
                               | false => exact hStep _ _ _ _
               | none =>
                   dsimp only
                   cases isIdentStart c with
                   | true =>
                       cases takeIdentChars rest with
                       | mk tail' rest' =>
                           dsimp only
                           exact hStep _ _ _ _
                   | false => rfl)

private theorem lexV2Loop_cons_acc {fuel line col : Nat} {cs : List Char} {tok : V2Tok}
    {toks : List V2Tok} (h : lexV2Loop fuel line col cs [tok] = .ok toks) :
    ∃ tail, toks = tok :: tail ∧ lexV2Loop fuel line col cs [] = .ok tail := by
  rw [lexV2Loop_acc] at h
  cases h0 : lexV2Loop fuel line col cs [] with
  | error e => rw [h0] at h; cases h
  | ok tail =>
      rw [h0] at h
      simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, Except.ok.injEq] at h
      exact ⟨tail, h.symm, rfl⟩

private theorem lexV2Loop_skipWsAndComments (fuel line col : Nat) (cs : List Char)
    (toks : List V2Tok) (h : lexV2Loop fuel line col cs [] = .ok toks) :
    ∃ fuel' line' col',
      lexV2Loop fuel' line' col' (skipWsAndComments cs) [] = .ok toks := by
  unfold skipWsAndComments
  split
  · exact ⟨fuel, line, col, h⟩
  · rename_i rest
    cases fuel with
    | zero => simp [lexV2Loop] at h
    | succ f =>
        simp only [lexV2Loop] at h
        exact lexV2Loop_skipWsAndComments f (line + 1) 1 rest toks h
  · rename_i rest
    cases fuel with
    | zero => simp [lexV2Loop] at h
    | succ f =>
        simp only [lexV2Loop] at h
        exact lexV2Loop_skipWsAndComments f line (col + 1) rest toks h
  · rename_i rest
    cases fuel with
    | zero => simp [lexV2Loop] at h
    | succ f =>
        simp only [lexV2Loop] at h
        exact lexV2Loop_skipWsAndComments f line (col + 1) rest toks h
  · rename_i rest
    cases fuel with
    | zero => simp [lexV2Loop] at h
    | succ f =>
        simp only [lexV2Loop] at h
        exact lexV2Loop_skipWsAndComments f line (col + 1) rest toks h
  · rename_i rest
    cases fuel with
    | zero => simp [lexV2Loop] at h
    | succ f =>
        simp only [lexV2Loop] at h
        exact lexV2Loop_skipWsAndComments f line (col + 2) (dropLineComment rest) toks h
  · exact ⟨fuel, line, col, h⟩
termination_by cs.length
decreasing_by
  all_goals
    simp_wf
    subst_vars
    simp only [List.length_cons]
    try exact Nat.lt_of_le_of_lt (dropLineComment_length_le _) (by omega)
    try omega

private theorem skipWsAndComments_idemp (cs : List Char) :
    skipWsAndComments (skipWsAndComments cs) = skipWsAndComments cs := by
  cases cs with
  | nil => simp [skipWsAndComments]
  | cons c rest =>
      by_cases h1 : c = '\n'
      · subst h1; simpa only [skipWsAndComments] using skipWsAndComments_idemp rest
      by_cases h2 : c = ' '
      · subst h2; simpa only [skipWsAndComments] using skipWsAndComments_idemp rest
      by_cases h3 : c = '\t'
      · subst h3; simpa only [skipWsAndComments] using skipWsAndComments_idemp rest
      by_cases h4 : c = '\r'
      · subst h4; simpa only [skipWsAndComments] using skipWsAndComments_idemp rest
      by_cases h5 : ∃ r, c = '-' ∧ rest = '-' :: r
      · obtain ⟨r, hc, hr⟩ := h5; subst hc hr
        simpa only [skipWsAndComments] using skipWsAndComments_idemp (dropLineComment r)
      have hFix : skipWsAndComments (c :: rest) = c :: rest := by
        rw [skipWsAndComments]
        · intro h; cases h
        · intro r h; injection h with hc; exact h1 hc
        · intro r h; injection h with hc; exact h2 hc
        · intro r h; injection h with hc; exact h3 hc
        · intro r h; injection h with hc; exact h4 hc
        · intro r h; injection h with hc hr; exact h5 ⟨r, hc, hr⟩
      rw [hFix, hFix]
termination_by cs.length
decreasing_by
  all_goals
    simp_wf
    try (subst_vars; simp only [List.length_cons])
    try exact Nat.lt_of_le_of_lt (dropLineComment_length_le _) (by omega)
    try omega

private theorem trimmed_not_ws_or_comment {c : Char} {rest : List Char}
    (hTrim : skipWsAndComments (c :: rest) = c :: rest) :
    c ≠ '\n' ∧ c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\r' ∧ (∀ r, c = '-' → rest = '-' :: r → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hc; subst hc
    have hlen := skipWsAndComments_length_le rest
    have hEq : (skipWsAndComments ('\n' :: rest)).length = (skipWsAndComments rest).length := by
      simp [skipWsAndComments]
    rw [hTrim, List.length_cons] at hEq; omega
  · intro hc; subst hc
    have hlen := skipWsAndComments_length_le rest
    have hEq : (skipWsAndComments (' ' :: rest)).length = (skipWsAndComments rest).length := by
      simp [skipWsAndComments]
    rw [hTrim, List.length_cons] at hEq; omega
  · intro hc; subst hc
    have hlen := skipWsAndComments_length_le rest
    have hEq : (skipWsAndComments ('\t' :: rest)).length = (skipWsAndComments rest).length := by
      simp [skipWsAndComments]
    rw [hTrim, List.length_cons] at hEq; omega
  · intro hc; subst hc
    have hlen := skipWsAndComments_length_le rest
    have hEq : (skipWsAndComments ('\r' :: rest)).length = (skipWsAndComments rest).length := by
      simp [skipWsAndComments]
    rw [hTrim, List.length_cons] at hEq; omega
  · intro r hc hr; subst hc hr
    have h1 := skipWsAndComments_length_le (dropLineComment r)
    have h2 := dropLineComment_length_le r
    have hEq : (skipWsAndComments ('-' :: '-' :: r)).length =
        (skipWsAndComments (dropLineComment r)).length := by
      simp [skipWsAndComments]
    rw [hTrim, List.length_cons, List.length_cons] at hEq
    omega

private theorem lexV2Loop_not_ws_head_word {fuel line col : Nat} {cs : List Char}
    {t : V2Tok} {restToks : List V2Tok}
    (hTrim : skipWsAndComments cs = cs)
    (hLex : lexV2Loop fuel line col cs [] = .ok (t :: restToks))
    (hWord : t.kind = .v1 .kwModule ∨ ∃ x, t.kind = .v1 (.ident x)) :
    ∃ c rest,
      cs = c :: rest ∧
      isIdentStart c = true ∧
      v2KeywordOrIdent (c :: (takeIdentChars rest).1) = t.kind ∧
      ∃ f' l' c', lexV2Loop f' l' c' (takeIdentChars rest).2 [] = .ok restToks := by
  cases fuel with
  | zero =>
      cases cs with
      | nil => simp [lexV2Loop] at hLex
      | cons _ _ => simp [lexV2Loop] at hLex
  | succ f =>
      cases cs with
      | nil => simp [lexV2Loop] at hLex
      | cons c rest =>
          obtain ⟨hN1, hN2, hN3, hN4, hNotCmt⟩ := trimmed_not_ws_or_comment hTrim
          have hBadKind : ∀ (tok : V2Tok) (l' c' : Nat) (cs' : List Char),
              tok.kind ≠ .v1 .kwModule → (∀ x, tok.kind ≠ .v1 (.ident x)) →
              lexV2Loop f l' c' cs' [tok] = .ok (t :: restToks) → False := by
            intro tok l' c' cs' h1 h2 hL
            obtain ⟨_, hEq, _⟩ := lexV2Loop_cons_acc hL
            injection hEq with ht _
            subst ht
            cases hWord with
            | inl hm => exact h1 hm
            | inr hx => obtain ⟨x, hx⟩ := hx; exact h2 x hx
          unfold lexV2Loop at hLex
          split at hLex
          · exact False.elim (hN1 rfl)
          · exact False.elim (hN2 rfl)
          · exact False.elim (hN3 rfl)
          · exact False.elim (hN4 rfl)
          · split at hLex
            · rename_i r; exact False.elim (hNotCmt r rfl rfl)
            · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
            · cases hLex
          · split at hLex
            · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
            · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · split at hLex
            · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
            · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · split at hLex
            · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
            · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · split at hLex
            · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
            · cases hLex
          · split at hLex
            · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
            · cases hLex
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · split at hLex
            · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
            · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
          · split at hLex
            · dsimp only at hLex
              split at hLex
              · split at hLex
                · cases hLex
                · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
              · exact False.elim (hBadKind _ _ _ _ (fun h => by cases h) (fun _ h => by cases h) hLex)
            · split at hLex
              · rename_i hStart
                obtain ⟨tail, hEq, hTail⟩ := lexV2Loop_cons_acc hLex
                injection hEq with ht hRest
                subst hRest
                refine ⟨c, rest, rfl, hStart, ?_, f, line, col + 1 + (takeIdentChars rest).1.length, hTail⟩
                exact congrArg V2Tok.kind ht.symm
              · cases hLex

private theorem lexV2Loop_dot_head {fuel line col : Nat} {more : List Char} {toks : List V2Tok}
    (hLex : lexV2Loop fuel line col ('.' :: more) [] = .ok toks) :
    (∃ sp tail, toks = { kind := .v1 .dotLBrace, span := sp } :: tail) ∨
    (∃ sp tail f' l' c',
      toks = { kind := .v1 .dot, span := sp } :: tail ∧
      lexV2Loop f' l' c' more [] = .ok tail) := by
  cases fuel with
  | zero => simp [lexV2Loop] at hLex
  | succ f =>
      simp only [lexV2Loop] at hLex
      cases more with
      | nil =>
          obtain ⟨tail, hEq, hTail⟩ := lexV2Loop_cons_acc hLex
          exact Or.inr ⟨⟨line, col⟩, tail, f, line, col + 1, hEq, hTail⟩
      | cons c2 rest2 =>
          cases hBrace : c2 == '{' with
          | true =>
              have hc2 : c2 = '{' := beq_iff_eq.mp hBrace
              subst hc2
              obtain ⟨tail, hEq, _⟩ := lexV2Loop_cons_acc hLex
              exact Or.inl ⟨⟨line, col⟩, tail, hEq⟩
          | false =>
              have hne : c2 ≠ '{' := fun h => by rw [h] at hBrace; cases hBrace
              have hMatch :
                  lexV2Loop f line (col + 1) (c2 :: rest2) [{ kind := .v1 .dot, span := ⟨line, col⟩ }] = .ok toks := by
                split at hLex
                · rename_i r hEq; injection hEq with hc; exact False.elim (hne hc)
                · exact hLex
              obtain ⟨tail, hEq, hTail⟩ := lexV2Loop_cons_acc hMatch
              exact Or.inr ⟨⟨line, col⟩, tail, f, line, col + 1, hEq, hTail⟩

private theorem parseV2ModuleTail_no_dot {pfuel : Nat} {r2 : List V2Tok}
    {imps : List V2ImportSpec} {r3 : List V2Tok} {items : List V2Item}
    (hImps : parseV2ImportSpecs pfuel r2 = .ok (imps, r3))
    (hItems : parseV2Items pfuel r3 = .ok (items, [])) :
    (∀ sp tail, r2 ≠ { kind := .v1 .dot, span := sp } :: tail) ∧
    (∀ sp tail, r2 ≠ { kind := .v1 .dotLBrace, span := sp } :: tail) := by
  constructor
  · intro sp tail hEq; subst hEq
    cases pfuel with
    | zero => simp [parseV2ImportSpecs] at hImps
    | succ pf =>
        simp only [parseV2ImportSpecs, Except.ok.injEq, Prod.mk.injEq] at hImps
        obtain ⟨_, hr3⟩ := hImps; subst hr3
        cases pf with
        | zero => simp [parseV2Items, parseV2Item] at hItems; cases hItems
        | succ _ => simp [parseV2Items, parseV2Item] at hItems; cases hItems
  · intro sp tail hEq; subst hEq
    cases pfuel with
    | zero => simp [parseV2ImportSpecs] at hImps
    | succ pf =>
        simp only [parseV2ImportSpecs, Except.ok.injEq, Prod.mk.injEq] at hImps
        obtain ⟨_, hr3⟩ := hImps; subst hr3
        cases pf with
        | zero => simp [parseV2Items, parseV2Item] at hItems; cases hItems
        | succ _ => simp [parseV2Items, parseV2Item] at hItems; cases hItems

private theorem lexV2Loop_not_dot_of_ne_dot {fuel line col : Nat} {ch : Char} {more : List Char}
    {sp : Span} {tail : List V2Tok}
    (hTrim : skipWsAndComments (ch :: more) = ch :: more)
    (hNeDot : ch ≠ '.')
    (hNotWordDot : ¬(isIdentStart ch = true ∧ v2KeywordOrIdent (ch :: (takeIdentChars more).1) = .v1 .dot))
    (hLex : lexV2Loop fuel line col (ch :: more) [] = .ok ({ kind := .v1 .dot, span := sp } :: tail)) :
    False := by
  cases fuel with
  | zero => simp [lexV2Loop] at hLex
  | succ f1 =>
      obtain ⟨hN1, hN2, hN3, hN4, hNotCmt⟩ := trimmed_not_ws_or_comment hTrim
      have hNotTok : ∀ (tok : V2Tok) (l' c' : Nat) (cs' : List Char),
          tok.kind ≠ .v1 .dot →
          lexV2Loop f1 l' c' cs' [tok] = .ok ({ kind := .v1 .dot, span := sp } :: tail) → False := by
        intro tok l' c' cs' hne hL
        obtain ⟨_, hEq, _⟩ := lexV2Loop_cons_acc hL
        injection hEq with ht _
        exact hne (congrArg V2Tok.kind ht.symm)
      unfold lexV2Loop at hLex
      split at hLex
      · exact hN1 rfl
      · exact hN2 rfl
      · exact hN3 rfl
      · exact hN4 rfl
      · split at hLex
        · rename_i r; exact hNotCmt r rfl rfl
        · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
        · cases hLex
      · split at hLex
        · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
        · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · split at hLex
        · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
        · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · split at hLex
        · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
        · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · split at hLex
        · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
        · cases hLex
      · split at hLex
        · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
        · cases hLex
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · exact hNeDot rfl
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
      · split at hLex
        · dsimp only at hLex
          split at hLex
          · split at hLex
            · cases hLex
            · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
          · exact hNotTok _ _ _ _ (fun h => by cases h) hLex
        · split at hLex
          · rename_i hStart
            obtain ⟨_, hEq, _⟩ := lexV2Loop_cons_acc hLex
            injection hEq with ht _
            exact hNotWordDot ⟨hStart, congrArg V2Tok.kind ht.symm⟩
          · cases hLex

private theorem readModSegs_of_dotNames :
    ∀ (pfuel : Nat) (x0 : Name) (xs : List Name) (ts r2 : List V2Tok)
      (fuel line col : Nat) (cs : List Char),
      parseV2DotNames pfuel ts = .ok (xs, r2) →
      (∀ sp tail, r2 ≠ { kind := .v1 .dot, span := sp } :: tail) →
      (∀ sp tail, r2 ≠ { kind := .v1 .dotLBrace, span := sp } :: tail) →
      lexV2Loop fuel line col cs [] = .ok ts →
      let out :=
        match skipWsAndComments cs with
        | '.' :: more =>
            match readModSegs (skipWsAndComments more) with
            | some segs => some (x0 :: segs)
            | none => none
        | ch :: more =>
            if isIdentStart ch && v2KeywordOrIdent (ch :: (takeIdentChars more).1) == .v1 .dot then
              none
            else
              some [x0]
        | [] => some [x0]
      out = none ∨ out = some (x0 :: xs) := by
  intro pfuel
  induction pfuel with
  | zero =>
      intro _ _ ts _ _ _ _ _ hDot _ _ _
      simp [parseV2DotNames] at hDot
  | succ pf ih =>
      intro x0 xs ts r2 fuel line col cs hDot hNoDot hNoDotLB hLex
      dsimp only
      obtain ⟨f0, l0, c0, hLex0⟩ := lexV2Loop_skipWsAndComments fuel line col cs ts hLex
      cases hSkip : skipWsAndComments cs with
      | nil =>
          rw [hSkip] at hLex0
          have hTsNil : ts = [] := by
            cases f0 <;> simp only [lexV2Loop, Except.ok.injEq] at hLex0 <;> exact hLex0.symm
          subst hTsNil
          simp only [parseV2DotNames, Except.ok.injEq, Prod.mk.injEq] at hDot
          obtain ⟨hxs, _⟩ := hDot; subst hxs
          exact Or.inr rfl
      | cons ch more =>
          cases hDotCh : ch == '.' with
          | false =>
              have hNeDot : ch ≠ '.' := fun h => by rw [h] at hDotCh; cases hDotCh
              have hBranch :
                  (match ch :: more with
                  | '.' :: more =>
                      match readModSegs (skipWsAndComments more) with
                      | some segs => some (x0 :: segs)
                      | none => none
                  | ch :: more =>
                      if isIdentStart ch && v2KeywordOrIdent (ch :: (takeIdentChars more).1) == .v1 .dot then
                        none
                      else
                        some [x0]
                  | [] => some [x0]) =
                  (if isIdentStart ch && v2KeywordOrIdent (ch :: (takeIdentChars more).1) == .v1 .dot then
                    none
                  else
                    some [x0]) := by
                split
                · rename_i _ hEq; injection hEq with hc; exact False.elim (hNeDot hc)
                · rename_i ch' more' _ hEq; injection hEq with h1 h2; subst h1 h2; rfl
                · rename_i hEq; cases hEq
              rw [hBranch]
              cases hGuard : (isIdentStart ch && v2KeywordOrIdent (ch :: (takeIdentChars more).1) == .v1 .dot) with
              | true => exact Or.inl rfl
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hSkip] at hLex0
                  have hIdem : skipWsAndComments (ch :: more) = ch :: more := by
                    have := skipWsAndComments_idemp cs; rw [hSkip] at this; exact this
                  have hNotWordDot : ¬(isIdentStart ch = true ∧
                      v2KeywordOrIdent (ch :: (takeIdentChars more).1) = .v1 .dot) := by
                    rintro ⟨hS, hD⟩
                    rw [hS, hD] at hGuard
                    simp at hGuard
                  have hNotDotTok : ∀ sp tail, ts ≠ { kind := .v1 .dot, span := sp } :: tail := by
                    intro sp tail hEq; subst hEq
                    exact lexV2Loop_not_dot_of_ne_dot hIdem hNeDot hNotWordDot hLex0
                  unfold parseV2DotNames at hDot
                  split at hDot
                  · cases hDot
                  · exact False.elim (hNotDotTok _ _ rfl)
                  · injection hDot with hPair
                    injection hPair with hxs _
                    subst hxs
                    exact Or.inr rfl
          | true =>
              have hch : ch = '.' := beq_iff_eq.mp hDotCh
              subst hch
              rw [hSkip] at hLex0
              cases lexV2Loop_dot_head hLex0 with
              | inl hLB =>
                  obtain ⟨sp, tail, hTsEq⟩ := hLB
                  subst hTsEq
                  simp only [parseV2DotNames, Except.ok.injEq, Prod.mk.injEq] at hDot
                  obtain ⟨_, hr2⟩ := hDot
                  exact False.elim (hNoDotLB sp tail hr2.symm)
              | inr hD =>
                  obtain ⟨spDot, tail1, f1, l1, c1, hTsEq, hLex1⟩ := hD
                  subst hTsEq
                  unfold parseV2DotNames at hDot
                  split at hDot
                  · cases hDot
                  · rename_i pf' spD' x1 spId restToks hPfEq hListEq
                    injection hPfEq with hpf; subst hpf
                    injection hListEq with _ hTail1; subst hTail1
                    obtain ⟨⟨xs', r2'⟩, hRec, hOk⟩ := except_bind_ok hDot
                    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
                    obtain ⟨hxs, hr2⟩ := hOk; subst hxs hr2
                    obtain ⟨f2, l2, c2, hLex2⟩ := lexV2Loop_skipWsAndComments f1 l1 c1 more _ hLex1
                    obtain ⟨cId, restId, hMoreEq, hStart, hKw, f3, l3, c3, hLex3⟩ :=
                      lexV2Loop_not_ws_head_word (skipWsAndComments_idemp more) hLex2
                        (Or.inr ⟨x1, rfl⟩)
                    dsimp only at hKw
                    have hRecEq := ih x1 xs' restToks r2' f3 l3 c3 (takeIdentChars restId).2
                      hRec hNoDot hNoDotLB hLex3
                    have hReadStep :
                        readModSegs (skipWsAndComments more) =
                        (match skipWsAndComments (takeIdentChars restId).2 with
                        | '.' :: more' =>
                            match readModSegs (skipWsAndComments more') with
                            | some segs => some (x1 :: segs)
                            | none => none
                        | ch' :: more' =>
                            if isIdentStart ch' && v2KeywordOrIdent (ch' :: (takeIdentChars more').1) == .v1 .dot then
                              none
                            else
                              some [x1]
                        | [] => some [x1]) := by
                      rw [hMoreEq, readModSegs]
                      simp only [hStart, ↓reduceIte, hKw]
                      cases skipWsAndComments (takeIdentChars restId).2 with
                      | nil => rfl
                      | cons hc ht =>
                          by_cases hDotC : hc = '.'
                          · subst hDotC; rfl
                          · simp
                    have hGoalStep :
                        (match '.' :: more with
                        | '.' :: more =>
                            match readModSegs (skipWsAndComments more) with
                            | some segs => some (x0 :: segs)
                            | none => none
                        | ch :: more =>
                            if isIdentStart ch && v2KeywordOrIdent (ch :: (takeIdentChars more).1) == .v1 .dot then
                              none
                            else
                              some [x0]
                        | [] => some [x0]) =
                        (match readModSegs (skipWsAndComments more) with
                        | some segs => some (x0 :: segs)
                        | none => none) := rfl
                    rw [hGoalStep, hReadStep]
                    cases hRecEq with
                    | inl hNone => rw [hNone]; exact Or.inl rfl
                    | inr hSome => rw [hSome]; exact Or.inr rfl
                  · injection hDot with hPair
                    injection hPair with _ hr2
                    exact False.elim (hNoDot spDot tail1 hr2.symm)

/-- On every source file accepted by `parseV2Chars`, the fast header reader
    `extractModulePathQuick` returns either `none` (causing `headerModulePath` to fall back to
    `parseV2Chars`) or `some (modNameToPath m.name)` (Issue #29(2)). -/
theorem extractModulePathQuick_agrees_parseV2Chars (src : String) (m : V2Module)
    (h : parseV2Chars src.toList = .ok m) :
    extractModulePathQuick src = none ∨ extractModulePathQuick src = some (modNameToPath m.name) := by
  unfold parseV2Chars at h
  obtain ⟨toks, hLex, hMod⟩ := except_bind_ok h
  unfold parseV2ModuleTokens at hMod
  obtain ⟨r1, hExpectMod, hMod1⟩ := except_bind_ok hMod
  obtain ⟨⟨mname, r2⟩, hModName, hMod2⟩ := except_bind_ok hMod1
  obtain ⟨⟨imps, r3⟩, hImps, hMod3⟩ := except_bind_ok hMod2
  obtain ⟨⟨items, r4⟩, hItems, hMod4⟩ := except_bind_ok hMod3
  cases r4 with
  | cons _ _ => cases hMod4
  | nil =>
      obtain ⟨_, _, hMod5⟩ := except_bind_ok hMod4
      obtain ⟨decls, _, hModOk⟩ := except_bind_ok hMod5
      injection hModOk with hModEq
      subst hModEq
      obtain ⟨hNoDot, hNoDotLB⟩ := parseV2ModuleTail_no_dot hImps hItems
      cases toks with
      | nil => cases hExpectMod
      | cons tMod toksRest =>
          unfold expectV1Tok at hExpectMod
          dsimp only at hExpectMod
          cases hIsMod : (tMod.kind == .v1 .kwModule) with
          | false => rw [hIsMod] at hExpectMod; cases hExpectMod
          | true =>
              rw [hIsMod] at hExpectMod
              simp only [↓reduceIte, Except.ok.injEq] at hExpectMod
              subst hExpectMod
              have htModKind : tMod.kind = .v1 .kwModule := beq_iff_eq.mp hIsMod
              obtain ⟨f0, l0, c0, hLex0⟩ :=
                lexV2Loop_skipWsAndComments (src.toList.length + 1) 1 1 src.toList (tMod :: toksRest) hLex
              obtain ⟨cM, restM, hSkipEq, hStartM, hKwMod, f1, l1, c1, hLex1⟩ :=
                lexV2Loop_not_ws_head_word (skipWsAndComments_idemp src.toList) hLex0 (Or.inl htModKind)
              rw [htModKind] at hKwMod
              unfold parseV2ModName at hModName
              split at hModName
              · rename_i x0 sp0 rest0
                obtain ⟨⟨xs, r2'⟩, hDot, hOk⟩ := except_bind_ok hModName
                simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
                obtain ⟨hmname, hr2'⟩ := hOk; subst hmname hr2'
                obtain ⟨f2, l2, c2, hLex2⟩ :=
                  lexV2Loop_skipWsAndComments f1 l1 c1 (takeIdentChars restM).2 _ hLex1
                obtain ⟨c0', rest0', hSkip1Eq, hStart0, hKw0, f3, l3, c3, hLex3⟩ :=
                  lexV2Loop_not_ws_head_word (skipWsAndComments_idemp (takeIdentChars restM).2)
                    hLex2 (Or.inr ⟨x0, rfl⟩)
                dsimp only at hKw0
                have hRestEq := readModSegs_of_dotNames _ x0 xs
                  rest0 r2' f3 l3 c3 (takeIdentChars rest0').2 hDot hNoDot hNoDotLB hLex3
                have hReadStep :
                    readModSegs (skipWsAndComments (takeIdentChars restM).2) =
                    (match skipWsAndComments (takeIdentChars rest0').2 with
                    | '.' :: more' =>
                        match readModSegs (skipWsAndComments more') with
                        | some segs => some (x0 :: segs)
                        | none => none
                    | ch' :: more' =>
                        if isIdentStart ch' && v2KeywordOrIdent (ch' :: (takeIdentChars more').1) == .v1 .dot then
                          none
                        else
                          some [x0]
                    | [] => some [x0]) := by
                  rw [hSkip1Eq, readModSegs]
                  simp only [hStart0, ↓reduceIte, hKw0]
                  cases skipWsAndComments (takeIdentChars rest0').2 with
                  | nil => rfl
                  | cons hc ht =>
                      by_cases hDotC : hc = '.'
                      · subst hDotC; rfl
                      · simp
                unfold extractModulePathQuick
                rw [hSkipEq]
                simp only [hStartM, ↓reduceIte, hKwMod, beq_self_eq_true, hReadStep]
                cases hRestEq with
                | inl hNone => rw [hNone]; exact Or.inl rfl
                | inr hSome => rw [hSome]; exact Or.inr rfl
              · cases hModName

/-- The module a file's header declares: the quick reader's answer, else the full parser's (for a
    header the quick reader cannot read), else `none`. -/
def headerModulePath (content : String) : Option ModulePath :=
  match extractModulePathQuick content with
  | some mp => some mp
  | none =>
      match parseV2Chars content.toList with
      | .ok m => some (modNameToPath m.name)
      | .error _ => none

/-- On every source file accepted by `parseV2Chars`, `headerModulePath` returns the exact
    declared module path `some (modNameToPath m.name)`. -/
theorem headerModulePath_agrees_parseV2Chars (src : String) (m : V2Module)
    (h : parseV2Chars src.toList = .ok m) :
    headerModulePath src = some (modNameToPath m.name) := by
  unfold headerModulePath
  cases extractModulePathQuick_agrees_parseV2Chars src m h with
  | inl hNone => rw [hNone, h]
  | inr hSome => rw [hSome]

/-- Bounded iterative scan of `rootDir` collecting `(ModulePath, (fileUri, sourceText))`
    entries for all `.fj` files (skipping hidden/build directories like `.git` and `.lake`). -/
def scanDirFjFilesIO (rootDir : System.FilePath) (maxFiles : Nat := 4096) :
    IO (List (ModulePath × (String × String))) := do
  if !(← rootDir.pathExists) then
    return []
  let mut stack : List System.FilePath := [rootDir]
  let mut visited : Nat := 0
  let mut entries : List (ModulePath × (String × String)) := []
  repeat do
    if visited >= maxFiles then break
    match stack with
    | [] => break
    | dir :: rest =>
        stack := rest
        let dirEntries ←
          try
            dir.readDir
          catch _ =>
            pure #[]
        for ent in dirEntries do
          if visited >= maxFiles then break
          let fn := ent.fileName
          if fn == ".git" || fn == ".lake" || fn == "build" || fn.startsWith "." then
            pure ()
          else
            let p := ent.path
            let isDir ←
              try
                p.isDir
              catch _ =>
                pure false
            if isDir then
              stack := p :: stack
            else if fn.endsWith ".fj" then
              visited := visited + 1
              let contentOpt ←
                try
                  let s ← IO.FS.readFile p
                  pure (some s)
                catch _ =>
                  pure none
              match contentOpt with
              | none => pure ()
              | some content =>
                  match headerModulePath content with
                  | none => pure ()
                  | some mp =>
                      let realP ←
                        try
                          IO.FS.realPath p
                        catch _ =>
                          pure p
                      let uri := filePathToUri realP
                      entries := (mp, (uri, content)) :: entries
  return entries

/-- Canonical symlink-resolved path, falling back to `p` on OS error. -/
def canonicalPathIO (p : System.FilePath) : IO System.FilePath := do
  try IO.FS.realPath p catch _ => pure p

/-- Shared `AMBIGUOUS_MODULE` diagnostic for batch (`Main.lean`), `feijoa lsp`, and `feijoa resolve`. -/
def ambiguousModuleDiag (imp : ModName) (p1 p2 : System.FilePath) : Diagnostic :=
  { severity := .error
    stage := .imports
    code := "AMBIGUOUS_MODULE"
    moduleName := some (modNameToString imp)
    message := s!"module '{modNameToString imp}' is offered by two --root directories ('{p1}' and '{p2}'); remove one root or rename one module"
    exitCode := 1 }

/-- Shared `IMPORT_LIMIT_EXCEEDED` diagnostic for batch (`Main.lean`) and `feijoa lsp`. -/
def importLimitDiag (limit : Nat) (nextMod : ModName) : Diagnostic :=
  { severity := .error
    stage := .imports
    code := "IMPORT_LIMIT_EXCEEDED"
    moduleName := some (modNameToString nextMod)
    message := s!"import loader budget ({limit} distinct imported modules) exhausted before loading '{modNameToString nextMod}'; increase --max-imports"
    exitCode := 3 }

/-- Shared `IO_ERROR` diagnostic for file read failures. -/
def ioReadDiag (modOpt : Option String) (msg : String) : Diagnostic :=
  { severity := .error
    stage := .cli
    code := "IO_ERROR"
    moduleName := modOpt
    message := msg
    exitCode := 2 }

/-- Shared IO adapter over the verified pure `Feijoa.CLI.resolveImport`:
    1. Probes every candidate path under `roots` and optional `fallbackDir?`.
    2. For each existing candidate, resolves its canonical `realPath` and consults
       `openOverlay` (keyed by canonical `realPath`) before reading from disk.
    3. Delegates the entire offer/ambiguity/fallback decision to `Feijoa.CLI.resolveImport`.

    Batch (`Main.lean`), `feijoa lsp` (`runLspServer`), and `feijoa resolve` all call this
    exact function so their import resolution cannot drift apart (Issue #30). -/
def resolveImportIO (roots : List System.FilePath) (fallbackDir? : Option System.FilePath)
    (openOverlay : List (System.FilePath × String)) (mp : ModulePath) :
    IO (ResolveImportResult System.FilePath System.FilePath ModulePath) := do
  let searchDirs := match fallbackDir? with | some fb => roots ++ [fb] | none => roots
  let mut table : List (System.FilePath × FileEntry System.FilePath) := []
  for dir in searchDirs do
    for c in candidatePathsIn dir mp do
      if !table.any (fun kv => kv.1 == c) then
        if ← c.pathExists then
          let real ← canonicalPathIO c
          let content? ←
            match openOverlay.find? (fun kv => kv.1 == real) with
            | some (_, liveTxt) => pure (some liveTxt)
            | none => try (some <$> IO.FS.readFile c) catch _ => pure none
          table := (c, { realPath := real, content? := content? }) :: table
        else
          match openOverlay.find? (fun kv => kv.1 == c) with
          | some (_, liveTxt) =>
              table := (c, { realPath := c, content? := some liveTxt }) :: table
          | none => pure ()
  let files : System.FilePath → Option (FileEntry System.FilePath) := fun p =>
    (table.find? (fun kv => kv.1 == p)).map Prod.snd
  return Feijoa.CLI.resolveImport candidatePathsIn headerModulePath roots fallbackDir? files mp

/-- Strip leading already-seen modules from the import worklist without charging budget. -/
private def dropSeenImports (seen : List ModulePath) : List ModName → List ModName
  | [] => []
  | imp :: rest =>
      if seen.any (fun k => k == modNameToPath imp) then
        dropSeenImports seen rest
      else
        imp :: rest

/-- Parse a module's declared name and imported modules for transitive import loading. -/
def parseHeaderForLoader (v1Strict : Bool) (content : String) :
    Option (ModName × List ModName) :=
  if v1Strict then
    match parseChars content.toList with
    | .ok m => some (m.name, m.imports.map Prod.snd)
    | .error _ => none
  else
    match parseV2Chars content.toList with
    | .ok m => some (m.name, m.imports.map Prod.snd)
    | .error _ => none

/-- Shared bounded-budget transitive import loader used by both batch (`Main.lean`) and
    `feijoa lsp` (`runLspServer`). Every import goes through `resolveImportIO` (wrapping
    verified `Feijoa.CLI.resolveImport`), returning `(ModulePath, (fileUri, content))` entries. -/
def loadTransitiveImportsIO (v1Strict : Bool) (limit : Nat)
    (roots : List System.FilePath) (fallbackDir? : Option System.FilePath)
    (openOverlay : List (System.FilePath × String)) :
    Nat → List ModName → List ModulePath → List (ModulePath × (String × String)) →
    IO (Except Diagnostic (List (ModulePath × (String × String))))
  | rem, worklist, seen, loaded =>
      match dropSeenImports seen worklist with
      | [] => pure (.ok loaded)
      | imp :: rest =>
          match rem with
          | 0 => pure (.error (importLimitDiag limit imp))
          | rem' + 1 => do
              let key := modNameToPath imp
              match ← resolveImportIO roots fallbackDir? openOverlay key with
              | .ambiguous _ (p1, _) (p2, _) =>
                  pure (.error (ambiguousModuleDiag imp p1 p2))
              | .missing =>
                  loadTransitiveImportsIO v1Strict limit roots fallbackDir? openOverlay rem' rest (key :: seen) loaded
              | .offered path entry | .nonOfferFallback path entry =>
                  let content ←
                    match entry.content? with
                    | some txt => pure txt
                    | none =>
                        try
                          IO.FS.readFile path
                        catch e =>
                          return .error (ioReadDiag (some key)
                            s!"failed to read imported file '{path}' (module '{key}'): {e}")
                  let nextImps :=
                    match parseHeaderForLoader v1Strict content with
                    | some (_, imps) => imps
                    | none => []
                  let uri := filePathToUri entry.realPath
                  loadTransitiveImportsIO v1Strict limit roots fallbackDir? openOverlay rem'
                    (nextImps ++ rest) (key :: seen) ((key, (uri, content)) :: loaded)

private def resolveAbsPathIO (p : System.FilePath) : IO System.FilePath := do
  let abs ←
    if p.isAbsolute then pure p
    else pure ((← IO.currentDir) / p)
  canonicalPathIO abs

private def resolveFileParentDirIO (file : System.FilePath) : IO System.FilePath := do
  let abs ←
    if file.isAbsolute then pure file
    else pure ((← IO.currentDir) / file)
  let real ← canonicalPathIO abs
  match real.parent with
  | some par => canonicalPathIO par
  | none => canonicalPathIO (System.FilePath.mk ".")

private def isSameOrSubdir (dir base : System.FilePath) : Bool :=
  let ds := dir.toString
  let bs := base.toString
  ds == bs || ds.startsWith (bs ++ "/")

/-- Canonical default `(roots, fallbackDir?)` calculation shared by `feijoa resolve --defaults`
    and the agent tools (`tools/feijoa-lsp-ctl.py`, `tools/feijoa-mcp.py`) (Issue #30). -/
def defaultRootsAndFallbackIO (explicitRoots : List System.FilePath)
    (fileArg? : Option System.FilePath) (repoRoot? : Option System.FilePath) :
    IO (List System.FilePath × Option System.FilePath) := do
  if !explicitRoots.isEmpty then
    let resolved ← explicitRoots.mapM resolveAbsPathIO
    return (resolved, none)
  let baseDir ←
    match repoRoot? with
    | some rr => resolveAbsPathIO rr
    | none => canonicalPathIO (← IO.currentDir)
  let ws ←
    match fileArg? with
    | some f => resolveFileParentDirIO f
    | none =>
        let v2Dir := baseDir / "examples" / "v2"
        if ← v2Dir.isDir then
          canonicalPathIO v2Dir
        else
          canonicalPathIO (← IO.currentDir)
  let libDir := baseDir / "lib"
  if !(← libDir.isDir) then
    return ([ws], none)
  let realLib ← canonicalPathIO libDir
  if isSameOrSubdir ws realLib then
    return ([realLib], none)
  else
    return ([realLib], some ws)

private def makeDiskMap (entries : List (ModulePath × (String × String))) : WorkspaceDiskMap :=
  fun mp => (entries.find? (fun p => p.1 == mp)).map Prod.snd

/-! ## 2. Total `Content-Length` Stdio Frame Reader / Writer -/

private def readExactBytes (stdin : IO.FS.Stream) (n : Nat) : IO (Option ByteArray) := do
  let mut acc := ByteArray.empty
  let mut rem := n
  repeat do
    if rem == 0 then break
    let chunkSize : USize := (min rem 65536).toUSize
    let chunk ← stdin.read chunkSize
    if chunk.size == 0 then
      return none
    acc := acc ++ chunk
    rem := rem - chunk.size
  return some acc

private inductive HeaderReadResult where
  | eof
  | ok (headers : List String)
  | malformed (msg : String)

/-- Read HTTP-style LSP headers terminated by `\r\n\r\n` or `\n\n` (total `repeat do` loop). -/
private def readHeaderLines (stdin : IO.FS.Stream) : IO HeaderReadResult := do
  let mut lines : List String := []
  let mut curBytes := ByteArray.empty
  let mut sawAny := false
  let mut totalBytes : Nat := 0
  let maxHeaderBytes : Nat := 16384
  repeat do
    if totalBytes >= maxHeaderBytes then
      return .malformed "LSP header section exceeded 16 KiB limit"
    let b ← stdin.read 1
    if b.size == 0 then
      if !sawAny then return .eof
      else return .eof
    sawAny := true
    totalBytes := totalBytes + 1
    let byte := b.get! 0
    if byte == 10 then -- '\n'
      -- Strip trailing '\r' if present
      let lineBytes :=
        if curBytes.size > 0 && curBytes.get! (curBytes.size - 1) == 13 then
          curBytes.extract 0 (curBytes.size - 1)
        else curBytes
      if lineBytes.size == 0 then
        if !lines.isEmpty then
          return .ok lines.reverse
        else
          -- Ignore leading stray blank lines before headers
          curBytes := ByteArray.empty
      else
        match String.fromUTF8? lineBytes with
        | some s =>
            lines := s :: lines
            curBytes := ByteArray.empty
        | none =>
            return .malformed "invalid UTF-8 in LSP header line"
    else
      curBytes := curBytes.push byte
  return .eof

private inductive FrameReadResult where
  | eof
  | body (raw : String)
  /-- The body was read in full but is not valid UTF-8: the stream is still in step. -/
  | frameErr (msg : String)
  /-- The header gave no usable length, so the body's extent is unknown and every later byte
      would be misread as a header. The server reports the error and stops (defect `D8`). -/
  | desynced (msg : String)

/-- Read one complete `Content-Length`-framed UTF-8 JSON body from `stdin`. -/
private def readLspFrame (stdin : IO.FS.Stream) : IO FrameReadResult := do
  match ← readHeaderLines stdin with
  | .eof => return .eof
  | .malformed msg => return .desynced msg
  | .ok headers =>
      match parseContentLength headers with
      | .error msg => return .desynced msg
      | .ok len =>
          match ← readExactBytes stdin len with
          | none => return .eof
          | some bytes =>
              match String.fromUTF8? bytes with
              | some s => return .body s
              | none => return .frameErr "invalid UTF-8 in LSP JSON-RPC body"

private def writeLspFrames (stdout : IO.FS.Stream) (msgs : List JsonVal) : IO Unit := do
  for m in msgs do
    stdout.write (encodeLspFrame m)
  stdout.flush

/-! ## 3. Main Total Stdio Server Loop (`feijoa lsp`) -/

private def extractInitRootDir (msg : JsonVal) : Option System.FilePath :=
  match msg.getStr? "method" with
  | some "initialize" =>
      match msg.getField? "params" with
      | some params =>
          match params.getStr? "rootUri" with
          | some u => if u.isEmpty then none else some (uriToFilePath u)
          | none =>
              match params.getStr? "rootPath" with
              | some p => if p.isEmpty then none else some (System.FilePath.mk p)
              | none => none
      | none => none
  | _ => none

/-- Extract `(uri, version?, text)` from `didOpen`, `didChange`, or `didSave` messages. -/
private def extractDocAnalysisTarget (st : ServerState) (msg : JsonVal) :
    Option (String × Option Nat × String) :=
  match msg.getStr? "method", msg.getField? "params" with
  | some "textDocument/didOpen", some params => do
      let td ← params.getField? "textDocument"
      let uri ← td.getStr? "uri"
      let text ← td.getStr? "text"
      pure (uri, td.getNat? "version", text)
  | some "textDocument/didChange", some params => do
      let td ← params.getField? "textDocument"
      let uri ← td.getStr? "uri"
      let changes ← params.getArr? "contentChanges"
      let lastCh ← changes.getLast?
      let text ← lastCh.getStr? "text"
      pure (uri, td.getNat? "version", text)
  | some "textDocument/didSave", some params => do
      let td ← params.getField? "textDocument"
      let uri ← td.getStr? "uri"
      match params.getStr? "text" with
      | some txt =>
          let ver? := (st.openDocs.find? (fun d => d.uri == uri)).bind (·.version?)
          pure (uri, ver?, txt)
      | none =>
          let od ← st.openDocs.find? (fun d => d.uri == uri)
          pure (uri, od.version?, od.text)
  | _, _ => none

private def buildOpenOverlayIO (st : ServerState)
    (goodByReal : List (System.FilePath × String)) :
    IO (List (System.FilePath × String)) := do
  let mut overlay : List (System.FilePath × String) := []
  for od in st.openDocs do
    let real ← canonicalPathIO (uriToFilePath od.uri)
    if !overlay.any (fun kv => kv.1 == real) then
      let snapBroken :=
        match st.docSnapshots.find? (fun s => s.uri == od.uri) with
        | some snap => !snap.checkedOk
        | none => false
      let effText :=
        if snapBroken then
          match goodByReal.find? (fun kv => kv.1 == real) with
          | some (_, goodTxt) => goodTxt
          | none => od.text
        else
          od.text
      overlay := (real, effText) :: overlay
  return overlay

/-- Run the total `feijoa lsp` stdio server loop until `exit` notification or stdin EOF. -/
def runLspServer (cfg : LspConfig) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  -- Deduplicate `--root` directories by canonical realPath so one directory named twice
  -- (e.g. via a symlink) is scanned once.
  let mut seenRoots : List System.FilePath := []
  let mut rootsScanned : List System.FilePath := []
  let mut declaredMods : List ModulePath := []
  for dir in cfg.rootDirs do
    let real ← canonicalPathIO dir
    if seenRoots.any (· == real) then continue
    seenRoots := seenRoots ++ [real]
    rootsScanned := rootsScanned ++ [dir]
    let found ← scanDirFjFilesIO dir cfg.maxFiles
    declaredMods := declaredMods ++ found.map (·.1)
  -- Startup cross-root ambiguity check using the exact shared `resolveImportIO` (wrapping
  -- verified `Feijoa.CLI.resolveImport`): two roots offering distinct real paths for any
  -- declared module refuse startup with `AMBIGUOUS_MODULE` (exit `1`), matching batch.
  for mp in declaredMods.eraseDups do
    match ← resolveImportIO rootsScanned none [] mp with
    | .ambiguous _ (p1, _) (p2, _) =>
        IO.eprintln (s!"feijoa lsp: AMBIGUOUS_MODULE: module '{mp}' is offered by two --root " ++
          s!"directories ('{p1}' and '{p2}'); remove one root or rename one module")
        return 1
    | _ => pure ()
  let mut initRootDir? : Option System.FilePath := none
  let mut goodByReal : List (System.FilePath × String) := []
  let mut st : ServerState := { initServerState cfg.fuel with useDiskResolution := true }
  repeat do
    if st.exited then break
    match ← readLspFrame stdin with
    | .eof => break
    | .frameErr msg =>
        writeLspFrames stdout [rpcError .null errParseError s!"LSP frame error: {msg}"]
    | .desynced msg =>
        writeLspFrames stdout
          [rpcError .null errParseError s!"LSP frame error: {msg}; the stream cannot be resynchronized, closing"]
        return 1
    | .body raw =>
        match parseJson raw with
        | .error msg =>
            writeLspFrames stdout [rpcError .null errParseError s!"JSON parse error: {msg}"]
        | .ok j =>
            if let some dir := extractInitRootDir j then
              initRootDir? := some dir
            if j.getStr? "method" == some "textDocument/didClose" then
              if let some u := j.getField? "params" >>= (·.getField? "textDocument") >>= (·.getStr? "uri") then
                let real ← canonicalPathIO (uriToFilePath u)
                goodByReal := goodByReal.filter (fun kv => kv.1 != real)
            if st.initialized && !st.shuttingDown then
              match extractDocAnalysisTarget st j with
              | some (uri, ver?, text) =>
                  let docDir? : Option System.FilePath :=
                    match (uriToFilePath uri).parent with
                    | some d => some d
                    | none => initRootDir?
                  let openOverlay ← buildOpenOverlayIO st goodByReal
                  let resolveFallbackDisk : IO WorkspaceDiskMap := do
                    let selfMod? := headerModulePath text
                    let specs := ((headerImportSpecs? text).getD []).take (max cfg.maxFiles 256)
                    let mut entries : List (ModulePath × (String × String)) := []
                    for sp in specs do
                      let key := modNameToPath sp.mod
                      if selfMod? != some key && !entries.any (fun p => p.1 == key) then
                        match ← resolveImportIO rootsScanned docDir? openOverlay key with
                        | .offered path ent | .nonOfferFallback path ent =>
                            let content? ←
                              match ent.content? with
                              | some txt => pure (some txt)
                              | none => try (some <$> IO.FS.readFile path) catch _ => pure none
                            if let some content := content? then
                              entries := (key, (filePathToUri ent.realPath, content)) :: entries
                        | _ => pure ()
                    return makeDiskMap entries
                  match parseHeaderForLoader false text with
                  | none =>
                      let fallbackDisk ← resolveFallbackDisk
                      let (st', outMsgs) := handleMessage fallbackDisk st j
                      st := st'
                      writeLspFrames stdout outMsgs
                  | some (nm, imps) =>
                      match ← loadTransitiveImportsIO false cfg.maxFiles rootsScanned docDir? openOverlay
                          cfg.maxFiles imps [modNameToPath nm] [] with
                      | .error diag =>
                          let fallbackDisk ← resolveFallbackDisk
                          let (st', outMsgs) := recordPreCheckDiagnostic st uri ver? text diag fallbackDisk
                          st := st'
                          writeLspFrames stdout outMsgs
                      | .ok loaded =>
                          let (st', outMsgs) := handleMessage (makeDiskMap loaded) st j
                          st := st'
                          if (st'.docSnapshots.find? (fun s => s.uri == uri)).map (·.checkedOk) == some true then
                            let real ← canonicalPathIO (uriToFilePath uri)
                            goodByReal := (real, text) :: goodByReal.filter (fun kv => kv.1 != real)
                          writeLspFrames stdout outMsgs
              | none =>
                  let (st', outMsgs) := handleMessage emptyDiskMap st j
                  st := st'
                  writeLspFrames stdout outMsgs
            else
              let (st', outMsgs) := handleMessage emptyDiskMap st j
              st := st'
              writeLspFrames stdout outMsgs
  return st.exitCode

end Feijoa.LSP
