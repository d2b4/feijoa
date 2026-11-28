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
    {imps : List (Span × ModName)} {r3 : List V2Tok} {decls : List V2Decl}
    (hImps : parseV2Imports pfuel r2 = .ok (imps, r3))
    (hDecls : parseV2Decls pfuel r3 = .ok (decls, [])) :
    (∀ sp tail, r2 ≠ { kind := .v1 .dot, span := sp } :: tail) ∧
    (∀ sp tail, r2 ≠ { kind := .v1 .dotLBrace, span := sp } :: tail) := by
  constructor
  · intro sp tail hEq; subst hEq
    cases pfuel with
    | zero => simp [parseV2Imports] at hImps
    | succ pf =>
        simp only [parseV2Imports, Except.ok.injEq, Prod.mk.injEq] at hImps
        obtain ⟨_, hr3⟩ := hImps; subst hr3
        simp only [parseV2Decls, parseV2Decl] at hDecls
        cases hDecls
  · intro sp tail hEq; subst hEq
    cases pfuel with
    | zero => simp [parseV2Imports] at hImps
    | succ pf =>
        simp only [parseV2Imports, Except.ok.injEq, Prod.mk.injEq] at hImps
        obtain ⟨_, hr3⟩ := hImps; subst hr3
        simp only [parseV2Decls, parseV2Decl] at hDecls
        cases hDecls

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
  obtain ⟨⟨decls, r4⟩, hDecls, hMod4⟩ := except_bind_ok hMod3
  cases r4 with
  | cons _ _ => cases hMod4
  | nil =>
      injection hMod4 with hModEq
      subst hModEq
      obtain ⟨hNoDot, hNoDotLB⟩ := parseV2ModuleTail_no_dot hImps hDecls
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

private def mergeDiskEntries (existing extra : List (ModulePath × (String × String))) :
    List (ModulePath × (String × String)) :=
  extra.foldl (fun acc e => e :: acc.filter (fun x => x.1 != e.1)) existing

/-- The paths at which an import of module `mp` is looked up under `dir`, in the batch loader's
    order: `dir/A/B.fj`, `dir/B.fj`, `dir/A.B.fj`. Batch (`Main.lean`) and the server share this, so
    their offers cannot drift apart (PR #1 review). -/
def candidatePathsIn (dir : System.FilePath) (mp : ModulePath) : List System.FilePath :=
  match (mp.splitOn ".").reverse with
  | [] => []
  | last :: revInit =>
      [(revInit.reverse.foldl (fun p seg => p / seg) dir) / s!"{last}.fj",
       dir / s!"{last}.fj", dir / s!"{mp}.fj"]

/-- The file `dir` offers for module `mp`, with its content (`none` when it cannot be read): its
    first existing candidate path whose header names `mp` or cannot be read. A file whose header
    names another module is not an offer (the flat candidate `B.fj` for `A.B` is often a different
    module); an unreadable or headerless one is, so that a broken copy is refused or reported
    instead of being passed over for another root's file. The loader reports what such a file
    holds (`IO_ERROR`, a parse error) when it loads it. -/
def rootOfferIO (dir : System.FilePath) (mp : ModulePath) :
    IO (Option (System.FilePath × Option String)) := do
  for c in candidatePathsIn dir mp do
    if ← c.pathExists then
      let content? ← try (some <$> IO.FS.readFile c) catch _ => pure none
      match content?.bind headerModulePath with
      | some h => if h == mp then return some (c, content?)
      | none => return some (c, content?)
  return none

/-- What `dir` offers for each module of `mods`, as index entries `(module, (uri, content))`. A
    file elsewhere in `dir` (`archive/Old.fj` declaring `Q.Dep`) is not an offer of `Q.Dep`, since
    batch never loads it for `import Q.Dep` (PR #1 review). -/
def rootOffersIO (dir : System.FilePath) (mods : List ModulePath) :
    IO (List (ModulePath × (String × String))) := do
  let mut offers : List (ModulePath × (String × String)) := []
  for mp in mods do
    match ← rootOfferIO dir mp with
    | some (c, content?) =>
        let real ← try IO.FS.realPath c catch _ => pure c
        offers := offers ++ [(mp, (filePathToUri real, content?.getD ""))]
    | none => pure ()
  return offers

/-- The first module that two different `--root` scans offer as different files, with both file
    URIs. Duplicates inside one root keep their earlier behaviour (the later scan wins). -/
def findCrossRootDuplicate (perRoot : List (List (ModulePath × (String × String)))) :
    Option (ModulePath × String × String) :=
  let rec go (seen : List (ModulePath × String × Nat)) (k : Nat) :
      List (List (ModulePath × (String × String))) → Option (ModulePath × String × String)
    | [] => none
    | entries :: rest =>
        match entries.findSome? (fun e =>
            (seen.find? (fun x => x.1 == e.1 && x.2.2 != k && x.2.1 != e.2.1)).map
              (fun x => (e.1, x.2.1, e.2.1))) with
        | some dup => some dup
        | none => go (entries.map (fun e => (e.1, e.2.1, k)) ++ seen) (k + 1) rest
  go [] 0 perRoot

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

private def extractHintDirs (msg : JsonVal) : List System.FilePath :=
  match msg.getStr? "method" with
  | some "initialize" =>
      match msg.getField? "params" with
      | some params =>
          let fromUri :=
            match params.getStr? "rootUri" with
            | some u => if u.isEmpty then [] else [uriToFilePath u]
            | none => []
          let fromPath :=
            match params.getStr? "rootPath" with
            | some p => if p.isEmpty then [] else [System.FilePath.mk p]
            | none => []
          fromUri ++ fromPath
      | none => []
  | some "textDocument/didOpen" =>
      match msg.getField? "params" >>= (·.getField? "textDocument") >>= (·.getStr? "uri") with
      | some u =>
          match (uriToFilePath u).parent with
          | some dir => [dir]
          | none => []
      | none => []
  | _ => []

/-- Run the total `feijoa lsp` stdio server loop until `exit` notification or stdin EOF. -/
def runLspServer (cfg : LspConfig) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut scannedDirs : List String := []
  let mut diskEntries : List (ModulePath × (String × String)) := []
  let mut perRoot : List (List (ModulePath × (String × String))) := []
  let mut perRootOffers : List (List (ModulePath × (String × String))) := []
  -- One directory named twice (once through a symlink) is scanned once, so a duplicate inside it
  -- is not reported as two roots offering one module (PR #1 review).
  let mut seenRoots : List System.FilePath := []
  let mut rootsScanned : List System.FilePath := []
  for dir in cfg.rootDirs do
    let real ← try IO.FS.realPath dir catch _ => pure dir
    if seenRoots.any (· == real) then continue
    seenRoots := seenRoots ++ [real]
    let found ← scanDirFjFilesIO dir cfg.maxFiles
    perRoot := perRoot ++ [found]
    rootsScanned := rootsScanned ++ [dir]
    scannedDirs := dir.toString :: scannedDirs
  -- Each root is asked for every module some root declares, so that a root's candidate without a
  -- readable header counts against another root's file, as in batch.
  let mods : List ModulePath := ((perRoot.foldl (· ++ ·) []).map (·.1)).eraseDups
  for dir in rootsScanned do
    perRootOffers := perRootOffers ++ [← rootOffersIO dir mods]
  -- Only offers count: two roots holding a module at a path batch never loads for it is no
  -- conflict, as in batch (PR #1 review).
  match findCrossRootDuplicate perRootOffers with
  | some (mp, u1, u2) =>
      IO.eprintln (s!"feijoa lsp: AMBIGUOUS_MODULE: module '{mp}' is offered by two --root " ++
        s!"directories ('{u1}' and '{u2}'); remove one root or rename one module")
      -- Exit `1`, as `check` and `extract` do for the same refusal (an import error, not usage).
      return 1
  | none => pure ()
  -- The index holds what batch would load and nothing else (PR #1 re-review): the roots' offers,
  -- the first root last so that its offer wins, as the batch loader takes the first offer. A file
  -- at another path in a root is not indexed, since batch reports `MISSING_MODULE` for it.
  for offers in perRootOffers.reverse do
    diskEntries := mergeDiskEntries diskEntries offers
  -- The modules the roots offer. A directory scanned later never replaces one of them (PR #1
  -- self-review), and neither does an open document at another path (PR #1 re-review): batch
  -- `check` uses a root's file whenever a root offers the module.
  let rootModules : List ModulePath := (perRootOffers.foldl (· ++ ·) []).map (·.1)
  let rootPins : List (ModulePath × List String) :=
    diskEntries.filterMap (fun e => if rootModules.any (· == e.1) then some (e.1, [e.2.1]) else none)
  -- The resolved path of each pinned file, so that a document a client opens through a symlink,
  -- or with its URI written differently, is recognized as the root's own file (PR #1 final review).
  let pinPaths : List (ModulePath × System.FilePath) := rootPins.map (fun (mp, us) =>
    (mp, match us with | u :: _ => uriToFilePath u | [] => System.FilePath.mk ""))
  let mut resolvedUris : List String := []
  let mut st : ServerState := { initServerState cfg.fuel with rootPins := rootPins }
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
            -- Opportunistically scan newly referenced workspace/parent dirs for cross-module imports
            for dir in extractHintDirs j do
              let key := dir.toString
              if !scannedDirs.any (· == key) then
                scannedDirs := key :: scannedDirs
                -- Such a directory is the checked file's directory in batch terms: it adds its
                -- offers (candidate paths only, as for a root) for modules no root offers.
                let found ← scanDirFjFilesIO dir cfg.maxFiles
                let mods := ((found.map (·.1)).eraseDups).filter (fun m => !rootModules.any (· == m))
                diskEntries := mergeDiskEntries diskEntries (← rootOffersIO dir mods)
            -- A document URI seen for the first time is resolved once; if it names a pinned root
            -- file, it joins that pin.
            match j.getField? "params" >>= (·.getField? "textDocument") >>= (·.getStr? "uri") with
            | some u =>
                if !resolvedUris.any (· == u) then
                  resolvedUris := u :: resolvedUris
                  let p := uriToFilePath u
                  let real ← try IO.FS.realPath p catch _ => pure p
                  match pinPaths.find? (fun (_, rp) => rp == real) with
                  | some (mp, _) =>
                      st := { st with rootPins := st.rootPins.map (fun (m, us) =>
                        if m == mp && !us.any (· == u) then (m, us ++ [u]) else (m, us)) }
                  | none => pure ()
            | none => pure ()
            let disk := makeDiskMap diskEntries
            let (st', outMsgs) := handleMessage disk st j
            st := st'
            writeLspFrames stdout outMsgs
  return st.exitCode

end Feijoa.LSP
