import Feijoa.LSP.IO

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

private theorem lexSurfaceLoop_acc :
    ∀ (fuel line col : Nat) (cs : List Char) (acc : List SurfaceTok),
      lexSurfaceLoop fuel line col cs acc =
        (lexSurfaceLoop fuel line col cs []).map (acc.reverse ++ ·) := by
  intro fuel
  induction fuel with
  | zero =>
      intro line col cs acc
      cases cs <;> simp [lexSurfaceLoop, Except.map]
  | succ fuel ih =>
      intro line col cs acc
      cases cs with
      | nil => simp [lexSurfaceLoop, Except.map]
      | cons c rest =>
          have hStep : ∀ (l' c' : Nat) (cs' : List Char) (tok : SurfaceTok),
              lexSurfaceLoop fuel l' c' cs' (tok :: acc) =
                (lexSurfaceLoop fuel l' c' cs' [tok]).map (acc.reverse ++ ·) := by
            intro l' c' cs' tok
            rw [ih l' c' cs' (tok :: acc), ih l' c' cs' [tok]]
            cases lexSurfaceLoop fuel l' c' cs' [] with
            | error e => rfl
            | ok ts => simp [Except.map, List.reverse_cons, List.append_assoc]
          unfold lexSurfaceLoop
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

private theorem lexSurfaceLoop_cons_acc {fuel line col : Nat} {cs : List Char} {tok : SurfaceTok}
    {toks : List SurfaceTok} (h : lexSurfaceLoop fuel line col cs [tok] = .ok toks) :
    ∃ tail, toks = tok :: tail ∧ lexSurfaceLoop fuel line col cs [] = .ok tail := by
  rw [lexSurfaceLoop_acc] at h
  cases h0 : lexSurfaceLoop fuel line col cs [] with
  | error e => rw [h0] at h; cases h
  | ok tail =>
      rw [h0] at h
      simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, Except.ok.injEq] at h
      exact ⟨tail, h.symm, rfl⟩

private theorem lexSurfaceLoop_skipWsAndComments (fuel line col : Nat) (cs : List Char)
    (toks : List SurfaceTok) (h : lexSurfaceLoop fuel line col cs [] = .ok toks) :
    ∃ fuel' line' col',
      lexSurfaceLoop fuel' line' col' (skipWsAndComments cs) [] = .ok toks := by
  unfold skipWsAndComments
  split
  · exact ⟨fuel, line, col, h⟩
  · rename_i rest
    cases fuel with
    | zero => simp [lexSurfaceLoop] at h
    | succ f =>
        simp only [lexSurfaceLoop] at h
        exact lexSurfaceLoop_skipWsAndComments f (line + 1) 1 rest toks h
  · rename_i rest
    cases fuel with
    | zero => simp [lexSurfaceLoop] at h
    | succ f =>
        simp only [lexSurfaceLoop] at h
        exact lexSurfaceLoop_skipWsAndComments f line (col + 1) rest toks h
  · rename_i rest
    cases fuel with
    | zero => simp [lexSurfaceLoop] at h
    | succ f =>
        simp only [lexSurfaceLoop] at h
        exact lexSurfaceLoop_skipWsAndComments f line (col + 1) rest toks h
  · rename_i rest
    cases fuel with
    | zero => simp [lexSurfaceLoop] at h
    | succ f =>
        simp only [lexSurfaceLoop] at h
        exact lexSurfaceLoop_skipWsAndComments f line (col + 1) rest toks h
  · rename_i rest
    cases fuel with
    | zero => simp [lexSurfaceLoop] at h
    | succ f =>
        simp only [lexSurfaceLoop] at h
        exact lexSurfaceLoop_skipWsAndComments f line (col + 2) (dropLineComment rest) toks h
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

private theorem lexSurfaceLoop_not_ws_head_word {fuel line col : Nat} {cs : List Char}
    {t : SurfaceTok} {restToks : List SurfaceTok}
    (hTrim : skipWsAndComments cs = cs)
    (hLex : lexSurfaceLoop fuel line col cs [] = .ok (t :: restToks))
    (hWord : t.kind = .v1 .kwModule ∨ ∃ x, t.kind = .v1 (.ident x)) :
    ∃ c rest,
      cs = c :: rest ∧
      isIdentStart c = true ∧
      surfaceKeywordOrIdent (c :: (takeIdentChars rest).1) = t.kind ∧
      ∃ f' l' c', lexSurfaceLoop f' l' c' (takeIdentChars rest).2 [] = .ok restToks := by
  cases fuel with
  | zero =>
      cases cs with
      | nil => simp [lexSurfaceLoop] at hLex
      | cons _ _ => simp [lexSurfaceLoop] at hLex
  | succ f =>
      cases cs with
      | nil => simp [lexSurfaceLoop] at hLex
      | cons c rest =>
          obtain ⟨hN1, hN2, hN3, hN4, hNotCmt⟩ := trimmed_not_ws_or_comment hTrim
          have hBadKind : ∀ (tok : SurfaceTok) (l' c' : Nat) (cs' : List Char),
              tok.kind ≠ .v1 .kwModule → (∀ x, tok.kind ≠ .v1 (.ident x)) →
              lexSurfaceLoop f l' c' cs' [tok] = .ok (t :: restToks) → False := by
            intro tok l' c' cs' h1 h2 hL
            obtain ⟨_, hEq, _⟩ := lexSurfaceLoop_cons_acc hL
            injection hEq with ht _
            subst ht
            cases hWord with
            | inl hm => exact h1 hm
            | inr hx => obtain ⟨x, hx⟩ := hx; exact h2 x hx
          unfold lexSurfaceLoop at hLex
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
                obtain ⟨tail, hEq, hTail⟩ := lexSurfaceLoop_cons_acc hLex
                injection hEq with ht hRest
                subst hRest
                refine ⟨c, rest, rfl, hStart, ?_, f, line, col + 1 + (takeIdentChars rest).1.length, hTail⟩
                exact congrArg SurfaceTok.kind ht.symm
              · cases hLex

private theorem lexSurfaceLoop_dot_head {fuel line col : Nat} {more : List Char} {toks : List SurfaceTok}
    (hLex : lexSurfaceLoop fuel line col ('.' :: more) [] = .ok toks) :
    (∃ sp tail, toks = { kind := .v1 .dotLBrace, span := sp } :: tail) ∨
    (∃ sp tail f' l' c',
      toks = { kind := .v1 .dot, span := sp } :: tail ∧
      lexSurfaceLoop f' l' c' more [] = .ok tail) := by
  cases fuel with
  | zero => simp [lexSurfaceLoop] at hLex
  | succ f =>
      simp only [lexSurfaceLoop] at hLex
      cases more with
      | nil =>
          obtain ⟨tail, hEq, hTail⟩ := lexSurfaceLoop_cons_acc hLex
          exact Or.inr ⟨⟨line, col⟩, tail, f, line, col + 1, hEq, hTail⟩
      | cons c2 rest2 =>
          cases hBrace : c2 == '{' with
          | true =>
              have hc2 : c2 = '{' := beq_iff_eq.mp hBrace
              subst hc2
              obtain ⟨tail, hEq, _⟩ := lexSurfaceLoop_cons_acc hLex
              exact Or.inl ⟨⟨line, col⟩, tail, hEq⟩
          | false =>
              have hne : c2 ≠ '{' := fun h => by rw [h] at hBrace; cases hBrace
              have hMatch :
                  lexSurfaceLoop f line (col + 1) (c2 :: rest2) [{ kind := .v1 .dot, span := ⟨line, col⟩ }] = .ok toks := by
                split at hLex
                · rename_i r hEq; injection hEq with hc; exact False.elim (hne hc)
                · exact hLex
              obtain ⟨tail, hEq, hTail⟩ := lexSurfaceLoop_cons_acc hMatch
              exact Or.inr ⟨⟨line, col⟩, tail, f, line, col + 1, hEq, hTail⟩

private theorem parseSurfaceModuleTail_no_dot {pfuel : Nat} {r2 : List SurfaceTok}
    {imps : List SurfaceImportSpec} {r3 : List SurfaceTok} {items : List SurfaceItem}
    (hImps : parseSurfaceImportSpecs pfuel r2 = .ok (imps, r3))
    (hItems : parseSurfaceItems false pfuel r3 = .ok (items, [])) :
    (∀ sp tail, r2 ≠ { kind := .v1 .dot, span := sp } :: tail) ∧
    (∀ sp tail, r2 ≠ { kind := .v1 .dotLBrace, span := sp } :: tail) := by
  constructor
  · intro sp tail hEq; subst hEq
    cases pfuel with
    | zero => simp [parseSurfaceImportSpecs] at hImps
    | succ pf =>
        simp only [parseSurfaceImportSpecs, Except.ok.injEq, Prod.mk.injEq] at hImps
        obtain ⟨_, hr3⟩ := hImps; subst hr3
        cases pf with
        | zero => simp [parseSurfaceItems, parseSurfaceItem] at hItems; cases hItems
        | succ _ => simp [parseSurfaceItems, parseSurfaceItem] at hItems; cases hItems
  · intro sp tail hEq; subst hEq
    cases pfuel with
    | zero => simp [parseSurfaceImportSpecs] at hImps
    | succ pf =>
        simp only [parseSurfaceImportSpecs, Except.ok.injEq, Prod.mk.injEq] at hImps
        obtain ⟨_, hr3⟩ := hImps; subst hr3
        cases pf with
        | zero => simp [parseSurfaceItems, parseSurfaceItem] at hItems; cases hItems
        | succ _ => simp [parseSurfaceItems, parseSurfaceItem] at hItems; cases hItems

private theorem lexSurfaceLoop_not_dot_of_ne_dot {fuel line col : Nat} {ch : Char} {more : List Char}
    {sp : Span} {tail : List SurfaceTok}
    (hTrim : skipWsAndComments (ch :: more) = ch :: more)
    (hNeDot : ch ≠ '.')
    (hNotWordDot : ¬(isIdentStart ch = true ∧ surfaceKeywordOrIdent (ch :: (takeIdentChars more).1) = .v1 .dot))
    (hLex : lexSurfaceLoop fuel line col (ch :: more) [] = .ok ({ kind := .v1 .dot, span := sp } :: tail)) :
    False := by
  cases fuel with
  | zero => simp [lexSurfaceLoop] at hLex
  | succ f1 =>
      obtain ⟨hN1, hN2, hN3, hN4, hNotCmt⟩ := trimmed_not_ws_or_comment hTrim
      have hNotTok : ∀ (tok : SurfaceTok) (l' c' : Nat) (cs' : List Char),
          tok.kind ≠ .v1 .dot →
          lexSurfaceLoop f1 l' c' cs' [tok] = .ok ({ kind := .v1 .dot, span := sp } :: tail) → False := by
        intro tok l' c' cs' hne hL
        obtain ⟨_, hEq, _⟩ := lexSurfaceLoop_cons_acc hL
        injection hEq with ht _
        exact hne (congrArg SurfaceTok.kind ht.symm)
      unfold lexSurfaceLoop at hLex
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
            obtain ⟨_, hEq, _⟩ := lexSurfaceLoop_cons_acc hLex
            injection hEq with ht _
            exact hNotWordDot ⟨hStart, congrArg SurfaceTok.kind ht.symm⟩
          · cases hLex

private theorem readModSegs_of_dotNames :
    ∀ (pfuel : Nat) (x0 : Name) (xs : List Name) (ts r2 : List SurfaceTok)
      (fuel line col : Nat) (cs : List Char),
      parseSurfaceDotNames pfuel ts = .ok (xs, r2) →
      (∀ sp tail, r2 ≠ { kind := .v1 .dot, span := sp } :: tail) →
      (∀ sp tail, r2 ≠ { kind := .v1 .dotLBrace, span := sp } :: tail) →
      lexSurfaceLoop fuel line col cs [] = .ok ts →
      let out :=
        match skipWsAndComments cs with
        | '.' :: more =>
            match readModSegs (skipWsAndComments more) with
            | some segs => some (x0 :: segs)
            | none => none
        | ch :: more =>
            if isIdentStart ch && surfaceKeywordOrIdent (ch :: (takeIdentChars more).1) == .v1 .dot then
              none
            else
              some [x0]
        | [] => some [x0]
      out = none ∨ out = some (x0 :: xs) := by
  intro pfuel
  induction pfuel with
  | zero =>
      intro _ _ ts _ _ _ _ _ hDot _ _ _
      simp [parseSurfaceDotNames] at hDot
  | succ pf ih =>
      intro x0 xs ts r2 fuel line col cs hDot hNoDot hNoDotLB hLex
      dsimp only
      obtain ⟨f0, l0, c0, hLex0⟩ := lexSurfaceLoop_skipWsAndComments fuel line col cs ts hLex
      cases hSkip : skipWsAndComments cs with
      | nil =>
          rw [hSkip] at hLex0
          have hTsNil : ts = [] := by
            cases f0 <;> simp only [lexSurfaceLoop, Except.ok.injEq] at hLex0 <;> exact hLex0.symm
          subst hTsNil
          simp only [parseSurfaceDotNames, Except.ok.injEq, Prod.mk.injEq] at hDot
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
                      if isIdentStart ch && surfaceKeywordOrIdent (ch :: (takeIdentChars more).1) == .v1 .dot then
                        none
                      else
                        some [x0]
                  | [] => some [x0]) =
                  (if isIdentStart ch && surfaceKeywordOrIdent (ch :: (takeIdentChars more).1) == .v1 .dot then
                    none
                  else
                    some [x0]) := by
                split
                · rename_i _ hEq; injection hEq with hc; exact False.elim (hNeDot hc)
                · rename_i ch' more' _ hEq; injection hEq with h1 h2; subst h1 h2; rfl
                · rename_i hEq; cases hEq
              rw [hBranch]
              cases hGuard : (isIdentStart ch && surfaceKeywordOrIdent (ch :: (takeIdentChars more).1) == .v1 .dot) with
              | true => exact Or.inl rfl
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hSkip] at hLex0
                  have hIdem : skipWsAndComments (ch :: more) = ch :: more := by
                    have := skipWsAndComments_idemp cs; rw [hSkip] at this; exact this
                  have hNotWordDot : ¬(isIdentStart ch = true ∧
                      surfaceKeywordOrIdent (ch :: (takeIdentChars more).1) = .v1 .dot) := by
                    rintro ⟨hS, hD⟩
                    rw [hS, hD] at hGuard
                    simp at hGuard
                  have hNotDotTok : ∀ sp tail, ts ≠ { kind := .v1 .dot, span := sp } :: tail := by
                    intro sp tail hEq; subst hEq
                    exact lexSurfaceLoop_not_dot_of_ne_dot hIdem hNeDot hNotWordDot hLex0
                  unfold parseSurfaceDotNames at hDot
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
              cases lexSurfaceLoop_dot_head hLex0 with
              | inl hLB =>
                  obtain ⟨sp, tail, hTsEq⟩ := hLB
                  subst hTsEq
                  simp only [parseSurfaceDotNames, Except.ok.injEq, Prod.mk.injEq] at hDot
                  obtain ⟨_, hr2⟩ := hDot
                  exact False.elim (hNoDotLB sp tail hr2.symm)
              | inr hD =>
                  obtain ⟨spDot, tail1, f1, l1, c1, hTsEq, hLex1⟩ := hD
                  subst hTsEq
                  unfold parseSurfaceDotNames at hDot
                  split at hDot
                  · cases hDot
                  · rename_i pf' spD' x1 spId restToks hPfEq hListEq
                    injection hPfEq with hpf; subst hpf
                    injection hListEq with _ hTail1; subst hTail1
                    obtain ⟨⟨xs', r2'⟩, hRec, hOk⟩ := except_bind_ok hDot
                    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
                    obtain ⟨hxs, hr2⟩ := hOk; subst hxs hr2
                    obtain ⟨f2, l2, c2, hLex2⟩ := lexSurfaceLoop_skipWsAndComments f1 l1 c1 more _ hLex1
                    obtain ⟨cId, restId, hMoreEq, hStart, hKw, f3, l3, c3, hLex3⟩ :=
                      lexSurfaceLoop_not_ws_head_word (skipWsAndComments_idemp more) hLex2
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
                            if isIdentStart ch' && surfaceKeywordOrIdent (ch' :: (takeIdentChars more').1) == .v1 .dot then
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
                            if isIdentStart ch && surfaceKeywordOrIdent (ch :: (takeIdentChars more).1) == .v1 .dot then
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

/-- On every source file accepted by `parseSurfaceChars`, the fast header reader
    `extractModulePathQuick` returns either `none` (causing `headerModulePath` to fall back to
    `parseSurfaceChars`) or `some (modNameToPath m.name)` (Issue #29(2)). -/
theorem extractModulePathQuick_agrees_parseSurfaceChars (src : String) (m : SurfaceModule)
    (h : parseSurfaceChars src.toList = .ok m) :
    extractModulePathQuick src = none ∨ extractModulePathQuick src = some (modNameToPath m.name) := by
  unfold parseSurfaceChars at h
  obtain ⟨toks, hLex, hAll⟩ := except_bind_ok h
  obtain ⟨m0, hMod, hLocated⟩ := except_bind_ok hAll
  injection hLocated with hLocated
  subst hLocated
  unfold parseSurfaceModuleTokens at hMod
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
      obtain ⟨hNoDot, hNoDotLB⟩ := parseSurfaceModuleTail_no_dot hImps hItems
      cases toks with
      | nil => cases hExpectMod
      | cons tMod toksRest =>
          unfold expectCoreTok at hExpectMod
          dsimp only at hExpectMod
          cases hIsMod : (tMod.kind == .v1 .kwModule) with
          | false => rw [hIsMod] at hExpectMod; cases hExpectMod
          | true =>
              rw [hIsMod] at hExpectMod
              simp only [↓reduceIte, Except.ok.injEq] at hExpectMod
              subst hExpectMod
              have htModKind : tMod.kind = .v1 .kwModule := beq_iff_eq.mp hIsMod
              obtain ⟨f0, l0, c0, hLex0⟩ :=
                lexSurfaceLoop_skipWsAndComments (src.toList.length + 1) 1 1 src.toList (tMod :: toksRest) hLex
              obtain ⟨cM, restM, hSkipEq, hStartM, hKwMod, f1, l1, c1, hLex1⟩ :=
                lexSurfaceLoop_not_ws_head_word (skipWsAndComments_idemp src.toList) hLex0 (Or.inl htModKind)
              rw [htModKind] at hKwMod
              unfold parseSurfaceModName at hModName
              split at hModName
              · rename_i x0 sp0 rest0
                obtain ⟨⟨xs, r2'⟩, hDot, hOk⟩ := except_bind_ok hModName
                simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
                obtain ⟨hmname, hr2'⟩ := hOk; subst hmname hr2'
                obtain ⟨f2, l2, c2, hLex2⟩ :=
                  lexSurfaceLoop_skipWsAndComments f1 l1 c1 (takeIdentChars restM).2 _ hLex1
                obtain ⟨c0', rest0', hSkip1Eq, hStart0, hKw0, f3, l3, c3, hLex3⟩ :=
                  lexSurfaceLoop_not_ws_head_word (skipWsAndComments_idemp (takeIdentChars restM).2)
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
                        if isIdentStart ch' && surfaceKeywordOrIdent (ch' :: (takeIdentChars more').1) == .v1 .dot then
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

/-- On every source file accepted by `parseSurfaceChars`, `headerModulePath` returns the exact
    declared module path `some (modNameToPath m.name)`. -/
theorem headerModulePath_agrees_parseSurfaceChars (src : String) (m : SurfaceModule)
    (h : parseSurfaceChars src.toList = .ok m) :
    headerModulePath src = some (modNameToPath m.name) := by
  unfold headerModulePath
  cases extractModulePathQuick_agrees_parseSurfaceChars src m h with
  | inl hNone => rw [hNone, h]
  | inr hSome => rw [hSome]


end Feijoa.LSP
