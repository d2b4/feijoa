import Feijoa.LSP.Index.Defs

namespace Feijoa.LSP

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

/-- `r` is the span and length of an identifier token in `toks`. -/
private def IsIdentTok (toks : List V2Tok) (r : Span × Nat) : Prop :=
  ∃ t ∈ toks, ∃ x, t.kind = .v1 (.ident x) ∧ t.span = r.1 ∧ x.length = r.2

private theorem IsIdentTok.mono {ts us : List V2Tok} {r : Span × Nat}
    (hsub : ∀ t ∈ ts, t ∈ us) (h : IsIdentTok ts r) : IsIdentTok us r := by
  obtain ⟨t, ht, x, hk, hs, hl⟩ := h
  exact ⟨t, hsub t ht, x, hk, hs, hl⟩

private theorem skipParentLead_mem {ts : List V2Tok} {t : V2Tok}
    (h : t ∈ skipParentLead ts) : t ∈ ts := by
  induction ts using skipParentLead.induct with
  | case1 _ rest ih => simp [skipParentLead] at h; exact List.mem_cons_of_mem _ (ih h)
  | case2 _ rest ih => simp [skipParentLead] at h; exact List.mem_cons_of_mem _ (ih h)
  | case3 ts h1 h2 => rw [skipParentLead] at h; exact h; all_goals assumption

private theorem lastDotIdent_spec (sp : Span) (len : Nat) (ts : List V2Tok) :
    lastDotIdent sp len ts = (sp, len) ∨ IsIdentTok ts (lastDotIdent sp len ts) := by
  induction sp, len, ts using lastDotIdent.induct with
  | case1 sp len sp1 x sp2 rest ih =>
      right
      rw [lastDotIdent]
      rcases ih with h | h
      · rw [h]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, x, rfl, rfl, rfl⟩
      · obtain ⟨t, ht, y, hk, hs, hl⟩ := h
        exact ⟨t, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht), y, hk, hs, hl⟩
  | case2 sp len ts hne => left; rw [lastDotIdent]; all_goals assumption

/-- A selection range found for a declaration is exactly one identifier token: its span, and its
    name's length (issue #206). #161 was a range built from the keyword's span and the declared
    name's length, which selected `de` for `def pz`. -/
theorem declSelFind_ident {sp : Span} {toks : List V2Tok} {r : Span × Nat}
    (h : declSelFind sp toks = some r) :
    ∃ pre t₀ post, toks = pre ++ t₀ :: post ∧ t₀.span = sp ∧
      ∃ t ∈ t₀ :: post, ∃ x, t.kind = .v1 (.ident x) ∧ t.span = r.1 ∧ x.length = r.2 := by
  induction toks with
  | nil => simp [declSelFind] at h
  | cons t rest ih =>
    unfold declSelFind at h
    split at h
    · rename_i hsp
      refine ⟨[], t, rest, rfl, beq_iff_eq.mp hsp, ?_⟩
      show IsIdentTok (t :: rest) r
      split at h
      · split at h
        · rename_i x spId tail
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, x, rfl, rfl, rfl⟩
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _,
            rfl, rfl, rfl⟩
        · simp at h
      · split at h
        · rename_i x spId after heq
          simp only [Option.some.injEq] at h
          subst h
          have hsub : ∀ u ∈ ({ kind := .v1 (.ident x), span := spId } :: after : List V2Tok),
              u ∈ t :: rest := by
            intro u hu; rw [← heq] at hu; exact skipParentLead_mem hu
          rcases lastDotIdent_spec spId x.length after with he | he
          · rw [he]; exact ⟨_, hsub _ List.mem_cons_self, x, rfl, rfl, rfl⟩
          · exact IsIdentTok.mono (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) he
        · simp at h
    · obtain ⟨pre, t₀, post, he, hs, hi⟩ := ih h
      exact ⟨t :: pre, t₀, post, by rw [he]; rfl, hs, hi⟩

private theorem collectQualSegs_mem_rem (acc : List Name) (endCol1 : Nat) (ts : List V2Tok)
    {t : V2Tok} (ht : t ∈ (collectQualSegs acc endCol1 ts).2.2) : t ∈ ts := by
  unfold collectQualSegs at ht
  split at ht
  · rename_i spDot x spId rest
    split at ht
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (collectQualSegs_mem_rem _ _ rest ht))
    · exact ht
  · exact ht
termination_by ts.length

private theorem collectQualSegs_covers (acc : List Name) (startCol1 endCol1 : Nat)
    (hStart : startCol1 > 0) (hLe : startCol1 ≤ endCol1) (ts : List V2Tok)
    (col : Nat)
    (hLo : startCol1 - 1 ≤ col)
    (hHi : col < (collectQualSegs acc endCol1 ts).2.1 - 1) :
    col < endCol1 - 1 ∨
    ∃ t ∈ ts,
      identTokWidth t.kind > 0 ∧
      t.span.col > 0 ∧
      t.span.col - 1 ≤ col ∧
      col < (t.span.col - 1) + identTokWidth t.kind := by
  unfold collectQualSegs at hHi
  split at hHi
  · rename_i spDot x spId rest
    split at hHi
    · rename_i hAdj
      simp only [Bool.and_eq_true, beq_iff_eq] at hAdj
      obtain ⟨hDotCol, hIdCol⟩ := hAdj
      have hStep := collectQualSegs_covers (acc ++ [x]) startCol1 (spId.col + x.length) hStart
        (by omega) rest col hLo hHi
      cases hStep with
      | inl hBefore =>
          by_cases hOld : col < endCol1 - 1
          · exact Or.inl hOld
          · right
            by_cases hOnDot : col = endCol1 - 1
            · refine ⟨{ kind := .v1 .dot, span := spDot }, List.mem_cons_self .., ?_⟩
              simp only [identTokWidth]
              omega
            · refine ⟨{ kind := .v1 (.ident x), span := spId },
                List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
              simp only [identTokWidth]
              omega
      | inr hInRest =>
          right
          obtain ⟨t, htMem, htProp⟩ := hInRest
          exact ⟨t, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htMem), htProp⟩
    · exact Or.inl hHi
  · exact Or.inl hHi
termination_by ts.length

private theorem lineIdentSpans_covers_tok (toks : List V2Tok) (s : LineIdentSpan)
    (hs : s ∈ lineIdentSpans toks) (col : Nat)
    (hLo : s.startCol ≤ col) (hHi : col < s.endCol) :
    ∃ t ∈ toks,
      identTokWidth t.kind > 0 ∧
      t.span.col > 0 ∧
      t.span.col - 1 ≤ col ∧
      col < (t.span.col - 1) + identTokWidth t.kind := by
  unfold lineIdentSpans at hs
  split at hs
  · cases hs
  · rename_i spQ x spId rest
    split at hs
    · rename_i hAdj
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hAdj
      obtain ⟨hQPos, hAdjEq⟩ := hAdj
      cases List.mem_cons.mp hs with
      | inl hEq =>
          subst hEq
          simp only at hLo hHi
          by_cases hOnQ : col = spQ.col - 1
          · refine ⟨{ kind := .question, span := spQ }, List.mem_cons_self .., ?_⟩
            simp only [identTokWidth]
            omega
          · refine ⟨{ kind := .v1 (.ident x), span := spId },
              List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
            simp only [identTokWidth]
            omega
      | inr hTail =>
          obtain ⟨t, htMem, htProp⟩ := lineIdentSpans_covers_tok rest s hTail col hLo hHi
          exact ⟨t, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htMem), htProp⟩
    · obtain ⟨t, htMem, htProp⟩ :=
        lineIdentSpans_covers_tok ({ kind := .v1 (.ident x), span := spId } :: rest) s hs col hLo hHi
      exact ⟨t, List.mem_cons_of_mem _ htMem, htProp⟩
  · rename_i x spId rest
    split at hs
    · rename_i hPos
      cases List.mem_cons.mp hs with
      | inl hEq =>
          subst hEq
          simp only at hLo hHi
          have hCov := collectQualSegs_covers [x] spId.col (spId.col + x.length) hPos
            (by omega) rest col hLo hHi
          cases hCov with
          | inl hFirst =>
              refine ⟨{ kind := .v1 (.ident x), span := spId }, List.mem_cons_self .., ?_⟩
              simp only [identTokWidth]
              omega
          | inr hLater =>
              obtain ⟨t, htMem, htProp⟩ := hLater
              exact ⟨t, List.mem_cons_of_mem _ htMem, htProp⟩
      | inr hTail =>
          obtain ⟨t, htMem, htProp⟩ :=
            lineIdentSpans_covers_tok (collectQualSegs [x] (spId.col + x.length) rest).2.2 s hTail col hLo hHi
          exact ⟨t, List.mem_cons_of_mem _ (collectQualSegs_mem_rem _ _ rest htMem), htProp⟩
    · obtain ⟨t, htMem, htProp⟩ := lineIdentSpans_covers_tok rest s hs col hLo hHi
      exact ⟨t, List.mem_cons_of_mem _ htMem, htProp⟩
  · rename_i hd rest _ _
    obtain ⟨t, htMem, htProp⟩ := lineIdentSpans_covers_tok rest s hs col hLo hHi
    exact ⟨t, List.mem_cons_of_mem _ htMem, htProp⟩
termination_by toks.length
decreasing_by
  all_goals
    simp_wf
    subst_vars
    simp only [List.length_cons]
    try exact Nat.lt_succ_of_le (collectQualSegs_rem_len_le _ _ _)
    try omega

/-- Every result of `tokenAtPosition src pos` comes from `lexV2Chars` on `pos.line`: it equals
    `s.text` for a span `s ∈ lineIdentSpans toks` that strictly covers `pos.character`
    (`s.startCol ≤ pos.character < s.endCol`), and every column of `[s.startCol, s.endCol)`
    (in particular `pos.character`) lies inside a name-constituent lexer token (`ident`, `.`,
    or `?`) produced by `lexV2Chars` (never inside a `--` comment). Issues #25, #29(5), #37. -/
theorem tokenAtPosition_from_lex (src : String) (pos : LspPos) (tok : String)
    (h : tokenAtPosition src pos = some tok) :
    ∃ line toks s,
      (splitLines src)[pos.line]? = some line ∧
      lexV2Chars line.toList = .ok toks ∧
      s ∈ lineIdentSpans toks ∧
      s.text = tok ∧
      s.startCol ≤ pos.character ∧
      pos.character < s.endCol ∧
      (∀ col, s.startCol ≤ col → col < s.endCol →
        ∃ t ∈ toks,
          identTokWidth t.kind > 0 ∧
          t.span.col > 0 ∧
          t.span.col - 1 ≤ col ∧
          col < (t.span.col - 1) + identTokWidth t.kind) := by
  unfold tokenAtPosition at h
  cases hLine : (splitLines src)[pos.line]? with
  | none => rw [hLine] at h; cases h
  | some line =>
      rw [hLine] at h; dsimp only at h
      cases hLex : lexV2Chars line.toList with
      | error e => rw [hLex] at h; cases h
      | ok toks =>
          rw [hLex] at h; dsimp only at h
          cases hFind : (lineIdentSpans toks).find?
              (fun s => s.startCol ≤ pos.character && pos.character < s.endCol) with
          | none => rw [hFind] at h; cases h
          | some s =>
              rw [hFind] at h
              injection h with hTok
              have hsMem : s ∈ lineIdentSpans toks := List.mem_of_find?_eq_some hFind
              have hsPred := List.find?_some hFind
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hsPred
              exact ⟨line, toks, s, rfl, hLex, hsMem, hTok, hsPred.1, hsPred.2,
                fun col hLo hHi => lineIdentSpans_covers_tok toks s hsMem col hLo hHi⟩


end Feijoa.LSP
