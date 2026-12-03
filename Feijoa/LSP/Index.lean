import Feijoa.LSP.Protocol

/-!
# LSP Symbol Index, Cursor Analysis & `feijoa/goals` Queries (`Feijoa.LSP.Index`)

Pure source-analysis and query engine for `feijoa lsp` (Phase 7b `M7.4`):
- Declaration index (`DeclEntry`) built from verified `CheckV2Report` or parsed `V2Module`.
- Identifier/qualified-name extraction at cursor (`identAtPosition`).
- `textDocument/documentSymbol`, `textDocument/definition`, `textDocument/hover`
  (showing both declaration signatures/assumptions and live cubical goal states),
  `textDocument/completion` (context-aware tactics + declarations + keywords), and
  custom `feijoa/goals` query.
-/

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

/-- Indexed declaration metadata for hover, go-to-definition, symbols, and completion. -/
structure DeclEntry where
  mod : ModName
  uri : String
  name : String
  kind : SDeclKind
  levelParams : List String
  span : Span
  selSpan : Span
  selLen : Nat
  endLine : Nat
  endCol : Nat
  typeText : String
  assumptions : List String
  /-- For a structure type `S`: its direct fields (parent fields `toP`, then its own), whose
      projections are `S_<field>`. `none` for every other declaration. -/
  structFields : Option (List String) := none
  /-- The declarations the checked declaration refers to directly, as `(module, name)`: from
      the check report of the current text, so empty when the declaration has not checked. -/
  refs : List (ModName × String) := []
  deriving DecidableEq, Repr

/-! ## 1. Pretty-Printing & Index Construction -/

private def ppV2ParamBrief (p : V2Param) : String :=
  let nm := nameToString p.name
  match p.mode with
  | .explicit => s!"({nm} : ...)"
  | .implicit => s!"\{{nm} : ...}"

private def skipParentLead : List V2Tok → List V2Tok
  | { kind := .v1 .lparen, .. } :: rest | { kind := .v1 .atSign, .. } :: rest =>
      skipParentLead rest
  | ts => ts

private def lastDotIdent (sp : Span) (len : Nat) : List V2Tok → Span × Nat
  | { kind := .v1 .dot, .. } :: { kind := .v1 (.ident x), span := sp2 } :: rest =>
      lastDotIdent sp2 x.length rest
  | _ => (sp, len)

private def isDeclOrStructKw : V2TokKind → Bool
  | .v1 .kwDef | .v1 .kwOpaque | .v1 .kwTheorem | .v1 .kwAxiom | .kwStructure => true
  | _ => false

/-- Locate the identifier token naming a declaration whose span is `sp`:
    - `def`/`theorem`/`opaque`/`axiom` `foo` and `structure S` (for both `S` and `S_mk`)
      have `d.span` at the keyword, so the identifier is the immediately following token.
    - Structure field and parent projections (`S_field`, `S_toP`) have `d.span` at the field
      or parent clause (`val : T`, `baseP : P`, `P`, `M.P`, `@M.P A`, `(P A)`), selecting the
      field name or parent structure's identifier (#161).
    `none` when no token starts at `sp` or none follows that names the declaration. Whatever it
    returns is the span and length of one identifier token (`declSelFind_ident`, #206). -/
def declSelFind (sp : Span) : List V2Tok → Option (Span × Nat)
  | [] => none
  | t :: rest =>
      if t.span == sp then
        if isDeclOrStructKw t.kind then
          match rest with
          | { kind := .v1 (.ident x), span := spId } :: _ => some (spId, x.length)
          | _ => none
        else
          match skipParentLead (t :: rest) with
          | { kind := .v1 (.ident x), span := spId } :: after =>
              some (lastDotIdent spId x.length after)
          | _ => none
      else declSelFind sp rest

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

/-- The selection of a declaration: its identifier token, or `(d.span, 0)` when no token names
    it. Length `0` means "no name token", and `declRanges` then selects the whole declaration
    range, which LSP allows; the previous fallback, the keyword's span with the name's length,
    was the #161 bug (issue #206). The server indexes the text it parsed, and no input is known
    to reach the fallback there; an index built from other text, such as text that does not lex,
    reaches it (`FeijoaTests/LSP.lean` 12b). -/
private def declSelTarget (toks : List V2Tok) (d : V2Decl) : Span × Nat :=
  (declSelFind d.span toks).getD (d.span, 0)

/-- Build `DeclEntry` list from `src` and parsed `v2Mod`, enriched with verified `CheckCharReport`
    signatures and transitive assumptions when available. -/
def buildDeclIndex (uri : String) (src : String) (v2Mod : V2Module)
    (checkedOpt : Option CheckCharReport) (withRefs : Bool := false) : List DeclEntry :=
  let srcLines := (src.splitOn "\n").toArray
  let totalLines := srcLines.size
  let toks := match lexV2Chars src.toList with | .ok ts => ts | .error _ => []
  let spans := v2Mod.decls.map (·.span)
  let rec go (idx : Nat) : List V2Decl → List DeclEntry
    | [] => []
    | d :: rest =>
        let nextLine :=
          match spans[idx + 1]? with
          | some sp => if sp.line > d.span.line then sp.line - 1 else d.span.line
          | none => max d.span.line totalLines
        let endCol := if nextLine > 0 then ((srcLines[nextLine - 1]?).map (·.length)).getD 0 else 0
        let (selSp, selLen) := declSelTarget toks d
        let nm := nameToString d.name
        let lps := d.levelParams.map nameToString
        let (tyStr, assumps) :=
          match checkedOpt with
          | some rep =>
              match rep.decls.find? (fun (cd : CheckedDecl) => modNameEq cd.mod v2Mod.name && nameEq cd.source.name d.name) with
              | some cd =>
                  (prettySExpr cd.source.ty, cd.assumptions.map (lookupDeclLabel rep.decls))
              | none =>
                  let pStr := String.intercalate " " (d.params.map ppV2ParamBrief)
                  (if pStr.isEmpty then "<unverified>" else s!"{pStr} -> ...", [])
          | none =>
              let pStr := String.intercalate " " (d.params.map ppV2ParamBrief)
              (if pStr.isEmpty then "<unverified>" else s!"{pStr} -> ...", [])
        let sFields : Option (List String) :=
          d.structMeta?.map (fun (sm : V2StructMeta) =>
            (sm.parents.map (fun (p : V2StructParentMeta) => p.fieldName) ++ sm.ownFields).map nameToString)
        let refs : List (ModName × String) :=
          match (if withRefs then checkedOpt else none) with
          | some rep =>
              match rep.decls.find? (fun (cd : CheckedDecl) => modNameEq cd.mod v2Mod.name && nameEq cd.source.name d.name) with
              | some cd =>
                  (declDeps cd.core).eraseDups.filterMap (fun (i : Nat) =>
                    (rep.decls.find? (fun (c : CheckedDecl) => c.declId == i)).map
                      (fun (c : CheckedDecl) => (c.mod, nameToString c.source.name)))
              | none => []
          | none => []
        let entry : DeclEntry :=
          { mod := v2Mod.name
            uri := uri
            name := nm
            kind := d.kind
            levelParams := lps
            span := d.span
            selSpan := selSp
            selLen := selLen
            endLine := nextLine
            endCol := endCol
            typeText := tyStr
            assumptions := assumps
            structFields := sFields
            refs := refs }
        entry :: go (idx + 1) rest
  go 0 v2Mod.decls

/-! ## 2. Cursor Token Extraction (Lexer-Backed, Issues #25 & #29(5)) -/

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

/-- Split a source string into 0-indexed lines. -/
def splitLines (src : String) : Array String :=
  (src.splitOn "\n").toArray

private def takeCharsBeforeSpan : Nat → Nat → Span → List Char → List Char
  | _, _, _, [] => []
  | line, col, stop, c :: rest =>
      if line > stop.line || (line == stop.line && col ≥ stop.col) then []
      else if c == '\n' then c :: takeCharsBeforeSpan (line + 1) 1 stop rest
      else c :: takeCharsBeforeSpan line (col + 1) stop rest

/-- Lex `cs` with `lexV2Chars`, or when a lex error occurs at `sp`, lex the exact valid prefix
    preceding the offending lexeme and return `(prefixToks, false)` (issues #130, #160). -/
def lexV2ValidPrefix (cs : List Char) : List V2Tok × Bool :=
  match lexV2Chars cs with
  | .ok ts => (ts, true)
  | .error ferr =>
      let stopInfo? : Option (Span × Bool) :=
        match ferr with
        | .lexFuelExhausted sp | .unexpectedDash sp => some (sp, false)
        | .unexpectedChar sp c => some (sp, isIdentCont c)
        | _ => none
      match stopInfo? with
      | none => ([], false)
      | some (sp, dropNumPrefix) =>
          let pre := takeCharsBeforeSpan 1 1 sp cs
          let preClean :=
            if dropNumPrefix then (pre.reverse.dropWhile (fun ch => (digitVal ch).isSome)).reverse
            else pre
          match lexV2Chars preClean with
          | .ok ts => (ts, false)
          | .error _ => ([], false)

/-- A cursor-selectable name span (identifier, dot-qualified `Mod.name`, or named hole `?h`)
    extracted directly from a `V2` lexer token stream on a single line. -/
structure LineIdentSpan where
  text : String
  startCol : Nat  -- 0-based inclusive column
  endCol : Nat    -- 0-based exclusive column
  deriving DecidableEq, Repr

/-- Character width of a name-constituent lexer token on a single line. -/
def identTokWidth : V2TokKind → Nat
  | .v1 (.ident x) => x.length
  | .v1 .dot => 1
  | .question => 1
  | _ => 0

/-- Collect contiguous `.ident` segments separated by adjacent `.dot` tokens starting at `endCol1`. -/
def collectQualSegs (acc : List Name) (endCol1 : Nat) : List V2Tok → List Name × Nat × List V2Tok
  | { kind := .v1 .dot, span := spDot } :: { kind := .v1 (.ident x), span := spId } :: rest =>
      if spDot.col == endCol1 && spId.col == endCol1 + 1 then
        collectQualSegs (acc ++ [x]) (spId.col + x.length) rest
      else
        (acc, endCol1, { kind := .v1 .dot, span := spDot } :: { kind := .v1 (.ident x), span := spId } :: rest)
  | rest => (acc, endCol1, rest)

private theorem collectQualSegs_rem_len_le (acc : List Name) (endCol1 : Nat) (ts : List V2Tok) :
    (collectQualSegs acc endCol1 ts).2.2.length ≤ ts.length := by
  unfold collectQualSegs
  split
  · rename_i spDot x spId rest
    split
    · have h := collectQualSegs_rem_len_le (acc ++ [x]) (spId.col + x.length) rest
      simp only [List.length_cons]
      omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _
termination_by ts.length

/-- Extract 0-based identifier, dot-qualified name, and `?hole` spans directly from a single line's
    `V2` token stream (never re-implementing `--` comments or identifier lexing). -/
def lineIdentSpans (toks : List V2Tok) : List LineIdentSpan :=
  match toks with
  | [] => []
  | { kind := .question, span := spQ } :: { kind := .v1 (.ident x), span := spId } :: rest =>
      if spQ.col > 0 && spQ.col + 1 == spId.col then
        { text := "?" ++ String.ofList x
          startCol := spQ.col - 1
          endCol := (spId.col - 1) + x.length } :: lineIdentSpans rest
      else
        lineIdentSpans ({ kind := .v1 (.ident x), span := spId } :: rest)
  | { kind := .v1 (.ident x), span := spId } :: rest =>
      if spId.col > 0 then
        let res := collectQualSegs [x] (spId.col + x.length) rest
        { text := String.intercalate "." (res.1.map String.ofList)
          startCol := spId.col - 1
          endCol := res.2.1 - 1 } :: lineIdentSpans res.2.2
      else
        lineIdentSpans rest
  | _ :: rest => lineIdentSpans rest
termination_by toks.length
decreasing_by
  all_goals
    simp_wf
    try (have h := collectQualSegs_rem_len_le [x] (spId.col + x.length) rest; omega)
    try omega

/-- Extract the identifier (or qualified `Mod.name` / hole `?h`) under 0-based `pos` directly from
    `lexV2Chars` on `pos.line`. Words inside `--` comments are discarded by the lexer. -/
def tokenAtPosition (src : String) (pos : LspPos) : Option String :=
  match (splitLines src)[pos.line]? with
  | none => none
  | some line =>
      match lexV2Chars line.toList with
      | .error _ => none
      | .ok toks =>
          match (lineIdentSpans toks).find? (fun s => s.startCol ≤ pos.character && pos.character < s.endCol) with
          | some s => some s.text
          | none => none

/-- Whether 0-based `pos` is on the last segment of the dotted name under it: on `fieldA` in
    `r.fieldA`, not on `r`. False when no name is under `pos`. -/
def onLastNameSegment (src : String) (pos : LspPos) : Bool :=
  match (splitLines src)[pos.line]? with
  | none => false
  | some line =>
      match lexV2Chars line.toList with
      | .error _ => false
      | .ok toks =>
          match (lineIdentSpans toks).find? (fun s => s.startCol ≤ pos.character && pos.character < s.endCol) with
          | some s =>
              let lastLen := (s.text.toList.reverse.takeWhile (· != '.')).length
              pos.character + lastLen ≥ s.endCol
          | none => false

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

/-- Parse a cursor token into `(qualMod?, name)` (e.g., `"V2.Prelude.ua"` → `(some "V2.Prelude", "ua")`). -/
def splitQualToken (tok : String) : Option String × String :=
  if tok.startsWith "?" then (none, tok)
  else
    let parts := tok.splitOn "."
    match parts.reverse with
    | [] => (none, tok)
    | [single] => (none, single)
    | nm :: revMod => (some (String.intercalate "." revMod.reverse), nm)

private inductive ByScanState where
  | outside
  | afterBy
  | inBy (depth : Nat)

/-- Structurally scan characters of one source line, tracking brace nesting depth once
    inside a `by { ... }` block so implicit `{A : U 0}` and universe `.{u}` braces
    before `by {` are ignored. -/
private def scanLineByState (prevIdent : Bool) (st : ByScanState) : List Char → ByScanState
  | [] => match st with | .inBy d => .inBy d | _ => .outside
  | '-' :: '-' :: _ => match st with | .inBy d => .inBy d | _ => .outside
  | 'b' :: 'y' :: rest =>
      match st with
      | .outside =>
          if !prevIdent then
            match rest with
            | c :: _ =>
                if isIdentChar c then scanLineByState true .outside rest
                else scanLineByState false .afterBy rest
            | [] => .outside
          else
            scanLineByState true .outside rest
      | .afterBy => scanLineByState true .outside rest
      | .inBy d => scanLineByState true (.inBy d) rest
  | c :: rest =>
      match st with
      | .outside => scanLineByState (isIdentChar c) .outside rest
      | .afterBy =>
          if c == ' ' || c == '\t' then scanLineByState false .afterBy rest
          else if c == '{' then scanLineByState false (.inBy 1) rest
          else scanLineByState (isIdentChar c) .outside rest
      | .inBy d =>
          if c == '{' then scanLineByState false (.inBy (d + 1)) rest
          else if c == '}' then
            if d <= 1 then scanLineByState false .outside rest
            else scanLineByState false (.inBy (d - 1)) rest
          else scanLineByState (isIdentChar c) (.inBy d) rest

/-- Check if cursor position appears inside a `by { ... }` block on the current or recent lines. -/
def isLikelyInByBlock (src : String) (pos : LspPos) : Bool :=
  let lines := splitLines src
  let lo := if pos.line >= 16 then pos.line - 16 else 0
  let rec scan (fuel i : Nat) (st : ByScanState) : Bool :=
    match fuel with
    | 0 => match st with | .inBy _ => true | _ => false
    | fuel' + 1 =>
        if i > pos.line then match st with | .inBy _ => true | _ => false
        else
          let ln := (lines[i]?).getD ""
          let pref := if i == pos.line then (ln.take (pos.character + 1)).toString else ln
          let nextSt := scanLineByState false st pref.toList
          scan fuel' (i + 1) nextSt
  scan (pos.line - lo + 1) lo .outside

/-! ## 3. LSP Queries (`documentSymbol`, `definition`, `hover`, `completion`, `feijoa/goals`) -/

def renderDeclHeader (e : DeclEntry) : String :=
  let kw := declKindToString e.kind
  let lp := if e.levelParams.isEmpty then "" else ".{" ++ String.intercalate ", " e.levelParams ++ "}"
  let ass := if e.assumptions.isEmpty then "[]" else "[" ++ String.intercalate ", " e.assumptions ++ "]"
  s!"```feijoa\n{kw} {modNameToString e.mod}.{e.name}{lp} :\n  {e.typeText}\n```\nAssumptions: `{ass}`"

def renderGoalMarkdown (g : DisplayGoal) : String :=
  let qname := s!"{modNameToString g.mod}.{nameToString g.decl}"
  let label := match g.holeName with | some h => s!"?{nameToString h}" | none => "?_"
  let dimsLine := if g.dims.isEmpty then [] else [s!"dims: {String.intercalate ", " (g.dims.map nameToString)}"]
  let facesLine := if g.faces.isEmpty then [] else [s!"faces: {String.intercalate ", " (g.faces.map ppSCof)}"]
  let localLines := g.locals.map fun (x, ty) => s!"{nameToString x} : {prettySExpr ty}"
  let targetLine := [s!"|- {prettySExpr g.target}"]
  let body := String.intercalate "\n" (dimsLine ++ facesLine ++ localLines ++ targetLine)
  s!"**Goal `{label}` in `{qname}`**\n```feijoa\n{body}\n```"

/-- Resolve a qualified module prefix `mRaw` against the current module (`localDecls`), direct
    imports (`impMods` / `impSpecs`), and import aliases (`as Alias`), returning `some m` iff all
    matching declarations/clauses agree on a single canonical `ModName` (#142, #158). -/
private def resolveQualMod? (localDecls : List DeclEntry) (impMods : List ModName)
    (impSpecs : List V2ImportSpec) (mRaw : ModName) : Option ModName :=
  let cands0 : List ModName :=
    if localDecls.any (fun e => modNameEq e.mod mRaw) then [mRaw] else []
  let cands1 : List ModName :=
    if (impMods.any (modNameEq · mRaw) || impSpecs.any (fun s => modNameEq s.mod mRaw)) &&
        !cands0.any (modNameEq · mRaw) then
      cands0 ++ [mRaw]
    else cands0
  let cands :=
    impSpecs.foldl (fun acc s =>
      match s.alias? with
      | some al =>
          if modNameEq al mRaw && !acc.any (modNameEq · s.mod) then acc ++ [s.mod]
          else acc
      | none => acc) cands1
  match cands with
  | [m] => some m
  | _ => none

/-- The positions of the `section`, `universe`, `variable` and `include` keywords of `src`: the
    section items, which are not part of any declaration. These keywords appear nowhere else (`end`
    does, after `match` and `structure`, so it is not used). `none` when `src` does not lex. -/
def sectionItemSpans? (src : String) : Option (List Span) :=
  match lexV2Chars src.toList with
  | .ok ts =>
      some (ts.filterMap fun t =>
        match t.kind with
        | .kwSection | .kwUniverse | .kwVariable | .kwInclude => some t.span
        | _ => none)
  | .error _ => none

/-- Whether `qual` names the document's module, an import or an import alias, so that `qual.x` is
    a qualified name rather than a projection. -/
def isKnownModule (localDecls : List DeclEntry) (impMods : List ModName)
    (impSpecs : List V2ImportSpec) (qual : String) : Bool :=
  match parseModNameString qual with
  | some m =>
      localDecls.any (fun e => modNameEq e.mod m) || impMods.any (modNameEq · m) ||
        impSpecs.any (fun sp => modNameEq sp.mod m || (sp.alias?.map (modNameEq · m)).getD false)
  | none => false

/-- Resolve the projection `field` used at 0-based `pos` (issue #95) from what the checker chose:
    the declaration around `pos` must have checked in the current text, and refer to exactly one
    projection `S_field`, where `field` is a direct field of the structure `S`. A declaration that
    has not checked, or that uses two projections named `…_field`, gives `none`. -/
def resolveProjectionField (src : String) (pos : LspPos) (localDecls : List DeclEntry)
    (workspaceDecls : List (ModName × List DeclEntry)) (field : String) : Option DeclEntry := do
  guard (!field.isEmpty)
  -- The cursor as a 1-based (line, column), the lexer's convention.
  let cur : Span := ⟨pos.line + 1, pos.character + 1⟩
  let spanLt (a b : Span) : Bool := a.line < b.line || (a.line == b.line && a.col < b.col)
  -- Declarations follow one another in the text, so the cursor is in the one that starts last at
  -- or before it. Compare positions, not lines: a declaration can start on the line where the
  -- previous one ends. Entries with the same start, such as a structure and its constructor, are
  -- one declaration; the first of them is used (issue #109).
  let starts := localDecls.filter (fun e => !spanLt cur e.span)
  let latest ← starts.foldl (fun acc e => match acc with
    | none => some e.span
    | some sp => if spanLt sp e.span then some e.span else acc) none
  let encl ← starts.find? (fun e => e.span == latest)
  -- A section item (`section`, `universe`, `variable`, `include`) between that start and the cursor
  -- means the cursor is past the declaration's own text: no answer rather than a wrong one.
  let items ← sectionItemSpans? src
  guard (!items.any (fun sp => !spanLt sp encl.span && !spanLt cur sp))
  -- The document's own module is read from the current parse, never from `workspaceDecls`.
  let declsOf (m : ModName) : List DeclEntry :=
    if localDecls.any (fun e => modNameEq e.mod m) then localDecls
    else match workspaceDecls.find? (fun p => modNameEq p.1 m) with
      | some (_, es) => es
      | none => []
  let suffix := "_" ++ field
  -- The references are from the document's last check. An imported module's index may be newer:
  -- if a reference named `…_field` is missing from it, the answer could be stale.
  guard (encl.refs.all (fun r => !r.2.endsWith suffix || (declsOf r.1).any (·.name == r.2)))
  let isProjRef (r : ModName × String) : Bool :=
    r.2.endsWith suffix && r.2.length > suffix.length &&
      let sName := (r.2.take (r.2.length - suffix.length)).toString
      (declsOf r.1).any (fun e => e.name == sName && (e.structFields.getD []).contains field)
  match encl.refs.filter isProjRef with
  | [r] => (declsOf r.1).find? (fun e => e.name == r.2)
  | _ => none

/-- Resolve the postfix projection `x.field` under 0-based `pos`, with the cursor on `field`, the
    last segment of `tok` (issue #95). `x` must not be a module, an import or an alias. -/
def resolveFieldProjection (src : String) (pos : LspPos) (localDecls : List DeclEntry)
    (workspaceDecls : List (ModName × List DeclEntry)) (impMods : List ModName)
    (impSpecs : List V2ImportSpec) (tok : String) : Option DeclEntry := do
  guard (onLastNameSegment src pos)
  let segs := tok.splitOn "."
  guard (segs.length ≥ 2)
  let field ← segs.getLast?
  -- `M.x` with `M` the document's module, an import or an alias is a qualified name.
  guard (!isKnownModule localDecls impMods impSpecs (String.intercalate "." segs.dropLast))
  resolveProjectionField src pos localDecls workspaceDecls field

/-- The index of the segment that covers 0-based column `c`, for segments starting at `col` and
    separated by one `.`, which belongs to the segment before it. -/
private def segmentIndexAt (c : Nat) : Nat → Nat → List String → Nat
  | i, _, [] => i
  | i, _, [_] => i
  | i, col, seg :: rest =>
      if c < col + seg.length + 1 then i else segmentIndexAt c (i + 1) (col + seg.length + 1) rest

/-- The dotted name under 0-based `pos` (not a `?hole`), read from its line as `tokenAtPosition`
    reads it: its segments, the index of the segment under `pos`, and whether it is a postfix
    projection on a parenthesized expression, `(e).field` (issue #119). That holds when the
    document's tokens before the name are `)` then `.`, whatever the spacing or line breaks. Only
    `)` counts: a `.` after a name may continue that name or end a binder (`PathP (i . A)`), which
    only the parser can tell apart. -/
def nameSegmentAt (src : String) (pos : LspPos) : Option (List String × Nat × Bool) := do
  let lines := splitLines src
  let line ← lines[pos.line]?
  let toks ← (lexV2Chars line.toList).toOption
  let s ← (lineIdentSpans toks).find? (fun s => s.startCol ≤ pos.character && pos.character < s.endCol)
  guard (!s.text.startsWith "?")
  let segs := s.text.splitOn "."
  -- The name's first token is at 1-based column `startCol + 1`.
  let (all, complete) := lexV2ValidPrefix src.toList
  let afterParenDot : Bool :=
    match all.findIdx? (fun t => t.span.line == pos.line + 1 && t.span.col == s.startCol + 1) with
    | some k =>
        let kindAt (i : Nat) : Option V2TokKind := (all[i]?).map (·.kind)
        match kindAt (k - 1), kindAt (k - 2) with
        | some (.v1 .dot), some (.v1 .rparen) => 2 ≤ k
        | _, _ => false
    | none =>
        -- When a lex error precedes `pos`, fail toward no answer whenever the name follows `.` on
        -- its own line (or a trailing `.` at the end of the preceding line), never resolving to a
        -- same-named declaration (issue #160).
        if complete then false
        else
          match toks.findIdx? (fun t => t.span.col == s.startCol + 1) with
          | some 0 =>
              if pos.line > 0 then
                match lines[pos.line - 1]? with
                | some prevLine =>
                    let (prevToks, _) := lexV2ValidPrefix prevLine.toList
                    prevToks.getLast?.map (·.kind) == some (.v1 .dot)
                | none => false
              else false
          | some kl => (toks[kl - 1]?).map (·.kind) == some (.v1 .dot)
          | none => false
  return (segs, segmentIndexAt pos.character 0 s.startCol segs, afterParenDot)

def lookupDeclEntry (localDecls : List DeclEntry) (workspaceDecls : List (ModName × List DeclEntry))
    (impMods : List ModName) (qual? : Option String) (nm : String)
    (impSpecs : List V2ImportSpec := []) : Option DeclEntry :=
  match qual? with
  | some qm =>
      match parseModNameString qm with
      | some mRaw =>
          match resolveQualMod? localDecls impMods impSpecs mRaw with
          | some m =>
              if localDecls.any (fun e => modNameEq e.mod m) then
                localDecls.find? (fun e => modNameEq e.mod m && e.name == nm)
              else
                match workspaceDecls.find? (fun p => modNameEq p.1 m) with
                | some (_, es) => es.find? (fun e => e.name == nm)
                | none => none
          | none => none
      | none => none
  | none =>
      match localDecls.find? (fun e => e.name == nm) with
      | some e => some e
      | none =>
          let nmChars := nm.toList
          let matchesByMod : List DeclEntry :=
            impMods.foldl (fun acc im =>
              if acc.any (fun prev => modNameEq prev.mod im) then acc
              else
                let allowed := impSpecs.isEmpty || allowsImportName impSpecs im nmChars
                if allowed then
                  match workspaceDecls.find? (fun p => modNameEq p.1 im) with
                  | some (_, es) =>
                      match es.find? (fun e => e.name == nm) with
                      | some hit => acc ++ [hit]
                      | none => acc
                  | none => acc
                else acc) []
          match matchesByMod with
          | [single] => some single
          | _ => none

/-- The declaration that the name `tok` under 0-based `pos` refers to, read from its line
    (`nameSegmentAt`).
    - `(e).f₁.f₂`: each segment is a projection, so no declaration named like it is looked up
      (issue #119).
    - Otherwise the whole name is looked up first. Failing that, the longest prefix that is the
      document's module, an import or an alias is a module, as the checker reads `M.x.f`
      (`findKnownModPrefix`): no answer on its segments, `M.x` on the segment after it, and a
      projection on each later segment. Without such a prefix, each segment after the first is a
      projection (issue #119).
    - A `?hole`, or a line that does not lex, is handled as before. -/
def resolveNameAt (src : String) (pos : LspPos) (localDecls : List DeclEntry)
    (workspaceDecls : List (ModName × List DeclEntry)) (impMods : List ModName)
    (impSpecs : List V2ImportSpec) (tok : String) : Option DeclEntry :=
  let byName (q? : Option String) (nm : String) : Option DeclEntry :=
    lookupDeclEntry localDecls workspaceDecls impMods q? nm impSpecs
  let proj (field : String) : Option DeclEntry :=
    resolveProjectionField src pos localDecls workspaceDecls field
  let byLine : Option DeclEntry :=
    let (qual?, nm) := splitQualToken tok
    match byName qual? nm with
    | some r => some r
    | none => resolveFieldProjection src pos localDecls workspaceDecls impMods impSpecs tok
  if tok.startsWith "?" then byLine else
  match nameSegmentAt src pos with
  | none => byLine
  | some (segs, idx, true) => proj (segs.getD idx "")
  | some (segs, idx, false) =>
      let n := segs.length
      let pre (k : Nat) : String := String.intercalate "." (segs.take k)
      match byName (if 2 ≤ n then some (pre (n - 1)) else none) (segs.getD (n - 1) "") with
      | some r => some r
      | none =>
          let l := ((List.range n).reverse.find? (fun k =>
            0 < k && isKnownModule localDecls impMods impSpecs (pre k))).getD 0
          if n < 2 || idx < l || idx == 0 then none
          else if idx == l then byName (some (pre l)) (segs.getD idx "")
          else proj (segs.getD idx "")

/-- A declaration's full range and selection range. The selection is its name token, or the
    whole declaration range when no token names it (`selLen = 0`, see `declSelTarget`, #206). -/
def declRanges (e : DeclEntry) : LspRange × LspRange :=
  let startP := spanToLspPos e.span
  let nameRange := spanToLspRange e.selSpan e.selLen
  let rawEndLine := max startP.line (if e.endLine > 0 then e.endLine - 1 else 0)
  let endLine := max rawEndLine nameRange.endPos.line
  let endChar := if endLine == nameRange.endPos.line then max e.endCol nameRange.endPos.character else e.endCol
  let fullRange : LspRange :=
    { startPos := startP
      endPos := { line := endLine, character := endChar } }
  (fullRange, if e.selLen == 0 then fullRange else nameRange)

def computeDocumentSymbols (decls : List DeclEntry) : JsonVal :=
  let syms := decls.map fun e =>
    let sk := match e.kind with | .defDecl => 12 | _ => 14
    let (fullRange, selRange) := declRanges e
    let lp := if e.levelParams.isEmpty then "" else ".{" ++ String.intercalate ", " e.levelParams ++ "}"
    let s : LspDocSymbol :=
      { name := s!"{e.name}{lp}"
        detail := s!"{declKindToString e.kind} : {e.typeText}"
        kind := sk
        range := fullRange
        selectionRange := selRange }
    s.toJson
  .arr syms

def computeDefinition (src : String) (localDecls : List DeclEntry)
    (workspaceDecls : List (ModName × List DeclEntry)) (impMods : List ModName)
    (pos : LspPos) (impSpecs : List V2ImportSpec := []) : JsonVal :=
  match tokenAtPosition src pos with
  | none => .null
  | some tok =>
      match resolveNameAt src pos localDecls workspaceDecls impMods impSpecs tok with
      | some e =>
          let loc : LspLocation := { uri := e.uri, range := (declRanges e).2 }
          loc.toJson
      | none => .null

/-- Find open goals matching cursor position (exact hole name, same line, or enclosing decl). -/
def goalsForPosition (localDecls : List DeclEntry) (goals : List DisplayGoal)
    (pos : LspPos) (tok? : Option String) : List DisplayGoal :=
  let curLine1 := pos.line + 1
  -- 1. Exact named hole under cursor (`?h`)
  let byHole :=
    match tok? with
    | some t =>
        if t.startsWith "?" then
          let hName := (t.drop 1).toString
          goals.filter (fun g => g.holeName.map nameToString == some hName)
        else []
    | none => []
  if !byHole.isEmpty then byHole
  else
    -- 2. Goal on exact cursor line
    let byLine := goals.filter (fun g => g.span.line == curLine1)
    if !byLine.isEmpty then byLine
    else
      -- 3. Goal inside the declaration enclosing cursor line
      match localDecls.find? (fun e => e.span.line ≤ curLine1 && curLine1 ≤ e.endLine) with
      | some enc => goals.filter (fun g => nameToString g.decl == enc.name)
      | none => []

def computeHover (src : String) (localDecls : List DeclEntry)
    (workspaceDecls : List (ModName × List DeclEntry)) (impMods : List ModName)
    (goals : List DisplayGoal) (pos : LspPos) (impSpecs : List V2ImportSpec := []) : JsonVal :=
  let tok? := tokenAtPosition src pos
  let posGoals := goalsForPosition localDecls goals pos tok?
  let mkHover (md : String) : JsonVal :=
    .obj [("contents", .obj [("kind", .str "markdown"), ("value", .str md)])]
  -- Prefer goal hover when cursor is explicitly on a `?hole` or directly on a goal line
  let onHole := match tok? with | some t => t.startsWith "?" | none => false
  if onHole && !posGoals.isEmpty then
    mkHover (String.intercalate "\n\n---\n\n" (posGoals.map renderGoalMarkdown))
  else
    match tok? with
    | some tok =>
        match resolveNameAt src pos localDecls workspaceDecls impMods impSpecs tok with
        | some e => mkHover (renderDeclHeader e)
        | none =>
            if !posGoals.isEmpty then
              mkHover (String.intercalate "\n\n---\n\n" (posGoals.map renderGoalMarkdown))
            else .null
    | none =>
        if !posGoals.isEmpty then
          mkHover (String.intercalate "\n\n---\n\n" (posGoals.map renderGoalMarkdown))
        else .null

private def tacticCompletions : List LspCompletionItem :=
  [
    { label := "intro", kind := 14, detail := "tactic: introduce term or dim binder (`intro x` / `intro <i>`)" },
    { label := "exact", kind := 14, detail := "tactic: close goal with exact term" },
    { label := "refine", kind := 14, detail := "tactic: refine goal with term containing `_` / `?h` holes" },
    { label := "apply", kind := 14, detail := "tactic: apply function/lemma via Miller unification" },
    { label := "rfl", kind := 14, detail := "tactic: reflexivity on `PathP` or Swan's `Id`" },
    { label := "sym", kind := 14, detail := "tactic: path/Id symmetry" },
    { label := "trans", kind := 14, detail := "tactic: path/Id transitivity (`trans mid`)" },
    { label := "ap", kind := 14, detail := "tactic: congruence (`ap f`)" },
    { label := "split", kind := 14, detail := "tactic: split `Sigma` goal into pair" },
    { label := "cases", kind := 14, detail := "tactic: case split on inductive / HIT (`Empty`, `Bool`, `Nat`, `Sum`, `List`, `S1`, `Susp`, `Trunc`)" },
    { label := "induction", kind := 14, detail := "tactic: dependent induction on inductive / HIT" },
    { label := "rewrite", kind := 14, detail := "tactic: HoTT-safe cubical transport rewrite (`rewrite p` / `rewrite <- p`)" }
  ]

private def keywordCompletions : List LspCompletionItem :=
  [
    { label := "def", kind := 14, detail := "transparent definition" },
    { label := "theorem", kind := 14, detail := "opaque proved theorem" },
    { label := "opaque", kind := 14, detail := "opaque definition" },
    { label := "axiom", kind := 14, detail := "tracked assumption" },
    { label := "match", kind := 14, detail := "pattern match / structural recursion" },
    { label := "let", kind := 14, detail := "local binding (`let x := e in body`)" },
    { label := "by", kind := 14, detail := "batch cubical tactic block (`by { ... }`)" },
    { label := "PathP", kind := 14, detail := "dependent cubical path type" },
    { label := "Id", kind := 14, detail := "Swan's Martin-Löf identity type (strict J)" },
    { label := "idRec", kind := 14, detail := "strict J eliminator for `Id`" },
    { label := "Glue", kind := 14, detail := "cubical Glue type (univalence)" },
    { label := "Susp", kind := 14, detail := "parameterized suspension HIT" },
    { label := "Trunc", kind := 14, detail := "propositional truncation HIT" },
    { label := "Quot", kind := 14, detail := "set quotient HIT (`Quot A (x y. R)`)" },
    { label := "quotIn", kind := 14, detail := "quotient point constructor (`quotIn a`)" },
    { label := "quotEq", kind := 14, detail := "quotient relation path (`quotEq a0 a1 rel r`)" },
    { label := "quotTrunc", kind := 14, detail := "quotient h-set truncation square (`quotTrunc x y p q r s`)" },
    { label := "quotRec", kind := 14, detail := "set quotient eliminator (`quotRec (x. C) (a. f) eq tr sc`)" },
    { label := "coeQuot", kind := 14, detail := "set quotient coercion (`coeQuot (i. A, (x y. R)) r r' b`)" },
    { label := "Pushout", kind := 14, detail := "homotopy pushout HIT (`Pushout A B C f g`)" },
    { label := "cPushout", kind := 14, detail := "universe code for homotopy pushout (`cPushout a b c f g`)" },
    { label := "inlP", kind := 14, detail := "pushout left inclusion (`inlP a`)" },
    { label := "inrP", kind := 14, detail := "pushout right inclusion (`inrP b`)" },
    { label := "glueP", kind := 14, detail := "pushout glue path (`glueP c r` or `glueP f g c r`)" },
    { label := "pushoutRec", kind := 14, detail := "homotopy pushout eliminator (`pushoutRec (x. M) (a. fl) (b. fr) (c i. fg) sc`)" },
    { label := "coePushout", kind := 14, detail := "homotopy pushout coercion (`coePushout (i. A, B, C, f, g) r r' b`)" },
    { label := "structure", kind := 14, detail := "named structure over nested Σ (`structure S ... where ... end`)" },
    { label := "extends", kind := 14, detail := "structure inheritance (`extends Parent ...`)" },
    { label := "where", kind := 14, detail := "structure field list delimiter" },
    { label := "section", kind := 14, detail := "scoped section block (`section [Name] ... end [Name]`)" },
    { label := "universe", kind := 14, detail := "section universe parameters (`universe u v`)" },
    { label := "variable", kind := 14, detail := "section shared parameters (`variable {A : U u} (x : A)`)" },
    { label := "include", kind := 14, detail := "explicitly include section variable(s) in statements (`include m`)" }
  ]

def computeCompletion (src : String) (localDecls : List DeclEntry)
    (workspaceDecls : List (ModName × List DeclEntry)) (impMods : List ModName)
    (pos : LspPos) (impSpecs : List V2ImportSpec := []) : JsonVal :=
  let declItems (es : List DeclEntry) : List LspCompletionItem :=
    es.map fun e =>
      { label := e.name
        kind := match e.kind with | .defDecl => 3 | _ => 21
        detail := s!"{modNameToString e.mod}.{e.name} : {e.typeText}" }
  let (_, impItems) := impMods.foldl (fun (seen, acc) im =>
    if seen.any (modNameEq · im) then (seen, acc)
    else
      match workspaceDecls.find? (fun p => modNameEq p.1 im) with
      | some (_, es) =>
          let visible :=
            if impSpecs.isEmpty then es
            else es.filter fun e => allowsImportName impSpecs im e.name.toList
          (im :: seen, acc ++ declItems visible)
      | none => (im :: seen, acc)) ([], [])
  let base :=
    if isLikelyInByBlock src pos then
      tacticCompletions ++ declItems localDecls ++ impItems
    else
      declItems localDecls ++ impItems ++ keywordCompletions
  .arr (base.map LspCompletionItem.toJson)

/-- Serialize `DisplayGoal` into a `JsonVal` object matching `feijoa check --goals --json`. -/
def displayGoalToJson (g : DisplayGoal) : JsonVal :=
  let mStr := modNameToString g.mod
  let dStr := s!"{mStr}.{nameToString g.decl}"
  let holeField := match g.holeName with | some h => JsonVal.str (nameToString h) | none => .null
  .obj [
    ("module", .str mStr),
    ("declaration", .str dStr),
    ("span", .obj [("line", .int g.span.line), ("col", .int g.span.col)]),
    ("hole", holeField),
    ("dims", .arr (g.dims.map fun d => .str (nameToString d))),
    ("faces", .arr (g.faces.map fun f => .str (ppSCof f))),
    ("locals", .arr (g.locals.map fun (x, ty) =>
      .obj [("name", .str (nameToString x)), ("type", .str (prettySExpr ty))])),
    ("target", .str (prettySExpr g.target))
  ]

def computeFeijoaGoals (src : String) (localDecls : List DeclEntry)
    (goals : List DisplayGoal) (pos? : Option LspPos) : JsonVal :=
  let selected :=
    match pos? with
    | some pos =>
        let matched := goalsForPosition localDecls goals pos (tokenAtPosition src pos)
        if matched.isEmpty then goals else matched
    | none => goals
  let status := if selected.isEmpty then "ok" else "goals"
  .obj [
    ("status", .str status),
    ("goals", .arr (selected.map displayGoalToJson))
  ]

end Feijoa.LSP
