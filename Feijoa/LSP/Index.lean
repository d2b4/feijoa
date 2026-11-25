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
  endLine : Nat
  typeText : String
  assumptions : List String
  deriving DecidableEq, Repr

/-! ## 1. Pretty-Printing & Index Construction -/

private def ppV2ParamBrief (p : V2Param) : String :=
  let nm := nameToString p.name
  match p.mode with
  | .explicit => s!"({nm} : ...)"
  | .implicit => s!"\{{nm} : ...}"

/-- Build `DeclEntry` list from a parsed `V2Module` enriched with verified `CheckCharReport`
    signatures and transitive assumptions when available. -/
def buildDeclIndex (uri : String) (v2Mod : V2Module) (checkedOpt : Option CheckCharReport)
    (totalLines : Nat) : List DeclEntry :=
  let spans := v2Mod.decls.map (·.span)
  let rec go (idx : Nat) : List V2Decl → List DeclEntry
    | [] => []
    | d :: rest =>
        let nextLine :=
          match spans[idx + 1]? with
          | some sp => if sp.line > d.span.line then sp.line - 1 else d.span.line
          | none => max d.span.line totalLines
        let nm := nameToString d.name
        let lps := d.levelParams.map nameToString
        let (tyStr, assumps) :=
          match checkedOpt with
          | some rep =>
              match rep.decls.find? (fun cd => modNameEq cd.mod v2Mod.name && nameEq cd.source.name d.name) with
              | some cd =>
                  (prettySExpr cd.source.ty, cd.assumptions.map (lookupDeclLabel rep.decls))
              | none =>
                  let pStr := String.intercalate " " (d.params.map ppV2ParamBrief)
                  (if pStr.isEmpty then "<unverified>" else s!"{pStr} -> ...", [])
          | none =>
              let pStr := String.intercalate " " (d.params.map ppV2ParamBrief)
              (if pStr.isEmpty then "<unverified>" else s!"{pStr} -> ...", [])
        let entry : DeclEntry :=
          { mod := v2Mod.name
            uri := uri
            name := nm
            kind := d.kind
            levelParams := lps
            span := d.span
            endLine := nextLine
            typeText := tyStr
            assumptions := assumps }
        entry :: go (idx + 1) rest
  go 0 v2Mod.decls

/-! ## 2. Cursor Token Extraction -/

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

private def isQualIdentChar (c : Char) : Bool :=
  isIdentChar c || c == '.' || c == '?'

/-- Split a source string into 0-indexed lines. -/
def splitLines (src : String) : Array String :=
  (src.splitOn "\n").toArray

/-- Extract the identifier (or qualified `Mod.name` / hole `?h`) under 0-based `pos`. -/
def tokenAtPosition (src : String) (pos : LspPos) : Option String :=
  let lines := splitLines src
  match lines[pos.line]? with
  | none => none
  | some line =>
      let cs := line.toList.toArray
      if cs.isEmpty then none
      else
        let idx0 := min pos.character (cs.size - 1)
        let idx :=
          if isQualIdentChar cs[idx0]! then idx0
          else if idx0 > 0 && isQualIdentChar cs[idx0 - 1]! then idx0 - 1
          else cs.size
        if idx >= cs.size then none
        else
          let rec scanLeft (k : Nat) : Nat :=
            match k with
            | 0 => 0
            | k' + 1 => if isQualIdentChar cs[k']! then scanLeft k' else k' + 1
          let rec scanRight (fuel k : Nat) : Nat :=
            match fuel with
            | 0 => k
            | fuel' + 1 =>
                if h : k < cs.size then
                  if isQualIdentChar cs[k] then scanRight fuel' (k + 1) else k
                else k
          let lo := scanLeft idx
          let hi := scanRight (cs.size - idx) idx
          let slice := (cs.extract lo hi).toList
          -- Strip trailing/leading dots (e.g. from `foo.{u}` level instantiation)
          let cleaned := ((slice.dropWhile (· == '.')).reverse.dropWhile (· == '.')).reverse
          if cleaned.isEmpty then none else some (String.ofList cleaned)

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

def lookupDeclEntry (localDecls : List DeclEntry) (workspaceDecls : List (ModName × List DeclEntry))
    (impMods : List ModName) (qual? : Option String) (nm : String) : Option DeclEntry :=
  match qual? with
  | some qm =>
      match parseModNameString qm with
      | some m =>
          match workspaceDecls.find? (fun p => modNameEq p.1 m) with
          | some (_, es) => es.find? (fun e => e.name == nm)
          | none =>
              localDecls.find? (fun e => modNameEq e.mod m && e.name == nm)
      | none => none
  | none =>
      match localDecls.find? (fun e => e.name == nm) with
      | some e => some e
      | none =>
          let impEntries := impMods.foldl (fun acc im =>
            match workspaceDecls.find? (fun p => modNameEq p.1 im) with
            | some (_, es) => acc ++ es
            | none => acc) []
          impEntries.find? (fun e => e.name == nm)

def computeDocumentSymbols (decls : List DeclEntry) : JsonVal :=
  let syms := decls.map fun e =>
    let sk := match e.kind with | .defDecl => 12 | _ => 14
    let startP := spanToLspPos e.span
    let fullRange : LspRange :=
      { startPos := startP
        endPos := { line := max startP.line (if e.endLine > 0 then e.endLine - 1 else 0), character := 0 } }
    let selRange := spanToLspRange e.span e.name.length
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
    (pos : LspPos) : JsonVal :=
  match tokenAtPosition src pos with
  | none => .null
  | some tok =>
      let (qual?, nm) := splitQualToken tok
      match lookupDeclEntry localDecls workspaceDecls impMods qual? nm with
      | some e =>
          let loc : LspLocation := { uri := e.uri, range := spanToLspRange e.span e.name.length }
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
    (goals : List DisplayGoal) (pos : LspPos) : JsonVal :=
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
        let (qual?, nm) := splitQualToken tok
        match lookupDeclEntry localDecls workspaceDecls impMods qual? nm with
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
    { label := "Trunc", kind := 14, detail := "propositional truncation HIT" }
  ]

def computeCompletion (src : String) (localDecls : List DeclEntry)
    (workspaceDecls : List (ModName × List DeclEntry)) (impMods : List ModName)
    (pos : LspPos) : JsonVal :=
  let declItems (es : List DeclEntry) : List LspCompletionItem :=
    es.map fun e =>
      { label := e.name
        kind := match e.kind with | .defDecl => 3 | _ => 21
        detail := s!"{modNameToString e.mod}.{e.name} : {e.typeText}" }
  let impItems := impMods.foldl (fun acc im =>
    match workspaceDecls.find? (fun p => modNameEq p.1 im) with
    | some (_, es) => acc ++ declItems es
    | none => acc) []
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
