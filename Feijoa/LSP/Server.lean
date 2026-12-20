import Feijoa.LSP.Index.Defs

/-!
# Pure Stateful LSP 3.17 Server Engine (`Feijoa.LSP.Server`)

Pure, total (zero `IO`, zero `partial`) LSP 3.17 server state machine for `feijoa lsp`
(Phase 7b `M7.4`, `docs/design/v3-tooling.md` §4.3–4.4, ADR-16):
- Immutable per-URI document snapshots (`DocSnapshot`).
- Last-known-good downstream preservation (`lastGood`): broken edits in an imported
  module preserve its previous verified source/symbols for downstream modules.
- In-memory **module-prefix cache** (`modPrefixCache`) reusing verified `(CheckState,
  V2MetaEnv, List GlobalInfo)` across unchanged dependencies (backed by
  `checkSModules_resume_sound`).
- In-memory **declaration-prefix cache** (`declPrefixCache`) reusing verified per-declaration
  checkpoints across unchanged leading `V2Decl`s within the active document (backed by
  `checkDeclPrefix_resume_sound`), including incremental goal inspection on open `?h` holes
  and unfinished `by { ... }` tactic blocks.
- Full LSP 3.17 lifecycle enforcement (`-32700`, `-32600`, `-32601`, `-32602`, `-32002`,
  `shutdown`/`exit` exit codes `0`/`1`).
-/

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

/-! ## 1. Workspace Disk Map & Server State Structures -/

/-- Read-only workspace disk snapshot mapping canonical `ModulePath` to `(uri, sourceText)`. -/
abbrev WorkspaceDiskMap := ModulePath → Option (String × String)

/-- Empty disk map (used in pure unit tests without filesystem files). -/
def emptyDiskMap : WorkspaceDiskMap := fun _ => none

/-- Open editor buffer tracked by URI. -/
structure OpenDoc where
  uri : String
  version? : Option Nat
  text : String
  modName? : Option ModName
  deriving Repr

/-- Latest analysis snapshot for one open document URI. -/
structure DocSnapshot where
  uri : String
  version? : Option Nat
  text : String
  modName? : Option ModName
  impMods : List ModName
  /-- The import specs hover, definition and completion filter names with. No default: every path
      that builds a snapshot must say which specs belong to its text (issue #105). -/
  impSpecs : List V2ImportSpec
  decls : List DeclEntry
  /-- Per-document resolved dependency declarations used when `ServerState.useDiskResolution = true`
      so open files outside the document's roots never leak (#158). -/
  depDecls : List (ModName × List DeclEntry) := []
  goals : List DisplayGoal
  diagnostics : List LspDiagnostic
  checkedOk : Bool
  deriving Repr

/-- Last-known-good verified snapshot for a module (preserved across broken edits). -/
structure GoodModSnapshot where
  mod : ModName
  uri : String
  text : String
  decls : List DeclEntry
  deriving Repr

/-- Verified dependency-prefix cache entry (backed by `checkSModules_resume_sound`). -/
structure ModPrefixEntry where
  depSources : List (ModName × String)
  v2Deps : List V2Module
  fuel : Nat
  v1Deps : List SModule
  metaEnv : V2MetaEnv
  globals : List GlobalInfo
  checkState : CheckState
  depDecls : List (ModName × List DeclEntry)

/-- One verified declaration checkpoint inside a module (backed by `checkDeclPrefix_resume_sound`). -/
structure DeclCheckpoint where
  v2Decl : V2Decl
  sDecl : SDecl
  globalsAfter : List GlobalInfo
  metaEnvAfter : V2MetaEnv
  checkStateAfter : CheckState

/-- Verified declaration-prefix cache entry for one module under fixed dependencies. -/
structure DeclPrefixEntry where
  mod : ModName
  depSources : List (ModName × String)
  impMods : List ModName
  impSpecs : List V2ImportSpec := []
  fuel : Nat
  checkpoints : List DeclCheckpoint

/-- Incremental cache reuse statistics from the most recent document analysis. -/
structure AnalysisStats where
  reusedDepMods : Nat := 0
  reusedDecls : Nat := 0
  checkedDecls : Nat := 0
  totalDecls : Nat := 0
  deriving DecidableEq, Repr

def AnalysisStats.toJson (s : AnalysisStats) : JsonVal :=
  .obj [
    ("reusedDepMods", .int s.reusedDepMods),
    ("reusedDecls", .int s.reusedDecls),
    ("checkedDecls", .int s.checkedDecls),
    ("totalDecls", .int s.totalDecls)
  ]

/-- Complete pure LSP server state. -/
structure ServerState where
  initialized : Bool := false
  shuttingDown : Bool := false
  exited : Bool := false
  exitCode : UInt32 := 0
  fuel : Nat := 1024
  openDocs : List OpenDoc := []
  docSnapshots : List DocSnapshot := []
  lastGood : List GoodModSnapshot := []
  modPrefixCache : List ModPrefixEntry := []
  declPrefixCache : List DeclPrefixEntry := []
  lastStats : AnalysisStats := {}
  /-- When `true` (set by `runLspServer`), imports are resolved per-document via the unified
      `Feijoa.CLI.resolveImport` IO adapter into `disk` before calling `handleMessage`, so open
      documents in other directories never leak across documents and every batch rule
      (`AMBIGUOUS_MODULE`, `MODULE_NAME_MISMATCH`, unreadable/headerless candidate) applies
      identically. When `false` (default for pure in-memory unit tests), `openDocs`/`lastGood`
      serve imports directly. -/
  useDiskResolution : Bool := false

def initServerState (fuel : Nat := 1024) : ServerState :=
  { fuel := fuel }

/-! ## 2. Pure Map & Incremental Prefix Helpers -/

def upsertOpenDoc (docs : List OpenDoc) (d : OpenDoc) : List OpenDoc :=
  d :: docs.filter (fun x => x.uri != d.uri)

def upsertSnapshot (snaps : List DocSnapshot) (s : DocSnapshot) : List DocSnapshot :=
  s :: snaps.filter (fun x => x.uri != s.uri)

def upsertLastGood (goods : List GoodModSnapshot) (g : GoodModSnapshot) : List GoodModSnapshot :=
  g :: goods.filter (fun x => x.uri != g.uri)

def upsertModPrefix (cache : List ModPrefixEntry) (e : ModPrefixEntry) : List ModPrefixEntry :=
  let filtered := cache.filter (fun x => !(x.depSources == e.depSources && x.fuel == e.fuel))
  (e :: filtered).take 8

def upsertDeclPrefix (cache : List DeclPrefixEntry) (e : DeclPrefixEntry) : List DeclPrefixEntry :=
  let filtered := cache.filter (fun x => !modNameEq x.mod e.mod)
  (e :: filtered).take 16

def findSnapshot (st : ServerState) (uri : String) : Option DocSnapshot :=
  st.docSnapshots.find? (fun s => s.uri == uri)

def findOpenDoc (st : ServerState) (uri : String) : Option OpenDoc :=
  st.openDocs.find? (fun d => d.uri == uri)

def findLastGood (st : ServerState) (m : ModName) : Option GoodModSnapshot :=
  st.lastGood.find? (fun g => modNameEq g.mod m)

def lookupUriForMod (disk : WorkspaceDiskMap) (st : ServerState) (m : ModName) : String :=
  if st.useDiskResolution then
    match disk (modNameToPath m) with
    | some (u, _) => u
    | none => ""
  else
    match st.openDocs.find? (fun d => d.modName?.any (modNameEq · m)) with
    | some od => od.uri
    | none =>
        match disk (modNameToPath m) with
        | some (u, _) => u
        | none =>
            match findLastGood st m with
            | some g => g.uri
            | none => ""

/-- Build the effective `ModulePath → Option String` map for checking `curMod`:
    - `curMod` always uses its exact live buffer `curText`.
    - When `st.useDiskResolution = true` (`runLspServer`), every imported module comes strictly
      from the per-document resolved `disk` map produced by `Feijoa.CLI.resolveImport` (with
      realPath-keyed live buffer / `lastGood` overlay).
    - When `st.useDiskResolution = false` (pure in-memory unit tests), imported modules consult
      `openDocs`, `lastGood`, and `disk`. -/
def buildEffectiveFiles (disk : WorkspaceDiskMap) (st : ServerState)
    (curModPath : ModulePath) (curText : String) : ModulePath → Option String :=
  fun mp =>
    if mp == curModPath then
      some curText
    else if st.useDiskResolution then
      (disk mp).map Prod.snd
    else
      match st.openDocs.find? (fun d => d.modName?.map modNameToPath == some mp) with
      | some od =>
          let snapBroken :=
            match findSnapshot st od.uri with
            | some snap => !snap.checkedOk
            | none => false
          if snapBroken then
            match st.lastGood.find? (fun g => modNameToPath g.mod == mp) with
            | some g => some g.text
            | none => some od.text
          else
            some od.text
      | none =>
          match disk mp with
          | some (_, txt) => some txt
          | none =>
              (st.lastGood.find? (fun g => modNameToPath g.mod == mp)).map (·.text)

/-- Effective `ModulePath → Option String` map used by `analyzeDocument` after recording
    `(uri, version?, text, some rootModName)` in `st.openDocs`. -/
def effectiveFilesFor (disk : WorkspaceDiskMap) (st : ServerState) (uri : String)
    (version? : Option Nat) (text : String) (rootModName : ModName) : ModulePath → Option String :=
  let stOpen :=
    { st with openDocs := upsertOpenDoc st.openDocs { uri, version?, text, modName? := some rootModName } }
  buildEffectiveFiles disk stOpen (modNameToPath rootModName) text

/-- Elaborate a topological list of dependency modules while retaining final `List GlobalInfo`. -/
def elabDepModulesWithGlobals (fuel : Nat) :
    List GlobalInfo → List V2Module → Except V2ElabErr (List SModule × List GlobalInfo)
  | globals, [] => .ok ([], globals)
  | globals, m :: ms => do
      let (sm, globals1) ← elabV2Module fuel globals m
      let (rest, globalsEnd) ← elabDepModulesWithGlobals fuel globals1 ms
      .ok (sm :: rest, globalsEnd)

/-- Check dependency modules (`deps`) end-to-end and return verified `(v1Deps, metaEnv, globals, checkState)`. -/
def checkDepsPrefix (fuel : Nat) (deps : List V2Module) :
    Except V2FrontErr (List SModule × V2MetaEnv × List GlobalInfo × CheckState) := do
  let (v1Deps, globalsDeps) ← (elabDepModulesWithGlobals fuel [] deps).mapError V2FrontErr.elabErr
  let metaEnvDeps ← (checkV2ModsMatches (fuel + 512) [] deps v1Deps).mapError (fun e => V2FrontErr.certErr (.valErr e))
  let stDeps ← (checkModList fuel initCheckState v1Deps).mapError (fun e => V2FrontErr.certErr (.v1Err e))
  .ok (v1Deps, metaEnvDeps, globalsDeps, stDeps)

/-- Longest leading prefix of cached `DeclCheckpoint`s matching `decls` by span-insensitive AST. -/
def matchDeclPrefix : List DeclCheckpoint → List V2Decl → List DeclCheckpoint
  | ck :: cks, d :: ds =>
      if V2Decl.beqNoSpan ck.v2Decl d then ck :: matchDeclPrefix cks ds
      else []
  | _, _ => []

inductive IncrDeclOutcome where
  | allOk (newCks : List DeclCheckpoint) (globalsEnd : List GlobalInfo)
      (metaEnvEnd : V2MetaEnv) (stEnd : CheckState)
  | failed (okPrefixCks : List DeclCheckpoint) (globalsAtFail : List GlobalInfo)
      (stAtFail : CheckState) (failedAndRest : List V2Decl) (err : V2FrontErr)

/-- Incrementally elaborate, skeleton-validate, and kernel-check `tailDecls` one declaration
    at a time, preserving every verified checkpoint preceding the first error or hole. -/
def checkDeclsIncremental (fuel : Nat) (curMod : ModName) (impSpecs : List V2ImportSpec) :
    List GlobalInfo → V2MetaEnv → CheckState → List V2Decl → List DeclCheckpoint → IncrDeclOutcome
  | globals, metaEnv, st, [], revCks =>
      .allOk revCks.reverse globals metaEnv st
  | globals, metaEnv, st, d :: rest, revCks =>
      let impMods := impSpecs.map (·.mod)
      match elabV2Decl fuel curMod impSpecs globals d with
      | .error e =>
          .failed revCks.reverse globals st (d :: rest) (.elabErr e)
      | .ok (sd, gi) =>
          match checkV2DeclMatches (fuel + 512) metaEnv curMod impSpecs d sd with
          | .error ve =>
              .failed revCks.reverse globals st (d :: rest) (.certErr (.valErr ve))
          | .ok () =>
              let metaEnv1 : V2MetaEnv :=
                { mod := curMod, name := d.name, modes := declModes d, levelArity := d.levelParams.length,
                  structMeta? := d.structMeta?.map (resolveStructMetaParentsSpecs metaEnv curMod impSpecs), isInstance := d.isInstance } :: metaEnv
              match checkOneDecl fuel curMod impMods st sd with
              | .error fe =>
                  .failed revCks.reverse globals st (d :: rest) (.certErr (.v1Err fe))
              | .ok st1 =>
                  let globals1 := gi :: globals
                  let ck : DeclCheckpoint :=
                    { v2Decl := d
                      sDecl := sd
                      globalsAfter := globals1
                      metaEnvAfter := metaEnv1
                      checkStateAfter := st1 }
                  checkDeclsIncremental fuel curMod impSpecs globals1 metaEnv1 st1 rest (ck :: revCks)

private def isHoleOrOpenGoalErr : V2FrontErr → Bool
  | .elabErr (.unsolvedHole _ _ _ _) => true
  -- A named hole that later tactics close (issue #155): later declarations' goals still show.
  | .certErr (.valErr (.namedHole _ _ _)) => true
  | .elabErr (.unsolvedMeta _ _ _ _) => true
  | .elabErr (.tacticFailed _ _ _ tac _) => nameToString tac == "by"
  | _ => false

private def lspDiagOfGoal (g : DisplayGoal) : LspDiagnostic :=
  let label := match g.holeName with | some h => s!"?{nameToString h}" | none => "?_"
  let targetStr := prettySExpr g.target
  { range := spanToLspRange g.span 2
    severity := .information
    code := "UNSOLVED_HOLE"
    source := "feijoa/goals"
    message := s!"open goal {label} : {targetStr}" }

/-- An error raised while loading or checking another module is shown on the line of the open
    document that imports that module, or on line 1 when it is imported indirectly, and its message
    names the module and (when spanned) the position there (issues #103, #132). -/
private def placeForeignDiag (m : V2Module) (d : Diagnostic) : Diagnostic :=
  match d.moduleName, d.span with
  | some mod, some sp =>
      if mod == modNameToString m.name then d
      else
        let impSpan := (m.imports.find? (fun p => modNameToString p.2 == mod)).map (·.1)
        { d with span := some (impSpan.getD ⟨1, 1⟩),
                 message := s!"in module {mod} at {sp.line}:{sp.col}: {d.message}" }
  | some mod, none =>
      if mod == modNameToString m.name then d
      else
        let impSpan := (m.imports.find? (fun p => modNameToString p.2 == mod)).map (·.1)
        { d with span := some (impSpan.getD ⟨1, 1⟩) }
  | _, _ => d

/-- The import specs of `text` when its `module` line and imports parse, even if the rest of the
    file fails to lex or parse (issues #105, #130). They equal the parsed module's
    `effectiveImportSpecs` whenever the whole file parses. `none` when the header does not parse. -/
def headerImportSpecs? (text : String) : Option (List V2ImportSpec) :=
  let (ts, complete) := lexV2ValidPrefix text.toList
  let fuel := ts.length * 4 + 64
  match expectV1Tok .kwModule ts with
  | .error _ => none
  | .ok r1 =>
      match parseV2ModName fuel r1 with
      | .error _ => none
      | .ok (_, r2) =>
          match parseV2ImportSpecs fuel r2 with
          | .ok (specs, rem) =>
              if !complete && rem.getLast?.map (·.kind) == some (.v1 .dot) then none
              else some specs
          | .error _ => none

private def rebindDeclUris (dUri : String) (es : List DeclEntry) : List DeclEntry :=
  es.map fun e => { e with uri := dUri }

private def rebindDepDeclUris (disk : WorkspaceDiskMap) (st : ServerState)
    (depDecls : List (ModName × List DeclEntry)) : List (ModName × List DeclEntry) :=
  depDecls.map fun (m, es) =>
    let dUri := lookupUriForMod disk st m
    (m, rebindDeclUris dUri es)

/-- Resolve fallback `depDecls` for `impMods` on error paths when `st.useDiskResolution = true`,
    restricting lookups strictly to `disk` (or `prevSnap?`'s already-isolated `depDecls`) so open
    documents outside the active document's roots never leak (#158). -/
private def buildFallbackDepDecls (disk : WorkspaceDiskMap) (st : ServerState)
    (prevSnap? : Option DocSnapshot) (impMods : List ModName) : List (ModName × List DeclEntry) :=
  if !st.useDiskResolution then []
  else
    impMods.foldl (fun acc m =>
      if acc.any (fun p => modNameEq p.1 m) then acc
      else
        match disk (modNameToPath m) with
        | some (dUri, dSrc) =>
            let fromSnap? : Option (List DeclEntry) :=
              match st.docSnapshots.find? (fun s => s.uri == dUri && s.checkedOk && s.text == dSrc) with
              | some s => some s.decls
              | none =>
                  match st.lastGood.find? (fun g => g.uri == dUri && g.text == dSrc) with
                  | some g => some g.decls
                  | none =>
                      st.modPrefixCache.findSome? fun me =>
                        if me.depSources.any (fun ps => modNameEq ps.1 m && ps.2 == dSrc) then
                          (me.depDecls.find? (fun pd => modNameEq pd.1 m)).map Prod.snd
                        else none
            let decls : List DeclEntry :=
              match fromSnap? with
              | some es => rebindDeclUris dUri es
              | none =>
                  match parseV2Chars dSrc.toList with
                  | .ok dm => buildDeclIndex dUri dSrc dm none
                  | .error _ => []
            acc ++ [(m, decls)]
        | none =>
            match prevSnap?.bind (fun ps => ps.depDecls.find? (fun p => modNameEq p.1 m)) with
            | some entry => acc ++ [entry]
            | none => acc) []

/-- Collect all known workspace `(ModName, List DeclEntry)` tables for cross-module lookup
    in pure in-memory unit tests (`useDiskResolution = false`). -/
private def collectWorkspaceDecls (st : ServerState) : List (ModName × List DeclEntry) :=
  let fromSnaps : List (ModName × List DeclEntry) :=
    st.docSnapshots.filterMap fun snap =>
      snap.modName?.map fun m =>
        if snap.checkedOk then (m, snap.decls)
        else
          match findLastGood st m with
          | some g => (m, g.decls)
          | none => (m, snap.decls)
  let fromGood : List (ModName × List DeclEntry) :=
    st.lastGood.map fun g => (g.mod, g.decls)
  let fromModCache : List (ModName × List DeclEntry) :=
    st.modPrefixCache.foldl (fun acc e => acc ++ e.depDecls) []
  fromSnaps ++ fromGood ++ fromModCache

/-! ## 3. Core Incremental Document Analysis -/

/-- Look up or compute the verified dependency-module prefix state for `deps` (`depSources`). -/
def resolveDepsPrefix (disk : WorkspaceDiskMap) (effFiles : ModulePath → Option String)
    (stOpen : ServerState) (depSources : List (ModName × String)) (deps : List V2Module) :
    Except V2FrontErr (ModPrefixEntry × ServerState × Nat) :=
  match stOpen.modPrefixCache.find? (fun e => e.depSources == depSources && e.fuel == stOpen.fuel) with
  | some hit =>
      .ok (hit, stOpen, deps.length)
  | none => do
      let (v1Deps, metaEnvDeps, globalsDeps, stDeps) ← checkDepsPrefix stOpen.fuel deps
      let depReport := reportOfCheckState v1Deps stDeps
      let depDecls := deps.map fun dm =>
        let dUri := lookupUriForMod disk stOpen dm.name
        let dSrc := (effFiles (modNameToPath dm.name)).getD ""
        (dm.name, buildDeclIndex dUri dSrc dm (some depReport))
      let entry : ModPrefixEntry :=
        { depSources := depSources, v2Deps := deps, fuel := stOpen.fuel, v1Deps := v1Deps,
          metaEnv := metaEnvDeps, globals := globalsDeps,
          checkState := stDeps, depDecls := depDecls }
      let stCached := { stOpen with modPrefixCache := upsertModPrefix stOpen.modPrefixCache entry }
      .ok (entry, stCached, 0)

/-- Look up the longest matching declaration prefix in `stAfterDeps.declPrefixCache` for `rootMod`. -/
def lookupDeclPrefix (stAfterDeps : ServerState) (depEntry : ModPrefixEntry)
    (depSources : List (ModName × String)) (rootMod : V2Module) :
    List DeclCheckpoint × List GlobalInfo × V2MetaEnv × CheckState :=
  let rootImps := rootMod.imports.map Prod.snd
  let rootImpSpecs := rootMod.effectiveImportSpecs
  let prevCks : List DeclCheckpoint :=
    match stAfterDeps.declPrefixCache.find? (fun e =>
        modNameEq e.mod rootMod.name &&
        e.depSources == depSources &&
        e.fuel == stAfterDeps.fuel &&
        decide (e.impMods = rootImps) &&
        V2ImportSpecs.beqNoSpan e.impSpecs rootImpSpecs) with
    | some hit => matchDeclPrefix hit.checkpoints rootMod.decls
    | none => []
  let (globalsStart, metaEnvStart, checkStateStart) :=
    match prevCks.getLast? with
    | some ck => (ck.globalsAfter, ck.metaEnvAfter, ck.checkStateAfter)
    | none => (depEntry.globals, depEntry.metaEnv, depEntry.checkState)
  (prevCks, globalsStart, metaEnvStart, checkStateStart)

/-- Analyze one open document incrementally, updating `docSnapshots`, `lastGood`,
    `modPrefixCache`, `declPrefixCache`, and `lastStats`, and returning the
    `textDocument/publishDiagnostics` notification(s). -/
def analyzeDocument (disk : WorkspaceDiskMap) (st : ServerState) (uri : String)
    (version? : Option Nat) (text : String) : ServerState × List JsonVal :=
  let prevSnap? := findSnapshot st uri
  let prevModName? := prevSnap?.bind (·.modName?)
  match parseV2Chars text.toList with
  | .error ferr =>
      let diag := lspDiagOfCli (diagnosticOfFrontErr (ferr.withEofSpan (eofSpan text.toList)))
      -- The previous index, without references: they were the older text's (issue #95).
      let fallbackDecls := ((prevSnap?.map (·.decls)).getD []).map (fun e => { e with refs := [] })
      -- Read both `impMods` and `impSpecs` from the new text's header when it parses, so hover,
      -- definition, and completion honor edited imports, filters, and aliases across both parse
      -- and lex errors (issues #105, #130, #143).
      let (fallbackImps, fallbackSpecs) :=
        match headerImportSpecs? text with
        | some specs => (specs.map (·.mod), specs)
        | none => ((prevSnap?.map (·.impMods)).getD [], [])
      let fallbackDepDecls := buildFallbackDepDecls disk st prevSnap? fallbackImps
      let snap : DocSnapshot :=
        { uri := uri, version? := version?, text := text,
          modName? := prevModName?, impMods := fallbackImps, impSpecs := fallbackSpecs,
          decls := fallbackDecls, depDecls := fallbackDepDecls,
          goals := [], diagnostics := [diag], checkedOk := false }
      let st1 :=
        { st with
          openDocs := upsertOpenDoc st.openDocs { uri, version?, text, modName? := prevModName? }
          docSnapshots := upsertSnapshot st.docSnapshots snap
          lastStats := { reusedDepMods := 0, reusedDecls := 0, checkedDecls := 0, totalDecls := fallbackDecls.length } }
      (st1, [publishDiagnosticsNotif uri version? [diag]])
  | .ok parsedMod =>
      let impMods := parsedMod.imports.map Prod.snd
      let stOpen :=
        { st with
          openDocs := upsertOpenDoc st.openDocs { uri, version?, text, modName? := some parsedMod.name } }
      let effFiles := effectiveFilesFor disk st uri version? text parsedMod.name
      match loadV2ModuleGraph (stOpen.fuel + 64) (filesToCharMap effFiles) parsedMod.name with
      | .error ferr =>
          let diag := lspDiagOfCli (placeForeignDiag parsedMod (diagnosticOfFrontErr ferr))
          let parsedDecls := buildDeclIndex uri text parsedMod none
          let fallbackDepDecls := buildFallbackDepDecls disk stOpen prevSnap? impMods
          let snap : DocSnapshot :=
            { uri := uri, version? := version?, text := text,
              modName? := some parsedMod.name, impMods := impMods,
              impSpecs := parsedMod.effectiveImportSpecs,
              decls := parsedDecls, depDecls := fallbackDepDecls,
              goals := [], diagnostics := [diag], checkedOk := false }
          let st1 :=
            { stOpen with
              docSnapshots := upsertSnapshot stOpen.docSnapshots snap
              lastStats := { reusedDepMods := 0, reusedDecls := 0, checkedDecls := 0, totalDecls := parsedMod.decls.length } }
          (st1, [publishDiagnosticsNotif uri version? [diag]])
      | .ok v2Mods =>
          let (deps, rootMod) :=
            match v2Mods.reverse with
            | r :: revDeps => (revDeps.reverse, r)
            | [] => ([], parsedMod)
          let depSources : List (ModName × String) :=
            deps.map fun dm => (dm.name, (effFiles (modNameToPath dm.name)).getD "")
          -- Step A: Module-prefix cache lookup for unchanged dependencies
          match resolveDepsPrefix disk effFiles stOpen depSources deps with
          | .error ferr =>
              let diag := lspDiagOfCli (placeForeignDiag rootMod (diagnosticOfV2FrontErr ferr))
              let parsedDecls := buildDeclIndex uri text rootMod none
              let fallbackDepDecls := buildFallbackDepDecls disk stOpen prevSnap? impMods
              let snap : DocSnapshot :=
                { uri := uri, version? := version?, text := text,
                  modName? := some rootMod.name, impMods := impMods,
                  impSpecs := rootMod.effectiveImportSpecs,
                  decls := parsedDecls, depDecls := fallbackDepDecls,
                  goals := [], diagnostics := [diag], checkedOk := false }
              let st1 :=
                { stOpen with
                  docSnapshots := upsertSnapshot stOpen.docSnapshots snap
                  lastStats := { reusedDepMods := 0, reusedDecls := 0, checkedDecls := 0, totalDecls := rootMod.decls.length } }
              (st1, [publishDiagnosticsNotif uri version? [diag]])
          | .ok (depEntry, stAfterDeps, reusedDepMods) =>
              -- Step B: Validate import spec names & look up declaration-prefix cache within `rootMod`
              let rootImps := rootMod.imports.map Prod.snd
              let rootImpSpecs := rootMod.effectiveImportSpecs
              let docDepDecls := rebindDepDeclUris disk stOpen depEntry.depDecls
              match checkImportSpecNames rootMod.name depEntry.globals rootImpSpecs with
              | .error iErr =>
                  let diag := lspDiagOfCli (diagnosticOfV2FrontErr (.elabErr iErr))
                  let snap : DocSnapshot :=
                    { uri := uri, version? := version?, text := text,
                      modName? := some rootMod.name, impMods := rootImps, impSpecs := rootImpSpecs,
                      decls := buildDeclIndex uri text rootMod none, depDecls := docDepDecls,
                      goals := [], diagnostics := [diag], checkedOk := false }
                  let stDone :=
                    { stAfterDeps with
                      docSnapshots := upsertSnapshot stAfterDeps.docSnapshots snap
                      lastStats := { reusedDepMods := reusedDepMods, reusedDecls := 0, checkedDecls := 0, totalDecls := rootMod.decls.length } }
                  (stDone, [publishDiagnosticsNotif uri version? [diag]])
              | .ok () =>
              let (prevCks, globalsStart, metaEnvStart, checkStateStart) :=
                lookupDeclPrefix stAfterDeps depEntry depSources rootMod
              let reusedDecls := prevCks.length
              let tailV2Decls := rootMod.decls.drop reusedDecls
              -- Step C: Incrementally elaborate, validate, and kernel-check `tailV2Decls`
              match checkDeclsIncremental stAfterDeps.fuel rootMod.name rootImpSpecs
                  globalsStart metaEnvStart checkStateStart tailV2Decls [] with
              | .allOk newCks _ _ stEnd =>
                  let allCks := prevCks ++ newCks
                  let curSMod : SModule :=
                    { name := rootMod.name, imports := rootMod.imports, decls := allCks.map (·.sDecl) }
                  let fullRep := reportOfCheckState (depEntry.v1Deps ++ [curSMod]) stEnd
                  let declEntries := buildDeclIndex uri text rootMod (some fullRep) (withRefs := true)
                  let declCacheEntry : DeclPrefixEntry :=
                    { mod := rootMod.name, depSources := depSources, impMods := rootImps,
                      impSpecs := rootImpSpecs, fuel := stAfterDeps.fuel, checkpoints := allCks }
                  let goodEntry : GoodModSnapshot :=
                    { mod := rootMod.name, uri := uri, text := text, decls := declEntries }
                  let snap : DocSnapshot :=
                    { uri := uri, version? := version?, text := text,
                      modName? := some rootMod.name, impMods := rootImps, impSpecs := rootImpSpecs,
                      decls := declEntries, depDecls := docDepDecls,
                      goals := [], diagnostics := [], checkedOk := true }
                  let stats : AnalysisStats :=
                    { reusedDepMods := reusedDepMods
                      reusedDecls := reusedDecls
                      checkedDecls := tailV2Decls.length
                      totalDecls := rootMod.decls.length }
                  let stDone :=
                    { stAfterDeps with
                      docSnapshots := upsertSnapshot stAfterDeps.docSnapshots snap
                      lastGood := upsertLastGood stAfterDeps.lastGood goodEntry
                      declPrefixCache := upsertDeclPrefix stAfterDeps.declPrefixCache declCacheEntry
                      lastStats := stats }
                  (stDone, [publishDiagnosticsNotif uri version? []])
              | .failed okPrefixCks globalsAtFail stAtFail failedAndRest ferr =>
                  let validCks := prevCks ++ okPrefixCks
                  let declCacheEntry : DeclPrefixEntry :=
                    { mod := rootMod.name, depSources := depSources, impMods := rootImps,
                      impSpecs := rootImpSpecs, fuel := stAfterDeps.fuel, checkpoints := validCks }
                  let partialSMod : SModule :=
                    { name := rootMod.name, imports := rootMod.imports, decls := validCks.map (·.sDecl) }
                  let partialRep := reportOfCheckState (depEntry.v1Deps ++ [partialSMod]) stAtFail
                  let declEntries := buildDeclIndex uri text rootMod (some partialRep) (withRefs := true)
                  let stats : AnalysisStats :=
                    { reusedDepMods := reusedDepMods
                      reusedDecls := reusedDecls
                      checkedDecls := okPrefixCks.length + 1
                      totalDecls := rootMod.decls.length }
                  -- Collect live cubical goals when failing on `?h` holes or unfinished `by { ... }`
                  let (goals, diags) :=
                    if isHoleOrOpenGoalErr ferr then
                      match inspectV2DeclsGoals stAfterDeps.fuel rootMod.name rootImpSpecs globalsAtFail failedAndRest with
                      | .ok (gs, _) =>
                          if gs.isEmpty then ([], [lspDiagOfCli (diagnosticOfV2FrontErr ferr)])
                          else (gs, gs.map lspDiagOfGoal)
                      | .error _ => ([], [lspDiagOfCli (diagnosticOfV2FrontErr ferr)])
                    else
                      ([], [lspDiagOfCli (diagnosticOfV2FrontErr ferr)])
                  let snap : DocSnapshot :=
                    { uri := uri, version? := version?, text := text,
                      modName? := some rootMod.name, impMods := rootImps, impSpecs := rootImpSpecs,
                      decls := declEntries, depDecls := docDepDecls,
                      goals := goals, diagnostics := diags, checkedOk := false }
                  let stDone :=
                    { stAfterDeps with
                      docSnapshots := upsertSnapshot stAfterDeps.docSnapshots snap
                      declPrefixCache := upsertDeclPrefix stAfterDeps.declPrefixCache declCacheEntry
                      lastStats := stats }
                  (stDone, [publishDiagnosticsNotif uri version? diags])

/-- Record a pre-check diagnostic (such as `AMBIGUOUS_MODULE`, `IO_ERROR`, or
    `IMPORT_LIMIT_EXCEEDED` returned by the unified import resolver) for `uri` and publish it. -/
def recordPreCheckDiagnostic (st : ServerState) (uri : String) (version? : Option Nat)
    (text : String) (diag : Diagnostic) (disk : WorkspaceDiskMap := emptyDiskMap) :
    ServerState × List JsonVal :=
  let prevSnap? := findSnapshot st uri
  let (modName?, impMods, impSpecs, decls, placedDiag) :=
    match parseV2Chars text.toList with
    | .ok m =>
        (some m.name, m.imports.map Prod.snd, m.effectiveImportSpecs,
          buildDeclIndex uri text m none, placeForeignDiag m diag)
    | .error _ =>
        let (imps, specs) : List ModName × List V2ImportSpec :=
          match headerImportSpecs? text with
          | some ss => (ss.map (·.mod), ss)
          | none => (prevSnap?.map (·.impMods) |>.getD [], [])
        match prevSnap? with
        -- An index from an older text: its references are not this text's (issue #95).
        | some prev =>
            (prev.modName?, imps, specs,
              prev.decls.map (fun e => { e with refs := [] }), diag)
        | none =>
            (none, imps, specs, [], diag)
  let fallbackDepDecls := buildFallbackDepDecls disk st prevSnap? impMods
  let lspDiag := lspDiagOfCli placedDiag
  let snap : DocSnapshot :=
    { uri := uri, version? := version?, text := text,
      modName? := modName?, impMods := impMods, impSpecs := impSpecs,
      decls := decls, depDecls := fallbackDepDecls,
      goals := [], diagnostics := [lspDiag], checkedOk := false }
  let st1 :=
    { st with
      openDocs := upsertOpenDoc st.openDocs { uri, version?, text, modName? }
      docSnapshots := upsertSnapshot st.docSnapshots snap
      lastStats := { reusedDepMods := 0, reusedDecls := 0, checkedDecls := 0, totalDecls := decls.length } }
  (st1, [publishDiagnosticsNotif uri version? [lspDiag]])

/-! ## 4. JSON-RPC 2.0 / LSP 3.17 Message Dispatcher -/

private def initializeResult : JsonVal :=
  .obj [
    ("capabilities", .obj [
      ("textDocumentSync", .int 1),
      ("hoverProvider", .bool true),
      ("definitionProvider", .bool true),
      ("documentSymbolProvider", .bool true),
      ("completionProvider", .obj []),
      ("feijoaGoalsProvider", .bool true)
    ]),
    ("serverInfo", .obj [
      ("name", .str "feijoa"),
      ("version", .str "0.7-F5c")
    ])
  ]

def extractTextDocUri (params : JsonVal) : Option String := do
  let td ← params.getField? "textDocument"
  td.getStr? "uri"

def extractPosition (params : JsonVal) : Option LspPos := do
  let p ← params.getField? "position"
  LspPos.fromJson? p

/-- Dispatch one parsed JSON-RPC 2.0 message against immutable `ServerState`. -/
def handleMessage (disk : WorkspaceDiskMap) (st : ServerState) (msg : JsonVal) :
    ServerState × List JsonVal :=
  match msg with
  | .obj _ =>
      let idOpt := msg.getField? "id"
      let isRequest := idOpt.isSome
      let reqId := idOpt.getD .null
      match msg.getStr? "method" with
      | none =>
          if isRequest then
            (st, [rpcError reqId errInvalidRequest "invalid JSON-RPC request: missing string 'method'"])
          else
            (st, [rpcError .null errInvalidRequest "invalid JSON-RPC message: missing string 'method'"])
      | some method =>
          let params := (msg.getField? "params").getD (.obj [])
          -- `exit` notification is always processed regardless of lifecycle state
          if method == "exit" then
            let code : UInt32 := if st.shuttingDown then 0 else 1
            ({ st with exited := true, exitCode := code }, [])
          -- After `shutdown`, reject all requests with `-32600` (LSP 3.17 §3.1.2)
          else if st.shuttingDown then
            if isRequest then
              (st, [rpcError reqId errInvalidRequest s!"server is shutting down; method '{method}' rejected"])
            else
              (st, [])
          -- Before `initialize`, reject all requests other than `initialize` with `-32002`
          else if !st.initialized && method != "initialize" then
            if isRequest then
              (st, [rpcError reqId errServerNotInitialized s!"server not initialized; received '{method}' before 'initialize'"])
            else
              (st, [])
          else
            match method with
            | "initialize" =>
                let st1 := { st with initialized := true }
                if isRequest then (st1, [rpcResult reqId initializeResult])
                else (st1, [])
            | "initialized" =>
                (st, [])
            | "shutdown" =>
                let st1 := { st with shuttingDown := true }
                if isRequest then (st1, [rpcResult reqId .null])
                else (st1, [])
            | "textDocument/didOpen" =>
                match params.getField? "textDocument" with
                | some td =>
                    match td.getStr? "uri", td.getStr? "text" with
                    | some uri, some text =>
                        let ver? := td.getNat? "version"
                        analyzeDocument disk st uri ver? text
                    | _, _ => (st, [])
                | none => (st, [])
            | "textDocument/didChange" =>
                match params.getField? "textDocument", params.getArr? "contentChanges" with
                | some td, some changes =>
                    match td.getStr? "uri", changes.getLast? with
                    | some uri, some lastCh =>
                        match lastCh.getStr? "text" with
                        | some text =>
                            let ver? := td.getNat? "version"
                            analyzeDocument disk st uri ver? text
                        | none => (st, [])
                    | _, _ => (st, [])
                | _, _ => (st, [])
            | "textDocument/didSave" =>
                match extractTextDocUri params with
                | some uri =>
                    match params.getStr? "text" with
                    | some txt =>
                        let ver? := (findOpenDoc st uri).bind (·.version?)
                        analyzeDocument disk st uri ver? txt
                    | none =>
                        match findOpenDoc st uri with
                        | some od => analyzeDocument disk st uri od.version? od.text
                        | none => (st, [])
                | none => (st, [])
            | "textDocument/didClose" =>
                match extractTextDocUri params with
                | some uri =>
                    let st1 :=
                      { st with
                        openDocs := st.openDocs.filter (fun d => d.uri != uri)
                        docSnapshots := st.docSnapshots.filter (fun s => s.uri != uri)
                        lastGood := st.lastGood.filter (fun g => g.uri != uri) }
                    (st1, [publishDiagnosticsNotif uri none []])
                | none => (st, [])
            | "textDocument/documentSymbol" =>
                if !isRequest then (st, [])
                else
                  match extractTextDocUri params with
                  | none => (st, [rpcError reqId errInvalidParams "missing textDocument.uri"])
                  | some uri =>
                      let decls := (findSnapshot st uri).map (·.decls) |>.getD []
                      (st, [rpcResult reqId (computeDocumentSymbols decls)])
            | "textDocument/definition" =>
                if !isRequest then (st, [])
                else
                  match extractTextDocUri params, extractPosition params with
                  | some uri, some pos =>
                      match findSnapshot st uri with
                      | none => (st, [rpcResult reqId .null])
                      | some snap =>
                          let wsDecls := if st.useDiskResolution then snap.depDecls else collectWorkspaceDecls st
                          (st, [rpcResult reqId (computeDefinition snap.text snap.decls wsDecls snap.impMods pos snap.impSpecs)])
                  | _, _ => (st, [rpcError reqId errInvalidParams "missing textDocument.uri or position"])
            | "textDocument/hover" =>
                if !isRequest then (st, [])
                else
                  match extractTextDocUri params, extractPosition params with
                  | some uri, some pos =>
                      match findSnapshot st uri with
                      | none => (st, [rpcResult reqId .null])
                      | some snap =>
                          let wsDecls := if st.useDiskResolution then snap.depDecls else collectWorkspaceDecls st
                          (st, [rpcResult reqId (computeHover snap.text snap.decls wsDecls snap.impMods snap.goals pos snap.impSpecs)])
                  | _, _ => (st, [rpcError reqId errInvalidParams "missing textDocument.uri or position"])
            | "textDocument/completion" =>
                if !isRequest then (st, [])
                else
                  match extractTextDocUri params, extractPosition params with
                  | some uri, some pos =>
                      match findSnapshot st uri with
                      | none => (st, [rpcResult reqId (.arr [])])
                      | some snap =>
                          let wsDecls := if st.useDiskResolution then snap.depDecls else collectWorkspaceDecls st
                          (st, [rpcResult reqId (computeCompletion snap.text snap.decls wsDecls snap.impMods pos snap.impSpecs)])
                  | _, _ => (st, [rpcError reqId errInvalidParams "missing textDocument.uri or position"])
            | "feijoa/goals" =>
                if !isRequest then (st, [])
                else
                  match extractTextDocUri params with
                  | none => (st, [rpcError reqId errInvalidParams "missing textDocument.uri"])
                  | some uri =>
                      match findSnapshot st uri with
                      | none =>
                          (st, [rpcResult reqId (.obj [("status", .str "ok"), ("goals", .arr [])])])
                      | some snap =>
                          let pos? := extractPosition params
                          (st, [rpcResult reqId (computeFeijoaGoals snap.text snap.decls snap.goals pos?)])
            | "feijoa/stats" =>
                if !isRequest then (st, [])
                else (st, [rpcResult reqId st.lastStats.toJson])
            | "$/cancelRequest" =>
                (st, [])
            | _ =>
                if isRequest then
                  (st, [rpcError reqId errMethodNotFound s!"method not found: '{method}'"])
                else
                  (st, [])
  | _ =>
      (st, [rpcError .null errInvalidRequest "JSON-RPC message must be a JSON object"])

/-- Parse a raw JSON-RPC message body string and dispatch it against `ServerState`.
    Malformed JSON yields JSON-RPC `-32700` Parse Error without crashing. -/
def handleRawMessage (disk : WorkspaceDiskMap) (st : ServerState) (rawBody : String) :
    ServerState × List JsonVal :=
  match parseJson rawBody with
  | .error msg =>
      (st, [rpcError .null errParseError s!"JSON parse error: {msg}"])
  | .ok j =>
      handleMessage disk st j

end Feijoa.LSP
