import Feijoa.LSP.ElabMemo
import Feijoa.LSP.Goals

/-!
# Pure Stateful LSP 3.17 Server Engine (`Feijoa.LSP.Server`)

Pure, total (zero `IO`, zero `partial`) LSP 3.17 server state machine for `feijoa lsp`
(Phase 7b `M7.4`, `docs/design/agent-tooling.md` §4.3–4.4, ADR-16):
- Immutable per-URI document snapshots (`DocSnapshot`).
- Last-known-good downstream preservation (`lastGood`): broken edits in an imported
  module preserve its previous verified source for downstream modules.
- In-memory **module-prefix cache** (`modPrefixCache`) reusing verified `(CheckState,
  SurfaceMetaEnv, List GlobalInfo)` across unchanged dependencies (backed by
  `checkCoreModules_resume_sound`).
- In-memory **declaration-prefix cache** (`declPrefixCache`) reusing verified per-declaration
  checkpoints across unchanged leading `SurfaceDecl`s within the active document (backed by
  `checkDeclPrefix_resume_sound`), including incremental goal inspection on open `?h` holes
  and unfinished `by { ... }` tactic blocks.
- **Kept elaborations** (`elabMemo`, `checkDeclsKnown`) for when an import changes: every import and
  declaration is then validated and kernel-checked again, but elaborated only if it changed or the
  entries that it sees did (`docs/design/object-files.md`, "The agent server").
- Full LSP 3.17 lifecycle enforcement (`-32700`, `-32600`, `-32601`, `-32602`, `-32002`,
  `shutdown`/`exit` exit codes `0`/`1`).
-/

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.Frontend.Surface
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
  goals : List DisplayGoal
  diagnostics : List LspDiagnostic
  checkedOk : Bool
  deriving Repr

/-- Last-known-good verified snapshot for a module (preserved across broken edits). -/
structure GoodModSnapshot where
  mod : ModName
  uri : String
  text : String
  deriving Repr

/-- Verified dependency-prefix cache entry (backed by `checkCoreModules_resume_sound`). -/
structure ModPrefixEntry where
  depSources : List (ModName × String)
  surfaceDeps : List SurfaceModule
  fuel : Nat
  coreDeps : List CoreModule
  metaEnv : SurfaceMetaEnv
  globals : List GlobalInfo
  checkState : CheckState

/-- One verified declaration checkpoint inside a module (backed by `checkDeclPrefix_resume_sound`). -/
structure DeclCheckpoint where
  surfaceDecl : SurfaceDecl
  coreDecl : CoreDecl
  globalsAfter : List GlobalInfo
  metaEnvAfter : SurfaceMetaEnv
  checkStateAfter : CheckState

/-- Verified declaration-prefix cache entry for one module under fixed dependencies. -/
structure DeclPrefixEntry where
  mod : ModName
  depSources : List (ModName × String)
  impMods : List ModName
  impSpecs : List SurfaceImportSpec := []
  fuel : Nat
  /-- The entries of all its imports, which the first declaration was elaborated against. -/
  globalsDeps : List GlobalInfo
  checkpoints : List DeclCheckpoint

/-- Incremental cache reuse statistics from the most recent document analysis. -/
structure AnalysisStats where
  /-- Imports whose elaboration and check were used again. All of them or none. -/
  reusedDepMods : Nat := 0
  /-- Imports whose elaboration was used again. It counts those of `reusedDepMods` too. -/
  reusedDepElabs : Nat := 0
  reusedDecls : Nat := 0
  /-- Declarations of the module itself whose elaboration was used again. It counts those of
      `reusedDecls` too, and any that this check did not reach because of an error before them. -/
  reusedDeclElabs : Nat := 0
  checkedDecls : Nat := 0
  totalDecls : Nat := 0
  deriving DecidableEq, Repr

def AnalysisStats.toJson (s : AnalysisStats) : JsonVal :=
  .obj [
    ("reusedDepMods", .int s.reusedDepMods),
    ("reusedDepElabs", .int s.reusedDepElabs),
    ("reusedDecls", .int s.reusedDecls),
    ("reusedDeclElabs", .int s.reusedDeclElabs),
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
  /-- The latest elaboration of each import (`Feijoa.LSP.ElabMemo`). -/
  elabMemo : List ElabMemo := []
  /-- Elaborations read from object files at the start (`--objects`). They never change. -/
  objects : List ElabMemo := []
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

/-- The state in which `feijoa lsp` starts, with the elaborations read from object files. -/
def startServerState (fuel : Nat) (objects : List ElabMemo) : ServerState :=
  { initServerState fuel with useDiskResolution := true, objects }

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

/-- Check elaborated dependency modules against their source and in the kernel, and return the
    verified `(coreDeps, metaEnv, globals, checkState)`. An elaboration error passes through. -/
def checkElabDeps (fuel : Nat) (deps : List SurfaceModule)
    (elaborated : Except SurfaceElabErr (List CoreModule × List GlobalInfo)) :
    Except SurfaceFrontErr (List CoreModule × SurfaceMetaEnv × List GlobalInfo × CheckState) := do
  let (coreDeps, globalsDeps) ← elaborated.mapError SurfaceFrontErr.elabErr
  let metaEnvDeps ← (checkSurfaceModsMatches (fuel + 512) [] deps coreDeps).mapError (fun e => SurfaceFrontErr.certErr (.valErr e))
  let stDeps ← (checkModList fuel initCheckState coreDeps).mapError fun e =>
    (SurfaceCertErr.coreErr e).explain (explainKernelErr fuel deps coreDeps)
  .ok (coreDeps, metaEnvDeps, globalsDeps, stDeps)

/-- Check dependency modules (`deps`) end-to-end and return verified `(coreDeps, metaEnv, globals, checkState)`.
    An elaboration in `objects` that fits spares elaborating its module, and is checked like any other. -/
def checkDepsPrefix (objects : List ElabMemo) (fuel : Nat) (deps : List SurfaceModule) :
    Except SurfaceFrontErr (List CoreModule × SurfaceMetaEnv × List GlobalInfo × CheckState) :=
  checkElabDeps fuel deps (elabDepModulesWithGlobals objects fuel [] deps)

/-- Longest leading prefix of cached `DeclCheckpoint`s matching `decls` by span-insensitive AST. -/
def matchDeclPrefix : List DeclCheckpoint → List SurfaceDecl → List DeclCheckpoint
  | ck :: cks, d :: ds =>
      if SurfaceDecl.beqNoSpan ck.surfaceDecl d then ck :: matchDeclPrefix cks ds
      else []
  | _, _ => []

inductive IncrDeclOutcome where
  | allOk (newCks : List DeclCheckpoint) (globalsEnd : List GlobalInfo)
      (metaEnvEnd : SurfaceMetaEnv) (stEnd : CheckState)
  | failed (okPrefixCks : List DeclCheckpoint) (globalsAtFail : List GlobalInfo)
      (stAtFail : CheckState) (failedAndRest : List SurfaceDecl) (err : SurfaceFrontErr)

/-- Incrementally elaborate, validate, and kernel-check `tailDecls` one declaration
    at a time, preserving every verified checkpoint preceding the first error or hole. -/
def checkDeclsIncremental (fuel : Nat) (curMod : ModName) (impSpecs : List SurfaceImportSpec) :
    List GlobalInfo → SurfaceMetaEnv → CheckState → List SurfaceDecl → List DeclCheckpoint → IncrDeclOutcome
  | globals, metaEnv, st, [], revCks =>
      .allOk revCks.reverse globals metaEnv st
  | globals, metaEnv, st, d :: rest, revCks =>
      let impMods := impSpecs.map (·.mod)
      match elabSurfaceDecl fuel curMod impSpecs globals d with
      | .error e =>
          .failed revCks.reverse globals st (d :: rest) (.elabErr e)
      | .ok (sd, gi) =>
          match checkSurfaceDeclMatches (fuel + 512) metaEnv curMod impSpecs d sd with
          | .error ve =>
              .failed revCks.reverse globals st (d :: rest) (.certErr (.valErr ve))
          | .ok () =>
              let metaEnv1 : SurfaceMetaEnv :=
                { mod := curMod, name := d.name, modes := declModes d, levelArity := d.levelParams.length,
                  structMeta? := d.structMeta?.map (resolveStructMetaParentsSpecs metaEnv curMod impSpecs), isInstance := d.isInstance } :: metaEnv
              match checkOneDecl fuel curMod impMods st sd with
              | .error fe =>
                  .failed revCks.reverse globals st (d :: rest) (.certErr (.coreErr fe))
              | .ok st1 =>
                  let globals1 := gi :: globals
                  let ck : DeclCheckpoint :=
                    { surfaceDecl := d
                      coreDecl := sd
                      globalsAfter := globals1
                      metaEnvAfter := metaEnv1
                      checkStateAfter := st1 }
                  checkDeclsIncremental fuel curMod impSpecs globals1 metaEnv1 st1 rest (ck :: revCks)

/-- `elabSurfaceDecl` that takes the answer from `known` when its first checkpoint holds the same
    declaration up to its position. It also returns the checkpoints for the declarations after it:
    none once a declaration differs. -/
def elabDeclKnown (fuel : Nat) (curMod : ModName) (impSpecs : List SurfaceImportSpec)
    (globals : List GlobalInfo) (known : List DeclCheckpoint) (d : SurfaceDecl) :
    List DeclCheckpoint × Except SurfaceElabErr (CoreDecl × GlobalInfo) :=
  match known with
  | [] => ([], elabSurfaceDecl fuel curMod impSpecs globals d)
  | ck :: known =>
      match SurfaceDecl.beqNoSpan ck.surfaceDecl d, ck.globalsAfter with
      | true, gi :: _ => (known, .ok ({ ck.coreDecl with span := d.span }, gi))
      | _, _ => ([], elabSurfaceDecl fuel curMod impSpecs globals d)

/-- `checkDeclsIncremental` that takes elaborations from `known`, the checkpoints of an earlier
    check whose imports showed the same entries. The validator and the kernel still check every
    declaration, because what they read of the imports may have changed.
    `Feijoa.LSP.CheckpointElab` proves that the outcome is the same. -/
def checkDeclsKnown (fuel : Nat) (curMod : ModName) (impSpecs : List SurfaceImportSpec) :
    List DeclCheckpoint → List GlobalInfo → SurfaceMetaEnv → CheckState → List SurfaceDecl →
    List DeclCheckpoint → IncrDeclOutcome
  | _, globals, metaEnv, st, [], revCks =>
      .allOk revCks.reverse globals metaEnv st
  | known, globals, metaEnv, st, d :: rest, revCks =>
      match elabDeclKnown fuel curMod impSpecs globals known d with
      | (_, .error e) =>
          .failed revCks.reverse globals st (d :: rest) (.elabErr e)
      | (known, .ok (sd, gi)) =>
          match checkSurfaceDeclMatches (fuel + 512) metaEnv curMod impSpecs d sd with
          | .error ve =>
              .failed revCks.reverse globals st (d :: rest) (.certErr (.valErr ve))
          | .ok () =>
              let metaEnv1 : SurfaceMetaEnv :=
                { mod := curMod, name := d.name, modes := declModes d, levelArity := d.levelParams.length,
                  structMeta? := d.structMeta?.map (resolveStructMetaParentsSpecs metaEnv curMod impSpecs), isInstance := d.isInstance } :: metaEnv
              match checkOneDecl fuel curMod (impSpecs.map (·.mod)) st sd with
              | .error fe =>
                  .failed revCks.reverse globals st (d :: rest) (.certErr (.coreErr fe))
              | .ok st1 =>
                  let globals1 := gi :: globals
                  let ck : DeclCheckpoint :=
                    { surfaceDecl := d
                      coreDecl := sd
                      globalsAfter := globals1
                      metaEnvAfter := metaEnv1
                      checkStateAfter := st1 }
                  checkDeclsKnown fuel curMod impSpecs known globals1 metaEnv1 st1 rest (ck :: revCks)

private def isHoleOrOpenGoalErr : SurfaceFrontErr → Bool
  | .elabErr (.unsolvedHole _ _ _ _) => true
  -- A named hole that later tactics close (issue #155): later declarations' goals still show.
  | .certErr (.valErr (.namedHole _ _ _)) => true
  | .elabErr (.unsolvedMeta _ _ _ _) => true
  | .elabErr (.tacticFailed _ _ _ tac _) => nameToString tac == "by"
  | _ => false

private def lspDiagOfGoal (g : DisplayGoal) : LspDiagnostic :=
  let label := match g.holeName with | some h => s!"?{nameToString h}" | none => "?_"
  let targetStr := prettyForReader g.target
  { range := spanToLspRange g.span 2
    severity := .information
    code := "UNSOLVED_HOLE"
    source := "feijoa/goals"
    message := s!"open goal {label} : {targetStr}" }

/-- An error raised while loading or checking another module is shown on the line of the open
    document that imports that module, or on line 1 when it is imported indirectly, and its message
    names the module and (when spanned) the position there (issues #103, #132). -/
private def placeForeignDiag (m : SurfaceModule) (d : Diagnostic) : Diagnostic :=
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

/-! ## 3. Core Incremental Document Analysis -/

/-- Look up or compute the verified dependency-module prefix state for `deps` (`depSources`). The
    returned state keeps the imports elaborated on the way, also when one of them fails. The last
    two numbers count the imports whose check was used again and those whose elaboration was. An error
    comes with the second count. -/
def resolveDepsPrefix (stOpen : ServerState) (depSources : List (ModName × String))
    (deps : List SurfaceModule) :
    ServerState × Except (SurfaceFrontErr × Nat) (ModPrefixEntry × Nat × Nat) :=
  match stOpen.modPrefixCache.find? (fun e => e.depSources == depSources && e.fuel == stOpen.fuel) with
  | some hit =>
      (stOpen, .ok (hit, deps.length, deps.length))
  | none =>
      let (memo, usedElabs, elaborated) := elabDepModulesMemo stOpen.objects stOpen.fuel stOpen.elabMemo [] deps
      let stElab := { stOpen with elabMemo := memo }
      match checkElabDeps stOpen.fuel deps elaborated with
      | .error err => (stElab, .error (err, usedElabs))
      | .ok (coreDeps, metaEnvDeps, globalsDeps, stDeps) =>
          let entry : ModPrefixEntry :=
            { depSources := depSources, surfaceDeps := deps, fuel := stOpen.fuel, coreDeps := coreDeps,
              metaEnv := metaEnvDeps, globals := globalsDeps, checkState := stDeps }
          ({ stElab with modPrefixCache := upsertModPrefix stOpen.modPrefixCache entry },
            .ok (entry, 0, usedElabs))

/-- Look up the longest matching declaration prefix in `stAfterDeps.declPrefixCache` for `rootMod`. -/
def lookupDeclPrefix (stAfterDeps : ServerState) (depEntry : ModPrefixEntry)
    (depSources : List (ModName × String)) (rootMod : SurfaceModule) :
    List DeclCheckpoint × List GlobalInfo × SurfaceMetaEnv × CheckState :=
  let rootImps := rootMod.imports.map Prod.snd
  let rootImpSpecs := rootMod.effectiveImportSpecs
  let prevCks : List DeclCheckpoint :=
    match stAfterDeps.declPrefixCache.find? (fun e =>
        modNameEq e.mod rootMod.name &&
        e.depSources == depSources &&
        e.fuel == stAfterDeps.fuel &&
        decide (e.impMods = rootImps) &&
        SurfaceImportSpecs.beqNoSpan e.impSpecs rootImpSpecs) with
    | some hit => matchDeclPrefix hit.checkpoints rootMod.decls
    | none => []
  let (globalsStart, metaEnvStart, checkStateStart) :=
    match prevCks.getLast? with
    | some ck => (ck.globalsAfter, ck.metaEnvAfter, ck.checkStateAfter)
    | none => (depEntry.globals, depEntry.metaEnv, depEntry.checkState)
  (prevCks, globalsStart, metaEnvStart, checkStateStart)

/-- The stored checkpoints of `rootMod` whose elaboration still holds although an import changed: the
    entries of its imports are the same, and so are its leading declarations. -/
def lookupKnownElabs (st : ServerState) (depEntry : ModPrefixEntry) (rootMod : SurfaceModule) :
    List DeclCheckpoint :=
  match st.declPrefixCache.find? (fun e =>
      modNameEq e.mod rootMod.name && e.fuel == st.fuel &&
      SurfaceImportSpecs.beqNoSpan e.impSpecs rootMod.effectiveImportSpecs &&
      e.globalsDeps == depEntry.globals) with
  | some hit => matchDeclPrefix hit.checkpoints rootMod.decls
  | none => []

/-- The elaborations to use after the reused checkpoints `prevCks`. If there are any, the imports have
    not changed, and what follows them is new. -/
def knownElabs (st : ServerState) (depEntry : ModPrefixEntry) (rootMod : SurfaceModule)
    (prevCks : List DeclCheckpoint) : List DeclCheckpoint :=
  match prevCks with
  | [] => lookupKnownElabs st depEntry rootMod
  | _ :: _ => []

/-- Analyze one open document incrementally, updating `docSnapshots`, `lastGood`,
    `modPrefixCache`, `declPrefixCache`, and `lastStats`, and returning the
    `textDocument/publishDiagnostics` notification(s). -/
def analyzeDocument (disk : WorkspaceDiskMap) (st : ServerState) (uri : String)
    (version? : Option Nat) (text : String) : ServerState × List JsonVal :=
  let prevSnap? := findSnapshot st uri
  let prevModName? := prevSnap?.bind (·.modName?)
  match parseSurfaceChars text.toList with
  | .error ferr =>
      let diag := lspDiagOfCli (diagnosticOfFrontErr (ferr.withEofSpan (eofSpan text.toList)))
      let snap : DocSnapshot :=
        { uri := uri, version? := version?, text := text, modName? := prevModName?,
          goals := [], diagnostics := [diag], checkedOk := false }
      let st1 :=
        { st with
          openDocs := upsertOpenDoc st.openDocs { uri, version?, text, modName? := prevModName? }
          docSnapshots := upsertSnapshot st.docSnapshots snap
          lastStats := { reusedDepMods := 0, reusedDecls := 0, checkedDecls := 0, totalDecls := 0 } }
      (st1, [publishDiagnosticsNotif uri version? [diag]])
  | .ok parsedMod =>
      let stOpen :=
        { st with
          openDocs := upsertOpenDoc st.openDocs { uri, version?, text, modName? := some parsedMod.name } }
      let effFiles := effectiveFilesFor disk st uri version? text parsedMod.name
      match loadSurfaceModuleGraph (stOpen.fuel + 64) (filesToCharMap effFiles) parsedMod.name with
      | .error ferr =>
          let diag := lspDiagOfCli (placeForeignDiag parsedMod (diagnosticOfFrontErr ferr))
          let snap : DocSnapshot :=
            { uri := uri, version? := version?, text := text, modName? := some parsedMod.name,
              goals := [], diagnostics := [diag], checkedOk := false }
          let st1 :=
            { stOpen with
              docSnapshots := upsertSnapshot stOpen.docSnapshots snap
              lastStats := { reusedDepMods := 0, reusedDecls := 0, checkedDecls := 0, totalDecls := parsedMod.decls.length } }
          (st1, [publishDiagnosticsNotif uri version? [diag]])
      | .ok surfaceMods =>
          let (deps, rootMod) :=
            match surfaceMods.reverse with
            | r :: revDeps => (revDeps.reverse, r)
            | [] => ([], parsedMod)
          let depSources : List (ModName × String) :=
            deps.map fun dm => (dm.name, (effFiles (modNameToPath dm.name)).getD "")
          -- Step A: Module-prefix cache lookup for unchanged dependencies
          match resolveDepsPrefix stOpen depSources deps with
          | (stAfterDeps, .error (ferr, reusedDepElabs)) =>
              let diag := lspDiagOfCli (placeForeignDiag rootMod (diagnosticOfSurfaceFrontErr ferr))
              let snap : DocSnapshot :=
                { uri := uri, version? := version?, text := text, modName? := some rootMod.name,
                  goals := [], diagnostics := [diag], checkedOk := false }
              let st1 :=
                { stAfterDeps with
                  docSnapshots := upsertSnapshot stAfterDeps.docSnapshots snap
                  lastStats := { reusedDepMods := 0, reusedDepElabs, reusedDecls := 0, checkedDecls := 0, totalDecls := rootMod.decls.length } }
              (st1, [publishDiagnosticsNotif uri version? [diag]])
          | (stAfterDeps, .ok (depEntry, reusedDepMods, reusedDepElabs)) =>
              -- Step B: Validate import spec names & look up declaration-prefix cache within `rootMod`
              let rootImps := rootMod.imports.map Prod.snd
              let rootImpSpecs := rootMod.effectiveImportSpecs
              match checkImportSpecNames rootMod.name depEntry.globals rootImpSpecs with
              | .error iErr =>
                  let diag := lspDiagOfCli (diagnosticOfSurfaceFrontErr (.elabErr iErr))
                  let snap : DocSnapshot :=
                    { uri := uri, version? := version?, text := text, modName? := some rootMod.name,
                      goals := [], diagnostics := [diag], checkedOk := false }
                  let stDone :=
                    { stAfterDeps with
                      docSnapshots := upsertSnapshot stAfterDeps.docSnapshots snap
                      lastStats := { reusedDepMods, reusedDepElabs, reusedDecls := 0, checkedDecls := 0, totalDecls := rootMod.decls.length } }
                  (stDone, [publishDiagnosticsNotif uri version? [diag]])
              | .ok () =>
              let (prevCks, globalsStart, metaEnvStart, checkStateStart) :=
                lookupDeclPrefix stAfterDeps depEntry depSources rootMod
              let reusedDecls := prevCks.length
              let tailSurfaceDecls := rootMod.decls.drop reusedDecls
              -- Step C: Incrementally elaborate, validate, and kernel-check `tailSurfaceDecls`
              let known := knownElabs stAfterDeps depEntry rootMod prevCks
              match checkDeclsKnown stAfterDeps.fuel rootMod.name rootImpSpecs known
                  globalsStart metaEnvStart checkStateStart tailSurfaceDecls [] with
              | .allOk newCks _ _ _ =>
                  let allCks := prevCks ++ newCks
                  let declCacheEntry : DeclPrefixEntry :=
                    { mod := rootMod.name, depSources := depSources, impMods := rootImps,
                      impSpecs := rootImpSpecs, fuel := stAfterDeps.fuel,
                      globalsDeps := depEntry.globals, checkpoints := allCks }
                  let goodEntry : GoodModSnapshot := { mod := rootMod.name, uri := uri, text := text }
                  let snap : DocSnapshot :=
                    { uri := uri, version? := version?, text := text, modName? := some rootMod.name,
                      goals := [], diagnostics := [], checkedOk := true }
                  let stats : AnalysisStats :=
                    { reusedDepMods := reusedDepMods
                      reusedDepElabs := reusedDepElabs
                      reusedDecls := reusedDecls
                      reusedDeclElabs := reusedDecls + known.length
                      checkedDecls := tailSurfaceDecls.length
                      totalDecls := rootMod.decls.length }
                  let stDone :=
                    { stAfterDeps with
                      docSnapshots := upsertSnapshot stAfterDeps.docSnapshots snap
                      lastGood := upsertLastGood stAfterDeps.lastGood goodEntry
                      declPrefixCache := upsertDeclPrefix stAfterDeps.declPrefixCache declCacheEntry
                      lastStats := stats }
                  (stDone, [publishDiagnosticsNotif uri version? []])
              | .failed okPrefixCks globalsAtFail stAtFail failedAndRest ferr0 =>
                  let ferr := match ferr0, failedAndRest with
                    | .certErr e, d :: _ => e.explain fun mod _ =>
                        explainDecl stAfterDeps.fuel mod rootImpSpecs globalsAtFail stAtFail d
                    | _, _ => ferr0
                  let validCks := prevCks ++ okPrefixCks
                  let declCacheEntry : DeclPrefixEntry :=
                    { mod := rootMod.name, depSources := depSources, impMods := rootImps,
                      impSpecs := rootImpSpecs, fuel := stAfterDeps.fuel,
                      globalsDeps := depEntry.globals, checkpoints := validCks }
                  let stats : AnalysisStats :=
                    { reusedDepMods := reusedDepMods
                      reusedDepElabs := reusedDepElabs
                      reusedDecls := reusedDecls
                      reusedDeclElabs := reusedDecls + known.length
                      checkedDecls := okPrefixCks.length + 1
                      totalDecls := rootMod.decls.length }
                  -- Collect live cubical goals when failing on `?h` holes or unfinished `by { ... }`
                  let (goals, diags) :=
                    if isHoleOrOpenGoalErr ferr then
                      match inspectSurfaceDeclsGoals stAfterDeps.fuel rootMod.name rootImpSpecs globalsAtFail failedAndRest with
                      | .ok (gs, _) =>
                          if gs.isEmpty then ([], [lspDiagOfCli (diagnosticOfSurfaceFrontErr ferr)])
                          else (gs, gs.map lspDiagOfGoal)
                      | .error _ => ([], [lspDiagOfCli (diagnosticOfSurfaceFrontErr ferr)])
                    else
                      ([], [lspDiagOfCli (diagnosticOfSurfaceFrontErr ferr)])
                  let snap : DocSnapshot :=
                    { uri := uri, version? := version?, text := text, modName? := some rootMod.name,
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
    (text : String) (diag : Diagnostic) : ServerState × List JsonVal :=
  let prevSnap? := findSnapshot st uri
  let (modName?, totalDecls, placedDiag) :=
    match parseSurfaceChars text.toList with
    | .ok m => (some m.name, m.decls.length, placeForeignDiag m diag)
    | .error _ => (prevSnap?.bind (·.modName?), 0, diag)
  let lspDiag := lspDiagOfCli placedDiag
  let snap : DocSnapshot :=
    { uri := uri, version? := version?, text := text, modName? := modName?,
      goals := [], diagnostics := [lspDiag], checkedOk := false }
  let st1 :=
    { st with
      openDocs := upsertOpenDoc st.openDocs { uri, version?, text, modName? }
      docSnapshots := upsertSnapshot st.docSnapshots snap
      lastStats := { reusedDepMods := 0, reusedDecls := 0, checkedDecls := 0, totalDecls := totalDecls } }
  (st1, [publishDiagnosticsNotif uri version? [lspDiag]])

/-! ## 4. JSON-RPC 2.0 / LSP 3.17 Message Dispatcher -/

private def initializeResult : JsonVal :=
  .obj [
    ("capabilities", .obj [
      ("textDocumentSync", .int 1),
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
                          (st, [rpcResult reqId (computeFeijoaGoals snap.goals)])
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

/-! ## The state of a running server -/

/-- The states that a server started with `objects` can reach: its first state, and what the two functions
    that answer a message make of a state that it can reach. -/
inductive Reached (objects : List ElabMemo) : ServerState → Prop where
  | start (fuel : Nat) : Reached objects (startServerState fuel objects)
  | message (disk : WorkspaceDiskMap) (msg : JsonVal) {st : ServerState} :
      Reached objects st → Reached objects (handleMessage disk st msg).1
  | preCheckError (uri : String) (version? : Option Nat) (text : String) (diag : Diagnostic) {st : ServerState} :
      Reached objects st → Reached objects (recordPreCheckDiagnostic st uri version? text diag).1

/-- What the loop of `feijoa lsp` keeps between messages. The loop is `IO`, so no theorem is about it. But
    it can't go on in a state of its own making, because it would have to prove that the server reaches it
    (#612, #667). `Session.inv` says what holds of every session. -/
structure Session (objects : List ElabMemo) where
  st : ServerState
  reached : Reached objects st

/-- The session in which `feijoa lsp` starts. -/
def Session.start (fuel : Nat) (objects : List ElabMemo) : Session objects :=
  ⟨startServerState fuel objects, .start fuel⟩

/-- `handleMessage`, in a session. -/
def Session.message {objects : List ElabMemo} (s : Session objects) (disk : WorkspaceDiskMap) (msg : JsonVal) :
    Session objects × List JsonVal :=
  let r := handleMessage disk s.st msg
  (⟨r.1, s.reached.message disk msg⟩, r.2)

/-- `recordPreCheckDiagnostic`, in a session. -/
def Session.preCheckError {objects : List ElabMemo} (s : Session objects) (uri : String) (version? : Option Nat)
    (text : String) (diag : Diagnostic) : Session objects × List JsonVal :=
  let r := recordPreCheckDiagnostic s.st uri version? text diag
  (⟨r.1, s.reached.preCheckError uri version? text diag⟩, r.2)

end Feijoa.LSP
