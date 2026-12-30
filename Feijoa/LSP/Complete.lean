import Feijoa.LSP.Sound
import Feijoa.LSP.ObjectsSound

/-!
# Cold Completeness of `feijoa lsp`'s Checked Verdict (`Feijoa.LSP.Complete`, Issue #205)

`Feijoa.LSP.Sound` proves that a snapshot the server marks `checkedOk` passes the batch checker.
This file proves the converse for a cold document, one whose module has no stored declaration
checkpoints. The server stores a declaration-prefix entry for a module on every run that reaches
declaration checking, so this covers the first check of a module in a server process and a module
whose earlier runs all failed at its first declaration:

1. **Batch acceptance gives the server's steps (`[propext, Quot.sound]`):**
   - `checkDeclsIncremental_complete`: when `elabSurfaceDecls`, `checkSurfaceDeclsMatches` and
     `checkModDecls` accept a declaration list, `checkDeclsIncremental` returns `.allOk`.
   - `checkSurfaceCharModules_coldPath`: when `checkSurfaceCharModules` (what `feijoa check` runs on surface
     sources by default) accepts a root module, every step of the server's cold path succeeds.
2. **Cold completeness of `analyzeDocument`:** `analyzeDocument_checkedOk_complete_cold`. It mentions
   the `String` server state, so it depends on `Classical.choice`; it is pinned on the boundary
   allowlist by the owner's decision of 2026-12-18 (ADR-05).
-/

namespace Feijoa.LSP
open Feijoa.Syntax Feijoa.Rules Feijoa.Frontend Feijoa.Frontend.Surface Feijoa.CLI

/-- **Completeness of `checkDeclsIncremental` (issue #205):** when the batch elaborator, the
    verified validator and the kernel accept `ds` from one state, the incremental checker started
    from the same state accepts every declaration and ends in the same globals, metadata
    environment and check state. -/
theorem checkDeclsIncremental_complete {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec} :
    ∀ {ds : List SurfaceDecl} {globals globalsEnd : List GlobalInfo} {metaEnv metaEnvEnd : SurfaceMetaEnv}
      {st stEnd : CheckState} {sds : List CoreDecl} (revCks : List DeclCheckpoint),
      elabSurfaceDecls fuel curMod impSpecs globals ds = .ok (sds, globalsEnd) →
      checkSurfaceDeclsMatches (fuel + 512) curMod impSpecs metaEnv ds sds = .ok metaEnvEnd →
      checkModDecls fuel curMod (impSpecs.map (·.mod)) st sds = .ok stEnd →
      ∃ cks, checkDeclsIncremental fuel curMod impSpecs globals metaEnv st ds revCks =
        .allOk cks globalsEnd metaEnvEnd stEnd
  | [], _, _, _, _, _, _, sds, revCks, hElab, hVal, hChk => by
      simp only [elabSurfaceDecls, Except.ok.injEq, Prod.mk.injEq] at hElab
      obtain ⟨rfl, rfl⟩ := hElab
      simp only [checkSurfaceDeclsMatches, Except.ok.injEq] at hVal
      simp only [checkModDecls, Except.ok.injEq] at hChk
      subst hVal; subst hChk
      exact ⟨_, rfl⟩
  | d :: ds, globals, globalsEnd, metaEnv, metaEnvEnd, st, stEnd, sds, revCks, hElab, hVal, hChk => by
      simp only [elabSurfaceDecls] at hElab
      obtain ⟨⟨sd, gi⟩, hD, h1⟩ := except_bind_ok hElab
      obtain ⟨⟨more, globals'⟩, hDs, h2⟩ := except_bind_ok h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [checkSurfaceDeclsMatches] at hVal
      obtain ⟨u, hU, hValRest⟩ := except_bind_ok hVal
      cases u
      simp only [checkModDecls] at hChk
      obtain ⟨st1, hOne, hChkRest⟩ := except_bind_ok hChk
      obtain ⟨cks, hRest⟩ := checkDeclsIncremental_complete _ hDs hValRest hChkRest
      refine ⟨cks, ?_⟩
      simp only [checkDeclsIncremental, hD, hU, hOne]
      exact hRest


/-- The dependency elaborator returns one `CoreModule` per `SurfaceModule`. -/
theorem elabDepModulesWithGlobals_length {objects : List ElabMemo} {fuel : Nat} :
    ∀ {blocks : List ElabBlock} {globalsEnd : List GlobalInfo} {deps : List SurfaceModule}
      {coreDeps : List CoreModule},
      elabDepModulesWithGlobals objects fuel blocks deps = .ok (coreDeps, globalsEnd) →
      deps.length = coreDeps.length
  | _, _, [], _, h => by
      simp only [elabDepModulesWithGlobals, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h; rfl
  | _, _, m :: ms, _, h => by
      simp only [elabDepModulesWithGlobals] at h
      obtain ⟨⟨sm, g1⟩, _, h1⟩ := except_bind_ok h
      obtain ⟨⟨rest, gEnd⟩, hRest, h2⟩ := except_bind_ok h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, _⟩ := h2
      simp only [List.length_cons, elabDepModulesWithGlobals_length hRest]

/-- Batch elaboration of `deps ++ [rootMod]` is dependency elaboration followed by
    `elabSurfaceModule` on the root. -/
theorem elabSurfaceModulesAux_split {fuel : Nat} {rootMod : SurfaceModule} :
    ∀ {blocks : List ElabBlock} {deps : List SurfaceModule} {coreMods : List CoreModule},
      elabSurfaceModulesAux fuel blocks (deps ++ [rootMod]) = .ok coreMods →
      ∃ coreDeps globalsDeps smRoot globalsEnd,
        elabDepModulesWithGlobals [] fuel blocks deps = .ok (coreDeps, globalsDeps) ∧
        elabSurfaceModule fuel globalsDeps rootMod = .ok (smRoot, globalsEnd) ∧
        coreMods = coreDeps ++ [smRoot]
  | blocks, [], coreMods, h => by
      simp only [List.nil_append, elabSurfaceModulesAux] at h
      obtain ⟨⟨sm, g1⟩, hRoot, h1⟩ := except_bind_ok h
      simp only [Except.ok.injEq] at h1
      exact ⟨[], allGlobals blocks, sm, g1, rfl, hRoot, by rw [← h1]; rfl⟩
  | blocks, m :: ms, coreMods, h => by
      obtain ⟨m', ms', hMs⟩ : ∃ m' ms', ms ++ [rootMod] = m' :: ms' := by
        cases ms <;> exact ⟨_, _, rfl⟩
      rw [List.cons_append, hMs, elabSurfaceModulesAux] at h
      obtain ⟨⟨sm, b⟩, hM, h1⟩ := except_bind_ok h
      obtain ⟨rest, hRest, h2⟩ := except_bind_ok h1
      rw [← hMs] at hRest
      simp only [Except.ok.injEq] at h2
      obtain ⟨coreDeps, gDeps, smRoot, gEnd, hDeps, hRoot, hEq⟩ := elabSurfaceModulesAux_split hRest
      refine ⟨sm :: coreDeps, gDeps, smRoot, gEnd, ?_, hRoot, by rw [← h2, hEq]; rfl⟩
      obtain ⟨⟨sm', g'⟩, hElab, hBlock⟩ := except_bind_ok hM
      simp only [Except.ok.injEq, Prod.mk.injEq] at hBlock
      obtain ⟨rfl, rfl⟩ := hBlock
      simp only [elabDepModulesWithGlobals, elabModuleWith, List.find?_nil, hElab, hDeps, Except.map,
        bind, Except.bind]

/-- Validation of module lists ending in one module splits into the prefix and that module. -/
theorem checkSurfaceModsMatches_split {fuel : Nat} {m2 : SurfaceModule} {m1 : CoreModule} :
    ∀ {env env2 : SurfaceMetaEnv} {ms2 : List SurfaceModule} {ms1 : List CoreModule},
      ms2.length = ms1.length →
      checkSurfaceModsMatches fuel env (ms2 ++ [m2]) (ms1 ++ [m1]) = .ok env2 →
      ∃ env1, checkSurfaceModsMatches fuel env ms2 ms1 = .ok env1 ∧
        checkSurfaceModMatches fuel env1 m2 m1 = .ok env2
  | env, env2, [], [], _, h => by
      simp only [List.nil_append, checkSurfaceModsMatches] at h
      obtain ⟨env1, hM, h1⟩ := except_bind_ok h
      simp only [Except.ok.injEq] at h1
      subst h1
      exact ⟨env, rfl, hM⟩
  | _, _, [], _ :: _, hLen, _ => by
      simp only [List.length_nil, List.length_cons] at hLen; exact absurd hLen.symm (Nat.succ_ne_zero _)
  | _, _, _ :: _, [], hLen, _ => by
      simp only [List.length_nil, List.length_cons] at hLen; exact absurd hLen (Nat.succ_ne_zero _)
  | env, env2, a2 :: ms2, a1 :: ms1, hLen, h => by
      simp only [List.cons_append, checkSurfaceModsMatches] at h
      obtain ⟨envA, hA, h1⟩ := except_bind_ok h
      obtain ⟨env1, hRest, hLast⟩ :=
        checkSurfaceModsMatches_split (by simp only [List.length_cons] at hLen; exact Nat.add_right_cancel hLen) h1
      exact ⟨env1, by simp only [checkSurfaceModsMatches, hA, hRest, bind, Except.bind], hLast⟩

/-- Kernel checking of a module list ending in one module splits into the prefix and that module. -/
theorem checkModList_split {fuel : Nat} {m : CoreModule} :
    ∀ {st st2 : CheckState} {ms : List CoreModule},
      checkModList fuel st (ms ++ [m]) = .ok st2 →
      ∃ st1, checkModList fuel st ms = .ok st1 ∧
        checkModDecls fuel m.name (m.imports.map Prod.snd) st1 m.decls = .ok st2
  | st, st2, [], h => by
      simp only [List.nil_append, checkModList] at h
      obtain ⟨st1, hM, h1⟩ := except_bind_ok h
      simp only [Except.ok.injEq] at h1
      subst h1
      exact ⟨st, rfl, hM⟩
  | st, st2, a :: ms, h => by
      simp only [List.cons_append, checkModList] at h
      obtain ⟨stA, hA, h1⟩ := except_bind_ok h
      obtain ⟨st1, hRest, hLast⟩ := checkModList_split h1
      exact ⟨st1, by simp only [checkModList, hA, hRest, bind, Except.bind], hLast⟩


/-- When `checkSurfaceCharModules` accepts `root`, the module graph loads as `deps ++ [rootMod]`,
    `checkDepsPrefix` accepts the dependencies, the root's import names resolve, and the batch
    elaborator, verified validator and kernel accept the root's declarations from the dependency
    state. Both completeness paths start here (`checkSurfaceCharModules_coldPath`, and the warm path in
    `Feijoa.LSP.CompleteWarm`). -/
theorem checkSurfaceCharModules_rootSteps {files : ModName → Option (List Char)} {root : ModName}
    {fuel : Nat} {r : CheckSurfaceReport}
    (h : checkSurfaceCharModules files root fuel = .ok r) :
    ∃ (deps : List SurfaceModule) (rootMod : SurfaceModule) (coreDeps : List CoreModule)
      (metaEnvDeps : SurfaceMetaEnv) (globalsDeps : List GlobalInfo) (stDeps : CheckState),
      loadSurfaceModuleGraph (fuel + 64) files root = .ok (deps ++ [rootMod]) ∧
      rootMod.name = root ∧
      checkDepsPrefix [] fuel deps = .ok (coreDeps, metaEnvDeps, globalsDeps, stDeps) ∧
      checkImportSpecNames rootMod.name globalsDeps rootMod.effectiveImportSpecs = .ok () ∧
      ∃ sds globalsEnd metaEnvEnd stEnd,
        elabSurfaceDecls fuel rootMod.name rootMod.effectiveImportSpecs globalsDeps rootMod.decls =
          .ok (sds, globalsEnd) ∧
        checkSurfaceDeclsMatches (fuel + 512) rootMod.name rootMod.effectiveImportSpecs metaEnvDeps
          rootMod.decls sds = .ok metaEnvEnd ∧
        checkModDecls fuel rootMod.name (rootMod.effectiveImportSpecs.map (·.mod)) stDeps sds =
          .ok stEnd := by
  unfold checkSurfaceCharModules at h
  obtain ⟨surfaceMods, hLoadM, h1⟩ := except_bind_ok h
  have hLoad := except_mapError_ok hLoadM
  obtain ⟨coreMods, hElabM, h2⟩ := except_bind_ok h1
  have hElab := except_mapError_ok hElabM
  obtain ⟨⟨env, rep⟩, hCertM, _⟩ := except_bind_ok h2
  have hCert := except_mapError_ok hCertM
  obtain ⟨deps, rootMod, _, hModsEq, hRootNm⟩ := loadSurfaceModuleGraph_split hLoad
  have hAllParse := (loadSurfaceModuleGraph_sound hLoad).2
  subst hModsEq
  obtain ⟨cs, _, hRootParse⟩ := hAllParse rootMod (List.mem_append_right _ (List.mem_singleton_self _))
  have hImps := parseSurfaceChars_impMods hRootParse
  obtain ⟨coreDeps, globalsDeps, smRoot, globalsEnd0, hElabDeps, hElabRoot, hCoreEq⟩ :=
    elabSurfaceModulesAux_split hElab
  subst hCoreEq
  have hLen := elabDepModulesWithGlobals_length hElabDeps
  unfold elabSurfaceModule at hElabRoot
  obtain ⟨u, hNames, h3⟩ := except_bind_ok hElabRoot
  cases u
  obtain ⟨⟨sdecls, globalsEnd⟩, hDecls, h4⟩ := except_bind_ok h3
  simp only [Except.ok.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  unfold checkSurfaceValidatedModules at hCert
  obtain ⟨envAll, hValM, h5⟩ := except_bind_ok hCert
  have hVal := except_mapError_ok hValM
  obtain ⟨repAll, hChkM, _⟩ := except_bind_ok h5
  have hChk := except_mapError_ok hChkM
  obtain ⟨metaEnvDeps, hValDeps, hValRoot⟩ := checkSurfaceModsMatches_split hLen hVal
  unfold checkCoreModules at hChk
  obtain ⟨stAll, hModList, _⟩ := except_bind_ok hChk
  obtain ⟨stDeps, hChkDeps, hChkRoot⟩ := checkModList_split hModList
  unfold checkSurfaceModMatches at hValRoot
  simp only [modNameEq_true_iff.mpr rfl, decide_true, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] at hValRoot
  dsimp only at hChkRoot
  rw [← hImps] at hChkRoot
  refine ⟨deps, rootMod, coreDeps, metaEnvDeps, globalsDeps, stDeps, hLoad, hRootNm, ?_, hNames,
    sdecls, globalsEnd, _, _, hDecls, hValRoot, hChkRoot⟩
  simp only [checkDepsPrefix, checkElabDeps, hElabDeps, hValDeps, hChkDeps, Except.mapError, bind, Except.bind]

/-- **Batch acceptance gives every step of the server's cold path (issue #205):** when
    `checkSurfaceCharModules` accepts `root`, the module graph loads as `deps ++ [rootMod]`,
    `checkDepsPrefix` accepts the dependencies, the root's import names resolve, and
    `checkDeclsIncremental` accepts every root declaration from the dependency state.
    `CLI.checkSurfaceFiles`, which `feijoa check` runs, is `checkSurfaceCharModules`. -/
theorem checkSurfaceCharModules_coldPath {files : ModName → Option (List Char)} {root : ModName}
    {fuel : Nat} {r : CheckSurfaceReport}
    (h : checkSurfaceCharModules files root fuel = .ok r) :
    ∃ (deps : List SurfaceModule) (rootMod : SurfaceModule) (coreDeps : List CoreModule)
      (metaEnvDeps : SurfaceMetaEnv) (globalsDeps : List GlobalInfo) (stDeps : CheckState),
      loadSurfaceModuleGraph (fuel + 64) files root = .ok (deps ++ [rootMod]) ∧
      rootMod.name = root ∧
      checkDepsPrefix [] fuel deps = .ok (coreDeps, metaEnvDeps, globalsDeps, stDeps) ∧
      checkImportSpecNames rootMod.name globalsDeps rootMod.effectiveImportSpecs = .ok () ∧
      ∃ cks globalsEnd metaEnvEnd stEnd,
        checkDeclsIncremental fuel rootMod.name rootMod.effectiveImportSpecs
          globalsDeps metaEnvDeps stDeps rootMod.decls [] = .allOk cks globalsEnd metaEnvEnd stEnd := by
  obtain ⟨deps, rootMod, coreDeps, metaEnvDeps, globalsDeps, stDeps, hLoad, hRootNm, hDeps, hNames,
    _, _, _, _, hElab, hVal, hChk⟩ := checkSurfaceCharModules_rootSteps h
  obtain ⟨cks, hIncr⟩ := checkDeclsIncremental_complete [] hElab hVal hChk
  exact ⟨deps, rootMod, coreDeps, metaEnvDeps, globalsDeps, stDeps, hLoad, hRootNm, hDeps, hNames,
    cks, _, _, _, hIncr⟩


/-- A module-prefix cache hit, and imports elaborated from the store, give the dependency state that
    checking all imports again computes, so `resolveDepsPrefix` succeeds whenever `checkDepsPrefix` does. -/
theorem resolveDepsPrefix_complete {objects : List ElabMemo} {stOpen : ServerState}
    {depSources : List (ModName × String)} {deps : List SurfaceModule}
    {coreDeps : List CoreModule} {metaEnvDeps : SurfaceMetaEnv} {globalsDeps : List GlobalInfo}
    {stDeps : CheckState}
    (hInv : ServerStateInv objects stOpen)
    (hParsed : DepSourcesParsed depSources deps)
    (hChk : checkDepsPrefix objects stOpen.fuel deps = .ok (coreDeps, metaEnvDeps, globalsDeps, stDeps)) :
    ∃ entry stAfter n k,
      resolveDepsPrefix stOpen depSources deps = (stAfter, .ok (entry, n, k)) ∧
      entry.coreDeps = coreDeps ∧ entry.metaEnv = metaEnvDeps ∧ entry.globals = globalsDeps ∧
      entry.checkState = stDeps ∧
      stAfter.fuel = stOpen.fuel ∧ stAfter.declPrefixCache = stOpen.declPrefixCache ∧
      ServerStateInv objects stAfter := by
  have hStep := resolveDepsPrefix_inv hInv hParsed
  have hDecl : (resolveDepsPrefix stOpen depSources deps).1.declPrefixCache = stOpen.declPrefixCache := by
    unfold resolveDepsPrefix
    split
    · rfl
    · dsimp only; split <;> rfl
  have hOk : ∃ r, (resolveDepsPrefix stOpen depSources deps).2 = .ok r := by
    unfold resolveDepsPrefix
    split
    · exact ⟨_, rfl⟩
    · dsimp only
      rw [hInv.objectsEq, (elabDepModulesMemo_eq hInv.elabMemoOk).2]
      rw [checkDepsPrefix] at hChk
      rw [hChk]
      exact ⟨_, rfl⟩
  obtain ⟨⟨entry, n, k⟩, hOk⟩ := hOk
  have hEntry := hStep.2.2 entry n k hOk
  rw [hChk] at hEntry
  simp only [Except.ok.injEq, Prod.mk.injEq] at hEntry
  obtain ⟨h1, h2, h3, h4⟩ := hEntry
  exact ⟨entry, _, n, k, Prod.ext rfl hOk, h1.symm, h2.symm, h3.symm, h4.symm, hStep.2.1, hDecl, hStep.1⟩

/-- When no declaration-prefix entry for the module holds a checkpoint, checking starts from the
    dependency state. -/
theorem lookupDeclPrefix_cold {st : ServerState} {depEntry : ModPrefixEntry}
    {depSources : List (ModName × String)} {rootMod : SurfaceModule}
    (hCold : ∀ e ∈ st.declPrefixCache, modNameEq e.mod rootMod.name = true → e.checkpoints = []) :
    lookupDeclPrefix st depEntry depSources rootMod =
      ([], depEntry.globals, depEntry.metaEnv, depEntry.checkState) := by
  unfold lookupDeclPrefix
  dsimp only
  cases hFind : st.declPrefixCache.find? (fun e =>
      modNameEq e.mod rootMod.name && e.depSources == depSources && e.fuel == st.fuel &&
        decide (e.impMods = rootMod.imports.map Prod.snd) &&
      SurfaceImportSpecs.beqNoSpan e.impSpecs rootMod.effectiveImportSpecs) with
  | some hit =>
      have hMem := List.mem_of_find?_eq_some hFind
      have hPred := List.find?_some hFind
      simp only [Bool.and_eq_true] at hPred
      have hE := hCold hit hMem hPred.1.1.1.1
      simp only [hE]
      cases rootMod.decls <;> simp [matchDeclPrefix, List.getLast?]
  | none => simp [List.getLast?]

/-- **Cold completeness of `analyzeDocument` (issue #205):** if the batch checker accepts `root`
    over the files the server would use (`effectiveFilesFor`, with the same fuel), and no
    declaration-prefix entry for `root` holds a checkpoint, then `analyzeDocument` marks `uri`
    checked. `ServerStateInv` makes a module-prefix cache hit agree with the batch result. The
    cache is keyed by module name, not by URI, so "cold" is stated for the module. -/
theorem analyzeDocument_checkedOk_complete_cold {objects : List ElabMemo} {disk : WorkspaceDiskMap} {st : ServerState}
    {uri : String} {version? : Option Nat} {text : String} {root : ModName} {r : CheckSurfaceReport}
    (hObjects : ObjectsWritten objects) (hInv : ServerStateInv objects st)
    (hCold : ∀ e ∈ st.declPrefixCache, modNameEq e.mod root = true → e.checkpoints = [])
    (hBatch : checkSurfaceCharModules (filesToCharMap (effectiveFilesFor disk st uri version? text root))
      root st.fuel = .ok r) :
    (findSnapshot (analyzeDocument disk st uri version? text).1 uri).map (·.checkedOk) = some true := by
  obtain ⟨deps, rootMod, coreDeps, metaEnvDeps, globalsDeps, stDeps, hLoad, hRootNm, hDepsChk,
    hNames, cks, globalsEnd, metaEnvEnd, stEnd, hIncr⟩ := checkSurfaceCharModules_coldPath hBatch
  subst hRootNm
  have hAllParse := (loadSurfaceModuleGraph_sound hLoad).2
  have hEffSelf : effectiveFilesFor disk st uri version? text rootMod.name (modNameToPath rootMod.name) = some text := by
    simp [effectiveFilesFor, buildEffectiveFiles]
  have hParse : parseSurfaceChars text.toList = .ok rootMod := by
    obtain ⟨cs, hMap, hP⟩ := hAllParse rootMod (List.mem_append_right _ (List.mem_singleton_self _))
    unfold filesToCharMap at hMap
    rw [hEffSelf] at hMap
    simp only [Option.map, Option.some.injEq] at hMap
    subst hMap
    exact hP
  have hDepsParsed := depSourcesParsed_of_all_parse
    (effFiles := effectiveFilesFor disk st uri version? text rootMod.name) deps
    (fun m hm => hAllParse m (List.mem_append_left _ hm))
  obtain ⟨entry, stAfter, n, k, hRes, hCore, hMeta, hGlob, hSt, hFuel, hDecl, hInvAfter⟩ :=
    resolveDepsPrefix_complete
      (stOpen := { st with openDocs := upsertOpenDoc st.openDocs ({ uri, version?, text, modName? := some rootMod.name } : OpenDoc) })
      ⟨hInv.objectsEq, hInv.modCacheOk, hInv.elabMemoOk, hInv.declCacheOk, hInv.snapsOk⟩ hDepsParsed (by rw [checkDepsPrefix_faithful hObjects.faithful]; exact hDepsChk)
  have hLDP : lookupDeclPrefix stAfter entry
      (deps.map fun dm => (dm.name, (effectiveFilesFor disk st uri version? text rootMod.name
        (modNameToPath dm.name)).getD "")) rootMod =
      ([], entry.globals, entry.metaEnv, entry.checkState) :=
    lookupDeclPrefix_cold (by rw [hDecl]; exact hCold)
  unfold analyzeDocument
  simp only [hParse]
  simp only [hLoad, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.reverse_reverse]
  rw [hGlob, hMeta, hSt] at hLDP
  have hKnown := fun ds => checkDeclsKnown_lookup (ds := ds) hInvAfter hLDP
  rw [hFuel] at hKnown
  simp only [hRes, hGlob, hNames, hLDP, hKnown, List.length_nil, List.drop_zero, hFuel, hIncr]
  simp [findSnapshot, upsertSnapshot]

end Feijoa.LSP
