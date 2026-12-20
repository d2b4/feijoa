import Feijoa.LSP.Sound

/-!
# Cold Completeness of `feijoa lsp`'s Checked Verdict (`Feijoa.LSP.Complete`, Issue #205)

`Feijoa.LSP.Sound` proves that a snapshot the server marks `checkedOk` passes the batch checker.
This file proves the converse for a cold document, one whose module has no stored declaration
checkpoints. The server stores a declaration-prefix entry for a module on every run that reaches
declaration checking, so this covers the first check of a module in a server process and a module
whose earlier runs all failed at its first declaration:

1. **Batch acceptance gives the server's steps (`[propext, Quot.sound]`):**
   - `checkDeclsIncremental_complete`: when `elabV2Decls`, `checkV2DeclsMatches` and
     `checkModDecls` accept a declaration list, `checkDeclsIncremental` returns `.allOk`.
   - `checkV2CharModules_coldPath`: when `checkV2CharModules` (what `feijoa check` runs on `V2`
     sources by default) accepts a root module, every step of the server's cold path succeeds.
2. **Cold completeness of `analyzeDocument`:** `analyzeDocument_checkedOk_complete_cold`. It mentions
   the `String` server state, so it depends on `Classical.choice`; it is pinned on the boundary
   allowlist by the owner's decision of 2026-12-18 (ADR-05).
-/

namespace Feijoa.LSP
open Feijoa.Syntax Feijoa.Rules Feijoa.Frontend Feijoa.Frontend.V2 Feijoa.CLI

/-- **Completeness of `checkDeclsIncremental` (issue #205):** when the batch elaborator, the
    skeleton validator and the kernel accept `ds` from one state, the incremental checker started
    from the same state accepts every declaration and ends in the same globals, metadata
    environment and check state. -/
theorem checkDeclsIncremental_complete {fuel : Nat} {curMod : ModName} {impSpecs : List V2ImportSpec} :
    ∀ {ds : List V2Decl} {globals globalsEnd : List GlobalInfo} {metaEnv metaEnvEnd : V2MetaEnv}
      {st stEnd : CheckState} {sds : List SDecl} (revCks : List DeclCheckpoint),
      elabV2Decls fuel curMod impSpecs globals ds = .ok (sds, globalsEnd) →
      checkV2DeclsMatches (fuel + 512) curMod impSpecs metaEnv ds sds = .ok metaEnvEnd →
      checkModDecls fuel curMod (impSpecs.map (·.mod)) st sds = .ok stEnd →
      ∃ cks, checkDeclsIncremental fuel curMod impSpecs globals metaEnv st ds revCks =
        .allOk cks globalsEnd metaEnvEnd stEnd
  | [], _, _, _, _, _, _, sds, revCks, hElab, hVal, hChk => by
      simp only [elabV2Decls, Except.ok.injEq, Prod.mk.injEq] at hElab
      obtain ⟨rfl, rfl⟩ := hElab
      simp only [checkV2DeclsMatches, Except.ok.injEq] at hVal
      simp only [checkModDecls, Except.ok.injEq] at hChk
      subst hVal; subst hChk
      exact ⟨_, rfl⟩
  | d :: ds, globals, globalsEnd, metaEnv, metaEnvEnd, st, stEnd, sds, revCks, hElab, hVal, hChk => by
      simp only [elabV2Decls] at hElab
      obtain ⟨⟨sd, gi⟩, hD, h1⟩ := except_bind_ok hElab
      obtain ⟨⟨more, globals'⟩, hDs, h2⟩ := except_bind_ok h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [checkV2DeclsMatches] at hVal
      obtain ⟨u, hU, hValRest⟩ := except_bind_ok hVal
      cases u
      simp only [checkModDecls] at hChk
      obtain ⟨st1, hOne, hChkRest⟩ := except_bind_ok hChk
      obtain ⟨cks, hRest⟩ := checkDeclsIncremental_complete _ hDs hValRest hChkRest
      refine ⟨cks, ?_⟩
      simp only [checkDeclsIncremental, hD, hU, hOne]
      exact hRest


/-- The dependency elaborator returns one `SModule` per `V2Module`. -/
theorem elabDepModulesWithGlobals_length {fuel : Nat} :
    ∀ {globals globalsEnd : List GlobalInfo} {deps : List V2Module} {v1Deps : List SModule},
      elabDepModulesWithGlobals fuel globals deps = .ok (v1Deps, globalsEnd) →
      deps.length = v1Deps.length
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
    `elabV2Module` on the root. -/
theorem elabV2ModulesAux_split {fuel : Nat} {rootMod : V2Module} :
    ∀ {globals : List GlobalInfo} {deps : List V2Module} {v1Mods : List SModule},
      elabV2ModulesAux fuel globals (deps ++ [rootMod]) = .ok v1Mods →
      ∃ v1Deps globalsDeps smRoot globalsEnd,
        elabDepModulesWithGlobals fuel globals deps = .ok (v1Deps, globalsDeps) ∧
        elabV2Module fuel globalsDeps rootMod = .ok (smRoot, globalsEnd) ∧
        v1Mods = v1Deps ++ [smRoot]
  | globals, [], v1Mods, h => by
      simp only [List.nil_append, elabV2ModulesAux] at h
      obtain ⟨⟨sm, g1⟩, hRoot, h1⟩ := except_bind_ok h
      simp only [bind, Except.bind, Except.ok.injEq] at h1
      exact ⟨[], globals, sm, g1, rfl, hRoot, by rw [← h1]; rfl⟩
  | globals, m :: ms, v1Mods, h => by
      simp only [List.cons_append, elabV2ModulesAux] at h
      obtain ⟨⟨sm, g1⟩, hM, h1⟩ := except_bind_ok h
      obtain ⟨rest, hRest, h2⟩ := except_bind_ok h1
      simp only [Except.ok.injEq] at h2
      obtain ⟨v1Deps, gDeps, smRoot, gEnd, hDeps, hRoot, hEq⟩ := elabV2ModulesAux_split hRest
      refine ⟨sm :: v1Deps, gDeps, smRoot, gEnd, ?_, hRoot, by rw [← h2, hEq]; rfl⟩
      simp only [elabDepModulesWithGlobals, hM, hDeps, bind, Except.bind]

/-- Skeleton validation of module lists ending in one module splits into the prefix and that module. -/
theorem checkV2ModsMatches_split {fuel : Nat} {m2 : V2Module} {m1 : SModule} :
    ∀ {env env2 : V2MetaEnv} {ms2 : List V2Module} {ms1 : List SModule},
      ms2.length = ms1.length →
      checkV2ModsMatches fuel env (ms2 ++ [m2]) (ms1 ++ [m1]) = .ok env2 →
      ∃ env1, checkV2ModsMatches fuel env ms2 ms1 = .ok env1 ∧
        checkV2ModMatches fuel env1 m2 m1 = .ok env2
  | env, env2, [], [], _, h => by
      simp only [List.nil_append, checkV2ModsMatches] at h
      obtain ⟨env1, hM, h1⟩ := except_bind_ok h
      simp only [Except.ok.injEq] at h1
      subst h1
      exact ⟨env, rfl, hM⟩
  | _, _, [], _ :: _, hLen, _ => by
      simp only [List.length_nil, List.length_cons] at hLen; exact absurd hLen.symm (Nat.succ_ne_zero _)
  | _, _, _ :: _, [], hLen, _ => by
      simp only [List.length_nil, List.length_cons] at hLen; exact absurd hLen (Nat.succ_ne_zero _)
  | env, env2, a2 :: ms2, a1 :: ms1, hLen, h => by
      simp only [List.cons_append, checkV2ModsMatches] at h
      obtain ⟨envA, hA, h1⟩ := except_bind_ok h
      obtain ⟨env1, hRest, hLast⟩ :=
        checkV2ModsMatches_split (by simp only [List.length_cons] at hLen; exact Nat.add_right_cancel hLen) h1
      exact ⟨env1, by simp only [checkV2ModsMatches, hA, hRest, bind, Except.bind], hLast⟩

/-- Kernel checking of a module list ending in one module splits into the prefix and that module. -/
theorem checkModList_split {fuel : Nat} {m : SModule} :
    ∀ {st st2 : CheckState} {ms : List SModule},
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


/-- When `checkV2CharModules` accepts `root`, the module graph loads as `deps ++ [rootMod]`,
    `checkDepsPrefix` accepts the dependencies, the root's import names resolve, and the batch
    elaborator, skeleton validator and kernel accept the root's declarations from the dependency
    state. Both completeness paths start here (`checkV2CharModules_coldPath`, and the warm path in
    `Feijoa.LSP.CompleteWarm`). -/
theorem checkV2CharModules_rootSteps {files : ModName → Option (List Char)} {root : ModName}
    {fuel : Nat} {r : CheckV2Report}
    (h : checkV2CharModules files root fuel = .ok r) :
    ∃ (deps : List V2Module) (rootMod : V2Module) (v1Deps : List SModule)
      (metaEnvDeps : V2MetaEnv) (globalsDeps : List GlobalInfo) (stDeps : CheckState),
      loadV2ModuleGraph (fuel + 64) files root = .ok (deps ++ [rootMod]) ∧
      rootMod.name = root ∧
      checkDepsPrefix fuel deps = .ok (v1Deps, metaEnvDeps, globalsDeps, stDeps) ∧
      checkImportSpecNames rootMod.name globalsDeps rootMod.effectiveImportSpecs = .ok () ∧
      ∃ sds globalsEnd metaEnvEnd stEnd,
        elabV2Decls fuel rootMod.name rootMod.effectiveImportSpecs globalsDeps rootMod.decls =
          .ok (sds, globalsEnd) ∧
        checkV2DeclsMatches (fuel + 512) rootMod.name rootMod.effectiveImportSpecs metaEnvDeps
          rootMod.decls sds = .ok metaEnvEnd ∧
        checkModDecls fuel rootMod.name (rootMod.effectiveImportSpecs.map (·.mod)) stDeps sds =
          .ok stEnd := by
  unfold checkV2CharModules at h
  obtain ⟨v2Mods, hLoadM, h1⟩ := except_bind_ok h
  have hLoad := except_mapError_ok hLoadM
  obtain ⟨v1Mods, hElabM, h2⟩ := except_bind_ok h1
  have hElab := except_mapError_ok hElabM
  obtain ⟨⟨env, rep⟩, hCertM, _⟩ := except_bind_ok h2
  have hCert := except_mapError_ok hCertM
  obtain ⟨deps, rootMod, _, hModsEq, hRootNm⟩ := loadV2ModuleGraph_split hLoad
  have hAllParse := (loadV2ModuleGraph_sound hLoad).2
  subst hModsEq
  obtain ⟨cs, _, hRootParse⟩ := hAllParse rootMod (List.mem_append_right _ (List.mem_singleton_self _))
  have hImps := parseV2Chars_impMods hRootParse
  obtain ⟨v1Deps, globalsDeps, smRoot, globalsEnd0, hElabDeps, hElabRoot, hV1Eq⟩ :=
    elabV2ModulesAux_split hElab
  subst hV1Eq
  have hLen := elabDepModulesWithGlobals_length hElabDeps
  unfold elabV2Module at hElabRoot
  obtain ⟨u, hNames, h3⟩ := except_bind_ok hElabRoot
  cases u
  obtain ⟨⟨sdecls, globalsEnd⟩, hDecls, h4⟩ := except_bind_ok h3
  simp only [Except.ok.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  unfold checkV2ValidatedModules at hCert
  obtain ⟨envAll, hValM, h5⟩ := except_bind_ok hCert
  have hVal := except_mapError_ok hValM
  obtain ⟨repAll, hChkM, _⟩ := except_bind_ok h5
  have hChk := except_mapError_ok hChkM
  obtain ⟨metaEnvDeps, hValDeps, hValRoot⟩ := checkV2ModsMatches_split hLen hVal
  unfold checkSModules at hChk
  obtain ⟨stAll, hModList, _⟩ := except_bind_ok hChk
  obtain ⟨stDeps, hChkDeps, hChkRoot⟩ := checkModList_split hModList
  unfold checkV2ModMatches at hValRoot
  simp only [modNameEq_true_iff.mpr rfl, decide_true, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] at hValRoot
  dsimp only at hChkRoot
  rw [← hImps] at hChkRoot
  refine ⟨deps, rootMod, v1Deps, metaEnvDeps, globalsDeps, stDeps, hLoad, hRootNm, ?_, hNames,
    sdecls, globalsEnd, _, _, hDecls, hValRoot, hChkRoot⟩
  simp only [checkDepsPrefix, hElabDeps, hValDeps, hChkDeps, Except.mapError, bind, Except.bind]

/-- **Batch acceptance gives every step of the server's cold path (issue #205):** when
    `checkV2CharModules` accepts `root`, the module graph loads as `deps ++ [rootMod]`,
    `checkDepsPrefix` accepts the dependencies, the root's import names resolve, and
    `checkDeclsIncremental` accepts every root declaration from the dependency state.
    `CLI.checkV2Files`, which `feijoa check` runs on `V2` sources by default (without
    `--cache-dir`, `--trust-cache` or `--v1-strict`), is `checkV2CharModules`. -/
theorem checkV2CharModules_coldPath {files : ModName → Option (List Char)} {root : ModName}
    {fuel : Nat} {r : CheckV2Report}
    (h : checkV2CharModules files root fuel = .ok r) :
    ∃ (deps : List V2Module) (rootMod : V2Module) (v1Deps : List SModule)
      (metaEnvDeps : V2MetaEnv) (globalsDeps : List GlobalInfo) (stDeps : CheckState),
      loadV2ModuleGraph (fuel + 64) files root = .ok (deps ++ [rootMod]) ∧
      rootMod.name = root ∧
      checkDepsPrefix fuel deps = .ok (v1Deps, metaEnvDeps, globalsDeps, stDeps) ∧
      checkImportSpecNames rootMod.name globalsDeps rootMod.effectiveImportSpecs = .ok () ∧
      ∃ cks globalsEnd metaEnvEnd stEnd,
        checkDeclsIncremental fuel rootMod.name rootMod.effectiveImportSpecs
          globalsDeps metaEnvDeps stDeps rootMod.decls [] = .allOk cks globalsEnd metaEnvEnd stEnd := by
  obtain ⟨deps, rootMod, v1Deps, metaEnvDeps, globalsDeps, stDeps, hLoad, hRootNm, hDeps, hNames,
    _, _, _, _, hElab, hVal, hChk⟩ := checkV2CharModules_rootSteps h
  obtain ⟨cks, hIncr⟩ := checkDeclsIncremental_complete [] hElab hVal hChk
  exact ⟨deps, rootMod, v1Deps, metaEnvDeps, globalsDeps, stDeps, hLoad, hRootNm, hDeps, hNames,
    cks, _, _, _, hIncr⟩


/-- Under `ModPrefixEntryInv`, a module-prefix cache hit returns the dependency state that a miss
    computes, so `resolveDepsPrefix` succeeds whenever `checkDepsPrefix` does. -/
theorem resolveDepsPrefix_complete {disk : WorkspaceDiskMap} {effFiles : ModulePath → Option String}
    {stOpen : ServerState} {depSources : List (ModName × String)} {deps : List V2Module}
    {v1Deps : List SModule} {metaEnvDeps : V2MetaEnv} {globalsDeps : List GlobalInfo}
    {stDeps : CheckState}
    (hCache : ∀ e ∈ stOpen.modPrefixCache, ModPrefixEntryInv e)
    (hParsed : DepSourcesParsed depSources deps)
    (hChk : checkDepsPrefix stOpen.fuel deps = .ok (v1Deps, metaEnvDeps, globalsDeps, stDeps)) :
    ∃ entry stAfter n,
      resolveDepsPrefix disk effFiles stOpen depSources deps = .ok (entry, stAfter, n) ∧
      entry.v1Deps = v1Deps ∧ entry.metaEnv = metaEnvDeps ∧ entry.globals = globalsDeps ∧
      entry.checkState = stDeps ∧
      stAfter.fuel = stOpen.fuel ∧ stAfter.declPrefixCache = stOpen.declPrefixCache := by
  unfold resolveDepsPrefix
  cases hFind : stOpen.modPrefixCache.find? (fun e => e.depSources == depSources && e.fuel == stOpen.fuel) with
  | some hit =>
      have hMem := List.mem_of_find?_eq_some hFind
      have hPred := List.find?_some hFind
      obtain ⟨hSrcB, hFuelB⟩ := Bool.and_eq_true _ _ |>.mp hPred
      obtain ⟨hHitParsed, hHitChk⟩ := hCache hit hMem
      rw [eq_of_beq hSrcB] at hHitParsed
      rw [depSourcesParsed_det hHitParsed hParsed, eq_of_beq hFuelB, hChk] at hHitChk
      simp only [Except.ok.injEq, Prod.mk.injEq] at hHitChk
      obtain ⟨h1, h2, h3, h4⟩ := hHitChk
      exact ⟨hit, stOpen, deps.length, rfl, h1.symm, h2.symm, h3.symm, h4.symm, rfl, rfl⟩
  | none =>
      simp only [hChk, bind, Except.bind]
      exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- When no declaration-prefix entry for the module holds a checkpoint, checking starts from the
    dependency state. -/
theorem lookupDeclPrefix_cold {st : ServerState} {depEntry : ModPrefixEntry}
    {depSources : List (ModName × String)} {rootMod : V2Module}
    (hCold : ∀ e ∈ st.declPrefixCache, modNameEq e.mod rootMod.name = true → e.checkpoints = []) :
    lookupDeclPrefix st depEntry depSources rootMod =
      ([], depEntry.globals, depEntry.metaEnv, depEntry.checkState) := by
  unfold lookupDeclPrefix
  dsimp only
  cases hFind : st.declPrefixCache.find? (fun e =>
      modNameEq e.mod rootMod.name && e.depSources == depSources && e.fuel == st.fuel &&
        decide (e.impMods = rootMod.imports.map Prod.snd) &&
      V2ImportSpecs.beqNoSpan e.impSpecs rootMod.effectiveImportSpecs) with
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
theorem analyzeDocument_checkedOk_complete_cold {disk : WorkspaceDiskMap} {st : ServerState}
    {uri : String} {version? : Option Nat} {text : String} {root : ModName} {r : CheckV2Report}
    (hInv : ServerStateInv st)
    (hCold : ∀ e ∈ st.declPrefixCache, modNameEq e.mod root = true → e.checkpoints = [])
    (hBatch : checkV2CharModules (filesToCharMap (effectiveFilesFor disk st uri version? text root))
      root st.fuel = .ok r) :
    (findSnapshot (analyzeDocument disk st uri version? text).1 uri).map (·.checkedOk) = some true := by
  obtain ⟨deps, rootMod, v1Deps, metaEnvDeps, globalsDeps, stDeps, hLoad, hRootNm, hDepsChk,
    hNames, cks, globalsEnd, metaEnvEnd, stEnd, hIncr⟩ := checkV2CharModules_coldPath hBatch
  subst hRootNm
  have hAllParse := (loadV2ModuleGraph_sound hLoad).2
  have hEffSelf : effectiveFilesFor disk st uri version? text rootMod.name (modNameToPath rootMod.name) = some text := by
    simp [effectiveFilesFor, buildEffectiveFiles]
  have hParse : parseV2Chars text.toList = .ok rootMod := by
    obtain ⟨cs, hMap, hP⟩ := hAllParse rootMod (List.mem_append_right _ (List.mem_singleton_self _))
    unfold filesToCharMap at hMap
    rw [hEffSelf] at hMap
    simp only [Option.map, Option.some.injEq] at hMap
    subst hMap
    exact hP
  have hDepsParsed := depSourcesParsed_of_all_parse
    (effFiles := effectiveFilesFor disk st uri version? text rootMod.name) deps
    (fun m hm => hAllParse m (List.mem_append_left _ hm))
  obtain ⟨entry, stAfter, n, hRes, hV1, hMeta, hGlob, hSt, hFuel, hDecl⟩ :=
    resolveDepsPrefix_complete (disk := disk)
      (effFiles := effectiveFilesFor disk st uri version? text rootMod.name)
      (stOpen := { st with openDocs := upsertOpenDoc st.openDocs ({ uri, version?, text, modName? := some rootMod.name } : OpenDoc) })
      hInv.modCacheOk hDepsParsed hDepsChk
  have hLDP : lookupDeclPrefix stAfter entry
      (deps.map fun dm => (dm.name, (effectiveFilesFor disk st uri version? text rootMod.name
        (modNameToPath dm.name)).getD "")) rootMod =
      ([], entry.globals, entry.metaEnv, entry.checkState) :=
    lookupDeclPrefix_cold (by rw [hDecl]; exact hCold)
  unfold analyzeDocument
  simp only [hParse]
  simp only [hLoad, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.reverse_reverse]
  simp only [hRes, hGlob, hNames, hLDP, List.length_nil, List.drop_zero, hFuel, hMeta, hSt, hIncr]
  simp [findSnapshot, upsertSnapshot]

end Feijoa.LSP
