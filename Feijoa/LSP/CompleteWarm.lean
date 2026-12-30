import Feijoa.LSP.Complete
import Feijoa.LSP.DeclSpan

/-!
# Warm Completeness of `feijoa lsp`'s Checked Verdict (`Feijoa.LSP.CompleteWarm`, Issue #416)

`Feijoa.LSP.Complete` proves that batch acceptance makes the server mark a cold document checked.
This file proves it for a document whose module has stored declaration checkpoints.

The server reuses a checkpoint whose declaration equals the new text's up to its span
(`matchDeclPrefix`), and keeps the span stored with it, so after an edit that moves a reused
declaration (a line added above it, a change of indentation) the server's check state differs from
batch's in the spans that `CheckedDecl.source` keeps. `Feijoa.LSP.DeclSpan` proves that
elaboration, validation and kernel checking ignore declaration spans, so the theorems here cover
moved declarations. Import-spec spans are covered too: `elabSurfaceDecl_specs_congr`
(`Feijoa.LSP.CheckpointElab`).

1. **Batch acceptance gives the server's warm steps (`[propext, Quot.sound]`):**
   `checkDeclsIncremental_warm_complete`: given stored checkpoints that pass the validator, the
   kernel and elaboration from the dependency state (what `DeclPrefixEntryInv` records), when the
   batch elaborator, validator and kernel accept `ds` from that state and a leading part `pre` of
   the checkpoints holds `ds.take pre.length` up to declaration spans, `checkDeclsIncremental`
   started from the end of `pre` accepts the rest of `ds` and ends in batch's globals, metadata
   environment and check state, the last up to the spans of checked declarations' sources
   (`eraseStateSpans`). Its statement names no `DeclPrefixEntry`, whose dependency sources are
   `String`s.
2. **Warm completeness of `analyzeDocument`:** `analyzeDocument_checkedOk_complete`, with no
   hypothesis on the stored checkpoints beyond `ServerStateInv`. It names the `String` server
   state, so it depends on `Classical.choice` and is not pinned (ADR-05). The cold theorem is its
   case with no stored checkpoints.
-/

namespace Feijoa.LSP
open Feijoa.Syntax Feijoa.Rules Feijoa.Frontend Feijoa.Frontend.Surface Feijoa.CLI

/-! ## 1. Splitting the Batch Steps at a Declaration -/

theorem elabSurfaceDecls_append_split {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec} :
    ∀ {g gEnd : List GlobalInfo} {ds1 ds2 : List SurfaceDecl} {sds : List CoreDecl},
      elabSurfaceDecls fuel curMod impSpecs g (ds1 ++ ds2) = .ok (sds, gEnd) →
      ∃ sds1 sds2 gMid,
        elabSurfaceDecls fuel curMod impSpecs g ds1 = .ok (sds1, gMid) ∧
        elabSurfaceDecls fuel curMod impSpecs gMid ds2 = .ok (sds2, gEnd) ∧
        sds = sds1 ++ sds2 ∧ ds1.length = sds1.length
  | g, _, [], _, sds, h => ⟨[], sds, g, rfl, h, rfl, rfl⟩
  | g, _, d :: ds1, ds2, sds, h => by
      simp only [List.cons_append, elabSurfaceDecls] at h
      obtain ⟨⟨sd, gi⟩, hD, h1⟩ := except_bind_ok h
      obtain ⟨⟨more, g'⟩, hRest, h2⟩ := except_bind_ok h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨s1, s2, gMid, h1', h2', rfl, hLen⟩ := elabSurfaceDecls_append_split hRest
      refine ⟨sd :: s1, s2, gMid, ?_, h2', rfl, by simp [hLen]⟩
      simp [elabSurfaceDecls, hD, h1', bind, Except.bind]

theorem checkSurfaceDeclsMatches_append_split {fuel : Nat} {curMod : ModName}
    {impSpecs : List SurfaceImportSpec} :
    ∀ {env envEnd : SurfaceMetaEnv} {ds1 ds2 : List SurfaceDecl} {s1 s2 : List CoreDecl},
      ds1.length = s1.length →
      checkSurfaceDeclsMatches fuel curMod impSpecs env (ds1 ++ ds2) (s1 ++ s2) = .ok envEnd →
      ∃ envMid, checkSurfaceDeclsMatches fuel curMod impSpecs env ds1 s1 = .ok envMid ∧
        checkSurfaceDeclsMatches fuel curMod impSpecs envMid ds2 s2 = .ok envEnd
  | env, _, [], _, [], _, _, h => ⟨env, rfl, h⟩
  | _, _, [], _, _ :: _, _, hLen, _ => by
      simp only [List.length_nil, List.length_cons] at hLen; exact absurd hLen.symm (Nat.succ_ne_zero _)
  | _, _, _ :: _, _, [], _, hLen, _ => by
      simp only [List.length_nil, List.length_cons] at hLen; exact absurd hLen (Nat.succ_ne_zero _)
  | _, _, d :: ds1, _, sd :: s1, _, hLen, h => by
      simp only [List.cons_append, checkSurfaceDeclsMatches] at h
      obtain ⟨u, hU, hRest⟩ := except_bind_ok h
      cases u
      obtain ⟨envMid, hA, hB⟩ :=
        checkSurfaceDeclsMatches_append_split (Nat.succ.inj hLen) hRest
      exact ⟨envMid, by simp [checkSurfaceDeclsMatches, hU, hA, bind, Except.bind], hB⟩

theorem checkModDecls_append_split {fuel : Nat} {curMod : ModName} {impMods : List ModName} :
    ∀ {st stEnd : CheckState} {s1 s2 : List CoreDecl},
      checkModDecls fuel curMod impMods st (s1 ++ s2) = .ok stEnd →
      ∃ stMid, checkModDecls fuel curMod impMods st s1 = .ok stMid ∧
        checkModDecls fuel curMod impMods stMid s2 = .ok stEnd
  | st, _, [], _, h => ⟨st, rfl, h⟩
  | _, _, sd :: s1, _, h => by
      simp only [List.cons_append, checkModDecls] at h
      obtain ⟨st1, hOne, hRest⟩ := except_bind_ok h
      obtain ⟨stMid, hA, hB⟩ := checkModDecls_append_split hRest
      exact ⟨stMid, by simp [checkModDecls, hOne, hA, bind, Except.bind], hB⟩

/-- A leading part of a checkpoint list satisfies `CheckpointsValid` up to its last checkpoint. -/
theorem checkpointsValid_prefix {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec} :
    ∀ {env0 envEnd : SurfaceMetaEnv} {st0 stEnd : CheckState} {pre rest : List DeclCheckpoint},
      CheckpointsValid fuel curMod impSpecs env0 st0 (pre ++ rest) envEnd stEnd →
      CheckpointsValid fuel curMod impSpecs env0 st0 pre
        (match pre.getLast? with | some ck => ck.metaEnvAfter | none => env0)
        (match pre.getLast? with | some ck => ck.checkStateAfter | none => st0)
  | _, _, _, _, [], _, _ => .nil
  | _, _, _, _, [_], _, .cons hV hM hC _ => .cons hV hM hC .nil
  | _, _, _, _, ck :: ck2 :: pre, _, .cons hV hM hC hRest => by
      have ih := checkpointsValid_prefix (pre := ck2 :: pre) hRest
      have hLast : (ck :: ck2 :: pre).getLast? = (ck2 :: pre).getLast? := rfl
      rw [hLast]
      exact .cons hV hM hC ih

/-! ## 2. The `String`-Free Core -/

/-- **Completeness of resuming from stored checkpoints (issues #416, #439):** let stored checkpoints
    `pre ++ rest` run from the state after the dependencies `(globalsDeps, metaEnvDeps, stDeps)`
    through the validator and kernel (`CheckpointsValid`) and through elaboration
    (`CheckpointsElab`), under import specs `ss` equal to `impSpecs` up to spans; `DeclPrefixEntryInv`
    gives both. Suppose the batch elaborator, verified validator and kernel accept `ds` from that
    state, and `pre` holds the first `pre.length` declarations of `ds` up to their spans. Then
    `checkDeclsIncremental`, started from the state stored at the end of `pre` on the remaining
    declarations, accepts them and ends in the globals and metadata environment that batch ends
    in, and in its check state up to the spans of checked declarations' sources. -/
theorem checkDeclsIncremental_warm_complete {fuel : Nat} {curMod : ModName}
    {ss impSpecs : List SurfaceImportSpec} {metaEnvDeps metaEnvCk metaEnvEnd : SurfaceMetaEnv}
    {globalsDeps globalsCk globalsEnd : List GlobalInfo} {stDeps stCk stEnd : CheckState}
    {ds : List SurfaceDecl} {sds : List CoreDecl} {pre rest : List DeclCheckpoint}
    (hCV : CheckpointsValid fuel curMod ss metaEnvDeps stDeps (pre ++ rest) metaEnvCk stCk)
    (hCE : CheckpointsElab fuel curMod ss globalsDeps (pre ++ rest) globalsCk)
    (hSpecs : ss.map SurfaceImportSpec.eraseSpan = impSpecs.map SurfaceImportSpec.eraseSpan)
    (hElab : elabSurfaceDecls fuel curMod impSpecs globalsDeps ds = .ok (sds, globalsEnd))
    (hVal : checkSurfaceDeclsMatches (fuel + 512) curMod impSpecs metaEnvDeps ds sds = .ok metaEnvEnd)
    (hChk : checkModDecls fuel curMod (impSpecs.map (·.mod)) stDeps sds = .ok stEnd)
    (hSame : pre.map (·.surfaceDecl.eraseSpan) = (ds.take pre.length).map SurfaceDecl.eraseSpan) :
    ∃ cks stEnd', checkDeclsIncremental fuel curMod impSpecs
      (match pre.getLast? with | some ck => ck.globalsAfter | none => globalsDeps)
      (match pre.getLast? with | some ck => ck.metaEnvAfter | none => metaEnvDeps)
      (match pre.getLast? with | some ck => ck.checkStateAfter | none => stDeps)
      (ds.drop pre.length) [] = .allOk cks globalsEnd metaEnvEnd stEnd' ∧
      eraseStateSpans stEnd' = eraseStateSpans stEnd := by
  have hCVpre := checkpointsValid_prefix (checkpointsValid_congr_specs hSpecs hCV)
  have hCEpre := checkpointsElab_prefix (checkpointsElab_congr_specs hSpecs hCE)
  obtain ⟨hPreVal, hPreChk⟩ := checkpointsValid_to_checks hCVpre
  have hPreElab := checkpointsElab_to_elab hCEpre
  have hSame' : (pre.map (·.surfaceDecl)).map SurfaceDecl.eraseSpan = (ds.take pre.length).map SurfaceDecl.eraseSpan := by
    rw [List.map_map]; exact hSame
  rw [← List.take_append_drop pre.length ds] at hElab hVal
  obtain ⟨s1, s2, gMid, hE1, hE2, hSds, hLen⟩ := elabSurfaceDecls_append_split hElab
  subst hSds
  -- The checkpoints' elaboration, moved to the new spans, is batch's on `ds.take pre.length`.
  obtain ⟨s1', hE1', hS1⟩ := elabSurfaceDecls_eraseSpans hSame' hPreElab
  rw [hE1] at hE1'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hE1'
  obtain ⟨rfl, hG⟩ := hE1'
  rw [hG] at hE2
  -- The stored metadata environment is batch's.
  obtain ⟨envMid, hCore, hSurface⟩ := checkSurfaceDeclsMatches_append_split hLen hVal
  have hCore' := checkSurfaceDeclsMatches_eraseSpans hSame' hS1 hPreVal
  rw [hCore] at hCore'
  simp only [Except.ok.injEq] at hCore'
  subst hCore'
  -- The stored check state is batch's up to spans, and the rest checks alike from it.
  obtain ⟨stMid, hC1, hC2⟩ := checkModDecls_append_split hChk
  obtain ⟨stMid', hC1', hMid⟩ := checkModDecls_eraseSpans rfl hS1 hPreChk
  rw [hC1] at hC1'
  simp only [Except.ok.injEq] at hC1'
  subst hC1'
  obtain ⟨stEnd', hC2', hEnd⟩ := checkModDecls_eraseSpans hMid.symm rfl hC2
  obtain ⟨cks, hI⟩ := checkDeclsIncremental_complete [] hE2 hSurface hC2'
  exact ⟨cks, stEnd', hI, hEnd.symm⟩

/-! ## 3. Warm Completeness of `analyzeDocument` -/

/-- What `lookupDeclPrefix` returns: the dependency state, or the checkpoints of a stored entry for
    the module, with the same dependency sources and fuel and import specs equal up to spans, that
    `matchDeclPrefix` keeps for the declarations. -/
theorem lookupDeclPrefix_cases (st : ServerState) (depEntry : ModPrefixEntry)
    (depSources : List (ModName × String)) (rootMod : SurfaceModule) :
    lookupDeclPrefix st depEntry depSources rootMod =
        ([], depEntry.globals, depEntry.metaEnv, depEntry.checkState) ∨
    ∃ hit ∈ st.declPrefixCache,
      modNameEq hit.mod rootMod.name = true ∧ hit.depSources = depSources ∧ hit.fuel = st.fuel ∧
      hit.impSpecs.map SurfaceImportSpec.eraseSpan =
        rootMod.effectiveImportSpecs.map SurfaceImportSpec.eraseSpan ∧
      lookupDeclPrefix st depEntry depSources rootMod =
        (matchDeclPrefix hit.checkpoints rootMod.decls,
         (match (matchDeclPrefix hit.checkpoints rootMod.decls).getLast? with
          | some ck => ck.globalsAfter | none => depEntry.globals),
         (match (matchDeclPrefix hit.checkpoints rootMod.decls).getLast? with
          | some ck => ck.metaEnvAfter | none => depEntry.metaEnv),
         (match (matchDeclPrefix hit.checkpoints rootMod.decls).getLast? with
          | some ck => ck.checkStateAfter | none => depEntry.checkState)) := by
  unfold lookupDeclPrefix
  dsimp only
  cases hFind : st.declPrefixCache.find? (fun e =>
      modNameEq e.mod rootMod.name && e.depSources == depSources && e.fuel == st.fuel &&
        decide (e.impMods = rootMod.imports.map Prod.snd) &&
      SurfaceImportSpecs.beqNoSpan e.impSpecs rootMod.effectiveImportSpecs) with
  | none => left; rfl
  | some hit =>
      right
      have hMem := List.mem_of_find?_eq_some hFind
      have hPred := List.find?_some hFind
      simp only [Bool.and_eq_true] at hPred
      obtain ⟨⟨⟨⟨hMod, hSrc⟩, hFuel⟩, _⟩, hSpecs⟩ := hPred
      refine ⟨hit, hMem, hMod, eq_of_beq hSrc, eq_of_beq hFuel, SurfaceImportSpecs.beqNoSpan_eq hSpecs, ?_⟩
      cases (matchDeclPrefix hit.checkpoints rootMod.decls).getLast? <;> rfl

/-- The checkpoints `matchDeclPrefix` keeps from `cks` for `ds` hold the leading declarations of
    `ds` up to their spans. -/
theorem matchDeclPrefix_eraseSpan :
    ∀ (cks : List DeclCheckpoint) (ds : List SurfaceDecl),
      (matchDeclPrefix cks ds).map (·.surfaceDecl.eraseSpan) =
        (ds.take (matchDeclPrefix cks ds).length).map SurfaceDecl.eraseSpan
  | [], _ => by simp [matchDeclPrefix]
  | _ :: _, [] => by simp [matchDeclPrefix]
  | ck :: cks, d :: ds => by
      unfold matchDeclPrefix
      cases hB : SurfaceDecl.beqNoSpan ck.surfaceDecl d with
      | false => simp
      | true =>
          simp only [↓reduceIte, List.map_cons, List.length_cons, List.take_succ_cons]
          rw [SurfaceDecl.beqNoSpan_eq hB, matchDeclPrefix_eraseSpan cks ds]

/-- **Warm completeness of `analyzeDocument` (issues #416, #439):** if the batch checker accepts
    `root` over the files the server would use (`effectiveFilesFor`, with the same fuel), then
    `analyzeDocument` marks `uri` checked. `ServerStateInv` makes the reused checkpoints agree with
    batch up to declaration spans, which checking ignores (`Feijoa.LSP.DeclSpan`). It generalizes
    the cold theorem `analyzeDocument_checkedOk_complete_cold`. -/
theorem analyzeDocument_checkedOk_complete {objects : List ElabMemo} {disk : WorkspaceDiskMap} {st : ServerState}
    {uri : String} {version? : Option Nat} {text : String} {root : ModName} {r : CheckSurfaceReport}
    (hObjects : ObjectsWritten objects) (hInv : ServerStateInv objects st)
    (hBatch : checkSurfaceCharModules (filesToCharMap (effectiveFilesFor disk st uri version? text root))
      root st.fuel = .ok r) :
    (findSnapshot (analyzeDocument disk st uri version? text).1 uri).map (·.checkedOk) = some true := by
  obtain ⟨deps, rootMod, coreDeps, metaEnvDeps, globalsDeps, stDeps, hLoad, hRootNm, hDepsChk,
    hNames, sds, globalsEnd, metaEnvEnd, stEnd, hElab, hVal, hChk⟩ := checkSurfaceCharModules_rootSteps hBatch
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
  have hTail : ∃ pre g m s cks stE,
      lookupDeclPrefix stAfter entry
        (deps.map fun dm => (dm.name, (effectiveFilesFor disk st uri version? text rootMod.name
          (modNameToPath dm.name)).getD "")) rootMod = (pre, g, m, s) ∧
      checkDeclsIncremental st.fuel rootMod.name rootMod.effectiveImportSpecs g m s
        (rootMod.decls.drop pre.length) [] = .allOk cks globalsEnd metaEnvEnd stE := by
    rcases lookupDeclPrefix_cases stAfter entry _ rootMod with
      hNone | ⟨hit, hMem, hMod, hSrc, hFuelHit, hSpecs, hEq⟩
    · obtain ⟨cks, hI⟩ := checkDeclsIncremental_complete [] hElab hVal hChk
      refine ⟨[], _, _, _, cks, stEnd, hNone, ?_⟩
      rw [hGlob, hMeta, hSt]
      exact hI
    · rw [hDecl] at hMem
      have hModEq : hit.mod = rootMod.name := modNameEq_true_iff.mp hMod
      have hFuelEq : hit.fuel = st.fuel := hFuelHit.trans hFuel
      obtain ⟨rest, hRest⟩ := matchDeclPrefix_prefix hit.checkpoints rootMod.decls
      obtain ⟨surfaceDeps0, coreDeps0, metaEnv0, stDeps0, envEnd0, stEnd0, gEnd0,
        hParsed0, hChk0, _, hCV, hCE⟩ := hInv.declCacheOk hit hMem
      rw [hSrc] at hParsed0
      rw [depSourcesParsed_det hParsed0 hDepsParsed, hFuelEq, checkDepsPrefix_faithful hObjects.faithful, hDepsChk] at hChk0
      simp only [Except.ok.injEq, Prod.mk.injEq] at hChk0
      obtain ⟨_, rfl, hGlobals0, rfl⟩ := hChk0
      rw [hFuelEq, hModEq, hRest] at hCV hCE
      rw [← hGlobals0] at hCE
      obtain ⟨cks, stE, hI, _⟩ := checkDeclsIncremental_warm_complete hCV hCE hSpecs hElab hVal hChk
        (matchDeclPrefix_eraseSpan hit.checkpoints rootMod.decls)
      refine ⟨_, _, _, _, cks, stE, hEq, ?_⟩
      rw [hGlob, hMeta, hSt]
      exact hI
  obtain ⟨pre, g, m, s, cks, stE, hLDP, hIncr⟩ := hTail
  unfold analyzeDocument
  simp only [hParse]
  simp only [hLoad, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.reverse_reverse]
  have hKnown := fun ds => checkDeclsKnown_lookup (ds := ds) hInvAfter hLDP
  rw [hFuel] at hKnown
  simp only [hRes, hGlob, hNames, hLDP, hFuel, hKnown, hIncr]
  simp [findSnapshot, upsertSnapshot]

end Feijoa.LSP
