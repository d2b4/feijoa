import Feijoa.LSP.Complete

/-!
# Warm Completeness of `feijoa lsp`'s Checked Verdict (`Feijoa.LSP.CompleteWarm`, Issue #416)

`Feijoa.LSP.Complete` proves that batch acceptance makes the server mark a cold document checked.
This file proves it for a document whose module has stored declaration checkpoints, when the
checkpoints the server reuses hold the new text's declarations exactly, spans included.

The spans matter because both elaborators take the declaration's span and the `SDecl` and the
kernel's `CheckedDecl` store it, so after a line shift above a reused declaration the server's state
differs from batch's in those spans, and no theorem says the elaborators ignore them. Import-spec
spans are covered: `elabV2Decl_specs_congr` (`Feijoa.LSP.CheckpointElab`).

1. **Batch acceptance gives the server's warm steps (`[propext, Quot.sound]`):**
   `checkDeclsIncremental_warm_complete`: given stored checkpoints that pass the validator, the
   kernel and elaboration from the dependency state (what `DeclPrefixEntryInv` records), when the
   batch elaborator, validator and kernel accept `ds` from that state and a leading part `pre` of
   the checkpoints holds `ds.take pre.length`, `checkDeclsIncremental` started from the end of `pre`
   accepts the rest of `ds` and ends in batch's globals, metadata environment and check state. Its
   statement names no `DeclPrefixEntry`, whose dependency sources are `String`s.
2. **Warm completeness of `analyzeDocument`:** `analyzeDocument_checkedOk_complete`. It names the
   `String` server state, so it depends on `Classical.choice` and is not pinned (ADR-05). The cold
   theorem is its case with no stored checkpoints.
-/

namespace Feijoa.LSP
open Feijoa.Syntax Feijoa.Rules Feijoa.Frontend Feijoa.Frontend.V2 Feijoa.CLI

/-! ## 1. Splitting the Batch Steps at a Declaration -/

theorem elabV2Decls_append_split {fuel : Nat} {curMod : ModName} {impSpecs : List V2ImportSpec} :
    ∀ {g gEnd : List GlobalInfo} {ds1 ds2 : List V2Decl} {sds : List SDecl},
      elabV2Decls fuel curMod impSpecs g (ds1 ++ ds2) = .ok (sds, gEnd) →
      ∃ sds1 sds2 gMid,
        elabV2Decls fuel curMod impSpecs g ds1 = .ok (sds1, gMid) ∧
        elabV2Decls fuel curMod impSpecs gMid ds2 = .ok (sds2, gEnd) ∧
        sds = sds1 ++ sds2 ∧ ds1.length = sds1.length
  | g, _, [], _, sds, h => ⟨[], sds, g, rfl, h, rfl, rfl⟩
  | g, _, d :: ds1, ds2, sds, h => by
      simp only [List.cons_append, elabV2Decls] at h
      obtain ⟨⟨sd, gi⟩, hD, h1⟩ := except_bind_ok h
      obtain ⟨⟨more, g'⟩, hRest, h2⟩ := except_bind_ok h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨s1, s2, gMid, h1', h2', rfl, hLen⟩ := elabV2Decls_append_split hRest
      refine ⟨sd :: s1, s2, gMid, ?_, h2', rfl, by simp [hLen]⟩
      simp [elabV2Decls, hD, h1', bind, Except.bind]

theorem checkV2DeclsMatches_append_split {fuel : Nat} {curMod : ModName}
    {impSpecs : List V2ImportSpec} :
    ∀ {env envEnd : V2MetaEnv} {ds1 ds2 : List V2Decl} {s1 s2 : List SDecl},
      ds1.length = s1.length →
      checkV2DeclsMatches fuel curMod impSpecs env (ds1 ++ ds2) (s1 ++ s2) = .ok envEnd →
      ∃ envMid, checkV2DeclsMatches fuel curMod impSpecs env ds1 s1 = .ok envMid ∧
        checkV2DeclsMatches fuel curMod impSpecs envMid ds2 s2 = .ok envEnd
  | env, _, [], _, [], _, _, h => ⟨env, rfl, h⟩
  | _, _, [], _, _ :: _, _, hLen, _ => by
      simp only [List.length_nil, List.length_cons] at hLen; exact absurd hLen.symm (Nat.succ_ne_zero _)
  | _, _, _ :: _, _, [], _, hLen, _ => by
      simp only [List.length_nil, List.length_cons] at hLen; exact absurd hLen (Nat.succ_ne_zero _)
  | _, _, d :: ds1, _, sd :: s1, _, hLen, h => by
      simp only [List.cons_append, checkV2DeclsMatches] at h
      obtain ⟨u, hU, hRest⟩ := except_bind_ok h
      cases u
      obtain ⟨envMid, hA, hB⟩ :=
        checkV2DeclsMatches_append_split (Nat.succ.inj hLen) hRest
      exact ⟨envMid, by simp [checkV2DeclsMatches, hU, hA, bind, Except.bind], hB⟩

theorem checkModDecls_append_split {fuel : Nat} {curMod : ModName} {impMods : List ModName} :
    ∀ {st stEnd : CheckState} {s1 s2 : List SDecl},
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
theorem checkpointsValid_prefix {fuel : Nat} {curMod : ModName} {impSpecs : List V2ImportSpec} :
    ∀ {env0 envEnd : V2MetaEnv} {st0 stEnd : CheckState} {pre rest : List DeclCheckpoint},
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

/-- **Completeness of resuming from stored checkpoints (issue #416):** let stored checkpoints
    `pre ++ rest` run from the state after the dependencies `(globalsDeps, metaEnvDeps, stDeps)`
    through the validator and kernel (`CheckpointsValid`) and through elaboration
    (`CheckpointsElab`), under import specs `ss` equal to `impSpecs` up to spans; `DeclPrefixEntryInv`
    gives both. Suppose the batch elaborator, skeleton validator and kernel accept `ds` from that
    state, and `pre` holds the first `pre.length` declarations of `ds` exactly. Then
    `checkDeclsIncremental`, started from the state stored at the end of `pre` on the remaining
    declarations, accepts them and ends in the globals, metadata environment and check state that
    batch ends in. -/
theorem checkDeclsIncremental_warm_complete {fuel : Nat} {curMod : ModName}
    {ss impSpecs : List V2ImportSpec} {metaEnvDeps metaEnvCk metaEnvEnd : V2MetaEnv}
    {globalsDeps globalsCk globalsEnd : List GlobalInfo} {stDeps stCk stEnd : CheckState}
    {ds : List V2Decl} {sds : List SDecl} {pre rest : List DeclCheckpoint}
    (hCV : CheckpointsValid fuel curMod ss metaEnvDeps stDeps (pre ++ rest) metaEnvCk stCk)
    (hCE : CheckpointsElab fuel curMod ss globalsDeps (pre ++ rest) globalsCk)
    (hSpecs : ss.map V2ImportSpec.eraseSpan = impSpecs.map V2ImportSpec.eraseSpan)
    (hElab : elabV2Decls fuel curMod impSpecs globalsDeps ds = .ok (sds, globalsEnd))
    (hVal : checkV2DeclsMatches (fuel + 512) curMod impSpecs metaEnvDeps ds sds = .ok metaEnvEnd)
    (hChk : checkModDecls fuel curMod (impSpecs.map (·.mod)) stDeps sds = .ok stEnd)
    (hSame : pre.map (·.v2Decl) = ds.take pre.length) :
    ∃ cks, checkDeclsIncremental fuel curMod impSpecs
      (match pre.getLast? with | some ck => ck.globalsAfter | none => globalsDeps)
      (match pre.getLast? with | some ck => ck.metaEnvAfter | none => metaEnvDeps)
      (match pre.getLast? with | some ck => ck.checkStateAfter | none => stDeps)
      (ds.drop pre.length) [] = .allOk cks globalsEnd metaEnvEnd stEnd := by
  have hCVpre := checkpointsValid_prefix (checkpointsValid_congr_specs hSpecs hCV)
  have hCEpre := checkpointsElab_prefix (checkpointsElab_congr_specs hSpecs hCE)
  obtain ⟨hPreVal, hPreChk⟩ := checkpointsValid_to_checks hCVpre
  have hPreElab := checkpointsElab_to_elab hCEpre
  rw [hSame] at hPreVal hPreElab
  rw [← List.take_append_drop pre.length ds] at hElab hVal
  obtain ⟨s1, s2, gMid, hE1, hE2, hSds, hLen⟩ := elabV2Decls_append_split hElab
  rw [hPreElab] at hE1
  simp only [Except.ok.injEq, Prod.mk.injEq] at hE1
  obtain ⟨rfl, rfl⟩ := hE1
  subst hSds
  obtain ⟨envMid, hV1, hV2⟩ := checkV2DeclsMatches_append_split hLen hVal
  rw [hPreVal] at hV1
  simp only [Except.ok.injEq] at hV1
  subst hV1
  obtain ⟨stMid, hC1, hC2⟩ := checkModDecls_append_split hChk
  rw [hPreChk] at hC1
  simp only [Except.ok.injEq] at hC1
  subst hC1
  exact checkDeclsIncremental_complete [] hE2 hV2 hC2

/-! ## 3. Warm Completeness of `analyzeDocument` -/

/-- What `lookupDeclPrefix` returns: the dependency state, or the checkpoints of a stored entry for
    the module, with the same dependency sources and fuel and import specs equal up to spans, that
    `matchDeclPrefix` keeps for the declarations. -/
theorem lookupDeclPrefix_cases (st : ServerState) (depEntry : ModPrefixEntry)
    (depSources : List (ModName × String)) (rootMod : V2Module) :
    lookupDeclPrefix st depEntry depSources rootMod =
        ([], depEntry.globals, depEntry.metaEnv, depEntry.checkState) ∨
    ∃ hit ∈ st.declPrefixCache,
      modNameEq hit.mod rootMod.name = true ∧ hit.depSources = depSources ∧ hit.fuel = st.fuel ∧
      hit.impSpecs.map V2ImportSpec.eraseSpan =
        rootMod.effectiveImportSpecs.map V2ImportSpec.eraseSpan ∧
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
      V2ImportSpecs.beqNoSpan e.impSpecs rootMod.effectiveImportSpecs) with
  | none => left; rfl
  | some hit =>
      right
      have hMem := List.mem_of_find?_eq_some hFind
      have hPred := List.find?_some hFind
      simp only [Bool.and_eq_true] at hPred
      obtain ⟨⟨⟨⟨hMod, hSrc⟩, hFuel⟩, _⟩, hSpecs⟩ := hPred
      refine ⟨hit, hMem, hMod, eq_of_beq hSrc, eq_of_beq hFuel, V2ImportSpecs.beqNoSpan_eq hSpecs, ?_⟩
      cases (matchDeclPrefix hit.checkpoints rootMod.decls).getLast? <;> rfl

/-- The checkpoints `matchDeclPrefix` keeps from `cks` for `ds` hold the leading declarations of
    `ds` exactly, spans included. It holds when `cks` is empty (a cold module), and when each kept
    declaration starts at the line and column it had when its checkpoint was created: reuse stores
    the old checkpoint unchanged, so its span is not refreshed. In particular it holds when the
    text before the last kept declaration has not changed since those declarations were first
    checked. A column shift of a kept declaration, or any check after an edit that moved one (such
    as a comment line added above it), falls outside it until the declaration is checked again. -/
def ReusedDeclsExact (cks : List DeclCheckpoint) (ds : List V2Decl) : Prop :=
  (matchDeclPrefix cks ds).map (·.v2Decl) = ds.take (matchDeclPrefix cks ds).length

/-- **Warm completeness of `analyzeDocument` (issue #416):** if the batch checker accepts `root`
    over the files the server would use (`effectiveFilesFor`, with the same fuel), and every stored
    declaration-prefix entry for `root` keeps only checkpoints that hold the new text's
    declarations exactly (`ReusedDeclsExact`), then `analyzeDocument` marks `uri` checked.
    `ServerStateInv` makes the reused checkpoints agree with batch. With no stored checkpoints the
    hypothesis holds trivially, which is the cold theorem `analyzeDocument_checkedOk_complete_cold`. -/
theorem analyzeDocument_checkedOk_complete {disk : WorkspaceDiskMap} {st : ServerState}
    {uri : String} {version? : Option Nat} {text : String} {root : ModName} {r : CheckV2Report}
    (hInv : ServerStateInv st)
    (hExact : ∀ e ∈ st.declPrefixCache, modNameEq e.mod root = true →
      ∀ rootMod, parseV2Chars text.toList = .ok rootMod → ReusedDeclsExact e.checkpoints rootMod.decls)
    (hBatch : checkV2CharModules (filesToCharMap (effectiveFilesFor disk st uri version? text root))
      root st.fuel = .ok r) :
    (findSnapshot (analyzeDocument disk st uri version? text).1 uri).map (·.checkedOk) = some true := by
  obtain ⟨deps, rootMod, v1Deps, metaEnvDeps, globalsDeps, stDeps, hLoad, hRootNm, hDepsChk,
    hNames, sds, globalsEnd, metaEnvEnd, stEnd, hElab, hVal, hChk⟩ := checkV2CharModules_rootSteps hBatch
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
  have hTail : ∃ pre g m s cks,
      lookupDeclPrefix stAfter entry
        (deps.map fun dm => (dm.name, (effectiveFilesFor disk st uri version? text rootMod.name
          (modNameToPath dm.name)).getD "")) rootMod = (pre, g, m, s) ∧
      checkDeclsIncremental st.fuel rootMod.name rootMod.effectiveImportSpecs g m s
        (rootMod.decls.drop pre.length) [] = .allOk cks globalsEnd metaEnvEnd stEnd := by
    rcases lookupDeclPrefix_cases stAfter entry _ rootMod with
      hNone | ⟨hit, hMem, hMod, hSrc, hFuelHit, hSpecs, hEq⟩
    · obtain ⟨cks, hI⟩ := checkDeclsIncremental_complete [] hElab hVal hChk
      refine ⟨[], _, _, _, cks, hNone, ?_⟩
      rw [hGlob, hMeta, hSt]
      exact hI
    · rw [hDecl] at hMem
      have hModEq : hit.mod = rootMod.name := modNameEq_true_iff.mp hMod
      have hFuelEq : hit.fuel = st.fuel := hFuelHit.trans hFuel
      obtain ⟨rest, hRest⟩ := matchDeclPrefix_prefix hit.checkpoints rootMod.decls
      obtain ⟨v2Deps0, v1Deps0, metaEnv0, globals0, stDeps0, envEnd0, stEnd0, gEnd0,
        hParsed0, hChk0, _, hCV, hCE⟩ := hInv.declCacheOk hit hMem
      rw [hSrc] at hParsed0
      rw [depSourcesParsed_det hParsed0 hDepsParsed, hFuelEq, hDepsChk] at hChk0
      simp only [Except.ok.injEq, Prod.mk.injEq] at hChk0
      obtain ⟨_, rfl, rfl, rfl⟩ := hChk0
      rw [hFuelEq, hModEq, hRest] at hCV hCE
      obtain ⟨cks, hI⟩ := checkDeclsIncremental_warm_complete hCV hCE hSpecs hElab hVal hChk
        (hExact hit hMem hMod rootMod hParse)
      refine ⟨_, _, _, _, cks, hEq, ?_⟩
      rw [hGlob, hMeta, hSt]
      exact hI
  obtain ⟨pre, g, m, s, cks, hLDP, hIncr⟩ := hTail
  unfold analyzeDocument
  simp only [hParse]
  simp only [hLoad, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.reverse_reverse]
  simp only [hRes, hGlob, hNames, hLDP, hFuel, hIncr]
  simp [findSnapshot, upsertSnapshot]

end Feijoa.LSP
