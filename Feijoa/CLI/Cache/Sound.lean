import Feijoa.CLI.Json
import Feijoa.CLI.Cache.Defs
import Feijoa.Frontend.V2.PrettyV1Check.Sound

namespace Feijoa.CLI

open Feijoa.Frontend
open Feijoa.Frontend.V2

/-! ## 5. Formal Codec, Integrity & Trust-Boundary Specifications (#139) -/

private theorem mapM_eq_some {α : Type} {f : α → Option α} (hf : ∀ x, f x = some x) :
    ∀ (xs : List α), xs.mapM f = some xs
  | [] => rfl
  | x :: xs => by
      simp [List.mapM_cons, hf x, mapM_eq_some hf xs]

private theorem getField_head {k : String} {v : JsonVal} {rest : List (String × JsonVal)} :
    (JsonVal.obj ((k, v) :: rest)).getField? k = some v := by
  simp [JsonVal.getField?, List.find?]

private theorem getField_tail {k1 k2 : String} {v1 : JsonVal} {rest : List (String × JsonVal)}
    (hne : (k1 == k2) = false) :
    (JsonVal.obj ((k1, v1) :: rest)).getField? k2 = (JsonVal.obj rest).getField? k2 := by
  simp [JsonVal.getField?, List.find?, hne]

theorem CacheDeclSummary.fromJson?_toJson (d : CacheDeclSummary) :
    CacheDeclSummary.fromJson? d.toJson = some d := by
  cases d
  unfold CacheDeclSummary.toJson CacheDeclSummary.fromJson?
  have hStr : ∀ x : String, (JsonVal.asStr? ∘ JsonVal.str) x = some x := fun _ => rfl
  simp [JsonVal.getStr?, JsonVal.getArr?, JsonVal.getNat?,
    getField_head, getField_tail, JsonVal.asStr?, JsonVal.asArr?, JsonVal.asNat?,
    mapM_eq_some hStr]

/-- `CacheArtifact.fromJson?` is a left inverse to `CacheArtifact.toJson` (issue #139). -/
theorem CacheArtifact.fromJson?_toJson (a : CacheArtifact) :
    CacheArtifact.fromJson? a.toJson = some a := by
  cases a
  unfold CacheArtifact.toJson CacheArtifact.payloadFields CacheArtifact.fromJson?
  have hImp : ∀ kv : String × String,
      ((fun ij : JsonVal =>
          ((ij.getField? "module").bind JsonVal.asStr?).bind fun m =>
            ((ij.getField? "key").bind JsonVal.asStr?).bind fun k => some (m, k)) ∘
        fun x : String × String => JsonVal.obj [("module", .str x.1), ("key", .str x.2)]) kv = some kv := by
    intro ⟨m, k⟩
    simp [Function.comp, getField_head, getField_tail, JsonVal.asStr?]
  have hDecl : ∀ d : CacheDeclSummary,
      (CacheDeclSummary.fromJson? ∘ CacheDeclSummary.toJson) d = some d :=
    CacheDeclSummary.fromJson?_toJson
  simp [List.cons_append, List.nil_append, JsonVal.getStr?, JsonVal.getArr?, JsonVal.getNat?,
    getField_head, getField_tail, JsonVal.asStr?, JsonVal.asArr?, JsonVal.asNat?,
    mapM_eq_some hImp, mapM_eq_some hDecl]

private theorem wfList_map_str : ∀ (xs : List String), JsonVal.wfList (xs.map .str) = true
  | [] => rfl
  | _ :: xs => by rw [List.map_cons, JsonVal.wfList]; exact wfList_map_str xs

private theorem declSummary_toJson_wf (d : CacheDeclSummary) : d.toJson.wf = true := by
  unfold CacheDeclSummary.toJson
  simp [JsonVal.wf, JsonVal.wfFields, wfList_map_str]

private theorem wfList_map_decl :
    ∀ (ds : List CacheDeclSummary), JsonVal.wfList (ds.map CacheDeclSummary.toJson) = true
  | [] => rfl
  | d :: ds => by
      rw [List.map_cons, JsonVal.wfList, declSummary_toJson_wf d, Bool.true_and]
      exact wfList_map_decl ds

private theorem wfList_map_imp :
    ∀ (iks : List (String × String)),
      JsonVal.wfList (iks.map fun (m, k) => .obj [("module", .str m), ("key", .str k)]) = true
  | [] => rfl
  | (m, k) :: iks => by
      rw [List.map_cons, JsonVal.wfList]
      have hHead : (JsonVal.obj [("module", .str m), ("key", .str k)]).wf = true := by
        simp [JsonVal.wf, JsonVal.wfFields]
      rw [hHead, Bool.true_and]
      exact wfList_map_imp iks

private theorem CacheArtifact.toJson_wf (a : CacheArtifact) : a.toJson.wf = true := by
  unfold CacheArtifact.toJson CacheArtifact.payloadFields
  simp [JsonVal.wf, JsonVal.wfFields, wfList_map_imp, wfList_map_decl]

/-- Full string codec round-trip: `CacheArtifact.parse?` inverts `CacheArtifact.render`
    for every `CacheArtifact` (issue #139). -/
theorem CacheArtifact.parse?_render (a : CacheArtifact) :
    CacheArtifact.parse? a.render = some a := by
  unfold CacheArtifact.parse? CacheArtifact.render
  have hwf := CacheArtifact.toJson_wf a
  have hMin := minFuel_le_render_len a.toJson hwf
  have hLen : a.toJson.render.length = a.toJson.render.toList.length := rfl
  rw [parseJson_render a.toJson (max 131072 (a.toJson.render.length + 1)) hwf (by omega)]
  exact CacheArtifact.fromJson?_toJson a

/-- Every freshly constructed `CacheArtifact` from `buildCacheArtifacts` passes
    `artifactMismatch` (`= none`) against its matching `computeGraphKeys` entry (issue #139). -/
theorem artifactMismatch_buildCacheArtifacts (mode : String) (fuel : Nat) (checkerId : String)
    (files : ModulePath → Option String) (report : CheckV2Report)
    {art : CacheArtifact}
    (hMem : art ∈ buildCacheArtifacts mode fuel checkerId files report) :
    ∃ k ∈ computeGraphKeys mode fuel checkerId files report.v2Modules,
      k.modPath = art.moduleName ∧
      artifactMismatch mode fuel checkerId k art = none := by
  unfold buildCacheArtifacts at hMem
  rw [List.mem_filterMap] at hMem
  obtain ⟨k, hkMem, hkSome⟩ := hMem
  cases hFind : report.v1Report.modules.find? (fun m => modNameEq m.name k.mod) with
  | none => simp [hFind] at hkSome
  | some sm =>
      cases hChk : prettySModuleChecked sm with
      | error _ => simp [hFind, hChk] at hkSome
      | ok src =>
          simp only [hFind, hChk, Option.some.injEq] at hkSome
          subst hkSome
          refine ⟨k, hkMem, rfl, ?_⟩
          unfold artifactMismatch CacheArtifact.computePayloadHash CacheArtifact.payloadFields
          simp

/-- Every artifact `buildCacheArtifacts` builds stores a `v1Source` that `parseChars` reads back
    as the module this run checked under the artifact's own key, up to source positions
    (issue #150). A module whose printed `V1` does not parse back gets no artifact. -/
theorem buildCacheArtifacts_v1Source_roundTrip (mode : String) (fuel : Nat) (checkerId : String)
    (files : ModulePath → Option String) (report : CheckV2Report)
    {art : CacheArtifact}
    (hMem : art ∈ buildCacheArtifacts mode fuel checkerId files report) :
    ∃ k ∈ computeGraphKeys mode fuel checkerId files report.v2Modules,
      k.modPath = art.moduleName ∧
      ∃ sm ∈ report.v1Report.modules, modNameEq sm.name k.mod = true ∧
        ∃ m', parseChars art.v1Source.toList = .ok m' ∧ eraseModSpans m' = eraseModSpans sm := by
  unfold buildCacheArtifacts at hMem
  rw [List.mem_filterMap] at hMem
  obtain ⟨k, hkMem, hkSome⟩ := hMem
  cases hFind : report.v1Report.modules.find? (fun m => modNameEq m.name k.mod) with
  | none => simp [hFind] at hkSome
  | some sm =>
      cases hChk : prettySModuleChecked sm with
      | error _ => simp [hFind, hChk] at hkSome
      | ok src =>
          simp only [hFind, hChk, Option.some.injEq] at hkSome
          subst hkSome
          have hName := List.find?_some hFind
          exact ⟨k, hkMem, rfl, sm, List.mem_of_find?_eq_some hFind, hName,
            prettySModuleChecked_roundTrip hChk⟩

private def trustStep (hitMods : List ModulePath) (acc : List ModulePath) (k : ComputedModKey) :
    List ModulePath :=
  if hitMods.any (· == k.modPath) && k.importKeys.all (fun (m, _) => acc.any (· == m))
  then acc ++ [k.modPath] else acc

private theorem trustStep_subset {hitMods : List ModulePath} {x : ModulePath} :
    ∀ (ks : List ComputedModKey) (acc : List ModulePath),
      x ∈ acc → x ∈ ks.foldl (trustStep hitMods) acc
  | [], acc, hx => hx
  | k :: ks, acc, hx => by
      simp only [List.foldl_cons]
      apply trustStep_subset ks
      unfold trustStep
      split
      · exact List.mem_append_left _ hx
      · exact hx

private theorem trustFold_new_spec {hitMods : List ModulePath} {mp : ModulePath} :
    ∀ (ks : List ComputedModKey) (acc : List ModulePath),
      mp ∈ ks.foldl (trustStep hitMods) acc →
      mp ∈ acc ∨
        (mp ∈ hitMods ∧
          ∃ k ∈ ks, k.modPath = mp ∧
            ∀ imp ∈ k.importKeys, imp.1 ∈ ks.foldl (trustStep hitMods) acc)
  | [], acc, hMem => Or.inl hMem
  | k :: ks, acc, hMem => by
      simp only [List.foldl_cons] at hMem ⊢
      rcases trustFold_new_spec ks (trustStep hitMods acc k) hMem with hInStep | ⟨hHit, k', hk'Mem, hk'Mod, hk'Imps⟩
      · unfold trustStep at hInStep
        split at hInStep
        · rename_i hCond
          rcases List.mem_append.mp hInStep with hInAcc | hSing
          · exact Or.inl hInAcc
          · simp only [List.mem_singleton] at hSing
            subst hSing
            have hCond' := hCond
            simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq] at hCond'
            obtain ⟨⟨hm, hmMem, rfl⟩, hAllImps⟩ := hCond'
            refine Or.inr ⟨hmMem, k, List.mem_cons_self .., rfl, ?_⟩
            intro imp himp
            obtain ⟨m', hm'Acc, hm'Eq⟩ := hAllImps imp himp
            subst hm'Eq
            exact trustStep_subset ks _ (by
              unfold trustStep
              simp only [hCond, ↓reduceIte]
              exact List.mem_append_left _ hm'Acc)
        · exact Or.inl hInStep
      · exact Or.inr ⟨hHit, k', List.mem_cons_of_mem k hk'Mem, hk'Mod, hk'Imps⟩

/-- Trust-boundary invariant for `trustedModulePaths` (`feijoa check --trust-cache`):
    every trusted module path requires a valid 64-hex `checkerId`, is a verified cache hit in
    `res.hitMods`, and comes from a key in `res.keys` whose direct imports are all also in
    `trustedModulePaths checkerId res` (issue #139). -/
theorem trustedModulePaths_spec {checkerId : String} {res : CacheResolution} {mp : ModulePath}
    (hMem : mp ∈ trustedModulePaths checkerId res) :
    isCacheKey checkerId = true ∧
    mp ∈ res.hitMods ∧
    ∃ k ∈ res.keys, k.modPath = mp ∧
      ∀ imp ∈ k.importKeys, imp.1 ∈ trustedModulePaths checkerId res := by
  unfold trustedModulePaths at hMem ⊢
  by_cases hKey : isCacheKey checkerId = true
  · have hFoldEq :
        res.keys.foldl (fun acc k =>
          if res.hitMods.any (· == k.modPath) && k.importKeys.all (fun (m, _) => acc.any (· == m))
          then acc ++ [k.modPath] else acc) [] =
        res.keys.foldl (trustStep res.hitMods) [] := rfl
    simp only [hKey, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hMem ⊢
    rw [hFoldEq] at hMem ⊢
    rcases trustFold_new_spec res.keys [] hMem with hNil | ⟨hHit, k, hkMem, hkMod, hkImps⟩
    · cases hNil
    · exact ⟨trivial, hHit, k, hkMem, hkMod, hkImps⟩
  · have hKeyF : isCacheKey checkerId = false := Bool.eq_false_iff.mpr hKey
    simp [hKeyF] at hMem


end Feijoa.CLI
