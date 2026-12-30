import Feijoa.LSP.BeqSound
import Feijoa.LSP.Server

/-!
# What Elaboration Gave Each Declaration Checkpoint (`Feijoa.LSP.CheckpointElab`, Issue #416)

A `DeclCheckpoint` stores the `CoreDecl` and the globals that elaborating its declaration produced.
`Feijoa.LSP.Sound` checks the validator and kernel steps of stored checkpoints
(`CheckpointsValid`); this file states the elaboration step, so that the warm-path completeness
proof (`Feijoa.LSP.CompleteWarm`) can show a reused checkpoint holds what batch elaboration of the
same declaration gives.

- `elabSurfaceDecl_specs_congr`: a successful `elabSurfaceDecl` depends on the import specs only up to
  spans. `elabSurfaceDeclDrained` passes the specs to the elaborator with their spans erased, so this
  follows by unfolding the top-level definitions.
- `CheckpointsElab`: each checkpoint's `coreDecl` and `globalsAfter` are what `elabSurfaceDecl` gives for
  its `surfaceDecl` from the globals the previous checkpoint ends in.
- `checkDeclsIncremental_elab`: the checkpoints `checkDeclsIncremental` returns satisfy it.
- `elabSurfaceDecl_respan`: a successful `elabSurfaceDecl` depends on the declaration's span only in the
  `CoreDecl`'s own span field.
- `checkDeclsKnown_eq`: after an import changed but shows the same entries, the server takes the
  elaborations of the module's declarations from its last check, and the outcome is the one that
  elaborating them again gives.
-/

namespace Feijoa.LSP

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

/-! ## 1. Import Specs Up to Spans -/

theorem resolveStructMetaParentsSpecs_eraseSpan (env : SurfaceMetaEnv) (curMod : ModName)
    (specs : List SurfaceImportSpec) (sm : SurfaceStructMeta) :
    resolveStructMetaParentsSpecs env curMod (specs.map SurfaceImportSpec.eraseSpan) sm =
      resolveStructMetaParentsSpecs env curMod specs sm := by
  unfold resolveStructMetaParentsSpecs
  congr 1
  apply List.map_congr_left
  intro p _
  unfold resolveStructParentModSpecs
  cases p.parentMod? with
  | some _ => rfl
  | none => simp [resolveMetaUnqual_eraseSpan]

theorem resolveStructMetaParentsSpecs_congr {env : SurfaceMetaEnv} {curMod : ModName}
    {ss1 ss2 : List SurfaceImportSpec}
    (hSpecs : ss1.map SurfaceImportSpec.eraseSpan = ss2.map SurfaceImportSpec.eraseSpan)
    (sm : SurfaceStructMeta) :
    resolveStructMetaParentsSpecs env curMod ss1 sm =
      resolveStructMetaParentsSpecs env curMod ss2 sm := by
  rw [← resolveStructMetaParentsSpecs_eraseSpan env curMod ss1 sm,
      ← resolveStructMetaParentsSpecs_eraseSpan env curMod ss2 sm, hSpecs]

theorem impSpecs_mods_of_eraseSpan {ss1 ss2 : List SurfaceImportSpec}
    (h : ss1.map SurfaceImportSpec.eraseSpan = ss2.map SurfaceImportSpec.eraseSpan) :
    ss1.map (·.mod) = ss2.map (·.mod) := by
  have h1 : (ss1.map SurfaceImportSpec.eraseSpan).map (·.mod) = ss1.map (·.mod) := by
    simp [List.map_map, Function.comp_def, SurfaceImportSpec.eraseSpan]
  have h2 : (ss2.map SurfaceImportSpec.eraseSpan).map (·.mod) = ss2.map (·.mod) := by
    simp [List.map_map, Function.comp_def, SurfaceImportSpec.eraseSpan]
  rw [← h1, ← h2, h]

private theorem eraseSpan_map_idem (ss : List SurfaceImportSpec) :
    (ss.map SurfaceImportSpec.eraseSpan).map SurfaceImportSpec.eraseSpan = ss.map SurfaceImportSpec.eraseSpan := by
  simp [List.map_map, Function.comp_def, SurfaceImportSpec.eraseSpan]

theorem elabSurfaceDeclDrained_specs_congr {fuel : Nat} {mod : ModName} {ss1 ss2 : List SurfaceImportSpec}
    (h : ss1.map SurfaceImportSpec.eraseSpan = ss2.map SurfaceImportSpec.eraseSpan)
    (globals : List GlobalInfo) (d : SurfaceDecl) (allowHoles eager annotate : Bool) :
    elabSurfaceDeclDrained fuel mod ss1 globals d allowHoles eager annotate =
      elabSurfaceDeclDrained fuel mod ss2 globals d allowHoles eager annotate := by
  have hMods := impSpecs_mods_of_eraseSpan h
  unfold elabSurfaceDeclDrained
  rw [hMods, h]

theorem elabSurfaceDeclCore_specs_congr {fuel : Nat} {mod : ModName} {ss1 ss2 : List SurfaceImportSpec}
    (h : ss1.map SurfaceImportSpec.eraseSpan = ss2.map SurfaceImportSpec.eraseSpan)
    (globals : List GlobalInfo) (d : SurfaceDecl) (eager : Bool) :
    elabSurfaceDeclCore fuel mod ss1 globals d eager = elabSurfaceDeclCore fuel mod ss2 globals d eager := by
  have hMods := impSpecs_mods_of_eraseSpan h
  have hR : ∀ env, resolveStructMetaParentsSpecs env mod ss1 = resolveStructMetaParentsSpecs env mod ss2 :=
    fun _ => funext (resolveStructMetaParentsSpecs_congr h)
  have hEmit : emitSurfaceDecl fuel mod ss1 globals d = emitSurfaceDecl fuel mod ss2 globals d := by
    funext r
    unfold emitSurfaceDecl surfaceDeclGlobalInfo
    rw [hMods, hR]
  unfold elabSurfaceDeclCore
  simp only [elabSurfaceDeclDrained_specs_congr h, hEmit]

/-- A successful `elabSurfaceDecl` depends on the import specs only up to spans. -/
theorem elabSurfaceDecl_specs_congr {fuel : Nat} {mod : ModName} {ss1 ss2 : List SurfaceImportSpec}
    {globals : List GlobalInfo} {d : SurfaceDecl} {r : CoreDecl × GlobalInfo}
    (h : ss1.map SurfaceImportSpec.eraseSpan = ss2.map SurfaceImportSpec.eraseSpan)
    (hOk : elabSurfaceDecl fuel mod ss1 globals d = .ok r) :
    elabSurfaceDecl fuel mod ss2 globals d = .ok r := by
  unfold elabSurfaceDecl at hOk ⊢
  have hCore : (fun eager => elabSurfaceDeclCore fuel mod ss1 globals d.eraseSpan eager) =
      (fun eager => elabSurfaceDeclCore fuel mod ss2 globals d.eraseSpan eager) :=
    funext fun eager => elabSurfaceDeclCore_specs_congr h globals d.eraseSpan eager
  rw [hCore] at hOk
  cases hRun : elabWithSameHeadFallback
      (fun eager => elabSurfaceDeclCore fuel mod ss2 globals d.eraseSpan eager) with
  | error e => rw [hRun] at hOk; cases hOk
  | ok v => rw [hRun] at hOk; exact hOk

/-! ## 2. `CheckpointsElab` -/

/-- Each checkpoint's `coreDecl` and `globalsAfter` are what `elabSurfaceDecl` gives for its `surfaceDecl`
    from the globals the previous checkpoint ends in; the list runs from `g0` to `gEnd`. -/
inductive CheckpointsElab (fuel : Nat) (curMod : ModName) (impSpecs : List SurfaceImportSpec) :
    List GlobalInfo → List DeclCheckpoint → List GlobalInfo → Prop where
  | nil {g} : CheckpointsElab fuel curMod impSpecs g [] g
  | cons {g ck cks gEnd} (gi : GlobalInfo) :
      elabSurfaceDecl fuel curMod impSpecs g ck.surfaceDecl = .ok (ck.coreDecl, gi) →
      ck.globalsAfter = gi :: g →
      CheckpointsElab fuel curMod impSpecs ck.globalsAfter cks gEnd →
      CheckpointsElab fuel curMod impSpecs g (ck :: cks) gEnd

theorem checkpointsElab_append {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec} :
    ∀ {g0 g1 g2 : List GlobalInfo} {cks1 cks2 : List DeclCheckpoint},
      CheckpointsElab fuel curMod impSpecs g0 cks1 g1 →
      CheckpointsElab fuel curMod impSpecs g1 cks2 g2 →
      CheckpointsElab fuel curMod impSpecs g0 (cks1 ++ cks2) g2
  | _, _, _, [], _, .nil, h2 => h2
  | _, _, _, _ :: _, _, .cons gi hE hG hRest, h2 => .cons gi hE hG (checkpointsElab_append hRest h2)

theorem checkpointsElab_congr_specs {fuel : Nat} {curMod : ModName} {ss1 ss2 : List SurfaceImportSpec}
    (hSpecs : ss1.map SurfaceImportSpec.eraseSpan = ss2.map SurfaceImportSpec.eraseSpan) :
    ∀ {g0 gEnd : List GlobalInfo} {cks : List DeclCheckpoint},
      CheckpointsElab fuel curMod ss1 g0 cks gEnd →
      CheckpointsElab fuel curMod ss2 g0 cks gEnd
  | _, _, [], .nil => .nil
  | _, _, _ :: _, .cons gi hE hG hRest =>
      .cons gi (elabSurfaceDecl_specs_congr hSpecs hE) hG (checkpointsElab_congr_specs hSpecs hRest)

/-- A leading part of a checkpoint list satisfies `CheckpointsElab` up to its last checkpoint. -/
theorem checkpointsElab_prefix {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec} :
    ∀ {g0 gEnd : List GlobalInfo} {pre rest : List DeclCheckpoint},
      CheckpointsElab fuel curMod impSpecs g0 (pre ++ rest) gEnd →
      CheckpointsElab fuel curMod impSpecs g0 pre
        (match pre.getLast? with | some ck => ck.globalsAfter | none => g0)
  | _, _, [], _, _ => .nil
  | _, _, [ck], _, .cons gi hE hG _ => .cons gi hE hG .nil
  | _, _, ck :: ck2 :: pre, _, .cons gi hE hG hRest => by
      have ih := checkpointsElab_prefix (pre := ck2 :: pre) hRest
      have hLast : (ck :: ck2 :: pre).getLast? = (ck2 :: pre).getLast? := rfl
      rw [hLast]
      exact .cons gi hE hG ih

/-- Checkpoints satisfying `CheckpointsElab` are a run of `elabSurfaceDecls` on their declarations. -/
theorem checkpointsElab_to_elab {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec} :
    ∀ {g0 gEnd : List GlobalInfo} {cks : List DeclCheckpoint},
      CheckpointsElab fuel curMod impSpecs g0 cks gEnd →
      elabSurfaceDecls fuel curMod impSpecs g0 (cks.map (·.surfaceDecl)) = .ok (cks.map (·.coreDecl), gEnd)
  | _, _, [], .nil => rfl
  | _, _, _ :: _, .cons gi hE hG hRest => by
      have ih := checkpointsElab_to_elab hRest
      rw [hG] at ih
      simp [elabSurfaceDecls, hE, ih, bind, Except.bind]

/-- `matchDeclPrefix` returns a leading part of the stored checkpoints. -/
theorem matchDeclPrefix_prefix :
    ∀ (cks : List DeclCheckpoint) (ds : List SurfaceDecl), ∃ rest, cks = matchDeclPrefix cks ds ++ rest
  | [], _ => ⟨[], rfl⟩
  | ck :: cks, [] => ⟨ck :: cks, rfl⟩
  | ck :: cks, d :: ds => by
      unfold matchDeclPrefix
      cases SurfaceDecl.beqNoSpan ck.surfaceDecl d with
      | false => exact ⟨ck :: cks, rfl⟩
      | true =>
          obtain ⟨rest, hRest⟩ := matchDeclPrefix_prefix cks ds
          exact ⟨rest, by simp only [↓reduceIte, List.cons_append]; rw [← hRest]⟩

/-- The checkpoints `checkDeclsIncremental` returns, on either outcome, satisfy
    `CheckpointsElab` from the globals the accumulated checkpoints started at. -/
theorem checkDeclsIncremental_elab (fuel : Nat) (curMod : ModName) (impSpecs : List SurfaceImportSpec) :
    ∀ (g0 globals : List GlobalInfo) (metaEnv : SurfaceMetaEnv) (st : CheckState)
      (tailDecls : List SurfaceDecl) (revCks : List DeclCheckpoint),
      CheckpointsElab fuel curMod impSpecs g0 revCks.reverse globals →
      match checkDeclsIncremental fuel curMod impSpecs globals metaEnv st tailDecls revCks with
      | .allOk outCks globalsEnd _ _ => CheckpointsElab fuel curMod impSpecs g0 outCks globalsEnd
      | .failed okPrefixCks globalsAtFail _ _ _ =>
          CheckpointsElab fuel curMod impSpecs g0 okPrefixCks globalsAtFail
  | g0, globals, metaEnv, st, [], revCks, hAcc => by
      simp only [checkDeclsIncremental]
      exact hAcc
  | g0, globals, metaEnv, st, d :: rest, revCks, hAcc => by
      unfold checkDeclsIncremental
      cases hElab : elabSurfaceDecl fuel curMod impSpecs globals d with
      | error e => exact hAcc
      | ok pair =>
          rcases pair with ⟨sd, gi⟩
          dsimp only
          cases checkSurfaceDeclMatches (fuel + 512) metaEnv curMod impSpecs d sd with
          | error ve => exact hAcc
          | ok u =>
              cases u
              dsimp only
              cases checkOneDecl fuel curMod (impSpecs.map (·.mod)) st sd with
              | error fe => exact hAcc
              | ok st1 =>
                  dsimp only
                  apply checkDeclsIncremental_elab
                  rw [List.reverse_cons]
                  exact checkpointsElab_append hAcc (.cons gi hElab rfl .nil)

/-! ## 3. Elaborations Kept From an Earlier Check -/

/-- **Surface elaboration ignores the declaration span (issue #439):** if `elabSurfaceDecl` accepts `d`,
    it accepts every declaration equal to `d` up to its span, with the same `CoreDecl` up to that
    span and the same globals entry. `elabSurfaceDecl` elaborates `d.eraseSpan`, so this holds by
    construction. -/
theorem elabSurfaceDecl_respan {fuel : Nat} {mod : ModName} {ss : List SurfaceImportSpec}
    {globals : List GlobalInfo} {d1 d2 : SurfaceDecl} {sd : CoreDecl} {gi : GlobalInfo}
    (hDecl : d1.eraseSpan = d2.eraseSpan)
    (h : elabSurfaceDecl fuel mod ss globals d1 = .ok (sd, gi)) :
    elabSurfaceDecl fuel mod ss globals d2 = .ok ({ sd with span := d2.span }, gi) := by
  unfold elabSurfaceDecl at h ⊢
  rw [← hDecl]
  cases hRun : elabWithSameHeadFallback
      (fun eager => elabSurfaceDeclCore fuel mod ss globals d1.eraseSpan eager) with
  | error e => rw [hRun] at h; cases h
  | ok v =>
      rw [hRun] at h
      obtain ⟨sd0, gi0⟩ := v
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- Taking a declaration's elaboration from checkpoints that `elabSurfaceDecls` would give from the
    same entries changes nothing. The checkpoints left over fit the entries after it. -/
theorem elabDeclKnown_eq {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec}
    {globals gEnd : List GlobalInfo} {known : List DeclCheckpoint} (d : SurfaceDecl)
    (h : CheckpointsElab fuel curMod impSpecs globals known gEnd) :
    (elabDeclKnown fuel curMod impSpecs globals known d).2 =
      elabSurfaceDecl fuel curMod impSpecs globals d ∧
    ∀ r, elabSurfaceDecl fuel curMod impSpecs globals d = .ok r →
      ∃ gEnd', CheckpointsElab fuel curMod impSpecs (r.2 :: globals)
        (elabDeclKnown fuel curMod impSpecs globals known d).1 gEnd' := by
  unfold elabDeclKnown
  cases h with
  | nil => exact ⟨rfl, fun _ _ => ⟨_, .nil⟩⟩
  | @cons _ ck cks _ gi hE hG hRest =>
      dsimp only
      rw [hG]
      cases hB : SurfaceDecl.beqNoSpan ck.surfaceDecl d with
      | false => exact ⟨rfl, fun _ _ => ⟨_, .nil⟩⟩
      | true =>
          have hD := elabSurfaceDecl_respan (SurfaceDecl.beqNoSpan_eq hB) hE
          refine ⟨hD.symm, fun r hr => ⟨gEnd, ?_⟩⟩
          rw [hD] at hr
          cases hr
          rw [hG] at hRest
          exact hRest

/-- **Kept elaborations change no outcome.** If `known` holds what elaborating its declarations from
    `globals` gives, `checkDeclsKnown` returns what `checkDeclsIncremental` returns, errors
    included. -/
theorem checkDeclsKnown_eq {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec} :
    ∀ {known : List DeclCheckpoint} {globals gEnd : List GlobalInfo} {metaEnv : SurfaceMetaEnv}
      {st : CheckState} {ds : List SurfaceDecl} {revCks : List DeclCheckpoint},
      CheckpointsElab fuel curMod impSpecs globals known gEnd →
      checkDeclsKnown fuel curMod impSpecs known globals metaEnv st ds revCks =
        checkDeclsIncremental fuel curMod impSpecs globals metaEnv st ds revCks
  | _, _, _, _, _, [], _, _ => rfl
  | known, globals, _, metaEnv, st, d :: ds, revCks, h => by
      obtain ⟨hEq, hNext⟩ := elabDeclKnown_eq d h
      simp only [checkDeclsKnown, checkDeclsIncremental]
      rcases hK : elabDeclKnown fuel curMod impSpecs globals known d with ⟨known', r⟩
      rw [hK] at hEq hNext
      dsimp only at hEq hNext
      rw [← hEq] at hNext ⊢
      cases r with
      | error e => rfl
      | ok p =>
          obtain ⟨gEnd', hRest⟩ := hNext p rfl
          rcases p with ⟨sd, gi⟩
          dsimp only
          cases checkSurfaceDeclMatches (fuel + 512) metaEnv curMod impSpecs d sd with
          | error _ => rfl
          | ok u =>
              cases u
              dsimp only
              cases checkOneDecl fuel curMod (impSpecs.map (·.mod)) st sd with
              | error _ => rfl
              | ok st1 => exact checkDeclsKnown_eq hRest

end Feijoa.LSP
