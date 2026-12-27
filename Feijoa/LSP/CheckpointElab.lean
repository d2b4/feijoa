import Feijoa.LSP.Server

/-!
# What Elaboration Gave Each Declaration Checkpoint (`Feijoa.LSP.CheckpointElab`, Issue #416)

A `DeclCheckpoint` stores the `SDecl` and the globals that elaborating its declaration produced.
`Feijoa.LSP.Sound` checks the validator and kernel steps of stored checkpoints
(`CheckpointsValid`); this file states the elaboration step, so that the warm-path completeness
proof (`Feijoa.LSP.CompleteWarm`) can show a reused checkpoint holds what batch elaboration of the
same declaration gives.

- `elabV2Decl_specs_congr`: a successful `elabV2Decl` depends on the import specs only up to
  spans. `elabV2DeclDrained` passes the specs to the elaborator with their spans erased, so this
  follows by unfolding the top-level definitions.
- `CheckpointsElab`: each checkpoint's `sDecl` and `globalsAfter` are what `elabV2Decl` gives for
  its `v2Decl` from the globals the previous checkpoint ends in.
- `checkDeclsIncremental_elab`: the checkpoints `checkDeclsIncremental` returns satisfy it.
-/

namespace Feijoa.LSP

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

/-! ## 1. Import Specs Up to Spans -/

theorem resolveStructMetaParentsSpecs_eraseSpan (env : V2MetaEnv) (curMod : ModName)
    (specs : List V2ImportSpec) (sm : V2StructMeta) :
    resolveStructMetaParentsSpecs env curMod (specs.map V2ImportSpec.eraseSpan) sm =
      resolveStructMetaParentsSpecs env curMod specs sm := by
  unfold resolveStructMetaParentsSpecs
  congr 1
  apply List.map_congr_left
  intro p _
  unfold resolveStructParentModSpecs
  cases p.parentMod? with
  | some _ => rfl
  | none => simp [resolveMetaUnqual_eraseSpan]

theorem resolveStructMetaParentsSpecs_congr {env : V2MetaEnv} {curMod : ModName}
    {ss1 ss2 : List V2ImportSpec}
    (hSpecs : ss1.map V2ImportSpec.eraseSpan = ss2.map V2ImportSpec.eraseSpan)
    (sm : V2StructMeta) :
    resolveStructMetaParentsSpecs env curMod ss1 sm =
      resolveStructMetaParentsSpecs env curMod ss2 sm := by
  rw [← resolveStructMetaParentsSpecs_eraseSpan env curMod ss1 sm,
      ← resolveStructMetaParentsSpecs_eraseSpan env curMod ss2 sm, hSpecs]

theorem impSpecs_mods_of_eraseSpan {ss1 ss2 : List V2ImportSpec}
    (h : ss1.map V2ImportSpec.eraseSpan = ss2.map V2ImportSpec.eraseSpan) :
    ss1.map (·.mod) = ss2.map (·.mod) := by
  have h1 : (ss1.map V2ImportSpec.eraseSpan).map (·.mod) = ss1.map (·.mod) := by
    simp [List.map_map, Function.comp_def, V2ImportSpec.eraseSpan]
  have h2 : (ss2.map V2ImportSpec.eraseSpan).map (·.mod) = ss2.map (·.mod) := by
    simp [List.map_map, Function.comp_def, V2ImportSpec.eraseSpan]
  rw [← h1, ← h2, h]

private theorem eraseSpan_map_idem (ss : List V2ImportSpec) :
    (ss.map V2ImportSpec.eraseSpan).map V2ImportSpec.eraseSpan = ss.map V2ImportSpec.eraseSpan := by
  simp [List.map_map, Function.comp_def, V2ImportSpec.eraseSpan]

theorem elabV2DeclDrained_specs_congr {fuel : Nat} {mod : ModName} {ss1 ss2 : List V2ImportSpec}
    (h : ss1.map V2ImportSpec.eraseSpan = ss2.map V2ImportSpec.eraseSpan)
    (globals : List GlobalInfo) (d : V2Decl) (allowHoles eager annotate : Bool) :
    elabV2DeclDrained fuel mod ss1 globals d allowHoles eager annotate =
      elabV2DeclDrained fuel mod ss2 globals d allowHoles eager annotate := by
  have hMods := impSpecs_mods_of_eraseSpan h
  unfold elabV2DeclDrained
  rw [hMods, h]

theorem elabV2DeclCore_specs_congr {fuel : Nat} {mod : ModName} {ss1 ss2 : List V2ImportSpec}
    (h : ss1.map V2ImportSpec.eraseSpan = ss2.map V2ImportSpec.eraseSpan)
    (globals : List GlobalInfo) (d : V2Decl) (eager : Bool) :
    elabV2DeclCore fuel mod ss1 globals d eager = elabV2DeclCore fuel mod ss2 globals d eager := by
  have hMods := impSpecs_mods_of_eraseSpan h
  have hR : ∀ env, resolveStructMetaParentsSpecs env mod ss1 = resolveStructMetaParentsSpecs env mod ss2 :=
    fun _ => funext (resolveStructMetaParentsSpecs_congr h)
  have hEmit : emitV2Decl fuel mod ss1 globals d = emitV2Decl fuel mod ss2 globals d := by
    funext r
    unfold emitV2Decl v2DeclGlobalInfo
    rw [hMods, hR]
  unfold elabV2DeclCore
  simp only [elabV2DeclDrained_specs_congr h, hEmit]

/-- A successful `elabV2Decl` depends on the import specs only up to spans. -/
theorem elabV2Decl_specs_congr {fuel : Nat} {mod : ModName} {ss1 ss2 : List V2ImportSpec}
    {globals : List GlobalInfo} {d : V2Decl} {r : SDecl × GlobalInfo}
    (h : ss1.map V2ImportSpec.eraseSpan = ss2.map V2ImportSpec.eraseSpan)
    (hOk : elabV2Decl fuel mod ss1 globals d = .ok r) :
    elabV2Decl fuel mod ss2 globals d = .ok r := by
  unfold elabV2Decl at hOk ⊢
  have hCore : (fun eager => elabV2DeclCore fuel mod ss1 globals d.eraseSpan eager) =
      (fun eager => elabV2DeclCore fuel mod ss2 globals d.eraseSpan eager) :=
    funext fun eager => elabV2DeclCore_specs_congr h globals d.eraseSpan eager
  rw [hCore] at hOk
  cases hRun : elabWithSameHeadFallback
      (fun eager => elabV2DeclCore fuel mod ss2 globals d.eraseSpan eager) with
  | error e => rw [hRun] at hOk; cases hOk
  | ok v => rw [hRun] at hOk; exact hOk

/-! ## 2. `CheckpointsElab` -/

/-- Each checkpoint's `sDecl` and `globalsAfter` are what `elabV2Decl` gives for its `v2Decl`
    from the globals the previous checkpoint ends in; the list runs from `g0` to `gEnd`. -/
inductive CheckpointsElab (fuel : Nat) (curMod : ModName) (impSpecs : List V2ImportSpec) :
    List GlobalInfo → List DeclCheckpoint → List GlobalInfo → Prop where
  | nil {g} : CheckpointsElab fuel curMod impSpecs g [] g
  | cons {g ck cks gEnd} (gi : GlobalInfo) :
      elabV2Decl fuel curMod impSpecs g ck.v2Decl = .ok (ck.sDecl, gi) →
      ck.globalsAfter = gi :: g →
      CheckpointsElab fuel curMod impSpecs ck.globalsAfter cks gEnd →
      CheckpointsElab fuel curMod impSpecs g (ck :: cks) gEnd

theorem checkpointsElab_append {fuel : Nat} {curMod : ModName} {impSpecs : List V2ImportSpec} :
    ∀ {g0 g1 g2 : List GlobalInfo} {cks1 cks2 : List DeclCheckpoint},
      CheckpointsElab fuel curMod impSpecs g0 cks1 g1 →
      CheckpointsElab fuel curMod impSpecs g1 cks2 g2 →
      CheckpointsElab fuel curMod impSpecs g0 (cks1 ++ cks2) g2
  | _, _, _, [], _, .nil, h2 => h2
  | _, _, _, _ :: _, _, .cons gi hE hG hRest, h2 => .cons gi hE hG (checkpointsElab_append hRest h2)

theorem checkpointsElab_congr_specs {fuel : Nat} {curMod : ModName} {ss1 ss2 : List V2ImportSpec}
    (hSpecs : ss1.map V2ImportSpec.eraseSpan = ss2.map V2ImportSpec.eraseSpan) :
    ∀ {g0 gEnd : List GlobalInfo} {cks : List DeclCheckpoint},
      CheckpointsElab fuel curMod ss1 g0 cks gEnd →
      CheckpointsElab fuel curMod ss2 g0 cks gEnd
  | _, _, [], .nil => .nil
  | _, _, _ :: _, .cons gi hE hG hRest =>
      .cons gi (elabV2Decl_specs_congr hSpecs hE) hG (checkpointsElab_congr_specs hSpecs hRest)

/-- A leading part of a checkpoint list satisfies `CheckpointsElab` up to its last checkpoint. -/
theorem checkpointsElab_prefix {fuel : Nat} {curMod : ModName} {impSpecs : List V2ImportSpec} :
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

/-- Checkpoints satisfying `CheckpointsElab` are a run of `elabV2Decls` on their declarations. -/
theorem checkpointsElab_to_elab {fuel : Nat} {curMod : ModName} {impSpecs : List V2ImportSpec} :
    ∀ {g0 gEnd : List GlobalInfo} {cks : List DeclCheckpoint},
      CheckpointsElab fuel curMod impSpecs g0 cks gEnd →
      elabV2Decls fuel curMod impSpecs g0 (cks.map (·.v2Decl)) = .ok (cks.map (·.sDecl), gEnd)
  | _, _, [], .nil => rfl
  | _, _, _ :: _, .cons gi hE hG hRest => by
      have ih := checkpointsElab_to_elab hRest
      rw [hG] at ih
      simp [elabV2Decls, hE, ih, bind, Except.bind]

/-- `matchDeclPrefix` returns a leading part of the stored checkpoints. -/
theorem matchDeclPrefix_prefix :
    ∀ (cks : List DeclCheckpoint) (ds : List V2Decl), ∃ rest, cks = matchDeclPrefix cks ds ++ rest
  | [], _ => ⟨[], rfl⟩
  | ck :: cks, [] => ⟨ck :: cks, rfl⟩
  | ck :: cks, d :: ds => by
      unfold matchDeclPrefix
      cases V2Decl.beqNoSpan ck.v2Decl d with
      | false => exact ⟨ck :: cks, rfl⟩
      | true =>
          obtain ⟨rest, hRest⟩ := matchDeclPrefix_prefix cks ds
          exact ⟨rest, by simp only [↓reduceIte, List.cons_append]; rw [← hRest]⟩

/-- The checkpoints `checkDeclsIncremental` returns, on either outcome, satisfy
    `CheckpointsElab` from the globals the accumulated checkpoints started at. -/
theorem checkDeclsIncremental_elab (fuel : Nat) (curMod : ModName) (impSpecs : List V2ImportSpec) :
    ∀ (g0 globals : List GlobalInfo) (metaEnv : V2MetaEnv) (st : CheckState)
      (tailDecls : List V2Decl) (revCks : List DeclCheckpoint),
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
      cases hElab : elabV2Decl fuel curMod impSpecs globals d with
      | error e => exact hAcc
      | ok pair =>
          rcases pair with ⟨sd, gi⟩
          dsimp only
          cases checkV2DeclMatches (fuel + 512) metaEnv curMod impSpecs d sd with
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

end Feijoa.LSP
