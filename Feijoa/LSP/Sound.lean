import Feijoa.CLI
import Feijoa.LSP.Protocol
import Feijoa.LSP.Server
import Feijoa.LSP.IO.Sound
import Feijoa.LSP.BeqSound
import Feijoa.LSP.ElabMemoSound
import Feijoa.LSP.CheckpointElab

/-!
# Soundness of `feijoa lsp`'s Incremental Prefix Checker (`Feijoa.LSP.Sound`, Issue #138)

Proves end-to-end soundness of `Feijoa.LSP.Server`'s incremental dependency-prefix and
declaration-prefix checking pipeline:

1. **Total structural AST equality (`[propext]`):**
   - `SurfaceTactic.beq_eq`, `SurfaceExpr.beq_eq`, `SurfaceParam.beq_eq`
   - `SurfaceDecl.beqNoSpan_eq : SurfaceDecl.beqNoSpan d1 d2 = true → d1.eraseSpan = d2.eraseSpan`
   - `SurfaceImportSpecs.beqNoSpan_eq : SurfaceImportSpecs.beqNoSpan ss1 ss2 = true → ss1.map SurfaceImportSpec.eraseSpan = ss2.map SurfaceImportSpec.eraseSpan`
2. **Span-insensitive validator congruence (`[propext, Quot.sound]`):**
   - `checkSurfaceDeclMatches_congr`: `checkSurfaceDeclMatches` acceptance is invariant under
     `SurfaceDecl.eraseSpan` and `SurfaceImportSpec.eraseSpan`.
3. **Incremental stage soundness (`[propext, Quot.sound]`):**
   - `checkDepsPrefix_sound`: `checkDepsPrefix` establishes `SurfaceModsMatch`, `checkCoreModules`, and `SigWf`.
   - `checkDeclsIncremental_allOk_sound`: resuming `checkDeclsIncremental` from any verified
     declaration prefix agrees with `checkSurfaceValidatedModules` over `surfaceDeps ++ [rootMod]`,
     yielding `SurfaceModsMatch`, `allSourceDecls` coverage, `ElaboratesDecl`, `SigWf`, and
     `AssumptionsSound`.
4. **Stateful LSP server invariant & accepting-snapshot soundness:**
   - `ServerStateInv`: inductive cache invariant satisfied by `initServerState` and preserved
     across `recordPreCheckDiagnostic`, `analyzeDocument`, `handleMessage`, and `handleRawMessage`.
   - `analyzeDocument_checkedOk_sound` & `handleMessage_checkedOk_sound`: every document snapshot
     marked `checkedOk = true` is backed by a verified `SurfaceModuleGraphValid` + `checkSurfaceValidatedModules`
     derivation (`SurfaceModsMatch`, `ElaboratesDecl`, `SigWf`, `AssumptionsSound`).
-/

namespace Feijoa.LSP

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

/-! ## 2. Span-Insensitive Congruence of `checkSurfaceDeclMatches` -/

private def eraseCtxImpSpans (ctx : ValCtx) : ValCtx :=
  { ctx with impSpecs := ctx.impSpecs.map SurfaceImportSpec.eraseSpan }

private theorem varVisibleUnqual_erase (ctx : ValCtx) (x : Name) :
    varVisibleUnqual (eraseCtxImpSpans ctx) x = varVisibleUnqual ctx x := by
  simp [varVisibleUnqual, eraseCtxImpSpans, resolveVisibleUnqual_eraseSpan]

private theorem varResolvesToImport_erase (ctx : ValCtx) (m : ModName) (x : Name) :
    varResolvesToImport (eraseCtxImpSpans ctx) m x = varResolvesToImport ctx m x := by
  simp [varResolvesToImport, eraseCtxImpSpans, resolveVisibleUnqual_eraseSpan]

private theorem lookupMetaLvlAritySpecs_erase (env : SurfaceMetaEnv) (curMod : ModName)
    (specs : List SurfaceImportSpec) (x : Name) :
    lookupMetaLvlAritySpecs env curMod (specs.map SurfaceImportSpec.eraseSpan) x =
      lookupMetaLvlAritySpecs env curMod specs x := by
  simp [lookupMetaLvlAritySpecs, resolveVisibleUnqual_eraseSpan]

private theorem lookupMetaModesSpecs_erase (env : SurfaceMetaEnv) (curMod : ModName)
    (specs : List SurfaceImportSpec) (x : Name) :
    lookupMetaModesSpecs env curMod (specs.map SurfaceImportSpec.eraseSpan) x =
      lookupMetaModesSpecs env curMod specs x := by
  simp [lookupMetaModesSpecs, resolveVisibleUnqual_eraseSpan]

private theorem eraseCtx_metaEnv (ctx : ValCtx) : (eraseCtxImpSpans ctx).metaEnv = ctx.metaEnv := rfl
private theorem eraseCtx_curMod (ctx : ValCtx) : (eraseCtxImpSpans ctx).curMod = ctx.curMod := rfl
private theorem eraseCtx_impMods (ctx : ValCtx) : (eraseCtxImpSpans ctx).impMods = ctx.impMods := rfl
private theorem eraseCtx_impSpecs (ctx : ValCtx) :
    (eraseCtxImpSpans ctx).impSpecs = ctx.impSpecs.map SurfaceImportSpec.eraseSpan := rfl
private theorem eraseCtx_tctx (ctx : ValCtx) : (eraseCtxImpSpans ctx).tctx = ctx.tctx := rfl
private theorem eraseCtx_letEnv (ctx : ValCtx) : (eraseCtxImpSpans ctx).letEnv = ctx.letEnv := rfl
private theorem eraseCtx_recCtx (ctx : ValCtx) : (eraseCtxImpSpans ctx).recCtx = ctx.recCtx := rfl

private theorem nameMatchable_erase (ctx : ValCtx) (x : Name) :
    nameMatchable (eraseCtxImpSpans ctx) x = nameMatchable ctx x := rfl

private theorem noGlobalUnqual_erase (ctx : ValCtx) (x : Name) :
    noGlobalUnqual (eraseCtxImpSpans ctx) x = noGlobalUnqual ctx x := by
  simp [noGlobalUnqual, eraseCtxImpSpans, resolveVisibleUnqual_eraseSpan]

private theorem implicitGlobalHead_erase (ctx : ValCtx) (e : SurfaceExpr) :
    implicitGlobalHead (eraseCtxImpSpans ctx) e = implicitGlobalHead ctx e := by
  simp only [implicitGlobalHead_eq, eraseCtxImpSpans, lookupMetaModesSpecs_erase, isOwnDeclName]

private theorem eraseCtx_bindVar (ctx : ValCtx) (x : Name) :
    (eraseCtxImpSpans ctx).bindVar x = eraseCtxImpSpans (ctx.bindVar x) := rfl

private theorem eraseCtx_bindRecHyp (ctx : ValCtx) (x : Name) :
    (eraseCtxImpSpans ctx).bindRecHyp x = eraseCtxImpSpans (ctx.bindRecHyp x) := rfl

private theorem eraseCtx_bindDim (ctx : ValCtx) (i : Name) :
    (eraseCtxImpSpans ctx).bindDim i = eraseCtxImpSpans (ctx.bindDim i) := rfl

private theorem eraseCtx_bindParam (ctx : ValCtx) (x : Name) :
    (eraseCtxImpSpans ctx).bindParam x = eraseCtxImpSpans (ctx.bindParam x) := rfl

private theorem eraseCtx_bindLet (ctx : ValCtx) (x : Name) (e : SurfaceExpr) :
    (eraseCtxImpSpans ctx).bindLet x e = eraseCtxImpSpans (ctx.bindLet x e) := rfl

private theorem eraseCtx_withRec (ctx : ValCtx) (rc : Option RecCtx) :
    (eraseCtxImpSpans ctx).withRec rc = eraseCtxImpSpans (ctx.withRec rc) := rfl

private theorem eraseCtx_bindScrut (ctx : ValCtx) (s : Name) (pats : List Name) (rhs : SurfaceExpr) :
    (eraseCtxImpSpans ctx).bindScrut s pats rhs = eraseCtxImpSpans (ctx.bindScrut s pats rhs) := by
  unfold ValCtx.bindScrut
  split <;> rfl

private theorem checkMotive_erase {go : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (ih : ∀ ctx e v1, go (eraseCtxImpSpans ctx) e v1 = go ctx e v1)
    (ctx : ValCtx) (m? : Option (Name × SurfaceExpr)) (x : Name) (C' : CoreExpr) :
    checkMotive go (eraseCtxImpSpans ctx) m? x C' = checkMotive go ctx m? x C' := by
  unfold checkMotive
  cases m? with
  | none => rfl
  | some p =>
      rcases p with ⟨mx, C⟩
      dsimp only
      rw [eraseCtx_bindVar, ih (ctx.bindVar x) C C']

private theorem checkOpt_erase {go : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (ih : ∀ ctx e v1, go (eraseCtxImpSpans ctx) e v1 = go ctx e v1)
    (ctx : ValCtx) (a? : Option SurfaceExpr) (A' : CoreExpr) :
    checkOpt go (eraseCtxImpSpans ctx) a? A' = checkOpt go ctx a? A' := by
  cases a? with
  | none => rfl
  | some A => exact ih ctx A A'

private theorem checkSurfaceInstFill_erase (ctx : ValCtx) (fuel : Nat) (a : CoreExpr) :
    checkSurfaceInstFill (eraseCtxImpSpans ctx) fuel a = checkSurfaceInstFill ctx fuel a := rfl

private theorem checkSurfaceArgs_erase {go : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (ih : ∀ ctx e v1, go (eraseCtxImpSpans ctx) e v1 = go ctx e v1)
    (ctx : ValCtx) :
    ∀ (ms : List BinderMode) (v2s : List SurfaceExpr) (v1s : List CoreExpr),
      checkSurfaceArgs go (eraseCtxImpSpans ctx) ms v2s v1s = checkSurfaceArgs go ctx ms v2s v1s
  | [], [], [] => rfl
  | .implicit :: ms, v2s, _ :: v1s => checkSurfaceArgs_erase ih ctx ms v2s v1s
  | .explicit :: ms, a2 :: v2s, a1 :: v1s => by
      simp only [checkSurfaceArgs_consExp, ih ctx a2 a1, checkSurfaceArgs_erase ih ctx ms v2s v1s]
  | [], a2 :: v2s, a1 :: v1s => by
      simp only [checkSurfaceArgs_consExtra, ih ctx a2 a1, checkSurfaceArgs_erase ih ctx [] v2s v1s]
  | .inst :: ms, v2s, a1 :: v1s => by
      have h1 : ∀ c : ValCtx, checkSurfaceArgs go c (.inst :: ms) v2s (a1 :: v1s) =
          (match splitInstArg v2s with
           | some (a2, v2s') =>
               match go c a2 a1 with
               | true => checkSurfaceArgs go c ms v2s' v1s
               | false => false
           | none =>
               match checkSurfaceInstFill c instFillFuel a1 with
               | true => checkSurfaceArgs go c ms v2s v1s
               | false => false) := by intro c; cases v2s <;> rfl
      rw [h1, h1]
      cases splitInstArg v2s with
      | some p =>
          obtain ⟨a2, v2s'⟩ := p
          dsimp only
          rw [ih ctx a2 a1, checkSurfaceArgs_erase ih ctx ms v2s' v1s]
      | none =>
          dsimp only
          rw [checkSurfaceInstFill_erase ctx instFillFuel a1, checkSurfaceArgs_erase ih ctx ms v2s v1s]
  | .implicit :: _, [], [] => rfl
  | .explicit :: _, [], [] => rfl
  | .inst :: _, [], [] => rfl
  | .implicit :: _, _ :: _, [] | .explicit :: _, [], _ :: _
  | .explicit :: _, _ :: _, [] | [], [], _ :: _ | [], _ :: _, []
  | .inst :: _, _ :: _, [] => rfl

private theorem checkSurfaceProjLoop_erase {go : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (ih : ∀ ctx e v1, go (eraseCtxImpSpans ctx) e v1 = go ctx e v1)
    (ctx : ValCtx) (e : SurfaceExpr) (field : Name) :
    ∀ (fuel : Nat) (acc : List (ModName × Name)) (cur : CoreExpr),
      checkSurfaceProjLoop go (eraseCtxImpSpans ctx) e field fuel acc cur =
        checkSurfaceProjLoop go ctx e field fuel acc cur
  | 0, _, _ => rfl
  | fuel + 1, acc, cur => by
      dsimp only [checkSurfaceProjLoop, eraseCtx_metaEnv, eraseCtx_curMod, eraseCtx_impMods]
      cases peelProjStep ctx.metaEnv ctx.curMod ctx.impMods cur with
      | none => rfl
      | some triple =>
          rcases triple with ⟨pMod, pName, recv⟩
          dsimp only
          cases findStructOfProj ctx.metaEnv pMod pName with
          | none =>
              exact checkSurfaceProjLoop_erase ih ctx e field fuel ((pMod, pName) :: acc) recv
          | some sp =>
              rcases sp with ⟨sMod, sName⟩
              dsimp only
              rw [ih ctx e recv, checkSurfaceProjLoop_erase ih ctx e field fuel ((pMod, pName) :: acc) recv]
              rfl

private theorem globalSpineAligned_erase (ctx : ValCtx) (e : SurfaceExpr) (v1 : CoreExpr) :
    globalSpineAligned (eraseCtxImpSpans ctx) e v1 = globalSpineAligned ctx e v1 := by
  have hEq := fun c => checkSurfaceGlobalSpine_eq (fun _ _ _ => true) c (collectSurfaceApp e).1 (collectSurfaceApp e).2 v1
  unfold globalSpineAligned
  rw [hEq (eraseCtxImpSpans ctx), hEq ctx]
  cases (collectSurfaceApp e).1 <;> try rfl
  case var g lvls? =>
    dsimp only
    cases collectSApp v1 with
    | mk hd1 coreArgs =>
        cases hd1 <;> try rfl
        all_goals
          simp only [varVisibleUnqual_erase, varResolvesToImport_erase,
            checkSurfaceArgs_erase (go := fun _ _ _ => true) (fun _ _ _ => rfl), eraseCtx_metaEnv, eraseCtx_curMod,
            eraseCtx_impSpecs, eraseCtx_tctx,
            nameMatchable_erase, lookupMetaLvlAritySpecs_erase, lookupMetaModesSpecs_erase]
  case qvar m g lvls? =>
    dsimp only
    cases collectSApp v1 with
    | mk hd1 coreArgs =>
        cases hd1 <;> try rfl
        simp only [checkSurfaceArgs_erase (go := fun _ _ _ => true) (fun _ _ _ => rfl), eraseCtx_metaEnv]

private theorem checkSurfaceMatches_eraseImpSpans :
    ∀ (fuel : Nat) (ctx : ValCtx) (e : SurfaceExpr) (v1 : CoreExpr),
      checkSurfaceMatches fuel (eraseCtxImpSpans ctx) e v1 = checkSurfaceMatches fuel ctx e v1
  | 0, _, _, _ => rfl
  | fuel + 1, ctx, e, v1 => by
      have ih : ∀ c e' v1', checkSurfaceMatches fuel (eraseCtxImpSpans c) e' v1' = checkSurfaceMatches fuel c e' v1' :=
        checkSurfaceMatches_eraseImpSpans fuel
      dsimp only [checkSurfaceMatches]
      have hDir : checkSurfaceDirect (checkSurfaceMatches fuel) (eraseCtxImpSpans ctx) e v1 =
                  checkSurfaceDirect (checkSurfaceMatches fuel) ctx e v1 := by
        cases e <;> unfold checkSurfaceDirect <;>
          simp only [eraseCtx_bindVar, eraseCtx_bindRecHyp, eraseCtx_bindDim,
            varVisibleUnqual_erase, varResolvesToImport_erase,
            checkMotive_erase ih, checkOpt_erase ih, checkSurfaceProjLoop_erase ih, ih, checkSurfaceAnnImplicits,
            checkSurfaceBinOpImplicits,
            eraseCtx_metaEnv, eraseCtx_curMod, eraseCtx_impSpecs,
            eraseCtx_tctx, eraseCtx_letEnv, nameMatchable_erase,
            lookupMetaLvlAritySpecs_erase, lvlsMatchLazy_eq]
      have hLet : checkSurfaceLetZeta (checkSurfaceMatches fuel) (eraseCtxImpSpans ctx) e v1 =
                  checkSurfaceLetZeta (checkSurfaceMatches fuel) ctx e v1 := by
        cases e with
        | letIn x ty? e' body =>
            simp only [checkSurfaceLetZeta, eraseCtx_bindLet, ih]
        | var x lvls? =>
            cases lvls? with
            | some _ => rfl
            | none =>
                dsimp only [checkSurfaceLetZeta, eraseCtx_letEnv, eraseCtx_recCtx]
                cases lookupLet x ctx.letEnv with
                | none => rfl
                | some p =>
                    rcases p with ⟨slot, outerEnv⟩
                    cases slot with
                    | zeta e' rc? => exact ih { ctx with letEnv := boundSinceLet x ctx.letEnv ++ outerEnv, recCtx := rc? } e' v1
                    | _ => rfl
        | _ => rfl
      have hSpine : checkSurfaceAppSpine (checkSurfaceMatches fuel) (eraseCtxImpSpans ctx) e v1 =
                    checkSurfaceAppSpine (checkSurfaceMatches fuel) ctx e v1 := by
        rw [checkSurfaceAppSpine_eq, checkSurfaceAppSpine_eq]
        congr 1
        · congr 1
          cases (collectSurfaceApp e).1 <;> try rfl
          case var g lvls? =>
            dsimp only
            cases collectSApp v1 with
            | mk hd1 coreArgs =>
                cases hd1 <;> try rfl
                all_goals
                  simp only [varVisibleUnqual_erase, varResolvesToImport_erase,
                    checkSurfaceArgs_erase ih, eraseCtx_metaEnv, eraseCtx_curMod,
                    eraseCtx_impSpecs, eraseCtx_tctx,
                    nameMatchable_erase, lookupMetaLvlAritySpecs_erase, lookupMetaModesSpecs_erase]
          case qvar m g lvls? =>
            dsimp only
            cases collectSApp v1 with
            | mk hd1 coreArgs =>
                cases hd1 <;> try rfl
                simp only [checkSurfaceArgs_erase ih, eraseCtx_metaEnv]
        · cases e with
          | app f u =>
              cases v1 with
              | app f' u' => simp only [ih, implicitGlobalHead_erase, globalSpineAligned_erase]
              | _ => rfl
          | _ => rfl
      have hWrap : checkSurfaceWrap (checkSurfaceMatches fuel) (eraseCtxImpSpans ctx) e v1 =
                   checkSurfaceWrap (checkSurfaceMatches fuel) ctx e v1 := by
        cases v1 with
        | el u => exact ih ctx e u
        | lift u => exact ih ctx e u
        | ann u _ => exact ih ctx e u
        | _ => rfl
      have hMeth : checkSurfaceMethodApp (checkSurfaceMatches fuel) (eraseCtxImpSpans ctx) e v1 =
                   checkSurfaceMethodApp (checkSurfaceMatches fuel) ctx e v1 := by
        unfold checkSurfaceMethodApp
        simp only [eraseCtx_metaEnv, eraseCtx_curMod, eraseCtx_impMods, eraseCtx_tctx,
          nameMatchable_erase, noGlobalUnqual_erase, checkSurfaceArgs_erase ih]
      rw [hDir, hLet, hSpine, hWrap, hMeth]

private theorem checkSurfaceParamsTy_erase (fuel : Nat) :
    ∀ (ps : List SurfaceParam) (ctx : ValCtx) (retTy : SurfaceExpr) (coreTy : CoreExpr),
      checkSurfaceParamsTy fuel (eraseCtxImpSpans ctx) ps retTy coreTy =
        checkSurfaceParamsTy fuel ctx ps retTy coreTy
  | [], ctx, retTy, coreTy => checkSurfaceMatches_eraseImpSpans fuel ctx retTy coreTy
  | p :: ps, ctx, retTy, coreTy => by
      cases coreTy with
      | pi x A' B' =>
          simp only [checkSurfaceParamsTy, checkSurfaceMatches_eraseImpSpans, eraseCtx_bindParam,
            checkSurfaceParamsTy_erase fuel ps (ctx.bindParam p.name) retTy B']
      | _ => rfl

private theorem checkSurfaceSuffixPi_erase (fuel : Nat) :
    ∀ (ps : List SurfaceParam) (ctx : ValCtx) (body : SurfaceExpr) (coreBody : CoreExpr),
      checkSurfaceSuffixPi fuel (eraseCtxImpSpans ctx) ps body coreBody =
        checkSurfaceSuffixPi fuel ctx ps body coreBody
  | [], ctx, body, coreBody => checkSurfaceMatches_eraseImpSpans fuel ctx body coreBody
  | p :: ps, ctx, body, coreBody => by
      cases coreBody with
      | pi x A' body' =>
          simp only [checkSurfaceSuffixPi, eraseCtx_bindVar,
            checkSurfaceSuffixPi_erase fuel ps (ctx.bindVar p.name) body body']
      | _ => rfl

private theorem checkSurfaceSuffixMotive_erase (fuel : Nat) (ctx : ValCtx) (ps : List SurfaceParam)
    (m? : Option (Name × SurfaceExpr)) (x : Name) (C' : CoreExpr) :
    checkSurfaceSuffixMotive fuel (eraseCtxImpSpans ctx) ps m? x C' =
      checkSurfaceSuffixMotive fuel ctx ps m? x C' := by
  cases m? with
  | none => rfl
  | some p =>
      rcases p with ⟨mx, C⟩
      simp only [checkSurfaceSuffixMotive, eraseCtx_bindVar, checkSurfaceSuffixPi_erase]

private theorem checkSurfaceSuffixLam_erase (fuel : Nat) :
    ∀ (ps : List SurfaceParam) (ctx : ValCtx) (body : SurfaceExpr) (coreBody : CoreExpr),
      checkSurfaceSuffixLam fuel (eraseCtxImpSpans ctx) ps body coreBody =
        checkSurfaceSuffixLam fuel ctx ps body coreBody
  | [], ctx, body, coreBody => checkSurfaceMatches_eraseImpSpans fuel ctx body coreBody
  | p :: ps, ctx, body, coreBody => by
      cases coreBody with
      | lam x A' body' =>
          simp only [checkSurfaceSuffixLam, eraseCtx_bindVar,
            checkSurfaceSuffixLam_erase fuel ps (ctx.bindVar p.name) body body']
      | _ => rfl

private theorem checkSurfaceBodyRecMatch_erase (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo) (body : SurfaceExpr) :
    ∀ (coreBody : CoreExpr),
      checkSurfaceBodyRecMatch fuel (eraseCtxImpSpans ctx) sd body coreBody =
        checkSurfaceBodyRecMatch fuel ctx sd body coreBody := by
  intro coreBody
  induction coreBody with
  | el v1 ih => exact ih
  | lift v1 ih => exact ih
  | ann v1 _ ih => exact ih
  | natRec x C' z' k' r s' sc' =>
      unfold checkSurfaceBodyRecMatch
      split
      · simp only [checkMotive_erase (checkSurfaceMatches_eraseImpSpans fuel),
          eraseCtx_bindScrut, eraseCtx_bindVar, eraseCtx_bindRecHyp, eraseCtx_withRec, checkSurfaceMatches_eraseImpSpans]
      · rfl
  | listRec x C' z' h' t' r c' sc' =>
      unfold checkSurfaceBodyRecMatch
      split
      · simp only [checkMotive_erase (checkSurfaceMatches_eraseImpSpans fuel),
          eraseCtx_bindScrut, eraseCtx_bindVar, eraseCtx_bindRecHyp, eraseCtx_withRec, checkSurfaceMatches_eraseImpSpans]
      · rfl
  | _ => rfl

private theorem checkSurfaceBodyRecLetCore_erase (fuel : Nat) (sd : SelfDeclInfo)
    (x : Name) (ty? : Option SurfaceExpr) (eVal body : SurfaceExpr)
    {go1 go2 : ValCtx → SelfDeclInfo → CoreExpr → Bool}
    (hgo : ∀ c s v, go1 (eraseCtxImpSpans c) s v = go2 c s v)
    (ctx : ValCtx) (v1 : CoreExpr) :
    checkSurfaceBodyRecLetCore fuel (eraseCtxImpSpans ctx) sd x ty? eVal body go1 v1 =
      checkSurfaceBodyRecLetCore fuel ctx sd x ty? eVal body go2 v1 := by
  dsimp only [checkSurfaceBodyRecLetCore]
  simp only [eraseCtx_bindLet, eraseCtx_bindVar, hgo,
    checkOpt_erase (checkSurfaceMatches_eraseImpSpans fuel), checkSurfaceMatches_eraseImpSpans]

private theorem checkSurfaceBodyRecLet_erase (fuel : Nat) (sd : SelfDeclInfo)
    (x : Name) (ty? : Option SurfaceExpr) (eVal body : SurfaceExpr)
    {go1 go2 : ValCtx → SelfDeclInfo → CoreExpr → Bool}
    (hgo : ∀ c s v, go1 (eraseCtxImpSpans c) s v = go2 c s v)
    (ctx : ValCtx) :
    ∀ (v1 : CoreExpr),
      checkSurfaceBodyRecLet fuel (eraseCtxImpSpans ctx) sd x ty? eVal body go1 v1 =
        checkSurfaceBodyRecLet fuel ctx sd x ty? eVal body go2 v1 := by
  intro v1
  induction v1 with
  | el v1' ih => exact ih
  | lift v1' ih => exact ih
  | ann v1' _ ih => exact ih
  | _ => exact checkSurfaceBodyRecLetCore_erase fuel sd x ty? eVal body hgo ctx _

private theorem checkSurfaceBodyRec_erase (fuel : Nat) :
    ∀ (body : SurfaceExpr) (ctx : ValCtx) (sd : SelfDeclInfo) (coreBody : CoreExpr),
      checkSurfaceBodyRec fuel (eraseCtxImpSpans ctx) sd body coreBody =
        checkSurfaceBodyRec fuel ctx sd body coreBody
  | body, ctx, sd, coreBody => by
      cases body with
      | letIn x ty? eVal inner =>
          exact checkSurfaceBodyRecLet_erase fuel sd x ty? eVal inner
            (fun c s v => checkSurfaceBodyRec_erase fuel inner c s v) ctx coreBody
      | _ => exact checkSurfaceBodyRecMatch_erase fuel ctx sd _ coreBody

private theorem checkSurfaceBodyRecSuf_erase (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo)
    (q : SurfaceParam) (qs : List SurfaceParam) (body : SurfaceExpr) :
    ∀ (coreBody : CoreExpr),
      checkSurfaceBodyRecSuf fuel (eraseCtxImpSpans ctx) sd q qs body coreBody =
        checkSurfaceBodyRecSuf fuel ctx sd q qs body coreBody := by
  intro coreBody
  induction coreBody with
  | el v1 ih => exact ih
  | lift v1 ih => exact ih
  | ann v1 _ ih => exact ih
  | natRec x C' z' k' r s' sc' =>
      unfold checkSurfaceBodyRecSuf
      split
      · simp only [checkSurfaceSuffixMotive_erase, checkSurfaceSuffixLam_erase,
          eraseCtx_bindScrut, eraseCtx_bindVar, eraseCtx_bindRecHyp, eraseCtx_withRec, checkSurfaceMatches_eraseImpSpans]
      · rfl
  | listRec x C' z' h' t' r c' sc' =>
      unfold checkSurfaceBodyRecSuf
      split
      · simp only [checkSurfaceSuffixMotive_erase, checkSurfaceSuffixLam_erase,
          eraseCtx_bindScrut, eraseCtx_bindVar, eraseCtx_bindRecHyp, eraseCtx_withRec, checkSurfaceMatches_eraseImpSpans]
      · rfl
  | _ => rfl

private theorem checkSurfaceParamsBody_erase (fuel : Nat) :
    ∀ (ps : List SurfaceParam) (ctx : ValCtx) (sd? : Option SelfDeclInfo) (body : SurfaceExpr) (coreBody : CoreExpr),
      checkSurfaceParamsBody fuel (eraseCtxImpSpans ctx) sd? ps body coreBody =
        checkSurfaceParamsBody fuel ctx sd? ps body coreBody
  | [], ctx, sd?, body, coreBody => by
      cases sd? with
      | none =>
          simp only [checkSurfaceParamsBody, checkSurfaceMatches_eraseImpSpans]
      | some sd =>
          simp only [checkSurfaceParamsBody, checkSurfaceMatches_eraseImpSpans, checkSurfaceBodyRec_erase]
  | p :: ps, ctx, sd?, body, coreBody => by
      cases coreBody with
      | lam x A' body' =>
          simp only [checkSurfaceParamsBody, checkSurfaceMatches_eraseImpSpans, eraseCtx_bindParam,
            checkSurfaceParamsBody_erase fuel ps (ctx.bindParam p.name) sd? body body']
      | _ =>
          simp only [checkSurfaceParamsBody]
          cases sd? with
          | none => rfl
          | some sd => exact checkSurfaceBodyRecSuf_erase fuel ctx sd p ps body _

/-- Acceptance of `checkSurfaceDeclMatches` is completely invariant under erasing spans on both
    `SurfaceDecl` (`d1.eraseSpan = d2.eraseSpan`) and `List SurfaceImportSpec` (`ss1` vs `ss2`). -/
theorem checkSurfaceDeclMatches_congr {fuel : Nat} {env : SurfaceMetaEnv} {curMod : ModName}
    {ss1 ss2 : List SurfaceImportSpec} {d1 d2 : SurfaceDecl} {sd : CoreDecl}
    (hSpecs : ss1.map SurfaceImportSpec.eraseSpan = ss2.map SurfaceImportSpec.eraseSpan)
    (hDecl : d1.eraseSpan = d2.eraseSpan)
    (hOk : checkSurfaceDeclMatches fuel env curMod ss1 d1 sd = .ok ()) :
    checkSurfaceDeclMatches fuel env curMod ss2 d2 sd = .ok () := by
  cases d1 with | mk sp1 k nm lps ps ret b sm ii =>
  cases d2 with | mk sp2 k2 nm2 lps2 ps2 ret2 b2 sm2 ii2 =>
  simp only [SurfaceDecl.eraseSpan, SurfaceDecl.mk.injEq, true_and] at hDecl
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hDecl
  have hMods : ss1.map (·.mod) = ss2.map (·.mod) := impSpecs_mods_of_eraseSpan hSpecs
  let tyCtx1 : ValCtx := ⟨env, curMod, ss1.map (·.mod), ss1, [], [], none, nm⟩
  let tyCtx2 : ValCtx := ⟨env, curMod, ss2.map (·.mod), ss2, [], [], none, nm⟩
  have hCtxEq : eraseCtxImpSpans tyCtx1 = eraseCtxImpSpans tyCtx2 := by
    simp [eraseCtxImpSpans, tyCtx1, tyCtx2, hMods, hSpecs]
  have hTyEq : checkSurfaceParamsTy fuel tyCtx1 ps ret sd.ty =
               checkSurfaceParamsTy fuel tyCtx2 ps ret sd.ty := by
    rw [← checkSurfaceParamsTy_erase fuel ps tyCtx1, ← checkSurfaceParamsTy_erase fuel ps tyCtx2, hCtxEq]
  have hBodyEq : ∀ sd? body coreBody,
      checkSurfaceParamsBody fuel tyCtx1 sd? ps body coreBody =
        checkSurfaceParamsBody fuel tyCtx2 sd? ps body coreBody := by
    intro sd? body coreBody
    rw [← checkSurfaceParamsBody_erase fuel ps tyCtx1, ← checkSurfaceParamsBody_erase fuel ps tyCtx2, hCtxEq]
  unfold checkSurfaceDeclMatches at hOk ⊢
  dsimp only at hOk ⊢
  cases hHdr : (k == sd.kind && nameEq nm sd.name && decide (lps = sd.levelParams)) with
  | false => rw [hHdr] at hOk; cases hOk
  | true =>
      rw [hHdr] at hOk
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      change (if !checkSurfaceParamsTy fuel tyCtx2 ps ret sd.ty then _ else _) = Except.ok ()
      rw [← hTyEq]
      cases hTy : checkSurfaceParamsTy fuel tyCtx1 ps ret sd.ty with
      | false => rw [hTy] at hOk; cases hOk
      | true =>
          rw [hTy] at hOk
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
          have hHoleEq : SurfaceDecl.hasNamedHole ⟨sp2, k, nm, lps, ps, ret, b, sm, ii⟩ =
                         SurfaceDecl.hasNamedHole ⟨sp1, k, nm, lps, ps, ret, b, sm, ii⟩ := rfl
          rw [hHoleEq]
          cases hH : SurfaceDecl.hasNamedHole ⟨sp1, k, nm, lps, ps, ret, b, sm, ii⟩ with
          | true => rw [hH] at hOk; cases hOk
          | false =>
              rw [hH] at hOk
              simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
              cases k with
              | axiomDecl =>
                  cases b <;> cases hbsd : sd.body <;> rw [hbsd] at hOk <;> first | cases hOk | rfl
              | defDecl =>
                  cases b with
                  | none => cases hbsd : sd.body <;> rw [hbsd] at hOk <;> cases hOk
                  | some bExpr =>
                      cases hbsd : sd.body with
                      | none => rw [hbsd] at hOk; cases hOk
                      | some b1 =>
                          rw [hbsd] at hOk
                          dsimp only at hOk ⊢
                          cases hbt : bExpr.isByTactics with
                          | true => rw [hbt] at hOk; cases hOk
                          | false =>
                              rw [hbt] at hOk
                              simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
                              let selfDecl? : Option SelfDeclInfo :=
                                if distinctNames (ps.map (·.name)) && !memName nm (ps.map (·.name)) then
                                  some ⟨nm, lps, (ps.filter fun p => p.mode == .explicit).map (·.name),
                                    ps.map (·.name), []⟩
                                else none
                              change (if checkSurfaceParamsBody fuel tyCtx2 selfDecl? ps bExpr b1 then Except.ok () else _) = Except.ok ()
                              rw [← hBodyEq selfDecl? bExpr b1]
                              cases hB1 : checkSurfaceParamsBody fuel tyCtx1 selfDecl? ps bExpr b1 with
                              | false => rw [hB1] at hOk; cases hOk
                              | true => rfl
              | opaqueDecl =>
                  cases b <;> cases hbsd : sd.body <;> rw [hbsd] at hOk <;> first | cases hOk | rfl
              | theoremDecl =>
                  cases b <;> cases hbsd : sd.body <;> rw [hbsd] at hOk <;> first | cases hOk | rfl

/-! ## 3. Soundness of `checkDepsPrefix` and `checkDeclsIncremental` -/

theorem checkSurfaceDeclsMatches_append {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec} :
    ∀ {env env1 env2 : SurfaceMetaEnv} {ds2a ds2b : List SurfaceDecl} {ds1a ds1b : List CoreDecl},
      checkSurfaceDeclsMatches fuel curMod impSpecs env ds2a ds1a = .ok env1 →
      checkSurfaceDeclsMatches fuel curMod impSpecs env1 ds2b ds1b = .ok env2 →
      checkSurfaceDeclsMatches fuel curMod impSpecs env (ds2a ++ ds2b) (ds1a ++ ds1b) = .ok env2
  | _, _, _, [], _, [], _, h1, h2 => by
      simp only [checkSurfaceDeclsMatches, Except.ok.injEq] at h1
      subst h1; exact h2
  | _, _, _, [], _, _ :: _, _, h1, _ | _, _, _, _ :: _, _, [], _, h1, _ => by
      simp only [checkSurfaceDeclsMatches] at h1; cases h1
  | _, _, _, d2 :: ds2a, ds2b, d1 :: ds1a, ds1b, h1, h2 => by
      simp only [checkSurfaceDeclsMatches] at h1
      obtain ⟨u, hu, hrest⟩ := except_bind_ok h1; cases u
      simp only [List.cons_append, checkSurfaceDeclsMatches, hu, bind, Except.bind]
      exact checkSurfaceDeclsMatches_append hrest h2

theorem checkSurfaceModsMatches_append {fuel : Nat} :
    ∀ {env env1 env2 : SurfaceMetaEnv} {ms2a ms2b : List SurfaceModule} {ms1a ms1b : List CoreModule},
      checkSurfaceModsMatches fuel env ms2a ms1a = .ok env1 →
      checkSurfaceModsMatches fuel env1 ms2b ms1b = .ok env2 →
      checkSurfaceModsMatches fuel env (ms2a ++ ms2b) (ms1a ++ ms1b) = .ok env2
  | _, _, _, [], _, [], _, h1, h2 => by
      simp only [checkSurfaceModsMatches, Except.ok.injEq] at h1
      subst h1; exact h2
  | _, _, _, [], _, _ :: _, _, h1, _ | _, _, _, _ :: _, _, [], _, h1, _ => by
      simp only [checkSurfaceModsMatches] at h1; cases h1
  | _, _, _, m2 :: ms2a, ms2b, m1 :: ms1a, ms1b, h1, h2 => by
      simp only [checkSurfaceModsMatches] at h1
      obtain ⟨eMid, hm, hrest⟩ := except_bind_ok h1
      simp only [List.cons_append, checkSurfaceModsMatches, hm, bind, Except.bind]
      exact checkSurfaceModsMatches_append hrest h2

/-- **Soundness of `checkDepsPrefix` (`[propext, Quot.sound]`):**
    Whenever `checkDepsPrefix objects fuel deps = .ok (coreDeps, metaEnv, globals, st)`,
    `deps` and `coreDeps` pass `checkSurfaceModsMatches (fuel + 512)` (`SurfaceModsMatch`) and
    `checkModList` (`checkCoreModules`, `SigWf st.sig`). -/
theorem checkDepsPrefix_sound {objects : List ElabMemo} {fuel : Nat} {deps : List SurfaceModule}
    {coreDeps : List CoreModule} {metaEnv : SurfaceMetaEnv}
    {globals : List GlobalInfo} {st : CheckState}
    (h : checkDepsPrefix objects fuel deps = .ok (coreDeps, metaEnv, globals, st)) :
    checkSurfaceModsMatches (fuel + 512) [] deps coreDeps = .ok metaEnv ∧
    checkModList fuel initCheckState coreDeps = .ok st ∧
    SurfaceModsMatch [] deps coreDeps metaEnv ∧
    checkCoreModules coreDeps fuel = .ok (reportOfCheckState coreDeps st) ∧
    SigWf st.sig := by
  unfold checkDepsPrefix checkElabDeps at h
  obtain ⟨eg, _, h1⟩ := except_bind_ok h
  rcases eg with ⟨coreDeps0, globals0⟩
  obtain ⟨metaEnv0, hValMap, h2⟩ := except_bind_ok h1
  obtain ⟨st0, hChkMap, h3⟩ := except_bind_ok h2
  simp only [Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
  have hVal : checkSurfaceModsMatches (fuel + 512) [] deps coreDeps0 = .ok metaEnv0 :=
    except_mapError_ok hValMap
  have hChk : checkModList fuel initCheckState coreDeps0 = .ok st0 :=
    except_mapError_ok hChkMap
  have hCoreMods : checkCoreModules coreDeps0 fuel = .ok (reportOfCheckState coreDeps0 st0) := by
    simp [checkCoreModules, hChk, bind, Except.bind]
  have hSig : SigWf st0.sig := (checkCoreModules_sound hCoreMods).2.2.2.1
  exact ⟨hVal, hChk, checkSurfaceModsMatches_sound hVal, hCoreMods, hSig⟩

/-- With object files that hold what the elaborator gives, the imports' check answers as it does without. -/
theorem checkDepsPrefix_faithful {objects : List ElabMemo} (h : ObjectsFaithful objects) (fuel : Nat)
    (deps : List SurfaceModule) : checkDepsPrefix objects fuel deps = checkDepsPrefix [] fuel deps := by
  unfold checkDepsPrefix
  rw [elabDepModulesWithGlobals_faithful h]

/-- Declarative validity of a sequence of `DeclCheckpoint`s starting from `(env, st)`. -/
inductive CheckpointsValid (fuel : Nat) (curMod : ModName) (impSpecs : List SurfaceImportSpec) :
    SurfaceMetaEnv → CheckState → List DeclCheckpoint → SurfaceMetaEnv → CheckState → Prop where
  | nil {env st} : CheckpointsValid fuel curMod impSpecs env st [] env st
  | cons {env st ck cks envEnd stEnd} :
      checkSurfaceDeclMatches (fuel + 512) env curMod impSpecs ck.surfaceDecl ck.coreDecl = .ok () →
      ck.metaEnvAfter =
        ({ mod := curMod, name := ck.surfaceDecl.name, modes := declModes ck.surfaceDecl,
           levelArity := ck.surfaceDecl.levelParams.length,
           structMeta? := ck.surfaceDecl.structMeta?.map (resolveStructMetaParentsSpecs env curMod impSpecs), isInstance := ck.surfaceDecl.isInstance } :: env) →
      checkOneDecl fuel curMod (impSpecs.map (·.mod)) st ck.coreDecl = .ok ck.checkStateAfter →
      CheckpointsValid fuel curMod impSpecs ck.metaEnvAfter ck.checkStateAfter cks envEnd stEnd →
      CheckpointsValid fuel curMod impSpecs env st (ck :: cks) envEnd stEnd

theorem checkpointsValid_append {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec} :
    ∀ {env0 env1 env2 : SurfaceMetaEnv} {st0 st1 st2 : CheckState} {cks1 cks2 : List DeclCheckpoint},
      CheckpointsValid fuel curMod impSpecs env0 st0 cks1 env1 st1 →
      CheckpointsValid fuel curMod impSpecs env1 st1 cks2 env2 st2 →
      CheckpointsValid fuel curMod impSpecs env0 st0 (cks1 ++ cks2) env2 st2
  | _, _, _, _, _, _, [], _, .nil, h2 => h2
  | _, _, _, _, _, _, _ :: _, _, .cons hV hM hC hRest, h2 =>
      .cons hV hM hC (checkpointsValid_append hRest h2)

theorem checkpointsValid_congr_specs {fuel : Nat} {curMod : ModName}
    {ss1 ss2 : List SurfaceImportSpec}
    (hSpecs : ss1.map SurfaceImportSpec.eraseSpan = ss2.map SurfaceImportSpec.eraseSpan) :
    ∀ {env0 envEnd : SurfaceMetaEnv} {st0 stEnd : CheckState} {cks : List DeclCheckpoint},
      CheckpointsValid fuel curMod ss1 env0 st0 cks envEnd stEnd →
      CheckpointsValid fuel curMod ss2 env0 st0 cks envEnd stEnd
  | _, _, _, _, [], .nil => .nil
  | env0, _, st0, _, ck :: _, .cons hV hM hC hRest => by
      have hSurface : checkSurfaceDeclMatches (fuel + 512) env0 curMod ss2 ck.surfaceDecl ck.coreDecl = .ok () :=
        checkSurfaceDeclMatches_congr hSpecs rfl hV
      have hM2 : ck.metaEnvAfter =
          ({ mod := curMod, name := ck.surfaceDecl.name, modes := declModes ck.surfaceDecl,
             levelArity := ck.surfaceDecl.levelParams.length,
             structMeta? := ck.surfaceDecl.structMeta?.map (resolveStructMetaParentsSpecs env0 curMod ss2), isInstance := ck.surfaceDecl.isInstance } :: env0) := by
        rw [hM]; congr 1; congr 1
        cases ck.surfaceDecl.structMeta? with
        | none => rfl
        | some sm => exact congrArg some (resolveStructMetaParentsSpecs_congr hSpecs sm)
      have hC2 : checkOneDecl fuel curMod (ss2.map (·.mod)) st0 ck.coreDecl = .ok ck.checkStateAfter := by
        rw [← impSpecs_mods_of_eraseSpan hSpecs]; exact hC
      exact .cons hSurface hM2 hC2 (checkpointsValid_congr_specs hSpecs hRest)

theorem checkpointsValid_to_checks {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec} :
    ∀ {env0 envEnd : SurfaceMetaEnv} {st0 stEnd : CheckState} {cks : List DeclCheckpoint},
      CheckpointsValid fuel curMod impSpecs env0 st0 cks envEnd stEnd →
      checkSurfaceDeclsMatches (fuel + 512) curMod impSpecs env0 (cks.map (·.surfaceDecl)) (cks.map (·.coreDecl)) = .ok envEnd ∧
      checkModDecls fuel curMod (impSpecs.map (·.mod)) st0 (cks.map (·.coreDecl)) = .ok stEnd
  | _, _, _, _, [], .nil => ⟨rfl, rfl⟩
  | _, _, _, _, ck :: cks, .cons hV hM hC hRest => by
      obtain ⟨hVs, hCs⟩ := checkpointsValid_to_checks hRest
      rw [hM] at hVs
      refine ⟨?_, ?_⟩
      · simp [checkSurfaceDeclsMatches, hV, hVs, bind, Except.bind]
      · simp [checkModDecls, hC, hCs, bind, Except.bind]

/-- Pairwise relation over two equal-length lists (avoiding external `Std`/`Batteries` imports). -/
inductive ListRel2 {α : Type} {β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel2 R [] []
  | cons {a b as bs} : R a b → ListRel2 R as bs → ListRel2 R (a :: as) (b :: bs)

private theorem checkpointsValid_match_target {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec} :
    ∀ {env0 envEnd : SurfaceMetaEnv} {st0 stEnd : CheckState} {cks : List DeclCheckpoint} {ds2 : List SurfaceDecl},
      CheckpointsValid fuel curMod impSpecs env0 st0 cks envEnd stEnd →
      ListRel2 (fun ck d => SurfaceDecl.beqNoSpan ck.surfaceDecl d = true) cks ds2 →
      checkSurfaceDeclsMatches (fuel + 512) curMod impSpecs env0 ds2 (cks.map (·.coreDecl)) = .ok envEnd
  | _, _, _, _, [], [], .nil, .nil => rfl
  | env0, _, _, _, ck :: cks, d :: ds2, .cons hV hM _ hRest, .cons hBeq hF2 => by
      have hErase := SurfaceDecl.beqNoSpan_eq hBeq
      have hVd : checkSurfaceDeclMatches (fuel + 512) env0 curMod impSpecs d ck.coreDecl = .ok () :=
        checkSurfaceDeclMatches_congr rfl hErase hV
      have hTail := checkpointsValid_match_target hRest hF2
      have hMetaEq :
          ({ mod := curMod, name := ck.surfaceDecl.name, modes := declModes ck.surfaceDecl,
             levelArity := ck.surfaceDecl.levelParams.length,
             structMeta? := ck.surfaceDecl.structMeta?.map (resolveStructMetaParentsSpecs env0 curMod impSpecs), isInstance := ck.surfaceDecl.isInstance } : SurfaceMetaEntry) =
          { mod := curMod, name := d.name, modes := declModes d,
            levelArity := d.levelParams.length,
            structMeta? := d.structMeta?.map (resolveStructMetaParentsSpecs env0 curMod impSpecs), isInstance := d.isInstance } := by
        cases hck : ck.surfaceDecl with | mk sp1 k1 nm1 lps1 ps1 ret1 b1 sm1 ii1 =>
        cases d with | mk sp2 k2 nm2 lps2 ps2 ret2 b2 sm2 ii2 =>
        rw [hck] at hErase
        simp only [SurfaceDecl.eraseSpan, SurfaceDecl.mk.injEq, true_and] at hErase
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hErase
        rfl
      rw [hM, hMetaEq] at hTail
      simp [checkSurfaceDeclsMatches, hVd, hTail, bind, Except.bind]

private theorem checkDeclsIncremental_spec (fuel : Nat) (curMod : ModName) (impSpecs : List SurfaceImportSpec) :
    ∀ (globals : List GlobalInfo) (metaEnv0 metaEnv : SurfaceMetaEnv) (st0 st : CheckState)
      (tailDecls : List SurfaceDecl) (revCks : List DeclCheckpoint),
      CheckpointsValid fuel curMod impSpecs metaEnv0 st0 revCks.reverse metaEnv st →
      match checkDeclsIncremental fuel curMod impSpecs globals metaEnv st tailDecls revCks with
      | .allOk outCks _ metaEnvEnd stEnd =>
          CheckpointsValid fuel curMod impSpecs metaEnv0 st0 outCks metaEnvEnd stEnd ∧
          outCks.map (·.surfaceDecl) = revCks.reverse.map (·.surfaceDecl) ++ tailDecls
      | .failed okPrefixCks _ stAtFail _ _ =>
          ∃ metaEnvFail,
            CheckpointsValid fuel curMod impSpecs metaEnv0 st0 okPrefixCks metaEnvFail stAtFail
  | globals, metaEnv0, metaEnv, st0, st, [], revCks, hAcc => by
      simp only [checkDeclsIncremental]
      exact ⟨hAcc, by simp⟩
  | globals, metaEnv0, metaEnv, st0, st, d :: rest, revCks, hAcc => by
      unfold checkDeclsIncremental
      cases hElab : elabSurfaceDecl fuel curMod impSpecs globals d with
      | error e =>
          dsimp only
          exact ⟨metaEnv, hAcc⟩
      | ok pair =>
          rcases pair with ⟨sd, gi⟩
          dsimp only
          cases hVal : checkSurfaceDeclMatches (fuel + 512) metaEnv curMod impSpecs d sd with
          | error ve =>
              dsimp only
              exact ⟨metaEnv, hAcc⟩
          | ok u =>
              cases u
              dsimp only
              cases hChk : checkOneDecl fuel curMod (impSpecs.map (·.mod)) st sd with
              | error fe =>
                  dsimp only
                  exact ⟨metaEnv, hAcc⟩
              | ok st1 =>
                  dsimp only
                  let metaEnv1 : SurfaceMetaEnv :=
                    { mod := curMod, name := d.name, modes := declModes d,
                      levelArity := d.levelParams.length,
                      structMeta? := d.structMeta?.map (resolveStructMetaParentsSpecs metaEnv curMod impSpecs), isInstance := d.isInstance } :: metaEnv
                  let ck : DeclCheckpoint :=
                    { surfaceDecl := d, coreDecl := sd, globalsAfter := gi :: globals,
                      metaEnvAfter := metaEnv1, checkStateAfter := st1 }
                  have hStep : CheckpointsValid fuel curMod impSpecs metaEnv st [ck] metaEnv1 st1 :=
                    .cons hVal rfl hChk .nil
                  have hAcc1 : CheckpointsValid fuel curMod impSpecs metaEnv0 st0 (ck :: revCks).reverse metaEnv1 st1 := by
                    rw [List.reverse_cons]
                    exact checkpointsValid_append hAcc hStep
                  have ih := checkDeclsIncremental_spec fuel curMod impSpecs (gi :: globals)
                    metaEnv0 metaEnv1 st0 st1 rest (ck :: revCks) hAcc1
                  cases hRec : checkDeclsIncremental fuel curMod impSpecs (gi :: globals) metaEnv1 st1 rest (ck :: revCks) with
                  | allOk outCks globalsEnd metaEnvEnd stEnd =>
                      rw [hRec] at ih
                      obtain ⟨hValid, hDecls⟩ := ih
                      refine ⟨hValid, ?_⟩
                      rw [hDecls, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
                      rfl
                  | failed okPrefixCks globalsAtFail stAtFail failedAndRest err =>
                      rw [hRec] at ih
                      exact ih

/-- **Soundness of `checkDeclsIncremental` on `.allOk` (`[propext, Quot.sound]`):**
    Starting from verified dependency state `(metaEnvDeps, stDeps)` and any verified declaration
    prefix `(prefSurfaceDecls, prefCoreDecls)` into `(metaEnvStart, stStart)`, `.allOk` establishes full
    agreement with `checkSurfaceValidatedModules` (`SurfaceModsMatch`, `allSourceDecls`, `ElaboratesDecl`,
    `SigWf`, and `AssumptionsSound`). -/
theorem checkDeclsIncremental_allOk_sound
    {fuel : Nat} {surfaceDeps : List SurfaceModule} {coreDeps : List CoreModule}
    {metaEnvDeps metaEnvStart metaEnvEnd : SurfaceMetaEnv}
    {stDeps stStart stEnd : CheckState}
    {rootMod : SurfaceModule} {curMod : ModName} {impSpecs : List SurfaceImportSpec}
    {prefSurfaceDecls tailSurfaceDecls : List SurfaceDecl} {prefCoreDecls : List CoreDecl}
    {globalsStart globalsEnd : List GlobalInfo} {newCks : List DeclCheckpoint}
    (hDepsVal : checkSurfaceModsMatches (fuel + 512) [] surfaceDeps coreDeps = .ok metaEnvDeps)
    (hDepsChk : checkModList fuel initCheckState coreDeps = .ok stDeps)
    (hRootName : rootMod.name = curMod)
    (hRootSpecs : rootMod.effectiveImportSpecs = impSpecs)
    (hRootImps : impSpecs.map (·.mod) = rootMod.imports.map Prod.snd)
    (hSplit : rootMod.decls = prefSurfaceDecls ++ tailSurfaceDecls)
    (hPrefVal : checkSurfaceDeclsMatches (fuel + 512) curMod impSpecs metaEnvDeps prefSurfaceDecls prefCoreDecls = .ok metaEnvStart)
    (hPrefChk : checkModDecls fuel curMod (impSpecs.map (·.mod)) stDeps prefCoreDecls = .ok stStart)
    (hIncr : checkDeclsIncremental fuel curMod impSpecs globalsStart metaEnvStart stStart tailSurfaceDecls [] =
      .allOk newCks globalsEnd metaEnvEnd stEnd) :
    let curCoreMod : CoreModule :=
      { name := rootMod.name, imports := rootMod.imports, decls := prefCoreDecls ++ newCks.map (·.coreDecl) }
    let fullRep := reportOfCheckState (coreDeps ++ [curCoreMod]) stEnd
    checkSurfaceValidatedModules fuel (surfaceDeps ++ [rootMod]) (coreDeps ++ [curCoreMod]) = .ok (metaEnvEnd, fullRep) ∧
    SurfaceModsMatch [] (surfaceDeps ++ [rootMod]) fullRep.modules metaEnvEnd ∧
    (fullRep.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls fullRep.modules ∧
     fullRep.sig.len = fullRep.decls.length) ∧
    (∀ cd ∈ fullRep.decls,
      fullRep.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ fullRep.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf fullRep.sig ∧
    (AssumptionsSound fullRep.sig fullRep.ledger ∧
     ∀ cd ∈ fullRep.decls, cd.assumptions = lookupAssumptions fullRep.ledger cd.declId) := by
  intro curCoreMod fullRep
  have hSpec := checkDeclsIncremental_spec fuel curMod impSpecs globalsStart metaEnvStart metaEnvStart
    stStart stStart tailSurfaceDecls [] .nil
  rw [hIncr] at hSpec
  obtain ⟨hTailValid, hTailMap⟩ := hSpec
  simp only [List.reverse_nil, List.map_nil, List.nil_append] at hTailMap
  obtain ⟨hTailVal, hTailChk⟩ := checkpointsValid_to_checks hTailValid
  rw [hTailMap] at hTailVal
  have hModVal : checkSurfaceModMatches (fuel + 512) metaEnvDeps rootMod curCoreMod = .ok metaEnvEnd := by
    unfold checkSurfaceModMatches
    have hHdr : (modNameEq rootMod.name curCoreMod.name && decide (rootMod.imports = curCoreMod.imports)) = true := by
      simp [curCoreMod, modNameEq_true_iff]
    rw [hHdr]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hRootName, hRootSpecs, hSplit]
    exact checkSurfaceDeclsMatches_append hPrefVal hTailVal
  have hAllVal : checkSurfaceModsMatches (fuel + 512) [] (surfaceDeps ++ [rootMod]) (coreDeps ++ [curCoreMod]) = .ok metaEnvEnd := by
    apply checkSurfaceModsMatches_append hDepsVal
    simp [checkSurfaceModsMatches, hModVal, bind, Except.bind]
  have hResume : checkDeclPrefixFrom coreDeps curCoreMod prefCoreDecls (newCks.map (·.coreDecl)) stStart fuel = .ok fullRep := by
    unfold checkDeclPrefixFrom
    have hCurImps : curCoreMod.imports.map Prod.snd = impSpecs.map (·.mod) := hRootImps.symm
    have hCurName : curCoreMod.name = curMod := hRootName
    rw [hCurName, hCurImps, hTailChk]
    simp [bind, Except.bind, curCoreMod, fullRep, hRootName]
  have hPrefChk' : checkModDecls fuel curCoreMod.name (curCoreMod.imports.map Prod.snd) stDeps prefCoreDecls = .ok stStart := by
    simpa [curCoreMod, hRootName, hRootImps] using hPrefChk
  have hAllCoreMods : checkCoreModules (coreDeps ++ [curCoreMod]) fuel = .ok fullRep :=
    (checkDeclPrefix_resume_sound rfl hDepsChk hPrefChk' hResume).1
  have hCert : checkSurfaceValidatedModules fuel (surfaceDeps ++ [rootMod]) (coreDeps ++ [curCoreMod]) = .ok (metaEnvEnd, fullRep) := by
    simp [checkSurfaceValidatedModules, hAllVal, hAllCoreMods, Except.mapError, bind, Except.bind]
  obtain ⟨hMatch, hModsEq, hCov, hElab, hSig, hAssump⟩ := checkSurfaceValidatedModules_sound hCert
  rw [← hModsEq] at hMatch hCov hElab
  exact ⟨hCert, hMatch, hCov, hElab, hSig, hAssump⟩

/-! ## 4. Stateful `ServerStateInv` & `analyzeDocument` / `handleMessage` Soundness -/

/-- Exact source-to-`SurfaceModule` parsing correspondence for a dependency list. -/
def DepSourcesParsed (depSources : List (ModName × String)) (surfaceDeps : List SurfaceModule) : Prop :=
  ListRel2 (fun ns dm => dm.name = ns.1 ∧ ParsesSurfaceCharSource ns.2.toList dm) depSources surfaceDeps

theorem depSourcesParsed_det {depSources : List (ModName × String)}
    {deps1 deps2 : List SurfaceModule}
    (h1 : DepSourcesParsed depSources deps1)
    (h2 : DepSourcesParsed depSources deps2) :
    deps1 = deps2 := by
  induction h1 generalizing deps2 with
  | nil =>
      cases h2
      rfl
  | @cons _ _ _ _ hp1 _ ih =>
      cases h2 with
      | cons hp2 hf2 =>
          have hEq : _ = _ := hp1.2.symm.trans hp2.2
          injection hEq with hdm
          rw [hdm, ih hf2]

/-- Invariant for one cached `ModPrefixEntry` in `ServerState.modPrefixCache`. -/
def ModPrefixEntryInv (objects : List ElabMemo) (e : ModPrefixEntry) : Prop :=
  DepSourcesParsed e.depSources e.surfaceDeps ∧
  checkDepsPrefix objects e.fuel e.surfaceDeps = .ok (e.coreDeps, e.metaEnv, e.globals, e.checkState)

/-- Invariant for one cached `DeclPrefixEntry` in `ServerState.declPrefixCache`: its checkpoints
    run from the state after its dependencies, through the validator and kernel
    (`CheckpointsValid`) and through elaboration (`CheckpointsElab`, issue #416). -/
def DeclPrefixEntryInv (objects : List ElabMemo) (e : DeclPrefixEntry) : Prop :=
  ∃ surfaceDeps coreDeps metaEnvDeps stDeps metaEnvEnd stEnd globalsEnd,
    DepSourcesParsed e.depSources surfaceDeps ∧
    checkDepsPrefix objects e.fuel surfaceDeps = .ok (coreDeps, metaEnvDeps, e.globalsDeps, stDeps) ∧
    e.impMods = e.impSpecs.map (·.mod) ∧
    CheckpointsValid e.fuel e.mod e.impSpecs metaEnvDeps stDeps e.checkpoints metaEnvEnd stEnd ∧
    CheckpointsElab e.fuel e.mod e.impSpecs e.globalsDeps e.checkpoints globalsEnd

/-- Declarative validity of an accepted `DocSnapshot` (`snap.checkedOk = true`):
    `snap.text` and its resolved dependency sources parse into an acyclic surface module graph
    and pass `checkSurfaceValidatedModules` (`SurfaceModsMatch`, `allSourceDecls`, `ElaboratesDecl`,
    `SigWf`, and `AssumptionsSound`). -/
def AcceptedSnapshotSound (snap : DocSnapshot) : Prop :=
  ∃ (files : ModName → Option (List Char)) (fuel : Nat)
    (rootMod : SurfaceModule) (surfaceMods : List SurfaceModule) (coreMods : List CoreModule)
    (metaEnv : SurfaceMetaEnv) (report : CheckCharReport),
    snap.modName? = some rootMod.name ∧
    snap.diagnostics = [] ∧
    snap.goals = [] ∧
    files rootMod.name = some snap.text.toList ∧
    ParsesSurfaceCharSource snap.text.toList rootMod ∧
    rootMod ∈ surfaceMods ∧
    SurfaceModuleGraphValid files rootMod.name surfaceMods ∧
    (∀ m ∈ surfaceMods, ∃ cs, files m.name = some cs ∧ ParsesSurfaceCharSource cs m) ∧
    checkSurfaceValidatedModules fuel surfaceMods coreMods = .ok (metaEnv, report) ∧
    SurfaceModsMatch [] surfaceMods report.modules metaEnv ∧
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.modules ∧
     report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId)

/-- Global invariant of `Feijoa.LSP.ServerState`:
    1. Every entry in `modPrefixCache` satisfies `ModPrefixEntryInv`.
    2. Every entry in `elabMemo` satisfies `ElabMemoInv`.
    3. Every entry in `declPrefixCache` satisfies `DeclPrefixEntryInv`.
    4. Every snapshot in `docSnapshots` with `checkedOk = true` satisfies `AcceptedSnapshotSound`.
    The object files that the server read are `objects`, and no message changes them. -/
structure ServerStateInv (objects : List ElabMemo) (st : ServerState) : Prop where
  objectsEq : st.objects = objects
  modCacheOk : ∀ e ∈ st.modPrefixCache, ModPrefixEntryInv objects e
  elabMemoOk : ∀ e ∈ st.elabMemo, ElabMemoInv objects e
  declCacheOk : ∀ e ∈ st.declPrefixCache, DeclPrefixEntryInv objects e
  snapsOk : ∀ snap ∈ st.docSnapshots, snap.checkedOk = true → AcceptedSnapshotSound snap

theorem initServerState_inv (fuel : Nat := 1024) : ServerStateInv [] (initServerState fuel) where
  objectsEq := rfl
  modCacheOk := fun _ h => nomatch h
  elabMemoOk := fun _ h => nomatch h
  declCacheOk := fun _ h => nomatch h
  snapsOk := fun _ h => nomatch h

/-- The state in which `runLspServer` starts satisfies the invariant, whatever the object files hold. -/
theorem startServerState_inv (fuel : Nat) (objects : List ElabMemo) :
    ServerStateInv objects (startServerState fuel objects) where
  objectsEq := rfl
  modCacheOk := fun _ h => nomatch h
  elabMemoOk := fun _ h => nomatch h
  declCacheOk := fun _ h => nomatch h
  snapsOk := fun _ h => nomatch h

private theorem mem_take_sub {α : Type} {n : Nat} {x : α} {xs : List α}
    (h : x ∈ xs.take n) : x ∈ xs :=
  List.mem_of_mem_take h

private theorem upsertModPrefix_inv {objects : List ElabMemo} {cache : List ModPrefixEntry} {e : ModPrefixEntry}
    (hc : ∀ x ∈ cache, ModPrefixEntryInv objects x) (he : ModPrefixEntryInv objects e) :
    ∀ x ∈ upsertModPrefix cache e, ModPrefixEntryInv objects x := by
  intro x hx
  unfold upsertModPrefix at hx
  have hx' := mem_take_sub hx
  cases List.mem_cons.mp hx' with
  | inl hEq => subst hEq; exact he
  | inr hFilt => exact hc x (List.mem_filter.mp hFilt).1

private theorem upsertDeclPrefix_inv {objects : List ElabMemo} {cache : List DeclPrefixEntry} {e : DeclPrefixEntry}
    (hc : ∀ x ∈ cache, DeclPrefixEntryInv objects x) (he : DeclPrefixEntryInv objects e) :
    ∀ x ∈ upsertDeclPrefix cache e, DeclPrefixEntryInv objects x := by
  intro x hx
  unfold upsertDeclPrefix at hx
  have hx' := mem_take_sub hx
  cases List.mem_cons.mp hx' with
  | inl hEq => subst hEq; exact he
  | inr hFilt => exact hc x (List.mem_filter.mp hFilt).1

private theorem upsertSnapshot_false_inv {snaps : List DocSnapshot} {s : DocSnapshot}
    (hs : ∀ x ∈ snaps, x.checkedOk = true → AcceptedSnapshotSound x)
    (hFalse : s.checkedOk = false) :
    ∀ x ∈ upsertSnapshot snaps s, x.checkedOk = true → AcceptedSnapshotSound x := by
  intro x hx hOk
  unfold upsertSnapshot at hx
  cases List.mem_cons.mp hx with
  | inl hEq => subst hEq; rw [hFalse] at hOk; cases hOk
  | inr hFilt => exact hs x (List.mem_filter.mp hFilt).1 hOk

private theorem upsertSnapshot_true_inv {snaps : List DocSnapshot} {s : DocSnapshot}
    (hs : ∀ x ∈ snaps, x.checkedOk = true → AcceptedSnapshotSound x)
    (hSound : AcceptedSnapshotSound s) :
    ∀ x ∈ upsertSnapshot snaps s, x.checkedOk = true → AcceptedSnapshotSound x := by
  intro x hx hOk
  unfold upsertSnapshot at hx
  cases List.mem_cons.mp hx with
  | inl hEq => subst hEq; exact hSound
  | inr hFilt => exact hs x (List.mem_filter.mp hFilt).1 hOk

theorem parseSurfaceChars_impMods {cs : List Char} {m : SurfaceModule}
    (h : ParsesSurfaceCharSource cs m) :
    m.effectiveImportSpecs.map (·.mod) = m.imports.map Prod.snd := by
  unfold ParsesSurfaceCharSource parseSurfaceChars at h
  obtain ⟨toks, _, hMod⟩ := except_bind_ok h
  unfold parseSurfaceModuleTokens at hMod
  obtain ⟨r1, _, h1⟩ := except_bind_ok hMod
  obtain ⟨p2, _, h2⟩ := except_bind_ok h1; rcases p2 with ⟨mname, r2⟩
  obtain ⟨p3, _, h3⟩ := except_bind_ok h2; rcases p3 with ⟨specs, r3⟩
  obtain ⟨p4, _, h4⟩ := except_bind_ok h3; rcases p4 with ⟨items, r4⟩
  cases r4 with
  | cons _ _ => cases h4
  | nil =>
      obtain ⟨aliases, _, h5⟩ := except_bind_ok h4
      obtain ⟨decls, _, h6⟩ := except_bind_ok h5
      simp only [Except.ok.injEq] at h6
      subst h6
      unfold SurfaceModule.effectiveImportSpecs
      cases specs with
      | nil => rfl
      | cons s ss =>
          simp [List.map_map, Function.comp_def]

private theorem loadSurfaceMod_nonempty {fuel : Nat} {files : ModName → Option (List Char)}
    {root : ModName} {revMods : List SurfaceModule}
    (h : loadSurfaceMod fuel files [] [] root = .ok revMods) :
    ∃ r revDeps, revMods = r :: revDeps ∧ r.name = root := by
  cases fuel with
  | zero => cases h
  | succ f =>
      simp only [loadSurfaceMod, hasLoadedSurface, memMod, Bool.false_eq_true, ↓reduceIte] at h
      cases hFile : files root with
      | none => rw [hFile] at h; cases h
      | some cs =>
          rw [hFile] at h
          obtain ⟨m, _, h1⟩ := except_bind_ok h
          cases hNm : modNameEq m.name root with
          | false => rw [hNm] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; cases h1
          | true =>
              rw [hNm] at h1; simp only [↓reduceIte] at h1
              obtain ⟨acc', _, h2⟩ := except_bind_ok h1
              injection h2 with hEq
              exact ⟨m, acc', hEq.symm, modNameEq_true_iff.mp hNm⟩

theorem loadSurfaceModuleGraph_split {fuel : Nat} {files : ModName → Option (List Char)}
    {root : ModName} {surfaceMods : List SurfaceModule}
    (h : loadSurfaceModuleGraph fuel files root = .ok surfaceMods) :
    ∃ deps rootMod,
      surfaceMods.reverse = rootMod :: deps.reverse ∧
      surfaceMods = deps ++ [rootMod] ∧
      rootMod.name = root := by
  unfold loadSurfaceModuleGraph at h
  obtain ⟨revMods, hLoad, hOk⟩ := except_bind_ok h
  injection hOk with hMods; subst hMods
  obtain ⟨r, revDeps, hRevEq, hNm⟩ := loadSurfaceMod_nonempty hLoad
  refine ⟨revDeps.reverse, r, ?_, ?_, hNm⟩
  · rw [List.reverse_reverse, hRevEq, List.reverse_reverse]
  · rw [hRevEq, List.reverse_cons]

theorem depSourcesParsed_of_all_parse {effFiles : ModulePath → Option String} :
    ∀ (deps : List SurfaceModule),
      (∀ m ∈ deps, ∃ cs, filesToCharMap effFiles m.name = some cs ∧ ParsesSurfaceCharSource cs m) →
      DepSourcesParsed (deps.map fun dm => (dm.name, (effFiles (modNameToPath dm.name)).getD "")) deps
  | [], _ => .nil
  | dm :: rest, hAll => by
      obtain ⟨cs, hMap, hParse⟩ := hAll dm (List.mem_cons_self ..)
      unfold filesToCharMap at hMap
      cases hEff : effFiles (modNameToPath dm.name) with
      | none => rw [hEff] at hMap; cases hMap
      | some src =>
          rw [hEff] at hMap
          simp only [Option.map, Option.some.injEq] at hMap
          subst hMap
          exact ListRel2.cons ⟨rfl, by simpa [hEff] using hParse⟩
            (depSourcesParsed_of_all_parse rest (fun m hm => hAll m (List.mem_cons_of_mem dm hm)))

private theorem matchDeclPrefix_spec {fuel : Nat} {curMod : ModName} {impSpecs : List SurfaceImportSpec} :
    ∀ {env0 envEnd : SurfaceMetaEnv} {st0 stEnd : CheckState}
      {cks : List DeclCheckpoint} (decls : List SurfaceDecl),
      CheckpointsValid fuel curMod impSpecs env0 st0 cks envEnd stEnd →
      CheckpointsValid fuel curMod impSpecs env0 st0 (matchDeclPrefix cks decls)
        (match (matchDeclPrefix cks decls).getLast? with | some ck => ck.metaEnvAfter | none => env0)
        (match (matchDeclPrefix cks decls).getLast? with | some ck => ck.checkStateAfter | none => st0) ∧
      ListRel2 (fun ck d => SurfaceDecl.beqNoSpan ck.surfaceDecl d = true)
        (matchDeclPrefix cks decls) (decls.take (matchDeclPrefix cks decls).length) ∧
      decls = decls.take (matchDeclPrefix cks decls).length ++ decls.drop (matchDeclPrefix cks decls).length := by
  intro env0 envEnd st0 stEnd cks decls hValid
  refine ⟨?_, ?_, (List.take_append_drop _ decls).symm⟩
  · induction hValid generalizing decls with
    | nil =>
        cases decls <;> exact .nil
    | @cons env st ck rest envEnd stEnd hV hM hC hRest ih =>
        cases decls with
        | nil => exact .nil
        | cons d ds =>
            unfold matchDeclPrefix
            cases hBeq : SurfaceDecl.beqNoSpan ck.surfaceDecl d with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .nil
            | true =>
                simp only [↓reduceIte]
                cases hSub : matchDeclPrefix rest ds with
                | nil =>
                    simp only [List.getLast?]
                    exact .cons hV hM hC .nil
                | cons ck2 rest2 =>
                    have hSubValid := ih ds
                    rw [hSub] at hSubValid
                    have hLastEq : (ck :: ck2 :: rest2).getLast? = (ck2 :: rest2).getLast? := rfl
                    rw [hLastEq]
                    exact .cons hV hM hC hSubValid
  · induction cks generalizing env0 st0 decls with
    | nil =>
        cases decls <;> exact .nil
    | cons ck rest ih =>
        cases hValid with
        | cons _ _ _ hRest =>
            cases decls with
            | nil => exact .nil
            | cons d ds =>
                unfold matchDeclPrefix
                cases hBeq : SurfaceDecl.beqNoSpan ck.surfaceDecl d with
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .nil
                | true =>
                    simp only [↓reduceIte, List.length_cons, List.take_succ_cons]
                    exact .cons hBeq (ih ds hRest)

/-- `recordPreCheckDiagnostic` always records `checkedOk = false` and preserves `ServerStateInv`. -/
theorem recordPreCheckDiagnostic_preserves_inv {objects : List ElabMemo} {st : ServerState}
    {uri : String} {version? : Option Nat} {text : String} {diag : Diagnostic}
    (hInv : ServerStateInv objects st) :
    let out := recordPreCheckDiagnostic st uri version? text diag
    ServerStateInv objects out.1 ∧
    (findSnapshot out.1 uri).map (·.checkedOk) = some false := by
  unfold recordPreCheckDiagnostic
  refine ⟨⟨hInv.objectsEq, hInv.modCacheOk, hInv.elabMemoOk, hInv.declCacheOk, upsertSnapshot_false_inv hInv.snapsOk rfl⟩, ?_⟩
  simp [findSnapshot, upsertSnapshot]

/-- The checkpoints that `lookupKnownElabs` returns are what elaborating their declarations from the
    imports' entries gives now. -/
theorem lookupKnownElabs_elab {objects : List ElabMemo} {st : ServerState} {depEntry : ModPrefixEntry} {rootMod : SurfaceModule}
    (hInv : ServerStateInv objects st) :
    ∃ gEnd, CheckpointsElab st.fuel rootMod.name rootMod.effectiveImportSpecs depEntry.globals
      (lookupKnownElabs st depEntry rootMod) gEnd := by
  unfold lookupKnownElabs
  split
  · next hit hFind =>
      have hPred := List.find?_some hFind
      simp only [Bool.and_eq_true] at hPred
      obtain ⟨⟨⟨hMod, hFuel⟩, hSpecs⟩, hGlobals⟩ := hPred
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hElab⟩ :=
        hInv.declCacheOk hit (List.mem_of_find?_eq_some hFind)
      rw [modNameEq_true_iff.mp hMod, eq_of_beq hFuel, sameGlobals_eq hGlobals] at hElab
      obtain ⟨rest, hRest⟩ := matchDeclPrefix_prefix hit.checkpoints rootMod.decls
      rw [hRest] at hElab
      exact ⟨_, checkpointsElab_prefix
        (checkpointsElab_congr_specs (SurfaceImportSpecs.beqNoSpan_eq hSpecs) hElab)⟩
  · exact ⟨_, .nil⟩

/-- `analyzeDocument` checks the declarations with the elaborations that it kept, and the outcome is
    that of `checkDeclsIncremental`. -/
theorem checkDeclsKnown_lookup {objects : List ElabMemo} {st : ServerState} {depEntry : ModPrefixEntry}
    {depSources : List (ModName × String)} {rootMod : SurfaceModule} {pre : List DeclCheckpoint}
    {globals : List GlobalInfo} {metaEnv : SurfaceMetaEnv} {checkState : CheckState}
    {ds : List SurfaceDecl} (hInv : ServerStateInv objects st)
    (hLookup : lookupDeclPrefix st depEntry depSources rootMod = (pre, globals, metaEnv, checkState)) :
    checkDeclsKnown st.fuel rootMod.name rootMod.effectiveImportSpecs
        (knownElabs st depEntry rootMod pre)
        globals metaEnv checkState ds [] =
      checkDeclsIncremental st.fuel rootMod.name rootMod.effectiveImportSpecs
        globals metaEnv checkState ds [] := by
  cases pre with
  | nil =>
      unfold lookupDeclPrefix at hLookup
      simp only [Prod.mk.injEq] at hLookup
      obtain ⟨hNil, hGlobals, _⟩ := hLookup
      rw [hNil] at hGlobals
      obtain ⟨gEnd, hKnown⟩ := lookupKnownElabs_elab (depEntry := depEntry) (rootMod := rootMod) hInv
      rw [show globals = depEntry.globals from hGlobals.symm]
      exact checkDeclsKnown_eq hKnown
  | cons => exact checkDeclsKnown_eq .nil

/-- Looking up or checking the imports keeps the state's invariant, whether or not they check, and
    what it returns on success is what `checkDepsPrefix` returns. -/
theorem resolveDepsPrefix_inv {objects : List ElabMemo} {stOpen : ServerState} {depSources : List (ModName × String)}
    {deps : List SurfaceModule} (hInv : ServerStateInv objects stOpen)
    (hParsed : DepSourcesParsed depSources deps) :
    ServerStateInv objects (resolveDepsPrefix stOpen depSources deps).1 ∧
    (resolveDepsPrefix stOpen depSources deps).1.fuel = stOpen.fuel ∧
    ∀ entry n k, (resolveDepsPrefix stOpen depSources deps).2 = .ok (entry, n, k) →
      checkDepsPrefix objects stOpen.fuel deps =
        .ok (entry.coreDeps, entry.metaEnv, entry.globals, entry.checkState) := by
  unfold resolveDepsPrefix
  split
  · next hit hFind =>
      refine ⟨hInv, rfl, ?_⟩
      intro entry n k h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      have hPred := List.find?_some hFind
      obtain ⟨hSrcB, hFuelB⟩ := Bool.and_eq_true _ _ |>.mp hPred
      obtain ⟨hHitParsed, hHitChk⟩ := hInv.modCacheOk hit (List.mem_of_find?_eq_some hFind)
      rw [eq_of_beq hSrcB] at hHitParsed
      rwa [depSourcesParsed_det hHitParsed hParsed, eq_of_beq hFuelB] at hHitChk
  · have hMemo := elabDepModulesMemo_eq (fuel := stOpen.fuel) (blocks := []) (mods := deps)
      hInv.elabMemoOk
    dsimp only
    rw [hInv.objectsEq, hMemo.2]
    split
    · exact ⟨⟨rfl, hInv.modCacheOk, hMemo.1, hInv.declCacheOk, hInv.snapsOk⟩, rfl, fun _ _ _ h => nomatch h⟩
    · next coreDeps metaEnvDeps globalsDeps stDeps hChk =>
        refine ⟨⟨rfl, upsertModPrefix_inv hInv.modCacheOk ⟨hParsed, hChk⟩, hMemo.1, hInv.declCacheOk,
          hInv.snapsOk⟩, rfl, ?_⟩
        intro entry n k h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact hChk

/-- **End-to-End Soundness of `analyzeDocument`:**
    1. Preserves `ServerStateInv` on every code path (parse error, graph error, dep error,
       import-spec error, `.failed` open goal / kernel error, and `.allOk`).
    2. Whenever `(findSnapshot st' uri).map (·.checkedOk) = some true`, the live buffer `text`
       and its `effectiveFilesFor` dependency map form a valid `SurfaceModuleGraphValid` graph and pass
       `checkSurfaceValidatedModules` (`SurfaceModsMatch`, `allSourceDecls`, `ElaboratesDecl`, `SigWf`,
       and `AssumptionsSound`). -/
theorem analyzeDocument_checkedOk_sound {objects : List ElabMemo} {disk : WorkspaceDiskMap} {st : ServerState}
    {uri : String} {version? : Option Nat} {text : String}
    (hInv : ServerStateInv objects st) :
    let (st', _) := analyzeDocument disk st uri version? text
    ServerStateInv objects st' ∧
    ((findSnapshot st' uri).map (·.checkedOk) = some true →
      ∃ (rootMod : SurfaceModule) (surfaceMods : List SurfaceModule) (coreMods : List CoreModule)
        (metaEnv : SurfaceMetaEnv) (report : CheckCharReport),
        let files := filesToCharMap (effectiveFilesFor disk st uri version? text rootMod.name)
        ParsesSurfaceCharSource text.toList rootMod ∧
        rootMod ∈ surfaceMods ∧
        SurfaceModuleGraphValid files rootMod.name surfaceMods ∧
        (∀ m ∈ surfaceMods, ∃ cs, files m.name = some cs ∧ ParsesSurfaceCharSource cs m) ∧
        checkSurfaceValidatedModules st.fuel surfaceMods coreMods = .ok (metaEnv, report) ∧
        SurfaceModsMatch [] surfaceMods report.modules metaEnv ∧
        (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.modules ∧
         report.sig.len = report.decls.length) ∧
        (∀ cd ∈ report.decls,
          report.sig.lookup cd.declId = some cd.core ∧
          ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
          (∃ m ∈ report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
        SigWf report.sig ∧
        (AssumptionsSound report.sig report.ledger ∧
         ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId)) := by
  unfold analyzeDocument
  cases hParse : parseSurfaceChars text.toList with
  | error ferr =>
      dsimp only
      refine ⟨⟨hInv.objectsEq, hInv.modCacheOk, hInv.elabMemoOk, hInv.declCacheOk, upsertSnapshot_false_inv hInv.snapsOk rfl⟩, ?_⟩
      intro hOk; simp [findSnapshot, upsertSnapshot] at hOk
  | ok parsedMod =>
      dsimp only
      let effFiles := effectiveFilesFor disk st uri version? text parsedMod.name
      cases hGraph : loadSurfaceModuleGraph (st.fuel + 64) (filesToCharMap effFiles) parsedMod.name with
      | error ferr =>
          dsimp only
          refine ⟨⟨hInv.objectsEq, hInv.modCacheOk, hInv.elabMemoOk, hInv.declCacheOk, upsertSnapshot_false_inv hInv.snapsOk rfl⟩, ?_⟩
          intro hOk; simp [findSnapshot, upsertSnapshot] at hOk
      | ok surfaceMods =>
          dsimp only
          obtain ⟨hGraphValid, hAllParse⟩ := loadSurfaceModuleGraph_sound hGraph
          obtain ⟨deps, rootMod, hRevEq, hModsEq, hRootNm⟩ := loadSurfaceModuleGraph_split hGraph
          rw [hRevEq]
          dsimp only
          rw [List.reverse_reverse]
          have hDepsAllParse : ∀ m ∈ deps, ∃ cs, filesToCharMap effFiles m.name = some cs ∧ ParsesSurfaceCharSource cs m :=
            fun m hm => hAllParse m (by rw [hModsEq]; exact List.mem_append_left _ hm)
          let depSources : List (ModName × String) :=
            deps.map fun (dm : SurfaceModule) => (dm.name, (effFiles (modNameToPath dm.name)).getD "")
          have hCurDepParsed : DepSourcesParsed depSources deps :=
            depSourcesParsed_of_all_parse deps hDepsAllParse
          have hRootMem : rootMod ∈ surfaceMods := by
            rw [hModsEq]; exact List.mem_append_right _ (List.mem_cons_self ..)
          have hEffSelf : effFiles (modNameToPath parsedMod.name) = some text := by
            simp [effFiles, effectiveFilesFor, buildEffectiveFiles]
          have hRootEqParsed : rootMod = parsedMod := by
            obtain ⟨cs, hMap, hP⟩ := hAllParse rootMod hRootMem
            rw [hRootNm] at hMap
            unfold filesToCharMap at hMap
            rw [hEffSelf] at hMap
            simp only [Option.map, Option.some.injEq] at hMap
            subst hMap
            have hEq : Except.ok rootMod = Except.ok parsedMod := hP.symm.trans hParse
            injection hEq
          let stOpen : ServerState :=
            { st with openDocs := upsertOpenDoc st.openDocs { uri, version?, text, modName? := some parsedMod.name } }
          have hStep := resolveDepsPrefix_inv (stOpen := stOpen)
            ⟨hInv.objectsEq, hInv.modCacheOk, hInv.elabMemoOk, hInv.declCacheOk, hInv.snapsOk⟩ hCurDepParsed
          rcases hDS : resolveDepsPrefix stOpen depSources deps with ⟨stAfterDeps, res⟩
          rw [hDS] at hStep
          obtain ⟨hInvAfterDeps, hFuelAfter, hOkStep⟩ := hStep
          cases res with
          | error failed =>
              rcases failed with ⟨ferr, reusedDepElabs⟩
              try dsimp only
              refine ⟨⟨hInvAfterDeps.objectsEq, hInvAfterDeps.modCacheOk, hInvAfterDeps.elabMemoOk, hInvAfterDeps.declCacheOk,
                upsertSnapshot_false_inv hInvAfterDeps.snapsOk rfl⟩, ?_⟩
              intro hOk; simp [findSnapshot, upsertSnapshot] at hOk
          | ok triple =>
              rcases triple with ⟨depEntry, reusedDepMods, reusedDepElabs⟩
              try dsimp only
              have hDepsChkOk : checkDepsPrefix objects st.fuel deps =
                  .ok (depEntry.coreDeps, depEntry.metaEnv, depEntry.globals, depEntry.checkState) :=
                hOkStep _ _ _ rfl
              obtain ⟨hDepsVal, hDepsModList, _, _, _⟩ := checkDepsPrefix_sound hDepsChkOk
              let rootImps := rootMod.imports.map Prod.snd
              let rootImpSpecs := rootMod.effectiveImportSpecs
              have hRootParse : ParsesSurfaceCharSource text.toList rootMod := hRootEqParsed ▸ hParse
              have hRootImpsEq : rootImpSpecs.map (·.mod) = rootImps := parseSurfaceChars_impMods hRootParse
              cases hImpNames : checkImportSpecNames rootMod.name depEntry.globals rootImpSpecs with
              | error iErr =>
                  try dsimp only
                  refine ⟨⟨hInvAfterDeps.objectsEq, hInvAfterDeps.modCacheOk, hInvAfterDeps.elabMemoOk, hInvAfterDeps.declCacheOk,
                    upsertSnapshot_false_inv hInvAfterDeps.snapsOk rfl⟩, ?_⟩
                  intro hOk; simp [findSnapshot, upsertSnapshot] at hOk
              | ok u =>
                  cases u
                  try dsimp only
                  cases hLDP : lookupDeclPrefix stAfterDeps depEntry depSources rootMod with
                  | mk prevCks startRest =>
                  rcases startRest with ⟨globalsStart, metaEnvStart, checkStateStart⟩
                  try dsimp only
                  have hPrevSpec :
                      CheckpointsValid stAfterDeps.fuel rootMod.name rootImpSpecs
                        depEntry.metaEnv depEntry.checkState prevCks metaEnvStart checkStateStart ∧
                      ListRel2 (fun ck d => SurfaceDecl.beqNoSpan ck.surfaceDecl d = true)
                        prevCks (rootMod.decls.take prevCks.length) ∧
                      rootMod.decls = rootMod.decls.take prevCks.length ++ rootMod.decls.drop prevCks.length ∧
                      CheckpointsElab stAfterDeps.fuel rootMod.name rootImpSpecs
                        depEntry.globals prevCks globalsStart := by
                    unfold lookupDeclPrefix at hLDP
                    dsimp only at hLDP
                    cases hFindD : stAfterDeps.declPrefixCache.find? (fun e =>
                        modNameEq e.mod rootMod.name &&
                        e.depSources == depSources &&
                        e.fuel == stAfterDeps.fuel &&
                        decide (e.impMods = rootMod.imports.map Prod.snd) &&
                        SurfaceImportSpecs.beqNoSpan e.impSpecs rootMod.effectiveImportSpecs) with
                    | none =>
                        rw [hFindD] at hLDP
                        simp only [List.getLast?, Prod.mk.injEq] at hLDP
                        obtain ⟨rfl, rfl, rfl, rfl⟩ := hLDP
                        exact ⟨.nil, .nil, rfl, .nil⟩
                    | some hitD =>
                        have hMemD := List.mem_of_find?_eq_some hFindD
                        have hPredD := List.find?_some hFindD
                        rw [hFindD] at hLDP
                        dsimp only at hLDP
                        have hPrevEq : prevCks = matchDeclPrefix hitD.checkpoints rootMod.decls :=
                          (congrArg Prod.fst hLDP).symm
                        have hMetaStartEq : metaEnvStart =
                            (match (matchDeclPrefix hitD.checkpoints rootMod.decls).getLast? with
                             | some ck => ck.metaEnvAfter
                             | none => depEntry.metaEnv) := by
                          have h1 := (congrArg (fun p => p.2.2.1) hLDP).symm
                          dsimp only at h1
                          cases hLast : (matchDeclPrefix hitD.checkpoints rootMod.decls).getLast? <;>
                            rw [hLast] at h1 <;> exact h1
                        have hStStartEq : checkStateStart =
                            (match (matchDeclPrefix hitD.checkpoints rootMod.decls).getLast? with
                             | some ck => ck.checkStateAfter
                             | none => depEntry.checkState) := by
                          have h1 := (congrArg (fun p => p.2.2.2) hLDP).symm
                          dsimp only at h1
                          cases hLast : (matchDeclPrefix hitD.checkpoints rootMod.decls).getLast? <;>
                            rw [hLast] at h1 <;> exact h1
                        have hGlobStartEq : globalsStart =
                            (match (matchDeclPrefix hitD.checkpoints rootMod.decls).getLast? with
                             | some ck => ck.globalsAfter
                             | none => depEntry.globals) := by
                          have h1 := (congrArg (fun p => p.2.1) hLDP).symm
                          dsimp only at h1
                          cases hLast : (matchDeclPrefix hitD.checkpoints rootMod.decls).getLast? <;>
                            rw [hLast] at h1 <;> exact h1
                        rw [hPrevEq, hMetaStartEq, hStStartEq, hGlobStartEq]
                        obtain ⟨hP3, hSpecsBeq⟩ := Bool.and_eq_true _ _ |>.mp hPredD
                        obtain ⟨hP2, _⟩ := Bool.and_eq_true _ _ |>.mp hP3
                        obtain ⟨hP1, hFuelDBeq⟩ := Bool.and_eq_true _ _ |>.mp hP2
                        obtain ⟨hModBeq, hSrcDBeq⟩ := Bool.and_eq_true _ _ |>.mp hP1
                        have hModEq : hitD.mod = rootMod.name := modNameEq_true_iff.mp hModBeq
                        have hSrcDEq : hitD.depSources = depSources := eq_of_beq hSrcDBeq
                        have hFuelDEq : hitD.fuel = stAfterDeps.fuel := eq_of_beq hFuelDBeq
                        have hSpecsErase := SurfaceImportSpecs.beqNoSpan_eq hSpecsBeq
                        obtain ⟨surfaceDeps0, coreDeps0, metaEnv0, stDeps0, envEnd0, stEnd0, gEnd0,
                          hParsed0, hChk0, _, hCks0, hElab0⟩ := hInvAfterDeps.declCacheOk hitD hMemD
                        rw [hSrcDEq] at hParsed0
                        have hDeps0Eq : surfaceDeps0 = deps := depSourcesParsed_det hParsed0 hCurDepParsed
                        rw [hDeps0Eq, hFuelDEq, hFuelAfter] at hChk0
                        have hDet := hChk0.symm.trans hDepsChkOk
                        injection hDet with hTuple
                        have hMetaEq : metaEnv0 = depEntry.metaEnv :=
                          congrArg (fun p => p.2.1) hTuple
                        have hStEq : stDeps0 = depEntry.checkState :=
                          congrArg (fun p => p.2.2.2) hTuple
                        have hGlobEq : hitD.globalsDeps = depEntry.globals :=
                          congrArg (fun p => p.2.2.1) hTuple
                        rw [hModEq, hFuelDEq, hMetaEq, hStEq] at hCks0
                        rw [hModEq, hFuelDEq, hGlobEq] at hElab0
                        have hCksRootSpecs := checkpointsValid_congr_specs hSpecsErase hCks0
                        obtain ⟨hV, hF2, hSp⟩ := matchDeclPrefix_spec rootMod.decls hCksRootSpecs
                        obtain ⟨restD, hRestD⟩ := matchDeclPrefix_prefix hitD.checkpoints rootMod.decls
                        rw [hRestD] at hElab0
                        exact ⟨hV, hF2, hSp,
                          checkpointsElab_prefix (checkpointsElab_congr_specs hSpecsErase hElab0)⟩
                  obtain ⟨hPrevValid, hPrevF2, hSplitDecls, hPrevElab⟩ := hPrevSpec
                  have hIncrElab := checkDeclsIncremental_elab stAfterDeps.fuel rootMod.name rootImpSpecs
                    globalsStart globalsStart metaEnvStart checkStateStart
                    (rootMod.decls.drop prevCks.length) [] .nil
                  have hIncrSpec := checkDeclsIncremental_spec stAfterDeps.fuel rootMod.name rootImpSpecs
                    globalsStart metaEnvStart metaEnvStart checkStateStart checkStateStart
                    (rootMod.decls.drop prevCks.length) [] .nil
                  rw [checkDeclsKnown_lookup hInvAfterDeps hLDP]
                  cases hIncr : checkDeclsIncremental stAfterDeps.fuel rootMod.name rootImpSpecs
                      globalsStart metaEnvStart checkStateStart (rootMod.decls.drop prevCks.length) [] with
                  | failed okPrefixCks globalsAtFail stAtFail failedAndRest ferr =>
                      rw [hIncr] at hIncrSpec hIncrElab
                      obtain ⟨metaEnvFail, hOkPrefValid⟩ := hIncrSpec
                      have hAllPrefValid := checkpointsValid_append hPrevValid hOkPrefValid
                      have hDeclEntryInv : DeclPrefixEntryInv objects
                          { mod := rootMod.name, depSources := depSources, impMods := rootImps,
                            impSpecs := rootImpSpecs, fuel := stAfterDeps.fuel,
                            globalsDeps := depEntry.globals,
                            checkpoints := prevCks ++ okPrefixCks } :=
                        ⟨deps, depEntry.coreDeps, depEntry.metaEnv, depEntry.checkState,
                         metaEnvFail, stAtFail, globalsAtFail, hCurDepParsed,
                         by rw [hFuelAfter]; exact hDepsChkOk,
                         hRootImpsEq.symm, hAllPrefValid, checkpointsElab_append hPrevElab hIncrElab⟩
                      try dsimp only
                      refine ⟨⟨hInvAfterDeps.objectsEq, hInvAfterDeps.modCacheOk, hInvAfterDeps.elabMemoOk,
                        upsertDeclPrefix_inv hInvAfterDeps.declCacheOk hDeclEntryInv,
                        upsertSnapshot_false_inv hInvAfterDeps.snapsOk rfl⟩, ?_⟩
                      intro hOk; simp [findSnapshot, upsertSnapshot] at hOk
                  | allOk newCks globalsEnd metaEnvEnd stEnd =>
                      rw [hIncr] at hIncrSpec hIncrElab
                      obtain ⟨hNewValid, _⟩ := hIncrSpec
                      have hAllValid := checkpointsValid_append hPrevValid hNewValid
                      have hDeclEntryInv : DeclPrefixEntryInv objects
                          { mod := rootMod.name, depSources := depSources, impMods := rootImps,
                            impSpecs := rootImpSpecs, fuel := stAfterDeps.fuel,
                            globalsDeps := depEntry.globals,
                            checkpoints := prevCks ++ newCks } :=
                        ⟨deps, depEntry.coreDeps, depEntry.metaEnv, depEntry.checkState,
                         metaEnvEnd, stEnd, globalsEnd, hCurDepParsed,
                         by rw [hFuelAfter]; exact hDepsChkOk,
                         hRootImpsEq.symm, hAllValid, checkpointsElab_append hPrevElab hIncrElab⟩
                      have hPrevTargetVal :
                          checkSurfaceDeclsMatches (st.fuel + 512) rootMod.name rootImpSpecs
                            depEntry.metaEnv (rootMod.decls.take prevCks.length) (prevCks.map (·.coreDecl)) =
                          .ok metaEnvStart := by
                        rw [← hFuelAfter]
                        exact checkpointsValid_match_target hPrevValid hPrevF2
                      have hPrevChk :
                          checkModDecls st.fuel rootMod.name (rootImpSpecs.map (·.mod))
                            depEntry.checkState (prevCks.map (·.coreDecl)) =
                          .ok checkStateStart := by
                        rw [← hFuelAfter]
                        exact (checkpointsValid_to_checks hPrevValid).2
                      have hIncrFuel :
                          checkDeclsIncremental st.fuel rootMod.name rootImpSpecs
                            globalsStart metaEnvStart checkStateStart (rootMod.decls.drop prevCks.length) [] =
                          .allOk newCks globalsEnd metaEnvEnd stEnd := by
                        rw [← hFuelAfter]; exact hIncr
                      obtain ⟨hCert, hMatch, hCov, hElab, hSig, hAssump⟩ :=
                        checkDeclsIncremental_allOk_sound hDepsVal hDepsModList rfl rfl
                          hRootImpsEq hSplitDecls hPrevTargetVal hPrevChk hIncrFuel
                      let curCoreMod : CoreModule :=
                        { name := rootMod.name, imports := rootMod.imports,
                          decls := (prevCks ++ newCks).map (·.coreDecl) }
                      have hCurCoreModEq :
                          ({ name := rootMod.name, imports := rootMod.imports,
                             decls := prevCks.map (·.coreDecl) ++ newCks.map (·.coreDecl) } : CoreModule) =
                          curCoreMod := by
                        simp [curCoreMod, List.map_append]
                      rw [hCurCoreModEq] at hCert hMatch hCov hElab hSig hAssump
                      rw [← hModsEq] at hCert hMatch
                      have hGraphRoot :
                          SurfaceModuleGraphValid (filesToCharMap (effectiveFilesFor disk st uri version? text rootMod.name))
                            rootMod.name surfaceMods := by
                        simpa [effFiles, hRootEqParsed] using hGraphValid
                      have hParseRoot :
                          ∀ m ∈ surfaceMods, ∃ cs,
                            filesToCharMap (effectiveFilesFor disk st uri version? text rootMod.name) m.name = some cs ∧
                            ParsesSurfaceCharSource cs m := by
                        simpa [effFiles, hRootEqParsed] using hAllParse
                      have hFilesSelf :
                          filesToCharMap (effectiveFilesFor disk st uri version? text rootMod.name) rootMod.name =
                            some text.toList := by
                        simp [filesToCharMap, effectiveFilesFor, buildEffectiveFiles]
                      let fullRep := reportOfCheckState (depEntry.coreDeps ++ [curCoreMod]) stEnd
                      have hSnapSound : AcceptedSnapshotSound
                          { uri := uri, version? := version?, text := text, modName? := some rootMod.name,
                            goals := [], diagnostics := [], checkedOk := true } :=
                          ⟨filesToCharMap (effectiveFilesFor disk st uri version? text rootMod.name),
                           st.fuel, rootMod, surfaceMods, depEntry.coreDeps ++ [curCoreMod], metaEnvEnd, fullRep,
                           rfl, rfl, rfl, hFilesSelf, hRootParse, hRootMem, hGraphRoot, hParseRoot,
                           hCert, hMatch, hCov, hElab, hSig, hAssump⟩
                      try dsimp only
                      refine ⟨⟨hInvAfterDeps.objectsEq, hInvAfterDeps.modCacheOk, hInvAfterDeps.elabMemoOk,
                        upsertDeclPrefix_inv hInvAfterDeps.declCacheOk hDeclEntryInv,
                        upsertSnapshot_true_inv hInvAfterDeps.snapsOk hSnapSound⟩, ?_⟩
                      intro _
                      exact ⟨rootMod, surfaceMods, depEntry.coreDeps ++ [curCoreMod], metaEnvEnd, fullRep,
                        hRootParse, hRootMem, hGraphRoot, hParseRoot,
                        hCert, hMatch, hCov, hElab, hSig, hAssump⟩

/-- **State-Machine Soundness of `handleMessage` (`feijoa lsp` JSON-RPC dispatcher):**
    Across every JSON-RPC 2.0 request or notification (`initialize`, `didOpen`, `didChange`,
    `didSave`, `didClose`, `feijoa/goals`, `feijoa/stats`, `shutdown`, `exit`),
    `handleMessage` preserves `ServerStateInv`, so **every** snapshot in `st'.docSnapshots` with
    `checkedOk = true` satisfies `AcceptedSnapshotSound` (`SurfaceModuleGraphValid`, `SurfaceModsMatch`,
    `ElaboratesDecl`, `SigWf`, and `AssumptionsSound`). -/
theorem handleMessage_checkedOk_sound {objects : List ElabMemo} {disk : WorkspaceDiskMap} {st : ServerState}
    {msg : JsonVal} (hInv : ServerStateInv objects st) :
    let (st', _) := handleMessage disk st msg
    ServerStateInv objects st' ∧
    (∀ snap ∈ st'.docSnapshots, snap.checkedOk = true → AcceptedSnapshotSound snap) := by
  have hSame : ∀ (s : ServerState),
      s.objects = st.objects →
      s.modPrefixCache = st.modPrefixCache →
      s.elabMemo = st.elabMemo →
      s.declPrefixCache = st.declPrefixCache →
      s.docSnapshots = st.docSnapshots →
      ServerStateInv objects s :=
    fun s h0 h1 h2 h3 h4 =>
      ⟨h0.trans hInv.objectsEq, h1 ▸ hInv.modCacheOk, h2 ▸ hInv.elabMemoOk, h3 ▸ hInv.declCacheOk, h4 ▸ hInv.snapsOk⟩
  have hPres : ServerStateInv objects (handleMessage disk st msg).1 := by
    unfold handleMessage
    split
    · -- JsonVal.obj
      try dsimp only
      split
      · split <;> exact hInv
      · try dsimp only
        split
        · exact hSame _ rfl rfl rfl rfl rfl
        · split
          · split <;> exact hInv
          · split
            · split <;> exact hInv
            · split
              · split <;> exact hSame _ rfl rfl rfl rfl rfl
              · exact hInv
              · split <;> exact hSame _ rfl rfl rfl rfl rfl
              · -- didOpen
                split
                · split
                  · exact (analyzeDocument_checkedOk_sound hInv).1
                  · exact hInv
                · exact hInv
              · -- didChange
                split
                · split
                  · split
                    · exact (analyzeDocument_checkedOk_sound hInv).1
                    · exact hInv
                  · exact hInv
                · exact hInv
              · -- didSave
                split
                · split
                  · exact (analyzeDocument_checkedOk_sound hInv).1
                  · split
                    · exact (analyzeDocument_checkedOk_sound hInv).1
                    · exact hInv
                · exact hInv
              · -- didClose
                split
                · refine ⟨hInv.objectsEq, hInv.modCacheOk, hInv.elabMemoOk, hInv.declCacheOk, ?_⟩
                  intro snap hMem hOk
                  exact hInv.snapsOk snap (List.mem_filter.mp hMem).1 hOk
                · exact hInv
              all_goals
                repeat (first | exact hInv | exact hSame _ rfl rfl rfl rfl rfl | split)
    · exact hInv
  exact ⟨hPres, hPres.snapsOk⟩

/-- `handleRawMessage` preserves `ServerStateInv` and `AcceptedSnapshotSound` on arbitrary inputs. -/
theorem handleRawMessage_checkedOk_sound {objects : List ElabMemo} {disk : WorkspaceDiskMap} {st : ServerState}
    {rawBody : String} (hInv : ServerStateInv objects st) :
    let (st', _) := handleRawMessage disk st rawBody
    ServerStateInv objects st' ∧
    (∀ snap ∈ st'.docSnapshots, snap.checkedOk = true → AcceptedSnapshotSound snap) := by
  unfold handleRawMessage
  cases parseJson rawBody with
  | error _ => exact ⟨hInv, hInv.snapsOk⟩
  | ok j => exact handleMessage_checkedOk_sound hInv

end Feijoa.LSP
