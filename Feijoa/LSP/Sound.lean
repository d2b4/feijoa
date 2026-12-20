import Feijoa.CLI
import Feijoa.LSP.Protocol
import Feijoa.LSP.Index
import Feijoa.LSP.Server
import Feijoa.LSP.IO.Sound
import Feijoa.LSP.BeqSound
import Feijoa.LSP.CheckpointElab

/-!
# Soundness of `feijoa lsp`'s Incremental Prefix Checker (`Feijoa.LSP.Sound`, Issue #138)

Proves end-to-end soundness of `Feijoa.LSP.Server`'s incremental dependency-prefix and
declaration-prefix checking pipeline:

1. **Total structural AST equality (`[propext]`):**
   - `V2Tactic.beq_eq`, `V2Expr.beq_eq`, `V2Param.beq_eq`
   - `V2Decl.beqNoSpan_eq : V2Decl.beqNoSpan d1 d2 = true → d1.eraseSpan = d2.eraseSpan`
   - `V2ImportSpecs.beqNoSpan_eq : V2ImportSpecs.beqNoSpan ss1 ss2 = true → ss1.map V2ImportSpec.eraseSpan = ss2.map V2ImportSpec.eraseSpan`
2. **Span-insensitive validator congruence (`[propext, Quot.sound]`):**
   - `checkV2DeclMatches_congr`: `checkV2DeclMatches` acceptance is invariant under
     `V2Decl.eraseSpan` and `V2ImportSpec.eraseSpan`.
3. **Incremental stage soundness (`[propext, Quot.sound]`):**
   - `checkDepsPrefix_sound`: `checkDepsPrefix` establishes `V2ModsMatch`, `checkSModules`, and `SigWf`.
   - `checkDeclsIncremental_allOk_sound`: resuming `checkDeclsIncremental` from any verified
     declaration prefix agrees with `checkV2ValidatedModules` over `v2Deps ++ [rootMod]`,
     yielding `V2ModsMatch`, `allSourceDecls` coverage, `ElaboratesDecl`, `SigWf`, and
     `AssumptionsSound`.
4. **Stateful LSP server invariant & accepting-snapshot soundness:**
   - `ServerStateInv`: inductive cache invariant satisfied by `initServerState` and preserved
     across `recordPreCheckDiagnostic`, `analyzeDocument`, `handleMessage`, and `handleRawMessage`.
   - `analyzeDocument_checkedOk_sound` & `handleMessage_checkedOk_sound`: every document snapshot
     marked `checkedOk = true` is backed by a verified `V2ModuleGraphValid` + `checkV2ValidatedModules`
     derivation (`V2ModsMatch`, `ElaboratesDecl`, `SigWf`, `AssumptionsSound`).
-/

namespace Feijoa.LSP

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

/-! ## 2. Span-Insensitive Congruence of `checkV2DeclMatches` -/

private def eraseCtxImpSpans (ctx : ValCtx) : ValCtx :=
  { ctx with impSpecs := ctx.impSpecs.map V2ImportSpec.eraseSpan }

private theorem varVisibleUnqual_erase (ctx : ValCtx) (x : Name) :
    varVisibleUnqual (eraseCtxImpSpans ctx) x = varVisibleUnqual ctx x := by
  simp [varVisibleUnqual, eraseCtxImpSpans, resolveVisibleUnqual_eraseSpan]

private theorem varResolvesToImport_erase (ctx : ValCtx) (m : ModName) (x : Name) :
    varResolvesToImport (eraseCtxImpSpans ctx) m x = varResolvesToImport ctx m x := by
  simp [varResolvesToImport, eraseCtxImpSpans, resolveVisibleUnqual_eraseSpan]

private theorem lookupMetaLvlAritySpecs_erase (env : V2MetaEnv) (curMod : ModName)
    (specs : List V2ImportSpec) (x : Name) :
    lookupMetaLvlAritySpecs env curMod (specs.map V2ImportSpec.eraseSpan) x =
      lookupMetaLvlAritySpecs env curMod specs x := by
  simp [lookupMetaLvlAritySpecs, resolveVisibleUnqual_eraseSpan]

private theorem lookupMetaModesSpecs_erase (env : V2MetaEnv) (curMod : ModName)
    (specs : List V2ImportSpec) (x : Name) :
    lookupMetaModesSpecs env curMod (specs.map V2ImportSpec.eraseSpan) x =
      lookupMetaModesSpecs env curMod specs x := by
  simp [lookupMetaModesSpecs, resolveVisibleUnqual_eraseSpan]

private theorem eraseCtx_metaEnv (ctx : ValCtx) : (eraseCtxImpSpans ctx).metaEnv = ctx.metaEnv := rfl
private theorem eraseCtx_curMod (ctx : ValCtx) : (eraseCtxImpSpans ctx).curMod = ctx.curMod := rfl
private theorem eraseCtx_impMods (ctx : ValCtx) : (eraseCtxImpSpans ctx).impMods = ctx.impMods := rfl
private theorem eraseCtx_impSpecs (ctx : ValCtx) :
    (eraseCtxImpSpans ctx).impSpecs = ctx.impSpecs.map V2ImportSpec.eraseSpan := rfl
private theorem eraseCtx_tctx (ctx : ValCtx) : (eraseCtxImpSpans ctx).tctx = ctx.tctx := rfl
private theorem eraseCtx_letEnv (ctx : ValCtx) : (eraseCtxImpSpans ctx).letEnv = ctx.letEnv := rfl
private theorem eraseCtx_recCtx (ctx : ValCtx) : (eraseCtxImpSpans ctx).recCtx = ctx.recCtx := rfl

private theorem nameMatchable_erase (ctx : ValCtx) (x : Name) :
    nameMatchable (eraseCtxImpSpans ctx) x = nameMatchable ctx x := rfl

private theorem noGlobalUnqual_erase (ctx : ValCtx) (x : Name) :
    noGlobalUnqual (eraseCtxImpSpans ctx) x = noGlobalUnqual ctx x := by
  simp [noGlobalUnqual, eraseCtxImpSpans, resolveVisibleUnqual_eraseSpan]

private theorem implicitGlobalHead_erase (ctx : ValCtx) (e : V2Expr) :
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

private theorem eraseCtx_bindLet (ctx : ValCtx) (x : Name) (e : V2Expr) :
    (eraseCtxImpSpans ctx).bindLet x e = eraseCtxImpSpans (ctx.bindLet x e) := rfl

private theorem eraseCtx_withRec (ctx : ValCtx) (rc : Option RecCtx) :
    (eraseCtxImpSpans ctx).withRec rc = eraseCtxImpSpans (ctx.withRec rc) := rfl

private theorem eraseCtx_bindScrut (ctx : ValCtx) (s : Name) (pats : List Name) (rhs : V2Expr) :
    (eraseCtxImpSpans ctx).bindScrut s pats rhs = eraseCtxImpSpans (ctx.bindScrut s pats rhs) := by
  unfold ValCtx.bindScrut
  split <;> rfl

private theorem checkMotive_erase {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go (eraseCtxImpSpans ctx) e v1 = go ctx e v1)
    (ctx : ValCtx) (m? : Option (Name × V2Expr)) (x : Name) (C' : SExpr) :
    checkMotive go (eraseCtxImpSpans ctx) m? x C' = checkMotive go ctx m? x C' := by
  unfold checkMotive
  cases m? with
  | none => rfl
  | some p =>
      rcases p with ⟨mx, C⟩
      dsimp only
      rw [eraseCtx_bindVar, ih (ctx.bindVar x) C C']

private theorem checkOpt_erase {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go (eraseCtxImpSpans ctx) e v1 = go ctx e v1)
    (ctx : ValCtx) (a? : Option V2Expr) (A' : SExpr) :
    checkOpt go (eraseCtxImpSpans ctx) a? A' = checkOpt go ctx a? A' := by
  cases a? with
  | none => rfl
  | some A => exact ih ctx A A'

private theorem checkV2InstFill_erase (ctx : ValCtx) (fuel : Nat) (a : SExpr) :
    checkV2InstFill (eraseCtxImpSpans ctx) fuel a = checkV2InstFill ctx fuel a := rfl

private theorem checkV2Args_erase {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go (eraseCtxImpSpans ctx) e v1 = go ctx e v1)
    (ctx : ValCtx) :
    ∀ (ms : List BinderMode) (v2s : List V2Expr) (v1s : List SExpr),
      checkV2Args go (eraseCtxImpSpans ctx) ms v2s v1s = checkV2Args go ctx ms v2s v1s
  | [], [], [] => rfl
  | .implicit :: ms, v2s, _ :: v1s => checkV2Args_erase ih ctx ms v2s v1s
  | .explicit :: ms, a2 :: v2s, a1 :: v1s => by
      simp only [checkV2Args_consExp, ih ctx a2 a1, checkV2Args_erase ih ctx ms v2s v1s]
  | [], a2 :: v2s, a1 :: v1s => by
      simp only [checkV2Args_consExtra, ih ctx a2 a1, checkV2Args_erase ih ctx [] v2s v1s]
  | .inst :: ms, v2s, a1 :: v1s => by
      have h1 : ∀ c : ValCtx, checkV2Args go c (.inst :: ms) v2s (a1 :: v1s) =
          (match splitInstArg v2s with
           | some (a2, v2s') =>
               match go c a2 a1 with
               | true => checkV2Args go c ms v2s' v1s
               | false => false
           | none =>
               match checkV2InstFill c instFillFuel a1 with
               | true => checkV2Args go c ms v2s v1s
               | false => false) := by intro c; cases v2s <;> rfl
      rw [h1, h1]
      cases splitInstArg v2s with
      | some p =>
          obtain ⟨a2, v2s'⟩ := p
          dsimp only
          rw [ih ctx a2 a1, checkV2Args_erase ih ctx ms v2s' v1s]
      | none =>
          dsimp only
          rw [checkV2InstFill_erase ctx instFillFuel a1, checkV2Args_erase ih ctx ms v2s v1s]
  | .implicit :: _, [], [] => rfl
  | .explicit :: _, [], [] => rfl
  | .inst :: _, [], [] => rfl
  | .implicit :: _, _ :: _, [] | .explicit :: _, [], _ :: _
  | .explicit :: _, _ :: _, [] | [], [], _ :: _ | [], _ :: _, []
  | .inst :: _, _ :: _, [] => rfl

private theorem checkV2ProjLoop_erase {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go (eraseCtxImpSpans ctx) e v1 = go ctx e v1)
    (ctx : ValCtx) (e : V2Expr) (field : Name) :
    ∀ (fuel : Nat) (acc : List (ModName × Name)) (cur : SExpr),
      checkV2ProjLoop go (eraseCtxImpSpans ctx) e field fuel acc cur =
        checkV2ProjLoop go ctx e field fuel acc cur
  | 0, _, _ => rfl
  | fuel + 1, acc, cur => by
      dsimp only [checkV2ProjLoop, eraseCtx_metaEnv, eraseCtx_curMod, eraseCtx_impMods]
      cases peelProjStep ctx.metaEnv ctx.curMod ctx.impMods cur with
      | none => rfl
      | some triple =>
          rcases triple with ⟨pMod, pName, recv⟩
          dsimp only
          cases findStructOfProj ctx.metaEnv pMod pName with
          | none =>
              exact checkV2ProjLoop_erase ih ctx e field fuel ((pMod, pName) :: acc) recv
          | some sp =>
              rcases sp with ⟨sMod, sName⟩
              dsimp only
              rw [ih ctx e recv, checkV2ProjLoop_erase ih ctx e field fuel ((pMod, pName) :: acc) recv]
              rfl

private theorem globalSpineAligned_erase (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) :
    globalSpineAligned (eraseCtxImpSpans ctx) e v1 = globalSpineAligned ctx e v1 := by
  have hEq := fun c => checkV2GlobalSpine_eq (fun _ _ _ => true) c (collectV2App e).1 (collectV2App e).2 v1
  unfold globalSpineAligned
  rw [hEq (eraseCtxImpSpans ctx), hEq ctx]
  cases (collectV2App e).1 <;> try rfl
  case var g lvls? =>
    dsimp only
    cases collectSApp v1 with
    | mk hd1 v1Args =>
        cases hd1 <;> try rfl
        all_goals
          simp only [varVisibleUnqual_erase, varResolvesToImport_erase,
            checkV2Args_erase (go := fun _ _ _ => true) (fun _ _ _ => rfl), eraseCtx_metaEnv, eraseCtx_curMod,
            eraseCtx_impSpecs, eraseCtx_tctx,
            nameMatchable_erase, lookupMetaLvlAritySpecs_erase, lookupMetaModesSpecs_erase]
  case qvar m g lvls? =>
    dsimp only
    cases collectSApp v1 with
    | mk hd1 v1Args =>
        cases hd1 <;> try rfl
        simp only [checkV2Args_erase (go := fun _ _ _ => true) (fun _ _ _ => rfl), eraseCtx_metaEnv]

private theorem checkV2Matches_eraseImpSpans :
    ∀ (fuel : Nat) (ctx : ValCtx) (e : V2Expr) (v1 : SExpr),
      checkV2Matches fuel (eraseCtxImpSpans ctx) e v1 = checkV2Matches fuel ctx e v1
  | 0, _, _, _ => rfl
  | fuel + 1, ctx, e, v1 => by
      have ih : ∀ c e' v1', checkV2Matches fuel (eraseCtxImpSpans c) e' v1' = checkV2Matches fuel c e' v1' :=
        checkV2Matches_eraseImpSpans fuel
      dsimp only [checkV2Matches]
      have hDir : checkV2Direct (checkV2Matches fuel) (eraseCtxImpSpans ctx) e v1 =
                  checkV2Direct (checkV2Matches fuel) ctx e v1 := by
        cases e <;> unfold checkV2Direct <;>
          simp only [eraseCtx_bindVar, eraseCtx_bindRecHyp, eraseCtx_bindDim,
            varVisibleUnqual_erase, varResolvesToImport_erase,
            checkMotive_erase ih, checkOpt_erase ih, checkV2ProjLoop_erase ih, ih, checkV2AnnImplicits,
            checkV2BinOpImplicits,
            eraseCtx_metaEnv, eraseCtx_curMod, eraseCtx_impSpecs,
            eraseCtx_tctx, eraseCtx_letEnv, nameMatchable_erase,
            lookupMetaLvlAritySpecs_erase, lvlsMatchLazy_eq]
      have hLet : checkV2LetZeta (checkV2Matches fuel) (eraseCtxImpSpans ctx) e v1 =
                  checkV2LetZeta (checkV2Matches fuel) ctx e v1 := by
        cases e with
        | letIn x ty? e' body =>
            simp only [checkV2LetZeta, eraseCtx_bindLet, ih]
        | var x lvls? =>
            cases lvls? with
            | some _ => rfl
            | none =>
                dsimp only [checkV2LetZeta, eraseCtx_letEnv, eraseCtx_recCtx]
                cases lookupLet x ctx.letEnv with
                | none => rfl
                | some p =>
                    rcases p with ⟨slot, outerEnv⟩
                    cases slot with
                    | zeta e' rc? => exact ih { ctx with letEnv := boundSinceLet x ctx.letEnv ++ outerEnv, recCtx := rc? } e' v1
                    | _ => rfl
        | _ => rfl
      have hSpine : checkV2AppSpine (checkV2Matches fuel) (eraseCtxImpSpans ctx) e v1 =
                    checkV2AppSpine (checkV2Matches fuel) ctx e v1 := by
        rw [checkV2AppSpine_eq, checkV2AppSpine_eq]
        congr 1
        · congr 1
          cases (collectV2App e).1 <;> try rfl
          case var g lvls? =>
            dsimp only
            cases collectSApp v1 with
            | mk hd1 v1Args =>
                cases hd1 <;> try rfl
                all_goals
                  simp only [varVisibleUnqual_erase, varResolvesToImport_erase,
                    checkV2Args_erase ih, eraseCtx_metaEnv, eraseCtx_curMod,
                    eraseCtx_impSpecs, eraseCtx_tctx,
                    nameMatchable_erase, lookupMetaLvlAritySpecs_erase, lookupMetaModesSpecs_erase]
          case qvar m g lvls? =>
            dsimp only
            cases collectSApp v1 with
            | mk hd1 v1Args =>
                cases hd1 <;> try rfl
                simp only [checkV2Args_erase ih, eraseCtx_metaEnv]
        · cases e with
          | app f u =>
              cases v1 with
              | app f' u' => simp only [ih, implicitGlobalHead_erase, globalSpineAligned_erase]
              | _ => rfl
          | _ => rfl
      have hWrap : checkV2Wrap (checkV2Matches fuel) (eraseCtxImpSpans ctx) e v1 =
                   checkV2Wrap (checkV2Matches fuel) ctx e v1 := by
        cases v1 with
        | el u => exact ih ctx e u
        | lift u => exact ih ctx e u
        | ann u _ => exact ih ctx e u
        | _ => rfl
      have hMeth : checkV2MethodApp (checkV2Matches fuel) (eraseCtxImpSpans ctx) e v1 =
                   checkV2MethodApp (checkV2Matches fuel) ctx e v1 := by
        unfold checkV2MethodApp
        simp only [eraseCtx_metaEnv, eraseCtx_curMod, eraseCtx_impMods, eraseCtx_tctx,
          nameMatchable_erase, noGlobalUnqual_erase, checkV2Args_erase ih]
      rw [hDir, hLet, hSpine, hWrap, hMeth]

private theorem checkV2ParamsTy_erase (fuel : Nat) :
    ∀ (ps : List V2Param) (ctx : ValCtx) (retTy : V2Expr) (v1Ty : SExpr),
      checkV2ParamsTy fuel (eraseCtxImpSpans ctx) ps retTy v1Ty =
        checkV2ParamsTy fuel ctx ps retTy v1Ty
  | [], ctx, retTy, v1Ty => checkV2Matches_eraseImpSpans fuel ctx retTy v1Ty
  | p :: ps, ctx, retTy, v1Ty => by
      cases v1Ty with
      | pi x A' B' =>
          simp only [checkV2ParamsTy, checkV2Matches_eraseImpSpans, eraseCtx_bindParam,
            checkV2ParamsTy_erase fuel ps (ctx.bindParam p.name) retTy B']
      | _ => rfl

private theorem checkV2SuffixPi_erase (fuel : Nat) :
    ∀ (ps : List V2Param) (ctx : ValCtx) (body : V2Expr) (v1Body : SExpr),
      checkV2SuffixPi fuel (eraseCtxImpSpans ctx) ps body v1Body =
        checkV2SuffixPi fuel ctx ps body v1Body
  | [], ctx, body, v1Body => checkV2Matches_eraseImpSpans fuel ctx body v1Body
  | p :: ps, ctx, body, v1Body => by
      cases v1Body with
      | pi x A' body' =>
          simp only [checkV2SuffixPi, eraseCtx_bindVar,
            checkV2SuffixPi_erase fuel ps (ctx.bindVar p.name) body body']
      | _ => rfl

private theorem checkV2SuffixMotive_erase (fuel : Nat) (ctx : ValCtx) (ps : List V2Param)
    (m? : Option (Name × V2Expr)) (x : Name) (C' : SExpr) :
    checkV2SuffixMotive fuel (eraseCtxImpSpans ctx) ps m? x C' =
      checkV2SuffixMotive fuel ctx ps m? x C' := by
  cases m? with
  | none => rfl
  | some p =>
      rcases p with ⟨mx, C⟩
      simp only [checkV2SuffixMotive, eraseCtx_bindVar, checkV2SuffixPi_erase]

private theorem checkV2SuffixLam_erase (fuel : Nat) :
    ∀ (ps : List V2Param) (ctx : ValCtx) (body : V2Expr) (v1Body : SExpr),
      checkV2SuffixLam fuel (eraseCtxImpSpans ctx) ps body v1Body =
        checkV2SuffixLam fuel ctx ps body v1Body
  | [], ctx, body, v1Body => checkV2Matches_eraseImpSpans fuel ctx body v1Body
  | p :: ps, ctx, body, v1Body => by
      cases v1Body with
      | lam x A' body' =>
          simp only [checkV2SuffixLam, eraseCtx_bindVar,
            checkV2SuffixLam_erase fuel ps (ctx.bindVar p.name) body body']
      | _ => rfl

private theorem checkV2BodyRecMatch_erase (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo) (body : V2Expr) :
    ∀ (v1Body : SExpr),
      checkV2BodyRecMatch fuel (eraseCtxImpSpans ctx) sd body v1Body =
        checkV2BodyRecMatch fuel ctx sd body v1Body := by
  intro v1Body
  induction v1Body with
  | el v1 ih => exact ih
  | lift v1 ih => exact ih
  | ann v1 _ ih => exact ih
  | natRec x C' z' k' r s' sc' =>
      unfold checkV2BodyRecMatch
      split
      · simp only [checkMotive_erase (checkV2Matches_eraseImpSpans fuel),
          eraseCtx_bindScrut, eraseCtx_bindVar, eraseCtx_bindRecHyp, eraseCtx_withRec, checkV2Matches_eraseImpSpans]
      · rfl
  | listRec x C' z' h' t' r c' sc' =>
      unfold checkV2BodyRecMatch
      split
      · simp only [checkMotive_erase (checkV2Matches_eraseImpSpans fuel),
          eraseCtx_bindScrut, eraseCtx_bindVar, eraseCtx_bindRecHyp, eraseCtx_withRec, checkV2Matches_eraseImpSpans]
      · rfl
  | _ => rfl

private theorem checkV2BodyRecLetCore_erase (fuel : Nat) (sd : SelfDeclInfo)
    (x : Name) (ty? : Option V2Expr) (eVal body : V2Expr)
    {go1 go2 : ValCtx → SelfDeclInfo → SExpr → Bool}
    (hgo : ∀ c s v, go1 (eraseCtxImpSpans c) s v = go2 c s v)
    (ctx : ValCtx) (v1 : SExpr) :
    checkV2BodyRecLetCore fuel (eraseCtxImpSpans ctx) sd x ty? eVal body go1 v1 =
      checkV2BodyRecLetCore fuel ctx sd x ty? eVal body go2 v1 := by
  dsimp only [checkV2BodyRecLetCore]
  simp only [eraseCtx_bindLet, eraseCtx_bindVar, hgo,
    checkOpt_erase (checkV2Matches_eraseImpSpans fuel), checkV2Matches_eraseImpSpans]

private theorem checkV2BodyRecLet_erase (fuel : Nat) (sd : SelfDeclInfo)
    (x : Name) (ty? : Option V2Expr) (eVal body : V2Expr)
    {go1 go2 : ValCtx → SelfDeclInfo → SExpr → Bool}
    (hgo : ∀ c s v, go1 (eraseCtxImpSpans c) s v = go2 c s v)
    (ctx : ValCtx) :
    ∀ (v1 : SExpr),
      checkV2BodyRecLet fuel (eraseCtxImpSpans ctx) sd x ty? eVal body go1 v1 =
        checkV2BodyRecLet fuel ctx sd x ty? eVal body go2 v1 := by
  intro v1
  induction v1 with
  | el v1' ih => exact ih
  | lift v1' ih => exact ih
  | ann v1' _ ih => exact ih
  | _ => exact checkV2BodyRecLetCore_erase fuel sd x ty? eVal body hgo ctx _

private theorem checkV2BodyRec_erase (fuel : Nat) :
    ∀ (body : V2Expr) (ctx : ValCtx) (sd : SelfDeclInfo) (v1Body : SExpr),
      checkV2BodyRec fuel (eraseCtxImpSpans ctx) sd body v1Body =
        checkV2BodyRec fuel ctx sd body v1Body
  | body, ctx, sd, v1Body => by
      cases body with
      | letIn x ty? eVal inner =>
          exact checkV2BodyRecLet_erase fuel sd x ty? eVal inner
            (fun c s v => checkV2BodyRec_erase fuel inner c s v) ctx v1Body
      | _ => exact checkV2BodyRecMatch_erase fuel ctx sd _ v1Body

private theorem checkV2BodyRecSuf_erase (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo)
    (q : V2Param) (qs : List V2Param) (body : V2Expr) :
    ∀ (v1Body : SExpr),
      checkV2BodyRecSuf fuel (eraseCtxImpSpans ctx) sd q qs body v1Body =
        checkV2BodyRecSuf fuel ctx sd q qs body v1Body := by
  intro v1Body
  induction v1Body with
  | el v1 ih => exact ih
  | lift v1 ih => exact ih
  | ann v1 _ ih => exact ih
  | natRec x C' z' k' r s' sc' =>
      unfold checkV2BodyRecSuf
      split
      · simp only [checkV2SuffixMotive_erase, checkV2SuffixLam_erase,
          eraseCtx_bindScrut, eraseCtx_bindVar, eraseCtx_bindRecHyp, eraseCtx_withRec, checkV2Matches_eraseImpSpans]
      · rfl
  | listRec x C' z' h' t' r c' sc' =>
      unfold checkV2BodyRecSuf
      split
      · simp only [checkV2SuffixMotive_erase, checkV2SuffixLam_erase,
          eraseCtx_bindScrut, eraseCtx_bindVar, eraseCtx_bindRecHyp, eraseCtx_withRec, checkV2Matches_eraseImpSpans]
      · rfl
  | _ => rfl

private theorem checkV2ParamsBody_erase (fuel : Nat) :
    ∀ (ps : List V2Param) (ctx : ValCtx) (sd? : Option SelfDeclInfo) (body : V2Expr) (v1Body : SExpr),
      checkV2ParamsBody fuel (eraseCtxImpSpans ctx) sd? ps body v1Body =
        checkV2ParamsBody fuel ctx sd? ps body v1Body
  | [], ctx, sd?, body, v1Body => by
      cases sd? with
      | none =>
          simp only [checkV2ParamsBody, checkV2Matches_eraseImpSpans]
      | some sd =>
          simp only [checkV2ParamsBody, checkV2Matches_eraseImpSpans, checkV2BodyRec_erase]
  | p :: ps, ctx, sd?, body, v1Body => by
      cases v1Body with
      | lam x A' body' =>
          simp only [checkV2ParamsBody, checkV2Matches_eraseImpSpans, eraseCtx_bindParam,
            checkV2ParamsBody_erase fuel ps (ctx.bindParam p.name) sd? body body']
      | _ =>
          simp only [checkV2ParamsBody]
          cases sd? with
          | none => rfl
          | some sd => exact checkV2BodyRecSuf_erase fuel ctx sd p ps body _

/-- Acceptance of `checkV2DeclMatches` is completely invariant under erasing spans on both
    `V2Decl` (`d1.eraseSpan = d2.eraseSpan`) and `List V2ImportSpec` (`ss1` vs `ss2`). -/
theorem checkV2DeclMatches_congr {fuel : Nat} {env : V2MetaEnv} {curMod : ModName}
    {ss1 ss2 : List V2ImportSpec} {d1 d2 : V2Decl} {sd : SDecl}
    (hSpecs : ss1.map V2ImportSpec.eraseSpan = ss2.map V2ImportSpec.eraseSpan)
    (hDecl : d1.eraseSpan = d2.eraseSpan)
    (hOk : checkV2DeclMatches fuel env curMod ss1 d1 sd = .ok ()) :
    checkV2DeclMatches fuel env curMod ss2 d2 sd = .ok () := by
  cases d1 with | mk sp1 k nm lps ps ret b sm ii =>
  cases d2 with | mk sp2 k2 nm2 lps2 ps2 ret2 b2 sm2 ii2 =>
  simp only [V2Decl.eraseSpan, V2Decl.mk.injEq, true_and] at hDecl
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hDecl
  have hMods : ss1.map (·.mod) = ss2.map (·.mod) := impSpecs_mods_of_eraseSpan hSpecs
  let tyCtx1 : ValCtx := ⟨env, curMod, ss1.map (·.mod), ss1, [], [], none, nm⟩
  let tyCtx2 : ValCtx := ⟨env, curMod, ss2.map (·.mod), ss2, [], [], none, nm⟩
  have hCtxEq : eraseCtxImpSpans tyCtx1 = eraseCtxImpSpans tyCtx2 := by
    simp [eraseCtxImpSpans, tyCtx1, tyCtx2, hMods, hSpecs]
  have hTyEq : checkV2ParamsTy fuel tyCtx1 ps ret sd.ty =
               checkV2ParamsTy fuel tyCtx2 ps ret sd.ty := by
    rw [← checkV2ParamsTy_erase fuel ps tyCtx1, ← checkV2ParamsTy_erase fuel ps tyCtx2, hCtxEq]
  have hBodyEq : ∀ sd? body v1Body,
      checkV2ParamsBody fuel tyCtx1 sd? ps body v1Body =
        checkV2ParamsBody fuel tyCtx2 sd? ps body v1Body := by
    intro sd? body v1Body
    rw [← checkV2ParamsBody_erase fuel ps tyCtx1, ← checkV2ParamsBody_erase fuel ps tyCtx2, hCtxEq]
  unfold checkV2DeclMatches at hOk ⊢
  dsimp only at hOk ⊢
  cases hHdr : (k == sd.kind && nameEq nm sd.name && decide (lps = sd.levelParams)) with
  | false => rw [hHdr] at hOk; cases hOk
  | true =>
      rw [hHdr] at hOk
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      change (if !checkV2ParamsTy fuel tyCtx2 ps ret sd.ty then _ else _) = Except.ok ()
      rw [← hTyEq]
      cases hTy : checkV2ParamsTy fuel tyCtx1 ps ret sd.ty with
      | false => rw [hTy] at hOk; cases hOk
      | true =>
          rw [hTy] at hOk
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
          have hHoleEq : V2Decl.hasNamedHole ⟨sp2, k, nm, lps, ps, ret, b, sm, ii⟩ =
                         V2Decl.hasNamedHole ⟨sp1, k, nm, lps, ps, ret, b, sm, ii⟩ := rfl
          rw [hHoleEq]
          cases hH : V2Decl.hasNamedHole ⟨sp1, k, nm, lps, ps, ret, b, sm, ii⟩ with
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
                              change (if checkV2ParamsBody fuel tyCtx2 selfDecl? ps bExpr b1 then Except.ok () else _) = Except.ok ()
                              rw [← hBodyEq selfDecl? bExpr b1]
                              cases hB1 : checkV2ParamsBody fuel tyCtx1 selfDecl? ps bExpr b1 with
                              | false => rw [hB1] at hOk; cases hOk
                              | true => rfl
              | opaqueDecl =>
                  cases b <;> cases hbsd : sd.body <;> rw [hbsd] at hOk <;> first | cases hOk | rfl
              | theoremDecl =>
                  cases b <;> cases hbsd : sd.body <;> rw [hbsd] at hOk <;> first | cases hOk | rfl

/-! ## 3. Soundness of `checkDepsPrefix` and `checkDeclsIncremental` -/

theorem checkV2DeclsMatches_append {fuel : Nat} {curMod : ModName} {impSpecs : List V2ImportSpec} :
    ∀ {env env1 env2 : V2MetaEnv} {ds2a ds2b : List V2Decl} {ds1a ds1b : List SDecl},
      checkV2DeclsMatches fuel curMod impSpecs env ds2a ds1a = .ok env1 →
      checkV2DeclsMatches fuel curMod impSpecs env1 ds2b ds1b = .ok env2 →
      checkV2DeclsMatches fuel curMod impSpecs env (ds2a ++ ds2b) (ds1a ++ ds1b) = .ok env2
  | _, _, _, [], _, [], _, h1, h2 => by
      simp only [checkV2DeclsMatches, Except.ok.injEq] at h1
      subst h1; exact h2
  | _, _, _, [], _, _ :: _, _, h1, _ | _, _, _, _ :: _, _, [], _, h1, _ => by
      simp only [checkV2DeclsMatches] at h1; cases h1
  | _, _, _, d2 :: ds2a, ds2b, d1 :: ds1a, ds1b, h1, h2 => by
      simp only [checkV2DeclsMatches] at h1
      obtain ⟨u, hu, hrest⟩ := except_bind_ok h1; cases u
      simp only [List.cons_append, checkV2DeclsMatches, hu, bind, Except.bind]
      exact checkV2DeclsMatches_append hrest h2

theorem checkV2ModsMatches_append {fuel : Nat} :
    ∀ {env env1 env2 : V2MetaEnv} {ms2a ms2b : List V2Module} {ms1a ms1b : List SModule},
      checkV2ModsMatches fuel env ms2a ms1a = .ok env1 →
      checkV2ModsMatches fuel env1 ms2b ms1b = .ok env2 →
      checkV2ModsMatches fuel env (ms2a ++ ms2b) (ms1a ++ ms1b) = .ok env2
  | _, _, _, [], _, [], _, h1, h2 => by
      simp only [checkV2ModsMatches, Except.ok.injEq] at h1
      subst h1; exact h2
  | _, _, _, [], _, _ :: _, _, h1, _ | _, _, _, _ :: _, _, [], _, h1, _ => by
      simp only [checkV2ModsMatches] at h1; cases h1
  | _, _, _, m2 :: ms2a, ms2b, m1 :: ms1a, ms1b, h1, h2 => by
      simp only [checkV2ModsMatches] at h1
      obtain ⟨eMid, hm, hrest⟩ := except_bind_ok h1
      simp only [List.cons_append, checkV2ModsMatches, hm, bind, Except.bind]
      exact checkV2ModsMatches_append hrest h2

/-- **Soundness of `checkDepsPrefix` (`[propext, Quot.sound]`):**
    Whenever `checkDepsPrefix fuel deps = .ok (v1Deps, metaEnv, globals, st)`,
    `deps` and `v1Deps` pass `checkV2ModsMatches (fuel + 512)` (`V2ModsMatch`) and
    `checkModList` (`checkSModules`, `SigWf st.sig`). -/
theorem checkDepsPrefix_sound {fuel : Nat} {deps : List V2Module}
    {v1Deps : List SModule} {metaEnv : V2MetaEnv}
    {globals : List GlobalInfo} {st : CheckState}
    (h : checkDepsPrefix fuel deps = .ok (v1Deps, metaEnv, globals, st)) :
    checkV2ModsMatches (fuel + 512) [] deps v1Deps = .ok metaEnv ∧
    checkModList fuel initCheckState v1Deps = .ok st ∧
    V2ModsMatch [] deps v1Deps metaEnv ∧
    checkSModules v1Deps fuel = .ok (reportOfCheckState v1Deps st) ∧
    SigWf st.sig := by
  unfold checkDepsPrefix at h
  obtain ⟨eg, _, h1⟩ := except_bind_ok h
  rcases eg with ⟨v1Deps0, globals0⟩
  obtain ⟨metaEnv0, hValMap, h2⟩ := except_bind_ok h1
  obtain ⟨st0, hChkMap, h3⟩ := except_bind_ok h2
  simp only [Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
  have hVal : checkV2ModsMatches (fuel + 512) [] deps v1Deps0 = .ok metaEnv0 :=
    except_mapError_ok hValMap
  have hChk : checkModList fuel initCheckState v1Deps0 = .ok st0 :=
    except_mapError_ok hChkMap
  have hSMods : checkSModules v1Deps0 fuel = .ok (reportOfCheckState v1Deps0 st0) := by
    simp [checkSModules, hChk, bind, Except.bind]
  have hSig : SigWf st0.sig := (checkSModules_sound hSMods).2.2.2.1
  exact ⟨hVal, hChk, checkV2ModsMatches_sound hVal, hSMods, hSig⟩

/-- Declarative validity of a sequence of `DeclCheckpoint`s starting from `(env, st)`. -/
inductive CheckpointsValid (fuel : Nat) (curMod : ModName) (impSpecs : List V2ImportSpec) :
    V2MetaEnv → CheckState → List DeclCheckpoint → V2MetaEnv → CheckState → Prop where
  | nil {env st} : CheckpointsValid fuel curMod impSpecs env st [] env st
  | cons {env st ck cks envEnd stEnd} :
      checkV2DeclMatches (fuel + 512) env curMod impSpecs ck.v2Decl ck.sDecl = .ok () →
      ck.metaEnvAfter =
        ({ mod := curMod, name := ck.v2Decl.name, modes := declModes ck.v2Decl,
           levelArity := ck.v2Decl.levelParams.length,
           structMeta? := ck.v2Decl.structMeta?.map (resolveStructMetaParentsSpecs env curMod impSpecs), isInstance := ck.v2Decl.isInstance } :: env) →
      checkOneDecl fuel curMod (impSpecs.map (·.mod)) st ck.sDecl = .ok ck.checkStateAfter →
      CheckpointsValid fuel curMod impSpecs ck.metaEnvAfter ck.checkStateAfter cks envEnd stEnd →
      CheckpointsValid fuel curMod impSpecs env st (ck :: cks) envEnd stEnd

theorem checkpointsValid_append {fuel : Nat} {curMod : ModName} {impSpecs : List V2ImportSpec} :
    ∀ {env0 env1 env2 : V2MetaEnv} {st0 st1 st2 : CheckState} {cks1 cks2 : List DeclCheckpoint},
      CheckpointsValid fuel curMod impSpecs env0 st0 cks1 env1 st1 →
      CheckpointsValid fuel curMod impSpecs env1 st1 cks2 env2 st2 →
      CheckpointsValid fuel curMod impSpecs env0 st0 (cks1 ++ cks2) env2 st2
  | _, _, _, _, _, _, [], _, .nil, h2 => h2
  | _, _, _, _, _, _, _ :: _, _, .cons hV hM hC hRest, h2 =>
      .cons hV hM hC (checkpointsValid_append hRest h2)

theorem checkpointsValid_congr_specs {fuel : Nat} {curMod : ModName}
    {ss1 ss2 : List V2ImportSpec}
    (hSpecs : ss1.map V2ImportSpec.eraseSpan = ss2.map V2ImportSpec.eraseSpan) :
    ∀ {env0 envEnd : V2MetaEnv} {st0 stEnd : CheckState} {cks : List DeclCheckpoint},
      CheckpointsValid fuel curMod ss1 env0 st0 cks envEnd stEnd →
      CheckpointsValid fuel curMod ss2 env0 st0 cks envEnd stEnd
  | _, _, _, _, [], .nil => .nil
  | env0, _, st0, _, ck :: _, .cons hV hM hC hRest => by
      have hV2 : checkV2DeclMatches (fuel + 512) env0 curMod ss2 ck.v2Decl ck.sDecl = .ok () :=
        checkV2DeclMatches_congr hSpecs rfl hV
      have hM2 : ck.metaEnvAfter =
          ({ mod := curMod, name := ck.v2Decl.name, modes := declModes ck.v2Decl,
             levelArity := ck.v2Decl.levelParams.length,
             structMeta? := ck.v2Decl.structMeta?.map (resolveStructMetaParentsSpecs env0 curMod ss2), isInstance := ck.v2Decl.isInstance } :: env0) := by
        rw [hM]; congr 1; congr 1
        cases ck.v2Decl.structMeta? with
        | none => rfl
        | some sm => exact congrArg some (resolveStructMetaParentsSpecs_congr hSpecs sm)
      have hC2 : checkOneDecl fuel curMod (ss2.map (·.mod)) st0 ck.sDecl = .ok ck.checkStateAfter := by
        rw [← impSpecs_mods_of_eraseSpan hSpecs]; exact hC
      exact .cons hV2 hM2 hC2 (checkpointsValid_congr_specs hSpecs hRest)

theorem checkpointsValid_to_checks {fuel : Nat} {curMod : ModName} {impSpecs : List V2ImportSpec} :
    ∀ {env0 envEnd : V2MetaEnv} {st0 stEnd : CheckState} {cks : List DeclCheckpoint},
      CheckpointsValid fuel curMod impSpecs env0 st0 cks envEnd stEnd →
      checkV2DeclsMatches (fuel + 512) curMod impSpecs env0 (cks.map (·.v2Decl)) (cks.map (·.sDecl)) = .ok envEnd ∧
      checkModDecls fuel curMod (impSpecs.map (·.mod)) st0 (cks.map (·.sDecl)) = .ok stEnd
  | _, _, _, _, [], .nil => ⟨rfl, rfl⟩
  | _, _, _, _, ck :: cks, .cons hV hM hC hRest => by
      obtain ⟨hVs, hCs⟩ := checkpointsValid_to_checks hRest
      rw [hM] at hVs
      refine ⟨?_, ?_⟩
      · simp [checkV2DeclsMatches, hV, hVs, bind, Except.bind]
      · simp [checkModDecls, hC, hCs, bind, Except.bind]

/-- Pairwise relation over two equal-length lists (avoiding external `Std`/`Batteries` imports). -/
inductive ListRel2 {α : Type} {β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel2 R [] []
  | cons {a b as bs} : R a b → ListRel2 R as bs → ListRel2 R (a :: as) (b :: bs)

private theorem checkpointsValid_match_target {fuel : Nat} {curMod : ModName} {impSpecs : List V2ImportSpec} :
    ∀ {env0 envEnd : V2MetaEnv} {st0 stEnd : CheckState} {cks : List DeclCheckpoint} {ds2 : List V2Decl},
      CheckpointsValid fuel curMod impSpecs env0 st0 cks envEnd stEnd →
      ListRel2 (fun ck d => V2Decl.beqNoSpan ck.v2Decl d = true) cks ds2 →
      checkV2DeclsMatches (fuel + 512) curMod impSpecs env0 ds2 (cks.map (·.sDecl)) = .ok envEnd
  | _, _, _, _, [], [], .nil, .nil => rfl
  | env0, _, _, _, ck :: cks, d :: ds2, .cons hV hM _ hRest, .cons hBeq hF2 => by
      have hErase := V2Decl.beqNoSpan_eq hBeq
      have hVd : checkV2DeclMatches (fuel + 512) env0 curMod impSpecs d ck.sDecl = .ok () :=
        checkV2DeclMatches_congr rfl hErase hV
      have hTail := checkpointsValid_match_target hRest hF2
      have hMetaEq :
          ({ mod := curMod, name := ck.v2Decl.name, modes := declModes ck.v2Decl,
             levelArity := ck.v2Decl.levelParams.length,
             structMeta? := ck.v2Decl.structMeta?.map (resolveStructMetaParentsSpecs env0 curMod impSpecs), isInstance := ck.v2Decl.isInstance } : V2MetaEntry) =
          { mod := curMod, name := d.name, modes := declModes d,
            levelArity := d.levelParams.length,
            structMeta? := d.structMeta?.map (resolveStructMetaParentsSpecs env0 curMod impSpecs), isInstance := d.isInstance } := by
        cases hck : ck.v2Decl with | mk sp1 k1 nm1 lps1 ps1 ret1 b1 sm1 ii1 =>
        cases d with | mk sp2 k2 nm2 lps2 ps2 ret2 b2 sm2 ii2 =>
        rw [hck] at hErase
        simp only [V2Decl.eraseSpan, V2Decl.mk.injEq, true_and] at hErase
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hErase
        rfl
      rw [hM, hMetaEq] at hTail
      simp [checkV2DeclsMatches, hVd, hTail, bind, Except.bind]

private theorem checkDeclsIncremental_spec (fuel : Nat) (curMod : ModName) (impSpecs : List V2ImportSpec) :
    ∀ (globals : List GlobalInfo) (metaEnv0 metaEnv : V2MetaEnv) (st0 st : CheckState)
      (tailDecls : List V2Decl) (revCks : List DeclCheckpoint),
      CheckpointsValid fuel curMod impSpecs metaEnv0 st0 revCks.reverse metaEnv st →
      match checkDeclsIncremental fuel curMod impSpecs globals metaEnv st tailDecls revCks with
      | .allOk outCks _ metaEnvEnd stEnd =>
          CheckpointsValid fuel curMod impSpecs metaEnv0 st0 outCks metaEnvEnd stEnd ∧
          outCks.map (·.v2Decl) = revCks.reverse.map (·.v2Decl) ++ tailDecls
      | .failed okPrefixCks _ stAtFail _ _ =>
          ∃ metaEnvFail,
            CheckpointsValid fuel curMod impSpecs metaEnv0 st0 okPrefixCks metaEnvFail stAtFail
  | globals, metaEnv0, metaEnv, st0, st, [], revCks, hAcc => by
      simp only [checkDeclsIncremental]
      exact ⟨hAcc, by simp⟩
  | globals, metaEnv0, metaEnv, st0, st, d :: rest, revCks, hAcc => by
      unfold checkDeclsIncremental
      cases hElab : elabV2Decl fuel curMod impSpecs globals d with
      | error e =>
          dsimp only
          exact ⟨metaEnv, hAcc⟩
      | ok pair =>
          rcases pair with ⟨sd, gi⟩
          dsimp only
          cases hVal : checkV2DeclMatches (fuel + 512) metaEnv curMod impSpecs d sd with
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
                  let metaEnv1 : V2MetaEnv :=
                    { mod := curMod, name := d.name, modes := declModes d,
                      levelArity := d.levelParams.length,
                      structMeta? := d.structMeta?.map (resolveStructMetaParentsSpecs metaEnv curMod impSpecs), isInstance := d.isInstance } :: metaEnv
                  let ck : DeclCheckpoint :=
                    { v2Decl := d, sDecl := sd, globalsAfter := gi :: globals,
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
    prefix `(prefV2Decls, prefSDecls)` into `(metaEnvStart, stStart)`, `.allOk` establishes full
    agreement with `checkV2ValidatedModules` (`V2ModsMatch`, `allSourceDecls`, `ElaboratesDecl`,
    `SigWf`, and `AssumptionsSound`). -/
theorem checkDeclsIncremental_allOk_sound
    {fuel : Nat} {v2Deps : List V2Module} {v1Deps : List SModule}
    {metaEnvDeps metaEnvStart metaEnvEnd : V2MetaEnv}
    {stDeps stStart stEnd : CheckState}
    {rootMod : V2Module} {curMod : ModName} {impSpecs : List V2ImportSpec}
    {prefV2Decls tailV2Decls : List V2Decl} {prefSDecls : List SDecl}
    {globalsStart globalsEnd : List GlobalInfo} {newCks : List DeclCheckpoint}
    (hDepsVal : checkV2ModsMatches (fuel + 512) [] v2Deps v1Deps = .ok metaEnvDeps)
    (hDepsChk : checkModList fuel initCheckState v1Deps = .ok stDeps)
    (hRootName : rootMod.name = curMod)
    (hRootSpecs : rootMod.effectiveImportSpecs = impSpecs)
    (hRootImps : impSpecs.map (·.mod) = rootMod.imports.map Prod.snd)
    (hSplit : rootMod.decls = prefV2Decls ++ tailV2Decls)
    (hPrefVal : checkV2DeclsMatches (fuel + 512) curMod impSpecs metaEnvDeps prefV2Decls prefSDecls = .ok metaEnvStart)
    (hPrefChk : checkModDecls fuel curMod (impSpecs.map (·.mod)) stDeps prefSDecls = .ok stStart)
    (hIncr : checkDeclsIncremental fuel curMod impSpecs globalsStart metaEnvStart stStart tailV2Decls [] =
      .allOk newCks globalsEnd metaEnvEnd stEnd) :
    let curSMod : SModule :=
      { name := rootMod.name, imports := rootMod.imports, decls := prefSDecls ++ newCks.map (·.sDecl) }
    let fullRep := reportOfCheckState (v1Deps ++ [curSMod]) stEnd
    checkV2ValidatedModules fuel (v2Deps ++ [rootMod]) (v1Deps ++ [curSMod]) = .ok (metaEnvEnd, fullRep) ∧
    V2ModsMatch [] (v2Deps ++ [rootMod]) fullRep.modules metaEnvEnd ∧
    (fullRep.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls fullRep.modules ∧
     fullRep.sig.len = fullRep.decls.length) ∧
    (∀ cd ∈ fullRep.decls,
      fullRep.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ fullRep.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf fullRep.sig ∧
    (AssumptionsSound fullRep.sig fullRep.ledger ∧
     ∀ cd ∈ fullRep.decls, cd.assumptions = lookupAssumptions fullRep.ledger cd.declId) := by
  intro curSMod fullRep
  have hSpec := checkDeclsIncremental_spec fuel curMod impSpecs globalsStart metaEnvStart metaEnvStart
    stStart stStart tailV2Decls [] .nil
  rw [hIncr] at hSpec
  obtain ⟨hTailValid, hTailMap⟩ := hSpec
  simp only [List.reverse_nil, List.map_nil, List.nil_append] at hTailMap
  obtain ⟨hTailVal, hTailChk⟩ := checkpointsValid_to_checks hTailValid
  rw [hTailMap] at hTailVal
  have hModVal : checkV2ModMatches (fuel + 512) metaEnvDeps rootMod curSMod = .ok metaEnvEnd := by
    unfold checkV2ModMatches
    have hHdr : (modNameEq rootMod.name curSMod.name && decide (rootMod.imports = curSMod.imports)) = true := by
      simp [curSMod, modNameEq_true_iff]
    rw [hHdr]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hRootName, hRootSpecs, hSplit]
    exact checkV2DeclsMatches_append hPrefVal hTailVal
  have hAllVal : checkV2ModsMatches (fuel + 512) [] (v2Deps ++ [rootMod]) (v1Deps ++ [curSMod]) = .ok metaEnvEnd := by
    apply checkV2ModsMatches_append hDepsVal
    simp [checkV2ModsMatches, hModVal, bind, Except.bind]
  have hResume : checkDeclPrefixFrom v1Deps curSMod prefSDecls (newCks.map (·.sDecl)) stStart fuel = .ok fullRep := by
    unfold checkDeclPrefixFrom
    have hCurImps : curSMod.imports.map Prod.snd = impSpecs.map (·.mod) := hRootImps.symm
    have hCurName : curSMod.name = curMod := hRootName
    rw [hCurName, hCurImps, hTailChk]
    simp [bind, Except.bind, curSMod, fullRep, hRootName]
  have hPrefChk' : checkModDecls fuel curSMod.name (curSMod.imports.map Prod.snd) stDeps prefSDecls = .ok stStart := by
    simpa [curSMod, hRootName, hRootImps] using hPrefChk
  have hAllSMods : checkSModules (v1Deps ++ [curSMod]) fuel = .ok fullRep :=
    (checkDeclPrefix_resume_sound rfl hDepsChk hPrefChk' hResume).1
  have hCert : checkV2ValidatedModules fuel (v2Deps ++ [rootMod]) (v1Deps ++ [curSMod]) = .ok (metaEnvEnd, fullRep) := by
    simp [checkV2ValidatedModules, hAllVal, hAllSMods, Except.mapError, bind, Except.bind]
  obtain ⟨hMatch, hModsEq, hCov, hElab, hSig, hAssump⟩ := checkV2ValidatedModules_sound hCert
  rw [← hModsEq] at hMatch hCov hElab
  exact ⟨hCert, hMatch, hCov, hElab, hSig, hAssump⟩

/-! ## 4. Stateful `ServerStateInv` & `analyzeDocument` / `handleMessage` Soundness -/

/-- Exact source-to-`V2Module` parsing correspondence for a dependency list. -/
def DepSourcesParsed (depSources : List (ModName × String)) (v2Deps : List V2Module) : Prop :=
  ListRel2 (fun ns dm => dm.name = ns.1 ∧ ParsesV2CharSource ns.2.toList dm) depSources v2Deps

theorem depSourcesParsed_det {depSources : List (ModName × String)}
    {deps1 deps2 : List V2Module}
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
def ModPrefixEntryInv (e : ModPrefixEntry) : Prop :=
  DepSourcesParsed e.depSources e.v2Deps ∧
  checkDepsPrefix e.fuel e.v2Deps = .ok (e.v1Deps, e.metaEnv, e.globals, e.checkState)

/-- Invariant for one cached `DeclPrefixEntry` in `ServerState.declPrefixCache`: its checkpoints
    run from the state after its dependencies, through the validator and kernel
    (`CheckpointsValid`) and through elaboration (`CheckpointsElab`, issue #416). -/
def DeclPrefixEntryInv (e : DeclPrefixEntry) : Prop :=
  ∃ v2Deps v1Deps metaEnvDeps globalsDeps stDeps metaEnvEnd stEnd globalsEnd,
    DepSourcesParsed e.depSources v2Deps ∧
    checkDepsPrefix e.fuel v2Deps = .ok (v1Deps, metaEnvDeps, globalsDeps, stDeps) ∧
    e.impMods = e.impSpecs.map (·.mod) ∧
    CheckpointsValid e.fuel e.mod e.impSpecs metaEnvDeps stDeps e.checkpoints metaEnvEnd stEnd ∧
    CheckpointsElab e.fuel e.mod e.impSpecs globalsDeps e.checkpoints globalsEnd

/-- Declarative validity of an accepted `DocSnapshot` (`snap.checkedOk = true`):
    `snap.text` and its resolved dependency sources parse into an acyclic `V2` module graph
    and pass `checkV2ValidatedModules` (`V2ModsMatch`, `allSourceDecls`, `ElaboratesDecl`,
    `SigWf`, and `AssumptionsSound`). -/
def AcceptedSnapshotSound (snap : DocSnapshot) : Prop :=
  ∃ (files : ModName → Option (List Char)) (fuel : Nat)
    (rootMod : V2Module) (v2Mods : List V2Module) (v1Mods : List SModule)
    (metaEnv : V2MetaEnv) (report : CheckCharReport),
    snap.modName? = some rootMod.name ∧
    snap.diagnostics = [] ∧
    snap.goals = [] ∧
    files rootMod.name = some snap.text.toList ∧
    ParsesV2CharSource snap.text.toList rootMod ∧
    rootMod ∈ v2Mods ∧
    V2ModuleGraphValid files rootMod.name v2Mods ∧
    (∀ m ∈ v2Mods, ∃ cs, files m.name = some cs ∧ ParsesV2CharSource cs m) ∧
    checkV2ValidatedModules fuel v2Mods v1Mods = .ok (metaEnv, report) ∧
    V2ModsMatch [] v2Mods report.modules metaEnv ∧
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
    2. Every entry in `declPrefixCache` satisfies `DeclPrefixEntryInv`.
    3. Every snapshot in `docSnapshots` with `checkedOk = true` satisfies `AcceptedSnapshotSound`. -/
structure ServerStateInv (st : ServerState) : Prop where
  modCacheOk : ∀ e ∈ st.modPrefixCache, ModPrefixEntryInv e
  declCacheOk : ∀ e ∈ st.declPrefixCache, DeclPrefixEntryInv e
  snapsOk : ∀ snap ∈ st.docSnapshots, snap.checkedOk = true → AcceptedSnapshotSound snap

theorem initServerState_inv (fuel : Nat := 1024) : ServerStateInv (initServerState fuel) where
  modCacheOk := fun _ h => nomatch h
  declCacheOk := fun _ h => nomatch h
  snapsOk := fun _ h => nomatch h

private theorem mem_take_sub {α : Type} {n : Nat} {x : α} {xs : List α}
    (h : x ∈ xs.take n) : x ∈ xs :=
  List.mem_of_mem_take h

private theorem upsertModPrefix_inv {cache : List ModPrefixEntry} {e : ModPrefixEntry}
    (hc : ∀ x ∈ cache, ModPrefixEntryInv x) (he : ModPrefixEntryInv e) :
    ∀ x ∈ upsertModPrefix cache e, ModPrefixEntryInv x := by
  intro x hx
  unfold upsertModPrefix at hx
  have hx' := mem_take_sub hx
  cases List.mem_cons.mp hx' with
  | inl hEq => subst hEq; exact he
  | inr hFilt => exact hc x (List.mem_filter.mp hFilt).1

private theorem upsertDeclPrefix_inv {cache : List DeclPrefixEntry} {e : DeclPrefixEntry}
    (hc : ∀ x ∈ cache, DeclPrefixEntryInv x) (he : DeclPrefixEntryInv e) :
    ∀ x ∈ upsertDeclPrefix cache e, DeclPrefixEntryInv x := by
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

theorem parseV2Chars_impMods {cs : List Char} {m : V2Module}
    (h : ParsesV2CharSource cs m) :
    m.effectiveImportSpecs.map (·.mod) = m.imports.map Prod.snd := by
  unfold ParsesV2CharSource parseV2Chars at h
  obtain ⟨toks, _, hMod⟩ := except_bind_ok h
  unfold parseV2ModuleTokens at hMod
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
      unfold V2Module.effectiveImportSpecs
      cases specs with
      | nil => rfl
      | cons s ss =>
          simp [List.map_map, Function.comp_def]

private theorem loadV2Mod_nonempty {fuel : Nat} {files : ModName → Option (List Char)}
    {root : ModName} {revMods : List V2Module}
    (h : loadV2Mod fuel files [] [] root = .ok revMods) :
    ∃ r revDeps, revMods = r :: revDeps ∧ r.name = root := by
  cases fuel with
  | zero => cases h
  | succ f =>
      simp only [loadV2Mod, hasLoadedV2, memMod, Bool.false_eq_true, ↓reduceIte] at h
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

theorem loadV2ModuleGraph_split {fuel : Nat} {files : ModName → Option (List Char)}
    {root : ModName} {v2Mods : List V2Module}
    (h : loadV2ModuleGraph fuel files root = .ok v2Mods) :
    ∃ deps rootMod,
      v2Mods.reverse = rootMod :: deps.reverse ∧
      v2Mods = deps ++ [rootMod] ∧
      rootMod.name = root := by
  unfold loadV2ModuleGraph at h
  obtain ⟨revMods, hLoad, hOk⟩ := except_bind_ok h
  injection hOk with hMods; subst hMods
  obtain ⟨r, revDeps, hRevEq, hNm⟩ := loadV2Mod_nonempty hLoad
  refine ⟨revDeps.reverse, r, ?_, ?_, hNm⟩
  · rw [List.reverse_reverse, hRevEq, List.reverse_reverse]
  · rw [hRevEq, List.reverse_cons]

theorem depSourcesParsed_of_all_parse {effFiles : ModulePath → Option String} :
    ∀ (deps : List V2Module),
      (∀ m ∈ deps, ∃ cs, filesToCharMap effFiles m.name = some cs ∧ ParsesV2CharSource cs m) →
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

private theorem matchDeclPrefix_spec {fuel : Nat} {curMod : ModName} {impSpecs : List V2ImportSpec} :
    ∀ {env0 envEnd : V2MetaEnv} {st0 stEnd : CheckState}
      {cks : List DeclCheckpoint} (decls : List V2Decl),
      CheckpointsValid fuel curMod impSpecs env0 st0 cks envEnd stEnd →
      CheckpointsValid fuel curMod impSpecs env0 st0 (matchDeclPrefix cks decls)
        (match (matchDeclPrefix cks decls).getLast? with | some ck => ck.metaEnvAfter | none => env0)
        (match (matchDeclPrefix cks decls).getLast? with | some ck => ck.checkStateAfter | none => st0) ∧
      ListRel2 (fun ck d => V2Decl.beqNoSpan ck.v2Decl d = true)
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
            cases hBeq : V2Decl.beqNoSpan ck.v2Decl d with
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
                cases hBeq : V2Decl.beqNoSpan ck.v2Decl d with
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .nil
                | true =>
                    simp only [↓reduceIte, List.length_cons, List.take_succ_cons]
                    exact .cons hBeq (ih ds hRest)

/-- `recordPreCheckDiagnostic` always records `checkedOk = false` and preserves `ServerStateInv`. -/
theorem recordPreCheckDiagnostic_preserves_inv {st : ServerState}
    {uri : String} {version? : Option Nat} {text : String} {diag : Diagnostic}
    {disk : WorkspaceDiskMap} (hInv : ServerStateInv st) :
    let out := recordPreCheckDiagnostic st uri version? text diag disk
    ServerStateInv out.1 ∧
    (findSnapshot out.1 uri).map (·.checkedOk) = some false := by
  unfold recordPreCheckDiagnostic
  refine ⟨⟨hInv.modCacheOk, hInv.declCacheOk, upsertSnapshot_false_inv hInv.snapsOk rfl⟩, ?_⟩
  simp [findSnapshot, upsertSnapshot]

/-- **End-to-End Soundness of `analyzeDocument`:**
    1. Preserves `ServerStateInv` on every code path (parse error, graph error, dep error,
       import-spec error, `.failed` open goal / kernel error, and `.allOk`).
    2. Whenever `(findSnapshot st' uri).map (·.checkedOk) = some true`, the live buffer `text`
       and its `effectiveFilesFor` dependency map form a valid `V2ModuleGraphValid` graph and pass
       `checkV2ValidatedModules` (`V2ModsMatch`, `allSourceDecls`, `ElaboratesDecl`, `SigWf`,
       and `AssumptionsSound`). -/
theorem analyzeDocument_checkedOk_sound {disk : WorkspaceDiskMap} {st : ServerState}
    {uri : String} {version? : Option Nat} {text : String}
    (hInv : ServerStateInv st) :
    let (st', _) := analyzeDocument disk st uri version? text
    ServerStateInv st' ∧
    ((findSnapshot st' uri).map (·.checkedOk) = some true →
      ∃ (rootMod : V2Module) (v2Mods : List V2Module) (v1Mods : List SModule)
        (metaEnv : V2MetaEnv) (report : CheckCharReport),
        let files := filesToCharMap (effectiveFilesFor disk st uri version? text rootMod.name)
        ParsesV2CharSource text.toList rootMod ∧
        rootMod ∈ v2Mods ∧
        V2ModuleGraphValid files rootMod.name v2Mods ∧
        (∀ m ∈ v2Mods, ∃ cs, files m.name = some cs ∧ ParsesV2CharSource cs m) ∧
        checkV2ValidatedModules st.fuel v2Mods v1Mods = .ok (metaEnv, report) ∧
        V2ModsMatch [] v2Mods report.modules metaEnv ∧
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
  cases hParse : parseV2Chars text.toList with
  | error ferr =>
      dsimp only
      refine ⟨⟨hInv.modCacheOk, hInv.declCacheOk, upsertSnapshot_false_inv hInv.snapsOk rfl⟩, ?_⟩
      intro hOk; simp [findSnapshot, upsertSnapshot] at hOk
  | ok parsedMod =>
      dsimp only
      let effFiles := effectiveFilesFor disk st uri version? text parsedMod.name
      cases hGraph : loadV2ModuleGraph (st.fuel + 64) (filesToCharMap effFiles) parsedMod.name with
      | error ferr =>
          dsimp only
          refine ⟨⟨hInv.modCacheOk, hInv.declCacheOk, upsertSnapshot_false_inv hInv.snapsOk rfl⟩, ?_⟩
          intro hOk; simp [findSnapshot, upsertSnapshot] at hOk
      | ok v2Mods =>
          dsimp only
          obtain ⟨hGraphValid, hAllParse⟩ := loadV2ModuleGraph_sound hGraph
          obtain ⟨deps, rootMod, hRevEq, hModsEq, hRootNm⟩ := loadV2ModuleGraph_split hGraph
          rw [hRevEq]
          dsimp only
          rw [List.reverse_reverse]
          have hDepsAllParse : ∀ m ∈ deps, ∃ cs, filesToCharMap effFiles m.name = some cs ∧ ParsesV2CharSource cs m :=
            fun m hm => hAllParse m (by rw [hModsEq]; exact List.mem_append_left _ hm)
          let depSources : List (ModName × String) :=
            deps.map fun (dm : V2Module) => (dm.name, (effFiles (modNameToPath dm.name)).getD "")
          have hCurDepParsed : DepSourcesParsed depSources deps :=
            depSourcesParsed_of_all_parse deps hDepsAllParse
          have hRootMem : rootMod ∈ v2Mods := by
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
          have hDepsStep :
              ∀ (depEntry : ModPrefixEntry) (stAfterDeps : ServerState) (reusedDepMods : Nat),
                resolveDepsPrefix disk effFiles stOpen depSources deps =
                  .ok (depEntry, stAfterDeps, reusedDepMods) →
                ServerStateInv stAfterDeps ∧
                stAfterDeps.fuel = st.fuel ∧
                depEntry.v2Deps = deps ∧
                depEntry.fuel = st.fuel ∧
                checkDepsPrefix st.fuel deps = .ok (depEntry.v1Deps, depEntry.metaEnv, depEntry.globals, depEntry.checkState) := by
            intro depEntry stAfterDeps reusedDepMods hStep
            unfold resolveDepsPrefix at hStep
            dsimp only [stOpen] at hStep
            cases hFind : st.modPrefixCache.find? (fun e => e.depSources == depSources && e.fuel == st.fuel) with
            | some hit =>
                rw [hFind] at hStep
                simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨rfl, rfl, _⟩ := hStep
                have hMem := List.mem_of_find?_eq_some hFind
                have hPred := List.find?_some hFind
                obtain ⟨hSrcEqB, hFuelEqB⟩ := Bool.and_eq_true _ _ |>.mp hPred
                have hSrcEq : hit.depSources = depSources := eq_of_beq hSrcEqB
                have hFuelEq : hit.fuel = st.fuel := eq_of_beq hFuelEqB
                obtain ⟨hHitParsed, hHitChk⟩ := hInv.modCacheOk hit hMem
                rw [hSrcEq] at hHitParsed
                have hV2Eq : hit.v2Deps = deps := depSourcesParsed_det hHitParsed hCurDepParsed
                rw [hV2Eq, hFuelEq] at hHitChk
                exact ⟨⟨hInv.modCacheOk, hInv.declCacheOk, hInv.snapsOk⟩, rfl, hV2Eq, hFuelEq, hHitChk⟩
            | none =>
                rw [hFind] at hStep
                obtain ⟨quad, hChkDeps, hRest⟩ := except_bind_ok hStep
                rcases quad with ⟨v1Deps, metaEnvDeps, globalsDeps, stDeps⟩
                simp only [Except.ok.injEq, Prod.mk.injEq] at hRest
                obtain ⟨rfl, rfl, _⟩ := hRest
                let depReport := reportOfCheckState v1Deps stDeps
                let depDecls := deps.map fun (dm : V2Module) =>
                  let dUri := lookupUriForMod disk stOpen dm.name
                  let dSrc := (effFiles (modNameToPath dm.name)).getD ""
                  (dm.name, buildDeclIndex dUri dSrc dm (some depReport))
                have hEntryInv : ModPrefixEntryInv
                    { depSources := depSources, v2Deps := deps, fuel := st.fuel, v1Deps := v1Deps,
                      metaEnv := metaEnvDeps, globals := globalsDeps, checkState := stDeps,
                      depDecls := depDecls } := ⟨hCurDepParsed, hChkDeps⟩
                exact ⟨⟨upsertModPrefix_inv hInv.modCacheOk hEntryInv, hInv.declCacheOk, hInv.snapsOk⟩,
                  rfl, rfl, rfl, hChkDeps⟩
          cases hDS : resolveDepsPrefix disk effFiles stOpen depSources deps with
          | error ferr =>
              try dsimp only
              refine ⟨⟨hInv.modCacheOk, hInv.declCacheOk, upsertSnapshot_false_inv hInv.snapsOk rfl⟩, ?_⟩
              intro hOk; simp [findSnapshot, upsertSnapshot] at hOk
          | ok triple =>
              rcases triple with ⟨depEntry, stAfterDeps, reusedDepMods⟩
              try dsimp only
              obtain ⟨hInvAfterDeps, hFuelAfter, _, _, hDepsChkOk⟩ :=
                hDepsStep depEntry stAfterDeps reusedDepMods hDS
              obtain ⟨hDepsVal, hDepsModList, _, _, _⟩ := checkDepsPrefix_sound hDepsChkOk
              let rootImps := rootMod.imports.map Prod.snd
              let rootImpSpecs := rootMod.effectiveImportSpecs
              have hRootParse : ParsesV2CharSource text.toList rootMod := hRootEqParsed ▸ hParse
              have hRootImpsEq : rootImpSpecs.map (·.mod) = rootImps := parseV2Chars_impMods hRootParse
              cases hImpNames : checkImportSpecNames rootMod.name depEntry.globals rootImpSpecs with
              | error iErr =>
                  try dsimp only
                  refine ⟨⟨hInvAfterDeps.modCacheOk, hInvAfterDeps.declCacheOk,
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
                      ListRel2 (fun ck d => V2Decl.beqNoSpan ck.v2Decl d = true)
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
                        V2ImportSpecs.beqNoSpan e.impSpecs rootMod.effectiveImportSpecs) with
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
                        have hSpecsErase := V2ImportSpecs.beqNoSpan_eq hSpecsBeq
                        obtain ⟨v2Deps0, v1Deps0, metaEnv0, globals0, stDeps0, envEnd0, stEnd0, gEnd0,
                          hParsed0, hChk0, _, hCks0, hElab0⟩ := hInvAfterDeps.declCacheOk hitD hMemD
                        rw [hSrcDEq] at hParsed0
                        have hDeps0Eq : v2Deps0 = deps := depSourcesParsed_det hParsed0 hCurDepParsed
                        rw [hDeps0Eq, hFuelDEq, hFuelAfter] at hChk0
                        have hDet := hChk0.symm.trans hDepsChkOk
                        injection hDet with hTuple
                        have hMetaEq : metaEnv0 = depEntry.metaEnv :=
                          congrArg (fun p => p.2.1) hTuple
                        have hStEq : stDeps0 = depEntry.checkState :=
                          congrArg (fun p => p.2.2.2) hTuple
                        have hGlobEq : globals0 = depEntry.globals :=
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
                  cases hIncr : checkDeclsIncremental stAfterDeps.fuel rootMod.name rootImpSpecs
                      globalsStart metaEnvStart checkStateStart (rootMod.decls.drop prevCks.length) [] with
                  | failed okPrefixCks globalsAtFail stAtFail failedAndRest ferr =>
                      rw [hIncr] at hIncrSpec hIncrElab
                      obtain ⟨metaEnvFail, hOkPrefValid⟩ := hIncrSpec
                      have hAllPrefValid := checkpointsValid_append hPrevValid hOkPrefValid
                      have hDeclEntryInv : DeclPrefixEntryInv
                          { mod := rootMod.name, depSources := depSources, impMods := rootImps,
                            impSpecs := rootImpSpecs, fuel := stAfterDeps.fuel,
                            checkpoints := prevCks ++ okPrefixCks } :=
                        ⟨deps, depEntry.v1Deps, depEntry.metaEnv, depEntry.globals, depEntry.checkState,
                         metaEnvFail, stAtFail, globalsAtFail, hCurDepParsed,
                         by rw [hFuelAfter]; exact hDepsChkOk,
                         hRootImpsEq.symm, hAllPrefValid, checkpointsElab_append hPrevElab hIncrElab⟩
                      try dsimp only
                      refine ⟨⟨hInvAfterDeps.modCacheOk,
                        upsertDeclPrefix_inv hInvAfterDeps.declCacheOk hDeclEntryInv,
                        upsertSnapshot_false_inv hInvAfterDeps.snapsOk rfl⟩, ?_⟩
                      intro hOk; simp [findSnapshot, upsertSnapshot] at hOk
                  | allOk newCks globalsEnd metaEnvEnd stEnd =>
                      rw [hIncr] at hIncrSpec hIncrElab
                      obtain ⟨hNewValid, _⟩ := hIncrSpec
                      have hAllValid := checkpointsValid_append hPrevValid hNewValid
                      have hDeclEntryInv : DeclPrefixEntryInv
                          { mod := rootMod.name, depSources := depSources, impMods := rootImps,
                            impSpecs := rootImpSpecs, fuel := stAfterDeps.fuel,
                            checkpoints := prevCks ++ newCks } :=
                        ⟨deps, depEntry.v1Deps, depEntry.metaEnv, depEntry.globals, depEntry.checkState,
                         metaEnvEnd, stEnd, globalsEnd, hCurDepParsed,
                         by rw [hFuelAfter]; exact hDepsChkOk,
                         hRootImpsEq.symm, hAllValid, checkpointsElab_append hPrevElab hIncrElab⟩
                      have hPrevTargetVal :
                          checkV2DeclsMatches (st.fuel + 512) rootMod.name rootImpSpecs
                            depEntry.metaEnv (rootMod.decls.take prevCks.length) (prevCks.map (·.sDecl)) =
                          .ok metaEnvStart := by
                        rw [← hFuelAfter]
                        exact checkpointsValid_match_target hPrevValid hPrevF2
                      have hPrevChk :
                          checkModDecls st.fuel rootMod.name (rootImpSpecs.map (·.mod))
                            depEntry.checkState (prevCks.map (·.sDecl)) =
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
                      let curSMod : SModule :=
                        { name := rootMod.name, imports := rootMod.imports,
                          decls := (prevCks ++ newCks).map (·.sDecl) }
                      have hCurSModEq :
                          ({ name := rootMod.name, imports := rootMod.imports,
                             decls := prevCks.map (·.sDecl) ++ newCks.map (·.sDecl) } : SModule) =
                          curSMod := by
                        simp [curSMod, List.map_append]
                      rw [hCurSModEq] at hCert hMatch hCov hElab hSig hAssump
                      rw [← hModsEq] at hCert hMatch
                      have hGraphRoot :
                          V2ModuleGraphValid (filesToCharMap (effectiveFilesFor disk st uri version? text rootMod.name))
                            rootMod.name v2Mods := by
                        simpa [effFiles, hRootEqParsed] using hGraphValid
                      have hParseRoot :
                          ∀ m ∈ v2Mods, ∃ cs,
                            filesToCharMap (effectiveFilesFor disk st uri version? text rootMod.name) m.name = some cs ∧
                            ParsesV2CharSource cs m := by
                        simpa [effFiles, hRootEqParsed] using hAllParse
                      have hFilesSelf :
                          filesToCharMap (effectiveFilesFor disk st uri version? text rootMod.name) rootMod.name =
                            some text.toList := by
                        simp [filesToCharMap, effectiveFilesFor, buildEffectiveFiles]
                      let fullRep := reportOfCheckState (depEntry.v1Deps ++ [curSMod]) stEnd
                      have hSnapSound : ∀ dd, AcceptedSnapshotSound
                          { uri := uri, version? := version?, text := text,
                            modName? := some rootMod.name, impMods := rootImps, impSpecs := rootImpSpecs,
                            decls := buildDeclIndex uri text rootMod (some fullRep) (withRefs := true),
                            depDecls := dd, goals := [], diagnostics := [], checkedOk := true } :=
                        fun _ =>
                          ⟨filesToCharMap (effectiveFilesFor disk st uri version? text rootMod.name),
                           st.fuel, rootMod, v2Mods, depEntry.v1Deps ++ [curSMod], metaEnvEnd, fullRep,
                           rfl, rfl, rfl, hFilesSelf, hRootParse, hRootMem, hGraphRoot, hParseRoot,
                           hCert, hMatch, hCov, hElab, hSig, hAssump⟩
                      try dsimp only
                      refine ⟨⟨hInvAfterDeps.modCacheOk,
                        upsertDeclPrefix_inv hInvAfterDeps.declCacheOk hDeclEntryInv,
                        upsertSnapshot_true_inv hInvAfterDeps.snapsOk (hSnapSound _)⟩, ?_⟩
                      intro _
                      exact ⟨rootMod, v2Mods, depEntry.v1Deps ++ [curSMod], metaEnvEnd, fullRep,
                        hRootParse, hRootMem, hGraphRoot, hParseRoot,
                        hCert, hMatch, hCov, hElab, hSig, hAssump⟩

/-- **State-Machine Soundness of `handleMessage` (`feijoa lsp` JSON-RPC dispatcher):**
    Across every JSON-RPC 2.0 request or notification (`initialize`, `didOpen`, `didChange`,
    `didSave`, `didClose`, `hover`, `definition`, `completion`, `feijoa/goals`, `shutdown`, `exit`),
    `handleMessage` preserves `ServerStateInv`, so **every** snapshot in `st'.docSnapshots` with
    `checkedOk = true` satisfies `AcceptedSnapshotSound` (`V2ModuleGraphValid`, `V2ModsMatch`,
    `ElaboratesDecl`, `SigWf`, and `AssumptionsSound`). -/
theorem handleMessage_checkedOk_sound {disk : WorkspaceDiskMap} {st : ServerState}
    {msg : JsonVal} (hInv : ServerStateInv st) :
    let (st', _) := handleMessage disk st msg
    ServerStateInv st' ∧
    (∀ snap ∈ st'.docSnapshots, snap.checkedOk = true → AcceptedSnapshotSound snap) := by
  have hSame : ∀ (s : ServerState),
      s.modPrefixCache = st.modPrefixCache →
      s.declPrefixCache = st.declPrefixCache →
      s.docSnapshots = st.docSnapshots →
      ServerStateInv s :=
    fun s h1 h2 h3 => ⟨h1 ▸ hInv.modCacheOk, h2 ▸ hInv.declCacheOk, h3 ▸ hInv.snapsOk⟩
  have hPres : ServerStateInv (handleMessage disk st msg).1 := by
    unfold handleMessage
    split
    · -- JsonVal.obj
      try dsimp only
      split
      · split <;> exact hInv
      · try dsimp only
        split
        · exact hSame _ rfl rfl rfl
        · split
          · split <;> exact hInv
          · split
            · split <;> exact hInv
            · split
              · split <;> exact hSame _ rfl rfl rfl
              · exact hInv
              · split <;> exact hSame _ rfl rfl rfl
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
                · refine ⟨hInv.modCacheOk, hInv.declCacheOk, ?_⟩
                  intro snap hMem hOk
                  exact hInv.snapsOk snap (List.mem_filter.mp hMem).1 hOk
                · exact hInv
              all_goals
                repeat (first | exact hInv | exact hSame _ rfl rfl rfl | split)
    · exact hInv
  exact ⟨hPres, hPres.snapsOk⟩

/-- `handleRawMessage` preserves `ServerStateInv` and `AcceptedSnapshotSound` on arbitrary inputs. -/
theorem handleRawMessage_checkedOk_sound {disk : WorkspaceDiskMap} {st : ServerState}
    {rawBody : String} (hInv : ServerStateInv st) :
    let (st', _) := handleRawMessage disk st rawBody
    ServerStateInv st' ∧
    (∀ snap ∈ st'.docSnapshots, snap.checkedOk = true → AcceptedSnapshotSound snap) := by
  unfold handleRawMessage
  cases parseJson rawBody with
  | error _ => exact ⟨hInv, hInv.snapsOk⟩
  | ok j => exact handleMessage_checkedOk_sound hInv

end Feijoa.LSP
