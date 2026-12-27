import Feijoa.Frontend.Surface.Validate.LvlSound

/-!
# Soundness Specifications and Proofs for `Feijoa.Frontend.Surface.Validate` (`Validate/Sound.lean`)

Contains the declarative skeleton-correspondence relations (`SurfaceMatches`, `SurfaceDeclMatches`,
`SurfaceModMatches`, `SurfaceModsMatch`) and their constructive `[propext]` soundness proofs, isolated
from `Validate/Defs.lean` so `feijoa:exe` does not import validator proof terms (#148, #149).
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend

@[simp] theorem lookupLet_nil (x : Name) : lookupLet x [] = none := rfl

@[simp] theorem lookupLet_cons (x y : Name) (s : LetSlot) (rest : List (Name × LetSlot)) :
    lookupLet x ((y, s) :: rest) = if nameEq x y then some (s, rest) else lookupLet x rest := by
  have h1 : lookupLet x ((y, s) :: rest) =
      (match nameEq x y with | true => some (s, rest) | false => lookupLet x rest) := rfl
  rw [h1]
  cases nameEq x y <;> rfl

@[simp] theorem collectSAppAux_app (f u : CoreExpr) (acc : List CoreExpr) :
    collectSAppAux (.app f u) acc = collectSAppAux f (u :: acc) := rfl

theorem collectSApp_eq (e : CoreExpr) : collectSApp e = collectSAppAux e [] := rfl

theorem lvlsMatch_true_iff {isLocal : Bool} {arity : Nat}
    {surfaceLvls? : Option (List SLvl)} {coreLvls : List SLvl} :
    lvlsMatch isLocal arity surfaceLvls? coreLvls = true ↔
      (if isLocal then surfaceLvls? = none ∧ coreLvls = []
       else match surfaceLvls? with
         | some ls =>
             (∀ ρ : Name → Nat, ls.map (sLvlEval ρ) = coreLvls.map (sLvlEval ρ)) ∧
               coreLvls.length = arity
         | none => coreLvls.length = arity) := by
  cases isLocal with
  | true =>
      cases surfaceLvls? <;> cases coreLvls <;> simp [lvlsMatch]
  | false =>
      cases surfaceLvls? with
      | none => exact sLvlListLenEq_true_iff
      | some ls =>
          have h1 : lvlsMatch false arity (some ls) coreLvls =
              (match sLvlListEqv ls coreLvls with
               | true => sLvlListLenEq coreLvls arity
               | false => false) := rfl
          rw [h1]
          cases hEq : sLvlListEqv ls coreLvls with
          | true =>
              have hls := sLvlListEqv_iff.mp hEq
              dsimp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun hLen => ⟨hls, sLvlListLenEq_true_iff.mp hLen⟩,
                     fun ⟨_, hLen⟩ => sLvlListLenEq_true_iff.mpr hLen⟩
          | false =>
              dsimp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨(fun h => nomatch h), fun ⟨hls, _⟩ => ?_⟩
              rw [sLvlListEqv_iff.mpr hls] at hEq
              cases hEq

theorem lvlsMatchLazy_eq (isLocal : Bool) (arity : Unit → Nat)
    (surfaceLvls? : Option (List SLvl)) (coreLvls : List SLvl) :
    lvlsMatchLazy isLocal arity surfaceLvls? coreLvls = lvlsMatch isLocal (arity ()) surfaceLvls? coreLvls := by
  cases isLocal <;> rfl

theorem implicitGlobalHeadFrom_eq (ctx : ValCtx) (hd : SurfaceExpr) :
    implicitGlobalHeadFrom ctx hd =
      match hd with
      | .var g _ =>
          !memName g ctx.tctx && (lookupLet g ctx.letEnv).isNone && !isOwnDeclName ctx g &&
          hasImplicitMode (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g)
      | .qvar m g _ => hasImplicitMode (lookupQualMetaModes ctx.metaEnv m g)
      | _ => false := by
  cases hd <;> try rfl
  case var g lvls? =>
    dsimp only
    have h1 : implicitGlobalHeadFrom ctx (.var g lvls?) =
        (match memName g ctx.tctx with
         | true => false
         | false =>
             match lookupLet g ctx.letEnv with
             | some _ => false
             | none =>
                 match nameEq g ctx.declName with
                 | true => false
                 | false =>
                     match (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g).hit? with
                     | some entry => hasImplicitMode entry.modes
                     | none => false) := rfl
    rw [h1]
    unfold isOwnDeclName lookupMetaModesSpecs
    cases memName g ctx.tctx <;> cases lookupLet g ctx.letEnv <;> cases nameEq g ctx.declName <;>
      cases (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g).hit? <;> rfl
  case qvar mod g lvls? =>
    dsimp only
    have h1 : implicitGlobalHeadFrom ctx (.qvar mod g lvls?) =
        (match findEntryModName (·.mod) (·.name) mod g ctx.metaEnv with
         | some entry => hasImplicitMode entry.modes
         | none => false) := rfl
    rw [h1]
    unfold lookupQualMetaModes
    cases findEntryModName (·.mod) (·.name) mod g ctx.metaEnv <;> rfl

theorem implicitGlobalHead_eq (ctx : ValCtx) (e : SurfaceExpr) :
    implicitGlobalHead ctx e =
      match (collectSurfaceApp e).1 with
      | .var g _ =>
          !memName g ctx.tctx && (lookupLet g ctx.letEnv).isNone && !isOwnDeclName ctx g &&
          hasImplicitMode (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g)
      | .qvar m g _ => hasImplicitMode (lookupQualMetaModes ctx.metaEnv m g)
      | _ => false := by
  have h1 : implicitGlobalHead ctx e =
      (match collectSurfaceApp e with | (hd, _) => implicitGlobalHeadFrom ctx hd) := rfl
  rw [h1]
  cases collectSurfaceApp e with
  | mk hd _ => exact implicitGlobalHeadFrom_eq ctx hd

@[simp] theorem checkSurfaceArgs_consExp (chk : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx)
    (ms : List BinderMode) (a2 : SurfaceExpr) (v2s : List SurfaceExpr) (a1 : CoreExpr) (v1s : List CoreExpr) :
    checkSurfaceArgs chk ctx (.explicit :: ms) (a2 :: v2s) (a1 :: v1s) =
      (chk ctx a2 a1 && checkSurfaceArgs chk ctx ms v2s v1s) := by
  have h1 : checkSurfaceArgs chk ctx (.explicit :: ms) (a2 :: v2s) (a1 :: v1s) =
      (match chk ctx a2 a1 with | true => checkSurfaceArgs chk ctx ms v2s v1s | false => false) := rfl
  rw [h1]
  cases chk ctx a2 a1 <;> rfl

@[simp] theorem checkSurfaceArgs_consExtra (chk : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx)
    (a2 : SurfaceExpr) (v2s : List SurfaceExpr) (a1 : CoreExpr) (v1s : List CoreExpr) :
    checkSurfaceArgs chk ctx [] (a2 :: v2s) (a1 :: v1s) =
      (chk ctx a2 a1 && checkSurfaceArgs chk ctx [] v2s v1s) := by
  have h1 : checkSurfaceArgs chk ctx [] (a2 :: v2s) (a1 :: v1s) =
      (match chk ctx a2 a1 with | true => checkSurfaceArgs chk ctx [] v2s v1s | false => false) := rfl
  rw [h1]
  cases chk ctx a2 a1 <;> rfl

theorem checkSurfaceGlobalSpine_eq (go : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx)
    (surfaceHead : SurfaceExpr) (surfaceArgs : List SurfaceExpr) (v1 : CoreExpr) :
    checkSurfaceGlobalSpine go ctx surfaceHead surfaceArgs v1 =
      match surfaceHead with
      | .var g lvls? =>
          match collectSApp v1 with
          | (.var g' coreLvls, coreArgs) =>
              nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g && varVisibleUnqual ctx g &&
              lvlsMatch false (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) lvls? coreLvls &&
              checkSurfaceArgs go ctx (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) surfaceArgs coreArgs
          | (.qvar m' g' coreLvls, coreArgs) =>
              nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g &&
              varResolvesToImport ctx m' g &&
              lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m' g) lvls? coreLvls &&
              checkSurfaceArgs go ctx (lookupQualMetaModes ctx.metaEnv m' g) surfaceArgs coreArgs
          | _ => false
      | .qvar m g lvls? =>
          match collectSApp v1 with
          | (.qvar m' g' coreLvls, coreArgs) =>
              modNameEq m m' && nameEq g g' &&
              lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m g) lvls? coreLvls &&
              checkSurfaceArgs go ctx (lookupQualMetaModes ctx.metaEnv m g) surfaceArgs coreArgs
          | _ => false
      | _ => false := by
  cases surfaceHead <;> try rfl
  case var g lvls? =>
    dsimp only
    have h1 : checkSurfaceGlobalSpine go ctx (.var g lvls?) surfaceArgs v1 =
        (match memName g ctx.tctx with
         | true => false
         | false =>
             match letNameMatchable ctx g with
             | false => false
             | true =>
                 match nameEq g ctx.declName with
                 | true => false
                 | false =>
                     match collectSApp v1 with
                     | (coreHead, coreArgs) =>
                         match coreHead with
                         | .var g' coreLvls =>
                             match nameEq g g' with
                             | false => false
                             | true =>
                                 match (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g).hit? with
                                 | some entry =>
                                     match lvlsMatch false entry.levelArity lvls? coreLvls with
                                     | true => checkSurfaceArgs go ctx entry.modes surfaceArgs coreArgs
                                     | false => false
                                 | none => false
                         | .qvar m' g' coreLvls =>
                             match nameEq g g' with
                             | false => false
                             | true =>
                                 match resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g with
                                 | .importedHit entry =>
                                     match modNameEq entry.mod m' with
                                     | false => false
                                     | true =>
                                         let qEntry? := findEntryModName (·.mod) (·.name) m' g ctx.metaEnv
                                         let arity := match qEntry? with | some qe => qe.levelArity | none => 0
                                         let modes := match qEntry? with | some qe => qe.modes | none => []
                                         match lvlsMatch false arity lvls? coreLvls with
                                         | true => checkSurfaceArgs go ctx modes surfaceArgs coreArgs
                                         | false => false
                                 | _ => false
                         | _ => false) := rfl
    rw [h1]
    unfold nameMatchable isOwnDeclName varVisibleUnqual varResolvesToImport
      lookupMetaLvlAritySpecs lookupMetaModesSpecs lookupQualMetaLvlArity lookupQualMetaModes
    cases collectSApp v1 with
    | mk hd1 coreArgs =>
        cases hd1 <;> dsimp only
        case var g' coreLvls =>
          cases nameEq g g' <;> cases memName g ctx.tctx <;> cases letNameMatchable ctx g <;>
            cases nameEq g ctx.declName <;> try rfl
          cases (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g).hit? with
          | none => rfl
          | some entry =>
              dsimp only
              cases lvlsMatch false entry.levelArity lvls? coreLvls <;> rfl
        case qvar m' g' coreLvls =>
          cases nameEq g g' <;> cases memName g ctx.tctx <;> cases letNameMatchable ctx g <;>
            cases nameEq g ctx.declName <;> try rfl
          cases resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g <;> try rfl
          rename_i entry
          dsimp only
          cases modNameEq entry.mod m' <;> try rfl
          cases findEntryModName (·.mod) (·.name) m' g ctx.metaEnv with
          | none =>
              dsimp only
              cases lvlsMatch false 0 lvls? coreLvls <;> rfl
          | some qe =>
              dsimp only
              cases lvlsMatch false qe.levelArity lvls? coreLvls <;> rfl
        all_goals
          cases memName g ctx.tctx <;> try rfl
          cases letNameMatchable ctx g <;> try rfl
          cases nameEq g ctx.declName <;> rfl
  case qvar mod g lvls? =>
    dsimp only
    have h1 : checkSurfaceGlobalSpine go ctx (.qvar mod g lvls?) surfaceArgs v1 =
        (match collectSApp v1 with
         | (coreHead, coreArgs) =>
             match coreHead with
             | .qvar m' g' coreLvls =>
                 match modNameEq mod m' with
                 | false => false
                 | true =>
                     match nameEq g g' with
                     | false => false
                     | true =>
                         let qEntry? := findEntryModName (·.mod) (·.name) mod g ctx.metaEnv
                         let arity := match qEntry? with | some qe => qe.levelArity | none => 0
                         let modes := match qEntry? with | some qe => qe.modes | none => []
                         match lvlsMatch false arity lvls? coreLvls with
                         | true => checkSurfaceArgs go ctx modes surfaceArgs coreArgs
                         | false => false
             | _ => false) := rfl
    rw [h1]
    cases collectSApp v1 with
    | mk hd1 coreArgs =>
        unfold lookupQualMetaLvlArity lookupQualMetaModes
        cases hd1 <;> try rfl
        case qvar m' g' coreLvls =>
          dsimp only
          cases modNameEq mod m' <;> try rfl
          cases nameEq g g' <;> try rfl
          cases findEntryModName (·.mod) (·.name) mod g ctx.metaEnv with
          | none =>
              dsimp only
              cases lvlsMatch false 0 lvls? coreLvls <;> rfl
          | some qe =>
              dsimp only
              cases lvlsMatch false qe.levelArity lvls? coreLvls <;> rfl

private theorem checkSurfaceRecSelfSpine_eq (ctx : ValCtx)
    (surfaceHead : SurfaceExpr) (surfaceArgs : List SurfaceExpr) (v1 : CoreExpr) :
    checkSurfaceRecSelfSpine ctx surfaceHead surfaceArgs v1 =
      match ctx.recCtx, surfaceHead, v1 with
      | some rc, .var g lvls?, .var coreName [] =>
          nameEq g rc.selfFn && nameEq coreName rc.ihVar &&
          recLvlsMatch rc.selfLvlParams lvls? &&
          memName rc.scrutName rc.expParams &&
          matchRecArgs rc.scrutName rc.recVar rc.expParams surfaceArgs
      | some rc, .noImpVar g lvls?, .var coreName [] =>
          nameEq g rc.selfFn && nameEq coreName rc.ihVar &&
          recLvlsMatch rc.selfLvlParams lvls? &&
          matchRecArgs rc.scrutName rc.recVar rc.allParams surfaceArgs
      | _, _, _ => false := by
  cases ctx with
  | mk metaEnv curMod impMods impSpecs tctx letEnv recCtx declName =>
      cases recCtx with
      | none => rfl
      | some rc =>
          cases surfaceHead <;> try rfl
          case var g lvls? =>
            cases v1 <;> try rfl
            case var coreName coreLvls =>
              cases coreLvls <;> try rfl
              dsimp only
              change (match nameEq g rc.selfFn with
                      | false => false
                      | true =>
                          match nameEq coreName rc.ihVar with
                          | false => false
                          | true =>
                              match recLvlsMatch rc.selfLvlParams lvls? with
                              | false => false
                              | true =>
                                  match memName rc.scrutName rc.expParams with
                                  | true => matchRecArgs rc.scrutName rc.recVar rc.expParams surfaceArgs
                                  | false => false) = _
              cases nameEq g rc.selfFn <;> cases nameEq coreName rc.ihVar <;>
                cases recLvlsMatch rc.selfLvlParams lvls? <;>
                cases memName rc.scrutName rc.expParams <;> rfl
          case noImpVar g lvls? =>
            cases v1 <;> try rfl
            case var coreName coreLvls =>
              cases coreLvls <;> try rfl
              dsimp only
              change (match nameEq g rc.selfFn with
                      | false => false
                      | true =>
                          match nameEq coreName rc.ihVar with
                          | false => false
                          | true =>
                              match recLvlsMatch rc.selfLvlParams lvls? with
                              | true => matchRecArgs rc.scrutName rc.recVar rc.allParams surfaceArgs
                              | false => false) = _
              cases nameEq g rc.selfFn <;> cases nameEq coreName rc.ihVar <;>
                cases recLvlsMatch rc.selfLvlParams lvls? <;> rfl

theorem checkSurfaceAppSpine_eq (go : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx)
    (e : SurfaceExpr) (v1 : CoreExpr) :
    checkSurfaceAppSpine go ctx e v1 =
      ((match (collectSurfaceApp e).1 with
        | .var g lvls? =>
            match collectSApp v1 with
            | (.var g' coreLvls, coreArgs) =>
                nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g && varVisibleUnqual ctx g &&
                lvlsMatch false (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) lvls? coreLvls &&
                checkSurfaceArgs go ctx (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) (collectSurfaceApp e).2 coreArgs
            | (.qvar m' g' coreLvls, coreArgs) =>
                nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g &&
                varResolvesToImport ctx m' g &&
                lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m' g) lvls? coreLvls &&
                checkSurfaceArgs go ctx (lookupQualMetaModes ctx.metaEnv m' g) (collectSurfaceApp e).2 coreArgs
            | _ => false
        | .qvar m g lvls? =>
            match collectSApp v1 with
            | (.qvar m' g' coreLvls, coreArgs) =>
                modNameEq m m' && nameEq g g' &&
                lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m g) lvls? coreLvls &&
                checkSurfaceArgs go ctx (lookupQualMetaModes ctx.metaEnv m g) (collectSurfaceApp e).2 coreArgs
            | _ => false
        | _ => false) ||
       (match ctx.recCtx, (collectSurfaceApp e).1, v1 with
        | some rc, .var g lvls?, .var coreName [] =>
            nameEq g rc.selfFn && nameEq coreName rc.ihVar &&
            recLvlsMatch rc.selfLvlParams lvls? &&
            memName rc.scrutName rc.expParams &&
            matchRecArgs rc.scrutName rc.recVar rc.expParams (collectSurfaceApp e).2
        | some rc, .noImpVar g lvls?, .var coreName [] =>
            nameEq g rc.selfFn && nameEq coreName rc.ihVar &&
            recLvlsMatch rc.selfLvlParams lvls? &&
            matchRecArgs rc.scrutName rc.recVar rc.allParams (collectSurfaceApp e).2
        | _, _, _ => false) ||
       (match e, v1 with
        | .app f u, .app f' u' =>
            !implicitGlobalHead ctx (.app f u) && !globalSpineAligned ctx (.app f u) (.app f' u') &&
              go ctx f f' && go ctx u u'
        | _, _ => false)) := by
  have h1 : checkSurfaceAppSpine go ctx e v1 =
      (match collectSurfaceApp e with
       | (surfaceHead, surfaceArgs) =>
           match checkSurfaceGlobalSpine go ctx surfaceHead surfaceArgs v1 with
           | true => true
           | false =>
               match checkSurfaceRecSelfSpine ctx surfaceHead surfaceArgs v1 with
               | true => true
               | false =>
                   match e, v1 with
                   | .app f u, .app f' u' =>
                       match implicitGlobalHeadFrom ctx surfaceHead with
                       | true => false
                       | false =>
                           match checkSurfaceGlobalSpine (fun _ _ _ => true) ctx surfaceHead surfaceArgs v1 with
                           | true => false
                           | false => match go ctx f f' with | true => go ctx u u' | false => false
                   | _, _ => false) := rfl
  rw [h1]
  cases hC2 : collectSurfaceApp e with
  | mk surfaceHead surfaceArgs =>
      dsimp only
      rw [checkSurfaceGlobalSpine_eq, checkSurfaceRecSelfSpine_eq]
      cases (match surfaceHead with
        | .var g lvls? =>
            match collectSApp v1 with
            | (.var g' coreLvls, coreArgs) =>
                nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g && varVisibleUnqual ctx g &&
                lvlsMatch false (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) lvls? coreLvls &&
                checkSurfaceArgs go ctx (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) surfaceArgs coreArgs
            | (.qvar m' g' coreLvls, coreArgs) =>
                nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g &&
                varResolvesToImport ctx m' g &&
                lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m' g) lvls? coreLvls &&
                checkSurfaceArgs go ctx (lookupQualMetaModes ctx.metaEnv m' g) surfaceArgs coreArgs
            | _ => false
        | .qvar m g lvls? =>
            match collectSApp v1 with
            | (.qvar m' g' coreLvls, coreArgs) =>
                modNameEq m m' && nameEq g g' &&
                lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m g) lvls? coreLvls &&
                checkSurfaceArgs go ctx (lookupQualMetaModes ctx.metaEnv m g) surfaceArgs coreArgs
            | _ => false
        | _ => false) <;> try rfl
      cases (match ctx.recCtx, surfaceHead, v1 with
        | some rc, .var g lvls?, .var coreName [] =>
            nameEq g rc.selfFn && nameEq coreName rc.ihVar &&
            recLvlsMatch rc.selfLvlParams lvls? &&
            memName rc.scrutName rc.expParams &&
            matchRecArgs rc.scrutName rc.recVar rc.expParams surfaceArgs
        | some rc, .noImpVar g lvls?, .var coreName [] =>
            nameEq g rc.selfFn && nameEq coreName rc.ihVar &&
            recLvlsMatch rc.selfLvlParams lvls? &&
            matchRecArgs rc.scrutName rc.recVar rc.allParams surfaceArgs
        | _, _, _ => false) <;> try rfl
      dsimp only [Bool.false_or]
      cases e <;> try rfl
      case app f u =>
        cases v1 <;> try rfl
        case app f' u' =>
          dsimp only
          have hImp : implicitGlobalHead ctx (.app f u) = implicitGlobalHeadFrom ctx surfaceHead := by
            have h0 : implicitGlobalHead ctx (.app f u) =
                (match collectSurfaceApp (.app f u) with | (hd, _) => implicitGlobalHeadFrom ctx hd) := rfl
            rw [h0, hC2]
          have hAl : globalSpineAligned ctx (.app f u) (.app f' u') =
              checkSurfaceGlobalSpine (fun _ _ _ => true) ctx surfaceHead surfaceArgs (.app f' u') := by
            have h0 : globalSpineAligned ctx (.app f u) (.app f' u') =
                checkSurfaceGlobalSpine (fun _ _ _ => true) ctx (collectSurfaceApp (.app f u)).1
                  (collectSurfaceApp (.app f u)).2 (.app f' u') := rfl
            rw [h0, hC2]
          rw [hImp, hAl]
          cases implicitGlobalHeadFrom ctx surfaceHead <;>
            cases checkSurfaceGlobalSpine (fun _ _ _ => true) ctx surfaceHead surfaceArgs (.app f' u') <;>
            cases go ctx f f' <;> rfl


/-- Declarative single-step structure projection matching: `v1` is a visible qualified call
    `(pMod, pName)` applied to its declared implicit structure parameters and explicit receiver `recv`. -/
def ProjStepMatches (env : SurfaceMetaEnv) (curMod : ModName) (impMods : List ModName)
    (pMod : ModName) (pName : Name) (recv v1 : CoreExpr) : Prop :=
  (pMod = curMod ∨ pMod ∈ impMods) ∧
  ∃ sls args,
    collectSApp v1 = (.qvar pMod pName sls, args) ∧
    projStepArity? env pMod pName = some args.length ∧
    args.getLast? = some recv

/-- Declarative non-empty structure projection chain (innermost-first application order)
    relating receiver `recv` to `v1`. -/
inductive ProjChainMatches (env : SurfaceMetaEnv) (curMod : ModName) (impMods : List ModName) :
    List (ModName × Name) → CoreExpr → CoreExpr → Prop where
  | single {pMod pName recv v1} :
      ProjStepMatches env curMod impMods pMod pName recv v1 →
      ProjChainMatches env curMod impMods [(pMod, pName)] recv v1
  | cons {pMod pName rest recv mid v1} :
      ProjStepMatches env curMod impMods pMod pName recv mid →
      ProjChainMatches env curMod impMods rest mid v1 →
      ProjChainMatches env curMod impMods ((pMod, pName) :: rest) recv v1


theorem peelProjStep_sound {env curMod impMods v1 pMod pName recv}
    (h : peelProjStep env curMod impMods v1 = some (pMod, pName, recv)) :
    ProjStepMatches env curMod impMods pMod pName recv v1 := by
  unfold peelProjStep at h
  cases hApp : collectSApp v1 with
  | mk hd args =>
      rw [hApp] at h
      cases hd with
      | qvar m nm sls =>
          dsimp only at h
          cases hVis : (modNameEq m curMod || memMod m impMods) with
          | false => rw [hVis] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              rw [hVis] at h; simp only [↓reduceIte] at h
              cases hAr : projStepArity? env m nm with
              | none => rw [hAr] at h; cases h
              | some arity =>
                  rw [hAr] at h; dsimp only at h
                  cases hLen : (Nat.beq args.length arity) with
                  | false => rw [hLen] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
                  | true =>
                      rw [hLen] at h; simp only [↓reduceIte] at h
                      cases hLast : args.getLast? with
                      | none => rw [hLast] at h; cases h
                      | some r =>
                          rw [hLast] at h; dsimp only at h
                          injection h with h1
                          have hm : m = pMod := congrArg Prod.fst h1
                          have h2 := congrArg Prod.snd h1
                          have hnm : nm = pName := congrArg Prod.fst h2
                          have hr : r = recv := congrArg Prod.snd h2
                          subst hm; subst hnm; subst hr
                          have hVisP : m = curMod ∨ m ∈ impMods := by
                            cases hmEq : modNameEq m curMod with
                            | true => exact Or.inl (modNameEq_true_iff.mp hmEq)
                            | false =>
                                rw [hmEq, Bool.false_or] at hVis
                                exact Or.inr (memMod_true_iff.mp hVis)
                          have hLenEq : args.length = arity := Nat.eq_of_beq_eq_true hLen
                          rw [← hLenEq] at hAr
                          exact ⟨hVisP, sls, args, hApp, hAr, hLast⟩
      | _ => dsimp only at h; cases h

/-- Declarative instance application: `v1` is the declared instance `(m, g)` of the current or an
    imported module (`SurfaceMetaEntry.isInstance`, ADR-19 rule 4), with binder modes `ms`, applied to
    `args`. -/
def InstAppMatches (env : SurfaceMetaEnv) (curMod : ModName) (impMods : List ModName)
    (ms : List BinderMode) (args : List CoreExpr) (v1 : CoreExpr) : Prop :=
  ∃ m g sls e,
    collectSApp v1 = (.qvar m g sls, args) ∧ (m = curMod ∨ m ∈ impMods) ∧
    findEntryModName (·.mod) (·.name) m g env = some e ∧ e.isInstance = true ∧ e.modes = ms

theorem peelInstApp_sound {env curMod impMods v1 ms args}
    (h : peelInstApp env curMod impMods v1 = some (ms, args)) :
    InstAppMatches env curMod impMods ms args v1 := by
  unfold peelInstApp at h
  cases hApp : collectSApp v1 with
  | mk hd args0 =>
      rw [hApp] at h
      cases hd with
      | qvar m g sls =>
          dsimp only at h
          cases hVis : (modNameEq m curMod || memMod m impMods) with
          | false => rw [hVis] at h; cases h
          | true =>
              rw [hVis] at h; dsimp only at h
              cases hE : findEntryModName (·.mod) (·.name) m g env with
              | none => rw [hE] at h; cases h
              | some e =>
                  rw [hE] at h; dsimp only at h
                  cases hI : e.isInstance with
                  | false => rw [hI] at h; cases h
                  | true =>
                      rw [hI] at h; dsimp only at h
                      injection h with h1
                      have hms : e.modes = ms := congrArg Prod.fst h1
                      have has : args0 = args := congrArg Prod.snd h1
                      subst has
                      have hVisP : m = curMod ∨ m ∈ impMods := by
                        cases hmEq : modNameEq m curMod with
                        | true => exact Or.inl (modNameEq_true_iff.mp hmEq)
                        | false =>
                            rw [hmEq, Bool.false_or] at hVis
                            exact Or.inr (memMod_true_iff.mp hVis)
                      exact ⟨m, g, sls, e, hApp, hVisP, hE, hI, hms⟩
      | _ => dsimp only at h; cases h

mutual
  /-- The fills the validator admits at an instance slot (ADR-19, `docs/design/instance-args.md`):
      a term variable bound in scope that no zeta-`let` shadows (a hypothesis; a `match` step's
      recursion hypothesis, which the source never wrote, is `.blocked` by `ValCtx.bindRecHyp`, so
      `letNameMatchable` excludes it; in a zeta-expanded `let`'s right-hand side, a binder bound
      since the `let` is `.blocked` by `boundSinceLet`), a declared structure projection, applied
      to its implicit structure parameters, of an admitted fill, or a declared instance applied to
      admitted fills at its instance binders (`SurfaceInstArgs`). Nothing here says the fill is unique
      or of the slot's type: the kernel types every argument, so a projection or an instance that
      fills a slot whose type is a class is class-typed. -/
  inductive SurfaceInstFill (ctx : ValCtx) : CoreExpr → Prop where
    | hyp {x} : memName x ctx.tctx = true → letNameMatchable ctx x = true →
        SurfaceInstFill ctx (.var x [])
    | proj {pMod pName recv v1} :
        ProjStepMatches ctx.metaEnv ctx.curMod ctx.impMods pMod pName recv v1 →
        SurfaceInstFill ctx recv → SurfaceInstFill ctx v1
    /-- A declared instance applied to its arguments (ADR-19 rule 4, tiers 2 and 3). -/
    | inst {ms args v1} :
        InstAppMatches ctx.metaEnv ctx.curMod ctx.impMods ms args v1 →
        SurfaceInstArgs ctx ms args → SurfaceInstFill ctx v1

  /-- The arguments of a declared instance: one for each binder mode, which is implicit or
      instance; an implicit one is left to the kernel's typing, as `SurfaceArgsMatch.skipImp` leaves
      it, and an instance one is again an admitted fill. -/
  inductive SurfaceInstArgs (ctx : ValCtx) : List BinderMode → List CoreExpr → Prop where
    | nil : SurfaceInstArgs ctx [] []
    | imp {ms a args} : SurfaceInstArgs ctx ms args → SurfaceInstArgs ctx (.implicit :: ms) (a :: args)
    | inst {ms a args} :
        SurfaceInstFill ctx a → SurfaceInstArgs ctx ms args → SurfaceInstArgs ctx (.inst :: ms) (a :: args)
end

theorem instArgsOk_sound {ctx : ValCtx} {chk : CoreExpr → Bool}
    (hchk : ∀ a, chk a = true → SurfaceInstFill ctx a) :
    ∀ {ms args}, instArgsOk chk ms args = true → SurfaceInstArgs ctx ms args
  | [], [], _ => .nil
  | .implicit :: _, _ :: _, h => .imp (instArgsOk_sound hchk h)
  | .inst :: ms, a :: args, h => by
      have e : instArgsOk chk (.inst :: ms) (a :: args) =
          (match chk a with
           | true => instArgsOk chk ms args
           | false => false) := rfl
      rw [e] at h
      cases hA : chk a with
      | true => rw [hA] at h; exact .inst (hchk a hA) (instArgsOk_sound hchk h)
      | false => rw [hA] at h; cases h
  | [], _ :: _, h | .implicit :: _, [], h | .inst :: _, [], h | .explicit :: _, _, h => by
      cases h

/-- `checkSurfaceInstFill` admits only `SurfaceInstFill` terms, at every fuel. -/
theorem checkSurfaceInstFill_sound {ctx : ValCtx} :
    ∀ {fuel : Nat} {a : CoreExpr}, checkSurfaceInstFill ctx fuel a = true → SurfaceInstFill ctx a
  | 0, _, h => nomatch h
  | fuel + 1, a, h => by
      have hProj : ∀ (a : CoreExpr),
          (match peelProjStep ctx.metaEnv ctx.curMod ctx.impMods a with
           | some (_, _, recv) =>
               checkSurfaceInstFillAux ctx.tctx ctx.letEnv ctx.metaEnv ctx.curMod ctx.impMods fuel recv
           | none =>
               match peelInstApp ctx.metaEnv ctx.curMod ctx.impMods a with
               | some (ms, args) =>
                   instArgsOk (checkSurfaceInstFillAux ctx.tctx ctx.letEnv ctx.metaEnv ctx.curMod
                     ctx.impMods fuel) ms args
               | none => false) = true → SurfaceInstFill ctx a := by
        intro a h
        cases hPeel : peelProjStep ctx.metaEnv ctx.curMod ctx.impMods a with
        | some r =>
            obtain ⟨pMod, pName, recv⟩ := r
            rw [hPeel] at h
            exact .proj (peelProjStep_sound hPeel) (checkSurfaceInstFill_sound h)
        | none =>
            rw [hPeel] at h
            dsimp only at h
            cases hInst : peelInstApp ctx.metaEnv ctx.curMod ctx.impMods a with
            | none => rw [hInst] at h; cases h
            | some r =>
                obtain ⟨ms, args⟩ := r
                rw [hInst] at h
                exact .inst (peelInstApp_sound hInst)
                  (instArgsOk_sound (fun b hb => checkSurfaceInstFill_sound hb) h)
      cases a with
      | var x lvls =>
          cases lvls with
          | nil =>
              have h' : (match memName x ctx.tctx with
                  | true => letNameMatchable ctx x
                  | false => false) = true := by
                have e : checkSurfaceInstFill ctx (fuel + 1) (.var x []) =
                    (match memName x ctx.tctx with
                     | true => letNameMatchable ctx x
                     | false => false) := by
                  show (match memName x ctx.tctx with
                    | true =>
                        match lookupLet x ctx.letEnv with
                        | none | some (.bound, _) => true
                        | some (.zeta _ _, _) | some (.blocked, _) => false
                    | false => false) = _
                  cases memName x ctx.tctx <;> rfl
                rw [← e]; exact h
              cases hMem : memName x ctx.tctx with
              | true => rw [hMem] at h'; exact .hyp hMem h'
              | false => rw [hMem] at h'; cases h'
          | cons l ls => exact hProj _ h
      | _ => exact hProj _ h

/-! ## 3. Declarative Skeleton Correspondence (`SurfaceMatches`, `SurfaceDeclMatches`, `SurfaceModsMatch`) -/

mutual
  inductive SurfaceMotiveMatch : ValCtx → Option (Name × SurfaceExpr) → Name → CoreExpr → Prop where
    | none {ctx x C'} : SurfaceMotiveMatch ctx none x C'
    | some {ctx x C C'} : SurfaceMatches (ctx.bindVar x) C C' → SurfaceMotiveMatch ctx (some (x, C)) x C'

  inductive SurfaceOptMatch : ValCtx → Option SurfaceExpr → CoreExpr → Prop where
    | none {ctx A'} : SurfaceOptMatch ctx none A'
    | some {ctx A A'} : SurfaceMatches ctx A A' → SurfaceOptMatch ctx (some A) A'

  /-- Argument-spine matching allowing elaborator-filled slots **only** at `.implicit` positions,
      and at `.inst` positions with a fill `SurfaceInstFill` admits. -/
  inductive SurfaceArgsMatch : ValCtx → List BinderMode → List SurfaceExpr → List CoreExpr → Prop where
    | nil {ctx} : SurfaceArgsMatch ctx [] [] []
    | skipImp {ctx ms v2s a1 v1s} :
        SurfaceArgsMatch ctx ms v2s v1s → SurfaceArgsMatch ctx (.implicit :: ms) v2s (a1 :: v1s)
    | consExp {ctx ms a2 v2s a1 v1s} :
        SurfaceMatches ctx a2 a1 → SurfaceArgsMatch ctx ms v2s v1s →
        SurfaceArgsMatch ctx (.explicit :: ms) (a2 :: v2s) (a1 :: v1s)
    | consExtra {ctx a2 v2s a1 v1s} :
        SurfaceMatches ctx a2 a1 → SurfaceArgsMatch ctx [] v2s v1s →
        SurfaceArgsMatch ctx [] (a2 :: v2s) (a1 :: v1s)
    | dropTrailingModes {ctx ms} : SurfaceArgsMatch ctx ms [] []
    /-- An instance slot the author left out holds a fill `SurfaceInstFill` admits. -/
    | fillInst {ctx ms v2s a1 v1s} :
        SurfaceInstFill ctx a1 → SurfaceArgsMatch ctx ms v2s v1s →
        SurfaceArgsMatch ctx (.inst :: ms) v2s (a1 :: v1s)
    /-- An instance slot the author filled with `{{a2}}` holds what `a2` matches. -/
    | consInst {ctx ms a2 v2s a1 v1s} :
        SurfaceMatches ctx a2 a1 → SurfaceArgsMatch ctx ms v2s v1s →
        SurfaceArgsMatch ctx (.inst :: ms) (.unOp .instArg a2 :: v2s) (a1 :: v1s)

  /-- Declarative structural correspondence between a `SurfaceExpr` and canonical core `CoreExpr`.
      Neither `.hole (some h)` nor `.byTactics _` has an introduction rule here. -/
  inductive SurfaceMatches : ValCtx → SurfaceExpr → CoreExpr → Prop where
    -- Tarski & bidirectional annotation wrappers
    | elWrap {ctx e v1} : SurfaceMatches ctx e v1 → SurfaceMatches ctx e (.el v1)
    | liftWrap {ctx e v1} : SurfaceMatches ctx e v1 → SurfaceMatches ctx e (.lift v1)
    | annWrap {ctx e v1 A} : SurfaceMatches ctx e v1 → SurfaceMatches ctx e (.ann v1 A)
    -- Author-written anonymous wildcard `_` (NEVER `.hole (some h)`)
    | wildcard {ctx v1} : SurfaceMatches ctx (.hole none) v1
    -- Factored leaves & unary/binary ops
    | leaf {ctx k v1} : leafMatches k v1 = true → SurfaceMatches ctx (.leaf k) v1
    | unOp {ctx op a v1 a'} : unOpUnwrap op v1 = some a' → SurfaceMatches ctx a a' →
        SurfaceMatches ctx (.unOp op a) v1
    | binOp {ctx op a b v1 a' b'} : binOpUnwrap op v1 = some (a', b') →
        SurfaceMatches ctx a a' → SurfaceMatches ctx b b' → SurfaceMatches ctx (.binOp op a b) v1
    -- An annotated term applied to the implicit arguments its type's leading implicit binders
    -- ask for, as the elaborator inserts them (issue #236)
    | annImplicits {ctx a T v1 a' T' args} :
        collectSApp v1 = (.ann a' T', args) →
        args ≠ [] → args.length = leadingImplicits (extractRetModes T) →
        SurfaceMatches ctx a a' → SurfaceMatches ctx T T' →
        SurfaceMatches ctx (.binOp .ann a T) v1
    -- Variables, explicit overrides, zeta-expanded lets, and implicit-slot global spines
    | varSame {ctx x lvls? coreLvls} :
        nameMatchable ctx x = true →
        varVisibleUnqual ctx x = true →
        lvlsMatch (memName x ctx.tctx)
          (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs x) lvls? coreLvls = true →
        SurfaceMatches ctx (.var x lvls?) (.var x coreLvls)
    | varQual {ctx m x lvls? coreLvls} :
        memName x ctx.tctx = false →
        nameMatchable ctx x = true →
        varResolvesToImport ctx m x = true →
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m x) lvls? coreLvls = true →
        SurfaceMatches ctx (.var x lvls?) (.qvar m x coreLvls)
    | qvarSame {ctx m x lvls? coreLvls} :
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m x) lvls? coreLvls = true →
        SurfaceMatches ctx (.qvar m x lvls?) (.qvar m x coreLvls)
    | noImpVarSame {ctx x lvls? coreLvls} :
        nameMatchable ctx x = true →
        varVisibleUnqual ctx x = true →
        lvlsMatch (memName x ctx.tctx)
          (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs x) lvls? coreLvls = true →
        SurfaceMatches ctx (.noImpVar x lvls?) (.var x coreLvls)
    | noImpVarQual {ctx m x lvls? coreLvls} :
        memName x ctx.tctx = false →
        nameMatchable ctx x = true →
        varResolvesToImport ctx m x = true →
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m x) lvls? coreLvls = true →
        SurfaceMatches ctx (.noImpVar x lvls?) (.qvar m x coreLvls)
    | noImpQVarSame {ctx m x lvls? coreLvls} :
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m x) lvls? coreLvls = true →
        SurfaceMatches ctx (.noImpQVar m x lvls?) (.qvar m x coreLvls)
    | letVarZeta {ctx x e rc? outerEnv v1} :
        lookupLet x ctx.letEnv = some (.zeta e rc?, outerEnv) →
        SurfaceMatches { ctx with letEnv := boundSinceLet x ctx.letEnv ++ outerEnv, recCtx := rc? } e v1 →
        SurfaceMatches ctx (.var x none) v1
    | globalApp {ctx g lvls? coreLvls surfaceExpr coreExpr surfaceArgs coreArgs} :
        collectSurfaceApp surfaceExpr = (.var g lvls?, surfaceArgs) →
        collectSApp coreExpr = (.var g coreLvls, coreArgs) →
        memName g ctx.tctx = false →
        nameMatchable ctx g = true →
        varVisibleUnqual ctx g = true →
        lvlsMatch false (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) lvls? coreLvls = true →
        SurfaceArgsMatch ctx (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) surfaceArgs coreArgs →
        SurfaceMatches ctx surfaceExpr coreExpr
    | globalAppQual {ctx m g lvls? coreLvls surfaceExpr coreExpr surfaceArgs coreArgs} :
        collectSurfaceApp surfaceExpr = (.var g lvls?, surfaceArgs) →
        collectSApp coreExpr = (.qvar m g coreLvls, coreArgs) →
        memName g ctx.tctx = false →
        nameMatchable ctx g = true →
        varResolvesToImport ctx m g = true →
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m g) lvls? coreLvls = true →
        SurfaceArgsMatch ctx (lookupQualMetaModes ctx.metaEnv m g) surfaceArgs coreArgs →
        SurfaceMatches ctx surfaceExpr coreExpr
    | qualGlobalApp {ctx m g lvls? coreLvls surfaceExpr coreExpr surfaceArgs coreArgs} :
        collectSurfaceApp surfaceExpr = (.qvar m g lvls?, surfaceArgs) →
        collectSApp coreExpr = (.qvar m g coreLvls, coreArgs) →
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m g) lvls? coreLvls = true →
        SurfaceArgsMatch ctx (lookupQualMetaModes ctx.metaEnv m g) surfaceArgs coreArgs →
        SurfaceMatches ctx surfaceExpr coreExpr
    /-- A method (ADR-19 rule 3, `docs/design/instance-args.md`): an unqualified `f` that no
        binder, `let` or global claims, and that exactly one visible structure `S` declares as a
        field (`resolveMethod`), is the projection `S_f` applied to `S`'s parameters, an instance
        slot for the receiver (`methodModes`) and the author's arguments. The core spine reaches
        the receiver, so no author argument stands in the receiver's place. -/
    | methodApp {ctx f lvls? sMod sName n coreLvls surfaceExpr coreExpr surfaceArgs coreArgs} :
        collectSurfaceApp surfaceExpr = (.var f lvls?, surfaceArgs) →
        collectSApp coreExpr = (.qvar sMod (structProjName sName f) coreLvls, coreArgs) →
        memName f ctx.tctx = false →
        nameMatchable ctx f = true →
        noGlobalUnqual ctx f = true →
        resolveMethod ctx.metaEnv ctx.curMod ctx.impMods f = some (sMod, sName) →
        projStepArity? ctx.metaEnv sMod (structProjName sName f) = some (n + 1) →
        n + 1 ≤ coreArgs.length →
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv sMod (structProjName sName f))
          lvls? coreLvls = true →
        SurfaceArgsMatch ctx
          (methodModes n (lookupQualMetaModes ctx.metaEnv sMod (structProjName sName f)))
          surfaceArgs coreArgs →
        SurfaceMatches ctx surfaceExpr coreExpr
    | noImpApp {ctx f u f' u'} : implicitGlobalHead ctx (.app f u) = false →
        SurfaceMatches ctx f f' → SurfaceMatches ctx u u' →
        SurfaceMatches ctx (.app f u) (.app f' u')
    | recSelfCall {ctx rc surfaceExpr surfaceArgs lvls?} :
        ctx.recCtx = some rc →
        recLvlsMatch rc.selfLvlParams lvls? = true →
        ((collectSurfaceApp surfaceExpr = (.var rc.selfFn lvls?, surfaceArgs) ∧
            memName rc.scrutName rc.expParams = true ∧
            matchRecArgs rc.scrutName rc.recVar rc.expParams surfaceArgs = true) ∨
         (collectSurfaceApp surfaceExpr = (.noImpVar rc.selfFn lvls?, surfaceArgs) ∧
            matchRecArgs rc.scrutName rc.recVar rc.allParams surfaceArgs = true)) →
        SurfaceMatches ctx surfaceExpr (.var rc.ihVar [])
    -- Binders, arrows, products, paths & codes
    | pi {ctx m x A B A' B'} : SurfaceMatches ctx A A' → SurfaceMatches (ctx.bindVar x) B B' →
        SurfaceMatches ctx (.pi m x A B) (.pi x A' B')
    | piCode {ctx m x A B a b} : SurfaceMatches ctx A a → SurfaceMatches (ctx.bindVar x) B b →
        SurfaceMatches ctx (.pi m x A B) (.cPi x a b)
    | sigma {ctx x A B A' B'} : SurfaceMatches ctx A A' → SurfaceMatches (ctx.bindVar x) B B' →
        SurfaceMatches ctx (.sigma x A B) (.sigma x A' B')
    | sigmaCode {ctx x A B a b} : SurfaceMatches ctx A a → SurfaceMatches (ctx.bindVar x) B b →
        SurfaceMatches ctx (.sigma x A B) (.cSigma x a b)
    | pathP {ctx i A a0 a1 A' a0' a1'} :
        SurfaceMatches (ctx.bindDim i) A A' → SurfaceMatches ctx a0 a0' → SurfaceMatches ctx a1 a1' →
        SurfaceMatches ctx (.pathP i A a0 a1) (.pathP i A' a0' a1')
    | pathPCode {ctx i A a0 a1 a a0' a1'} :
        SurfaceMatches (ctx.bindDim i) A a → SurfaceMatches ctx a0 a0' → SurfaceMatches ctx a1 a1' →
        SurfaceMatches ctx (.pathP i A a0 a1) (.cPathP i a a0' a1')
    | cPi {ctx x a b a' b'} : SurfaceMatches ctx a a' → SurfaceMatches (ctx.bindVar x) b b' →
        SurfaceMatches ctx (.cPi x a b) (.cPi x a' b')
    | cSigma {ctx x a b a' b'} : SurfaceMatches ctx a a' → SurfaceMatches (ctx.bindVar x) b b' →
        SurfaceMatches ctx (.cSigma x a b) (.cSigma x a' b')
    | cPathP {ctx i a a0 a1 a' a0' a1'} :
        SurfaceMatches (ctx.bindDim i) a a' → SurfaceMatches ctx a0 a0' → SurfaceMatches ctx a1 a1' →
        SurfaceMatches ctx (.cPathP i a a0 a1) (.cPathP i a' a0' a1')
    | id {ctx A a0 a1 A' a0' a1'} :
        SurfaceMatches ctx A A' → SurfaceMatches ctx a0 a0' → SurfaceMatches ctx a1 a1' →
        SurfaceMatches ctx (.id A a0 a1) (.id A' a0' a1')
    | idCode {ctx A a0 a1 a a0' a1'} :
        SurfaceMatches ctx A a → SurfaceMatches ctx a0 a0' → SurfaceMatches ctx a1 a1' →
        SurfaceMatches ctx (.id A a0 a1) (.cId a a0' a1')
    | cId {ctx a a0 a1 a' a0' a1'} :
        SurfaceMatches ctx a a' → SurfaceMatches ctx a0 a0' → SurfaceMatches ctx a1 a1' →
        SurfaceMatches ctx (.cId a a0 a1) (.cId a' a0' a1')
    | quot {ctx A x y R A' R'} :
        SurfaceMatches ctx A A' → SurfaceMatches ((ctx.bindVar x).bindVar y) R R' →
        SurfaceMatches ctx (.quot A x y R) (.quot A' x y R')
    | quotCode {ctx A x y R a r} :
        SurfaceMatches ctx A a → SurfaceMatches ((ctx.bindVar x).bindVar y) R r →
        SurfaceMatches ctx (.quot A x y R) (.cQuot a x y r)
    | cQuot {ctx a x y r a' r'} :
        SurfaceMatches ctx a a' → SurfaceMatches ((ctx.bindVar x).bindVar y) r r' →
        SurfaceMatches ctx (.cQuot a x y r) (.cQuot a' x y r')
    | quotEq {ctx a0 a1 rel r a0' a1' rel'} :
        SurfaceMatches ctx a0 a0' → SurfaceMatches ctx a1 a1' → SurfaceMatches ctx rel rel' →
        SurfaceMatches ctx (.quotEq a0 a1 rel r) (.quotEq a0' a1' rel' r)
    | quotTrunc {ctx x y p q r s x' y' p' q'} :
        SurfaceMatches ctx x x' → SurfaceMatches ctx y y' → SurfaceMatches ctx p p' → SurfaceMatches ctx q q' →
        SurfaceMatches ctx (.quotTrunc x y p q r s) (.quotTrunc x' y' p' q' r s)
    | pushout {ctx A B C f g A' B' C' f' g'} :
        SurfaceMatches ctx A A' → SurfaceMatches ctx B B' → SurfaceMatches ctx C C' →
        SurfaceMatches ctx f f' → SurfaceMatches ctx g g' →
        SurfaceMatches ctx (.pushout A B C f g) (.pushout A' B' C' f' g')
    | pushoutCode {ctx A B C f g a b c f' g'} :
        SurfaceMatches ctx A a → SurfaceMatches ctx B b → SurfaceMatches ctx C c →
        SurfaceMatches ctx f f' → SurfaceMatches ctx g g' →
        SurfaceMatches ctx (.pushout A B C f g) (.cPushout a b c f' g')
    | cPushout {ctx a b c f g a' b' c' f' g'} :
        SurfaceMatches ctx a a' → SurfaceMatches ctx b b' → SurfaceMatches ctx c c' →
        SurfaceMatches ctx f f' → SurfaceMatches ctx g g' →
        SurfaceMatches ctx (.cPushout a b c f g) (.cPushout a' b' c' f' g')
    | glueP {ctx f? g? c r f' g' c'} :
        SurfaceOptMatch ctx f? f' → SurfaceOptMatch ctx g? g' → SurfaceMatches ctx c c' →
        SurfaceMatches ctx (.glueP f? g? c r) (.glueP f' g' c' r)
    | arrow {ctx A B x A' B'} :
        varNotFreeIn x B' = true → SurfaceMatches ctx A A' → SurfaceMatches ctx B B' →
        SurfaceMatches ctx (.arrow A B) (.pi x A' B')
    | arrowCode {ctx A B x a b} :
        varNotFreeIn x b = true → SurfaceMatches ctx A a → SurfaceMatches ctx B b →
        SurfaceMatches ctx (.arrow A B) (.cPi x a b)
    | prod {ctx A B x A' B'} :
        varNotFreeIn x B' = true → SurfaceMatches ctx A A' → SurfaceMatches ctx B B' →
        SurfaceMatches ctx (.prod A B) (.sigma x A' B')
    | prodCode {ctx A B x a b} :
        varNotFreeIn x b = true → SurfaceMatches ctx A a → SurfaceMatches ctx B b →
        SurfaceMatches ctx (.prod A B) (.cSigma x a b)
    | path {ctx i A a0 a1 A' a0' a1'} :
        dimNotFreeIn i A' = true → SurfaceMatches ctx A A' → SurfaceMatches ctx a0 a0' → SurfaceMatches ctx a1 a1' →
        SurfaceMatches ctx (.path A a0 a1) (.pathP i A' a0' a1')
    | pathCode {ctx i A a0 a1 a a0' a1'} :
        dimNotFreeIn i a = true → SurfaceMatches ctx A a → SurfaceMatches ctx a0 a0' → SurfaceMatches ctx a1 a1' →
        SurfaceMatches ctx (.path A a0 a1) (.cPathP i a a0' a1')
    | eqPath {ctx i A' a0 a1 a0' a1'} :
        dimNotFreeIn i A' = true → SurfaceMatches ctx a0 a0' → SurfaceMatches ctx a1 a1' →
        SurfaceMatches ctx (.eqPath a0 a1) (.pathP i A' a0' a1')
    | eqPathCode {ctx i a a0 a1 a0' a1'} :
        dimNotFreeIn i a = true → SurfaceMatches ctx a0 a0' → SurfaceMatches ctx a1 a1' →
        SurfaceMatches ctx (.eqPath a0 a1) (.cPathP i a a0' a1')
    | lam {ctx x A? body A' body'} :
        SurfaceOptMatch ctx A? A' → SurfaceMatches (ctx.bindVar x) body body' →
        SurfaceMatches ctx (.lam x A? body) (.lam x A' body')
    | lamWild {ctx x' A? body A' body'} :
        surfaceVarFree x' body = false →
        letEnvVarFree x' ctx.letEnv = false →
        SurfaceOptMatch ctx A? A' → SurfaceMatches (ctx.bindVar x') body body' →
        SurfaceMatches ctx (.lam ['_'] A? body) (.lam x' A' body')
    | plam {ctx i t t'} : SurfaceMatches (ctx.bindDim i) t t' → SurfaceMatches ctx (.plam i t) (.plam i t')
    -- Cubical operations & Glue
    | split {ctx φ φ' t ψ ψ' u t' u'} :
        scofAlphaEq [] φ φ' = true → scofAlphaEq [] ψ ψ' = true →
        SurfaceMatches ctx t t' → SurfaceMatches ctx u u' →
        SurfaceMatches ctx (.split φ t ψ u) (.split φ' t' ψ' u')
    | glue {ctx φ φ' T e B T' e' B'} :
        scofAlphaEq [] φ φ' = true →
        SurfaceMatches ctx T T' → SurfaceMatches ctx e e' → SurfaceMatches ctx B B' →
        SurfaceMatches ctx (.glue φ T e B) (.glue φ' T' e' B')
    | cGlue {ctx φ φ' t e b t' e' b'} :
        scofAlphaEq [] φ φ' = true →
        SurfaceMatches ctx t t' → SurfaceMatches ctx e e' → SurfaceMatches ctx b b' →
        SurfaceMatches ctx (.cGlue φ t e b) (.cGlue φ' t' e' b')
    | glueTm {ctx φ φ' T e t B a T' e' t' B' a'} :
        scofAlphaEq [] φ φ' = true →
        SurfaceMatches ctx T T' → SurfaceMatches ctx e e' → SurfaceMatches ctx t t' →
        SurfaceMatches ctx B B' → SurfaceMatches ctx a a' →
        SurfaceMatches ctx (.glueTm φ T e t B a) (.glueTm φ' T' e' t' B' a')
    | unglue {ctx φ φ' e B g e' B' g'} :
        scofAlphaEq [] φ φ' = true →
        SurfaceMatches ctx e e' → SurfaceMatches ctx B B' → SurfaceMatches ctx g g' →
        SurfaceMatches ctx (.unglue φ e B g) (.unglue φ' e' B' g')
    | com {ctx i A r r' φ φ' j t b A' t' b'} :
        scofAlphaEq [] φ φ' = true →
        SurfaceMatches (ctx.bindDim i) A A' → SurfaceMatches (ctx.bindDim j) t t' → SurfaceMatches ctx b b' →
        SurfaceMatches ctx (.com i A r r' φ j t b) (.com i A' r r' φ' j t' b')
    | fhcom {ctx A r r' φ φ' j t b A' t' b'} :
        scofAlphaEq [] φ φ' = true →
        SurfaceMatches ctx A A' → SurfaceMatches (ctx.bindDim j) t t' → SurfaceMatches ctx b b' →
        SurfaceMatches ctx (.fhcom A r r' φ j t b) (.fhcom A' r r' φ' j t' b')
    | coe {ctx i A r r' b A' b'} :
        SurfaceMatches (ctx.bindDim i) A A' → SurfaceMatches ctx b b' →
        SurfaceMatches ctx (.coe i A r r' b) (.coe i A' r r' b')
    | coeSusp {ctx i A r r' b A' b'} :
        SurfaceMatches (ctx.bindDim i) A A' → SurfaceMatches ctx b b' →
        SurfaceMatches ctx (.coeSusp i A r r' b) (.coeSusp i A' r r' b')
    | coeTrunc {ctx i A r r' b A' b'} :
        SurfaceMatches (ctx.bindDim i) A A' → SurfaceMatches ctx b b' →
        SurfaceMatches ctx (.coeTrunc i A r r' b) (.coeTrunc i A' r r' b')
    | coeId {ctx i A a0 a1 r r' b A' a0' a1' b'} :
        SurfaceMatches (ctx.bindDim i) A A' → SurfaceMatches (ctx.bindDim i) a0 a0' →
        SurfaceMatches (ctx.bindDim i) a1 a1' → SurfaceMatches ctx b b' →
        SurfaceMatches ctx (.coeId i A a0 a1 r r' b) (.coeId i A' a0' a1' r r' b')
    | coeQuot {ctx i A x y R r r' b A' R' b'} :
        SurfaceMatches (ctx.bindDim i) A A' →
        SurfaceMatches (((ctx.bindDim i).bindVar x).bindVar y) R R' →
        SurfaceMatches ctx b b' →
        SurfaceMatches ctx (.coeQuot i A x y R r r' b) (.coeQuot i A' x y R' r r' b')
    | coePushout {ctx i A B C f g r r' b A' B' C' f' g' b'} :
        SurfaceMatches (ctx.bindDim i) A A' → SurfaceMatches (ctx.bindDim i) B B' →
        SurfaceMatches (ctx.bindDim i) C C' → SurfaceMatches (ctx.bindDim i) f f' →
        SurfaceMatches (ctx.bindDim i) g g' → SurfaceMatches ctx b b' →
        SurfaceMatches ctx (.coePushout i A B C f g r r' b) (.coePushout i A' B' C' f' g' r r' b')
    | hcom {ctx A r r' φ φ' j t b A' t' b'} :
        scofAlphaEq [] φ φ' = true →
        SurfaceMatches ctx A A' → SurfaceMatches (ctx.bindDim j) t t' → SurfaceMatches ctx b b' →
        SurfaceMatches ctx (.hcom A r r' φ j t b) (.hcom A' r r' φ' j t' b')
    -- Core eliminators
    | emptyRec {ctx m? t x C' t'} : SurfaceMotiveMatch ctx m? x C' → SurfaceMatches ctx t t' →
        SurfaceMatches ctx (.emptyRec m? t) (.emptyRec x C' t')
    | boolRec {ctx m? t u0 u1 x C' t' u0' u1'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches ctx t t' → SurfaceMatches ctx u0 u0' → SurfaceMatches ctx u1 u1' →
        SurfaceMatches ctx (.boolRec m? t u0 u1) (.boolRec x C' t' u0' u1')
    | natRec {ctx m? z k r s t x C' z' s' t'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches ctx z z' → SurfaceMatches ((ctx.bindVar k).bindVar r) s s' → SurfaceMatches ctx t t' →
        SurfaceMatches ctx (.natRec m? z k r s t) (.natRec x C' z' k r s' t')
    | sumRec {ctx m? a u b v t x C' u' v' t'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches (ctx.bindVar a) u u' → SurfaceMatches (ctx.bindVar b) v v' → SurfaceMatches ctx t t' →
        SurfaceMatches ctx (.sumRec m? a u b v t) (.sumRec x C' a u' b v' t')
    | listRec {ctx m? z h t r c xs x C' z' c' xs'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches ctx z z' → SurfaceMatches (((ctx.bindVar h).bindVar t).bindVar r) c c' →
        SurfaceMatches ctx xs xs' → SurfaceMatches ctx (.listRec m? z h t r c xs) (.listRec x C' z' h t r c' xs')
    | s1Rec {ctx m? b i l sc x C' b' l' sc'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches ctx b b' → SurfaceMatches (ctx.bindDim i) l l' → SurfaceMatches ctx sc sc' →
        SurfaceMatches ctx (.s1Rec m? b i l sc) (.s1Rec x C' b' i l' sc')
    | suspRec {ctx m? nT sT a i m sc x C' nT' sT' m' sc'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches ctx nT nT' → SurfaceMatches ctx sT sT' → SurfaceMatches ((ctx.bindVar a).bindDim i) m m' →
        SurfaceMatches ctx sc sc' →
        SurfaceMatches ctx (.suspRec m? nT sT a i m sc) (.suspRec x C' nT' sT' a i m' sc')
    | truncRec {ctx m? a f sq sc x C' f' sq' sc'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches (ctx.bindVar a) f f' → SurfaceMatches ctx sq sq' → SurfaceMatches ctx sc sc' →
        SurfaceMatches ctx (.truncRec m? a f sq sc) (.truncRec x C' a f' sq' sc')
    | idRec {ctx y p C A a0 d e C' A' a0' d' e'} :
        SurfaceMatches ((ctx.bindVar y).bindVar p) C C' →
        SurfaceMatches ctx A A' → SurfaceMatches ctx a0 a0' → SurfaceMatches ctx d d' → SurfaceMatches ctx e e' →
        SurfaceMatches ctx (.idRec y p C A a0 d e) (.idRec y p C' A' a0' d' e')
    | quotRec {ctx m? a f eq tr sc x C' f' eq' tr' sc'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches (ctx.bindVar a) f f' → SurfaceMatches ctx eq eq' → SurfaceMatches ctx tr tr' →
        SurfaceMatches ctx sc sc' →
        SurfaceMatches ctx (.quotRec m? a f eq tr sc) (.quotRec x C' a f' eq' tr' sc')
    | pushoutRec {ctx m? a fl b fr c i fg sc x M' fl' fr' fg' sc'} :
        SurfaceMotiveMatch ctx m? x M' →
        SurfaceMatches (ctx.bindVar a) fl fl' → SurfaceMatches (ctx.bindVar b) fr fr' →
        SurfaceMatches ((ctx.bindVar c).bindDim i) fg fg' → SurfaceMatches ctx sc sc' →
        SurfaceMatches ctx (.pushoutRec m? a fl b fr c i fg sc) (.pushoutRec x M' a fl' b fr' c i fg' sc')
    -- Named structure `.field` projection (`M10.3`)
    | proj {ctx e field sMod sName chain recv v1} :
        resolveStructField ctx.metaEnv ctx.curMod ctx.impMods sMod sName field = .ok chain →
        ProjChainMatches ctx.metaEnv ctx.curMod ctx.impMods chain recv v1 →
        SurfaceMatches ctx e recv →
        SurfaceMatches ctx (.proj e field) v1
    -- Dual `let` & surface `match`
    | letBeta {ctx x ty? e body A' body' e'} :
        SurfaceOptMatch ctx ty? A' → SurfaceMatches ctx e e' → SurfaceMatches (ctx.bindVar x) body body' →
        SurfaceMatches ctx (.letIn x ty? e body) (.app (.lam x A' body') e')
    | letBetaAnn {ctx x ty? e body A' body' B' e'} :
        SurfaceOptMatch ctx ty? A' → SurfaceMatches ctx e e' → SurfaceMatches (ctx.bindVar x) body body' →
        SurfaceMatches ctx (.letIn x ty? e body) (.app (.ann (.lam x A' body') B') e')
    | letZeta {ctx x ty? e body v1} :
        surfaceVarFree x body = true →
        SurfaceMatches (ctx.bindLet x (match ty? with | some T => .binOp .ann e T | none => e)) body v1 →
        SurfaceMatches ctx (.letIn x ty? e body) v1
    | matchEmpty {ctx sc m? x C' sc'} : SurfaceMotiveMatch ctx m? x C' → SurfaceMatches ctx sc sc' →
        SurfaceMatches ctx (.matchExpr sc m? []) (.emptyRec x C' sc')
    | matchBool {ctx sc m? u0 u1 x C' sc' u0' u1'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches ctx sc sc' → SurfaceMatches ctx u0 u0' → SurfaceMatches ctx u1 u1' →
        SurfaceMatches ctx (.matchExpr sc m? [(.pTrue, u0), (.pFalse, u1)]) (.boolRec x C' sc' u0' u1')
    | matchNat {ctx sc m? z k s x C' z' r s' sc'} :
        surfaceVarFree r s = false →
        SurfaceMotiveMatch ctx m? x C' → SurfaceMatches ctx z z' →
        SurfaceMatches ((ctx.bindVar k).bindRecHyp r) s s' →
        SurfaceMatches ctx sc sc' →
        SurfaceMatches ctx (.matchExpr sc m? [(.pZero, z), (.pSucc k, s)]) (.natRec x C' z' k r s' sc')
    | matchSum {ctx sc m? a u b v x C' u' v' sc'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches (ctx.bindVar a) u u' → SurfaceMatches (ctx.bindVar b) v v' → SurfaceMatches ctx sc sc' →
        SurfaceMatches ctx (.matchExpr sc m? [(.pInl a, u), (.pInr b, v)]) (.sumRec x C' a u' b v' sc')
    | matchList {ctx sc m? z h t c x C' z' r c' sc'} :
        surfaceVarFree r c = false →
        SurfaceMotiveMatch ctx m? x C' → SurfaceMatches ctx z z' →
        SurfaceMatches (((ctx.bindVar h).bindVar t).bindRecHyp r) c c' →
        SurfaceMatches ctx sc sc' →
        SurfaceMatches ctx (.matchExpr sc m? [(.pNil, z), (.pCons h t, c)]) (.listRec x C' z' h t r c' sc')
    | matchS1 {ctx sc m? b i l x C' b' l' sc'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches ctx b b' → SurfaceMatches (ctx.bindDim i) l l' → SurfaceMatches ctx sc sc' →
        SurfaceMatches ctx (.matchExpr sc m? [(.pBase, b), (.pLoop i, l)]) (.s1Rec x C' b' i l' sc')
    | matchSusp {ctx sc m? nT sT a i m x C' nT' sT' m' sc'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches ctx nT nT' → SurfaceMatches ctx sT sT' → SurfaceMatches ((ctx.bindVar a).bindDim i) m m' →
        SurfaceMatches ctx sc sc' →
        SurfaceMatches ctx (.matchExpr sc m? [(.pNorth, nT), (.pSouth, sT), (.pMerid a i, m)])
          (.suspRec x C' nT' sT' a i m' sc')
    | matchTrunc {ctx sc m? a f sq x C' f' sq' sc'} : SurfaceMotiveMatch ctx m? x C' →
        SurfaceMatches (ctx.bindVar a) f f' → SurfaceMatches ctx sq sq' → SurfaceMatches ctx sc sc' →
        SurfaceMatches ctx (.matchExpr sc m? [(.pInTrunc a, f), (.pSquash, sq)])
          (.truncRec x C' a f' sq' sc')
end

inductive SurfaceParamsTyMatch : ValCtx → List SurfaceParam → SurfaceExpr → CoreExpr → Prop where
  | nil {ctx retTy coreTy} : SurfaceMatches ctx retTy coreTy → SurfaceParamsTyMatch ctx [] retTy coreTy
  | cons {ctx p ps retTy A' B'} :
      SurfaceMatches ctx p.ty A' → SurfaceParamsTyMatch (ctx.bindParam p.name) ps retTy B' →
      SurfaceParamsTyMatch ctx (p :: ps) retTy (.pi p.name A' B')

/-- The effective RHS expression of a `let x (: T)? := eVal in ...` binding. -/

inductive SurfaceSuffixPiMatch : ValCtx → List SurfaceParam → SurfaceExpr → CoreExpr → Prop where
  | nil {ctx body coreBody} :
      SurfaceMatches ctx body coreBody →
      SurfaceSuffixPiMatch ctx [] body coreBody
  | cons {ctx p ps body A' body'} :
      SurfaceSuffixPiMatch (ctx.bindVar p.name) ps body body' →
      SurfaceSuffixPiMatch ctx (p :: ps) body (.pi p.name A' body')

/-- Motive match when trailing parameters `ps` are generalized into the recursor motive (`D15`). -/
inductive SurfaceSuffixMotiveMatch : ValCtx → List SurfaceParam → Option (Name × SurfaceExpr) → Name → CoreExpr → Prop where
  | none {ctx ps x C'} : SurfaceSuffixMotiveMatch ctx ps none x C'
  | some {ctx ps x C C'} :
      memName x (ps.map (·.name)) = false →
      SurfaceSuffixPiMatch (ctx.bindVar x) ps C C' →
      SurfaceSuffixMotiveMatch ctx ps (some (x, C)) x C'

/-- Branch lambda match for trailing parameters generalized into `natRec`/`listRec` (`D15`, issue #5):
    each trailing parameter `p ∈ ps` is bound inside both branches with its exact author name. -/
inductive SurfaceSuffixLamMatch : ValCtx → List SurfaceParam → SurfaceExpr → CoreExpr → Prop where
  | nil {ctx body coreBody} :
      SurfaceMatches ctx body coreBody →
      SurfaceSuffixLamMatch ctx [] body coreBody
  | cons {ctx p ps body A' body'} :
      SurfaceSuffixLamMatch (ctx.bindVar p.name) ps body body' →
      SurfaceSuffixLamMatch ctx (p :: ps) body (.lam p.name A' body')

/-- Prefix parameter names obtained by removing generalized trailing parameters `suf`. -/

inductive SurfaceParamsBodyMatch : ValCtx → Option SelfDeclInfo → List SurfaceParam → SurfaceExpr → CoreExpr → Prop where
  | nil {ctx sd? body coreBody} :
      SurfaceMatches ctx body coreBody →
      SurfaceParamsBodyMatch ctx sd? [] body coreBody
  | nilElWrap {ctx sd? ps body coreBody} :
      SurfaceParamsBodyMatch ctx sd? ps body coreBody →
      SurfaceParamsBodyMatch ctx sd? ps body (.el coreBody)
  | nilLiftWrap {ctx sd? ps body coreBody} :
      SurfaceParamsBodyMatch ctx sd? ps body coreBody →
      SurfaceParamsBodyMatch ctx sd? ps body (.lift coreBody)
  | nilAnnWrap {ctx sd? ps body coreBody A} :
      SurfaceParamsBodyMatch ctx sd? ps body coreBody →
      SurfaceParamsBodyMatch ctx sd? ps body (.ann coreBody A)
  | nilLetZeta {ctx sd x ty? eVal body coreBody} :
      nameEq x sd.selfFn = false →
      memName x sd.allParams = false →
      surfaceVarFree x body = true →
      SurfaceParamsBodyMatch
        (ctx.bindLet x (letRhsExpr ty? eVal))
        (some { sd with outerLetRhs := letRhsExpr ty? eVal :: sd.outerLetRhs })
        [] body coreBody →
      SurfaceParamsBodyMatch ctx (some sd) [] (.letIn x ty? eVal body) coreBody
  | nilLetBeta {ctx sd x ty? eVal body A' body' eVal'} :
      nameEq x sd.selfFn = false →
      memName x sd.allParams = false →
      SurfaceOptMatch ctx ty? A' →
      SurfaceMatches ctx eVal eVal' →
      SurfaceParamsBodyMatch (ctx.bindVar x)
        (some { sd with outerLetRhs := letRhsExpr ty? eVal :: sd.outerLetRhs })
        [] body body' →
      SurfaceParamsBodyMatch ctx (some sd) [] (.letIn x ty? eVal body) (.app (.lam x A' body') eVal')
  | nilLetBetaAnn {ctx sd x ty? eVal body A' B' body' eVal'} :
      nameEq x sd.selfFn = false →
      memName x sd.allParams = false →
      SurfaceOptMatch ctx ty? A' →
      SurfaceMatches ctx eVal eVal' →
      SurfaceParamsBodyMatch (ctx.bindVar x)
        (some { sd with outerLetRhs := letRhsExpr ty? eVal :: sd.outerLetRhs })
        [] body body' →
      SurfaceParamsBodyMatch ctx (some sd) [] (.letIn x ty? eVal body) (.app (.ann (.lam x A' body') B') eVal')
  | nilNatRec {ctx sd scrutName m? z k s x C' z' r s' sc'} :
      memName scrutName sd.allParams = true →
      nameEq scrutName sd.selfFn = false →
      recBindersSafe sd scrutName [k] r = true →
      surfaceVarFree r s = false →
      surfaceMotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [k] s = true →
      sd.outerLetRhs.all (fun e => !surfaceVarFree scrutName e) = true →
      SurfaceMotiveMatch ctx m? x C' →
      SurfaceMatches (ctx.bindScrut scrutName [] (.leaf .zero)) z z' →
      SurfaceMatches ((((ctx.bindVar k).bindRecHyp r).bindScrut scrutName [k] (natStepScrut k)).withRec
        (some ⟨sd.selfFn, sd.selfLvlParams, sd.expParams, sd.allParams, scrutName, k, r⟩)) s s' →
      SurfaceMatches ctx (.var scrutName none) sc' →
      SurfaceParamsBodyMatch ctx (some sd) []
        (.matchExpr (.var scrutName none) m? [(.pZero, z), (.pSucc k, s)])
        (.natRec x C' z' k r s' sc')
  | nilListRec {ctx sd scrutName m? z h t c x C' z' r c' sc'} :
      memName scrutName sd.allParams = true →
      nameEq scrutName sd.selfFn = false →
      recBindersSafe sd scrutName [h, t] r = true →
      surfaceVarFree r c = false →
      surfaceMotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [h, t] c = true →
      sd.outerLetRhs.all (fun e => !surfaceVarFree scrutName e) = true →
      SurfaceMotiveMatch ctx m? x C' →
      SurfaceMatches (ctx.bindScrut scrutName [] (.leaf .nil)) z z' →
      SurfaceMatches (((((ctx.bindVar h).bindVar t).bindRecHyp r).bindScrut scrutName [h, t]
          (listStepScrut h t)).withRec
        (some ⟨sd.selfFn, sd.selfLvlParams, sd.expParams, sd.allParams, scrutName, t, r⟩)) c c' →
      SurfaceMatches ctx (.var scrutName none) sc' →
      SurfaceParamsBodyMatch ctx (some sd) []
        (.matchExpr (.var scrutName none) m? [(.pNil, z), (.pCons h t, c)])
        (.listRec x C' z' h t r c' sc')
  | sufNatRec {ctx sd q qs scrutName m? z k s x C' z' r s' sc'} :
      (q :: qs).all (fun p => p.mode == .explicit) = true →
      memName scrutName (sufPreNames sd.allParams (q :: qs)) = true →
      nameEq scrutName sd.selfFn = false →
      recBindersSafe sd scrutName [k] r = true →
      surfaceVarFree r s = false →
      surfaceMotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [k] s = true →
      sd.outerLetRhs.all (fun e => !surfaceVarFree scrutName e) = true →
      SurfaceSuffixMotiveMatch ctx (q :: qs) m? x C' →
      SurfaceSuffixLamMatch (ctx.bindScrut scrutName [] (.leaf .zero)) (q :: qs) z z' →
      SurfaceSuffixLamMatch ((((ctx.bindVar k).bindRecHyp r).bindScrut scrutName [k] (natStepScrut k)).withRec
        (some ⟨sd.selfFn, sd.selfLvlParams, sufPreNames sd.expParams (q :: qs),
               sufPreNames sd.allParams (q :: qs), scrutName, k, r⟩)) (q :: qs) s s' →
      SurfaceMatches ctx (.var scrutName none) sc' →
      SurfaceParamsBodyMatch ctx (some sd) (q :: qs)
        (.matchExpr (.var scrutName none) m? [(.pZero, z), (.pSucc k, s)])
        (.natRec x C' z' k r s' sc')
  | sufListRec {ctx sd q qs scrutName m? z h t c x C' z' r c' sc'} :
      (q :: qs).all (fun p => p.mode == .explicit) = true →
      memName scrutName (sufPreNames sd.allParams (q :: qs)) = true →
      nameEq scrutName sd.selfFn = false →
      recBindersSafe sd scrutName [h, t] r = true →
      surfaceVarFree r c = false →
      surfaceMotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [h, t] c = true →
      sd.outerLetRhs.all (fun e => !surfaceVarFree scrutName e) = true →
      SurfaceSuffixMotiveMatch ctx (q :: qs) m? x C' →
      SurfaceSuffixLamMatch (ctx.bindScrut scrutName [] (.leaf .nil)) (q :: qs) z z' →
      SurfaceSuffixLamMatch (((((ctx.bindVar h).bindVar t).bindRecHyp r).bindScrut scrutName [h, t]
          (listStepScrut h t)).withRec
        (some ⟨sd.selfFn, sd.selfLvlParams, sufPreNames sd.expParams (q :: qs),
               sufPreNames sd.allParams (q :: qs), scrutName, t, r⟩)) (q :: qs) c c' →
      SurfaceMatches ctx (.var scrutName none) sc' →
      SurfaceParamsBodyMatch ctx (some sd) (q :: qs)
        (.matchExpr (.var scrutName none) m? [(.pNil, z), (.pCons h t, c)])
        (.listRec x C' z' h t r c' sc')
  | cons {ctx sd? p ps body A' body'} :
      SurfaceMatches ctx p.ty A' → SurfaceParamsBodyMatch (ctx.bindParam p.name) sd? ps body body' →
      SurfaceParamsBodyMatch ctx sd? (p :: ps) body (.lam p.name A' body')

def SurfaceDeclMatches (env : SurfaceMetaEnv) (curMod : ModName) (impSpecs : List SurfaceImportSpec)
    (d2 : SurfaceDecl) (d1 : CoreDecl) : Prop :=
  let impMods := impSpecs.map (·.mod)
  let expParams := (d2.params.filter fun p => p.mode == .explicit).map (·.name)
  let allParams := d2.params.map (·.name)
  let tyCtx : ValCtx := ⟨env, curMod, impMods, impSpecs, [], [], none, d2.name⟩
  let selfDecl? : Option SelfDeclInfo :=
    if distinctNames allParams && !memName d2.name allParams then
      some ⟨d2.name, d2.levelParams, expParams, allParams, []⟩
    else none
  d2.kind = d1.kind ∧ d2.name = d1.name ∧ d2.levelParams = d1.levelParams ∧
  d2.hasNamedHole = false ∧
  SurfaceParamsTyMatch tyCtx d2.params d2.retTy d1.ty ∧
  match d2.kind with
  | .axiomDecl => d2.body = none ∧ d1.body = none
  | .defDecl =>
      ∃ b2 b1, d2.body = some b2 ∧ d1.body = some b1 ∧
        b2.isByTactics = false ∧ SurfaceParamsBodyMatch tyCtx selfDecl? d2.params b2 b1
  | .opaqueDecl | .theoremDecl =>
      ∃ _b2 _b1, d2.body = some _b2 ∧ d1.body = some _b1

inductive SurfaceDeclsMatch (curMod : ModName) (impSpecs : List SurfaceImportSpec) :
    SurfaceMetaEnv → List SurfaceDecl → List CoreDecl → SurfaceMetaEnv → Prop where
  | nil {env} : SurfaceDeclsMatch curMod impSpecs env [] [] env
  | cons {env env' d2 d1 ds2 ds1} :
      SurfaceDeclMatches env curMod impSpecs d2 d1 →
      SurfaceDeclsMatch curMod impSpecs
        ({ mod := curMod, name := d2.name, modes := declModes d2,
           levelArity := d2.levelParams.length,
           structMeta? := d2.structMeta?.map (resolveStructMetaParentsSpecs env curMod impSpecs), isInstance := d2.isInstance } :: env)
        ds2 ds1 env' →
      SurfaceDeclsMatch curMod impSpecs env (d2 :: ds2) (d1 :: ds1) env'

def SurfaceModMatches (env : SurfaceMetaEnv) (m2 : SurfaceModule) (m1 : CoreModule) (env' : SurfaceMetaEnv) : Prop :=
  m2.name = m1.name ∧ m2.imports = m1.imports ∧
  SurfaceDeclsMatch m2.name m2.effectiveImportSpecs env m2.decls m1.decls env'

inductive SurfaceModsMatch : SurfaceMetaEnv → List SurfaceModule → List CoreModule → SurfaceMetaEnv → Prop where
  | nil {env} : SurfaceModsMatch env [] [] env
  | cons {env env1 env2 m2 m1 ms2 ms1} :
      SurfaceModMatches env m2 m1 env1 →
      SurfaceModsMatch env1 ms2 ms1 env2 →
      SurfaceModsMatch env (m2 :: ms2) (m1 :: ms1) env2

/-! ## 4. Total Factored Executable Validator & Soundness Proofs (`[propext]`) -/


theorem checkMotive_sound {chk : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (hchk : ∀ ctx e v1, chk ctx e v1 = true → SurfaceMatches ctx e v1)
    {ctx m? x C'} (h : checkMotive chk ctx m? x C' = true) : SurfaceMotiveMatch ctx m? x C' := by
  cases m? with
  | none => exact .none
  | some p =>
      rcases p with ⟨mx, C⟩
      simp only [checkMotive, Bool.and_eq_true] at h
      have hx := nameEq_true_iff.mp h.1; subst hx
      exact .some (hchk _ _ _ h.2)


theorem checkOpt_sound {chk : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (hchk : ∀ ctx e v1, chk ctx e v1 = true → SurfaceMatches ctx e v1)
    {ctx a? A'} (h : checkOpt chk ctx a? A' = true) : SurfaceOptMatch ctx a? A' := by
  cases a? with
  | none => exact .none
  | some A => exact .some (hchk _ _ _ h)


theorem splitInstArg_eq_some {v2s : List SurfaceExpr} {a2 : SurfaceExpr} {rest : List SurfaceExpr}
    (h : splitInstArg v2s = some (a2, rest)) : v2s = .unOp .instArg a2 :: rest := by
  match v2s, h with
  | .unOp .instArg a :: r, h =>
      have h' : some (a, r) = some (a2, rest) := h
      cases h'
      rfl

theorem checkSurfaceArgs_sound {chk : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (hchk : ∀ ctx e v1, chk ctx e v1 = true → SurfaceMatches ctx e v1) {ctx : ValCtx} :
    ∀ {ms v2s v1s}, checkSurfaceArgs chk ctx ms v2s v1s = true → SurfaceArgsMatch ctx ms v2s v1s
  | [], [], [], _ => .nil
  | .implicit :: ms, v2s, _ :: v1s, h => .skipImp (checkSurfaceArgs_sound hchk h)
  | .explicit :: ms, a2 :: v2s, a1 :: v1s, h => by
      simp only [checkSurfaceArgs_consExp, Bool.and_eq_true] at h
      exact .consExp (hchk _ _ _ h.1) (checkSurfaceArgs_sound hchk h.2)
  | [], a2 :: v2s, a1 :: v1s, h => by
      simp only [checkSurfaceArgs_consExtra, Bool.and_eq_true] at h
      exact .consExtra (hchk _ _ _ h.1) (checkSurfaceArgs_sound hchk h.2)
  | .inst :: ms, v2s, a1 :: v1s, h => by
      have h1 : checkSurfaceArgs chk ctx (.inst :: ms) v2s (a1 :: v1s) =
          (match splitInstArg v2s with
           | some (a2, v2s') =>
               match chk ctx a2 a1 with
               | true => checkSurfaceArgs chk ctx ms v2s' v1s
               | false => false
           | none =>
               match checkSurfaceInstFill ctx instFillFuel a1 with
               | true => checkSurfaceArgs chk ctx ms v2s v1s
               | false => false) := by cases v2s <;> rfl
      rw [h1] at h
      cases hSplit : splitInstArg v2s with
      | some p =>
          obtain ⟨a2, v2s'⟩ := p
          rw [hSplit] at h
          dsimp only at h
          have hv2s : v2s = .unOp .instArg a2 :: v2s' := splitInstArg_eq_some hSplit
          subst hv2s
          cases hA : chk ctx a2 a1 with
          | true =>
              rw [hA] at h
              exact .consInst (hchk _ _ _ hA) (checkSurfaceArgs_sound hchk h)
          | false => rw [hA] at h; cases h
      | none =>
          rw [hSplit] at h
          dsimp only at h
          cases hF : checkSurfaceInstFill ctx instFillFuel a1 with
          | true =>
              rw [hF] at h
              exact .fillInst (checkSurfaceInstFill_sound hF) (checkSurfaceArgs_sound hchk h)
          | false => rw [hF] at h; cases h
  | _ :: _, [], [], _ => .dropTrailingModes
  | .implicit :: _, _ :: _, [], h | .explicit :: _, [], _ :: _, h
  | .explicit :: _, _ :: _, [], h | [], [], _ :: _, h | [], _ :: _, [], h
  | .inst :: _, _ :: _, [], h => by cases h


private theorem checkSurfaceProjLoop_sound {go : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → SurfaceMatches ctx e v1)
    {ctx : ValCtx} {e : SurfaceExpr} {field : Name} {v1 : CoreExpr} :
    ∀ {fuel : Nat} {accChain : List (ModName × Name)} {cur : CoreExpr},
      ((accChain = [] ∧ cur = v1) ∨ ProjChainMatches ctx.metaEnv ctx.curMod ctx.impMods accChain cur v1) →
      checkSurfaceProjLoop go ctx e field fuel accChain cur = true →
      SurfaceMatches ctx (.proj e field) v1
  | 0, _, _, _, h => by simp [checkSurfaceProjLoop] at h
  | fuel + 1, accChain, cur, hInv, h => by
      unfold checkSurfaceProjLoop at h
      cases hPeel : peelProjStep ctx.metaEnv ctx.curMod ctx.impMods cur with
      | none => rw [hPeel] at h; cases h
      | some triple =>
          rcases triple with ⟨pMod, pName, recv⟩
          rw [hPeel] at h; dsimp only at h
          have hStep : ProjStepMatches ctx.metaEnv ctx.curMod ctx.impMods pMod pName recv cur :=
            peelProjStep_sound hPeel
          have hChain : ProjChainMatches ctx.metaEnv ctx.curMod ctx.impMods ((pMod, pName) :: accChain) recv v1 := by
            cases hInv with
            | inl h0 => rcases h0 with ⟨rfl, rfl⟩; exact .single hStep
            | inr hC => exact .cons hStep hC
          simp only [Bool.or_eq_true] at h
          cases h with
          | inl hHere =>
              cases hSt : findStructOfProj ctx.metaEnv pMod pName with
              | none => rw [hSt] at hHere; cases hHere
              | some pair =>
                  rcases pair with ⟨sMod, sName⟩
                  rw [hSt] at hHere; dsimp only at hHere
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hHere
                  exact .proj hHere.1 hChain (ih _ _ _ hHere.2)
          | inr hNext =>
              exact checkSurfaceProjLoop_sound ih (Or.inr hChain) hNext


theorem checkSurfaceDirect_sound {go : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → SurfaceMatches ctx e v1)
    {ctx : ValCtx} {e : SurfaceExpr} {v1 : CoreExpr}
    (h : checkSurfaceDirect go ctx e v1 = true) : SurfaceMatches ctx e v1 := by
  cases e <;> simp only [checkSurfaceDirect] at h
  · exact .leaf h
  · rename_i op a
    cases hu : unOpUnwrap op v1 with
    | none => rw [hu] at h; cases h
    | some a' => rw [hu] at h; exact .unOp hu (ih _ _ _ h)
  · rename_i op a b
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · cases hb : binOpUnwrap op v1 with
      | none => rw [hb] at h; cases h
      | some p =>
          rcases p with ⟨a', b'⟩
          rw [hb] at h; simp only [Bool.and_eq_true] at h
          exact .binOp hb (ih _ _ _ h.1) (ih _ _ _ h.2)
    · cases op <;> simp only [checkSurfaceBinOpImplicits, Bool.false_eq_true] at h
      unfold checkSurfaceAnnImplicits at h
      cases hc : collectSApp v1 with
      | mk hd args =>
          rw [hc] at h
          cases hd <;> cases args <;> simp only [Bool.false_eq_true] at h
          simp only [Bool.and_eq_true] at h
          exact .annImplicits hc (List.cons_ne_nil _ _) (Nat.eq_of_beq_eq_true h.1.1)
            (ih _ _ _ h.1.2) (ih _ _ _ h.2)
  · split at h
    · simp only [Bool.and_eq_true, lvlsMatchLazy_eq] at h
      have hx := nameEq_true_iff.mp h.1.1.1; subst hx; exact .varSame h.1.1.2 h.1.2 h.2
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have hx := nameEq_true_iff.mp h.1.1.1.1; subst hx
      exact .varQual h.1.1.1.2 h.1.1.2 h.1.2 h.2
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hm := modNameEq_true_iff.mp h.1.1; have hx := nameEq_true_iff.mp h.1.2
      subst hm; subst hx; exact .qvarSame h.2
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, lvlsMatchLazy_eq] at h
      have hx := nameEq_true_iff.mp h.1.1.1; subst hx; exact .noImpVarSame h.1.1.2 h.1.2 h.2
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have hx := nameEq_true_iff.mp h.1.1.1.1; subst hx
      exact .noImpVarQual h.1.1.1.2 h.1.1.2 h.1.2 h.2
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hm := modNameEq_true_iff.mp h.1.1; have hx := nameEq_true_iff.mp h.1.2
      subst hm; subst hx; exact .noImpQVarSame h.2
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .pi (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h; have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .piCode (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .sigma (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h; have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .sigmaCode (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hi := nameEq_true_iff.mp h.1.1.1; subst hi
      exact .pathP (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h; have hi := nameEq_true_iff.mp h.1.1.1; subst hi
      exact .pathPCode (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .cPi (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .cSigma (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hi := nameEq_true_iff.mp h.1.1.1; subst hi
      exact .cPathP (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .id (ih _ _ _ h.1.1) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h
      exact .idCode (ih _ _ _ h.1.1) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .cId (ih _ _ _ h.1.1) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hx := nameEq_true_iff.mp h.1.1.1; have hy := nameEq_true_iff.mp h.1.1.2
      subst hx; subst hy
      exact .quot (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h
      have hx := nameEq_true_iff.mp h.1.1.1; have hy := nameEq_true_iff.mp h.1.1.2
      subst hx; subst hy
      exact .quotCode (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hx := nameEq_true_iff.mp h.1.1.1; have hy := nameEq_true_iff.mp h.1.1.2
      subst hx; subst hy
      exact .cQuot (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hr, h0⟩, h1⟩, hrel⟩ := h
      subst hr
      exact .quotEq (ih _ _ _ h0) (ih _ _ _ h1) (ih _ _ _ hrel)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hr, hs⟩, hx⟩, hy⟩, hp⟩, hq⟩ := h
      subst hr; subst hs
      exact .quotTrunc (ih _ _ _ hx) (ih _ _ _ hy) (ih _ _ _ hp) (ih _ _ _ hq)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hF⟩, hG⟩ := h
      exact .pushout (ih _ _ _ hA) (ih _ _ _ hB) (ih _ _ _ hC) (ih _ _ _ hF) (ih _ _ _ hG)
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hF⟩, hG⟩ := h
      exact .pushoutCode (ih _ _ _ hA) (ih _ _ _ hB) (ih _ _ _ hC) (ih _ _ _ hF) (ih _ _ _ hG)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hF⟩, hG⟩ := h
      exact .cPushout (ih _ _ _ hA) (ih _ _ _ hB) (ih _ _ _ hC) (ih _ _ _ hF) (ih _ _ _ hG)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hr, hf⟩, hg⟩, hc⟩ := h
      subst hr
      exact .glueP (checkOpt_sound ih hf) (checkOpt_sound ih hg) (ih _ _ _ hc)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; exact .arrow h.1.1 (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h; exact .arrowCode h.1.1 (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; exact .prod h.1.1 (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h; exact .prodCode h.1.1 (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; exact .path h.1.1.1 (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h; exact .pathCode h.1.1.1 (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; exact .eqPath h.1.1 (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h; exact .eqPathCode h.1.1 (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨⟨hx, hOpt⟩, hBody⟩ | ⟨⟨⟨⟨hw, hFree⟩, hLet⟩, hOpt⟩, hBody⟩
      · have hx := nameEq_true_iff.mp hx; subst hx
        exact .lam (checkOpt_sound ih hOpt) (ih _ _ _ hBody)
      · have hw := nameEq_true_iff.mp hw; subst hw
        exact .lamWild hFree hLet (checkOpt_sound ih hOpt) (ih _ _ _ hBody)
    · cases h
  · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hi := nameEq_true_iff.mp h.1; subst hi
      exact .plam (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hφ, hψ⟩, ht⟩, hu⟩ := h
      exact .split hφ hψ (ih _ _ _ ht) (ih _ _ _ hu)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hφ, hT⟩, he⟩, hB⟩ := h
      exact .glue hφ (ih _ _ _ hT) (ih _ _ _ he) (ih _ _ _ hB)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hφ, ht⟩, he⟩, hb⟩ := h
      exact .cGlue hφ (ih _ _ _ ht) (ih _ _ _ he) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hφ, hT⟩, he⟩, ht⟩, hB⟩, ha⟩ := h
      exact .glueTm hφ (ih _ _ _ hT) (ih _ _ _ he) (ih _ _ _ ht) (ih _ _ _ hB) (ih _ _ _ ha)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hφ, he⟩, hB⟩, hg⟩ := h
      exact .unglue hφ (ih _ _ _ he) (ih _ _ _ hB) (ih _ _ _ hg)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hr⟩, hr'⟩, hφ⟩, hA⟩, ht⟩, hb⟩ := h
      have hi := nameEq_true_iff.mp hi; have hj := nameEq_true_iff.mp hj
      subst hi; subst hj; subst hr; subst hr'
      exact .com hφ (ih _ _ _ hA) (ih _ _ _ ht) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hj, hr⟩, hr'⟩, hφ⟩, hA⟩, ht⟩, hb⟩ := h
      have hj := nameEq_true_iff.mp hj
      subst hj; subst hr; subst hr'
      exact .fhcom hφ (ih _ _ _ hA) (ih _ _ _ ht) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hi, hr⟩, hr'⟩, hA⟩, hb⟩ := h
      have hi := nameEq_true_iff.mp hi
      subst hi; subst hr; subst hr'
      exact .coe (ih _ _ _ hA) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hi, hr⟩, hr'⟩, hA⟩, hb⟩ := h
      have hi := nameEq_true_iff.mp hi
      subst hi; subst hr; subst hr'
      exact .coeSusp (ih _ _ _ hA) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hi, hr⟩, hr'⟩, hA⟩, hb⟩ := h
      have hi := nameEq_true_iff.mp hi
      subst hi; subst hr; subst hr'
      exact .coeTrunc (ih _ _ _ hA) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hi, hr⟩, hr'⟩, hA⟩, h0⟩, h1⟩, hb⟩ := h
      have hi := nameEq_true_iff.mp hi
      subst hi; subst hr; subst hr'
      exact .coeId (ih _ _ _ hA) (ih _ _ _ h0) (ih _ _ _ h1) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hi, hx⟩, hy⟩, hr⟩, hr'⟩, hA⟩, hR⟩, hb⟩ := h
      have hi := nameEq_true_iff.mp hi
      have hx := nameEq_true_iff.mp hx
      have hy := nameEq_true_iff.mp hy
      subst hi; subst hx; subst hy; subst hr; subst hr'
      exact .coeQuot (ih _ _ _ hA) (ih _ _ _ hR) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi, hr⟩, hr'⟩, hA⟩, hB⟩, hC⟩, hF⟩, hG⟩, hb⟩ := h
      have hi := nameEq_true_iff.mp hi
      subst hi; subst hr; subst hr'
      exact .coePushout (ih _ _ _ hA) (ih _ _ _ hB) (ih _ _ _ hC) (ih _ _ _ hF) (ih _ _ _ hG) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hj, hr⟩, hr'⟩, hφ⟩, hA⟩, ht⟩, hb⟩ := h
      have hj := nameEq_true_iff.mp hj
      subst hj; subst hr; subst hr'
      exact .hcom hφ (ih _ _ _ hA) (ih _ _ _ ht) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .emptyRec (checkMotive_sound ih h.1) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .boolRec (checkMotive_sound ih h.1.1.1) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hk := nameEq_true_iff.mp h.1.1.1.1.1; have hr := nameEq_true_iff.mp h.1.1.1.1.2
      subst hk; subst hr
      exact .natRec (checkMotive_sound ih h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have ha := nameEq_true_iff.mp h.1.1.1.1.1; have hb := nameEq_true_iff.mp h.1.1.1.1.2
      subst ha; subst hb
      exact .sumRec (checkMotive_sound ih h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hh := nameEq_true_iff.mp h.1.1.1.1.1.1
      have ht := nameEq_true_iff.mp h.1.1.1.1.1.2
      have hr := nameEq_true_iff.mp h.1.1.1.1.2
      subst hh; subst ht; subst hr
      exact .listRec (checkMotive_sound ih h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hi := nameEq_true_iff.mp h.1.1.1.1
      subst hi
      exact .s1Rec (checkMotive_sound ih h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have ha := nameEq_true_iff.mp h.1.1.1.1.1.1
      have hi := nameEq_true_iff.mp h.1.1.1.1.1.2
      subst ha; subst hi
      exact .suspRec (checkMotive_sound ih h.1.1.1.1.2)
        (ih _ _ _ h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have ha := nameEq_true_iff.mp h.1.1.1.1
      subst ha
      exact .truncRec (checkMotive_sound ih h.1.1.1.2)
        (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hy := nameEq_true_iff.mp h.1.1.1.1.1.1
      have hp := nameEq_true_iff.mp h.1.1.1.1.1.2
      subst hy; subst hp
      exact .idRec (ih _ _ _ h.1.1.1.1.2) (ih _ _ _ h.1.1.1.2)
        (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have ha := nameEq_true_iff.mp h.1.1.1.1.1
      subst ha
      exact .quotRec (checkMotive_sound ih h.1.1.1.1.2)
        (ih _ _ _ h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hi⟩, hM⟩, hFl⟩, hFr⟩, hFg⟩, hSc⟩ := h
      have ha := nameEq_true_iff.mp ha; have hb := nameEq_true_iff.mp hb
      have hc := nameEq_true_iff.mp hc; have hi := nameEq_true_iff.mp hi
      subst ha; subst hb; subst hc; subst hi
      exact .pushoutRec (checkMotive_sound ih hM)
        (ih _ _ _ hFl) (ih _ _ _ hFr) (ih _ _ _ hFg) (ih _ _ _ hSc)
    · cases h
  · exact checkSurfaceProjLoop_sound ih (Or.inl ⟨rfl, rfl⟩) h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hx := nameEq_true_iff.mp h.1.1.1; subst hx
      exact .letBeta (checkOpt_sound ih h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h; have hx := nameEq_true_iff.mp h.1.1.1; subst hx
      exact .letBetaAnn (checkOpt_sound ih h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · rename_i sc m? brs
    split at h
    · simp only [Bool.and_eq_true] at h
      exact .matchEmpty (checkMotive_sound ih h.1) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h
      exact .matchBool (checkMotive_sound ih h.1.1.1) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have hk := nameEq_true_iff.mp h.1.1.1.1.1; subst hk
      exact .matchNat h.2 (checkMotive_sound ih h.1.1.1.1.2)
        (ih _ _ _ h.1.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.1.1.2)
    · simp only [Bool.and_eq_true] at h
      have ha := nameEq_true_iff.mp h.1.1.1.1.1; have hb := nameEq_true_iff.mp h.1.1.1.1.2
      subst ha; subst hb
      exact .matchSum (checkMotive_sound ih h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have hh := nameEq_true_iff.mp h.1.1.1.1.1.1; have ht := nameEq_true_iff.mp h.1.1.1.1.1.2
      subst hh; subst ht
      exact .matchList h.2 (checkMotive_sound ih h.1.1.1.1.2)
        (ih _ _ _ h.1.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.1.1.2)
    · simp only [Bool.and_eq_true] at h
      have hi := nameEq_true_iff.mp h.1.1.1.1; subst hi
      exact .matchS1 (checkMotive_sound ih h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h
      have ha := nameEq_true_iff.mp h.1.1.1.1.1.1
      have hi := nameEq_true_iff.mp h.1.1.1.1.1.2
      subst ha; subst hi
      exact .matchSusp (checkMotive_sound ih h.1.1.1.1.2)
        (ih _ _ _ h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h
      have ha := nameEq_true_iff.mp h.1.1.1.1
      subst ha
      exact .matchTrunc (checkMotive_sound ih h.1.1.1.2)
        (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · cases h
  · rename_i nm?; cases nm? with | none => exact .wildcard | some _ => cases h

/-- Stage 2: Zeta-expanded `let` binding & variable lookup (forbids unchecked dead bindings
    and validates `ty?` annotations via `.ann` on every expanded use). -/

theorem checkSurfaceLetZeta_sound {go : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → SurfaceMatches ctx e v1)
    {ctx e v1} (h : checkSurfaceLetZeta go ctx e v1 = true) : SurfaceMatches ctx e v1 := by
  unfold checkSurfaceLetZeta at h; split at h
  · simp only [Bool.and_eq_true] at h
    exact .letZeta h.1 (ih _ _ _ h.2)
  · rename_i x; cases hl : lookupLet x ctx.letEnv with
    | none => rw [hl] at h; cases h
    | some p =>
        rcases p with ⟨s, outerEnv⟩
        rw [hl] at h
        cases s with
        | bound => cases h
        | blocked => cases h
        | zeta e' rc? => exact .letVarZeta hl (ih _ _ _ h)
  · cases h

/-- Stage 3: Global implicit-slot spine application, structural self-call, or ordinary app.
    The three are tried in that order and the first success ends the check: the
    alternatives are written inline in one `||` chain, which Lean evaluates lazily, because `let`
    bindings are evaluated eagerly and made each level try all three (time `2^k` in the depth `k`
    of nested applications, PR #1 review; `FeijoaTests/Surface.lean` §47i). -/

theorem checkSurfaceAppSpine_sound {go : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → SurfaceMatches ctx e v1)
    {ctx e v1} (h : checkSurfaceAppSpine go ctx e v1 = true) : SurfaceMatches ctx e v1 := by
  rw [checkSurfaceAppSpine_eq] at h; simp only [Bool.or_eq_true] at h
  rcases h with (hGlob | hRec) | hApp
  · cases hC2 : collectSurfaceApp e with | mk hd2 surfaceArgs =>
    rw [hC2] at hGlob; dsimp only at hGlob
    cases hd2 <;> try cases hGlob
    case var g lvls? =>
      cases hC1 : collectSApp v1 with | mk hd1 coreArgs =>
      rw [hC1] at hGlob
      cases hd1 <;> try cases hGlob
      case var g' coreLvls =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hGlob
        have hg := nameEq_true_iff.mp hGlob.1.1.1.1.1; subst hg
        exact .globalApp hC2 hC1 hGlob.1.1.1.1.2 hGlob.1.1.1.2 hGlob.1.1.2 hGlob.1.2
          (checkSurfaceArgs_sound ih hGlob.2)
      case qvar m' g' coreLvls =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hGlob
        have hg := nameEq_true_iff.mp hGlob.1.1.1.1.1; subst hg
        exact .globalAppQual hC2 hC1 hGlob.1.1.1.1.2 hGlob.1.1.1.2 hGlob.1.1.2 hGlob.1.2
          (checkSurfaceArgs_sound ih hGlob.2)
    case qvar m g lvls? =>
      cases hC1 : collectSApp v1 with | mk hd1 coreArgs =>
      rw [hC1] at hGlob
      cases hd1 <;> try cases hGlob
      case qvar m' g' coreLvls =>
        simp only [Bool.and_eq_true] at hGlob
        have hm := modNameEq_true_iff.mp hGlob.1.1.1; have hg := nameEq_true_iff.mp hGlob.1.1.2
        subst hm; subst hg; exact .qualGlobalApp hC2 hC1 hGlob.1.2 (checkSurfaceArgs_sound ih hGlob.2)
  · cases hrc : ctx.recCtx with
    | none => rw [hrc] at hRec; cases hRec
    | some rc =>
      cases hC2 : collectSurfaceApp e with | mk hd2 surfaceArgs =>
      rw [hrc, hC2] at hRec; dsimp only at hRec
      cases hd2 with
      | var g lvls? =>
          cases v1 with
          | var coreName coreLvls =>
              cases coreLvls with
              | cons _ _ => cases hRec
              | nil =>
                  simp only [Bool.and_eq_true] at hRec
                  have hg := nameEq_true_iff.mp hRec.1.1.1.1; have hv := nameEq_true_iff.mp hRec.1.1.1.2
                  subst hg; subst hv; exact .recSelfCall hrc hRec.1.1.2 (Or.inl ⟨hC2, hRec.1.2, hRec.2⟩)
          | _ => cases hRec
      | noImpVar g lvls? =>
          cases v1 with
          | var coreName coreLvls =>
              cases coreLvls with
              | cons _ _ => cases hRec
              | nil =>
                  simp only [Bool.and_eq_true] at hRec
                  have hg := nameEq_true_iff.mp hRec.1.1.1; have hv := nameEq_true_iff.mp hRec.1.1.2
                  subst hg; subst hv; exact .recSelfCall hrc hRec.1.2 (Or.inr ⟨hC2, hRec.2⟩)
          | _ => cases hRec
      | _ => cases hRec
  · cases e with
    | app f u =>
        cases v1 with
        | app f' u' =>
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hApp
            exact .noImpApp hApp.1.1.1 (ih _ _ _ hApp.1.2) (ih _ _ _ hApp.2)
        | _ => cases hApp
    | _ => cases hApp

/-- Stage 4: Tarski `El`/`lift` and bidirectional `.ann` wrapper stripping. -/

theorem checkSurfaceWrap_sound {go : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → SurfaceMatches ctx e v1)
    {ctx e v1} (h : checkSurfaceWrap go ctx e v1 = true) : SurfaceMatches ctx e v1 := by
  unfold checkSurfaceWrap at h; split at h
  · exact .elWrap (ih _ _ _ h)
  · exact .liftWrap (ih _ _ _ h)
  · exact .annWrap (ih _ _ _ h)
  · cases h

/-- Stage 5: a method application (ADR-19 rule 3). -/
theorem checkSurfaceMethodApp_sound {go : ValCtx → SurfaceExpr → CoreExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → SurfaceMatches ctx e v1)
    {ctx e v1} (h : checkSurfaceMethodApp go ctx e v1 = true) : SurfaceMatches ctx e v1 := by
  unfold checkSurfaceMethodApp at h
  split at h
  · rename_i f lvls? surfaceArgs hC2
    split at h
    · rename_i m p coreLvls coreArgs hC1
      split at h
      · cases h
      · rename_i hMem
        split at h
        · cases h
        · rename_i hOk
          split at h
          · cases h
          · rename_i sMod sName hRes
            split at h
            · cases h
            · rename_i hMP
              split at h
              · rename_i n hAr
                simp only [Bool.and_eq_true] at h hOk hMP
                obtain ⟨⟨hLen, hLvl⟩, hArgs⟩ := h
                have hm := modNameEq_true_iff.mp hMP.1
                have hp := nameEq_true_iff.mp hMP.2
                subst hm; subst hp
                exact .methodApp hC2 hC1 hMem hOk.1 hOk.2 hRes hAr (Nat.le_of_ble_eq_true hLen)
                  hLvl (checkSurfaceArgs_sound ih hArgs)
              · cases h
    · cases h
  · cases h


theorem checkSurfaceMatches_sound :
    ∀ {fuel ctx e v1}, checkSurfaceMatches fuel ctx e v1 = true → SurfaceMatches ctx e v1
  | 0, _, _, _, h => by cases h
  | fuel + 1, ctx, e, v1, h => by
      have ih : ∀ ctx' e' v1', checkSurfaceMatches fuel ctx' e' v1' = true → SurfaceMatches ctx' e' v1' :=
        fun _ _ _ hx => checkSurfaceMatches_sound hx
      simp only [checkSurfaceMatches, Bool.or_eq_true] at h
      rcases h with (((h1 | h2) | h3) | h4) | h5
      · exact checkSurfaceDirect_sound ih h1
      · exact checkSurfaceLetZeta_sound ih h2
      · exact checkSurfaceAppSpine_sound ih h3
      · exact checkSurfaceWrap_sound ih h4
      · exact checkSurfaceMethodApp_sound ih h5

/-! ## 5. Declaration, Module & Multi-Module Certification (`checkSurfaceValidatedModules_sound`) -/


theorem checkSurfaceParamsTy_sound {fuel : Nat} :
    ∀ {ctx ps retTy coreTy}, checkSurfaceParamsTy fuel ctx ps retTy coreTy = true → SurfaceParamsTyMatch ctx ps retTy coreTy
  | _, [], _, _, h => .nil (checkSurfaceMatches_sound h)
  | _, p :: ps, _, coreTy, h => by
      cases coreTy with
      | pi x A' B' =>
          simp only [checkSurfaceParamsTy, Bool.and_eq_true] at h
          have hx := nameEq_true_iff.mp h.1.1; subst hx
          exact .cons (checkSurfaceMatches_sound h.1.2) (checkSurfaceParamsTy_sound h.2)
      | _ => simp only [checkSurfaceParamsTy] at h; cases h

/-- Check a top-level structurally recursive `match` at the root of a transparent `def` body
    (peeling top-level `.el`/`.lift`/`.ann` wrappers). -/

theorem checkSurfaceBodyRecMatch_sound {fuel : Nat} {ctx : ValCtx} {sd : SelfDeclInfo} {body : SurfaceExpr} :
    ∀ {coreBody : CoreExpr}, checkSurfaceBodyRecMatch fuel ctx sd body coreBody = true →
      SurfaceParamsBodyMatch ctx (some sd) [] body coreBody
  | .el _, h => .nilElWrap (checkSurfaceBodyRecMatch_sound h)
  | .lift _, h => .nilLiftWrap (checkSurfaceBodyRecMatch_sound h)
  | .ann _ _, h => .nilAnnWrap (checkSurfaceBodyRecMatch_sound h)
  | .natRec x C' z' k' r s' sc', h => by
      simp only [checkSurfaceBodyRecMatch] at h
      split at h
      · rename_i scrutName m? z k s
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hMem⟩, hSelf⟩, hSafe⟩, hNF⟩, hMScr⟩, hSB⟩, hOuter⟩, hM⟩, hZ⟩, hSc⟩, hS⟩ := h
        have hk := nameEq_true_iff.mp hk; subst hk
        exact .nilNatRec hMem hSelf hSafe hNF hMScr hSB hOuter
          (checkMotive_sound (fun _ _ _ => checkSurfaceMatches_sound) hM)
          (checkSurfaceMatches_sound hZ) (checkSurfaceMatches_sound hS) (checkSurfaceMatches_sound hSc)
      · cases h
  | .listRec x C' z' h' t' r c' sc', h => by
      simp only [checkSurfaceBodyRecMatch] at h
      split at h
      · rename_i scrutName m? z h0 t c
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, ht⟩, hMem⟩, hSelf⟩, hSafe⟩, hNF⟩, hMScr⟩, hSB⟩, hOuter⟩, hM⟩, hZ⟩, hSc⟩, hC⟩ := h
        have hh := nameEq_true_iff.mp hh; subst hh
        have ht := nameEq_true_iff.mp ht; subst ht
        exact .nilListRec hMem hSelf hSafe hNF hMScr hSB hOuter
          (checkMotive_sound (fun _ _ _ => checkSurfaceMatches_sound) hM)
          (checkSurfaceMatches_sound hZ) (checkSurfaceMatches_sound hC) (checkSurfaceMatches_sound hSc)
      · cases h
  | .empty, h | .unit, h | .bool, h | .nat, h | .var _ _, h | .qvar _ _ _, h
  | .pi _ _ _, h | .lam _ _ _, h | .app _ _, h | .sigma _ _ _, h | .pair _ _, h
  | .fst _, h | .snd _, h | .tt, h | .true, h | .false, h | .zero, h | .succ _, h
  | .natLit _, h | .abort, h | .emptyRec _ _ _, h | .boolRec _ _ _ _ _, h
  | .pathP _ _ _ _, h | .plam _ _, h | .papp _ _, h | .u _, h | .cEmpty _, h
  | .cUnit _, h | .cBool _, h | .cNat _, h | .cU _ _, h | .cPi _ _ _, h
  | .cSigma _ _ _, h | .cPathP _ _ _ _, h | .split _ _ _ _, h | .com _ _ _ _ _ _ _ _, h
  | .fhcom _ _ _ _ _ _ _, h | .coe _ _ _ _ _, h | .hcom _ _ _ _ _ _ _, h
  | .glue _ _ _ _, h | .cGlue _ _ _ _, h | .glueTm _ _ _ _ _ _, h | .unglue _ _ _ _, h
  | .sum _ _, h | .cSum _ _, h | .inl _, h | .inr _, h | .sumRec _ _ _ _ _ _ _, h
  | .list _, h | .cList _, h | .nil, h | .cons _ _, h | .s1, h | .cS1 _, h | .base, h
  | .loop _, h | .s1Rec _ _ _ _ _ _, h | .susp _, h | .cSusp _, h | .north, h | .south, h
  | .merid _ _, h | .suspRec _ _ _ _ _ _ _ _, h | .coeSusp _ _ _ _ _, h | .trunc _, h
  | .cTrunc _, h | .inTrunc _, h | .squash _ _ _, h | .truncRec _ _ _ _ _ _, h
  | .coeTrunc _ _ _ _ _, h | .id _ _ _, h | .cId _ _ _, h | .idIn _ _, h
  | .idRec _ _ _ _ _ _ _, h | .coeId _ _ _ _ _ _ _, h
  | .quot _ _ _ _, h | .cQuot _ _ _ _, h | .quotIn _, h | .quotEq _ _ _ _, h
  | .quotTrunc _ _ _ _ _ _, h | .quotRec _ _ _ _ _ _ _, h | .coeQuot _ _ _ _ _ _ _ _, h
  | .pushout _ _ _ _ _, h | .cPushout _ _ _ _ _, h | .inlP _, h | .inrP _, h
  | .glueP _ _ _ _, h | .pushoutRec _ _ _ _ _ _ _ _ _ _, h
  | .coePushout _ _ _ _ _ _ _ _ _, h => by cases h

/-- Non-wrapper core of `checkSurfaceBodyRecLet`: validates a top-level `let` above a recursive `match`
    as either zeta-expansion (`nilLetZeta`) or beta-redex sharing (`nilLetBeta`/`nilLetBetaAnn`). -/

theorem checkSurfaceBodyRecLetCore_sound {fuel : Nat} {ctx : ValCtx} {sd : SelfDeclInfo}
    {x : Name} {ty? : Option SurfaceExpr} {eVal body : SurfaceExpr}
    {goInner : ValCtx → SelfDeclInfo → CoreExpr → Bool}
    (ih : ∀ ctx' sd' v1', goInner ctx' sd' v1' = true → SurfaceParamsBodyMatch ctx' (some sd') [] body v1')
    {v1 : CoreExpr} (h : checkSurfaceBodyRecLetCore fuel ctx sd x ty? eVal body goInner v1 = true) :
    SurfaceParamsBodyMatch ctx (some sd) [] (.letIn x ty? eVal body) v1 := by
  unfold checkSurfaceBodyRecLetCore at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨hFn, hMem⟩, hZeta | hBeta⟩
  · exact .nilLetZeta hFn hMem hZeta.1 (ih _ _ _ hZeta.2)
  · split at hBeta
    · simp only [Bool.and_eq_true] at hBeta
      obtain ⟨⟨⟨hx, hOpt⟩, hE⟩, hB⟩ := hBeta
      have hx := nameEq_true_iff.mp hx; subst hx
      exact .nilLetBeta hFn hMem (checkOpt_sound (fun _ _ _ => checkSurfaceMatches_sound) hOpt)
        (checkSurfaceMatches_sound hE) (ih _ _ _ hB)
    · simp only [Bool.and_eq_true] at hBeta
      obtain ⟨⟨⟨hx, hOpt⟩, hE⟩, hB⟩ := hBeta
      have hx := nameEq_true_iff.mp hx; subst hx
      exact .nilLetBetaAnn hFn hMem (checkOpt_sound (fun _ _ _ => checkSurfaceMatches_sound) hOpt)
        (checkSurfaceMatches_sound hE) (ih _ _ _ hB)
    · cases hBeta

/-- Peel top-level `.el`/`.lift`/`.ann` wrappers around a top-level `let` above a recursive `match`
    (issue #35), validating either zeta-expansion (`nilLetZeta`) or beta-redex sharing
    (`nilLetBeta`/`nilLetBetaAnn`) via `goInner`. -/

theorem checkSurfaceBodyRecLet_sound {fuel : Nat} {ctx : ValCtx} {sd : SelfDeclInfo}
    {x : Name} {ty? : Option SurfaceExpr} {eVal body : SurfaceExpr}
    {goInner : ValCtx → SelfDeclInfo → CoreExpr → Bool}
    (ih : ∀ ctx' sd' v1', goInner ctx' sd' v1' = true → SurfaceParamsBodyMatch ctx' (some sd') [] body v1')
    {v1 : CoreExpr} (h : checkSurfaceBodyRecLet fuel ctx sd x ty? eVal body goInner v1 = true) :
    SurfaceParamsBodyMatch ctx (some sd) [] (.letIn x ty? eVal body) v1 := by
  cases v1 with
  | el v1' => exact .nilElWrap (checkSurfaceBodyRecLet_sound ih h)
  | lift v1' => exact .nilLiftWrap (checkSurfaceBodyRecLet_sound ih h)
  | ann v1' _ => exact .nilAnnWrap (checkSurfaceBodyRecLet_sound ih h)
  | _ => exact checkSurfaceBodyRecLetCore_sound ih h

/-- Check a top-level structurally recursive `match` at the root of a transparent `def` body,
    allowing top-level `let` bindings above the `match` (issue #35) and `.el`/`.lift`/`.ann`
    wrappers. -/

theorem checkSurfaceBodyRec_sound {fuel : Nat} {ctx : ValCtx} {sd : SelfDeclInfo}
    {body : SurfaceExpr} {coreBody : CoreExpr}
    (h : checkSurfaceBodyRec fuel ctx sd body coreBody = true) :
    SurfaceParamsBodyMatch ctx (some sd) [] body coreBody := by
  cases body with
  | letIn x ty? eVal inner =>
      exact checkSurfaceBodyRecLet_sound (fun _ _ _ h' => checkSurfaceBodyRec_sound h') h
  | _ => exact checkSurfaceBodyRecMatch_sound h


theorem checkSurfaceSuffixPi_sound {fuel : Nat} :
    ∀ {ctx ps body coreBody}, checkSurfaceSuffixPi fuel ctx ps body coreBody = true →
      SurfaceSuffixPiMatch ctx ps body coreBody
  | _, [], _, _, h => .nil (checkSurfaceMatches_sound h)
  | _, p :: ps, _, coreBody, h => by
      cases coreBody with
      | pi x A' body' =>
          simp only [checkSurfaceSuffixPi, Bool.and_eq_true] at h
          have hx := nameEq_true_iff.mp h.1; subst hx
          exact .cons (checkSurfaceSuffixPi_sound h.2)
      | _ => simp only [checkSurfaceSuffixPi] at h; cases h


theorem checkSurfaceSuffixMotive_sound {fuel : Nat} {ctx : ValCtx} {ps : List SurfaceParam}
    {m? : Option (Name × SurfaceExpr)} {x : Name} {C' : CoreExpr}
    (h : checkSurfaceSuffixMotive fuel ctx ps m? x C' = true) :
    SurfaceSuffixMotiveMatch ctx ps m? x C' := by
  cases m? with
  | none => exact .none
  | some p =>
      rcases p with ⟨mx, C⟩
      simp only [checkSurfaceSuffixMotive, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .some h.1.2 (checkSurfaceSuffixPi_sound h.2)


theorem checkSurfaceSuffixLam_sound {fuel : Nat} :
    ∀ {ctx ps body coreBody}, checkSurfaceSuffixLam fuel ctx ps body coreBody = true →
      SurfaceSuffixLamMatch ctx ps body coreBody
  | _, [], _, _, h => .nil (checkSurfaceMatches_sound h)
  | _, p :: ps, _, coreBody, h => by
      cases coreBody with
      | lam x A' body' =>
          simp only [checkSurfaceSuffixLam, Bool.and_eq_true] at h
          have hx := nameEq_true_iff.mp h.1; subst hx
          exact .cons (checkSurfaceSuffixLam_sound h.2)
      | _ => simp only [checkSurfaceSuffixLam] at h; cases h

/-- Check a trailing-parameter-generalized recursive `match` (`D15`, issue #5), peeling
    `.el`/`.lift`/`.ann` wrappers around `natRec`/`listRec`. -/

theorem checkSurfaceBodyRecSuf_sound {fuel : Nat} {ctx : ValCtx} {sd : SelfDeclInfo}
    {q : SurfaceParam} {qs : List SurfaceParam} {body : SurfaceExpr} :
    ∀ {coreBody : CoreExpr}, checkSurfaceBodyRecSuf fuel ctx sd q qs body coreBody = true →
      SurfaceParamsBodyMatch ctx (some sd) (q :: qs) body coreBody
  | .el _, h => .nilElWrap (checkSurfaceBodyRecSuf_sound h)
  | .lift _, h => .nilLiftWrap (checkSurfaceBodyRecSuf_sound h)
  | .ann _ _, h => .nilAnnWrap (checkSurfaceBodyRecSuf_sound h)
  | .natRec x C' z' k' r s' sc', h => by
      simp only [checkSurfaceBodyRecSuf] at h
      split at h
      · rename_i scrutName m? z k s
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hExpSuf⟩, hMem⟩, hSelf⟩, hSafe⟩, hNF⟩, hMScr⟩, hSB⟩, hOuter⟩, hM⟩, hZ⟩, hSc⟩, hS⟩ := h
        have hk := nameEq_true_iff.mp hk; subst hk
        exact .sufNatRec hExpSuf hMem hSelf hSafe hNF hMScr hSB hOuter
          (checkSurfaceSuffixMotive_sound hM)
          (checkSurfaceSuffixLam_sound hZ) (checkSurfaceSuffixLam_sound hS) (checkSurfaceMatches_sound hSc)
      · cases h
  | .listRec x C' z' h' t' r c' sc', h => by
      simp only [checkSurfaceBodyRecSuf] at h
      split at h
      · rename_i scrutName m? z h0 t c
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, ht⟩, hExpSuf⟩, hMem⟩, hSelf⟩, hSafe⟩, hNF⟩, hMScr⟩, hSB⟩, hOuter⟩, hM⟩, hZ⟩, hSc⟩, hC⟩ := h
        have hh := nameEq_true_iff.mp hh; subst hh
        have ht := nameEq_true_iff.mp ht; subst ht
        exact .sufListRec hExpSuf hMem hSelf hSafe hNF hMScr hSB hOuter
          (checkSurfaceSuffixMotive_sound hM)
          (checkSurfaceSuffixLam_sound hZ) (checkSurfaceSuffixLam_sound hC) (checkSurfaceMatches_sound hSc)
      · cases h
  | .empty, h | .unit, h | .bool, h | .nat, h | .var _ _, h | .qvar _ _ _, h
  | .pi _ _ _, h | .lam _ _ _, h | .app _ _, h | .sigma _ _ _, h | .pair _ _, h
  | .fst _, h | .snd _, h | .tt, h | .true, h | .false, h | .zero, h | .succ _, h
  | .natLit _, h | .abort, h | .emptyRec _ _ _, h | .boolRec _ _ _ _ _, h
  | .pathP _ _ _ _, h | .plam _ _, h | .papp _ _, h | .u _, h | .cEmpty _, h
  | .cUnit _, h | .cBool _, h | .cNat _, h | .cU _ _, h | .cPi _ _ _, h
  | .cSigma _ _ _, h | .cPathP _ _ _ _, h | .split _ _ _ _, h | .com _ _ _ _ _ _ _ _, h
  | .fhcom _ _ _ _ _ _ _, h | .coe _ _ _ _ _, h | .hcom _ _ _ _ _ _ _, h
  | .glue _ _ _ _, h | .cGlue _ _ _ _, h | .glueTm _ _ _ _ _ _, h | .unglue _ _ _ _, h
  | .sum _ _, h | .cSum _ _, h | .inl _, h | .inr _, h | .sumRec _ _ _ _ _ _ _, h
  | .list _, h | .cList _, h | .nil, h | .cons _ _, h | .s1, h | .cS1 _, h | .base, h
  | .loop _, h | .s1Rec _ _ _ _ _ _, h | .susp _, h | .cSusp _, h | .north, h | .south, h
  | .merid _ _, h | .suspRec _ _ _ _ _ _ _ _, h | .coeSusp _ _ _ _ _, h | .trunc _, h
  | .cTrunc _, h | .inTrunc _, h | .squash _ _ _, h | .truncRec _ _ _ _ _ _, h
  | .coeTrunc _ _ _ _ _, h | .id _ _ _, h | .cId _ _ _, h | .idIn _ _, h
  | .idRec _ _ _ _ _ _ _, h | .coeId _ _ _ _ _ _ _, h
  | .quot _ _ _ _, h | .cQuot _ _ _ _, h | .quotIn _, h | .quotEq _ _ _ _, h
  | .quotTrunc _ _ _ _ _ _, h | .quotRec _ _ _ _ _ _ _, h | .coeQuot _ _ _ _ _ _ _ _, h
  | .pushout _ _ _ _ _, h | .cPushout _ _ _ _ _, h | .inlP _, h | .inrP _, h
  | .glueP _ _ _ _, h | .pushoutRec _ _ _ _ _ _ _ _ _ _, h
  | .coePushout _ _ _ _ _ _ _ _ _, h => by cases h


theorem checkSurfaceParamsBody_sound {fuel : Nat} :
    ∀ {ctx sd? ps body coreBody}, checkSurfaceParamsBody fuel ctx sd? ps body coreBody = true →
      SurfaceParamsBodyMatch ctx sd? ps body coreBody
  | _, sd?, [], _, _, h => by
      simp only [checkSurfaceParamsBody, Bool.or_eq_true] at h
      cases h with
      | inl hM => exact .nil (checkSurfaceMatches_sound hM)
      | inr hR =>
          cases sd? with
          | none => cases hR
          | some sd => exact checkSurfaceBodyRec_sound hR
  | _, sd?, p :: ps, _, coreBody, h => by
      cases coreBody with
      | lam x A' body' =>
          simp only [checkSurfaceParamsBody, Bool.and_eq_true] at h
          have hx := nameEq_true_iff.mp h.1.1; subst hx
          exact .cons (checkSurfaceMatches_sound h.1.2) (checkSurfaceParamsBody_sound h.2)
      | _ =>
          cases sd? with
          | none => simp only [checkSurfaceParamsBody] at h; cases h
          | some sd => simp only [checkSurfaceParamsBody] at h; exact checkSurfaceBodyRecSuf_sound h


theorem checkSurfaceDeclMatches_sound {fuel env curMod impSpecs d2 d1}
    (h : checkSurfaceDeclMatches fuel env curMod impSpecs d2 d1 = .ok ()) :
    SurfaceDeclMatches env curMod impSpecs d2 d1 := by
  unfold checkSurfaceDeclMatches at h; dsimp only at h
  cases hHdr : (d2.kind == d1.kind && nameEq d2.name d1.name && decide (d2.levelParams = d1.levelParams)) with
  | false => rw [hHdr] at h; cases h
  | true =>
      rw [hHdr] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdr
      cases hTy : checkSurfaceParamsTy fuel ⟨env, curMod, impSpecs.map (·.mod), impSpecs, [], [], none, d2.name⟩ d2.params d2.retTy d1.ty with
      | false => rw [hTy] at h; cases h
      | true =>
          rw [hTy] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hHole : d2.hasNamedHole with
          | true => rw [hHole] at h; cases h
          | false =>
              rw [hHole] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              refine ⟨hHdr.1.1, nameEq_true_iff.mp hHdr.1.2, hHdr.2, hHole, checkSurfaceParamsTy_sound hTy, ?_⟩
              cases hk : d2.kind with
              | axiomDecl =>
                  rw [hk] at h; cases hb2 : d2.body <;> cases hb1 : d1.body <;> rw [hb2, hb1] at h <;> try cases h
                  exact ⟨rfl, rfl⟩
              | defDecl =>
                  rw [hk] at h; cases hb2 : d2.body <;> cases hb1 : d1.body <;> rw [hb2, hb1] at h <;> try cases h
                  rename_i b2 b1; dsimp only at h
                  cases ht : b2.isByTactics with
                  | true => rw [ht] at h; cases h
                  | false =>
                      rw [ht] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                      let expParams := (d2.params.filter fun p => p.mode == .explicit).map (·.name)
                      let allParams := d2.params.map (·.name)
                      let selfDecl? : Option SelfDeclInfo :=
                        if distinctNames allParams && !memName d2.name allParams then
                          some ⟨d2.name, d2.levelParams, expParams, allParams, []⟩
                        else none
                      cases hB : checkSurfaceParamsBody fuel ⟨env, curMod, impSpecs.map (·.mod), impSpecs, [], [], none, d2.name⟩ selfDecl? d2.params b2 b1 with
                      | false => rw [hB] at h; cases h
                      | true => exact ⟨b2, b1, rfl, rfl, ht, checkSurfaceParamsBody_sound hB⟩
              | opaqueDecl =>
                  rw [hk] at h; cases hb2 : d2.body <;> cases hb1 : d1.body <;> rw [hb2, hb1] at h <;> try cases h
                  exact ⟨_, _, rfl, rfl⟩
              | theoremDecl =>
                  rw [hk] at h; cases hb2 : d2.body <;> cases hb1 : d1.body <;> rw [hb2, hb1] at h <;> try cases h
                  exact ⟨_, _, rfl, rfl⟩


theorem checkSurfaceDeclsMatches_sound {fuel curMod impSpecs} :
    ∀ {env env' ds2 ds1}, checkSurfaceDeclsMatches fuel curMod impSpecs env ds2 ds1 = .ok env' →
      SurfaceDeclsMatch curMod impSpecs env ds2 ds1 env'
  | _, _, [], [], h => by simp only [checkSurfaceDeclsMatches, Except.ok.injEq] at h; subst h; exact .nil
  | _, _, d2 :: ds2, d1 :: ds1, h => by
      simp only [checkSurfaceDeclsMatches] at h
      obtain ⟨u, hu, hrest⟩ := except_bind_ok h; cases u
      exact .cons (checkSurfaceDeclMatches_sound hu) (checkSurfaceDeclsMatches_sound hrest)
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp only [checkSurfaceDeclsMatches] at h; cases h


theorem checkSurfaceModMatches_sound {fuel env env' m2 m1}
    (h : checkSurfaceModMatches fuel env m2 m1 = .ok env') : SurfaceModMatches env m2 m1 env' := by
  unfold checkSurfaceModMatches at h
  cases hHdr : (modNameEq m2.name m1.name && decide (m2.imports = m1.imports)) with
  | false => rw [hHdr] at h; cases h
  | true =>
      rw [hHdr] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hHdr
      exact ⟨modNameEq_true_iff.mp hHdr.1, hHdr.2, checkSurfaceDeclsMatches_sound h⟩


theorem checkSurfaceModsMatches_sound {fuel} :
    ∀ {env env' ms2 ms1}, checkSurfaceModsMatches fuel env ms2 ms1 = .ok env' →
      SurfaceModsMatch env ms2 ms1 env'
  | _, _, [], [], h => by simp only [checkSurfaceModsMatches, Except.ok.injEq] at h; subst h; exact .nil
  | _, _, m2 :: ms2, m1 :: ms1, h => by
      simp only [checkSurfaceModsMatches] at h
      obtain ⟨env1, h1, h2⟩ := except_bind_ok h
      exact .cons (checkSurfaceModMatches_sound h1) (checkSurfaceModsMatches_sound h2)
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp only [checkSurfaceModsMatches] at h; cases h

end Feijoa.Frontend.Surface
