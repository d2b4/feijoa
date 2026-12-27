import Feijoa.Frontend.V2.Validate.LvlSound

/-!
# Soundness Specifications and Proofs for `Feijoa.Frontend.V2.Validate` (`Validate/Sound.lean`)

Contains the declarative skeleton-correspondence relations (`V2Matches`, `V2DeclMatches`,
`V2ModMatches`, `V2ModsMatch`) and their constructive `[propext]` soundness proofs, isolated
from `Validate/Defs.lean` so `feijoa:exe` does not import validator proof terms (#148, #149).
-/

namespace Feijoa.Frontend.V2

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

@[simp] theorem collectSAppAux_app (f u : SExpr) (acc : List SExpr) :
    collectSAppAux (.app f u) acc = collectSAppAux f (u :: acc) := rfl

theorem collectSApp_eq (e : SExpr) : collectSApp e = collectSAppAux e [] := rfl

theorem lvlsMatch_true_iff {isLocal : Bool} {arity : Nat}
    {v2Lvls? : Option (List SLvl)} {v1Lvls : List SLvl} :
    lvlsMatch isLocal arity v2Lvls? v1Lvls = true ↔
      (if isLocal then v2Lvls? = none ∧ v1Lvls = []
       else match v2Lvls? with
         | some ls =>
             (∀ ρ : Name → Nat, ls.map (sLvlEval ρ) = v1Lvls.map (sLvlEval ρ)) ∧
               v1Lvls.length = arity
         | none => v1Lvls.length = arity) := by
  cases isLocal with
  | true =>
      cases v2Lvls? <;> cases v1Lvls <;> simp [lvlsMatch]
  | false =>
      cases v2Lvls? with
      | none => exact sLvlListLenEq_true_iff
      | some ls =>
          have h1 : lvlsMatch false arity (some ls) v1Lvls =
              (match sLvlListEqv ls v1Lvls with
               | true => sLvlListLenEq v1Lvls arity
               | false => false) := rfl
          rw [h1]
          cases hEq : sLvlListEqv ls v1Lvls with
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
    (v2Lvls? : Option (List SLvl)) (v1Lvls : List SLvl) :
    lvlsMatchLazy isLocal arity v2Lvls? v1Lvls = lvlsMatch isLocal (arity ()) v2Lvls? v1Lvls := by
  cases isLocal <;> rfl

theorem implicitGlobalHeadFrom_eq (ctx : ValCtx) (hd : V2Expr) :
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

theorem implicitGlobalHead_eq (ctx : ValCtx) (e : V2Expr) :
    implicitGlobalHead ctx e =
      match (collectV2App e).1 with
      | .var g _ =>
          !memName g ctx.tctx && (lookupLet g ctx.letEnv).isNone && !isOwnDeclName ctx g &&
          hasImplicitMode (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g)
      | .qvar m g _ => hasImplicitMode (lookupQualMetaModes ctx.metaEnv m g)
      | _ => false := by
  have h1 : implicitGlobalHead ctx e =
      (match collectV2App e with | (hd, _) => implicitGlobalHeadFrom ctx hd) := rfl
  rw [h1]
  cases collectV2App e with
  | mk hd _ => exact implicitGlobalHeadFrom_eq ctx hd

@[simp] theorem checkV2Args_consExp (chk : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx)
    (ms : List BinderMode) (a2 : V2Expr) (v2s : List V2Expr) (a1 : SExpr) (v1s : List SExpr) :
    checkV2Args chk ctx (.explicit :: ms) (a2 :: v2s) (a1 :: v1s) =
      (chk ctx a2 a1 && checkV2Args chk ctx ms v2s v1s) := by
  have h1 : checkV2Args chk ctx (.explicit :: ms) (a2 :: v2s) (a1 :: v1s) =
      (match chk ctx a2 a1 with | true => checkV2Args chk ctx ms v2s v1s | false => false) := rfl
  rw [h1]
  cases chk ctx a2 a1 <;> rfl

@[simp] theorem checkV2Args_consExtra (chk : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx)
    (a2 : V2Expr) (v2s : List V2Expr) (a1 : SExpr) (v1s : List SExpr) :
    checkV2Args chk ctx [] (a2 :: v2s) (a1 :: v1s) =
      (chk ctx a2 a1 && checkV2Args chk ctx [] v2s v1s) := by
  have h1 : checkV2Args chk ctx [] (a2 :: v2s) (a1 :: v1s) =
      (match chk ctx a2 a1 with | true => checkV2Args chk ctx [] v2s v1s | false => false) := rfl
  rw [h1]
  cases chk ctx a2 a1 <;> rfl

theorem checkV2GlobalSpine_eq (go : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx)
    (v2Head : V2Expr) (v2Args : List V2Expr) (v1 : SExpr) :
    checkV2GlobalSpine go ctx v2Head v2Args v1 =
      match v2Head with
      | .var g lvls? =>
          match collectSApp v1 with
          | (.var g' v1Lvls, v1Args) =>
              nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g && varVisibleUnqual ctx g &&
              lvlsMatch false (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) lvls? v1Lvls &&
              checkV2Args go ctx (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) v2Args v1Args
          | (.qvar m' g' v1Lvls, v1Args) =>
              nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g &&
              varResolvesToImport ctx m' g &&
              lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m' g) lvls? v1Lvls &&
              checkV2Args go ctx (lookupQualMetaModes ctx.metaEnv m' g) v2Args v1Args
          | _ => false
      | .qvar m g lvls? =>
          match collectSApp v1 with
          | (.qvar m' g' v1Lvls, v1Args) =>
              modNameEq m m' && nameEq g g' &&
              lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m g) lvls? v1Lvls &&
              checkV2Args go ctx (lookupQualMetaModes ctx.metaEnv m g) v2Args v1Args
          | _ => false
      | _ => false := by
  cases v2Head <;> try rfl
  case var g lvls? =>
    dsimp only
    have h1 : checkV2GlobalSpine go ctx (.var g lvls?) v2Args v1 =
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
                     | (v1Head, v1Args) =>
                         match v1Head with
                         | .var g' v1Lvls =>
                             match nameEq g g' with
                             | false => false
                             | true =>
                                 match (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g).hit? with
                                 | some entry =>
                                     match lvlsMatch false entry.levelArity lvls? v1Lvls with
                                     | true => checkV2Args go ctx entry.modes v2Args v1Args
                                     | false => false
                                 | none => false
                         | .qvar m' g' v1Lvls =>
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
                                         match lvlsMatch false arity lvls? v1Lvls with
                                         | true => checkV2Args go ctx modes v2Args v1Args
                                         | false => false
                                 | _ => false
                         | _ => false) := rfl
    rw [h1]
    unfold nameMatchable isOwnDeclName varVisibleUnqual varResolvesToImport
      lookupMetaLvlAritySpecs lookupMetaModesSpecs lookupQualMetaLvlArity lookupQualMetaModes
    cases collectSApp v1 with
    | mk hd1 v1Args =>
        cases hd1 <;> dsimp only
        case var g' v1Lvls =>
          cases nameEq g g' <;> cases memName g ctx.tctx <;> cases letNameMatchable ctx g <;>
            cases nameEq g ctx.declName <;> try rfl
          cases (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g).hit? with
          | none => rfl
          | some entry =>
              dsimp only
              cases lvlsMatch false entry.levelArity lvls? v1Lvls <;> rfl
        case qvar m' g' v1Lvls =>
          cases nameEq g g' <;> cases memName g ctx.tctx <;> cases letNameMatchable ctx g <;>
            cases nameEq g ctx.declName <;> try rfl
          cases resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g <;> try rfl
          rename_i entry
          dsimp only
          cases modNameEq entry.mod m' <;> try rfl
          cases findEntryModName (·.mod) (·.name) m' g ctx.metaEnv with
          | none =>
              dsimp only
              cases lvlsMatch false 0 lvls? v1Lvls <;> rfl
          | some qe =>
              dsimp only
              cases lvlsMatch false qe.levelArity lvls? v1Lvls <;> rfl
        all_goals
          cases memName g ctx.tctx <;> try rfl
          cases letNameMatchable ctx g <;> try rfl
          cases nameEq g ctx.declName <;> rfl
  case qvar mod g lvls? =>
    dsimp only
    have h1 : checkV2GlobalSpine go ctx (.qvar mod g lvls?) v2Args v1 =
        (match collectSApp v1 with
         | (v1Head, v1Args) =>
             match v1Head with
             | .qvar m' g' v1Lvls =>
                 match modNameEq mod m' with
                 | false => false
                 | true =>
                     match nameEq g g' with
                     | false => false
                     | true =>
                         let qEntry? := findEntryModName (·.mod) (·.name) mod g ctx.metaEnv
                         let arity := match qEntry? with | some qe => qe.levelArity | none => 0
                         let modes := match qEntry? with | some qe => qe.modes | none => []
                         match lvlsMatch false arity lvls? v1Lvls with
                         | true => checkV2Args go ctx modes v2Args v1Args
                         | false => false
             | _ => false) := rfl
    rw [h1]
    cases collectSApp v1 with
    | mk hd1 v1Args =>
        unfold lookupQualMetaLvlArity lookupQualMetaModes
        cases hd1 <;> try rfl
        case qvar m' g' v1Lvls =>
          dsimp only
          cases modNameEq mod m' <;> try rfl
          cases nameEq g g' <;> try rfl
          cases findEntryModName (·.mod) (·.name) mod g ctx.metaEnv with
          | none =>
              dsimp only
              cases lvlsMatch false 0 lvls? v1Lvls <;> rfl
          | some qe =>
              dsimp only
              cases lvlsMatch false qe.levelArity lvls? v1Lvls <;> rfl

private theorem checkV2RecSelfSpine_eq (ctx : ValCtx)
    (v2Head : V2Expr) (v2Args : List V2Expr) (v1 : SExpr) :
    checkV2RecSelfSpine ctx v2Head v2Args v1 =
      match ctx.recCtx, v2Head, v1 with
      | some rc, .var g lvls?, .var v1Name [] =>
          nameEq g rc.selfFn && nameEq v1Name rc.ihVar &&
          recLvlsMatch rc.selfLvlParams lvls? &&
          memName rc.scrutName rc.expParams &&
          matchRecArgs rc.scrutName rc.recVar rc.expParams v2Args
      | some rc, .noImpVar g lvls?, .var v1Name [] =>
          nameEq g rc.selfFn && nameEq v1Name rc.ihVar &&
          recLvlsMatch rc.selfLvlParams lvls? &&
          matchRecArgs rc.scrutName rc.recVar rc.allParams v2Args
      | _, _, _ => false := by
  cases ctx with
  | mk metaEnv curMod impMods impSpecs tctx letEnv recCtx declName =>
      cases recCtx with
      | none => rfl
      | some rc =>
          cases v2Head <;> try rfl
          case var g lvls? =>
            cases v1 <;> try rfl
            case var v1Name v1Lvls =>
              cases v1Lvls <;> try rfl
              dsimp only
              change (match nameEq g rc.selfFn with
                      | false => false
                      | true =>
                          match nameEq v1Name rc.ihVar with
                          | false => false
                          | true =>
                              match recLvlsMatch rc.selfLvlParams lvls? with
                              | false => false
                              | true =>
                                  match memName rc.scrutName rc.expParams with
                                  | true => matchRecArgs rc.scrutName rc.recVar rc.expParams v2Args
                                  | false => false) = _
              cases nameEq g rc.selfFn <;> cases nameEq v1Name rc.ihVar <;>
                cases recLvlsMatch rc.selfLvlParams lvls? <;>
                cases memName rc.scrutName rc.expParams <;> rfl
          case noImpVar g lvls? =>
            cases v1 <;> try rfl
            case var v1Name v1Lvls =>
              cases v1Lvls <;> try rfl
              dsimp only
              change (match nameEq g rc.selfFn with
                      | false => false
                      | true =>
                          match nameEq v1Name rc.ihVar with
                          | false => false
                          | true =>
                              match recLvlsMatch rc.selfLvlParams lvls? with
                              | true => matchRecArgs rc.scrutName rc.recVar rc.allParams v2Args
                              | false => false) = _
              cases nameEq g rc.selfFn <;> cases nameEq v1Name rc.ihVar <;>
                cases recLvlsMatch rc.selfLvlParams lvls? <;> rfl

theorem checkV2AppSpine_eq (go : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx)
    (e : V2Expr) (v1 : SExpr) :
    checkV2AppSpine go ctx e v1 =
      ((match (collectV2App e).1 with
        | .var g lvls? =>
            match collectSApp v1 with
            | (.var g' v1Lvls, v1Args) =>
                nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g && varVisibleUnqual ctx g &&
                lvlsMatch false (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) lvls? v1Lvls &&
                checkV2Args go ctx (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) (collectV2App e).2 v1Args
            | (.qvar m' g' v1Lvls, v1Args) =>
                nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g &&
                varResolvesToImport ctx m' g &&
                lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m' g) lvls? v1Lvls &&
                checkV2Args go ctx (lookupQualMetaModes ctx.metaEnv m' g) (collectV2App e).2 v1Args
            | _ => false
        | .qvar m g lvls? =>
            match collectSApp v1 with
            | (.qvar m' g' v1Lvls, v1Args) =>
                modNameEq m m' && nameEq g g' &&
                lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m g) lvls? v1Lvls &&
                checkV2Args go ctx (lookupQualMetaModes ctx.metaEnv m g) (collectV2App e).2 v1Args
            | _ => false
        | _ => false) ||
       (match ctx.recCtx, (collectV2App e).1, v1 with
        | some rc, .var g lvls?, .var v1Name [] =>
            nameEq g rc.selfFn && nameEq v1Name rc.ihVar &&
            recLvlsMatch rc.selfLvlParams lvls? &&
            memName rc.scrutName rc.expParams &&
            matchRecArgs rc.scrutName rc.recVar rc.expParams (collectV2App e).2
        | some rc, .noImpVar g lvls?, .var v1Name [] =>
            nameEq g rc.selfFn && nameEq v1Name rc.ihVar &&
            recLvlsMatch rc.selfLvlParams lvls? &&
            matchRecArgs rc.scrutName rc.recVar rc.allParams (collectV2App e).2
        | _, _, _ => false) ||
       (match e, v1 with
        | .app f u, .app f' u' =>
            !implicitGlobalHead ctx (.app f u) && !globalSpineAligned ctx (.app f u) (.app f' u') &&
              go ctx f f' && go ctx u u'
        | _, _ => false)) := by
  have h1 : checkV2AppSpine go ctx e v1 =
      (match collectV2App e with
       | (v2Head, v2Args) =>
           match checkV2GlobalSpine go ctx v2Head v2Args v1 with
           | true => true
           | false =>
               match checkV2RecSelfSpine ctx v2Head v2Args v1 with
               | true => true
               | false =>
                   match e, v1 with
                   | .app f u, .app f' u' =>
                       match implicitGlobalHeadFrom ctx v2Head with
                       | true => false
                       | false =>
                           match checkV2GlobalSpine (fun _ _ _ => true) ctx v2Head v2Args v1 with
                           | true => false
                           | false => match go ctx f f' with | true => go ctx u u' | false => false
                   | _, _ => false) := rfl
  rw [h1]
  cases hC2 : collectV2App e with
  | mk v2Head v2Args =>
      dsimp only
      rw [checkV2GlobalSpine_eq, checkV2RecSelfSpine_eq]
      cases (match v2Head with
        | .var g lvls? =>
            match collectSApp v1 with
            | (.var g' v1Lvls, v1Args) =>
                nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g && varVisibleUnqual ctx g &&
                lvlsMatch false (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) lvls? v1Lvls &&
                checkV2Args go ctx (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) v2Args v1Args
            | (.qvar m' g' v1Lvls, v1Args) =>
                nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g &&
                varResolvesToImport ctx m' g &&
                lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m' g) lvls? v1Lvls &&
                checkV2Args go ctx (lookupQualMetaModes ctx.metaEnv m' g) v2Args v1Args
            | _ => false
        | .qvar m g lvls? =>
            match collectSApp v1 with
            | (.qvar m' g' v1Lvls, v1Args) =>
                modNameEq m m' && nameEq g g' &&
                lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m g) lvls? v1Lvls &&
                checkV2Args go ctx (lookupQualMetaModes ctx.metaEnv m g) v2Args v1Args
            | _ => false
        | _ => false) <;> try rfl
      cases (match ctx.recCtx, v2Head, v1 with
        | some rc, .var g lvls?, .var v1Name [] =>
            nameEq g rc.selfFn && nameEq v1Name rc.ihVar &&
            recLvlsMatch rc.selfLvlParams lvls? &&
            memName rc.scrutName rc.expParams &&
            matchRecArgs rc.scrutName rc.recVar rc.expParams v2Args
        | some rc, .noImpVar g lvls?, .var v1Name [] =>
            nameEq g rc.selfFn && nameEq v1Name rc.ihVar &&
            recLvlsMatch rc.selfLvlParams lvls? &&
            matchRecArgs rc.scrutName rc.recVar rc.allParams v2Args
        | _, _, _ => false) <;> try rfl
      dsimp only [Bool.false_or]
      cases e <;> try rfl
      case app f u =>
        cases v1 <;> try rfl
        case app f' u' =>
          dsimp only
          have hImp : implicitGlobalHead ctx (.app f u) = implicitGlobalHeadFrom ctx v2Head := by
            have h0 : implicitGlobalHead ctx (.app f u) =
                (match collectV2App (.app f u) with | (hd, _) => implicitGlobalHeadFrom ctx hd) := rfl
            rw [h0, hC2]
          have hAl : globalSpineAligned ctx (.app f u) (.app f' u') =
              checkV2GlobalSpine (fun _ _ _ => true) ctx v2Head v2Args (.app f' u') := by
            have h0 : globalSpineAligned ctx (.app f u) (.app f' u') =
                checkV2GlobalSpine (fun _ _ _ => true) ctx (collectV2App (.app f u)).1
                  (collectV2App (.app f u)).2 (.app f' u') := rfl
            rw [h0, hC2]
          rw [hImp, hAl]
          cases implicitGlobalHeadFrom ctx v2Head <;>
            cases checkV2GlobalSpine (fun _ _ _ => true) ctx v2Head v2Args (.app f' u') <;>
            cases go ctx f f' <;> rfl


/-- Declarative single-step structure projection matching: `v1` is a visible qualified call
    `(pMod, pName)` applied to its declared implicit structure parameters and explicit receiver `recv`. -/
def ProjStepMatches (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (pMod : ModName) (pName : Name) (recv v1 : SExpr) : Prop :=
  (pMod = curMod ∨ pMod ∈ impMods) ∧
  ∃ sls args,
    collectSApp v1 = (.qvar pMod pName sls, args) ∧
    projStepArity? env pMod pName = some args.length ∧
    args.getLast? = some recv

/-- Declarative non-empty structure projection chain (innermost-first application order)
    relating receiver `recv` to `v1`. -/
inductive ProjChainMatches (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName) :
    List (ModName × Name) → SExpr → SExpr → Prop where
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
    imported module (`V2MetaEntry.isInstance`, ADR-19 rule 4), with binder modes `ms`, applied to
    `args`. -/
def InstAppMatches (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (ms : List BinderMode) (args : List SExpr) (v1 : SExpr) : Prop :=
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
      admitted fills at its instance binders (`V2InstArgs`). Nothing here says the fill is unique
      or of the slot's type: the kernel types every argument, so a projection or an instance that
      fills a slot whose type is a class is class-typed. -/
  inductive V2InstFill (ctx : ValCtx) : SExpr → Prop where
    | hyp {x} : memName x ctx.tctx = true → letNameMatchable ctx x = true →
        V2InstFill ctx (.var x [])
    | proj {pMod pName recv v1} :
        ProjStepMatches ctx.metaEnv ctx.curMod ctx.impMods pMod pName recv v1 →
        V2InstFill ctx recv → V2InstFill ctx v1
    /-- A declared instance applied to its arguments (ADR-19 rule 4, tiers 2 and 3). -/
    | inst {ms args v1} :
        InstAppMatches ctx.metaEnv ctx.curMod ctx.impMods ms args v1 →
        V2InstArgs ctx ms args → V2InstFill ctx v1

  /-- The arguments of a declared instance: one for each binder mode, which is implicit or
      instance; an implicit one is left to the kernel's typing, as `V2ArgsMatch.skipImp` leaves
      it, and an instance one is again an admitted fill. -/
  inductive V2InstArgs (ctx : ValCtx) : List BinderMode → List SExpr → Prop where
    | nil : V2InstArgs ctx [] []
    | imp {ms a args} : V2InstArgs ctx ms args → V2InstArgs ctx (.implicit :: ms) (a :: args)
    | inst {ms a args} :
        V2InstFill ctx a → V2InstArgs ctx ms args → V2InstArgs ctx (.inst :: ms) (a :: args)
end

theorem instArgsOk_sound {ctx : ValCtx} {chk : SExpr → Bool}
    (hchk : ∀ a, chk a = true → V2InstFill ctx a) :
    ∀ {ms args}, instArgsOk chk ms args = true → V2InstArgs ctx ms args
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

/-- `checkV2InstFill` admits only `V2InstFill` terms, at every fuel. -/
theorem checkV2InstFill_sound {ctx : ValCtx} :
    ∀ {fuel : Nat} {a : SExpr}, checkV2InstFill ctx fuel a = true → V2InstFill ctx a
  | 0, _, h => nomatch h
  | fuel + 1, a, h => by
      have hProj : ∀ (a : SExpr),
          (match peelProjStep ctx.metaEnv ctx.curMod ctx.impMods a with
           | some (_, _, recv) =>
               checkV2InstFillAux ctx.tctx ctx.letEnv ctx.metaEnv ctx.curMod ctx.impMods fuel recv
           | none =>
               match peelInstApp ctx.metaEnv ctx.curMod ctx.impMods a with
               | some (ms, args) =>
                   instArgsOk (checkV2InstFillAux ctx.tctx ctx.letEnv ctx.metaEnv ctx.curMod
                     ctx.impMods fuel) ms args
               | none => false) = true → V2InstFill ctx a := by
        intro a h
        cases hPeel : peelProjStep ctx.metaEnv ctx.curMod ctx.impMods a with
        | some r =>
            obtain ⟨pMod, pName, recv⟩ := r
            rw [hPeel] at h
            exact .proj (peelProjStep_sound hPeel) (checkV2InstFill_sound h)
        | none =>
            rw [hPeel] at h
            dsimp only at h
            cases hInst : peelInstApp ctx.metaEnv ctx.curMod ctx.impMods a with
            | none => rw [hInst] at h; cases h
            | some r =>
                obtain ⟨ms, args⟩ := r
                rw [hInst] at h
                exact .inst (peelInstApp_sound hInst)
                  (instArgsOk_sound (fun b hb => checkV2InstFill_sound hb) h)
      cases a with
      | var x lvls =>
          cases lvls with
          | nil =>
              have h' : (match memName x ctx.tctx with
                  | true => letNameMatchable ctx x
                  | false => false) = true := by
                have e : checkV2InstFill ctx (fuel + 1) (.var x []) =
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

/-! ## 3. Declarative Skeleton Correspondence (`V2Matches`, `V2DeclMatches`, `V2ModsMatch`) -/

mutual
  inductive V2MotiveMatch : ValCtx → Option (Name × V2Expr) → Name → SExpr → Prop where
    | none {ctx x C'} : V2MotiveMatch ctx none x C'
    | some {ctx x C C'} : V2Matches (ctx.bindVar x) C C' → V2MotiveMatch ctx (some (x, C)) x C'

  inductive V2OptMatch : ValCtx → Option V2Expr → SExpr → Prop where
    | none {ctx A'} : V2OptMatch ctx none A'
    | some {ctx A A'} : V2Matches ctx A A' → V2OptMatch ctx (some A) A'

  /-- Argument-spine matching allowing elaborator-filled slots **only** at `.implicit` positions,
      and at `.inst` positions with a fill `V2InstFill` admits. -/
  inductive V2ArgsMatch : ValCtx → List BinderMode → List V2Expr → List SExpr → Prop where
    | nil {ctx} : V2ArgsMatch ctx [] [] []
    | skipImp {ctx ms v2s a1 v1s} :
        V2ArgsMatch ctx ms v2s v1s → V2ArgsMatch ctx (.implicit :: ms) v2s (a1 :: v1s)
    | consExp {ctx ms a2 v2s a1 v1s} :
        V2Matches ctx a2 a1 → V2ArgsMatch ctx ms v2s v1s →
        V2ArgsMatch ctx (.explicit :: ms) (a2 :: v2s) (a1 :: v1s)
    | consExtra {ctx a2 v2s a1 v1s} :
        V2Matches ctx a2 a1 → V2ArgsMatch ctx [] v2s v1s →
        V2ArgsMatch ctx [] (a2 :: v2s) (a1 :: v1s)
    | dropTrailingModes {ctx ms} : V2ArgsMatch ctx ms [] []
    /-- An instance slot the author left out holds a fill `V2InstFill` admits. -/
    | fillInst {ctx ms v2s a1 v1s} :
        V2InstFill ctx a1 → V2ArgsMatch ctx ms v2s v1s →
        V2ArgsMatch ctx (.inst :: ms) v2s (a1 :: v1s)
    /-- An instance slot the author filled with `{{a2}}` holds what `a2` matches. -/
    | consInst {ctx ms a2 v2s a1 v1s} :
        V2Matches ctx a2 a1 → V2ArgsMatch ctx ms v2s v1s →
        V2ArgsMatch ctx (.inst :: ms) (.unOp .instArg a2 :: v2s) (a1 :: v1s)

  /-- Declarative structural correspondence between a `V2Expr` and canonical `V1` `SExpr`.
      Neither `.hole (some h)` nor `.byTactics _` has an introduction rule here. -/
  inductive V2Matches : ValCtx → V2Expr → SExpr → Prop where
    -- Tarski & bidirectional annotation wrappers
    | elWrap {ctx e v1} : V2Matches ctx e v1 → V2Matches ctx e (.el v1)
    | liftWrap {ctx e v1} : V2Matches ctx e v1 → V2Matches ctx e (.lift v1)
    | annWrap {ctx e v1 A} : V2Matches ctx e v1 → V2Matches ctx e (.ann v1 A)
    -- Author-written anonymous wildcard `_` (NEVER `.hole (some h)`)
    | wildcard {ctx v1} : V2Matches ctx (.hole none) v1
    -- Factored leaves & unary/binary ops
    | leaf {ctx k v1} : leafMatches k v1 = true → V2Matches ctx (.leaf k) v1
    | unOp {ctx op a v1 a'} : unOpUnwrap op v1 = some a' → V2Matches ctx a a' →
        V2Matches ctx (.unOp op a) v1
    | binOp {ctx op a b v1 a' b'} : binOpUnwrap op v1 = some (a', b') →
        V2Matches ctx a a' → V2Matches ctx b b' → V2Matches ctx (.binOp op a b) v1
    -- An annotated term applied to the implicit arguments its type's leading implicit binders
    -- ask for, as the elaborator inserts them (issue #236)
    | annImplicits {ctx a T v1 a' T' args} :
        collectSApp v1 = (.ann a' T', args) →
        args ≠ [] → args.length = leadingImplicits (extractRetModes T) →
        V2Matches ctx a a' → V2Matches ctx T T' →
        V2Matches ctx (.binOp .ann a T) v1
    -- Variables, explicit overrides, zeta-expanded lets, and implicit-slot global spines
    | varSame {ctx x lvls? v1Lvls} :
        nameMatchable ctx x = true →
        varVisibleUnqual ctx x = true →
        lvlsMatch (memName x ctx.tctx)
          (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs x) lvls? v1Lvls = true →
        V2Matches ctx (.var x lvls?) (.var x v1Lvls)
    | varQual {ctx m x lvls? v1Lvls} :
        memName x ctx.tctx = false →
        nameMatchable ctx x = true →
        varResolvesToImport ctx m x = true →
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m x) lvls? v1Lvls = true →
        V2Matches ctx (.var x lvls?) (.qvar m x v1Lvls)
    | qvarSame {ctx m x lvls? v1Lvls} :
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m x) lvls? v1Lvls = true →
        V2Matches ctx (.qvar m x lvls?) (.qvar m x v1Lvls)
    | noImpVarSame {ctx x lvls? v1Lvls} :
        nameMatchable ctx x = true →
        varVisibleUnqual ctx x = true →
        lvlsMatch (memName x ctx.tctx)
          (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs x) lvls? v1Lvls = true →
        V2Matches ctx (.noImpVar x lvls?) (.var x v1Lvls)
    | noImpVarQual {ctx m x lvls? v1Lvls} :
        memName x ctx.tctx = false →
        nameMatchable ctx x = true →
        varResolvesToImport ctx m x = true →
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m x) lvls? v1Lvls = true →
        V2Matches ctx (.noImpVar x lvls?) (.qvar m x v1Lvls)
    | noImpQVarSame {ctx m x lvls? v1Lvls} :
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m x) lvls? v1Lvls = true →
        V2Matches ctx (.noImpQVar m x lvls?) (.qvar m x v1Lvls)
    | letVarZeta {ctx x e rc? outerEnv v1} :
        lookupLet x ctx.letEnv = some (.zeta e rc?, outerEnv) →
        V2Matches { ctx with letEnv := boundSinceLet x ctx.letEnv ++ outerEnv, recCtx := rc? } e v1 →
        V2Matches ctx (.var x none) v1
    | globalApp {ctx g lvls? v1Lvls v2Expr v1Expr v2Args v1Args} :
        collectV2App v2Expr = (.var g lvls?, v2Args) →
        collectSApp v1Expr = (.var g v1Lvls, v1Args) →
        memName g ctx.tctx = false →
        nameMatchable ctx g = true →
        varVisibleUnqual ctx g = true →
        lvlsMatch false (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) lvls? v1Lvls = true →
        V2ArgsMatch ctx (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) v2Args v1Args →
        V2Matches ctx v2Expr v1Expr
    | globalAppQual {ctx m g lvls? v1Lvls v2Expr v1Expr v2Args v1Args} :
        collectV2App v2Expr = (.var g lvls?, v2Args) →
        collectSApp v1Expr = (.qvar m g v1Lvls, v1Args) →
        memName g ctx.tctx = false →
        nameMatchable ctx g = true →
        varResolvesToImport ctx m g = true →
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m g) lvls? v1Lvls = true →
        V2ArgsMatch ctx (lookupQualMetaModes ctx.metaEnv m g) v2Args v1Args →
        V2Matches ctx v2Expr v1Expr
    | qualGlobalApp {ctx m g lvls? v1Lvls v2Expr v1Expr v2Args v1Args} :
        collectV2App v2Expr = (.qvar m g lvls?, v2Args) →
        collectSApp v1Expr = (.qvar m g v1Lvls, v1Args) →
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m g) lvls? v1Lvls = true →
        V2ArgsMatch ctx (lookupQualMetaModes ctx.metaEnv m g) v2Args v1Args →
        V2Matches ctx v2Expr v1Expr
    /-- A method (ADR-19 rule 3, `docs/design/instance-args.md`): an unqualified `f` that no
        binder, `let` or global claims, and that exactly one visible structure `S` declares as a
        field (`resolveMethod`), is the projection `S_f` applied to `S`'s parameters, an instance
        slot for the receiver (`methodModes`) and the author's arguments. The `V1` spine reaches
        the receiver, so no author argument stands in the receiver's place. -/
    | methodApp {ctx f lvls? sMod sName n v1Lvls v2Expr v1Expr v2Args v1Args} :
        collectV2App v2Expr = (.var f lvls?, v2Args) →
        collectSApp v1Expr = (.qvar sMod (structProjName sName f) v1Lvls, v1Args) →
        memName f ctx.tctx = false →
        nameMatchable ctx f = true →
        noGlobalUnqual ctx f = true →
        resolveMethod ctx.metaEnv ctx.curMod ctx.impMods f = some (sMod, sName) →
        projStepArity? ctx.metaEnv sMod (structProjName sName f) = some (n + 1) →
        n + 1 ≤ v1Args.length →
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv sMod (structProjName sName f))
          lvls? v1Lvls = true →
        V2ArgsMatch ctx
          (methodModes n (lookupQualMetaModes ctx.metaEnv sMod (structProjName sName f)))
          v2Args v1Args →
        V2Matches ctx v2Expr v1Expr
    | noImpApp {ctx f u f' u'} : implicitGlobalHead ctx (.app f u) = false →
        V2Matches ctx f f' → V2Matches ctx u u' →
        V2Matches ctx (.app f u) (.app f' u')
    | recSelfCall {ctx rc v2Expr v2Args lvls?} :
        ctx.recCtx = some rc →
        recLvlsMatch rc.selfLvlParams lvls? = true →
        ((collectV2App v2Expr = (.var rc.selfFn lvls?, v2Args) ∧
            memName rc.scrutName rc.expParams = true ∧
            matchRecArgs rc.scrutName rc.recVar rc.expParams v2Args = true) ∨
         (collectV2App v2Expr = (.noImpVar rc.selfFn lvls?, v2Args) ∧
            matchRecArgs rc.scrutName rc.recVar rc.allParams v2Args = true)) →
        V2Matches ctx v2Expr (.var rc.ihVar [])
    -- Binders, arrows, products, paths & codes
    | pi {ctx m x A B A' B'} : V2Matches ctx A A' → V2Matches (ctx.bindVar x) B B' →
        V2Matches ctx (.pi m x A B) (.pi x A' B')
    | piCode {ctx m x A B a b} : V2Matches ctx A a → V2Matches (ctx.bindVar x) B b →
        V2Matches ctx (.pi m x A B) (.cPi x a b)
    | sigma {ctx x A B A' B'} : V2Matches ctx A A' → V2Matches (ctx.bindVar x) B B' →
        V2Matches ctx (.sigma x A B) (.sigma x A' B')
    | sigmaCode {ctx x A B a b} : V2Matches ctx A a → V2Matches (ctx.bindVar x) B b →
        V2Matches ctx (.sigma x A B) (.cSigma x a b)
    | pathP {ctx i A a0 a1 A' a0' a1'} :
        V2Matches (ctx.bindDim i) A A' → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.pathP i A a0 a1) (.pathP i A' a0' a1')
    | pathPCode {ctx i A a0 a1 a a0' a1'} :
        V2Matches (ctx.bindDim i) A a → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.pathP i A a0 a1) (.cPathP i a a0' a1')
    | cPi {ctx x a b a' b'} : V2Matches ctx a a' → V2Matches (ctx.bindVar x) b b' →
        V2Matches ctx (.cPi x a b) (.cPi x a' b')
    | cSigma {ctx x a b a' b'} : V2Matches ctx a a' → V2Matches (ctx.bindVar x) b b' →
        V2Matches ctx (.cSigma x a b) (.cSigma x a' b')
    | cPathP {ctx i a a0 a1 a' a0' a1'} :
        V2Matches (ctx.bindDim i) a a' → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.cPathP i a a0 a1) (.cPathP i a' a0' a1')
    | id {ctx A a0 a1 A' a0' a1'} :
        V2Matches ctx A A' → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.id A a0 a1) (.id A' a0' a1')
    | idCode {ctx A a0 a1 a a0' a1'} :
        V2Matches ctx A a → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.id A a0 a1) (.cId a a0' a1')
    | cId {ctx a a0 a1 a' a0' a1'} :
        V2Matches ctx a a' → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.cId a a0 a1) (.cId a' a0' a1')
    | quot {ctx A x y R A' R'} :
        V2Matches ctx A A' → V2Matches ((ctx.bindVar x).bindVar y) R R' →
        V2Matches ctx (.quot A x y R) (.quot A' x y R')
    | quotCode {ctx A x y R a r} :
        V2Matches ctx A a → V2Matches ((ctx.bindVar x).bindVar y) R r →
        V2Matches ctx (.quot A x y R) (.cQuot a x y r)
    | cQuot {ctx a x y r a' r'} :
        V2Matches ctx a a' → V2Matches ((ctx.bindVar x).bindVar y) r r' →
        V2Matches ctx (.cQuot a x y r) (.cQuot a' x y r')
    | quotEq {ctx a0 a1 rel r a0' a1' rel'} :
        V2Matches ctx a0 a0' → V2Matches ctx a1 a1' → V2Matches ctx rel rel' →
        V2Matches ctx (.quotEq a0 a1 rel r) (.quotEq a0' a1' rel' r)
    | quotTrunc {ctx x y p q r s x' y' p' q'} :
        V2Matches ctx x x' → V2Matches ctx y y' → V2Matches ctx p p' → V2Matches ctx q q' →
        V2Matches ctx (.quotTrunc x y p q r s) (.quotTrunc x' y' p' q' r s)
    | pushout {ctx A B C f g A' B' C' f' g'} :
        V2Matches ctx A A' → V2Matches ctx B B' → V2Matches ctx C C' →
        V2Matches ctx f f' → V2Matches ctx g g' →
        V2Matches ctx (.pushout A B C f g) (.pushout A' B' C' f' g')
    | pushoutCode {ctx A B C f g a b c f' g'} :
        V2Matches ctx A a → V2Matches ctx B b → V2Matches ctx C c →
        V2Matches ctx f f' → V2Matches ctx g g' →
        V2Matches ctx (.pushout A B C f g) (.cPushout a b c f' g')
    | cPushout {ctx a b c f g a' b' c' f' g'} :
        V2Matches ctx a a' → V2Matches ctx b b' → V2Matches ctx c c' →
        V2Matches ctx f f' → V2Matches ctx g g' →
        V2Matches ctx (.cPushout a b c f g) (.cPushout a' b' c' f' g')
    | glueP {ctx f? g? c r f' g' c'} :
        V2OptMatch ctx f? f' → V2OptMatch ctx g? g' → V2Matches ctx c c' →
        V2Matches ctx (.glueP f? g? c r) (.glueP f' g' c' r)
    | arrow {ctx A B x A' B'} :
        varNotFreeIn x B' = true → V2Matches ctx A A' → V2Matches ctx B B' →
        V2Matches ctx (.arrow A B) (.pi x A' B')
    | arrowCode {ctx A B x a b} :
        varNotFreeIn x b = true → V2Matches ctx A a → V2Matches ctx B b →
        V2Matches ctx (.arrow A B) (.cPi x a b)
    | prod {ctx A B x A' B'} :
        varNotFreeIn x B' = true → V2Matches ctx A A' → V2Matches ctx B B' →
        V2Matches ctx (.prod A B) (.sigma x A' B')
    | prodCode {ctx A B x a b} :
        varNotFreeIn x b = true → V2Matches ctx A a → V2Matches ctx B b →
        V2Matches ctx (.prod A B) (.cSigma x a b)
    | path {ctx i A a0 a1 A' a0' a1'} :
        dimNotFreeIn i A' = true → V2Matches ctx A A' → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.path A a0 a1) (.pathP i A' a0' a1')
    | pathCode {ctx i A a0 a1 a a0' a1'} :
        dimNotFreeIn i a = true → V2Matches ctx A a → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.path A a0 a1) (.cPathP i a a0' a1')
    | eqPath {ctx i A' a0 a1 a0' a1'} :
        dimNotFreeIn i A' = true → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.eqPath a0 a1) (.pathP i A' a0' a1')
    | eqPathCode {ctx i a a0 a1 a0' a1'} :
        dimNotFreeIn i a = true → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.eqPath a0 a1) (.cPathP i a a0' a1')
    | lam {ctx x A? body A' body'} :
        V2OptMatch ctx A? A' → V2Matches (ctx.bindVar x) body body' →
        V2Matches ctx (.lam x A? body) (.lam x A' body')
    | lamWild {ctx x' A? body A' body'} :
        v2VarFree x' body = false →
        letEnvVarFree x' ctx.letEnv = false →
        V2OptMatch ctx A? A' → V2Matches (ctx.bindVar x') body body' →
        V2Matches ctx (.lam ['_'] A? body) (.lam x' A' body')
    | plam {ctx i t t'} : V2Matches (ctx.bindDim i) t t' → V2Matches ctx (.plam i t) (.plam i t')
    -- Cubical operations & Glue
    | split {ctx φ φ' t ψ ψ' u t' u'} :
        scofAlphaEq [] φ φ' = true → scofAlphaEq [] ψ ψ' = true →
        V2Matches ctx t t' → V2Matches ctx u u' →
        V2Matches ctx (.split φ t ψ u) (.split φ' t' ψ' u')
    | glue {ctx φ φ' T e B T' e' B'} :
        scofAlphaEq [] φ φ' = true →
        V2Matches ctx T T' → V2Matches ctx e e' → V2Matches ctx B B' →
        V2Matches ctx (.glue φ T e B) (.glue φ' T' e' B')
    | cGlue {ctx φ φ' t e b t' e' b'} :
        scofAlphaEq [] φ φ' = true →
        V2Matches ctx t t' → V2Matches ctx e e' → V2Matches ctx b b' →
        V2Matches ctx (.cGlue φ t e b) (.cGlue φ' t' e' b')
    | glueTm {ctx φ φ' T e t B a T' e' t' B' a'} :
        scofAlphaEq [] φ φ' = true →
        V2Matches ctx T T' → V2Matches ctx e e' → V2Matches ctx t t' →
        V2Matches ctx B B' → V2Matches ctx a a' →
        V2Matches ctx (.glueTm φ T e t B a) (.glueTm φ' T' e' t' B' a')
    | unglue {ctx φ φ' e B g e' B' g'} :
        scofAlphaEq [] φ φ' = true →
        V2Matches ctx e e' → V2Matches ctx B B' → V2Matches ctx g g' →
        V2Matches ctx (.unglue φ e B g) (.unglue φ' e' B' g')
    | com {ctx i A r r' φ φ' j t b A' t' b'} :
        scofAlphaEq [] φ φ' = true →
        V2Matches (ctx.bindDim i) A A' → V2Matches (ctx.bindDim j) t t' → V2Matches ctx b b' →
        V2Matches ctx (.com i A r r' φ j t b) (.com i A' r r' φ' j t' b')
    | fhcom {ctx A r r' φ φ' j t b A' t' b'} :
        scofAlphaEq [] φ φ' = true →
        V2Matches ctx A A' → V2Matches (ctx.bindDim j) t t' → V2Matches ctx b b' →
        V2Matches ctx (.fhcom A r r' φ j t b) (.fhcom A' r r' φ' j t' b')
    | coe {ctx i A r r' b A' b'} :
        V2Matches (ctx.bindDim i) A A' → V2Matches ctx b b' →
        V2Matches ctx (.coe i A r r' b) (.coe i A' r r' b')
    | coeSusp {ctx i A r r' b A' b'} :
        V2Matches (ctx.bindDim i) A A' → V2Matches ctx b b' →
        V2Matches ctx (.coeSusp i A r r' b) (.coeSusp i A' r r' b')
    | coeTrunc {ctx i A r r' b A' b'} :
        V2Matches (ctx.bindDim i) A A' → V2Matches ctx b b' →
        V2Matches ctx (.coeTrunc i A r r' b) (.coeTrunc i A' r r' b')
    | coeId {ctx i A a0 a1 r r' b A' a0' a1' b'} :
        V2Matches (ctx.bindDim i) A A' → V2Matches (ctx.bindDim i) a0 a0' →
        V2Matches (ctx.bindDim i) a1 a1' → V2Matches ctx b b' →
        V2Matches ctx (.coeId i A a0 a1 r r' b) (.coeId i A' a0' a1' r r' b')
    | coeQuot {ctx i A x y R r r' b A' R' b'} :
        V2Matches (ctx.bindDim i) A A' →
        V2Matches (((ctx.bindDim i).bindVar x).bindVar y) R R' →
        V2Matches ctx b b' →
        V2Matches ctx (.coeQuot i A x y R r r' b) (.coeQuot i A' x y R' r r' b')
    | coePushout {ctx i A B C f g r r' b A' B' C' f' g' b'} :
        V2Matches (ctx.bindDim i) A A' → V2Matches (ctx.bindDim i) B B' →
        V2Matches (ctx.bindDim i) C C' → V2Matches (ctx.bindDim i) f f' →
        V2Matches (ctx.bindDim i) g g' → V2Matches ctx b b' →
        V2Matches ctx (.coePushout i A B C f g r r' b) (.coePushout i A' B' C' f' g' r r' b')
    | hcom {ctx A r r' φ φ' j t b A' t' b'} :
        scofAlphaEq [] φ φ' = true →
        V2Matches ctx A A' → V2Matches (ctx.bindDim j) t t' → V2Matches ctx b b' →
        V2Matches ctx (.hcom A r r' φ j t b) (.hcom A' r r' φ' j t' b')
    -- Core eliminators
    | emptyRec {ctx m? t x C' t'} : V2MotiveMatch ctx m? x C' → V2Matches ctx t t' →
        V2Matches ctx (.emptyRec m? t) (.emptyRec x C' t')
    | boolRec {ctx m? t u0 u1 x C' t' u0' u1'} : V2MotiveMatch ctx m? x C' →
        V2Matches ctx t t' → V2Matches ctx u0 u0' → V2Matches ctx u1 u1' →
        V2Matches ctx (.boolRec m? t u0 u1) (.boolRec x C' t' u0' u1')
    | natRec {ctx m? z k r s t x C' z' s' t'} : V2MotiveMatch ctx m? x C' →
        V2Matches ctx z z' → V2Matches ((ctx.bindVar k).bindVar r) s s' → V2Matches ctx t t' →
        V2Matches ctx (.natRec m? z k r s t) (.natRec x C' z' k r s' t')
    | sumRec {ctx m? a u b v t x C' u' v' t'} : V2MotiveMatch ctx m? x C' →
        V2Matches (ctx.bindVar a) u u' → V2Matches (ctx.bindVar b) v v' → V2Matches ctx t t' →
        V2Matches ctx (.sumRec m? a u b v t) (.sumRec x C' a u' b v' t')
    | listRec {ctx m? z h t r c xs x C' z' c' xs'} : V2MotiveMatch ctx m? x C' →
        V2Matches ctx z z' → V2Matches (((ctx.bindVar h).bindVar t).bindVar r) c c' →
        V2Matches ctx xs xs' → V2Matches ctx (.listRec m? z h t r c xs) (.listRec x C' z' h t r c' xs')
    | s1Rec {ctx m? b i l sc x C' b' l' sc'} : V2MotiveMatch ctx m? x C' →
        V2Matches ctx b b' → V2Matches (ctx.bindDim i) l l' → V2Matches ctx sc sc' →
        V2Matches ctx (.s1Rec m? b i l sc) (.s1Rec x C' b' i l' sc')
    | suspRec {ctx m? nT sT a i m sc x C' nT' sT' m' sc'} : V2MotiveMatch ctx m? x C' →
        V2Matches ctx nT nT' → V2Matches ctx sT sT' → V2Matches ((ctx.bindVar a).bindDim i) m m' →
        V2Matches ctx sc sc' →
        V2Matches ctx (.suspRec m? nT sT a i m sc) (.suspRec x C' nT' sT' a i m' sc')
    | truncRec {ctx m? a f sq sc x C' f' sq' sc'} : V2MotiveMatch ctx m? x C' →
        V2Matches (ctx.bindVar a) f f' → V2Matches ctx sq sq' → V2Matches ctx sc sc' →
        V2Matches ctx (.truncRec m? a f sq sc) (.truncRec x C' a f' sq' sc')
    | idRec {ctx y p C A a0 d e C' A' a0' d' e'} :
        V2Matches ((ctx.bindVar y).bindVar p) C C' →
        V2Matches ctx A A' → V2Matches ctx a0 a0' → V2Matches ctx d d' → V2Matches ctx e e' →
        V2Matches ctx (.idRec y p C A a0 d e) (.idRec y p C' A' a0' d' e')
    | quotRec {ctx m? a f eq tr sc x C' f' eq' tr' sc'} : V2MotiveMatch ctx m? x C' →
        V2Matches (ctx.bindVar a) f f' → V2Matches ctx eq eq' → V2Matches ctx tr tr' →
        V2Matches ctx sc sc' →
        V2Matches ctx (.quotRec m? a f eq tr sc) (.quotRec x C' a f' eq' tr' sc')
    | pushoutRec {ctx m? a fl b fr c i fg sc x M' fl' fr' fg' sc'} :
        V2MotiveMatch ctx m? x M' →
        V2Matches (ctx.bindVar a) fl fl' → V2Matches (ctx.bindVar b) fr fr' →
        V2Matches ((ctx.bindVar c).bindDim i) fg fg' → V2Matches ctx sc sc' →
        V2Matches ctx (.pushoutRec m? a fl b fr c i fg sc) (.pushoutRec x M' a fl' b fr' c i fg' sc')
    -- Named structure `.field` projection (`M10.3`)
    | proj {ctx e field sMod sName chain recv v1} :
        resolveStructField ctx.metaEnv ctx.curMod ctx.impMods sMod sName field = .ok chain →
        ProjChainMatches ctx.metaEnv ctx.curMod ctx.impMods chain recv v1 →
        V2Matches ctx e recv →
        V2Matches ctx (.proj e field) v1
    -- Dual `let` & surface `match`
    | letBeta {ctx x ty? e body A' body' e'} :
        V2OptMatch ctx ty? A' → V2Matches ctx e e' → V2Matches (ctx.bindVar x) body body' →
        V2Matches ctx (.letIn x ty? e body) (.app (.lam x A' body') e')
    | letBetaAnn {ctx x ty? e body A' body' B' e'} :
        V2OptMatch ctx ty? A' → V2Matches ctx e e' → V2Matches (ctx.bindVar x) body body' →
        V2Matches ctx (.letIn x ty? e body) (.app (.ann (.lam x A' body') B') e')
    | letZeta {ctx x ty? e body v1} :
        v2VarFree x body = true →
        V2Matches (ctx.bindLet x (match ty? with | some T => .binOp .ann e T | none => e)) body v1 →
        V2Matches ctx (.letIn x ty? e body) v1
    | matchEmpty {ctx sc m? x C' sc'} : V2MotiveMatch ctx m? x C' → V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? []) (.emptyRec x C' sc')
    | matchBool {ctx sc m? u0 u1 x C' sc' u0' u1'} : V2MotiveMatch ctx m? x C' →
        V2Matches ctx sc sc' → V2Matches ctx u0 u0' → V2Matches ctx u1 u1' →
        V2Matches ctx (.matchExpr sc m? [(.pTrue, u0), (.pFalse, u1)]) (.boolRec x C' sc' u0' u1')
    | matchNat {ctx sc m? z k s x C' z' r s' sc'} :
        v2VarFree r s = false →
        V2MotiveMatch ctx m? x C' → V2Matches ctx z z' →
        V2Matches ((ctx.bindVar k).bindRecHyp r) s s' →
        V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? [(.pZero, z), (.pSucc k, s)]) (.natRec x C' z' k r s' sc')
    | matchSum {ctx sc m? a u b v x C' u' v' sc'} : V2MotiveMatch ctx m? x C' →
        V2Matches (ctx.bindVar a) u u' → V2Matches (ctx.bindVar b) v v' → V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? [(.pInl a, u), (.pInr b, v)]) (.sumRec x C' a u' b v' sc')
    | matchList {ctx sc m? z h t c x C' z' r c' sc'} :
        v2VarFree r c = false →
        V2MotiveMatch ctx m? x C' → V2Matches ctx z z' →
        V2Matches (((ctx.bindVar h).bindVar t).bindRecHyp r) c c' →
        V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? [(.pNil, z), (.pCons h t, c)]) (.listRec x C' z' h t r c' sc')
    | matchS1 {ctx sc m? b i l x C' b' l' sc'} : V2MotiveMatch ctx m? x C' →
        V2Matches ctx b b' → V2Matches (ctx.bindDim i) l l' → V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? [(.pBase, b), (.pLoop i, l)]) (.s1Rec x C' b' i l' sc')
    | matchSusp {ctx sc m? nT sT a i m x C' nT' sT' m' sc'} : V2MotiveMatch ctx m? x C' →
        V2Matches ctx nT nT' → V2Matches ctx sT sT' → V2Matches ((ctx.bindVar a).bindDim i) m m' →
        V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? [(.pNorth, nT), (.pSouth, sT), (.pMerid a i, m)])
          (.suspRec x C' nT' sT' a i m' sc')
    | matchTrunc {ctx sc m? a f sq x C' f' sq' sc'} : V2MotiveMatch ctx m? x C' →
        V2Matches (ctx.bindVar a) f f' → V2Matches ctx sq sq' → V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? [(.pInTrunc a, f), (.pSquash, sq)])
          (.truncRec x C' a f' sq' sc')
end

inductive V2ParamsTyMatch : ValCtx → List V2Param → V2Expr → SExpr → Prop where
  | nil {ctx retTy v1Ty} : V2Matches ctx retTy v1Ty → V2ParamsTyMatch ctx [] retTy v1Ty
  | cons {ctx p ps retTy A' B'} :
      V2Matches ctx p.ty A' → V2ParamsTyMatch (ctx.bindParam p.name) ps retTy B' →
      V2ParamsTyMatch ctx (p :: ps) retTy (.pi p.name A' B')

/-- The effective RHS expression of a `let x (: T)? := eVal in ...` binding. -/

inductive V2SuffixPiMatch : ValCtx → List V2Param → V2Expr → SExpr → Prop where
  | nil {ctx body v1Body} :
      V2Matches ctx body v1Body →
      V2SuffixPiMatch ctx [] body v1Body
  | cons {ctx p ps body A' body'} :
      V2SuffixPiMatch (ctx.bindVar p.name) ps body body' →
      V2SuffixPiMatch ctx (p :: ps) body (.pi p.name A' body')

/-- Motive match when trailing parameters `ps` are generalized into the recursor motive (`D15`). -/
inductive V2SuffixMotiveMatch : ValCtx → List V2Param → Option (Name × V2Expr) → Name → SExpr → Prop where
  | none {ctx ps x C'} : V2SuffixMotiveMatch ctx ps none x C'
  | some {ctx ps x C C'} :
      memName x (ps.map (·.name)) = false →
      V2SuffixPiMatch (ctx.bindVar x) ps C C' →
      V2SuffixMotiveMatch ctx ps (some (x, C)) x C'

/-- Branch lambda match for trailing parameters generalized into `natRec`/`listRec` (`D15`, issue #5):
    each trailing parameter `p ∈ ps` is bound inside both branches with its exact author name. -/
inductive V2SuffixLamMatch : ValCtx → List V2Param → V2Expr → SExpr → Prop where
  | nil {ctx body v1Body} :
      V2Matches ctx body v1Body →
      V2SuffixLamMatch ctx [] body v1Body
  | cons {ctx p ps body A' body'} :
      V2SuffixLamMatch (ctx.bindVar p.name) ps body body' →
      V2SuffixLamMatch ctx (p :: ps) body (.lam p.name A' body')

/-- Prefix parameter names obtained by removing generalized trailing parameters `suf`. -/

inductive V2ParamsBodyMatch : ValCtx → Option SelfDeclInfo → List V2Param → V2Expr → SExpr → Prop where
  | nil {ctx sd? body v1Body} :
      V2Matches ctx body v1Body →
      V2ParamsBodyMatch ctx sd? [] body v1Body
  | nilElWrap {ctx sd? ps body v1Body} :
      V2ParamsBodyMatch ctx sd? ps body v1Body →
      V2ParamsBodyMatch ctx sd? ps body (.el v1Body)
  | nilLiftWrap {ctx sd? ps body v1Body} :
      V2ParamsBodyMatch ctx sd? ps body v1Body →
      V2ParamsBodyMatch ctx sd? ps body (.lift v1Body)
  | nilAnnWrap {ctx sd? ps body v1Body A} :
      V2ParamsBodyMatch ctx sd? ps body v1Body →
      V2ParamsBodyMatch ctx sd? ps body (.ann v1Body A)
  | nilLetZeta {ctx sd x ty? eVal body v1Body} :
      nameEq x sd.selfFn = false →
      memName x sd.allParams = false →
      v2VarFree x body = true →
      V2ParamsBodyMatch
        (ctx.bindLet x (letRhsExpr ty? eVal))
        (some { sd with outerLetRhs := letRhsExpr ty? eVal :: sd.outerLetRhs })
        [] body v1Body →
      V2ParamsBodyMatch ctx (some sd) [] (.letIn x ty? eVal body) v1Body
  | nilLetBeta {ctx sd x ty? eVal body A' body' eVal'} :
      nameEq x sd.selfFn = false →
      memName x sd.allParams = false →
      V2OptMatch ctx ty? A' →
      V2Matches ctx eVal eVal' →
      V2ParamsBodyMatch (ctx.bindVar x)
        (some { sd with outerLetRhs := letRhsExpr ty? eVal :: sd.outerLetRhs })
        [] body body' →
      V2ParamsBodyMatch ctx (some sd) [] (.letIn x ty? eVal body) (.app (.lam x A' body') eVal')
  | nilLetBetaAnn {ctx sd x ty? eVal body A' B' body' eVal'} :
      nameEq x sd.selfFn = false →
      memName x sd.allParams = false →
      V2OptMatch ctx ty? A' →
      V2Matches ctx eVal eVal' →
      V2ParamsBodyMatch (ctx.bindVar x)
        (some { sd with outerLetRhs := letRhsExpr ty? eVal :: sd.outerLetRhs })
        [] body body' →
      V2ParamsBodyMatch ctx (some sd) [] (.letIn x ty? eVal body) (.app (.ann (.lam x A' body') B') eVal')
  | nilNatRec {ctx sd scrutName m? z k s x C' z' r s' sc'} :
      memName scrutName sd.allParams = true →
      nameEq scrutName sd.selfFn = false →
      recBindersSafe sd scrutName [k] r = true →
      v2VarFree r s = false →
      v2MotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [k] s = true →
      sd.outerLetRhs.all (fun e => !v2VarFree scrutName e) = true →
      V2MotiveMatch ctx m? x C' →
      V2Matches (ctx.bindScrut scrutName [] (.leaf .zero)) z z' →
      V2Matches ((((ctx.bindVar k).bindRecHyp r).bindScrut scrutName [k] (natStepScrut k)).withRec
        (some ⟨sd.selfFn, sd.selfLvlParams, sd.expParams, sd.allParams, scrutName, k, r⟩)) s s' →
      V2Matches ctx (.var scrutName none) sc' →
      V2ParamsBodyMatch ctx (some sd) []
        (.matchExpr (.var scrutName none) m? [(.pZero, z), (.pSucc k, s)])
        (.natRec x C' z' k r s' sc')
  | nilListRec {ctx sd scrutName m? z h t c x C' z' r c' sc'} :
      memName scrutName sd.allParams = true →
      nameEq scrutName sd.selfFn = false →
      recBindersSafe sd scrutName [h, t] r = true →
      v2VarFree r c = false →
      v2MotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [h, t] c = true →
      sd.outerLetRhs.all (fun e => !v2VarFree scrutName e) = true →
      V2MotiveMatch ctx m? x C' →
      V2Matches (ctx.bindScrut scrutName [] (.leaf .nil)) z z' →
      V2Matches (((((ctx.bindVar h).bindVar t).bindRecHyp r).bindScrut scrutName [h, t]
          (listStepScrut h t)).withRec
        (some ⟨sd.selfFn, sd.selfLvlParams, sd.expParams, sd.allParams, scrutName, t, r⟩)) c c' →
      V2Matches ctx (.var scrutName none) sc' →
      V2ParamsBodyMatch ctx (some sd) []
        (.matchExpr (.var scrutName none) m? [(.pNil, z), (.pCons h t, c)])
        (.listRec x C' z' h t r c' sc')
  | sufNatRec {ctx sd q qs scrutName m? z k s x C' z' r s' sc'} :
      (q :: qs).all (fun p => p.mode == .explicit) = true →
      memName scrutName (sufPreNames sd.allParams (q :: qs)) = true →
      nameEq scrutName sd.selfFn = false →
      recBindersSafe sd scrutName [k] r = true →
      v2VarFree r s = false →
      v2MotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [k] s = true →
      sd.outerLetRhs.all (fun e => !v2VarFree scrutName e) = true →
      V2SuffixMotiveMatch ctx (q :: qs) m? x C' →
      V2SuffixLamMatch (ctx.bindScrut scrutName [] (.leaf .zero)) (q :: qs) z z' →
      V2SuffixLamMatch ((((ctx.bindVar k).bindRecHyp r).bindScrut scrutName [k] (natStepScrut k)).withRec
        (some ⟨sd.selfFn, sd.selfLvlParams, sufPreNames sd.expParams (q :: qs),
               sufPreNames sd.allParams (q :: qs), scrutName, k, r⟩)) (q :: qs) s s' →
      V2Matches ctx (.var scrutName none) sc' →
      V2ParamsBodyMatch ctx (some sd) (q :: qs)
        (.matchExpr (.var scrutName none) m? [(.pZero, z), (.pSucc k, s)])
        (.natRec x C' z' k r s' sc')
  | sufListRec {ctx sd q qs scrutName m? z h t c x C' z' r c' sc'} :
      (q :: qs).all (fun p => p.mode == .explicit) = true →
      memName scrutName (sufPreNames sd.allParams (q :: qs)) = true →
      nameEq scrutName sd.selfFn = false →
      recBindersSafe sd scrutName [h, t] r = true →
      v2VarFree r c = false →
      v2MotiveVarFree scrutName m? = false →
      scrutBindersOk scrutName [h, t] c = true →
      sd.outerLetRhs.all (fun e => !v2VarFree scrutName e) = true →
      V2SuffixMotiveMatch ctx (q :: qs) m? x C' →
      V2SuffixLamMatch (ctx.bindScrut scrutName [] (.leaf .nil)) (q :: qs) z z' →
      V2SuffixLamMatch (((((ctx.bindVar h).bindVar t).bindRecHyp r).bindScrut scrutName [h, t]
          (listStepScrut h t)).withRec
        (some ⟨sd.selfFn, sd.selfLvlParams, sufPreNames sd.expParams (q :: qs),
               sufPreNames sd.allParams (q :: qs), scrutName, t, r⟩)) (q :: qs) c c' →
      V2Matches ctx (.var scrutName none) sc' →
      V2ParamsBodyMatch ctx (some sd) (q :: qs)
        (.matchExpr (.var scrutName none) m? [(.pNil, z), (.pCons h t, c)])
        (.listRec x C' z' h t r c' sc')
  | cons {ctx sd? p ps body A' body'} :
      V2Matches ctx p.ty A' → V2ParamsBodyMatch (ctx.bindParam p.name) sd? ps body body' →
      V2ParamsBodyMatch ctx sd? (p :: ps) body (.lam p.name A' body')

def V2DeclMatches (env : V2MetaEnv) (curMod : ModName) (impSpecs : List V2ImportSpec)
    (d2 : V2Decl) (d1 : SDecl) : Prop :=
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
  V2ParamsTyMatch tyCtx d2.params d2.retTy d1.ty ∧
  match d2.kind with
  | .axiomDecl => d2.body = none ∧ d1.body = none
  | .defDecl =>
      ∃ b2 b1, d2.body = some b2 ∧ d1.body = some b1 ∧
        b2.isByTactics = false ∧ V2ParamsBodyMatch tyCtx selfDecl? d2.params b2 b1
  | .opaqueDecl | .theoremDecl =>
      ∃ _b2 _b1, d2.body = some _b2 ∧ d1.body = some _b1

inductive V2DeclsMatch (curMod : ModName) (impSpecs : List V2ImportSpec) :
    V2MetaEnv → List V2Decl → List SDecl → V2MetaEnv → Prop where
  | nil {env} : V2DeclsMatch curMod impSpecs env [] [] env
  | cons {env env' d2 d1 ds2 ds1} :
      V2DeclMatches env curMod impSpecs d2 d1 →
      V2DeclsMatch curMod impSpecs
        ({ mod := curMod, name := d2.name, modes := declModes d2,
           levelArity := d2.levelParams.length,
           structMeta? := d2.structMeta?.map (resolveStructMetaParentsSpecs env curMod impSpecs), isInstance := d2.isInstance } :: env)
        ds2 ds1 env' →
      V2DeclsMatch curMod impSpecs env (d2 :: ds2) (d1 :: ds1) env'

def V2ModMatches (env : V2MetaEnv) (m2 : V2Module) (m1 : SModule) (env' : V2MetaEnv) : Prop :=
  m2.name = m1.name ∧ m2.imports = m1.imports ∧
  V2DeclsMatch m2.name m2.effectiveImportSpecs env m2.decls m1.decls env'

inductive V2ModsMatch : V2MetaEnv → List V2Module → List SModule → V2MetaEnv → Prop where
  | nil {env} : V2ModsMatch env [] [] env
  | cons {env env1 env2 m2 m1 ms2 ms1} :
      V2ModMatches env m2 m1 env1 →
      V2ModsMatch env1 ms2 ms1 env2 →
      V2ModsMatch env (m2 :: ms2) (m1 :: ms1) env2

/-! ## 4. Total Factored Executable Validator & Soundness Proofs (`[propext]`) -/


theorem checkMotive_sound {chk : ValCtx → V2Expr → SExpr → Bool}
    (hchk : ∀ ctx e v1, chk ctx e v1 = true → V2Matches ctx e v1)
    {ctx m? x C'} (h : checkMotive chk ctx m? x C' = true) : V2MotiveMatch ctx m? x C' := by
  cases m? with
  | none => exact .none
  | some p =>
      rcases p with ⟨mx, C⟩
      simp only [checkMotive, Bool.and_eq_true] at h
      have hx := nameEq_true_iff.mp h.1; subst hx
      exact .some (hchk _ _ _ h.2)


theorem checkOpt_sound {chk : ValCtx → V2Expr → SExpr → Bool}
    (hchk : ∀ ctx e v1, chk ctx e v1 = true → V2Matches ctx e v1)
    {ctx a? A'} (h : checkOpt chk ctx a? A' = true) : V2OptMatch ctx a? A' := by
  cases a? with
  | none => exact .none
  | some A => exact .some (hchk _ _ _ h)


theorem splitInstArg_eq_some {v2s : List V2Expr} {a2 : V2Expr} {rest : List V2Expr}
    (h : splitInstArg v2s = some (a2, rest)) : v2s = .unOp .instArg a2 :: rest := by
  match v2s, h with
  | .unOp .instArg a :: r, h =>
      have h' : some (a, r) = some (a2, rest) := h
      cases h'
      rfl

theorem checkV2Args_sound {chk : ValCtx → V2Expr → SExpr → Bool}
    (hchk : ∀ ctx e v1, chk ctx e v1 = true → V2Matches ctx e v1) {ctx : ValCtx} :
    ∀ {ms v2s v1s}, checkV2Args chk ctx ms v2s v1s = true → V2ArgsMatch ctx ms v2s v1s
  | [], [], [], _ => .nil
  | .implicit :: ms, v2s, _ :: v1s, h => .skipImp (checkV2Args_sound hchk h)
  | .explicit :: ms, a2 :: v2s, a1 :: v1s, h => by
      simp only [checkV2Args_consExp, Bool.and_eq_true] at h
      exact .consExp (hchk _ _ _ h.1) (checkV2Args_sound hchk h.2)
  | [], a2 :: v2s, a1 :: v1s, h => by
      simp only [checkV2Args_consExtra, Bool.and_eq_true] at h
      exact .consExtra (hchk _ _ _ h.1) (checkV2Args_sound hchk h.2)
  | .inst :: ms, v2s, a1 :: v1s, h => by
      have h1 : checkV2Args chk ctx (.inst :: ms) v2s (a1 :: v1s) =
          (match splitInstArg v2s with
           | some (a2, v2s') =>
               match chk ctx a2 a1 with
               | true => checkV2Args chk ctx ms v2s' v1s
               | false => false
           | none =>
               match checkV2InstFill ctx instFillFuel a1 with
               | true => checkV2Args chk ctx ms v2s v1s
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
              exact .consInst (hchk _ _ _ hA) (checkV2Args_sound hchk h)
          | false => rw [hA] at h; cases h
      | none =>
          rw [hSplit] at h
          dsimp only at h
          cases hF : checkV2InstFill ctx instFillFuel a1 with
          | true =>
              rw [hF] at h
              exact .fillInst (checkV2InstFill_sound hF) (checkV2Args_sound hchk h)
          | false => rw [hF] at h; cases h
  | _ :: _, [], [], _ => .dropTrailingModes
  | .implicit :: _, _ :: _, [], h | .explicit :: _, [], _ :: _, h
  | .explicit :: _, _ :: _, [], h | [], [], _ :: _, h | [], _ :: _, [], h
  | .inst :: _, _ :: _, [], h => by cases h


private theorem checkV2ProjLoop_sound {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → V2Matches ctx e v1)
    {ctx : ValCtx} {e : V2Expr} {field : Name} {v1 : SExpr} :
    ∀ {fuel : Nat} {accChain : List (ModName × Name)} {cur : SExpr},
      ((accChain = [] ∧ cur = v1) ∨ ProjChainMatches ctx.metaEnv ctx.curMod ctx.impMods accChain cur v1) →
      checkV2ProjLoop go ctx e field fuel accChain cur = true →
      V2Matches ctx (.proj e field) v1
  | 0, _, _, _, h => by simp [checkV2ProjLoop] at h
  | fuel + 1, accChain, cur, hInv, h => by
      unfold checkV2ProjLoop at h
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
              exact checkV2ProjLoop_sound ih (Or.inr hChain) hNext


theorem checkV2Direct_sound {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → V2Matches ctx e v1)
    {ctx : ValCtx} {e : V2Expr} {v1 : SExpr}
    (h : checkV2Direct go ctx e v1 = true) : V2Matches ctx e v1 := by
  cases e <;> simp only [checkV2Direct] at h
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
    · cases op <;> simp only [checkV2BinOpImplicits, Bool.false_eq_true] at h
      unfold checkV2AnnImplicits at h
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
  · exact checkV2ProjLoop_sound ih (Or.inl ⟨rfl, rfl⟩) h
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

theorem checkV2LetZeta_sound {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → V2Matches ctx e v1)
    {ctx e v1} (h : checkV2LetZeta go ctx e v1 = true) : V2Matches ctx e v1 := by
  unfold checkV2LetZeta at h; split at h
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
    of nested applications, PR #1 review; `FeijoaTests/V2.lean` §47i). -/

theorem checkV2AppSpine_sound {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → V2Matches ctx e v1)
    {ctx e v1} (h : checkV2AppSpine go ctx e v1 = true) : V2Matches ctx e v1 := by
  rw [checkV2AppSpine_eq] at h; simp only [Bool.or_eq_true] at h
  rcases h with (hGlob | hRec) | hApp
  · cases hC2 : collectV2App e with | mk hd2 v2Args =>
    rw [hC2] at hGlob; dsimp only at hGlob
    cases hd2 <;> try cases hGlob
    case var g lvls? =>
      cases hC1 : collectSApp v1 with | mk hd1 v1Args =>
      rw [hC1] at hGlob
      cases hd1 <;> try cases hGlob
      case var g' v1Lvls =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hGlob
        have hg := nameEq_true_iff.mp hGlob.1.1.1.1.1; subst hg
        exact .globalApp hC2 hC1 hGlob.1.1.1.1.2 hGlob.1.1.1.2 hGlob.1.1.2 hGlob.1.2
          (checkV2Args_sound ih hGlob.2)
      case qvar m' g' v1Lvls =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hGlob
        have hg := nameEq_true_iff.mp hGlob.1.1.1.1.1; subst hg
        exact .globalAppQual hC2 hC1 hGlob.1.1.1.1.2 hGlob.1.1.1.2 hGlob.1.1.2 hGlob.1.2
          (checkV2Args_sound ih hGlob.2)
    case qvar m g lvls? =>
      cases hC1 : collectSApp v1 with | mk hd1 v1Args =>
      rw [hC1] at hGlob
      cases hd1 <;> try cases hGlob
      case qvar m' g' v1Lvls =>
        simp only [Bool.and_eq_true] at hGlob
        have hm := modNameEq_true_iff.mp hGlob.1.1.1; have hg := nameEq_true_iff.mp hGlob.1.1.2
        subst hm; subst hg; exact .qualGlobalApp hC2 hC1 hGlob.1.2 (checkV2Args_sound ih hGlob.2)
  · cases hrc : ctx.recCtx with
    | none => rw [hrc] at hRec; cases hRec
    | some rc =>
      cases hC2 : collectV2App e with | mk hd2 v2Args =>
      rw [hrc, hC2] at hRec; dsimp only at hRec
      cases hd2 with
      | var g lvls? =>
          cases v1 with
          | var v1Name v1Lvls =>
              cases v1Lvls with
              | cons _ _ => cases hRec
              | nil =>
                  simp only [Bool.and_eq_true] at hRec
                  have hg := nameEq_true_iff.mp hRec.1.1.1.1; have hv := nameEq_true_iff.mp hRec.1.1.1.2
                  subst hg; subst hv; exact .recSelfCall hrc hRec.1.1.2 (Or.inl ⟨hC2, hRec.1.2, hRec.2⟩)
          | _ => cases hRec
      | noImpVar g lvls? =>
          cases v1 with
          | var v1Name v1Lvls =>
              cases v1Lvls with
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

theorem checkV2Wrap_sound {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → V2Matches ctx e v1)
    {ctx e v1} (h : checkV2Wrap go ctx e v1 = true) : V2Matches ctx e v1 := by
  unfold checkV2Wrap at h; split at h
  · exact .elWrap (ih _ _ _ h)
  · exact .liftWrap (ih _ _ _ h)
  · exact .annWrap (ih _ _ _ h)
  · cases h

/-- Stage 5: a method application (ADR-19 rule 3). -/
theorem checkV2MethodApp_sound {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → V2Matches ctx e v1)
    {ctx e v1} (h : checkV2MethodApp go ctx e v1 = true) : V2Matches ctx e v1 := by
  unfold checkV2MethodApp at h
  split at h
  · rename_i f lvls? v2Args hC2
    split at h
    · rename_i m p v1Lvls v1Args hC1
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
                  hLvl (checkV2Args_sound ih hArgs)
              · cases h
    · cases h
  · cases h


theorem checkV2Matches_sound :
    ∀ {fuel ctx e v1}, checkV2Matches fuel ctx e v1 = true → V2Matches ctx e v1
  | 0, _, _, _, h => by cases h
  | fuel + 1, ctx, e, v1, h => by
      have ih : ∀ ctx' e' v1', checkV2Matches fuel ctx' e' v1' = true → V2Matches ctx' e' v1' :=
        fun _ _ _ hx => checkV2Matches_sound hx
      simp only [checkV2Matches, Bool.or_eq_true] at h
      rcases h with (((h1 | h2) | h3) | h4) | h5
      · exact checkV2Direct_sound ih h1
      · exact checkV2LetZeta_sound ih h2
      · exact checkV2AppSpine_sound ih h3
      · exact checkV2Wrap_sound ih h4
      · exact checkV2MethodApp_sound ih h5

/-! ## 5. Declaration, Module & Multi-Module Certification (`checkV2ValidatedModules_sound`) -/


theorem checkV2ParamsTy_sound {fuel : Nat} :
    ∀ {ctx ps retTy v1Ty}, checkV2ParamsTy fuel ctx ps retTy v1Ty = true → V2ParamsTyMatch ctx ps retTy v1Ty
  | _, [], _, _, h => .nil (checkV2Matches_sound h)
  | _, p :: ps, _, v1Ty, h => by
      cases v1Ty with
      | pi x A' B' =>
          simp only [checkV2ParamsTy, Bool.and_eq_true] at h
          have hx := nameEq_true_iff.mp h.1.1; subst hx
          exact .cons (checkV2Matches_sound h.1.2) (checkV2ParamsTy_sound h.2)
      | _ => simp only [checkV2ParamsTy] at h; cases h

/-- Check a top-level structurally recursive `match` at the root of a transparent `def` body
    (peeling top-level `.el`/`.lift`/`.ann` wrappers). -/

theorem checkV2BodyRecMatch_sound {fuel : Nat} {ctx : ValCtx} {sd : SelfDeclInfo} {body : V2Expr} :
    ∀ {v1Body : SExpr}, checkV2BodyRecMatch fuel ctx sd body v1Body = true →
      V2ParamsBodyMatch ctx (some sd) [] body v1Body
  | .el _, h => .nilElWrap (checkV2BodyRecMatch_sound h)
  | .lift _, h => .nilLiftWrap (checkV2BodyRecMatch_sound h)
  | .ann _ _, h => .nilAnnWrap (checkV2BodyRecMatch_sound h)
  | .natRec x C' z' k' r s' sc', h => by
      simp only [checkV2BodyRecMatch] at h
      split at h
      · rename_i scrutName m? z k s
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hMem⟩, hSelf⟩, hSafe⟩, hNF⟩, hMScr⟩, hSB⟩, hOuter⟩, hM⟩, hZ⟩, hSc⟩, hS⟩ := h
        have hk := nameEq_true_iff.mp hk; subst hk
        exact .nilNatRec hMem hSelf hSafe hNF hMScr hSB hOuter
          (checkMotive_sound (fun _ _ _ => checkV2Matches_sound) hM)
          (checkV2Matches_sound hZ) (checkV2Matches_sound hS) (checkV2Matches_sound hSc)
      · cases h
  | .listRec x C' z' h' t' r c' sc', h => by
      simp only [checkV2BodyRecMatch] at h
      split at h
      · rename_i scrutName m? z h0 t c
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, ht⟩, hMem⟩, hSelf⟩, hSafe⟩, hNF⟩, hMScr⟩, hSB⟩, hOuter⟩, hM⟩, hZ⟩, hSc⟩, hC⟩ := h
        have hh := nameEq_true_iff.mp hh; subst hh
        have ht := nameEq_true_iff.mp ht; subst ht
        exact .nilListRec hMem hSelf hSafe hNF hMScr hSB hOuter
          (checkMotive_sound (fun _ _ _ => checkV2Matches_sound) hM)
          (checkV2Matches_sound hZ) (checkV2Matches_sound hC) (checkV2Matches_sound hSc)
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

/-- Non-wrapper core of `checkV2BodyRecLet`: validates a top-level `let` above a recursive `match`
    as either zeta-expansion (`nilLetZeta`) or beta-redex sharing (`nilLetBeta`/`nilLetBetaAnn`). -/

theorem checkV2BodyRecLetCore_sound {fuel : Nat} {ctx : ValCtx} {sd : SelfDeclInfo}
    {x : Name} {ty? : Option V2Expr} {eVal body : V2Expr}
    {goInner : ValCtx → SelfDeclInfo → SExpr → Bool}
    (ih : ∀ ctx' sd' v1', goInner ctx' sd' v1' = true → V2ParamsBodyMatch ctx' (some sd') [] body v1')
    {v1 : SExpr} (h : checkV2BodyRecLetCore fuel ctx sd x ty? eVal body goInner v1 = true) :
    V2ParamsBodyMatch ctx (some sd) [] (.letIn x ty? eVal body) v1 := by
  unfold checkV2BodyRecLetCore at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨hFn, hMem⟩, hZeta | hBeta⟩
  · exact .nilLetZeta hFn hMem hZeta.1 (ih _ _ _ hZeta.2)
  · split at hBeta
    · simp only [Bool.and_eq_true] at hBeta
      obtain ⟨⟨⟨hx, hOpt⟩, hE⟩, hB⟩ := hBeta
      have hx := nameEq_true_iff.mp hx; subst hx
      exact .nilLetBeta hFn hMem (checkOpt_sound (fun _ _ _ => checkV2Matches_sound) hOpt)
        (checkV2Matches_sound hE) (ih _ _ _ hB)
    · simp only [Bool.and_eq_true] at hBeta
      obtain ⟨⟨⟨hx, hOpt⟩, hE⟩, hB⟩ := hBeta
      have hx := nameEq_true_iff.mp hx; subst hx
      exact .nilLetBetaAnn hFn hMem (checkOpt_sound (fun _ _ _ => checkV2Matches_sound) hOpt)
        (checkV2Matches_sound hE) (ih _ _ _ hB)
    · cases hBeta

/-- Peel top-level `.el`/`.lift`/`.ann` wrappers around a top-level `let` above a recursive `match`
    (issue #35), validating either zeta-expansion (`nilLetZeta`) or beta-redex sharing
    (`nilLetBeta`/`nilLetBetaAnn`) via `goInner`. -/

theorem checkV2BodyRecLet_sound {fuel : Nat} {ctx : ValCtx} {sd : SelfDeclInfo}
    {x : Name} {ty? : Option V2Expr} {eVal body : V2Expr}
    {goInner : ValCtx → SelfDeclInfo → SExpr → Bool}
    (ih : ∀ ctx' sd' v1', goInner ctx' sd' v1' = true → V2ParamsBodyMatch ctx' (some sd') [] body v1')
    {v1 : SExpr} (h : checkV2BodyRecLet fuel ctx sd x ty? eVal body goInner v1 = true) :
    V2ParamsBodyMatch ctx (some sd) [] (.letIn x ty? eVal body) v1 := by
  cases v1 with
  | el v1' => exact .nilElWrap (checkV2BodyRecLet_sound ih h)
  | lift v1' => exact .nilLiftWrap (checkV2BodyRecLet_sound ih h)
  | ann v1' _ => exact .nilAnnWrap (checkV2BodyRecLet_sound ih h)
  | _ => exact checkV2BodyRecLetCore_sound ih h

/-- Check a top-level structurally recursive `match` at the root of a transparent `def` body,
    allowing top-level `let` bindings above the `match` (issue #35) and `.el`/`.lift`/`.ann`
    wrappers. -/

theorem checkV2BodyRec_sound {fuel : Nat} {ctx : ValCtx} {sd : SelfDeclInfo}
    {body : V2Expr} {v1Body : SExpr}
    (h : checkV2BodyRec fuel ctx sd body v1Body = true) :
    V2ParamsBodyMatch ctx (some sd) [] body v1Body := by
  cases body with
  | letIn x ty? eVal inner =>
      exact checkV2BodyRecLet_sound (fun _ _ _ h' => checkV2BodyRec_sound h') h
  | _ => exact checkV2BodyRecMatch_sound h


theorem checkV2SuffixPi_sound {fuel : Nat} :
    ∀ {ctx ps body v1Body}, checkV2SuffixPi fuel ctx ps body v1Body = true →
      V2SuffixPiMatch ctx ps body v1Body
  | _, [], _, _, h => .nil (checkV2Matches_sound h)
  | _, p :: ps, _, v1Body, h => by
      cases v1Body with
      | pi x A' body' =>
          simp only [checkV2SuffixPi, Bool.and_eq_true] at h
          have hx := nameEq_true_iff.mp h.1; subst hx
          exact .cons (checkV2SuffixPi_sound h.2)
      | _ => simp only [checkV2SuffixPi] at h; cases h


theorem checkV2SuffixMotive_sound {fuel : Nat} {ctx : ValCtx} {ps : List V2Param}
    {m? : Option (Name × V2Expr)} {x : Name} {C' : SExpr}
    (h : checkV2SuffixMotive fuel ctx ps m? x C' = true) :
    V2SuffixMotiveMatch ctx ps m? x C' := by
  cases m? with
  | none => exact .none
  | some p =>
      rcases p with ⟨mx, C⟩
      simp only [checkV2SuffixMotive, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .some h.1.2 (checkV2SuffixPi_sound h.2)


theorem checkV2SuffixLam_sound {fuel : Nat} :
    ∀ {ctx ps body v1Body}, checkV2SuffixLam fuel ctx ps body v1Body = true →
      V2SuffixLamMatch ctx ps body v1Body
  | _, [], _, _, h => .nil (checkV2Matches_sound h)
  | _, p :: ps, _, v1Body, h => by
      cases v1Body with
      | lam x A' body' =>
          simp only [checkV2SuffixLam, Bool.and_eq_true] at h
          have hx := nameEq_true_iff.mp h.1; subst hx
          exact .cons (checkV2SuffixLam_sound h.2)
      | _ => simp only [checkV2SuffixLam] at h; cases h

/-- Check a trailing-parameter-generalized recursive `match` (`D15`, issue #5), peeling
    `.el`/`.lift`/`.ann` wrappers around `natRec`/`listRec`. -/

theorem checkV2BodyRecSuf_sound {fuel : Nat} {ctx : ValCtx} {sd : SelfDeclInfo}
    {q : V2Param} {qs : List V2Param} {body : V2Expr} :
    ∀ {v1Body : SExpr}, checkV2BodyRecSuf fuel ctx sd q qs body v1Body = true →
      V2ParamsBodyMatch ctx (some sd) (q :: qs) body v1Body
  | .el _, h => .nilElWrap (checkV2BodyRecSuf_sound h)
  | .lift _, h => .nilLiftWrap (checkV2BodyRecSuf_sound h)
  | .ann _ _, h => .nilAnnWrap (checkV2BodyRecSuf_sound h)
  | .natRec x C' z' k' r s' sc', h => by
      simp only [checkV2BodyRecSuf] at h
      split at h
      · rename_i scrutName m? z k s
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hExpSuf⟩, hMem⟩, hSelf⟩, hSafe⟩, hNF⟩, hMScr⟩, hSB⟩, hOuter⟩, hM⟩, hZ⟩, hSc⟩, hS⟩ := h
        have hk := nameEq_true_iff.mp hk; subst hk
        exact .sufNatRec hExpSuf hMem hSelf hSafe hNF hMScr hSB hOuter
          (checkV2SuffixMotive_sound hM)
          (checkV2SuffixLam_sound hZ) (checkV2SuffixLam_sound hS) (checkV2Matches_sound hSc)
      · cases h
  | .listRec x C' z' h' t' r c' sc', h => by
      simp only [checkV2BodyRecSuf] at h
      split at h
      · rename_i scrutName m? z h0 t c
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, ht⟩, hExpSuf⟩, hMem⟩, hSelf⟩, hSafe⟩, hNF⟩, hMScr⟩, hSB⟩, hOuter⟩, hM⟩, hZ⟩, hSc⟩, hC⟩ := h
        have hh := nameEq_true_iff.mp hh; subst hh
        have ht := nameEq_true_iff.mp ht; subst ht
        exact .sufListRec hExpSuf hMem hSelf hSafe hNF hMScr hSB hOuter
          (checkV2SuffixMotive_sound hM)
          (checkV2SuffixLam_sound hZ) (checkV2SuffixLam_sound hC) (checkV2Matches_sound hSc)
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


theorem checkV2ParamsBody_sound {fuel : Nat} :
    ∀ {ctx sd? ps body v1Body}, checkV2ParamsBody fuel ctx sd? ps body v1Body = true →
      V2ParamsBodyMatch ctx sd? ps body v1Body
  | _, sd?, [], _, _, h => by
      simp only [checkV2ParamsBody, Bool.or_eq_true] at h
      cases h with
      | inl hM => exact .nil (checkV2Matches_sound hM)
      | inr hR =>
          cases sd? with
          | none => cases hR
          | some sd => exact checkV2BodyRec_sound hR
  | _, sd?, p :: ps, _, v1Body, h => by
      cases v1Body with
      | lam x A' body' =>
          simp only [checkV2ParamsBody, Bool.and_eq_true] at h
          have hx := nameEq_true_iff.mp h.1.1; subst hx
          exact .cons (checkV2Matches_sound h.1.2) (checkV2ParamsBody_sound h.2)
      | _ =>
          cases sd? with
          | none => simp only [checkV2ParamsBody] at h; cases h
          | some sd => simp only [checkV2ParamsBody] at h; exact checkV2BodyRecSuf_sound h


theorem checkV2DeclMatches_sound {fuel env curMod impSpecs d2 d1}
    (h : checkV2DeclMatches fuel env curMod impSpecs d2 d1 = .ok ()) :
    V2DeclMatches env curMod impSpecs d2 d1 := by
  unfold checkV2DeclMatches at h; dsimp only at h
  cases hHdr : (d2.kind == d1.kind && nameEq d2.name d1.name && decide (d2.levelParams = d1.levelParams)) with
  | false => rw [hHdr] at h; cases h
  | true =>
      rw [hHdr] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdr
      cases hTy : checkV2ParamsTy fuel ⟨env, curMod, impSpecs.map (·.mod), impSpecs, [], [], none, d2.name⟩ d2.params d2.retTy d1.ty with
      | false => rw [hTy] at h; cases h
      | true =>
          rw [hTy] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hHole : d2.hasNamedHole with
          | true => rw [hHole] at h; cases h
          | false =>
              rw [hHole] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              refine ⟨hHdr.1.1, nameEq_true_iff.mp hHdr.1.2, hHdr.2, hHole, checkV2ParamsTy_sound hTy, ?_⟩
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
                      cases hB : checkV2ParamsBody fuel ⟨env, curMod, impSpecs.map (·.mod), impSpecs, [], [], none, d2.name⟩ selfDecl? d2.params b2 b1 with
                      | false => rw [hB] at h; cases h
                      | true => exact ⟨b2, b1, rfl, rfl, ht, checkV2ParamsBody_sound hB⟩
              | opaqueDecl =>
                  rw [hk] at h; cases hb2 : d2.body <;> cases hb1 : d1.body <;> rw [hb2, hb1] at h <;> try cases h
                  exact ⟨_, _, rfl, rfl⟩
              | theoremDecl =>
                  rw [hk] at h; cases hb2 : d2.body <;> cases hb1 : d1.body <;> rw [hb2, hb1] at h <;> try cases h
                  exact ⟨_, _, rfl, rfl⟩


theorem checkV2DeclsMatches_sound {fuel curMod impSpecs} :
    ∀ {env env' ds2 ds1}, checkV2DeclsMatches fuel curMod impSpecs env ds2 ds1 = .ok env' →
      V2DeclsMatch curMod impSpecs env ds2 ds1 env'
  | _, _, [], [], h => by simp only [checkV2DeclsMatches, Except.ok.injEq] at h; subst h; exact .nil
  | _, _, d2 :: ds2, d1 :: ds1, h => by
      simp only [checkV2DeclsMatches] at h
      obtain ⟨u, hu, hrest⟩ := except_bind_ok h; cases u
      exact .cons (checkV2DeclMatches_sound hu) (checkV2DeclsMatches_sound hrest)
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp only [checkV2DeclsMatches] at h; cases h


theorem checkV2ModMatches_sound {fuel env env' m2 m1}
    (h : checkV2ModMatches fuel env m2 m1 = .ok env') : V2ModMatches env m2 m1 env' := by
  unfold checkV2ModMatches at h
  cases hHdr : (modNameEq m2.name m1.name && decide (m2.imports = m1.imports)) with
  | false => rw [hHdr] at h; cases h
  | true =>
      rw [hHdr] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hHdr
      exact ⟨modNameEq_true_iff.mp hHdr.1, hHdr.2, checkV2DeclsMatches_sound h⟩


theorem checkV2ModsMatches_sound {fuel} :
    ∀ {env env' ms2 ms1}, checkV2ModsMatches fuel env ms2 ms1 = .ok env' →
      V2ModsMatch env ms2 ms1 env'
  | _, _, [], [], h => by simp only [checkV2ModsMatches, Except.ok.injEq] at h; subst h; exact .nil
  | _, _, m2 :: ms2, m1 :: ms1, h => by
      simp only [checkV2ModsMatches] at h
      obtain ⟨env1, h1, h2⟩ := except_bind_ok h
      exact .cons (checkV2ModMatches_sound h1) (checkV2ModsMatches_sound h2)
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp only [checkV2ModsMatches] at h; cases h

end Feijoa.Frontend.V2
