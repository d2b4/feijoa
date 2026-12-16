import Feijoa.Cost.V2AST
import Feijoa.Frontend.V2.Validate.Defs

/-!
# Step counts proved on `Validate.checkV2AppSpine` (`Feijoa.Cost.ValidateApp`, issue #124)

`Feijoa.Frontend.V2.checkV2AppSpine` and its `Validate/Defs.lean` spine helpers (`lookupLet`,
`letNameMatchable`, `collectSApp`, `lvlsMatch`, `hasImplicitMode`, `implicitGlobalHead`, and
`checkV2Args`) run their single `@[specialize]` `MonadTick` sources in `Id`. Building on
`Feijoa.Cost.V2AST`, running those sources in `Cost` proves:

- `collectSAppM_val`, `collectSAppM_cost`: peeling a `V1` `SExpr` application spine returns
  `collectSApp e` in **exactly** `sExprAppDepth e + 1` ticks;
- `lvlsMatchM_val`, `lvlsMatchM_cost`: monomorphic universe-level instantiation checking agrees
  with production and spends at most `lvlsMatchBound v2Lvls? v1Lvls` ticks with zero
  `Decidable.decide`;
- `checkV2ArgsM_val`, `checkV2ArgsM_cost`: argument-list checking spends at most `v1s.length + 1`
  spine ticks plus at most one callback invocation per aligned explicit `(a2, a1)` pair
  (`v2ArgsCallCost`);
- `checkV2AppSpineM_val`, `checkV2AppSpineM_cost`: `checkV2AppSpineM` agrees with `checkV2AppSpine`
  and spends at most `appSpineOverhead ctx e v1` linear header/lookup ticks plus
  `globalSpineCallCost goM ctx e v1 + fallbackAppCallCost goM ctx e v1`, where
  `fallbackAppCallCost` is `0` whenever the global spine or self-call succeeds,
  `implicitGlobalHead ctx e = true`, or the global spine's head, levels and argument shape match
  (`globalSpineAligned`, issue #258), so a failing nested global application is not re-checked.

This module belongs to the `FeijoaCost` library (`Feijoa/Audit.lean` imports it; `feijoa` does not).
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

/-! ## 1. `V1` spine-depth, level-matching, and callback step measures -/

/-- Left-nested application depth of a `V1` `SExpr`. -/
def sExprAppDepth : SExpr → Nat
  | .app f _ => sExprAppDepth f + 1
  | _ => 0

/-- Linear step bound for `lvlsMatchM` (uniform in `isLocal` and `arity`). -/
def lvlsMatchBound (v2Lvls? : Option (List SLvl)) (v1Lvls : List SLvl) : Nat :=
  (match v2Lvls? with
   | some ls => ls.foldr (fun l acc => sLvlStepBound l + 1 + acc) 1
   | none => 0) + v1Lvls.length + 2

/-- Sum of callback costs over the aligned explicit `(a2, a1)` argument pairs that `checkV2ArgsM`
    can reach (at most one `chkM ctx a2 a1` call per explicit slot, in lockstep). -/
def v2ArgsCallCost (chkM : ValCtx → V2Expr → SExpr → Cost Bool) (ctx : ValCtx) :
    List BinderMode → List V2Expr → List SExpr → Nat
  | .implicit :: ms, v2s, _ :: v1s => v2ArgsCallCost chkM ctx ms v2s v1s
  | .explicit :: ms, a2 :: v2s, a1 :: v1s =>
      (chkM ctx a2 a1).cost + v2ArgsCallCost chkM ctx ms v2s v1s
  | [], a2 :: v2s, a1 :: v1s =>
      (chkM ctx a2 a1).cost + v2ArgsCallCost chkM ctx [] v2s v1s
  | _, _, _ => 0

/-! ## 2. `lookupLetM`, `letNameMatchableM`, `collectSAppM`, and `lvlsMatchM` bounds -/

theorem lookupLetM_val (x : Name) : ∀ (env : List (Name × LetSlot)),
    (lookupLetM (m := Cost) x env).val = lookupLet x env
  | [] => rfl
  | (y, s) :: rest => by
      have h1 : lookupLet x ((y, s) :: rest) =
          (match nameEq x y with | true => some (s, rest) | false => lookupLet x rest) := rfl
      rw [h1]
      simp only [lookupLetM, Cost.bind_val, nameEqM_val x y]
      cases nameEq x y with
      | true => rfl
      | false => dsimp only; exact lookupLetM_val x rest

theorem lookupLetM_cost (x : Name) : ∀ (env : List (Name × LetSlot)),
    (lookupLetM (m := Cost) x env).cost ≤ env.length * (x.length + 2) + 1
  | [] => by simp [lookupLetM]
  | (y, _) :: rest => by
      have hN := (nameEqM_cost x y).1
      have ih := lookupLetM_cost x rest
      simp only [lookupLetM, List.length_cons, Nat.add_one_mul, Cost.bind_cost, Cost.tick_cost]
      cases (nameEqM (m := Cost) x y).val <;> cost_omega

theorem letNameMatchableM_val (ctx : ValCtx) (x : Name) :
    (letNameMatchableM (m := Cost) ctx x).val = letNameMatchable ctx x := by
  have h1 : letNameMatchable ctx x =
      (match lookupLet x ctx.letEnv with
       | none | some (.bound, _) => true
       | some (.zeta _ _, _) | some (.blocked, _) => false) := rfl
  rw [h1]
  simp only [letNameMatchableM, Cost.bind_val, lookupLetM_val x ctx.letEnv]
  cases lookupLet x ctx.letEnv with
  | none => rfl
  | some p =>
      rcases p with ⟨slot, _⟩
      cases slot <;> rfl

theorem letNameMatchableM_cost (ctx : ValCtx) (x : Name) :
    (letNameMatchableM (m := Cost) ctx x).cost ≤ ctx.letEnv.length * (x.length + 2) + 2 := by
  have hL := lookupLetM_cost x ctx.letEnv
  simp only [letNameMatchableM, Cost.bind_cost, Cost.tick_cost]
  cases (lookupLetM (m := Cost) x ctx.letEnv).val with
  | none => cost_omega
  | some p =>
      rcases p with ⟨slot, _⟩
      cases slot <;> cost_omega

private theorem collectSAppAuxM_val (e : SExpr) : ∀ (acc : List SExpr),
    (collectSAppAuxM (m := Cost) e acc).val = collectSAppAux e acc := by
  induction e with
  | app f u ihf _ =>
      intro acc
      exact ihf (u :: acc)
  | _ =>
      intro _
      rfl

private theorem collectSAppAuxM_cost (e : SExpr) : ∀ (acc : List SExpr),
    (collectSAppAuxM (m := Cost) e acc).cost = sExprAppDepth e + 1 := by
  induction e with
  | app f u ihf _ =>
      intro acc
      change 1 + (collectSAppAuxM (m := Cost) f (u :: acc)).cost = sExprAppDepth f + 1 + 1
      rw [ihf (u :: acc)]
      omega
  | _ =>
      intro _
      rfl

theorem collectSAppM_val (e : SExpr) :
    (collectSAppM (m := Cost) e).val = collectSApp e :=
  collectSAppAuxM_val e []

theorem collectSAppM_cost (e : SExpr) :
    (collectSAppM (m := Cost) e).cost = sExprAppDepth e + 1 :=
  collectSAppAuxM_cost e []

private theorem collectSAppAux_len (e : SExpr) : ∀ (acc : List SExpr),
    (collectSAppAux e acc).2.length = sExprAppDepth e + acc.length := by
  induction e with
  | app f u ihf _ =>
      intro acc
      change (collectSAppAux f (u :: acc)).2.length = sExprAppDepth f + 1 + acc.length
      rw [ihf (u :: acc), List.length_cons]
      omega
  | _ =>
      intro acc
      show acc.length = 0 + acc.length
      omega

theorem collectSApp_args_length (e : SExpr) :
    (collectSApp e).2.length = sExprAppDepth e :=
  collectSAppAux_len e []

theorem lvlsMatchM_val (isLocal : Bool) (arity : Nat)
    (v2Lvls? : Option (List SLvl)) (v1Lvls : List SLvl) :
    (lvlsMatchM (m := Cost) isLocal arity v2Lvls? v1Lvls).val =
      lvlsMatch isLocal arity v2Lvls? v1Lvls := by
  cases isLocal with
  | true => rfl
  | false =>
      cases v2Lvls? with
      | none => exact sLvlListLenEqM_val v1Lvls arity
      | some ls =>
          have h1 : lvlsMatch false arity (some ls) v1Lvls =
              (match sLvlListEq ls v1Lvls with
               | true => sLvlListLenEq v1Lvls arity
               | false => false) := rfl
          rw [h1]
          simp only [lvlsMatchM, Cost.bind_val, sLvlListEqM_val ls v1Lvls]
          cases sLvlListEq ls v1Lvls with
          | true => dsimp only; exact sLvlListLenEqM_val v1Lvls arity
          | false => rfl

theorem lvlsMatchM_cost (isLocal : Bool) (arity : Nat)
    (v2Lvls? : Option (List SLvl)) (v1Lvls : List SLvl) :
    (lvlsMatchM (m := Cost) isLocal arity v2Lvls? v1Lvls).cost ≤
      lvlsMatchBound v2Lvls? v1Lvls := by
  cases isLocal with
  | true =>
      simp only [lvlsMatchM, lvlsMatchBound, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]
      omega
  | false =>
      have hLen := sLvlListLenEqM_cost v1Lvls arity
      cases v2Lvls? with
      | none =>
          simp only [lvlsMatchM, lvlsMatchBound, Cost.bind_cost, Cost.tick_cost]
          omega
      | some ls =>
          have hEq := sLvlListEqM_cost ls v1Lvls
          simp only [lvlsMatchM, lvlsMatchBound, Cost.bind_cost, Cost.tick_cost]
          cases (sLvlListEqM (m := Cost) ls v1Lvls).val <;> cost_omega

/-! ## 3. `hasImplicitModeM`, `implicitGlobalHeadFromM`, and `checkV2ArgsM` bounds -/

theorem hasImplicitModeM_val : ∀ (ms : List BinderMode),
    (hasImplicitModeM (m := Cost) ms).val = hasImplicitMode ms
  | [] => rfl
  | .implicit :: _ => rfl
  | .explicit :: ms => hasImplicitModeM_val ms

theorem hasImplicitModeM_cost : ∀ (ms : List BinderMode),
    (hasImplicitModeM (m := Cost) ms).cost ≤ ms.length + 1
  | [] => by simp [hasImplicitModeM]
  | .implicit :: _ => by simp [hasImplicitModeM]
  | .explicit :: ms => by
      have ih := hasImplicitModeM_cost ms
      simp only [hasImplicitModeM, List.length_cons, Cost.bind_cost, Cost.tick_cost]
      omega

/-- Linear step bound for `implicitGlobalHeadFromM` on an already-peeled `V2Expr` spine head. -/
def implicitGlobalHeadFromBound (ctx : ValCtx) : V2Expr → Nat
  | .var g _ =>
      1 + (ctx.tctx.length * (g.length + 2) + 1) +
        (ctx.letEnv.length * (g.length + 2) + 1) +
        (g.length + 1) +
        resolveVisibleStepBound (·.mod) ctx.metaEnv ctx.curMod ctx.impSpecs g +
        (metaMaxModesLen ctx.metaEnv + 1)
  | .qvar mod g _ =>
      1 + (ctx.metaEnv.length * (g.length + modNameStepBound mod + 2) + 1) +
        (metaMaxModesLen ctx.metaEnv + 1)
  | _ => 1

theorem implicitGlobalHeadFromM_val (ctx : ValCtx) (hd : V2Expr) :
    (implicitGlobalHeadFromM (m := Cost) ctx hd).val = Id.run (implicitGlobalHeadFromM ctx hd) := by
  cases hd with
  | var g lvls? =>
      have h1 : Id.run (implicitGlobalHeadFromM ctx (.var g lvls?)) =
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
      simp only [implicitGlobalHeadFromM, Cost.bind_val, memNameM_val g ctx.tctx]
      cases memName g ctx.tctx with
      | true => rfl
      | false =>
          dsimp only
          simp only [Cost.bind_val, lookupLetM_val g ctx.letEnv]
          cases lookupLet g ctx.letEnv with
          | some _ => rfl
          | none =>
              dsimp only
              simp only [Cost.bind_val, nameEqM_val g ctx.declName]
              cases nameEq g ctx.declName with
              | true => rfl
              | false =>
                  dsimp only
                  simp only [Cost.bind_val,
                    resolveVisibleUnqualM_val (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g]
                  cases (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g).hit? with
                  | some entry => dsimp only; exact hasImplicitModeM_val entry.modes
                  | none => rfl
  | qvar mod g lvls? =>
      have h1 : Id.run (implicitGlobalHeadFromM ctx (.qvar mod g lvls?)) =
          (match findEntryModName (·.mod) (·.name) mod g ctx.metaEnv with
           | some entry => hasImplicitMode entry.modes
           | none => false) := rfl
      rw [h1]
      simp only [implicitGlobalHeadFromM, Cost.bind_val,
        findEntryModNameM_val (·.mod) (·.name) mod g ctx.metaEnv]
      cases findEntryModName (·.mod) (·.name) mod g ctx.metaEnv with
      | some entry => dsimp only; exact hasImplicitModeM_val entry.modes
      | none => rfl
  | _ => rfl

theorem implicitGlobalHeadFromM_cost (ctx : ValCtx) (hd : V2Expr) :
    (implicitGlobalHeadFromM (m := Cost) ctx hd).cost ≤ implicitGlobalHeadFromBound ctx hd := by
  cases hd with
  | var g _ =>
      have hMem := memNameM_cost g ctx.tctx
      have hLet := lookupLetM_cost g ctx.letEnv
      have hDecl := (nameEqM_cost g ctx.declName).1
      have hRes := resolveVisibleUnqualM_cost (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g
      have hResVal := resolveVisibleUnqualM_val (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g
      simp only [implicitGlobalHeadFromM, implicitGlobalHeadFromBound, Cost.bind_cost, Cost.tick_cost]
      cases (memNameM (m := Cost) g ctx.tctx).val with
      | true => cost_omega
      | false =>
          dsimp only
          simp only [Cost.bind_cost]
          cases (lookupLetM (m := Cost) g ctx.letEnv).val with
          | some _ => cost_omega
          | none =>
              dsimp only
              simp only [Cost.bind_cost]
              cases (nameEqM (m := Cost) g ctx.declName).val with
              | true => cost_omega
              | false =>
                  dsimp only
                  simp only [Cost.bind_cost, hResVal]
                  cases hHit : (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g).hit? with
                  | none => cost_omega
                  | some entry =>
                      have hImp := hasImplicitModeM_cost entry.modes
                      have hM := resolveVisibleUnqual_modes_le ctx.metaEnv ctx.curMod ctx.impSpecs g hHit
                      cost_omega
  | qvar mod g _ =>
      have hF := findEntryModNameM_cost (·.mod) (·.name) mod g ctx.metaEnv
      have hFVal := findEntryModNameM_val (·.mod) (·.name) mod g ctx.metaEnv
      simp only [implicitGlobalHeadFromM, implicitGlobalHeadFromBound,
        Cost.bind_cost, Cost.tick_cost, hFVal]
      cases hHit : findEntryModName (·.mod) (·.name) mod g ctx.metaEnv with
      | none => cost_omega
      | some entry =>
          have hImp := hasImplicitModeM_cost entry.modes
          have hM := findEntryModName_modes_le mod g ctx.metaEnv hHit
          cost_omega
  | _ => simp [implicitGlobalHeadFromM, implicitGlobalHeadFromBound]

theorem checkV2ArgsM_val
    (chkM : ValCtx → V2Expr → SExpr → Cost Bool)
    (chk : ValCtx → V2Expr → SExpr → Bool)
    (hChk : ∀ c a b, (chkM c a b).val = chk c a b) (ctx : ValCtx) :
    ∀ (ms : List BinderMode) (v2s : List V2Expr) (v1s : List SExpr),
      (checkV2ArgsM (m := Cost) chkM ctx ms v2s v1s).val = checkV2Args chk ctx ms v2s v1s
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, [] => rfl
  | [], a2 :: v2s, a1 :: v1s => by
      have h1 : checkV2Args chk ctx [] (a2 :: v2s) (a1 :: v1s) =
          (match chk ctx a2 a1 with | true => checkV2Args chk ctx [] v2s v1s | false => false) := rfl
      rw [h1]
      simp only [checkV2ArgsM, Cost.bind_val, hChk ctx a2 a1]
      cases chk ctx a2 a1 with
      | true => dsimp only; exact checkV2ArgsM_val chkM chk hChk ctx [] v2s v1s
      | false => rfl
  | .implicit :: ms, v2s, _ :: v1s =>
      checkV2ArgsM_val chkM chk hChk ctx ms v2s v1s
  | .implicit :: _, [], [] => rfl
  | .implicit :: _, _ :: _, [] => rfl
  | .explicit :: _, [], [] => rfl
  | .explicit :: _, [], _ :: _ => rfl
  | .explicit :: _, _ :: _, [] => rfl
  | .explicit :: ms, a2 :: v2s, a1 :: v1s => by
      have h1 : checkV2Args chk ctx (.explicit :: ms) (a2 :: v2s) (a1 :: v1s) =
          (match chk ctx a2 a1 with | true => checkV2Args chk ctx ms v2s v1s | false => false) := rfl
      rw [h1]
      simp only [checkV2ArgsM, Cost.bind_val, hChk ctx a2 a1]
      cases chk ctx a2 a1 with
      | true => dsimp only; exact checkV2ArgsM_val chkM chk hChk ctx ms v2s v1s
      | false => rfl

theorem checkV2ArgsM_cost
    (chkM : ValCtx → V2Expr → SExpr → Cost Bool) (ctx : ValCtx) :
    ∀ (ms : List BinderMode) (v2s : List V2Expr) (v1s : List SExpr),
      (checkV2ArgsM (m := Cost) chkM ctx ms v2s v1s).cost ≤
        v1s.length + 1 + v2ArgsCallCost chkM ctx ms v2s v1s
  | [], [], [] | [], [], _ :: _ | [], _ :: _, [] => by simp [checkV2ArgsM, v2ArgsCallCost]
  | [], a2 :: v2s, a1 :: v1s => by
      have ih := checkV2ArgsM_cost chkM ctx [] v2s v1s
      simp only [checkV2ArgsM, v2ArgsCallCost, List.length_cons, Cost.bind_cost, Cost.tick_cost]
      cases (chkM ctx a2 a1).val <;> cost_omega
  | .implicit :: ms, v2s, _ :: v1s => by
      have ih := checkV2ArgsM_cost chkM ctx ms v2s v1s
      simp only [checkV2ArgsM, v2ArgsCallCost, List.length_cons, Cost.bind_cost, Cost.tick_cost]
      omega
  | .implicit :: _, [], [] | .implicit :: _, _ :: _, [] => by
      simp [checkV2ArgsM, v2ArgsCallCost]
  | .explicit :: _, [], [] | .explicit :: _, [], _ :: _ | .explicit :: _, _ :: _, [] => by
      simp [checkV2ArgsM, v2ArgsCallCost]
  | .explicit :: ms, a2 :: v2s, a1 :: v1s => by
      have ih := checkV2ArgsM_cost chkM ctx ms v2s v1s
      simp only [checkV2ArgsM, v2ArgsCallCost, List.length_cons, Cost.bind_cost, Cost.tick_cost]
      cases (chkM ctx a2 a1).val <;> cost_omega

/-! ## 4. `checkV2AppSpineM` value agreement and step bound -/

/-- Unique binder-mode list (if any) at which `checkV2GlobalSpineM` reaches `checkV2ArgsM`. -/
def globalSpineModes? (ctx : ValCtx) (v2Head : V2Expr) (v1Head : SExpr) :
    Option (List BinderMode) :=
  match v2Head with
  | .var g lvls? =>
      if !memName g ctx.tctx && letNameMatchable ctx g && !nameEq g ctx.declName then
        match v1Head with
        | .var g' v1Lvls =>
            if nameEq g g' then
              match (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g).hit? with
              | some entry =>
                  if lvlsMatch false entry.levelArity lvls? v1Lvls then some entry.modes else none
              | none => none
            else none
        | .qvar m' g' v1Lvls =>
            if nameEq g g' then
              match resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g with
              | .importedHit entry =>
                  if modNameEq entry.mod m' then
                    let qEntry? := findEntryModName (·.mod) (·.name) m' g ctx.metaEnv
                    let arity := match qEntry? with | some qe => qe.levelArity | none => 0
                    let modes := match qEntry? with | some qe => qe.modes | none => []
                    if lvlsMatch false arity lvls? v1Lvls then some modes else none
                  else none
              | _ => none
            else none
        | _ => none
      else none
  | .qvar mod g lvls? =>
      match v1Head with
      | .qvar m' g' v1Lvls =>
          if modNameEq mod m' && nameEq g g' then
            let qEntry? := findEntryModName (·.mod) (·.name) mod g ctx.metaEnv
            let arity := match qEntry? with | some qe => qe.levelArity | none => 0
            let modes := match qEntry? with | some qe => qe.modes | none => []
            if lvlsMatch false arity lvls? v1Lvls then some modes else none
          else none
      | _ => none
  | _ => none

/-- Callback cost spent by Branch 1 (`checkV2GlobalSpineM`): at most one `goM` call per aligned
    explicit spine argument (`0` whenever the spine head/levels do not match an unshadowed global). -/
def globalSpineCallCost (goM : ValCtx → V2Expr → SExpr → Cost Bool)
    (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) : Nat :=
  let (v2Head, v2Args) := collectV2App e
  let (v1Head, v1Args) := collectSApp v1
  match globalSpineModes? ctx v2Head v1Head with
  | some modes => v2ArgsCallCost goM ctx modes v2Args v1Args
  | none => 0

/-- Callback cost spent by Branch 3 (`noImpApp` fallback): `0` whenever Branch 1 (`checkV2GlobalSpine`)
    or Branch 2 (`checkV2RecSelfSpine`) succeeds, whenever `implicitGlobalHead ctx e = true`, whenever
    Branch 1's head, levels and argument shape matched (`globalSpineAligned`, issue #258), or
    whenever `e` or `v1` is not `.app`. -/
def fallbackAppCallCost (goM : ValCtx → V2Expr → SExpr → Cost Bool)
    (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) : Nat :=
  match e, v1 with
  | .app f u, .app f' u' =>
      let (v2Head, v2Args) := collectV2App e
      if Id.run (checkV2GlobalSpineM (fun c a b => pure ((goM c a b).val)) ctx v2Head v2Args v1) ||
         Id.run (checkV2RecSelfSpineM ctx v2Head v2Args v1) ||
         Id.run (implicitGlobalHeadFromM ctx v2Head) ||
         Id.run (checkV2GlobalSpineM (fun _ _ _ => pure true) ctx v2Head v2Args v1) then
        0
      else
        (goM ctx f f').cost + (goM ctx u u').cost
  | _, _ => 0

/-- Linear header/lookup/peel tick bound for Branch 1 (`checkV2GlobalSpineM`). -/
def globalSpineOverhead (ctx : ValCtx) (v2Head : V2Expr) (v1 : SExpr) : Nat :=
  let (v1Head, _) := collectSApp v1
  match v2Head with
  | .var g lvls? =>
      1 + (ctx.tctx.length * (g.length + 2) + 1) +
        (ctx.letEnv.length * (g.length + 2) + 2) +
        (g.length + 1) + (sExprAppDepth v1 + 1) +
        match v1Head with
        | .var _ v1Lvls =>
            (g.length + 1) +
              resolveVisibleStepBound (·.mod) ctx.metaEnv ctx.curMod ctx.impSpecs g +
              lvlsMatchBound lvls? v1Lvls + (sExprAppDepth v1 + 1)
        | .qvar m' _ v1Lvls =>
            (g.length + 1) +
              resolveVisibleStepBound (·.mod) ctx.metaEnv ctx.curMod ctx.impSpecs g +
              modNameStepBound m' +
              (ctx.metaEnv.length * (g.length + modNameStepBound m' + 2) + 1) +
              lvlsMatchBound lvls? v1Lvls + (sExprAppDepth v1 + 1)
        | _ => 0
  | .qvar mod g lvls? =>
      1 + (sExprAppDepth v1 + 1) +
        match v1Head with
        | .qvar _ _ v1Lvls =>
            modNameStepBound mod + (g.length + 1) +
              (ctx.metaEnv.length * (g.length + modNameStepBound mod + 2) + 1) +
              lvlsMatchBound lvls? v1Lvls + (sExprAppDepth v1 + 1)
        | _ => 0
  | _ => 1

/-- Linear step bound for Branch 2 (`checkV2RecSelfSpineM`, which makes `0` recursive `goM` calls). -/
def recSelfSpineBound (ctx : ValCtx) (v2Head : V2Expr) : Nat :=
  match ctx.recCtx, v2Head with
  | some rc, .var _ _ =>
      1 + (rc.selfFn.length + 1) + (rc.ihVar.length + 1) +
        recLvlsMatchBound rc.selfLvlParams +
        (rc.expParams.length * (rc.scrutName.length + 2) + 1) +
        matchRecArgsBound rc.scrutName rc.recVar rc.expParams
  | some rc, .noImpVar _ _ =>
      1 + (rc.selfFn.length + 1) + (rc.ihVar.length + 1) +
        recLvlsMatchBound rc.selfLvlParams +
        matchRecArgsBound rc.scrutName rc.recVar rc.allParams
  | _, _ => 1

/-- Closed-form linear spine-peeling, lookup, level-matching, and self-call tick bound for one
    `checkV2AppSpineM` invocation (excluding recursive `goM` subterm calls). The global-spine
    overhead appears twice: once for Branch 1 and once for the Branch 3 shape guard (issue #258). -/
def appSpineOverhead (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) : Nat :=
  let (v2Head, _) := collectV2App e
  1 + (v2AppDepth e + 1) +
    globalSpineOverhead ctx v2Head v1 +
    recSelfSpineBound ctx v2Head +
    implicitGlobalHeadFromBound ctx v2Head +
    globalSpineOverhead ctx v2Head v1

private theorem checkV2GlobalSpineM_val
    (goM : ValCtx → V2Expr → SExpr → Cost Bool)
    (go : ValCtx → V2Expr → SExpr → Bool)
    (hGo : ∀ c a b, (goM c a b).val = go c a b)
    (ctx : ValCtx) (v2Head : V2Expr) (v2Args : List V2Expr) (v1 : SExpr) :
    (checkV2GlobalSpineM (m := Cost) goM ctx v2Head v2Args v1).val =
      Id.run (checkV2GlobalSpineM (fun c a b => pure (go c a b)) ctx v2Head v2Args v1) := by
  cases v2Head with
  | var g lvls? =>
      have h1 : Id.run (checkV2GlobalSpineM (fun c a b => pure (go c a b)) ctx (.var g lvls?) v2Args v1) =
          (match memName g ctx.tctx with
           | true => false
           | false =>
               match letNameMatchable ctx g with
               | false => false
               | true =>
                   match nameEq g ctx.declName with
                   | true => false
                   | false =>
                       match (collectSApp v1).1 with
                       | .var g' v1Lvls =>
                           match nameEq g g' with
                           | false => false
                           | true =>
                               match (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g).hit? with
                               | some entry =>
                                   match lvlsMatch false entry.levelArity lvls? v1Lvls with
                                   | true => checkV2Args go ctx entry.modes v2Args (collectSApp v1).2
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
                                       | true => checkV2Args go ctx modes v2Args (collectSApp v1).2
                                       | false => false
                               | _ => false
                       | _ => false) := rfl
      rw [h1]
      simp only [checkV2GlobalSpineM, Cost.bind_val, memNameM_val g ctx.tctx]
      cases memName g ctx.tctx with
      | true => rfl
      | false =>
          dsimp only
          simp only [Cost.bind_val, letNameMatchableM_val ctx g]
          cases letNameMatchable ctx g with
          | false => rfl
          | true =>
              dsimp only
              simp only [Cost.bind_val, nameEqM_val g ctx.declName]
              cases nameEq g ctx.declName with
              | true => rfl
              | false =>
                  dsimp only
                  simp only [Cost.bind_val, collectSAppM_val v1]
                  cases (collectSApp v1).1 with
                  | var g' v1Lvls =>
                      dsimp only
                      simp only [Cost.bind_val, nameEqM_val g g']
                      cases nameEq g g' with
                      | false => rfl
                      | true =>
                          dsimp only
                          simp only [Cost.bind_val,
                            resolveVisibleUnqualM_val (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g]
                          cases (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g).hit? with
                          | none => rfl
                          | some entry =>
                              dsimp only
                              simp only [Cost.bind_val, lvlsMatchM_val false entry.levelArity lvls? v1Lvls]
                              cases lvlsMatch false entry.levelArity lvls? v1Lvls with
                              | false => rfl
                              | true =>
                                  dsimp only
                                  exact checkV2ArgsM_val goM go hGo ctx entry.modes v2Args (collectSApp v1).2
                  | qvar m' g' v1Lvls =>
                      dsimp only
                      simp only [Cost.bind_val, nameEqM_val g g']
                      cases nameEq g g' with
                      | false => rfl
                      | true =>
                          dsimp only
                          simp only [Cost.bind_val,
                            resolveVisibleUnqualM_val (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g]
                          cases resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g with
                          | localHit _ | ambiguous | notFound => rfl
                          | importedHit entry =>
                              dsimp only
                              simp only [Cost.bind_val, modNameEqM_val entry.mod m']
                              cases modNameEq entry.mod m' with
                              | false => rfl
                              | true =>
                                  dsimp only
                                  simp only [Cost.bind_val,
                                    findEntryModNameM_val (·.mod) (·.name) m' g ctx.metaEnv]
                                  rw [lvlsMatchM_val]
                                  cases lvlsMatch false
                                    (match findEntryModName (·.mod) (·.name) m' g ctx.metaEnv with
                                     | some qe => qe.levelArity | none => 0) lvls? v1Lvls with
                                  | false => rfl
                                  | true =>
                                      dsimp only
                                      exact checkV2ArgsM_val goM go hGo ctx _ v2Args (collectSApp v1).2
                  | _ => rfl
  | qvar mod g lvls? =>
      have h1 : Id.run (checkV2GlobalSpineM (fun c a b => pure (go c a b)) ctx (.qvar mod g lvls?) v2Args v1) =
          (match (collectSApp v1).1 with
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
                       | true => checkV2Args go ctx modes v2Args (collectSApp v1).2
                       | false => false
           | _ => false) := rfl
      rw [h1]
      simp only [checkV2GlobalSpineM, Cost.bind_val, collectSAppM_val v1]
      cases (collectSApp v1).1 with
      | qvar m' g' v1Lvls =>
          dsimp only
          simp only [Cost.bind_val, modNameEqM_val mod m']
          cases modNameEq mod m' with
          | false => rfl
          | true =>
              dsimp only
              simp only [Cost.bind_val, nameEqM_val g g']
              cases nameEq g g' with
              | false => rfl
              | true =>
                  dsimp only
                  simp only [Cost.bind_val,
                    findEntryModNameM_val (·.mod) (·.name) mod g ctx.metaEnv]
                  rw [lvlsMatchM_val]
                  cases lvlsMatch false
                    (match findEntryModName (·.mod) (·.name) mod g ctx.metaEnv with
                     | some qe => qe.levelArity | none => 0) lvls? v1Lvls with
                  | false => rfl
                  | true =>
                      dsimp only
                      exact checkV2ArgsM_val goM go hGo ctx _ v2Args (collectSApp v1).2
      | _ => rfl
  | _ => rfl

private theorem checkV2GlobalSpineM_cost
    (goM : ValCtx → V2Expr → SExpr → Cost Bool)
    (ctx : ValCtx) (v2Head : V2Expr) (v2Args : List V2Expr) (v1 : SExpr) :
    (checkV2GlobalSpineM (m := Cost) goM ctx v2Head v2Args v1).cost ≤
      globalSpineOverhead ctx v2Head v1 +
        match globalSpineModes? ctx v2Head (collectSApp v1).1 with
        | some modes => v2ArgsCallCost goM ctx modes v2Args (collectSApp v1).2
        | none => 0 := by
  have hSVal := collectSAppM_val v1
  have hSCost := collectSAppM_cost v1
  have hSLen := collectSApp_args_length v1
  cases v2Head with
  | var g lvls? =>
      have hMem := memNameM_cost g ctx.tctx
      have hMemVal := memNameM_val g ctx.tctx
      have hLet := letNameMatchableM_cost ctx g
      have hLetVal := letNameMatchableM_val ctx g
      have hDecl := (nameEqM_cost g ctx.declName).1
      have hDeclVal := nameEqM_val g ctx.declName
      have hRes := resolveVisibleUnqualM_cost (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g
      have hResVal := resolveVisibleUnqualM_val (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g
      simp only [checkV2GlobalSpineM, globalSpineOverhead, globalSpineModes?,
        Cost.bind_cost, Cost.tick_cost, hMemVal]
      cases memName g ctx.tctx with
      | true => cost_omega
      | false =>
          dsimp only
          simp only [Bool.not_false, Bool.true_and, Cost.bind_cost, hLetVal]
          cases letNameMatchable ctx g with
          | false => cost_omega
          | true =>
              dsimp only
              simp only [Bool.true_and, Cost.bind_cost, hDeclVal]
              cases nameEq g ctx.declName with
              | true => cost_omega
              | false =>
                  dsimp only
                  simp only [Bool.not_false, ↓reduceIte, Cost.bind_cost, hSVal, hSCost]
                  cases (collectSApp v1).1 with
                  | var g' v1Lvls =>
                      dsimp only
                      have hN := (nameEqM_cost g g').1
                      simp only [Cost.bind_cost, nameEqM_val g g']
                      cases nameEq g g' with
                      | false => cost_omega
                      | true =>
                          dsimp only
                          simp only [↓reduceIte, Cost.bind_cost, hResVal]
                          cases (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g).hit? with
                          | none => cost_omega
                          | some entry =>
                              dsimp only
                              have hLv := lvlsMatchM_cost false entry.levelArity lvls? v1Lvls
                              have hAr := checkV2ArgsM_cost goM ctx entry.modes v2Args (collectSApp v1).2
                              simp only [Cost.bind_cost, lvlsMatchM_val false entry.levelArity lvls? v1Lvls]
                              cases lvlsMatch false entry.levelArity lvls? v1Lvls <;> cost_omega
                  | qvar m' g' v1Lvls =>
                      dsimp only
                      have hN := (nameEqM_cost g g').1
                      simp only [Cost.bind_cost, nameEqM_val g g']
                      cases nameEq g g' with
                      | false => cost_omega
                      | true =>
                          dsimp only
                          simp only [↓reduceIte, Cost.bind_cost, hResVal]
                          cases resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs g with
                          | localHit _ | ambiguous | notFound => cost_omega
                          | importedHit entry =>
                              dsimp only
                              have hMod : (modNameEqM (m := Cost) entry.mod m').cost ≤ modNameStepBound m' := by
                                have h := (modNameEqM_cost entry.mod m').1
                                unfold modNameStepBound
                                omega
                              have hF := findEntryModNameM_cost (·.mod) (·.name) m' g ctx.metaEnv
                              have hFVal := findEntryModNameM_val (·.mod) (·.name) m' g ctx.metaEnv
                              simp only [Cost.bind_cost, modNameEqM_val entry.mod m']
                              cases modNameEq entry.mod m' with
                              | false => cost_omega
                              | true =>
                                  dsimp only
                                  simp only [↓reduceIte, Cost.bind_cost]
                                  rw [hFVal]
                                  cases findEntryModName (·.mod) (·.name) m' g ctx.metaEnv with
                                  | none =>
                                      dsimp only
                                      have hLv := lvlsMatchM_cost false 0 lvls? v1Lvls
                                      have hAr := checkV2ArgsM_cost goM ctx [] v2Args (collectSApp v1).2
                                      rw [lvlsMatchM_val]
                                      cases lvlsMatch false 0 lvls? v1Lvls <;> cost_omega
                                  | some qe =>
                                      dsimp only
                                      have hLv := lvlsMatchM_cost false qe.levelArity lvls? v1Lvls
                                      have hAr := checkV2ArgsM_cost goM ctx qe.modes v2Args (collectSApp v1).2
                                      rw [lvlsMatchM_val]
                                      cases lvlsMatch false qe.levelArity lvls? v1Lvls <;> cost_omega
                  | _ => cost_omega
  | qvar mod g lvls? =>
      simp only [checkV2GlobalSpineM, globalSpineOverhead, globalSpineModes?,
        Cost.bind_cost, Cost.tick_cost, hSVal, hSCost]
      cases (collectSApp v1).1 with
      | qvar m' g' v1Lvls =>
          dsimp only
          have hMod : (modNameEqM (m := Cost) mod m').cost ≤ modNameStepBound mod := by
            have h := (modNameEqM_cost mod m').1
            unfold modNameStepBound
            omega
          have hN := (nameEqM_cost g g').1
          have hF := findEntryModNameM_cost (·.mod) (·.name) mod g ctx.metaEnv
          have hFVal := findEntryModNameM_val (·.mod) (·.name) mod g ctx.metaEnv
          simp only [Cost.bind_cost, modNameEqM_val mod m']
          cases modNameEq mod m' with
          | false => cost_omega
          | true =>
              dsimp only
              simp only [Bool.true_and, Cost.bind_cost, nameEqM_val g g']
              cases nameEq g g' with
              | false => cost_omega
              | true =>
                  dsimp only
                  simp only [↓reduceIte, Cost.bind_cost]
                  rw [hFVal]
                  cases findEntryModName (·.mod) (·.name) mod g ctx.metaEnv with
                  | none =>
                      dsimp only
                      have hLv := lvlsMatchM_cost false 0 lvls? v1Lvls
                      have hAr := checkV2ArgsM_cost goM ctx [] v2Args (collectSApp v1).2
                      rw [lvlsMatchM_val]
                      cases lvlsMatch false 0 lvls? v1Lvls <;> cost_omega
                  | some qe =>
                      dsimp only
                      have hLv := lvlsMatchM_cost false qe.levelArity lvls? v1Lvls
                      have hAr := checkV2ArgsM_cost goM ctx qe.modes v2Args (collectSApp v1).2
                      rw [lvlsMatchM_val]
                      cases lvlsMatch false qe.levelArity lvls? v1Lvls <;> cost_omega
      | _ => cost_omega
  | _ => simp [checkV2GlobalSpineM, globalSpineOverhead, globalSpineModes?]

private theorem checkV2RecSelfSpineM_val (ctx : ValCtx)
    (v2Head : V2Expr) (v2Args : List V2Expr) (v1 : SExpr) :
    (checkV2RecSelfSpineM (m := Cost) ctx v2Head v2Args v1).val =
      Id.run (checkV2RecSelfSpineM ctx v2Head v2Args v1) := by
  rcases ctx with ⟨metaEnv, curMod, impMods, impSpecs, tctx, letEnv, recCtx, declName⟩
  cases recCtx with
  | none => rfl
  | some rc =>
      cases v2Head with
      | var g lvls? =>
          cases v1 with
          | var v1Name v1Lvls =>
              cases v1Lvls with
              | cons _ _ => rfl
              | nil =>
                  have h1 : Id.run (checkV2RecSelfSpineM
                        ⟨metaEnv, curMod, impMods, impSpecs, tctx, letEnv, some rc, declName⟩
                        (.var g lvls?) v2Args (.var v1Name [])) =
                      (match nameEq g rc.selfFn with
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
                                   | false => false) := rfl
                  rw [h1]
                  simp only [checkV2RecSelfSpineM, Cost.bind_val, nameEqM_val g rc.selfFn]
                  cases nameEq g rc.selfFn with
                  | false => rfl
                  | true =>
                      dsimp only
                      simp only [Cost.bind_val, nameEqM_val v1Name rc.ihVar]
                      cases nameEq v1Name rc.ihVar with
                      | false => rfl
                      | true =>
                          dsimp only
                          simp only [Cost.bind_val, recLvlsMatchM_val rc.selfLvlParams lvls?]
                          cases recLvlsMatch rc.selfLvlParams lvls? with
                          | false => rfl
                          | true =>
                              dsimp only
                              simp only [Cost.bind_val, memNameM_val rc.scrutName rc.expParams]
                              cases memName rc.scrutName rc.expParams with
                              | false => rfl
                              | true =>
                                  dsimp only
                                  exact matchRecArgsM_val rc.scrutName rc.recVar rc.expParams v2Args
          | _ => rfl
      | noImpVar g lvls? =>
          cases v1 with
          | var v1Name v1Lvls =>
              cases v1Lvls with
              | cons _ _ => rfl
              | nil =>
                  have h1 : Id.run (checkV2RecSelfSpineM
                        ⟨metaEnv, curMod, impMods, impSpecs, tctx, letEnv, some rc, declName⟩
                        (.noImpVar g lvls?) v2Args (.var v1Name [])) =
                      (match nameEq g rc.selfFn with
                       | false => false
                       | true =>
                           match nameEq v1Name rc.ihVar with
                           | false => false
                           | true =>
                               match recLvlsMatch rc.selfLvlParams lvls? with
                               | true => matchRecArgs rc.scrutName rc.recVar rc.allParams v2Args
                               | false => false) := rfl
                  rw [h1]
                  simp only [checkV2RecSelfSpineM, Cost.bind_val, nameEqM_val g rc.selfFn]
                  cases nameEq g rc.selfFn with
                  | false => rfl
                  | true =>
                      dsimp only
                      simp only [Cost.bind_val, nameEqM_val v1Name rc.ihVar]
                      cases nameEq v1Name rc.ihVar with
                      | false => rfl
                      | true =>
                          dsimp only
                          simp only [Cost.bind_val, recLvlsMatchM_val rc.selfLvlParams lvls?]
                          cases recLvlsMatch rc.selfLvlParams lvls? with
                          | false => rfl
                          | true =>
                              dsimp only
                              exact matchRecArgsM_val rc.scrutName rc.recVar rc.allParams v2Args
          | _ => rfl
      | _ => rfl

private theorem checkV2RecSelfSpineM_cost (ctx : ValCtx)
    (v2Head : V2Expr) (v2Args : List V2Expr) (v1 : SExpr) :
    (checkV2RecSelfSpineM (m := Cost) ctx v2Head v2Args v1).cost ≤
      recSelfSpineBound ctx v2Head := by
  cases hRc : ctx.recCtx with
  | none =>
      simp [checkV2RecSelfSpineM, recSelfSpineBound, hRc]
  | some rc =>
      cases v2Head with
      | var g lvls? =>
          have hSelf := (nameEqM_cost g rc.selfFn).1
          have hLvls := recLvlsMatchM_cost rc.selfLvlParams lvls?
          have hMem := memNameM_cost rc.scrutName rc.expParams
          have hArgs := matchRecArgsM_cost rc.scrutName rc.recVar rc.expParams v2Args
          cases v1 with
          | var v1Name v1Lvls =>
              cases v1Lvls with
              | cons _ _ =>
                  simp only [checkV2RecSelfSpineM, recSelfSpineBound, hRc,
                    Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]
                  omega
              | nil =>
                  have hIh := (nameEqM_cost v1Name rc.ihVar).1
                  simp only [checkV2RecSelfSpineM, recSelfSpineBound, hRc,
                    Cost.bind_cost, Cost.tick_cost]
                  cases (nameEqM (m := Cost) g rc.selfFn).val with
                  | false => cost_omega
                  | true =>
                      dsimp only
                      simp only [Cost.bind_cost]
                      cases (nameEqM (m := Cost) v1Name rc.ihVar).val with
                      | false => cost_omega
                      | true =>
                          dsimp only
                          simp only [Cost.bind_cost]
                          cases (recLvlsMatchM (m := Cost) rc.selfLvlParams lvls?).val with
                          | false => cost_omega
                          | true =>
                              dsimp only
                              simp only [Cost.bind_cost]
                              cases (memNameM (m := Cost) rc.scrutName rc.expParams).val <;> cost_omega
          | _ =>
              simp only [checkV2RecSelfSpineM, recSelfSpineBound, hRc,
                Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]
              omega
      | noImpVar g lvls? =>
          have hSelf := (nameEqM_cost g rc.selfFn).1
          have hLvls := recLvlsMatchM_cost rc.selfLvlParams lvls?
          have hArgs := matchRecArgsM_cost rc.scrutName rc.recVar rc.allParams v2Args
          cases v1 with
          | var v1Name v1Lvls =>
              cases v1Lvls with
              | cons _ _ =>
                  simp only [checkV2RecSelfSpineM, recSelfSpineBound, hRc,
                    Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]
                  omega
              | nil =>
                  have hIh := (nameEqM_cost v1Name rc.ihVar).1
                  simp only [checkV2RecSelfSpineM, recSelfSpineBound, hRc,
                    Cost.bind_cost, Cost.tick_cost]
                  cases (nameEqM (m := Cost) g rc.selfFn).val with
                  | false => cost_omega
                  | true =>
                      dsimp only
                      simp only [Cost.bind_cost]
                      cases (nameEqM (m := Cost) v1Name rc.ihVar).val with
                      | false => cost_omega
                      | true =>
                          dsimp only
                          simp only [Cost.bind_cost]
                          cases (recLvlsMatchM (m := Cost) rc.selfLvlParams lvls?).val <;> cost_omega
          | _ =>
              simp only [checkV2RecSelfSpineM, recSelfSpineBound, hRc,
                Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]
              omega
      | _ => simp [checkV2RecSelfSpineM, recSelfSpineBound, hRc]

/-- The always-`true` argument check that `checkV2AppSpineM` uses as its Branch 3 shape guard
    (issue #258) makes no costed callback calls. -/
private theorem v2ArgsCallCost_pureTrue (ctx : ValCtx) :
    ∀ (ms : List BinderMode) (v2s : List V2Expr) (v1s : List SExpr),
      v2ArgsCallCost (fun _ _ _ => (pure true : Cost Bool)) ctx ms v2s v1s = 0
  | .implicit :: ms, v2s, _ :: v1s => by
      simp only [v2ArgsCallCost]; exact v2ArgsCallCost_pureTrue ctx ms v2s v1s
  | .explicit :: ms, _ :: v2s, _ :: v1s => by
      simp only [v2ArgsCallCost, Cost.pure_cost, Nat.zero_add]
      exact v2ArgsCallCost_pureTrue ctx ms v2s v1s
  | [], _ :: v2s, _ :: v1s => by
      simp only [v2ArgsCallCost, Cost.pure_cost, Nat.zero_add]
      exact v2ArgsCallCost_pureTrue ctx [] v2s v1s
  | [], [], _ | [], _ :: _, [] => by simp [v2ArgsCallCost]
  | .implicit :: _, _, [] => by simp [v2ArgsCallCost]
  | .explicit :: _, [], _ | .explicit :: _, _ :: _, [] => by simp [v2ArgsCallCost]

/-- The Branch 3 shape guard spends at most the Branch 1 header/lookup overhead. -/
private theorem globalSpineGuardM_cost (ctx : ValCtx) (v2Head : V2Expr) (v2Args : List V2Expr)
    (v1 : SExpr) :
    (checkV2GlobalSpineM (m := Cost) (fun _ _ _ => pure true) ctx v2Head v2Args v1).cost ≤
      globalSpineOverhead ctx v2Head v1 := by
  have h := checkV2GlobalSpineM_cost (fun _ _ _ => pure true) ctx v2Head v2Args v1
  split at h
  · rw [v2ArgsCallCost_pureTrue] at h; omega
  · omega

private theorem globalSpineGuardM_val (ctx : ValCtx) (v2Head : V2Expr) (v2Args : List V2Expr)
    (v1 : SExpr) :
    (checkV2GlobalSpineM (m := Cost) (fun _ _ _ => pure true) ctx v2Head v2Args v1).val =
      Id.run (checkV2GlobalSpineM (fun _ _ _ => pure true) ctx v2Head v2Args v1) :=
  checkV2GlobalSpineM_val (fun _ _ _ => pure true) (fun _ _ _ => true) (fun _ _ _ => rfl)
    ctx v2Head v2Args v1

theorem checkV2AppSpineM_val
    (goM : ValCtx → V2Expr → SExpr → Cost Bool)
    (go : ValCtx → V2Expr → SExpr → Bool)
    (hGo : ∀ c a b, (goM c a b).val = go c a b)
    (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) :
    (checkV2AppSpineM (m := Cost) goM ctx e v1).val = checkV2AppSpine go ctx e v1 := by
  have h1 : checkV2AppSpine go ctx e v1 =
      (match Id.run (checkV2GlobalSpineM (fun c a b => pure (go c a b)) ctx (collectV2App e).1 (collectV2App e).2 v1) with
       | true => true
       | false =>
           match Id.run (checkV2RecSelfSpineM ctx (collectV2App e).1 (collectV2App e).2 v1) with
           | true => true
           | false =>
               match e, v1 with
               | .app f u, .app f' u' =>
                   match Id.run (implicitGlobalHeadFromM ctx (collectV2App e).1) with
                   | true => false
                   | false =>
                       match Id.run (checkV2GlobalSpineM (fun _ _ _ => pure true) ctx
                           (collectV2App e).1 (collectV2App e).2 v1) with
                       | true => false
                       | false =>
                           match go ctx f f' with
                           | true => go ctx u u'
                           | false => false
               | _, _ => false) := rfl
  rw [h1]
  have hPeel := collectV2AppM_val e
  have hGlob := checkV2GlobalSpineM_val goM go hGo ctx (collectV2App e).1 (collectV2App e).2 v1
  have hRec := checkV2RecSelfSpineM_val ctx (collectV2App e).1 (collectV2App e).2 v1
  have hImp := implicitGlobalHeadFromM_val ctx (collectV2App e).1
  simp only [checkV2AppSpineM, Cost.bind_val, hPeel, hGlob]
  cases Id.run (checkV2GlobalSpineM (fun c a b => pure (go c a b)) ctx (collectV2App e).1 (collectV2App e).2 v1) with
  | true => rfl
  | false =>
      dsimp only
      simp only [Cost.bind_val, hRec]
      cases Id.run (checkV2RecSelfSpineM ctx (collectV2App e).1 (collectV2App e).2 v1) with
      | true => rfl
      | false =>
          dsimp only
          cases e with
          | app f u =>
              cases v1 with
              | app f' u' =>
                  dsimp only at hImp ⊢
                  simp only [Cost.bind_val, hImp]
                  cases Id.run (implicitGlobalHeadFromM ctx (collectV2App (.app f u)).1) with
                  | true => rfl
                  | false =>
                      dsimp only
                      simp only [Cost.bind_val, globalSpineGuardM_val]
                      cases Id.run (checkV2GlobalSpineM (fun _ _ _ => pure true) ctx
                          (collectV2App (.app f u)).1 (collectV2App (.app f u)).2 (.app f' u')) with
                      | true => rfl
                      | false =>
                          dsimp only
                          simp only [Cost.bind_val, hGo ctx f f']
                          cases go ctx f f' with
                          | true => dsimp only; exact hGo ctx u u'
                          | false => rfl
              | _ => rfl
          | _ => rfl

theorem checkV2AppSpineM_cost
    (goM : ValCtx → V2Expr → SExpr → Cost Bool)
    (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) :
    (checkV2AppSpineM (m := Cost) goM ctx e v1).cost ≤
      appSpineOverhead ctx e v1 + globalSpineCallCost goM ctx e v1 +
        fallbackAppCallCost goM ctx e v1 := by
  have hPeelVal := collectV2AppM_val e
  have hPeelCost := collectV2AppM_cost e
  have hGlobCost := checkV2GlobalSpineM_cost goM ctx (collectV2App e).1 (collectV2App e).2 v1
  have hGlobVal := checkV2GlobalSpineM_val goM (fun c a b => (goM c a b).val)
    (fun _ _ _ => rfl) ctx (collectV2App e).1 (collectV2App e).2 v1
  have hRecCost := checkV2RecSelfSpineM_cost ctx (collectV2App e).1 (collectV2App e).2 v1
  have hRecVal := checkV2RecSelfSpineM_val ctx (collectV2App e).1 (collectV2App e).2 v1
  have hImpCost := implicitGlobalHeadFromM_cost ctx (collectV2App e).1
  have hImpVal := implicitGlobalHeadFromM_val ctx (collectV2App e).1
  have hAlCost := globalSpineGuardM_cost ctx (collectV2App e).1 (collectV2App e).2 v1
  have hAlVal := globalSpineGuardM_val ctx (collectV2App e).1 (collectV2App e).2 v1
  simp only [checkV2AppSpineM, appSpineOverhead, globalSpineCallCost,
    Cost.bind_cost, Cost.tick_cost, hPeelVal, hPeelCost, hGlobVal]
  cases hG : Id.run (checkV2GlobalSpineM (fun c a b => pure (goM c a b).val) ctx
      (collectV2App e).1 (collectV2App e).2 v1) with
  | true => cost_omega
  | false =>
      dsimp only
      simp only [Cost.bind_cost, hRecVal]
      cases hR : Id.run (checkV2RecSelfSpineM ctx (collectV2App e).1 (collectV2App e).2 v1) with
      | true => cost_omega
      | false =>
          dsimp only
          cases e with
          | app f u =>
              cases v1 with
              | app f' u' =>
                  dsimp only at hG hR hImpVal hImpCost hGlobCost hRecCost hAlVal hAlCost ⊢
                  simp only [fallbackAppCallCost, hG, hR, Bool.false_or, Cost.bind_cost, hImpVal]
                  cases Id.run (implicitGlobalHeadFromM ctx (collectV2App (.app f u)).1) with
                  | true => cost_omega
                  | false =>
                      dsimp only
                      simp only [Bool.false_or, Cost.bind_cost, hAlVal]
                      cases Id.run (checkV2GlobalSpineM (fun _ _ _ => pure true) ctx
                          (collectV2App (.app f u)).1 (collectV2App (.app f u)).2 (.app f' u')) with
                      | true => cost_omega
                      | false =>
                          dsimp only
                          simp only [Bool.false_eq_true, ↓reduceIte, Cost.bind_cost]
                          cases (goM ctx f f').val <;> cost_omega
              | _ => cost_omega
          | _ => cost_omega

end Feijoa.Frontend.V2
