import Feijoa.Frontend.V2.AST
import Feijoa.Frontend.V2.Struct

/-!
# Verified `V2` Statement- & `def`-Body-Skeleton Validator (`Feijoa.Frontend.V2.Validate`)

Implements ADR-15 (`docs/design/v2-elaborator.md`, validated by PoC 7):
- Validates **every** declaration's type skeleton (`V2ParamsTyMatch`) against its
  elaborated canonical `V1` `SDecl`, permitting only declared implicit-slot fills,
  `El`/code/`lift`/`.ann` wrappers, inferred path carriers (`a = b`), and explicit `_`.
- Validates **every** term-bodied transparent `def`'s computational body skeleton
  (`V2ParamsBodyMatch`), forbidding `by { ... }` in transparent `def` bodies and
  closing transparent-`def` tampering alongside theorem-statement tampering.
- Forbids named holes `.hole (some h)` everywhere in batch checking (no rule in
  `V2Matches`, plus explicit `V2Decl.hasNamedHole = false` guarding `theorem`/`opaque`
  bodies and nested `by { ... }` tactics even under untrusted `.fjc` cache hints).
- Composes `checkV2ModsMatches_sound` (`[propext]`) directly with mainline
  `Feijoa.Frontend.checkSModules_sound` (`[propext, Quot.sound]`) into
  `checkV2ValidatedModules_sound` strictly within **`[propext, Quot.sound]`**.
-/

namespace Feijoa.Frontend.V2

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend

/-! ## 1. Factored Leaf/Op Matchers (`V2Leaf`, `V2UnOp`, `V2BinOp`) -/

/-- Exact leaf correspondence, permitting Tarski code reification (`Nat ↔ cNat l`, etc.). -/
def leafMatches (k : V2Leaf) (v1 : SExpr) : Bool :=
  match k, v1 with
  | .empty, .empty | .empty, .cEmpty _ => true
  | .unit, .unit | .unit, .cUnit _ => true
  | .bool, .bool | .bool, .cBool _ => true
  | .nat, .nat | .nat, .cNat _ => true
  | .s1, .s1 | .s1, .cS1 _ => true
  | .u l, .u l' => decide (l = l')
  | .u j, .cU _ j' => decide (j = j')
  | .cEmpty l, .cEmpty l' | .cUnit l, .cUnit l' | .cBool l, .cBool l'
  | .cNat l, .cNat l' | .cS1 l, .cS1 l' => decide (l = l')
  | .cU l j, .cU l' j' => decide (l = l') && decide (j = j')
  | .tt, .tt | .true, .true | .false, .false | .zero, .zero
  | .nil, .nil | .base, .base | .north, .north | .south, .south | .abort, .abort => true
  | .natLit a, .natLit b => decide (a = b)
  | .loop r, .loop r' => decide (r = r')
  | _, _ => false

/-- Exact unary operator correspondence, permitting `List ↔ cList`, `Susp ↔ cSusp`, and `Trunc ↔ cTrunc`. -/
def unOpUnwrap (op : V2UnOp) (v1 : SExpr) : Option SExpr :=
  match op, v1 with
  | .el, .el a | .lift, .lift a
  | .list, .list a | .list, .cList a | .cList, .cList a
  | .susp, .susp a | .susp, .cSusp a | .cSusp, .cSusp a
  | .trunc, .trunc a | .trunc, .cTrunc a | .cTrunc, .cTrunc a | .inTrunc, .inTrunc a
  | .quotIn, .quotIn a
  | .inlP, .inlP a | .inrP, .inrP a
  | .succ, .succ a | .inl, .inl a | .inr, .inr a | .fst, .fst a | .snd, .snd a => some a
  | .papp r, .papp p r' => if decide (r = r') then some p else none
  | .merid r, .merid a r' => if decide (r = r') then some a else none
  | .idIn φ, .idIn φ' p => if scofAlphaEq [] φ φ' then some p else none
  | _, _ => none

/-- Exact binary operator correspondence, permitting `Sum ↔ cSum`. -/
def binOpUnwrap (op : V2BinOp) (v1 : SExpr) : Option (SExpr × SExpr) :=
  match op, v1 with
  | .sum, .sum a b | .sum, .cSum a b | .cSum, .cSum a b
  | .cons, .cons a b | .pair, .pair a b | .ann, .ann a b => some (a, b)
  | .squash r, .squash x y r' => if decide (r = r') then some (x, y) else none
  | _, _ => none

/-! ## 2. Validation Context & Spine Helpers -/

def memName (x : Name) : List Name → Bool
  | [] => false
  | y :: ys => if nameEq x y then true else memName x ys

def distinctNames : List Name → Bool
  | [] => true
  | x :: xs => !memName x xs && distinctNames xs

/-- Enclosing declaration parameter info for validating structural self-recursion.
    Only populated when `allParams` are pairwise distinct and disjoint from `selfFn`,
    and cleared whenever any local binder or `let` shadows `selfFn` or any parameter in `allParams`. -/
structure SelfDeclInfo where
  selfFn : Name
  selfLvlParams : List Name
  expParams : List Name
  allParams : List Name
  outerLetRhs : List V2Expr := []

/-- Pattern binders `pats` and IH binder `r` of a recursive `match` may not shadow
    `selfFn`, any non-scrutinee parameter, or (for `r`) the scrutinee/pattern binders or `_`. -/
def recBindersSafe (sd : SelfDeclInfo) (scrutName : Name) (pats : List Name) (r : Name) : Bool :=
  !nameEq r wildcardName && !nameEq r sd.selfFn && !memName r sd.allParams && !memName r pats &&
  pats.all (fun p => !nameEq p sd.selfFn && !(memName p sd.allParams && !nameEq p scrutName))

/-- Active structural self-recursion context bound inside a `match` on a live declaration param. -/
structure RecCtx where
  selfFn : Name
  selfLvlParams : List Name
  expParams : List Name
  allParams : List Name
  scrutName : Name
  recVar : Name
  ihVar : Name
  deriving DecidableEq, Repr

/-- Scoped entry in `ValCtx.letEnv`:
    - `bound`: a real `V1`+`V2` (or `V1`-only) term binder of this name shadowing outer `let`s;
    - `zeta e rc?`: an active `V2`-only zeta-expanded `let` binding carrying its definition-site
      recursion context `rc?`;
    - `blocked`: a zeta-`let` whose expansion was invalidated by a later binder capturing its RHS.
    Keeping blocked markers in place inside the stack (rather than in a flat list) ensures a later
    `let x := ...` never unblocks an outer `let y := x` whose own `x` was already captured. -/
inductive LetSlot where
  | bound
  | zeta (e : V2Expr) (rc? : Option RecCtx)
  | blocked

def lookupLet (x : Name) : List (Name × LetSlot) → Option (LetSlot × List (Name × LetSlot))
  | [] => none
  | (y, s) :: rest => if nameEq x y then some (s, rest) else lookupLet x rest

def collectV2AppAux : V2Expr → List V2Expr → V2Expr × List V2Expr
  | .app f u, acc => collectV2AppAux f (u :: acc)
  | e, acc => (e, acc)

def collectV2App (e : V2Expr) : V2Expr × List V2Expr := collectV2AppAux e []

def collectSAppAux : SExpr → List SExpr → SExpr × List SExpr
  | .app f u, acc => collectSAppAux f (u :: acc)
  | e, acc => (e, acc)

def collectSApp (e : SExpr) : SExpr × List SExpr := collectSAppAux e []

/-- Universe-level instantiation check for surface variable / global references:
    - Local variables (term-bound or `let`-bound) must carry no level arguments in either `V2` or `V1`.
    - Explicit `V2` instantiations `.{l1, ...}` must match `V1` syntactically and match declared `arity`.
    - Omitted `V2` instantiations (`none`, elaborator-inferred) must still match declared `arity`. -/
def lvlsMatch (isLocal : Bool) (arity : Nat)
    (v2Lvls? : Option (List SLvl)) (v1Lvls : List SLvl) : Bool :=
  if isLocal then
    v2Lvls?.isNone && v1Lvls.isEmpty
  else
    match v2Lvls? with
    | some ls => decide (ls = v1Lvls) && decide (v1Lvls.length = arity)
    | none => decide (v1Lvls.length = arity)

/-- Lazy variant of `lvlsMatch` that skips evaluating `arity ()` on local variables. -/
def lvlsMatchLazy (isLocal : Bool) (arity : Unit → Nat)
    (v2Lvls? : Option (List SLvl)) (v1Lvls : List SLvl) : Bool :=
  if isLocal then
    v2Lvls?.isNone && v1Lvls.isEmpty
  else
    lvlsMatch false (arity ()) v2Lvls? v1Lvls

theorem lvlsMatchLazy_eq (isLocal : Bool) (arity : Unit → Nat)
    (v2Lvls? : Option (List SLvl)) (v1Lvls : List SLvl) :
    lvlsMatchLazy isLocal arity v2Lvls? v1Lvls = lvlsMatch isLocal (arity ()) v2Lvls? v1Lvls := by
  cases isLocal <;> rfl

/-- Structural self-call level-instantiation check: either omitted (`none`) or
    passing the enclosing declaration's own level parameters unchanged in exact order. -/
def recLvlsMatch (selfLvlParams : List Name) (v2Lvls? : Option (List SLvl)) : Bool :=
  match v2Lvls? with
  | none => true
  | some ls => decide (ls = selfLvlParams.map SLvl.var)

structure ValCtx where
  metaEnv : V2MetaEnv
  curMod : ModName
  impMods : List ModName
  impSpecs : List V2ImportSpec
  tctx : List Name
  letEnv : List (Name × LetSlot)
  recCtx : Option RecCtx
  /-- The declaration being checked. Its unqualified name, unless a local binder shadows it,
      never matches a global (`isOwnDeclName`). -/
  declName : Name

/-- Whether unqualified name `x` is permitted as a `.var x` reference in `ctx`:
    either locally bound (`memName x ctx.tctx`), declared in `curMod`, or uniquely exposed
    by `ctx.impSpecs` (`Phase 11.4`). Short-circuits on locals with zero `metaEnv` scans. -/
def varVisibleUnqual (ctx : ValCtx) (x : Name) : Bool :=
  if memName x ctx.tctx then true
  else
    match resolveMetaUnqual ctx.metaEnv ctx.curMod ctx.impSpecs x with
    | .inCurMod _ | .uniqueImport _ => true
    | .ambiguous | .none => false

/-- Whether unqualified name `x` resolves exclusively to imported module `m` under `ctx.impSpecs`
    (never locally bound, never declared in `curMod`). -/
def varResolvesToImport (ctx : ValCtx) (m : ModName) (x : Name) : Bool :=
  if memName x ctx.tctx then false
  else
    match resolveMetaUnqual ctx.metaEnv ctx.curMod ctx.impSpecs x with
    | .uniqueImport e => modNameEq e.mod m
    | .inCurMod _ | .ambiguous | .none => false

/-- Exact 1-to-1 structural self-call argument check: `v2Args` must match `params` in length,
    passing `.var recVar none` at `scrutName` and `.var p none` unchanged at every other parameter slot. -/
def matchRecArgs (scrutName recVar : Name) : List Name → List V2Expr → Bool
  | [], [] => true
  | p :: ps, .var a none :: as =>
      !nameEq a wildcardName &&
      (if nameEq p scrutName then nameEq a recVar else nameEq a p) &&
      matchRecArgs scrutName recVar ps as
  | _, _ => false

/-- Check whether dimension variable `d` occurs free in an `SDim`. -/
def sDimHasVar (d : Name) : SDim → Bool
  | .zero | .one => false
  | .var i => nameEq d i

/-- Check whether dimension variable `d` occurs free in an `SCof`. -/
def sCofHasDim (d : Name) : SCof → Bool
  | .eq r s => sDimHasVar d r || sDimHasVar d s
  | .or a b | .and a b => sCofHasDim d a || sCofHasDim d b
  | .all i a => !nameEq d i && sCofHasDim d a

/-- Check whether dimension variable `d` occurs free in a canonical `V1` `SExpr`. -/
def sExprDimFree (d : Name) : SExpr → Bool
  | .empty | .unit | .bool | .nat | .var _ _ | .qvar _ _ _ | .tt | .true | .false
  | .zero | .natLit _ | .abort | .u _ | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _
  | .nil | .s1 | .cS1 _ | .base | .north | .south => false
  | .loop r => sDimHasVar d r
  | .succ a | .inl a | .inr a | .fst a | .snd a | .el a | .lift a
  | .list a | .cList a | .susp a | .cSusp a | .trunc a | .cTrunc a | .inTrunc a =>
      sExprDimFree d a
  | .sum a b | .pi _ a b | .sigma _ a b | .lam _ a b | .app a b | .pair a b
  | .ann a b | .cSum a b | .cPi _ a b | .cSigma _ a b | .cons a b | .emptyRec _ a b =>
      sExprDimFree d a || sExprDimFree d b
  | .pathP i A a0 a1 | .cPathP i A a0 a1 =>
      (!nameEq d i && sExprDimFree d A) || sExprDimFree d a0 || sExprDimFree d a1
  | .plam i t => !nameEq d i && sExprDimFree d t
  | .papp p r | .merid p r => sExprDimFree d p || sDimHasVar d r
  | .squash x y r => sExprDimFree d x || sExprDimFree d y || sDimHasVar d r
  | .split φ t ψ u => sCofHasDim d φ || sExprDimFree d t || sCofHasDim d ψ || sExprDimFree d u
  | .glue φ T e B | .cGlue φ T e B =>
      sCofHasDim d φ || sExprDimFree d T || sExprDimFree d e || sExprDimFree d B
  | .glueTm φ T e t B a =>
      sCofHasDim d φ || sExprDimFree d T || sExprDimFree d e ||
      sExprDimFree d t || sExprDimFree d B || sExprDimFree d a
  | .unglue φ e B g => sCofHasDim d φ || sExprDimFree d e || sExprDimFree d B || sExprDimFree d g
  | .com i A r r' φ j t b =>
      (!nameEq d i && sExprDimFree d A) || sDimHasVar d r || sDimHasVar d r' ||
      sCofHasDim d φ || (!nameEq d j && sExprDimFree d t) || sExprDimFree d b
  | .fhcom A r r' φ j t b | .hcom A r r' φ j t b =>
      sExprDimFree d A || sDimHasVar d r || sDimHasVar d r' ||
      sCofHasDim d φ || (!nameEq d j && sExprDimFree d t) || sExprDimFree d b
  | .coe i A r r' b | .coeSusp i A r r' b | .coeTrunc i A r r' b =>
      (!nameEq d i && sExprDimFree d A) || sDimHasVar d r || sDimHasVar d r' || sExprDimFree d b
  | .boolRec _ C t u0 u1 | .natRec _ C t _ _ u0 u1 | .sumRec _ C _ t _ u0 u1
  | .listRec _ C t _ _ _ u0 u1 | .truncRec _ C _ t u0 u1 =>
      sExprDimFree d C || sExprDimFree d t || sExprDimFree d u0 || sExprDimFree d u1
  | .s1Rec _ C b i l sc =>
      sExprDimFree d C || sExprDimFree d b || (!nameEq d i && sExprDimFree d l) || sExprDimFree d sc
  | .suspRec _ C nT sT _ i m sc =>
      sExprDimFree d C || sExprDimFree d nT || sExprDimFree d sT ||
      (!nameEq d i && sExprDimFree d m) || sExprDimFree d sc
  | .id A a0 a1 | .cId A a0 a1 =>
      sExprDimFree d A || sExprDimFree d a0 || sExprDimFree d a1
  | .idIn φ p => sCofHasDim d φ || sExprDimFree d p
  | .idRec _ _ C A a0 dT e =>
      sExprDimFree d C || sExprDimFree d A || sExprDimFree d a0 || sExprDimFree d dT || sExprDimFree d e
  | .coeId i A a0 a1 r r' b =>
      (!nameEq d i && (sExprDimFree d A || sExprDimFree d a0 || sExprDimFree d a1)) ||
      sDimHasVar d r || sDimHasVar d r' || sExprDimFree d b
  | .quot A _ _ R | .cQuot A _ _ R => sExprDimFree d A || sExprDimFree d R
  | .quotIn a => sExprDimFree d a
  | .quotEq a0 a1 rel r =>
      sExprDimFree d a0 || sExprDimFree d a1 || sExprDimFree d rel || sDimHasVar d r
  | .quotTrunc x y p q r s =>
      sExprDimFree d x || sExprDimFree d y || sExprDimFree d p || sExprDimFree d q ||
      sDimHasVar d r || sDimHasVar d s
  | .quotRec _ C _ f eq tr sc =>
      sExprDimFree d C || sExprDimFree d f || sExprDimFree d eq || sExprDimFree d tr || sExprDimFree d sc
  | .coeQuot i A _ _ R r r' b =>
      (!nameEq d i && (sExprDimFree d A || sExprDimFree d R)) ||
      sDimHasVar d r || sDimHasVar d r' || sExprDimFree d b
  | .pushout A B C f g | .cPushout A B C f g =>
      sExprDimFree d A || sExprDimFree d B || sExprDimFree d C || sExprDimFree d f || sExprDimFree d g
  | .inlP a | .inrP a => sExprDimFree d a
  | .glueP f g c r =>
      sExprDimFree d f || sExprDimFree d g || sExprDimFree d c || sDimHasVar d r
  | .pushoutRec _ M _ fl _ fr _ i fg sc =>
      sExprDimFree d M || sExprDimFree d fl || sExprDimFree d fr ||
      (!nameEq d i && sExprDimFree d fg) || sExprDimFree d sc
  | .coePushout i A B C f g r r' b =>
      (!nameEq d i && (sExprDimFree d A || sExprDimFree d B || sExprDimFree d C ||
        sExprDimFree d f || sExprDimFree d g)) ||
      sDimHasVar d r || sDimHasVar d r' || sExprDimFree d b

/-- `true` iff dimension binder `i` does NOT occur free in `e` (enforcing non-dependent `Path`/`=`). -/
def dimNotFreeIn (i : Name) (e : SExpr) : Bool := !sExprDimFree i e

/-- Check whether term variable `v` occurs free in a canonical `V1` `SExpr`. -/
def sExprVarFree (v : Name) : SExpr → Bool
  | .var x _ => nameEq v x
  | .empty | .unit | .bool | .nat | .qvar _ _ _ | .tt | .true | .false | .zero | .natLit _
  | .abort | .u _ | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _
  | .nil | .s1 | .cS1 _ | .base | .loop _ | .north | .south => false
  | .succ a | .inl a | .inr a | .fst a | .snd a | .plam _ a | .papp a _
  | .el a | .lift a | .list a | .cList a | .susp a | .cSusp a | .merid a _
  | .trunc a | .cTrunc a | .inTrunc a | .quotIn a | .inlP a | .inrP a => sExprVarFree v a
  | .sum a b | .app a b | .pair a b | .split _ a _ b | .coe _ a _ _ b
  | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b | .squash a b _
  | .ann a b | .cSum a b | .cons a b => sExprVarFree v a || sExprVarFree v b
  | .pi x a b | .sigma x a b | .lam x a b | .cPi x a b | .cSigma x a b =>
      sExprVarFree v a || (!nameEq v x && sExprVarFree v b)
  | .quot a x y r | .cQuot a x y r =>
      sExprVarFree v a || (!nameEq v x && !nameEq v y && sExprVarFree v r)
  | .pathP _ a b c | .cPathP _ a b c | .glue _ a b c | .cGlue _ a b c
  | .unglue _ a b c | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c
  | .quotEq a b c _ | .glueP a b c _ =>
      sExprVarFree v a || sExprVarFree v b || sExprVarFree v c
  | .glueTm _ a b c d e | .pushout a b c d e | .cPushout a b c d e =>
      sExprVarFree v a || sExprVarFree v b || sExprVarFree v c || sExprVarFree v d || sExprVarFree v e
  | .emptyRec x C t => (!nameEq v x && sExprVarFree v C) || sExprVarFree v t
  | .boolRec x C t u0 u1 =>
      (!nameEq v x && sExprVarFree v C) || sExprVarFree v t || sExprVarFree v u0 || sExprVarFree v u1
  | .natRec x C z k r s t =>
      (!nameEq v x && sExprVarFree v C) || sExprVarFree v z ||
      (!nameEq v k && !nameEq v r && sExprVarFree v s) || sExprVarFree v t
  | .sumRec x C a u b w t =>
      (!nameEq v x && sExprVarFree v C) || (!nameEq v a && sExprVarFree v u) ||
      (!nameEq v b && sExprVarFree v w) || sExprVarFree v t
  | .listRec x C z h t r c xs =>
      (!nameEq v x && sExprVarFree v C) || sExprVarFree v z ||
      (!nameEq v h && !nameEq v t && !nameEq v r && sExprVarFree v c) || sExprVarFree v xs
  | .s1Rec x C b _ l sc =>
      (!nameEq v x && sExprVarFree v C) || sExprVarFree v b || sExprVarFree v l || sExprVarFree v sc
  | .suspRec x C nT sT a _ m sc =>
      (!nameEq v x && sExprVarFree v C) || sExprVarFree v nT || sExprVarFree v sT ||
      (!nameEq v a && sExprVarFree v m) || sExprVarFree v sc
  | .truncRec x C a f sq sc =>
      (!nameEq v x && sExprVarFree v C) || (!nameEq v a && sExprVarFree v f) ||
      sExprVarFree v sq || sExprVarFree v sc
  | .id A a0 a1 | .cId A a0 a1 =>
      sExprVarFree v A || sExprVarFree v a0 || sExprVarFree v a1
  | .idIn _ p => sExprVarFree v p
  | .idRec y p C A a0 dT e =>
      (!nameEq v y && !nameEq v p && sExprVarFree v C) ||
      sExprVarFree v A || sExprVarFree v a0 || sExprVarFree v dT || sExprVarFree v e
  | .coeId _ A a0 a1 _ _ b | .quotTrunc A a0 a1 b _ _ =>
      sExprVarFree v A || sExprVarFree v a0 || sExprVarFree v a1 || sExprVarFree v b
  | .quotRec x C a f eq tr sc =>
      (!nameEq v x && sExprVarFree v C) || (!nameEq v a && sExprVarFree v f) ||
      sExprVarFree v eq || sExprVarFree v tr || sExprVarFree v sc
  | .coeQuot _ A x y R _ _ b =>
      sExprVarFree v A || (!nameEq v x && !nameEq v y && sExprVarFree v R) || sExprVarFree v b
  | .pushoutRec x M a fl b fr c _ fg sc =>
      (!nameEq v x && sExprVarFree v M) || (!nameEq v a && sExprVarFree v fl) ||
      (!nameEq v b && sExprVarFree v fr) || (!nameEq v c && sExprVarFree v fg) || sExprVarFree v sc
  | .coePushout _ A B C f g _ _ b =>
      sExprVarFree v A || sExprVarFree v B || sExprVarFree v C ||
      sExprVarFree v f || sExprVarFree v g || sExprVarFree v b

/-- `true` iff term binder `x` does NOT occur free in `e` (preventing `->`/`*` binder capture). -/
def varNotFreeIn (x : Name) (e : SExpr) : Bool := !sExprVarFree x e

/-- `true` iff `v` occurs free in any `let`-bound RHS in `letEnv` (closing indirect zeta-capture
    attacks when elaborating wildcard binders `fun _ => body` into fresh names `_w<k>`). -/
def letEnvVarFree (v : Name) : List (Name × LetSlot) → Bool
  | [] => false
  | (_, .zeta e _) :: rest => v2VarFree v e || letEnvVarFree v rest
  | (_, _) :: rest => letEnvVarFree v rest

/-! ### Binder hygiene for zeta-expanded `let` (defects `D4`–`D5`, 2026-11-26 review; Issue #16)

`V2Matches` relates *named* terms. A zeta-expanded `let` has no `V1` binder, so every binder
the `V1` side introduces is tracked in the scoped stack `ValCtx.letEnv : List (Name × LetSlot)`:

- a new term binder `x` prepends `(x, .bound)` (shadowing outer `let`s named `x`), and replaces
  every older active `.zeta e rc?` whose right-hand side mentions `x` with `.blocked` in place
  (clearing any saved `rc?` whose `ihVar` is shadowed by `x`);
- a new dimension binder `i` replaces every active `.zeta e rc?` whose right-hand side mentions `i`
  with `.blocked` in place;
- an active or `.blocked` zeta-`let` name is never matched by name (`nameMatchable`).

`v2DimOccurs` is deliberately conservative: it ignores dimension binders inside the
right-hand side, which can only block more expansions. -/

def v2LeafDimOccurs (d : Name) : V2Leaf → Bool
  | .loop r => sDimHasVar d r
  | _ => false

def v2UnOpDimOccurs (d : Name) : V2UnOp → Bool
  | .papp r | .merid r => sDimHasVar d r
  | .idIn φ => sCofHasDim d φ
  | _ => false

def v2BinOpDimOccurs (d : Name) : V2BinOp → Bool
  | .squash r => sDimHasVar d r
  | _ => false

mutual
  /-- Conservative check that dimension name `d` is mentioned anywhere in a `V2Expr`. -/
  def v2DimOccurs (d : Name) : V2Expr → Bool
    | .leaf k => v2LeafDimOccurs d k
    | .unOp op a => v2UnOpDimOccurs d op || v2DimOccurs d a
    | .binOp op a b => v2BinOpDimOccurs d op || v2DimOccurs d a || v2DimOccurs d b
    | .var _ _ | .qvar _ _ _ | .noImpVar _ _ | .noImpQVar _ _ _ | .hole _ => false
    | .byTactics _ => true
    | .plam _ a | .proj a _ => v2DimOccurs d a
    | .pi _ _ a b | .sigma _ a b | .cPi _ a b | .cSigma _ a b
    | .quot a _ _ b | .cQuot a _ _ b
    | .arrow a b | .prod a b | .app a b | .eqPath a b =>
        v2DimOccurs d a || v2DimOccurs d b
    | .lam _ A? b => v2OptDimOccurs d A? || v2DimOccurs d b
    | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .path a b c =>
        v2DimOccurs d a || v2DimOccurs d b || v2DimOccurs d c
    | .quotEq a b c r =>
        sDimHasVar d r || v2DimOccurs d a || v2DimOccurs d b || v2DimOccurs d c
    | .quotTrunc a b c e r s =>
        sDimHasVar d r || sDimHasVar d s ||
        v2DimOccurs d a || v2DimOccurs d b || v2DimOccurs d c || v2DimOccurs d e
    | .pushout a b c f g | .cPushout a b c f g =>
        v2DimOccurs d a || v2DimOccurs d b || v2DimOccurs d c || v2DimOccurs d f || v2DimOccurs d g
    | .glueP f? g? c r =>
        sDimHasVar d r || v2OptDimOccurs d f? || v2OptDimOccurs d g? || v2DimOccurs d c
    | .split φ a ψ b => sCofHasDim d φ || sCofHasDim d ψ || v2DimOccurs d a || v2DimOccurs d b
    | .glue φ a b c | .cGlue φ a b c | .unglue φ a b c =>
        sCofHasDim d φ || v2DimOccurs d a || v2DimOccurs d b || v2DimOccurs d c
    | .glueTm φ a b c e f =>
        sCofHasDim d φ || v2DimOccurs d a || v2DimOccurs d b || v2DimOccurs d c ||
        v2DimOccurs d e || v2DimOccurs d f
    | .com _ a r r' φ _ b c | .fhcom a r r' φ _ b c | .hcom a r r' φ _ b c =>
        sDimHasVar d r || sDimHasVar d r' || sCofHasDim d φ ||
        v2DimOccurs d a || v2DimOccurs d b || v2DimOccurs d c
    | .coe _ a r r' b | .coeSusp _ a r r' b | .coeTrunc _ a r r' b =>
        sDimHasVar d r || sDimHasVar d r' || v2DimOccurs d a || v2DimOccurs d b
    | .coeId _ a b c r r' e =>
        sDimHasVar d r || sDimHasVar d r' ||
        v2DimOccurs d a || v2DimOccurs d b || v2DimOccurs d c || v2DimOccurs d e
    | .coeQuot _ a _ _ b r r' c =>
        sDimHasVar d r || sDimHasVar d r' ||
        v2DimOccurs d a || v2DimOccurs d b || v2DimOccurs d c
    | .coePushout _ a b c f g r r' e =>
        sDimHasVar d r || sDimHasVar d r' ||
        v2DimOccurs d a || v2DimOccurs d b || v2DimOccurs d c ||
        v2DimOccurs d f || v2DimOccurs d g || v2DimOccurs d e
    | .emptyRec m? t => v2MotiveDimOccurs d m? || v2DimOccurs d t
    | .boolRec m? t u0 u1 =>
        v2MotiveDimOccurs d m? || v2DimOccurs d t || v2DimOccurs d u0 || v2DimOccurs d u1
    | .natRec m? z _ _ s t =>
        v2MotiveDimOccurs d m? || v2DimOccurs d z || v2DimOccurs d s || v2DimOccurs d t
    | .sumRec m? _ u _ w t =>
        v2MotiveDimOccurs d m? || v2DimOccurs d u || v2DimOccurs d w || v2DimOccurs d t
    | .listRec m? z _ _ _ c xs =>
        v2MotiveDimOccurs d m? || v2DimOccurs d z || v2DimOccurs d c || v2DimOccurs d xs
    | .s1Rec m? b _ l sc =>
        v2MotiveDimOccurs d m? || v2DimOccurs d b || v2DimOccurs d l || v2DimOccurs d sc
    | .suspRec m? nT sT _ _ m sc =>
        v2MotiveDimOccurs d m? || v2DimOccurs d nT || v2DimOccurs d sT ||
        v2DimOccurs d m || v2DimOccurs d sc
    | .truncRec m? _ f sq sc =>
        v2MotiveDimOccurs d m? || v2DimOccurs d f || v2DimOccurs d sq || v2DimOccurs d sc
    | .idRec _ _ C A a0 dT e =>
        v2DimOccurs d C || v2DimOccurs d A || v2DimOccurs d a0 || v2DimOccurs d dT || v2DimOccurs d e
    | .quotRec m? _ f eq tr sc =>
        v2MotiveDimOccurs d m? || v2DimOccurs d f || v2DimOccurs d eq || v2DimOccurs d tr || v2DimOccurs d sc
    | .pushoutRec m? _ fl _ fr _ _ fg sc =>
        v2MotiveDimOccurs d m? || v2DimOccurs d fl || v2DimOccurs d fr || v2DimOccurs d fg || v2DimOccurs d sc
    | .letIn _ ty? e body => v2OptDimOccurs d ty? || v2DimOccurs d e || v2DimOccurs d body
    | .matchExpr sc m? brs => v2DimOccurs d sc || v2MotiveDimOccurs d m? || v2BranchesDimOccurs d brs

  def v2OptDimOccurs (d : Name) : Option V2Expr → Bool
    | none => false
    | some e => v2DimOccurs d e

  def v2MotiveDimOccurs (d : Name) : Option (Name × V2Expr) → Bool
    | none => false
    | some (_, C) => v2DimOccurs d C

  def v2BranchesDimOccurs (d : Name) : List (V2Pat × V2Expr) → Bool
    | [] => false
    | (_, b) :: rest => v2DimOccurs d b || v2BranchesDimOccurs d rest
end

/-- Clear `recCtx` if binder `x` shadows `selfFn`, `recVar`, `ihVar`, or any non-scrutinee param. -/
def clearRecOn (x : Name) (rc? : Option RecCtx) : Option RecCtx :=
  rc?.bind fun rc =>
    if nameEq x rc.selfFn || nameEq x rc.recVar || nameEq x rc.ihVar ||
       (memName x rc.allParams && !nameEq x rc.scrutName) then none
    else some rc

/-- Push a real term binder `x` onto `letEnv`, marking in place every active zeta-`let`
    whose right-hand side mentions `x` as `.blocked`, and clearing any saved `recCtx` whose
    `ihVar` is shadowed by `x`. -/
def letEnvBindVar (x : Name) (env : List (Name × LetSlot)) : List (Name × LetSlot) :=
  (x, .bound) :: env.map fun p =>
    match p.2 with
    | .zeta e rc? =>
        if v2VarFree x e then (p.1, .blocked)
        else (p.1, .zeta e (rc?.bind fun rc => if nameEq x rc.ihVar then none else some rc))
    | s => (p.1, s)

/-- Enter a dimension binder `i`: mark in place every active zeta-`let` whose right-hand side
    mentions `i` as `.blocked`. -/
def letEnvBindDim (i : Name) (env : List (Name × LetSlot)) : List (Name × LetSlot) :=
  env.map fun p =>
    match p.2 with
    | .zeta e rc? => if v2DimOccurs i e then (p.1, .blocked) else (p.1, .zeta e rc?)
    | s => (p.1, s)

/-- Bind one top-level declaration parameter. -/
def ValCtx.bindParam (ctx : ValCtx) (x : Name) : ValCtx :=
  { ctx with
    tctx := x :: ctx.tctx
    letEnv := letEnvBindVar x ctx.letEnv }

/-- Bind a local variable inside an expression body:
    - pushes `(x, .bound)` onto `letEnv` and marks every active zeta-`let` whose RHS mentions `x`
      as `.blocked` in place (closing direct and transitive zeta-capture attacks),
    - invalidates `recCtx` if `x` shadows `selfFn`, `recVar`, `ihVar`, or any non-scrutinee param. -/
def ValCtx.bindVar (ctx : ValCtx) (x : Name) : ValCtx :=
  { ctx with
    tctx := x :: ctx.tctx
    letEnv := letEnvBindVar x ctx.letEnv
    recCtx := clearRecOn x ctx.recCtx }

/-- Enter a dimension binder `i`: every zeta-`let` whose right-hand side mentions `i` is blocked. -/
def ValCtx.bindDim (ctx : ValCtx) (i : Name) : ValCtx :=
  { ctx with letEnv := letEnvBindDim i ctx.letEnv }

/-- Enter the body of a zeta-expanded `let x := e`. The `V2` name `x` is rebound, so it shadows
    the recursion variables exactly as a binder does. -/
def ValCtx.bindLet (ctx : ValCtx) (x : Name) (e : V2Expr) : ValCtx :=
  { ctx with
    letEnv := (x, .zeta e ctx.recCtx) :: ctx.letEnv
    recCtx := clearRecOn x ctx.recCtx }

def ValCtx.withRec (ctx : ValCtx) (rc : Option RecCtx) : ValCtx := { ctx with recCtx := rc }

/-- The constructor form the scrutinee takes in the step branch of a `Nat` match: `succ k`. -/
def natStepScrut (k : Name) : V2Expr := .unOp .succ (.var k none)

/-- The constructor form the scrutinee takes in the step branch of a `List` match: `cons h t`. -/
def listStepScrut (h t : Name) : V2Expr := .binOp .cons (.var h none) (.var t none)

/-- Enter a branch of a root-level structurally recursive `match` on `scrutName` (issue #38).
    Inside the branch the author's `scrutName` denotes the current call's argument, which is the
    branch's constructor form `rhs` (`zero`/`succ k`, `nil`/`cons h t`), so it is bound as a
    zeta-`let` to `rhs`. When a pattern binder in `pats` reuses the name, the name refers to that
    binder instead and nothing is bound. -/
def ValCtx.bindScrut (ctx : ValCtx) (scrutName : Name) (pats : List Name) (rhs : V2Expr) : ValCtx :=
  if pats.any (nameEq · scrutName) then ctx else ctx.bindLet scrutName rhs

/-- When a recursive step branch uses the scrutinee, the scrutinee stands for the constructor
    form over the pattern binders (`natStepScrut k`, `listStepScrut h t`), so those binders must
    be distinct names and not `_`: neither `cons _ t` nor `cons h h` can name `cons hd tl`
    (issue #38, PR #40 review). Nothing is required when a pattern binder reuses the scrutinee's
    name, or when the step branch does not use the scrutinee. -/
def scrutBindersOk (scrutName : Name) (pats : List Name) (step : V2Expr) : Bool :=
  pats.any (nameEq · scrutName) || !v2VarFree scrutName step ||
    (distinctNames pats && !pats.any (nameEq · wildcardName))

/-- The `letEnv` half of `nameMatchable`: the nearest entry for `x` is neither an active
    zeta-`let` (which has no `V1` binder) nor a `.blocked` zeta-`let`. -/
def letNameMatchable (ctx : ValCtx) (x : Name) : Bool :=
  match lookupLet x ctx.letEnv with
  | none | some (.bound, _) => true
  | some (.zeta _ _, _) | some (.blocked, _) => false

/-- Whether `x` is the unqualified name of the declaration being checked and no local binder
    shadows it. Inside a declaration that name means the declaration itself: the elaborator
    reads it as a structural self-call (`recSelfCall`) or reports an error, even when an import
    exports the same name (issue #230). So it never matches a global. -/
def isOwnDeclName (ctx : ValCtx) (x : Name) : Bool :=
  nameEq x ctx.declName && !memName x ctx.tctx

/-- A `V2` variable may be matched *by name* only if its nearest entry in `letEnv` is neither
    an active zeta-`let` nor a `.blocked` zeta-`let` (`letNameMatchable`), and it is not the
    declaration's own unshadowed name (`isOwnDeclName`). -/
def nameMatchable (ctx : ValCtx) (x : Name) : Bool :=
  letNameMatchable ctx x && !isOwnDeclName ctx x

/-- Whether a list of binder modes contains an implicit one (structural, so the application
    checker stays free of decidable-equality instances). -/
def hasImplicitMode : List BinderMode → Bool
  | [] => false
  | .implicit :: _ => true
  | .explicit :: ms => hasImplicitMode ms

/-- Whether the spine of `e` is headed by a global with an implicit parameter: a qualified name,
    or an unqualified one that no local binder or `let` has and that is not the declaration's own
    name (which matches only as a self-call, `isOwnDeclName`). Such an application places its
    implicit slots by binder mode (`globalApp`, `globalAppQual`, `qualGlobalApp`), so `noImpApp`,
    which would let an explicit argument fill an implicit slot, does not apply (issue #231). -/
def implicitGlobalHead (ctx : ValCtx) (e : V2Expr) : Bool :=
  match (collectV2App e).1 with
  | .var g _ =>
      !memName g ctx.tctx && (lookupLet g ctx.letEnv).isNone && !isOwnDeclName ctx g &&
      hasImplicitMode (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g)
  | .qvar m g _ => hasImplicitMode (lookupQualMetaModes ctx.metaEnv m g)
  | _ => false

/-- Check that a projection declaration's leading `k + 1` binder modes are `k` `.implicit`
    structure parameters followed by one `.explicit` receiver (`self`), ignoring any trailing
    function-type parameters of the projected field itself. -/
def hasProjPrefixModes : Nat → List BinderMode → Bool
  | 0, .explicit :: _ => true
  | k + 1, .implicit :: rest => hasProjPrefixModes k rest
  | _, _ => false

/-- Expected total argument count (`paramCount + 1`: implicit structure params + explicit `self`)
    for a declared structure projection `(pMod, pName)`, checking its leading binder modes. -/
def projStepArity? (env : V2MetaEnv) (pMod : ModName) (pName : Name) : Option Nat :=
  match findStructOfProj env pMod pName with
  | none => none
  | some (sMod, sName) =>
      match lookupStructMeta env sMod sName with
      | none => none
      | some sm =>
          if hasProjPrefixModes sm.paramCount (lookupQualMetaModes env pMod pName) then
            some (sm.paramCount + 1)
          else none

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

def peelProjStep (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (v1 : SExpr) : Option (ModName × Name × SExpr) :=
  match collectSApp v1 with
  | (.qvar pMod pName _, args) =>
      if modNameEq pMod curMod || memMod pMod impMods then
        match projStepArity? env pMod pName with
        | some arity =>
            if args.length == arity then
              match args.getLast? with
              | some recv => some (pMod, pName, recv)
              | none => none
            else none
        | none => none
      else none
  | _ => none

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
                  cases hLen : (args.length == arity) with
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

/-! ## 3. Declarative Skeleton Correspondence (`V2Matches`, `V2DeclMatches`, `V2ModsMatch`) -/

mutual
  inductive V2MotiveMatch : ValCtx → Option (Name × V2Expr) → Name → SExpr → Prop where
    | none {ctx x C'} : V2MotiveMatch ctx none x C'
    | some {ctx x C C'} : V2Matches (ctx.bindVar x) C C' → V2MotiveMatch ctx (some (x, C)) x C'

  inductive V2OptMatch : ValCtx → Option V2Expr → SExpr → Prop where
    | none {ctx A'} : V2OptMatch ctx none A'
    | some {ctx A A'} : V2Matches ctx A A' → V2OptMatch ctx (some A) A'

  /-- Argument-spine matching allowing elaborator-filled slots **only** at `.implicit` positions. -/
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
        V2Matches { ctx with letEnv := outerEnv, recCtx := rc? } e v1 →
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
        V2Matches ((ctx.bindVar k).bindVar r) s s' →
        V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? [(.pZero, z), (.pSucc k, s)]) (.natRec x C' z' k r s' sc')
    | matchSum {ctx sc m? a u b v x C' u' v' sc'} : V2MotiveMatch ctx m? x C' →
        V2Matches (ctx.bindVar a) u u' → V2Matches (ctx.bindVar b) v v' → V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? [(.pInl a, u), (.pInr b, v)]) (.sumRec x C' a u' b v' sc')
    | matchList {ctx sc m? z h t c x C' z' r c' sc'} :
        v2VarFree r c = false →
        V2MotiveMatch ctx m? x C' → V2Matches ctx z z' →
        V2Matches (((ctx.bindVar h).bindVar t).bindVar r) c c' →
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
def letRhsExpr (ty? : Option V2Expr) (eVal : V2Expr) : V2Expr :=
  match ty? with
  | some T => .binOp .ann eVal T
  | none => eVal

/-- Generalized motive match for trailing-parameter structural recursion (`D15`, issue #5):
    peels the generalized `Pi` telescope for trailing parameters `ps` inside an explicit motive. -/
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
def sufPreNames (params : List Name) (suf : List V2Param) : List Name :=
  let sufNames := suf.map (·.name)
  params.filter (fun p => !memName p sufNames)

/-- Declaration-body skeleton match: binds top-level parameters, then validates the body root.
    Structural recursion (`nilNatRec` / `nilListRec`, or `sufNatRec` / `sufListRec` when trailing
    explicit parameters are generalized into the recursor motive, `D15` / issue #5) may activate
    **only** at the body root (modulo top-level `.el`/`.lift`/`.ann` wrappers and top-level `let`
    bindings that neither shadow `selfFn`/parameters nor mention `scrutName` free, issue #35) and
    only when `scrutName` does not occur free in the motive. Inside the branches the author's
    `scrutName` is the current call's argument, so it is matched as a zeta-`let` of the branch's
    constructor form (`ValCtx.bindScrut`, issue #38): `zero`/`succ k` for `Nat`, `nil`/`cons h t`
    for `List`. -/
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
      V2Matches ((((ctx.bindVar k).bindVar r).bindScrut scrutName [k] (natStepScrut k)).withRec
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
      V2Matches (((((ctx.bindVar h).bindVar t).bindVar r).bindScrut scrutName [h, t]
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
      V2SuffixLamMatch ((((ctx.bindVar k).bindVar r).bindScrut scrutName [k] (natStepScrut k)).withRec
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
      V2SuffixLamMatch (((((ctx.bindVar h).bindVar t).bindVar r).bindScrut scrutName [h, t]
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
           structMeta? := d2.structMeta?.map (resolveStructMetaParentsSpecs env curMod impSpecs) } :: env)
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

inductive V2ValErr where
  | stmtMismatch (mod : ModName) (decl : Name) (span : Span)
  | bodyMismatch (mod : ModName) (decl : Name) (span : Span)
  | tacticInTransparentDef (mod : ModName) (decl : Name) (span : Span)
  /-- The declaration contains a named hole `?h` (`V2Decl.hasNamedHole`), which batch checking
      never accepts (issue #155). -/
  | namedHole (mod : ModName) (decl : Name) (span : Span)
  | moduleHeaderMismatch (mod : ModName)
  | declCountMismatch (mod : ModName)
  | moduleCountMismatch
  deriving DecidableEq, Repr

def checkMotive (chk : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx)
    (m? : Option (Name × V2Expr)) (x : Name) (C' : SExpr) : Bool :=
  match m? with | none => true | some (mx, C) => nameEq mx x && chk (ctx.bindVar x) C C'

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

def checkOpt (chk : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx)
    (a? : Option V2Expr) (A' : SExpr) : Bool :=
  match a? with | none => true | some A => chk ctx A A'

theorem checkOpt_sound {chk : ValCtx → V2Expr → SExpr → Bool}
    (hchk : ∀ ctx e v1, chk ctx e v1 = true → V2Matches ctx e v1)
    {ctx a? A'} (h : checkOpt chk ctx a? A' = true) : V2OptMatch ctx a? A' := by
  cases a? with
  | none => exact .none
  | some A => exact .some (hchk _ _ _ h)

def checkV2Args (chk : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx) :
    List BinderMode → List V2Expr → List SExpr → Bool
  | [], [], [] => true
  | .implicit :: ms, v2s, _ :: v1s => checkV2Args chk ctx ms v2s v1s
  | .explicit :: ms, a2 :: v2s, a1 :: v1s => chk ctx a2 a1 && checkV2Args chk ctx ms v2s v1s
  | [], a2 :: v2s, a1 :: v1s => chk ctx a2 a1 && checkV2Args chk ctx [] v2s v1s
  | _ :: _, [], [] => true
  | _, _, _ => false

theorem checkV2Args_sound {chk : ValCtx → V2Expr → SExpr → Bool}
    (hchk : ∀ ctx e v1, chk ctx e v1 = true → V2Matches ctx e v1) {ctx : ValCtx} :
    ∀ {ms v2s v1s}, checkV2Args chk ctx ms v2s v1s = true → V2ArgsMatch ctx ms v2s v1s
  | [], [], [], _ => .nil
  | .implicit :: ms, v2s, _ :: v1s, h => .skipImp (checkV2Args_sound hchk h)
  | .explicit :: ms, a2 :: v2s, a1 :: v1s, h => by
      simp only [checkV2Args, Bool.and_eq_true] at h
      exact .consExp (hchk _ _ _ h.1) (checkV2Args_sound hchk h.2)
  | [], a2 :: v2s, a1 :: v1s, h => by
      simp only [checkV2Args, Bool.and_eq_true] at h
      exact .consExtra (hchk _ _ _ h.1) (checkV2Args_sound hchk h.2)
  | _ :: _, [], [], _ => .dropTrailingModes
  | .implicit :: _, _ :: _, [], h | .explicit :: _, [], _ :: _, h
  | .explicit :: _, _ :: _, [], h | [], [], _ :: _, h | [], _ :: _, [], h => by cases h

/-- Stage 1: Direct 1-level outer-dispatched structural & sugar check (PoC 7 factored pattern). -/
def checkV2ProjLoop (go : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx)
    (e : V2Expr) (field : Name) : Nat → List (ModName × Name) → SExpr → Bool
  | 0, _, _ => false
  | fuel + 1, accChain, cur =>
      match peelProjStep ctx.metaEnv ctx.curMod ctx.impMods cur with
      | none => false
      | some (pMod, pName, recv) =>
          let chain := (pMod, pName) :: accChain
          let hereOk :=
            match findStructOfProj ctx.metaEnv pMod pName with
            | some (sMod, sName) =>
                decide (resolveStructField ctx.metaEnv ctx.curMod ctx.impMods sMod sName field = .ok chain) &&
                go ctx e recv
            | none => false
          hereOk || checkV2ProjLoop go ctx e field fuel chain recv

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

def checkV2Direct (go : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) : Bool :=
  match e with
  | .leaf k => leafMatches k v1
  | .unOp op a => match unOpUnwrap op v1 with | some a' => go ctx a a' | none => false
  | .binOp op a b => match binOpUnwrap op v1 with | some (a', b') => go ctx a a' && go ctx b b' | none => false
  | .var x lvls? => match v1 with
      | .var x' v1Lvls =>
          nameEq x x' && nameMatchable ctx x && varVisibleUnqual ctx x &&
          lvlsMatchLazy (memName x ctx.tctx)
            (fun _ => lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs x) lvls? v1Lvls
      | .qvar m' x' v1Lvls =>
          nameEq x x' && !memName x ctx.tctx && nameMatchable ctx x &&
          varResolvesToImport ctx m' x &&
          lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m' x) lvls? v1Lvls
      | _ => false
  | .qvar m x lvls? => match v1 with
      | .qvar m' x' v1Lvls =>
          modNameEq m m' && nameEq x x' &&
          lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m x) lvls? v1Lvls
      | _ => false
  | .noImpVar x lvls? => match v1 with
      | .var x' v1Lvls =>
          nameEq x x' && nameMatchable ctx x && varVisibleUnqual ctx x &&
          lvlsMatchLazy (memName x ctx.tctx)
            (fun _ => lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs x) lvls? v1Lvls
      | .qvar m' x' v1Lvls =>
          nameEq x x' && !memName x ctx.tctx && nameMatchable ctx x &&
          varResolvesToImport ctx m' x &&
          lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m' x) lvls? v1Lvls
      | _ => false
  | .noImpQVar m x lvls? => match v1 with
      | .qvar m' x' v1Lvls =>
          modNameEq m m' && nameEq x x' &&
          lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m x) lvls? v1Lvls
      | _ => false
  | .pi _ x A B => match v1 with
      | .pi x' A' B' => nameEq x x' && go ctx A A' && go (ctx.bindVar x) B B'
      | .cPi x' a b => nameEq x x' && go ctx A a && go (ctx.bindVar x) B b
      | _ => false
  | .sigma x A B => match v1 with
      | .sigma x' A' B' => nameEq x x' && go ctx A A' && go (ctx.bindVar x) B B'
      | .cSigma x' a b => nameEq x x' && go ctx A a && go (ctx.bindVar x) B b
      | _ => false
  | .pathP i A a0 a1 => match v1 with
      | .pathP i' A' a0' a1' => nameEq i i' && go (ctx.bindDim i) A A' && go ctx a0 a0' && go ctx a1 a1'
      | .cPathP i' a a0' a1' => nameEq i i' && go (ctx.bindDim i) A a && go ctx a0 a0' && go ctx a1 a1'
      | _ => false
  | .cPi x a b => match v1 with | .cPi x' a' b' => nameEq x x' && go ctx a a' && go (ctx.bindVar x) b b' | _ => false
  | .cSigma x a b => match v1 with | .cSigma x' a' b' => nameEq x x' && go ctx a a' && go (ctx.bindVar x) b b' | _ => false
  | .cPathP i a a0 a1 => match v1 with
      | .cPathP i' a' a0' a1' => nameEq i i' && go (ctx.bindDim i) a a' && go ctx a0 a0' && go ctx a1 a1'
      | _ => false
  | .id A a0 a1 => match v1 with
      | .id A' a0' a1' => go ctx A A' && go ctx a0 a0' && go ctx a1 a1'
      | .cId a a0' a1' => go ctx A a && go ctx a0 a0' && go ctx a1 a1'
      | _ => false
  | .cId a a0 a1 => match v1 with
      | .cId a' a0' a1' => go ctx a a' && go ctx a0 a0' && go ctx a1 a1'
      | _ => false
  | .quot A x y R => match v1 with
      | .quot A' x' y' R' => nameEq x x' && nameEq y y' && go ctx A A' && go ((ctx.bindVar x).bindVar y) R R'
      | .cQuot a x' y' r => nameEq x x' && nameEq y y' && go ctx A a && go ((ctx.bindVar x).bindVar y) R r
      | _ => false
  | .cQuot a x y r => match v1 with
      | .cQuot a' x' y' r' => nameEq x x' && nameEq y y' && go ctx a a' && go ((ctx.bindVar x).bindVar y) r r'
      | _ => false
  | .quotEq a0 a1 rel r => match v1 with
      | .quotEq a0' a1' rel' r' => decide (r = r') && go ctx a0 a0' && go ctx a1 a1' && go ctx rel rel'
      | _ => false
  | .quotTrunc x y p q r s => match v1 with
      | .quotTrunc x' y' p' q' r' s' =>
          decide (r = r') && decide (s = s') && go ctx x x' && go ctx y y' && go ctx p p' && go ctx q q'
      | _ => false
  | .pushout A B C f g => match v1 with
      | .pushout A' B' C' f' g' =>
          go ctx A A' && go ctx B B' && go ctx C C' && go ctx f f' && go ctx g g'
      | .cPushout a b c f' g' =>
          go ctx A a && go ctx B b && go ctx C c && go ctx f f' && go ctx g g'
      | _ => false
  | .cPushout a b c f g => match v1 with
      | .cPushout a' b' c' f' g' =>
          go ctx a a' && go ctx b b' && go ctx c c' && go ctx f f' && go ctx g g'
      | _ => false
  | .glueP f? g? c r => match v1 with
      | .glueP f' g' c' r' =>
          decide (r = r') && checkOpt go ctx f? f' && checkOpt go ctx g? g' && go ctx c c'
      | _ => false
  | .arrow A B => match v1 with
      | .pi x A' B' => varNotFreeIn x B' && go ctx A A' && go ctx B B'
      | .cPi x a b => varNotFreeIn x b && go ctx A a && go ctx B b
      | _ => false
  | .prod A B => match v1 with
      | .sigma x A' B' => varNotFreeIn x B' && go ctx A A' && go ctx B B'
      | .cSigma x a b => varNotFreeIn x b && go ctx A a && go ctx B b
      | _ => false
  | .path A a0 a1 => match v1 with
      | .pathP i A' a0' a1' => dimNotFreeIn i A' && go ctx A A' && go ctx a0 a0' && go ctx a1 a1'
      | .cPathP i a a0' a1' => dimNotFreeIn i a && go ctx A a && go ctx a0 a0' && go ctx a1 a1'
      | _ => false
  | .eqPath a0 a1 => match v1 with
      | .pathP i A' a0' a1' => dimNotFreeIn i A' && go ctx a0 a0' && go ctx a1 a1'
      | .cPathP i a a0' a1' => dimNotFreeIn i a && go ctx a0 a0' && go ctx a1 a1'
      | _ => false
  | .lam x A? body => match v1 with
      | .lam x' A' body' =>
          (nameEq x x' && checkOpt go ctx A? A' && go (ctx.bindVar x) body body') ||
          (nameEq x ['_'] && !v2VarFree x' body && !letEnvVarFree x' ctx.letEnv &&
           checkOpt go ctx A? A' && go (ctx.bindVar x') body body')
      | _ => false
  | .app _ _ => false
  | .plam i t => match v1 with | .plam i' t' => nameEq i i' && go (ctx.bindDim i) t t' | _ => false
  | .split φ t ψ u => match v1 with
      | .split φ' t' ψ' u' => scofAlphaEq [] φ φ' && scofAlphaEq [] ψ ψ' && go ctx t t' && go ctx u u'
      | _ => false
  | .glue φ T e' B => match v1 with
      | .glue φ' T' e'' B' => scofAlphaEq [] φ φ' && go ctx T T' && go ctx e' e'' && go ctx B B'
      | _ => false
  | .cGlue φ t e' b => match v1 with
      | .cGlue φ' t' e'' b' => scofAlphaEq [] φ φ' && go ctx t t' && go ctx e' e'' && go ctx b b'
      | _ => false
  | .glueTm φ T e' t B a => match v1 with
      | .glueTm φ' T' e'' t' B' a' =>
          scofAlphaEq [] φ φ' && go ctx T T' && go ctx e' e'' && go ctx t t' && go ctx B B' && go ctx a a'
      | _ => false
  | .unglue φ e' B g => match v1 with
      | .unglue φ' e'' B' g' => scofAlphaEq [] φ φ' && go ctx e' e'' && go ctx B B' && go ctx g g'
      | _ => false
  | .com i A r r' φ j t b => match v1 with
      | .com i' A' r0 r1 φ' j' t' b' =>
          nameEq i i' && nameEq j j' && decide (r = r0) && decide (r' = r1) &&
          scofAlphaEq [] φ φ' && go (ctx.bindDim i) A A' && go (ctx.bindDim j) t t' && go ctx b b'
      | _ => false
  | .fhcom A r r' φ j t b => match v1 with
      | .fhcom A' r0 r1 φ' j' t' b' =>
          nameEq j j' && decide (r = r0) && decide (r' = r1) &&
          scofAlphaEq [] φ φ' && go ctx A A' && go (ctx.bindDim j) t t' && go ctx b b'
      | _ => false
  | .coe i A r r' b => match v1 with
      | .coe i' A' r0 r1 b' => nameEq i i' && decide (r = r0) && decide (r' = r1) && go (ctx.bindDim i) A A' && go ctx b b'
      | _ => false
  | .coeSusp i A r r' b => match v1 with
      | .coeSusp i' A' r0 r1 b' => nameEq i i' && decide (r = r0) && decide (r' = r1) && go (ctx.bindDim i) A A' && go ctx b b'
      | _ => false
  | .coeTrunc i A r r' b => match v1 with
      | .coeTrunc i' A' r0 r1 b' => nameEq i i' && decide (r = r0) && decide (r' = r1) && go (ctx.bindDim i) A A' && go ctx b b'
      | _ => false
  | .coeId i A a0 a1 r r' b => match v1 with
      | .coeId i' A' a0' a1' r0 r1 b' =>
          nameEq i i' && decide (r = r0) && decide (r' = r1) &&
          go (ctx.bindDim i) A A' && go (ctx.bindDim i) a0 a0' && go (ctx.bindDim i) a1 a1' && go ctx b b'
      | _ => false
  | .coeQuot i A x y R r r' b => match v1 with
      | .coeQuot i' A' x' y' R' r0 r1 b' =>
          nameEq i i' && nameEq x x' && nameEq y y' && decide (r = r0) && decide (r' = r1) &&
          go (ctx.bindDim i) A A' && go (((ctx.bindDim i).bindVar x).bindVar y) R R' && go ctx b b'
      | _ => false
  | .coePushout i A B C f g r r' b => match v1 with
      | .coePushout i' A' B' C' f' g' r0 r1 b' =>
          nameEq i i' && decide (r = r0) && decide (r' = r1) &&
          go (ctx.bindDim i) A A' && go (ctx.bindDim i) B B' && go (ctx.bindDim i) C C' &&
          go (ctx.bindDim i) f f' && go (ctx.bindDim i) g g' && go ctx b b'
      | _ => false
  | .hcom A r r' φ j t b => match v1 with
      | .hcom A' r0 r1 φ' j' t' b' =>
          nameEq j j' && decide (r = r0) && decide (r' = r1) &&
          scofAlphaEq [] φ φ' && go ctx A A' && go (ctx.bindDim j) t t' && go ctx b b'
      | _ => false
  | .emptyRec m? t => match v1 with
      | .emptyRec x C' t' => checkMotive go ctx m? x C' && go ctx t t'
      | _ => false
  | .boolRec m? t u0 u1 => match v1 with
      | .boolRec x C' t' u0' u1' => checkMotive go ctx m? x C' && go ctx t t' && go ctx u0 u0' && go ctx u1 u1'
      | _ => false
  | .natRec m? z k r s t => match v1 with
      | .natRec x C' z' k' r' s' t' =>
          nameEq k k' && nameEq r r' && checkMotive go ctx m? x C' &&
          go ctx z z' && go ((ctx.bindVar k).bindVar r) s s' && go ctx t t'
      | _ => false
  | .sumRec m? a u b v t => match v1 with
      | .sumRec x C' a' u' b' v' t' =>
          nameEq a a' && nameEq b b' && checkMotive go ctx m? x C' &&
          go (ctx.bindVar a) u u' && go (ctx.bindVar b) v v' && go ctx t t'
      | _ => false
  | .listRec m? z h t r c xs => match v1 with
      | .listRec x C' z' h' t' r' c' xs' =>
          nameEq h h' && nameEq t t' && nameEq r r' && checkMotive go ctx m? x C' &&
          go ctx z z' && go (((ctx.bindVar h).bindVar t).bindVar r) c c' && go ctx xs xs'
      | _ => false
  | .s1Rec m? b i l sc => match v1 with
      | .s1Rec x C' b' i' l' sc' =>
          nameEq i i' && checkMotive go ctx m? x C' && go ctx b b' && go (ctx.bindDim i) l l' && go ctx sc sc'
      | _ => false
  | .suspRec m? nT sT a i m sc => match v1 with
      | .suspRec x C' nT' sT' a' i' m' sc' =>
          nameEq a a' && nameEq i i' && checkMotive go ctx m? x C' &&
          go ctx nT nT' && go ctx sT sT' && go ((ctx.bindVar a).bindDim i) m m' && go ctx sc sc'
      | _ => false
  | .truncRec m? a f sq sc => match v1 with
      | .truncRec x C' a' f' sq' sc' =>
          nameEq a a' && checkMotive go ctx m? x C' &&
          go (ctx.bindVar a) f f' && go ctx sq sq' && go ctx sc sc'
      | _ => false
  | .idRec y p C A a0 d e => match v1 with
      | .idRec y' p' C' A' a0' d' e' =>
          nameEq y y' && nameEq p p' &&
          go ((ctx.bindVar y).bindVar p) C C' &&
          go ctx A A' && go ctx a0 a0' && go ctx d d' && go ctx e e'
      | _ => false
  | .quotRec m? a f eq tr sc => match v1 with
      | .quotRec x C' a' f' eq' tr' sc' =>
          nameEq a a' && checkMotive go ctx m? x C' &&
          go (ctx.bindVar a) f f' && go ctx eq eq' && go ctx tr tr' && go ctx sc sc'
      | _ => false
  | .pushoutRec m? a fl b fr c i fg sc => match v1 with
      | .pushoutRec x M' a' fl' b' fr' c' i' fg' sc' =>
          nameEq a a' && nameEq b b' && nameEq c c' && nameEq i i' &&
          checkMotive go ctx m? x M' &&
          go (ctx.bindVar a) fl fl' && go (ctx.bindVar b) fr fr' &&
          go ((ctx.bindVar c).bindDim i) fg fg' && go ctx sc sc'
      | _ => false
  | .proj e field =>
      checkV2ProjLoop go ctx e field (ctx.metaEnv.length + 2) [] v1
  | .letIn x ty? e' body => match v1 with
      | .app (.lam x' A' body') e'' =>
          nameEq x x' && checkOpt go ctx ty? A' && go ctx e' e'' && go (ctx.bindVar x) body body'
      | .app (.ann (.lam x' A' body') _) e'' =>
          nameEq x x' && checkOpt go ctx ty? A' && go ctx e' e'' && go (ctx.bindVar x) body body'
      | _ => false
  | .matchExpr sc m? brs =>
      match brs, v1 with
      | [], .emptyRec x C' sc' => checkMotive go ctx m? x C' && go ctx sc sc'
      | [(.pTrue, u0), (.pFalse, u1)], .boolRec x C' sc' u0' u1' =>
          checkMotive go ctx m? x C' && go ctx sc sc' && go ctx u0 u0' && go ctx u1 u1'
      | [(.pZero, z), (.pSucc k, s)], .natRec x C' z' k' r s' sc' =>
          nameEq k k' && checkMotive go ctx m? x C' && go ctx z z' && go ctx sc sc' &&
          go ((ctx.bindVar k).bindVar r) s s' && !v2VarFree r s
      | [(.pInl a, u), (.pInr b, v)], .sumRec x C' a' u' b' v' sc' =>
          nameEq a a' && nameEq b b' && checkMotive go ctx m? x C' &&
          go (ctx.bindVar a) u u' && go (ctx.bindVar b) v v' && go ctx sc sc'
      | [(.pNil, z), (.pCons h t, c)], .listRec x C' z' h' t' r c' sc' =>
          nameEq h h' && nameEq t t' && checkMotive go ctx m? x C' && go ctx z z' && go ctx sc sc' &&
          go (((ctx.bindVar h).bindVar t).bindVar r) c c' && !v2VarFree r c
      | [(.pBase, b), (.pLoop i, l)], .s1Rec x C' b' i' l' sc' =>
          nameEq i i' && checkMotive go ctx m? x C' && go ctx b b' && go (ctx.bindDim i) l l' && go ctx sc sc'
      | [(.pNorth, nT), (.pSouth, sT), (.pMerid a i, m)], .suspRec x C' nT' sT' a' i' m' sc' =>
          nameEq a a' && nameEq i i' && checkMotive go ctx m? x C' &&
          go ctx nT nT' && go ctx sT sT' && go ((ctx.bindVar a).bindDim i) m m' && go ctx sc sc'
      | [(.pInTrunc a, f), (.pSquash, sq)], .truncRec x C' a' f' sq' sc' =>
          nameEq a a' && checkMotive go ctx m? x C' &&
          go (ctx.bindVar a) f f' && go ctx sq sq' && go ctx sc sc'
      | _, _ => false
  | .byTactics _ => false
  | .hole none => true
  | .hole (some _) => false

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
    cases hb : binOpUnwrap op v1 with
    | none => rw [hb] at h; cases h
    | some p =>
        rcases p with ⟨a', b'⟩
        rw [hb] at h; simp only [Bool.and_eq_true] at h
        exact .binOp hb (ih _ _ _ h.1) (ih _ _ _ h.2)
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
def checkV2LetZeta (go : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) : Bool :=
  match e with
  | .letIn x ty? e' body =>
      v2VarFree x body &&
      go (ctx.bindLet x (match ty? with | some T => .binOp .ann e' T | none => e')) body v1
  | .var x none => match lookupLet x ctx.letEnv with
      | some (.zeta e' rc?, outerEnv) =>
          go { ctx with letEnv := outerEnv, recCtx := rc? } e' v1
      | _ => false
  | _ => false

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
def checkV2AppSpine (go : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) : Bool :=
  (match collectV2App e, collectSApp v1 with
    | (.var g lvls?, v2Args), (.var g' v1Lvls, v1Args) =>
        nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g && varVisibleUnqual ctx g &&
        lvlsMatch false (lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) lvls? v1Lvls &&
        checkV2Args go ctx (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) v2Args v1Args
    | (.var g lvls?, v2Args), (.qvar m' g' v1Lvls, v1Args) =>
        nameEq g g' && !memName g ctx.tctx && nameMatchable ctx g &&
        varResolvesToImport ctx m' g &&
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m' g) lvls? v1Lvls &&
        checkV2Args go ctx (lookupQualMetaModes ctx.metaEnv m' g) v2Args v1Args
    | (.qvar m g lvls?, v2Args), (.qvar m' g' v1Lvls, v1Args) =>
        modNameEq m m' && nameEq g g' &&
        lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m g) lvls? v1Lvls &&
        checkV2Args go ctx (lookupQualMetaModes ctx.metaEnv m g) v2Args v1Args
    | _, _ => false) ||
  (match ctx.recCtx, collectV2App e, v1 with
    | some rc, (.var g lvls?, v2Args), .var v1Name [] =>
        nameEq g rc.selfFn && nameEq v1Name rc.ihVar &&
        recLvlsMatch rc.selfLvlParams lvls? &&
        memName rc.scrutName rc.expParams &&
        matchRecArgs rc.scrutName rc.recVar rc.expParams v2Args
    | some rc, (.noImpVar g lvls?, v2Args), .var v1Name [] =>
        nameEq g rc.selfFn && nameEq v1Name rc.ihVar &&
        recLvlsMatch rc.selfLvlParams lvls? &&
        matchRecArgs rc.scrutName rc.recVar rc.allParams v2Args
    | _, _, _ => false) ||
  (match e, v1 with
   | .app f u, .app f' u' => !implicitGlobalHead ctx (.app f u) && go ctx f f' && go ctx u u'
   | _, _ => false)

theorem checkV2AppSpine_sound {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → V2Matches ctx e v1)
    {ctx e v1} (h : checkV2AppSpine go ctx e v1 = true) : V2Matches ctx e v1 := by
  unfold checkV2AppSpine at h; simp only [Bool.or_eq_true] at h
  rcases h with (hGlob | hRec) | hApp
  · cases hC2 : collectV2App e with | mk hd2 v2Args =>
    cases hC1 : collectSApp v1 with | mk hd1 v1Args =>
    rw [hC2, hC1] at hGlob
    cases hd2 <;> cases hd1 <;>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hGlob
    all_goals try exact False.elim (Bool.false_ne_true hGlob)
    · have hg := nameEq_true_iff.mp hGlob.1.1.1.1.1; subst hg
      exact .globalApp hC2 hC1 hGlob.1.1.1.1.2 hGlob.1.1.1.2 hGlob.1.1.2 hGlob.1.2
        (checkV2Args_sound ih hGlob.2)
    · have hg := nameEq_true_iff.mp hGlob.1.1.1.1.1; subst hg
      exact .globalAppQual hC2 hC1 hGlob.1.1.1.1.2 hGlob.1.1.1.2 hGlob.1.1.2 hGlob.1.2
        (checkV2Args_sound ih hGlob.2)
    · have hm := modNameEq_true_iff.mp hGlob.1.1.1; have hg := nameEq_true_iff.mp hGlob.1.1.2
      subst hm; subst hg; exact .qualGlobalApp hC2 hC1 hGlob.1.2 (checkV2Args_sound ih hGlob.2)
  · cases hrc : ctx.recCtx with
    | none => rw [hrc] at hRec; cases hRec
    | some rc =>
      cases hC2 : collectV2App e with | mk hd2 v2Args =>
      rw [hrc, hC2] at hRec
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
            exact .noImpApp hApp.1.1 (ih _ _ _ hApp.1.2) (ih _ _ _ hApp.2)
        | _ => cases hApp
    | _ => cases hApp

/-- Stage 4: Tarski `El`/`lift` and bidirectional `.ann` wrapper stripping. -/
def checkV2Wrap (go : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) : Bool :=
  match v1 with | .el inner => go ctx e inner | .lift inner => go ctx e inner | .ann inner _ => go ctx e inner | _ => false

theorem checkV2Wrap_sound {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → V2Matches ctx e v1)
    {ctx e v1} (h : checkV2Wrap go ctx e v1 = true) : V2Matches ctx e v1 := by
  unfold checkV2Wrap at h; split at h
  · exact .elWrap (ih _ _ _ h)
  · exact .liftWrap (ih _ _ _ h)
  · exact .annWrap (ih _ _ _ h)
  · cases h

def checkV2Matches : Nat → ValCtx → V2Expr → SExpr → Bool
  | 0, _, _, _ => false
  | fuel + 1, ctx, e, v1 =>
      let go := checkV2Matches fuel
      checkV2Direct go ctx e v1 || checkV2LetZeta go ctx e v1 ||
      checkV2AppSpine go ctx e v1 || checkV2Wrap go ctx e v1

theorem checkV2Matches_sound :
    ∀ {fuel ctx e v1}, checkV2Matches fuel ctx e v1 = true → V2Matches ctx e v1
  | 0, _, _, _, h => by cases h
  | fuel + 1, ctx, e, v1, h => by
      have ih : ∀ ctx' e' v1', checkV2Matches fuel ctx' e' v1' = true → V2Matches ctx' e' v1' :=
        fun _ _ _ hx => checkV2Matches_sound hx
      simp only [checkV2Matches, Bool.or_eq_true] at h
      rcases h with ((h1 | h2) | h3) | h4
      · exact checkV2Direct_sound ih h1
      · exact checkV2LetZeta_sound ih h2
      · exact checkV2AppSpine_sound ih h3
      · exact checkV2Wrap_sound ih h4

/-! ## 5. Declaration, Module & Multi-Module Certification (`checkV2ValidatedModules_sound`) -/

def checkV2ParamsTy (fuel : Nat) (ctx : ValCtx) : List V2Param → V2Expr → SExpr → Bool
  | [], retTy, v1Ty => checkV2Matches fuel ctx retTy v1Ty
  | p :: ps, retTy, .pi x A' B' =>
      nameEq p.name x && checkV2Matches fuel ctx p.ty A' &&
      checkV2ParamsTy fuel (ctx.bindParam p.name) ps retTy B'
  | _ :: _, _, _ => false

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
def checkV2BodyRecMatch (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo) (body : V2Expr) : SExpr → Bool
  | .el v1 => checkV2BodyRecMatch fuel ctx sd body v1
  | .lift v1 => checkV2BodyRecMatch fuel ctx sd body v1
  | .ann v1 _ => checkV2BodyRecMatch fuel ctx sd body v1
  | .natRec x C' z' k' r s' sc' =>
      match body with
      | .matchExpr (.var scrutName none) m? [(.pZero, z), (.pSucc k, s)] =>
          nameEq k k' && memName scrutName sd.allParams && !nameEq scrutName sd.selfFn &&
          recBindersSafe sd scrutName [k] r &&
          !v2VarFree r s && !v2MotiveVarFree scrutName m? && scrutBindersOk scrutName [k] s &&
          sd.outerLetRhs.all (fun e => !v2VarFree scrutName e) &&
          checkMotive (checkV2Matches fuel) ctx m? x C' &&
          checkV2Matches fuel (ctx.bindScrut scrutName [] (.leaf .zero)) z z' &&
          checkV2Matches fuel ctx (.var scrutName none) sc' &&
          checkV2Matches fuel ((((ctx.bindVar k).bindVar r).bindScrut scrutName [k] (natStepScrut k)).withRec
            (some ⟨sd.selfFn, sd.selfLvlParams, sd.expParams, sd.allParams, scrutName, k, r⟩)) s s'
      | _ => false
  | .listRec x C' z' h' t' r c' sc' =>
      match body with
      | .matchExpr (.var scrutName none) m? [(.pNil, z), (.pCons h t, c)] =>
          nameEq h h' && nameEq t t' && memName scrutName sd.allParams && !nameEq scrutName sd.selfFn &&
          recBindersSafe sd scrutName [h, t] r &&
          !v2VarFree r c && !v2MotiveVarFree scrutName m? && scrutBindersOk scrutName [h, t] c &&
          sd.outerLetRhs.all (fun e => !v2VarFree scrutName e) &&
          checkMotive (checkV2Matches fuel) ctx m? x C' &&
          checkV2Matches fuel (ctx.bindScrut scrutName [] (.leaf .nil)) z z' &&
          checkV2Matches fuel ctx (.var scrutName none) sc' &&
          checkV2Matches fuel (((((ctx.bindVar h).bindVar t).bindVar r).bindScrut scrutName [h, t]
              (listStepScrut h t)).withRec
            (some ⟨sd.selfFn, sd.selfLvlParams, sd.expParams, sd.allParams, scrutName, t, r⟩)) c c'
      | _ => false
  | _ => false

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
def checkV2BodyRecLetCore (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo)
    (x : Name) (ty? : Option V2Expr) (eVal body : V2Expr)
    (goInner : ValCtx → SelfDeclInfo → SExpr → Bool) (v1 : SExpr) : Bool :=
  let rhs := letRhsExpr ty? eVal
  let sd' := { sd with outerLetRhs := rhs :: sd.outerLetRhs }
  !nameEq x sd.selfFn && !memName x sd.allParams &&
  ((v2VarFree x body && goInner (ctx.bindLet x rhs) sd' v1) ||
   match v1 with
   | .app (.lam x' A' body') eVal' =>
       nameEq x x' && checkOpt (checkV2Matches fuel) ctx ty? A' &&
       checkV2Matches fuel ctx eVal eVal' && goInner (ctx.bindVar x) sd' body'
   | .app (.ann (.lam x' A' body') _) eVal' =>
       nameEq x x' && checkOpt (checkV2Matches fuel) ctx ty? A' &&
       checkV2Matches fuel ctx eVal eVal' && goInner (ctx.bindVar x) sd' body'
   | _ => false)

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
def checkV2BodyRecLet (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo)
    (x : Name) (ty? : Option V2Expr) (eVal body : V2Expr)
    (goInner : ValCtx → SelfDeclInfo → SExpr → Bool) : SExpr → Bool
  | .el v1 => checkV2BodyRecLet fuel ctx sd x ty? eVal body goInner v1
  | .lift v1 => checkV2BodyRecLet fuel ctx sd x ty? eVal body goInner v1
  | .ann v1 _ => checkV2BodyRecLet fuel ctx sd x ty? eVal body goInner v1
  | v1 => checkV2BodyRecLetCore fuel ctx sd x ty? eVal body goInner v1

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
def checkV2BodyRec (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo) : V2Expr → SExpr → Bool
  | .letIn x ty? eVal body, v1Body =>
      checkV2BodyRecLet fuel ctx sd x ty? eVal body (fun ctx' sd' v1' => checkV2BodyRec fuel ctx' sd' body v1') v1Body
  | body, v1Body => checkV2BodyRecMatch fuel ctx sd body v1Body

theorem checkV2BodyRec_sound {fuel : Nat} {ctx : ValCtx} {sd : SelfDeclInfo}
    {body : V2Expr} {v1Body : SExpr}
    (h : checkV2BodyRec fuel ctx sd body v1Body = true) :
    V2ParamsBodyMatch ctx (some sd) [] body v1Body := by
  cases body with
  | letIn x ty? eVal inner =>
      exact checkV2BodyRecLet_sound (fun _ _ _ h' => checkV2BodyRec_sound h') h
  | _ => exact checkV2BodyRecMatch_sound h

def checkV2SuffixPi (fuel : Nat) (ctx : ValCtx) : List V2Param → V2Expr → SExpr → Bool
  | [], body, v1Body => checkV2Matches fuel ctx body v1Body
  | p :: ps, body, .pi x _ body' =>
      nameEq p.name x && checkV2SuffixPi fuel (ctx.bindVar p.name) ps body body'
  | _ :: _, _, _ => false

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

def checkV2SuffixMotive (fuel : Nat) (ctx : ValCtx) (ps : List V2Param)
    (m? : Option (Name × V2Expr)) (x : Name) (C' : SExpr) : Bool :=
  match m? with
  | none => true
  | some (mx, C) =>
      nameEq mx x && !memName mx (ps.map (·.name)) &&
      checkV2SuffixPi fuel (ctx.bindVar mx) ps C C'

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

def checkV2SuffixLam (fuel : Nat) (ctx : ValCtx) : List V2Param → V2Expr → SExpr → Bool
  | [], body, v1Body => checkV2Matches fuel ctx body v1Body
  | p :: ps, body, .lam x _ body' =>
      nameEq p.name x && checkV2SuffixLam fuel (ctx.bindVar p.name) ps body body'
  | _ :: _, _, _ => false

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
def checkV2BodyRecSuf (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo)
    (q : V2Param) (qs : List V2Param) (body : V2Expr) : SExpr → Bool
  | .el v1 => checkV2BodyRecSuf fuel ctx sd q qs body v1
  | .lift v1 => checkV2BodyRecSuf fuel ctx sd q qs body v1
  | .ann v1 _ => checkV2BodyRecSuf fuel ctx sd q qs body v1
  | .natRec x C' z' k' r s' sc' =>
      match body with
      | .matchExpr (.var scrutName none) m? [(.pZero, z), (.pSucc k, s)] =>
          let suf := q :: qs
          let preAll := sufPreNames sd.allParams suf
          let preExp := sufPreNames sd.expParams suf
          nameEq k k' && suf.all (fun p => p.mode == .explicit) &&
          memName scrutName preAll && !nameEq scrutName sd.selfFn &&
          recBindersSafe sd scrutName [k] r &&
          !v2VarFree r s && !v2MotiveVarFree scrutName m? && scrutBindersOk scrutName [k] s &&
          sd.outerLetRhs.all (fun e => !v2VarFree scrutName e) &&
          checkV2SuffixMotive fuel ctx suf m? x C' &&
          checkV2SuffixLam fuel (ctx.bindScrut scrutName [] (.leaf .zero)) suf z z' &&
          checkV2Matches fuel ctx (.var scrutName none) sc' &&
          checkV2SuffixLam fuel ((((ctx.bindVar k).bindVar r).bindScrut scrutName [k] (natStepScrut k)).withRec
            (some ⟨sd.selfFn, sd.selfLvlParams, preExp, preAll, scrutName, k, r⟩)) suf s s'
      | _ => false
  | .listRec x C' z' h' t' r c' sc' =>
      match body with
      | .matchExpr (.var scrutName none) m? [(.pNil, z), (.pCons h t, c)] =>
          let suf := q :: qs
          let preAll := sufPreNames sd.allParams suf
          let preExp := sufPreNames sd.expParams suf
          nameEq h h' && nameEq t t' && suf.all (fun p => p.mode == .explicit) &&
          memName scrutName preAll && !nameEq scrutName sd.selfFn &&
          recBindersSafe sd scrutName [h, t] r &&
          !v2VarFree r c && !v2MotiveVarFree scrutName m? && scrutBindersOk scrutName [h, t] c &&
          sd.outerLetRhs.all (fun e => !v2VarFree scrutName e) &&
          checkV2SuffixMotive fuel ctx suf m? x C' &&
          checkV2SuffixLam fuel (ctx.bindScrut scrutName [] (.leaf .nil)) suf z z' &&
          checkV2Matches fuel ctx (.var scrutName none) sc' &&
          checkV2SuffixLam fuel (((((ctx.bindVar h).bindVar t).bindVar r).bindScrut scrutName [h, t]
              (listStepScrut h t)).withRec
            (some ⟨sd.selfFn, sd.selfLvlParams, preExp, preAll, scrutName, t, r⟩)) suf c c'
      | _ => false
  | _ => false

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

def checkV2ParamsBody (fuel : Nat) (ctx : ValCtx) (sd? : Option SelfDeclInfo) :
    List V2Param → V2Expr → SExpr → Bool
  | [], body, v1Body =>
      checkV2Matches fuel ctx body v1Body ||
      match sd? with
      | some sd => checkV2BodyRec fuel ctx sd body v1Body
      | none => false
  | p :: ps, body, .lam x A' body' =>
      nameEq p.name x && checkV2Matches fuel ctx p.ty A' &&
      checkV2ParamsBody fuel (ctx.bindParam p.name) sd? ps body body'
  | p :: ps, body, v1Body =>
      match sd? with
      | some sd => checkV2BodyRecSuf fuel ctx sd p ps body v1Body
      | none => false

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

def checkV2DeclMatches (fuel : Nat) (env : V2MetaEnv) (curMod : ModName) (impSpecs : List V2ImportSpec)
    (d2 : V2Decl) (d1 : SDecl) : Except V2ValErr Unit :=
  if !(d2.kind == d1.kind && nameEq d2.name d1.name && decide (d2.levelParams = d1.levelParams)) then
    .error (.stmtMismatch curMod d2.name d2.span)
  else
    let impMods := impSpecs.map (·.mod)
    let expParams := (d2.params.filter fun p => p.mode == .explicit).map (·.name)
    let allParams := d2.params.map (·.name)
    let tyCtx : ValCtx := ⟨env, curMod, impMods, impSpecs, [], [], none, d2.name⟩
    let selfDecl? : Option SelfDeclInfo :=
      if distinctNames allParams && !memName d2.name allParams then
        some ⟨d2.name, d2.levelParams, expParams, allParams, []⟩
      else none
    if !checkV2ParamsTy fuel tyCtx d2.params d2.retTy d1.ty then
      .error (.stmtMismatch curMod d2.name d2.span)
    else if d2.hasNamedHole then
      .error (.namedHole curMod d2.name d2.span)
    else
      match d2.kind with
      | .axiomDecl =>
          match d2.body, d1.body with
          | none, none => .ok ()
          | _, _ => .error (.bodyMismatch curMod d2.name d2.span)
      | .defDecl =>
          match d2.body, d1.body with
          | some b2, some b1 =>
              if b2.isByTactics then .error (.tacticInTransparentDef curMod d2.name d2.span)
              else if checkV2ParamsBody fuel tyCtx selfDecl? d2.params b2 b1 then .ok ()
              else .error (.bodyMismatch curMod d2.name d2.span)
          | _, _ => .error (.bodyMismatch curMod d2.name d2.span)
      | .opaqueDecl | .theoremDecl =>
          match d2.body, d1.body with
          | some _, some _ => .ok ()
          | _, _ => .error (.bodyMismatch curMod d2.name d2.span)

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

def checkV2DeclsMatches (fuel : Nat) (curMod : ModName) (impSpecs : List V2ImportSpec) :
    V2MetaEnv → List V2Decl → List SDecl → Except V2ValErr V2MetaEnv
  | env, [], [] => .ok env
  | env, d2 :: ds2, d1 :: ds1 => do
      checkV2DeclMatches fuel env curMod impSpecs d2 d1
      checkV2DeclsMatches fuel curMod impSpecs
        ({ mod := curMod, name := d2.name, modes := declModes d2,
           levelArity := d2.levelParams.length,
           structMeta? := d2.structMeta?.map (resolveStructMetaParentsSpecs env curMod impSpecs) } :: env) ds2 ds1
  | _, _, _ => .error (.declCountMismatch curMod)

theorem checkV2DeclsMatches_sound {fuel curMod impSpecs} :
    ∀ {env env' ds2 ds1}, checkV2DeclsMatches fuel curMod impSpecs env ds2 ds1 = .ok env' →
      V2DeclsMatch curMod impSpecs env ds2 ds1 env'
  | _, _, [], [], h => by simp only [checkV2DeclsMatches, Except.ok.injEq] at h; subst h; exact .nil
  | _, _, d2 :: ds2, d1 :: ds1, h => by
      simp only [checkV2DeclsMatches] at h
      obtain ⟨u, hu, hrest⟩ := except_bind_ok h; cases u
      exact .cons (checkV2DeclMatches_sound hu) (checkV2DeclsMatches_sound hrest)
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp only [checkV2DeclsMatches] at h; cases h

def checkV2ModMatches (fuel : Nat) (env : V2MetaEnv) (m2 : V2Module) (m1 : SModule) :
    Except V2ValErr V2MetaEnv :=
  if !(modNameEq m2.name m1.name && decide (m2.imports = m1.imports)) then
    .error (.moduleHeaderMismatch m2.name)
  else
    checkV2DeclsMatches fuel m2.name m2.effectiveImportSpecs env m2.decls m1.decls

theorem checkV2ModMatches_sound {fuel env env' m2 m1}
    (h : checkV2ModMatches fuel env m2 m1 = .ok env') : V2ModMatches env m2 m1 env' := by
  unfold checkV2ModMatches at h
  cases hHdr : (modNameEq m2.name m1.name && decide (m2.imports = m1.imports)) with
  | false => rw [hHdr] at h; cases h
  | true =>
      rw [hHdr] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hHdr
      exact ⟨modNameEq_true_iff.mp hHdr.1, hHdr.2, checkV2DeclsMatches_sound h⟩

def checkV2ModsMatches (fuel : Nat) :
    V2MetaEnv → List V2Module → List SModule → Except V2ValErr V2MetaEnv
  | env, [], [] => .ok env
  | env, m2 :: ms2, m1 :: ms1 => do
      let env1 ← checkV2ModMatches fuel env m2 m1
      checkV2ModsMatches fuel env1 ms2 ms1
  | _, _, _ => .error .moduleCountMismatch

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
