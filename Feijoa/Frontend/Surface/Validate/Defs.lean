import Feijoa.Frontend.Surface.AST
import Feijoa.Frontend.Surface.Struct

/-!
# Verified Surface Statement- & `def`-Body Validator (`Feijoa.Frontend.Surface.Validate`)

Implements ADR-15 (`docs/design/elaborator.md`, validated by PoC 7):
- Validates **every** declaration's type skeleton (`SurfaceParamsTyMatch`) against its
  elaborated canonical core `CoreDecl`, permitting only declared implicit-slot fills,
  `El`/code/`lift`/`.ann` wrappers, inferred path carriers (`a = b`), and explicit `_`.
- Validates **every** term-bodied transparent `def`'s computational body skeleton
  (`SurfaceParamsBodyMatch`), forbidding `by { ... }` in transparent `def` bodies and
  closing transparent-`def` tampering alongside theorem-statement tampering.
- Forbids named holes `.hole (some h)` everywhere in batch checking (no rule in
  `SurfaceMatches`, plus explicit `SurfaceDecl.hasNamedHole = false` guarding `theorem`/`opaque`
  bodies and nested `by { ... }` tactics even under untrusted hints).
- Composes `checkSurfaceModsMatches_sound` (`[propext]`) directly with mainline
  `Feijoa.Frontend.checkCoreModules_sound` (`[propext, Quot.sound]`) into
  `checkSurfaceValidatedModules_sound` strictly within **`[propext, Quot.sound]`**.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend

/-! ## 0. Equality of Universe Levels

The elaborator emits levels in normal form, so `U (succ 0)` in the source becomes `U 1`. The
validator therefore compares levels by value (#471), with the kernel's decider `Lvl.eqDec`.
`sLvlEqv_iff` (`Validate/LvlSound.lean`) is the specification. -/

/-- The parameter names a surface level mentions. -/
def sLvlNames : SLvl → List Name
  | .nat _ => []
  | .var x => [x]
  | .succ l => sLvlNames l
  | .lmax a b => sLvlNames a ++ sLvlNames b

/-- The position of `x` in `ns` (`ns.length` if absent). -/
def lvlNameIdx (x : Name) : List Name → Nat
  | [] => 0
  | y :: ys => match nameEq x y with
      | true => 0
      | false => lvlNameIdx x ys + 1

/-- A surface level as a core level, with each parameter numbered by its position in `ns`. -/
def sLvlToLvl (ns : List Name) : SLvl → Lvl
  | .nat n => .ofNat n
  | .var x => .lvar (lvlNameIdx x ns)
  | .succ l => .succ (sLvlToLvl ns l)
  | .lmax a b => .lmax (sLvlToLvl ns a) (sLvlToLvl ns b)

/-- Whether two surface levels are equal for every value of their parameters. Levels written the
    same way, the usual case, are recognized without normalizing. -/
def sLvlEqv (a b : SLvl) : Bool :=
  match sLvlEq a b with
  | true => true
  | false =>
      let ns := sLvlNames a ++ sLvlNames b
      Lvl.eqDec (sLvlToLvl ns a) (sLvlToLvl ns b)

/-- Pointwise `sLvlEqv` on level lists of the same length. -/
def sLvlListEqv : List SLvl → List SLvl → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      match sLvlEqv a b with
      | true => sLvlListEqv as bs
      | false => false

/-! ## 1. Factored Leaf/Op Matchers (`SurfaceLeaf`, `SurfaceUnOp`, `SurfaceBinOp`) -/

/-- Leaf correspondence, permitting Tarski code reification (`Nat ↔ cNat l`, etc.). Universe levels
    match when they are equal for every value of the level parameters (`sLvlEqv`). -/
def leafMatches (k : SurfaceLeaf) (v1 : CoreExpr) : Bool :=
  match k, v1 with
  | .empty, .empty | .empty, .cEmpty _ => true
  | .unit, .unit | .unit, .cUnit _ => true
  | .bool, .bool | .bool, .cBool _ => true
  | .nat, .nat | .nat, .cNat _ => true
  | .s1, .s1 | .s1, .cS1 _ => true
  | .u l, .u l' => sLvlEqv l l'
  | .u j, .cU _ j' => sLvlEqv j j'
  | .cEmpty l, .cEmpty l' | .cUnit l, .cUnit l' | .cBool l, .cBool l'
  | .cNat l, .cNat l' | .cS1 l, .cS1 l' => sLvlEqv l l'
  | .cU l j, .cU l' j' => sLvlEqv l l' && sLvlEqv j j'
  | .tt, .tt | .true, .true | .false, .false | .zero, .zero
  | .nil, .nil | .base, .base | .north, .north | .south, .south | .abort, .abort => true
  | .natLit a, .natLit b => decide (a = b)
  | .loop r, .loop r' => decide (r = r')
  | _, _ => false

/-- Exact unary operator correspondence, permitting `List ↔ cList`, `Susp ↔ cSusp`, and `Trunc ↔ cTrunc`. -/
def unOpUnwrap (op : SurfaceUnOp) (v1 : CoreExpr) : Option CoreExpr :=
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
def binOpUnwrap (op : SurfaceBinOp) (v1 : CoreExpr) : Option (CoreExpr × CoreExpr) :=
  match op, v1 with
  | .sum, .sum a b | .sum, .cSum a b | .cSum, .cSum a b
  | .cons, .cons a b | .pair, .pair a b | .ann, .ann a b => some (a, b)
  | .squash r, .squash x y r' => if decide (r = r') then some (x, y) else none
  | _, _ => none

/-! ## 2. Validation Context & Spine Helpers -/


/-- Enclosing declaration parameter info for validating structural self-recursion.
    Only populated when `allParams` are pairwise distinct and disjoint from `selfFn`,
    and cleared whenever any local binder or `let` shadows `selfFn` or any parameter in `allParams`. -/
structure SelfDeclInfo where
  selfFn : Name
  selfLvlParams : List Name
  expParams : List Name
  allParams : List Name
  outerLetRhs : List SurfaceExpr := []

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
    - `bound`: a real core+surface (or core-only) term binder of this name shadowing outer `let`s;
    - `zeta e rc?`: an active surface-only zeta-expanded `let` binding carrying its definition-site
      recursion context `rc?`;
    - `blocked`: a zeta-`let` whose expansion was invalidated by a later binder capturing its RHS,
      or the recursion hypothesis of a surface `match` step, a core-only binder
      (`ValCtx.bindRecHyp`).
    Keeping blocked markers in place inside the stack (rather than in a flat list) ensures a later
    `let x := ...` never unblocks an outer `let y := x` whose own `x` was already captured. -/
inductive LetSlot where
  | bound
  | zeta (e : SurfaceExpr) (rc? : Option RecCtx)
  | blocked

/-- The nearest entry for `x` in a `let` environment, with the entries outside it. -/
def lookupLet (x : Name) :
    List (Name × LetSlot) → Option (LetSlot × List (Name × LetSlot))
  | [] => none
  | (y, s) :: rest =>
      match nameEq x y with
      | true => some (s, rest)
      | false => lookupLet x rest

/-- A `(y, .blocked)` entry, followed by `(y, .bound)`, for each term binder `(y, .bound)` in
    front of the nearest entry for `x`: the binders that a use of the zeta-`let` `x` sits under and
    its right-hand side, checked at the use, was not written under. Put in front of the entries
    outside the `let` (`checkSurfaceLetZeta`), they keep a name that is not in the right-hand side, such
    as an instance fill (`SurfaceInstFill`), from denoting such a binder. The `.bound` entry behind each
    `.blocked` one, the shape `ValCtx.bindRecHyp` leaves, keeps the binder blocked when the
    right-hand side is itself a zeta-`let` variable and this function runs again on the
    environment it built (`let g := get in let h := g in ...`). A `.blocked` entry on its own, a
    zeta-`let` that a later binder captured, binds no name the right-hand side was written under,
    so it is dropped, like a `.zeta` entry. -/
def boundSinceLet (x : Name) : List (Name × LetSlot) → List (Name × LetSlot)
  | [] => []
  | (y, s) :: rest =>
      match nameEq x y with
      | true => []
      | false =>
          match s with
          | .bound => (y, .blocked) :: (y, .bound) :: boundSinceLet x rest
          | .zeta _ _ | .blocked => boundSinceLet x rest

/-- Peel an `CoreExpr` application spine into its head and arguments, onto `acc`. -/
def collectSAppAux : CoreExpr → List CoreExpr → CoreExpr × List CoreExpr
  | .app f u, acc => collectSAppAux f (u :: acc)
  | e, acc => (e, acc)

/-- The head and arguments of `e`'s application spine. -/
def collectSApp (e : CoreExpr) : CoreExpr × List CoreExpr := collectSAppAux e []

/-- Universe-level instantiation check for surface variable / global references:
    - Local variables (term-bound or `let`-bound) must carry no level arguments in either surface or core.
    - Explicit surface instantiations `.{l1, ...}` must equal core's level by level, as in
      `leafMatches`, and match declared `arity`.
    - Omitted surface instantiations (`none`, elaborator-inferred) must still match declared `arity`. -/
def lvlsMatch (isLocal : Bool) (arity : Nat)
    (surfaceLvls? : Option (List SLvl)) (coreLvls : List SLvl) : Bool :=
  match isLocal with
  | true => match surfaceLvls?, coreLvls with | none, [] => true | _, _ => false
  | false =>
      match surfaceLvls? with
      | some ls =>
          match sLvlListEqv ls coreLvls with
          | true => sLvlListLenEq coreLvls arity
          | false => false
      | none => sLvlListLenEq coreLvls arity

/-- Lazy variant of `lvlsMatch` that skips evaluating `arity ()` on local variables. -/
def lvlsMatchLazy (isLocal : Bool) (arity : Unit → Nat)
    (surfaceLvls? : Option (List SLvl)) (coreLvls : List SLvl) : Bool :=
  if isLocal then
    lvlsMatch true 0 surfaceLvls? coreLvls
  else
    lvlsMatch false (arity ()) surfaceLvls? coreLvls


structure ValCtx where
  metaEnv : SurfaceMetaEnv
  curMod : ModName
  impMods : List ModName
  impSpecs : List SurfaceImportSpec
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
  else (resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs x).hit?.isSome

/-- Whether unqualified name `x` resolves exclusively to imported module `m` under `ctx.impSpecs`
    (never locally bound, never declared in `curMod`). -/
def varResolvesToImport (ctx : ValCtx) (m : ModName) (x : Name) : Bool :=
  if memName x ctx.tctx then false
  else
    match resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs x with
    | .importedHit e => modNameEq e.mod m
    | .localHit _ | .ambiguous | .notFound => false


/-- Check whether dimension variable `d` occurs free in an `SDim`. -/
def sDimHasVar (d : Name) : SDim → Bool
  | .zero | .one => false
  | .var i => nameEq d i

/-- Check whether dimension variable `d` occurs free in an `SCof`. -/
def sCofHasDim (d : Name) : SCof → Bool
  | .eq r s => sDimHasVar d r || sDimHasVar d s
  | .or a b | .and a b => sCofHasDim d a || sCofHasDim d b
  | .all i a => !nameEq d i && sCofHasDim d a

/-- Check whether dimension variable `d` occurs free in a canonical core `CoreExpr`. -/
def coreExprDimFree (d : Name) : CoreExpr → Bool
  | .empty | .unit | .bool | .nat | .var _ _ | .qvar _ _ _ | .tt | .true | .false
  | .zero | .natLit _ | .abort | .u _ | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _
  | .nil | .s1 | .cS1 _ | .base | .north | .south => false
  | .loop r => sDimHasVar d r
  | .succ a | .inl a | .inr a | .fst a | .snd a | .el a | .lift a
  | .list a | .cList a | .susp a | .cSusp a | .trunc a | .cTrunc a | .inTrunc a =>
      coreExprDimFree d a
  | .sum a b | .pi _ a b | .sigma _ a b | .lam _ a b | .app a b | .pair a b
  | .ann a b | .cSum a b | .cPi _ a b | .cSigma _ a b | .cons a b | .emptyRec _ a b =>
      coreExprDimFree d a || coreExprDimFree d b
  | .pathP i A a0 a1 | .cPathP i A a0 a1 =>
      (!nameEq d i && coreExprDimFree d A) || coreExprDimFree d a0 || coreExprDimFree d a1
  | .plam i t => !nameEq d i && coreExprDimFree d t
  | .papp p r | .merid p r => coreExprDimFree d p || sDimHasVar d r
  | .squash x y r => coreExprDimFree d x || coreExprDimFree d y || sDimHasVar d r
  | .split φ t ψ u => sCofHasDim d φ || coreExprDimFree d t || sCofHasDim d ψ || coreExprDimFree d u
  | .glue φ T e B | .cGlue φ T e B =>
      sCofHasDim d φ || coreExprDimFree d T || coreExprDimFree d e || coreExprDimFree d B
  | .glueTm φ T e t B a =>
      sCofHasDim d φ || coreExprDimFree d T || coreExprDimFree d e ||
      coreExprDimFree d t || coreExprDimFree d B || coreExprDimFree d a
  | .unglue φ e B g => sCofHasDim d φ || coreExprDimFree d e || coreExprDimFree d B || coreExprDimFree d g
  | .com i A r r' φ j t b =>
      (!nameEq d i && coreExprDimFree d A) || sDimHasVar d r || sDimHasVar d r' ||
      sCofHasDim d φ || (!nameEq d j && coreExprDimFree d t) || coreExprDimFree d b
  | .fhcom A r r' φ j t b | .hcom A r r' φ j t b =>
      coreExprDimFree d A || sDimHasVar d r || sDimHasVar d r' ||
      sCofHasDim d φ || (!nameEq d j && coreExprDimFree d t) || coreExprDimFree d b
  | .coe i A r r' b | .coeSusp i A r r' b | .coeTrunc i A r r' b =>
      (!nameEq d i && coreExprDimFree d A) || sDimHasVar d r || sDimHasVar d r' || coreExprDimFree d b
  | .boolRec _ C t u0 u1 | .natRec _ C t _ _ u0 u1 | .sumRec _ C _ t _ u0 u1
  | .listRec _ C t _ _ _ u0 u1 | .truncRec _ C _ t u0 u1 =>
      coreExprDimFree d C || coreExprDimFree d t || coreExprDimFree d u0 || coreExprDimFree d u1
  | .s1Rec _ C b i l sc =>
      coreExprDimFree d C || coreExprDimFree d b || (!nameEq d i && coreExprDimFree d l) || coreExprDimFree d sc
  | .suspRec _ C nT sT _ i m sc =>
      coreExprDimFree d C || coreExprDimFree d nT || coreExprDimFree d sT ||
      (!nameEq d i && coreExprDimFree d m) || coreExprDimFree d sc
  | .id A a0 a1 | .cId A a0 a1 =>
      coreExprDimFree d A || coreExprDimFree d a0 || coreExprDimFree d a1
  | .idIn φ p => sCofHasDim d φ || coreExprDimFree d p
  | .idRec _ _ C A a0 dT e =>
      coreExprDimFree d C || coreExprDimFree d A || coreExprDimFree d a0 || coreExprDimFree d dT || coreExprDimFree d e
  | .coeId i A a0 a1 r r' b =>
      (!nameEq d i && (coreExprDimFree d A || coreExprDimFree d a0 || coreExprDimFree d a1)) ||
      sDimHasVar d r || sDimHasVar d r' || coreExprDimFree d b
  | .quot A _ _ R | .cQuot A _ _ R => coreExprDimFree d A || coreExprDimFree d R
  | .quotIn a => coreExprDimFree d a
  | .quotEq a0 a1 rel r =>
      coreExprDimFree d a0 || coreExprDimFree d a1 || coreExprDimFree d rel || sDimHasVar d r
  | .quotTrunc x y p q r s =>
      coreExprDimFree d x || coreExprDimFree d y || coreExprDimFree d p || coreExprDimFree d q ||
      sDimHasVar d r || sDimHasVar d s
  | .quotRec _ C _ f eq tr sc =>
      coreExprDimFree d C || coreExprDimFree d f || coreExprDimFree d eq || coreExprDimFree d tr || coreExprDimFree d sc
  | .coeQuot i A _ _ R r r' b =>
      (!nameEq d i && (coreExprDimFree d A || coreExprDimFree d R)) ||
      sDimHasVar d r || sDimHasVar d r' || coreExprDimFree d b
  | .pushout A B C f g | .cPushout A B C f g =>
      coreExprDimFree d A || coreExprDimFree d B || coreExprDimFree d C || coreExprDimFree d f || coreExprDimFree d g
  | .inlP a | .inrP a => coreExprDimFree d a
  | .glueP f g c r =>
      coreExprDimFree d f || coreExprDimFree d g || coreExprDimFree d c || sDimHasVar d r
  | .pushoutRec _ M _ fl _ fr _ i fg sc =>
      coreExprDimFree d M || coreExprDimFree d fl || coreExprDimFree d fr ||
      (!nameEq d i && coreExprDimFree d fg) || coreExprDimFree d sc
  | .coePushout i A B C f g r r' b =>
      (!nameEq d i && (coreExprDimFree d A || coreExprDimFree d B || coreExprDimFree d C ||
        coreExprDimFree d f || coreExprDimFree d g)) ||
      sDimHasVar d r || sDimHasVar d r' || coreExprDimFree d b

/-- `true` iff dimension binder `i` does NOT occur free in `e` (enforcing non-dependent `Path`/`=`). -/
def dimNotFreeIn (i : Name) (e : CoreExpr) : Bool := !coreExprDimFree i e

/-- Check whether term variable `v` occurs free in a canonical core `CoreExpr`. -/
def coreExprVarFree (v : Name) : CoreExpr → Bool
  | .var x _ => nameEq v x
  | .empty | .unit | .bool | .nat | .qvar _ _ _ | .tt | .true | .false | .zero | .natLit _
  | .abort | .u _ | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _
  | .nil | .s1 | .cS1 _ | .base | .loop _ | .north | .south => false
  | .succ a | .inl a | .inr a | .fst a | .snd a | .plam _ a | .papp a _
  | .el a | .lift a | .list a | .cList a | .susp a | .cSusp a | .merid a _
  | .trunc a | .cTrunc a | .inTrunc a | .quotIn a | .inlP a | .inrP a => coreExprVarFree v a
  | .sum a b | .app a b | .pair a b | .split _ a _ b | .coe _ a _ _ b
  | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b | .squash a b _
  | .ann a b | .cSum a b | .cons a b => coreExprVarFree v a || coreExprVarFree v b
  | .pi x a b | .sigma x a b | .lam x a b | .cPi x a b | .cSigma x a b =>
      coreExprVarFree v a || (!nameEq v x && coreExprVarFree v b)
  | .quot a x y r | .cQuot a x y r =>
      coreExprVarFree v a || (!nameEq v x && !nameEq v y && coreExprVarFree v r)
  | .pathP _ a b c | .cPathP _ a b c | .glue _ a b c | .cGlue _ a b c
  | .unglue _ a b c | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c
  | .quotEq a b c _ | .glueP a b c _ =>
      coreExprVarFree v a || coreExprVarFree v b || coreExprVarFree v c
  | .glueTm _ a b c d e | .pushout a b c d e | .cPushout a b c d e =>
      coreExprVarFree v a || coreExprVarFree v b || coreExprVarFree v c || coreExprVarFree v d || coreExprVarFree v e
  | .emptyRec x C t => (!nameEq v x && coreExprVarFree v C) || coreExprVarFree v t
  | .boolRec x C t u0 u1 =>
      (!nameEq v x && coreExprVarFree v C) || coreExprVarFree v t || coreExprVarFree v u0 || coreExprVarFree v u1
  | .natRec x C z k r s t =>
      (!nameEq v x && coreExprVarFree v C) || coreExprVarFree v z ||
      (!nameEq v k && !nameEq v r && coreExprVarFree v s) || coreExprVarFree v t
  | .sumRec x C a u b w t =>
      (!nameEq v x && coreExprVarFree v C) || (!nameEq v a && coreExprVarFree v u) ||
      (!nameEq v b && coreExprVarFree v w) || coreExprVarFree v t
  | .listRec x C z h t r c xs =>
      (!nameEq v x && coreExprVarFree v C) || coreExprVarFree v z ||
      (!nameEq v h && !nameEq v t && !nameEq v r && coreExprVarFree v c) || coreExprVarFree v xs
  | .s1Rec x C b _ l sc =>
      (!nameEq v x && coreExprVarFree v C) || coreExprVarFree v b || coreExprVarFree v l || coreExprVarFree v sc
  | .suspRec x C nT sT a _ m sc =>
      (!nameEq v x && coreExprVarFree v C) || coreExprVarFree v nT || coreExprVarFree v sT ||
      (!nameEq v a && coreExprVarFree v m) || coreExprVarFree v sc
  | .truncRec x C a f sq sc =>
      (!nameEq v x && coreExprVarFree v C) || (!nameEq v a && coreExprVarFree v f) ||
      coreExprVarFree v sq || coreExprVarFree v sc
  | .id A a0 a1 | .cId A a0 a1 =>
      coreExprVarFree v A || coreExprVarFree v a0 || coreExprVarFree v a1
  | .idIn _ p => coreExprVarFree v p
  | .idRec y p C A a0 dT e =>
      (!nameEq v y && !nameEq v p && coreExprVarFree v C) ||
      coreExprVarFree v A || coreExprVarFree v a0 || coreExprVarFree v dT || coreExprVarFree v e
  | .coeId _ A a0 a1 _ _ b | .quotTrunc A a0 a1 b _ _ =>
      coreExprVarFree v A || coreExprVarFree v a0 || coreExprVarFree v a1 || coreExprVarFree v b
  | .quotRec x C a f eq tr sc =>
      (!nameEq v x && coreExprVarFree v C) || (!nameEq v a && coreExprVarFree v f) ||
      coreExprVarFree v eq || coreExprVarFree v tr || coreExprVarFree v sc
  | .coeQuot _ A x y R _ _ b =>
      coreExprVarFree v A || (!nameEq v x && !nameEq v y && coreExprVarFree v R) || coreExprVarFree v b
  | .pushoutRec x M a fl b fr c _ fg sc =>
      (!nameEq v x && coreExprVarFree v M) || (!nameEq v a && coreExprVarFree v fl) ||
      (!nameEq v b && coreExprVarFree v fr) || (!nameEq v c && coreExprVarFree v fg) || coreExprVarFree v sc
  | .coePushout _ A B C f g _ _ b =>
      coreExprVarFree v A || coreExprVarFree v B || coreExprVarFree v C ||
      coreExprVarFree v f || coreExprVarFree v g || coreExprVarFree v b

/-- `true` iff term binder `x` does NOT occur free in `e` (preventing `->`/`*` binder capture). -/
def varNotFreeIn (x : Name) (e : CoreExpr) : Bool := !coreExprVarFree x e

/-- `true` iff `v` occurs free in any `let`-bound RHS in `letEnv` (closing indirect zeta-capture
    attacks when elaborating wildcard binders `fun _ => body` into fresh names `_w<k>`). -/
def letEnvVarFree (v : Name) : List (Name × LetSlot) → Bool
  | [] => false
  | (_, .zeta e _) :: rest => surfaceVarFree v e || letEnvVarFree v rest
  | (_, _) :: rest => letEnvVarFree v rest

/-! ### Binder hygiene for zeta-expanded `let` (defects `D4`–`D5`, 2026-11-26 review; Issue #16)

`SurfaceMatches` relates *named* terms. A zeta-expanded `let` has no core binder, so every binder
the core side introduces is tracked in the scoped stack `ValCtx.letEnv : List (Name × LetSlot)`:

- a new term binder `x` prepends `(x, .bound)` (shadowing outer `let`s named `x`), and replaces
  every older active `.zeta e rc?` whose right-hand side mentions `x` with `.blocked` in place
  (clearing any saved `rc?` whose `ihVar` is shadowed by `x`);
- a new dimension binder `i` replaces every active `.zeta e rc?` whose right-hand side mentions `i`
  with `.blocked` in place;
- an active or `.blocked` zeta-`let` name is never matched by name (`nameMatchable`).

`surfaceDimOccurs` checks free dimension occurrences (pruning under dimension binders `<i>`, `(i. A)`,
`∀ i`, `com`/`hcom`/`fhcom`, `coe*`, `s1Rec`/`suspRec`/`pushoutRec`, and `match` `loop i` /
`merid a i`, while treating `by { ... }` conservatively, #252). -/

def surfaceLeafDimOccurs (d : Name) : SurfaceLeaf → Bool
  | .loop r => sDimHasVar d r
  | _ => false

def surfaceUnOpDimOccurs (d : Name) : SurfaceUnOp → Bool
  | .papp r | .merid r => sDimHasVar d r
  | .idIn φ => sCofHasDim d φ
  | _ => false

def surfaceBinOpDimOccurs (d : Name) : SurfaceBinOp → Bool
  | .squash r => sDimHasVar d r
  | _ => false


abbrev surfaceDimOccursSpec (d : Name) : SurfaceAnySpec Unit :=
  { onLeaf := fun _ k => surfaceLeafDimOccurs d k
    onUnOp := fun _ op => surfaceUnOpDimOccurs d op
    onBinOp := fun _ op => surfaceBinOpDimOccurs d op
    onDim := fun _ r => sDimHasVar d r
    onCof := fun _ φ => sCofHasDim d φ
    enterDim := fun i _ => if nameEq d i then none else some ()
    enterPat := fun p _ => if surfacePatBindsDim d p then none else some ()
    onByTactics := fun _ => true }

/-- Check whether dimension name `d` occurs free in a `SurfaceExpr` (#148, #252). -/
abbrev surfaceDimOccurs (d : Name) (e : SurfaceExpr) : Bool := SurfaceExpr.anyScoped (surfaceDimOccursSpec d) e ()

abbrev surfaceOptDimOccurs (d : Name) (e? : Option SurfaceExpr) : Bool :=
  SurfaceOptExpr.anyScoped (surfaceDimOccursSpec d) e? ()

abbrev surfaceMotiveDimOccurs (d : Name) (m? : Option (Name × SurfaceExpr)) : Bool :=
  SurfaceOptMotive.anyScoped (surfaceDimOccursSpec d) m? ()

abbrev surfaceBranchesDimOccurs (d : Name) (brs : List (SurfacePat × SurfaceExpr)) : Bool :=
  SurfaceBranches.anyScoped (surfaceDimOccursSpec d) brs ()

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
        if surfaceVarFree x e then (p.1, .blocked)
        else (p.1, .zeta e (rc?.bind fun rc => if nameEq x rc.ihVar then none else some rc))
    | s => (p.1, s)

/-- Enter a dimension binder `i`: mark in place every active zeta-`let` whose right-hand side
    mentions `i` as `.blocked`. -/
def letEnvBindDim (i : Name) (env : List (Name × LetSlot)) : List (Name × LetSlot) :=
  env.map fun p =>
    match p.2 with
    | .zeta e rc? => if surfaceDimOccurs i e then (p.1, .blocked) else (p.1, .zeta e rc?)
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

/-- Bind the recursion hypothesis `r` of a surface `match` step on `Nat` or `List`, a binder only
    the core side has: like `bindVar`, and then marked `.blocked` in `letEnv`, so `r` is matched by
    no surface name and fills no instance slot (`letNameMatchable`, `SurfaceInstFill`) until a later binder
    of the same name shadows it. In the right-hand side of a zeta-`let` bound outside the step,
    checked at a use inside it, `boundSinceLet` blocks `r` as well. -/
def ValCtx.bindRecHyp (ctx : ValCtx) (r : Name) : ValCtx :=
  let c := ctx.bindVar r
  { c with letEnv := (r, .blocked) :: c.letEnv }

/-- Enter a dimension binder `i`: every zeta-`let` whose right-hand side mentions `i` is blocked. -/
def ValCtx.bindDim (ctx : ValCtx) (i : Name) : ValCtx :=
  { ctx with letEnv := letEnvBindDim i ctx.letEnv }

/-- Enter the body of a zeta-expanded `let x := e`. The surface name `x` is rebound, so it shadows
    the recursion variables exactly as a binder does. -/
def ValCtx.bindLet (ctx : ValCtx) (x : Name) (e : SurfaceExpr) : ValCtx :=
  { ctx with
    letEnv := (x, .zeta e ctx.recCtx) :: ctx.letEnv
    recCtx := clearRecOn x ctx.recCtx }

def ValCtx.withRec (ctx : ValCtx) (rc : Option RecCtx) : ValCtx := { ctx with recCtx := rc }

/-- The constructor form the scrutinee takes in the step branch of a `Nat` match: `succ k`. -/
def natStepScrut (k : Name) : SurfaceExpr := .unOp .succ (.var k none)

/-- The constructor form the scrutinee takes in the step branch of a `List` match: `cons h t`. -/
def listStepScrut (h t : Name) : SurfaceExpr := .binOp .cons (.var h none) (.var t none)

/-- Enter a branch of a root-level structurally recursive `match` on `scrutName` (issue #38).
    Inside the branch the author's `scrutName` denotes the current call's argument, which is the
    branch's constructor form `rhs` (`zero`/`succ k`, `nil`/`cons h t`), so it is bound as a
    zeta-`let` to `rhs`. When a pattern binder in `pats` reuses the name, the name refers to that
    binder instead and nothing is bound. -/
def ValCtx.bindScrut (ctx : ValCtx) (scrutName : Name) (pats : List Name) (rhs : SurfaceExpr) : ValCtx :=
  if pats.any (nameEq · scrutName) then ctx else ctx.bindLet scrutName rhs


/-- The `letEnv` half of `nameMatchable`: the nearest entry for `x` is neither an active
    zeta-`let` (which has no core binder) nor a `.blocked` zeta-`let`. -/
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

/-- A surface variable may be matched *by name* only if its nearest entry in `letEnv` is neither
    an active zeta-`let` nor a `.blocked` zeta-`let` (`letNameMatchable`), and it is not the
    declaration's own unshadowed name (`isOwnDeclName`). -/
def nameMatchable (ctx : ValCtx) (x : Name) : Bool :=
  letNameMatchable ctx x && !isOwnDeclName ctx x

/-- Whether a list of binder modes contains an implicit or instance one, a slot the elaborator
    fills (structural, so the application checker stays free of decidable-equality instances). -/
def hasImplicitMode : List BinderMode → Bool
  | [] => false
  | .implicit :: _ => true
  | .inst :: _ => true
  | .explicit :: ms => hasImplicitMode ms

/-- Whether an already-peeled `SurfaceExpr` spine head is an unshadowed global with an implicit
    parameter (`implicitGlobalHead`). -/
def implicitGlobalHeadFrom (ctx : ValCtx) : SurfaceExpr → Bool
  | .var g _ =>
      match memName g ctx.tctx with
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
                  | none => false
  | .qvar mod g _ =>
      match findEntryModName (·.mod) (·.name) mod g ctx.metaEnv with
      | some entry => hasImplicitMode entry.modes
      | none => false
  | _ => false

/-- Whether the spine of `e` is headed by a global with an implicit parameter: a qualified name,
    or an unqualified one that no local binder or `let` has and that is not the declaration's own
    name (which matches only as a self-call, `isOwnDeclName`). Such an application places its
    implicit slots by binder mode (`globalApp`, `globalAppQual`, `qualGlobalApp`), so `noImpApp`,
    which would let an explicit argument fill an implicit slot, does not apply (issue #231). -/
def implicitGlobalHead (ctx : ValCtx) (e : SurfaceExpr) : Bool :=
  let (hd, _) := collectSurfaceApp e
  implicitGlobalHeadFrom ctx hd

/-- Check that a projection declaration's leading `k + 1` binder modes are `k` `.implicit`
    structure parameters followed by one `.explicit` receiver (`self`), ignoring any trailing
    function-type parameters of the projected field itself. -/
def hasProjPrefixModes : Nat → List BinderMode → Bool
  | 0, .explicit :: _ => true
  | k + 1, .implicit :: rest => hasProjPrefixModes k rest
  | _, _ => false

/-- Expected total argument count (`paramCount + 1`: implicit structure params + explicit `self`)
    for a declared structure projection `(pMod, pName)`, checking its leading binder modes. -/
def projStepArity? (env : SurfaceMetaEnv) (pMod : ModName) (pName : Name) : Option Nat :=
  match findStructOfProj env pMod pName with
  | none => none
  | some (sMod, sName) =>
      match lookupStructMeta env sMod sName with
      | none => none
      | some sm =>
          if hasProjPrefixModes sm.paramCount (lookupQualMetaModes env pMod pName) then
            some (sm.paramCount + 1)
          else none


def peelProjStep (env : SurfaceMetaEnv) (curMod : ModName) (impMods : List ModName)
    (v1 : CoreExpr) : Option (ModName × Name × CoreExpr) :=
  match collectSApp v1 with
  | (.qvar pMod pName _, args) =>
      if modNameEq pMod curMod || memMod pMod impMods then
        match projStepArity? env pMod pName with
        | some arity =>
            -- `Nat.beq`, not `==`: `checkSurfaceInstFill` puts this in the application checker's
            -- closure, which the `ValidateApp` cost ratchet keeps free of `decide`.
            if Nat.beq args.length arity then
              match args.getLast? with
              | some recv => some (pMod, pName, recv)
              | none => none
            else none
        | none => none
      else none
  | _ => none


def letRhsExpr (ty? : Option SurfaceExpr) (eVal : SurfaceExpr) : SurfaceExpr :=
  match ty? with
  | some T => .binOp .ann eVal T
  | none => eVal

/-- Generalized motive match for trailing-parameter structural recursion (`D15`, issue #5):
    peels the generalized `Pi` telescope for trailing parameters `ps` inside an explicit motive. -/

def sufPreNames (params : List Name) (suf : List SurfaceParam) : List Name :=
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

inductive SurfaceValErr where
  | stmtMismatch (mod : ModName) (decl : Name) (span : Span)
  | bodyMismatch (mod : ModName) (decl : Name) (span : Span)
  | tacticInTransparentDef (mod : ModName) (decl : Name) (span : Span)
  /-- The declaration contains a named hole `?h` (`SurfaceDecl.hasNamedHole`), which batch checking
      never accepts (issue #155). -/
  | namedHole (mod : ModName) (decl : Name) (span : Span)
  | moduleHeaderMismatch (mod : ModName)
  | declCountMismatch (mod : ModName)
  | moduleCountMismatch
  deriving DecidableEq, Repr

def checkMotive (chk : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx)
    (m? : Option (Name × SurfaceExpr)) (x : Name) (C' : CoreExpr) : Bool :=
  match m? with | none => true | some (mx, C) => nameEq mx x && chk (ctx.bindVar x) C C'


def checkOpt (chk : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx)
    (a? : Option SurfaceExpr) (A' : CoreExpr) : Bool :=
  match a? with | none => true | some A => chk ctx A A'


/-- Fuel for `checkSurfaceInstFill`: the longest projection chain an instance slot may hold. The
    elaborator's search stops at `instSearchDepth`, below it. -/
def instFillFuel : Nat := 64

/-- The binder modes and the arguments of `v1` when it is a declared instance of the current or
    an imported module (`SurfaceMetaEntry.isInstance`, ADR-19 rule 4) applied to arguments. -/
def peelInstApp (env : SurfaceMetaEnv) (curMod : ModName) (impMods : List ModName) (v1 : CoreExpr) :
    Option (List BinderMode × List CoreExpr) :=
  match collectSApp v1 with
  | (.qvar m g _, args) =>
      match modNameEq m curMod || memMod m impMods with
      | true =>
          match findEntryModName (·.mod) (·.name) m g env with
          | some e =>
              match e.isInstance with
              | true => some (e.modes, args)
              | false => none
          | none => none
      | false => none
  | _ => none

/-- Whether `args` holds exactly one argument for each binder mode of `ms`, every mode is an
    implicit or an instance one, and `chk` admits each argument at an instance mode. The arguments
    at implicit modes are left to the kernel's typing, as `SurfaceArgsMatch.skipImp` leaves them. -/
def instArgsOk (chk : CoreExpr → Bool) : List BinderMode → List CoreExpr → Bool
  | [], [] => true
  | .implicit :: ms, _ :: as => instArgsOk chk ms as
  | .inst :: ms, a :: as =>
      match chk a with
      | true => instArgsOk chk ms as
      | false => false
  | _, _ => false

/-- `checkSurfaceInstFill` on the fields of `ValCtx` it reads. -/
def checkSurfaceInstFillAux (tctx : List Name) (letEnv : List (Name × LetSlot)) (env : SurfaceMetaEnv)
    (curMod : ModName) (impMods : List ModName) : Nat → CoreExpr → Bool
  | 0, _ => false
  | fuel + 1, a =>
      match a with
      | .var x [] =>
          match memName x tctx with
          | true =>
              match lookupLet x letEnv with
              | none | some (.bound, _) => true
              | some (.zeta _ _, _) | some (.blocked, _) => false
          | false => false
      | _ =>
          match peelProjStep env curMod impMods a with
          | some (_, _, recv) => checkSurfaceInstFillAux tctx letEnv env curMod impMods fuel recv
          | none =>
              match peelInstApp env curMod impMods a with
              | some (ms, args) =>
                  instArgsOk (checkSurfaceInstFillAux tctx letEnv env curMod impMods fuel) ms args
              | none => false

/-- Whether the core term `a` may fill an instance slot (`SurfaceInstFill`): a term variable bound in
    scope that no zeta-`let` shadows and that is not a `match` step's recursion hypothesis
    (`letNameMatchable`, `ValCtx.bindRecHyp`), a declared structure projection
    (`peelProjStep`) applied to such a fill, or a declared instance (`peelInstApp`) applied to
    such fills at its instance binders (`instArgsOk`). The kernel types the fill, so a projection
    that fills a slot whose type is a class has a class type. Fuel bounds the nesting
    (`instFillFuel`). -/
def checkSurfaceInstFill (ctx : ValCtx) (fuel : Nat) (a : CoreExpr) : Bool :=
  checkSurfaceInstFillAux ctx.tctx ctx.letEnv ctx.metaEnv ctx.curMod ctx.impMods fuel a

/-- The explicit instance argument `{{e}}` at the front of an argument list, and the rest. -/
def splitInstArg : List SurfaceExpr → Option (SurfaceExpr × List SurfaceExpr)
  | .unOp .instArg a :: rest => some (a, rest)
  | _ => none

/-- Check the surface arguments `v2s` against the core arguments `v1s` under the binder modes `ms`:
    an implicit slot consumes a core argument only, an explicit slot one of each, and arguments
    past the known modes are checked as explicit. An instance slot consumes `{{e}}` and a core
    argument that `e` matches, or else only a core argument that `checkSurfaceInstFill` admits. -/
@[specialize] def checkSurfaceArgs (chk : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx) :
    List BinderMode → List SurfaceExpr → List CoreExpr → Bool
  | [], [], [] => true
  | .implicit :: ms, v2s, _ :: v1s => checkSurfaceArgs chk ctx ms v2s v1s
  | .inst :: ms, v2s, a1 :: v1s =>
      match splitInstArg v2s with
      | some (a2, v2s') =>
          match chk ctx a2 a1 with
          | true => checkSurfaceArgs chk ctx ms v2s' v1s
          | false => false
      | none =>
          match checkSurfaceInstFill ctx instFillFuel a1 with
          | true => checkSurfaceArgs chk ctx ms v2s v1s
          | false => false
  | .explicit :: ms, a2 :: v2s, a1 :: v1s =>
      match chk ctx a2 a1 with
      | true => checkSurfaceArgs chk ctx ms v2s v1s
      | false => false
  | [], a2 :: v2s, a1 :: v1s =>
      match chk ctx a2 a1 with
      | true => checkSurfaceArgs chk ctx [] v2s v1s
      | false => false
  | _ :: _, [], [] => true
  | _, _, _ => false


/-- Stage 1: Direct 1-level outer-dispatched structural & sugar check (PoC 7 factored pattern). -/
def checkSurfaceProjLoop (go : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx)
    (e : SurfaceExpr) (field : Name) : Nat → List (ModName × Name) → CoreExpr → Bool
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
          hereOk || checkSurfaceProjLoop go ctx e field fuel chain recv


/-- The number of leading implicit binders in a list of binder modes. -/
def leadingImplicits : List BinderMode → Nat
  | .implicit :: ms => leadingImplicits ms + 1
  | _ => 0

/-- `(a : T)` against core `(a' : T') x₁ … xₖ`, where `k ≠ 0` is the number of leading implicit
    binders `T` declares. These are the arguments the elaborator inserts for an annotated term it
    applies, and for a typed `let`'s right-hand side wherever the `let` is used (issue #236). Like
    `SurfaceArgsMatch.skipImp`, the inserted arguments are left to the kernel's typing. An implicit
    binder after an explicit one is not covered. -/
def checkSurfaceAnnImplicits (go : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx) (a T : SurfaceExpr)
    (v1 : CoreExpr) : Bool :=
  match collectSApp v1 with
  | (.ann a' T', args@(_ :: _)) =>
      Nat.beq args.length (leadingImplicits (extractRetModes T)) && go ctx a a' && go ctx T T'
  | _ => false

/-- `checkSurfaceAnnImplicits` for an annotation, `false` for every other binary operator. Every
    constructor is listed: a wildcard arm compiles to a sparse `casesOn` whose equation lemma
    Lean `4.36.0` realizes in each module that needs it, and two such modules cannot be
    imported together. -/
def checkSurfaceBinOpImplicits (go : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx) :
    SurfaceBinOp → SurfaceExpr → SurfaceExpr → CoreExpr → Bool
  | .ann, a, T, v1 => checkSurfaceAnnImplicits go ctx a T v1
  | .sum, _, _, _ | .cSum, _, _, _ | .cons, _, _, _ | .pair, _, _, _ | .squash _, _, _, _ => false

def checkSurfaceDirect (go : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx) (e : SurfaceExpr) (v1 : CoreExpr) : Bool :=
  match e with
  | .leaf k => leafMatches k v1
  | .unOp op a => match unOpUnwrap op v1 with | some a' => go ctx a a' | none => false
  | .binOp op a b =>
      (match binOpUnwrap op v1 with | some (a', b') => go ctx a a' && go ctx b b' | none => false) ||
      checkSurfaceBinOpImplicits go ctx op a b v1
  | .var x lvls? => match v1 with
      | .var x' coreLvls =>
          nameEq x x' && nameMatchable ctx x && varVisibleUnqual ctx x &&
          lvlsMatchLazy (memName x ctx.tctx)
            (fun _ => lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs x) lvls? coreLvls
      | .qvar m' x' coreLvls =>
          nameEq x x' && !memName x ctx.tctx && nameMatchable ctx x &&
          varResolvesToImport ctx m' x &&
          lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m' x) lvls? coreLvls
      | _ => false
  | .qvar m x lvls? => match v1 with
      | .qvar m' x' coreLvls =>
          modNameEq m m' && nameEq x x' &&
          lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m x) lvls? coreLvls
      | _ => false
  | .noImpVar x lvls? => match v1 with
      | .var x' coreLvls =>
          nameEq x x' && nameMatchable ctx x && varVisibleUnqual ctx x &&
          lvlsMatchLazy (memName x ctx.tctx)
            (fun _ => lookupMetaLvlAritySpecs ctx.metaEnv ctx.curMod ctx.impSpecs x) lvls? coreLvls
      | .qvar m' x' coreLvls =>
          nameEq x x' && !memName x ctx.tctx && nameMatchable ctx x &&
          varResolvesToImport ctx m' x &&
          lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m' x) lvls? coreLvls
      | _ => false
  | .noImpQVar m x lvls? => match v1 with
      | .qvar m' x' coreLvls =>
          modNameEq m m' && nameEq x x' &&
          lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m x) lvls? coreLvls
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
          (nameEq x ['_'] && !surfaceVarFree x' body && !letEnvVarFree x' ctx.letEnv &&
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
      checkSurfaceProjLoop go ctx e field (ctx.metaEnv.length + 2) [] v1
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
          go ((ctx.bindVar k).bindRecHyp r) s s' && !surfaceVarFree r s
      | [(.pInl a, u), (.pInr b, v)], .sumRec x C' a' u' b' v' sc' =>
          nameEq a a' && nameEq b b' && checkMotive go ctx m? x C' &&
          go (ctx.bindVar a) u u' && go (ctx.bindVar b) v v' && go ctx sc sc'
      | [(.pNil, z), (.pCons h t, c)], .listRec x C' z' h' t' r c' sc' =>
          nameEq h h' && nameEq t t' && checkMotive go ctx m? x C' && go ctx z z' && go ctx sc sc' &&
          go (((ctx.bindVar h).bindVar t).bindRecHyp r) c c' && !surfaceVarFree r c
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


def checkSurfaceLetZeta (go : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx) (e : SurfaceExpr) (v1 : CoreExpr) : Bool :=
  match e with
  | .letIn x ty? e' body =>
      surfaceVarFree x body &&
      go (ctx.bindLet x (match ty? with | some T => .binOp .ann e' T | none => e')) body v1
  | .var x none => match lookupLet x ctx.letEnv with
      | some (.zeta e' rc?, outerEnv) =>
          go { ctx with letEnv := boundSinceLet x ctx.letEnv ++ outerEnv, recCtx := rc? } e' v1
      | _ => false
  | _ => false


/-- Branch 1 of `checkSurfaceAppSpine` (#124): global spine match against an already-peeled surface spine,
    checking local shadowing before peeling `v1` and sharing the `SurfaceMetaEnv` lookup for `(levelArity, modes)`. -/
@[specialize] def checkSurfaceGlobalSpine (go : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx)
    (surfaceHead : SurfaceExpr) (surfaceArgs : List SurfaceExpr) (v1 : CoreExpr) : Bool :=
  match surfaceHead with
  | .var g lvls? =>
      match memName g ctx.tctx with
      | true => false
      | false =>
          match letNameMatchable ctx g with
          | false => false
          | true =>
              match nameEq g ctx.declName with
              | true => false
              | false =>
                  let (coreHead, coreArgs) := collectSApp v1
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
                  | _ => false
  | .qvar mod g lvls? =>
      let (coreHead, coreArgs) := collectSApp v1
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
      | _ => false
  | _ => false

/-- Branch 2 of `checkSurfaceAppSpine` (#124): structural self-call match against an already-peeled surface spine. -/
def checkSurfaceRecSelfSpine (ctx : ValCtx) (surfaceHead : SurfaceExpr) (surfaceArgs : List SurfaceExpr) (v1 : CoreExpr) : Bool :=
  match ctx.recCtx, surfaceHead, v1 with
  | some rc, .var g lvls?, .var coreName [] =>
      match nameEq g rc.selfFn with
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
                  | false => false
  | some rc, .noImpVar g lvls?, .var coreName [] =>
      match nameEq g rc.selfFn with
      | false => false
      | true =>
          match nameEq coreName rc.ihVar with
          | false => false
          | true =>
              match recLvlsMatch rc.selfLvlParams lvls? with
              | true => matchRecArgs rc.scrutName rc.recVar rc.allParams surfaceArgs
              | false => false
  | _, _, _ => false

/-- Whether Branch 1 of `checkSurfaceAppSpine` reaches its argument checks with aligned argument lists:
    the surface head is a global that the core head names with matching levels, and the argument lists
    have the lengths the binder modes require (issue #258). -/
def globalSpineAligned (ctx : ValCtx) (e : SurfaceExpr) (v1 : CoreExpr) : Bool :=
  checkSurfaceGlobalSpine (fun _ _ _ => true) ctx (collectSurfaceApp e).1 (collectSurfaceApp e).2 v1

/-- Application spine check: peels `collectSurfaceApp e` once across global spine, structural
    self-call, and ordinary application checks, short-circuiting across the three branches.

    Branch 3 (`noImpApp`) is skipped when Branch 1 failed after its head, levels and argument
    shape all matched (`checkSurfaceGlobalSpine` with an always-`true` argument check, `globalSpineAligned`):
    Branch 1 then failed on an aligned argument pair, and Branch 3 would only re-check the same pairs
    through the spine prefix, doubling the work at every nesting level (issue #258). Skipping a
    branch only turns `true` into `false`, so soundness is unaffected. -/
@[inline] def checkSurfaceAppSpine (go : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx) (e : SurfaceExpr) (v1 : CoreExpr) : Bool :=
  let (surfaceHead, surfaceArgs) := collectSurfaceApp e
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
                  | false =>
                      match go ctx f f' with
                      | true => go ctx u u'
                      | false => false
          | _, _ => false


def checkSurfaceWrap (go : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx) (e : SurfaceExpr) (v1 : CoreExpr) : Bool :=
  match v1 with | .el inner => go ctx e inner | .lift inner => go ctx e inner | .ann inner _ => go ctx e inner | _ => false

/-- Whether no global of the unqualified name `x` is visible, not even ambiguously: a name that
    resolves to a global, or is ambiguous among several, is never a method. -/
def noGlobalUnqual (ctx : ValCtx) (x : Name) : Bool :=
  match resolveVisibleUnqual (·.mod) (·.name) ctx.metaEnv ctx.curMod ctx.impSpecs x with
  | .notFound => true
  | _ => false

/-- A method application (ADR-19 rule 3, `SurfaceMatches.methodApp`): an unqualified `f` that no binder,
    `let` or global claims and that one visible structure `S` declares as a field
    (`resolveMethod`), against `S_f` applied at least through its receiver. The receiver is an
    instance slot (`methodModes`), so it holds `{{e}}` or a fill `checkSurfaceInstFill` admits. -/
def checkSurfaceMethodApp (go : ValCtx → SurfaceExpr → CoreExpr → Bool) (ctx : ValCtx) (e : SurfaceExpr)
    (v1 : CoreExpr) : Bool :=
  match collectSurfaceApp e with
  | (.var f lvls?, surfaceArgs) =>
      match collectSApp v1 with
      | (.qvar m p coreLvls, coreArgs) =>
          match memName f ctx.tctx with
          | true => false
          | false =>
              match nameMatchable ctx f && noGlobalUnqual ctx f with
              | false => false
              | true =>
                  match resolveMethod ctx.metaEnv ctx.curMod ctx.impMods f with
                  | none => false
                  | some (sMod, sName) =>
                      match modNameEq m sMod && nameEq p (structProjName sName f) with
                      | false => false
                      | true =>
                          match projStepArity? ctx.metaEnv m p with
                          | some (n + 1) =>
                              Nat.ble (n + 1) coreArgs.length &&
                              lvlsMatch false (lookupQualMetaLvlArity ctx.metaEnv m p) lvls? coreLvls &&
                              checkSurfaceArgs go ctx (methodModes n (lookupQualMetaModes ctx.metaEnv m p))
                                surfaceArgs coreArgs
                          | _ => false
      | _ => false
  | _ => false

def checkSurfaceMatches : Nat → ValCtx → SurfaceExpr → CoreExpr → Bool
  | 0, _, _, _ => false
  | fuel + 1, ctx, e, v1 =>
      let go := checkSurfaceMatches fuel
      checkSurfaceDirect go ctx e v1 || checkSurfaceLetZeta go ctx e v1 ||
      checkSurfaceAppSpine go ctx e v1 || checkSurfaceWrap go ctx e v1 || checkSurfaceMethodApp go ctx e v1


def checkSurfaceParamsTy (fuel : Nat) (ctx : ValCtx) : List SurfaceParam → SurfaceExpr → CoreExpr → Bool
  | [], retTy, coreTy => checkSurfaceMatches fuel ctx retTy coreTy
  | p :: ps, retTy, .pi x A' B' =>
      nameEq p.name x && checkSurfaceMatches fuel ctx p.ty A' &&
      checkSurfaceParamsTy fuel (ctx.bindParam p.name) ps retTy B'
  | _ :: _, _, _ => false


def checkSurfaceBodyRecMatch (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo) (body : SurfaceExpr) : CoreExpr → Bool
  | .el v1 => checkSurfaceBodyRecMatch fuel ctx sd body v1
  | .lift v1 => checkSurfaceBodyRecMatch fuel ctx sd body v1
  | .ann v1 _ => checkSurfaceBodyRecMatch fuel ctx sd body v1
  | .natRec x C' z' k' r s' sc' =>
      match body with
      | .matchExpr (.var scrutName none) m? [(.pZero, z), (.pSucc k, s)] =>
          nameEq k k' && memName scrutName sd.allParams && !nameEq scrutName sd.selfFn &&
          recBindersSafe sd scrutName [k] r &&
          !surfaceVarFree r s && !surfaceMotiveVarFree scrutName m? && scrutBindersOk scrutName [k] s &&
          sd.outerLetRhs.all (fun e => !surfaceVarFree scrutName e) &&
          checkMotive (checkSurfaceMatches fuel) ctx m? x C' &&
          checkSurfaceMatches fuel (ctx.bindScrut scrutName [] (.leaf .zero)) z z' &&
          checkSurfaceMatches fuel ctx (.var scrutName none) sc' &&
          checkSurfaceMatches fuel ((((ctx.bindVar k).bindRecHyp r).bindScrut scrutName [k] (natStepScrut k)).withRec
            (some ⟨sd.selfFn, sd.selfLvlParams, sd.expParams, sd.allParams, scrutName, k, r⟩)) s s'
      | _ => false
  | .listRec x C' z' h' t' r c' sc' =>
      match body with
      | .matchExpr (.var scrutName none) m? [(.pNil, z), (.pCons h t, c)] =>
          nameEq h h' && nameEq t t' && memName scrutName sd.allParams && !nameEq scrutName sd.selfFn &&
          recBindersSafe sd scrutName [h, t] r &&
          !surfaceVarFree r c && !surfaceMotiveVarFree scrutName m? && scrutBindersOk scrutName [h, t] c &&
          sd.outerLetRhs.all (fun e => !surfaceVarFree scrutName e) &&
          checkMotive (checkSurfaceMatches fuel) ctx m? x C' &&
          checkSurfaceMatches fuel (ctx.bindScrut scrutName [] (.leaf .nil)) z z' &&
          checkSurfaceMatches fuel ctx (.var scrutName none) sc' &&
          checkSurfaceMatches fuel (((((ctx.bindVar h).bindVar t).bindRecHyp r).bindScrut scrutName [h, t]
              (listStepScrut h t)).withRec
            (some ⟨sd.selfFn, sd.selfLvlParams, sd.expParams, sd.allParams, scrutName, t, r⟩)) c c'
      | _ => false
  | _ => false


def checkSurfaceBodyRecLetCore (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo)
    (x : Name) (ty? : Option SurfaceExpr) (eVal body : SurfaceExpr)
    (goInner : ValCtx → SelfDeclInfo → CoreExpr → Bool) (v1 : CoreExpr) : Bool :=
  let rhs := letRhsExpr ty? eVal
  let sd' := { sd with outerLetRhs := rhs :: sd.outerLetRhs }
  !nameEq x sd.selfFn && !memName x sd.allParams &&
  ((surfaceVarFree x body && goInner (ctx.bindLet x rhs) sd' v1) ||
   match v1 with
   | .app (.lam x' A' body') eVal' =>
       nameEq x x' && checkOpt (checkSurfaceMatches fuel) ctx ty? A' &&
       checkSurfaceMatches fuel ctx eVal eVal' && goInner (ctx.bindVar x) sd' body'
   | .app (.ann (.lam x' A' body') _) eVal' =>
       nameEq x x' && checkOpt (checkSurfaceMatches fuel) ctx ty? A' &&
       checkSurfaceMatches fuel ctx eVal eVal' && goInner (ctx.bindVar x) sd' body'
   | _ => false)


def checkSurfaceBodyRecLet (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo)
    (x : Name) (ty? : Option SurfaceExpr) (eVal body : SurfaceExpr)
    (goInner : ValCtx → SelfDeclInfo → CoreExpr → Bool) : CoreExpr → Bool
  | .el v1 => checkSurfaceBodyRecLet fuel ctx sd x ty? eVal body goInner v1
  | .lift v1 => checkSurfaceBodyRecLet fuel ctx sd x ty? eVal body goInner v1
  | .ann v1 _ => checkSurfaceBodyRecLet fuel ctx sd x ty? eVal body goInner v1
  | v1 => checkSurfaceBodyRecLetCore fuel ctx sd x ty? eVal body goInner v1


def checkSurfaceBodyRec (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo) : SurfaceExpr → CoreExpr → Bool
  | .letIn x ty? eVal body, coreBody =>
      checkSurfaceBodyRecLet fuel ctx sd x ty? eVal body (fun ctx' sd' v1' => checkSurfaceBodyRec fuel ctx' sd' body v1') coreBody
  | body, coreBody => checkSurfaceBodyRecMatch fuel ctx sd body coreBody


def checkSurfaceSuffixPi (fuel : Nat) (ctx : ValCtx) : List SurfaceParam → SurfaceExpr → CoreExpr → Bool
  | [], body, coreBody => checkSurfaceMatches fuel ctx body coreBody
  | p :: ps, body, .pi x _ body' =>
      nameEq p.name x && checkSurfaceSuffixPi fuel (ctx.bindVar p.name) ps body body'
  | _ :: _, _, _ => false


def checkSurfaceSuffixMotive (fuel : Nat) (ctx : ValCtx) (ps : List SurfaceParam)
    (m? : Option (Name × SurfaceExpr)) (x : Name) (C' : CoreExpr) : Bool :=
  match m? with
  | none => true
  | some (mx, C) =>
      nameEq mx x && !memName mx (ps.map (·.name)) &&
      checkSurfaceSuffixPi fuel (ctx.bindVar mx) ps C C'


def checkSurfaceSuffixLam (fuel : Nat) (ctx : ValCtx) : List SurfaceParam → SurfaceExpr → CoreExpr → Bool
  | [], body, coreBody => checkSurfaceMatches fuel ctx body coreBody
  | p :: ps, body, .lam x _ body' =>
      nameEq p.name x && checkSurfaceSuffixLam fuel (ctx.bindVar p.name) ps body body'
  | _ :: _, _, _ => false


def checkSurfaceBodyRecSuf (fuel : Nat) (ctx : ValCtx) (sd : SelfDeclInfo)
    (q : SurfaceParam) (qs : List SurfaceParam) (body : SurfaceExpr) : CoreExpr → Bool
  | .el v1 => checkSurfaceBodyRecSuf fuel ctx sd q qs body v1
  | .lift v1 => checkSurfaceBodyRecSuf fuel ctx sd q qs body v1
  | .ann v1 _ => checkSurfaceBodyRecSuf fuel ctx sd q qs body v1
  | .natRec x C' z' k' r s' sc' =>
      match body with
      | .matchExpr (.var scrutName none) m? [(.pZero, z), (.pSucc k, s)] =>
          let suf := q :: qs
          let preAll := sufPreNames sd.allParams suf
          let preExp := sufPreNames sd.expParams suf
          nameEq k k' && suf.all (fun p => p.mode == .explicit) &&
          memName scrutName preAll && !nameEq scrutName sd.selfFn &&
          recBindersSafe sd scrutName [k] r &&
          !surfaceVarFree r s && !surfaceMotiveVarFree scrutName m? && scrutBindersOk scrutName [k] s &&
          sd.outerLetRhs.all (fun e => !surfaceVarFree scrutName e) &&
          checkSurfaceSuffixMotive fuel ctx suf m? x C' &&
          checkSurfaceSuffixLam fuel (ctx.bindScrut scrutName [] (.leaf .zero)) suf z z' &&
          checkSurfaceMatches fuel ctx (.var scrutName none) sc' &&
          checkSurfaceSuffixLam fuel ((((ctx.bindVar k).bindRecHyp r).bindScrut scrutName [k] (natStepScrut k)).withRec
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
          !surfaceVarFree r c && !surfaceMotiveVarFree scrutName m? && scrutBindersOk scrutName [h, t] c &&
          sd.outerLetRhs.all (fun e => !surfaceVarFree scrutName e) &&
          checkSurfaceSuffixMotive fuel ctx suf m? x C' &&
          checkSurfaceSuffixLam fuel (ctx.bindScrut scrutName [] (.leaf .nil)) suf z z' &&
          checkSurfaceMatches fuel ctx (.var scrutName none) sc' &&
          checkSurfaceSuffixLam fuel (((((ctx.bindVar h).bindVar t).bindRecHyp r).bindScrut scrutName [h, t]
              (listStepScrut h t)).withRec
            (some ⟨sd.selfFn, sd.selfLvlParams, preExp, preAll, scrutName, t, r⟩)) suf c c'
      | _ => false
  | _ => false


def checkSurfaceParamsBody (fuel : Nat) (ctx : ValCtx) (sd? : Option SelfDeclInfo) :
    List SurfaceParam → SurfaceExpr → CoreExpr → Bool
  | [], body, coreBody =>
      checkSurfaceMatches fuel ctx body coreBody ||
      match sd? with
      | some sd => checkSurfaceBodyRec fuel ctx sd body coreBody
      | none => false
  | p :: ps, body, .lam x A' body' =>
      nameEq p.name x && checkSurfaceMatches fuel ctx p.ty A' &&
      checkSurfaceParamsBody fuel (ctx.bindParam p.name) sd? ps body body'
  | p :: ps, body, coreBody =>
      match sd? with
      | some sd => checkSurfaceBodyRecSuf fuel ctx sd p ps body coreBody
      | none => false


def checkSurfaceDeclMatches (fuel : Nat) (env : SurfaceMetaEnv) (curMod : ModName) (impSpecs : List SurfaceImportSpec)
    (d2 : SurfaceDecl) (d1 : CoreDecl) : Except SurfaceValErr Unit :=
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
    if !checkSurfaceParamsTy fuel tyCtx d2.params d2.retTy d1.ty then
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
              else if checkSurfaceParamsBody fuel tyCtx selfDecl? d2.params b2 b1 then .ok ()
              else .error (.bodyMismatch curMod d2.name d2.span)
          | _, _ => .error (.bodyMismatch curMod d2.name d2.span)
      | .opaqueDecl | .theoremDecl =>
          match d2.body, d1.body with
          | some _, some _ => .ok ()
          | _, _ => .error (.bodyMismatch curMod d2.name d2.span)


def checkSurfaceDeclsMatches (fuel : Nat) (curMod : ModName) (impSpecs : List SurfaceImportSpec) :
    SurfaceMetaEnv → List SurfaceDecl → List CoreDecl → Except SurfaceValErr SurfaceMetaEnv
  | env, [], [] => .ok env
  | env, d2 :: ds2, d1 :: ds1 => do
      checkSurfaceDeclMatches fuel env curMod impSpecs d2 d1
      checkSurfaceDeclsMatches fuel curMod impSpecs
        ({ mod := curMod, name := d2.name, modes := declModes d2,
           levelArity := d2.levelParams.length,
           structMeta? := d2.structMeta?.map (resolveStructMetaParentsSpecs env curMod impSpecs), isInstance := d2.isInstance } :: env) ds2 ds1
  | _, _, _ => .error (.declCountMismatch curMod)


def checkSurfaceModMatches (fuel : Nat) (env : SurfaceMetaEnv) (m2 : SurfaceModule) (m1 : CoreModule) :
    Except SurfaceValErr SurfaceMetaEnv :=
  if !(modNameEq m2.name m1.name && decide (m2.imports = m1.imports)) then
    .error (.moduleHeaderMismatch m2.name)
  else
    checkSurfaceDeclsMatches fuel m2.name m2.effectiveImportSpecs env m2.decls m1.decls


def checkSurfaceModsMatches (fuel : Nat) :
    SurfaceMetaEnv → List SurfaceModule → List CoreModule → Except SurfaceValErr SurfaceMetaEnv
  | env, [], [] => .ok env
  | env, m2 :: ms2, m1 :: ms1 => do
      let env1 ← checkSurfaceModMatches fuel env m2 m1
      checkSurfaceModsMatches fuel env1 ms2 ms1
  | _, _, _ => .error .moduleCountMismatch


end Feijoa.Frontend.Surface
