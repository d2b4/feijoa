import Feijoa.Frontend.Surface.Tactic

/-!
# Surface Bidirectional Type-Directed Elaborator (`Feijoa.Frontend.Surface.Elab`)

Untrusted total surface-to-core elaborator (`M5.2`, ADR-15):
- Multi-module `GlobalInfo` table obeying exact core module visibility (current module
  first, then unambiguous imported modules).
- Implicit argument insertion for `{x : A}` binders and `@f` suppression override.
- Bidirectional Tarski universe ergonomics: automatic `El` insertion for `U l` codes in
  type position, general recursive `reifyCode` for type formers under `U l`, and
  multi-step `lift^k` for `U j` under `U l` (`j < l`).
- Dual `let` lowering: annotated sharing beta-redex when non-dependent and used `≥ 2`
  times, definitional zeta-expansion otherwise (validated via `letBetaAnn`/`letZeta`).
- Optional eliminator motives (`emptyRec _`, `boolRec _`, `natRec _`, `sumRec _`,
  `listRec _`, `s1Rec _`) with depth-indexed `_m<depth>` motive inference.
- 100% coverage of all `F1`–`F4` core constructs (`abort`, `split`, `coe`, `hcom`, `com`,
  `fhcom`, `glue`, `cGlue`, `glueTm`, `unglue`, `lift`, universe codes) so all existing
  `examples/*.fj` elaborate cleanly through the same pipeline.
- Strictly total (`fuel : Nat`), zero `partial`, zero `String` (ADR-05).
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Frontend

/-! ## 1. Context & Dimension Helpers -/

def lookupLocalIdx (x : Name) : List LocalEntry → Option (Nat × LocalEntry)
  | [] => none
  | e :: rest =>
      if nameEq e.name x then some (0, e)
      else (lookupLocalIdx x rest).map fun (i, le) => (i + 1, le)

def lookupDimIdx (i : Name) : List Name → Option Nat
  | [] => none
  | j :: rest => if nameEq j i then some 0 else (lookupDimIdx i rest).map (· + 1)

def elabSDim (mod : ModName) (decl : Name) (sp : Span) (dctx : List Name) :
    SDim → Except SurfaceElabErr EDim
  | .zero => .ok .zero
  | .one => .ok .one
  | .var i =>
      match lookupDimIdx i dctx with
      | some idx => .ok (.var idx)
      | none => .error (.unknownDim mod decl sp i)

def elabSCof (mod : ModName) (decl : Name) (sp : Span) (dctx : List Name) :
    SCof → Except SurfaceElabErr ECof
  | .eq r s => do return .eq (← elabSDim mod decl sp dctx r) (← elabSDim mod decl sp dctx s)
  | .or a b => do return .or (← elabSCof mod decl sp dctx a) (← elabSCof mod decl sp dctx b)
  | .and a b => do return .and (← elabSCof mod decl sp dctx a) (← elabSCof mod decl sp dctx b)
  | .all i a => do return .all (← elabSCof mod decl sp (i :: dctx) a)

def dshiftLctx (lctx : List LocalEntry) : List LocalEntry :=
  lctx.map fun le => { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }

/-- True iff `e`'s application head is an explicit `@f` override suppressing implicit insertion. -/
def isNoImpHead : SurfaceExpr → Bool
  | .noImpVar _ _ | .noImpQVar _ _ _ => true
  | .app f _ => isNoImpHead f
  | _ => false

/-- Lookup a global declaration's `GlobalInfo` from `ETm`'s `.gvar m? nm ls` during `.letIn`
    dependency analysis: exact module match when `m? = some m`, or unique match across `globals`
    when `m? = none` (falling back conservatively to `none` on any ambiguity). -/
private def lookupGlobalForLet (globals : List GlobalInfo) (m? : Option ModName) (nm : Name) :
    Option GlobalInfo :=
  match m? with
  | some m => lookupGlobalLoaded globals m nm
  | none =>
      match globals.filter (fun g => nameEq g.name nm) with
      | [g] => some g
      | _ => none

/-- Weak-head reduce a type expression (only when needed) with `let` variable `x` already marked
    opaque (`val? = none`) in `lctx`. -/
private def peelWhnfType? (whnfFuel : Nat) (globals : List GlobalInfo) (st : ElabState)
    (lctx : List LocalEntry) (ty : ETm) : Option ETm :=
  let curMod := match globals.head? with | some g => g.mod | none => []
  let impMods := globals.map (·.mod)
  match eWhnf whnfFuel globals curMod impMods st lctx ty with
  | .ok w => some w
  | .outOfFuel => none

private def peelPiType? (whnfFuel : Nat) (globals : List GlobalInfo) (st : ElabState)
    (lctx : List LocalEntry) (ty : ETm) : Option (ETm × ETm) :=
  match ty with
  | .pi _ _ dom cod => some (dom, cod)
  | _ =>
      match peelWhnfType? whnfFuel globals st lctx ty with
      | some (.pi _ _ dom cod) => some (dom, cod)
      | _ => none

/-- Bottom-up single-pass variable-occurrence summary for `.letIn` β-sharing (`Issue #98`):
    - `count`: occurrences of `.lvar target` (exact whenever `depUse = false`).
    - `depUse`: `true` whenever `.lvar target` may enter a type, motive, cofibration, universe code,
      dependent `Pi` argument (`cod.countVar 0 > 0` or `dom.countVar target > 0`), dependent `Sigma`
      component/projection, `convTm` cell boundary (`plam`, `split`, `com`/`hcom`/`fhcom`, `glueTm`,
      `idIn`, `s1Rec`, `suspRec`, `quotRec`, `pushoutRec`), or unsolved metavariable spine.
    - `ty?`: lightweight synthesized type of the subterm (threading `.pi` types across curried
      `.app` spines in `O(1)` per application without re-walking the head). -/
structure VarUsage where
  count : Nat
  depUse : Bool
  ty? : Option ETm := none

def scanVarUsage (whnfFuel : Nat) (globals : List GlobalInfo) (st : ElabState)
    (lctx : List LocalEntry) (target : Nat) : ETm → VarUsage
  | .lvar idx =>
      { count := if idx == target then 1 else 0,
        depUse := false,
        ty? := (lctx[idx]?).map (fun le => le.ty.tshift 0 (idx + 1)) }
  | .leaf lf =>
      let lfTy? :=
        match lf with
        | .gvar m? nm ls =>
            (lookupGlobalForLet globals m? nm).map (fun g =>
              if ls.length == g.levelParams.length then g.ty.lsubst (g.levelParams.zip ls) else g.ty)
        | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l | .cU l _ => some (.leaf (.u l))
        | .tt => some (.leaf .unit)
        | .true | .false => some (.leaf .bool)
        | .zero | .natLit _ => some (.leaf .nat)
        | .base => some (.leaf .s1)
        | _ => none
      { count := 0, depUse := false, ty? := lfTy? }
  | .loop _ => { count := 0, depUse := false, ty? := some (.leaf .s1) }
  | .unOp op a =>
      match op with
      | .el | .lift | .list | .cList | .susp | .cSusp | .trunc | .cTrunc | .snd =>
          let c := a.countVar target
          { count := c, depUse := c > 0, ty? := none }
      | .succ =>
          let ua := scanVarUsage whnfFuel globals st lctx target a
          { count := ua.count, depUse := ua.depUse, ty? := some (.leaf .nat) }
      | .fst =>
          let ua := scanVarUsage whnfFuel globals st lctx target a
          let fstTy? :=
            match ua.ty? with
            | some (.sigma _ dom _) => some dom
            | some ty =>
                match peelWhnfType? whnfFuel globals st lctx ty with
                | some (.sigma _ dom _) => some dom
                | _ => none
            | none => none
          { count := ua.count, depUse := ua.depUse, ty? := fstTy? }
      | .inl | .inr | .inTrunc | .quotIn | .inlP | .inrP =>
          let ua := scanVarUsage whnfFuel globals st lctx target a
          { count := ua.count, depUse := ua.depUse, ty? := none }
  | .binOp op f u =>
      match op with
      | .app =>
          let uf := scanVarUsage whnfFuel globals st lctx target f
          let uu := scanVarUsage whnfFuel globals st lctx target u
          match uf.ty?.bind (peelPiType? whnfFuel globals st lctx) with
          | some (dom, cod) =>
              let nonDepSlot :=
                !dom.hasAnyMeta && !cod.hasAnyMeta &&
                dom.countVar target == 0 && cod.countVar 0 == 0
              let argDep := if nonDepSlot then uu.depUse else uu.count > 0
              let nextTy := if cod.countVar 0 == 0 then cod.tsubst1 0 (.leaf .tt) else cod.tsubst1 0 u
              { count := uf.count + uu.count,
                depUse := uf.depUse || argDep,
                ty? := some nextTy }
          | none =>
              { count := uf.count + uu.count,
                depUse := uf.depUse || uu.count > 0,
                ty? := none }
      | .ann =>
          let uf := scanVarUsage whnfFuel globals st lctx target f
          let cu := u.countVar target
          let annDep := if !u.hasAnyMeta && cu == 0 then uf.depUse else (uf.count > 0 || cu > 0)
          { count := uf.count + cu, depUse := annDep, ty? := some u }
      | .sum | .cSum =>
          let c := f.countVar target + u.countVar target
          { count := c, depUse := c > 0, ty? := none }
      | .pair =>
          let cf := f.countVar target
          let uu := scanVarUsage whnfFuel globals st lctx target u
          { count := cf + uu.count, depUse := cf > 0 || uu.depUse, ty? := none }
      | .cons =>
          let uf := scanVarUsage whnfFuel globals st lctx target f
          let uu := scanVarUsage whnfFuel globals st lctx target u
          { count := uf.count + uu.count, depUse := uf.depUse || uu.depUse, ty? := none }
  | .pi _ _ A B | .sigma _ A B | .cPi _ A B | .cSigma _ A B =>
      let c := A.countVar target + B.countVar (target + 1)
      { count := c, depUse := c > 0, ty? := none }
  | .lam y A b =>
      let cA := A.countVar target
      let ub := scanVarUsage whnfFuel globals st ({ name := y, ty := A, val? := none } :: lctx)
        (target + 1) b
      { count := cA + ub.count,
        depUse := cA > 0 || (A.hasAnyMeta && ub.count > 0) || ub.depUse,
        ty? := ub.ty?.map (.pi .explicit y A) }
  | .pathP _ A a b | .cPathP _ A a b | .id A a b | .cId A a b =>
      let c := A.countVar target + a.countVar target + b.countVar target
      { count := c, depUse := c > 0, ty? := none }
  | .plam _ b | .papp b _ | .merid b _ | .idIn _ b =>
      let c := b.countVar target
      { count := c, depUse := c > 0, ty? := none }
  | .split _ a _ b | .coe _ a _ _ b | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b
  | .squash a b _ =>
      let c := a.countVar target + b.countVar target
      { count := c, depUse := c > 0, ty? := none }
  | .coeId _ a b c _ _ d =>
      let cnt := a.countVar target + b.countVar target + c.countVar target + d.countVar target
      { count := cnt, depUse := cnt > 0, ty? := none }
  | .quot A _ _ R | .cQuot A _ _ R =>
      let c := A.countVar target + R.countVar (target + 2)
      { count := c, depUse := c > 0, ty? := none }
  | .quotEq a0 a1 rel _ =>
      let c := a0.countVar target + a1.countVar target + rel.countVar target
      { count := c, depUse := c > 0, ty? := none }
  | .quotTrunc x y p q _ _ =>
      let c := x.countVar target + y.countVar target + p.countVar target + q.countVar target
      { count := c, depUse := c > 0, ty? := none }
  | .coeQuot _ A _ _ R _ _ b =>
      let c := A.countVar target + R.countVar (target + 2) + b.countVar target
      { count := c, depUse := c > 0, ty? := none }
  | .coePushout _ A B C f g _ _ b =>
      let c := A.countVar target + B.countVar target + C.countVar target +
        f.countVar target + g.countVar target + b.countVar target
      { count := c, depUse := c > 0, ty? := none }
  | .glue _ a b c | .cGlue _ a b c | .unglue _ a b c | .glueP a b c _
  | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c =>
      let cnt := a.countVar target + b.countVar target + c.countVar target
      { count := cnt, depUse := cnt > 0, ty? := none }
  | .glueTm _ a b c d e | .pushout a b c d e | .cPushout a b c d e =>
      let cnt := a.countVar target + b.countVar target + c.countVar target +
        d.countVar target + e.countVar target
      { count := cnt, depUse := cnt > 0, ty? := none }
  | .emptyRec _ C u =>
      let cC := C.countVar (target + 1)
      let uu := scanVarUsage whnfFuel globals st lctx target u
      let scrutDep := C.countVar 0 > 0 && uu.count > 0
      { count := cC + uu.count,
        depUse := cC > 0 || scrutDep || uu.depUse,
        ty? := some (C.tsubst1 0 u) }
  | .boolRec _ C u u0 u1 =>
      let cC := C.countVar (target + 1)
      let uu := scanVarUsage whnfFuel globals st lctx target u
      let u0' := scanVarUsage whnfFuel globals st lctx target u0
      let u1' := scanVarUsage whnfFuel globals st lctx target u1
      let scrutDep := C.countVar 0 > 0 && uu.count > 0
      { count := cC + uu.count + u0'.count + u1'.count,
        depUse := cC > 0 || scrutDep || uu.depUse || u0'.depUse || u1'.depUse,
        ty? := some (C.tsubst1 0 u) }
  | .natRec _ C z k ih s u =>
      let cC := C.countVar (target + 1)
      let uz := scanVarUsage whnfFuel globals st lctx target z
      let lctxS := { name := ih, ty := C.tsubst1 0 (.lvar 0), val? := none } ::
        { name := k, ty := .leaf .nat, val? := none } :: lctx
      let us := scanVarUsage whnfFuel globals st lctxS (target + 2) s
      let uu := scanVarUsage whnfFuel globals st lctx target u
      let scrutDep := C.countVar 0 > 0 && uu.count > 0
      { count := cC + uz.count + us.count + uu.count,
        depUse := cC > 0 || scrutDep || uz.depUse || us.depUse || uu.depUse,
        ty? := some (C.tsubst1 0 u) }
  | .sumRec _ C a u0 b v u =>
      let cC := C.countVar (target + 1)
      let uu := scanVarUsage whnfFuel globals st lctx target u
      let (domA, domB) :=
        match uu.ty?.bind (peelWhnfType? whnfFuel globals st lctx) with
        | some (.binOp .sum A B) => (A, B)
        | _ => (.leaf .empty, .leaf .empty)
      let uu0 := scanVarUsage whnfFuel globals st ({ name := a, ty := domA, val? := none } :: lctx)
        (target + 1) u0
      let uv := scanVarUsage whnfFuel globals st ({ name := b, ty := domB, val? := none } :: lctx)
        (target + 1) v
      let scrutDep := C.countVar 0 > 0 && uu.count > 0
      { count := cC + uu0.count + uv.count + uu.count,
        depUse := cC > 0 || scrutDep || uu0.depUse || uv.depUse || uu.depUse,
        ty? := some (C.tsubst1 0 u) }
  | .listRec _ C z h tl ih c xs =>
      let cC := C.countVar (target + 1)
      let uz := scanVarUsage whnfFuel globals st lctx target z
      let uxs := scanVarUsage whnfFuel globals st lctx target xs
      let elemTy :=
        match uxs.ty?.bind (peelWhnfType? whnfFuel globals st lctx) with
        | some (.unOp .list A) => A
        | _ => .leaf .empty
      let lctxC := { name := ih, ty := C.tsubst1 0 (.lvar 0), val? := none } ::
        { name := tl, ty := .unOp .list (elemTy.tshift 0 1), val? := none } ::
        { name := h, ty := elemTy, val? := none } :: lctx
      let uc := scanVarUsage whnfFuel globals st lctxC (target + 3) c
      let scrutDep := C.countVar 0 > 0 && uxs.count > 0
      { count := cC + uz.count + uc.count + uxs.count,
        depUse := cC > 0 || scrutDep || uz.depUse || uc.depUse || uxs.depUse,
        ty? := some (C.tsubst1 0 xs) }
  | .s1Rec _ C b _ l sc =>
      let cC := C.countVar (target + 1)
      let cb := b.countVar target
      let cl := l.countVar target
      let usc := scanVarUsage whnfFuel globals st lctx target sc
      let scrutDep := C.countVar 0 > 0 && usc.count > 0
      { count := cC + cb + cl + usc.count,
        depUse := cC > 0 || cb > 0 || cl > 0 || scrutDep || usc.depUse,
        ty? := some (C.tsubst1 0 sc) }
  | .suspRec _ C nT sT _ _ m sc =>
      let cC := C.countVar (target + 1)
      let cn := nT.countVar target
      let cs := sT.countVar target
      let cm := m.countVar (target + 1)
      let usc := scanVarUsage whnfFuel globals st lctx target sc
      let scrutDep := C.countVar 0 > 0 && usc.count > 0
      { count := cC + cn + cs + cm + usc.count,
        depUse := cC > 0 || cn > 0 || cs > 0 || cm > 0 || scrutDep || usc.depUse,
        ty? := some (C.tsubst1 0 sc) }
  | .truncRec _ C a f sq sc =>
      let cC := C.countVar (target + 1)
      let usc := scanVarUsage whnfFuel globals st lctx target sc
      let elemTy :=
        match usc.ty?.bind (peelWhnfType? whnfFuel globals st lctx) with
        | some (.unOp .trunc A) => A
        | _ => .leaf .empty
      let uf := scanVarUsage whnfFuel globals st ({ name := a, ty := elemTy, val? := none } :: lctx)
        (target + 1) f
      let usq := scanVarUsage whnfFuel globals st lctx target sq
      let scrutDep := C.countVar 0 > 0 && usc.count > 0
      { count := cC + uf.count + usq.count + usc.count,
        depUse := cC > 0 || scrutDep || uf.depUse || usq.depUse || usc.depUse,
        ty? := some (C.tsubst1 0 sc) }
  | .idRec _ _ C A a0 d e =>
      let cC := C.countVar (target + 2)
      let cA := A.countVar target
      let ca0 := a0.countVar target
      let ud := scanVarUsage whnfFuel globals st lctx target d
      let ce := e.countVar target
      { count := cC + cA + ca0 + ud.count + ce,
        depUse := cC > 0 || cA > 0 || ca0 > 0 || ud.depUse || ce > 0,
        ty? := none }
  | .quotRec _ C _ f eq tr sc =>
      let cC := C.countVar (target + 1)
      let cf := f.countVar (target + 1)
      let ueq := scanVarUsage whnfFuel globals st lctx target eq
      let utr := scanVarUsage whnfFuel globals st lctx target tr
      let usc := scanVarUsage whnfFuel globals st lctx target sc
      let scrutDep := C.countVar 0 > 0 && usc.count > 0
      { count := cC + cf + ueq.count + utr.count + usc.count,
        depUse := cC > 0 || cf > 0 || scrutDep || ueq.depUse || utr.depUse || usc.depUse,
        ty? := some (C.tsubst1 0 sc) }
  | .pushoutRec _ M _ fl _ fr _ _ fg sc =>
      let cM := M.countVar (target + 1)
      let cfl := fl.countVar (target + 1)
      let cfr := fr.countVar (target + 1)
      let cfg := fg.countVar (target + 1)
      let usc := scanVarUsage whnfFuel globals st lctx target sc
      let scrutDep := M.countVar 0 > 0 && usc.count > 0
      { count := cM + cfl + cfr + cfg + usc.count,
        depUse := cM > 0 || cfl > 0 || cfr > 0 || cfg > 0 || scrutDep || usc.depUse,
        ty? := some (M.tsubst1 0 sc) }
  | .emeta _ _ ts =>
      let c := ETm.countVarList ts target
      { count := c, depUse := c > 0, ty? := none }

/-- Collect free dimension names (relative to `dctx` at binder depth `dDepth`) from an `EDim`. -/
private def collectFreeDimNames (dctx : List Name) (dDepth : Nat) : EDim → List Name
  | .var i =>
      if i >= dDepth then
        match dctx[i - dDepth]? with
        | some nm => [nm]
        | none => []
      else []
  | _ => []

/-- Collect free dimension names from an `ECof`. -/
private def collectFreeCofDimNames (dctx : List Name) (dDepth : Nat) : ECof → List Name
  | .eq r s => collectFreeDimNames dctx dDepth r ++ collectFreeDimNames dctx dDepth s
  | .or a b | .and a b =>
      collectFreeCofDimNames dctx dDepth a ++ collectFreeCofDimNames dctx dDepth b
  | .all a => collectFreeCofDimNames dctx (dDepth + 1) a

/-- Collect `(freeTermNames, freeDimNames)` of an `ETm` relative to `(dctx, lctx)` at
    binder depths `(dDepth, tDepth)`, including globals (both unqualified and those
    auto-qualified from unqualified surface `.var` by surface import controls, where `Validate.lean`
    still sees the unqualified surface name and blocks zeta-expansion under a shadowing binder). -/
private def collectFreeNamesAux (dctx : List Name) (lctx : List LocalEntry)
    (dDepth tDepth : Nat) : ETm → List Name × List Name :=
  let merge (p q : List Name × List Name) : List Name × List Name := (p.1 ++ q.1, p.2 ++ q.2)
  let rec go (dd td : Nat) : ETm → List Name × List Name
    | .leaf (.gvar _ nm _) => ([nm], [])
    | .leaf _ => ([], [])
    | .unOp _ a => go dd td a
    | .binOp _ a b => merge (go dd td a) (go dd td b)
    | .lvar idx =>
        if idx >= td then
          match lctx[idx - td]? with
          | some e => ([e.name], [])
          | none => ([], [])
        else ([], [])
    | .loop r => ([], collectFreeDimNames dctx dd r)
    | .merid a r => merge (go dd td a) ([], collectFreeDimNames dctx dd r)
    | .squash x y r => merge (merge (go dd td x) (go dd td y)) ([], collectFreeDimNames dctx dd r)
    | .pi _ _ A B | .sigma _ A B | .cPi _ A B | .cSigma _ A B | .lam _ A B =>
        merge (go dd td A) (go dd (td + 1) B)
    | .pathP _ A a0 a1 | .cPathP _ A a0 a1 =>
        merge (go (dd + 1) td A) (merge (go dd td a0) (go dd td a1))
    | .id A a0 a1 | .cId A a0 a1 =>
        merge (go dd td A) (merge (go dd td a0) (go dd td a1))
    | .idIn φ p => merge ([], collectFreeCofDimNames dctx dd φ) (go dd td p)
    | .quot A _ _ R | .cQuot A _ _ R => merge (go dd td A) (go dd (td + 2) R)
    | .quotEq a0 a1 rel r =>
        merge (merge (go dd td a0) (go dd td a1))
          (merge (go dd td rel) ([], collectFreeDimNames dctx dd r))
    | .quotTrunc x y p q r s =>
        merge (merge (go dd td x) (go dd td y))
          (merge (merge (go dd td p) (go dd td q))
            ([], collectFreeDimNames dctx dd r ++ collectFreeDimNames dctx dd s))
    | .pushout A B C f g | .cPushout A B C f g =>
        merge (merge (go dd td A) (go dd td B))
          (merge (go dd td C) (merge (go dd td f) (go dd td g)))
    | .glueP f g c r =>
        merge (merge (go dd td f) (go dd td g))
          (merge (go dd td c) ([], collectFreeDimNames dctx dd r))
    | .plam _ body => go (dd + 1) td body
    | .papp p r => merge (go dd td p) ([], collectFreeDimNames dctx dd r)
    | .split φ t ψ u =>
        merge (merge ([], collectFreeCofDimNames dctx dd φ) (go dd td t))
          (merge ([], collectFreeCofDimNames dctx dd ψ) (go dd td u))
    | .glue φ T e B | .cGlue φ T e B | .unglue φ T e B =>
        merge ([], collectFreeCofDimNames dctx dd φ)
          (merge (go dd td T) (merge (go dd td e) (go dd td B)))
    | .glueTm φ T e t B a =>
        merge ([], collectFreeCofDimNames dctx dd φ)
          (merge (merge (go dd td T) (go dd td e))
            (merge (go dd td t) (merge (go dd td B) (go dd td a))))
    | .com _ A r r' φ _ t b =>
        merge (go (dd + 1) td A)
          (merge ([], collectFreeDimNames dctx dd r ++ collectFreeDimNames dctx dd r' ++
                      collectFreeCofDimNames dctx dd φ)
            (merge (go (dd + 1) td t) (go dd td b)))
    | .fhcom A r r' φ _ t b | .hcom A r r' φ _ t b =>
        merge (go dd td A)
          (merge ([], collectFreeDimNames dctx dd r ++ collectFreeDimNames dctx dd r' ++
                      collectFreeCofDimNames dctx dd φ)
            (merge (go (dd + 1) td t) (go dd td b)))
    | .coe _ A r r' b | .coeSusp _ A r r' b | .coeTrunc _ A r r' b =>
        merge (go (dd + 1) td A)
          (merge ([], collectFreeDimNames dctx dd r ++ collectFreeDimNames dctx dd r') (go dd td b))
    | .coeId _ A a0 a1 r r' b =>
        merge (merge (go (dd + 1) td A) (merge (go (dd + 1) td a0) (go (dd + 1) td a1)))
          (merge ([], collectFreeDimNames dctx dd r ++ collectFreeDimNames dctx dd r') (go dd td b))
    | .coeQuot _ A _ _ R r r' b =>
        merge (merge (go (dd + 1) td A) (go (dd + 1) (td + 2) R))
          (merge ([], collectFreeDimNames dctx dd r ++ collectFreeDimNames dctx dd r') (go dd td b))
    | .coePushout _ A B C f g r r' b =>
        merge (merge (merge (go (dd + 1) td A) (go (dd + 1) td B))
          (merge (go (dd + 1) td C) (merge (go (dd + 1) td f) (go (dd + 1) td g))))
          (merge ([], collectFreeDimNames dctx dd r ++ collectFreeDimNames dctx dd r') (go dd td b))
    | .emptyRec _ C u => merge (go dd (td + 1) C) (go dd td u)
    | .boolRec _ C u u0 u1 =>
        merge (merge (go dd (td + 1) C) (go dd td u)) (merge (go dd td u0) (go dd td u1))
    | .natRec _ C z _ _ s u =>
        merge (merge (go dd (td + 1) C) (go dd td z)) (merge (go dd (td + 2) s) (go dd td u))
    | .sumRec _ C _ u0 _ v u =>
        merge (merge (go dd (td + 1) C) (go dd (td + 1) u0)) (merge (go dd (td + 1) v) (go dd td u))
    | .listRec _ C z _ _ _ c xs =>
        merge (merge (go dd (td + 1) C) (go dd td z)) (merge (go dd (td + 3) c) (go dd td xs))
    | .s1Rec _ C b _ l sc =>
        merge (merge (go dd (td + 1) C) (go dd td b)) (merge (go (dd + 1) td l) (go dd td sc))
    | .suspRec _ C nT sT _ _ m sc =>
        merge (merge (go dd (td + 1) C) (merge (go dd td nT) (go dd td sT)))
          (merge (go (dd + 1) (td + 1) m) (go dd td sc))
    | .truncRec _ C _ f sq sc =>
        merge (merge (go dd (td + 1) C) (go dd (td + 1) f)) (merge (go dd td sq) (go dd td sc))
    | .idRec _ _ C A a0 d e =>
        merge (merge (go dd (td + 2) C) (merge (go dd td A) (go dd td a0)))
          (merge (go dd td d) (go dd td e))
    | .quotRec _ C _ f eq tr sc =>
        merge (merge (go dd (td + 1) C) (go dd (td + 1) f))
          (merge (go dd td eq) (merge (go dd td tr) (go dd td sc)))
    | .pushoutRec _ M _ fl _ fr _ _ fg sc =>
        merge (merge (go dd (td + 1) M) (merge (go dd (td + 1) fl) (go dd (td + 1) fr)))
          (merge (go (dd + 1) (td + 1) fg) (go dd td sc))
    | .emeta _ ds ts =>
        let dNms := ds.foldl (fun acc r => acc ++ collectFreeDimNames dctx dd r) []
        ts.foldl (fun acc x => merge acc (go dd td x)) ([], dNms)
  go dDepth tDepth

/-- True iff `.lvar target` occurs inside `t` under a term binder in `shadowT` or a
    dimension binder in `shadowD`. While core had names, substituting a right-hand side with
    those free names there was refused as a capture. Core has numbers now, so this only decides
    whether such a `let` stays a redex (ADR-31, step 3). -/
private def usesVarUnderShadow (target : Nat) (shadowT shadowD : List Name)
    (inShadow : Bool) : ETm → Bool :=
  let hasT (n : Name) : Bool := shadowT.any (fun s => nameEq s n)
  let hasD (n : Name) : Bool := shadowD.any (fun s => nameEq s n)
  let rec go (tgt : Nat) (sh : Bool) : ETm → Bool
    | .leaf _ | .loop _ => false
    | .lvar idx => sh && idx == tgt
    | .unOp _ a | .merid a _ | .idIn _ a | .papp a _ => go tgt sh a
    | .binOp _ a b | .squash a b _ | .split _ a _ b => go tgt sh a || go tgt sh b
    | .pi _ x A B | .sigma x A B | .cPi x A B | .cSigma x A B | .lam x A B =>
        go tgt sh A || go (tgt + 1) (sh || hasT x) B
    | .pathP i A a0 a1 | .cPathP i A a0 a1 =>
        go tgt (sh || hasD i) A || go tgt sh a0 || go tgt sh a1
    | .id A a0 a1 | .cId A a0 a1 | .quotEq A a0 a1 _ | .glueP A a0 a1 _
    | .glue _ A a0 a1 | .cGlue _ A a0 a1 | .unglue _ A a0 a1 =>
        go tgt sh A || go tgt sh a0 || go tgt sh a1
    | .quot A x y R | .cQuot A x y R =>
        go tgt sh A || go (tgt + 2) (sh || hasT x || hasT y) R
    | .quotTrunc x y p q _ _ =>
        go tgt sh x || go tgt sh y || go tgt sh p || go tgt sh q
    | .pushout A B C f g | .cPushout A B C f g | .glueTm _ A B C f g =>
        go tgt sh A || go tgt sh B || go tgt sh C || go tgt sh f || go tgt sh g
    | .plam i body => go tgt (sh || hasD i) body
    | .com i A _ _ _ j t b =>
        go tgt (sh || hasD i) A || go tgt (sh || hasD j) t || go tgt sh b
    | .fhcom A _ _ _ j t b | .hcom A _ _ _ j t b =>
        go tgt sh A || go tgt (sh || hasD j) t || go tgt sh b
    | .coe i A _ _ b | .coeSusp i A _ _ b | .coeTrunc i A _ _ b =>
        go tgt (sh || hasD i) A || go tgt sh b
    | .coeId i A a0 a1 _ _ b =>
        let shI := sh || hasD i
        go tgt shI A || go tgt shI a0 || go tgt shI a1 || go tgt sh b
    | .coeQuot i A x y R _ _ b =>
        let shI := sh || hasD i
        go tgt shI A || go (tgt + 2) (shI || hasT x || hasT y) R || go tgt sh b
    | .coePushout i A B C f g _ _ b =>
        let shI := sh || hasD i
        go tgt shI A || go tgt shI B || go tgt shI C || go tgt shI f || go tgt shI g || go tgt sh b
    | .emptyRec x C u => go (tgt + 1) (sh || hasT x) C || go tgt sh u
    | .boolRec x C u u0 u1 =>
        go (tgt + 1) (sh || hasT x) C || go tgt sh u || go tgt sh u0 || go tgt sh u1
    | .natRec x C z k r s u =>
        go (tgt + 1) (sh || hasT x) C || go tgt sh z ||
        go (tgt + 2) (sh || hasT k || hasT r) s || go tgt sh u
    | .sumRec x C a u0 b v u =>
        go (tgt + 1) (sh || hasT x) C || go (tgt + 1) (sh || hasT a) u0 ||
        go (tgt + 1) (sh || hasT b) v || go tgt sh u
    | .listRec x C z h t r c xs =>
        go (tgt + 1) (sh || hasT x) C || go tgt sh z ||
        go (tgt + 3) (sh || hasT h || hasT t || hasT r) c || go tgt sh xs
    | .s1Rec x C b i l sc =>
        go (tgt + 1) (sh || hasT x) C || go tgt sh b || go tgt (sh || hasD i) l || go tgt sh sc
    | .suspRec x C nT sT a i m sc =>
        go (tgt + 1) (sh || hasT x) C || go tgt sh nT || go tgt sh sT ||
        go (tgt + 1) (sh || hasT a || hasD i) m || go tgt sh sc
    | .truncRec x C a f sq sc =>
        go (tgt + 1) (sh || hasT x) C || go (tgt + 1) (sh || hasT a) f ||
        go tgt sh sq || go tgt sh sc
    | .idRec y p C A a0 d e =>
        go (tgt + 2) (sh || hasT y || hasT p) C || go tgt sh A || go tgt sh a0 ||
        go tgt sh d || go tgt sh e
    | .quotRec x C a f eq tr sc =>
        go (tgt + 1) (sh || hasT x) C || go (tgt + 1) (sh || hasT a) f ||
        go tgt sh eq || go tgt sh tr || go tgt sh sc
    | .pushoutRec x M a fl b fr c i fg sc =>
        go (tgt + 1) (sh || hasT x) M || go (tgt + 1) (sh || hasT a) fl ||
        go (tgt + 1) (sh || hasT b) fr || go (tgt + 1) (sh || hasT c || hasD i) fg || go tgt sh sc
    | .emeta _ _ ts => ts.any (go tgt sh)
  go target inShadow

/-- True iff `t` is an unsolved type metavariable (`?m` or `El ?m`) waiting to be refined by a constructor. -/
def isUnsolvedTypeMeta : ETm → Bool
  | .emeta _ _ _ => true
  | .unOp .el (.emeta _ _ _) => true
  | _ => false

/-- Active structural self-recursion context inside a `match` on `Nat` or `List`. -/
structure ActiveRec where
  scrutName : Name
  recVar : Name
  ihName : Name
  deriving Repr

/-- Static elaboration context shared across recursive calls within one declaration. -/
structure ElabEnv where
  fuel : Nat := 1024
  mod : ModName
  impMods : List ModName
  impSpecs : List SurfaceImportSpec := []
  decl : Name
  span : Span
  levelParams : List Name := []
  globals : List GlobalInfo
  explicitParams : List Name := []
  allParams : List Name := []
  atBodyRoot : Bool := false
  /-- Set only on the head of an application whose argument is `{{e}}` (issue #408): when that
      head is itself an application, its trailing insertion stops at the instance binder `e`
      fills. Like `atBodyRoot`, `elabSurfaceTerm` clears it before elaborating any subterm. -/
  instArgHead : Bool := false
  /-- Set only on the head of an application (issue #432): `some (k, T)` says that the head is
      applied to `k` more explicit arguments and the whole application is checked against `T`.
      Like `atBodyRoot`, `elabSurfaceTerm` clears it before elaborating any subterm. -/
  appExpected? : Option (Nat × ETm) := none
  outerLetRhs : List SurfaceExpr := []
  recDisabledReason? : Option (Option (Name × Name) × NonStructuralReason) := none
  activeRec? : Option ActiveRec := none
  /-- Set in the body of a transparent `def`, where no tactic block is allowed: the validator reads
      the body against the source and has no rule for one. -/
  transparentBody : Bool := false

def ElabEnv.effectiveImpSpecs (env : ElabEnv) : List SurfaceImportSpec :=
  if env.impSpecs.isEmpty then
    env.impMods.map fun m => { span := env.span, mod := m, alias? := none, filter := .all }
  else env.impSpecs

/-- Choose whether an unqualified surface reference to resolved global `g` should be emitted as
    unqualified `.gvar none x` (when core raw imports are already unambiguous) or qualified
    `.gvar (some g.mod) x` (when surface selective/hiding/qualified import controls disambiguated it). -/
def ElabEnv.gvarModForUnqual (env : ElabEnv) (g : GlobalInfo) (x : Name) : Option ModName :=
  if modNameEq g.mod env.mod then none
  else
    match (lookupGlobalUnqual env.globals env.mod env.impMods x).hit? with
    | some gRaw => if modNameEq gRaw.mod g.mod then none else some g.mod
    | none => some g.mod

/-- Verify that every name explicitly listed in `import M (a, b)` or `import M hiding (a, b)`
    actually exists in module `M` (`Phase 11.4`), catching misspelled import lists statically. -/
def checkImportSpecNames (curMod : ModName) (globals : List GlobalInfo) :
    List SurfaceImportSpec → Except SurfaceElabErr Unit
  | [] => .ok ()
  | s :: rest => do
      let names :=
        match s.filter with
        | .only ns | .hiding ns => ns
        | .all | .qualified => []
      let rec goNames : List Name → Except SurfaceElabErr Unit
        | [] => .ok ()
        | nm :: nms =>
            if globals.any (fun g => nameEq g.name nm && modNameEq g.mod s.mod) then
              goNames nms
            else
              .error (.unknownImportName curMod s.span s.mod nm)
      goNames names
      checkImportSpecNames curMod globals rest

def ElabEnv.whnf (env : ElabEnv) (st : ElabState) (lctx : List LocalEntry) (t : ETm) :
    Except SurfaceElabErr ETm :=
  (eWhnf env.fuel env.globals env.mod env.impMods st lctx t).toExcept env.mod env.decl env.span

def ElabEnv.unify (env : ElabEnv) (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (a b : ETm) : Except SurfaceElabErr ElabState :=
  describeMetaIn st false <|
    Feijoa.Frontend.Surface.unify env.fuel env.mod env.decl env.span env.levelParams
      env.globals env.mod env.impMods d Φ lctx st a b

def ElabEnv.zonk (env : ElabEnv) (st : ElabState) (t : ETm) : Except SurfaceElabErr ETm :=
  (Feijoa.Frontend.Surface.zonk env.fuel st t).toExcept env.mod env.decl env.span

/-- Whether `a` and `b` are one type without evaluating either: they are equal, or apply the same
    transparent global and agree once solved metavariables are filled in and names qualified
    (stored statements are qualified, a type in the source need not be). Evaluating such a type can
    take a step for each unit of a number, as for `leq 5000 6000` (#595). -/
def ElabEnv.sameAsWritten (env : ElabEnv) (st : ElabState) (a b : ETm) : Bool :=
  a == b ||
    (sameHeadSpines? env.globals env.mod env.impMods a b).isSome &&
      match env.zonk st a, env.zonk st b with
      | .ok a', .ok b' =>
          a' == b' || qualifyGlobalRefs env.globals env.mod env.impMods a' ==
            qualifyGlobalRefs env.globals env.mod env.impMods b'
      | _, _ => false

/-- The name that the application spine `t` applies, for error messages. -/
def headName? (lctx : List LocalEntry) (t : ETm) : Option Name :=
  match (eAppSpine t []).1 with
  | .leaf (.gvar _ nm _) => some nm
  | .lvar i => (lctx[i]?).map (·.name)
  | _ => none

/-- Insert fresh scoped metavariables for leading `.implicit` and `.inst` `Pi` parameters of
    `f : ty`, unless `expected?` itself expects such a `Pi`. The metavariable of an `.inst`
    parameter is recorded as an instance slot (`ElabState.instSlots`), which `resolveInstSlots`
    fills once the declaration is elaborated (ADR-19). With `stopAtInst` the insertion stops before
    the first `.inst` parameter, for `f {{e}}`. Fails with `.outOfFuel` if the budget exhausts
    while leading implicit parameters remain. -/
def insertImplicits (fuel : Nat) (env : ElabEnv)
    (d : Nat) (Φ : List ECof) (lctx : List LocalEntry) (st : ElabState)
    (f ty : ETm) (expected? : Option ETm := none) (stopAtInst : Bool := false) :
    Except SurfaceElabErr (ElabState × ETm × ETm) := do
  -- The type is the expected one as written, so nothing is missing. Evaluating it can take a step
  -- for each unit of a number, as for `leq 5000 6000` (#595).
  if expected?.any (env.sameAsWritten st ty) then return (st, f, ty)
  let expIsImp ←
    match expected? with
    | some exp => do
        match ← env.whnf st lctx exp with
        | .pi .implicit _ _ _ | .pi .inst _ _ _ => .ok true
        | _ => .ok false
    | none => .ok false
  if expIsImp then .ok (st, f, ty)
  else
    match ← env.whnf st lctx ty with
    | .pi .implicit x A B =>
        match fuel with
        | 0 => .error (.outOfFuel env.mod env.decl env.span)
        | fuel + 1 =>
            let (st1, m) := freshMeta st d Φ lctx.length (some A)
            let st1 := if st1.places?.isSome then
              st1.nameMeta st.nextId x (headName? lctx f) (lctx.map (·.name)) else st1
            insertImplicits fuel env d Φ lctx st1 (.binOp .app f m) (B.tsubst1 0 m) none stopAtInst
    | .pi .inst x A B =>
        if stopAtInst then .ok (st, f, ty)
        else
          match fuel with
          | 0 => .error (.outOfFuel env.mod env.decl env.span)
          | fuel + 1 =>
              let (st1, m) := freshMeta st d Φ lctx.length (some A)
              let st1 := if st1.places?.isSome then
                st1.nameMeta st.nextId x (headName? lctx f) (lctx.map (·.name)) else st1
              let slot : InstSlot := { metaId := st.nextId, d := d, Φ := Φ, lctx := lctx }
              let st2 := { st1 with instSlots := slot :: st1.instSlots }
              insertImplicits fuel env d Φ lctx st2 (.binOp .app f m) (B.tsubst1 0 m) none
    | _ => .ok (st, f, ty)

/-- Issue #432: the result type of a function of type `ty` applied to `n` explicit arguments,
    skipping the implicit and instance parameters between them, or `none` if `ty` does not
    syntactically show that many explicit parameters or the result mentions a skipped parameter.
    `skipped` counts the parameters already skipped, whose variables are `0, …, skipped - 1`. -/
def appResultType? (n skipped : Nat) (ty : ETm) : Option ETm :=
  match n, ty with
  | 0, _ =>
      if (List.range skipped).all (fun i => ty.countVar i == 0) then
        some ((List.range skipped).foldl (fun t _ => t.tsubst1 0 (.leaf .tt)) ty)
      else none
  | n + 1, .pi m _ _ B => appResultType? (if m == .explicit then n else n + 1) (skipped + 1) B
  | _ + 1, _ => none

/-- Issue #432: first-order matches between a result type `res` and an expected type `exp`, both
    zonked, under the same `Pi` binders and `El`. Where `res` is `?m a₁ … aₙ` and `exp` is `h b₁ … bₖ`
    whose last `n` arguments are `a₁ … aₙ` as written, the pair `(?m, h b₁ … bₖ₋ₙ)` is returned
    with the binders' context. Miller unification postpones `?m x x =?= orEq r x x` (a repeated
    variable, under an application spine), so this match is what lets `exp` fix `?m` before
    `?m x x` is needed as a sum. It is a guess among the solutions, used only by
    `propagateAppExpected`, whose result the arguments and the kernel still check. -/
def appFoPairs (lctx : List LocalEntry) (res exp : ETm) : List (List LocalEntry × ETm × ETm) :=
  match res, exp with
  | .pi m x _ B, .pi m' _ A' B' =>
      if m == m' then appFoPairs ({ name := x, ty := A' } :: lctx) B B' else []
  | .unOp .el a, .unOp .el b => appFoPairs lctx a b
  | _, _ =>
      let (hR, argsR) := eAppSpine res []
      let (hE, argsE) := eAppSpine exp []
      match hR with
      | .emeta _ _ _ =>
          let k := argsE.length - argsR.length
          if !argsR.isEmpty && argsR.length ≤ argsE.length && argsE.drop k == argsR then
            [(lctx, hR, (argsE.take k).foldl (fun f a => .binOp .app f a) hE)]
          else []
      | _ => []

/-- Issue #432: before the first explicit argument of an application `f a₁ … aₙ` checked against
    `exp` is elaborated, unify the result type of `f : ty` after its `n` explicit arguments with
    `exp`, so that the implicit arguments only `exp` fixes are known while `a₁ … aₙ` are checked.
    This is a hint: when the result type is not known, mentions a skipped parameter, or does not
    unify, or `exp` is a universe (where `finishElab` may insert a lift instead), or `exp` or the
    unified result has an `ETm.hasCheckRedex` subterm, the state is returned unchanged and the
    application is checked as before. -/
def propagateAppExpected (env : ElabEnv) (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (ty : ETm) (n : Nat) (exp : ETm) : ElabState :=
  match appResultType? n 0 ty with
  | none => st
  | some res =>
      match env.whnf st lctx exp, env.zonk st exp with
      | .ok (.leaf (.u _)), _ | .error _, _ | _, .error _ => st
      | .ok _, .ok expZ =>
          -- A solution copied out of such a redex can reach the kernel where it must be inferred
          -- (`compEquiv` in `lib/Foundations/Equiv.fj`, whose `sym p` would get an endpoint
          -- `(fun (pair : …) => (…, …)) …`), so an expected type with one is not propagated.
          if expZ.hasCheckRedex then st
          else
            let run : Except SurfaceElabErr ElabState := do
              let resZ ← env.zonk st res
              let st1 ← (appFoPairs lctx resZ expZ).foldlM
                (fun st0 (lctx', m, t) => env.unify d Φ lctx' st0 m t) st
              env.unify d Φ lctx st1 resZ expZ
            match run with
            | .error _ => st
            | .ok st1 =>
                -- Unification may unfold `exp` and solve a metavariable with a redex it exposes:
                -- `?x := add (fst (snd p, fst p)) …` from `ZRel (snd p, fst p) …` (`zNeg` in
                -- `examples/surface/Quotient.fj`). Such a propagation is dropped too.
                match env.zonk st1 res, env.zonk st1 expZ with
                | .ok r, .ok e => if r.hasCheckRedex || e.hasCheckRedex then st else st1
                | _, _ => st

def freshIhName (depth : Nat) : Name :=
  '_' :: 'i' :: 'h' :: natToChars depth

/-- Whether a root `match` is recursive: the declaration's own name occurs free in a branch. Only a
    recursive `match` elaborates the scrutinee as the branch's constructor form. A non-recursive
    one keeps reading it as the argument, as before issue #38. It has the same value there, and
    another parameter's type may mention it (PR #40 review). -/
private def matchIsRecursive (env : ElabEnv) (branches : List SurfaceExpr) : Bool :=
  branches.any (surfaceVarFree env.decl)

/-- Check whether structural recursion may be activated for a top-level `match sn` with motive `m?`,
    pattern binders `pats`, and generated IH binder `rName`, returning the specific
    `NonStructuralReason` when activation is blocked (issue #35). -/
private def checkCanActivateRec (env : ElabEnv) (lctx : List LocalEntry) (sn : Name)
    (m? : Option (Name × SurfaceExpr)) (pats : List Name) (rName : Name) :
    Except NonStructuralReason Unit := do
  if !distinctNames env.allParams || env.allParams.any (nameEq · env.decl) then
    throw .invalidParamNames
  if !env.atBodyRoot then
    match env.recDisabledReason? with
    | some (_, r) => throw r
    | none => throw .notAtBodyRoot
  if !env.allParams.any (nameEq · sn) || nameEq sn env.decl then
    throw .notPredecessor
  let extra := lctx.take (lctx.length - env.allParams.length)
  if let some le := extra.find? (fun le => nameEq le.name env.decl || env.allParams.any (nameEq · le.name)) then
    throw (.outerLetShadows le.name)
  if env.outerLetRhs.any (surfaceVarFree sn) then
    throw (.outerLetUsesScrutinee sn)
  if let some p := pats.find? (fun p => nameEq p env.decl || (env.allParams.any (nameEq · p) && !nameEq p sn)) then
    throw (.patternShadowsParam p)
  if surfaceMotiveVarFree sn m? then
    throw (.scrutineeInMotive sn)
  if nameEq rName env.decl || env.allParams.any (nameEq · rName) || pats.any (nameEq · rName) then
    throw .notPredecessor
  .ok ()

/-- Find a binder introduced inside the recursive step branch (above `rc.ihName` at `ihIdx`)
    that shadowed `env.decl`, `rc.recVar`, `rc.ihName`, or any non-scrutinee parameter. -/
private def findShadowedRecBinder (env : ElabEnv) (rc : ActiveRec) (lctx : List LocalEntry) (ihIdx : Nat) :
    Option Name :=
  ((lctx.take ihIdx).find? fun le =>
    nameEq le.name env.decl || nameEq le.name rc.recVar || nameEq le.name rc.ihName ||
    (env.allParams.any (nameEq · le.name) && !nameEq le.name rc.scrutName)).map (·.name)

/-- Pick the `NonStructuralReason` for a self-call when `env.activeRec? = none`: if recursion was
    disabled on the enclosing `match` for a specific reason `r` and this call would otherwise be a
    structural self-call on `(sn, recVar)` (or the block is unconditional, like `invalidParamNames`),
    report `r` instead of the generic `.notPredecessor`. -/
private def disabledRecReasonFor (env : ElabEnv) (params : List Name) (spArgs : List SurfaceExpr) :
    NonStructuralReason :=
  match env.recDisabledReason? with
  | some (none, r) => r
  | some (some (sn, recVar), r) =>
      if matchRecArgs sn recVar params (spArgs.map (·.unmark)) then r else .notPredecessor
  | none => .notPredecessor

def elabSLvl (env : ElabEnv) (sl : SLvl) : Except SurfaceElabErr ELvl :=
  ELvl.ofSLvl env.mod env.decl env.span env.levelParams sl

/-- Instantiate a polymorphic global declaration's level parameters from explicit `.{...}` args
    or fresh level metavariables when omitted (`none`). -/
def instGlobalLvls (env : ElabEnv) (st : ElabState) (g : GlobalInfo) (lvls? : Option (List SLvl)) :
    Except SurfaceElabErr (ElabState × List ELvl × ETm) :=
  match lvls? with
  | some sls =>
      if sls.length != g.levelParams.length then
        .error (.levelArityMismatch env.mod env.decl env.span g.name g.levelParams.length sls.length)
      else do
        let els ← sls.mapM (elabSLvl env)
        .ok (st, els, g.ty.lsubst (g.levelParams.zip els))
  | none =>
      let (st1, els) := freshLvlMetas st g.levelParams.length
      let st1 := st1.nameLvls st.nextLvlId g.name
      .ok (st1, els, g.ty.lsubst (g.levelParams.zip els))

/-- Finish elaboration of a synthesized `(tm, ty)` against `expected?`:
    handles automatic `lift^k` for `U j` under `U l` (`l ≡ succ^k j`), then unifies `ty =?= exp`. -/
def finishElab (env : ElabEnv) (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (tm ty : ETm) (expected? : Option ETm) :
    Except SurfaceElabErr (ElabState × ETm × ETm) :=
  match expected? with
  | none => .ok (st, tm, ty)
  | some exp => do
      -- The same type as written needs no evaluation, as in `insertImplicits` (#595).
      if env.sameAsWritten st ty exp then return (st, tm, exp)
      let expW ← env.whnf st lctx exp
      let tyW ← env.whnf st lctx ty
      match expW, tyW with
      | .leaf (.u l), .leaf (.u j) =>
          match ELvl.strictDiff? j l with
          | some k => .ok (st, applyLifts k tm, exp)
          | none => do
              let st1 ← (unifyLvl env.fuel env.levelParams st j l).toExcept env.mod env.decl env.span
              .ok (st1, tm, exp)
      | _, _ => do
          let st1 ← env.unify d Φ lctx st ty exp
          .ok (st1, tm, exp)

/-- Drain on demand (Issue #12). Elaboration needs `stuck`, a type stuck on metavariables, in a
    particular shape. Drain the postponed constraints and guess only the deferred same-head pairs
    that mention one of `stuck`'s metavariables (`GuessMode.touching`), so a pair that a later
    argument may still decide stays deferred. A drain error other than `.outOfFuel` is left for
    the final drain to report. -/
def onDemandDrain (env : ElabEnv) (st : ElabState) (stuck : ETm) : Except SurfaceElabErr ElabState :=
  if st.sameHeadCands.isEmpty then .ok st
  else
    let ids := unsolvedMetasIn st stuck
    if ids.isEmpty then .ok st
    else match drainPostponed env.fuel env.fuel env.mod env.decl env.span env.levelParams env.globals
        env.mod env.impMods st (.touching ids) with
      | .ok s => .ok s
      | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
      | .error _ => .ok st

/-- `whnf` for a shape check (Issue #12). If the result is stuck on a metavariable while same-head
    pairs are deferred, drain on demand for it and normalize again. An unsolved type metavariable
    is returned as it is: the shape checks handle it by unification. -/
def ElabEnv.whnfNeed (env : ElabEnv) (st : ElabState) (lctx : List LocalEntry) (t : ETm) :
    Except SurfaceElabErr (ElabState × ETm) := do
  let w ← env.whnf st lctx t
  if !needsOnDemand st w then .ok (st, w)
  else
    let st1 ← onDemandDrain env st w
    .ok (st1, ← env.whnf st1 lctx t)

/-- A shape error: the expected type is not the former the term needs. -/
def isShapeErr : SurfaceElabErr → Bool
  | .expectedPi .. | .expectedSigma .. | .expectedPath .. | .expectedSum .. | .expectedList ..
  | .expectedSusp .. | .expectedTrunc .. | .expectedId .. | .expectedQuot .. | .expectedPushout ..
  | .expectedStruct .. => true
  | _ => false

/-- Retry a term whose check failed on shape while its expected type is an unsolved type
    metavariable (Issue #12, PR #277 review). Where elaboration can solve `?A` itself, a bare
    metavariable is left to it (`whnfNeed`); an unannotated `fun x => x` against `El ?A` cannot.
    On such a failure the deferred pairs that mention `?A` are tried, and if they solve it the
    term is elaborated again from the drained state. -/
def ElabEnv.shapeRetry (env : ElabEnv) (lctx : List LocalEntry) (st : ElabState)
    (expected? : Option ETm) (retry : ElabState → Except SurfaceElabErr (ElabState × ETm × ETm))
    (r : Except SurfaceElabErr (ElabState × ETm × ETm)) : Except SurfaceElabErr (ElabState × ETm × ETm) :=
  match r, expected? with
  | .error err, some exp =>
      if !isShapeErr err || st.sameHeadCands.isEmpty then r
      else match env.whnf st lctx exp with
        | .ok w =>
            if !isBareTypeMeta w then r
            else match onDemandDrain env st w with
              | .ok st1 =>
                  match env.whnf st1 lctx exp with
                  | .ok w1 => if isBareTypeMeta w1 then r else retry st1
                  | .error _ => r
              | .error e => .error e
        | .error _ => r
  | _, _ => r

/-! ## 2. Bidirectional Type & Term Elaboration (`elabSurfaceType` / `elabSurfaceTerm`) -/

private def projChainBaseVar? : SurfaceExpr → List Name → Option (Name × List Name)
  | .var base none, acc => some (base, acc)
  | .proj inner f, acc => projChainBaseVar? inner (f :: acc)
  | _, _ => none

private def stripElLift : ETm → ETm
  | .unOp .el t => stripElLift t
  | .unOp .lift t => stripElLift t
  | t => t

private def findFoldedStructHead (env : ElabEnv) (lctx : List LocalEntry) (st : ElabState)
    (ty : ETm) : Except SurfaceElabErr (Option (ModName × Name × ETm)) := do
  -- Keep every declared structure folded while reducing aliases, lets, and redexes.
  let noStructGlobals := env.globals.map fun g =>
    if g.structMeta?.isSome then { g with body? := none } else g
  let tyW ← (eWhnf env.fuel noStructGlobals env.mod env.impMods st lctx ty).toExcept env.mod env.decl env.span
  let (hd, _) := eAppSpine (stripElLift tyW) []
  match hd with
  | .leaf (.gvar m? nm _) =>
      match lookupGlobalInfo env.globals env.mod env.impMods m? nm with
      | some gi =>
          if gi.structMeta?.isSome then .ok (some (gi.mod, gi.name, tyW))
          else .ok none
      | none => .ok none
  | _ => .ok none

private def applyStructProjChain (env : ElabEnv) (d : Nat) (Φ : List ECof)
    (lctx : List LocalEntry) :
    List (ModName × Name) → ElabState → ETm → ETm → Except SurfaceElabErr (ElabState × ETm × ETm)
  | [], st, tm, ty => .ok (st, tm, ty)
  | (pMod, pDecl) :: rest, st, tm, ty => do
      match lookupGlobalQual env.globals env.mod env.impMods pMod pDecl with
      | none => .error (.unknownQualName env.mod env.decl env.span pMod pDecl)
      | some gi => do
          let (st1, ls) := freshLvlMetas st gi.levelParams.length
          let pTy0 := gi.ty.lsubst (gi.levelParams.zip ls)
          let fn0 := ETm.leaf (.gvar (some pMod) pDecl ls)
          let (st2, fn1, pTy1) ← insertImplicits env.fuel env d Φ lctx st1 fn0 pTy0 none
          match ← env.whnf st2 lctx pTy1 with
          | .pi .explicit _ domTy codTy => do
              let tyFolded :=
                match findFoldedStructHead env lctx st2 ty with
                | .ok (some (_, _, tyW)) => tyW
                | _ => ty
              let st3 ← env.unify d Φ lctx st2 tyFolded domTy
              let tmNext := ETm.binOp .app fn1 tm
              let tyNext := codTy.tsubst1 0 tm
              applyStructProjChain env d Φ lctx rest st3 tmNext tyNext
          | _ => .error (.expectedPi env.mod env.decl env.span)

/-- The type `ty` of a projection `S_f` with the binder after its `n` structure parameters, the
    receiver, turned into an instance binder: the type of the method `f` (ADR-19 rule 3). -/
def markInstSelf : Nat → ETm → ETm
  | 0, .pi _ x A B => .pi .inst x A B
  | n + 1, .pi m x A B => .pi m x A (markInstSelf n B)
  | _, t => t

/-- The method `f` (ADR-19 rule 3, `docs/design/instance-args.md`): when no local binder, no
    global and not the declaration itself is named `f`, and exactly one visible structure `S`
    declares the field `f` (`resolveMethod`), the projection `S_f` with its level arguments and a
    type whose receiver binder is an instance binder (`markInstSelf`), so that the slot is
    inserted and filled like any instance argument. `none` when `f` is no field of a visible
    structure; `METHOD_AMBIGUOUS` when several declare it. -/
def elabMethodHead? (env : ElabEnv) (lctx : List LocalEntry) (st : ElabState) (f : Name)
    (lvls? : Option (List SLvl)) : Except SurfaceElabErr (Option (ElabState × ETm × ETm)) :=
  if (lookupLocalIdx f lctx).isSome || nameEq f env.decl then .ok none
  else
    match lookupGlobalUnqualSpecs env.globals env.mod env.effectiveImpSpecs f with
    | .notFound =>
        let metaEnv := globalsToMetaEnv env.globals
        match methodStructs metaEnv env.mod env.impMods f with
        | [] => .ok none
        | [(sMod, sName)] =>
            let pName := structProjName sName f
            match lookupStructMeta metaEnv sMod sName, lookupGlobalQual env.globals env.mod env.impMods sMod pName with
            | some sm, some g => do
                let (st0, els, gTy) ← instGlobalLvls env st g lvls?
                .ok (some (st0, .leaf (.gvar (some sMod) pName els), markInstSelf sm.paramCount gTy))
            | _, _ => .ok none
        | structs => .error (.ambiguousMethod env.mod env.decl env.span f structs)
    | _ => .ok none

/-- The tail of `.letIn` once the value and the body are elaborated (issues #97, #98, #100): zonk,
    then either keep the binding as a β-redex, sharing the value, or substitute the zonked value
    into the zonked body. Returns the term and its type. `st1` is the state before the body was
    elaborated and `st2` the state after; `annotated` is whether the `let` had a type annotation. -/
def finishLetIn (fuel : Nat) (st1 st2 : ElabState) (dctx : List Name) (lctx : List LocalEntry)
    (globals : List GlobalInfo) (decl x : Name) (annotated : Bool)
    (A' eVal' body' bodyTy : ETm) (expected? : Option ETm) : ETm × ETm :=
  -- Zonk before inspecting or substituting, into the body and into its type alike (issues #97, #98).
  -- Every metavariable allocated under this binder has it in its spine; zonking first removes solved
  -- metavariable spines so `scanVarUsage` judges actual uses of `x` in the elaborated term rather
  -- than raw metavariable allocation (`st1` is kept in the signature for pinned #100 compatibility).
  let _ := st1
  let zk (t : ETm) : ETm := match zonk fuel st2 t with | .ok z => z | .outOfFuel => t
  let AZ := zk A'
  let eValZ := zk eVal'
  let bodyZ := zk body'
  let bodyTyZ := zk bodyTy
  let retTy := expected?.getD (bodyTyZ.tsubst1 0 eValZ)
  let uBody := scanVarUsage fuel globals st2 ({ name := x, ty := AZ, val? := none } :: lctx) 0 bodyZ
  let uses := uBody.count
  let usesInTy := bodyTyZ.countVar 0
  let synthTyClean := match uBody.ty? with | some tyS => tyS.countVar 0 == 0 | none => true
  let canBeta :=
    !AZ.hasAnyMeta && !bodyTyZ.hasAnyMeta &&
    usesInTy == 0 && !uBody.depUse && synthTyClean
  let wouldShadow :=
    if uses == 1 && canBeta then
      let (valFreeT, valFreeD) := collectFreeNamesAux dctx lctx 0 0 eValZ
      if valFreeT.isEmpty && valFreeD.isEmpty then false
      else usesVarUnderShadow 0 valFreeT valFreeD false bodyZ
    else false
  if (uses >= 2 || uses == 0 || wouldShadow) && canBeta then
    let piNm := pickFreshGenName freshMotiveName lctx globals [decl]
    (.binOp .app (.binOp .ann (.lam x A' body') (.pi .explicit piNm A' bodyTy)) eVal', retTy)
  else
    let substVal := if annotated then .binOp .ann eValZ AZ else eValZ
    (bodyZ.tsubst1 0 substVal, retTy)

/-- The tail of a `.letIn` whose source body never names `x` (issue #395): the annotated β-redex
    `((fun (x : A') => body') : Pi (piNm : A') -> bodyTy) eVal'` and the type `finishLetIn` would
    return. Substituting instead would drop the value, and the validator would then find no rule
    for the `let`: its zeta rule needs a use of `x`. The kernel still checks the value at `A'`. -/
def unusedLetRedex (lctx : List LocalEntry) (globals : List GlobalInfo) (decl x : Name)
    (A' eVal' body' bodyTy : ETm) (expected? : Option ETm) : ETm × ETm :=
  let piNm := pickFreshGenName freshMotiveName lctx globals [decl]
  (.binOp .app (.binOp .ann (.lam x A' body') (.pi .explicit piNm A' bodyTy)) eVal',
    expected?.getD (bodyTy.tsubst1 0 eVal'))

/-- The state for elaborating an expression marked with the position `sp`. -/
def ElabState.enterMark (st : ElabState) (sp : Span) : ElabState :=
  { st with places? := some { st.places?.getD { cur := sp } with cur := sp } }

/-- The state after a marked expression, back at the position that `before` had. -/
def ElabState.leaveMark (st before : ElabState) : ElabState :=
  match before.places? with
  | none => st
  | some b => { st with places? := st.places?.map fun p => { p with cur := b.cur } }

mutual
  /-- Elaborate a `SurfaceExpr` in type position, automatically inserting `El` whenever a
      `U l` code expression appears where a type is expected. -/
  def elabSurfaceType (fuel : Nat) (env : ElabEnv) (dctx : List Name) (Φ : List ECof)
      (lctx : List LocalEntry) (st : ElabState) (e : SurfaceExpr) :
      Except SurfaceElabErr (ElabState × ETm) :=
    match fuel with
    | 0 => .error (.outOfFuel env.mod env.decl env.span)
    | fuel + 1 =>
        match e with
        -- A position mark, in a located copy only: errors inside `e'` are at `sp`.
        | .unOp (.at sp) e' => do
            let (st1, A) ← elabSurfaceType fuel { env with span := sp } dctx Φ lctx (st.enterMark sp) e'
            .ok (st1.leaveMark st, A)
        | .leaf .empty => .ok (st, .leaf .empty)
        | .leaf .unit => .ok (st, .leaf .unit)
        | .leaf .bool => .ok (st, .leaf .bool)
        | .leaf .nat => .ok (st, .leaf .nat)
        | .leaf .s1 => .ok (st, .leaf .s1)
        | .leaf (.u sl) => do
            let l ← elabSLvl env sl
            .ok (st, .leaf (.u l))
        | .unOp .el a => do
            let (st1, a', _) ← elabSurfaceTerm fuel env dctx Φ lctx st a none
            .ok (st1, .unOp .el a')
        | .unOp .list A => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            .ok (st1, .unOp .list A')
        | .unOp .susp A => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            .ok (st1, .unOp .susp A')
        | .unOp .trunc A => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            .ok (st1, .unOp .trunc A')
        | .binOp .sum A B => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            let (st2, B') ← elabSurfaceType fuel env dctx Φ lctx st1 B
            .ok (st2, .binOp .sum A' B')
        | .pi mode x A B => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            let (st2, B') ← elabSurfaceType fuel env dctx Φ ({ name := x, ty := A' } :: lctx) st1 B
            .ok (st2, .pi mode x A' B')
        | .arrow A B => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            let (st2, B') ← elabSurfaceType fuel env dctx Φ ({ name := ['_'], ty := A' } :: lctx) st1 B
            .ok (st2, .pi .explicit ['_'] A' B')
        | .sigma x A B => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            let (st2, B') ← elabSurfaceType fuel env dctx Φ ({ name := x, ty := A' } :: lctx) st1 B
            .ok (st2, .sigma x A' B')
        | .prod A B => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            let (st2, B') ← elabSurfaceType fuel env dctx Φ ({ name := ['_'], ty := A' } :: lctx) st1 B
            .ok (st2, .sigma ['_'] A' B')
        | .pathP i A a0 a1 => do
            let (st1, A') ← elabSurfaceType fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) (dshiftLctx lctx) st A
            let (st2, a0', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 a0 (some (A'.dsubst1 0 .zero))
            let (st3, a1', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 a1 (some (A'.dsubst1 0 .one))
            .ok (st3, .pathP i A' a0' a1')
        | .id A a0 a1 => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            let (st2, a0', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 a0 (some A')
            let (st3, a1', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 a1 (some A')
            .ok (st3, .id A' a0' a1')
        | .quot A x y R => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            let lctxR := { name := y, ty := A'.tshift 0 1 } :: { name := x, ty := A' } :: lctx
            let (st2, R') ← elabSurfaceType fuel env dctx Φ lctxR st1 R
            .ok (st2, .quot A' x y R')
        | .pushout A B C f g => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            let (st2, B') ← elabSurfaceType fuel env dctx Φ lctx st1 B
            let (st3, C') ← elabSurfaceType fuel env dctx Φ lctx st2 C
            let (st4, f', _) ←
              elabSurfaceTerm fuel env dctx Φ lctx st3 f (some (.pi .explicit ['_'] C' (A'.tshift 0 1)))
            let (st5, g', _) ←
              elabSurfaceTerm fuel env dctx Φ lctx st4 g (some (.pi .explicit ['_'] C' (B'.tshift 0 1)))
            .ok (st5, .pushout A' B' C' f' g')
        | .path A a0 a1 => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            let (st2, a0', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 a0 (some A')
            let (st3, a1', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 a1 (some A')
            .ok (st3, .pathP ['_'] (A'.dshift 0 1) a0' a1')
        | .eqPath a0 a1 => do
            match elabSurfaceTerm fuel env dctx Φ lctx st a0 none with
            | .ok (st1, a0', T) =>
                let (st2, a1', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 a1 (some T)
                .ok (st2, .pathP ['_'] (T.dshift 0 1) a0' a1')
            | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
            | .error _ =>
                let (st1, a1', T) ← elabSurfaceTerm fuel env dctx Φ lctx st a1 none
                let (st2, a0', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 a0 (some T)
                .ok (st2, .pathP ['_'] (T.dshift 0 1) a0' a1')
        | .glue φ T e' B => do
            let φ' ← elabSCof env.mod env.decl env.span dctx φ
            let (st1, B') ← elabSurfaceType fuel env dctx Φ lctx st B
            let (st2, T') ← elabSurfaceType fuel env dctx (φ' :: Φ) lctx st1 T
            let (st3, e'', _) ← elabSurfaceTerm fuel env dctx (φ' :: Φ) lctx st2 e' (some (mkEquivTy T' B'))
            .ok (st3, .glue φ' T' e'' B')
        | .hole none =>
            let (st1, m) := freshMeta st dctx.length Φ lctx.length
            .ok (st1.nameHole st.nextId lctx, m)
        | .hole (some h) =>
            if st.allowHoles then
              let (st1, m) := freshMeta st dctx.length Φ lctx.length none
              let g : OpenGoal :=
                { metaId := st.nextId, mod := env.mod, decl := env.decl, span := env.span,
                  holeName := some h, dctx := dctx, Φ := Φ, lctx := lctx, target := .leaf (.u 0) }
              .ok ({ st1 with recordedGoals := g :: st1.recordedGoals }, m)
            else .error (.unsolvedHole env.mod env.decl env.span h)
        | other => do
            -- Automatic Tarski `El` insertion when a `U l` term appears in type position!
            let (st1, tm, tmTy) ← elabSurfaceTerm fuel env dctx Φ lctx st other none
            match ← env.whnf st1 lctx tmTy with
            | .leaf (.u _) => .ok (st1, .unOp .el tm)
            | .emeta _ _ _ => do
                let (st2, lid, lm) := freshLvlMeta st1
                let st3 ← env.unify dctx.length Φ lctx st2 tmTy (.leaf (.u lm))
                .ok ({ st3 with reifiedBaseLvls := lid :: st3.reifiedBaseLvls }, .unOp .el tm)
            | _ => .error (.expectedType env.mod env.decl env.span)

  /-- Elaborate a `SurfaceExpr` in term position (synthesizing when `expected? = none`,
      checking when `expected? = some exp`). -/
  def elabSurfaceTerm (fuel : Nat) (env0 : ElabEnv) (dctx : List Name) (Φ : List ECof)
      (lctx : List LocalEntry) (st : ElabState) (e : SurfaceExpr) (expected? : Option ETm) :
      Except SurfaceElabErr (ElabState × ETm × ETm) :=
    let env :=
      if env0.atBodyRoot || env0.instArgHead || env0.appExpected?.isSome then
        { env0 with atBodyRoot := false, instArgHead := false, appExpected? := none }
      else env0
    match fuel with
    | 0 => .error (.outOfFuel env.mod env.decl env.span)
    | fuel + 1 =>
        let whnf (st0 : ElabState) (t : ETm) := env.whnf st0 lctx t
        let whnfNeed (st0 : ElabState) (t : ETm) := env.whnfNeed st0 lctx t
        let fin (st0 : ElabState) (tm ty : ETm) := finishElab env dctx.length Φ lctx st0 tm ty expected?
        match e with
        -- A position mark, in a located copy only: errors inside `e'` are at `sp`.
        | .unOp (.at sp) e' => do
            let (st1, tm, ty) ←
              elabSurfaceTerm fuel { env0 with span := sp } dctx Φ lctx (st.enterMark sp) e' expected?
            .ok (st1.leaveMark st, tm, ty)
        | _ =>
        env.shapeRetry lctx st expected? (fun st1 => elabSurfaceTerm fuel env0 dctx Φ lctx st1 e expected?) <|
        match e with
        -- `{{e}}` outside an argument position (ADR-19); the `.app` case reads it as an argument
        | .unOp .instArg _ | .unOp (.at _) _ => .error (.misplacedInstArg env.mod env.decl env.span)
        -- Holes (`?h` rejected strictly in batch mode; recorded in `refine` / `--goals` mode)
        | .hole (some h) =>
            if st.allowHoles then
              let (st1, targetTy) :=
                match expected? with
                | some exp => (st, exp)
                | none => freshMeta st dctx.length Φ lctx.length none
              let id := st1.nextId
              let (st2, m) := freshMeta st1 dctx.length Φ lctx.length (some targetTy)
              let g : OpenGoal :=
                { metaId := id, mod := env.mod, decl := env.decl, span := env.span,
                  holeName := some h, dctx := dctx, Φ := Φ, lctx := lctx, target := targetTy }
              .ok ({ st2 with recordedGoals := g :: st2.recordedGoals }, m, targetTy)
            else .error (.unsolvedHole env.mod env.decl env.span h)
        | .hole none =>
            let (st1, targetTy) :=
              match expected? with
              | some exp => (st, exp)
              | none => freshMeta st dctx.length Φ lctx.length none
            let id := st1.nextId
            let (st2, m) := freshMeta st1 dctx.length Φ lctx.length (some targetTy)
            let st2 := st2.nameHole st.nextId lctx
            if st.allowHoles then
              let g : OpenGoal :=
                { metaId := id, mod := env.mod, decl := env.decl, span := env.span,
                  holeName := none, dctx := dctx, Φ := Φ, lctx := lctx, target := targetTy }
              .ok ({ st2 with recordedGoals := g :: st2.recordedGoals }, m, targetTy)
            else .ok (st2, m, targetTy)
        -- Term leaves & universe code leaves
        | .leaf .tt => fin st (.leaf .tt) (.leaf .unit)
        | .leaf .true => fin st (.leaf .true) (.leaf .bool)
        | .leaf .false => fin st (.leaf .false) (.leaf .bool)
        | .leaf .zero => fin st (.leaf .zero) (.leaf .nat)
        | .leaf (.natLit k) => fin st (.leaf (.natLit k)) (.leaf .nat)
        | .leaf .base => fin st (.leaf .base) (.leaf .s1)
        | .leaf (.loop r) => do
            let r' ← elabSDim env.mod env.decl env.span dctx r
            fin st (.loop r') (.leaf .s1)
        | .leaf .nil =>
            match expected? with
            | some exp => do
                let (st, expW) ← whnfNeed st exp
                match expW with
                | .unOp .list _ => .ok (st, .leaf .nil, exp)
                | _ =>
                    if isUnsolvedTypeMeta expW then do
                      let (st1, elemTy) := freshMeta st dctx.length Φ lctx.length
                      let st2 ← env.unify dctx.length Φ lctx st1 exp (.unOp .list elemTy)
                      .ok (st2, .leaf .nil, .unOp .list elemTy)
                    else .error (.expectedList env.mod env.decl env.span)
            | none => .error (.expectedList env.mod env.decl env.span)
        | .leaf .north =>
            match expected? with
            | some exp => do
                let (st, expW) ← whnfNeed st exp
                match expW with
                | .unOp .susp _ => .ok (st, .leaf .north, exp)
                | _ =>
                    if isUnsolvedTypeMeta expW then do
                      let (st1, elemTy) := freshMeta st dctx.length Φ lctx.length
                      let st2 ← env.unify dctx.length Φ lctx st1 exp (.unOp .susp elemTy)
                      .ok (st2, .leaf .north, .unOp .susp elemTy)
                    else .error (.expectedSusp env.mod env.decl env.span)
            | none => .error (.expectedSusp env.mod env.decl env.span)
        | .leaf .south =>
            match expected? with
            | some exp => do
                let (st, expW) ← whnfNeed st exp
                match expW with
                | .unOp .susp _ => .ok (st, .leaf .south, exp)
                | _ =>
                    if isUnsolvedTypeMeta expW then do
                      let (st1, elemTy) := freshMeta st dctx.length Φ lctx.length
                      let st2 ← env.unify dctx.length Φ lctx st1 exp (.unOp .susp elemTy)
                      .ok (st2, .leaf .south, .unOp .susp elemTy)
                    else .error (.expectedSusp env.mod env.decl env.span)
            | none => .error (.expectedSusp env.mod env.decl env.span)
        | .leaf .abort =>
            match expected? with
            | some exp => .ok (st, .leaf .abort, exp)
            | none => .error (.cannotInfer env.mod env.decl env.span)
        | .leaf (.cEmpty sl) => do let l ← elabSLvl env sl; fin st (.leaf (.cEmpty l)) (.leaf (.u l))
        | .leaf (.cUnit sl) => do let l ← elabSLvl env sl; fin st (.leaf (.cUnit l)) (.leaf (.u l))
        | .leaf (.cBool sl) => do let l ← elabSLvl env sl; fin st (.leaf (.cBool l)) (.leaf (.u l))
        | .leaf (.cNat sl) => do let l ← elabSLvl env sl; fin st (.leaf (.cNat l)) (.leaf (.u l))
        | .leaf (.cS1 sl) => do let l ← elabSLvl env sl; fin st (.leaf (.cS1 l)) (.leaf (.u l))
        | .leaf (.cU sl sj) => do
            let l ← elabSLvl env sl
            let j ← elabSLvl env sj
            fin st (.leaf (.cU l j)) (.leaf (.u l))
        -- Type formers appearing in `U l` term position → automatic Tarski code reification!
        | .leaf .empty | .leaf .unit | .leaf .bool | .leaf .nat | .leaf .s1 | .leaf (.u _)
        | .unOp .el _ | .unOp .list _ | .unOp .susp _ | .unOp .trunc _ | .binOp .sum _ _
        | .pi _ _ _ _ | .arrow _ _ | .sigma _ _ _ | .prod _ _
        | .pathP _ _ _ _ | .id _ _ _ | .quot _ _ _ _ | .pushout _ _ _ _ _
        | .path _ _ _ | .eqPath _ _ | .glue _ _ _ _ =>
            match expected? with
            | some exp => do
                let (st, tyW) ← whnfNeed st exp
                match tyW with
                | .leaf (.u l) => do
                    let (st1, ty') ← elabSurfaceType fuel env dctx Φ lctx st e
                    match ← (reifyCode env.fuel env.levelParams st1 l ty').toExcept env.mod env.decl env.span with
                    | some (st2, code) =>
                        match ← (inferETmType? env.fuel env.globals env.mod env.impMods st2 lctx code).toExcept
                            env.mod env.decl env.span with
                        | some cTy => fin st2 code cTy
                        | none => .ok (st2, code, exp)
                    | none => .error (.expectedUniverse env.mod env.decl env.span)
                | _ => .error (.expectedUniverse env.mod env.decl env.span)
            | none => .error (.expectedUniverse env.mod env.decl env.span)
        -- Unary ops
        | .unOp .succ t => do
            let (st1, t', _) ← elabSurfaceTerm fuel env dctx Φ lctx st t (some (.leaf .nat))
            fin st1 (.unOp .succ t') (.leaf .nat)
        | .unOp .inl t =>
            match expected? with
            | some exp => do
                let (st, tyW) ← whnfNeed st exp
                match tyW with
                | .binOp .sum A _ => do
                    let (st1, t', _) ← elabSurfaceTerm fuel env dctx Φ lctx st t (some A)
                    .ok (st1, .unOp .inl t', exp)
                | _ => .error (.expectedSum env.mod env.decl env.span)
            | none => .error (.expectedSum env.mod env.decl env.span)
        | .unOp .inr u =>
            match expected? with
            | some exp => do
                let (st, tyW) ← whnfNeed st exp
                match tyW with
                | .binOp .sum _ B => do
                    let (st1, u', _) ← elabSurfaceTerm fuel env dctx Φ lctx st u (some B)
                    .ok (st1, .unOp .inr u', exp)
                | _ => .error (.expectedSum env.mod env.decl env.span)
            | none => .error (.expectedSum env.mod env.decl env.span)
        | .unOp .fst p => do
            let (st1, p', pTy) ← elabSurfaceTerm fuel env dctx Φ lctx st p none
            let (st1, tyW) ← whnfNeed st1 pTy
            match tyW with
            | .sigma _ A _ => fin st1 (.unOp .fst p') A
            | _ => .error (.expectedSigma env.mod env.decl env.span)
        | .unOp .snd p => do
            let (st1, p', pTy) ← elabSurfaceTerm fuel env dctx Φ lctx st p none
            let (st1, tyW) ← whnfNeed st1 pTy
            match tyW with
            | .sigma _ _ B => fin st1 (.unOp .snd p') (B.tsubst1 0 (.unOp .fst p'))
            | _ => .error (.expectedSigma env.mod env.decl env.span)
        | .unOp (.papp r) p => do
            let r' ← elabSDim env.mod env.decl env.span dctx r
            let (st1, p', pTy) ← elabSurfaceTerm fuel env dctx Φ lctx st p none
            let (st1, tyW) ← whnfNeed st1 pTy
            match tyW with
            | .pathP _ A _ _ => fin st1 (.papp p' r') (A.dsubst1 0 r')
            | _ => .error (.expectedPath env.mod env.decl env.span)
        | .unOp .lift a =>
            match expected? with
            | some exp => do
                match ← whnf st exp with
                | .leaf (.u (.succ l)) => do
                    let (st1, a', _) ← elabSurfaceTerm fuel env dctx Φ lctx st a (some (.leaf (.u l)))
                    .ok (st1, .unOp .lift a', exp)
                | _ => do
                    let (st1, a', tA) ← elabSurfaceTerm fuel env dctx Φ lctx st a none
                    let (st1, tyW) ← whnfNeed st1 tA
                    match tyW with
                    | .leaf (.u l) => fin st1 (.unOp .lift a') (.leaf (.u (.succ l)))
                    | _ => .error (.expectedUniverse env.mod env.decl env.span)
            | none => do
                let (st1, a', tA) ← elabSurfaceTerm fuel env dctx Φ lctx st a none
                let (st1, tyW) ← whnfNeed st1 tA
                match tyW with
                | .leaf (.u l) => .ok (st1, .unOp .lift a', .leaf (.u (.succ l)))
                | _ => .error (.expectedUniverse env.mod env.decl env.span)
        | .unOp .cList a => do
            let (st1, a', tA) ← elabSurfaceTerm fuel env dctx Φ lctx st a expected?
            fin st1 (.unOp .cList a') tA
        | .unOp .cSusp a => do
            let (st1, a', tA) ← elabSurfaceTerm fuel env dctx Φ lctx st a expected?
            fin st1 (.unOp .cSusp a') tA
        | .unOp .cTrunc a => do
            let (st1, a', tA) ← elabSurfaceTerm fuel env dctx Φ lctx st a expected?
            fin st1 (.unOp .cTrunc a') tA
        | .unOp .inTrunc a =>
            match expected? with
            | some exp => do
                let (st, expW) ← whnfNeed st exp
                match expW with
                | .unOp .trunc A => do
                    let (st1, a', _) ← elabSurfaceTerm fuel env dctx Φ lctx st a (some A)
                    .ok (st1, .unOp .inTrunc a', exp)
                | _ =>
                    if isUnsolvedTypeMeta expW then do
                      let (st1, a', A) ← elabSurfaceTerm fuel env dctx Φ lctx st a none
                      fin st1 (.unOp .inTrunc a') (.unOp .trunc A)
                    else .error (.expectedTrunc env.mod env.decl env.span)
            | none => do
                let (st1, a', A) ← elabSurfaceTerm fuel env dctx Φ lctx st a none
                .ok (st1, .binOp .ann (.unOp .inTrunc a') (.unOp .trunc A), .unOp .trunc A)
        | .unOp .quotIn a =>
            match expected? with
            | some exp => do
                let (st, tyW) ← whnfNeed st exp
                match tyW with
                | .quot A _ _ _ => do
                    let (st1, a', _) ← elabSurfaceTerm fuel env dctx Φ lctx st a (some A)
                    .ok (st1, .unOp .quotIn a', exp)
                | _ => .error (.expectedQuot env.mod env.decl env.span)
            | none => .error (.expectedQuot env.mod env.decl env.span)
        | .unOp .inlP a =>
            match expected? with
            | some exp => do
                let (st, tyW) ← whnfNeed st exp
                match tyW with
                | .pushout A _ _ _ _ => do
                    let (st1, a', _) ← elabSurfaceTerm fuel env dctx Φ lctx st a (some A)
                    .ok (st1, .unOp .inlP a', exp)
                | _ => .error (.expectedPushout env.mod env.decl env.span)
            | none => .error (.expectedPushout env.mod env.decl env.span)
        | .unOp .inrP b =>
            match expected? with
            | some exp => do
                let (st, tyW) ← whnfNeed st exp
                match tyW with
                | .pushout _ B _ _ _ => do
                    let (st1, b', _) ← elabSurfaceTerm fuel env dctx Φ lctx st b (some B)
                    .ok (st1, .unOp .inrP b', exp)
                | _ => .error (.expectedPushout env.mod env.decl env.span)
            | none => .error (.expectedPushout env.mod env.decl env.span)
        | .glueP f? g? c r => do
            let r' ← elabSDim env.mod env.decl env.span dctx r
            match expected? with
            | some exp => do
                let (st, tyW) ← whnfNeed st exp
                match tyW with
                | .pushout A B C f g => do
                    let fTy := ETm.pi .explicit ['_'] C (A.tshift 0 1)
                    let gTy := ETm.pi .explicit ['_'] C (B.tshift 0 1)
                    let (st1, f') ←
                      match f? with
                      | none | some (.hole none) => .ok (st, f)
                      | some sf => do
                          let (s1, sf', _) ← elabSurfaceTerm fuel env dctx Φ lctx st sf (some fTy)
                          let s2 ← env.unify dctx.length Φ lctx s1 sf' f
                          .ok (s2, sf')
                    let (st2, g') ←
                      match g? with
                      | none | some (.hole none) => .ok (st1, g)
                      | some sg => do
                          let (s1, sg', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 sg (some gTy)
                          let s2 ← env.unify dctx.length Φ lctx s1 sg' g
                          .ok (s2, sg')
                    let (st3, c', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 c (some C)
                    .ok (st3, .glueP f' g' c' r', exp)
                | _ => .error (.expectedPushout env.mod env.decl env.span)
            | none => .error (.expectedPushout env.mod env.decl env.span)
        | .quotEq a0 a1 rel r => do
            let r' ← elabSDim env.mod env.decl env.span dctx r
            match expected? with
            | some exp => do
                let (st, tyW) ← whnfNeed st exp
                match tyW with
                | .quot A _ _ R => do
                    let (st1, a0', _) ← elabSurfaceTerm fuel env dctx Φ lctx st a0 (some A)
                    let (st2, a1', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 a1 (some A)
                    let (st3, rel', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 rel (some (R.tsubst2 a0' a1'))
                    .ok (st3, .quotEq a0' a1' rel' r', exp)
                | _ => .error (.expectedQuot env.mod env.decl env.span)
            | none => .error (.expectedQuot env.mod env.decl env.span)
        | .quotTrunc x y p q r s => do
            let r' ← elabSDim env.mod env.decl env.span dctx r
            let s' ← elabSDim env.mod env.decl env.span dctx s
            match expected? with
            | some exp => do
                let (st, expW) ← whnfNeed st exp
                match expW with
                | .quot A bx by' R => do
                    let Q := ETm.quot A bx by' R
                    let (st1, x', _) ← elabSurfaceTerm fuel env dctx Φ lctx st x (some Q)
                    let (st2, y', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 y (some Q)
                    let pTy := ETm.pathP ['_'] (Q.dshift 0 1) x' y'
                    let (st3, p', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 p (some pTy)
                    let (st4, q', _) ← elabSurfaceTerm fuel env dctx Φ lctx st3 q (some pTy)
                    .ok (st4, .quotTrunc x' y' p' q' r' s', exp)
                | _ =>
                    if isUnsolvedTypeMeta expW then do
                      let (st1, x', xTy) ← elabSurfaceTerm fuel env dctx Φ lctx st x none
                      let (st1, tyW) ← whnfNeed st1 xTy
                      match tyW with
                      | .quot A bx by' R => do
                          let Q := ETm.quot A bx by' R
                          let (st2, y', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 y (some Q)
                          let pTy := ETm.pathP ['_'] (Q.dshift 0 1) x' y'
                          let (st3, p', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 p (some pTy)
                          let (st4, q', _) ← elabSurfaceTerm fuel env dctx Φ lctx st3 q (some pTy)
                          fin st4 (.quotTrunc x' y' p' q' r' s') Q
                      | _ => .error (.expectedQuot env.mod env.decl env.span)
                    else .error (.expectedQuot env.mod env.decl env.span)
            | none => do
                let (st1, x', xTy) ← elabSurfaceTerm fuel env dctx Φ lctx st x none
                let (st1, tyW) ← whnfNeed st1 xTy
                match tyW with
                | .quot A bx by' R => do
                    let Q := ETm.quot A bx by' R
                    let (st2, y', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 y (some Q)
                    let pTy := ETm.pathP ['_'] (Q.dshift 0 1) x' y'
                    let (st3, p', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 p (some pTy)
                    let (st4, q', _) ← elabSurfaceTerm fuel env dctx Φ lctx st3 q (some pTy)
                    .ok (st4, .binOp .ann (.quotTrunc x' y' p' q' r' s') Q, Q)
                | _ => .error (.expectedQuot env.mod env.decl env.span)
        | .unOp (.merid r) a => do
            let r' ← elabSDim env.mod env.decl env.span dctx r
            match expected? with
            | some exp => do
                let (st, expW) ← whnfNeed st exp
                match expW with
                | .unOp .susp A => do
                    let (st1, a', _) ← elabSurfaceTerm fuel env dctx Φ lctx st a (some A)
                    .ok (st1, .merid a' r', exp)
                | _ =>
                    if isUnsolvedTypeMeta expW then do
                      let (st1, a', A) ← elabSurfaceTerm fuel env dctx Φ lctx st a none
                      fin st1 (.merid a' r') (.unOp .susp A)
                    else .error (.expectedSusp env.mod env.decl env.span)
            | none => do
                let (st1, a', A) ← elabSurfaceTerm fuel env dctx Φ lctx st a none
                .ok (st1, .binOp .ann (.merid a' r') (.unOp .susp A), .unOp .susp A)
        | .unOp (.idIn φ) p => do
            let φ' ← elabSCof env.mod env.decl env.span dctx φ
            match expected? with
            | some exp => do
                let (st, expW) ← whnfNeed st exp
                match expW with
                | .id A a0 a1 => do
                    let (st1, p', _) ←
                      elabSurfaceTerm fuel env dctx Φ lctx st p (some (.pathP ['_'] (A.dshift 0 1) a0 a1))
                    .ok (st1, .idIn φ' p', exp)
                | _ =>
                    if isUnsolvedTypeMeta expW then do
                      let (st1, p', pTy) ← elabSurfaceTerm fuel env dctx Φ lctx st p none
                      let (st1, tyW) ← whnfNeed st1 pTy
                      match tyW with
                      | .pathP _ A a0 a1 =>
                          let A0 := A.dsubst1 0 .zero
                          fin st1 (.idIn φ' p') (.id A0 a0 a1)
                      | _ => .error (.expectedPath env.mod env.decl env.span)
                    else .error (.expectedId env.mod env.decl env.span)
            | none => do
                let (st1, p', pTy) ← elabSurfaceTerm fuel env dctx Φ lctx st p none
                let (st1, tyW) ← whnfNeed st1 pTy
                match tyW with
                | .pathP _ A a0 a1 =>
                    let A0 := A.dsubst1 0 .zero
                    .ok (st1, .binOp .ann (.idIn φ' p') (.id A0 a0 a1), .id A0 a0 a1)
                | _ => .error (.expectedPath env.mod env.decl env.span)
        -- Binary ops
        | .binOp (.squash r) x y => do
            let r' ← elabSDim env.mod env.decl env.span dctx r
            match expected? with
            | some exp => do
                let (st, expW) ← whnfNeed st exp
                match expW with
                | .unOp .trunc A => do
                    let (st1, x', _) ← elabSurfaceTerm fuel env dctx Φ lctx st x (some (.unOp .trunc A))
                    let (st2, y', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 y (some (.unOp .trunc A))
                    .ok (st2, .squash x' y' r', exp)
                | _ =>
                    if isUnsolvedTypeMeta expW then do
                      let (st1, x', xTy) ← elabSurfaceTerm fuel env dctx Φ lctx st x none
                      let (st1, tyW) ← whnfNeed st1 xTy
                      match tyW with
                      | .unOp .trunc A => do
                          let (st2, y', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 y (some (.unOp .trunc A))
                          fin st2 (.squash x' y' r') (.unOp .trunc A)
                      | _ => .error (.expectedTrunc env.mod env.decl env.span)
                    else .error (.expectedTrunc env.mod env.decl env.span)
            | none => do
                let (st1, x', xTy) ← elabSurfaceTerm fuel env dctx Φ lctx st x none
                let (st1, tyW) ← whnfNeed st1 xTy
                match tyW with
                | .unOp .trunc A => do
                    let (st2, y', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 y (some (.unOp .trunc A))
                    .ok (st2, .binOp .ann (.squash x' y' r') (.unOp .trunc A), .unOp .trunc A)
                | _ => .error (.expectedTrunc env.mod env.decl env.span)
        | .binOp .cSum a b => do
            let (st1, a', tA) ←
              match elabSurfaceTerm fuel env dctx Φ lctx st a none with
              | .ok (s1, x1, ty1) => do
                  match ← whnf s1 ty1 with
                  | .leaf (.u l1) => .ok (s1, x1, .leaf (.u l1))
                  | _ => elabSurfaceTerm fuel env dctx Φ lctx st a expected?
              | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
              | .error _ => elabSurfaceTerm fuel env dctx Φ lctx st a expected?
            let (st2, b', tB) ←
              match elabSurfaceTerm fuel env dctx Φ lctx st1 b none with
              | .ok (s2, x2, ty2) => do
                  match ← whnf s2 ty2 with
                  | .leaf (.u l2) => .ok (s2, x2, .leaf (.u l2))
                  | _ => elabSurfaceTerm fuel env dctx Φ lctx st1 b expected?
              | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
              | .error _ => elabSurfaceTerm fuel env dctx Φ lctx st1 b expected?
            let tAW ← whnf st2 tA
            let tBW ← whnf st2 tB
            let resTy :=
              match tAW, tBW with
              | .leaf (.u la), .leaf (.u lb) => .leaf (.u (ELvl.mkLMax la lb))
              | _, _ => tA
            fin st2 (.binOp .cSum a' b') resTy
        | .binOp .cons h t =>
            match expected? with
            | some exp => do
                let (st, expW) ← whnfNeed st exp
                match expW with
                | .unOp .list A => do
                    let (st1, h', _) ← elabSurfaceTerm fuel env dctx Φ lctx st h (some A)
                    let (st2, t', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 t (some (.unOp .list A))
                    .ok (st2, .binOp .cons h' t', exp)
                | _ =>
                    if isUnsolvedTypeMeta expW then do
                      let (st1, h', A) ← elabSurfaceTerm fuel env dctx Φ lctx st h none
                      let (st2, t', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 t (some (.unOp .list A))
                      fin st2 (.binOp .cons h' t') (.unOp .list A)
                    else .error (.expectedList env.mod env.decl env.span)
            | none => do
                let (st1, h', A) ← elabSurfaceTerm fuel env dctx Φ lctx st h none
                let (st2, t', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 t (some (.unOp .list A))
                .ok (st2, .binOp .ann (.binOp .cons h' t') (.unOp .list A), .unOp .list A)
        | .binOp .pair a b =>
            match expected? with
            | some exp => do
                let (st, expW) ← whnfNeed st exp
                match expW with
                | .sigma _ A B => do
                    let (st1, a', _) ← elabSurfaceTerm fuel env dctx Φ lctx st a (some A)
                    let (st2, b', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 b (some (B.tsubst1 0 a'))
                    .ok (st2, .binOp .pair a' b', exp)
                | _ =>
                    if isUnsolvedTypeMeta expW then do
                      let (st1, a', A) ← elabSurfaceTerm fuel env dctx Φ lctx st a none
                      let (st2, b', B) ← elabSurfaceTerm fuel env dctx Φ lctx st1 b none
                      let sigTy := .sigma ['_'] A (B.tshift 0 1)
                      fin st2 (.binOp .pair a' b') sigTy
                    else .error (.expectedSigma env.mod env.decl env.span)
            | none => do
                let (st1, a', A) ← elabSurfaceTerm fuel env dctx Φ lctx st a none
                let (st2, b', B) ← elabSurfaceTerm fuel env dctx Φ lctx st1 b none
                let sigTy := .sigma ['_'] A (B.tshift 0 1)
                .ok (st2, .binOp .ann (.binOp .pair a' b') sigTy, sigTy)
        | .binOp .ann t A => do
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            let (st2, t', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 t (some A')
            fin st2 (.binOp .ann t' A') A'
        -- Universe code binders (`cPi`, `cSigma`, `cPathP`, `cGlue`)
        | .cPi x a b => do
            let (st1, a', tA) ←
              match elabSurfaceTerm fuel env dctx Φ lctx st a none with
              | .ok (s1, x1, ty1) => do
                  match ← whnf s1 ty1 with
                  | .leaf (.u l1) => .ok (s1, x1, .leaf (.u l1))
                  | _ => elabSurfaceTerm fuel env dctx Φ lctx st a expected?
              | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
              | .error _ => elabSurfaceTerm fuel env dctx Φ lctx st a expected?
            let lctx' := { name := x, ty := .unOp .el a' } :: lctx
            let (st2, b', tB) ←
              match elabSurfaceTerm fuel env dctx Φ lctx' st1 b none with
              | .ok (s2, x2, ty2) => do
                  match ← env.whnf s2 lctx' ty2 with
                  | .leaf (.u l2) => .ok (s2, x2, .leaf (.u l2))
                  | _ => elabSurfaceTerm fuel env dctx Φ lctx' st1 b expected?
              | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
              | .error _ => elabSurfaceTerm fuel env dctx Φ lctx' st1 b expected?
            let tAW ← whnf st2 tA
            let tBW ← env.whnf st2 lctx' tB
            let resTy :=
              match tAW, tBW with
              | .leaf (.u la), .leaf (.u lb) => .leaf (.u (ELvl.mkLMax la lb))
              | _, _ => tA
            fin st2 (.cPi x a' b') resTy
        | .cSigma x a b => do
            let (st1, a', tA) ←
              match elabSurfaceTerm fuel env dctx Φ lctx st a none with
              | .ok (s1, x1, ty1) => do
                  match ← whnf s1 ty1 with
                  | .leaf (.u l1) => .ok (s1, x1, .leaf (.u l1))
                  | _ => elabSurfaceTerm fuel env dctx Φ lctx st a expected?
              | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
              | .error _ => elabSurfaceTerm fuel env dctx Φ lctx st a expected?
            let lctx' := { name := x, ty := .unOp .el a' } :: lctx
            let (st2, b', tB) ←
              match elabSurfaceTerm fuel env dctx Φ lctx' st1 b none with
              | .ok (s2, x2, ty2) => do
                  match ← env.whnf s2 lctx' ty2 with
                  | .leaf (.u l2) => .ok (s2, x2, .leaf (.u l2))
                  | _ => elabSurfaceTerm fuel env dctx Φ lctx' st1 b expected?
              | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
              | .error _ => elabSurfaceTerm fuel env dctx Φ lctx' st1 b expected?
            let tAW ← whnf st2 tA
            let tBW ← env.whnf st2 lctx' tB
            let resTy :=
              match tAW, tBW with
              | .leaf (.u la), .leaf (.u lb) => .leaf (.u (ELvl.mkLMax la lb))
              | _, _ => tA
            fin st2 (.cSigma x a' b') resTy
        | .cPathP i a a0 a1 => do
            let lctxD := dshiftLctx lctx
            let (st1, a', tU) ← elabSurfaceTerm fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) lctxD st a (expected?.map (·.dshift 0 1))
            let (st2, a0', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 a0 (some (.unOp .el (a'.dsubst1 0 .zero)))
            let (st3, a1', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 a1 (some (.unOp .el (a'.dsubst1 0 .one)))
            fin st3 (.cPathP i a' a0' a1') tU
        | .cId a a0 a1 => do
            let (st1, a', tU) ← elabSurfaceTerm fuel env dctx Φ lctx st a expected?
            let (st2, a0', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 a0 (some (.unOp .el a'))
            let (st3, a1', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 a1 (some (.unOp .el a'))
            fin st3 (.cId a' a0' a1') tU
        | .cQuot a x y r => do
            let (st1, a', tA) ←
              match elabSurfaceTerm fuel env dctx Φ lctx st a none with
              | .ok (s1, x1, ty1) => do
                  match ← whnf s1 ty1 with
                  | .leaf (.u l1) => .ok (s1, x1, .leaf (.u l1))
                  | _ => elabSurfaceTerm fuel env dctx Φ lctx st a expected?
              | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
              | .error _ => elabSurfaceTerm fuel env dctx Φ lctx st a expected?
            let elA := ETm.unOp .el a'
            let lctx' := { name := y, ty := elA.tshift 0 1 } :: { name := x, ty := elA } :: lctx
            let (st2, r', tR) ←
              match elabSurfaceTerm fuel env dctx Φ lctx' st1 r none with
              | .ok (s2, x2, ty2) => do
                  match ← env.whnf s2 lctx' ty2 with
                  | .leaf (.u l2) => .ok (s2, x2, .leaf (.u l2))
                  | _ => elabSurfaceTerm fuel env dctx Φ lctx' st1 r expected?
              | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
              | .error _ => elabSurfaceTerm fuel env dctx Φ lctx' st1 r expected?
            let tAW ← whnf st2 tA
            let tRW ← env.whnf st2 lctx' tR
            let resTy :=
              match tAW, tRW with
              | .leaf (.u la), .leaf (.u lr) => .leaf (.u (ELvl.mkLMax la lr))
              | _, _ => tA
            fin st2 (.cQuot a' x y r') resTy
        | .cPushout a b c f g => do
            let (st1, a', tA) ←
              match elabSurfaceTerm fuel env dctx Φ lctx st a none with
              | .ok (s1, x1, ty1) => do
                  match ← whnf s1 ty1 with
                  | .leaf (.u l1) => .ok (s1, x1, .leaf (.u l1))
                  | _ => elabSurfaceTerm fuel env dctx Φ lctx st a expected?
              | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
              | .error _ => elabSurfaceTerm fuel env dctx Φ lctx st a expected?
            let (st2, b', tB) ←
              match elabSurfaceTerm fuel env dctx Φ lctx st1 b none with
              | .ok (s2, x2, ty2) => do
                  match ← whnf s2 ty2 with
                  | .leaf (.u l2) => .ok (s2, x2, .leaf (.u l2))
                  | _ => elabSurfaceTerm fuel env dctx Φ lctx st1 b expected?
              | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
              | .error _ => elabSurfaceTerm fuel env dctx Φ lctx st1 b expected?
            let (st3, c', tC) ←
              match elabSurfaceTerm fuel env dctx Φ lctx st2 c none with
              | .ok (s3, x3, ty3) => do
                  match ← whnf s3 ty3 with
                  | .leaf (.u l3) => .ok (s3, x3, .leaf (.u l3))
                  | _ => elabSurfaceTerm fuel env dctx Φ lctx st2 c expected?
              | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
              | .error _ => elabSurfaceTerm fuel env dctx Φ lctx st2 c expected?
            let elA := ETm.unOp .el a'
            let elB := ETm.unOp .el b'
            let elC := ETm.unOp .el c'
            let (st4, f', _) ←
              elabSurfaceTerm fuel env dctx Φ lctx st3 f (some (.pi .explicit ['_'] elC (elA.tshift 0 1)))
            let (st5, g', _) ←
              elabSurfaceTerm fuel env dctx Φ lctx st4 g (some (.pi .explicit ['_'] elC (elB.tshift 0 1)))
            let tAW ← whnf st5 tA
            let tBW ← whnf st5 tB
            let tCW ← whnf st5 tC
            let resTy :=
              match tAW, tBW, tCW with
              | .leaf (.u la), .leaf (.u lb), .leaf (.u lc) =>
                  .leaf (.u (ELvl.mkLMax la (ELvl.mkLMax lb lc)))
              | _, _, _ => tA
            fin st5 (.cPushout a' b' c' f' g') resTy
        | .cGlue φ t e' b => do
            let φ' ← elabSCof env.mod env.decl env.span dctx φ
            let (st1, b', tU) ← elabSurfaceTerm fuel env dctx Φ lctx st b expected?
            let (st2, t', _) ← elabSurfaceTerm fuel env dctx (φ' :: Φ) lctx st1 t (some tU)
            let (st3, e'', _) ←
              elabSurfaceTerm fuel env dctx (φ' :: Φ) lctx st2 e' (some (mkEquivTy (.unOp .el t') (.unOp .el b')))
            fin st3 (.cGlue φ' t' e'' b') tU
        -- Variables & `@f` explicit override
        | .var x lvls? =>
            match lookupLocalIdx x lctx with
            | some (idx, le) =>
                match lvls? with
                | some sls => .error (.levelArityMismatch env.mod env.decl env.span x 0 sls.length)
                | none => do
                    let ty0 := le.ty.tshift 0 (idx + 1)
                    let (st1, f', ty') ←
                      insertImplicits env.fuel env dctx.length Φ lctx st (.lvar idx) ty0 expected?
                    fin st1 f' ty'
            | none =>
                -- The declaration's own name, not applied as a self-call, is an error even when
                -- an import exports the same name (issue #230).
                if nameEq x env.decl then
                  let reason :=
                    match env.activeRec? with
                    | some rc =>
                        if !env.explicitParams.any (nameEq · rc.scrutName) then .implicitScrutinee rc.scrutName
                        else .notPredecessor
                    | none =>
                        match env.recDisabledReason? with
                        | some (none, r) => r
                        | _ => .notPredecessor
                  .error (.nonStructuralRec env.mod env.decl env.span reason)
                else
                match lookupGlobalUnqualSpecs env.globals env.mod env.effectiveImpSpecs x with
                | .localHit g | .importedHit g => do
                    let (st0, els, gTy) ← instGlobalLvls env st g lvls?
                    let qMod? := env.gvarModForUnqual g x
                    let (st1, f', ty') ←
                      insertImplicits env.fuel env dctx.length Φ lctx st0
                        (.leaf (.gvar qMod? x els)) gTy expected?
                    fin st1 f' ty'
                | .ambiguous => .error (.ambiguousName env.mod env.decl env.span x)
                | .notFound => do
                    -- A method (ADR-19 rule 3): its receiver slot is inserted here.
                    match ← elabMethodHead? env lctx st x lvls? with
                    | some (st0, f0, fTy) =>
                        let (st1, f', ty') ←
                          insertImplicits env.fuel env dctx.length Φ lctx st0 f0 fTy expected?
                        fin st1 f' ty'
                    | none => .error (.unknownName env.mod env.decl env.span x)
        | .qvar m x lvls? =>
            match lookupGlobalQual env.globals env.mod env.impMods m x with
            | some g => do
                let (st0, els, gTy) ← instGlobalLvls env st g lvls?
                let (st1, f', ty') ←
                  insertImplicits env.fuel env dctx.length Φ lctx st0
                    (.leaf (.gvar (some m) x els)) gTy expected?
                fin st1 f' ty'
            | none => .error (.unknownQualName env.mod env.decl env.span m x)
        | .noImpVar x lvls? =>
            match lookupLocalIdx x lctx with
            | some (idx, le) =>
                match lvls? with
                | some sls => .error (.levelArityMismatch env.mod env.decl env.span x 0 sls.length)
                | none => fin st (.lvar idx) (le.ty.tshift 0 (idx + 1))
            | none =>
                if nameEq x env.decl then
                  let reason :=
                    match env.recDisabledReason? with
                    | some (none, r) => r
                    | _ => .notPredecessor
                  .error (.nonStructuralRec env.mod env.decl env.span reason)
                else
                match lookupGlobalUnqualSpecs env.globals env.mod env.effectiveImpSpecs x with
                | .localHit g | .importedHit g => do
                    let (st0, els, gTy) ← instGlobalLvls env st g lvls?
                    let qMod? := env.gvarModForUnqual g x
                    fin st0 (.leaf (.gvar qMod? x els)) gTy
                | .ambiguous => .error (.ambiguousName env.mod env.decl env.span x)
                | .notFound => .error (.unknownName env.mod env.decl env.span x)
        | .noImpQVar m x lvls? =>
            match lookupGlobalQual env.globals env.mod env.impMods m x with
            | some g => do
                let (st0, els, gTy) ← instGlobalLvls env st g lvls?
                fin st0 (.leaf (.gvar (some m) x els)) gTy
            | none => .error (.unknownQualName env.mod env.decl env.span m x)
        -- Lambda & Application
        | .lam x A? body =>
            let x' := if nameEq x ['_'] then
                pickFreshWildName lctx env.globals [env.decl]
              else x
            match expected? with
            | some exp => do
                let (st, expW) ← whnfNeed st exp
                match expW with
                | .pi _ _ expA expB => do
                    let (st1, domA) ←
                      match A? with
                      | some A => do
                          let (stA, A') ← elabSurfaceType fuel env dctx Φ lctx st A
                          let stU ← env.unify dctx.length Φ lctx stA A' expA
                          .ok (stU, A')
                      | none => .ok (st, expA)
                    let (st2, b', _) ←
                      elabSurfaceTerm fuel env dctx Φ ({ name := x', ty := domA } :: lctx) st1 body (some expB)
                    .ok (st2, .lam x' domA b', exp)
                | _ =>
                    if isUnsolvedTypeMeta expW then
                      match A? with
                      | some A => do
                          let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
                          let (st2, b', B') ←
                            elabSurfaceTerm fuel env dctx Φ ({ name := x', ty := A' } :: lctx) st1 body none
                          fin st2 (.lam x' A' b') (.pi .explicit x' A' B')
                      | none => .error (.expectedPi env.mod env.decl env.span)
                    else .error (.expectedPi env.mod env.decl env.span)
            | none =>
                match A? with
                | some A => do
                    let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
                    let (st2, b', B') ←
                      elabSurfaceTerm fuel env dctx Φ ({ name := x', ty := A' } :: lctx) st1 body none
                    let bOut := if isCheckingOnlyETm b' then .binOp .ann b' B' else b'
                    .ok (st2, .lam x' A' bOut, .pi .explicit x' A' B')
                | none => .error (.cannotInfer env.mod env.decl env.span)
        | .app f u =>
            let (hd, spArgs) := collectSurfaceApp (.app f u)
            -- Inside a declaration its own unqualified name means the declaration, even when an
            -- import exports the same name (issue #230): a call is a self-call or an error.
            let isSelfUnqual := match hd with
              | .var g lvls? =>
                  nameEq g env.decl && recLvlsMatch env.levelParams lvls? &&
                  (lookupLocalIdx g lctx).isNone
              | _ => false
            let isSelfNoImp := match hd with
              | .noImpVar g lvls? =>
                  nameEq g env.decl && recLvlsMatch env.levelParams lvls? &&
                  (lookupLocalIdx g lctx).isNone
              | _ => false
            if isSelfUnqual && spArgs.length == env.explicitParams.length then
              match env.activeRec? with
              | some rc =>
                  if !env.explicitParams.any (nameEq · rc.scrutName) then
                    .error (.nonStructuralRec env.mod env.decl env.span (.implicitScrutinee rc.scrutName))
                  else if matchRecArgs rc.scrutName rc.recVar env.explicitParams (spArgs.map (·.unmark)) then
                    match lookupLocalIdx rc.ihName lctx with
                    | some (idx, le) =>
                        match findShadowedRecBinder env rc lctx idx with
                        | none => fin st (.lvar idx) (le.ty.tshift 0 (idx + 1))
                        | some nm => .error (.nonStructuralRec env.mod env.decl env.span (.binderShadowedInCall nm))
                    | none => .error (.nonStructuralRec env.mod env.decl env.span)
                  else .error (.nonStructuralRec env.mod env.decl env.span)
              | none =>
                  .error (.nonStructuralRec env.mod env.decl env.span (disabledRecReasonFor env env.explicitParams spArgs))
            else if isSelfNoImp && spArgs.length == env.allParams.length then
              match env.activeRec? with
              | some rc =>
                  if matchRecArgs rc.scrutName rc.recVar env.allParams (spArgs.map (·.unmark)) then
                    match lookupLocalIdx rc.ihName lctx with
                    | some (idx, le) =>
                        match findShadowedRecBinder env rc lctx idx with
                        | none => fin st (.lvar idx) (le.ty.tshift 0 (idx + 1))
                        | some nm => .error (.nonStructuralRec env.mod env.decl env.span (.binderShadowedInCall nm))
                    | none => .error (.nonStructuralRec env.mod env.decl env.span)
                  else .error (.nonStructuralRec env.mod env.decl env.span)
              | none =>
                  .error (.nonStructuralRec env.mod env.decl env.span (disabledRecReasonFor env env.allParams spArgs))
            else do
              -- `f {{e}}` passes an instance argument explicitly (ADR-19): the slots before it are
              -- inserted, and the insertion stops at the instance binder `e` fills.
              let instArg? := match u with
                | .unOp .instArg e => some e
                | _ => none
              -- `@f` takes every argument plainly, an instance one included.
              if instArg?.isSome && isNoImpHead f then
                throw (.misplacedInstArg env.mod env.decl env.span)
              let fHead := match instArg?, f with
                | some _, .var x lvls? => SurfaceExpr.noImpVar x lvls?
                | some _, .qvar m x lvls? => .noImpQVar m x lvls?
                | _, _ => f
              -- A method head takes `{{e}}` for its receiver: its parameters are inserted below.
              -- Issue #432: the expected type of the whole spine and the number of explicit
              -- arguments after `u`. A spine with `{{e}}` or an `@f` head is left as it was.
              let appHint? : Option (Nat × ETm) :=
                if instArg?.isSome || isNoImpHead f then none
                else match env0.appExpected?, expected? with
                  | some h, _ => some h
                  | none, some T => some (0, T)
                  | none, none => none
              let method? ← match instArg?, f with
                | some _, .var x lvls? => elabMethodHead? env lctx st x lvls?
                | _, _ => .ok none
              let (st1, f', fTy) ← match method? with
                | some r => .ok r
                | none =>
                    let envHead := if instArg?.isSome then { env with instArgHead := true } else env
                    let envHead := match appHint? with
                      | some (k, T) => { envHead with appExpected? := some (k + 1, T) }
                      | none => envHead
                    elabSurfaceTerm fuel envHead dctx Φ lctx st fHead none
              let (st2, f'', fTy') ←
                if isNoImpHead f then .ok (st1, f', fTy)
                else insertImplicits env.fuel env dctx.length Φ lctx st1 f' fTy none instArg?.isSome
              let (st2, tyW) ← whnfNeed st2 fTy'
              -- Issue #432: at the innermost application, the expected type of the whole spine
              -- fixes the head's implicit arguments before its explicit arguments are checked.
              let st2 := match appHint?, f with
                | _, .app _ _ => st2
                | some (k, T), _ => propagateAppExpected env dctx.length Φ lctx st2 tyW (k + 1) T
                | none, _ => st2
              -- The implicit and instance parameters after the last explicit argument are
              -- inserted here (issue #408), as for a head; an enclosing application inserts
              -- those before its own argument the same way. `@f` takes none, and the head of
              -- `g {{e}}` stops at the instance binder `e` fills.
              let finApp (st3 : ElabState) (tm ty : ETm) := do
                let (st4, tm', ty') ←
                  if isNoImpHead f then .ok (st3, tm, ty)
                  else
                    insertImplicits env.fuel env dctx.length Φ lctx st3 tm ty expected? env0.instArgHead
                fin st4 tm' ty'
              match instArg?, tyW with
              | some e, .pi .inst _ A B => do
                  let (st3, e', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 e (some A)
                  finApp st3 (.binOp .app f'' e') (B.tsubst1 0 (st3.annotateArg e' A))
              | some _, .pi _ _ _ _ => .error (.misplacedInstArg env.mod env.decl env.span)
              | none, .pi _ _ A B => do
                  let (st3, u', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 u (some A)
                  finApp st3 (.binOp .app f'' u') (B.tsubst1 0 (st3.annotateArg u' A))
              | _, _ => .error (.expectedPi env.mod env.decl env.span)
        -- Path lambda
        | .plam i body =>
            match expected? with
            | some exp => do
                let (st, expW) ← whnfNeed st exp
                match expW with
                | .pathP _ A _ _ => do
                    let (st1, b', _) ←
                      elabSurfaceTerm fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) (dshiftLctx lctx) st body (some A)
                    .ok (st1, .plam i b', exp)
                | _ =>
                    if isUnsolvedTypeMeta expW then do
                      let (st1, b', A) ←
                        elabSurfaceTerm fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) (dshiftLctx lctx) st body none
                      let pTy := .pathP i A (b'.dsubst1 0 .zero) (b'.dsubst1 0 .one)
                      fin st1 (.plam i b') pTy
                    else .error (.expectedPath env.mod env.decl env.span)
            | none => do
                let (st1, b', A) ←
                  elabSurfaceTerm fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) (dshiftLctx lctx) st body none
                let pTy := .pathP i A (b'.dsubst1 0 .zero) (b'.dsubst1 0 .one)
                .ok (st1, .binOp .ann (.plam i b') pTy, pTy)
        -- Cubical operations & Glue terms
        | .split φ t ψ u =>
            match expected? with
            | some exp => do
                let φ' ← elabSCof env.mod env.decl env.span dctx φ
                let ψ' ← elabSCof env.mod env.decl env.span dctx ψ
                let (st1, t', _) ← elabSurfaceTerm fuel env dctx (φ' :: Φ) lctx st t (some exp)
                let (st2, u', _) ← elabSurfaceTerm fuel env dctx (ψ' :: Φ) lctx st1 u (some exp)
                .ok (st2, .split φ' t' ψ' u', exp)
            | none => .error (.cannotInfer env.mod env.decl env.span)
        | .coe i A r r' b => do
            let r1 ← elabSDim env.mod env.decl env.span dctx r
            let r2 ← elabSDim env.mod env.decl env.span dctx r'
            let (st1, A') ← elabSurfaceType fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) (dshiftLctx lctx) st A
            let (st2, b', _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 b (some (A'.dsubst1 0 r1))
            fin st2 (.coe i A' r1 r2 b') (A'.dsubst1 0 r2)
        | .coeSusp i A r r' b => do
            let r1 ← elabSDim env.mod env.decl env.span dctx r
            let r2 ← elabSDim env.mod env.decl env.span dctx r'
            let (st1, A') ← elabSurfaceType fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) (dshiftLctx lctx) st A
            let (st2, b', _) ←
              elabSurfaceTerm fuel env dctx Φ lctx st1 b (some (.unOp .susp (A'.dsubst1 0 r1)))
            fin st2 (.coeSusp i A' r1 r2 b') (.unOp .susp (A'.dsubst1 0 r2))
        | .coeTrunc i A r r' b => do
            let r1 ← elabSDim env.mod env.decl env.span dctx r
            let r2 ← elabSDim env.mod env.decl env.span dctx r'
            let (st1, A') ← elabSurfaceType fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) (dshiftLctx lctx) st A
            let (st2, b', _) ←
              elabSurfaceTerm fuel env dctx Φ lctx st1 b (some (.unOp .trunc (A'.dsubst1 0 r1)))
            fin st2 (.coeTrunc i A' r1 r2 b') (.unOp .trunc (A'.dsubst1 0 r2))
        | .coeId i A a0 a1 r r' b => do
            let r1 ← elabSDim env.mod env.decl env.span dctx r
            let r2 ← elabSDim env.mod env.decl env.span dctx r'
            let dctx1 := i :: dctx
            let Φ1 := Φ.map (·.dshift 0 1)
            let lctx1 := dshiftLctx lctx
            let (st1, A') ← elabSurfaceType fuel env dctx1 Φ1 lctx1 st A
            let (st2, a0', _) ← elabSurfaceTerm fuel env dctx1 Φ1 lctx1 st1 a0 (some A')
            let (st3, a1', _) ← elabSurfaceTerm fuel env dctx1 Φ1 lctx1 st2 a1 (some A')
            let (st4, b', _) ←
              elabSurfaceTerm fuel env dctx Φ lctx st3 b
                (some (.id (A'.dsubst1 0 r1) (a0'.dsubst1 0 r1) (a1'.dsubst1 0 r1)))
            fin st4 (.coeId i A' a0' a1' r1 r2 b')
              (.id (A'.dsubst1 0 r2) (a0'.dsubst1 0 r2) (a1'.dsubst1 0 r2))
        | .coeQuot i A x y R r r' b => do
            let r1 ← elabSDim env.mod env.decl env.span dctx r
            let r2 ← elabSDim env.mod env.decl env.span dctx r'
            let dctx1 := i :: dctx
            let Φ1 := Φ.map (·.dshift 0 1)
            let lctx1 := dshiftLctx lctx
            let (st1, A') ← elabSurfaceType fuel env dctx1 Φ1 lctx1 st A
            let lctxR := { name := y, ty := A'.tshift 0 1 } :: { name := x, ty := A' } :: lctx1
            let (st2, R') ← elabSurfaceType fuel env dctx1 Φ1 lctxR st1 R
            let (st3, b', _) ←
              elabSurfaceTerm fuel env dctx Φ lctx st2 b
                (some (.quot (A'.dsubst1 0 r1) x y (R'.dsubst1 0 r1)))
            fin st3 (.coeQuot i A' x y R' r1 r2 b')
              (.quot (A'.dsubst1 0 r2) x y (R'.dsubst1 0 r2))
        | .coePushout i A B C f g r r' b => do
            let r1 ← elabSDim env.mod env.decl env.span dctx r
            let r2 ← elabSDim env.mod env.decl env.span dctx r'
            let dctx1 := i :: dctx
            let Φ1 := Φ.map (·.dshift 0 1)
            let lctx1 := dshiftLctx lctx
            let (st1, A') ← elabSurfaceType fuel env dctx1 Φ1 lctx1 st A
            let (st2, B') ← elabSurfaceType fuel env dctx1 Φ1 lctx1 st1 B
            let (st3, C') ← elabSurfaceType fuel env dctx1 Φ1 lctx1 st2 C
            let (st4, f', _) ←
              elabSurfaceTerm fuel env dctx1 Φ1 lctx1 st3 f (some (.pi .explicit ['_'] C' (A'.tshift 0 1)))
            let (st5, g', _) ←
              elabSurfaceTerm fuel env dctx1 Φ1 lctx1 st4 g (some (.pi .explicit ['_'] C' (B'.tshift 0 1)))
            let (st6, b', _) ←
              elabSurfaceTerm fuel env dctx Φ lctx st5 b
                (some (.pushout (A'.dsubst1 0 r1) (B'.dsubst1 0 r1) (C'.dsubst1 0 r1)
                  (f'.dsubst1 0 r1) (g'.dsubst1 0 r1)))
            fin st6 (.coePushout i A' B' C' f' g' r1 r2 b')
              (.pushout (A'.dsubst1 0 r2) (B'.dsubst1 0 r2) (C'.dsubst1 0 r2)
                (f'.dsubst1 0 r2) (g'.dsubst1 0 r2))
        | .hcom A r r' φ j t b => do
            let r1 ← elabSDim env.mod env.decl env.span dctx r
            let r2 ← elabSDim env.mod env.decl env.span dctx r'
            let φ' ← elabSCof env.mod env.decl env.span dctx φ
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            let (st2, t', _) ←
              elabSurfaceTerm fuel env (j :: dctx) (φ'.dshift 0 1 :: Φ.map (·.dshift 0 1))
                (dshiftLctx lctx) st1 t (some (A'.dshift 0 1))
            let (st3, b', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 b (some A')
            fin st3 (.hcom A' r1 r2 φ' j t' b') A'
        | .fhcom A r r' φ j t b => do
            let r1 ← elabSDim env.mod env.decl env.span dctx r
            let r2 ← elabSDim env.mod env.decl env.span dctx r'
            let φ' ← elabSCof env.mod env.decl env.span dctx φ
            let (st1, A') ← elabSurfaceType fuel env dctx Φ lctx st A
            let (st2, t', _) ←
              elabSurfaceTerm fuel env (j :: dctx) (φ'.dshift 0 1 :: Φ.map (·.dshift 0 1))
                (dshiftLctx lctx) st1 t (some (A'.dshift 0 1))
            let (st3, b', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 b (some A')
            fin st3 (.fhcom A' r1 r2 φ' j t' b') A'
        | .com i A r r' φ j t b => do
            let r1 ← elabSDim env.mod env.decl env.span dctx r
            let r2 ← elabSDim env.mod env.decl env.span dctx r'
            let φ' ← elabSCof env.mod env.decl env.span dctx φ
            let lctxD := dshiftLctx lctx
            let (st1, A') ← elabSurfaceType fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) lctxD st A
            let (st2, t', _) ←
              elabSurfaceTerm fuel env (j :: dctx) (φ'.dshift 0 1 :: Φ.map (·.dshift 0 1)) lctxD st1 t (some A')
            let (st3, b', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 b (some (A'.dsubst1 0 r1))
            fin st3 (.com i A' r1 r2 φ' j t' b') (A'.dsubst1 0 r2)
        | .glueTm φ T e' t B a => do
            let φ' ← elabSCof env.mod env.decl env.span dctx φ
            let (st1, B') ← elabSurfaceType fuel env dctx Φ lctx st B
            let (st2, T') ← elabSurfaceType fuel env dctx (φ' :: Φ) lctx st1 T
            let (st3, e'', _) ← elabSurfaceTerm fuel env dctx (φ' :: Φ) lctx st2 e' (some (mkEquivTy T' B'))
            let (st4, t', _) ← elabSurfaceTerm fuel env dctx (φ' :: Φ) lctx st3 t (some T')
            let (st5, a', _) ← elabSurfaceTerm fuel env dctx Φ lctx st4 a (some B')
            fin st5 (.glueTm φ' T' e'' t' B' a') (.glue φ' T' e'' B')
        | .unglue φ e' B g => do
            let φ' ← elabSCof env.mod env.decl env.span dctx φ
            let (st1, B') ← elabSurfaceType fuel env dctx Φ lctx st B
            let (st2, g', gTy) ← elabSurfaceTerm fuel env dctx Φ lctx st1 g none
            let gTyW ← whnf st2 gTy
            let eExp? :=
              match gTyW with
              | .glue _ T' _ _ => some (mkEquivTy T' B')
              | _ => none
            let (st3, e'', _) ← elabSurfaceTerm fuel env dctx (φ' :: Φ) lctx st2 e' eExp?
            fin st3 (.unglue φ' e'' B' g') B'
        -- Core eliminators (with optional `_` motive inference!)
        | .emptyRec m? sc => do
            let (st1, sc', _) ← elabSurfaceTerm fuel env dctx Φ lctx st sc (some (.leaf .empty))
            let (st2, mVar, C) ←
              match m? with
              | some (mx, mE) => do
                  let (stM, C') ← elabSurfaceType fuel env dctx Φ ({ name := mx, ty := .leaf .empty } :: lctx) st1 mE
                  .ok (stM, mx, C')
              | none =>
                  match expected? with
                  | some exp =>
                      let mNm := pickFreshGenName freshMotiveName lctx env.globals [env.decl]
                      let C := match sc' with | .lvar idx => exp.abstractVar 0 idx | _ => exp.tshift 0 1
                      .ok (st1, mNm, C)
                  | none => .error (.cannotInfer env.mod env.decl env.span)
            fin st2 (.emptyRec mVar C sc') (C.tsubst1 0 sc')
        | .boolRec m? sc u0 u1 => do
            let (st1, sc', _) ← elabSurfaceTerm fuel env dctx Φ lctx st sc (some (.leaf .bool))
            let (st2, mVar, C) ←
              match m? with
              | some (mx, mE) => do
                  let (stM, C') ← elabSurfaceType fuel env dctx Φ ({ name := mx, ty := .leaf .bool } :: lctx) st1 mE
                  .ok (stM, mx, C')
              | none =>
                  match expected? with
                  | some exp =>
                      let mNm := pickFreshGenName freshMotiveName lctx env.globals [env.decl]
                      let C := match sc' with | .lvar idx => exp.abstractVar 0 idx | _ => exp.tshift 0 1
                      .ok (st1, mNm, C)
                  | none => .error (.cannotInfer env.mod env.decl env.span)
            let (st3, u0', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 u0 (some (C.tsubst1 0 (.leaf .true)))
            let (st4, u1', _) ← elabSurfaceTerm fuel env dctx Φ lctx st3 u1 (some (C.tsubst1 0 (.leaf .false)))
            fin st4 (.boolRec mVar C sc' u0' u1') (C.tsubst1 0 sc')
        | .natRec m? z k r s sc => do
            let (st1, sc', _) ← elabSurfaceTerm fuel env dctx Φ lctx st sc (some (.leaf .nat))
            let (st2, mVar, C) ←
              match m? with
              | some (mx, mE) => do
                  let (stM, C') ← elabSurfaceType fuel env dctx Φ ({ name := mx, ty := .leaf .nat } :: lctx) st1 mE
                  .ok (stM, mx, C')
              | none =>
                  match expected? with
                  | some exp =>
                      let mNm := pickFreshGenName freshMotiveName lctx env.globals [env.decl]
                      let C := match sc' with | .lvar idx => exp.abstractVar 0 idx | _ => exp.tshift 0 1
                      .ok (st1, mNm, C)
                  | none => .error (.cannotInfer env.mod env.decl env.span)
            let (st3, z', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 z (some (C.tsubst1 0 (.leaf .zero)))
            let stepCtx : List LocalEntry := { name := r, ty := C } :: { name := k, ty := .leaf .nat } :: lctx
            let stepExp := (C.tshift 1 2).tsubst1 0 (.unOp .succ (.lvar 1))
            let (st4, s', _) ← elabSurfaceTerm fuel env dctx Φ stepCtx st3 s (some stepExp)
            fin st4 (.natRec mVar C z' k r s' sc') (C.tsubst1 0 sc')
        | .sumRec m? a u b v sc => do
            let (st1, sc', scTy) ← elabSurfaceTerm fuel env dctx Φ lctx st sc none
            let (st1, tyW) ← whnfNeed st1 scTy
            match tyW with
            | .binOp .sum A B => do
                let (st2, mVar, C) ←
                  match m? with
                  | some (mx, mE) => do
                      let (stM, C') ← elabSurfaceType fuel env dctx Φ ({ name := mx, ty := .binOp .sum A B } :: lctx) st1 mE
                      .ok (stM, mx, C')
                  | none =>
                      match expected? with
                      | some exp =>
                          let mNm := pickFreshGenName freshMotiveName lctx env.globals [env.decl]
                          let C := match sc' with | .lvar idx => exp.abstractVar 0 idx | _ => exp.tshift 0 1
                          .ok (st1, mNm, C)
                      | none => .error (.cannotInfer env.mod env.decl env.span)
                let (st3, u', _) ←
                  elabSurfaceTerm fuel env dctx Φ ({ name := a, ty := A } :: lctx) st2 u
                    (some ((C.tshift 1 1).tsubst1 0 (.unOp .inl (.lvar 0))))
                let (st4, v', _) ←
                  elabSurfaceTerm fuel env dctx Φ ({ name := b, ty := B } :: lctx) st3 v
                    (some ((C.tshift 1 1).tsubst1 0 (.unOp .inr (.lvar 0))))
                fin st4 (.sumRec mVar C a u' b v' sc') (C.tsubst1 0 sc')
            | _ => .error (.expectedSum env.mod env.decl env.span)
        | .listRec m? z h t r c xs => do
            let (st1, xs', xsTy) ← elabSurfaceTerm fuel env dctx Φ lctx st xs none
            let (st1, tyW) ← whnfNeed st1 xsTy
            match tyW with
            | .unOp .list A => do
                let (st2, mVar, C) ←
                  match m? with
                  | some (mx, mE) => do
                      let (stM, C') ← elabSurfaceType fuel env dctx Φ ({ name := mx, ty := .unOp .list A } :: lctx) st1 mE
                      .ok (stM, mx, C')
                  | none =>
                      match expected? with
                      | some exp =>
                          let mNm := pickFreshGenName freshMotiveName lctx env.globals [env.decl]
                          let C := match xs' with | .lvar idx => exp.abstractVar 0 idx | _ => exp.tshift 0 1
                          .ok (st1, mNm, C)
                      | none => .error (.cannotInfer env.mod env.decl env.span)
                let (st3, z', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 z (some (C.tsubst1 0 (.leaf .nil)))
                let stepCtx : List LocalEntry :=
                  { name := r, ty := C.tshift 1 1 } ::
                  { name := t, ty := .unOp .list (A.tshift 0 1) } ::
                  { name := h, ty := A } :: lctx
                let stepExp := (C.tshift 1 3).tsubst1 0 (.binOp .cons (.lvar 2) (.lvar 1))
                let (st4, c', _) ← elabSurfaceTerm fuel env dctx Φ stepCtx st3 c (some stepExp)
                fin st4 (.listRec mVar C z' h t r c' xs') (C.tsubst1 0 xs')
            | _ => .error (.expectedList env.mod env.decl env.span)
        | .s1Rec m? b i l sc => do
            let (st1, sc', _) ← elabSurfaceTerm fuel env dctx Φ lctx st sc (some (.leaf .s1))
            let (st2, mVar, C) ←
              match m? with
              | some (mx, mE) => do
                  let (stM, C') ← elabSurfaceType fuel env dctx Φ ({ name := mx, ty := .leaf .s1 } :: lctx) st1 mE
                  .ok (stM, mx, C')
              | none =>
                  match expected? with
                  | some exp =>
                      let mNm := pickFreshGenName freshMotiveName lctx env.globals [env.decl]
                      let C := match sc' with | .lvar idx => exp.abstractVar 0 idx | _ => exp.tshift 0 1
                      .ok (st1, mNm, C)
                  | none => .error (.cannotInfer env.mod env.decl env.span)
            let (st3, b', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 b (some (C.tsubst1 0 (.leaf .base)))
            let expL := (C.dshift 0 1).tsubst1 0 (.loop (.var 0))
            let (st4, l', _) ←
              elabSurfaceTerm fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) (dshiftLctx lctx) st3 l (some expL)
            fin st4 (.s1Rec mVar C b' i l' sc') (C.tsubst1 0 sc')
        | .suspRec m? nT sT a i m sc => do
            let (st1, sc', scTy) ← elabSurfaceTerm fuel env dctx Φ lctx st sc none
            let (st1, tyW) ← whnfNeed st1 scTy
            match tyW with
            | .unOp .susp A => do
                let (st2, mVar, C) ←
                  match m? with
                  | some (mx, mE) => do
                      let (stM, C') ← elabSurfaceType fuel env dctx Φ ({ name := mx, ty := .unOp .susp A } :: lctx) st1 mE
                      .ok (stM, mx, C')
                  | none =>
                      match expected? with
                      | some exp =>
                          let mNm := pickFreshGenName freshMotiveName lctx env.globals [env.decl]
                          let C := match sc' with | .lvar idx => exp.abstractVar 0 idx | _ => exp.tshift 0 1
                          .ok (st1, mNm, C)
                      | none => .error (.cannotInfer env.mod env.decl env.span)
                let (st3, nT', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 nT (some (C.tsubst1 0 (.leaf .north)))
                let (st4, sT', _) ← elabSurfaceTerm fuel env dctx Φ lctx st3 sT (some (C.tsubst1 0 (.leaf .south)))
                let meridCtx : List LocalEntry := { name := a, ty := A.dshift 0 1 } :: dshiftLctx lctx
                let expM := ((C.dshift 0 1).tshift 1 1).tsubst1 0 (.merid (.lvar 0) (.var 0))
                let (st5, m', _) ←
                  elabSurfaceTerm fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) meridCtx st4 m (some expM)
                fin st5 (.suspRec mVar C nT' sT' a i m' sc') (C.tsubst1 0 sc')
            | _ => .error (.expectedSusp env.mod env.decl env.span)
        | .truncRec m? a f sq sc => do
            let (st1, sc', scTy) ← elabSurfaceTerm fuel env dctx Φ lctx st sc none
            let (st1, tyW) ← whnfNeed st1 scTy
            match tyW with
            | .unOp .trunc A => do
                let (st2, mVar, C) ←
                  match m? with
                  | some (mx, mE) => do
                      let (stM, C') ← elabSurfaceType fuel env dctx Φ ({ name := mx, ty := .unOp .trunc A } :: lctx) st1 mE
                      .ok (stM, mx, C')
                  | none =>
                      match expected? with
                      | some exp =>
                          let mNm := pickFreshGenName freshMotiveName lctx env.globals [env.decl]
                          let C := match sc' with | .lvar idx => exp.abstractVar 0 idx | _ => exp.tshift 0 1
                          .ok (st1, mNm, C)
                      | none => .error (.cannotInfer env.mod env.decl env.span)
                let (st3, f', _) ←
                  elabSurfaceTerm fuel env dctx Φ ({ name := a, ty := A } :: lctx) st2 f (some (eInTruncSub C))
                let (st4, sq', _) ← elabSurfaceTerm fuel env dctx Φ lctx st3 sq (some (eTruncSqTy A C))
                fin st4 (.truncRec mVar C a f' sq' sc') (C.tsubst1 0 sc')
            | _ => .error (.expectedTrunc env.mod env.decl env.span)
        | .idRec y p C A a0 d e => do
            let (stE, A', a0', a1', e') ←
              match elabSurfaceTerm fuel env dctx Φ lctx st e none with
              | .ok (st1, e0, eTy) => do
                  let (st1, tyW) ← whnfNeed st1 eTy
                  match tyW with
                  | .id eA ea0 ea1 => do
                      let (st2, A0) ←
                        match A with
                        | .hole none => .ok (st1, eA)
                        | _ => do
                            let (sA, A1) ← elabSurfaceType fuel env dctx Φ lctx st1 A
                            let sA2 ← env.unify dctx.length Φ lctx sA A1 eA
                            .ok (sA2, A1)
                      let (st3, a00) ←
                        match a0 with
                        | .hole none => .ok (st2, ea0)
                        | _ => do
                            let (s0, a01, _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 a0 (some A0)
                            let s02 ← env.unify dctx.length Φ lctx s0 a01 ea0
                            .ok (s02, a01)
                      .ok (st3, A0, a00, ea1, e0)
                  | _ => .error (.expectedId env.mod env.decl env.span)
              | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
              | .error _ => do
                  let (st1, A0) ← elabSurfaceType fuel env dctx Φ lctx st A
                  let (st2, a00, _) ← elabSurfaceTerm fuel env dctx Φ lctx st1 a0 (some A0)
                  let (st3, a1m) := freshMeta st2 dctx.length Φ lctx.length (some A0)
                  let (st4, e0, _) ← elabSurfaceTerm fuel env dctx Φ lctx st3 e (some (.id A0 a00 a1m))
                  let st5 ← drainPostponed env.fuel env.fuel env.mod env.decl env.span env.levelParams env.globals
                    env.mod env.impMods st4
                  let a1z ← env.zonk st5 a1m
                  .ok (st5, A0, a00, a1z, e0)
            let motCtx : List LocalEntry :=
              { name := p, ty := .id (A'.tshift 0 1) (a0'.tshift 0 1) (.lvar 0) } ::
              { name := y, ty := A' } :: lctx
            let (stC, C') ← elabSurfaceType fuel env dctx Φ motCtx stE C
            let (stD, d', _) ← elabSurfaceTerm fuel env dctx Φ lctx stC d (some (C'.tsubst2 a0' (eReflId a0')))
            fin stD (.idRec y p C' A' a0' d' e') (C'.tsubst2 a1' e')
        | .quotRec m? a f eq tr sc => do
            let (st1, sc', scTy) ← elabSurfaceTerm fuel env dctx Φ lctx st sc none
            let (st1, tyW) ← whnfNeed st1 scTy
            match tyW with
            | .quot A bx by' R => do
                let Q := ETm.quot A bx by' R
                let (st2, mVar, C) ←
                  match m? with
                  | some (mx, mE) => do
                      let (stM, C') ← elabSurfaceType fuel env dctx Φ ({ name := mx, ty := Q } :: lctx) st1 mE
                      .ok (stM, mx, C')
                  | none =>
                      match expected? with
                      | some exp =>
                          let mNm := pickFreshGenName freshMotiveName lctx env.globals [env.decl]
                          let C := match sc' with | .lvar idx => exp.abstractVar 0 idx | _ => exp.tshift 0 1
                          .ok (st1, mNm, C)
                      | none => .error (.cannotInfer env.mod env.decl env.span)
                let (st3, f', _) ←
                  elabSurfaceTerm fuel env dctx Φ ({ name := a, ty := A } :: lctx) st2 f (some (eQuotInSub C))
                let (st4, eq', _) ←
                  elabSurfaceTerm fuel env dctx Φ lctx st3 eq (some (eQuotEqTy A R C f'))
                let (st5, tr', _) ←
                  elabSurfaceTerm fuel env dctx Φ lctx st4 tr (some (eQuotSetTy A R C))
                fin st5 (.quotRec mVar C a f' eq' tr' sc') (C.tsubst1 0 sc')
            | _ => .error (.expectedQuot env.mod env.decl env.span)
        | .pushoutRec m? a fl b fr cp i fg sc => do
            let (st1, sc', scTy) ← elabSurfaceTerm fuel env dctx Φ lctx st sc none
            let (st1, tyW) ← whnfNeed st1 scTy
            match tyW with
            | .pushout A B C f g => do
                let P := ETm.pushout A B C f g
                let (st2, mVar, M) ←
                  match m? with
                  | some (mx, mE) => do
                      let (stM, M') ← elabSurfaceType fuel env dctx Φ ({ name := mx, ty := P } :: lctx) st1 mE
                      .ok (stM, mx, M')
                  | none =>
                      match expected? with
                      | some exp =>
                          let mNm := pickFreshGenName freshMotiveName lctx env.globals [env.decl]
                          let M := match sc' with | .lvar idx => exp.abstractVar 0 idx | _ => exp.tshift 0 1
                          .ok (st1, mNm, M)
                      | none => .error (.cannotInfer env.mod env.decl env.span)
                let (st3, fl', _) ←
                  elabSurfaceTerm fuel env dctx Φ ({ name := a, ty := A } :: lctx) st2 fl (some (eInlPSub M))
                let (st4, fr', _) ←
                  elabSurfaceTerm fuel env dctx Φ ({ name := b, ty := B } :: lctx) st3 fr (some (eInrPSub M))
                let glueCtx : List LocalEntry := { name := cp, ty := C.dshift 0 1 } :: dshiftLctx lctx
                let (st5, fg', _) ←
                  elabSurfaceTerm fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) glueCtx st4 fg (some (eGluePSub f g M))
                fin st5 (.pushoutRec mVar M a fl' b fr' cp i fg' sc') (M.tsubst1 0 sc')
            | _ => .error (.expectedPushout env.mod env.decl env.span)
        -- Named structure `.field` projection (`M10.3`)
        | .proj e field => do
            -- Preserve `UNKNOWN_QUAL_NAME` for dotted chains starting with an unknown module prefix.
            match projChainBaseVar? e [field] with
            | some (base, segs) =>
                let baseKnown :=
                  (lookupLocalIdx base lctx).isSome ||
                  (lookupGlobalUnqualSpecs env.globals env.mod env.effectiveImpSpecs base).isPresent
                if !baseKnown then
                  match (base :: segs).reverse with
                  | last :: revMod => .error (.unknownQualName env.mod env.decl env.span revMod.reverse last)
                  | [] => .error (.unknownName env.mod env.decl env.span base)
                else do
                  let (st1, e', eTy) ← elabSurfaceTerm fuel env dctx Φ lctx st e none
                  match ← findFoldedStructHead env lctx st1 eTy with
                  | none => .error (.expectedStruct env.mod env.decl env.span)
                  | some (sMod, sName, eTyFolded) =>
                      match resolveStructField (globalsToMetaEnv env.globals) env.mod env.impMods sMod sName field with
                      | .notFound | .notImported _ => .error (.unknownField env.mod env.decl env.span sName field)
                      | .ambiguous _ => .error (.ambiguousField env.mod env.decl env.span sName field)
                      | .ok chain => do
                          let (st2, tmOut, tyOut) ← applyStructProjChain env dctx.length Φ lctx chain st1 e' eTyFolded
                          fin st2 tmOut tyOut
            | none => do
                let (st1, e', eTy) ← elabSurfaceTerm fuel env dctx Φ lctx st e none
                match ← findFoldedStructHead env lctx st1 eTy with
                | none => .error (.expectedStruct env.mod env.decl env.span)
                | some (sMod, sName, eTyFolded) =>
                    match resolveStructField (globalsToMetaEnv env.globals) env.mod env.impMods sMod sName field with
                    | .notFound | .notImported _ => .error (.unknownField env.mod env.decl env.span sName field)
                    | .ambiguous _ => .error (.ambiguousField env.mod env.decl env.span sName field)
                    | .ok chain => do
                        let (st2, tmOut, tyOut) ← applyStructProjChain env dctx.length Φ lctx chain st1 e' eTyFolded
                        fin st2 tmOut tyOut
        -- Dual `let` lowering: annotated sharing/capture-avoiding beta-redex (non-dep &
        -- used 0, >= 2, or under a binder shadowing a free name of the RHS) vs. zeta-expansion
        | .letIn x ty? eVal body => do
            let (st1, eVal', A') ←
              match ty? with
              | some tyE => do
                  let (stT, A0) ← elabSurfaceType fuel env dctx Φ lctx st tyE
                  let (stV, v0, _) ← elabSurfaceTerm fuel env dctx Φ lctx stT eVal (some A0)
                  .ok (stV, v0, A0)
              | none => elabSurfaceTerm fuel env dctx Φ lctx st eVal none
            let lctx' : List LocalEntry := { name := x, ty := A', val? := some eVal' } :: lctx
            let expShift := expected?.map (·.tshift 0 1)
            -- Preserve root recursion across top-level `let` bindings that do not shadow `decl` or
            -- any parameter (issue #35); record the RHS so `checkCanActivateRec` can reject any
            -- outer `let` that mentions the matched variable free.
            let envBody : ElabEnv :=
              if env0.atBodyRoot then
                if !nameEq x env0.decl && !env0.allParams.any (nameEq · x) then
                  let rhs := match ty? with | some T => .binOp .ann eVal T | none => eVal
                  { env0 with outerLetRhs := rhs :: env0.outerLetRhs }
                else
                  { env with recDisabledReason? := env.recDisabledReason?.orElse (fun _ => some (none, .outerLetShadows x)) }
              else env
            let (st2, body', bodyTy) ← elabSurfaceTerm fuel envBody dctx Φ lctx' st1 body expShift
            let zk (t : ETm) : ETm := match zonk env.fuel st2 t with | .ok z => z | .outOfFuel => t
            -- The validator's rule for a replaced `let` (in `Numbered.ways`) needs the source body to name `x`, so a
            -- `let` whose body never does matches only a β-redex. `finishLetIn` decides from the
            -- zonked body, where a metavariable left open counts `x` through its spine, so it is
            -- not asked here (issue #395).
            let (tm, retTy) :=
              if surfaceVarFree x body then
                finishLetIn env.fuel st1 st2 dctx lctx env.globals env.decl x ty?.isSome
                  (zk A') (zk eVal') (zk body') (zk bodyTy) expected?
              else
                unusedLetRedex lctx env.globals env.decl x (zk A') (zk eVal') (zk body') (zk bodyTy)
                  expected?
            .ok (st2, tm, retTy)
        -- Surface `match ... (return (x. C))? with ... end` across all 6 inductive/HIT types (M5.3)
        | .matchExpr sc m? brs => do
            let (st1, sc', scTy) ← elabSurfaceTerm fuel env dctx Φ lctx st sc none
            let (st1, scTyW) ← whnfNeed st1 scTy
            let (st2, mVar, C) ←
              match m? with
              | some (mx, mE) => do
                  let (stM, C') ← elabSurfaceType fuel env dctx Φ ({ name := mx, ty := scTyW } :: lctx) st1 mE
                  .ok (stM, mx, C')
              | none =>
                  match expected? with
                  | some exp =>
                      let mNm := pickFreshGenName freshMotiveName lctx env.globals [env.decl]
                      let C := match sc' with | .lvar idx => exp.abstractVar 0 idx | _ => exp.tshift 0 1
                      .ok (st1, mNm, C)
                  | none => .error (.badMatch env.mod env.decl env.span)
            let scrutName? : Option Name := match sc.unmark with | .var nm none => some nm | _ => none
            -- Elaborate branch `e` against `exp` in `ctxB`. Under structural recursion on `Nat` and
            -- `List` the scrutinee `sn` is the current call's argument, so in each branch it is the
            -- branch's constructor form (`bind? = some (sn, ty, val)`, issue #38): it is bound as a
            -- definitional local and substituted away, exactly like a zeta-expanded `let`.
            let elabScrut (st0 : ElabState) (envB : ElabEnv) (ctxB : List LocalEntry) (e : SurfaceExpr)
                (exp : ETm) (bind? : Option (Name × ETm × ETm)) : Except SurfaceElabErr (ElabState × ETm) :=
              match bind? with
              | some (sn, snTy, val) => do
                  let (stB, e0, _) ← elabSurfaceTerm fuel envB dctx Φ
                    ({ name := sn, ty := snTy, val? := some val } :: ctxB) st0 e (some (exp.tshift 0 1))
                  .ok (stB, e0.tsubst1 0 val)
              | none => do
                  let (stB, e0, _) ← elabSurfaceTerm fuel envB dctx Φ ctxB st0 e (some exp)
                  .ok (stB, e0)
            match scTyW, brs with
            | .leaf .empty, [] =>
                fin st2 (.emptyRec mVar C sc') (C.tsubst1 0 sc')
            | .leaf .bool, [(.pTrue, u0), (.pFalse, u1)] => do
                let (st3, u0', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 u0 (some (C.tsubst1 0 (.leaf .true)))
                let (st4, u1', _) ← elabSurfaceTerm fuel env dctx Φ lctx st3 u1 (some (C.tsubst1 0 (.leaf .false)))
                fin st4 (.boolRec mVar C sc' u0' u1') (C.tsubst1 0 sc')
            | .leaf .nat, [(.pZero, z), (.pSucc k, s)] => do
                let rName := pickFreshGenName freshIhName lctx env.globals [env.decl, k]
                let (recSn?, disabled?) : Option Name × Option (Option (Name × Name) × NonStructuralReason) :=
                  match scrutName? with
                  | some sn =>
                      if matchIsRecursive env [z, s] then
                        match checkCanActivateRec env0 lctx sn m? [k] rName with
                        | .ok () => (some sn, none)
                        | .error r =>
                            let key? := match r with
                              | .invalidParamNames | .outerLetShadows _ => none
                              | _ => some (sn, k)
                            (none, some (key?, r))
                      else (none, none)
                  | none => (none, none)
                if let some sn := recSn? then
                  if !scrutBindersOk sn [k] s then
                    throw (.scrutNeedsNamedBinders env.mod env.decl env.span sn)
                let (st3, z') ← elabScrut st2 env lctx z (C.tsubst1 0 (.leaf .zero))
                  (recSn?.map fun sn => (sn, .leaf .nat, .leaf .zero))
                let stepCtx : List LocalEntry :=
                  { name := rName, ty := C, recHyp := true } :: { name := k, ty := .leaf .nat } :: lctx
                let envRec :=
                  match recSn? with
                  | some sn => { env with activeRec? := some ⟨sn, k, rName⟩ }
                  | none =>
                      if env.activeRec?.isNone then
                        match disabled? with
                        | some d => { env with recDisabledReason? := some d }
                        | none => env
                      else env
                let stepExp := (C.tshift 1 2).tsubst1 0 (.unOp .succ (.lvar 1))
                let (st4, s') ← elabScrut st3 envRec stepCtx s stepExp
                  (recSn?.bind fun sn =>
                    if nameEq k sn then none else some (sn, .leaf .nat, .unOp .succ (.lvar 1)))
                fin st4 (.natRec mVar C z' k rName s' sc') (C.tsubst1 0 sc')
            | .binOp .sum A B, [(.pInl a, u), (.pInr b, v)] => do
                let (st3, u', _) ←
                  elabSurfaceTerm fuel env dctx Φ ({ name := a, ty := A } :: lctx) st2 u
                    (some ((C.tshift 1 1).tsubst1 0 (.unOp .inl (.lvar 0))))
                let (st4, v', _) ←
                  elabSurfaceTerm fuel env dctx Φ ({ name := b, ty := B } :: lctx) st3 v
                    (some ((C.tshift 1 1).tsubst1 0 (.unOp .inr (.lvar 0))))
                fin st4 (.sumRec mVar C a u' b v' sc') (C.tsubst1 0 sc')
            | .unOp .list A, [(.pNil, z), (.pCons h t, c)] => do
                let rName := pickFreshGenName freshIhName lctx env.globals [env.decl, h, t]
                let (recSn?, disabled?) : Option Name × Option (Option (Name × Name) × NonStructuralReason) :=
                  match scrutName? with
                  | some sn =>
                      if matchIsRecursive env [z, c] then
                        match checkCanActivateRec env0 lctx sn m? [h, t] rName with
                        | .ok () => (some sn, none)
                        | .error r =>
                            let key? := match r with
                              | .invalidParamNames | .outerLetShadows _ => none
                              | _ => some (sn, t)
                            (none, some (key?, r))
                      else (none, none)
                  | none => (none, none)
                if let some sn := recSn? then
                  if !scrutBindersOk sn [h, t] c then
                    throw (.scrutNeedsNamedBinders env.mod env.decl env.span sn)
                let (st3, z') ← elabScrut st2 env lctx z (C.tsubst1 0 (.leaf .nil))
                  (recSn?.map fun sn => (sn, .unOp .list A, .leaf .nil))
                let stepCtx : List LocalEntry :=
                  { name := rName, ty := C.tshift 1 1, recHyp := true } ::
                  { name := t, ty := .unOp .list (A.tshift 0 1) } ::
                  { name := h, ty := A } :: lctx
                let envRec :=
                  match recSn? with
                  | some sn => { env with activeRec? := some ⟨sn, t, rName⟩ }
                  | none =>
                      if env.activeRec?.isNone then
                        match disabled? with
                        | some d => { env with recDisabledReason? := some d }
                        | none => env
                      else env
                let stepExp := (C.tshift 1 3).tsubst1 0 (.binOp .cons (.lvar 2) (.lvar 1))
                let (st4, c') ← elabScrut st3 envRec stepCtx c stepExp
                  (recSn?.bind fun sn =>
                    if nameEq h sn || nameEq t sn then none
                    else some (sn, .unOp .list (A.tshift 0 3), .binOp .cons (.lvar 2) (.lvar 1)))
                fin st4 (.listRec mVar C z' h t rName c' sc') (C.tsubst1 0 sc')
            | .leaf .s1, [(.pBase, b), (.pLoop i, l)] => do
                let (st3, b', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 b (some (C.tsubst1 0 (.leaf .base)))
                let expL := (C.dshift 0 1).tsubst1 0 (.loop (.var 0))
                let (st4, l', _) ←
                  elabSurfaceTerm fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) (dshiftLctx lctx) st3 l (some expL)
                fin st4 (.s1Rec mVar C b' i l' sc') (C.tsubst1 0 sc')
            | .unOp .susp A, [(.pNorth, nT), (.pSouth, sT), (.pMerid a i, m)] => do
                let (st3, nT', _) ← elabSurfaceTerm fuel env dctx Φ lctx st2 nT (some (C.tsubst1 0 (.leaf .north)))
                let (st4, sT', _) ← elabSurfaceTerm fuel env dctx Φ lctx st3 sT (some (C.tsubst1 0 (.leaf .south)))
                let meridCtx : List LocalEntry := { name := a, ty := A.dshift 0 1 } :: dshiftLctx lctx
                let expM := ((C.dshift 0 1).tshift 1 1).tsubst1 0 (.merid (.lvar 0) (.var 0))
                let (st5, m', _) ←
                  elabSurfaceTerm fuel env (i :: dctx) (Φ.map (·.dshift 0 1)) meridCtx st4 m (some expM)
                fin st5 (.suspRec mVar C nT' sT' a i m' sc') (C.tsubst1 0 sc')
            | .unOp .trunc A, [(.pInTrunc a, f), (.pSquash, sq)] => do
                let (st3, f', _) ←
                  elabSurfaceTerm fuel env dctx Φ ({ name := a, ty := A } :: lctx) st2 f (some (eInTruncSub C))
                let (st4, sq', _) ← elabSurfaceTerm fuel env dctx Φ lctx st3 sq (some (eTruncSqTy A C))
                fin st4 (.truncRec mVar C a f' sq' sc') (C.tsubst1 0 sc')
            | _, _ => .error (.badMatch env.mod env.decl env.span)
        -- Batch cubical tactic block `by { ... }` (M5.4)
        | .byTactics tacs =>
            if env.transparentBody then .error (.tacticInTransparentDef env.mod env.decl env.span)
            else match expected? with
            | some exp => do
                let tctx : TacticCtx :=
                  { mod := env.mod, impMods := env.impMods, decl := env.decl, span := env.span,
                    levelParams := env.levelParams, globals := env.globals, fuel := env.fuel }
                let (st1, pf) ←
                  runTacticBlock (elabSurfaceTerm fuel env) tctx dctx Φ lctx st tacs exp
                .ok (st1, pf, exp)
            | none => .error (.cannotInfer env.mod env.decl env.span)
end

/-! ## 3. Declaration, Module & Multi-Module Elaboration -/

/-! ## Instance slots (ADR-19 stages 1 and 3, `docs/design/instance-args.md`)

An instance slot is a metavariable `insertImplicits` inserted for a `.inst` binder. Once the
declaration is elaborated, `resolveInstSlots` fills the slots in rounds from three tiers, taking
the first tier that has a matching candidate. Tier 1 is the hypotheses in the slot's context and
their parent projections, that is, projections whose type is again a structure. Tier 2 is the
declared instances (`instance def`) without instance binders, and tier 3 the declared instances
with instance binders, each premise filled with a tier-1 candidate (one level); both with their
parent projections. A candidate matches when its type is headed by the slot's class, by name
(`instOfClass`, issue #407), and unifies with the slot's type without postponing a constraint
(rule 6), compared as a first-order approximation is (`checkMetaFree`). A slot is filled when exactly one candidate matches, or when the
matching candidates all have one type and that class has an `ishprop_*` proof; then a shortest
one is taken, the first in context order on a tie (rule 8). The exception is two hypotheses that
both match: they are not chosen between, as the note's `ishprop_*` proofs with `p q` require. A round can fill a slot whose type another fill determined.
Nothing here is trusted: the validator admits a fill only through `Numbered.InstFill`. -/

/-- How many projections the search applies to a hypothesis; below `instFillFuel`. -/
def instSearchDepth : Nat := 8

/-- A candidate: a term in the slot's context, its type, the structure heading it, the indices of
    the hypotheses it is built from, and its depth: how many projections and instance applications
    it applies. Only a hypothesis itself has depth 0. -/
structure InstCand where
  tm : ETm
  ty : ETm
  sMod : ModName
  sName : Name
  roots : List Nat
  depth : Nat

/-- The name `ishprop_<lower-cased S>` of the proof that structure `S` is a proposition, as
    `lib/Hierarchy` names it (`ishprop_isring` for `IsRing`). -/
def ishpropName (sName : Name) : Name :=
  ['i', 's', 'h', 'p', 'r', 'o', 'p', '_'] ++ sName.map Char.toLower

/-- The body of `ty` under its first `n` binders, when they are all `Pi`s. -/
private def instPeelPis : Nat → ETm → Option ETm
  | 0, t => some t
  | n + 1, .pi _ _ _ B => instPeelPis n B
  | _ + 1, _ => none

/-- Whether projecting a value of structure `sName` along field `f` can give a value whose type
    is a structure, read off the projection's declared type `Π params (self : S params), F`:
    `false` only when `F` reduces to a `Pi` with the parameters and `self` left as variables
    (`noStructGlobals` keeps every structure folded, as `findFoldedStructHead` does). Reduction to
    a `Pi` survives substituting for them, so then `findFoldedStructHead` finds no structure in
    the type of any such projection, and `instParentCands` would only elaborate it to drop it.
    Most fields are axioms, so this skips about 70% of the projections the search elaborated on
    the ported hierarchy (issue #409). `true` whenever the type has another shape. -/
private def instFieldMayBeStruct (env : ElabEnv) (noStructGlobals : List GlobalInfo)
    (st : ElabState) (sMod : ModName) (sName : Name) (paramCount : Nat) (f : Name) : Bool :=
  match lookupGlobalQual env.globals env.mod env.impMods sMod (structProjName sName f) with
  | none => true
  | some gi =>
      match instPeelPis (paramCount + 1) gi.ty with
      | none => true
      | some F =>
          let lctx : List LocalEntry := List.replicate (paramCount + 1) { name := [], ty := .leaf .unit }
          match eWhnf env.fuel noStructGlobals env.mod env.impMods st lctx F with
          | .ok (.pi _ _ _ _) => false
          | _ => true

/-- The candidate `c` projected along each field of its structure whose type is again a
    structure, then those projected the same way, breadth first, `depth` levels deep. Projections
    from a module that is neither the current one nor imported are skipped, as the validator's
    `Numbered.projStep` would reject them. A projection that fails to elaborate is skipped, and so is
    one `instFieldMayBeStruct` rules out, without elaborating it: it would leave the state and the
    list as they are. -/
private def instParentCands (env : ElabEnv) (slot : InstSlot) :
    Nat → ElabState → List InstCand → ElabState × List InstCand
  | 0, st, _ => (st, [])
  | depth + 1, st, frontier =>
      let metaEnv := globalsToMetaEnv env.globals
      let noStructGlobals := env.globals.map fun g =>
        if g.structMeta?.isSome then { g with body? := none } else g
      let step : ElabState × List InstCand → InstCand → ElabState × List InstCand :=
        fun (st, acc) c =>
          let visible := modNameEq c.sMod env.mod || env.impMods.any (modNameEq c.sMod ·)
          match visible, lookupStructMeta metaEnv c.sMod c.sName with
          | true, some sm =>
              let fields := (sm.parents.map (·.fieldName) ++ sm.ownFields).filter
                (instFieldMayBeStruct env noStructGlobals st c.sMod c.sName sm.paramCount)
              fields.foldl (fun (st, acc) f =>
                match applyStructProjChain env slot.d slot.Φ slot.lctx
                    [(c.sMod, structProjName c.sName f)] st c.tm c.ty with
                | .ok (st1, tm1, ty1) =>
                    match findFoldedStructHead env slot.lctx st1 ty1 with
                    | .ok (some (m1, n1, _)) => (st1, acc ++ [{ tm := tm1, ty := ty1, sMod := m1, sName := n1, roots := c.roots, depth := c.depth + 1 }])
                    | _ => (st, acc)
                | .error _ => (st, acc)) (st, acc)
          | _, _ => (st, acc)
      let (st1, next) := frontier.foldl step (st, [])
      match next with
      | [] => (st1, [])
      | _ =>
          let (st2, deeper) := instParentCands env slot depth st1 next
          (st2, next ++ deeper)

/-- Tier 1 for a slot, shortest projection path first: the hypotheses of the slot's context whose
    type is a structure, then their parent projections. A `let` and the recursion hypothesis of a
    `match` step (`LocalEntry.recHyp`, a binder the source never wrote) are not hypotheses. A
    hypothesis that a later binder of the same name shadows is one: which candidates there are
    does not depend on names, and a fill whose root is shadowed is a name capture
    (`instRootShadowed`). -/
private def instTier1 (env : ElabEnv) (slot : InstSlot) (st : ElabState) :
    ElabState × List InstCand :=
  let rec hyps : Nat → List LocalEntry → List InstCand
    | _, [] => []
    | idx, le :: rest =>
        let here :=
          if le.val?.isNone && !le.recHyp then
            let ty := le.ty.tshift 0 (idx + 1)
            match findFoldedStructHead env slot.lctx st ty with
            | .ok (some (m, n, _)) => [{ tm := .lvar idx, ty := ty, sMod := m, sName := n, roots := [idx], depth := 0 }]
            | _ => []
          else []
        here ++ hyps (idx + 1) rest
  let roots := hyps 0 slot.lctx
  let (st1, parents) := instParentCands env slot instSearchDepth st roots
  (st1, roots ++ parents)

/-- The name of the slot's local `root` when a later binder of the same name shadows it, so that the
    author could not write a fill rooted there (`NAME_CAPTURE`). -/
private def instRootShadowed (slot : InstSlot) (root : Nat) : Option Name :=
  match slot.lctx[root]? with
  | some le =>
      match lookupLocalIdx le.name slot.lctx with
      | some (j, _) => if j == root then none else some le.name
      | none => some le.name
  | none => none

/-- The first of `roots` that `instRootShadowed` reports. -/
private def instRootsShadowed (slot : InstSlot) (roots : List Nat) : Option Name :=
  roots.findSome? (instRootShadowed slot)

/-- Fuel for walking a declared instance's binder telescope. -/
def instBinderFuel : Nat := 64

/-- The declared instance `f : ty` applied for a slot: a fresh metavariable at each implicit
    binder, and at each instance binder each tier-1 candidate of `t1` whose type unifies with the
    binder's without postponing a constraint, one level deep. Each result is the state, the term,
    its type, the hypotheses it is built from, and the greatest depth among its premises. An
    explicit binder ends the walk with no result: `instance def` admits none
    (`instanceDeclShape`), and the validator's `Numbered.instOk` neither. -/
private def instApplyPremises (env : ElabEnv) (slot : InstSlot) (t1 : List InstCand) :
    Nat → ElabState → ETm → ETm → List Nat → Nat → List (ElabState × ETm × ETm × List Nat × Nat)
  | 0, _, _, _, _, _ => []
  | fuel + 1, st, f, ty, roots, depth =>
    -- The class is reached before `whnf` would unfold it: a one-field structure is its field's
    -- type, which may be a `Pi`.
    match findFoldedStructHead env slot.lctx st ty with
    | .ok (some _) => [(st, f, ty, roots, depth)]
    | _ =>
      match env.whnf st slot.lctx ty with
      | .ok (.pi .implicit _ A B) =>
          let (st1, m) := freshMeta st slot.d slot.Φ slot.lctx.length (some A)
          instApplyPremises env slot t1 fuel st1 (.binOp .app f m) (B.tsubst1 0 m) roots depth
      | .ok (.pi .inst _ A B) =>
          -- Only a candidate of the premise's class is tried, as the spike's search did.
          let head? := match findFoldedStructHead env slot.lctx st A with
            | .ok (some (m, n, _)) => some (m, n)
            | _ => none
          let sameClass (c : InstCand) : Bool :=
            match head? with
            | some (m, n) => modNameEq c.sMod m && nameEq c.sName n
            | none => true
          (t1.filter sameClass).foldr (fun c acc =>
            match unifyWith env.fuel sameHeadRetries true env.mod env.decl env.span env.levelParams
                env.globals env.mod env.impMods slot.d slot.Φ slot.lctx st A c.ty with
            | .ok st1 =>
                if st1.postponed.length == st.postponed.length then
                  instApplyPremises env slot t1 fuel st1 (.binOp .app f c.tm) (B.tsubst1 0 c.tm)
                    (roots ++ c.roots) (max depth c.depth) ++ acc
                else acc
            | .error _ => acc) []
      | .ok (.pi .explicit _ _ _) | .error _ => []
      | .ok _ => [(st, f, ty, roots, depth)]

/-- Whether the binder modes contain an instance binder (a premise). -/
private def hasInstMode : List BinderMode → Bool
  | [] => false
  | .inst :: _ => true
  | _ :: ms => hasInstMode ms

/-- Tier 2 (`premises = false`) or tier 3 (`premises = true`) for a slot: each declared instance of
    the current or an imported module, with or without instance binders, applied for the slot
    (`instApplyPremises`), then its parent projections, each candidate with the state it was built
    in. A declared instance applied to its premises is one level deeper than its deepest premise,
    and one without premises has depth 1. -/
private def instTierDeclared (env : ElabEnv) (slot : InstSlot) (t1 : List InstCand)
    (premises : Bool) (st : ElabState) : List (InstCand × ElabState) :=
  env.globals.reverse.foldr (fun g acc =>
    let visible := modNameEq g.mod env.mod || env.impMods.any (modNameEq g.mod ·)
    if g.isInstance && visible && hasInstMode g.modes == premises then
      let (st1, ls) := freshLvlMetas st g.levelParams.length
      let ty0 := g.ty.lsubst (g.levelParams.zip ls)
      let fn0 := ETm.leaf (.gvar (some g.mod) g.name ls)
      let applied := instApplyPremises env slot t1 instBinderFuel st1 fn0 ty0 [] 0
      let cands := applied.foldr (fun (st2, tm, ty, roots, depth) acc2 =>
        match findFoldedStructHead env slot.lctx st2 ty with
        | .ok (some (m, n, _)) =>
            let base : InstCand :=
              { tm := tm, ty := ty, sMod := m, sName := n, roots := roots, depth := depth + 1 }
            let (st3, parents) := instParentCands env slot instSearchDepth st2 [base]
            (base, st3) :: parents.map (·, st3) ++ acc2
        | _ => acc2) []
      cands ++ acc
    else acc) []

/-- What one attempt at a slot found. `captured x`: the fill chosen is rooted at the hypothesis
    `x`, which a later binder of the same name shadows. -/
inductive InstAttempt where
  | filled (st : ElabState)
  | none
  | ambiguous (cands : List InstCand)
  | captured (x : Name)

/-- The class heading a slot's goal: the structure `findFoldedStructHead` finds, or `none` when
    the goal is headed by no structure. -/
private def instGoalClass? (env : ElabEnv) (slot : InstSlot) (st : ElabState) (goal : ETm) :
    Option (ModName × Name) :=
  match findFoldedStructHead env slot.lctx st goal with
  | .ok (some (m, n, _)) => some (m, n)
  | _ => none

/-- Whether candidate `c` is of the class `cls?` by name, as `instApplyPremises` requires of a
    premise; any candidate when the goal's class is unknown. Structures are transparent `Sigma`s,
    so a class of another name and the same field layout unifies with the goal up to conversion,
    and would otherwise match it (issue #407). -/
private def instOfClass (cls? : Option (ModName × Name)) (c : InstCand) : Bool :=
  match cls? with
  | some (m, n) => modNameEq c.sMod m && nameEq c.sName n
  | none => true

/-- The candidates among `cands`, each in the state it was built in, of the goal's class `cls?`
    (`instOfClass`) and whose type the slot's goal matches, each with the state after. -/
private def instMatches (env : ElabEnv) (slot : InstSlot) (goal : ETm)
    (cls? : Option (ModName × Name))
    (cands : List (InstCand × ElabState)) : List (InstCand × ElabState) :=
  -- `checkMetaFree`: `unify` leaves a pair without metavariables to the kernel, and would match
  -- every candidate against a goal with none; this compares it as it compares a guess.
  (cands.filter fun (c, _) => instOfClass cls? c).filterMap fun (c, stC) =>
    match unifyWith env.fuel sameHeadRetries true env.mod env.decl env.span env.levelParams
        env.globals env.mod env.impMods slot.d slot.Φ slot.lctx stC goal c.ty with
    | .ok st1 => if st1.postponed.length == stC.postponed.length then some (c, st1) else none
    | .error _ => none

/-- Try to fill one slot in state `st` (see the section comment). -/
private def tryFillInstSlot (env : ElabEnv) (st : ElabState) (slot : InstSlot) (goal : ETm) :
    InstAttempt :=
  let (stC, cands) := instTier1 env slot st
  let cls? := instGoalClass? env slot st goal
  -- The first tier with a matching candidate is the one decided in (rule 5).
  let found1 := instMatches env slot goal cls? (cands.map (·, stC))
  let found := match found1 with
    | [] =>
        match instMatches env slot goal cls? (instTierDeclared env slot cands false stC) with
        | [] => instMatches env slot goal cls? (instTierDeclared env slot cands true stC)
        | found2 => found2
    | _ => found1
  -- Renaming an unrelated binder onto a hypothesis's name must change no verdict but to a name
  -- capture (`tests/alpha_invariance.py`): shadowed hypotheses are candidates like the others,
  -- and choosing one is a capture.
  let commit (c : InstCand) (st1 : ElabState) : InstAttempt :=
    match instRootsShadowed slot c.roots with
    | some x => .captured x
    | none =>
        match zonk env.fuel st1 c.tm with
        | .ok tm => .filled (solveMetaEntry st1 slot.metaId tm)
        | .outOfFuel => .none
  match found with
  | [] => .none
  | [(c, st1)] => commit c st1
  | (c, st1) :: more =>
      -- One type: each other candidate's type converts to the first's, solving nothing new. A
      -- tier-1 type is compared as built; a declared instance's, which its own metavariables
      -- index, as the goal match solved it.
      let zk (s : ElabState) (t : ETm) : ETm := match zonk env.fuel s t with | .ok z => z | .outOfFuel => t
      let sameTy := more.all fun (c', st') =>
        let (a, b) := match found1 with
          | [] => (zk st1 c.ty, zk st' c'.ty)
          | _ => (c.ty, c'.ty)
        match unifyWith env.fuel sameHeadRetries true env.mod env.decl env.span env.levelParams
            env.globals env.mod env.impMods slot.d slot.Φ slot.lctx stC a b with
        | .ok st2 => st2.postponed.length == stC.postponed.length
        | .error _ => false
      let isProp := env.globals.any fun g =>
        nameEq g.name (ishpropName c.sName) && modNameEq g.mod c.sMod
      -- Candidates come breadth first, so the first is a shortest one. Two hypotheses that both
      -- match are not chosen between (the note's `ishprop_*` proofs with `p q`).
      let twoHyps := c.depth == 0 && more.any fun (c', _) => c'.depth == 0
      if sameTy && isProp && !twoHyps then commit c st1
      else .ambiguous (c :: more.map Prod.fst)

/-- The projection names and the root local of a tier-1 fill: `.lvar i`, or a global applied to
    arguments whose last is again such a fill. The arguments before the last are the projection's
    structure parameters, which the validator's `Numbered.projStep` does not compare either. -/
private def instFillHead : Nat → ETm → Option Name
  | 0, _ => none
  | _ + 1, .leaf (.gvar _ p _) => some p
  | k + 1, .binOp .app f _ => instFillHead k f
  | _ + 1, _ => none

private def instFillPath : Nat → ETm → Option (List Name × Nat)
  | 0, _ => none
  | _ + 1, .lvar i => some ([], i)
  | fuel + 1, .binOp .app fn recv =>
      match instFillHead fuel fn, instFillPath fuel recv with
      | some p, some (ps, i) => some (p :: ps, i)
      | _, _ => none
  | _ + 1, _ => none

private def instPathEq : List Name × Nat → List Name × Nat → Bool
  | (ps, i), (qs, j) => i == j && ps.length == qs.length && (ps.zip qs).all fun (p, q) => nameEq p q

/-- The head and arguments of an `ETm` application spine, onto `acc`. -/
private def etmAppSpine : ETm → List ETm → ETm × List ETm
  | .binOp .app f a, acc => etmAppSpine f (a :: acc)
  | t, acc => (t, acc)

/-- What the validator's `Numbered.instOk` asks of a declared instance's arguments: one argument per binder mode, every
    mode implicit or instance, and `chk` admits each argument at an instance mode. -/
private def instArgsOkE (chk : ETm → Option Bool) : List BinderMode → List ETm → Bool
  | [], [] => true
  | .implicit :: ms, _ :: as => instArgsOkE chk ms as
  | .inst :: ms, a :: as => (chk a).isSome && instArgsOkE chk ms as
  | _, _ => false

/-- Whether a slot's fill `t` has the shape `Numbered.InstFill` admits, mirrored on the elaborated term:
    `some used` when it is a hypothesis no binder shadows, a declared projection of such a fill,
    or a declared instance applied to such fills at its instance binders, with `used` telling
    whether a declared instance occurs in it; `none` otherwise. -/
private def instFillShapeE (env : ElabEnv) (slot : InstSlot) : Nat → ETm → Option Bool
  | 0, _ => none
  | k + 1, t =>
      match t with
      | .lvar i =>
          match slot.lctx[i]? with
          | some le =>
              if le.val?.isNone && !le.recHyp && (instRootShadowed slot i).isNone then some false
              else none
          | none => none
      | _ =>
          let metaEnv := globalsToMetaEnv env.globals
          match etmAppSpine t [] with
          | (.leaf (.gvar (some m) g _), args) =>
              if modNameEq m env.mod || env.impMods.any (modNameEq m ·) then
                -- A declared projection takes its structure's parameters and the structure value
                -- (`projStepArity?`, which the validator also checks the binder modes of).
                let projArity? := (findStructOfProj metaEnv m g).bind fun (sMod, sName) =>
                  (lookupStructMeta metaEnv sMod sName).map (·.paramCount + 1)
                match projArity? with
                | some ar =>
                    if args.length == ar then
                      match args.getLast? with
                      | some r => instFillShapeE env slot k r
                      | none => none
                    else none
                | none =>
                    match findEntryModName (fun (e : SurfaceMetaEntry) => e.mod) (·.name) m g metaEnv with
                    | some e =>
                        if e.isInstance && instArgsOkE (instFillShapeE env slot k) e.modes args then
                          some true
                        else none
                    | none => none
              else none
          | _ => none

/-- What a slot that unification solved holds: `none` when it is a tier-1 fill of a hypothesis no
    binder shadows, `some (some x)` when it is one of the shadowed hypothesis `x`, and
    `some none` when it is no candidate's path. -/
private def solvedInstSlotFault (env : ElabEnv) (filled : List Nat) (st : ElabState)
    (slot : InstSlot) : Option (Option Name) :=
  if filled.contains slot.metaId then none
  else
    match lookupMeta st slot.metaId with
    | some { sol := some t, .. } =>
        let tZ := match zonk env.fuel st t with | .ok z => z | .outOfFuel => t
        -- A fill built with a declared instance (tiers 2 and 3) is checked by its shape.
        if instFillShapeE env slot env.fuel tZ == some true then none else
        match instFillPath env.fuel tZ with
        | none => some none
        | some path =>
            let (_, cands) := instTier1 env slot st
            match cands.find? fun c => (instFillPath env.fuel c.tm).any (instPathEq path ·) with
            | some c =>
                match instRootsShadowed slot c.roots with
                | some x => some (some x)
                | none => none
            | none => some none
    | _ => none

/-- Where to report an error about an instance slot: at the term it was inserted for when a
    located copy is being elaborated (`locateElabErr`), and otherwise at the declaration. -/
private def slotSpan (env : ElabEnv) (st : ElabState) (slot : InstSlot) : Span :=
  ((st.places?.bind fun p => p.metas.find? (·.1 == slot.metaId)).map (·.2.span)).getD env.span

/-- A slot that unification solved, not the search, must still hold a tier-1 fill, a candidate's
    path, or the validator rejects the body (`Numbered.InstFill`): report the first that does not, as a
    name capture when its root is a shadowed hypothesis. -/
private def checkSolvedInstSlots (env : ElabEnv) (filled : List Nat) (st : ElabState) :
    Except SurfaceElabErr ElabState :=
  let bad? := st.instSlots.reverse.findSome? fun slot =>
    (solvedInstSlotFault env filled st slot).map (slot, ·)
  match bad? with
  | none => .ok st
  | some (slot, some x) => .error (.nameCapture env.mod env.decl (slotSpan env st slot) x)
  | some (slot, none) =>
      let dNames := List.replicate slot.d ['i']
      let tNames := slot.lctx.map (·.name)
      let zk (t : ETm) : ETm := match zonk env.fuel st t with | .ok z => z | .outOfFuel => t
      let disp (t : ETm) : CoreExpr := etmToCoreExprDisplay st dNames tNames (zk t)
      let goalS := match lookupMeta st slot.metaId with
        | some { ty? := some A, .. } => some (disp A)
        | _ => none
      let solS := match lookupMeta st slot.metaId with
        | some { sol := some t, .. } => some (disp t)
        | _ => none
      .error (.instanceNotHypothesis env.mod env.decl (slotSpan env st slot) goalS solS)

/-- Unify the type of each slot that unification solved, not the search, with the type of the
    fill it holds, as `tryFillInstSlot` does for a slot it fills, and add the slot to `filled`.
    Unification compares a slot only through the terms that mention it, and a projection unfolds
    to a projection of the structure value alone: `Two.af ?n ?s` against `Two.af zero T` solves
    `?s := T` and leaves the class parameter `?n` open (issue #398). The equation is one the
    solution must satisfy anyway. A fill of a hypothesis is typed as the tier-1 candidate with its
    path (#400); a fill built with a declared instance (tiers 2 and 3, the shape
    `instFillShapeE` admits) by `inferETmType?`, which reads its head's declared type (#404). A
    slot whose solution is neither yet, or one rooted at a shadowed hypothesis, is left to
    `checkSolvedInstSlots`. -/
private def typeSolvedInstSlots (env : ElabEnv) (filled : List Nat) (st : ElabState) :
    Except SurfaceElabErr (List Nat × ElabState) :=
  st.instSlots.reverse.foldlM (fun (filled, st) slot =>
    if filled.contains slot.metaId then .ok (filled, st)
    else
      match lookupMeta st slot.metaId with
      | some { sol := some t, ty? := some A, .. } =>
          let tZ := match zonk env.fuel st t with | .ok z => z | .outOfFuel => t
          if instFillShapeE env slot env.fuel tZ == some true then
            match inferETmType? env.fuel env.globals env.mod env.impMods st slot.lctx tZ with
            | .ok (some ty) => do
                let st1 ← env.unify slot.d slot.Φ slot.lctx st A ty
                .ok (slot.metaId :: filled, st1)
            | _ => .ok (filled, st)
          else
          match instFillPath env.fuel tZ with
          | none => .ok (filled, st)
          | some path =>
              let (stC, cands) := instTier1 env slot st
              match cands.find? fun c => (instFillPath env.fuel c.tm).any (instPathEq path ·) with
              | some c =>
                  match instRootsShadowed slot c.roots with
                  | some _ => .ok (filled, st)
                  | none => do
                      let st1 ← env.unify slot.d slot.Φ slot.lctx stC A c.ty
                      .ok (slot.metaId :: filled, st1)
              | none => .ok (filled, st)
      | _ => .ok (filled, st)) (filled, st)

/-- Fill every open instance slot of `st` (ADR-19 tier 1), in rounds until a round fills none,
    then report the first slot left open by a name capture, or else the first slot left open. `drain` settles postponed constraints after a round.
    `filled` lists the slots the search filled and those `typeSolvedInstSlots` typed; every other
    slot that ends up solved was solved by unification and is checked to hold a tier-1 fill
    (`checkSolvedInstSlots`). -/
def resolveInstSlotsAux (env : ElabEnv) (drain : ElabState → Except SurfaceElabErr ElabState) :
    Nat → List Nat → ElabState → Except SurfaceElabErr ElabState
  | 0, _, st => .ok st
  | rounds + 1, filled0, st0 => do
      -- A slot unification solved first determines its class parameters (issue #398), so that
      -- the open slots' goals, which may share them, are searched with them.
      let (filled, st1) ← typeSolvedInstSlots env filled0 st0
      let st ← if filled.length == filled0.length then .ok st0 else drain st1
      let isOpen (slot : InstSlot) : Bool :=
        match lookupMeta st slot.metaId with
        | some m => m.sol.isNone
        | none => false
      let openSlots := st.instSlots.reverse.filter isOpen
      if openSlots.isEmpty then checkSolvedInstSlots env filled st
      else
        let goalOf (st : ElabState) (slot : InstSlot) : ETm :=
          match lookupMeta st slot.metaId with
          | some { ty? := some A, .. } =>
              match zonk env.fuel st A with | .ok z => z | .outOfFuel => A
          | _ => .leaf .unit
        let (st1, filled1, firstFail?) :=
          openSlots.foldl (fun (st, filled, fail?) slot =>
            match lookupMeta st slot.metaId with
            | some { sol := some _, .. } => (st, filled, fail?)
            | _ =>
                match tryFillInstSlot env st slot (goalOf st slot) with
                | .filled st' => (st', slot.metaId :: filled, fail?)
                | .none => (st, filled, fail?.orElse fun _ => some (slot, Sum.inl ([] : List InstCand)))
                | .ambiguous cs => (st, filled, fail?.orElse fun _ => some (slot, Sum.inl cs))
                -- A captured slot is reported before an earlier missing or ambiguous one, which
                -- may fail only because this slot was not filled: renaming an unused binder onto
                -- a hypothesis's name must change no verdict but to a name capture.
                | .captured x =>
                    match fail? with
                    | some (_, .inr _) => (st, filled, fail?)
                    | _ => (st, filled, some (slot, Sum.inr x)))
            (st, filled, (none : Option (InstSlot × Sum (List InstCand) Name)))
        if filled1.length != filled.length then
          let st2 ← drain st1
          resolveInstSlotsAux env drain rounds filled1 st2
        else
          match firstFail? with
          | none => checkSolvedInstSlots env filled1 st1
          | some (slot, .inr x) => .error (.nameCapture env.mod env.decl (slotSpan env st1 slot) x)
          | some (slot, .inl cs) =>
              let dNames := List.replicate slot.d ['i']
              let tNames := slot.lctx.map (·.name)
              let goalS := some (etmToCoreExprDisplay st1 dNames tNames (goalOf st1 slot))
              match cs with
              | [] => .error (.instanceNotFound env.mod env.decl (slotSpan env st1 slot) goalS)
              | _ =>
                  let zk (t : ETm) : ETm := match zonk env.fuel st1 t with | .ok z => z | .outOfFuel => t
                  .error (.instanceAmbiguous env.mod env.decl (slotSpan env st1 slot) goalS
                    (cs.map fun c => etmToCoreExprDisplay st1 dNames tNames (zk c.tm)))

/-- `resolveInstSlotsAux` with no slot filled yet. -/
def resolveInstSlots (env : ElabEnv) (drain : ElabState → Except SurfaceElabErr ElabState)
    (rounds : Nat) (st : ElabState) : Except SurfaceElabErr ElabState :=
  resolveInstSlotsAux env drain rounds [] st

/-- A declared instance (`instance def`, ADR-19 rule 4) takes only implicit and instance binders
    and has a class type, a structure: the search applies it at a slot with nothing written for
    it, and the validator admits it there only so (`Numbered.instOk`). -/
def checkInstanceDeclShape (env : ElabEnv) (d : SurfaceDecl) (lctx : List LocalEntry) (st : ElabState)
    (retTy : ETm) : Except SurfaceElabErr Unit := do
  if !d.isInstance then return
  let modesOk := (declModes d).all fun m => match m with | .explicit => false | _ => true
  match modesOk, ← findFoldedStructHead env lctx st retTy with
  | true, some _ => pure ()
  | _, _ => throw (.instanceDeclShape env.mod env.decl env.span)

/-- Elaborate a declaration parameter telescope into `(paramEntries, lctx, st)`. -/
def elabParams (fuel : Nat) (env : ElabEnv) :
    List SurfaceParam → List LocalEntry → ElabState →
    Except SurfaceElabErr (List (BinderMode × Name × ETm) × List LocalEntry × ElabState)
  | [], lctx, st => .ok ([], lctx, st)
  | p :: ps, lctx, st => do
      let (st1, A') ← elabSurfaceType fuel env [] [] lctx st p.ty
      -- An instance binder's type is a class, that is, a structure (ADR-19 rule 2).
      match p.mode with
      | .inst =>
          match ← findFoldedStructHead env lctx st1 A' with
          | some _ => pure ()
          | none => throw (.instBinderNotClass env.mod env.decl env.span p.name)
      | .explicit | .implicit => pure ()
      let (rest, lctx2, st2) ← elabParams fuel env ps ({ name := p.name, ty := A' } :: lctx) st1
      .ok ((p.mode, p.name, A') :: rest, lctx2, st2)

/-- Split `params` into `(preParams, sufParams)` for `D15` trailing-parameter generalization:
    `sn` must occur in `preParams`, `sufParams` is the maximal non-empty explicit suffix after `sn`,
    and any parameters between `sn` and `sufParams` may not mention `sn` free in their types. -/
private def splitSuffixRecParams (params : List SurfaceParam) (sn : Name) :
    Option (List SurfaceParam × List SurfaceParam) :=
  let rec splitAtScrut (acc : List SurfaceParam) : List SurfaceParam → Option (List SurfaceParam × List SurfaceParam)
    | [] => none
    | p :: rest =>
        if nameEq p.name sn then some ((p :: acc).reverse, rest)
        else splitAtScrut (p :: acc) rest
  match splitAtScrut [] params with
  | none => none
  | some (upToScrut, afterScrut) =>
      let revAfter := afterScrut.reverse
      let suf := (revAfter.takeWhile (fun p => p.mode == .explicit)).reverse
      let mid := (revAfter.dropWhile (fun p => p.mode == .explicit)).reverse
      if suf.isEmpty || mid.any (fun q => surfaceVarFree sn q.ty) then none
      else some (upToScrut ++ mid, suf)

/-- Check whether `e` contains a structurally recursive call to `fn` whose prefix arguments match
    `preExp`/`preAll` on `(sn, recVar)` while varying at least one trailing parameter (or partially
    applying `fn` to the prefix only). Uses `SurfaceExpr.anyScoped` (`σ = Bool` tracking inner `.app`
    spine prefixes) so `D15` is exact over arbitrarily deep ASTs with zero fuel (#148). -/
private def hasVaryingSelfCall (fn : Name) (lparams fullExp fullAll preExp preAll : List Name)
    (sn recVar : Name) (e : SurfaceExpr) : Bool :=
  let spec : SurfaceAnySpec Bool :=
    { onApp := fun inAppHead f u =>
        if inAppHead then false
        else
          let (hd, spArgs) := collectSurfaceApp (.app f u)
          let spArgs := spArgs.map (·.unmark)
          match hd with
          | .var g lvls? =>
              nameEq g fn && recLvlsMatch lparams lvls? &&
              preExp.any (nameEq · sn) &&
              spArgs.length >= preExp.length &&
              matchRecArgs sn recVar preExp (spArgs.take preExp.length) &&
              !(spArgs.length >= fullExp.length &&
                matchRecArgs sn recVar fullExp (spArgs.take fullExp.length))
          | .noImpVar g lvls? =>
              nameEq g fn && recLvlsMatch lparams lvls? &&
              spArgs.length >= preAll.length &&
              matchRecArgs sn recVar preAll (spArgs.take preAll.length) &&
              !(spArgs.length >= fullAll.length &&
                matchRecArgs sn recVar fullAll (spArgs.take fullAll.length))
          | _ => false
      enterAppFn := fun _ => true
      enterChild := fun _ => false
      enterTerm := fun isLam x _ =>
        if (if isLam then !nameEq x wildcardName && nameEq fn x else nameEq fn x) then none else some false
      enterPat := fun p _ => if surfacePatBinds fn p then none else some false }
  SurfaceExpr.anyScoped spec e false

private inductive SuffixRecBranches where
  | nat (z : SurfaceExpr) (k : Name) (s : SurfaceExpr)
  | list (z : SurfaceExpr) (h t : Name) (c : SurfaceExpr)

/-- Detect when a declaration's root `Nat`/`List` recursive `match` should generalize trailing
    explicit parameters into the recursor motive (`D15`, issue #5). -/
private def detectSuffixRec? (d : SurfaceDecl) :
    Option (List SurfaceParam × List SurfaceParam × Name × Option (Name × SurfaceExpr) × SuffixRecBranches) :=
  -- Two matches in place of one on `d.body`, to look through position marks.
  match d.body.map SurfaceExpr.unmark with
  | some (.matchExpr sc m? brs) =>
      match sc.unmark with
      | .var sn none =>
      let allParams := d.params.map (·.name)
      let fullExp := (d.params.filter fun p => p.mode == .explicit).map (·.name)
      if !distinctNames allParams || allParams.any (nameEq · d.name) || surfaceMotiveVarFree sn m? then
        none
      else
        match splitSuffixRecParams d.params sn with
        | none => none
        | some (preParams, sufParams) =>
            let motiveClashes := match m? with
              | some (mx, _) => sufParams.any (fun q => nameEq mx q.name)
              | none => false
            if motiveClashes then none
            else
              let preAll := preParams.map (·.name)
              let preExp := (preParams.filter fun p => p.mode == .explicit).map (·.name)
              let sufDep := sufParams.any (fun q => surfaceVarFree sn q.ty)
              match brs with
              | [(.pZero, z), (.pSucc k, s)] =>
                  let isRec := surfaceVarFree d.name z || surfaceVarFree d.name s
                  if isRec && (sufDep || hasVaryingSelfCall d.name d.levelParams fullExp allParams preExp preAll sn k s) then
                    some (preParams, sufParams, sn, m?, .nat z k s)
                  else none
              | [(.pNil, z), (.pCons h t, c)] =>
                  let isRec := surfaceVarFree d.name z || surfaceVarFree d.name c
                  if isRec && (sufDep || hasVaryingSelfCall d.name d.levelParams fullExp allParams preExp preAll sn t c) then
                    some (preParams, sufParams, sn, m?, .list z h t c)
                  else none
              | _ => none
      | _ => none
  | _ => none

/-- Elaborate a root structurally recursive `Nat`/`List` `match` with trailing explicit parameters
    `sufParams` generalized into the recursor motive (`D15`, issue #5). Returns `none` when the
    scrutinee type does not match the `Nat`/`List` patterns so normal elaboration reports `.badMatch`. -/
private def elabGeneralizedRootMatch (astFuel : Nat) (envTy : ElabEnv) (d : SurfaceDecl)
    (preParams sufParams : List SurfaceParam) (sufTys : List (BinderMode × Name × ETm))
    (lctxPre : List LocalEntry) (retTy' : ETm) (st2 : ElabState)
    (sn : Name) (m? : Option (Name × SurfaceExpr)) (kind : SuffixRecBranches) :
    Except SurfaceElabErr (Option (ElabState × ETm)) := do
  let preAll := preParams.map (·.name)
  let preExp := (preParams.filter fun p => p.mode == .explicit).map (·.name)
  let allParamNames := d.params.map (·.name)
  let sufNames := sufParams.map (·.name)
  let envPre : ElabEnv :=
    { envTy with explicitParams := preExp, allParams := preAll, atBodyRoot := false }
  let some (snIdx, snEntry) := lookupLocalIdx sn lctxPre | return none
  let sc' : ETm := .lvar snIdx
  let scTyW ← envPre.whnf st2 lctxPre (snEntry.ty.tshift 0 (snIdx + 1))
  let generalizedRetTy := sufTys.foldr (fun (bm, qx, qA) acc => .pi bm qx qA acc) retTy'
  let elabMotive (_ : Unit) : Except SurfaceElabErr (ElabState × Name × ETm) :=
    match m? with
    | none =>
        let mNm := pickFreshGenName freshMotiveName lctxPre envPre.globals (d.name :: sufNames)
        .ok (st2, mNm, generalizedRetTy.abstractVar 0 snIdx)
    | some (mx, mE) => do
        let rec buildMotiveCtx (j : Nat) (ctx : List LocalEntry) :
            List (BinderMode × Name × ETm) → List (BinderMode × Name × ETm) × List LocalEntry
          | [] => ([], ctx)
          | (bm, qx, qA) :: rest =>
              let qA' := qA.abstractVar j snIdx
              let (rest', ctx') := buildMotiveCtx (j + 1) ({ name := qx, ty := qA' } :: ctx) rest
              ((bm, qx, qA') :: rest', ctx')
        let (sufTys', motiveCtx) := buildMotiveCtx 0 ({ name := mx, ty := scTyW } :: lctxPre) sufTys
        let (stM, CInner) ← elabSurfaceType astFuel envPre [] [] motiveCtx st2 mE
        let C := sufTys'.foldr (fun (bm, qx, qA') acc => .pi bm qx qA' acc) CInner
        .ok (stM, mx, C)
  let elabSuffixLams (envB : ElabEnv) (branchBody : SurfaceExpr) (st0 : ElabState)
      (ctx0 : List LocalEntry) (exp0 : ETm) (scrutBind? : Option (Name × ETm × ETm)) :
      Except SurfaceElabErr (ElabState × ETm) :=
    let rec go (st0 : ElabState) (ctx0 : List LocalEntry) (exp0 : ETm)
        (scrutBind? : Option (Name × ETm × ETm)) : List Name → Except SurfaceElabErr (ElabState × ETm)
      | [] =>
          match scrutBind? with
          | some (sn', snTy', val') => do
              let (stB, e0, _) ← elabSurfaceTerm astFuel envB [] []
                ({ name := sn', ty := snTy', val? := some val' } :: ctx0) st0 branchBody (some (exp0.tshift 0 1))
              .ok (stB, e0.tsubst1 0 val')
          | none => do
              let (stB, e0, _) ← elabSurfaceTerm astFuel envB [] [] ctx0 st0 branchBody (some exp0)
              .ok (stB, e0)
      | qx :: qxs => do
          match ← envB.whnf st0 ctx0 exp0 with
          | .pi _ _ qA qB => do
              let scrutShift? := scrutBind?.map fun (sn', snTy', val') =>
                (sn', snTy'.tshift 0 1, val'.tshift 0 1)
              let (st1, inner) ← go st0 ({ name := qx, ty := qA } :: ctx0) qB scrutShift? qxs
              .ok (st1, .lam qx qA inner)
          | _ => .error (.expectedPi envTy.mod d.name d.span)
    go st0 ctx0 exp0 scrutBind? sufNames
  match scTyW, kind with
  | .leaf .nat, .nat z k s => do
      let (stM, mVar, C) ← elabMotive ()
      if let some p := ([k]).find? (fun p => nameEq p d.name || (allParamNames.any (nameEq · p) && !nameEq p sn)) then
        throw (.nonStructuralRec envTy.mod d.name d.span (.patternShadowsParam p))
      if !scrutBindersOk sn [k] s then
        throw (.scrutNeedsNamedBinders envTy.mod d.name d.span sn)
      let rName := pickFreshGenName freshIhName lctxPre envPre.globals (d.name :: k :: allParamNames)
      let (st3, z') ← elabSuffixLams envPre z stM lctxPre (C.tsubst1 0 (.leaf .zero))
        (some (sn, .leaf .nat, .leaf .zero))
      let stepCtx : List LocalEntry :=
        { name := rName, ty := C, recHyp := true } :: { name := k, ty := .leaf .nat } :: lctxPre
      let envRec : ElabEnv := { envPre with activeRec? := some ⟨sn, k, rName⟩ }
      let stepExp := (C.tshift 1 2).tsubst1 0 (.unOp .succ (.lvar 1))
      let scrutStep? := if nameEq k sn then none else some (sn, .leaf .nat, .unOp .succ (.lvar 1))
      let (st4, s') ← elabSuffixLams envRec s st3 stepCtx stepExp scrutStep?
      let (st5, tm', _) ←
        finishElab envPre 0 [] lctxPre st4 (.natRec mVar C z' k rName s' sc')
          (C.tsubst1 0 sc') (some generalizedRetTy)
      .ok (some (st5, tm'))
  | .unOp .list A, .list z h t c => do
      let (stM, mVar, C) ← elabMotive ()
      if let some p := ([h, t]).find? (fun p => nameEq p d.name || (allParamNames.any (nameEq · p) && !nameEq p sn)) then
        throw (.nonStructuralRec envTy.mod d.name d.span (.patternShadowsParam p))
      if !scrutBindersOk sn [h, t] c then
        throw (.scrutNeedsNamedBinders envTy.mod d.name d.span sn)
      let rName := pickFreshGenName freshIhName lctxPre envPre.globals (d.name :: h :: t :: allParamNames)
      let (st3, z') ← elabSuffixLams envPre z stM lctxPre (C.tsubst1 0 (.leaf .nil))
        (some (sn, .unOp .list A, .leaf .nil))
      let stepCtx : List LocalEntry :=
        { name := rName, ty := C.tshift 1 1, recHyp := true } ::
        { name := t, ty := .unOp .list (A.tshift 0 1) } ::
        { name := h, ty := A } :: lctxPre
      let envRec : ElabEnv := { envPre with activeRec? := some ⟨sn, t, rName⟩ }
      let stepExp := (C.tshift 1 3).tsubst1 0 (.binOp .cons (.lvar 2) (.lvar 1))
      let scrutStep? :=
        if nameEq h sn || nameEq t sn then none
        else some (sn, .unOp .list (A.tshift 0 3), .binOp .cons (.lvar 2) (.lvar 1))
      let (st4, c') ← elabSuffixLams envRec c st3 stepCtx stepExp scrutStep?
      let (st5, tm', _) ←
        finishElab envPre 0 [] lctxPre st4 (.listRec mVar C z' h t rName c' sc')
          (C.tsubst1 0 sc') (some generalizedRetTy)
      .ok (some (st5, tm'))
  | _, _ => .ok none

/-- Elaborate a declaration's body against its elaborated parameters, shared by batch elaboration
    (`elabSurfaceDeclCore`) and the goal pass (`inspectSurfaceDeclGoalsCore`) so that both accept the same
    recursion (issue #375). A root recursive `Nat`/`List` `match` that `detectSuffixRec?` selects is
    elaborated by `elabGeneralizedRootMatch`; every other body by `elabSurfaceTerm`. Returns the state, the
    body (`none` for a postulate), and the parameter types to wrap the body in as lambdas: only the
    prefix parameters on the generalized path, whose body already binds the suffix parameters. -/
def elabSurfaceDeclBody (astFuel : Nat) (envTy env : ElabEnv) (d : SurfaceDecl)
    (paramTys : List (BinderMode × Name × ETm)) (lctx : List LocalEntry) (retTy' : ETm)
    (st2 : ElabState) :
    Except SurfaceElabErr (ElabState × Option ETm × List (BinderMode × Name × ETm)) :=
  match d.body with
  | none => .ok (st2, none, paramTys)
  | some b =>
      if d.kind == .defDecl && b.isByTactics then
        .error (.tacticInTransparentDef envTy.mod d.name d.span)
      else do
        let envTy := { envTy with transparentBody := d.kind == .defDecl }
        let env := { env with transparentBody := d.kind == .defDecl }
        let genRes ←
          match detectSuffixRec? d with
          | some (preParams, sufParams, sn, m?, kind) =>
              let preTys := paramTys.take preParams.length
              let sufTys := paramTys.drop preParams.length
              let lctxPre := lctx.drop sufParams.length
              match ← elabGeneralizedRootMatch astFuel envTy d preParams sufParams sufTys lctxPre retTy' st2 sn m? kind with
              | some (stG, bG) => .ok (some (stG, bG, preTys))
              | none => .ok none
          | none => .ok none
        match genRes with
        | some (stG, bG, preTys) => .ok (stG, some bG, preTys)
        | none => do
            let (stB, b', _) ← elabSurfaceTerm astFuel env [] [] lctx st2 b (some retTy')
            .ok (stB, some b', paramTys)

/-- When an import exports the declaration's own name, a generic non-structural-recursion error
    names the import's qualified form, since inside the declaration the unqualified name means the
    declaration itself (issue #230). -/
def hintOwnNameImport (mod : ModName) (impSpecs : List SurfaceImportSpec) (globals : List GlobalInfo)
    (d : SurfaceDecl) : SurfaceElabErr → SurfaceElabErr
  | .nonStructuralRec m dn sp .notPredecessor =>
      match (lookupGlobalUnqualSpecs globals mod impSpecs d.name).hit? with
      | some g => .nonStructuralRec m dn sp (.ownNameIsImported g.mod)
      | none => .nonStructuralRec m dn sp .notPredecessor
  | e => e

/-- A declaration elaborated up to its last drain: the drained state, the declaration's type as a
    `Pi` over its parameters, and its body wrapped in lambdas (`none` for a postulate), neither
    zonked yet. -/
structure SurfaceDeclElab where
  st : ElabState
  fullTy : ETm
  body? : Option ETm

/-- The steps batch elaboration (`elabSurfaceDeclCore`) and the goal pass (`inspectSurfaceDeclGoalsCore`)
    share, defined once so that a step added to one is not missing from the other (issues #375,
    #414): the fuel and level-parameter checks, the parameters and return type, the instance
    declaration's shape, the body (`elabSurfaceDeclBody`), the instance-slot round and the drains. The
    two differ only in `allowHoles` and in what they do with the result. -/
def elabSurfaceDeclDrained (fuel : Nat) (mod : ModName) (impSpecs : List SurfaceImportSpec)
    (globals : List GlobalInfo) (d : SurfaceDecl) (allowHoles eager : Bool) (annotate : Bool := false) :
    Except SurfaceElabErr SurfaceDeclElab := do
  if fuel == 0 then
    .error (.outOfFuel mod d.name d.span)
  else do
    checkDistinctLvlParams mod d.name d.span d.levelParams
    let impMods := impSpecs.map (·.mod)
    let astFuel := fuel + 512
    let expParams := (d.params.filter fun p => p.mode == .explicit).map (·.name)
    let allParams := d.params.map (·.name)
    -- The specs go in with their spans erased. Elaboration reads them only through
    -- `lookupGlobalUnqualSpecs`, which ignores spans (`resolveVisibleUnqual_eraseSpan`), so no
    -- result changes; a successful elaboration then depends on the specs only up to spans, which
    -- the LSP server's warm-path completeness uses (`elabSurfaceDecl_specs_congr`, issue #416).
    let envTy : ElabEnv :=
      { fuel := fuel, mod := mod, impMods := impMods, impSpecs := impSpecs.map SurfaceImportSpec.eraseSpan,
        decl := d.name, span := d.span,
        levelParams := d.levelParams, globals := globals,
        explicitParams := [], allParams := [], atBodyRoot := false, activeRec? := none }
    let env : ElabEnv :=
      { envTy with explicitParams := expParams, allParams := allParams, atBodyRoot := true }
    let initSt : ElabState := { allowHoles := allowHoles, eagerSameHead := eager, annotate := annotate }
    let (paramTys, lctx, st1) ← elabParams astFuel envTy d.params [] initSt
    let (st2, retTy') ← elabSurfaceType astFuel envTy [] [] lctx st1 d.retTy
    checkInstanceDeclShape envTy d lctx st2 retTy'
    let (st3, bodyETm?, bodyLamTys) ← elabSurfaceDeclBody astFuel envTy env d paramTys lctx retTy' st2
    let drain := drainPostponed fuel fuel mod d.name d.span d.levelParams globals mod impMods
    -- Instance slots (ADR-19) are filled once the body's constraints are drained; a declaration
    -- without one takes the path it took before them.
    let st3i ← if st3.instSlots.isEmpty then .ok st3
      else resolveInstSlots envTy drain (st3.instSlots.length + 1) (← drain st3)
    let st4a ← describeMetaIn st3i true (drain st3i)
    let st4b := defaultReifiedBaseLvls st4a
    let st4 ← describeMetaIn st4b true (drain st4b)
    .ok { st := st4,
          fullTy := paramTys.foldr (fun (m, x, A) acc => .pi m x A acc) retTy',
          body? := bodyETm?.map fun b' => bodyLamTys.foldr (fun (_, x, A) acc => .lam x A acc) b' }

/-- The `GlobalInfo` entry of a declaration from its zonked type and body; only a transparent
    `def` exposes its body. -/
def surfaceDeclGlobalInfo (mod : ModName) (impSpecs : List SurfaceImportSpec) (globals : List GlobalInfo)
    (d : SurfaceDecl) (fullTyZ : ETm) (bodyZ? : Option ETm) : GlobalInfo :=
  let impMods := impSpecs.map (·.mod)
  { mod := mod, name := d.name, levelParams := d.levelParams,
    ty := qualifyGlobalRefs globals mod impMods fullTyZ,
    modes := declModes d,
    body? := if d.kind == .defDecl then bodyZ?.map (qualifyGlobalRefs globals mod impMods) else none,
    structMeta? := d.structMeta?.map (resolveStructMetaParentsSpecs (globalsToMetaEnv globals) mod impSpecs),
    isInstance := d.isInstance }

/-- The canonical core `CoreDecl` and the `GlobalInfo` entry of an elaborated declaration, and whether
    the kernel will refuse it for a term whose type cannot be inferred
    (`ETm.hasUninferableElim`). -/
def emitSurfaceDecl (fuel : Nat) (mod : ModName) (impSpecs : List SurfaceImportSpec) (globals : List GlobalInfo)
    (d : SurfaceDecl) (r : SurfaceDeclElab) : Except SurfaceElabErr ((CoreDecl × GlobalInfo) × Bool) := do
  let impMods := impSpecs.map (·.mod)
  let fullTyZ ← (zonk fuel r.st r.fullTy).toExcept mod d.name d.span
  let fullTyEmit ← (unfoldHiddenGlobals fuel globals mod impMods fullTyZ).toExcept mod d.name d.span
  let fullTyS ← fullTyEmit.toCore mod d.name d.span r.st
  let (bodyS?, bodyZ?, bodyRefused) ←
    match r.body? with
    | none => .ok (none, none, false)
    | some fullB => do
        let fullBZ ← (zonk fuel r.st fullB).toExcept mod d.name d.span
        let fullBEmit ← (unfoldHiddenGlobals fuel globals mod impMods fullBZ).toExcept mod d.name d.span
        let fullBS ← fullBEmit.toCore mod d.name d.span r.st
        .ok (some fullBS, some fullBZ, fullBEmit.hasUninferableElim)
  let sdecl : CoreDecl :=
    { span := d.span, kind := d.kind, name := d.name, levelParams := d.levelParams,
      ty := fullTyS, body := bodyS? }
  .ok ((sdecl, surfaceDeclGlobalInfo mod impSpecs globals d fullTyZ bodyZ?),
    fullTyEmit.hasUninferableElim || bodyRefused)

/-- Elaborate one `SurfaceDecl` into canonical core `CoreDecl` + updated `GlobalInfo` entry
    (`elabSurfaceDecl` adds the import hint).

    When the result has a term that the kernel would refuse to infer, elaborate again with
    `ElabState.annotate` set, and take that result if it has none (issue #473). The first result
    stands for every other declaration, so nothing the kernel accepts is elaborated differently.
    It also stands when the second elaboration fails, except that `.outOfFuel` is reported as it
    is. -/
def elabSurfaceDeclCore (fuel : Nat) (mod : ModName) (impSpecs : List SurfaceImportSpec) (globals : List GlobalInfo)
    (d : SurfaceDecl) (eager : Bool := false) : Except SurfaceElabErr (CoreDecl × GlobalInfo) := do
  let run (annotate : Bool) : Except SurfaceElabErr ((CoreDecl × GlobalInfo) × Bool) := do
    let r ← elabSurfaceDeclDrained fuel mod impSpecs globals d false eager annotate
    describeMetaIn r.st true (emitSurfaceDecl fuel mod impSpecs globals d r)
  let (plain, refused) ← run false
  if !refused then .ok plain
  else
    match run true with
    | .ok (annotated, false) => .ok annotated
    | .error (.outOfFuel m n sp) => .error (.outOfFuel m n sp)
    | _ => .ok plain

/-- Elaborate with the first-order approximation deferred (Issue #12); if that fails, elaborate again with
    the guess made at once, as before #12 (`ElabState.eagerSameHead`). A declaration that the eager
    rule elaborates therefore never fails to elaborate for the deferral; the first error is reported
    when both fail, and `.outOfFuel` is reported as it is. Only elaboration errors are seen: the
    kernel checks the emitted core later, so a deferred guess that the kernel rejects is not
    retried. -/
def elabWithSameHeadFallback {α : Type} (run : Bool → Except SurfaceElabErr α) : Except SurfaceElabErr α :=
  match run false with
  | .ok r => .ok r
  | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
  | .error e =>
      match run true with
      | .ok r => .ok r
      | .error _ => .error e

/-- `e` with `f` applied to the span it carries (every `SurfaceElabErr` carries exactly one). -/
def SurfaceElabErr.mapSpan (f : Span → Span) : SurfaceElabErr → SurfaceElabErr
  | .outOfFuel a0 a1 sp => .outOfFuel a0 a1 (f sp)
  | .unsolvedHole a0 a1 sp a3 => .unsolvedHole a0 a1 (f sp) a3
  | .unsolvedMeta a0 a1 sp a3 => .unsolvedMeta a0 a1 (f sp) a3
  | .unsolvedLvlMeta a0 a1 sp a3 => .unsolvedLvlMeta a0 a1 (f sp) a3
  | .unknownLevelVar a0 a1 sp a3 => .unknownLevelVar a0 a1 (f sp) a3
  | .duplicateLevelParam a0 a1 sp a3 => .duplicateLevelParam a0 a1 (f sp) a3
  | .levelArityMismatch a0 a1 sp a3 a4 a5 => .levelArityMismatch a0 a1 (f sp) a3 a4 a5
  | .metaScopeEscape a0 a1 sp a3 => .metaScopeEscape a0 a1 (f sp) a3
  | .metaFaceEscape a0 a1 sp a3 => .metaFaceEscape a0 a1 (f sp) a3
  | .nameCapture a0 a1 sp a3 => .nameCapture a0 a1 (f sp) a3
  | .tacticInTransparentDef a0 a1 sp => .tacticInTransparentDef a0 a1 (f sp)
  | .unknownName a0 a1 sp a3 => .unknownName a0 a1 (f sp) a3
  | .unknownQualName a0 a1 sp a3 a4 => .unknownQualName a0 a1 (f sp) a3 a4
  | .unknownImportName a0 sp a2 a3 => .unknownImportName a0 (f sp) a2 a3
  | .ambiguousName a0 a1 sp a3 => .ambiguousName a0 a1 (f sp) a3
  | .unknownDim a0 a1 sp a3 => .unknownDim a0 a1 (f sp) a3
  | .expectedPi a0 a1 sp => .expectedPi a0 a1 (f sp)
  | .expectedSigma a0 a1 sp => .expectedSigma a0 a1 (f sp)
  | .expectedPath a0 a1 sp => .expectedPath a0 a1 (f sp)
  | .expectedSum a0 a1 sp => .expectedSum a0 a1 (f sp)
  | .expectedList a0 a1 sp => .expectedList a0 a1 (f sp)
  | .expectedSusp a0 a1 sp => .expectedSusp a0 a1 (f sp)
  | .expectedTrunc a0 a1 sp => .expectedTrunc a0 a1 (f sp)
  | .expectedId a0 a1 sp => .expectedId a0 a1 (f sp)
  | .expectedQuot a0 a1 sp => .expectedQuot a0 a1 (f sp)
  | .expectedPushout a0 a1 sp => .expectedPushout a0 a1 (f sp)
  | .expectedStruct a0 a1 sp => .expectedStruct a0 a1 (f sp)
  | .unknownField a0 a1 sp a3 a4 => .unknownField a0 a1 (f sp) a3 a4
  | .ambiguousField a0 a1 sp a3 a4 => .ambiguousField a0 a1 (f sp) a3 a4
  | .expectedType a0 a1 sp => .expectedType a0 a1 (f sp)
  | .expectedUniverse a0 a1 sp => .expectedUniverse a0 a1 (f sp)
  | .cannotInfer a0 a1 sp => .cannotInfer a0 a1 (f sp)
  | .badMatch a0 a1 sp => .badMatch a0 a1 (f sp)
  | .nonStructuralRec a0 a1 sp a3 => .nonStructuralRec a0 a1 (f sp) a3
  | .scrutNeedsNamedBinders a0 a1 sp a3 => .scrutNeedsNamedBinders a0 a1 (f sp) a3
  | .tacticFailed a0 a1 sp a3 a4 => .tacticFailed a0 a1 (f sp) a3 a4
  | .rewriteMotiveIllTyped a0 a1 sp => .rewriteMotiveIllTyped a0 a1 (f sp)
  | .instanceNotFound a0 a1 sp a3 => .instanceNotFound a0 a1 (f sp) a3
  | .instanceAmbiguous a0 a1 sp a3 a4 => .instanceAmbiguous a0 a1 (f sp) a3 a4
  | .ambiguousMethod a0 a1 sp a3 a4 => .ambiguousMethod a0 a1 (f sp) a3 a4
  | .instBinderNotClass a0 a1 sp a3 => .instBinderNotClass a0 a1 (f sp) a3
  | .misplacedInstArg a0 a1 sp => .misplacedInstArg a0 a1 (f sp)
  | .instanceNotHypothesis a0 a1 sp a3 a4 => .instanceNotHypothesis a0 a1 (f sp) a3 a4
  | .instanceDeclShape a0 a1 sp => .instanceDeclShape a0 a1 (f sp)
  | .ringFailed a0 a1 sp a3 a4 => .ringFailed a0 a1 (f sp) a3 a4
  | .linarithFailed a0 a1 sp a3 a4 => .linarithFailed a0 a1 (f sp) a3 a4

/-- The error `e` of elaborating `d`, with the position of the expression it is about, or `e` itself.

    The declaration is elaborated once more, from its copy with positions marked
    (`SurfaceDecl.located`). Only a declaration with an error pays for positions this way, as only a
    file with a syntax error pays for good messages in Python's parser. The marks do not change
    what the elaborator does, so the second run fails like the first; if it does not, `e` stands. -/
def locateElabErr {α : Type} (d : SurfaceDecl) (run : SurfaceDecl → Except SurfaceElabErr α)
    (e : SurfaceElabErr) : SurfaceElabErr :=
  match d.located () with
  | none => e
  | some l =>
      -- A declaration whose body was dropped (`statementsOf`) is run without it again.
      let body := if d.body.isSome then l.body else none
      match run { d with params := l.params, retTy := l.retTy, body, located := fun _ => none } with
      | .error e' => if e'.ctorIdx == e.ctorIdx then e' else e
      | .ok _ => e

/-- Elaborate one `SurfaceDecl` into canonical core `CoreDecl` + updated `GlobalInfo` entry.

    Elaboration runs on `d.eraseSpan`, and `d.span` is then put back into the `CoreDecl` and into
    every error carrying the erased span `⟨0, 0⟩`. The declaration's span reaches only error and
    goal records, so errors are as before (parsed spans start at line 1, so `⟨0, 0⟩` is no parsed
    span), and a successful result depends on `d` only up to its span by construction. The LSP
    server's warm path relies on that when it reuses a declaration that moved
    (`elabSurfaceDecl_respan`, issue #439). -/
def elabSurfaceDecl (fuel : Nat) (mod : ModName) (impSpecs : List SurfaceImportSpec) (globals : List GlobalInfo)
    (d : SurfaceDecl) : Except SurfaceElabErr (CoreDecl × GlobalInfo) :=
  match elabWithSameHeadFallback (fun eager => elabSurfaceDeclCore fuel mod impSpecs globals d.eraseSpan eager) with
  | .ok (sd, gi) => .ok ({ sd with span := d.span }, gi)
  | .error e =>
      .error (hintOwnNameImport mod impSpecs globals d
        (locateElabErr d (fun d' => elabSurfaceDeclCore fuel mod impSpecs globals d')
          (e.mapSpan fun sp => if sp = ⟨0, 0⟩ then d.span else sp)))

def elabSurfaceDecls (fuel : Nat) (mod : ModName) (impSpecs : List SurfaceImportSpec) :
    List GlobalInfo → List SurfaceDecl → Except SurfaceElabErr (List CoreDecl × List GlobalInfo)
  | globals, [] => .ok ([], globals)
  | globals, d :: ds => do
      let (sd, gi) ← elabSurfaceDecl fuel mod impSpecs globals d
      let (more, globals') ← elabSurfaceDecls fuel mod impSpecs (gi :: globals) ds
      .ok (sd :: more, globals')

def elabSurfaceModule (fuel : Nat) (globals : List GlobalInfo) (m : SurfaceModule) :
    Except SurfaceElabErr (CoreModule × List GlobalInfo) := do
  let impSpecs := m.effectiveImportSpecs
  checkImportSpecNames m.name globals impSpecs
  let (sdecls, globals') ← elabSurfaceDecls fuel m.name impSpecs globals m.decls
  .ok ({ name := m.name, imports := m.imports, decls := sdecls }, globals')

/-! ### What a module sees

A module is elaborated against the modules it imports, directly or not, and no others. What it
elaborates to then depends only on its source and its imports, and not on which other modules the
run has loaded. Without this, `lookupGlobalForLet` and `peelWhnfType?`, which search every global
they are given, let an unrelated module change how a `let` was translated. -/

/-- One elaborated module, as its importers see it. Blocks are kept newest first, and a block's
    position is the number of blocks before it. -/
structure ElabBlock where
  name : ModName
  /-- The positions of the modules it imports, directly or not, latest first. -/
  imports : List Nat
  /-- The entries its declarations add, newest first. -/
  globals : List GlobalInfo

/-- The block of module `n`, with its position. -/
def findBlock (n : ModName) : List ElabBlock → Option (Nat × ElabBlock)
  | [] => none
  | b :: bs => if modNameEq b.name n then some (bs.length, b) else findBlock n bs

/-- The positions of all modules that `imps` reach, latest first. The order is the one in which
    `loadSurfaceModuleGraph` lists them when it starts from a module with these imports, whatever order
    the present run loaded them in. -/
def importClosure (blocks : List ElabBlock) (imps : List ModName) : List Nat :=
  imps.foldl (fun acc i =>
    match findBlock i blocks with
    | some (pos, b) =>
        (pos :: b.imports).foldr (fun n acc => if acc.contains n then acc else n :: acc) acc
    | none => acc) []

/-- The entries of the blocks at `positions`, in that order. -/
def globalsAt (blocks : List ElabBlock) (positions : List Nat) : List GlobalInfo :=
  let n := blocks.length
  positions.flatMap fun pos =>
    if pos < n then
      match blocks[n - 1 - pos]? with
      | some b => b.globals
      | none => []
    else []

/-- The entries of all blocks. This is what the last module of a load sees, because the load
    contains only what that module imports, in the order of `importClosure`. -/
def allGlobals (blocks : List ElabBlock) : List GlobalInfo :=
  blocks.flatMap (·.globals)

/-- Elaborate one module against its imports. -/
def elabSurfaceBlock (fuel : Nat) (blocks : List ElabBlock) (m : SurfaceModule) :
    Except SurfaceElabErr (CoreModule × ElabBlock) := do
  let imports := importClosure blocks (m.imports.map Prod.snd)
  let (sm, globals') ← elabSurfaceModule fuel (globalsAt blocks imports) m
  .ok (sm, { name := m.name, imports, globals := globals'.take m.decls.length })

/-- Elaborate a topologically ordered list of `SurfaceModule`s, the last of which imports all the others,
    into canonical core `CoreModule`s. -/
def elabSurfaceModulesAux (fuel : Nat) :
    List ElabBlock → List SurfaceModule → Except SurfaceElabErr (List CoreModule)
  | _, [] => .ok []
  | blocks, [m] => do
      let (sm, _) ← elabSurfaceModule fuel (allGlobals blocks) m
      .ok [sm]
  | blocks, m :: m' :: ms => do
      let (sm, b) ← elabSurfaceBlock fuel blocks m
      let rest ← elabSurfaceModulesAux fuel (b :: blocks) (m' :: ms)
      .ok (sm :: rest)

def elabSurfaceModules (fuel : Nat) (mods : List SurfaceModule) : Except SurfaceElabErr (List CoreModule) :=
  elabSurfaceModulesAux fuel [] mods

/-- Qualify newly added `GlobalInfo` entries reconstructed from a cached core hint module in
    declaration order so downstream modules can unfold transitive aliases even when cached
    upstream modules used unqualified names (`Issue #50`). -/
private def qualifyHintEntries (curMod : ModName) (impMods : List ModName)
    (baseGlobals : List GlobalInfo) (newEntriesRev : List GlobalInfo) : List GlobalInfo :=
  newEntriesRev.reverse.foldl
    (fun acc gi =>
      let gi' : GlobalInfo :=
        { gi with
          ty := qualifyGlobalRefs acc curMod impMods gi.ty
          body? := gi.body?.map (qualifyGlobalRefs acc curMod impMods) }
      gi' :: acc)
    baseGlobals

/-- Hint-assisted surface-to-core elaboration: whenever `hints m.name = some sm` supplies a
    compatible cached canonical core `CoreModule`, skips `elabSurfaceModule` and reconstructs
    `GlobalInfo` directly from `(m, sm)` (falling back to `elabSurfaceModule` if `strict = false`
    and `sm`'s headers don't match, or passing `sm` straight through to verified `Validate.lean`
    when `strict = true` so tampered hints are surfaced explicitly). -/
def elabSurfaceModulesWithHintsAux (fuel : Nat) (strict : Bool) (hints : ModName → Option CoreModule) :
    List ElabBlock → List SurfaceModule → Except SurfaceElabErr (List CoreModule)
  | _, [] => .ok []
  | blocks, m :: ms => do
      let (sm, b) ←
        match hints m.name with
        | none => elabSurfaceBlock fuel blocks m
        | some sm => do
            let impMods := m.imports.map Prod.snd
            let imports := importClosure blocks impMods
            let globals := globalsAt blocks imports
            match globalInfosOfHint m sm globals with
            | some globalsRaw => do
                checkImportSpecNames m.name globals m.effectiveImportSpecs
                let n := m.decls.length
                let globals' := qualifyHintEntries m.name impMods globals (globalsRaw.take n)
                .ok (sm, { name := m.name, imports, globals := globals'.take n })
            | none =>
                if strict then .ok (sm, { name := m.name, imports, globals := [] })
                else elabSurfaceBlock fuel blocks m
      let rest ← elabSurfaceModulesWithHintsAux fuel strict hints (b :: blocks) ms
      .ok (sm :: rest)

def elabSurfaceModulesWithHints (fuel : Nat) (hints : ModName → Option CoreModule)
    (mods : List SurfaceModule) : Except SurfaceElabErr (List CoreModule) :=
  elabSurfaceModulesWithHintsAux fuel false hints [] mods

def elabSurfaceModulesWithHintsStrict (fuel : Nat) (hints : ModName → Option CoreModule)
    (mods : List SurfaceModule) : Except SurfaceElabErr (List CoreModule) :=
  elabSurfaceModulesWithHintsAux fuel true hints [] mods

/-! ## 4. Goal Inspection Pass for `feijoa check --goals` -/

/-- Elaborate one declaration with `allowHoles := true` to collect all open `?h` holes and
    remaining tactic subgoals with their full `(Ψ, Φ, Γ)` context and zonked target type. -/
def inspectSurfaceDeclGoalsCore (fuel : Nat) (mod : ModName) (impSpecs : List SurfaceImportSpec)
    (globals : List GlobalInfo) (d : SurfaceDecl) (eager : Bool) :
    Except SurfaceElabErr (List DisplayGoal × GlobalInfo) := do
  let r ← elabSurfaceDeclDrained fuel mod impSpecs globals d true eager
  let openOnly := r.st.recordedGoals.reverse.filter fun g =>
    match lookupMeta r.st g.metaId with
    | some m => m.sol.isNone
    | none => true
  let dispGoals := openOnly.map (openGoalToDisplay r.st)
  let fullTyZ ← (zonk fuel r.st r.fullTy).toExcept mod d.name d.span
  let bodyZ? ←
    match r.body? with
    | none => .ok none
    | some fullB => do
        let bz ← (zonk fuel r.st fullB).toExcept mod d.name d.span
        .ok (some bz)
  .ok (dispGoals, surfaceDeclGlobalInfo mod impSpecs globals d fullTyZ bodyZ?)

/-- `inspectSurfaceDeclGoalsCore` with the same eager fallback as `elabSurfaceDecl`. -/
def inspectSurfaceDeclGoals (fuel : Nat) (mod : ModName) (impSpecs : List SurfaceImportSpec)
    (globals : List GlobalInfo) (d : SurfaceDecl) :
    Except SurfaceElabErr (List DisplayGoal × GlobalInfo) :=
  match elabWithSameHeadFallback (inspectSurfaceDeclGoalsCore fuel mod impSpecs globals d) with
  | .ok r => .ok r
  | .error e =>
      .error (locateElabErr d (fun d' => inspectSurfaceDeclGoalsCore fuel mod impSpecs globals d' false) e)

def inspectSurfaceDeclsGoals (fuel : Nat) (mod : ModName) (impSpecs : List SurfaceImportSpec) :
    List GlobalInfo → List SurfaceDecl → Except SurfaceElabErr (List DisplayGoal × List GlobalInfo)
  | globals, [] => .ok ([], globals)
  | globals, d :: ds => do
      let (gs, gi) ← (inspectSurfaceDeclGoals fuel mod impSpecs globals d).mapError
        (hintOwnNameImport mod impSpecs globals d)
      let (more, globals') ← inspectSurfaceDeclsGoals fuel mod impSpecs (gi :: globals) ds
      .ok (gs ++ more, globals')

/-- The goals of one module, and the block that the goal pass makes of it. `elabSurfaceBlock` is the same
    step of batch elaboration. -/
def inspectSurfaceBlockGoals (fuel : Nat) (blocks : List ElabBlock) (m : SurfaceModule) :
    Except SurfaceElabErr (List DisplayGoal × ElabBlock) := do
  let impSpecs := m.effectiveImportSpecs
  let imports := importClosure blocks (m.imports.map Prod.snd)
  let globals := globalsAt blocks imports
  checkImportSpecNames m.name globals impSpecs
  let (gs, globals') ← inspectSurfaceDeclsGoals fuel m.name impSpecs globals m.decls
  .ok (gs, { name := m.name, imports, globals := globals'.take m.decls.length })

def inspectSurfaceModulesGoalsAux (fuel : Nat) :
    List ElabBlock → List SurfaceModule → Except SurfaceElabErr (List DisplayGoal)
  | _, [] => .ok []
  | blocks, m :: ms => do
      let (gs, b) ← inspectSurfaceBlockGoals fuel blocks m
      let rest ← inspectSurfaceModulesGoalsAux fuel (b :: blocks) ms
      .ok (gs ++ rest)

def inspectSurfaceModulesGoals (fuel : Nat) (mods : List SurfaceModule) : Except SurfaceElabErr (List DisplayGoal) :=
  inspectSurfaceModulesGoalsAux fuel [] mods

end Feijoa.Frontend.Surface
