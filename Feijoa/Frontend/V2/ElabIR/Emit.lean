import Feijoa.Frontend.V2.ElabIR.Zonk

/-!
# `V2` Elaboration IR `ETm ↔ SExpr` Conversion (`Feijoa.Frontend.V2.ElabIR.Emit`)

Capture-avoiding `ETm → SExpr` emission (rejecting unsolved metavariables), display conversion,
and `SExpr → ETm` global signature import (`sexprToETm`, `collectV2GlobalInfos`, `globalInfosOfHint`).
-/

namespace Feijoa.Frontend.V2

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Frontend

/-! ## 6. Canonical `ETm → SExpr` Emission (Rejecting Any Unsolved Meta) -/

def edimToSDim (dNames : List Name) : EDim → SDim
  | .zero => .zero
  | .one => .one
  | .var i => .var (dNames.getD i ['_', 'd'])

def ecofToSCof (dNames : List Name) : ECof → SCof
  | .eq r s => .eq (edimToSDim dNames r) (edimToSDim dNames s)
  | .or a b => .or (ecofToSCof dNames a) (ecofToSCof dNames b)
  | .and a b => .and (ecofToSCof dNames a) (ecofToSCof dNames b)
  | .all a =>
      let fresh := pickFreshAvoiding freshCofName dNames dNames.length
      .all fresh (ecofToSCof (fresh :: dNames) a)

def eleafToSExpr (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span) (st : ElabState) :
    ELeaf → Except V2ElabErr SExpr
  | .empty => .ok .empty | .unit => .ok .unit | .bool => .ok .bool | .nat => .ok .nat | .s1 => .ok .s1
  | .u l => do return .u (← (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp)
  | .cEmpty l => do return .cEmpty (← (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp)
  | .cUnit l => do return .cUnit (← (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp)
  | .cBool l => do return .cBool (← (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp)
  | .cNat l => do return .cNat (← (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp)
  | .cS1 l => do return .cS1 (← (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp)
  | .cU l j => do
      let l' ← (zonkLvl fuel st l).toExcept mod decl sp
      let j' ← (zonkLvl fuel st j).toExcept mod decl sp
      return .cU (← l'.toSLvl mod decl sp) (← j'.toSLvl mod decl sp)
  | .tt => .ok .tt | .true => .ok .true | .false => .ok .false | .zero => .ok .zero
  | .natLit k => .ok (.natLit k)
  | .nil => .ok .nil | .base => .ok .base | .north => .ok .north | .south => .ok .south | .abort => .ok .abort
  | .gvar none nm ls => do
      let sls ← ls.mapM fun l => do (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp
      .ok (.var nm sls)
  | .gvar (some m) nm ls => do
      let sls ← ls.mapM fun l => do (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp
      .ok (.qvar m nm sls)

def eleafToSExprDisplay (st : ElabState) : ELeaf → SExpr
  | .empty => .empty | .unit => .unit | .bool => .bool | .nat => .nat | .s1 => .s1
  | .u l => .u ((zonkLvl 16 st l).getD l).toSLvlDisplay
  | .cEmpty l => .cEmpty ((zonkLvl 16 st l).getD l).toSLvlDisplay
  | .cUnit l => .cUnit ((zonkLvl 16 st l).getD l).toSLvlDisplay
  | .cBool l => .cBool ((zonkLvl 16 st l).getD l).toSLvlDisplay
  | .cNat l => .cNat ((zonkLvl 16 st l).getD l).toSLvlDisplay
  | .cS1 l => .cS1 ((zonkLvl 16 st l).getD l).toSLvlDisplay
  | .cU l j => .cU ((zonkLvl 16 st l).getD l).toSLvlDisplay ((zonkLvl 16 st j).getD j).toSLvlDisplay
  | .tt => .tt | .true => .true | .false => .false | .zero => .zero
  | .natLit k => .natLit k
  | .nil => .nil | .base => .base | .north => .north | .south => .south | .abort => .abort
  | .gvar none nm ls => .var nm (ls.map fun l => ((zonkLvl 16 st l).getD l).toSLvlDisplay)
  | .gvar (some m) nm ls => .qvar m nm (ls.map fun l => ((zonkLvl 16 st l).getD l).toSLvlDisplay)

def eunOpToSExpr : EUnOp → SExpr → SExpr
  | .el, a => .el a | .lift, a => .lift a | .list, a => .list a | .cList, a => .cList a
  | .susp, a => .susp a | .cSusp, a => .cSusp a
  | .trunc, a => .trunc a | .cTrunc, a => .cTrunc a | .inTrunc, a => .inTrunc a
  | .quotIn, a => .quotIn a
  | .inlP, a => .inlP a | .inrP, a => .inrP a
  | .succ, a => .succ a | .inl, a => .inl a | .inr, a => .inr a
  | .fst, a => .fst a | .snd, a => .snd a

def ebinOpToSExpr : EBinOp → SExpr → SExpr → SExpr
  | .sum, a, b => .sum a b | .cSum, a, b => .cSum a b
  | .cons, a, b => .cons a b | .pair, a, b => .pair a b
  | .app, a, b => .app a b | .ann, a, b => .ann a b

/-! ### Emission hygiene (defect `D4`, 2026-11-26 review)

`ETm` refers to binders by de Bruijn index; canonical `V1` `SExpr` refers to them by name and
resolves a name to its **nearest** binder. Zeta-expanded `let`, solved implicit arguments,
generated binder names and inferred motives can all place a reference to an outer binder under
an inner binder of the same name. Printing such a reference by name would silently retarget it,
so emission refuses with `nameCapture` instead of producing a different program. -/

/-- `true` iff the name at de Bruijn position `idx` is also bound at a nearer position. -/
def nameShadowedAt (names : List Name) (idx : Nat) : Bool :=
  (names.take idx).any (fun n => nameEq n (names.getD idx []))

/-- The captured dimension name, if printing `r` by name would resolve to a nearer binder. -/
def edimCaptured (dNames : List Name) : EDim → Option Name
  | .var i => if nameShadowedAt dNames i then some (dNames.getD i []) else none
  | _ => none

/-- The first captured dimension name inside a cofibration (mirrors `ecofToSCof` naming). -/
def ecofCaptured (dNames : List Name) : ECof → Option Name
  | .eq r s =>
      match edimCaptured dNames r with
      | some n => some n
      | none => edimCaptured dNames s
  | .or a b | .and a b =>
      match ecofCaptured dNames a with
      | some n => some n
      | none => ecofCaptured dNames b
  | .all a => ecofCaptured (pickFreshAvoiding freshCofName dNames dNames.length :: dNames) a

/-- Convert a zonked `ETm` to canonical `V1` `SExpr`, reporting the exact metavariable error
    (`metaFaceEscape` / `metaScopeEscape` / `unsolvedMeta` / `unsolvedLvlMeta`) if any meta remains,
    and `nameCapture` if printing a de Bruijn reference by name would resolve to a nearer binder. -/
def etmToSExpr (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span) (st : ElabState)
    (dNames tNames : List Name) (t : ETm) : Except V2ElabErr SExpr :=
  let dimS (dNames : List Name) (r : EDim) : Except V2ElabErr SDim :=
    match edimCaptured dNames r with
    | some nm => .error (.nameCapture mod decl sp nm)
    | none => .ok (edimToSDim dNames r)
  let cofS (dNames : List Name) (φ : ECof) : Except V2ElabErr SCof :=
    match ecofCaptured dNames φ with
    | some nm => .error (.nameCapture mod decl sp nm)
    | none => .ok (ecofToSCof dNames φ)
  let rec go (dNames tNames : List Name) : ETm → Except V2ElabErr SExpr
    | .leaf (.gvar none nm ls) =>
        -- An unqualified global printed under a local binder of the same name would be captured.
        if tNames.any (fun n => nameEq n nm) then .error (.nameCapture mod decl sp nm)
        else eleafToSExpr fuel mod decl sp st (.gvar none nm ls)
    | .leaf l => eleafToSExpr fuel mod decl sp st l
    | .unOp op a => do return eunOpToSExpr op (← go dNames tNames a)
    | .binOp op a b => do return ebinOpToSExpr op (← go dNames tNames a) (← go dNames tNames b)
    | .lvar idx =>
        if nameShadowedAt tNames idx then .error (.nameCapture mod decl sp (tNames.getD idx []))
        else .ok (.var (tNames.getD idx ['_', 'v']))
    | .loop r => do return .loop (← dimS dNames r)
    | .merid a r => do return .merid (← go dNames tNames a) (← dimS dNames r)
    | .squash x y r => do return .squash (← go dNames tNames x) (← go dNames tNames y) (← dimS dNames r)
    | .pi _ x A B => do return .pi x (← go dNames tNames A) (← go dNames (x :: tNames) B)
    | .sigma x A B => do return .sigma x (← go dNames tNames A) (← go dNames (x :: tNames) B)
    | .pathP i A a0 a1 => do
        return .pathP i (← go (i :: dNames) tNames A) (← go dNames tNames a0) (← go dNames tNames a1)
    | .cPi x a b => do return .cPi x (← go dNames tNames a) (← go dNames (x :: tNames) b)
    | .cSigma x a b => do return .cSigma x (← go dNames tNames a) (← go dNames (x :: tNames) b)
    | .cPathP i a a0 a1 => do
        return .cPathP i (← go (i :: dNames) tNames a) (← go dNames tNames a0) (← go dNames tNames a1)
    | .id A a0 a1 => do
        return .id (← go dNames tNames A) (← go dNames tNames a0) (← go dNames tNames a1)
    | .cId a a0 a1 => do
        return .cId (← go dNames tNames a) (← go dNames tNames a0) (← go dNames tNames a1)
    | .idIn φ p => do
        return .idIn (← cofS dNames φ) (← go dNames tNames p)
    | .quot A x y R => do
        return .quot (← go dNames tNames A) x y (← go dNames (y :: x :: tNames) R)
    | .cQuot a x y r => do
        return .cQuot (← go dNames tNames a) x y (← go dNames (y :: x :: tNames) r)
    | .quotEq a0 a1 rel r => do
        return .quotEq (← go dNames tNames a0) (← go dNames tNames a1) (← go dNames tNames rel) (← dimS dNames r)
    | .quotTrunc x y p q r s => do
        return .quotTrunc (← go dNames tNames x) (← go dNames tNames y) (← go dNames tNames p)
          (← go dNames tNames q) (← dimS dNames r) (← dimS dNames s)
    | .pushout A B C f g => do
        return .pushout (← go dNames tNames A) (← go dNames tNames B) (← go dNames tNames C)
          (← go dNames tNames f) (← go dNames tNames g)
    | .cPushout a b c f g => do
        return .cPushout (← go dNames tNames a) (← go dNames tNames b) (← go dNames tNames c)
          (← go dNames tNames f) (← go dNames tNames g)
    | .glueP f g c r => do
        return .glueP (← go dNames tNames f) (← go dNames tNames g) (← go dNames tNames c) (← dimS dNames r)
    | .lam x A b => do return .lam x (← go dNames tNames A) (← go dNames (x :: tNames) b)
    | .plam i b => do return .plam i (← go (i :: dNames) tNames b)
    | .papp p r => do return .papp (← go dNames tNames p) (← dimS dNames r)
    | .split φ a ψ b => do
        return .split (← cofS dNames φ) (← go dNames tNames a) (← cofS dNames ψ) (← go dNames tNames b)
    | .glue φ T e B => do
        return .glue (← cofS dNames φ) (← go dNames tNames T) (← go dNames tNames e) (← go dNames tNames B)
    | .cGlue φ a e b => do
        return .cGlue (← cofS dNames φ) (← go dNames tNames a) (← go dNames tNames e) (← go dNames tNames b)
    | .glueTm φ T e u B a => do
        return .glueTm (← cofS dNames φ) (← go dNames tNames T) (← go dNames tNames e)
          (← go dNames tNames u) (← go dNames tNames B) (← go dNames tNames a)
    | .unglue φ e B g => do
        return .unglue (← cofS dNames φ) (← go dNames tNames e) (← go dNames tNames B) (← go dNames tNames g)
    | .com i A r r' φ j u b => do
        return .com i (← go (i :: dNames) tNames A) (← dimS dNames r) (← dimS dNames r')
          (← cofS dNames φ) j (← go (j :: dNames) tNames u) (← go dNames tNames b)
    | .fhcom A r r' φ j u b => do
        return .fhcom (← go dNames tNames A) (← dimS dNames r) (← dimS dNames r')
          (← cofS dNames φ) j (← go (j :: dNames) tNames u) (← go dNames tNames b)
    | .coe i A r r' b => do
        return .coe i (← go (i :: dNames) tNames A) (← dimS dNames r) (← dimS dNames r') (← go dNames tNames b)
    | .coeSusp i A r r' b => do
        return .coeSusp i (← go (i :: dNames) tNames A) (← dimS dNames r) (← dimS dNames r') (← go dNames tNames b)
    | .coeTrunc i A r r' b => do
        return .coeTrunc i (← go (i :: dNames) tNames A) (← dimS dNames r) (← dimS dNames r') (← go dNames tNames b)
    | .coeId i A a0 a1 r r' b => do
        return .coeId i (← go (i :: dNames) tNames A) (← go (i :: dNames) tNames a0)
          (← go (i :: dNames) tNames a1) (← dimS dNames r) (← dimS dNames r') (← go dNames tNames b)
    | .coeQuot i A x y R r r' b => do
        return .coeQuot i (← go (i :: dNames) tNames A) x y (← go (i :: dNames) (y :: x :: tNames) R)
          (← dimS dNames r) (← dimS dNames r') (← go dNames tNames b)
    | .coePushout i A B C f g r r' b => do
        return .coePushout i (← go (i :: dNames) tNames A) (← go (i :: dNames) tNames B)
          (← go (i :: dNames) tNames C) (← go (i :: dNames) tNames f) (← go (i :: dNames) tNames g)
          (← dimS dNames r) (← dimS dNames r') (← go dNames tNames b)
    | .hcom A r r' φ j u b => do
        return .hcom (← go dNames tNames A) (← dimS dNames r) (← dimS dNames r')
          (← cofS dNames φ) j (← go (j :: dNames) tNames u) (← go dNames tNames b)
    | .emptyRec x C u => do return .emptyRec x (← go dNames (x :: tNames) C) (← go dNames tNames u)
    | .boolRec x C u u0 u1 => do
        return .boolRec x (← go dNames (x :: tNames) C) (← go dNames tNames u)
          (← go dNames tNames u0) (← go dNames tNames u1)
    | .natRec x C z k r s u => do
        return .natRec x (← go dNames (x :: tNames) C) (← go dNames tNames z) k r
          (← go dNames (r :: k :: tNames) s) (← go dNames tNames u)
    | .sumRec x C a u0 b v u => do
        return .sumRec x (← go dNames (x :: tNames) C) a (← go dNames (a :: tNames) u0)
          b (← go dNames (b :: tNames) v) (← go dNames tNames u)
    | .listRec x C z h t' r col xs => do
        return .listRec x (← go dNames (x :: tNames) C) (← go dNames tNames z) h t' r
          (← go dNames (r :: t' :: h :: tNames) col) (← go dNames tNames xs)
    | .s1Rec x C b i l sc => do
        return .s1Rec x (← go dNames (x :: tNames) C) (← go dNames tNames b) i
          (← go (i :: dNames) tNames l) (← go dNames tNames sc)
    | .suspRec x C nT sT a i m sc => do
        return .suspRec x (← go dNames (x :: tNames) C) (← go dNames tNames nT) (← go dNames tNames sT)
          a i (← go (i :: dNames) (a :: tNames) m) (← go dNames tNames sc)
    | .truncRec x C a f sq sc => do
        return .truncRec x (← go dNames (x :: tNames) C) a (← go dNames (a :: tNames) f)
          (← go dNames tNames sq) (← go dNames tNames sc)
    | .idRec y p C A a0 d e => do
        return .idRec y p (← go dNames (p :: y :: tNames) C) (← go dNames tNames A)
          (← go dNames tNames a0) (← go dNames tNames d) (← go dNames tNames e)
    | .quotRec x C a f eq tr sc => do
        return .quotRec x (← go dNames (x :: tNames) C) a (← go dNames (a :: tNames) f)
          (← go dNames tNames eq) (← go dNames tNames tr) (← go dNames tNames sc)
    | .pushoutRec x M a fl b fr cp i fg sc => do
        return .pushoutRec x (← go dNames (x :: tNames) M) a (← go dNames (a :: tNames) fl)
          b (← go dNames (b :: tNames) fr) cp i (← go (i :: dNames) (cp :: tNames) fg)
          (← go dNames tNames sc)
    | .emeta id _ _ =>
        if st.sawFaceBlock then .error (.metaFaceEscape mod decl sp id)
        else if st.sawScopeEscape then .error (.metaScopeEscape mod decl sp id)
        else .error (.unsolvedMeta mod decl sp id)
  go dNames tNames t

/-- Display-only `ETm → SExpr` conversion for `--goals` and diagnostics (prints unsolved metas as `?_<id>`). -/
def etmToSExprDisplay (st : ElabState) (dNames tNames : List Name) (t : ETm) : SExpr :=
  let rec go (dNames tNames : List Name) : ETm → SExpr
    | .leaf l => eleafToSExprDisplay st l
    | .unOp op a => eunOpToSExpr op (go dNames tNames a)
    | .binOp op a b => ebinOpToSExpr op (go dNames tNames a) (go dNames tNames b)
    | .lvar idx => .var (tNames.getD idx ['_', 'v'])
    | .loop r => .loop (edimToSDim dNames r)
    | .merid a r => .merid (go dNames tNames a) (edimToSDim dNames r)
    | .squash x y r => .squash (go dNames tNames x) (go dNames tNames y) (edimToSDim dNames r)
    | .pi _ x A B => .pi x (go dNames tNames A) (go dNames (x :: tNames) B)
    | .sigma x A B => .sigma x (go dNames tNames A) (go dNames (x :: tNames) B)
    | .pathP i A a0 a1 => .pathP i (go (i :: dNames) tNames A) (go dNames tNames a0) (go dNames tNames a1)
    | .cPi x a b => .cPi x (go dNames tNames a) (go dNames (x :: tNames) b)
    | .cSigma x a b => .cSigma x (go dNames tNames a) (go dNames (x :: tNames) b)
    | .cPathP i a a0 a1 => .cPathP i (go (i :: dNames) tNames a) (go dNames tNames a0) (go dNames tNames a1)
    | .id A a0 a1 => .id (go dNames tNames A) (go dNames tNames a0) (go dNames tNames a1)
    | .cId a a0 a1 => .cId (go dNames tNames a) (go dNames tNames a0) (go dNames tNames a1)
    | .idIn φ p => .idIn (ecofToSCof dNames φ) (go dNames tNames p)
    | .quot A x y R => .quot (go dNames tNames A) x y (go dNames (y :: x :: tNames) R)
    | .cQuot a x y r => .cQuot (go dNames tNames a) x y (go dNames (y :: x :: tNames) r)
    | .quotEq a0 a1 rel r =>
        .quotEq (go dNames tNames a0) (go dNames tNames a1) (go dNames tNames rel) (edimToSDim dNames r)
    | .quotTrunc x y p q r s =>
        .quotTrunc (go dNames tNames x) (go dNames tNames y) (go dNames tNames p) (go dNames tNames q)
          (edimToSDim dNames r) (edimToSDim dNames s)
    | .pushout A B C f g =>
        .pushout (go dNames tNames A) (go dNames tNames B) (go dNames tNames C)
          (go dNames tNames f) (go dNames tNames g)
    | .cPushout a b c f g =>
        .cPushout (go dNames tNames a) (go dNames tNames b) (go dNames tNames c)
          (go dNames tNames f) (go dNames tNames g)
    | .glueP f g c r =>
        .glueP (go dNames tNames f) (go dNames tNames g) (go dNames tNames c) (edimToSDim dNames r)
    | .lam x A b => .lam x (go dNames tNames A) (go dNames (x :: tNames) b)
    | .plam i b => .plam i (go (i :: dNames) tNames b)
    | .papp p r => .papp (go dNames tNames p) (edimToSDim dNames r)
    | .split φ a ψ b => .split (ecofToSCof dNames φ) (go dNames tNames a) (ecofToSCof dNames ψ) (go dNames tNames b)
    | .glue φ T e B => .glue (ecofToSCof dNames φ) (go dNames tNames T) (go dNames tNames e) (go dNames tNames B)
    | .cGlue φ a e b => .cGlue (ecofToSCof dNames φ) (go dNames tNames a) (go dNames tNames e) (go dNames tNames b)
    | .glueTm φ T e u B a =>
        .glueTm (ecofToSCof dNames φ) (go dNames tNames T) (go dNames tNames e)
          (go dNames tNames u) (go dNames tNames B) (go dNames tNames a)
    | .unglue φ e B g => .unglue (ecofToSCof dNames φ) (go dNames tNames e) (go dNames tNames B) (go dNames tNames g)
    | .com i A r r' φ j u b =>
        .com i (go (i :: dNames) tNames A) (edimToSDim dNames r) (edimToSDim dNames r')
          (ecofToSCof dNames φ) j (go (j :: dNames) tNames u) (go dNames tNames b)
    | .fhcom A r r' φ j u b =>
        .fhcom (go dNames tNames A) (edimToSDim dNames r) (edimToSDim dNames r')
          (ecofToSCof dNames φ) j (go (j :: dNames) tNames u) (go dNames tNames b)
    | .coe i A r r' b =>
        .coe i (go (i :: dNames) tNames A) (edimToSDim dNames r) (edimToSDim dNames r') (go dNames tNames b)
    | .coeSusp i A r r' b =>
        .coeSusp i (go (i :: dNames) tNames A) (edimToSDim dNames r) (edimToSDim dNames r') (go dNames tNames b)
    | .coeTrunc i A r r' b =>
        .coeTrunc i (go (i :: dNames) tNames A) (edimToSDim dNames r) (edimToSDim dNames r') (go dNames tNames b)
    | .coeId i A a0 a1 r r' b =>
        .coeId i (go (i :: dNames) tNames A) (go (i :: dNames) tNames a0) (go (i :: dNames) tNames a1)
          (edimToSDim dNames r) (edimToSDim dNames r') (go dNames tNames b)
    | .coeQuot i A x y R r r' b =>
        .coeQuot i (go (i :: dNames) tNames A) x y (go (i :: dNames) (y :: x :: tNames) R)
          (edimToSDim dNames r) (edimToSDim dNames r') (go dNames tNames b)
    | .coePushout i A B C f g r r' b =>
        .coePushout i (go (i :: dNames) tNames A) (go (i :: dNames) tNames B) (go (i :: dNames) tNames C)
          (go (i :: dNames) tNames f) (go (i :: dNames) tNames g)
          (edimToSDim dNames r) (edimToSDim dNames r') (go dNames tNames b)
    | .hcom A r r' φ j u b =>
        .hcom (go dNames tNames A) (edimToSDim dNames r) (edimToSDim dNames r')
          (ecofToSCof dNames φ) j (go (j :: dNames) tNames u) (go dNames tNames b)
    | .emptyRec x C u => .emptyRec x (go dNames (x :: tNames) C) (go dNames tNames u)
    | .boolRec x C u u0 u1 =>
        .boolRec x (go dNames (x :: tNames) C) (go dNames tNames u) (go dNames tNames u0) (go dNames tNames u1)
    | .natRec x C z k r s u =>
        .natRec x (go dNames (x :: tNames) C) (go dNames tNames z) k r (go dNames (r :: k :: tNames) s) (go dNames tNames u)
    | .sumRec x C a u0 b v u =>
        .sumRec x (go dNames (x :: tNames) C) a (go dNames (a :: tNames) u0) b (go dNames (b :: tNames) v) (go dNames tNames u)
    | .listRec x C z h t' r col xs =>
        .listRec x (go dNames (x :: tNames) C) (go dNames tNames z) h t' r
          (go dNames (r :: t' :: h :: tNames) col) (go dNames tNames xs)
    | .s1Rec x C b i l sc =>
        .s1Rec x (go dNames (x :: tNames) C) (go dNames tNames b) i (go (i :: dNames) tNames l) (go dNames tNames sc)
    | .suspRec x C nT sT a i m sc =>
        .suspRec x (go dNames (x :: tNames) C) (go dNames tNames nT) (go dNames tNames sT)
          a i (go (i :: dNames) (a :: tNames) m) (go dNames tNames sc)
    | .truncRec x C a f sq sc =>
        .truncRec x (go dNames (x :: tNames) C) a (go dNames (a :: tNames) f)
          (go dNames tNames sq) (go dNames tNames sc)
    | .idRec y p C A a0 d e =>
        .idRec y p (go dNames (p :: y :: tNames) C) (go dNames tNames A)
          (go dNames tNames a0) (go dNames tNames d) (go dNames tNames e)
    | .quotRec x C a f eq tr sc =>
        .quotRec x (go dNames (x :: tNames) C) a (go dNames (a :: tNames) f)
          (go dNames tNames eq) (go dNames tNames tr) (go dNames tNames sc)
    | .pushoutRec x M a fl b fr cp i fg sc =>
        .pushoutRec x (go dNames (x :: tNames) M) a (go dNames (a :: tNames) fl)
          b (go dNames (b :: tNames) fr) cp i (go (i :: dNames) (cp :: tNames) fg) (go dNames tNames sc)
    | .emeta id _ _ => .var ('?' :: '_' :: natToChars id)
  go dNames tNames ((zonk 16 st t).getD t)

/-- Display-ready goal record returned by `inspectV2CharGoals` (`feijoa check --goals`). -/
structure DisplayGoal where
  mod : ModName
  decl : Name
  span : Span
  holeName : Option Name
  dims : List Name
  faces : List SCof
  locals : List (Name × SExpr)
  target : SExpr
  deriving Repr

/-- Convert an `OpenGoal` into a `DisplayGoal` with fully zonked `SExpr` types. -/
def openGoalToDisplay (st : ElabState) (g : OpenGoal) : DisplayGoal :=
  let rec convLocals : List LocalEntry → List (Name × SExpr)
    | [] => []
    | le :: rest =>
        let restNames := rest.map (·.name)
        (le.name, etmToSExprDisplay st g.dctx restNames le.ty) :: convLocals rest
  let tNames := g.lctx.map (·.name)
  { mod := g.mod
    decl := g.decl
    span := g.span
    holeName := g.holeName
    dims := g.dctx.reverse
    faces := g.Φ.reverse.map (ecofToSCof g.dctx)
    locals := (convLocals g.lctx).reverse
    target := etmToSExprDisplay st g.dctx tNames g.target }

/-! ## 6. Canonical `V1` `SExpr` → `ETm` Converter (for `V3` Hint-Assisted Cache Reuse) -/

/-- Convert a surface `SLvl` directly to `ELvl` (zero `String`, strictly constructive). -/
def slvlToELvl : SLvl → ELvl
  | .nat n => ELvl.ofNat n
  | .var x => .lparam x
  | .succ l => .succ (slvlToELvl l)
  | .lmax a b => .lmax (slvlToELvl a) (slvlToELvl b)

/-- Find the 0-based de Bruijn index of `nm` in a binder name list, rejecting `wildcardName`
    to match `Feijoa.Frontend.lookupLocal`. -/
def lookupNameIdx (nm : Name) : List Name → Option Nat
  | [] => none
  | x :: xs =>
      if nameEq nm wildcardName then none
      else if nameEq x nm then some 0
      else (lookupNameIdx nm xs).map (· + 1)

/-- Convert a surface `SDim` into an `EDim` under `dNames`. -/
def sdimToEDim (dNames : List Name) : SDim → Option EDim
  | .zero => some .zero
  | .one => some .one
  | .var x => (lookupNameIdx x dNames).map .var

/-- Convert a surface `SCof` into an `ECof` under `dNames`. -/
def scofToECof (dNames : List Name) : SCof → Option ECof
  | .eq r s => do return .eq (← sdimToEDim dNames r) (← sdimToEDim dNames s)
  | .or a b => do return .or (← scofToECof dNames a) (← scofToECof dNames b)
  | .and a b => do return .and (← scofToECof dNames a) (← scofToECof dNames b)
  | .all i a => do return .all (← scofToECof (i :: dNames) a)

/-- Convert a canonical `V1` `SExpr` back into `ETm` so cached `V1` hints can populate
    `GlobalInfo` for downstream `V2` modules without re-elaborating unchanged dependencies. -/
def sexprToETm (dNames tNames : List Name) : SExpr → Option ETm
  | .empty => some (.leaf .empty)
  | .unit => some (.leaf .unit)
  | .bool => some (.leaf .bool)
  | .nat => some (.leaf .nat)
  | .s1 => some (.leaf .s1)
  | .u l => some (.leaf (.u (slvlToELvl l)))
  | .cEmpty l => some (.leaf (.cEmpty (slvlToELvl l)))
  | .cUnit l => some (.leaf (.cUnit (slvlToELvl l)))
  | .cBool l => some (.leaf (.cBool (slvlToELvl l)))
  | .cNat l => some (.leaf (.cNat (slvlToELvl l)))
  | .cS1 l => some (.leaf (.cS1 (slvlToELvl l)))
  | .cU l j => some (.leaf (.cU (slvlToELvl l) (slvlToELvl j)))
  | .tt => some (.leaf .tt)
  | .true => some (.leaf .true)
  | .false => some (.leaf .false)
  | .zero => some (.leaf .zero)
  | .natLit k => some (.leaf (.natLit k))
  | .nil => some (.leaf .nil)
  | .base => some (.leaf .base)
  | .north => some (.leaf .north)
  | .south => some (.leaf .south)
  | .abort => some (.leaf .abort)
  | .var nm ls =>
      match ls, lookupNameIdx nm tNames with
      | [], some idx => some (.lvar idx)
      | _, _ => some (.leaf (.gvar none nm (ls.map slvlToELvl)))
  | .qvar mod nm ls => some (.leaf (.gvar (some mod) nm (ls.map slvlToELvl)))
  | .el a => (sexprToETm dNames tNames a).map (.unOp .el)
  | .lift a => (sexprToETm dNames tNames a).map (.unOp .lift)
  | .list a => (sexprToETm dNames tNames a).map (.unOp .list)
  | .cList a => (sexprToETm dNames tNames a).map (.unOp .cList)
  | .susp a => (sexprToETm dNames tNames a).map (.unOp .susp)
  | .cSusp a => (sexprToETm dNames tNames a).map (.unOp .cSusp)
  | .trunc a => (sexprToETm dNames tNames a).map (.unOp .trunc)
  | .cTrunc a => (sexprToETm dNames tNames a).map (.unOp .cTrunc)
  | .inTrunc a => (sexprToETm dNames tNames a).map (.unOp .inTrunc)
  | .quotIn a => (sexprToETm dNames tNames a).map (.unOp .quotIn)
  | .inlP a => (sexprToETm dNames tNames a).map (.unOp .inlP)
  | .inrP a => (sexprToETm dNames tNames a).map (.unOp .inrP)
  | .succ a => (sexprToETm dNames tNames a).map (.unOp .succ)
  | .inl a => (sexprToETm dNames tNames a).map (.unOp .inl)
  | .inr a => (sexprToETm dNames tNames a).map (.unOp .inr)
  | .fst a => (sexprToETm dNames tNames a).map (.unOp .fst)
  | .snd a => (sexprToETm dNames tNames a).map (.unOp .snd)
  | .sum a b => do return .binOp .sum (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
  | .cSum a b => do return .binOp .cSum (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
  | .cons a b => do return .binOp .cons (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
  | .pair a b => do return .binOp .pair (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
  | .app a b => do return .binOp .app (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
  | .ann a b => do return .binOp .ann (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
  | .loop r => (sdimToEDim dNames r).map .loop
  | .merid a r => do return .merid (← sexprToETm dNames tNames a) (← sdimToEDim dNames r)
  | .squash x y r => do return .squash (← sexprToETm dNames tNames x) (← sexprToETm dNames tNames y) (← sdimToEDim dNames r)
  | .pi x a b => do return .pi .explicit x (← sexprToETm dNames tNames a) (← sexprToETm dNames (x :: tNames) b)
  | .sigma x a b => do return .sigma x (← sexprToETm dNames tNames a) (← sexprToETm dNames (x :: tNames) b)
  | .pathP i a a0 a1 => do
      return .pathP i (← sexprToETm (i :: dNames) tNames a)
        (← sexprToETm dNames tNames a0) (← sexprToETm dNames tNames a1)
  | .cPi x a b => do return .cPi x (← sexprToETm dNames tNames a) (← sexprToETm dNames (x :: tNames) b)
  | .cSigma x a b => do return .cSigma x (← sexprToETm dNames tNames a) (← sexprToETm dNames (x :: tNames) b)
  | .cPathP i a a0 a1 => do
      return .cPathP i (← sexprToETm (i :: dNames) tNames a)
        (← sexprToETm dNames tNames a0) (← sexprToETm dNames tNames a1)
  | .id a a0 a1 => do
      return .id (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames a0) (← sexprToETm dNames tNames a1)
  | .cId a a0 a1 => do
      return .cId (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames a0) (← sexprToETm dNames tNames a1)
  | .idIn φ p => do return .idIn (← scofToECof dNames φ) (← sexprToETm dNames tNames p)
  | .quot a x y R => do
      return .quot (← sexprToETm dNames tNames a) x y (← sexprToETm dNames (y :: x :: tNames) R)
  | .cQuot a x y r => do
      return .cQuot (← sexprToETm dNames tNames a) x y (← sexprToETm dNames (y :: x :: tNames) r)
  | .quotEq a0 a1 rel r => do
      return .quotEq (← sexprToETm dNames tNames a0) (← sexprToETm dNames tNames a1)
        (← sexprToETm dNames tNames rel) (← sdimToEDim dNames r)
  | .quotTrunc x y p q r s => do
      return .quotTrunc (← sexprToETm dNames tNames x) (← sexprToETm dNames tNames y)
        (← sexprToETm dNames tNames p) (← sexprToETm dNames tNames q)
        (← sdimToEDim dNames r) (← sdimToEDim dNames s)
  | .pushout a b c f g => do
      return .pushout (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
        (← sexprToETm dNames tNames c) (← sexprToETm dNames tNames f) (← sexprToETm dNames tNames g)
  | .cPushout a b c f g => do
      return .cPushout (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
        (← sexprToETm dNames tNames c) (← sexprToETm dNames tNames f) (← sexprToETm dNames tNames g)
  | .glueP f g c r => do
      return .glueP (← sexprToETm dNames tNames f) (← sexprToETm dNames tNames g)
        (← sexprToETm dNames tNames c) (← sdimToEDim dNames r)
  | .lam x a b => do return .lam x (← sexprToETm dNames tNames a) (← sexprToETm dNames (x :: tNames) b)
  | .plam i b => do return .plam i (← sexprToETm (i :: dNames) tNames b)
  | .papp p r => do return .papp (← sexprToETm dNames tNames p) (← sdimToEDim dNames r)
  | .split φ t ψ u => do
      return .split (← scofToECof dNames φ) (← sexprToETm dNames tNames t)
        (← scofToECof dNames ψ) (← sexprToETm dNames tNames u)
  | .glue φ T e B => do
      return .glue (← scofToECof dNames φ) (← sexprToETm dNames tNames T)
        (← sexprToETm dNames tNames e) (← sexprToETm dNames tNames B)
  | .cGlue φ t e b => do
      return .cGlue (← scofToECof dNames φ) (← sexprToETm dNames tNames t)
        (← sexprToETm dNames tNames e) (← sexprToETm dNames tNames b)
  | .glueTm φ T e t B a => do
      return .glueTm (← scofToECof dNames φ) (← sexprToETm dNames tNames T)
        (← sexprToETm dNames tNames e) (← sexprToETm dNames tNames t)
        (← sexprToETm dNames tNames B) (← sexprToETm dNames tNames a)
  | .unglue φ e B g => do
      return .unglue (← scofToECof dNames φ) (← sexprToETm dNames tNames e)
        (← sexprToETm dNames tNames B) (← sexprToETm dNames tNames g)
  | .com i A r r' φ j t b => do
      return .com i (← sexprToETm (i :: dNames) tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r')
        (← scofToECof dNames φ) j (← sexprToETm (j :: dNames) tNames t)
        (← sexprToETm dNames tNames b)
  | .fhcom A r r' φ j t b => do
      return .fhcom (← sexprToETm dNames tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r')
        (← scofToECof dNames φ) j (← sexprToETm (j :: dNames) tNames t)
        (← sexprToETm dNames tNames b)
  | .coe i A r r' b => do
      return .coe i (← sexprToETm (i :: dNames) tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← sexprToETm dNames tNames b)
  | .coeSusp i A r r' b => do
      return .coeSusp i (← sexprToETm (i :: dNames) tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← sexprToETm dNames tNames b)
  | .coeTrunc i A r r' b => do
      return .coeTrunc i (← sexprToETm (i :: dNames) tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← sexprToETm dNames tNames b)
  | .coeId i A a0 a1 r r' b => do
      return .coeId i (← sexprToETm (i :: dNames) tNames A)
        (← sexprToETm (i :: dNames) tNames a0) (← sexprToETm (i :: dNames) tNames a1)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← sexprToETm dNames tNames b)
  | .coeQuot i A x y R r r' b => do
      return .coeQuot i (← sexprToETm (i :: dNames) tNames A) x y
        (← sexprToETm (i :: dNames) (y :: x :: tNames) R)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← sexprToETm dNames tNames b)
  | .coePushout i A B C f g r r' b => do
      return .coePushout i (← sexprToETm (i :: dNames) tNames A) (← sexprToETm (i :: dNames) tNames B)
        (← sexprToETm (i :: dNames) tNames C) (← sexprToETm (i :: dNames) tNames f)
        (← sexprToETm (i :: dNames) tNames g)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← sexprToETm dNames tNames b)
  | .hcom A r r' φ j t b => do
      return .hcom (← sexprToETm dNames tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r')
        (← scofToECof dNames φ) j (← sexprToETm (j :: dNames) tNames t)
        (← sexprToETm dNames tNames b)
  | .emptyRec x C t => do
      return .emptyRec x (← sexprToETm dNames (x :: tNames) C) (← sexprToETm dNames tNames t)
  | .boolRec x C t u0 u1 => do
      return .boolRec x (← sexprToETm dNames (x :: tNames) C)
        (← sexprToETm dNames tNames t) (← sexprToETm dNames tNames u0) (← sexprToETm dNames tNames u1)
  | .natRec x C z k r s t => do
      return .natRec x (← sexprToETm dNames (x :: tNames) C)
        (← sexprToETm dNames tNames z) k r (← sexprToETm dNames (r :: k :: tNames) s)
        (← sexprToETm dNames tNames t)
  | .sumRec x C a u b v t => do
      return .sumRec x (← sexprToETm dNames (x :: tNames) C)
        a (← sexprToETm dNames (a :: tNames) u)
        b (← sexprToETm dNames (b :: tNames) v) (← sexprToETm dNames tNames t)
  | .listRec x C z h t r c xs => do
      return .listRec x (← sexprToETm dNames (x :: tNames) C)
        (← sexprToETm dNames tNames z) h t r (← sexprToETm dNames (r :: t :: h :: tNames) c)
        (← sexprToETm dNames tNames xs)
  | .s1Rec x C b i l sc => do
      return .s1Rec x (← sexprToETm dNames (x :: tNames) C)
        (← sexprToETm dNames tNames b) i (← sexprToETm (i :: dNames) tNames l) (← sexprToETm dNames tNames sc)
  | .suspRec x C nT sT a i m sc => do
      return .suspRec x (← sexprToETm dNames (x :: tNames) C)
        (← sexprToETm dNames tNames nT) (← sexprToETm dNames tNames sT)
        a i (← sexprToETm (i :: dNames) (a :: tNames) m) (← sexprToETm dNames tNames sc)
  | .truncRec x C a f sq sc => do
      return .truncRec x (← sexprToETm dNames (x :: tNames) C)
        a (← sexprToETm dNames (a :: tNames) f) (← sexprToETm dNames tNames sq) (← sexprToETm dNames tNames sc)
  | .idRec y p C A a0 d e => do
      return .idRec y p (← sexprToETm dNames (p :: y :: tNames) C)
        (← sexprToETm dNames tNames A) (← sexprToETm dNames tNames a0)
        (← sexprToETm dNames tNames d) (← sexprToETm dNames tNames e)
  | .quotRec x C a f eq tr sc => do
      return .quotRec x (← sexprToETm dNames (x :: tNames) C)
        a (← sexprToETm dNames (a :: tNames) f) (← sexprToETm dNames tNames eq)
        (← sexprToETm dNames tNames tr) (← sexprToETm dNames tNames sc)
  | .pushoutRec x M a fl b fr cp i fg sc => do
      return .pushoutRec x (← sexprToETm dNames (x :: tNames) M)
        a (← sexprToETm dNames (a :: tNames) fl) b (← sexprToETm dNames (b :: tNames) fr)
        cp i (← sexprToETm (i :: dNames) (cp :: tNames) fg) (← sexprToETm dNames tNames sc)

/-- Annotate outer `ETm.pi` binder modes from a `V2Decl`'s declared `BinderMode` list. -/
def applyBinderModes : List BinderMode → ETm → ETm
  | m :: ms, .pi _ x A B => .pi m x A (applyBinderModes ms B)
  | _, t => t

/-- Reconstruct `List GlobalInfo` for downstream modules from a cached `V1` `SModule` hint
    paired with its `V2Module` (returning `none` if headers/decl counts/names diverge). -/
def globalInfosOfHint (m : V2Module) (sm : SModule) (globals : List GlobalInfo) :
    Option (List GlobalInfo) :=
  let rec go : List GlobalInfo → List V2Decl → List SDecl → Option (List GlobalInfo)
    | acc, [], [] => some acc
    | acc, vd :: vds, sd :: sds =>
        if nameEq vd.name sd.name && decide (vd.kind = sd.kind) &&
           decide (vd.levelParams = sd.levelParams) then do
          let tyRaw ← sexprToETm [] [] sd.ty
          let modes := declModes vd
          let ty := applyBinderModes modes tyRaw
          let body? ←
            match sd.kind, sd.body with
            | .defDecl, some b => (sexprToETm [] [] b).map some
            | _, _ => some none
          let impSpecs := m.effectiveImportSpecs
          let gi : GlobalInfo :=
            { mod := m.name, name := sd.name, levelParams := sd.levelParams,
              ty := ty, modes := modes, body? := body?,
              structMeta? := vd.structMeta?.map (resolveStructMetaParentsSpecs (globalsToMetaEnv acc) m.name impSpecs) }
          go (gi :: acc) vds sds
        else none
    | _, _, _ => none
  if modNameEq m.name sm.name &&
     decide (m.imports.map Prod.snd = sm.imports.map Prod.snd) then
    go globals m.decls sm.decls
  else none


end Feijoa.Frontend.V2
