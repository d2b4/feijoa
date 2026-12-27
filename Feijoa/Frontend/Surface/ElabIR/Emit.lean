import Feijoa.Frontend.Surface.ElabIR.Zonk

/-!
# Surface Elaboration IR `ETm ↔ CoreExpr` Conversion (`Feijoa.Frontend.Surface.ElabIR.Emit`)

Capture-avoiding `ETm → CoreExpr` emission (rejecting unsolved metavariables), display conversion,
and `CoreExpr → ETm` global signature import (`coreExprToETm`, `collectSurfaceGlobalInfos`, `globalInfosOfHint`).
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Frontend

/-! ## 6. Canonical `ETm → CoreExpr` Emission (Rejecting Any Unsolved Meta) -/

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

def elvlToSLvlZonked (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span) (st : ElabState)
    (l : ELvl) : Except SurfaceElabErr SLvl := do
  (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp

def elvlsToSLvlsZonked (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span) (st : ElabState) :
    List ELvl → Except SurfaceElabErr (List SLvl)
  | [] => .ok []
  | l :: ls => do
      let sl ← elvlToSLvlZonked fuel mod decl sp st l
      let sls ← elvlsToSLvlsZonked fuel mod decl sp st ls
      .ok (sl :: sls)

def eleafToCoreExpr (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span) (st : ElabState) :
    ELeaf → Except SurfaceElabErr CoreExpr
  | .empty => .ok .empty | .unit => .ok .unit | .bool => .ok .bool | .nat => .ok .nat | .s1 => .ok .s1
  | .u l => do return .u (← elvlToSLvlZonked fuel mod decl sp st l)
  | .cEmpty l => do return .cEmpty (← elvlToSLvlZonked fuel mod decl sp st l)
  | .cUnit l => do return .cUnit (← elvlToSLvlZonked fuel mod decl sp st l)
  | .cBool l => do return .cBool (← elvlToSLvlZonked fuel mod decl sp st l)
  | .cNat l => do return .cNat (← elvlToSLvlZonked fuel mod decl sp st l)
  | .cS1 l => do return .cS1 (← elvlToSLvlZonked fuel mod decl sp st l)
  | .cU l j => do
      return .cU (← elvlToSLvlZonked fuel mod decl sp st l) (← elvlToSLvlZonked fuel mod decl sp st j)
  | .tt => .ok .tt | .true => .ok .true | .false => .ok .false | .zero => .ok .zero
  | .natLit k => .ok (.natLit k)
  | .nil => .ok .nil | .base => .ok .base | .north => .ok .north | .south => .ok .south | .abort => .ok .abort
  | .gvar none nm ls => do
      return .var nm (← elvlsToSLvlsZonked fuel mod decl sp st ls)
  | .gvar (some m) nm ls => do
      return .qvar m nm (← elvlsToSLvlsZonked fuel mod decl sp st ls)

def eleafToCoreExprDisplay (st : ElabState) : ELeaf → CoreExpr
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

def eunOpToCoreExpr : EUnOp → CoreExpr → CoreExpr
  | .el, a => .el a | .lift, a => .lift a | .list, a => .list a | .cList, a => .cList a
  | .susp, a => .susp a | .cSusp, a => .cSusp a
  | .trunc, a => .trunc a | .cTrunc, a => .cTrunc a | .inTrunc, a => .inTrunc a
  | .quotIn, a => .quotIn a
  | .inlP, a => .inlP a | .inrP, a => .inrP a
  | .succ, a => .succ a | .inl, a => .inl a | .inr, a => .inr a
  | .fst, a => .fst a | .snd, a => .snd a

def ebinOpToCoreExpr : EBinOp → CoreExpr → CoreExpr → CoreExpr
  | .sum, a, b => .sum a b | .cSum, a, b => .cSum a b
  | .cons, a, b => .cons a b | .pair, a, b => .pair a b
  | .app, a, b => .app a b | .ann, a, b => .ann a b

/-! ### Emission hygiene (defect `D4` & `#150`)

`ETm` refers to binders by de Bruijn index; canonical core `CoreExpr` refers to them by name and
resolves a name to its **nearest** non-wildcard binder. Zeta-expanded `let`, solved implicit
arguments, generated binder names, wildcard binders (`_`), and inferred motives can all place a
reference to an outer or unnamed binder where printing by name would silently retarget or drop it,
so emission refuses with `nameCapture` whenever `lookupLocal` / `lookupNameIdx` would not recover
the exact de Bruijn index. -/

/-- `true` iff any of the first `k` binder names in `names` equals `nm` (zero list/closure allocation). -/
def hasEqualPrefix : Nat → List Name → Name → Bool
  | 0, _, _ => false
  | _, [], _ => false
  | k + 1, x :: xs, nm => if nameEq x nm then true else hasEqualPrefix k xs nm

/-- `true` iff `nm` equals any binder name in `names` (zero closure allocation). -/
def hasNameEq (nm : Name) : List Name → Bool
  | [] => false
  | x :: xs => if nameEq x nm then true else hasNameEq nm xs

/-- Return `some badName` if emitting de Bruijn index `idx` from `names` would:
    1. fall out of bounds (`names[idx]? = none`, reporting `fallback`),
    2. print `wildcardName` (`['_']`), which core `lookupLocal` and `lookupNameIdx` never resolve, or
    3. be shadowed by an identical nearer binder in the first `idx` entries of `names`. -/
def idxCaptureErr (fallback : Name) (names : List Name) (idx : Nat) : Option Name :=
  match names[idx]? with
  | none => some fallback
  | some nm =>
      if nameEq nm wildcardName || hasEqualPrefix idx names nm then some nm
      else none

/-- The captured or out-of-scope dimension name, if printing `r` by name would not recover `r`. -/
def edimCaptured (dNames : List Name) : EDim → Option Name
  | .var i => idxCaptureErr ['_', 'd'] dNames i
  | _ => none

/-- The first captured or out-of-scope dimension name inside a cofibration (mirrors `ecofToSCof` naming). -/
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

def edimToSDimChecked (mod : ModName) (decl : Name) (sp : Span) (dNames : List Name) (r : EDim) :
    Except SurfaceElabErr SDim :=
  match edimCaptured dNames r with
  | some nm => .error (.nameCapture mod decl sp nm)
  | none => .ok (edimToSDim dNames r)

def ecofToSCofChecked (mod : ModName) (decl : Name) (sp : Span) (dNames : List Name) (φ : ECof) :
    Except SurfaceElabErr SCof :=
  match ecofCaptured dNames φ with
  | some nm => .error (.nameCapture mod decl sp nm)
  | none => .ok (ecofToSCof dNames φ)

/-- Convert a zonked `ETm` to canonical core `CoreExpr`, reporting the exact metavariable error
    (`metaFaceEscape` / `metaScopeEscape` / `unsolvedMeta` / `unsolvedLvlMeta`) if any meta remains,
    and `nameCapture` if printing a de Bruijn reference by name would not recover the exact index. -/
def etmToCoreExpr (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span) (st : ElabState)
    (dNames tNames : List Name) : ETm → Except SurfaceElabErr CoreExpr
  | .leaf (.gvar none nm ls) =>
      -- An unqualified global printed under a local binder of the same name would be captured.
      if hasNameEq nm tNames then .error (.nameCapture mod decl sp nm)
      else eleafToCoreExpr fuel mod decl sp st (.gvar none nm ls)
  | .leaf l => eleafToCoreExpr fuel mod decl sp st l
  | .unOp op a => do return eunOpToCoreExpr op (← etmToCoreExpr fuel mod decl sp st dNames tNames a)
  | .binOp op a b => do
      return ebinOpToCoreExpr op (← etmToCoreExpr fuel mod decl sp st dNames tNames a)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
  | .lvar idx =>
      match idxCaptureErr ['_', 'v'] tNames idx with
      | some nm => .error (.nameCapture mod decl sp nm)
      | none => .ok (.var (tNames.getD idx ['_', 'v']))
  | .loop r => do return .loop (← edimToSDimChecked mod decl sp dNames r)
  | .merid a r => do
      return .merid (← etmToCoreExpr fuel mod decl sp st dNames tNames a)
        (← edimToSDimChecked mod decl sp dNames r)
  | .squash x y r => do
      return .squash (← etmToCoreExpr fuel mod decl sp st dNames tNames x)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames y) (← edimToSDimChecked mod decl sp dNames r)
  | .pi _ x A B => do
      return .pi x (← etmToCoreExpr fuel mod decl sp st dNames tNames A)
        (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) B)
  | .sigma x A B => do
      return .sigma x (← etmToCoreExpr fuel mod decl sp st dNames tNames A)
        (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) B)
  | .pathP i A a0 a1 => do
      return .pathP i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames A)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a0)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a1)
  | .cPi x a b => do
      return .cPi x (← etmToCoreExpr fuel mod decl sp st dNames tNames a)
        (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) b)
  | .cSigma x a b => do
      return .cSigma x (← etmToCoreExpr fuel mod decl sp st dNames tNames a)
        (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) b)
  | .cPathP i a a0 a1 => do
      return .cPathP i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames a)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a0)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a1)
  | .id A a0 a1 => do
      return .id (← etmToCoreExpr fuel mod decl sp st dNames tNames A)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a0)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a1)
  | .cId a a0 a1 => do
      return .cId (← etmToCoreExpr fuel mod decl sp st dNames tNames a)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a0)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a1)
  | .idIn φ p => do
      return .idIn (← ecofToSCofChecked mod decl sp dNames φ)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames p)
  | .quot A x y R => do
      return .quot (← etmToCoreExpr fuel mod decl sp st dNames tNames A) x y
        (← etmToCoreExpr fuel mod decl sp st dNames (y :: x :: tNames) R)
  | .cQuot a x y r => do
      return .cQuot (← etmToCoreExpr fuel mod decl sp st dNames tNames a) x y
        (← etmToCoreExpr fuel mod decl sp st dNames (y :: x :: tNames) r)
  | .quotEq a0 a1 rel r => do
      return .quotEq (← etmToCoreExpr fuel mod decl sp st dNames tNames a0)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a1)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames rel)
        (← edimToSDimChecked mod decl sp dNames r)
  | .quotTrunc x y p q r s => do
      return .quotTrunc (← etmToCoreExpr fuel mod decl sp st dNames tNames x)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames y)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames p)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames q)
        (← edimToSDimChecked mod decl sp dNames r) (← edimToSDimChecked mod decl sp dNames s)
  | .pushout A B C f g => do
      return .pushout (← etmToCoreExpr fuel mod decl sp st dNames tNames A)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames B)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames C)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames f)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames g)
  | .cPushout a b c f g => do
      return .cPushout (← etmToCoreExpr fuel mod decl sp st dNames tNames a)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames c)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames f)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames g)
  | .glueP f g c r => do
      return .glueP (← etmToCoreExpr fuel mod decl sp st dNames tNames f)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames g)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames c)
        (← edimToSDimChecked mod decl sp dNames r)
  | .lam x A b => do
      return .lam x (← etmToCoreExpr fuel mod decl sp st dNames tNames A)
        (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) b)
  | .plam i b => do return .plam i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames b)
  | .papp p r => do
      return .papp (← etmToCoreExpr fuel mod decl sp st dNames tNames p)
        (← edimToSDimChecked mod decl sp dNames r)
  | .split φ a ψ b => do
      return .split (← ecofToSCofChecked mod decl sp dNames φ)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a)
        (← ecofToSCofChecked mod decl sp dNames ψ)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
  | .glue φ T e B => do
      return .glue (← ecofToSCofChecked mod decl sp dNames φ)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames T)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames e)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames B)
  | .cGlue φ a e b => do
      return .cGlue (← ecofToSCofChecked mod decl sp dNames φ)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames e)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
  | .glueTm φ T e u B a => do
      return .glueTm (← ecofToSCofChecked mod decl sp dNames φ)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames T)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames e)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames u)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames B)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a)
  | .unglue φ e B g => do
      return .unglue (← ecofToSCofChecked mod decl sp dNames φ)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames e)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames B)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames g)
  | .com i A r r' φ j u b => do
      return .com i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames A)
        (← edimToSDimChecked mod decl sp dNames r) (← edimToSDimChecked mod decl sp dNames r')
        (← ecofToSCofChecked mod decl sp dNames φ)
        j (← etmToCoreExpr fuel mod decl sp st (j :: dNames) tNames u)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
  | .fhcom A r r' φ j u b => do
      return .fhcom (← etmToCoreExpr fuel mod decl sp st dNames tNames A)
        (← edimToSDimChecked mod decl sp dNames r) (← edimToSDimChecked mod decl sp dNames r')
        (← ecofToSCofChecked mod decl sp dNames φ)
        j (← etmToCoreExpr fuel mod decl sp st (j :: dNames) tNames u)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
  | .coe i A r r' b => do
      return .coe i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames A)
        (← edimToSDimChecked mod decl sp dNames r) (← edimToSDimChecked mod decl sp dNames r')
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
  | .coeSusp i A r r' b => do
      return .coeSusp i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames A)
        (← edimToSDimChecked mod decl sp dNames r) (← edimToSDimChecked mod decl sp dNames r')
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
  | .coeTrunc i A r r' b => do
      return .coeTrunc i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames A)
        (← edimToSDimChecked mod decl sp dNames r) (← edimToSDimChecked mod decl sp dNames r')
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
  | .coeId i A a0 a1 r r' b => do
      return .coeId i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames A)
        (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames a0)
        (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames a1)
        (← edimToSDimChecked mod decl sp dNames r) (← edimToSDimChecked mod decl sp dNames r')
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
  | .coeQuot i A x y R r r' b => do
      return .coeQuot i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames A)
        x y (← etmToCoreExpr fuel mod decl sp st (i :: dNames) (y :: x :: tNames) R)
        (← edimToSDimChecked mod decl sp dNames r) (← edimToSDimChecked mod decl sp dNames r')
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
  | .coePushout i A B C f g r r' b => do
      return .coePushout i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames A)
        (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames B)
        (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames C)
        (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames f)
        (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames g)
        (← edimToSDimChecked mod decl sp dNames r) (← edimToSDimChecked mod decl sp dNames r')
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
  | .hcom A r r' φ j u b => do
      return .hcom (← etmToCoreExpr fuel mod decl sp st dNames tNames A)
        (← edimToSDimChecked mod decl sp dNames r) (← edimToSDimChecked mod decl sp dNames r')
        (← ecofToSCofChecked mod decl sp dNames φ)
        j (← etmToCoreExpr fuel mod decl sp st (j :: dNames) tNames u)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
  | .emptyRec x C u => do
      return .emptyRec x (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) C)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames u)
  | .boolRec x C u u0 u1 => do
      return .boolRec x (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) C)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames u)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames u0)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames u1)
  | .natRec x C z k r s u => do
      return .natRec x (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) C)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames z)
        k r (← etmToCoreExpr fuel mod decl sp st dNames (r :: k :: tNames) s)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames u)
  | .sumRec x C a u0 b v u => do
      return .sumRec x (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) C)
        a (← etmToCoreExpr fuel mod decl sp st dNames (a :: tNames) u0)
        b (← etmToCoreExpr fuel mod decl sp st dNames (b :: tNames) v)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames u)
  | .listRec x C z h t' r col xs => do
      return .listRec x (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) C)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames z)
        h t' r (← etmToCoreExpr fuel mod decl sp st dNames (r :: t' :: h :: tNames) col)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames xs)
  | .s1Rec x C b i l sc => do
      return .s1Rec x (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) C)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames b)
        i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) tNames l)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames sc)
  | .suspRec x C nT sT a i m sc => do
      return .suspRec x (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) C)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames nT)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames sT)
        a i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) (a :: tNames) m)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames sc)
  | .truncRec x C a f sq sc => do
      return .truncRec x (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) C)
        a (← etmToCoreExpr fuel mod decl sp st dNames (a :: tNames) f)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames sq)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames sc)
  | .idRec y p C A a0 d e => do
      return .idRec y p (← etmToCoreExpr fuel mod decl sp st dNames (p :: y :: tNames) C)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames A)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames a0)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames d)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames e)
  | .quotRec x C a f eq tr sc => do
      return .quotRec x (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) C)
        a (← etmToCoreExpr fuel mod decl sp st dNames (a :: tNames) f)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames eq)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames tr)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames sc)
  | .pushoutRec x M a fl b fr cp i fg sc => do
      return .pushoutRec x (← etmToCoreExpr fuel mod decl sp st dNames (x :: tNames) M)
        a (← etmToCoreExpr fuel mod decl sp st dNames (a :: tNames) fl)
        b (← etmToCoreExpr fuel mod decl sp st dNames (b :: tNames) fr)
        cp i (← etmToCoreExpr fuel mod decl sp st (i :: dNames) (cp :: tNames) fg)
        (← etmToCoreExpr fuel mod decl sp st dNames tNames sc)
  | .emeta id _ _ =>
      if st.sawFaceBlock then .error (.metaFaceEscape mod decl sp id)
      else if st.sawScopeEscape then .error (.metaScopeEscape mod decl sp id)
      else .error (.unsolvedMeta mod decl sp id)

/-- Display-only `ETm → CoreExpr` conversion for `--goals` and diagnostics (prints unsolved metas as `?_<id>`). -/
def etmToCoreExprDisplay (st : ElabState) (dNames tNames : List Name) (t : ETm) : CoreExpr :=
  let rec go (dNames tNames : List Name) : ETm → CoreExpr
    | .leaf l => eleafToCoreExprDisplay st l
    | .unOp op a => eunOpToCoreExpr op (go dNames tNames a)
    | .binOp op a b => ebinOpToCoreExpr op (go dNames tNames a) (go dNames tNames b)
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

/-- Display-ready goal record returned by `inspectSurfaceCharGoals` (`feijoa check --goals`). -/
structure DisplayGoal where
  mod : ModName
  decl : Name
  span : Span
  holeName : Option Name
  dims : List Name
  faces : List SCof
  locals : List (Name × CoreExpr)
  target : CoreExpr
  deriving Repr

/-- Convert an `OpenGoal` into a `DisplayGoal` with fully zonked `CoreExpr` types. -/
def openGoalToDisplay (st : ElabState) (g : OpenGoal) : DisplayGoal :=
  let rec convLocals : List LocalEntry → List (Name × CoreExpr)
    | [] => []
    | le :: rest =>
        let restNames := rest.map (·.name)
        (le.name, etmToCoreExprDisplay st g.dctx restNames le.ty) :: convLocals rest
  let tNames := g.lctx.map (·.name)
  { mod := g.mod
    decl := g.decl
    span := g.span
    holeName := g.holeName
    dims := g.dctx.reverse
    faces := g.Φ.reverse.map (ecofToSCof g.dctx)
    locals := (convLocals g.lctx).reverse
    target := etmToCoreExprDisplay st g.dctx tNames g.target }

/-! ## 6. Canonical core `CoreExpr` → `ETm` Converter (for Hint-Assisted Cache Reuse) -/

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

/-- Convert a canonical core `CoreExpr` back into `ETm` so cached core hints can populate
    `GlobalInfo` for downstream surface modules without re-elaborating unchanged dependencies. -/
def coreExprToETm (dNames tNames : List Name) : CoreExpr → Option ETm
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
  | .el a => (coreExprToETm dNames tNames a).map (.unOp .el)
  | .lift a => (coreExprToETm dNames tNames a).map (.unOp .lift)
  | .list a => (coreExprToETm dNames tNames a).map (.unOp .list)
  | .cList a => (coreExprToETm dNames tNames a).map (.unOp .cList)
  | .susp a => (coreExprToETm dNames tNames a).map (.unOp .susp)
  | .cSusp a => (coreExprToETm dNames tNames a).map (.unOp .cSusp)
  | .trunc a => (coreExprToETm dNames tNames a).map (.unOp .trunc)
  | .cTrunc a => (coreExprToETm dNames tNames a).map (.unOp .cTrunc)
  | .inTrunc a => (coreExprToETm dNames tNames a).map (.unOp .inTrunc)
  | .quotIn a => (coreExprToETm dNames tNames a).map (.unOp .quotIn)
  | .inlP a => (coreExprToETm dNames tNames a).map (.unOp .inlP)
  | .inrP a => (coreExprToETm dNames tNames a).map (.unOp .inrP)
  | .succ a => (coreExprToETm dNames tNames a).map (.unOp .succ)
  | .inl a => (coreExprToETm dNames tNames a).map (.unOp .inl)
  | .inr a => (coreExprToETm dNames tNames a).map (.unOp .inr)
  | .fst a => (coreExprToETm dNames tNames a).map (.unOp .fst)
  | .snd a => (coreExprToETm dNames tNames a).map (.unOp .snd)
  | .sum a b => do return .binOp .sum (← coreExprToETm dNames tNames a) (← coreExprToETm dNames tNames b)
  | .cSum a b => do return .binOp .cSum (← coreExprToETm dNames tNames a) (← coreExprToETm dNames tNames b)
  | .cons a b => do return .binOp .cons (← coreExprToETm dNames tNames a) (← coreExprToETm dNames tNames b)
  | .pair a b => do return .binOp .pair (← coreExprToETm dNames tNames a) (← coreExprToETm dNames tNames b)
  | .app a b => do return .binOp .app (← coreExprToETm dNames tNames a) (← coreExprToETm dNames tNames b)
  | .ann a b => do return .binOp .ann (← coreExprToETm dNames tNames a) (← coreExprToETm dNames tNames b)
  | .loop r => (sdimToEDim dNames r).map .loop
  | .merid a r => do return .merid (← coreExprToETm dNames tNames a) (← sdimToEDim dNames r)
  | .squash x y r => do return .squash (← coreExprToETm dNames tNames x) (← coreExprToETm dNames tNames y) (← sdimToEDim dNames r)
  | .pi x a b => do return .pi .explicit x (← coreExprToETm dNames tNames a) (← coreExprToETm dNames (x :: tNames) b)
  | .sigma x a b => do return .sigma x (← coreExprToETm dNames tNames a) (← coreExprToETm dNames (x :: tNames) b)
  | .pathP i a a0 a1 => do
      return .pathP i (← coreExprToETm (i :: dNames) tNames a)
        (← coreExprToETm dNames tNames a0) (← coreExprToETm dNames tNames a1)
  | .cPi x a b => do return .cPi x (← coreExprToETm dNames tNames a) (← coreExprToETm dNames (x :: tNames) b)
  | .cSigma x a b => do return .cSigma x (← coreExprToETm dNames tNames a) (← coreExprToETm dNames (x :: tNames) b)
  | .cPathP i a a0 a1 => do
      return .cPathP i (← coreExprToETm (i :: dNames) tNames a)
        (← coreExprToETm dNames tNames a0) (← coreExprToETm dNames tNames a1)
  | .id a a0 a1 => do
      return .id (← coreExprToETm dNames tNames a) (← coreExprToETm dNames tNames a0) (← coreExprToETm dNames tNames a1)
  | .cId a a0 a1 => do
      return .cId (← coreExprToETm dNames tNames a) (← coreExprToETm dNames tNames a0) (← coreExprToETm dNames tNames a1)
  | .idIn φ p => do return .idIn (← scofToECof dNames φ) (← coreExprToETm dNames tNames p)
  | .quot a x y R => do
      return .quot (← coreExprToETm dNames tNames a) x y (← coreExprToETm dNames (y :: x :: tNames) R)
  | .cQuot a x y r => do
      return .cQuot (← coreExprToETm dNames tNames a) x y (← coreExprToETm dNames (y :: x :: tNames) r)
  | .quotEq a0 a1 rel r => do
      return .quotEq (← coreExprToETm dNames tNames a0) (← coreExprToETm dNames tNames a1)
        (← coreExprToETm dNames tNames rel) (← sdimToEDim dNames r)
  | .quotTrunc x y p q r s => do
      return .quotTrunc (← coreExprToETm dNames tNames x) (← coreExprToETm dNames tNames y)
        (← coreExprToETm dNames tNames p) (← coreExprToETm dNames tNames q)
        (← sdimToEDim dNames r) (← sdimToEDim dNames s)
  | .pushout a b c f g => do
      return .pushout (← coreExprToETm dNames tNames a) (← coreExprToETm dNames tNames b)
        (← coreExprToETm dNames tNames c) (← coreExprToETm dNames tNames f) (← coreExprToETm dNames tNames g)
  | .cPushout a b c f g => do
      return .cPushout (← coreExprToETm dNames tNames a) (← coreExprToETm dNames tNames b)
        (← coreExprToETm dNames tNames c) (← coreExprToETm dNames tNames f) (← coreExprToETm dNames tNames g)
  | .glueP f g c r => do
      return .glueP (← coreExprToETm dNames tNames f) (← coreExprToETm dNames tNames g)
        (← coreExprToETm dNames tNames c) (← sdimToEDim dNames r)
  | .lam x a b => do return .lam x (← coreExprToETm dNames tNames a) (← coreExprToETm dNames (x :: tNames) b)
  | .plam i b => do return .plam i (← coreExprToETm (i :: dNames) tNames b)
  | .papp p r => do return .papp (← coreExprToETm dNames tNames p) (← sdimToEDim dNames r)
  | .split φ t ψ u => do
      return .split (← scofToECof dNames φ) (← coreExprToETm dNames tNames t)
        (← scofToECof dNames ψ) (← coreExprToETm dNames tNames u)
  | .glue φ T e B => do
      return .glue (← scofToECof dNames φ) (← coreExprToETm dNames tNames T)
        (← coreExprToETm dNames tNames e) (← coreExprToETm dNames tNames B)
  | .cGlue φ t e b => do
      return .cGlue (← scofToECof dNames φ) (← coreExprToETm dNames tNames t)
        (← coreExprToETm dNames tNames e) (← coreExprToETm dNames tNames b)
  | .glueTm φ T e t B a => do
      return .glueTm (← scofToECof dNames φ) (← coreExprToETm dNames tNames T)
        (← coreExprToETm dNames tNames e) (← coreExprToETm dNames tNames t)
        (← coreExprToETm dNames tNames B) (← coreExprToETm dNames tNames a)
  | .unglue φ e B g => do
      return .unglue (← scofToECof dNames φ) (← coreExprToETm dNames tNames e)
        (← coreExprToETm dNames tNames B) (← coreExprToETm dNames tNames g)
  | .com i A r r' φ j t b => do
      return .com i (← coreExprToETm (i :: dNames) tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r')
        (← scofToECof dNames φ) j (← coreExprToETm (j :: dNames) tNames t)
        (← coreExprToETm dNames tNames b)
  | .fhcom A r r' φ j t b => do
      return .fhcom (← coreExprToETm dNames tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r')
        (← scofToECof dNames φ) j (← coreExprToETm (j :: dNames) tNames t)
        (← coreExprToETm dNames tNames b)
  | .coe i A r r' b => do
      return .coe i (← coreExprToETm (i :: dNames) tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← coreExprToETm dNames tNames b)
  | .coeSusp i A r r' b => do
      return .coeSusp i (← coreExprToETm (i :: dNames) tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← coreExprToETm dNames tNames b)
  | .coeTrunc i A r r' b => do
      return .coeTrunc i (← coreExprToETm (i :: dNames) tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← coreExprToETm dNames tNames b)
  | .coeId i A a0 a1 r r' b => do
      return .coeId i (← coreExprToETm (i :: dNames) tNames A)
        (← coreExprToETm (i :: dNames) tNames a0) (← coreExprToETm (i :: dNames) tNames a1)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← coreExprToETm dNames tNames b)
  | .coeQuot i A x y R r r' b => do
      return .coeQuot i (← coreExprToETm (i :: dNames) tNames A) x y
        (← coreExprToETm (i :: dNames) (y :: x :: tNames) R)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← coreExprToETm dNames tNames b)
  | .coePushout i A B C f g r r' b => do
      return .coePushout i (← coreExprToETm (i :: dNames) tNames A) (← coreExprToETm (i :: dNames) tNames B)
        (← coreExprToETm (i :: dNames) tNames C) (← coreExprToETm (i :: dNames) tNames f)
        (← coreExprToETm (i :: dNames) tNames g)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← coreExprToETm dNames tNames b)
  | .hcom A r r' φ j t b => do
      return .hcom (← coreExprToETm dNames tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r')
        (← scofToECof dNames φ) j (← coreExprToETm (j :: dNames) tNames t)
        (← coreExprToETm dNames tNames b)
  | .emptyRec x C t => do
      return .emptyRec x (← coreExprToETm dNames (x :: tNames) C) (← coreExprToETm dNames tNames t)
  | .boolRec x C t u0 u1 => do
      return .boolRec x (← coreExprToETm dNames (x :: tNames) C)
        (← coreExprToETm dNames tNames t) (← coreExprToETm dNames tNames u0) (← coreExprToETm dNames tNames u1)
  | .natRec x C z k r s t => do
      return .natRec x (← coreExprToETm dNames (x :: tNames) C)
        (← coreExprToETm dNames tNames z) k r (← coreExprToETm dNames (r :: k :: tNames) s)
        (← coreExprToETm dNames tNames t)
  | .sumRec x C a u b v t => do
      return .sumRec x (← coreExprToETm dNames (x :: tNames) C)
        a (← coreExprToETm dNames (a :: tNames) u)
        b (← coreExprToETm dNames (b :: tNames) v) (← coreExprToETm dNames tNames t)
  | .listRec x C z h t r c xs => do
      return .listRec x (← coreExprToETm dNames (x :: tNames) C)
        (← coreExprToETm dNames tNames z) h t r (← coreExprToETm dNames (r :: t :: h :: tNames) c)
        (← coreExprToETm dNames tNames xs)
  | .s1Rec x C b i l sc => do
      return .s1Rec x (← coreExprToETm dNames (x :: tNames) C)
        (← coreExprToETm dNames tNames b) i (← coreExprToETm (i :: dNames) tNames l) (← coreExprToETm dNames tNames sc)
  | .suspRec x C nT sT a i m sc => do
      return .suspRec x (← coreExprToETm dNames (x :: tNames) C)
        (← coreExprToETm dNames tNames nT) (← coreExprToETm dNames tNames sT)
        a i (← coreExprToETm (i :: dNames) (a :: tNames) m) (← coreExprToETm dNames tNames sc)
  | .truncRec x C a f sq sc => do
      return .truncRec x (← coreExprToETm dNames (x :: tNames) C)
        a (← coreExprToETm dNames (a :: tNames) f) (← coreExprToETm dNames tNames sq) (← coreExprToETm dNames tNames sc)
  | .idRec y p C A a0 d e => do
      return .idRec y p (← coreExprToETm dNames (p :: y :: tNames) C)
        (← coreExprToETm dNames tNames A) (← coreExprToETm dNames tNames a0)
        (← coreExprToETm dNames tNames d) (← coreExprToETm dNames tNames e)
  | .quotRec x C a f eq tr sc => do
      return .quotRec x (← coreExprToETm dNames (x :: tNames) C)
        a (← coreExprToETm dNames (a :: tNames) f) (← coreExprToETm dNames tNames eq)
        (← coreExprToETm dNames tNames tr) (← coreExprToETm dNames tNames sc)
  | .pushoutRec x M a fl b fr cp i fg sc => do
      return .pushoutRec x (← coreExprToETm dNames (x :: tNames) M)
        a (← coreExprToETm dNames (a :: tNames) fl) b (← coreExprToETm dNames (b :: tNames) fr)
        cp i (← coreExprToETm (i :: dNames) (cp :: tNames) fg) (← coreExprToETm dNames tNames sc)

/-- Annotate outer `ETm.pi` binder modes from a `SurfaceDecl`'s declared `BinderMode` list. -/
def applyBinderModes : List BinderMode → ETm → ETm
  | m :: ms, .pi _ x A B => .pi m x A (applyBinderModes ms B)
  | _, t => t

/-- Reconstruct `List GlobalInfo` for downstream modules from a cached core `CoreModule` hint
    paired with its `SurfaceModule` (returning `none` if headers/decl counts/names diverge). -/
def globalInfosOfHint (m : SurfaceModule) (sm : CoreModule) (globals : List GlobalInfo) :
    Option (List GlobalInfo) :=
  let rec go : List GlobalInfo → List SurfaceDecl → List CoreDecl → Option (List GlobalInfo)
    | acc, [], [] => some acc
    | acc, vd :: vds, sd :: sds =>
        if nameEq vd.name sd.name && decide (vd.kind = sd.kind) &&
           decide (vd.levelParams = sd.levelParams) then do
          let tyRaw ← coreExprToETm [] [] sd.ty
          let modes := declModes vd
          let ty := applyBinderModes modes tyRaw
          let body? ←
            match sd.kind, sd.body with
            | .defDecl, some b => (coreExprToETm [] [] b).map some
            | _, _ => some none
          let impSpecs := m.effectiveImportSpecs
          let gi : GlobalInfo :=
            { mod := m.name, name := sd.name, levelParams := sd.levelParams,
              ty := ty, modes := modes, body? := body?,
              structMeta? := vd.structMeta?.map (resolveStructMetaParentsSpecs (globalsToMetaEnv acc) m.name impSpecs), isInstance := vd.isInstance }
          go (gi :: acc) vds sds
        else none
    | _, _, _ => none
  if modNameEq m.name sm.name &&
     decide (m.imports.map Prod.snd = sm.imports.map Prod.snd) then
    go globals m.decls sm.decls
  else none


end Feijoa.Frontend.Surface
